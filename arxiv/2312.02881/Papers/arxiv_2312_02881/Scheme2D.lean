module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Chertock, Alexander Kurganov, Michael
   Redle, Vladimir Zeitlin, "Divergence-Free Flux Globalization Based Well-Balanced
   Path-Conservative Central-Upwind Schemes for Rotating Shallow Water Magnetohydrodynamics",
   arXiv:2312.02881 (v1), https://arxiv.org/abs/2312.02881. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02881.Defs
public import Papers.arxiv_2312_02881.FluxGlobalization
public import Papers.arxiv_2312_02881.Reconstruction
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 2-D Divergence-Free Flux-Globalization WB PCCU Scheme for Rotating Shallow Water MHD

Two-dimensional semi-discrete and Runge–Kutta fully discrete well-balanced path-conservative
central-upwind (WB PCCU) scheme for the magnetic rotating shallow water (MRSW) equations in
Alina Chertock, Alexander Kurganov, Michael Redle, and Vladimir Zeitlin (`arXiv:2312.02881v1`),
formalized under standard Lean axioms.

## Main declarations

- Discrete Coriolis quadratures and equilibrium variables: `coriolisTrapP2DX`, `coriolisTrapP2DY`,
  `printedCoriolisTrapP2DY`, `coriolisMidP2DX`, `coriolisMidP2DY`, `equilEnergyCell2DX`,
  `equilEnergyCell2DY`, `discreteEquilVec2DX`, `discreteEquilVec2DY`,
  `printedCoriolisTrapP2DY_steady_discrepancy`.
- Magnetic scaling and WB reconstruction: `sigmaAxis`, `sigma2D`, `reconMagFluxAE`,
  `reconMagFluxAW`, `reconMagFluxBN`, `reconMagFluxBS`, `scaledMagSlope2DX`, `scaledMagSlope2DY`,
  `hBreve2DE`, `hBreve2DW`, `hBreve2DN`, `hBreve2DS`, `depth2DE`, `depth2DW`, `depth2DN`,
  `depth2DS`, `hatDepth2DE`, `hatDepth2DW`, `hatDepth2DN`, `hatDepth2DS`, `stateU2DE`, `stateU2DW`,
  `stateU2DN`, `stateU2DS`, `stateW2DE`, `stateW2DW`, `stateW2DN`, `stateW2DS`, `hatStateW2DE`,
  `hatStateW2DW`, `hatStateW2DN`, `hatStateW2DS`.
- Global flux quadratures and semi-discrete RHS: `cellQuadQ2DX`, `cellQuadQ2DY`,
  `interfaceJumpQ2DX`, `interfaceJumpQ2DY`, `discreteR2DE`, `discreteR2DW`, `discreteR2DN`,
  `discreteR2DS`, `discreteK2DE`, `discreteK2DW`, `discreteK2DN`, `discreteK2DS`, `pccuFlux2DX`,
  `pccuFlux2DY`, `semiDiscreteRHS2D`.
- Discrete-time divergence-free preservation: `semiDiscreteRHS2D_five_add_six_eq_zero`,
  `forwardEulerStep_preserves_divFree2D`, `shuOsherStages_preserves_divFree2D`,
  `shuOsherRK3Steps2D`, `shuOsherRK3_multiStep_preserves_divFree2D` (continuous-time ODE
  trajectory preservation and quasi-1-D well-balancedness are proved in `WellBalanced2D.lean`).

## Source correspondence

- `main-v.tex` (`arXiv:2312.02881v1`): `\label{sec32}`
  (Equation `(3.14)` / `\label{3.17}`, `(3.15)` / `\label{3.29}`, Theorem 3.3 / `\label{thm3.5}`,
  `(3.16)`–`(3.26)` / `\label{3.31}`, `\label{3.33}`–`\label{3.49}`, lines 820–1116).

## Formalization notes

- Discrete trapezoidal recursion for $P^y_{j,k}$ (line 890) prints a minus sign rather than plus;
  see `printedCoriolisTrapP2DY_steady_discrepancy` and `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2312_02881
noncomputable section

/-! ### 1. 2-D Discrete Equilibrium Variables and Coriolis Quadratures -/

private def natPrefixSum2D (g : ℤ → ℝ) : ℕ → ℝ
  | 0 => 0 | n + 1 => natPrefixSum2D g n + g (n + 1 : ℤ)
private def negPrefixSum2D (g : ℤ → ℝ) : ℕ → ℝ
  | 0 => -g 0 | n + 1 => negPrefixSum2D g n - g (Int.negSucc n)
private def intPrefixSum2D (g : ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => natPrefixSum2D g n | Int.negSucc n => negPrefixSum2D g n
private lemma intPrefixSum2D_zero (g : ℤ → ℝ) : intPrefixSum2D g 0 = 0 := rfl
private lemma intPrefixSum2D_step (g : ℤ → ℝ) (k : ℤ) :
    intPrefixSum2D g k = intPrefixSum2D g (k - 1) + g k := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => change (0 : ℝ) = -g 0 + g 0; ring
    | succ m => rw [show Int.ofNat (m + 1) - 1 = Int.ofNat m by simp]; rfl
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by rfl]
    change negPrefixSum2D g n = (negPrefixSum2D g n - g (Int.negSucc n)) + g (Int.negSucc n); ring

private lemma intPrefixSum2D_congr {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) {g₁ g₂ : ℤ → ℝ}
    (h : ∀ m : ℤ, a ≤ m → m ≤ b → g₁ m = g₂ m) {n : ℤ} (hna : a ≤ n) (hnb : n ≤ b) :
    intPrefixSum2D g₁ n = intPrefixSum2D g₂ n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ r ih =>
    have h1 := intPrefixSum2D_step g₁ ((r : ℤ) + 1)
    have h2 := intPrefixSum2D_step g₂ ((r : ℤ) + 1)
    rw [show (r : ℤ) + 1 - 1 = r by omega] at h1 h2
    linarith [ih (by omega) (by omega), h ((r : ℤ) + 1) (by omega) hnb]
  | pred r ih =>
    have h1 := intPrefixSum2D_step g₁ (-(r : ℤ))
    have h2 := intPrefixSum2D_step g₂ (-(r : ℤ))
    linarith [ih (by omega) (by omega), h (-(r : ℤ)) (by omega) (by omega)]

/-- Trapezoidal Coriolis integral $P^x_{j,k}$ at cell centers along the $x$-direction. -/
def coriolisTrapP2DX (dx : ℝ) (f vHalf : ℤ → ℝ) (v : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  -f k * dx / 4 * (vHalf k + v 1 k) +
    intPrefixSum2D (fun m ↦ -f k * dx / 2 * (v m k + v (m + 1) k)) (j - 1)
@[simp, grind =] theorem coriolisTrapP2DX_one (dx : ℝ) (f vHalf : ℤ → ℝ) (v : ℤ → ℤ → ℝ) (k : ℤ) :
    coriolisTrapP2DX dx f vHalf v 1 k = -f k * dx / 4 * (vHalf k + v 1 k) := by
  simp [coriolisTrapP2DX, intPrefixSum2D_zero]
/-- Recursive trapezoidal step for `coriolisTrapP2DX` along $j \in \mathbb{Z}$. -/
theorem coriolisTrapP2DX_step (dx : ℝ) (f vHalf : ℤ → ℝ) (v : ℤ → ℤ → ℝ) (j k : ℤ) :
    coriolisTrapP2DX dx f vHalf v j k =
      coriolisTrapP2DX dx f vHalf v (j - 1) k - f k * dx / 2 * (v (j - 1) k + v j k) := by
  simp only [coriolisTrapP2DX]
  rw [intPrefixSum2D_step _ (j - 1), show j - 1 + 1 = j by omega]; ring
@[simp] theorem coriolisTrapP2DX_zero_vel (dx : ℝ) (f : ℤ → ℝ) (j k : ℤ) :
    coriolisTrapP2DX dx f (fun _ ↦ 0) (fun _ _ ↦ 0) j k = 0 := by
  have hz : intPrefixSum2D (fun _ ↦ (0 : ℝ)) (j - 1) = 0 := by
    induction j - 1 using Int.induction_on with
    | zero => rfl
    | succ m ih => rw [intPrefixSum2D_step, show (m : ℤ) + 1 - 1 = m by omega, ih, add_zero]
    | pred m ih =>
      have h1 := intPrefixSum2D_step (fun _ ↦ (0 : ℝ)) (-(m : ℤ))
      linarith
  simpa [coriolisTrapP2DX] using hz

/-- Consistent trapezoidal Coriolis integral $P^y_{j,k}$ at cell centers along the $y$-direction,
matching $P^y = +\int_{\widehat y}^y f(\eta) u(x, \eta)\, \mathrm{d}\eta$. -/
def coriolisTrapP2DY (dy fHalf : ℝ) (f uHalf : ℤ → ℝ) (u : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  dy / 4 * (fHalf * uHalf j + f 1 * u j 1) +
    intPrefixSum2D (fun m ↦ dy / 2 * (f m * u j m + f (m + 1) * u j (m + 1))) (k - 1)
@[simp, grind =] theorem coriolisTrapP2DY_one (dy fHalf : ℝ) (f uHalf : ℤ → ℝ)
    (u : ℤ → ℤ → ℝ) (j : ℤ) :
    coriolisTrapP2DY dy fHalf f uHalf u j 1 = dy / 4 * (fHalf * uHalf j + f 1 * u j 1) := by
  simp [coriolisTrapP2DY, intPrefixSum2D_zero]
/-- Recursive trapezoidal step for `coriolisTrapP2DY` along $k \in \mathbb{Z}$. -/
theorem coriolisTrapP2DY_step (dy fHalf : ℝ) (f uHalf : ℤ → ℝ) (u : ℤ → ℤ → ℝ) (j k : ℤ) :
    coriolisTrapP2DY dy fHalf f uHalf u j k = coriolisTrapP2DY dy fHalf f uHalf u j (k - 1) +
      dy / 2 * (f (k - 1) * u j (k - 1) + f k * u j k) := by
  simp only [coriolisTrapP2DY]
  rw [intPrefixSum2D_step _ (k - 1), show k - 1 + 1 = k by omega]; ring
/-- Interval congruence for `coriolisTrapP2DY` when two velocity fields agree on $[a, b]$. -/
theorem coriolisTrapP2DY_congr {a b : ℤ} (ha : a ≤ 0) (hb : 1 ≤ b) (dy fHalf : ℝ)
    (f uHalf : ℤ → ℝ) {u₁ u₂ : ℤ → ℤ → ℝ} {j k : ℤ}
    (hu : ∀ m : ℤ, a ≤ m → m ≤ b → u₁ j m = u₂ j m) (hka : a + 1 ≤ k) (hkb : k ≤ b) :
    coriolisTrapP2DY dy fHalf f uHalf u₁ j k = coriolisTrapP2DY dy fHalf f uHalf u₂ j k := by
  dsimp only [coriolisTrapP2DY]
  rw [hu 1 (by omega) hb, intPrefixSum2D_congr ha (by omega : 0 ≤ b - 1)
    (fun m hma hmb ↦ by rw [hu m hma (by omega), hu (m + 1) (by omega) (by omega)])
    (by omega) (by omega)]

/-- Literal printed trapezoidal recursion for $P^y_{j,k}$ using the $-\frac{\Delta y}{2}$ step. -/
def printedCoriolisTrapP2DY (dy fHalf : ℝ) (f uHalf : ℤ → ℝ) (u : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  dy / 4 * (fHalf * uHalf j + f 1 * u j 1) +
    intPrefixSum2D (fun m ↦ -dy / 2 * (f m * u j m + f (m + 1) * u j (m + 1))) (k - 1)
@[simp, grind =] theorem printedCoriolisTrapP2DY_one (dy fHalf : ℝ) (f uHalf : ℤ → ℝ)
    (u : ℤ → ℤ → ℝ) (j : ℤ) : printedCoriolisTrapP2DY dy fHalf f uHalf u j 1 =
      dy / 4 * (fHalf * uHalf j + f 1 * u j 1) := by
  simp [printedCoriolisTrapP2DY, intPrefixSum2D_zero]
/-- Recursive step for `printedCoriolisTrapP2DY` along $k \in \mathbb{Z}$. -/
theorem printedCoriolisTrapP2DY_step (dy fHalf : ℝ) (f uHalf : ℤ → ℝ) (u : ℤ → ℤ → ℝ) (j k : ℤ) :
    printedCoriolisTrapP2DY dy fHalf f uHalf u j k =
      printedCoriolisTrapP2DY dy fHalf f uHalf u j (k - 1) -
        dy / 2 * (f (k - 1) * u j (k - 1) + f k * u j k) := by
  simp only [printedCoriolisTrapP2DY]
  rw [intPrefixSum2D_step _ (k - 1), show k - 1 + 1 = k by omega]; ring

/-- Midpoint Coriolis integral $P^x_{j+1/2,k}$ at vertical interfaces ($j = 0$ is $x_{1/2}$). -/
def coriolisMidP2DX (dx : ℝ) (f : ℤ → ℝ) (v : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  intPrefixSum2D (fun m ↦ -dx * f k * v m k) j
@[simp, grind =] theorem coriolisMidP2DX_zero (dx : ℝ) (f : ℤ → ℝ) (v : ℤ → ℤ → ℝ) (k : ℤ) :
    coriolisMidP2DX dx f v 0 k = 0 := by rfl
/-- Recursive midpoint step for `coriolisMidP2DX` along $j \in \mathbb{Z}$. -/
theorem coriolisMidP2DX_step (dx : ℝ) (f : ℤ → ℝ) (v : ℤ → ℤ → ℝ) (j k : ℤ) :
    coriolisMidP2DX dx f v j k = coriolisMidP2DX dx f v (j - 1) k - dx * f k * v j k := by
  simp only [coriolisMidP2DX]; rw [intPrefixSum2D_step _ j]; ring
@[simp] theorem coriolisMidP2DX_zero_vel (dx : ℝ) (f : ℤ → ℝ) (j k : ℤ) :
    coriolisMidP2DX dx f (fun _ _ ↦ 0) j k = 0 := by
  induction j using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [coriolisMidP2DX_step, show (m : ℤ) + 1 - 1 = m by omega, ih]; ring
  | pred m ih =>
    have h1 := coriolisMidP2DX_step dx f (fun _ _ ↦ 0) (-(m : ℤ)) k
    simp only [mul_zero, sub_zero] at h1; exact h1.symm.trans ih

/-- Midpoint Coriolis integral $P^y_{j,k+1/2}$ at horizontal interfaces ($k = 0$ is $y_{1/2}$). -/
def coriolisMidP2DY (dy : ℝ) (f : ℤ → ℝ) (u : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  intPrefixSum2D (fun m ↦ dy * f m * u j m) k
@[simp, grind =] theorem coriolisMidP2DY_zero (dy : ℝ) (f : ℤ → ℝ) (u : ℤ → ℤ → ℝ) (j : ℤ) :
    coriolisMidP2DY dy f u j 0 = 0 := by rfl
/-- Recursive midpoint step for `coriolisMidP2DY` along $k \in \mathbb{Z}$. -/
theorem coriolisMidP2DY_step (dy : ℝ) (f : ℤ → ℝ) (u : ℤ → ℤ → ℝ) (j k : ℤ) :
    coriolisMidP2DY dy f u j k = coriolisMidP2DY dy f u j (k - 1) + dy * f k * u j k :=
  intPrefixSum2D_step _ k
/-- Interval congruence for `coriolisMidP2DY` when two velocity fields agree on $[a, b]$. -/
theorem coriolisMidP2DY_congr {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) (dy : ℝ) (f : ℤ → ℝ)
    {u₁ u₂ : ℤ → ℤ → ℝ} {j k : ℤ} (hu : ∀ m : ℤ, a ≤ m → m ≤ b → u₁ j m = u₂ j m)
    (hka : a ≤ k) (hkb : k ≤ b) :
    coriolisMidP2DY dy f u₁ j k = coriolisMidP2DY dy f u₂ j k :=
  intPrefixSum2D_congr ha hb (fun m hma hmb ↦ by rw [hu m hma hmb]) hka hkb

/-- Cell-center $x$-directional equilibrium energy $E^x_{j,k}$ from $\bar{\bm U}_{j,k}$, $Z_{j,k}$,
and $P^x_{j,k}$. -/
def equilEnergyCell2DX (g Zjk Pxjk : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  (U 1) ^ 2 / (2 * (U 0) ^ 2) + g * (U 0 + Zjk) - (U 3) ^ 2 / (2 * (U 0) ^ 2) + Pxjk
theorem equilEnergyCell2DX_def (g Zjk Pxjk : ℝ) (U : Fin 5 → ℝ) : equilEnergyCell2DX g Zjk Pxjk U =
    (U 1) ^ 2 / (2 * (U 0) ^ 2) + g * (U 0 + Zjk) - (U 3) ^ 2 / (2 * (U 0) ^ 2) + Pxjk := by rfl
@[simp, grind =] theorem equilEnergyCell2DX_apply (g Zjk Pxjk : ℝ) (U : Fin 5 → ℝ) :
    equilEnergyCell2DX g Zjk Pxjk U =
      (U 1) ^ 2 / (2 * (U 0) ^ 2) + g * (U 0 + Zjk) - (U 3) ^ 2 / (2 * (U 0) ^ 2) + Pxjk := by rfl

/-- Cell-center $y$-directional equilibrium energy $E^y_{j,k}$ from $\bar{\bm U}_{j,k}$, $Z_{j,k}$,
and $P^y_{j,k}$. -/
def equilEnergyCell2DY (g Zjk Pyjk : ℝ) (U : Fin 5 → ℝ) : ℝ :=
  (U 2) ^ 2 / (2 * (U 0) ^ 2) + g * (U 0 + Zjk) - (U 4) ^ 2 / (2 * (U 0) ^ 2) + Pyjk
theorem equilEnergyCell2DY_def (g Zjk Pyjk : ℝ) (U : Fin 5 → ℝ) : equilEnergyCell2DY g Zjk Pyjk U =
    (U 2) ^ 2 / (2 * (U 0) ^ 2) + g * (U 0 + Zjk) - (U 4) ^ 2 / (2 * (U 0) ^ 2) + Pyjk := by rfl
@[simp, grind =] theorem equilEnergyCell2DY_apply (g Zjk Pyjk : ℝ) (U : Fin 5 → ℝ) :
    equilEnergyCell2DY g Zjk Pyjk U =
      (U 2) ^ 2 / (2 * (U 0) ^ 2) + g * (U 0 + Zjk) - (U 4) ^ 2 / (2 * (U 0) ^ 2) + Pyjk := by rfl

/-- Discrete $x$-directional equilibrium vector $\bm E^x_{j,k} = (h u, E^x, v, h a, b)^\top$. -/
def discreteEquilVec2DX (g Zjk Pxjk : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  equilVec2DX (U 1) (equilEnergyCell2DX g Zjk Pxjk U) (velV U) (U 3) (magB U)
@[simp, grind =] theorem discreteEquilVec2DX_apply (g Zjk Pxjk : ℝ) (U : Fin 5 → ℝ) (i : Fin 5) :
    discreteEquilVec2DX g Zjk Pxjk U i =
      equilVec2DX (U 1) (equilEnergyCell2DX g Zjk Pxjk U) (velV U) (U 3) (magB U) i := by rfl

/-- Discrete $y$-directional equilibrium vector $\bm E^y_{j,k} = (h v, u, E^y, a, h b)^\top$. -/
def discreteEquilVec2DY (g Zjk Pyjk : ℝ) (U : Fin 5 → ℝ) : Fin 5 → ℝ :=
  equilVec2DY (U 2) (velU U) (equilEnergyCell2DY g Zjk Pyjk U) (magA U) (U 4)
@[simp, grind =] theorem discreteEquilVec2DY_apply (g Zjk Pyjk : ℝ) (U : Fin 5 → ℝ) (i : Fin 5) :
    discreteEquilVec2DY g Zjk Pyjk U i =
      equilVec2DY (U 2) (velU U) (equilEnergyCell2DY g Zjk Pyjk U) (magA U) (U 4) i := by rfl

/-- Exact polynomial evaluation of `coriolisTrapP2DY` on affine $f_k u_{j,k}$ profiles. -/
theorem coriolisTrapP2DY_affine (dy yHalf c₀ c₁ : ℝ) {f uHalf : ℤ → ℝ} {u : ℤ → ℤ → ℝ}
    {fHalf : ℝ} (j : ℤ) (hHalf : fHalf * uHalf j = c₀ + c₁ * yHalf)
    (hprod : ∀ m : ℤ, f m * u j m = c₀ + c₁ * (yHalf + ((m : ℝ) - 1 / 2) * dy)) (k : ℤ) :
    coriolisTrapP2DY dy fHalf f uHalf u j k = c₀ * (((k : ℝ) - 1 / 2) * dy) +
      c₁ / 2 * ((yHalf + ((k : ℝ) - 1 / 2) * dy) ^ 2 - yHalf ^ 2) := by
  have hstep (m : ℤ) :
      coriolisTrapP2DY dy fHalf f uHalf u j (m + 1) - coriolisTrapP2DY dy fHalf f uHalf u j m =
        (c₀ * (((m + 1 : ℤ) : ℝ) - 1 / 2) * dy +
          c₁ / 2 * ((yHalf + (((m + 1 : ℤ) : ℝ) - 1 / 2) * dy) ^ 2 - yHalf ^ 2)) -
        (c₀ * (((m : ℝ) - 1 / 2) * dy) +
          c₁ / 2 * ((yHalf + ((m : ℝ) - 1 / 2) * dy) ^ 2 - yHalf ^ 2)) := by
    rw [coriolisTrapP2DY_step dy fHalf f uHalf u j (m + 1), show m + 1 - 1 = m by omega,
      hprod m, hprod (m + 1)]; push_cast; ring
  have hbase : coriolisTrapP2DY dy fHalf f uHalf u j 1 = c₀ * (((1 : ℤ) : ℝ) - 1 / 2) * dy +
      c₁ / 2 * ((yHalf + (((1 : ℤ) : ℝ) - 1 / 2) * dy) ^ 2 - yHalf ^ 2) := by
    rw [coriolisTrapP2DY_one, hHalf, hprod 1]; push_cast; ring
  induction k using Int.induction_on with
  | zero => have h0 := hstep 0; simp only [zero_add] at h0; push_cast at h0 hbase ⊢; linarith
  | succ n ih => linarith [hstep n]
  | pred n ih =>
    have hn := hstep (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at hn; push_cast at hn ih ⊢; linarith

/-- Exact polynomial evaluation of `coriolisMidP2DY` on affine $f_k u_{j,k}$ profiles. -/
theorem coriolisMidP2DY_affine (dy yHalf c₀ c₁ : ℝ) {f : ℤ → ℝ} {u : ℤ → ℤ → ℝ} (j : ℤ)
    (hprod : ∀ m : ℤ, f m * u j m = c₀ + c₁ * (yHalf + ((m : ℝ) - 1 / 2) * dy)) (k : ℤ) :
    coriolisMidP2DY dy f u j k =
      c₀ * ((k : ℝ) * dy) + c₁ / 2 * ((yHalf + (k : ℝ) * dy) ^ 2 - yHalf ^ 2) := by
  have hstep (m : ℤ) : coriolisMidP2DY dy f u j m - coriolisMidP2DY dy f u j (m - 1) =
      (c₀ * ((m : ℝ) * dy) + c₁ / 2 * ((yHalf + (m : ℝ) * dy) ^ 2 - yHalf ^ 2)) -
        (c₀ * (((m - 1 : ℤ) : ℝ) * dy) +
          c₁ / 2 * ((yHalf + ((m - 1 : ℤ) : ℝ) * dy) ^ 2 - yHalf ^ 2)) := by
    rw [coriolisMidP2DY_step dy f u j m, mul_assoc, hprod m]; push_cast; ring
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hn := hstep (n + 1); rw [show (n : ℤ) + 1 - 1 = n by omega] at hn
    push_cast at hn ih ⊢; linarith
  | pred n ih =>
    have hn := hstep (-(n : ℤ)); push_cast at hn ih ⊢; linarith

/-- On the analytical moving-water steady state with $f(y) = \frac{1}{10} y$,
$u \equiv \frac{1}{4}$, $v \equiv 0$, $a \equiv 3$, $b \equiv 0$, $g = 1$,
$E^y_{\mathrm{eq}} = 6$, and $Z(y) = \frac{1}{2} e^{-y^2}$ on $[-10, 10]$ ($y_{1/2} = -10$,
$\Delta y = \frac{1}{5}$), `coriolisTrapP2DY` keeps $E^y_{j,k} = 6$ exact for all
$k \in \mathbb{Z}$, whereas `printedCoriolisTrapP2DY` fails across $k = 1, 2$. -/
theorem printedCoriolisTrapP2DY_steady_discrepancy (j : ℤ) :
    let y : ℤ → ℝ := fun k ↦ -10 + ((k : ℝ) - 1 / 2) * (1 / 5 : ℝ)
    let f : ℤ → ℝ := fun k ↦ (1 / 10 : ℝ) * y k
    let Z : ℤ → ℝ := fun k ↦ (1 / 2 : ℝ) * Real.exp (-(y k) ^ 2)
    let h : ℤ → ℝ := fun k ↦ 6 - (1 / 80 : ℝ) * ((y k) ^ 2 - (-10 : ℝ) ^ 2) - Z k
    let u : ℤ → ℤ → ℝ := fun _ _ ↦ (1 / 4 : ℝ)
    let uHalf : ℤ → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let U : ℤ → Fin 5 → ℝ := fun k ↦ mrswState (h k) (1 / 4) 0 3 0
    (∀ k : ℤ, 0 ≤ k → k ≤ 101 → 0 < h k) ∧
      (∀ k : ℤ,
        equilEnergyCell2DY 1 (Z k) (coriolisTrapP2DY (1 / 5) (-1) f uHalf u j k) (U k) = 6) ∧
      equilEnergyCell2DY 1 (Z 1) (printedCoriolisTrapP2DY (1 / 5) (-1) f uHalf u j 1) (U 1) = 6 ∧
      equilEnergyCell2DY 1 (Z 2) (printedCoriolisTrapP2DY (1 / 5) (-1) f uHalf u j 2) (U 2) ≠
        6 := by
  intro y f Z h u uHalf U
  have htrap (k : ℤ) : coriolisTrapP2DY (1 / 5) (-1) f uHalf u j k =
      (1 / 80 : ℝ) * ((y k) ^ 2 - (-10 : ℝ) ^ 2) := by
    rw [coriolisTrapP2DY_affine (1 / 5) (-10) 0 (1 / 40) (f := f) (uHalf := uHalf)
      (u := u) (fHalf := -1) j (by dsimp [uHalf]; norm_num)
      (fun m ↦ by dsimp [f, u, y]; ring) k]; dsimp [y]; ring
  refine ⟨fun k hk0 hk101 ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
    have hk101' : (k : ℝ) ≤ 101 := by exact_mod_cast hk101
    have hy2 : (y k) ^ 2 ≤ 121 := by dsimp [y]; nlinarith
    have hZ : Z k ≤ 1 / 2 := by
      dsimp [Z]
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y k)] : -(y k) ^ 2 ≤ 0)]
    dsimp [h]; linarith
  · simp only [equilEnergyCell2DY_apply, U, mrswState_zero, mrswState_two, mrswState_four,
      mul_zero, htrap k]; dsimp [h]; ring
  · simp only [equilEnergyCell2DY_apply, U, mrswState_zero, mrswState_two, mrswState_four,
      mul_zero, printedCoriolisTrapP2DY_one]; dsimp [h, f, u, uHalf, y]; norm_num
  · have hp2 := printedCoriolisTrapP2DY_step (1 / 5) (-1) f uHalf u j 2
    rw [show (2 : ℤ) - 1 = 1 by omega] at hp2
    simp only [equilEnergyCell2DY_apply, U, mrswState_zero, mrswState_two, mrswState_four,
      mul_zero, hp2, printedCoriolisTrapP2DY_one]; dsimp [h, f, u, uHalf, y]; norm_num

/-! ### 2. Divergence-Free Magnetic Scaling and 2-D Well-Balanced Reconstruction -/

/-- Directional magnetic slope-scaling ratio $\sigma^{x}_{j,k}$ or $\sigma^{y}_{j,k}$. -/
def sigmaAxis (slope derivAvg : ℝ) : ℝ :=
  if 0 < slope * derivAvg then min 1 (slope / derivAvg) else 0
theorem sigmaAxis_def (slope derivAvg : ℝ) :
    sigmaAxis slope derivAvg = if 0 < slope * derivAvg then min 1 (slope / derivAvg) else 0 := by
  rfl

/-- Coupled 2-D magnetic slope-scaling factor $\sigma_{j,k} = \min(1, \sigma^x_{j,k},
\sigma^y_{j,k})$. -/
def sigma2D (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  min 1 (min (sigmaAxis (genMinmodSlope2DX Θ dx ha j k) (A j k))
    (sigmaAxis (genMinmodSlope2DY Θ dy hb j k) (B j k)))
theorem sigma2D_def (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    sigma2D Θ dx dy ha hb A B j k = min 1 (min (sigmaAxis (genMinmodSlope2DX Θ dx ha j k) (A j k))
      (sigmaAxis (genMinmodSlope2DY Θ dy hb j k) (B j k))) := by rfl

/-- Unit-interval bounds $0 \le \sigma_{j,k} \le 1$ for `sigma2D`. -/
theorem sigma2D_bounds (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    0 ≤ sigma2D Θ dx dy ha hb A B j k ∧ sigma2D Θ dx dy ha hb A B j k ≤ 1 := by
  have haxis (s d : ℝ) : 0 ≤ sigmaAxis s d := by
    rw [sigmaAxis_def]; split_ifs with h
    · refine le_min (by norm_num) ?_
      rcases mul_pos_iff.mp h with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · exact div_nonneg hs.le hd.le
      · exact div_nonneg_of_nonpos hs.le hd.le
    · exact le_rfl
  rw [sigma2D_def]
  exact ⟨le_min (by norm_num) (le_min (haxis _ _) (haxis _ _)), min_le_left _ _⟩

/-- East reconstructed normal magnetic flux $(h a)^{\mathrm{E}}_{j,k}$. -/
def reconMagFluxAE (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  ha j k + sigma2D Θ dx dy ha hb A B j k * A j k * (dx / 2)
/-- West reconstructed normal magnetic flux $(h a)^{\mathrm{W}}_{j,k}$. -/
def reconMagFluxAW (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  ha j k - sigma2D Θ dx dy ha hb A B j k * A j k * (dx / 2)
/-- North reconstructed normal magnetic flux $(h b)^{\mathrm{N}}_{j,k}$. -/
def reconMagFluxBN (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  hb j k + sigma2D Θ dx dy ha hb A B j k * B j k * (dy / 2)
/-- South reconstructed normal magnetic flux $(h b)^{\mathrm{S}}_{j,k}$. -/
def reconMagFluxBS (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  hb j k - sigma2D Θ dx dy ha hb A B j k * B j k * (dy / 2)
/-- Scaled discrete $x$-slope $\sigma_{j,k} \bar A_{j,k}$ of $h a$ in cell $C_{j,k}$. -/
def scaledMagSlope2DX (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  sigma2D Θ dx dy ha hb A B j k * A j k
/-- Scaled discrete $y$-slope $\sigma_{j,k} \bar B_{j,k}$ of $h b$ in cell $C_{j,k}$. -/
def scaledMagSlope2DY (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) : ℝ :=
  sigma2D Θ dx dy ha hb A B j k * B j k

/-- Exact discrete divergence factorization of the $\sigma_{j,k}$-scaled magnetic flux slopes. -/
theorem reconMagFlux_div_eq_sigma2D_mul_add {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (Θ : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    (reconMagFluxAE Θ dx dy ha hb A B j k - reconMagFluxAW Θ dx dy ha hb A B j k) / dx +
      (reconMagFluxBN Θ dx dy ha hb A B j k - reconMagFluxBS Θ dx dy ha hb A B j k) / dy =
      sigma2D Θ dx dy ha hb A B j k * (A j k + B j k) := by
  dsimp only [reconMagFluxAE, reconMagFluxAW, reconMagFluxBN, reconMagFluxBS]
  field_simp [hdx, hdy]; ring

/-- Vanishing of the scaled local magnetic divergence whenever $\bar A_{j,k} + \bar B_{j,k} = 0$. -/
theorem scaledMagSlope2D_add_eq_zero_of_add_eq_zero (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ)
    (j k : ℤ) (hdiv : A j k + B j k = 0) :
    scaledMagSlope2DX Θ dx dy ha hb A B j k + scaledMagSlope2DY Θ dx dy ha hb A B j k = 0 := by
  dsimp only [scaledMagSlope2DX, scaledMagSlope2DY]
  linear_combination sigma2D Θ dx dy ha hb A B j k * hdiv

theorem reconMagFluxAE_def (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconMagFluxAE Θ dx dy ha hb A B j k =
      ha j k + sigma2D Θ dx dy ha hb A B j k * A j k * (dx / 2) := by rfl
theorem reconMagFluxAW_def (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconMagFluxAW Θ dx dy ha hb A B j k =
      ha j k - sigma2D Θ dx dy ha hb A B j k * A j k * (dx / 2) := by rfl
theorem reconMagFluxBN_def (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconMagFluxBN Θ dx dy ha hb A B j k =
      hb j k + sigma2D Θ dx dy ha hb A B j k * B j k * (dy / 2) := by rfl
theorem reconMagFluxBS_def (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    reconMagFluxBS Θ dx dy ha hb A B j k =
      hb j k - sigma2D Θ dx dy ha hb A B j k * B j k * (dy / 2) := by rfl
theorem scaledMagSlope2DX_def (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    scaledMagSlope2DX Θ dx dy ha hb A B j k = sigma2D Θ dx dy ha hb A B j k * A j k := by rfl
theorem scaledMagSlope2DY_def (Θ dx dy : ℝ) (ha hb A B : ℤ → ℤ → ℝ) (j k : ℤ) :
    scaledMagSlope2DY Θ dx dy ha hb A B j k = sigma2D Θ dx dy ha hb A B j k * B j k := by rfl

section Reconstruction2D
variable (g Θ dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ) (Z : ℤ → ℤ → ℝ) (W : ℤ → ℤ → Fin 7 → ℝ)

/-- Cell-center zonal velocity $u_{j,k} = (\bar{h u})_{j,k} / \bar h_{j,k}$. -/
def cellU2D (j k : ℤ) : ℝ := velU (baseState2D (W j k))
/-- Cell-center meridional velocity $v_{j,k} = (\bar{h v})_{j,k} / \bar h_{j,k}$. -/
def cellV2D (j k : ℤ) : ℝ := velV (baseState2D (W j k))
/-- Cell-center zonal magnetic field $a_{j,k} = (\bar{h a})_{j,k} / \bar h_{j,k}$. -/
def cellA2D (j k : ℤ) : ℝ := magA (baseState2D (W j k))
/-- Cell-center meridional magnetic field $b_{j,k} = (\bar{h b})_{j,k} / \bar h_{j,k}$. -/
def cellB2D (j k : ℤ) : ℝ := magB (baseState2D (W j k))
/-- Cell-center $x$-directional discrete equilibrium energy $E^x_{j,k}$. -/
def cellEx2D (j k : ℤ) : ℝ :=
  equilEnergyCell2DX g (Z j k) (coriolisTrapP2DX dx f vHalf (cellV2D W) j k) (baseState2D (W j k))
/-- Cell-center $y$-directional discrete equilibrium energy $E^y_{j,k}$. -/
def cellEy2D (j k : ℤ) : ℝ :=
  equilEnergyCell2DY g (Z j k) (coriolisTrapP2DY dy fHalf f uHalf (cellU2D W) j k)
    (baseState2D (W j k))

@[simp, grind =] theorem cellU2D_apply (j k : ℤ) : cellU2D W j k = W j k 1 / W j k 0 := by
  simp [cellU2D]
@[simp, grind =] theorem cellV2D_apply (j k : ℤ) : cellV2D W j k = W j k 2 / W j k 0 := by
  simp [cellV2D]
@[simp, grind =] theorem cellA2D_apply (j k : ℤ) : cellA2D W j k = W j k 3 / W j k 0 := by
  simp [cellA2D]
@[simp, grind =] theorem cellB2D_apply (j k : ℤ) : cellB2D W j k = W j k 4 / W j k 0 := by
  simp [cellB2D]
theorem cellEx2D_def (j k : ℤ) : cellEx2D g dx f vHalf Z W j k =
    equilEnergyCell2DX g (Z j k) (coriolisTrapP2DX dx f vHalf (cellV2D W) j k)
      (baseState2D (W j k)) := by rfl
theorem cellEy2D_def (j k : ℤ) : cellEy2D g dy fHalf f uHalf Z W j k =
    equilEnergyCell2DY g (Z j k) (coriolisTrapP2DY dy fHalf f uHalf (cellU2D W) j k)
      (baseState2D (W j k)) := by rfl

/-- First-order East/West interface meridional velocity slope $(u_y)^{\mathrm{E,W}}_{j,k}$. -/
def velSlopeUy2DEW (j k : ℤ) : ℝ := genMinmodSlope2DY Θ dy (cellU2D W) j k
/-- First-order North/South interface zonal velocity slope $(v_x)^{\mathrm{N,S}}_{j,k}$. -/
def velSlopeVx2DNS (j k : ℤ) : ℝ := genMinmodSlope2DX Θ dx (cellV2D W) j k
/-- East reference water depth $\breve h^{\mathrm{E}}_{j,k} = w^{\mathrm{E}}_{j,k} - Z_{j,k}$. -/
def hBreve2DE (j k : ℤ) : ℝ := reconE Θ dx (fun m n ↦ W m n 0 + Z m n) j k - Z j k
/-- West reference water depth $\breve h^{\mathrm{W}}_{j,k} = w^{\mathrm{W}}_{j,k} - Z_{j,k}$. -/
def hBreve2DW (j k : ℤ) : ℝ := reconW Θ dx (fun m n ↦ W m n 0 + Z m n) j k - Z j k
/-- North reference water depth $\breve h^{\mathrm{N}}_{j,k} = w^{\mathrm{N}}_{j,k} - Z_{j,k}$. -/
def hBreve2DN (j k : ℤ) : ℝ := reconN Θ dy (fun m n ↦ W m n 0 + Z m n) j k - Z j k
/-- South reference water depth $\breve h^{\mathrm{S}}_{j,k} = w^{\mathrm{S}}_{j,k} - Z_{j,k}$. -/
def hBreve2DS (j k : ℤ) : ℝ := reconS Θ dy (fun m n ↦ W m n 0 + Z m n) j k - Z j k

theorem velSlopeUy2DEW_def (j k : ℤ) :
    velSlopeUy2DEW Θ dy W j k = genMinmodSlope2DY Θ dy (cellU2D W) j k := by rfl
theorem velSlopeVx2DNS_def (j k : ℤ) :
    velSlopeVx2DNS Θ dx W j k = genMinmodSlope2DX Θ dx (cellV2D W) j k := by rfl
theorem hBreve2DE_def (j k : ℤ) :
    hBreve2DE Θ dx Z W j k = reconE Θ dx (fun m n ↦ W m n 0 + Z m n) j k - Z j k := by rfl
theorem hBreve2DW_def (j k : ℤ) :
    hBreve2DW Θ dx Z W j k = reconW Θ dx (fun m n ↦ W m n 0 + Z m n) j k - Z j k := by rfl
theorem hBreve2DN_def (j k : ℤ) :
    hBreve2DN Θ dy Z W j k = reconN Θ dy (fun m n ↦ W m n 0 + Z m n) j k - Z j k := by rfl
theorem hBreve2DS_def (j k : ℤ) :
    hBreve2DS Θ dy Z W j k = reconS Θ dy (fun m n ↦ W m n 0 + Z m n) j k - Z j k := by rfl

/-- East reconstructed $x$-equilibrium vector $(\bm E^x)^{\mathrm{E}}_{j,k}$. -/
def reconEquilVec2DXE (j k : ℤ) : Fin 5 → ℝ :=
  equilVec2DX (reconE Θ dx (fun m n ↦ W m n 1) j k)
    (reconE Θ dx (cellEx2D g dx f vHalf Z W) j k) (reconE Θ dx (cellV2D W) j k)
    (reconMagFluxAE Θ dx dy (fun m n ↦ W m n 3) (fun m n ↦ W m n 4)
      (fun m n ↦ W m n 5) (fun m n ↦ W m n 6) j k) (reconE Θ dx (cellB2D W) j k)
/-- West reconstructed $x$-equilibrium vector $(\bm E^x)^{\mathrm{W}}_{j,k}$. -/
def reconEquilVec2DXW (j k : ℤ) : Fin 5 → ℝ :=
  equilVec2DX (reconW Θ dx (fun m n ↦ W m n 1) j k)
    (reconW Θ dx (cellEx2D g dx f vHalf Z W) j k) (reconW Θ dx (cellV2D W) j k)
    (reconMagFluxAW Θ dx dy (fun m n ↦ W m n 3) (fun m n ↦ W m n 4)
      (fun m n ↦ W m n 5) (fun m n ↦ W m n 6) j k) (reconW Θ dx (cellB2D W) j k)
/-- North reconstructed $y$-equilibrium vector $(\bm E^y)^{\mathrm{N}}_{j,k}$. -/
def reconEquilVec2DYN (j k : ℤ) : Fin 5 → ℝ :=
  equilVec2DY (reconN Θ dy (fun m n ↦ W m n 2) j k) (reconN Θ dy (cellU2D W) j k)
    (reconN Θ dy (cellEy2D g dy fHalf f uHalf Z W) j k) (reconN Θ dy (cellA2D W) j k)
    (reconMagFluxBN Θ dx dy (fun m n ↦ W m n 3) (fun m n ↦ W m n 4)
      (fun m n ↦ W m n 5) (fun m n ↦ W m n 6) j k)
/-- South reconstructed $y$-equilibrium vector $(\bm E^y)^{\mathrm{S}}_{j,k}$. -/
def reconEquilVec2DYS (j k : ℤ) : Fin 5 → ℝ :=
  equilVec2DY (reconS Θ dy (fun m n ↦ W m n 2) j k) (reconS Θ dy (cellU2D W) j k)
    (reconS Θ dy (cellEy2D g dy fHalf f uHalf Z W) j k) (reconS Θ dy (cellA2D W) j k)
    (reconMagFluxBS Θ dx dy (fun m n ↦ W m n 3) (fun m n ↦ W m n 4)
      (fun m n ↦ W m n 5) (fun m n ↦ W m n 6) j k)

theorem reconEquilVec2DXE_def (j k : ℤ) : reconEquilVec2DXE g Θ dx dy f vHalf Z W j k =
    equilVec2DX (reconE Θ dx (fun m n ↦ W m n 1) j k)
      (reconE Θ dx (cellEx2D g dx f vHalf Z W) j k) (reconE Θ dx (cellV2D W) j k)
      (reconMagFluxAE Θ dx dy (fun m n ↦ W m n 3) (fun m n ↦ W m n 4)
        (fun m n ↦ W m n 5) (fun m n ↦ W m n 6) j k) (reconE Θ dx (cellB2D W) j k) := by rfl
theorem reconEquilVec2DXW_def (j k : ℤ) : reconEquilVec2DXW g Θ dx dy f vHalf Z W j k =
    equilVec2DX (reconW Θ dx (fun m n ↦ W m n 1) j k)
      (reconW Θ dx (cellEx2D g dx f vHalf Z W) j k) (reconW Θ dx (cellV2D W) j k)
      (reconMagFluxAW Θ dx dy (fun m n ↦ W m n 3) (fun m n ↦ W m n 4)
        (fun m n ↦ W m n 5) (fun m n ↦ W m n 6) j k) (reconW Θ dx (cellB2D W) j k) := by rfl
theorem reconEquilVec2DYN_def (j k : ℤ) : reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k =
    equilVec2DY (reconN Θ dy (fun m n ↦ W m n 2) j k) (reconN Θ dy (cellU2D W) j k)
      (reconN Θ dy (cellEy2D g dy fHalf f uHalf Z W) j k) (reconN Θ dy (cellA2D W) j k)
      (reconMagFluxBN Θ dx dy (fun m n ↦ W m n 3) (fun m n ↦ W m n 4)
        (fun m n ↦ W m n 5) (fun m n ↦ W m n 6) j k) := by rfl
theorem reconEquilVec2DYS_def (j k : ℤ) : reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k =
    equilVec2DY (reconS Θ dy (fun m n ↦ W m n 2) j k) (reconS Θ dy (cellU2D W) j k)
      (reconS Θ dy (cellEy2D g dy fHalf f uHalf Z W) j k) (reconS Θ dy (cellA2D W) j k)
      (reconMagFluxBS Θ dx dy (fun m n ↦ W m n 3) (fun m n ↦ W m n 4)
        (fun m n ↦ W m n 5) (fun m n ↦ W m n 6) j k) := by rfl

/-- East reconstructed water depth $h^{\mathrm{E}}_{j,k}$ from the cubic equilibrium equation. -/
def depth2DE (j k : ℤ) : ℝ :=
  let E := reconEquilVec2DXE g Θ dx dy f vHalf Z W j k
  solveDepthCubic ((E 0) ^ 2 - (E 3) ^ 2) g (reconE Θ dx Z j k)
    (coriolisMidP2DX dx f (cellV2D W) j k) (E 1) (hBreve2DE Θ dx Z W j k)
/-- West reconstructed water depth $h^{\mathrm{W}}_{j,k}$ from the cubic equilibrium equation. -/
def depth2DW (j k : ℤ) : ℝ :=
  let E := reconEquilVec2DXW g Θ dx dy f vHalf Z W j k
  solveDepthCubic ((E 0) ^ 2 - (E 3) ^ 2) g (reconW Θ dx Z j k)
    (coriolisMidP2DX dx f (cellV2D W) (j - 1) k) (E 1) (hBreve2DW Θ dx Z W j k)
/-- North reconstructed water depth $h^{\mathrm{N}}_{j,k}$ from the cubic equilibrium equation. -/
def depth2DN (j k : ℤ) : ℝ :=
  let E := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k
  solveDepthCubic ((E 0) ^ 2 - (E 4) ^ 2) g (reconN Θ dy Z j k)
    (coriolisMidP2DY dy f (cellU2D W) j k) (E 2) (hBreve2DN Θ dy Z W j k)
/-- South reconstructed water depth $h^{\mathrm{S}}_{j,k}$ from the cubic equilibrium equation. -/
def depth2DS (j k : ℤ) : ℝ :=
  let E := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k
  solveDepthCubic ((E 0) ^ 2 - (E 4) ^ 2) g (reconS Θ dy Z j k)
    (coriolisMidP2DY dy f (cellU2D W) j (k - 1)) (E 2) (hBreve2DS Θ dy Z W j k)

theorem depth2DE_def (j k : ℤ) : depth2DE g Θ dx dy f vHalf Z W j k =
    let E := reconEquilVec2DXE g Θ dx dy f vHalf Z W j k
    solveDepthCubic ((E 0) ^ 2 - (E 3) ^ 2) g (reconE Θ dx Z j k)
      (coriolisMidP2DX dx f (cellV2D W) j k) (E 1) (hBreve2DE Θ dx Z W j k) := by rfl
theorem depth2DW_def (j k : ℤ) : depth2DW g Θ dx dy f vHalf Z W j k =
    let E := reconEquilVec2DXW g Θ dx dy f vHalf Z W j k
    solveDepthCubic ((E 0) ^ 2 - (E 3) ^ 2) g (reconW Θ dx Z j k)
      (coriolisMidP2DX dx f (cellV2D W) (j - 1) k) (E 1) (hBreve2DW Θ dx Z W j k) := by rfl
theorem depth2DN_def (j k : ℤ) : depth2DN g Θ dx dy fHalf f uHalf Z W j k =
    let E := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k
    solveDepthCubic ((E 0) ^ 2 - (E 4) ^ 2) g (reconN Θ dy Z j k)
      (coriolisMidP2DY dy f (cellU2D W) j k) (E 2) (hBreve2DN Θ dy Z W j k) := by rfl
theorem depth2DS_def (j k : ℤ) : depth2DS g Θ dx dy fHalf f uHalf Z W j k =
    let E := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k
    solveDepthCubic ((E 0) ^ 2 - (E 4) ^ 2) g (reconS Θ dy Z j k)
      (coriolisMidP2DY dy f (cellU2D W) j (k - 1)) (E 2) (hBreve2DS Θ dy Z W j k) := by rfl

/-- Modified East diffusion depth $\widehat h^{\,\mathrm{E}}_{j,k}$ using $Z_{j+1/2,k}$. -/
def hatDepth2DE (j k : ℤ) : ℝ :=
  let E := reconEquilVec2DXE g Θ dx dy f vHalf Z W j k
  solveDepthCubic ((E 0) ^ 2 - (E 3) ^ 2) g ((reconE Θ dx Z j k + reconW Θ dx Z (j + 1) k) / 2)
    (coriolisMidP2DX dx f (cellV2D W) j k) (E 1) (hBreve2DE Θ dx Z W j k)
/-- Modified West diffusion depth $\widehat h^{\,\mathrm{W}}_{j,k}$ using $Z_{j-1/2,k}$. -/
def hatDepth2DW (j k : ℤ) : ℝ :=
  let E := reconEquilVec2DXW g Θ dx dy f vHalf Z W j k
  solveDepthCubic ((E 0) ^ 2 - (E 3) ^ 2) g ((reconE Θ dx Z (j - 1) k + reconW Θ dx Z j k) / 2)
    (coriolisMidP2DX dx f (cellV2D W) (j - 1) k) (E 1) (hBreve2DW Θ dx Z W j k)
/-- Modified North diffusion depth $\widehat h^{\,\mathrm{N}}_{j,k}$ using $Z_{j,k+1/2}$. -/
def hatDepth2DN (j k : ℤ) : ℝ :=
  let E := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k
  solveDepthCubic ((E 0) ^ 2 - (E 4) ^ 2) g ((reconN Θ dy Z j k + reconS Θ dy Z j (k + 1)) / 2)
    (coriolisMidP2DY dy f (cellU2D W) j k) (E 2) (hBreve2DN Θ dy Z W j k)
/-- Modified South diffusion depth $\widehat h^{\,\mathrm{S}}_{j,k}$ using $Z_{j,k-1/2}$. -/
def hatDepth2DS (j k : ℤ) : ℝ :=
  let E := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k
  solveDepthCubic ((E 0) ^ 2 - (E 4) ^ 2) g ((reconN Θ dy Z j (k - 1) + reconS Θ dy Z j k) / 2)
    (coriolisMidP2DY dy f (cellU2D W) j (k - 1)) (E 2) (hBreve2DS Θ dy Z W j k)

theorem hatDepth2DE_def (j k : ℤ) : hatDepth2DE g Θ dx dy f vHalf Z W j k =
    let E := reconEquilVec2DXE g Θ dx dy f vHalf Z W j k
    solveDepthCubic ((E 0) ^ 2 - (E 3) ^ 2) g ((reconE Θ dx Z j k + reconW Θ dx Z (j + 1) k) / 2)
      (coriolisMidP2DX dx f (cellV2D W) j k) (E 1) (hBreve2DE Θ dx Z W j k) := by rfl
theorem hatDepth2DW_def (j k : ℤ) : hatDepth2DW g Θ dx dy f vHalf Z W j k =
    let E := reconEquilVec2DXW g Θ dx dy f vHalf Z W j k
    solveDepthCubic ((E 0) ^ 2 - (E 3) ^ 2) g ((reconE Θ dx Z (j - 1) k + reconW Θ dx Z j k) / 2)
      (coriolisMidP2DX dx f (cellV2D W) (j - 1) k) (E 1) (hBreve2DW Θ dx Z W j k) := by rfl
theorem hatDepth2DN_def (j k : ℤ) : hatDepth2DN g Θ dx dy fHalf f uHalf Z W j k =
    let E := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k
    solveDepthCubic ((E 0) ^ 2 - (E 4) ^ 2) g ((reconN Θ dy Z j k + reconS Θ dy Z j (k + 1)) / 2)
      (coriolisMidP2DY dy f (cellU2D W) j k) (E 2) (hBreve2DN Θ dy Z W j k) := by rfl
theorem hatDepth2DS_def (j k : ℤ) : hatDepth2DS g Θ dx dy fHalf f uHalf Z W j k =
    let E := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k
    solveDepthCubic ((E 0) ^ 2 - (E 4) ^ 2) g ((reconN Θ dy Z j (k - 1) + reconS Θ dy Z j k) / 2)
      (coriolisMidP2DY dy f (cellU2D W) j (k - 1)) (E 2) (hBreve2DS Θ dy Z W j k) := by rfl

/-- Coincidence $\widehat h^{\,\mathrm{E}}_{j,k} = h^{\mathrm{E}}_{j,k}$ and
$\widehat h^{\,\mathrm{W}}_{j+1,k} = h^{\mathrm{W}}_{j+1,k}$ when $Z^{\mathrm{E}}_{j,k} =
Z^{\mathrm{W}}_{j+1,k}$. -/
theorem hatDepth2DE_and_W_eq_of_reconZ_eq (j k : ℤ)
    (hZ : reconE Θ dx Z j k = reconW Θ dx Z (j + 1) k) :
    hatDepth2DE g Θ dx dy f vHalf Z W j k = depth2DE g Θ dx dy f vHalf Z W j k ∧
      hatDepth2DW g Θ dx dy f vHalf Z W (j + 1) k = depth2DW g Θ dx dy f vHalf Z W (j + 1) k := by
  refine ⟨by dsimp only [hatDepth2DE, depth2DE]; rw [← hZ, add_self_div_two],
    by dsimp only [hatDepth2DW, depth2DW]; rw [show j + 1 - 1 = j by omega, hZ, add_self_div_two]⟩

/-- Coincidence $\widehat h^{\,\mathrm{N}}_{j,k} = h^{\mathrm{N}}_{j,k}$ and
$\widehat h^{\,\mathrm{S}}_{j,k+1} = h^{\mathrm{S}}_{j,k+1}$ when $Z^{\mathrm{N}}_{j,k} =
Z^{\mathrm{S}}_{j,k+1}$. -/
theorem hatDepth2DN_and_S_eq_of_reconZ_eq (j k : ℤ)
    (hZ : reconN Θ dy Z j k = reconS Θ dy Z j (k + 1)) :
    hatDepth2DN g Θ dx dy fHalf f uHalf Z W j k = depth2DN g Θ dx dy fHalf f uHalf Z W j k ∧
      hatDepth2DS g Θ dx dy fHalf f uHalf Z W j (k + 1) =
        depth2DS g Θ dx dy fHalf f uHalf Z W j (k + 1) := by
  refine ⟨by dsimp only [hatDepth2DN, depth2DN]; rw [← hZ, add_self_div_two],
    by dsimp only [hatDepth2DS, depth2DS]; rw [show k + 1 - 1 = k by omega, hZ, add_self_div_two]⟩

/-- East reconstructed conservative vector $\bm U^{\mathrm{E}}_{j,k}$. -/
def stateU2DE (j k : ℤ) : Fin 5 → ℝ :=
  let E := reconEquilVec2DXE g Θ dx dy f vHalf Z W j k
  let h := depth2DE g Θ dx dy f vHalf Z W j k
  vec5 h (E 0) (h * E 2) (E 3) (h * E 4)
/-- West reconstructed conservative vector $\bm U^{\mathrm{W}}_{j,k}$. -/
def stateU2DW (j k : ℤ) : Fin 5 → ℝ :=
  let E := reconEquilVec2DXW g Θ dx dy f vHalf Z W j k
  let h := depth2DW g Θ dx dy f vHalf Z W j k
  vec5 h (E 0) (h * E 2) (E 3) (h * E 4)
/-- North reconstructed conservative vector $\bm U^{\mathrm{N}}_{j,k}$. -/
def stateU2DN (j k : ℤ) : Fin 5 → ℝ :=
  let E := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k
  let h := depth2DN g Θ dx dy fHalf f uHalf Z W j k
  vec5 h (h * E 1) (E 0) (h * E 3) (E 4)
/-- South reconstructed conservative vector $\bm U^{\mathrm{S}}_{j,k}$. -/
def stateU2DS (j k : ℤ) : Fin 5 → ℝ :=
  let E := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k
  let h := depth2DS g Θ dx dy fHalf f uHalf Z W j k
  vec5 h (h * E 1) (E 0) (h * E 3) (E 4)

theorem stateU2DE_def (j k : ℤ) : stateU2DE g Θ dx dy f vHalf Z W j k =
    let E := reconEquilVec2DXE g Θ dx dy f vHalf Z W j k
    let h := depth2DE g Θ dx dy f vHalf Z W j k
    vec5 h (E 0) (h * E 2) (E 3) (h * E 4) := by rfl
theorem stateU2DW_def (j k : ℤ) : stateU2DW g Θ dx dy f vHalf Z W j k =
    let E := reconEquilVec2DXW g Θ dx dy f vHalf Z W j k
    let h := depth2DW g Θ dx dy f vHalf Z W j k
    vec5 h (E 0) (h * E 2) (E 3) (h * E 4) := by rfl
theorem stateU2DN_def (j k : ℤ) : stateU2DN g Θ dx dy fHalf f uHalf Z W j k =
    let E := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k
    let h := depth2DN g Θ dx dy fHalf f uHalf Z W j k
    vec5 h (h * E 1) (E 0) (h * E 3) (E 4) := by rfl
theorem stateU2DS_def (j k : ℤ) : stateU2DS g Θ dx dy fHalf f uHalf Z W j k =
    let E := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k
    let h := depth2DS g Θ dx dy fHalf f uHalf Z W j k
    vec5 h (h * E 1) (E 0) (h * E 3) (E 4) := by rfl

/-- East reconstructed 7-component augmented state $\bm W^{\mathrm{E}}_{j,k}$. -/
def stateW2DE (j k : ℤ) : Fin 7 → ℝ :=
  augState2D (stateU2DE g Θ dx dy f vHalf Z W j k)
    (reconE Θ dx (fun m n ↦ W m n 5) j k) (reconE Θ dx (fun m n ↦ W m n 6) j k)
/-- West reconstructed 7-component augmented state $\bm W^{\mathrm{W}}_{j,k}$. -/
def stateW2DW (j k : ℤ) : Fin 7 → ℝ :=
  augState2D (stateU2DW g Θ dx dy f vHalf Z W j k)
    (reconW Θ dx (fun m n ↦ W m n 5) j k) (reconW Θ dx (fun m n ↦ W m n 6) j k)
/-- North reconstructed 7-component augmented state $\bm W^{\mathrm{N}}_{j,k}$. -/
def stateW2DN (j k : ℤ) : Fin 7 → ℝ :=
  augState2D (stateU2DN g Θ dx dy fHalf f uHalf Z W j k)
    (reconN Θ dy (fun m n ↦ W m n 5) j k) (reconN Θ dy (fun m n ↦ W m n 6) j k)
/-- South reconstructed 7-component augmented state $\bm W^{\mathrm{S}}_{j,k}$. -/
def stateW2DS (j k : ℤ) : Fin 7 → ℝ :=
  augState2D (stateU2DS g Θ dx dy fHalf f uHalf Z W j k)
    (reconS Θ dy (fun m n ↦ W m n 5) j k) (reconS Θ dy (fun m n ↦ W m n 6) j k)

/-- Modified East diffusion state $\widehat{\bm W}^{\,\mathrm{E}}_{j,k}$. -/
def hatStateW2DE (j k : ℤ) : Fin 7 → ℝ :=
  let E := reconEquilVec2DXE g Θ dx dy f vHalf Z W j k
  let h := hatDepth2DE g Θ dx dy f vHalf Z W j k
  augState2D (vec5 h (E 0) (h * E 2) (E 3) (h * E 4))
    (reconE Θ dx (fun m n ↦ W m n 5) j k) (reconE Θ dx (fun m n ↦ W m n 6) j k)
/-- Modified West diffusion state $\widehat{\bm W}^{\,\mathrm{W}}_{j,k}$. -/
def hatStateW2DW (j k : ℤ) : Fin 7 → ℝ :=
  let E := reconEquilVec2DXW g Θ dx dy f vHalf Z W j k
  let h := hatDepth2DW g Θ dx dy f vHalf Z W j k
  augState2D (vec5 h (E 0) (h * E 2) (E 3) (h * E 4))
    (reconW Θ dx (fun m n ↦ W m n 5) j k) (reconW Θ dx (fun m n ↦ W m n 6) j k)
/-- Modified North diffusion state $\widehat{\bm W}^{\,\mathrm{N}}_{j,k}$. -/
def hatStateW2DN (j k : ℤ) : Fin 7 → ℝ :=
  let E := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k
  let h := hatDepth2DN g Θ dx dy fHalf f uHalf Z W j k
  augState2D (vec5 h (h * E 1) (E 0) (h * E 3) (E 4))
    (reconN Θ dy (fun m n ↦ W m n 5) j k) (reconN Θ dy (fun m n ↦ W m n 6) j k)
/-- Modified South diffusion state $\widehat{\bm W}^{\,\mathrm{S}}_{j,k}$. -/
def hatStateW2DS (j k : ℤ) : Fin 7 → ℝ :=
  let E := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k
  let h := hatDepth2DS g Θ dx dy fHalf f uHalf Z W j k
  augState2D (vec5 h (h * E 1) (E 0) (h * E 3) (E 4))
    (reconS Θ dy (fun m n ↦ W m n 5) j k) (reconS Θ dy (fun m n ↦ W m n 6) j k)

theorem hatStateW2DE_def (j k : ℤ) : hatStateW2DE g Θ dx dy f vHalf Z W j k =
    let E := reconEquilVec2DXE g Θ dx dy f vHalf Z W j k
    let h := hatDepth2DE g Θ dx dy f vHalf Z W j k
    augState2D (vec5 h (E 0) (h * E 2) (E 3) (h * E 4))
      (reconE Θ dx (fun m n ↦ W m n 5) j k) (reconE Θ dx (fun m n ↦ W m n 6) j k) := by rfl
theorem hatStateW2DW_def (j k : ℤ) : hatStateW2DW g Θ dx dy f vHalf Z W j k =
    let E := reconEquilVec2DXW g Θ dx dy f vHalf Z W j k
    let h := hatDepth2DW g Θ dx dy f vHalf Z W j k
    augState2D (vec5 h (E 0) (h * E 2) (E 3) (h * E 4))
      (reconW Θ dx (fun m n ↦ W m n 5) j k) (reconW Θ dx (fun m n ↦ W m n 6) j k) := by rfl
theorem hatStateW2DN_def (j k : ℤ) : hatStateW2DN g Θ dx dy fHalf f uHalf Z W j k =
    let E := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k
    let h := hatDepth2DN g Θ dx dy fHalf f uHalf Z W j k
    augState2D (vec5 h (h * E 1) (E 0) (h * E 3) (E 4))
      (reconN Θ dy (fun m n ↦ W m n 5) j k) (reconN Θ dy (fun m n ↦ W m n 6) j k) := by rfl
theorem hatStateW2DS_def (j k : ℤ) : hatStateW2DS g Θ dx dy fHalf f uHalf Z W j k =
    let E := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k
    let h := hatDepth2DS g Θ dx dy fHalf f uHalf Z W j k
    augState2D (vec5 h (h * E 1) (E 0) (h * E 3) (E 4))
      (reconS Θ dy (fun m n ↦ W m n 5) j k) (reconS Θ dy (fun m n ↦ W m n 6) j k) := by rfl
end Reconstruction2D

/-! ### 3. 2-D Global Flux Quadratures and Semi-Discrete WB PCCU Operator -/

/-- Cell-interior $x$-directional path-conservative quadrature $\bm Q^x_{j,k}$. -/
def cellQuadQ2DX (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) : Fin 5 → ℝ :=
  flux2DX g (UE j k) - flux2DX g (UW j k) -
    (1 / 2 : ℝ) • ((equilMatrix2DX (UE j k) + equilMatrix2DX (UW j k)).mulVec (ExE j k - ExW j k))
/-- Cell-interior $y$-directional path-conservative quadrature $\bm Q^y_{j,k}$. -/
def cellQuadQ2DY (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) : Fin 5 → ℝ :=
  flux2DY g (UN j k) - flux2DY g (US j k) -
    (1 / 2 : ℝ) • ((equilMatrix2DY (UN j k) + equilMatrix2DY (US j k)).mulVec (EyN j k - EyS j k))
/-- Vertical-interface $x$-directional path-conservative jump quadrature
$\bm Q^x_{\Psi,j+1/2,k}$. -/
def interfaceJumpQ2DX (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) : Fin 5 → ℝ :=
  flux2DX g (UW (j + 1) k) - flux2DX g (UE j k) -
    (1 / 2 : ℝ) • ((equilMatrix2DX (UW (j + 1) k) + equilMatrix2DX (UE j k)).mulVec
      (ExW (j + 1) k - ExE j k))
/-- Horizontal-interface $y$-directional jump quadrature $\bm Q^y_{\Psi,j,k+1/2}$. -/
def interfaceJumpQ2DY (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) : Fin 5 → ℝ :=
  flux2DY g (US j (k + 1)) - flux2DY g (UN j k) -
    (1 / 2 : ℝ) • ((equilMatrix2DY (US j (k + 1)) + equilMatrix2DY (UN j k)).mulVec
      (EyS j (k + 1) - EyN j k))

theorem cellQuadQ2DX_def (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    cellQuadQ2DX g UE UW ExE ExW j k = flux2DX g (UE j k) - flux2DX g (UW j k) -
      (1 / 2 : ℝ) • ((equilMatrix2DX (UE j k) + equilMatrix2DX (UW j k)).mulVec
        (ExE j k - ExW j k)) := by rfl
theorem cellQuadQ2DY_def (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    cellQuadQ2DY g UN US EyN EyS j k = flux2DY g (UN j k) - flux2DY g (US j k) -
      (1 / 2 : ℝ) • ((equilMatrix2DY (UN j k) + equilMatrix2DY (US j k)).mulVec
        (EyN j k - EyS j k)) := by rfl
theorem interfaceJumpQ2DX_def (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    interfaceJumpQ2DX g UE UW ExE ExW j k = flux2DX g (UW (j + 1) k) - flux2DX g (UE j k) -
      (1 / 2 : ℝ) • ((equilMatrix2DX (UW (j + 1) k) + equilMatrix2DX (UE j k)).mulVec
        (ExW (j + 1) k - ExE j k)) := by rfl
theorem interfaceJumpQ2DY_def (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    interfaceJumpQ2DY g UN US EyN EyS j k = flux2DY g (US j (k + 1)) - flux2DY g (UN j k) -
      (1 / 2 : ℝ) • ((equilMatrix2DY (US j (k + 1)) + equilMatrix2DY (UN j k)).mulVec
        (EyS j (k + 1) - EyN j k)) := by rfl

/-- Cumulative East $x$-directional global integral $(\bm R^x)^{\mathrm{E}}_{j,k}$. -/
def discreteR2DE (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) (i : Fin 5) : ℝ :=
  intPrefixSum2D
    (fun m ↦ interfaceJumpQ2DX g UE UW ExE ExW (m - 1) k i + cellQuadQ2DX g UE UW ExE ExW m k i) j
/-- Cumulative West $x$-directional global integral $(\bm R^x)^{\mathrm{W}}_{j,k}$. -/
def discreteR2DW (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) (i : Fin 5) : ℝ :=
  discreteR2DE g UE UW ExE ExW (j - 1) k i + interfaceJumpQ2DX g UE UW ExE ExW (j - 1) k i
@[simp, grind =] theorem discreteR2DE_zero (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (k : ℤ) :
    discreteR2DE g UE UW ExE ExW 0 k = 0 := by ext i; rfl
/-- Recursive cell and interface relations for `discreteR2DE` and `discreteR2DW`. -/
theorem discreteR2DX_steps (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    discreteR2DE g UE UW ExE ExW j k =
      discreteR2DW g UE UW ExE ExW j k + cellQuadQ2DX g UE UW ExE ExW j k ∧
    discreteR2DW g UE UW ExE ExW (j + 1) k =
      discreteR2DE g UE UW ExE ExW j k + interfaceJumpQ2DX g UE UW ExE ExW j k :=
  ⟨by ext i; simp only [discreteR2DE, discreteR2DW, Pi.add_apply]
      rw [intPrefixSum2D_step _ j]; ring,
   by ext i; simp only [discreteR2DW, Pi.add_apply, show j + 1 - 1 = j by omega]⟩

/-- Cumulative North $y$-directional global integral $(\bm R^y)^{\mathrm{N}}_{j,k}$. -/
def discreteR2DN (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) (i : Fin 5) : ℝ :=
  intPrefixSum2D
    (fun m ↦ interfaceJumpQ2DY g UN US EyN EyS j (m - 1) i + cellQuadQ2DY g UN US EyN EyS j m i) k
/-- Cumulative South $y$-directional global integral $(\bm R^y)^{\mathrm{S}}_{j,k}$. -/
def discreteR2DS (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) (i : Fin 5) : ℝ :=
  discreteR2DN g UN US EyN EyS j (k - 1) i + interfaceJumpQ2DY g UN US EyN EyS j (k - 1) i
@[simp, grind =] theorem discreteR2DN_zero (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j : ℤ) :
    discreteR2DN g UN US EyN EyS j 0 = 0 := by ext i; rfl
/-- Recursive cell and interface relations for `discreteR2DN` and `discreteR2DS`. -/
theorem discreteR2DY_steps (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    discreteR2DN g UN US EyN EyS j k =
      discreteR2DS g UN US EyN EyS j k + cellQuadQ2DY g UN US EyN EyS j k ∧
    discreteR2DS g UN US EyN EyS j (k + 1) =
      discreteR2DN g UN US EyN EyS j k + interfaceJumpQ2DY g UN US EyN EyS j k :=
  ⟨by ext i; simp only [discreteR2DN, discreteR2DS, Pi.add_apply]
      rw [intPrefixSum2D_step _ k]; ring,
   by ext i; simp only [discreteR2DS, Pi.add_apply, show k + 1 - 1 = k by omega]⟩

/-- Discrete East globalized flux $(\bm K^x)^{\mathrm{E}}_{j,k}$. -/
def discreteK2DE (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) : Fin 5 → ℝ :=
  flux2DX g (UE j k) - discreteR2DE g UE UW ExE ExW j k
/-- Discrete West globalized flux $(\bm K^x)^{\mathrm{W}}_{j,k}$. -/
def discreteK2DW (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) : Fin 5 → ℝ :=
  flux2DX g (UW j k) - discreteR2DW g UE UW ExE ExW j k
/-- Discrete North globalized flux $(\bm K^y)^{\mathrm{N}}_{j,k}$. -/
def discreteK2DN (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) : Fin 5 → ℝ :=
  flux2DY g (UN j k) - discreteR2DN g UN US EyN EyS j k
/-- Discrete South globalized flux $(\bm K^y)^{\mathrm{S}}_{j,k}$. -/
def discreteK2DS (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) : Fin 5 → ℝ :=
  flux2DY g (US j k) - discreteR2DS g UN US EyN EyS j k

theorem discreteK2DE_def (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    discreteK2DE g UE UW ExE ExW j k = flux2DX g (UE j k) - discreteR2DE g UE UW ExE ExW j k := by
  rfl
theorem discreteK2DW_def (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    discreteK2DW g UE UW ExE ExW j k = flux2DX g (UW j k) - discreteR2DW g UE UW ExE ExW j k := by
  rfl
theorem discreteK2DN_def (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    discreteK2DN g UN US EyN EyS j k = flux2DY g (UN j k) - discreteR2DN g UN US EyN EyS j k := by
  rfl
theorem discreteK2DS_def (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    discreteK2DS g UN US EyN EyS j k = flux2DY g (US j k) - discreteR2DS g UN US EyN EyS j k := by
  rfl

section SemiDiscrete2D
variable (g Θ dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ) (Z : ℤ → ℤ → ℝ) (W : ℤ → ℤ → Fin 7 → ℝ)

/-- Local right-going $x$-directional wave speed $s^+_{j+1/2,k}$. -/
def waveSpeed2DXPlus (j k : ℤ) : ℝ :=
  let UE := stateU2DE g Θ dx dy f vHalf Z W j k; let UW := stateU2DW g Θ dx dy f vHalf Z W (j + 1) k
  localSpeedPlus g (UE 0) (velU UE) (magA UE) (UW 0) (velU UW) (magA UW)
/-- Local left-going $x$-directional wave speed $s^-_{j+1/2,k}$. -/
def waveSpeed2DXMinus (j k : ℤ) : ℝ :=
  let UE := stateU2DE g Θ dx dy f vHalf Z W j k; let UW := stateU2DW g Θ dx dy f vHalf Z W (j + 1) k
  localSpeedMinus g (UE 0) (velU UE) (magA UE) (UW 0) (velU UW) (magA UW)
/-- Local north-going $y$-directional wave speed $s^+_{j,k+1/2}$. -/
def waveSpeed2DYPlus (j k : ℤ) : ℝ :=
  let UN := stateU2DN g Θ dx dy fHalf f uHalf Z W j k
  let US := stateU2DS g Θ dx dy fHalf f uHalf Z W j (k + 1)
  localSpeedPlus g (UN 0) (velV UN) (magB UN) (US 0) (velV US) (magB US)
/-- Local south-going $y$-directional wave speed $s^-_{j,k+1/2}$. -/
def waveSpeed2DYMinus (j k : ℤ) : ℝ :=
  let UN := stateU2DN g Θ dx dy fHalf f uHalf Z W j k
  let US := stateU2DS g Θ dx dy fHalf f uHalf Z W j (k + 1)
  localSpeedMinus g (UN 0) (velV UN) (magB UN) (US 0) (velV US) (magB US)

theorem waveSpeed2DXPlus_def (j k : ℤ) : waveSpeed2DXPlus g Θ dx dy f vHalf Z W j k =
    let UE := stateU2DE g Θ dx dy f vHalf Z W j k
    let UW := stateU2DW g Θ dx dy f vHalf Z W (j + 1) k
    localSpeedPlus g (UE 0) (velU UE) (magA UE) (UW 0) (velU UW) (magA UW) := by rfl
theorem waveSpeed2DXMinus_def (j k : ℤ) : waveSpeed2DXMinus g Θ dx dy f vHalf Z W j k =
    let UE := stateU2DE g Θ dx dy f vHalf Z W j k
    let UW := stateU2DW g Θ dx dy f vHalf Z W (j + 1) k
    localSpeedMinus g (UE 0) (velU UE) (magA UE) (UW 0) (velU UW) (magA UW) := by rfl
theorem waveSpeed2DYPlus_def (j k : ℤ) : waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z W j k =
    let UN := stateU2DN g Θ dx dy fHalf f uHalf Z W j k
    let US := stateU2DS g Θ dx dy fHalf f uHalf Z W j (k + 1)
    localSpeedPlus g (UN 0) (velV UN) (magB UN) (US 0) (velV US) (magB US) := by rfl
theorem waveSpeed2DYMinus_def (j k : ℤ) : waveSpeed2DYMinus g Θ dx dy fHalf f uHalf Z W j k =
    let UN := stateU2DN g Θ dx dy fHalf f uHalf Z W j k
    let US := stateU2DS g Θ dx dy fHalf f uHalf Z W j (k + 1)
    localSpeedMinus g (UN 0) (velV UN) (magB UN) (US 0) (velV US) (magB US) := by rfl

/-- WB PCCU numerical flux $\bm{\mathcal{H}}^x_{j+1/2,k}$ across vertical interface $x_{j+1/2}$. -/
def pccuFlux2DX (j k : ℤ) : Fin 7 → ℝ :=
  let UE := stateU2DE g Θ dx dy f vHalf Z W; let UW := stateU2DW g Θ dx dy f vHalf Z W
  let ExE := reconEquilVec2DXE g Θ dx dy f vHalf Z W
  let ExW := reconEquilVec2DXW g Θ dx dy f vHalf Z W
  let HE := augFlux2DX (discreteK2DE g UE UW ExE ExW j k) (velU (UE j k)) (UE j k 4)
    (velSlopeUy2DEW Θ dy W j k) (reconE Θ dx (fun m n ↦ W m n 5) j k)
    (reconE Θ dx (fun m n ↦ W m n 6) j k)
  let HW := augFlux2DX (discreteK2DW g UE UW ExE ExW (j + 1) k) (velU (UW (j + 1) k))
    (UW (j + 1) k 4) (velSlopeUy2DEW Θ dy W (j + 1) k)
    (reconW Θ dx (fun m n ↦ W m n 5) (j + 1) k) (reconW Θ dx (fun m n ↦ W m n 6) (j + 1) k)
  wbPccuFlux (waveSpeed2DXPlus g Θ dx dy f vHalf Z W j k)
    (waveSpeed2DXMinus g Θ dx dy f vHalf Z W j k) HE HW
    (hatStateW2DE g Θ dx dy f vHalf Z W j k) (hatStateW2DW g Θ dx dy f vHalf Z W (j + 1) k)

/-- WB PCCU numerical flux $\bm{\mathcal{H}}^y_{j,k+1/2}$ across horizontal interface
$y_{k+1/2}$. -/
def pccuFlux2DY (j k : ℤ) : Fin 7 → ℝ :=
  let UN := stateU2DN g Θ dx dy fHalf f uHalf Z W; let US := stateU2DS g Θ dx dy fHalf f uHalf Z W
  let EyN := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W
  let EyS := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W
  let HN := augFlux2DY (discreteK2DN g UN US EyN EyS j k) (velV (UN j k)) (UN j k 3)
    (velSlopeVx2DNS Θ dx W j k) (reconN Θ dy (fun m n ↦ W m n 5) j k)
    (reconN Θ dy (fun m n ↦ W m n 6) j k)
  let HS := augFlux2DY (discreteK2DS g UN US EyN EyS j (k + 1)) (velV (US j (k + 1)))
    (US j (k + 1) 3) (velSlopeVx2DNS Θ dx W j (k + 1))
    (reconS Θ dy (fun m n ↦ W m n 5) j (k + 1)) (reconS Θ dy (fun m n ↦ W m n 6) j (k + 1))
  wbPccuFlux (waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z W j k)
    (waveSpeed2DYMinus g Θ dx dy fHalf f uHalf Z W j k) HN HS
    (hatStateW2DN g Θ dx dy fHalf f uHalf Z W j k)
    (hatStateW2DS g Θ dx dy fHalf f uHalf Z W j (k + 1))

/-- Semi-discrete 2-D WB PCCU right-hand side operator on `W : ℤ → ℤ → Fin 7 → ℝ`. -/
def semiDiscreteRHS2D (j k : ℤ) (i : Fin 7) : ℝ :=
  -(pccuFlux2DX g Θ dx dy f vHalf Z W j k i - pccuFlux2DX g Θ dx dy f vHalf Z W (j - 1) k i) / dx -
    (pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j k i -
      pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j (k - 1) i) / dy

theorem pccuFlux2DX_def (j k : ℤ) : pccuFlux2DX g Θ dx dy f vHalf Z W j k =
    let UE := stateU2DE g Θ dx dy f vHalf Z W; let UW := stateU2DW g Θ dx dy f vHalf Z W
    let ExE := reconEquilVec2DXE g Θ dx dy f vHalf Z W
    let ExW := reconEquilVec2DXW g Θ dx dy f vHalf Z W
    let HE := augFlux2DX (discreteK2DE g UE UW ExE ExW j k) (velU (UE j k)) (UE j k 4)
      (velSlopeUy2DEW Θ dy W j k) (reconE Θ dx (fun m n ↦ W m n 5) j k)
      (reconE Θ dx (fun m n ↦ W m n 6) j k)
    let HW := augFlux2DX (discreteK2DW g UE UW ExE ExW (j + 1) k) (velU (UW (j + 1) k))
      (UW (j + 1) k 4) (velSlopeUy2DEW Θ dy W (j + 1) k)
      (reconW Θ dx (fun m n ↦ W m n 5) (j + 1) k) (reconW Θ dx (fun m n ↦ W m n 6) (j + 1) k)
    wbPccuFlux (waveSpeed2DXPlus g Θ dx dy f vHalf Z W j k)
      (waveSpeed2DXMinus g Θ dx dy f vHalf Z W j k) HE HW
      (hatStateW2DE g Θ dx dy f vHalf Z W j k) (hatStateW2DW g Θ dx dy f vHalf Z W (j + 1) k) := by
  rfl
theorem pccuFlux2DY_def (j k : ℤ) : pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j k =
    let UN := stateU2DN g Θ dx dy fHalf f uHalf Z W
    let US := stateU2DS g Θ dx dy fHalf f uHalf Z W
    let EyN := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W
    let EyS := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W
    let HN := augFlux2DY (discreteK2DN g UN US EyN EyS j k) (velV (UN j k)) (UN j k 3)
      (velSlopeVx2DNS Θ dx W j k) (reconN Θ dy (fun m n ↦ W m n 5) j k)
      (reconN Θ dy (fun m n ↦ W m n 6) j k)
    let HS := augFlux2DY (discreteK2DS g UN US EyN EyS j (k + 1)) (velV (US j (k + 1)))
      (US j (k + 1) 3) (velSlopeVx2DNS Θ dx W j (k + 1))
      (reconS Θ dy (fun m n ↦ W m n 5) j (k + 1)) (reconS Θ dy (fun m n ↦ W m n 6) j (k + 1))
    wbPccuFlux (waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z W j k)
      (waveSpeed2DYMinus g Θ dx dy fHalf f uHalf Z W j k) HN HS
      (hatStateW2DN g Θ dx dy fHalf f uHalf Z W j k)
      (hatStateW2DS g Θ dx dy fHalf f uHalf Z W j (k + 1)) := by rfl
theorem semiDiscreteRHS2D_def (j k : ℤ) (i : Fin 7) :
    semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k i =
      -(pccuFlux2DX g Θ dx dy f vHalf Z W j k i -
          pccuFlux2DX g Θ dx dy f vHalf Z W (j - 1) k i) / dx -
        (pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j k i -
          pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j (k - 1) i) / dy := by rfl
end SemiDiscrete2D

/-! ### 4. Local Divergence-Free Preservation (Instantaneous and SSP RK3) -/

/-- Decomposition of `(pccuFlux2DX ... 5) + (pccuFlux2DX ... 6)` in terms of reconstructed
`A + B`. -/
theorem pccuFlux2DX_five_add_six (g Θ dx dy : ℝ) (f vHalf : ℤ → ℝ) (Z : ℤ → ℤ → ℝ)
    (W : ℤ → ℤ → Fin 7 → ℝ) (j k : ℤ) :
    pccuFlux2DX g Θ dx dy f vHalf Z W j k 5 + pccuFlux2DX g Θ dx dy f vHalf Z W j k 6 =
      let sP := waveSpeed2DXPlus g Θ dx dy f vHalf Z W j k
      let sM := waveSpeed2DXMinus g Θ dx dy f vHalf Z W j k
      let dE := reconE Θ dx (fun m n ↦ W m n 5) j k + reconE Θ dx (fun m n ↦ W m n 6) j k
      let dW := reconW Θ dx (fun m n ↦ W m n 5) (j + 1) k +
        reconW Θ dx (fun m n ↦ W m n 6) (j + 1) k
      (sP * (velU (stateU2DE g Θ dx dy f vHalf Z W j k) * dE) -
        sM * (velU (stateU2DW g Θ dx dy f vHalf Z W (j + 1) k) * dW)) / (sP - sM) +
        sP * sM / (sP - sM) * (dW - dE) := by
  dsimp only [pccuFlux2DX, hatStateW2DE, hatStateW2DW]
  simp only [wbPccuFlux_apply, augFlux2DX_five, augFlux2DX_six, augState2D_five, augState2D_six]
  ring

/-- Decomposition of `(pccuFlux2DY ... 5) + (pccuFlux2DY ... 6)` in terms of reconstructed
`A + B`. -/
theorem pccuFlux2DY_five_add_six (g Θ dx dy fHalf : ℝ) (f uHalf : ℤ → ℝ) (Z : ℤ → ℤ → ℝ)
    (W : ℤ → ℤ → Fin 7 → ℝ) (j k : ℤ) :
    pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j k 5 +
        pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j k 6 =
      let sP := waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z W j k
      let sM := waveSpeed2DYMinus g Θ dx dy fHalf f uHalf Z W j k
      let dN := reconN Θ dy (fun m n ↦ W m n 5) j k + reconN Θ dy (fun m n ↦ W m n 6) j k
      let dS := reconS Θ dy (fun m n ↦ W m n 5) j (k + 1) +
        reconS Θ dy (fun m n ↦ W m n 6) j (k + 1)
      (sP * (velV (stateU2DN g Θ dx dy fHalf f uHalf Z W j k) * dN) -
        sM * (velV (stateU2DS g Θ dx dy fHalf f uHalf Z W j (k + 1)) * dS)) / (sP - sM) +
        sP * sM / (sP - sM) * (dS - dN) := by
  dsimp only [pccuFlux2DY, hatStateW2DN, hatStateW2DS]
  simp only [wbPccuFlux_apply, augFlux2DY_five, augFlux2DY_six, augState2D_five, augState2D_six]
  ring

/-- Instantaneous preservation of $\bar A_{j,k} + \bar B_{j,k} = 0$ by `semiDiscreteRHS2D`. -/
theorem semiDiscreteRHS2D_five_add_six_eq_zero (g Θ dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ)
    (Z : ℤ → ℤ → ℝ) (W : ℤ → ℤ → Fin 7 → ℝ) (hdiv : ∀ j k, W j k 5 + W j k 6 = 0) (j k : ℤ) :
    semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k 5 +
      semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k 6 = 0 := by
  have hneg : (fun m n ↦ W m n 6) = fun m n ↦ -W m n 5 :=
    funext fun m ↦ funext fun n ↦ by linarith [hdiv m n]
  have hx (m n : ℤ) :
      pccuFlux2DX g Θ dx dy f vHalf Z W m n 5 + pccuFlux2DX g Θ dx dy f vHalf Z W m n 6 = 0 := by
    rw [pccuFlux2DX_five_add_six]; dsimp only
    rw [hneg, reconE_neg, reconW_neg]; ring
  have hy (m n : ℤ) : pccuFlux2DY g Θ dx dy fHalf f uHalf Z W m n 5 +
      pccuFlux2DY g Θ dx dy fHalf f uHalf Z W m n 6 = 0 := by
    rw [pccuFlux2DY_five_add_six]; dsimp only
    rw [hneg, reconN_neg, reconS_neg]; ring
  dsimp only [semiDiscreteRHS2D]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination -(hx j k - hx (j - 1) k) * dx⁻¹ - (hy j k - hy j (k - 1)) * dy⁻¹

/-- Forward Euler preserves $\bar A_{j,k} + \bar B_{j,k} = 0$ and the scaled magnetic-slope
divergence-free constraint across $\mathbb{Z}^2$ for any step size $\tau \in \mathbb{R}$. -/
theorem forwardEulerStep_preserves_divFree2D (g Θ dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ)
    (Z : ℤ → ℤ → ℝ) (W : ℤ → ℤ → Fin 7 → ℝ) (τ : ℝ) (hdiv : ∀ j k, W j k 5 + W j k 6 = 0) :
    let W' := forwardEulerStep (semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z) τ W
    (∀ j k, W' j k 5 + W' j k 6 = 0) ∧
      ∀ j k, scaledMagSlope2DX Θ dx dy (fun m n ↦ W' m n 3) (fun m n ↦ W' m n 4)
        (fun m n ↦ W' m n 5) (fun m n ↦ W' m n 6) j k +
      scaledMagSlope2DY Θ dx dy (fun m n ↦ W' m n 3) (fun m n ↦ W' m n 4)
        (fun m n ↦ W' m n 5) (fun m n ↦ W' m n 6) j k = 0 := by
  have hW' (j k : ℤ) :
      forwardEulerStep (semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z) τ W j k 5 +
        forwardEulerStep (semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z) τ W j k 6 = 0 := by
    simp only [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hdiv j k +
      τ * semiDiscreteRHS2D_five_add_six_eq_zero g Θ dx dy fHalf f vHalf uHalf Z W hdiv j k
  exact ⟨hW', fun j k ↦ scaledMagSlope2D_add_eq_zero_of_add_eq_zero Θ dx dy _ _ _ _ j k (hW' j k)⟩

/-- Every Shu–Osher stage $i \in \mathbb{N}$ (in particular $i = 3$ of `shuOsherRK3Alpha` /
`shuOsherRK3Beta`) preserves $\bar A_{j,k} + \bar B_{j,k} = 0$ and the scaled magnetic-slope
divergence-free condition. -/
theorem shuOsherStages_preserves_divFree2D (g Θ dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ)
    (Z : ℤ → ℤ → ℝ) (W : ℤ → ℤ → Fin 7 → ℝ) (α β : ℕ → ℕ → ℝ) (Δt : ℝ)
    (hdiv : ∀ j k, W j k 5 + W j k 6 = 0) (i : ℕ) :
    let Wi := shuOsherStages α β (semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z) Δt W i
    (∀ j k, Wi j k 5 + Wi j k 6 = 0) ∧
      ∀ j k, scaledMagSlope2DX Θ dx dy (fun m n ↦ Wi m n 3) (fun m n ↦ Wi m n 4)
        (fun m n ↦ Wi m n 5) (fun m n ↦ Wi m n 6) j k +
      scaledMagSlope2DY Θ dx dy (fun m n ↦ Wi m n 3) (fun m n ↦ Wi m n 4)
        (fun m n ↦ Wi m n 5) (fun m n ↦ Wi m n 6) j k = 0 := by
  set L := semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z
  have hstage : ∀ m : ℕ, ∀ j k, shuOsherStages α β L Δt W m j k 5 +
      shuOsherStages α β L Δt W m j k 6 = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simpa using hdiv
      | succ n =>
        intro j k; simp only [shuOsherStages_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr := ih r r.2
        have hLr := semiDiscreteRHS2D_five_add_six_eq_zero g Θ dx dy fHalf f vHalf uHalf Z _ hr j k
        linear_combination α (n + 1) r * hr j k + Δt * β (n + 1) r * hLr
  exact ⟨hstage i, fun j k ↦
    scaledMagSlope2D_add_eq_zero_of_add_eq_zero Θ dx dy _ _ _ _ j k (hstage i j k)⟩

/-- Recursive variable-time-step 3-stage SSP RK3 evolution sequence. -/
def shuOsherRK3Steps2D (g Θ dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ) (Z : ℤ → ℤ → ℝ)
    (W : ℤ → ℤ → Fin 7 → ℝ) (dtSeq : ℕ → ℝ) : ℕ → ℤ → ℤ → Fin 7 → ℝ
  | 0 => W
  | n + 1 => shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z) (dtSeq n)
      (shuOsherRK3Steps2D g Θ dx dy fHalf f vHalf uHalf Z W dtSeq n) 3

/-- Arbitrary multi-step variable-$\Delta t$ 3-stage Shu–Osher SSP RK3 sequences preserve both
$\bar A_{j,k} + \bar B_{j,k} = 0$ and the local magnetic-slope divergence-free condition. -/
theorem shuOsherRK3_multiStep_preserves_divFree2D (g Θ dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ)
    (Z : ℤ → ℤ → ℝ) (W : ℤ → ℤ → Fin 7 → ℝ) (dtSeq : ℕ → ℝ)
    (hdiv : ∀ j k, W j k 5 + W j k 6 = 0) (n : ℕ) :
    let Wn := shuOsherRK3Steps2D g Θ dx dy fHalf f vHalf uHalf Z W dtSeq n
    (∀ j k, Wn j k 5 + Wn j k 6 = 0) ∧
      ∀ j k, scaledMagSlope2DX Θ dx dy (fun p q ↦ Wn p q 3) (fun p q ↦ Wn p q 4)
        (fun p q ↦ Wn p q 5) (fun p q ↦ Wn p q 6) j k +
      scaledMagSlope2DY Θ dx dy (fun p q ↦ Wn p q 3) (fun p q ↦ Wn p q 4)
        (fun p q ↦ Wn p q 5) (fun p q ↦ Wn p q 6) j k = 0 := by
  have hstep : ∀ m : ℕ, ∀ j k,
      shuOsherRK3Steps2D g Θ dx dy fHalf f vHalf uHalf Z W dtSeq m j k 5 +
        shuOsherRK3Steps2D g Θ dx dy fHalf f vHalf uHalf Z W dtSeq m j k 6 = 0 := by
    intro m; induction m with
    | zero => exact hdiv
    | succ m ih =>
      exact (shuOsherStages_preserves_divFree2D g Θ dx dy fHalf f vHalf uHalf Z
        (shuOsherRK3Steps2D g Θ dx dy fHalf f vHalf uHalf Z W dtSeq m)
        shuOsherRK3Alpha shuOsherRK3Beta (dtSeq m) ih 3).1
  exact ⟨hstep n, fun j k ↦
    scaledMagSlope2D_add_eq_zero_of_add_eq_zero Θ dx dy _ _ _ _ j k (hstep n j k)⟩
end
end Papers.arxiv_2312_02881
