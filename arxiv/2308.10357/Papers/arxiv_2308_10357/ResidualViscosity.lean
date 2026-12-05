module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "An Explicit Fourth-Order
   Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity",
   arXiv:2308.10357, https://arxiv.org/abs/2308.10357v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.BackwardDifference
public import PaperLib.NumericalAnalysis.TimeIntegration.IntegratingFactor
public import Papers.arxiv_2308_10357.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual-Consistent Artificial Viscosity (`arXiv:2308.10357v1`, §4)

Formalization of the cellular specific-entropy residual, Backward Difference Formula (BDF) time
discretization, global normalization scales, dimensionless shock indicator, normalizer–sharpener–
smoother pipeline, and smooth-flow / shock-capturing artificial viscosity estimates from Section 4
of Xianyi Zeng, *An Explicit Fourth-Order Hybrid-Variable Method for Euler Equations with A
Residual-Consistent Viscosity* (`arXiv:2308.10357v1`), proved under standard Lean axioms.

## Main declarations

* `semiCellEntropyResidual1D`, `centeredCellDiff_exact_quadratic`, `bdfTimeDeriv`,
  `bdfTimeDeriv_one_eq_backwardDiffQuot`, `bdfTimeDeriv_ge_two_eq_bdf2Derivative`,
  `discreteCellEntropyResidual1D`, `bdf1_exact_affine`, `bdf2_exact_quadratic`: semi-discrete
  and fully discrete cellular specific-entropy residuals (`eq:rcv_res_semi`) with second-order
  centered spatial difference exactness, BDF1/BDF2 canonical bridges, BDF1 affine exactness, and
  BDF2 quadratic exactness (`section_rcv.tex` L30–33).
* `cellAbsMean1D`, `maxDeviation1D`, `shockIndicator1D`, `shockIndicator1D_nonneg`: global
  L¹-mean and L∞-deviation normalization scales and dimensionless shock indicator `Z_{j+1/2}^n`
  (`eq:rcv_vh`, `section_rcv.tex` L98–106).
* `normalizeIndicator1D`, `sharpenIndicator`, `smoothMaxStep1D`, `smoothAveStep1D`,
  `smoothIndicator1D`, `cellArtificialViscosity1D`, `nodeArtificialViscosity1D`: normalizer `N`,
  cosine sharpener `S`, composite smoother `M = M_ave^3 ∘ M_max^2`, and cell/nodal artificial
  viscosities (`eq:rcv_vh_norm`–`eq:rcv_vh_smth`, `section_rcv.tex` L84).
* `sharpenIndicator_le_sq`, `smoothIndicator1D_scaling_bound`,
  `cellArtificialViscosity1D_scaling_bound`, `smoothIndicator1D_smooth_flow_bound`,
  `cellArtificialViscosity1D_smooth_flow_bound`, `cellArtificialViscosity1D_startup_zero_bound`,
  `cellArtificialViscosity1D_startup_one_bound`, `sharpenIndicator_eq_one_of_le`,
  `cellArtificialViscosity1D_eq_vonNeumannRichtmyer`,
  `cellArtificialViscosity1D_vonNeumannRichtmyer_localized_nonvacuous`,
  `shockIndicator1D_le_z0_of_h_le`:
  quadratic sharpening bound, smooth-flow `O(h^6)` indicator / `O(h^7)` viscosity preservation,
  startup `O(h^3)` / `O(h^5)` estimates, localized von Neumann–Richtmyer shock-wave saturation
  with an `N = 15` non-vacuity witness, and the asymptotic mesh-size threshold
  `h ≤ (z₀ / C_Z)^{1/3}` (`section_rcv.tex` L134–154).

## Source correspondence

* `section_rcv.tex`:
  - `eq:rcv_res_semi` & L30–33: `semiCellEntropyResidual1D`, `centeredCellDiff_exact_quadratic`,
    `bdfTimeDeriv`, `bdfTimeDeriv_one_eq_backwardDiffQuot`,
    `bdfTimeDeriv_ge_two_eq_bdf2Derivative`, `discreteCellEntropyResidual1D`, `bdf1_exact_affine`,
    `bdf2_exact_quadratic`.
  - `eq:rcv_vh` & L98–106: `cellAbsMean1D`, `maxDeviation1D`, `shockIndicator1D`,
    `shockIndicator1D_nonneg`.
  - `eq:rcv_vh_norm`–`eq:rcv_vh_smth` & L84: `normalizeIndicator1D`, `sharpenIndicator`,
    `smoothMaxStep1D`, `smoothAveStep1D`, `smoothIndicator1D`, `cellArtificialViscosity1D`,
    `nodeArtificialViscosity1D`.
  - L134–154: `sharpenIndicator_le_sq`, `smoothIndicator1D_smooth_flow_bound`,
    `cellArtificialViscosity1D_smooth_flow_bound`, `cellArtificialViscosity1D_startup_zero_bound`,
    `cellArtificialViscosity1D_startup_one_bound`, `sharpenIndicator_eq_one_of_le`,
    `cellArtificialViscosity1D_eq_vonNeumannRichtmyer`,
    `cellArtificialViscosity1D_vonNeumannRichtmyer_localized_nonvacuous`,
    `shockIndicator1D_le_z0_of_h_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

/-! ### Cellular Specific-Entropy Residual and BDF Time Discretization (§4.1) -/

section CellularEntropyResidual

/-- Semi-discrete cellular specific-entropy residual (`eq:rcv_res_semi`):
`Res_{j+1/2} s = d s̄_{j+1/2} / dt + v̄_{j+1/2} (s(W_{j+1}) - s(W_j)) / h`. -/
noncomputable def semiCellEntropyResidual1D (γ h : ℝ) (dsCellDt : ℝ)
    (WCell : Fin 3 → ℝ) (WNodeL WNodeR : Fin 3 → ℝ) : ℝ :=
  dsCellDt + velocity1D WCell *
    ((specificEntropy1D γ WNodeR - specificEntropy1D γ WNodeL) / h)

theorem semiCellEntropyResidual1D_def (γ h : ℝ) (dsCellDt : ℝ)
    (WCell : Fin 3 → ℝ) (WNodeL WNodeR : Fin 3 → ℝ) :
    semiCellEntropyResidual1D γ h dsCellDt WCell WNodeL WNodeR =
      dsCellDt + velocity1D WCell *
        ((specificEntropy1D γ WNodeR - specificEntropy1D γ WNodeL) / h) := by rfl

@[simp]
theorem semiCellEntropyResidual1D_apply (γ h : ℝ) (dsCellDt : ℝ)
    (WCell : Fin 3 → ℝ) (WNodeL WNodeR : Fin 3 → ℝ) :
    semiCellEntropyResidual1D γ h dsCellDt WCell WNodeL WNodeR =
      dsCellDt + velocity1D WCell *
        ((specificEntropy1D γ WNodeR - specificEntropy1D γ WNodeL) / h) := by rfl

/-- Second-order spatial consistency of the centered cellular difference (`section_rcv.tex` L32):
`(f(x_{j+1}) - f(x_j)) / h` differentiates every quadratic polynomial `f(x) = a₀ + a₁ x + a₂ x²`
at the cell center `x_{j+1/2}` with zero error, giving `f'(x_{j+1/2}) = a₁ + 2 a₂ x_{j+1/2}`. -/
theorem centeredCellDiff_exact_quadratic (a₀ a₁ a₂ : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    let f : ℝ → ℝ := fun x ↦ a₀ + a₁ * x + a₂ * x ^ 2
    (f (gridNode h (j + 1)) - f (gridNode h j)) / h = a₁ + 2 * a₂ * cellCenter h j := by
  intro f
  rw [cellCenter_apply, gridNode_apply, gridNode_apply]
  dsimp [f]
  push_cast
  field_simp [hh]
  ring

/-- Backward Difference Formula (BDF) time-derivative approximation of order `min(n, 2)`
(`section_rcv.tex` L30): `0` at `n = 0`, BDF1 `(sHist 1 - sHist 0) / dt` at `n = 1`, and BDF2
`(3 sHist n - 4 sHist (n - 1) + sHist (n - 2)) / (2 dt)` for `2 ≤ n`. -/
noncomputable def bdfTimeDeriv (dt : ℝ) (n : ℕ) (sHist : ℕ → ℝ) : ℝ :=
  if n = 0 then 0
  else if n = 1 then (sHist 1 - sHist 0) / dt
  else (3 * sHist n - 4 * sHist (n - 1) + sHist (n - 2)) / (2 * dt)

theorem bdfTimeDeriv_def (dt : ℝ) (n : ℕ) (sHist : ℕ → ℝ) :
    bdfTimeDeriv dt n sHist =
      if n = 0 then 0
      else if n = 1 then (sHist 1 - sHist 0) / dt
      else (3 * sHist n - 4 * sHist (n - 1) + sHist (n - 2)) / (2 * dt) := by rfl

@[simp]
theorem bdfTimeDeriv_zero (dt : ℝ) (sHist : ℕ → ℝ) :
    bdfTimeDeriv dt 0 sHist = 0 := by rfl

@[simp]
theorem bdfTimeDeriv_one (dt : ℝ) (sHist : ℕ → ℝ) :
    bdfTimeDeriv dt 1 sHist = (sHist 1 - sHist 0) / dt := by rfl

@[simp]
theorem bdfTimeDeriv_of_two_le (dt : ℝ) {n : ℕ} (hn : 2 ≤ n) (sHist : ℕ → ℝ) :
    bdfTimeDeriv dt n sHist =
      (3 * sHist n - 4 * sHist (n - 1) + sHist (n - 2)) / (2 * dt) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  rw [bdfTimeDeriv_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]

/-- Alignment of the `n = 1` BDF1 time derivative with `backwardDiffQuot` at `t = dt`. -/
theorem bdfTimeDeriv_one_eq_backwardDiffQuot (dt : ℝ) (w : ℝ → ℝ) :
    bdfTimeDeriv dt 1 (fun k ↦ w ((k : ℝ) * dt)) = backwardDiffQuot dt w dt := by
  rw [bdfTimeDeriv_one, backwardDiffQuot_real_eq_div]
  simp

/-- Alignment of the `2 ≤ n` BDF2 time derivative with the canonical `bdf2Derivative`
integrator. -/
theorem bdfTimeDeriv_ge_two_eq_bdf2Derivative (dt : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (sHist : ℕ → ℝ) :
    bdfTimeDeriv dt n sHist =
      _root_.bdf2Derivative dt (sHist (n - 2)) (sHist (n - 1)) (sHist n) := by
  rw [bdfTimeDeriv_of_two_le dt hn, _root_.bdf2Derivative_apply]

/-- First-order BDF1 consistency: `bdfTimeDeriv dt 1` differentiates every affine function
`s(t) = a₀ + a₁ t` on the uniform grid `t_k = k dt` with zero error (`section_rcv.tex` L30). -/
theorem bdf1_exact_affine (a₀ a₁ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    let s : ℝ → ℝ := fun t ↦ a₀ + a₁ * t
    bdfTimeDeriv dt 1 (fun k ↦ s ((k : ℝ) * dt)) = a₁ := by
  intro s
  rw [bdfTimeDeriv_one]
  dsimp [s]
  push_cast
  field_simp [hdt]
  ring

/-- Second-order BDF2 consistency: `bdfTimeDeriv dt n` (`2 ≤ n`) differentiates every quadratic
polynomial `s(t) = a₀ + a₁ t + a₂ t²` on the uniform grid `t_k = k dt` with zero error, giving
`s'(n dt) = a₁ + 2 a₂ (n dt)` (`section_rcv.tex` L30–33). -/
theorem bdf2_exact_quadratic (a₀ a₁ a₂ : ℝ) {dt : ℝ} (hdt : dt ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    let s : ℝ → ℝ := fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2
    bdfTimeDeriv dt n (fun k ↦ s ((k : ℝ) * dt)) = a₁ + 2 * a₂ * ((n : ℝ) * dt) := by
  intro s
  rw [bdfTimeDeriv_of_two_le dt hn]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
  dsimp [s]
  rw [hn1, hn2]
  have hdt2 : 2 * dt ≠ 0 := mul_ne_zero two_ne_zero hdt
  field_simp [hdt2]
  ring

/-- Fully discrete cellular specific-entropy residual `Res_{j+1/2}^n s` (`section_rcv.tex` L30)
using BDF of order `min(n, 2)` for the temporal derivative and centered nodal specific-entropy
differences for the spatial advection term. -/
noncomputable def discreteCellEntropyResidual1D (γ h dt : ℝ) (n : ℕ) (sCellHist : ℕ → ℝ)
    (WCell WNodeL WNodeR : Fin 3 → ℝ) : ℝ :=
  semiCellEntropyResidual1D γ h (bdfTimeDeriv dt n sCellHist) WCell WNodeL WNodeR

theorem discreteCellEntropyResidual1D_def (γ h dt : ℝ) (n : ℕ) (sCellHist : ℕ → ℝ)
    (WCell WNodeL WNodeR : Fin 3 → ℝ) :
    discreteCellEntropyResidual1D γ h dt n sCellHist WCell WNodeL WNodeR =
      semiCellEntropyResidual1D γ h (bdfTimeDeriv dt n sCellHist) WCell WNodeL WNodeR := by rfl

@[simp]
theorem discreteCellEntropyResidual1D_apply (γ h dt : ℝ) (n : ℕ) (sCellHist : ℕ → ℝ)
    (WCell WNodeL WNodeR : Fin 3 → ℝ) :
    discreteCellEntropyResidual1D γ h dt n sCellHist WCell WNodeL WNodeR =
      bdfTimeDeriv dt n sCellHist + velocity1D WCell *
        ((specificEntropy1D γ WNodeR - specificEntropy1D γ WNodeL) / h) := by rfl

theorem discreteCellEntropyResidual1D_one (γ h dt : ℝ) (sCellHist : ℕ → ℝ)
    (WCell WNodeL WNodeR : Fin 3 → ℝ) :
    discreteCellEntropyResidual1D γ h dt 1 sCellHist WCell WNodeL WNodeR =
      (sCellHist 1 - sCellHist 0) / dt + velocity1D WCell *
        ((specificEntropy1D γ WNodeR - specificEntropy1D γ WNodeL) / h) := by
  rw [discreteCellEntropyResidual1D_apply, bdfTimeDeriv_one]

theorem discreteCellEntropyResidual1D_of_two_le (γ h dt : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (sCellHist : ℕ → ℝ) (WCell WNodeL WNodeR : Fin 3 → ℝ) :
    discreteCellEntropyResidual1D γ h dt n sCellHist WCell WNodeL WNodeR =
      (3 * sCellHist n - 4 * sCellHist (n - 1) + sCellHist (n - 2)) / (2 * dt) +
        velocity1D WCell * ((specificEntropy1D γ WNodeR - specificEntropy1D γ WNodeL) / h) := by
  rw [discreteCellEntropyResidual1D_apply, bdfTimeDeriv_of_two_le dt hn]

end CellularEntropyResidual

/-! ### Global Normalization Scales and Dimensionless Shock Indicator (§4.2) -/

section ShockIndicator

/-- Global cellular `L¹`-mean scale `z̄^n = (1 / (h N)) ∑_{j=0}^{N-1} h |z_{j+1/2}^n|`
(`section_rcv.tex` L100). -/
noncomputable def cellAbsMean1D {N : ℕ} (zCell : Fin N → ℝ) : ℝ :=
  (∑ j : Fin N, |zCell j|) / (N : ℝ)

theorem cellAbsMean1D_def {N : ℕ} (zCell : Fin N → ℝ) :
    cellAbsMean1D zCell = (∑ j : Fin N, |zCell j|) / (N : ℝ) := by rfl

@[simp]
theorem cellAbsMean1D_apply {N : ℕ} (zCell : Fin N → ℝ) :
    cellAbsMean1D zCell = (∑ j : Fin N, |zCell j|) / (N : ℝ) := by rfl

theorem cellAbsMean1D_nonneg {N : ℕ} (zCell : Fin N → ℝ) :
    0 ≤ cellAbsMean1D zCell := by
  rw [cellAbsMean1D_apply]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg N)

theorem cellAbsMean1D_eq_h_mul {N : ℕ} {h : ℝ} (hh : h ≠ 0) (zCell : Fin N → ℝ) :
    cellAbsMean1D zCell = (∑ j : Fin N, h * |zCell j|) / (h * (N : ℝ)) := by
  rw [cellAbsMean1D_apply, ← Finset.mul_sum, mul_div_mul_left _ _ hh]

/-- Global `L∞`-deviation scale `δz^n = max(max_j |z_j^n - z̄^n|, max_j |z_{j+1/2}^n - z̄^n|)`
(`section_rcv.tex` L102). -/
noncomputable def maxDeviation1D {N : ℕ} (hN : 0 < N) (zNode : Fin (N + 1) → ℝ)
    (zCell : Fin N → ℝ) (zMean : ℝ) : ℝ :=
  max
    (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) ↦ |zNode j - zMean|)
    (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun j : Fin N ↦ |zCell j - zMean|)

theorem maxDeviation1D_def {N : ℕ} (hN : 0 < N) (zNode : Fin (N + 1) → ℝ)
    (zCell : Fin N → ℝ) (zMean : ℝ) :
    maxDeviation1D hN zNode zCell zMean =
      max
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (N + 1) ↦ |zNode j - zMean|)
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
          fun j : Fin N ↦ |zCell j - zMean|) := by rfl

theorem abs_sub_le_maxDeviation1D_node {N : ℕ} (hN : 0 < N) (zNode : Fin (N + 1) → ℝ)
    (zCell : Fin N → ℝ) (zMean : ℝ) (j : Fin (N + 1)) :
    |zNode j - zMean| ≤ maxDeviation1D hN zNode zCell zMean :=
  (Finset.le_sup' (fun k : Fin (N + 1) ↦ |zNode k - zMean|) (Finset.mem_univ j)).trans
    (le_max_left _ _)

theorem abs_sub_le_maxDeviation1D_cell {N : ℕ} (hN : 0 < N) (zNode : Fin (N + 1) → ℝ)
    (zCell : Fin N → ℝ) (zMean : ℝ) (j : Fin N) :
    |zCell j - zMean| ≤ maxDeviation1D hN zNode zCell zMean :=
  (Finset.le_sup' (fun k : Fin N ↦ |zCell k - zMean|) (Finset.mem_univ j)).trans
    (le_max_right _ _)

theorem maxDeviation1D_nonneg {N : ℕ} (hN : 0 < N) (zNode : Fin (N + 1) → ℝ)
    (zCell : Fin N → ℝ) (zMean : ℝ) :
    0 ≤ maxDeviation1D hN zNode zCell zMean :=
  (abs_nonneg _).trans (abs_sub_le_maxDeviation1D_node hN zNode zCell zMean 0)

/-- Dimensionless cellular shock indicator (`eq:rcv_vh`):
`Z_{j+1/2}^n = (h |Res_{j+1/2}^n s| / v_max(W̄_{j+1/2}^n)) / (δs^n + δS^n / ρ̄^n + ε s̄^n)`. -/
noncomputable def shockIndicator1D (h resS vMax δs δS ρMean sMean eps : ℝ) : ℝ :=
  (h * |resS| / vMax) / (δs + δS / ρMean + eps * sMean)

theorem shockIndicator1D_def (h resS vMax δs δS ρMean sMean eps : ℝ) :
    shockIndicator1D h resS vMax δs δS ρMean sMean eps =
      (h * |resS| / vMax) / (δs + δS / ρMean + eps * sMean) := by rfl

@[simp]
theorem shockIndicator1D_apply (h resS vMax δs δS ρMean sMean eps : ℝ) :
    shockIndicator1D h resS vMax δs δS ρMean sMean eps =
      (h * |resS| / vMax) / (δs + δS / ρMean + eps * sMean) := by rfl

/-- Nonnegativity of the dimensionless shock indicator `shockIndicator1D` under physical
nonnegativity / positivity assumptions on the mesh size, wave speed, and normalization scales. -/
theorem shockIndicator1D_nonneg {h resS vMax δs δS ρMean sMean eps : ℝ}
    (hh : 0 ≤ h) (hv : 0 < vMax) (hδs : 0 ≤ δs) (hδS : 0 ≤ δS)
    (hρ : 0 < ρMean) (heps : 0 ≤ eps) (hs : 0 ≤ sMean) :
    0 ≤ shockIndicator1D h resS vMax δs δS ρMean sMean eps := by
  rw [shockIndicator1D_apply]
  have hnum : 0 ≤ h * |resS| / vMax :=
    div_nonneg (mul_nonneg hh (abs_nonneg resS)) hv.le
  have hden : 0 ≤ δs + δS / ρMean + eps * sMean := by
    have h1 : 0 ≤ δS / ρMean := div_nonneg hδS hρ.le
    have h2 : 0 ≤ eps * sMean := mul_nonneg heps hs
    linarith
  exact div_nonneg hnum hden

/-- Asymptotic scaling of `shockIndicator1D` (`section_rcv.tex` L135): given uniform,
grid-independent positive physical lower bounds `0 < v_min ≤ vMax` on the maximum characteristic
wave speed and `0 < D_min ≤ δs + δS / ρMean + eps * sMean` on the normalization denominator,
the residual bound `|resS| ≤ C_res * h ^ p` gives `shockIndicator1D ≤ C_Z * h ^ (p + 1)` with
mesh-independent constant `C_Z = C_res / (v_min * D_min)`. For smooth flow (`p = 2`), this yields
`Z_{j+1/2} = O(h^3)`. -/
theorem shockIndicator1D_le_of_res_le
    {h resS vMax δs δS ρMean sMean eps C_res v_min D_min : ℝ}
    {p : ℕ} (hh : 0 ≤ h) (hv_min : 0 < v_min) (hv : v_min ≤ vMax)
    (hD_min : 0 < D_min) (hD : D_min ≤ δs + δS / ρMean + eps * sMean)
    (hres : |resS| ≤ C_res * h ^ p) :
    shockIndicator1D h resS vMax δs δS ρMean sMean eps ≤
      (C_res / (v_min * D_min)) * h ^ (p + 1) := by
  rw [shockIndicator1D_apply]
  have hvMax : 0 < vMax := lt_of_lt_of_le hv_min hv
  have hden_pos : 0 < δs + δS / ρMean + eps * sMean := lt_of_lt_of_le hD_min hD
  have hnum1 : h * |resS| ≤ C_res * h ^ (p + 1) := by
    calc h * |resS| ≤ h * (C_res * h ^ p) := mul_le_mul_of_nonneg_left hres hh
      _ = C_res * (h ^ p * h) := by ring
      _ = C_res * h ^ (p + 1) := by rw [pow_succ h p]
  have hnum2 : h * |resS| / vMax ≤ (C_res * h ^ (p + 1)) / v_min := by
    calc h * |resS| / vMax ≤ (C_res * h ^ (p + 1)) / vMax :=
          div_le_div_of_nonneg_right hnum1 hvMax.le
      _ ≤ (C_res * h ^ (p + 1)) / v_min := by
          have hC : 0 ≤ C_res * h ^ (p + 1) := by
            have h0 : 0 ≤ h * |resS| := mul_nonneg hh (abs_nonneg resS)
            exact h0.trans hnum1
          exact div_le_div_of_nonneg_left hC hv_min hv
  have hnum2_nonneg : 0 ≤ (C_res * h ^ (p + 1)) / v_min :=
    (div_nonneg (mul_nonneg hh (abs_nonneg resS)) hvMax.le).trans hnum2
  calc (h * |resS| / vMax) / (δs + δS / ρMean + eps * sMean)
      ≤ ((C_res * h ^ (p + 1)) / v_min) / (δs + δS / ρMean + eps * sMean) :=
        div_le_div_of_nonneg_right hnum2 hden_pos.le
    _ ≤ ((C_res * h ^ (p + 1)) / v_min) / D_min :=
        div_le_div_of_nonneg_left hnum2_nonneg hD_min hD
    _ = (C_res / (v_min * D_min)) * h ^ (p + 1) := by ring

end ShockIndicator

/-! ### Normalizer `N`, Sharpener `S`, Smoother `M`, and Artificial Viscosity (§4.2) -/

section ViscosityPipeline

/-- Normalizer `N` (`eq:rcv_vh_norm`): `Z_{j+1/2} ↦ Z_{j+1/2} / max(1, max_k Z_{k+1/2})`. -/
noncomputable def normalizeIndicator1D {N : ℕ} (hN : 0 < N) (Z : Fin N → ℝ) (j : Fin N) : ℝ :=
  Z j / max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) Z)

theorem normalizeIndicator1D_def {N : ℕ} (hN : 0 < N) (Z : Fin N → ℝ) (j : Fin N) :
    normalizeIndicator1D hN Z j =
      Z j / max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) Z) := by rfl

theorem normalizeIndicator1D_nonneg {N : ℕ} (hN : 0 < N) {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k) (j : Fin N) :
    0 ≤ normalizeIndicator1D hN Z j := by
  rw [normalizeIndicator1D_def]
  have hden : 0 < max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) Z) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  exact div_nonneg (hZ j) hden.le

theorem normalizeIndicator1D_le_one {N : ℕ} (hN : 0 < N) (Z : Fin N → ℝ) (j : Fin N) :
    normalizeIndicator1D hN Z j ≤ 1 := by
  rw [normalizeIndicator1D_def]
  set M := max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) Z)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hj : Z j ≤ M :=
    (Finset.le_sup' Z (Finset.mem_univ j)).trans (le_max_right _ _)
  exact (div_le_one hM).mpr hj

theorem normalizeIndicator1D_mem_Icc {N : ℕ} (hN : 0 < N) {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k) (j : Fin N) :
    0 ≤ normalizeIndicator1D hN Z j ∧ normalizeIndicator1D hN Z j ≤ 1 :=
  ⟨normalizeIndicator1D_nonneg hN hZ j, normalizeIndicator1D_le_one hN Z j⟩

/-- `N(Z)_{j+1/2} ≤ Z_{j+1/2}` whenever `0 ≤ Z_{j+1/2}` (`section_rcv.tex` L142). -/
theorem normalizeIndicator1D_le_self {N : ℕ} (hN : 0 < N) {Z : Fin N → ℝ} {j : Fin N}
    (hZ : 0 ≤ Z j) :
    normalizeIndicator1D hN Z j ≤ Z j := by
  rw [normalizeIndicator1D_def]
  exact div_le_self hZ (le_max_left _ _)

/-- Cosine sharpener `S` (`eq:rcv_vh_sharp`):
`S(z) = 1/2 - (1/2) cos(π min(z / z₀, 1))`. -/
noncomputable def sharpenIndicator (z₀ z : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (Real.pi * min (z / z₀) 1)

theorem sharpenIndicator_def (z₀ z : ℝ) :
    sharpenIndicator z₀ z =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (Real.pi * min (z / z₀) 1) := by rfl

@[simp]
theorem sharpenIndicator_apply (z₀ z : ℝ) :
    sharpenIndicator z₀ z =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos (Real.pi * min (z / z₀) 1) := by rfl

theorem sharpenIndicator_nonneg (z₀ z : ℝ) :
    0 ≤ sharpenIndicator z₀ z := by
  rw [sharpenIndicator_apply]
  have hcos : Real.cos (Real.pi * min (z / z₀) 1) ≤ 1 := Real.cos_le_one _
  linarith

theorem sharpenIndicator_le_one (z₀ z : ℝ) :
    sharpenIndicator z₀ z ≤ 1 := by
  rw [sharpenIndicator_apply]
  have hcos : -1 ≤ Real.cos (Real.pi * min (z / z₀) 1) := Real.neg_one_le_cos _
  linarith

theorem sharpenIndicator_mem_Icc (z₀ z : ℝ) :
    0 ≤ sharpenIndicator z₀ z ∧ sharpenIndicator z₀ z ≤ 1 :=
  ⟨sharpenIndicator_nonneg z₀ z, sharpenIndicator_le_one z₀ z⟩

theorem sharpenIndicator_zero (z₀ : ℝ) :
    sharpenIndicator z₀ 0 = 0 := by
  rw [sharpenIndicator_apply, zero_div, min_eq_left zero_le_one, mul_zero, Real.cos_zero]
  ring

/-- Three-point maximum filter `M_max` (`eq:rcv_vh_smth`, `section_rcv.tex` L122) with boundary
modifications `max (Z 0) (Z 1)` at `j = 0` and `max (Z (N - 2)) (Z (N - 1))` at `j = N - 1`. -/
def smoothMaxStep1D {N : ℕ} (Z : Fin N → ℝ) (j : Fin N) : ℝ :=
  if hN : N ≤ 1 then Z j
  else if hj0 : j.1 = 0 then max (Z ⟨0, by omega⟩) (Z ⟨1, by omega⟩)
  else if hjN : j.1 = N - 1 then max (Z ⟨N - 2, by omega⟩) (Z ⟨N - 1, by omega⟩)
  else max (Z ⟨j.1 - 1, by omega⟩) (max (Z j) (Z ⟨j.1 + 1, by omega⟩))

theorem smoothMaxStep1D_def {N : ℕ} (Z : Fin N → ℝ) (j : Fin N) :
    smoothMaxStep1D Z j =
      if hN : N ≤ 1 then Z j
      else if hj0 : j.1 = 0 then max (Z ⟨0, by omega⟩) (Z ⟨1, by omega⟩)
      else if hjN : j.1 = N - 1 then max (Z ⟨N - 2, by omega⟩) (Z ⟨N - 1, by omega⟩)
      else max (Z ⟨j.1 - 1, by omega⟩) (max (Z j) (Z ⟨j.1 + 1, by omega⟩)) := by rfl

theorem smoothMaxStep1D_nonneg {N : ℕ} {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k) (j : Fin N) :
    0 ≤ smoothMaxStep1D Z j := by
  rw [smoothMaxStep1D_def]
  split_ifs
  · exact hZ j
  · exact le_max_of_le_left (hZ _)
  · exact le_max_of_le_left (hZ _)
  · exact le_max_of_le_left (hZ _)

theorem smoothMaxStep1D_le {N : ℕ} {Z : Fin N → ℝ} {B : ℝ}
    (hZ : ∀ k : Fin N, Z k ≤ B) (j : Fin N) :
    smoothMaxStep1D Z j ≤ B := by
  rw [smoothMaxStep1D_def]
  split_ifs
  · exact hZ j
  · exact max_le (hZ _) (hZ _)
  · exact max_le (hZ _) (hZ _)
  · exact max_le (hZ _) (max_le (hZ _) (hZ _))

theorem self_le_smoothMaxStep1D {N : ℕ} (Z : Fin N → ℝ) (j : Fin N) :
    Z j ≤ smoothMaxStep1D Z j := by
  rw [smoothMaxStep1D_def]
  split_ifs with hN hj0 hjN
  · exact le_rfl
  · have hzeq : Z j = Z ⟨0, by omega⟩ := congrArg Z (Fin.ext hj0)
    rw [hzeq]
    exact le_max_left _ _
  · have hzeq : Z j = Z ⟨N - 1, by omega⟩ := congrArg Z (Fin.ext hjN)
    rw [hzeq]
    exact le_max_right _ _
  · exact le_max_of_le_right (le_max_left _ _)

@[simp]
theorem smoothMaxStep1D_const {N : ℕ} (c : ℝ) (j : Fin N) :
    smoothMaxStep1D (fun _ ↦ c) j = c :=
  le_antisymm (smoothMaxStep1D_le (fun _ ↦ le_rfl) j) (self_le_smoothMaxStep1D (fun _ ↦ c) j)

/-- Three-point low-pass averaging filter `M_ave` (`eq:rcv_vh_smth`, `section_rcv.tex` L122)
with boundary weights `(2 Z 0 + Z 1) / 3` at `j = 0`, `(Z (N - 2) + 2 Z (N - 1)) / 3` at
`j = N - 1`, and `(Z (j - 1) + 4 Z j + Z (j + 1)) / 6` in the interior. -/
noncomputable def smoothAveStep1D {N : ℕ} (Z : Fin N → ℝ) (j : Fin N) : ℝ :=
  if hN : N ≤ 1 then Z j
  else if hj0 : j.1 = 0 then (2 * Z ⟨0, by omega⟩ + Z ⟨1, by omega⟩) / 3
  else if hjN : j.1 = N - 1 then (Z ⟨N - 2, by omega⟩ + 2 * Z ⟨N - 1, by omega⟩) / 3
  else (Z ⟨j.1 - 1, by omega⟩ + 4 * Z j + Z ⟨j.1 + 1, by omega⟩) / 6

theorem smoothAveStep1D_def {N : ℕ} (Z : Fin N → ℝ) (j : Fin N) :
    smoothAveStep1D Z j =
      if hN : N ≤ 1 then Z j
      else if hj0 : j.1 = 0 then (2 * Z ⟨0, by omega⟩ + Z ⟨1, by omega⟩) / 3
      else if hjN : j.1 = N - 1 then (Z ⟨N - 2, by omega⟩ + 2 * Z ⟨N - 1, by omega⟩) / 3
      else (Z ⟨j.1 - 1, by omega⟩ + 4 * Z j + Z ⟨j.1 + 1, by omega⟩) / 6 := by rfl

theorem smoothAveStep1D_nonneg {N : ℕ} {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k) (j : Fin N) :
    0 ≤ smoothAveStep1D Z j := by
  rw [smoothAveStep1D_def]
  split_ifs
  · exact hZ j
  · have h0 := hZ ⟨0, by omega⟩
    have h1 := hZ ⟨1, by omega⟩
    linarith
  · have h0 := hZ ⟨N - 2, by omega⟩
    have h1 := hZ ⟨N - 1, by omega⟩
    linarith
  · have h0 := hZ ⟨j.1 - 1, by omega⟩
    have h1 := hZ j
    have h2 := hZ ⟨j.1 + 1, by omega⟩
    linarith

theorem smoothAveStep1D_le {N : ℕ} {Z : Fin N → ℝ} {B : ℝ}
    (hZ : ∀ k : Fin N, Z k ≤ B) (j : Fin N) :
    smoothAveStep1D Z j ≤ B := by
  rw [smoothAveStep1D_def]
  split_ifs
  · exact hZ j
  · have h0 := hZ ⟨0, by omega⟩
    have h1 := hZ ⟨1, by omega⟩
    linarith
  · have h0 := hZ ⟨N - 2, by omega⟩
    have h1 := hZ ⟨N - 1, by omega⟩
    linarith
  · have h0 := hZ ⟨j.1 - 1, by omega⟩
    have h1 := hZ j
    have h2 := hZ ⟨j.1 + 1, by omega⟩
    linarith

@[simp]
theorem smoothAveStep1D_const {N : ℕ} (c : ℝ) (j : Fin N) :
    smoothAveStep1D (fun _ ↦ c) j = c := by
  rw [smoothAveStep1D_def]
  split_ifs <;> ring

/-- Composite smoothing operator `M = M_ave^3 ∘ M_max^2` (`eq:rcv_vh_smth`). -/
noncomputable def smoothIndicator1D {N : ℕ} (Z : Fin N → ℝ) : Fin N → ℝ :=
  smoothAveStep1D^[3] (smoothMaxStep1D^[2] Z)

theorem smoothIndicator1D_def {N : ℕ} (Z : Fin N → ℝ) :
    smoothIndicator1D Z = smoothAveStep1D^[3] (smoothMaxStep1D^[2] Z) := by rfl

theorem smoothIndicator1D_nonneg {N : ℕ} {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k) (j : Fin N) :
    0 ≤ smoothIndicator1D Z j := by
  rw [smoothIndicator1D_def]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  exact smoothAveStep1D_nonneg
    (smoothAveStep1D_nonneg
      (smoothAveStep1D_nonneg
        (smoothMaxStep1D_nonneg (smoothMaxStep1D_nonneg hZ)))) j

theorem smoothIndicator1D_le {N : ℕ} {Z : Fin N → ℝ} {B : ℝ}
    (hZ : ∀ k : Fin N, Z k ≤ B) (j : Fin N) :
    smoothIndicator1D Z j ≤ B := by
  rw [smoothIndicator1D_def]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  exact smoothAveStep1D_le
    (smoothAveStep1D_le
      (smoothAveStep1D_le
        (smoothMaxStep1D_le (smoothMaxStep1D_le hZ)))) j

theorem smoothIndicator1D_mem_Icc {N : ℕ} {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ 1) (j : Fin N) :
    0 ≤ smoothIndicator1D Z j ∧ smoothIndicator1D Z j ≤ 1 :=
  ⟨smoothIndicator1D_nonneg (fun k ↦ (hZ k).1) j, smoothIndicator1D_le (fun k ↦ (hZ k).2) j⟩

@[simp]
theorem smoothIndicator1D_const {N : ℕ} (c : ℝ) (j : Fin N) :
    smoothIndicator1D (fun _ ↦ c) j = c := by
  rw [smoothIndicator1D_def]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hm1 : smoothMaxStep1D (fun _ : Fin N ↦ c) = fun _ ↦ c := by
    ext k; exact smoothMaxStep1D_const c k
  have ha1 : smoothAveStep1D (fun _ : Fin N ↦ c) = fun _ ↦ c := by
    ext k; exact smoothAveStep1D_const c k
  rw [hm1, hm1, ha1, ha1, ha1]

/-- Cellular residual-consistent artificial viscosity (`eq:rcv_vh`):
`ν_{j+1/2}^n = (h v_max(W̄_{j+1/2}^n) / 4) (M ∘ S ∘ N)(Z_{j+1/2}^n)`. -/
noncomputable def cellArtificialViscosity1D {N : ℕ} (hN : 0 < N) (γ h z₀ : ℝ)
    (WCell : Fin N → Fin 3 → ℝ) (Z : Fin N → ℝ) (j : Fin N) : ℝ :=
  (h * eulerMaxCharSpeed1D γ (WCell j) / 4) *
    smoothIndicator1D (fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN Z k)) j

theorem cellArtificialViscosity1D_def {N : ℕ} (hN : 0 < N) (γ h z₀ : ℝ)
    (WCell : Fin N → Fin 3 → ℝ) (Z : Fin N → ℝ) (j : Fin N) :
    cellArtificialViscosity1D hN γ h z₀ WCell Z j =
      (h * eulerMaxCharSpeed1D γ (WCell j) / 4) *
        smoothIndicator1D
          (fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN Z k)) j := by rfl

@[simp]
theorem cellArtificialViscosity1D_apply {N : ℕ} (hN : 0 < N) (γ h z₀ : ℝ)
    (WCell : Fin N → Fin 3 → ℝ) (Z : Fin N → ℝ) (j : Fin N) :
    cellArtificialViscosity1D hN γ h z₀ WCell Z j =
      (h * eulerMaxCharSpeed1D γ (WCell j) / 4) *
        smoothIndicator1D
          (fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN Z k)) j := by rfl

/-- Nodal artificial viscosity (`section_rcv.tex` L84): averages adjacent cell viscosities
`(ν_{j-1/2}^n + ν_{j+1/2}^n) / 2` at interior nodes `0 < j < N` and takes the nearest cell
value at the domain boundaries `j = 0` and `j = N`. -/
noncomputable def nodeArtificialViscosity1D {N : ℕ} (hN : 0 < N) (νCell : Fin N → ℝ)
    (j : Fin (N + 1)) : ℝ :=
  if hj0 : j.1 = 0 then νCell ⟨0, hN⟩
  else if hjN : j.1 = N then νCell ⟨N - 1, by omega⟩
  else (νCell ⟨j.1 - 1, by omega⟩ + νCell ⟨j.1, by omega⟩) / 2

theorem nodeArtificialViscosity1D_def {N : ℕ} (hN : 0 < N) (νCell : Fin N → ℝ)
    (j : Fin (N + 1)) :
    nodeArtificialViscosity1D hN νCell j =
      if hj0 : j.1 = 0 then νCell ⟨0, hN⟩
      else if hjN : j.1 = N then νCell ⟨N - 1, by omega⟩
      else (νCell ⟨j.1 - 1, by omega⟩ + νCell ⟨j.1, by omega⟩) / 2 := by rfl

theorem nodeArtificialViscosity1D_nonneg {N : ℕ} (hN : 0 < N) {νCell : Fin N → ℝ}
    (hν : ∀ k : Fin N, 0 ≤ νCell k) (j : Fin (N + 1)) :
    0 ≤ nodeArtificialViscosity1D hN νCell j := by
  rw [nodeArtificialViscosity1D_def]
  split_ifs
  · exact hν _
  · exact hν _
  · have h1 := hν ⟨j.1 - 1, by omega⟩
    have h2 := hν ⟨j.1, by omega⟩
    linarith

theorem nodeArtificialViscosity1D_le {N : ℕ} (hN : 0 < N) {νCell : Fin N → ℝ} {B : ℝ}
    (hν : ∀ k : Fin N, νCell k ≤ B) (j : Fin (N + 1)) :
    nodeArtificialViscosity1D hN νCell j ≤ B := by
  rw [nodeArtificialViscosity1D_def]
  split_ifs
  · exact hν _
  · exact hν _
  · have h1 := hν ⟨j.1 - 1, by omega⟩
    have h2 := hν ⟨j.1, by omega⟩
    linarith

end ViscosityPipeline

/-! ### Smoothness Preservation and Shock-Wave Saturation (§4.2, L134–154) -/

section SmoothnessAndShockAnalysis

/-- Nonnegativity of `eulerMaxCharSpeed1D γ W = |v(W)| + c_s(W)`. -/
theorem eulerMaxCharSpeed1D_nonneg (γ : ℝ) (W : Fin 3 → ℝ) :
    0 ≤ eulerMaxCharSpeed1D γ W := by
  rw [eulerMaxCharSpeed1D_apply]
  exact add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- Boundedness of the cellular artificial viscosity (`eq:rcv_vh`):
`0 ≤ ν_{j+1/2}^n ≤ h v_max(W̄_{j+1/2}^n) / 4`. -/
theorem cellArtificialViscosity1D_mem_Icc {N : ℕ} (hN : 0 < N) (γ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (z₀ : ℝ) (WCell : Fin N → Fin 3 → ℝ) (Z : Fin N → ℝ) (j : Fin N) :
    0 ≤ cellArtificialViscosity1D hN γ h z₀ WCell Z j ∧
      cellArtificialViscosity1D hN γ h z₀ WCell Z j ≤
        h * eulerMaxCharSpeed1D γ (WCell j) / 4 := by
  rw [cellArtificialViscosity1D_apply]
  have hv : 0 ≤ h * eulerMaxCharSpeed1D γ (WCell j) / 4 :=
    div_nonneg (mul_nonneg hh (eulerMaxCharSpeed1D_nonneg γ (WCell j))) (by norm_num)
  have hm := smoothIndicator1D_mem_Icc
    (fun k ↦ sharpenIndicator_mem_Icc z₀ (normalizeIndicator1D hN Z k)) j
  exact ⟨mul_nonneg hv hm.1, mul_le_of_le_one_right hv hm.2⟩

/-- Quadratic sharpening bound (`section_rcv.tex` L144–147): for `0 < z₀` and `0 ≤ z`,
`S(z) = 1/2 - (1/2) cos(π min(z / z₀, 1)) ≤ (π² / (4 z₀²)) z²`. -/
theorem sharpenIndicator_le_sq {z₀ z : ℝ} (hz₀ : 0 < z₀) (hz : 0 ≤ z) :
    sharpenIndicator z₀ z ≤ (Real.pi ^ 2 / (4 * z₀ ^ 2)) * z ^ 2 := by
  rw [sharpenIndicator_apply]
  set θ := Real.pi * min (z / z₀) 1
  have hcos_id : (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.cos θ = Real.sin (θ / 2) ^ 2 := by
    have h2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
    have hpyth := Real.cos_sq_add_sin_sq (θ / 2)
    rw [h2, Real.cos_two_mul]
    linarith
  have hθ_nonneg : 0 ≤ θ :=
    mul_nonneg Real.pi_pos.le (le_min (div_nonneg hz hz₀.le) zero_le_one)
  have hθ_le_pi : θ ≤ Real.pi :=
    mul_le_of_le_one_right Real.pi_pos.le (min_le_right _ _)
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
  have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 / 4 := by
    calc Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := pow_le_pow_left₀ hsin_nonneg hsin_le 2
      _ = θ ^ 2 / 4 := by ring
  have hθ_le : θ ≤ Real.pi * (z / z₀) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le
  have hθ_sq : θ ^ 2 / 4 ≤ (Real.pi ^ 2 / (4 * z₀ ^ 2)) * z ^ 2 := by
    have hpow := pow_le_pow_left₀ hθ_nonneg hθ_le 2
    calc θ ^ 2 / 4 ≤ (Real.pi * (z / z₀)) ^ 2 / 4 :=
          div_le_div_of_nonneg_right hpow (by norm_num)
      _ = (Real.pi ^ 2 / (4 * z₀ ^ 2)) * z ^ 2 := by ring
  rw [hcos_id]
  exact hsin_sq.trans hθ_sq

/-- General asymptotic scaling of the smoothed indicator `M ∘ S ∘ N`: if `0 < z₀`, `0 ≤ h`, and
`0 ≤ Z_k ≤ C_Z h^p` for all `k`, then
`((M ∘ S ∘ N)(Z))_{j+1/2} ≤ (π² C_Z² / (4 z₀²)) h^{2p}`. -/
theorem smoothIndicator1D_scaling_bound {N : ℕ} (hN : 0 < N) {z₀ h C_Z : ℝ} {p : ℕ}
    (hz₀ : 0 < z₀) (_hh : 0 ≤ h) {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ C_Z * h ^ p) (j : Fin N) :
    smoothIndicator1D (fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN Z k)) j ≤
      (Real.pi ^ 2 * C_Z ^ 2 / (4 * z₀ ^ 2)) * h ^ (2 * p) := by
  refine smoothIndicator1D_le (fun k ↦ ?_) j
  have hnorm_nonneg : 0 ≤ normalizeIndicator1D hN Z k :=
    normalizeIndicator1D_nonneg hN (fun i ↦ (hZ i).1) k
  have hnorm_le : normalizeIndicator1D hN Z k ≤ C_Z * h ^ p :=
    (normalizeIndicator1D_le_self hN (hZ k).1).trans (hZ k).2
  have hsq_le : normalizeIndicator1D hN Z k ^ 2 ≤ (C_Z * h ^ p) ^ 2 :=
    pow_le_pow_left₀ hnorm_nonneg hnorm_le 2
  calc sharpenIndicator z₀ (normalizeIndicator1D hN Z k)
      ≤ (Real.pi ^ 2 / (4 * z₀ ^ 2)) * normalizeIndicator1D hN Z k ^ 2 :=
        sharpenIndicator_le_sq hz₀ hnorm_nonneg
    _ ≤ (Real.pi ^ 2 / (4 * z₀ ^ 2)) * (C_Z * h ^ p) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (by positivity)
    _ = (Real.pi ^ 2 * C_Z ^ 2 / (4 * z₀ ^ 2)) * (h ^ p) ^ 2 := by ring
    _ = (Real.pi ^ 2 * C_Z ^ 2 / (4 * z₀ ^ 2)) * h ^ (2 * p) := by
        rw [← pow_mul, Nat.mul_comm p 2]

/-- General asymptotic scaling of the cellular artificial viscosity: if `0 ≤ Z_k ≤ C_Z h^p` for
all `k` and `v_max(W̄_{j+1/2}) ≤ vMax` (`0 < z₀`, `0 ≤ h`), then
`ν_{j+1/2} ≤ (π² C_Z² vMax / (16 z₀²)) h^{2p + 1}`. -/
theorem cellArtificialViscosity1D_scaling_bound {N : ℕ} (hN : 0 < N) {γ h z₀ C_Z vMax : ℝ}
    {p : ℕ} (hz₀ : 0 < z₀) (hh : 0 ≤ h) {WCell : Fin N → Fin 3 → ℝ} {Z : Fin N → ℝ}
    (hv : ∀ k : Fin N, eulerMaxCharSpeed1D γ (WCell k) ≤ vMax)
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ C_Z * h ^ p) (j : Fin N) :
    cellArtificialViscosity1D hN γ h z₀ WCell Z j ≤
      (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * h ^ (2 * p + 1) := by
  rw [cellArtificialViscosity1D_apply]
  have hm_nonneg : 0 ≤
      smoothIndicator1D (fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN Z k)) j :=
    smoothIndicator1D_nonneg
      (fun k ↦ sharpenIndicator_nonneg z₀ (normalizeIndicator1D hN Z k)) j
  have hm_le := smoothIndicator1D_scaling_bound hN hz₀ hh hZ j
  have hv_nonneg : 0 ≤ eulerMaxCharSpeed1D γ (WCell j) :=
    eulerMaxCharSpeed1D_nonneg γ (WCell j)
  have hpref_le : h * eulerMaxCharSpeed1D γ (WCell j) / 4 ≤ h * vMax / 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hv j) hh) (by norm_num)
  calc (h * eulerMaxCharSpeed1D γ (WCell j) / 4) *
          smoothIndicator1D (fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN Z k)) j
      ≤ (h * vMax / 4) * ((Real.pi ^ 2 * C_Z ^ 2 / (4 * z₀ ^ 2)) * h ^ (2 * p)) :=
        mul_le_mul hpref_le hm_le hm_nonneg (div_nonneg (mul_nonneg hh (hv_nonneg.trans (hv j)))
          (by norm_num))
    _ = (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * (h ^ (2 * p) * h) := by ring
    _ = (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * h ^ (2 * p + 1) := by
        rw [pow_succ h (2 * p)]

/-- Smooth-flow `O(h^6)` scaling of the smoothed indicator (`section_rcv.tex` L135–148):
when `0 < z₀`, `0 ≤ h`, and `0 ≤ Z_k ≤ C_Z h³`,
`((M ∘ S ∘ N)(Z))_{j+1/2} ≤ (π² C_Z² / (4 z₀²)) h⁶`. -/
theorem smoothIndicator1D_smooth_flow_bound {N : ℕ} (hN : 0 < N) {z₀ h C_Z : ℝ}
    (hz₀ : 0 < z₀) (hh : 0 ≤ h) {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ C_Z * h ^ 3) (j : Fin N) :
    smoothIndicator1D (fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN Z k)) j ≤
      (Real.pi ^ 2 * C_Z ^ 2 / (4 * z₀ ^ 2)) * h ^ 6 := by
  simpa using smoothIndicator1D_scaling_bound hN hz₀ hh hZ j

/-- Smooth-flow `O(h^7)` artificial viscosity preservation (`section_rcv.tex` L135–148):
when `0 ≤ Z_k ≤ C_Z h³`, `ν_{j+1/2}^n ≤ (π² C_Z² vMax / (16 z₀²)) h⁷`, which does not degrade
the formal fourth-order accuracy of the HV method. -/
theorem cellArtificialViscosity1D_smooth_flow_bound {N : ℕ} (hN : 0 < N) {γ h z₀ C_Z vMax : ℝ}
    (hz₀ : 0 < z₀) (hh : 0 ≤ h) {WCell : Fin N → Fin 3 → ℝ} {Z : Fin N → ℝ}
    (hv : ∀ k : Fin N, eulerMaxCharSpeed1D γ (WCell k) ≤ vMax)
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ C_Z * h ^ 3) (j : Fin N) :
    cellArtificialViscosity1D hN γ h z₀ WCell Z j ≤
      (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * h ^ 7 := by
  simpa using cellArtificialViscosity1D_scaling_bound hN hz₀ hh hv hZ j

/-- Smooth-flow `O(h^7)` upper bound for the nodal artificial viscosity (`section_rcv.tex` L84,
L148) inherited by nearest-cell / arithmetic-mean reconstruction from the cellular viscosity. -/
theorem nodeArtificialViscosity1D_smooth_flow_bound {N : ℕ} (hN : 0 < N) {γ h z₀ C_Z vMax : ℝ}
    (hz₀ : 0 < z₀) (hh : 0 ≤ h) {WCell : Fin N → Fin 3 → ℝ} {Z : Fin N → ℝ}
    (hv : ∀ k : Fin N, eulerMaxCharSpeed1D γ (WCell k) ≤ vMax)
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ C_Z * h ^ 3) (j : Fin (N + 1)) :
    nodeArtificialViscosity1D hN (cellArtificialViscosity1D hN γ h z₀ WCell Z) j ≤
      (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * h ^ 7 :=
  nodeArtificialViscosity1D_le hN
    (fun k ↦ cellArtificialViscosity1D_smooth_flow_bound hN hz₀ hh hv hZ k) j

/-- Startup `n = 0` viscosity scaling (`section_rcv.tex` L149): when `0 ≤ Z_k^0 ≤ C_Z h`,
the smoothed indicator is `O(h²)` and `ν_{j+1/2}^0 ≤ (π² C_Z² vMax / (16 z₀²)) h³`. -/
theorem cellArtificialViscosity1D_startup_zero_bound {N : ℕ} (hN : 0 < N) {γ h z₀ C_Z vMax : ℝ}
    (hz₀ : 0 < z₀) (hh : 0 ≤ h) {WCell : Fin N → Fin 3 → ℝ} {Z : Fin N → ℝ}
    (hv : ∀ k : Fin N, eulerMaxCharSpeed1D γ (WCell k) ≤ vMax)
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ C_Z * h ^ 1) (j : Fin N) :
    cellArtificialViscosity1D hN γ h z₀ WCell Z j ≤
      (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * h ^ 3 := by
  simpa using cellArtificialViscosity1D_scaling_bound hN hz₀ hh hv hZ j

/-- Startup `n = 1` viscosity scaling (`section_rcv.tex` L149): with first-order BDF1 at `n = 1`,
`0 ≤ Z_k^1 ≤ C_Z h²` gives `((M ∘ S ∘ N)(Z^1))_{j+1/2} = O(h⁴)` and
`ν_{j+1/2}^1 ≤ (π² C_Z² vMax / (16 z₀²)) h⁵`. -/
theorem cellArtificialViscosity1D_startup_one_bound {N : ℕ} (hN : 0 < N) {γ h z₀ C_Z vMax : ℝ}
    (hz₀ : 0 < z₀) (hh : 0 ≤ h) {WCell : Fin N → Fin 3 → ℝ} {Z : Fin N → ℝ}
    (hv : ∀ k : Fin N, eulerMaxCharSpeed1D γ (WCell k) ≤ vMax)
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ C_Z * h ^ 2) (j : Fin N) :
    cellArtificialViscosity1D hN γ h z₀ WCell Z j ≤
      (Real.pi ^ 2 * C_Z ^ 2 * vMax / (16 * z₀ ^ 2)) * h ^ 5 := by
  simpa using cellArtificialViscosity1D_scaling_bound hN hz₀ hh hv hZ j

/-- Shock-wave saturation of the cosine sharpener (`section_rcv.tex` L152): whenever `0 < z₀` and
the normalized indicator `z = N(Z)_{j+1/2}` satisfies `z₀ ≤ z` (e.g. `Z_{j+1/2} ≥ z₀` when
`max_k Z_{k+1/2} ≤ 1`, or `Z_{j+1/2} ≥ z₀ * max(1, max_k Z_{k+1/2})` in general),
`min (z / z₀) 1 = 1` and hence `S(z) = 1`. -/
theorem sharpenIndicator_eq_one_of_le {z₀ z : ℝ} (hz₀ : 0 < z₀) (hz : z₀ ≤ z) :
    sharpenIndicator z₀ z = 1 := by
  rw [sharpenIndicator_apply]
  have h1 : 1 ≤ z / z₀ := (one_le_div hz₀).mpr hz
  rw [min_eq_right h1, mul_one, Real.cos_pi]
  ring

private lemma smoothMaxStep1D_eq_one_of_ball {N : ℕ} (j : Fin N) (r : ℕ)
    {Z : Fin N → ℝ} (hZ_le : ∀ k : Fin N, Z k ≤ 1)
    (hZ_one : ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r → Z k = 1) :
    ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r + 1 → smoothMaxStep1D Z k = 1 := by
  intro k hk
  have hjlt := j.isLt
  have hklt := k.isLt
  refine le_antisymm (smoothMaxStep1D_le hZ_le k) ?_
  rw [smoothMaxStep1D_def]
  split_ifs with hN hk0 hkN
  · have hkj : k = j := Fin.ext (by omega)
    have hj1 : Z j = 1 := hZ_one j (by simp)
    rw [hkj, hj1]
  · by_cases hjr : Int.natAbs ((0 : ℤ) - (j : ℤ)) ≤ r
    · have h0 : Z ⟨0, by omega⟩ = 1 := hZ_one ⟨0, by omega⟩ hjr
      exact le_max_of_le_left h0.ge
    · have h1 : Z ⟨1, by omega⟩ = 1 := hZ_one ⟨1, by omega⟩ (by dsimp; omega)
      exact le_max_of_le_right h1.ge
  · by_cases hjr : Int.natAbs (((N - 1 : ℕ) : ℤ) - (j : ℤ)) ≤ r
    · have hN1 : Z ⟨N - 1, by omega⟩ = 1 := hZ_one ⟨N - 1, by omega⟩ hjr
      exact le_max_of_le_right hN1.ge
    · have hN2 : Z ⟨N - 2, by omega⟩ = 1 := hZ_one ⟨N - 2, by omega⟩ (by dsimp; omega)
      exact le_max_of_le_left hN2.ge
  · by_cases hkr : Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r
    · exact le_max_of_le_right (le_max_of_le_left (hZ_one k hkr).ge)
    · by_cases hkj : k.1 ≤ j.1
      · have hkp : Z ⟨k.1 + 1, by omega⟩ = 1 := hZ_one ⟨k.1 + 1, by omega⟩ (by dsimp; omega)
        exact le_max_of_le_right (le_max_of_le_right hkp.ge)
      · have hkm : Z ⟨k.1 - 1, by omega⟩ = 1 := hZ_one ⟨k.1 - 1, by omega⟩ (by dsimp; omega)
        exact le_max_of_le_left hkm.ge

private lemma smoothAveStep1D_eq_one_of_ball {N : ℕ} (j : Fin N) (r : ℕ)
    {Z : Fin N → ℝ}
    (hZ_one : ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r + 1 → Z k = 1) :
    ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ r → smoothAveStep1D Z k = 1 := by
  intro k hk
  have hjlt := j.isLt
  have hklt := k.isLt
  rw [smoothAveStep1D_def]
  split_ifs with hN hk0 hkN
  · exact hZ_one k (by omega)
  · have h0 : Z ⟨0, by omega⟩ = 1 := hZ_one ⟨0, by omega⟩ (by dsimp; omega)
    have h1 : Z ⟨1, by omega⟩ = 1 := hZ_one ⟨1, by omega⟩ (by dsimp; omega)
    rw [h0, h1]
    norm_num
  · have hN2 : Z ⟨N - 2, by omega⟩ = 1 := hZ_one ⟨N - 2, by omega⟩ (by dsimp; omega)
    have hN1 : Z ⟨N - 1, by omega⟩ = 1 := hZ_one ⟨N - 1, by omega⟩ (by dsimp; omega)
    rw [hN2, hN1]
    norm_num
  · have hkm : Z ⟨k.1 - 1, by omega⟩ = 1 := hZ_one ⟨k.1 - 1, by omega⟩ (by dsimp; omega)
    have hk1 : Z k = 1 := hZ_one k (by omega)
    have hkp : Z ⟨k.1 + 1, by omega⟩ = 1 := hZ_one ⟨k.1 + 1, by omega⟩ (by dsimp; omega)
    rw [hkm, hk1, hkp]
    norm_num

private lemma smoothMaxStep1D_eq_zero_of_outside {N : ℕ} (j : Fin N) (r : ℕ)
    {Z : Fin N → ℝ}
    (hZ_zero : ∀ k : Fin N, r ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) → Z k = 0) :
    ∀ k : Fin N, r + 1 ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) → smoothMaxStep1D Z k = 0 := by
  intro k hk
  have hjlt := j.isLt
  have hklt := k.isLt
  rw [smoothMaxStep1D_def]
  split_ifs with hN hk0 hkN
  · exact hZ_zero k (by omega)
  · have h0 : Z ⟨0, by omega⟩ = 0 := hZ_zero ⟨0, by omega⟩ (by dsimp; omega)
    have h1 : Z ⟨1, by omega⟩ = 0 := hZ_zero ⟨1, by omega⟩ (by dsimp; omega)
    rw [h0, h1, max_self]
  · have hN2 : Z ⟨N - 2, by omega⟩ = 0 := hZ_zero ⟨N - 2, by omega⟩ (by dsimp; omega)
    have hN1 : Z ⟨N - 1, by omega⟩ = 0 := hZ_zero ⟨N - 1, by omega⟩ (by dsimp; omega)
    rw [hN2, hN1, max_self]
  · have hkm : Z ⟨k.1 - 1, by omega⟩ = 0 := hZ_zero ⟨k.1 - 1, by omega⟩ (by dsimp; omega)
    have hk0' : Z k = 0 := hZ_zero k (by omega)
    have hkp : Z ⟨k.1 + 1, by omega⟩ = 0 := hZ_zero ⟨k.1 + 1, by omega⟩ (by dsimp; omega)
    rw [hkm, hk0', hkp, max_self, max_self]

private lemma smoothAveStep1D_eq_zero_of_outside {N : ℕ} (j : Fin N) (r : ℕ)
    {Z : Fin N → ℝ}
    (hZ_zero : ∀ k : Fin N, r ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) → Z k = 0) :
    ∀ k : Fin N, r + 1 ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) → smoothAveStep1D Z k = 0 := by
  intro k hk
  have hjlt := j.isLt
  have hklt := k.isLt
  rw [smoothAveStep1D_def]
  split_ifs with hN hk0 hkN
  · exact hZ_zero k (by omega)
  · have h0 : Z ⟨0, by omega⟩ = 0 := hZ_zero ⟨0, by omega⟩ (by dsimp; omega)
    have h1 : Z ⟨1, by omega⟩ = 0 := hZ_zero ⟨1, by omega⟩ (by dsimp; omega)
    rw [h0, h1]
    norm_num
  · have hN2 : Z ⟨N - 2, by omega⟩ = 0 := hZ_zero ⟨N - 2, by omega⟩ (by dsimp; omega)
    have hN1 : Z ⟨N - 1, by omega⟩ = 0 := hZ_zero ⟨N - 1, by omega⟩ (by dsimp; omega)
    rw [hN2, hN1]
    norm_num
  · have hkm : Z ⟨k.1 - 1, by omega⟩ = 0 := hZ_zero ⟨k.1 - 1, by omega⟩ (by dsimp; omega)
    have hk0' : Z k = 0 := hZ_zero k (by omega)
    have hkp : Z ⟨k.1 + 1, by omega⟩ = 0 := hZ_zero ⟨k.1 + 1, by omega⟩ (by dsimp; omega)
    rw [hkm, hk0', hkp]
    norm_num

/-- Localized shock-wave von Neumann–Richtmyer saturation (`section_rcv.tex` L152): whenever
`0 < z₀ ≤ 1` and `z₀ ≤ N(Z)_{k+1/2}` on the 3-cell core neighborhood `|k - j| ≤ 1`, two passes
of `M_max` expand the saturated region to `|k - j| ≤ 3` and three passes of `M_ave` preserve
unit value down to cell `j`, so `ν_{j+1/2}^n = h v_max(W̄_{j+1/2}^n) / 4`. -/
theorem cellArtificialViscosity1D_eq_vonNeumannRichtmyer {N : ℕ} (hN : 0 < N)
    {γ h z₀ : ℝ} (hz₀ : 0 < z₀) (_hz₀1 : z₀ ≤ 1) (WCell : Fin N → Fin 3 → ℝ)
    {Z : Fin N → ℝ} (j : Fin N)
    (hZ : ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 1 → z₀ ≤ normalizeIndicator1D hN Z k) :
    cellArtificialViscosity1D hN γ h z₀ WCell Z j =
      h * eulerMaxCharSpeed1D γ (WCell j) / 4 := by
  rw [cellArtificialViscosity1D_apply, smoothIndicator1D_def]
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  set s₀ : Fin N → ℝ := fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN Z k)
  have hs₀_le : ∀ k : Fin N, s₀ k ≤ 1 := fun k ↦ sharpenIndicator_le_one _ _
  have hs₀_ball : ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 1 → s₀ k = 1 :=
    fun k hk ↦ sharpenIndicator_eq_one_of_le hz₀ (hZ k hk)
  have hs₁_le : ∀ k : Fin N, smoothMaxStep1D s₀ k ≤ 1 := fun k ↦ smoothMaxStep1D_le hs₀_le k
  have hs₁_ball : ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 2 → smoothMaxStep1D s₀ k = 1 :=
    smoothMaxStep1D_eq_one_of_ball j 1 hs₀_le hs₀_ball
  have hs₂_ball :
      ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 3 →
        smoothMaxStep1D (smoothMaxStep1D s₀) k = 1 :=
    smoothMaxStep1D_eq_one_of_ball j 2 hs₁_le hs₁_ball
  have ha₁_ball :
      ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 2 →
        smoothAveStep1D (smoothMaxStep1D (smoothMaxStep1D s₀)) k = 1 :=
    smoothAveStep1D_eq_one_of_ball j 2 hs₂_ball
  have ha₂_ball :
      ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 1 →
        smoothAveStep1D (smoothAveStep1D (smoothMaxStep1D (smoothMaxStep1D s₀))) k = 1 :=
    smoothAveStep1D_eq_one_of_ball j 1 ha₁_ball
  have ha₃_ball :
      ∀ k : Fin N, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 0 →
        smoothAveStep1D (smoothAveStep1D (smoothAveStep1D
          (smoothMaxStep1D (smoothMaxStep1D s₀)))) k = 1 :=
    smoothAveStep1D_eq_one_of_ball j 0 ha₂_ball
  have hj_ind :
      smoothAveStep1D (smoothAveStep1D (smoothAveStep1D
        (smoothMaxStep1D (smoothMaxStep1D s₀)))) j = 1 :=
    ha₃_ball j (by simp)
  rw [hj_ind, mul_one]

/-- Non-vacuity witness for localized von Neumann–Richtmyer saturation (`section_rcv.tex` L152):
on a `15`-cell grid with `z₀ = 1 / 25` and a 3-cell shock core supported at `{6, 7, 8}`,
cell `7` saturates to `h v_max(W̄_{7+1/2}) / 4` while the smooth exterior boundary cells `0` and
`14` retain exact zero artificial viscosity. -/
theorem cellArtificialViscosity1D_vonNeumannRichtmyer_localized_nonvacuous
    (γ h : ℝ) (_hh : 0 ≤ h) (WCell : Fin 15 → Fin 3 → ℝ) :
    let j : Fin 15 := ⟨7, by decide⟩
    let z₀ : ℝ := 1 / 25
    let Z : Fin 15 → ℝ := fun k ↦ if Int.natAbs ((k : ℤ) - 7) ≤ 1 then 1 else 0
    (0 < z₀ ∧ z₀ ≤ 1) ∧
      (∀ k : Fin 15, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 1 →
        z₀ ≤ normalizeIndicator1D (by decide : 0 < 15) Z k) ∧
      cellArtificialViscosity1D (by decide : 0 < 15) γ h z₀ WCell Z j =
        h * eulerMaxCharSpeed1D γ (WCell j) / 4 ∧
      cellArtificialViscosity1D (by decide : 0 < 15) γ h z₀ WCell Z ⟨0, by decide⟩ = 0 ∧
      cellArtificialViscosity1D (by decide : 0 < 15) γ h z₀ WCell Z ⟨14, by decide⟩ = 0 := by
  intro j z₀ Z
  have hN15 : 0 < 15 := by decide
  have hz₀_pos : 0 < z₀ := by dsimp [z₀]; norm_num
  have hz₀_le : z₀ ≤ 1 := by dsimp [z₀]; norm_num
  have hsup_le : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN15⟩⟩) Z ≤ 1 := by
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    dsimp [Z]
    split_ifs <;> norm_num
  have hmax : max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN15⟩⟩) Z) = 1 :=
    le_antisymm (max_le le_rfl hsup_le) (le_max_left _ _)
  have hnorm : ∀ k : Fin 15, normalizeIndicator1D hN15 Z k = Z k := fun k ↦ by
    rw [normalizeIndicator1D_def, hmax, div_one]
  have hcore :
      ∀ k : Fin 15, Int.natAbs ((k : ℤ) - (j : ℤ)) ≤ 1 →
        z₀ ≤ normalizeIndicator1D hN15 Z k := by
    intro k hk
    rw [hnorm k]
    have hk7 : Int.natAbs ((k : ℤ) - 7) ≤ 1 := by simpa [j] using hk
    dsimp [Z]
    split_ifs
    exact hz₀_le
  have hvnr :
      cellArtificialViscosity1D hN15 γ h z₀ WCell Z j =
        h * eulerMaxCharSpeed1D γ (WCell j) / 4 :=
    cellArtificialViscosity1D_eq_vonNeumannRichtmyer hN15 hz₀_pos hz₀_le WCell j hcore
  set s₀ : Fin 15 → ℝ := fun k ↦ sharpenIndicator z₀ (normalizeIndicator1D hN15 Z k)
  have hs₀_zero : ∀ k : Fin 15, 2 ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) → s₀ k = 0 := by
    intro k hk
    have hk7 : ¬ Int.natAbs ((k : ℤ) - 7) ≤ 1 := by dsimp [j] at hk; omega
    have hZk : Z k = 0 := by
      dsimp [Z]
      split_ifs
      rfl
    dsimp [s₀]
    rw [hnorm k, hZk, sharpenIndicator_zero]
  have hs₁_zero :
      ∀ k : Fin 15, 3 ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) → smoothMaxStep1D s₀ k = 0 :=
    smoothMaxStep1D_eq_zero_of_outside j 2 hs₀_zero
  have hs₂_zero :
      ∀ k : Fin 15, 4 ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) →
        smoothMaxStep1D (smoothMaxStep1D s₀) k = 0 :=
    smoothMaxStep1D_eq_zero_of_outside j 3 hs₁_zero
  have ha₁_zero :
      ∀ k : Fin 15, 5 ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) →
        smoothAveStep1D (smoothMaxStep1D (smoothMaxStep1D s₀)) k = 0 :=
    smoothAveStep1D_eq_zero_of_outside j 4 hs₂_zero
  have ha₂_zero :
      ∀ k : Fin 15, 6 ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) →
        smoothAveStep1D (smoothAveStep1D (smoothMaxStep1D (smoothMaxStep1D s₀))) k = 0 :=
    smoothAveStep1D_eq_zero_of_outside j 5 ha₁_zero
  have ha₃_zero :
      ∀ k : Fin 15, 7 ≤ Int.natAbs ((k : ℤ) - (j : ℤ)) →
        smoothAveStep1D (smoothAveStep1D (smoothAveStep1D
          (smoothMaxStep1D (smoothMaxStep1D s₀)))) k = 0 :=
    smoothAveStep1D_eq_zero_of_outside j 6 ha₂_zero
  have h0 : cellArtificialViscosity1D hN15 γ h z₀ WCell Z ⟨0, by decide⟩ = 0 := by
    rw [cellArtificialViscosity1D_apply, smoothIndicator1D_def]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [ha₃_zero ⟨0, by decide⟩ (by decide), mul_zero]
  have h14 : cellArtificialViscosity1D hN15 γ h z₀ WCell Z ⟨14, by decide⟩ = 0 := by
    rw [cellArtificialViscosity1D_apply, smoothIndicator1D_def]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [ha₃_zero ⟨14, by decide⟩ (by decide), mul_zero]
  exact ⟨⟨hz₀_pos, hz₀_le⟩, hcore, hvnr, h0, h14⟩

/-- Asymptotic threshold condition (`section_rcv.tex` L153): in smooth flow with
`0 ≤ Z_k ≤ C_Z h³` (`0 < z₀`, `0 < C_Z`), if the mesh size satisfies `0 ≤ h` and
`h ≤ (z₀ / C_Z) ^ (1 / 3)`, then `N(Z)_k ≤ z₀`, so the normalized indicator remains in the
smooth-flow regime `[0, z₀]` rather than saturating to the von Neumann–Richtmyer limit. -/
theorem shockIndicator1D_le_z0_of_h_le {N : ℕ} (hN : 0 < N) {z₀ C_Z h : ℝ}
    (hz₀ : 0 < z₀) (hC : 0 < C_Z) {Z : Fin N → ℝ}
    (hZ : ∀ k : Fin N, 0 ≤ Z k ∧ Z k ≤ C_Z * h ^ 3) (hh0 : 0 ≤ h)
    (hh : h ≤ (z₀ / C_Z) ^ ((1 : ℝ) / 3)) (k : Fin N) :
    normalizeIndicator1D hN Z k ≤ z₀ := by
  have hbase : 0 ≤ z₀ / C_Z := div_nonneg hz₀.le hC.le
  have hpow : h ^ 3 ≤ ((z₀ / C_Z) ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ hh0 hh 3
  have hrpow : ((z₀ / C_Z) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = z₀ / C_Z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase,
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  calc normalizeIndicator1D hN Z k
      ≤ Z k := normalizeIndicator1D_le_self hN (hZ k).1
    _ ≤ C_Z * h ^ 3 := (hZ k).2
    _ ≤ C_Z * ((z₀ / C_Z) ^ ((1 : ℝ) / 3)) ^ 3 := mul_le_mul_of_nonneg_left hpow hC.le
    _ = C_Z * (z₀ / C_Z) := by rw [hrpow]
    _ = z₀ := mul_div_cancel₀ z₀ hC.ne'

end SmoothnessAndShockAnalysis

end Papers.arxiv_2308_10357
