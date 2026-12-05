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

public import Papers.arxiv_2312_02881.Scheme2D
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-Time Divergence-Free Preservation and 2-D Well-Balancedness

This module completes the analysis of the two-dimensional semi-discrete divergence-free
flux-globalization well-balanced path-conservative central-upwind (WB PCCU) scheme in Alina
Chertock, Alexander Kurganov, Michael Redle, and Vladimir Zeitlin (`arXiv:2312.02881v1`),
formalized under standard Lean axioms:

1. **Continuous-time ODE trajectory divergence-free preservation**
   (`ode_trajectory_preserves_divFree2D`): proves that every classical trajectory
   $W : \mathbb{R} \to \mathbb{Z} \to \mathbb{Z} \to \mathrm{Fin}\, 7 \to \mathbb{R}$ of the
   semi-discrete 2-D WB PCCU ODE system on $[0, T]$ with bounded interface wave speeds/velocities
   and bounded $\bar A_{j,k} + \bar B_{j,k}$ preserves both $\bar A_{j,k}(t) + \bar B_{j,k}(t) = 0$
   and the scaled local magnetic divergence $((h a)_x)_{j,k} + ((h b)_y)_{j,k} = 0$ for all
   $t \in [0, T]$ and $(j, k) \in \mathbb{Z}^2$.
2. **2-D quasi-1-D well-balancedness** (`discreteK2D_const_of_steadyX`,
   `discreteK2D_const_of_steadyY`, `semiDiscreteRHS2D_eq_zero_of_quasi1DSteadyX`,
   `semiDiscreteRHS2D_eq_zero_of_quasi1DSteadyY`): proves unconditional constancy of all 5
   components of the discrete globalized fluxes $(\bm K^x)^{\mathrm{E,W}}$ and
   $(\bm K^y)^{\mathrm{N,S}}$ across all cells and interfaces via the tangential nullspaces of
   $M^y(\bm U)$ and $M^x(\bm U)$, together with exact 7-component vanishing of `semiDiscreteRHS2D`
   under transverse interface continuity (including all constant and affine tangential profiles
   such as Example 5) and consistent normal cubic branch selection.
3. **Example 5 analytical steady state and transverse quadratic-shear counterexample**:
   verifies exact preservation `semiDiscreteRHS2D = 0` on the analytical moving-water steady state
   of Example 5 (`example5_semiDiscreteRHS2D_eq_zero`), and exhibits a smooth positive-depth
   stationary solution with quadratic zonal shear $u(x, y) = y^2$ satisfying `(3.12)` and `(3.27)`
   (`\label{3.29a}`) with constant $(\bm K^{x,y})^{\mathrm{E,W,N,S}}$ yet `semiDiscreteRHS2D ≠ 0`
   due to generalized minmod jump in transverse numerical diffusion
   (`exists_quadraticShear_semiDiscreteRHS2D_ne_zero`).

## Source correspondence

- `main-v.tex` (`arXiv:2312.02881v1`): Theorem 3.3 (`\label{thm3.5}`,
  lines 941–948), Section 3.2.3 Theorem 3.5 (`\label{thm3.4}`, Equation `(3.27)` / `\label{3.29a}`,
  lines 1117–1168), and Section 4.2 Example 5 (Equation `(4.8)` / `\label{5.1}`, lines 1588–1609).

## Formalization notes

- Theorem 3.5 (`\label{thm3.4}`, lines 1119–1168) proves constancy of $(\bm K^x)^{\mathrm{E,W}}$ and
  $(\bm K^y)^{\mathrm{N,S}}$ under `(3.27)` (`\label{3.29a}`) without checking
  $\widehat{\bm W}^{\,\mathrm{N}}_{j,k} = \widehat{\bm W}^{\,\mathrm{S}}_{j,k+1}$ (or matching
  normal cubic roots); for smooth nonlinear transverse shear profiles $u(y)$, generalized minmod
  reconstruction produces $u^{\mathrm{N}}_{j,k} \neq u^{\mathrm{S}}_{j,k+1}$ and nonzero numerical
  diffusion; see `exists_quadraticShear_semiDiscreteRHS2D_ne_zero` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_02881

noncomputable section

/-! ### 1. Continuous-Time Semi-Discrete Divergence-Free Preservation -/

private lemma abs_pccuDivFlux_le {sP sM uM uP dM dP V C : ℝ}
    (hsP0 : 0 ≤ sP) (hsM0 : sM ≤ 0) (hs : 0 < sP - sM) (hV0 : 0 ≤ V)
    (huM : |uM| ≤ V) (huP : |uP| ≤ V) (hsPV : sP ≤ V) (hdM : |dM| ≤ C) (hdP : |dP| ≤ C) :
    |(sP * (uM * dM) - sM * (uP * dP)) / (sP - sM) +
      sP * sM / (sP - sM) * (dP - dM)| ≤ 3 * V * C := by
  set α := sP / (sP - sM)
  set β := (-sM) / (sP - sM)
  have hα0 : 0 ≤ α := div_nonneg hsP0 hs.le
  have hβ0 : 0 ≤ β := div_nonneg (neg_nonneg.mpr hsM0) hs.le
  have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hs.ne']; ring
  have hβ1 : β ≤ 1 := by linarith
  have hrew : (sP * (uM * dM) - sM * (uP * dP)) / (sP - sM) +
      sP * sM / (sP - sM) * (dP - dM) =
      (α * (uM * dM) + β * (uP * dP)) - sP * β * (dP - dM) := by
    dsimp only [α, β]; field_simp [hs.ne']; ring
  rw [hrew]
  have h1 : |α * (uM * dM)| ≤ α * (V * C) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hα0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul huM hdM (abs_nonneg _) hV0) hα0
  have h2 : |β * (uP * dP)| ≤ β * (V * C) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
    exact mul_le_mul_of_nonneg_left (mul_le_mul huP hdP (abs_nonneg _) hV0) hβ0
  have h3 : |sP * β * (dP - dM)| ≤ V * 1 * (2 * C) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hsP0, abs_of_nonneg hβ0]
    have hdiff : |dP - dM| ≤ 2 * C := by linarith [abs_sub dP dM]
    exact mul_le_mul (mul_le_mul hsPV hβ1 hβ0 hV0) hdiff (abs_nonneg _) (by positivity)
  have hsum : |(α * (uM * dM) + β * (uP * dP)) - sP * β * (dP - dM)| ≤
      |α * (uM * dM)| + |β * (uP * dP)| + |sP * β * (dP - dM)| := by
    linarith [abs_sub (α * (uM * dM) + β * (uP * dP)) (sP * β * (dP - dM)),
      abs_add_le (α * (uM * dM)) (β * (uP * dP))]
  have h12 : α * (V * C) + β * (V * C) = V * C := by linear_combination (V * C) * hαβ
  linarith

private lemma abs_semiDiscreteRHS2D_five_add_six_le {g Θ dx dy fHalf V M : ℝ}
    {f vHalf uHalf : ℤ → ℝ} {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ}
    (hg : 0 < g) (hdx : 0 < dx) (hdy : 0 < dy) (hV0 : 0 ≤ V)
    (hM : ∀ m n, |W m n 5 + W m n 6| ≤ M)
    (hhX : ∀ m n, 0 < depth2DE g Θ dx dy f vHalf Z W m n ∨
      0 < depth2DW g Θ dx dy f vHalf Z W (m + 1) n)
    (hhY : ∀ m n, 0 < depth2DN g Θ dx dy fHalf f uHalf Z W m n ∨
      0 < depth2DS g Θ dx dy fHalf f uHalf Z W m (n + 1))
    (hvelX : ∀ m n, |velU (stateU2DE g Θ dx dy f vHalf Z W m n)| ≤ V ∧
      |velU (stateU2DW g Θ dx dy f vHalf Z W (m + 1) n)| ≤ V ∧
      waveSpeed2DXPlus g Θ dx dy f vHalf Z W m n ≤ V)
    (hvelY : ∀ m n, |velV (stateU2DN g Θ dx dy fHalf f uHalf Z W m n)| ≤ V ∧
      |velV (stateU2DS g Θ dx dy fHalf f uHalf Z W m (n + 1))| ≤ V ∧
      waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z W m n ≤ V)
    (j k : ℤ) :
    |semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k 5 +
      semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k 6| ≤
      (6 * V * (1 + max |Θ| (1 / 2)) / dx + 6 * V * (1 + max |Θ| (1 / 2)) / dy) * M := by
  set L := 1 + max |Θ| (1 / 2)
  have hL0 : 0 ≤ L := by dsimp only [L]; positivity
  have hFx (m n : ℤ) :
      |pccuFlux2DX g Θ dx dy f vHalf Z W m n 5 +
        pccuFlux2DX g Θ dx dy f vHalf Z W m n 6| ≤ 3 * V * (L * M) := by
    rw [pccuFlux2DX_five_add_six]
    dsimp only
    have hs_signs : 0 ≤ waveSpeed2DXPlus g Θ dx dy f vHalf Z W m n ∧
        waveSpeed2DXMinus g Θ dx dy f vHalf Z W m n ≤ 0 := by
      rw [waveSpeed2DXPlus_def, waveSpeed2DXMinus_def]
      exact localSpeed_signs _ _ _ _ _ _ _
    have hs_pos : 0 < waveSpeed2DXPlus g Θ dx dy f vHalf Z W m n -
        waveSpeed2DXMinus g Θ dx dy f vHalf Z W m n := by
      rw [waveSpeed2DXPlus_def, waveSpeed2DXMinus_def]
      have hh' : 0 < stateU2DE g Θ dx dy f vHalf Z W m n 0 ∨
          0 < stateU2DW g Θ dx dy f vHalf Z W (m + 1) n 0 := by
        rw [stateU2DE_def, stateU2DW_def, vec5_zero, vec5_zero]
        exact hhX m n
      exact localSpeedPlus_sub_localSpeedMinus_pos hg hh' _ _ _ _
    have hdE : |reconE Θ dx (fun p q ↦ W p q 5) m n + reconE Θ dx (fun p q ↦ W p q 6) m n| ≤
        L * M :=
      (abs_reconE_add_le Θ dx _ _ m n).trans
        (mul_le_mul_of_nonneg_left (max_le (hM _ _) (max_le (hM _ _) (hM _ _))) hL0)
    have hdW : |reconW Θ dx (fun p q ↦ W p q 5) (m + 1) n +
        reconW Θ dx (fun p q ↦ W p q 6) (m + 1) n| ≤ L * M :=
      (abs_reconW_add_le Θ dx _ _ (m + 1) n).trans
        (mul_le_mul_of_nonneg_left (max_le (hM _ _) (max_le (hM _ _) (hM _ _))) hL0)
    obtain ⟨huE, huW, hsPV⟩ := hvelX m n
    exact abs_pccuDivFlux_le hs_signs.1 hs_signs.2 hs_pos hV0 huE huW hsPV hdE hdW
  have hFy (m n : ℤ) :
      |pccuFlux2DY g Θ dx dy fHalf f uHalf Z W m n 5 +
        pccuFlux2DY g Θ dx dy fHalf f uHalf Z W m n 6| ≤ 3 * V * (L * M) := by
    rw [pccuFlux2DY_five_add_six]
    dsimp only
    have hs_signs : 0 ≤ waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z W m n ∧
        waveSpeed2DYMinus g Θ dx dy fHalf f uHalf Z W m n ≤ 0 := by
      rw [waveSpeed2DYPlus_def, waveSpeed2DYMinus_def]
      exact localSpeed_signs _ _ _ _ _ _ _
    have hs_pos : 0 < waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z W m n -
        waveSpeed2DYMinus g Θ dx dy fHalf f uHalf Z W m n := by
      rw [waveSpeed2DYPlus_def, waveSpeed2DYMinus_def]
      have hh' : 0 < stateU2DN g Θ dx dy fHalf f uHalf Z W m n 0 ∨
          0 < stateU2DS g Θ dx dy fHalf f uHalf Z W m (n + 1) 0 := by
        rw [stateU2DN_def, stateU2DS_def, vec5_zero, vec5_zero]
        exact hhY m n
      exact localSpeedPlus_sub_localSpeedMinus_pos hg hh' _ _ _ _
    have hdN : |reconN Θ dy (fun p q ↦ W p q 5) m n + reconN Θ dy (fun p q ↦ W p q 6) m n| ≤
        L * M :=
      (abs_reconN_add_le Θ dy _ _ m n).trans
        (mul_le_mul_of_nonneg_left (max_le (hM _ _) (max_le (hM _ _) (hM _ _))) hL0)
    have hdS : |reconS Θ dy (fun p q ↦ W p q 5) m (n + 1) +
        reconS Θ dy (fun p q ↦ W p q 6) m (n + 1)| ≤ L * M :=
      (abs_reconS_add_le Θ dy _ _ m (n + 1)).trans
        (mul_le_mul_of_nonneg_left (max_le (hM _ _) (max_le (hM _ _) (hM _ _))) hL0)
    obtain ⟨hvN, hvS, hsPV⟩ := hvelY m n
    exact abs_pccuDivFlux_le hs_signs.1 hs_signs.2 hs_pos hV0 hvN hvS hsPV hdN hdS
  set Fx0 := pccuFlux2DX g Θ dx dy f vHalf Z W j k 5 + pccuFlux2DX g Θ dx dy f vHalf Z W j k 6
  set Fx1 := pccuFlux2DX g Θ dx dy f vHalf Z W (j - 1) k 5 +
    pccuFlux2DX g Θ dx dy f vHalf Z W (j - 1) k 6
  set Fy0 := pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j k 5 +
    pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j k 6
  set Fy1 := pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j (k - 1) 5 +
    pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j (k - 1) 6
  have hRHS : semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k 5 +
      semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k 6 =
      -((Fx0 - Fx1) / dx) - (Fy0 - Fy1) / dy := by
    rw [semiDiscreteRHS2D_def, semiDiscreteRHS2D_def]
    dsimp only [Fx0, Fx1, Fy0, Fy1]; ring
  rw [hRHS]
  have hdx_bound : |(Fx0 - Fx1) / dx| ≤ 6 * V * L / dx * M := by
    rw [abs_div, abs_of_pos hdx, show 6 * V * L / dx * M = (6 * V * (L * M)) / dx by ring]
    exact div_le_div_of_nonneg_right (by linarith [abs_sub Fx0 Fx1, hFx j k, hFx (j - 1) k]) hdx.le
  have hdy_bound : |(Fy0 - Fy1) / dy| ≤ 6 * V * L / dy * M := by
    rw [abs_div, abs_of_pos hdy, show 6 * V * L / dy * M = (6 * V * (L * M)) / dy by ring]
    exact div_le_div_of_nonneg_right (by linarith [abs_sub Fy0 Fy1, hFy j k, hFy j (k - 1)]) hdy.le
  have htri : |-((Fx0 - Fx1) / dx) - (Fy0 - Fy1) / dy| ≤
      |(Fx0 - Fx1) / dx| + |(Fy0 - Fy1) / dy| := by
    simpa [abs_neg] using abs_sub (-((Fx0 - Fx1) / dx)) ((Fy0 - Fy1) / dy)
  linarith

private lemma eq_zero_of_abs_le_div_two_pow {x B : ℝ}
    (h : ∀ n : ℕ, |x| ≤ B / (2 : ℝ) ^ n) : x = 0 := by
  by_contra hx
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hpow : ∀ k : ℕ, (k : ℝ) < (2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => norm_num
    | succ m ih =>
      have hm1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hp : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := pow_succ (2 : ℝ) m
      push_cast
      linarith [ih, hm1, hp]
  obtain ⟨n, hn⟩ := exists_nat_gt (B / |x|)
  have hlt : B < |x| * (2 : ℝ) ^ n := by
    have h1 : B < |x| * n := by rwa [div_lt_iff₀ hx_pos, mul_comm] at hn
    nlinarith [hpow n]
  have hle : |x| * (2 : ℝ) ^ n ≤ B :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp (h n)
  linarith

/-- Continuous-time semi-discrete local divergence-free preservation on $[0, T]$: every classical
trajectory $W : \mathbb{R} \to \mathbb{Z} \to \mathbb{Z} \to \mathrm{Fin}\, 7 \to \mathbb{R}$ of
`semiDiscreteRHS2D` with nondegenerate interface depths, uniformly bounded interface velocities and
wave speeds, and bounded divergence residual $\bar A_{j,k} + \bar B_{j,k}$ preserves both
$\bar A_{j,k}(t) + \bar B_{j,k}(t) = 0$ and the scaled local magnetic divergence
$((h a)_x)_{j,k} + ((h b)_y)_{j,k} = 0$ for all $t \in [0, T]$ and $(j, k) \in \mathbb{Z}^2$
whenever $\bar A_{j,k}(0) + \bar B_{j,k}(0) = 0$ initially. -/
theorem ode_trajectory_preserves_divFree2D {T g Θ dx dy fHalf V B : ℝ}
    {f vHalf uHalf : ℤ → ℝ} {Z : ℤ → ℤ → ℝ} {W : ℝ → ℤ → ℤ → Fin 7 → ℝ}
    (hT : 0 ≤ T) (hg : 0 < g) (hdx : 0 < dx) (hdy : 0 < dy) (hV0 : 0 ≤ V) (hB0 : 0 ≤ B)
    (hinit : ∀ j k, W 0 j k 5 + W 0 j k 6 = 0)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ j k,
      HasDerivWithinAt (fun s ↦ W s j k 5)
        (semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z (W t) j k 5) (Set.Icc 0 T) t ∧
      HasDerivWithinAt (fun s ↦ W s j k 6)
        (semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z (W t) j k 6) (Set.Icc 0 T) t)
    (hhX : ∀ t ∈ Set.Icc 0 T, ∀ j k, 0 < depth2DE g Θ dx dy f vHalf Z (W t) j k ∨
      0 < depth2DW g Θ dx dy f vHalf Z (W t) (j + 1) k)
    (hhY : ∀ t ∈ Set.Icc 0 T, ∀ j k, 0 < depth2DN g Θ dx dy fHalf f uHalf Z (W t) j k ∨
      0 < depth2DS g Θ dx dy fHalf f uHalf Z (W t) j (k + 1))
    (hvelX : ∀ t ∈ Set.Icc 0 T, ∀ j k, |velU (stateU2DE g Θ dx dy f vHalf Z (W t) j k)| ≤ V ∧
      |velU (stateU2DW g Θ dx dy f vHalf Z (W t) (j + 1) k)| ≤ V ∧
      waveSpeed2DXPlus g Θ dx dy f vHalf Z (W t) j k ≤ V)
    (hvelY : ∀ t ∈ Set.Icc 0 T, ∀ j k,
      |velV (stateU2DN g Θ dx dy fHalf f uHalf Z (W t) j k)| ≤ V ∧
      |velV (stateU2DS g Θ dx dy fHalf f uHalf Z (W t) j (k + 1))| ≤ V ∧
      waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z (W t) j k ≤ V)
    (hB : ∀ t ∈ Set.Icc 0 T, ∀ j k, |W t j k 5 + W t j k 6| ≤ B) :
    (∀ t ∈ Set.Icc 0 T, ∀ j k, W t j k 5 + W t j k 6 = 0) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j k,
        scaledMagSlope2DX Θ dx dy (fun m n ↦ W t m n 3) (fun m n ↦ W t m n 4)
          (fun m n ↦ W t m n 5) (fun m n ↦ W t m n 6) j k +
        scaledMagSlope2DY Θ dx dy (fun m n ↦ W t m n 3) (fun m n ↦ W t m n 4)
          (fun m n ↦ W t m n 5) (fun m n ↦ W t m n 6) j k = 0) := by
  set L := 1 + max |Θ| (1 / 2)
  set K := 6 * V * L / dx + 6 * V * L / dy
  have hK0 : 0 ≤ K := by dsimp only [K, L]; positivity
  set δ := 1 / (2 * (K + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hKδ : K * δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hshort : ∀ {t₀ t₁ : ℝ}, 0 ≤ t₀ → t₀ ≤ t₁ → t₁ ≤ T → t₁ - t₀ ≤ δ →
      (∀ j k, W t₀ j k 5 + W t₀ j k 6 = 0) →
      ∀ t ∈ Set.Icc t₀ t₁, ∀ j k, W t j k 5 + W t j k 6 = 0 := by
    intro t₀ t₁ ht₀0 ht₀₁ ht₁T hlen h0
    have hpow : ∀ n : ℕ, ∀ t ∈ Set.Icc t₀ t₁, ∀ j k,
        |W t j k 5 + W t j k 6| ≤ B / (2 : ℝ) ^ n := by
      intro n; induction n with
      | zero =>
        intro t ht j k
        simpa using hB t ⟨ht₀0.trans ht.1, ht.2.trans ht₁T⟩ j k
      | succ n ih =>
        intro t ht j k
        have hMn0 : 0 ≤ B / (2 : ℝ) ^ n := div_nonneg hB0 (by positivity)
        have hsub : Set.Icc t₀ t ⊆ Set.Icc 0 T := fun s hs ↦
          ⟨ht₀0.trans hs.1, hs.2.trans (ht.2.trans ht₁T)⟩
        have hderiv : ∀ s ∈ Set.Icc t₀ t,
            HasDerivWithinAt (fun τ ↦ W τ j k 5 + W τ j k 6)
              (semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z (W s) j k 5 +
                semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z (W s) j k 6)
              (Set.Icc t₀ t) s := fun s hs ↦
          ((hODE s (hsub hs) j k).1.add (hODE s (hsub hs) j k).2).mono hsub
        have hbound : ∀ s ∈ Set.Icc t₀ t,
            ‖semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z (W s) j k 5 +
              semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z (W s) j k 6‖ ≤
              K * (B / (2 : ℝ) ^ n) := by
          intro s hs
          rw [Real.norm_eq_abs]
          exact abs_semiDiscreteRHS2D_five_add_six_le hg hdx hdy hV0
            (ih s ⟨hs.1, hs.2.trans ht.2⟩) (hhX s (hsub hs)) (hhY s (hsub hs))
            (hvelX s (hsub hs)) (hvelY s (hsub hs)) j k
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
          (convex_Icc t₀ t) ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, h0 j k, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmvt
        have hstep1 : K * (B / (2 : ℝ) ^ n) * (t - t₀) ≤ (K * δ) * (B / (2 : ℝ) ^ n) := by
          have ht_le : t - t₀ ≤ δ := by linarith [ht.2]
          nlinarith [mul_nonneg hK0 hMn0]
        have hstep2 : (K * δ) * (B / (2 : ℝ) ^ n) ≤ B / (2 : ℝ) ^ (n + 1) := by
          have hhalf : (1 / 2 : ℝ) * (B / (2 : ℝ) ^ n) = B / (2 : ℝ) ^ (n + 1) := by
            rw [pow_succ]; ring
          rw [← hhalf]
          exact mul_le_mul_of_nonneg_right hKδ hMn0
        exact hmvt.trans (hstep1.trans hstep2)
    intro t ht j k
    exact eq_zero_of_abs_le_div_two_pow fun n ↦ hpow n t ht j k
  have hmarch : ∀ m : ℕ, ∀ t ∈ Set.Icc 0 (min T ((m : ℝ) * δ)), ∀ j k,
      W t j k 5 + W t j k 6 = 0 := by
    intro m; induction m with
    | zero =>
      intro t ht j k
      have ht0 : t = 0 := by
        have hmin : min T ((0 : ℕ) * δ) = 0 := by simp [min_eq_right hT]
        linarith [ht.1, ht.2]
      rw [ht0]; exact hinit j k
    | succ m ih =>
      set t₀ := min T ((m : ℝ) * δ)
      set t₁ := min T (((m + 1 : ℕ) : ℝ) * δ)
      have ht₀0 : 0 ≤ t₀ := le_min hT (by positivity)
      have ht₀₁ : t₀ ≤ t₁ := min_le_min_left T (by push_cast; linarith)
      have ht₁T : t₁ ≤ T := min_le_left _ _
      have hlen : t₁ - t₀ ≤ δ := by
        dsimp only [t₀, t₁]
        push_cast
        rcases le_total T ((m : ℝ) * δ) with hTm | hmT
        · rw [min_eq_left hTm, min_eq_left (hTm.trans (by linarith))]
          linarith
        · rw [min_eq_right hmT]
          linarith [min_le_right T (((m : ℝ) + 1) * δ)]
      intro t ht j k
      rcases le_total t t₀ with htt₀ | ht₀t
      · exact ih t ⟨ht.1, htt₀⟩ j k
      · exact hshort ht₀0 ht₀₁ ht₁T hlen (ih t₀ ⟨ht₀0, le_rfl⟩) t ⟨ht₀t, ht.2⟩ j k
  have hall : ∀ t ∈ Set.Icc 0 T, ∀ j k, W t j k 5 + W t j k 6 = 0 := by
    intro t ht j k
    obtain ⟨m, hm⟩ := exists_nat_gt (T / δ)
    have hTm : T ≤ (m : ℝ) * δ := le_of_lt ((div_lt_iff₀ hδ).mp hm)
    exact hmarch m t ⟨ht.1, ht.2.trans (le_min le_rfl hTm)⟩ j k
  exact ⟨hall, fun t ht j k ↦
    scaledMagSlope2D_add_eq_zero_of_add_eq_zero Θ dx dy _ _ _ _ j k (hall t ht j k)⟩

/-! ### 2. 2-D Quasi-1-D Steady States and Globalized Flux Constancy -/

/-- Discrete first quasi-1-D steady-state family aligned with zonal flow: positive depth
$\bar h_{j,k} > 0$, $(\bar{h u})_{j,k} = (h u)_{\mathrm{eq}, k}$, $(\bar{h v})_{j,k} = 0$,
$(\bar{h a})_{j,k} = (h a)_{\mathrm{eq}, k}$, $(\bar{h b})_{j,k} = 0$, $\bar A_{j,k} = \bar B_{j,k}
= 0$, boundary $v_{1/2, k} = 0$, $E^x_{j,k} = E^x_{\mathrm{eq}, k}$, and
$E^y_{j,k} = E^y_{\mathrm{eq}, j}$. -/
def IsDiscreteQuasi1DSteadyX (g dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ)
    (huEq haEq ExEq EyEq : ℤ → ℝ) (Z : ℤ → ℤ → ℝ) (W : ℤ → ℤ → Fin 7 → ℝ) : Prop :=
  (∀ k, vHalf k = 0) ∧ (∀ j k, 0 < W j k 0) ∧
    (∀ j k, W j k 1 = huEq k) ∧ (∀ j k, W j k 2 = 0) ∧
    (∀ j k, W j k 3 = haEq k) ∧ (∀ j k, W j k 4 = 0) ∧
    (∀ j k, W j k 5 = 0) ∧ (∀ j k, W j k 6 = 0) ∧
    (∀ j k, cellEx2D g dx f vHalf Z W j k = ExEq k) ∧
    (∀ j k, cellEy2D g dy fHalf f uHalf Z W j k = EyEq j)

/-- Discrete second quasi-1-D steady-state family aligned with meridional flow: positive depth
$\bar h_{j,k} > 0$, $(\bar{h u})_{j,k} = 0$, $(\bar{h v})_{j,k} = (h v)_{\mathrm{eq}, j}$,
$(\bar{h a})_{j,k} = 0$, $(\bar{h b})_{j,k} = (h b)_{\mathrm{eq}, j}$, $\bar A_{j,k} = \bar B_{j,k}
= 0$, boundary $u_{j, 1/2} = 0$, $E^x_{j,k} = E^x_{\mathrm{eq}, k}$, and
$E^y_{j,k} = E^y_{\mathrm{eq}, j}$. -/
def IsDiscreteQuasi1DSteadyY (g dx dy fHalf : ℝ) (f vHalf uHalf : ℤ → ℝ)
    (hvEq hbEq ExEq EyEq : ℤ → ℝ) (Z : ℤ → ℤ → ℝ) (W : ℤ → ℤ → Fin 7 → ℝ) : Prop :=
  (∀ j, uHalf j = 0) ∧ (∀ j k, 0 < W j k 0) ∧
    (∀ j k, W j k 1 = 0) ∧ (∀ j k, W j k 2 = hvEq j) ∧
    (∀ j k, W j k 3 = 0) ∧ (∀ j k, W j k 4 = hbEq j) ∧
    (∀ j k, W j k 5 = 0) ∧ (∀ j k, W j k 6 = 0) ∧
    (∀ j k, cellEx2D g dx f vHalf Z W j k = ExEq k) ∧
    (∀ j k, cellEy2D g dy fHalf f uHalf Z W j k = EyEq j)

/-- Exact equilibrium reconstruction identities `(3.27)` (`\label{3.29a}`) for any
`IsDiscreteQuasi1DSteadyX` state, regardless of the transverse $(u, a)$ dependence on $k$. -/
theorem steadyX_recon_eq329a {g Θ dx dy fHalf : ℝ} {f vHalf uHalf : ℤ → ℝ}
    {huEq haEq ExEq EyEq : ℤ → ℝ} {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ}
    (hst : IsDiscreteQuasi1DSteadyX g dx dy fHalf f vHalf uHalf huEq haEq ExEq EyEq Z W)
    (j k : ℤ) :
    reconEquilVec2DXE g Θ dx dy f vHalf Z W j k =
      equilVec2DX (huEq k) (ExEq k) 0 (haEq k) 0 ∧
    reconEquilVec2DXW g Θ dx dy f vHalf Z W j k =
      equilVec2DX (huEq k) (ExEq k) 0 (haEq k) 0 ∧
    reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k =
      equilVec2DY 0 (reconN Θ dy (cellU2D W) j k) (EyEq j) (reconN Θ dy (cellA2D W) j k) 0 ∧
    reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k =
      equilVec2DY 0 (reconS Θ dy (cellU2D W) j k) (EyEq j) (reconS Θ dy (cellA2D W) j k) 0 ∧
    velSlopeVx2DNS Θ dx W j k = 0 := by
  obtain ⟨_, _, h1, h2, h3, h4, h5, h6, hEx, hEy⟩ := hst
  have hv0 : cellV2D W = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ by simp [h2 m n]
  have hb0 : cellB2D W = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ by simp [h4 m n]
  have hW1 : (fun m n ↦ W m n 1) = fun _ n ↦ huEq n := funext fun m ↦ funext fun n ↦ h1 m n
  have hW2 : (fun m n ↦ W m n 2) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ h2 m n
  have hW3 : (fun m n ↦ W m n 3) = fun _ n ↦ haEq n := funext fun m ↦ funext fun n ↦ h3 m n
  have hW4 : (fun m n ↦ W m n 4) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ h4 m n
  have hW5 : (fun m n ↦ W m n 5) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ h5 m n
  have hW6 : (fun m n ↦ W m n 6) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ h6 m n
  have hEx' : cellEx2D g dx f vHalf Z W = fun _ n ↦ ExEq n :=
    funext fun m ↦ funext fun n ↦ hEx m n
  have hEy' : cellEy2D g dy fHalf f uHalf Z W = fun m _ ↦ EyEq m :=
    funext fun m ↦ funext fun n ↦ hEy m n
  have hreconE_row (ψ : ℤ → ℝ) : reconE Θ dx (fun _ n ↦ ψ n) j k = ψ k := by
    rw [reconE_def, genMinmodSlope2DX_def]; simp
  have hreconW_row (ψ : ℤ → ℝ) : reconW Θ dx (fun _ n ↦ ψ n) j k = ψ k := by
    rw [reconW_def, genMinmodSlope2DX_def]; simp
  have hreconN_col (ψ : ℤ → ℝ) : reconN Θ dy (fun m _ ↦ ψ m) j k = ψ j := by
    rw [reconN_def, genMinmodSlope2DY_def]; simp
  have hreconS_col (ψ : ℤ → ℝ) : reconS Θ dy (fun m _ ↦ ψ m) j k = ψ j := by
    rw [reconS_def, genMinmodSlope2DY_def]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [reconEquilVec2DXE_def, hW1, hEx', hv0, hb0, hW3, hW4, hW5, hW6, reconMagFluxAE_def,
      hreconE_row, hreconE_row, reconE_const]
    simp
  · rw [reconEquilVec2DXW_def, hW1, hEx', hv0, hb0, hW3, hW4, hW5, hW6, reconMagFluxAW_def,
      hreconW_row, hreconW_row, reconW_const]
    simp
  · rw [reconEquilVec2DYN_def, hW2, hEy', hW3, hW4, hW5, hW6, reconMagFluxBN_def,
      reconN_const, hreconN_col]
    simp
  · rw [reconEquilVec2DYS_def, hW2, hEy', hW3, hW4, hW5, hW6, reconMagFluxBS_def,
      reconS_const, hreconS_col]
    simp
  · rw [velSlopeVx2DNS_def, hv0, genMinmodSlope2DX_const]

/-- Exact equilibrium reconstruction identities for any `IsDiscreteQuasi1DSteadyY` state,
regardless of the transverse $(v, b)$ dependence on $j$. -/
theorem steadyY_recon_exact {g Θ dx dy fHalf : ℝ} {f vHalf uHalf : ℤ → ℝ}
    {hvEq hbEq ExEq EyEq : ℤ → ℝ} {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ}
    (hst : IsDiscreteQuasi1DSteadyY g dx dy fHalf f vHalf uHalf hvEq hbEq ExEq EyEq Z W)
    (j k : ℤ) :
    reconEquilVec2DXE g Θ dx dy f vHalf Z W j k =
      equilVec2DX 0 (ExEq k) (reconE Θ dx (cellV2D W) j k) 0 (reconE Θ dx (cellB2D W) j k) ∧
    reconEquilVec2DXW g Θ dx dy f vHalf Z W j k =
      equilVec2DX 0 (ExEq k) (reconW Θ dx (cellV2D W) j k) 0 (reconW Θ dx (cellB2D W) j k) ∧
    reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W j k =
      equilVec2DY (hvEq j) 0 (EyEq j) 0 (hbEq j) ∧
    reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W j k =
      equilVec2DY (hvEq j) 0 (EyEq j) 0 (hbEq j) ∧
    velSlopeUy2DEW Θ dy W j k = 0 := by
  obtain ⟨_, _, h1, h2, h3, h4, h5, h6, hEx, hEy⟩ := hst
  have hu0 : cellU2D W = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ by simp [h1 m n]
  have ha0 : cellA2D W = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ by simp [h3 m n]
  have hW1 : (fun m n ↦ W m n 1) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ h1 m n
  have hW2 : (fun m n ↦ W m n 2) = fun m _ ↦ hvEq m := funext fun m ↦ funext fun n ↦ h2 m n
  have hW3 : (fun m n ↦ W m n 3) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ h3 m n
  have hW4 : (fun m n ↦ W m n 4) = fun m _ ↦ hbEq m := funext fun m ↦ funext fun n ↦ h4 m n
  have hW5 : (fun m n ↦ W m n 5) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ h5 m n
  have hW6 : (fun m n ↦ W m n 6) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦ h6 m n
  have hEx' : cellEx2D g dx f vHalf Z W = fun _ n ↦ ExEq n :=
    funext fun m ↦ funext fun n ↦ hEx m n
  have hEy' : cellEy2D g dy fHalf f uHalf Z W = fun m _ ↦ EyEq m :=
    funext fun m ↦ funext fun n ↦ hEy m n
  have hreconE_row (ψ : ℤ → ℝ) : reconE Θ dx (fun _ n ↦ ψ n) j k = ψ k := by
    rw [reconE_def, genMinmodSlope2DX_def]; simp
  have hreconW_row (ψ : ℤ → ℝ) : reconW Θ dx (fun _ n ↦ ψ n) j k = ψ k := by
    rw [reconW_def, genMinmodSlope2DX_def]; simp
  have hreconN_col (ψ : ℤ → ℝ) : reconN Θ dy (fun m _ ↦ ψ m) j k = ψ j := by
    rw [reconN_def, genMinmodSlope2DY_def]; simp
  have hreconS_col (ψ : ℤ → ℝ) : reconS Θ dy (fun m _ ↦ ψ m) j k = ψ j := by
    rw [reconS_def, genMinmodSlope2DY_def]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [reconEquilVec2DXE_def, hW1, hEx', hW3, hW4, hW5, hW6, reconMagFluxAE_def,
      reconE_const, hreconE_row]
    simp
  · rw [reconEquilVec2DXW_def, hW1, hEx', hW3, hW4, hW5, hW6, reconMagFluxAW_def,
      reconW_const, hreconW_row]
    simp
  · rw [reconEquilVec2DYN_def, hW2, hu0, hEy', ha0, hW3, hW4, hW5, hW6, reconMagFluxBN_def,
      hreconN_col, hreconN_col, hreconN_col]
    simp
  · rw [reconEquilVec2DYS_def, hW2, hu0, hEy', ha0, hW3, hW4, hW5, hW6, reconMagFluxBS_def,
      hreconS_col, hreconS_col, hreconS_col]
    simp
  · rw [velSlopeUy2DEW_def, hu0, genMinmodSlope2DY_const]

private lemma discreteK2DX_steps_eq (g : ℝ) (UE UW ExE ExW : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    discreteK2DW g UE UW ExE ExW (j + 1) k - discreteK2DE g UE UW ExE ExW j k =
      (1 / 2 : ℝ) • ((equilMatrix2DX (UW (j + 1) k) + equilMatrix2DX (UE j k)).mulVec
        (ExW (j + 1) k - ExE j k)) ∧
    discreteK2DE g UE UW ExE ExW j k - discreteK2DW g UE UW ExE ExW j k =
      (1 / 2 : ℝ) • ((equilMatrix2DX (UE j k) + equilMatrix2DX (UW j k)).mulVec
        (ExE j k - ExW j k)) := by
  obtain ⟨hcell, hjump⟩ := discreteR2DX_steps g UE UW ExE ExW j k
  refine ⟨?_, ?_⟩
  · ext i
    rw [Pi.sub_apply, discreteK2DW_def, discreteK2DE_def, hjump, interfaceJumpQ2DX_def]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · ext i
    rw [Pi.sub_apply, discreteK2DE_def, discreteK2DW_def, hcell, cellQuadQ2DX_def]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma discreteK2DY_steps_eq (g : ℝ) (UN US EyN EyS : ℤ → ℤ → Fin 5 → ℝ) (j k : ℤ) :
    discreteK2DS g UN US EyN EyS j (k + 1) - discreteK2DN g UN US EyN EyS j k =
      (1 / 2 : ℝ) • ((equilMatrix2DY (US j (k + 1)) + equilMatrix2DY (UN j k)).mulVec
        (EyS j (k + 1) - EyN j k)) ∧
    discreteK2DN g UN US EyN EyS j k - discreteK2DS g UN US EyN EyS j k =
      (1 / 2 : ℝ) • ((equilMatrix2DY (UN j k) + equilMatrix2DY (US j k)).mulVec
        (EyN j k - EyS j k)) := by
  obtain ⟨hcell, hjump⟩ := discreteR2DY_steps g UN US EyN EyS j k
  refine ⟨?_, ?_⟩
  · ext i
    rw [Pi.sub_apply, discreteK2DS_def, discreteK2DN_def, hjump, interfaceJumpQ2DY_def]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · ext i
    rw [Pi.sub_apply, discreteK2DN_def, discreteK2DS_def, hcell, cellQuadQ2DY_def]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Unconditional 5-component constancy of the discrete globalized fluxes
$(\bm K^x)^{\mathrm{W}}_{j+1,k} = (\bm K^x)^{\mathrm{E}}_{j,k} = (\bm K^x)^{\mathrm{W}}_{j,k}$ and
$(\bm K^y)^{\mathrm{S}}_{j,k+1} = (\bm K^y)^{\mathrm{N}}_{j,k} = (\bm K^y)^{\mathrm{S}}_{j,k}$ for
every `IsDiscreteQuasi1DSteadyX` state, proved via `equilMatrix2DY_mulVec_tangential_eq_zero`. -/
theorem discreteK2D_const_of_steadyX {g Θ dx dy fHalf : ℝ} {f vHalf uHalf : ℤ → ℝ}
    {huEq haEq ExEq EyEq : ℤ → ℝ} {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ}
    (hst : IsDiscreteQuasi1DSteadyX g dx dy fHalf f vHalf uHalf huEq haEq ExEq EyEq Z W)
    (j k : ℤ) :
    let UE := stateU2DE g Θ dx dy f vHalf Z W; let UW := stateU2DW g Θ dx dy f vHalf Z W
    let ExE := reconEquilVec2DXE g Θ dx dy f vHalf Z W
    let ExW := reconEquilVec2DXW g Θ dx dy f vHalf Z W
    let UN := stateU2DN g Θ dx dy fHalf f uHalf Z W
    let US := stateU2DS g Θ dx dy fHalf f uHalf Z W
    let EyN := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W
    let EyS := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W
    discreteK2DW g UE UW ExE ExW (j + 1) k = discreteK2DE g UE UW ExE ExW j k ∧
      discreteK2DE g UE UW ExE ExW j k = discreteK2DW g UE UW ExE ExW j k ∧
      discreteK2DS g UN US EyN EyS j (k + 1) = discreteK2DN g UN US EyN EyS j k ∧
      discreteK2DN g UN US EyN EyS j k = discreteK2DS g UN US EyN EyS j k := by
  intro UE UW ExE ExW UN US EyN EyS
  have hr_jk := steadyX_recon_eq329a (Θ := Θ) hst j k
  have hr_jp1 := steadyX_recon_eq329a (Θ := Θ) hst (j + 1) k
  have hr_kp1 := steadyX_recon_eq329a (Θ := Θ) hst j (k + 1)
  have hUN24 (m n : ℤ) : UN m n 2 = 0 ∧ UN m n 4 = 0 := by
    have hr := steadyX_recon_eq329a (Θ := Θ) hst m n
    dsimp only [UN]; rw [stateU2DN_def, hr.2.2.1]; simp
  have hUS24 (m n : ℤ) : US m n 2 = 0 ∧ US m n 4 = 0 := by
    have hr := steadyX_recon_eq329a (Θ := Θ) hst m n
    dsimp only [US]; rw [stateU2DS_def, hr.2.2.2.1]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, (discreteK2DX_steps_eq g UE UW ExE ExW j k).1]
    dsimp only [ExW, ExE]; rw [hr_jp1.2.1, hr_jk.1, sub_self, Matrix.mulVec_zero, smul_zero]
  · rw [← sub_eq_zero, (discreteK2DX_steps_eq g UE UW ExE ExW j k).2]
    dsimp only [ExE, ExW]; rw [hr_jk.1, hr_jk.2.1, sub_self, Matrix.mulVec_zero, smul_zero]
  · rw [← sub_eq_zero, (discreteK2DY_steps_eq g UN US EyN EyS j k).1]
    have hdiff : EyS j (k + 1) - EyN j k =
        vec5 0 (reconS Θ dy (cellU2D W) j (k + 1) - reconN Θ dy (cellU2D W) j k) 0
          (reconS Θ dy (cellA2D W) j (k + 1) - reconN Θ dy (cellA2D W) j k) 0 := by
      dsimp only [EyS, EyN]; rw [hr_kp1.2.2.2.1, hr_jk.2.2.1]
      ext i; fin_cases i
      · change equilVec2DY _ _ _ _ _ 0 - equilVec2DY _ _ _ _ _ 0 = vec5 _ _ _ _ _ 0; simp
      · change equilVec2DY _ _ _ _ _ 1 - equilVec2DY _ _ _ _ _ 1 = vec5 _ _ _ _ _ 1; simp
      · change equilVec2DY _ _ _ _ _ 2 - equilVec2DY _ _ _ _ _ 2 = vec5 _ _ _ _ _ 2; simp
      · change equilVec2DY _ _ _ _ _ 3 - equilVec2DY _ _ _ _ _ 3 = vec5 _ _ _ _ _ 3; simp
      · change equilVec2DY _ _ _ _ _ 4 - equilVec2DY _ _ _ _ _ 4 = vec5 _ _ _ _ _ 4; simp
    rw [hdiff, Matrix.add_mulVec,
      equilMatrix2DY_mulVec_tangential_eq_zero (hUS24 j (k + 1)).1 (hUS24 j (k + 1)).2,
      equilMatrix2DY_mulVec_tangential_eq_zero (hUN24 j k).1 (hUN24 j k).2, add_zero, smul_zero]
  · rw [← sub_eq_zero, (discreteK2DY_steps_eq g UN US EyN EyS j k).2]
    have hdiff : EyN j k - EyS j k =
        vec5 0 (reconN Θ dy (cellU2D W) j k - reconS Θ dy (cellU2D W) j k) 0
          (reconN Θ dy (cellA2D W) j k - reconS Θ dy (cellA2D W) j k) 0 := by
      dsimp only [EyN, EyS]; rw [hr_jk.2.2.1, hr_jk.2.2.2.1]
      ext i; fin_cases i
      · change equilVec2DY _ _ _ _ _ 0 - equilVec2DY _ _ _ _ _ 0 = vec5 _ _ _ _ _ 0; simp
      · change equilVec2DY _ _ _ _ _ 1 - equilVec2DY _ _ _ _ _ 1 = vec5 _ _ _ _ _ 1; simp
      · change equilVec2DY _ _ _ _ _ 2 - equilVec2DY _ _ _ _ _ 2 = vec5 _ _ _ _ _ 2; simp
      · change equilVec2DY _ _ _ _ _ 3 - equilVec2DY _ _ _ _ _ 3 = vec5 _ _ _ _ _ 3; simp
      · change equilVec2DY _ _ _ _ _ 4 - equilVec2DY _ _ _ _ _ 4 = vec5 _ _ _ _ _ 4; simp
    rw [hdiff, Matrix.add_mulVec,
      equilMatrix2DY_mulVec_tangential_eq_zero (hUN24 j k).1 (hUN24 j k).2,
      equilMatrix2DY_mulVec_tangential_eq_zero (hUS24 j k).1 (hUS24 j k).2, add_zero, smul_zero]

/-- Unconditional 5-component constancy of the discrete globalized fluxes
$(\bm K^x)^{\mathrm{W}}_{j+1,k} = (\bm K^x)^{\mathrm{E}}_{j,k} = (\bm K^x)^{\mathrm{W}}_{j,k}$ and
$(\bm K^y)^{\mathrm{S}}_{j,k+1} = (\bm K^y)^{\mathrm{N}}_{j,k} = (\bm K^y)^{\mathrm{S}}_{j,k}$ for
every `IsDiscreteQuasi1DSteadyY` state, proved via `equilMatrix2DX_mulVec_tangential_eq_zero`. -/
theorem discreteK2D_const_of_steadyY {g Θ dx dy fHalf : ℝ} {f vHalf uHalf : ℤ → ℝ}
    {hvEq hbEq ExEq EyEq : ℤ → ℝ} {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ}
    (hst : IsDiscreteQuasi1DSteadyY g dx dy fHalf f vHalf uHalf hvEq hbEq ExEq EyEq Z W)
    (j k : ℤ) :
    let UE := stateU2DE g Θ dx dy f vHalf Z W; let UW := stateU2DW g Θ dx dy f vHalf Z W
    let ExE := reconEquilVec2DXE g Θ dx dy f vHalf Z W
    let ExW := reconEquilVec2DXW g Θ dx dy f vHalf Z W
    let UN := stateU2DN g Θ dx dy fHalf f uHalf Z W
    let US := stateU2DS g Θ dx dy fHalf f uHalf Z W
    let EyN := reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W
    let EyS := reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W
    discreteK2DW g UE UW ExE ExW (j + 1) k = discreteK2DE g UE UW ExE ExW j k ∧
      discreteK2DE g UE UW ExE ExW j k = discreteK2DW g UE UW ExE ExW j k ∧
      discreteK2DS g UN US EyN EyS j (k + 1) = discreteK2DN g UN US EyN EyS j k ∧
      discreteK2DN g UN US EyN EyS j k = discreteK2DS g UN US EyN EyS j k := by
  intro UE UW ExE ExW UN US EyN EyS
  have hr_jk := steadyY_recon_exact (Θ := Θ) hst j k
  have hr_jp1 := steadyY_recon_exact (Θ := Θ) hst (j + 1) k
  have hr_kp1 := steadyY_recon_exact (Θ := Θ) hst j (k + 1)
  have hUE13 (m n : ℤ) : UE m n 1 = 0 ∧ UE m n 3 = 0 := by
    have hr := steadyY_recon_exact (Θ := Θ) hst m n
    dsimp only [UE]; rw [stateU2DE_def, hr.1]; simp
  have hUW13 (m n : ℤ) : UW m n 1 = 0 ∧ UW m n 3 = 0 := by
    have hr := steadyY_recon_exact (Θ := Θ) hst m n
    dsimp only [UW]; rw [stateU2DW_def, hr.2.1]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, (discreteK2DX_steps_eq g UE UW ExE ExW j k).1]
    have hdiff : ExW (j + 1) k - ExE j k =
        vec5 0 0 (reconW Θ dx (cellV2D W) (j + 1) k - reconE Θ dx (cellV2D W) j k) 0
          (reconW Θ dx (cellB2D W) (j + 1) k - reconE Θ dx (cellB2D W) j k) := by
      dsimp only [ExW, ExE]; rw [hr_jp1.2.1, hr_jk.1]
      ext i; fin_cases i
      · change equilVec2DX _ _ _ _ _ 0 - equilVec2DX _ _ _ _ _ 0 = vec5 _ _ _ _ _ 0; simp
      · change equilVec2DX _ _ _ _ _ 1 - equilVec2DX _ _ _ _ _ 1 = vec5 _ _ _ _ _ 1; simp
      · change equilVec2DX _ _ _ _ _ 2 - equilVec2DX _ _ _ _ _ 2 = vec5 _ _ _ _ _ 2; simp
      · change equilVec2DX _ _ _ _ _ 3 - equilVec2DX _ _ _ _ _ 3 = vec5 _ _ _ _ _ 3; simp
      · change equilVec2DX _ _ _ _ _ 4 - equilVec2DX _ _ _ _ _ 4 = vec5 _ _ _ _ _ 4; simp
    rw [hdiff, Matrix.add_mulVec,
      equilMatrix2DX_mulVec_tangential_eq_zero (hUW13 (j + 1) k).1 (hUW13 (j + 1) k).2,
      equilMatrix2DX_mulVec_tangential_eq_zero (hUE13 j k).1 (hUE13 j k).2, add_zero, smul_zero]
  · rw [← sub_eq_zero, (discreteK2DX_steps_eq g UE UW ExE ExW j k).2]
    have hdiff : ExE j k - ExW j k =
        vec5 0 0 (reconE Θ dx (cellV2D W) j k - reconW Θ dx (cellV2D W) j k) 0
          (reconE Θ dx (cellB2D W) j k - reconW Θ dx (cellB2D W) j k) := by
      dsimp only [ExE, ExW]; rw [hr_jk.1, hr_jk.2.1]
      ext i; fin_cases i
      · change equilVec2DX _ _ _ _ _ 0 - equilVec2DX _ _ _ _ _ 0 = vec5 _ _ _ _ _ 0; simp
      · change equilVec2DX _ _ _ _ _ 1 - equilVec2DX _ _ _ _ _ 1 = vec5 _ _ _ _ _ 1; simp
      · change equilVec2DX _ _ _ _ _ 2 - equilVec2DX _ _ _ _ _ 2 = vec5 _ _ _ _ _ 2; simp
      · change equilVec2DX _ _ _ _ _ 3 - equilVec2DX _ _ _ _ _ 3 = vec5 _ _ _ _ _ 3; simp
      · change equilVec2DX _ _ _ _ _ 4 - equilVec2DX _ _ _ _ _ 4 = vec5 _ _ _ _ _ 4; simp
    rw [hdiff, Matrix.add_mulVec,
      equilMatrix2DX_mulVec_tangential_eq_zero (hUE13 j k).1 (hUE13 j k).2,
      equilMatrix2DX_mulVec_tangential_eq_zero (hUW13 j k).1 (hUW13 j k).2, add_zero, smul_zero]
  · rw [← sub_eq_zero, (discreteK2DY_steps_eq g UN US EyN EyS j k).1]
    dsimp only [EyS, EyN]; rw [hr_kp1.2.2.2.1, hr_jk.2.2.1, sub_self, Matrix.mulVec_zero, smul_zero]
  · rw [← sub_eq_zero, (discreteK2DY_steps_eq g UN US EyN EyS j k).2]
    dsimp only [EyN, EyS]; rw [hr_jk.2.2.1, hr_jk.2.2.2.1, sub_self, Matrix.mulVec_zero, smul_zero]

private lemma pccuFlux2DX_eq_augState2D_of_steady {g Θ dx dy : ℝ} {f vHalf : ℤ → ℝ}
    {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ} {Kx₀ : Fin 5 → ℝ} {m k : ℤ}
    (hg : 0 < g)
    (hW5 : (fun p q ↦ W p q 5) = fun _ _ ↦ 0)
    (hW6 : (fun p q ↦ W p q 6) = fun _ _ ↦ 0)
    (hKE : discreteK2DE g (stateU2DE g Θ dx dy f vHalf Z W) (stateU2DW g Θ dx dy f vHalf Z W)
      (reconEquilVec2DXE g Θ dx dy f vHalf Z W) (reconEquilVec2DXW g Θ dx dy f vHalf Z W) m k =
      Kx₀)
    (hKW : discreteK2DW g (stateU2DE g Θ dx dy f vHalf Z W) (stateU2DW g Θ dx dy f vHalf Z W)
      (reconEquilVec2DXE g Θ dx dy f vHalf Z W) (reconEquilVec2DXW g Θ dx dy f vHalf Z W)
      (m + 1) k = Kx₀)
    (hhm : 0 < depth2DE g Θ dx dy f vHalf Z W m k ∨ 0 < depth2DW g Θ dx dy f vHalf Z W (m + 1) k)
    (hCrossE : velU (stateU2DE g Θ dx dy f vHalf Z W m k) * 0 -
      stateU2DE g Θ dx dy f vHalf Z W m k 4 * velSlopeUy2DEW Θ dy W m k = 0 ∧
      velU (stateU2DE g Θ dx dy f vHalf Z W m k) * 0 +
      stateU2DE g Θ dx dy f vHalf Z W m k 4 * velSlopeUy2DEW Θ dy W m k = 0)
    (hCrossW : velU (stateU2DW g Θ dx dy f vHalf Z W (m + 1) k) * 0 -
      stateU2DW g Θ dx dy f vHalf Z W (m + 1) k 4 * velSlopeUy2DEW Θ dy W (m + 1) k = 0 ∧
      velU (stateU2DW g Θ dx dy f vHalf Z W (m + 1) k) * 0 +
      stateU2DW g Θ dx dy f vHalf Z W (m + 1) k 4 * velSlopeUy2DEW Θ dy W (m + 1) k = 0)
    (hWhat : hatStateW2DE g Θ dx dy f vHalf Z W m k =
      hatStateW2DW g Θ dx dy f vHalf Z W (m + 1) k) :
    pccuFlux2DX g Θ dx dy f vHalf Z W m k = augState2D Kx₀ 0 0 := by
  have hs : waveSpeed2DXPlus g Θ dx dy f vHalf Z W m k -
      waveSpeed2DXMinus g Θ dx dy f vHalf Z W m k ≠ 0 := by
    rw [waveSpeed2DXPlus_def, waveSpeed2DXMinus_def]
    have hh' : 0 < stateU2DE g Θ dx dy f vHalf Z W m k 0 ∨
        0 < stateU2DW g Θ dx dy f vHalf Z W (m + 1) k 0 := by
      rw [stateU2DE_def, stateU2DW_def, vec5_zero, vec5_zero]; exact hhm
    exact (localSpeedPlus_sub_localSpeedMinus_pos hg hh' _ _ _ _).ne'
  rw [pccuFlux2DX_def]; dsimp only
  exact wbPccuFlux_eq_of_steady hs
    (by rw [augFlux2DX_def, hKE, hW5, hW6, reconE_const, hCrossE.1, hCrossE.2])
    (by rw [augFlux2DX_def, hKW, hW5, hW6, reconW_const, hCrossW.1, hCrossW.2]) hWhat

private lemma pccuFlux2DY_eq_augState2D_of_steady {g Θ dx dy fHalf : ℝ} {f uHalf : ℤ → ℝ}
    {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ} {Ky₀ : Fin 5 → ℝ} {j n : ℤ}
    (hg : 0 < g)
    (hW5 : (fun p q ↦ W p q 5) = fun _ _ ↦ 0)
    (hW6 : (fun p q ↦ W p q 6) = fun _ _ ↦ 0)
    (hKN : discreteK2DN g (stateU2DN g Θ dx dy fHalf f uHalf Z W)
      (stateU2DS g Θ dx dy fHalf f uHalf Z W) (reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W)
      (reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W) j n = Ky₀)
    (hKS : discreteK2DS g (stateU2DN g Θ dx dy fHalf f uHalf Z W)
      (stateU2DS g Θ dx dy fHalf f uHalf Z W) (reconEquilVec2DYN g Θ dx dy fHalf f uHalf Z W)
      (reconEquilVec2DYS g Θ dx dy fHalf f uHalf Z W) j (n + 1) = Ky₀)
    (hhn : 0 < depth2DN g Θ dx dy fHalf f uHalf Z W j n ∨
      0 < depth2DS g Θ dx dy fHalf f uHalf Z W j (n + 1))
    (hCrossN : velV (stateU2DN g Θ dx dy fHalf f uHalf Z W j n) * 0 +
      stateU2DN g Θ dx dy fHalf f uHalf Z W j n 3 * velSlopeVx2DNS Θ dx W j n = 0 ∧
      velV (stateU2DN g Θ dx dy fHalf f uHalf Z W j n) * 0 -
      stateU2DN g Θ dx dy fHalf f uHalf Z W j n 3 * velSlopeVx2DNS Θ dx W j n = 0)
    (hCrossS : velV (stateU2DS g Θ dx dy fHalf f uHalf Z W j (n + 1)) * 0 +
      stateU2DS g Θ dx dy fHalf f uHalf Z W j (n + 1) 3 * velSlopeVx2DNS Θ dx W j (n + 1) = 0 ∧
      velV (stateU2DS g Θ dx dy fHalf f uHalf Z W j (n + 1)) * 0 -
      stateU2DS g Θ dx dy fHalf f uHalf Z W j (n + 1) 3 * velSlopeVx2DNS Θ dx W j (n + 1) = 0)
    (hWhat : hatStateW2DN g Θ dx dy fHalf f uHalf Z W j n =
      hatStateW2DS g Θ dx dy fHalf f uHalf Z W j (n + 1)) :
    pccuFlux2DY g Θ dx dy fHalf f uHalf Z W j n = augState2D Ky₀ 0 0 := by
  have hs : waveSpeed2DYPlus g Θ dx dy fHalf f uHalf Z W j n -
      waveSpeed2DYMinus g Θ dx dy fHalf f uHalf Z W j n ≠ 0 := by
    rw [waveSpeed2DYPlus_def, waveSpeed2DYMinus_def]
    have hh' : 0 < stateU2DN g Θ dx dy fHalf f uHalf Z W j n 0 ∨
        0 < stateU2DS g Θ dx dy fHalf f uHalf Z W j (n + 1) 0 := by
      rw [stateU2DN_def, stateU2DS_def, vec5_zero, vec5_zero]; exact hhn
    exact (localSpeedPlus_sub_localSpeedMinus_pos hg hh' _ _ _ _).ne'
  rw [pccuFlux2DY_def]; dsimp only
  exact wbPccuFlux_eq_of_steady hs
    (by rw [augFlux2DY_def, hKN, hW5, hW6, reconN_const, hCrossN.1, hCrossN.2])
    (by rw [augFlux2DY_def, hKS, hW5, hW6, reconS_const, hCrossS.1, hCrossS.2]) hWhat

/-- Full 7-component well-balanced preservation of `IsDiscreteQuasi1DSteadyX` at cell $(j, k)$ when
reconstructed interface depths are positive, modified diffusion cubics select matching roots across
vertical and horizontal interfaces, and tangential $(u, a)$ reconstructions match across
$y_{k-1/2}$ and $y_{k+1/2}$. -/
theorem semiDiscreteRHS2D_eq_zero_of_quasi1DSteadyX {g Θ dx dy fHalf : ℝ} {f vHalf uHalf : ℤ → ℝ}
    {huEq haEq ExEq EyEq : ℤ → ℝ} {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ}
    (hg : 0 < g)
    (hst : IsDiscreteQuasi1DSteadyX g dx dy fHalf f vHalf uHalf huEq haEq ExEq EyEq Z W)
    {j k : ℤ}
    (hhX_jm1 : 0 < depth2DE g Θ dx dy f vHalf Z W (j - 1) k ∨
      0 < depth2DW g Θ dx dy f vHalf Z W j k)
    (hhX_j : 0 < depth2DE g Θ dx dy f vHalf Z W j k ∨
      0 < depth2DW g Θ dx dy f vHalf Z W (j + 1) k)
    (hhY_km1 : 0 < depth2DN g Θ dx dy fHalf f uHalf Z W j (k - 1) ∨
      0 < depth2DS g Θ dx dy fHalf f uHalf Z W j k)
    (hhY_k : 0 < depth2DN g Θ dx dy fHalf f uHalf Z W j k ∨
      0 < depth2DS g Θ dx dy fHalf f uHalf Z W j (k + 1))
    (hHatX_jm1 : hatDepth2DE g Θ dx dy f vHalf Z W (j - 1) k =
      hatDepth2DW g Θ dx dy f vHalf Z W j k)
    (hHatX_j : hatDepth2DE g Θ dx dy f vHalf Z W j k =
      hatDepth2DW g Θ dx dy f vHalf Z W (j + 1) k)
    (hHatY_km1 : hatDepth2DN g Θ dx dy fHalf f uHalf Z W j (k - 1) =
      hatDepth2DS g Θ dx dy fHalf f uHalf Z W j k)
    (hHatY_k : hatDepth2DN g Θ dx dy fHalf f uHalf Z W j k =
      hatDepth2DS g Θ dx dy fHalf f uHalf Z W j (k + 1))
    (hu_km1 : reconN Θ dy (cellU2D W) j (k - 1) = reconS Θ dy (cellU2D W) j k)
    (hu_k : reconN Θ dy (cellU2D W) j k = reconS Θ dy (cellU2D W) j (k + 1))
    (ha_km1 : reconN Θ dy (cellA2D W) j (k - 1) = reconS Θ dy (cellA2D W) j k)
    (ha_k : reconN Θ dy (cellA2D W) j k = reconS Θ dy (cellA2D W) j (k + 1)) :
    semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k = 0 := by
  have hK_jk := discreteK2D_const_of_steadyX (Θ := Θ) hst j k
  have hK_jm1 := discreteK2D_const_of_steadyX (Θ := Θ) hst (j - 1) k
  have hK_km1 := discreteK2D_const_of_steadyX (Θ := Θ) hst j (k - 1)
  have hW5 : (fun m n ↦ W m n 5) = fun _ _ ↦ 0 :=
    funext fun m ↦ funext fun n ↦ hst.2.2.2.2.2.2.1 m n
  have hW6 : (fun m n ↦ W m n 6) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦
    hst.2.2.2.2.2.2.2.1 m n
  have hKx_jm1W :=
    (congrArg (fun m ↦ discreteK2DW g _ _ _ _ m k) (sub_add_cancel j 1)).trans hK_jk.2.1.symm
  have hKy_km1S :=
    (congrArg (discreteK2DS g _ _ _ _ j) (sub_add_cancel k 1)).trans hK_jk.2.2.2.symm
  have hpccuX (m : ℤ) {Kx₀ : Fin 5 → ℝ} (hKE : _) (hKW : _)
      (hhm : 0 < depth2DE g Θ dx dy f vHalf Z W m k ∨
        0 < depth2DW g Θ dx dy f vHalf Z W (m + 1) k)
      (hHatm : hatDepth2DE g Θ dx dy f vHalf Z W m k =
        hatDepth2DW g Θ dx dy f vHalf Z W (m + 1) k) :=
    let hrm := steadyX_recon_eq329a (Θ := Θ) hst m k
    let hrp := steadyX_recon_eq329a (Θ := Θ) hst (m + 1) k
    pccuFlux2DX_eq_augState2D_of_steady (Kx₀ := Kx₀) hg hW5 hW6 hKE hKW hhm
      (by rw [stateU2DE_def, hrm.1]; simp) (by rw [stateU2DW_def, hrp.2.1]; simp)
      (by rw [hatStateW2DE_def, hatStateW2DW_def, hrm.1, hrp.2.1, hHatm, hW5, hW6]; simp)
  have hpccuY (n : ℤ) {Ky₀ : Fin 5 → ℝ} (hKN : _) (hKS : _)
      (hhn : 0 < depth2DN g Θ dx dy fHalf f uHalf Z W j n ∨
        0 < depth2DS g Θ dx dy fHalf f uHalf Z W j (n + 1))
      (hHatn : hatDepth2DN g Θ dx dy fHalf f uHalf Z W j n =
        hatDepth2DS g Θ dx dy fHalf f uHalf Z W j (n + 1))
      (hun : reconN Θ dy (cellU2D W) j n = reconS Θ dy (cellU2D W) j (n + 1))
      (han : reconN Θ dy (cellA2D W) j n = reconS Θ dy (cellA2D W) j (n + 1)) :=
    let hrn := steadyX_recon_eq329a (Θ := Θ) hst j n
    let hrp := steadyX_recon_eq329a (Θ := Θ) hst j (n + 1)
    pccuFlux2DY_eq_augState2D_of_steady (Ky₀ := Ky₀) hg hW5 hW6 hKN hKS hhn
      (by rw [hrn.2.2.2.2]; simp) (by rw [hrp.2.2.2.2]; simp)
      (by rw [hatStateW2DN_def, hatStateW2DS_def, hrn.2.2.1, hrp.2.2.2.1, hHatn, hun, han,
            hW5, hW6]; simp)
  ext i
  rw [semiDiscreteRHS2D_def, hpccuX j rfl hK_jk.1 hhX_j hHatX_j,
    hpccuX (j - 1) (hK_jm1.1.symm.trans hKx_jm1W) hKx_jm1W
      (by rwa [show j - 1 + 1 = j by omega]) (by rwa [show j - 1 + 1 = j by omega]),
    hpccuY k rfl hK_jk.2.2.1 hhY_k hHatY_k hu_k ha_k,
    hpccuY (k - 1) (hK_km1.2.2.1.symm.trans hKy_km1S) hKy_km1S
      (by rwa [show k - 1 + 1 = k by omega]) (by rwa [show k - 1 + 1 = k by omega])
      (by rwa [show k - 1 + 1 = k by omega]) (by rwa [show k - 1 + 1 = k by omega])]
  simp

/-- Full 7-component well-balanced preservation of `IsDiscreteQuasi1DSteadyY` at cell $(j, k)$ when
reconstructed interface depths are positive, modified diffusion cubics select matching roots across
vertical and horizontal interfaces, and tangential $(v, b)$ reconstructions match across
$x_{j-1/2}$ and $x_{j+1/2}$. -/
theorem semiDiscreteRHS2D_eq_zero_of_quasi1DSteadyY {g Θ dx dy fHalf : ℝ} {f vHalf uHalf : ℤ → ℝ}
    {hvEq hbEq ExEq EyEq : ℤ → ℝ} {Z : ℤ → ℤ → ℝ} {W : ℤ → ℤ → Fin 7 → ℝ}
    (hg : 0 < g)
    (hst : IsDiscreteQuasi1DSteadyY g dx dy fHalf f vHalf uHalf hvEq hbEq ExEq EyEq Z W)
    {j k : ℤ}
    (hhX_jm1 : 0 < depth2DE g Θ dx dy f vHalf Z W (j - 1) k ∨
      0 < depth2DW g Θ dx dy f vHalf Z W j k)
    (hhX_j : 0 < depth2DE g Θ dx dy f vHalf Z W j k ∨
      0 < depth2DW g Θ dx dy f vHalf Z W (j + 1) k)
    (hhY_km1 : 0 < depth2DN g Θ dx dy fHalf f uHalf Z W j (k - 1) ∨
      0 < depth2DS g Θ dx dy fHalf f uHalf Z W j k)
    (hhY_k : 0 < depth2DN g Θ dx dy fHalf f uHalf Z W j k ∨
      0 < depth2DS g Θ dx dy fHalf f uHalf Z W j (k + 1))
    (hHatX_jm1 : hatDepth2DE g Θ dx dy f vHalf Z W (j - 1) k =
      hatDepth2DW g Θ dx dy f vHalf Z W j k)
    (hHatX_j : hatDepth2DE g Θ dx dy f vHalf Z W j k =
      hatDepth2DW g Θ dx dy f vHalf Z W (j + 1) k)
    (hHatY_km1 : hatDepth2DN g Θ dx dy fHalf f uHalf Z W j (k - 1) =
      hatDepth2DS g Θ dx dy fHalf f uHalf Z W j k)
    (hHatY_k : hatDepth2DN g Θ dx dy fHalf f uHalf Z W j k =
      hatDepth2DS g Θ dx dy fHalf f uHalf Z W j (k + 1))
    (hv_jm1 : reconE Θ dx (cellV2D W) (j - 1) k = reconW Θ dx (cellV2D W) j k)
    (hv_j : reconE Θ dx (cellV2D W) j k = reconW Θ dx (cellV2D W) (j + 1) k)
    (hb_jm1 : reconE Θ dx (cellB2D W) (j - 1) k = reconW Θ dx (cellB2D W) j k)
    (hb_j : reconE Θ dx (cellB2D W) j k = reconW Θ dx (cellB2D W) (j + 1) k) :
    semiDiscreteRHS2D g Θ dx dy fHalf f vHalf uHalf Z W j k = 0 := by
  have hK_jk := discreteK2D_const_of_steadyY (Θ := Θ) hst j k
  have hK_jm1 := discreteK2D_const_of_steadyY (Θ := Θ) hst (j - 1) k
  have hK_km1 := discreteK2D_const_of_steadyY (Θ := Θ) hst j (k - 1)
  have hW5 : (fun m n ↦ W m n 5) = fun _ _ ↦ 0 :=
    funext fun m ↦ funext fun n ↦ hst.2.2.2.2.2.2.1 m n
  have hW6 : (fun m n ↦ W m n 6) = fun _ _ ↦ 0 := funext fun m ↦ funext fun n ↦
    hst.2.2.2.2.2.2.2.1 m n
  have hKx_jm1W :=
    (congrArg (fun m ↦ discreteK2DW g _ _ _ _ m k) (sub_add_cancel j 1)).trans hK_jk.2.1.symm
  have hKy_km1S :=
    (congrArg (discreteK2DS g _ _ _ _ j) (sub_add_cancel k 1)).trans hK_jk.2.2.2.symm
  have hpccuX (m : ℤ) {Kx₀ : Fin 5 → ℝ} (hKE : _) (hKW : _)
      (hhm : 0 < depth2DE g Θ dx dy f vHalf Z W m k ∨
        0 < depth2DW g Θ dx dy f vHalf Z W (m + 1) k)
      (hHatm : hatDepth2DE g Θ dx dy f vHalf Z W m k =
        hatDepth2DW g Θ dx dy f vHalf Z W (m + 1) k)
      (hvm : reconE Θ dx (cellV2D W) m k = reconW Θ dx (cellV2D W) (m + 1) k)
      (hbm : reconE Θ dx (cellB2D W) m k = reconW Θ dx (cellB2D W) (m + 1) k) :=
    let hrm := steadyY_recon_exact (Θ := Θ) hst m k
    let hrp := steadyY_recon_exact (Θ := Θ) hst (m + 1) k
    pccuFlux2DX_eq_augState2D_of_steady (Kx₀ := Kx₀) hg hW5 hW6 hKE hKW hhm
      (by rw [hrm.2.2.2.2]; simp) (by rw [hrp.2.2.2.2]; simp)
      (by rw [hatStateW2DE_def, hatStateW2DW_def, hrm.1, hrp.2.1, hHatm, hvm, hbm,
            hW5, hW6]; simp)
  have hpccuY (n : ℤ) {Ky₀ : Fin 5 → ℝ} (hKN : _) (hKS : _)
      (hhn : 0 < depth2DN g Θ dx dy fHalf f uHalf Z W j n ∨
        0 < depth2DS g Θ dx dy fHalf f uHalf Z W j (n + 1))
      (hHatn : hatDepth2DN g Θ dx dy fHalf f uHalf Z W j n =
        hatDepth2DS g Θ dx dy fHalf f uHalf Z W j (n + 1)) :=
    let hrn := steadyY_recon_exact (Θ := Θ) hst j n
    let hrp := steadyY_recon_exact (Θ := Θ) hst j (n + 1)
    pccuFlux2DY_eq_augState2D_of_steady (Ky₀ := Ky₀) hg hW5 hW6 hKN hKS hhn
      (by rw [stateU2DN_def, hrn.2.2.1]; simp) (by rw [stateU2DS_def, hrp.2.2.2.1]; simp)
      (by rw [hatStateW2DN_def, hatStateW2DS_def, hrn.2.2.1, hrp.2.2.2.1, hHatn, hW5, hW6]; simp)
  ext i
  rw [semiDiscreteRHS2D_def, hpccuX j rfl hK_jk.1 hhX_j hHatX_j hv_j hb_j,
    hpccuX (j - 1) (hK_jm1.1.symm.trans hKx_jm1W) hKx_jm1W
      (by rwa [show j - 1 + 1 = j by omega]) (by rwa [show j - 1 + 1 = j by omega])
      (by rwa [show j - 1 + 1 = j by omega]) (by rwa [show j - 1 + 1 = j by omega]),
    hpccuY k rfl hK_jk.2.2.1 hhY_k hHatY_k,
    hpccuY (k - 1) (hK_km1.2.2.1.symm.trans hKy_km1S) hKy_km1S
      (by rwa [show k - 1 + 1 = k by omega]) (by rwa [show k - 1 + 1 = k by omega])]
  simp

/-! ### 3. Analytical Moving-Water Steady State and Quadratic-Shear Counterexample -/

private lemma minmod3_comm13 (c₁ c₂ c₃ : ℝ) : minmod3 c₁ c₂ c₃ = minmod3 c₃ c₂ c₁ := by
  rw [minmod3_def, minmod3_def]; simp only [min_def, max_def]; grind

/-- Analytical quasi-1-D moving-water steady-state cell averages with $g = 1$, $u \equiv 1 / 4$,
$v \equiv 0$, $a \equiv 3$, $b \equiv 0$, $E^y_{\mathrm{eq}} = 6$, $f(y) = \frac{1}{10} y$, and
$Z(x, y) = \frac{1}{2} e^{-y^2}$, where
$h(y_k) = 6 - \frac{1}{80}(y_k^2 - y_{1/2}^2) - \frac{1}{2} e^{-y_k^2}$. -/
def example5Cells2D (yHalf dy : ℝ) (_ k : ℤ) : Fin 7 → ℝ :=
  let yk := yHalf + ((k : ℝ) - 1 / 2) * dy
  let Zk := (1 / 2 : ℝ) * Real.exp (-yk ^ 2)
  let hk := 6 - (1 / 80 : ℝ) * (yk ^ 2 - yHalf ^ 2) - Zk
  augState2D (mrswState hk (1 / 4) 0 3 0) 0 0

/-- Exact discrete steady-state preservation for `example5Cells2D` on the $[-10, 10]^2$ uniform
mesh ($y_{1/2} = -10$, $\Delta y = 1 / 5$, $f_{1/2} = -1$, $\Theta = 13 / 10$, any $\Delta x > 0$):
across all cells $1 \le k \le 100$ and $j \in \mathbb{Z}$, the water depth is strictly positive,
the discrete energy $E^y_{j,k}$ equals $6$, and all 7 components of `semiDiscreteRHS2D` vanish
identically. -/
theorem example5_semiDiscreteRHS2D_eq_zero (dx : ℝ) (j k : ℤ) (hk1 : 1 ≤ k) (hk100 : k ≤ 100) :
    let y : ℤ → ℝ := fun n ↦ -10 + ((n : ℝ) - 1 / 2) * (1 / 5 : ℝ)
    let f : ℤ → ℝ := fun n ↦ (1 / 10 : ℝ) * y n
    let Z : ℤ → ℤ → ℝ := fun _ n ↦ (1 / 2 : ℝ) * Real.exp (-(y n) ^ 2)
    let W := example5Cells2D (-10) (1 / 5)
    0 < W j k 0 ∧
      cellEy2D 1 (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j k = 6 ∧
      semiDiscreteRHS2D 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 0) (fun _ ↦ 1 / 4) Z W j k =
        0 := by
  intro y f Z W
  have hh_band : ∀ m : ℤ, -2 ≤ m → m ≤ 103 → ∀ p : ℤ, 0 < W p m 0 := by
    intro m hm1 hm2 p
    have hm1' : (-2 : ℝ) ≤ m := by exact_mod_cast hm1
    have hm2' : (m : ℝ) ≤ 103 := by exact_mod_cast hm2
    have hy2 : (y m) ^ 2 ≤ 121 := by dsimp only [y]; nlinarith
    have hZ : (1 / 2 : ℝ) * Real.exp (-(y m) ^ 2) ≤ 1 / 2 := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y m)] : -(y m) ^ 2 ≤ 0)]
    dsimp only [W, example5Cells2D]
    rw [augState2D_zero, mrswState_zero]
    dsimp only [y] at hy2 hZ
    linarith
  have hZ_le (n : ℤ) (p : ℤ) : Z p n ≤ 1 / 2 := by
    dsimp only [Z]
    linarith [Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y n)] : -(y n) ^ 2 ≤ 0)]
  have hu_band : ∀ m : ℤ, -2 ≤ m → m ≤ 103 → ∀ p : ℤ, cellU2D W p m = 1 / 4 := by
    intro m hm1 hm2 p
    have hp := (hh_band m hm1 hm2 p).ne'
    rw [cellU2D_apply]
    dsimp only [W, example5Cells2D] at hp ⊢
    rw [augState2D_zero, mrswState_zero] at hp ⊢
    rw [augState2D_one, mrswState_one, mul_div_cancel_left₀ _ hp]
  have ha_band : ∀ m : ℤ, -2 ≤ m → m ≤ 103 → ∀ p : ℤ, cellA2D W p m = 3 := by
    intro m hm1 hm2 p
    have hp := (hh_band m hm1 hm2 p).ne'
    rw [cellA2D_apply]
    dsimp only [W, example5Cells2D] at hp ⊢
    rw [augState2D_zero, mrswState_zero] at hp ⊢
    rw [augState2D_three, mrswState_three, mul_div_cancel_left₀ _ hp]
  have hv0 : cellV2D W = fun _ _ ↦ 0 := funext fun p ↦ funext fun q ↦ by
    simp [W, example5Cells2D]
  have hb0 : cellB2D W = fun _ _ ↦ 0 := funext fun p ↦ funext fun q ↦ by
    simp [W, example5Cells2D]
  have hW2 : (fun p q ↦ W p q 2) = fun _ _ ↦ 0 :=
    funext fun _ ↦ funext fun _ ↦ by simp [W, example5Cells2D]
  have hW4 : (fun p q ↦ W p q 4) = fun _ _ ↦ 0 :=
    funext fun _ ↦ funext fun _ ↦ by simp [W, example5Cells2D]
  have hW5 : (fun p q ↦ W p q 5) = fun _ _ ↦ 0 :=
    funext fun _ ↦ funext fun _ ↦ by simp [W, example5Cells2D]
  have hW6 : (fun p q ↦ W p q 6) = fun _ _ ↦ 0 :=
    funext fun _ ↦ funext fun _ ↦ by simp [W, example5Cells2D]
  have hEy_band : ∀ m : ℤ, -1 ≤ m → m ≤ 102 → ∀ p : ℤ,
      cellEy2D 1 (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W p m = 6 := by
    intro m hm1 hm2 p
    rw [cellEy2D_def, coriolisTrapP2DY_congr (a := -2) (b := 103) (by omega) (by omega)
      (1 / 5) (-1) f (fun _ ↦ 1 / 4) (u₂ := fun _ _ ↦ (1 / 4 : ℝ))
      (fun r hr1 hr2 ↦ hu_band r hr1 hr2 p) (by omega) (by omega)]
    have htrap : coriolisTrapP2DY (1 / 5) (-1) f (fun _ ↦ 1 / 4) (fun _ _ ↦ (1 / 4 : ℝ)) p m =
        (1 / 80 : ℝ) * ((y m) ^ 2 - (-10 : ℝ) ^ 2) := by
      rw [coriolisTrapP2DY_affine (1 / 5) (-10) 0 (1 / 40) p (by norm_num)
        (fun r ↦ by dsimp only [f, y]; ring) m]
      dsimp only [y]; ring
    rw [htrap, equilEnergyCell2DY_apply]
    dsimp only [W, example5Cells2D, Z, y]
    simp only [baseState2D_augState2D, mrswState_zero, mrswState_two, mrswState_four, mul_zero]
    ring
  have hMid_band : ∀ m : ℤ, -1 ≤ m → m ≤ 101 → ∀ p : ℤ,
      coriolisMidP2DY (1 / 5) f (cellU2D W) p m =
        (1 / 80 : ℝ) * ((-10 + (m : ℝ) * (1 / 5 : ℝ)) ^ 2 - (-10 : ℝ) ^ 2) := by
    intro m hm1 hm2 p
    rw [coriolisMidP2DY_congr (a := -2) (b := 103) (by omega) (by omega) (1 / 5) f
      (u₂ := fun _ _ ↦ (1 / 4 : ℝ)) (fun r hr1 hr2 ↦ hu_band r hr1 hr2 p) (by omega) (by omega),
      coriolisMidP2DY_affine (1 / 5) (-10) 0 (1 / 40) p (fun r ↦ by dsimp only [f, y]; ring) m]
    ring
  -- Horizontal flux constancy: all quantities are independent of x-index j!
  have hx_indep (p₁ p₂ : ℤ) : pccuFlux2DX 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p₁ k =
      pccuFlux2DX 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p₂ k := by
    have hEx_row (p : ℤ) : cellEx2D 1 dx f (fun _ ↦ 0) Z W p k =
        cellEx2D 1 dx f (fun _ ↦ 0) Z W 0 k := by
      rw [cellEx2D_def, cellEx2D_def, hv0, coriolisTrapP2DX_zero_vel, coriolisTrapP2DX_zero_vel]
      rfl
    have hExE_row (p : ℤ) : reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p k =
        equilVec2DX (W 0 k 1) (cellEx2D 1 dx f (fun _ ↦ 0) Z W 0 k) 0 (W 0 k 3) 0 := by
      have hEx' : reconE (13 / 10) dx (cellEx2D 1 dx f (fun _ ↦ 0) Z W) p k =
          cellEx2D 1 dx f (fun _ ↦ 0) Z W 0 k := by
        rw [reconE_def, genMinmodSlope2DX_def, hEx_row p, hEx_row (p - 1), hEx_row (p + 1)]
        simp
      rw [reconEquilVec2DXE_def, hEx', hv0, hb0, hW4, hW5, hW6, reconMagFluxAE_def,
        reconE_def, genMinmodSlope2DX_def]
      simp [W, example5Cells2D]
    have hExW_row (p : ℤ) : reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p k =
        equilVec2DX (W 0 k 1) (cellEx2D 1 dx f (fun _ ↦ 0) Z W 0 k) 0 (W 0 k 3) 0 := by
      have hEx' : reconW (13 / 10) dx (cellEx2D 1 dx f (fun _ ↦ 0) Z W) p k =
          cellEx2D 1 dx f (fun _ ↦ 0) Z W 0 k := by
        rw [reconW_def, genMinmodSlope2DX_def, hEx_row p, hEx_row (p - 1), hEx_row (p + 1)]
        simp
      rw [reconEquilVec2DXW_def, hEx', hv0, hb0, hW4, hW5, hW6, reconMagFluxAW_def,
        reconW_def, genMinmodSlope2DX_def]
      simp [W, example5Cells2D]
    have hZ_E (p : ℤ) : reconE (13 / 10) dx Z p k = Z 0 k := by
      rw [reconE_def, genMinmodSlope2DX_def]; simp [Z]
    have hZ_W (p : ℤ) : reconW (13 / 10) dx Z p k = Z 0 k := by
      rw [reconW_def, genMinmodSlope2DX_def]; simp [Z]
    have hBreveE (p : ℤ) : hBreve2DE (13 / 10) dx Z W p k = W 0 k 0 := by
      rw [hBreve2DE_def, reconE_def, genMinmodSlope2DX_def]; simp [W, example5Cells2D, Z]
    have hBreveW (p : ℤ) : hBreve2DW (13 / 10) dx Z W p k = W 0 k 0 := by
      rw [hBreve2DW_def, reconW_def, genMinmodSlope2DX_def]; simp [W, example5Cells2D, Z]
    have hdE (p : ℤ) : depth2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p k =
        depth2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W 0 k := by
      rw [depth2DE_def, depth2DE_def, hExE_row p, hExE_row 0, hZ_E p, hZ_E 0, hBreveE p, hBreveE 0,
        hv0, coriolisMidP2DX_zero_vel, coriolisMidP2DX_zero_vel]
    have hdW (p : ℤ) : depth2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p k =
        depth2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W 0 k := by
      rw [depth2DW_def, depth2DE_def, hExW_row p, hExE_row 0, hZ_W p, hZ_E 0, hBreveW p, hBreveE 0,
        hv0, coriolisMidP2DX_zero_vel, coriolisMidP2DX_zero_vel]
    have hUE_eq (p : ℤ) : stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p k =
        stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W 0 k := by
      rw [stateU2DE_def, stateU2DE_def, hExE_row p, hExE_row 0, hdE p]
    have hUW_eq (p : ℤ) : stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p k =
        stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W 0 k := by
      rw [stateU2DW_def, stateU2DE_def, hExW_row p, hExE_row 0, hdW p]
    have hR0 : ∀ p : ℤ, discreteR2DE 1 (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) p k = 0 ∧
      discreteR2DW 1 (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) p k = 0 := by
      have hQ0 (p : ℤ) : cellQuadQ2DX 1 (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) p k = 0 ∧
        interfaceJumpQ2DX 1 (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) p k = 0 :=
        ⟨by rw [cellQuadQ2DX_def, hUE_eq p, hUW_eq p, hExE_row p, hExW_row p]; simp,
         by rw [interfaceJumpQ2DX_def, hUW_eq (p + 1), hUE_eq p, hExW_row (p + 1), hExE_row p]
            simp⟩
      have hRE0 : ∀ p : ℤ, discreteR2DE 1 (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
          (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) p k = 0 := by
        intro p; induction p using Int.induction_on with
        | zero => exact discreteR2DE_zero _ _ _ _ _ _
        | succ r ih =>
          obtain ⟨hc, _⟩ := discreteR2DX_steps 1
            (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) ((r : ℤ) + 1) k
          have hj' := (discreteR2DX_steps 1
            (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) r k).2
          rw [hc, hj', ih, (hQ0 r).2, (hQ0 ((r : ℤ) + 1)).1]; simp
        | pred r ih =>
          have hc := (discreteR2DX_steps 1
            (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) (-(r : ℤ)) k).1
          have hj := (discreteR2DX_steps 1
            (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
            (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) (-(r : ℤ) - 1) k).2
          rw [show -(r : ℤ) - 1 + 1 = -(r : ℤ) by omega] at hj
          rw [ih, (hQ0 (-(r : ℤ))).1, add_zero] at hc
          rw [← hc, (hQ0 (-(r : ℤ) - 1)).2, add_zero] at hj
          exact hj.symm
      intro p
      have hj := (discreteR2DX_steps 1
        (stateU2DE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (stateU2DW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (reconEquilVec2DXE 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W)
        (reconEquilVec2DXW 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W) (p - 1) k).2
      rw [show p - 1 + 1 = p by omega, hRE0 (p - 1), (hQ0 (p - 1)).2, add_zero] at hj
      exact ⟨hRE0 p, hj⟩
    have hval (p : ℤ) : pccuFlux2DX 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p k =
        pccuFlux2DX 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W 0 k := by
      have hhatE := (hatDepth2DE_and_W_eq_of_reconZ_eq 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W p k
        (by rw [hZ_E p, hZ_W (p + 1)]))
      have hhat0 := (hatDepth2DE_and_W_eq_of_reconZ_eq 1 (13 / 10) dx (1 / 5) f (fun _ ↦ 0) Z W 0 k
        (by rw [show (0 : ℤ) + 1 = 1 by omega, hZ_E 0, hZ_W 1]))
      have huy (q : ℤ) : velSlopeUy2DEW (13 / 10) (1 / 5) W q k = 0 := by
        rw [velSlopeUy2DEW_def, genMinmodSlope2DY_def,
          hu_band k (by omega) (by omega) q, hu_band (k - 1) (by omega) (by omega) q,
          hu_band (k + 1) (by omega) (by omega) q]
        simp
      rw [pccuFlux2DX_def, pccuFlux2DX_def]
      dsimp only
      rw [show (0 : ℤ) + 1 = 1 by omega] at hhat0 ⊢
      rw [discreteK2DE_def, discreteK2DW_def, discreteK2DE_def, discreteK2DW_def,
        (hR0 p).1, (hR0 (p + 1)).2, (hR0 0).1, (hR0 1).2,
        waveSpeed2DXPlus_def, waveSpeed2DXPlus_def, waveSpeed2DXMinus_def, waveSpeed2DXMinus_def,
        hatStateW2DE_def, hatStateW2DW_def, hatStateW2DE_def, hatStateW2DW_def,
        hhatE.1, hhatE.2, hhat0.1, hhat0.2,
        show (0 : ℤ) + 1 = 1 by omega,
        hdE p, hdW (p + 1), hdW 1,
        hUE_eq p, hUW_eq (p + 1), hUW_eq 1,
        hExE_row p, hExW_row (p + 1), hExE_row 0, hExW_row 1,
        huy p, huy (p + 1), huy 0, huy 1, hW5, hW6]
      simp
    rw [hval p₁, hval p₂]
  -- Vertical flux constancy across horizontal interfaces k - 1 and k!
  have hy_recon : ∀ n : ℤ, 0 ≤ n → n ≤ 101 →
      reconEquilVec2DYN 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j n =
        equilVec2DY 0 (1 / 4) 6 3 0 ∧
      reconEquilVec2DYS 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j n =
        equilVec2DY 0 (1 / 4) 6 3 0 := by
    intro n hn0 hn101
    have huN : reconN (13 / 10) (1 / 5) (cellU2D W) j n = 1 / 4 := by
      rw [reconN_def, genMinmodSlope2DY_def, hu_band n (by omega) (by omega) j,
        hu_band (n - 1) (by omega) (by omega) j, hu_band (n + 1) (by omega) (by omega) j]; simp
    have huS : reconS (13 / 10) (1 / 5) (cellU2D W) j n = 1 / 4 := by
      rw [reconS_def, genMinmodSlope2DY_def, hu_band n (by omega) (by omega) j,
        hu_band (n - 1) (by omega) (by omega) j, hu_band (n + 1) (by omega) (by omega) j]; simp
    have haN : reconN (13 / 10) (1 / 5) (cellA2D W) j n = 3 := by
      rw [reconN_def, genMinmodSlope2DY_def, ha_band n (by omega) (by omega) j,
        ha_band (n - 1) (by omega) (by omega) j, ha_band (n + 1) (by omega) (by omega) j]; simp
    have haS : reconS (13 / 10) (1 / 5) (cellA2D W) j n = 3 := by
      rw [reconS_def, genMinmodSlope2DY_def, ha_band n (by omega) (by omega) j,
        ha_band (n - 1) (by omega) (by omega) j, ha_band (n + 1) (by omega) (by omega) j]; simp
    have hEyN : reconN (13 / 10) (1 / 5)
        (cellEy2D 1 (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W) j n = 6 := by
      rw [reconN_def, genMinmodSlope2DY_def, hEy_band n (by omega) (by omega) j,
        hEy_band (n - 1) (by omega) (by omega) j, hEy_band (n + 1) (by omega) (by omega) j]; simp
    have hEyS : reconS (13 / 10) (1 / 5)
        (cellEy2D 1 (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W) j n = 6 := by
      rw [reconS_def, genMinmodSlope2DY_def, hEy_band n (by omega) (by omega) j,
        hEy_band (n - 1) (by omega) (by omega) j, hEy_band (n + 1) (by omega) (by omega) j]; simp
    exact ⟨by rw [reconEquilVec2DYN_def, hW2, huN, hEyN, haN, hW4, hW5, hW6, reconMagFluxBN_def,
                reconN_const]; simp,
           by rw [reconEquilVec2DYS_def, hW2, huS, hEyS, haS, hW4, hW5, hW6, reconMagFluxBS_def,
                reconS_const]; simp⟩
  let UN := stateU2DN 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W
  let US := stateU2DS 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W
  let EyN := reconEquilVec2DYN 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W
  let EyS := reconEquilVec2DYS 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W
  set Ky₀ := discreteK2DN 1 UN US EyN EyS j k
  have hKy_jump (n : ℤ) (hn0 : 0 ≤ n) (hn100 : n ≤ 100) :
      discreteK2DS 1 UN US EyN EyS j (n + 1) = discreteK2DN 1 UN US EyN EyS j n := by
    rw [← sub_eq_zero, (discreteK2DY_steps_eq 1 UN US EyN EyS j n).1]
    dsimp only [EyS, EyN]
    rw [(hy_recon (n + 1) (by omega) (by omega)).2, (hy_recon n hn0 (by omega)).1,
      sub_self, Matrix.mulVec_zero, smul_zero]
  have hKy_cell : discreteK2DN 1 UN US EyN EyS j k = discreteK2DS 1 UN US EyN EyS j k := by
    rw [← sub_eq_zero, (discreteK2DY_steps_eq 1 UN US EyN EyS j k).2]
    dsimp only [EyN, EyS]
    rw [(hy_recon k (by omega) (by omega)).1, (hy_recon k (by omega) (by omega)).2,
      sub_self, Matrix.mulVec_zero, smul_zero]
  have hpccuY (n : ℤ) (hn0 : 0 ≤ n) (hn100 : n ≤ 100)
      (hKN : discreteK2DN 1 UN US EyN EyS j n = Ky₀)
      (hKS : discreteK2DS 1 UN US EyN EyS j (n + 1) = Ky₀) :
      pccuFlux2DY 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j n =
        augState2D Ky₀ 0 0 := by
    have hrn := (hy_recon n hn0 (by omega)).1
    have hrp := (hy_recon (n + 1) (by omega) (by omega)).2
    have hP_le : coriolisMidP2DY (1 / 5) f (cellU2D W) j n ≤ 0 := by
      rw [hMid_band n (by omega) (by omega) j]
      have hn0' : (0 : ℝ) ≤ n := by exact_mod_cast hn0
      have hn100' : (n : ℝ) ≤ 100 := by exact_mod_cast hn100
      have hsq : (-10 + (n : ℝ) * (1 / 5 : ℝ)) ^ 2 ≤ 100 := by nlinarith
      linarith
    have hZN_le : reconN (13 / 10) (1 / 5) Z j n ≤ 1 / 2 := by
      have hslope : reconN (13 / 10) (1 / 5) Z j n =
          reconMinus1D (13 / 10) (1 / 5) (Z j) n := by
        rw [reconN_def, reconMinus1D_def, genMinmodSlope2DY_def, genMinmodSlope1D_def,
          minmod3_comm13]
      rw [hslope]
      exact (reconMinus1D_mem_uIcc (by norm_num) (by norm_num) (by norm_num) (Z j) n).2.trans
        (max_le (hZ_le n j) (hZ_le (n + 1) j))
    have hZS_le : reconS (13 / 10) (1 / 5) Z j (n + 1) ≤ 1 / 2 := by
      have hslope : reconS (13 / 10) (1 / 5) Z j (n + 1) =
          reconPlus1D (13 / 10) (1 / 5) (Z j) n := by
        rw [reconS_def, reconPlus1D_def, genMinmodSlope2DY_def, genMinmodSlope1D_def,
          minmod3_comm13]
      rw [hslope]
      exact (reconPlus1D_mem_uIcc (by norm_num) (by norm_num) (by norm_num) (Z j) n).2.trans
        (max_le (hZ_le n j) (hZ_le (n + 1) j))
    have hdN_pos : 0 < depth2DN 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j n := by
      rw [depth2DN_def, hrn]
      dsimp only
      simp only [equilVec2DY_apply, equilVec1D_zero, equilVec1D_two, equilVec1D_four]
      rw [show (0 : ℝ) ^ 2 - 0 ^ 2 = 0 by ring]
      exact ((isPositiveDepthRoot_iff _ _ _ _ _ _).mp
        (solveDepthCubic_eq_of_existsUnique
          (existsUnique_isPositiveDepthRoot_zero (by norm_num) (by linarith)) _ 0).2).1
    have hHat_eq : hatDepth2DN 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j n =
        hatDepth2DS 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j (n + 1) := by
      rw [hatDepth2DN_def, hatDepth2DS_def, hrn, hrp, show n + 1 - 1 = n by omega]
      dsimp only
      simp only [equilVec2DY_apply, equilVec1D_zero, equilVec1D_two, equilVec1D_four]
      rw [show (0 : ℝ) ^ 2 - 0 ^ 2 = 0 by ring]
      exact (solveDepthCubic_eq_of_existsUnique
        (existsUnique_isPositiveDepthRoot_zero (by norm_num) (by linarith)) _ _).1
    have hs : waveSpeed2DYPlus 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j n -
        waveSpeed2DYMinus 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j n ≠ 0 := by
      rw [waveSpeed2DYPlus_def, waveSpeed2DYMinus_def]
      have hh' : 0 < UN j n 0 ∨ 0 < US j (n + 1) 0 := by
        dsimp only [UN]; rw [stateU2DN_def, vec5_zero]; exact Or.inl hdN_pos
      exact (localSpeedPlus_sub_localSpeedMinus_pos (by norm_num) hh' _ _ _ _).ne'
    have hvN : velV (UN j n) = 0 := by dsimp only [UN]; rw [stateU2DN_def, hrn]; simp
    have hvS : velV (US j (n + 1)) = 0 := by dsimp only [US]; rw [stateU2DS_def, hrp]; simp
    have hvx (q : ℤ) : velSlopeVx2DNS (13 / 10) dx W j q = 0 := by
      rw [velSlopeVx2DNS_def, hv0, genMinmodSlope2DX_const]
    have hWhat : hatStateW2DN 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j n =
        hatStateW2DS 1 (13 / 10) dx (1 / 5) (-1) f (fun _ ↦ 1 / 4) Z W j (n + 1) := by
      rw [hatStateW2DN_def, hatStateW2DS_def, hrn, hrp, hHat_eq, hW5, hW6]; simp
    rw [pccuFlux2DY_def]; dsimp only
    dsimp only [UN, US, EyN, EyS] at hKN hKS hvN hvS
    exact wbPccuFlux_eq_of_steady hs
      (by rw [augFlux2DY_def, hKN, hvN, hvx n, hW5, hW6, reconN_const]; simp)
      (by rw [augFlux2DY_def, hKS, hvS, hvx (n + 1), hW5, hW6, reconS_const]; simp) hWhat
  have hKy_km1S : discreteK2DS 1 UN US EyN EyS j (k - 1 + 1) = Ky₀ := by
    rw [show k - 1 + 1 = k by omega]; exact hKy_cell.symm
  have hKy_km1N : discreteK2DN 1 UN US EyN EyS j (k - 1) = Ky₀ :=
    (hKy_jump (k - 1) (by omega) (by omega)).symm.trans hKy_km1S
  refine ⟨hh_band k (by omega) (by omega) j, hEy_band k (by omega) (by omega) j, ?_⟩
  ext i
  rw [semiDiscreteRHS2D_def, hx_indep j (j - 1), sub_self, neg_zero, zero_div,
    hpccuY k (by omega) hk100 rfl (hKy_jump k (by omega) hk100),
    hpccuY (k - 1) (by omega) (by omega) hKy_km1N hKy_km1S]
  simp

/-- Smooth positive-depth stationary solution with nonlinear transverse shear: $h(x, y) \equiv 1$,
quadratic zonal shear $u(x, y) = y^2$, $v = a = b = 0$, $Z \equiv 0$, $f \equiv 0$, and $g = 1$
satisfies both the PDE steady-state condition `IsQuasi1DSteadyX` and the discrete steady-state
condition `IsDiscreteQuasi1DSteadyX` (hence constant 5-component globalized fluxes
$(\bm K^x)^{\mathrm{E,W}}$ and $(\bm K^y)^{\mathrm{N,S}}$), yet with $\Theta = 13 / 10$ and
$\Delta x = \Delta y = 1$, generalized minmod transverse reconstruction yields
$u^{\mathrm{N}}_{0,0} = 0 \neq 7 / 20 = u^{\mathrm{S}}_{0,1}$ and nonzero zonal-momentum residual
`semiDiscreteRHS2D ... 0 0 1 = 7 / 20 ≠ 0`. -/
theorem exists_quadraticShear_semiDiscreteRHS2D_ne_zero :
    let hCont : ℝ × ℝ → ℝ := fun _ ↦ 1
    let uCont : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2
    let zCont : ℝ × ℝ → ℝ := fun _ ↦ 0
    let W : ℤ → ℤ → Fin 7 → ℝ := fun _ k ↦ augState2D (mrswState 1 ((k : ℝ) ^ 2) 0 0 0) 0 0
    IsQuasi1DSteadyX 1 0 0 (fun _ ↦ 0) zCont hCont uCont (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsDiscreteQuasi1DSteadyX 1 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun k ↦ (k : ℝ) ^ 2) (fun _ ↦ 0) (fun k ↦ ((k : ℝ) ^ 2) ^ 2 / 2 + 1) (fun _ ↦ 1)
        (fun _ _ ↦ 0) W ∧
      reconN (13 / 10) 1 (cellU2D W) 0 0 = 0 ∧
      reconS (13 / 10) 1 (cellU2D W) 0 1 = 7 / 20 ∧
      semiDiscreteRHS2D 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) W 0 0 1 = 7 / 20 ∧
      semiDiscreteRHS2D 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) W 0 0 ≠ 0 := by
  intro hCont uCont zCont W
  have hcont_steady : IsQuasi1DSteadyX 1 0 0 (fun _ ↦ 0) zCont hCont uCont
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isQuasi1DSteadyX_iff]
    refine ⟨fun x y ↦ by dsimp [hCont, uCont]; simp, fun _ ↦ rfl,
      fun x y ↦ by simp, fun _ ↦ rfl, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hconst : (fun ξ ↦ contEquilEnergy2DX 1 0 (fun _ ↦ 0) zCont hCont uCont
          (fun _ ↦ 0) (fun _ ↦ 0) (ξ, y)) = fun _ ↦ y ^ 4 / 2 + 1 := by
        ext ξ; rw [contEquilEnergy2DX_apply]; dsimp [zCont, hCont, uCont]; simp; ring
      rw [hconst, deriv_const]
    · have hconst : (fun η ↦ contEquilEnergy2DY 1 0 (fun _ ↦ 0) zCont hCont uCont
          (fun _ ↦ 0) (fun _ ↦ 0) (x, η)) = fun _ ↦ 1 := by
        ext η; rw [contEquilEnergy2DY_apply]; dsimp [zCont, hCont, uCont]; simp
      rw [hconst, deriv_const]
  have hv0 : cellV2D W = fun _ _ ↦ 0 := funext fun _ ↦ funext fun _ ↦ by simp [W]
  have hu_sq : cellU2D W = fun _ (k : ℤ) ↦ (k : ℝ) ^ 2 :=
    funext fun _ ↦ funext fun k ↦ by simp [W]
  have hdisc_steady : IsDiscreteQuasi1DSteadyX 1 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun k ↦ (k : ℝ) ^ 2) (fun _ ↦ 0) (fun k ↦ ((k : ℝ) ^ 2) ^ 2 / 2 + 1) (fun _ ↦ 1)
      (fun _ _ ↦ 0) W := by
    refine ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [W], fun _ k ↦ by simp [W], fun _ _ ↦ by simp [W],
      fun _ _ ↦ by simp [W], fun _ _ ↦ by simp [W], fun _ _ ↦ by simp [W],
      fun _ _ ↦ by simp [W], fun j k ↦ ?_, fun j k ↦ ?_⟩
    · rw [cellEx2D_def, hv0, coriolisTrapP2DX_zero_vel, equilEnergyCell2DX_apply]; simp [W]
    · have htrap0 : coriolisTrapP2DY 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (cellU2D W) j k = 0 := by
        rw [coriolisTrapP2DY_affine 1 0 0 0 j (by norm_num) (fun _ ↦ by ring) k]; ring
      rw [cellEy2D_def, htrap0, equilEnergyCell2DY_apply]; simp [W]
  have huN00 : reconN (13 / 10) 1 (cellU2D W) 0 0 = 0 := by
    rw [hu_sq, reconN_def, genMinmodSlope2DY_def, minmod3_def]; norm_num
  have huS01 : reconS (13 / 10) 1 (cellU2D W) 0 1 = 7 / 20 := by
    rw [hu_sq, reconS_def, genMinmodSlope2DY_def, minmod3_def]; norm_num
  have huN0m1 : reconN (13 / 10) 1 (cellU2D W) 0 (-1) = 7 / 20 := by
    rw [hu_sq, reconN_def, genMinmodSlope2DY_def, minmod3_def]; norm_num
  have huS00 : reconS (13 / 10) 1 (cellU2D W) 0 0 = 0 := by
    rw [hu_sq, reconS_def, genMinmodSlope2DY_def, minmod3_def]; norm_num
  have hW5 : (fun m n ↦ W m n 5) = fun _ _ ↦ 0 := funext fun _ ↦ funext fun _ ↦ by simp [W]
  have hW6 : (fun m n ↦ W m n 6) = fun _ _ ↦ 0 := funext fun _ ↦ funext fun _ ↦ by simp [W]
  -- Evaluate horizontal x-flux difference at (0, 0): zero by x-independence of W!
  have hx0 : pccuFlux2DX 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W 0 0 =
      pccuFlux2DX 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W (-1) 0 := by
    have hK0 := discreteK2D_const_of_steadyX (Θ := 13 / 10) hdisc_steady 0 0
    have hKm1 := discreteK2D_const_of_steadyX (Θ := 13 / 10) hdisc_steady (-1) 0
    let UE := stateU2DE 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W
    let UW := stateU2DW 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W
    let ExE := reconEquilVec2DXE 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W
    let ExW := reconEquilVec2DXW 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W
    have hdE (m : ℤ) :
        depth2DE 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W m 0 = 1 := by
      have hr := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady m 0).1
      rw [depth2DE_def, hr, hv0, coriolisMidP2DX_zero_vel, reconE_const, hBreve2DE_def]
      have h1 : reconE (13 / 10) 1 (fun m n ↦ W m n 0 + 0) m 0 - 0 = 1 := by simp [W]
      rw [h1]
      exact solveDepthCubic_eq_self (by norm_num) ((isPositiveDepthRoot_iff _ _ _ _ _ _).mpr
        ⟨by norm_num, by rw [depthCubicLHS_def]; norm_num⟩)
    have hdW (m : ℤ) :
        depth2DW 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W m 0 = 1 := by
      have hr := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady m 0).2.1
      rw [depth2DW_def, hr, hv0, coriolisMidP2DX_zero_vel, reconW_const, hBreve2DW_def]
      have h1 : reconW (13 / 10) 1 (fun m n ↦ W m n 0 + 0) m 0 - 0 = 1 := by simp [W]
      rw [h1]
      exact solveDepthCubic_eq_self (by norm_num) ((isPositiveDepthRoot_iff _ _ _ _ _ _).mpr
        ⟨by norm_num, by rw [depthCubicLHS_def]; norm_num⟩)
    have hFluxX (m : ℤ)
        (hKE : discreteK2DE 1 UE UW ExE ExW m 0 = discreteK2DE 1 UE UW ExE ExW 0 0)
        (hKW : discreteK2DW 1 UE UW ExE ExW (m + 1) 0 = discreteK2DE 1 UE UW ExE ExW 0 0) :
        pccuFlux2DX 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W m 0 =
          augState2D (discreteK2DE 1 UE UW ExE ExW 0 0) 0 0 := by
      have hrm := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady m 0).1
      have hrp := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady (m + 1) 0).2.1
      have hhat := hatDepth2DE_and_W_eq_of_reconZ_eq 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) W m 0 (by simp)
      have hs : waveSpeed2DXPlus 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W m 0 -
          waveSpeed2DXMinus 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W m 0 ≠ 0 := by
        rw [waveSpeed2DXPlus_def, waveSpeed2DXMinus_def]
        have hh' : 0 < UE m 0 0 ∨ 0 < UW (m + 1) 0 0 := by
          dsimp only [UE]; rw [stateU2DE_def, vec5_zero, hdE m]; exact Or.inl (by norm_num)
        exact (localSpeedPlus_sub_localSpeedMinus_pos (by norm_num) hh' _ _ _ _).ne'
      have hUE4 : UE m 0 4 = 0 := by dsimp only [UE]; rw [stateU2DE_def, hrm]; simp
      have hUW4 : UW (m + 1) 0 4 = 0 := by dsimp only [UW]; rw [stateU2DW_def, hrp]; simp
      have hWhat : hatStateW2DE 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W m 0 =
          hatStateW2DW 1 (13 / 10) 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W (m + 1) 0 := by
        rw [hatStateW2DE_def, hatStateW2DW_def, hrm, hrp, hhat.1, hhat.2, hdE m, hdW (m + 1),
          hW5, hW6]
        simp
      rw [pccuFlux2DX_def]; dsimp only [UE, UW, ExE, ExW] at hKE hKW hUE4 hUW4 ⊢
      exact wbPccuFlux_eq_of_steady hs
        (by rw [augFlux2DX_def, hKE, hUE4, hW5, hW6, reconE_const]; simp)
        (by rw [augFlux2DX_def, hKW, hUW4, hW5, hW6, reconW_const]; simp) hWhat
    have hKm1W : discreteK2DW 1 UE UW ExE ExW (-1 + 1) 0 = discreteK2DE 1 UE UW ExE ExW 0 0 :=
      hK0.2.1.symm
    rw [hFluxX 0 rfl hK0.1, hFluxX (-1) (hKm1.1.symm.trans hKm1W) hKm1W]
  -- Evaluate vertical y-flux component 1 at (0, 0) and (0, -1)!
  let UN := stateU2DN 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W
  let US := stateU2DS 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W
  let EyN := reconEquilVec2DYN 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W
  let EyS := reconEquilVec2DYS 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W
  have hdN (n : ℤ) :
      depth2DN 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W 0 n = 1 := by
    have hr := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 n).2.2.1
    have hmid : coriolisMidP2DY 1 (fun _ ↦ 0) (cellU2D W) 0 n = 0 := by
      rw [coriolisMidP2DY_affine 1 0 0 0 0 (fun _ ↦ by ring) n]; ring
    rw [depth2DN_def, hr, hmid, reconN_const, hBreve2DN_def]
    have h1 : reconN (13 / 10) 1 (fun m r ↦ W m r 0 + 0) 0 n - 0 = 1 := by simp [W]
    rw [h1]
    exact solveDepthCubic_eq_self (by norm_num)
      ((isPositiveDepthRoot_iff _ _ _ _ _ _).mpr ⟨by norm_num, by rw [depthCubicLHS_def]; norm_num⟩)
  have hdS (n : ℤ) :
      depth2DS 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W 0 n = 1 := by
    have hr := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 n).2.2.2.1
    have hmid : coriolisMidP2DY 1 (fun _ ↦ 0) (cellU2D W) 0 (n - 1) = 0 := by
      rw [coriolisMidP2DY_affine 1 0 0 0 0 (fun _ ↦ by ring) (n - 1)]; ring
    rw [depth2DS_def, hr, hmid, reconS_const, hBreve2DS_def]
    have h1 : reconS (13 / 10) 1 (fun m r ↦ W m r 0 + 0) 0 n - 0 = 1 := by simp [W]
    rw [h1]
    exact solveDepthCubic_eq_self (by norm_num)
      ((isPositiveDepthRoot_iff _ _ _ _ _ _).mpr ⟨by norm_num, by rw [depthCubicLHS_def]; norm_num⟩)
  have hsY (n : ℤ) :
      waveSpeed2DYPlus 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W 0 n = 1 ∧
      waveSpeed2DYMinus 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W 0 n = -1 := by
    have hrn := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 n).2.2.1
    have hrp := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 (n + 1)).2.2.2.1
    rw [waveSpeed2DYPlus_def, waveSpeed2DYMinus_def, stateU2DN_def, stateU2DS_def,
      hrn, hrp, hdN n, hdS (n + 1), localSpeedPlus_def, localSpeedMinus_def]
    simp
  have hKy0 := discreteK2D_const_of_steadyX (Θ := 13 / 10) hdisc_steady 0 0
  have hKym1 := discreteK2D_const_of_steadyX (Θ := 13 / 10) hdisc_steady 0 (-1)
  have hKy_00 : discreteK2DN 1 UN US EyN EyS 0 0 1 = 0 := by
    have hr0 := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 0).2.2.1
    rw [discreteK2DN_def, discreteR2DN_zero]
    dsimp only [UN]; rw [stateU2DN_def, hr0, hdN 0]; simp
  have hKy_01S : discreteK2DS 1 UN US EyN EyS 0 1 1 = 0 := by
    have hstep : discreteK2DS 1 UN US EyN EyS 0 (0 + 1) 1 =
        discreteK2DN 1 UN US EyN EyS 0 0 1 := congr_fun hKy0.2.2.1 1
    simpa [hKy_00] using hstep
  have hKy_00S : discreteK2DS 1 UN US EyN EyS 0 0 1 = 0 := by
    have hstep : discreteK2DN 1 UN US EyN EyS 0 0 1 =
        discreteK2DS 1 UN US EyN EyS 0 0 1 := congr_fun hKy0.2.2.2 1
    simpa [hKy_00] using hstep.symm
  have hKy_m1N : discreteK2DN 1 UN US EyN EyS 0 (-1) 1 = 0 := by
    have hstep : discreteK2DS 1 UN US EyN EyS 0 (-1 + 1) 1 =
        discreteK2DN 1 UN US EyN EyS 0 (-1) 1 := congr_fun hKym1.2.2.1 1
    simpa [hKy_00S] using hstep.symm
  dsimp only [UN, US, EyN, EyS] at hKy_00 hKy_01S hKy_00S hKy_m1N
  have hFy00 : pccuFlux2DY 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W 0 0 1 =
      -(7 / 40 : ℝ) := by
    have hr0 := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 0).2.2.1
    have hr1 := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 1).2.2.2.1
    have hhat := hatDepth2DN_and_S_eq_of_reconZ_eq 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) W 0 0 (by simp)
    have hhatN : hatDepth2DN 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) W 0 0 = 1 := hhat.1.trans (hdN 0)
    have hhatS : hatDepth2DS 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) W 0 1 = 1 := by
      have hs0 := hhat.2
      rw [show (0 : ℤ) + 1 = 1 by omega] at hs0
      exact hs0.trans (hdS 1)
    rw [pccuFlux2DY_def]; dsimp only
    simp only [wbPccuFlux_apply, (hsY 0).1, (hsY 0).2, augFlux2DY_one,
      show (0 : ℤ) + 1 = 1 by omega, hKy_00, hKy_01S,
      hatStateW2DN_def, hatStateW2DS_def, hr0, hr1, hhatN, hhatS,
      huN00, huS01, augState2D_one, equilVec2DY_apply, equilVec1D_one, vec5_one]
    norm_num
  have hFy0m1 : pccuFlux2DY 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) W 0 (-1) 1 =
      7 / 40 := by
    have hrm1 := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 (-1)).2.2.1
    have hr0S := (steadyX_recon_eq329a (Θ := 13 / 10) hdisc_steady 0 0).2.2.2.1
    have hhat := hatDepth2DN_and_S_eq_of_reconZ_eq 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) W 0 (-1) (by simp)
    have hhatN : hatDepth2DN 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) W 0 (-1) = 1 := hhat.1.trans (hdN (-1))
    have hhatS : hatDepth2DS 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) W 0 0 = 1 := by
      have hs0 := hhat.2
      rw [show (-1 : ℤ) + 1 = 0 by omega] at hs0
      exact hs0.trans (hdS 0)
    rw [pccuFlux2DY_def]; dsimp only
    simp only [wbPccuFlux_apply, (hsY (-1)).1, (hsY (-1)).2, augFlux2DY_one,
      show (-1 : ℤ) + 1 = 0 by omega, hKy_m1N, hKy_00S,
      hatStateW2DN_def, hatStateW2DS_def, hrm1, hr0S, hhatN, hhatS,
      huN0m1, huS00, augState2D_one, equilVec2DY_apply, equilVec1D_one, vec5_one]
    norm_num
  have hRHS1 : semiDiscreteRHS2D 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) W 0 0 1 = 7 / 20 := by
    rw [semiDiscreteRHS2D_def, show (0 : ℤ) - 1 = -1 by omega, hx0, sub_self, hFy00, hFy0m1]
    norm_num
  refine ⟨hcont_steady, hdisc_steady, huN00, huS01, hRHS1, fun hzero ↦ ?_⟩
  have h0 : semiDiscreteRHS2D 1 (13 / 10) 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) W 0 0 1 = 0 := congr_fun hzero 1
  linarith

end
end Papers.arxiv_2312_02881
