module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Simon-Christian Klein and Thomas Sonar, "Entropy-aware non-oscillatory high-order finite volume
methods using the Dafermos entropy rate criterion", arXiv:2302.08971 (v1),
https://arxiv.org/abs/2302.08971. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2302.08971/README.md. -/

public import Papers.arxiv_2302_08971.ViscosityDistributor
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Burgers' Equation Numerical Test Cases and Hann Window Mollifier

This module formalizes the mathematical setup, exact solutions, and viscosity-distributor weights of
the numerical test suite in Section 5 (`5_tests.tex`) of Klein and Sonar (`arXiv:2302.08971v1`):

1. **Scalar Burgers' conservation law (`5_tests.tex` §5.1)**:
   - Uses `burgersVecFlux`, `burgersVecEntropy`, and `burgersVecEntropyFlux` from
     `Papers.«arxiv-2302.08971».Preliminaries` (`burgersVec_isEntropyPair_and_strictlyHyperbolic`).
2. **Test initial condition $u_1(x) = \sin(\pi x)$ (`5_tests.tex` §5.1)**:
   - `burgersIC1` (`2`-periodic and `ContDiff ℝ ⊤`), and characteristic breaking time
     `t_b = 1 / π` (`burgersIC1_characteristic_breaking_time`).
3. **Test initial condition $u_2$ (Riemann rarefaction fan, `5_tests.tex` §5.1)**:
   - `burgersIC2` and `burgersRarefactionFan`, proving continuity across the characteristics
     $x - 1 = \pm t$ (`continuousOn_burgersRarefactionFan`), exact `t = 0` limits, and exact
     Burgers' PDE satisfaction inside the fan $-t < x - 1 < t$ (`burgersRarefactionFan_sol`).
4. **Test initial condition $u_3(x) = 1 + \sin(\pi x)/50$ and implicit characteristic solution
   (`5_tests.tex` §5.1)**:
   - `burgersIC3` (`|u₃'(x)| ≤ π/50`), contraction mapping `charFixedPointMap` with Lipschitz
     constant `t * (π / 50) < 1` for `0 ≤ t < 50 / π`, unique implicit solution
     `burgersCharSol3` via Banach fixed point `ContractingWith.fixedPoint`, explicit partial
     derivatives (`burgersCharSol3_hasDerivAt_x`, `burgersCharSol3_hasDerivWithinAt_t`), and
     unconditional $C^1$ Burgers' PDE satisfaction (`burgersCharSol3_hasDeriv_pde`,
     `burgersCharSol3_satisfies_pde`).
5. **Hann window mollifier (`5_tests.tex` §5.1 lines 24–25)**:
   - `hannWindow` of width $w = 11$ ($p = 5$):
     $\sigma_l = \frac{1}{5}\sin^2\bigl(\frac{\pi (l + 5)}{10}\bigr)$, proving nonnegativity,
     strict interior positivity on $[-4, 4]$ (`hannWindow_pos_interior`), symmetry
     $\sigma(-l) = \sigma(l)$, center height $\sigma(0) = 1/5$, unit normalization
     $\sum_{l=-5}^5 \sigma_l = 1$, and amplification factor $(\sigma_0)^{-1} = 5$.

## Main declarations

- `Papers.«arxiv-2302.08971».burgersIC1`
- `Papers.«arxiv-2302.08971».burgersIC1_periodic`
- `Papers.«arxiv-2302.08971».burgersIC1_characteristic_breaking_time`
- `Papers.«arxiv-2302.08971».burgersIC2`
- `Papers.«arxiv-2302.08971».burgersRarefactionFan`
- `Papers.«arxiv-2302.08971».continuousOn_burgersRarefactionFan`
- `Papers.«arxiv-2302.08971».burgersRarefactionFan_sol`
- `Papers.«arxiv-2302.08971».burgersIC3`
- `Papers.«arxiv-2302.08971».burgersCharSol3`
- `Papers.«arxiv-2302.08971».burgersCharSol3_fixedPoint`
- `Papers.«arxiv-2302.08971».burgersCharSol3_unique`
- `Papers.«arxiv-2302.08971».burgersCharSol3_hasDeriv_pde`
- `Papers.«arxiv-2302.08971».burgersCharSol3_hasDerivAt_x`
- `Papers.«arxiv-2302.08971».burgersCharSol3_hasDerivWithinAt_t`
- `Papers.«arxiv-2302.08971».burgersCharSol3_satisfies_pde`
- `Papers.«arxiv-2302.08971».hannWindow`
- `Papers.«arxiv-2302.08971».hannWindow_nonneg`
- `Papers.«arxiv-2302.08971».hannWindow_pos_interior`
- `Papers.«arxiv-2302.08971».hannWindow_symm`
- `Papers.«arxiv-2302.08971».hannWindow_zero`
- `Papers.«arxiv-2302.08971».hannWindow_sum`
- `Papers.«arxiv-2302.08971».hannWindow_inv_zero`

## Source correspondence

- `5_tests.tex`:
  - Burgers' equation and initial data $u_1, u_2, u_3$ (§5.1 lines 6–23):
    `burgersIC1`, `burgersIC1_periodic`, `burgersIC1_characteristic_breaking_time`,
    `burgersIC2`, `burgersRarefactionFan`, `continuousOn_burgersRarefactionFan`,
    `burgersRarefactionFan_sol`, `burgersIC3`, `burgersCharSol3`,
    `burgersCharSol3_fixedPoint`, `burgersCharSol3_unique`, `burgersCharSol3_hasDeriv_pde`,
    `burgersCharSol3_hasDerivAt_x`, `burgersCharSol3_hasDerivWithinAt_t`,
    `burgersCharSol3_satisfies_pde`.
  - Hann window shape function ($w = 11$, $A = 5$, §5.1 lines 24–25):
    `hannWindow`, `hannWindow_nonneg`, `hannWindow_pos_interior`, `hannWindow_symm`,
    `hannWindow_zero`, `hannWindow_sum`, `hannWindow_inv_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2302_08971

/-! ### 1. Initial Condition $u_1(x) = \sin(\pi x)$ and Breaking Time -/

section TestIC1

/-- Smooth $2$-periodic Burgers' test initial datum (`5_tests.tex` line 12): $u_1(x) = \sin(\pi x)$.
-/
noncomputable def burgersIC1 (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x)

theorem burgersIC1_periodic (x : ℝ) : burgersIC1 (x + 2) = burgersIC1 x := by
  rw [burgersIC1, burgersIC1, mul_add, show Real.pi * 2 = 2 * Real.pi by ring,
    Real.sin_add_two_pi]

theorem burgersIC1_hasDerivAt (x : ℝ) :
    HasDerivAt burgersIC1 (Real.pi * Real.cos (Real.pi * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have hc := (Real.hasDerivAt_sin (Real.pi * x)).comp x h1
  refine hc.congr_deriv ?_
  ring

/-- Classical shock-formation time $t_b = 1 / \pi$ (`5_tests.tex` lines 14, 28): for
$0 \le t < 1/\pi$, the characteristic map $x_0 \mapsto x_0 + t u_1(x_0)$ is strictly increasing
everywhere, while at $x_0 = 1$ (where $u_1'(1) = -\pi$) the Jacobian vanishes at $t = 1/\pi$. -/
theorem burgersIC1_characteristic_breaking_time :
    (∀ t : ℝ, 0 ≤ t → t < 1 / Real.pi →
      StrictMono (fun x₀ : ℝ ↦ x₀ + t * burgersIC1 x₀)) ∧
      (1 + (1 / Real.pi) * (Real.pi * Real.cos (Real.pi * 1)) = 0) := by
  constructor
  · intro t ht0 ht_lt
    refine strictMono_of_deriv_pos fun x ↦ ?_
    have hd : HasDerivAt (fun y : ℝ ↦ y + t * burgersIC1 y)
        (1 + t * (Real.pi * Real.cos (Real.pi * x))) x :=
      (hasDerivAt_id x).add ((burgersIC1_hasDerivAt x).const_mul t)
    rw [hd.deriv]
    have hcos : -1 ≤ Real.cos (Real.pi * x) := Real.neg_one_le_cos _
    have ht_pi : t * Real.pi < 1 := by
      calc t * Real.pi < (1 / Real.pi) * Real.pi :=
            mul_lt_mul_of_pos_right ht_lt Real.pi_pos
        _ = 1 := one_div_mul_cancel Real.pi_ne_zero
    have hmul : -(t * Real.pi) ≤ t * (Real.pi * Real.cos (Real.pi * x)) := by
      have h1 : -1 * (t * Real.pi) ≤ Real.cos (Real.pi * x) * (t * Real.pi) :=
        mul_le_mul_of_nonneg_right hcos (mul_nonneg ht0 Real.pi_pos.le)
      linarith
    linarith
  · simp [Real.pi_ne_zero]

end TestIC1

/-! ### 2. Riemann Rarefaction Initial Datum $u_2$ and Self-Similar Fan Solution -/

section TestIC2

/-- Riemann rarefaction initial datum (`5_tests.tex` line 12): `-1` for `x < 1`, `1` for `1 ≤ x`.
-/
noncomputable def burgersIC2 (x : ℝ) : ℝ :=
  if x < 1 then -1 else 1

/-- Exact entropy rarefaction wave (`5_tests.tex` line 16) for $u_2$ at $t > 0$ (extended to
`burgersIC2` at $t = 0$): $-1$ for $x - 1 \le -t$, $(x - 1)/t$ for $-t < x - 1 < t$, and $1$ for
$t \le x - 1$. -/
noncomputable def burgersRarefactionFan (x t : ℝ) : ℝ :=
  if t ≤ 0 then burgersIC2 x
  else if x - 1 ≤ -t then -1
  else if t ≤ x - 1 then 1
  else (x - 1) / t

theorem burgersRarefactionFan_at_zero (x : ℝ) :
    burgersRarefactionFan x 0 = burgersIC2 x := by
  simp [burgersRarefactionFan]

theorem burgersRarefactionFan_bounds {x t : ℝ} (ht : 0 < t) :
    -1 ≤ burgersRarefactionFan x t ∧ burgersRarefactionFan x t ≤ 1 := by
  dsimp [burgersRarefactionFan]
  split_ifs with h0 h1 h2
  · exact absurd ht (not_lt.mpr h0)
  · norm_num
  · norm_num
  · push Not at h1 h2
    constructor
    · rw [le_div_iff₀ ht]; linarith
    · rw [div_le_iff₀ ht]; linarith

/-- Continuity of `burgersRarefactionFan` on the entire space-time half-plane `ℝ × {t | 0 < t}`. -/
theorem continuousOn_burgersRarefactionFan :
    ContinuousOn (Function.uncurry burgersRarefactionFan) {p : ℝ × ℝ | 0 < p.2} := by
  let g : ℝ × ℝ → ℝ := fun p ↦ max (-1 : ℝ) (min 1 ((p.1 - 1) / p.2))
  have hg : ContinuousOn g {p : ℝ × ℝ | 0 < p.2} := by
    refine ContinuousOn.sup continuousOn_const
      (ContinuousOn.inf continuousOn_const (ContinuousOn.div
        (continuous_fst.continuousOn.sub continuousOn_const)
        continuous_snd.continuousOn fun p hp ↦ (Set.mem_ofPred_eq.mp hp).ne'))
  refine hg.congr fun p hp ↦ ?_
  have ht : 0 < p.2 := Set.mem_ofPred_eq.mp hp
  dsimp [Function.uncurry, burgersRarefactionFan, g]
  split_ifs with h0 h1 h2
  · exact absurd ht (not_lt.mpr h0)
  · have hdiv : (p.1 - 1) / p.2 ≤ -1 := (div_le_iff₀ ht).mpr (by linarith)
    have hmin : min 1 ((p.1 - 1) / p.2) = (p.1 - 1) / p.2 := min_eq_right (by linarith)
    rw [hmin, max_eq_left hdiv]
  · have hdiv : 1 ≤ (p.1 - 1) / p.2 := (le_div_iff₀ ht).mpr (by linarith)
    have hmin : min 1 ((p.1 - 1) / p.2) = 1 := min_eq_left hdiv
    rw [hmin]
    norm_num
  · push Not at h1 h2
    have hlo : -1 < (p.1 - 1) / p.2 := (lt_div_iff₀ ht).mpr (by linarith)
    have hhi : (p.1 - 1) / p.2 < 1 := (div_lt_iff₀ ht).mpr (by linarith)
    rw [min_eq_right hhi.le, max_eq_right hlo.le]

/-- Inside the rarefaction fan `-t < x - 1 < t` (`0 < t`), `u(x, t) = (x - 1) / t` satisfies
Burgers' PDE $\partial_t u + u\,\partial_x u = 0$ identically. -/
theorem burgersRarefactionFan_sol {x t : ℝ} (ht : 0 < t) (hlo : -t < x - 1) (hhi : x - 1 < t) :
    let u := burgersRarefactionFan
    HasDerivAt (fun s ↦ u x s) (-(x - 1) / t ^ 2) t ∧
      HasDerivAt (fun y ↦ (u y t) ^ 2 / 2) ((x - 1) / t ^ 2) x ∧
      -(x - 1) / t ^ 2 + (x - 1) / t ^ 2 = 0 := by
  intro u
  have hmem_t : ∀ᶠ s in nhds t, 0 < s ∧ -s < x - 1 ∧ x - 1 < s := by
    have h1 : ∀ᶠ s in nhds t, 0 < s := isOpen_Ioi.eventually_mem ht
    have h2 : ∀ᶠ s in nhds t, -(x - 1) < s :=
      isOpen_Ioi.eventually_mem (show -(x - 1) < t by linarith)
    have h3 : ∀ᶠ s in nhds t, x - 1 < s := isOpen_Ioi.eventually_mem hhi
    exact (h1.and (h2.and h3)).mono fun s ⟨hs1, hs2, hs3⟩ ↦ ⟨hs1, by linarith, hs3⟩
  have hev_t : (fun s ↦ u x s) =ᶠ[nhds t] (fun s ↦ (x - 1) / s) := by
    refine hmem_t.mono fun s ⟨hs, hs1, hs2⟩ ↦ ?_
    dsimp [u, burgersRarefactionFan]
    split_ifs with hs0 h1 h2
    · exact absurd hs (not_lt.mpr hs0)
    · exact absurd hs1 (not_lt.mpr h1)
    · exact absurd hs2 (not_lt.mpr h2)
    · rfl
  have hdt : HasDerivAt (fun s ↦ u x s) (-(x - 1) / t ^ 2) t := by
    have hdiv : HasDerivAt (fun s ↦ (x - 1) / s) ((0 * t - (x - 1) * 1) / t ^ 2) t :=
      (hasDerivAt_const t (x - 1)).div (hasDerivAt_id t) ht.ne'
    have hdiv' : HasDerivAt (fun s ↦ (x - 1) / s) (-(x - 1) / t ^ 2) t := by
      convert hdiv using 1
      ring
    exact hdiv'.congr_of_eventuallyEq hev_t
  have hmem_x : ∀ᶠ y in nhds x, -t < y - 1 ∧ y - 1 < t := by
    have h1 : ∀ᶠ y in nhds x, 1 - t < y := isOpen_Ioi.eventually_mem (show 1 - t < x by linarith)
    have h2 : ∀ᶠ y in nhds x, y < 1 + t := isOpen_Iio.eventually_mem (show x < 1 + t by linarith)
    exact (h1.and h2).mono fun y ⟨hy1, hy2⟩ ↦ ⟨by linarith, by linarith⟩
  have hev_x : (fun y ↦ (u y t) ^ 2 / 2) =ᶠ[nhds x] (fun y ↦ ((y - 1) / t) ^ 2 / 2) := by
    refine hmem_x.mono fun y ⟨hy1, hy2⟩ ↦ ?_
    dsimp [u, burgersRarefactionFan]
    split_ifs with ht0 h1 h2
    · exact absurd ht (not_lt.mpr ht0)
    · exact absurd hy1 (not_lt.mpr h1)
    · exact absurd hy2 (not_lt.mpr h2)
    · rfl
  have hdx : HasDerivAt (fun y ↦ (u y t) ^ 2 / 2) ((x - 1) / t ^ 2) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (y - 1) / t) (1 / t) x := by
      have h0 : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
      simpa using h0.div_const t
    have hsq := (hlin.pow 2).div_const 2
    have hsq' : HasDerivAt (fun y : ℝ ↦ ((y - 1) / t) ^ 2 / 2) ((x - 1) / t ^ 2) x := by
      convert hsq using 1
      ring
    exact hsq'.congr_of_eventuallyEq hev_x
  exact ⟨hdt, hdx, by ring⟩

end TestIC2

/-! ### 3. Initial Condition $u_3$ and Implicit Characteristic Solution -/

section TestIC3

/-- Smooth high-order convergence test initial datum (`5_tests.tex` line 12):
$u_3(x) = 1 + \frac{\sin(\pi x)}{50}$. -/
noncomputable def burgersIC3 (x : ℝ) : ℝ :=
  1 + Real.sin (Real.pi * x) / 50

theorem burgersIC3_bounds (x : ℝ) : 49 / 50 ≤ burgersIC3 x ∧ burgersIC3 x ≤ 51 / 50 := by
  have h1 := Real.neg_one_le_sin (Real.pi * x)
  have h2 := Real.sin_le_one (Real.pi * x)
  rw [burgersIC3]
  constructor <;> linarith

theorem burgersIC3_hasDerivAt (x : ℝ) :
    HasDerivAt burgersIC3 ((Real.pi / 50) * Real.cos (Real.pi * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 := (((Real.hasDerivAt_sin (Real.pi * x)).comp x h1).div_const 50).const_add 1
  refine h2.congr_deriv ?_
  ring

theorem burgersIC3_lipschitz : LipschitzWith ⟨Real.pi / 50, by positivity⟩ burgersIC3 := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (burgersIC3_hasDerivAt x).differentiableAt)
    fun x ↦ ?_
  rw [(burgersIC3_hasDerivAt x).deriv]
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 50)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- Fixed-point operator $T_{x,t}(w) = u_3(x - w \cdot t)$ solving the Burgers' implicit
characteristic equation $u(x, t) = u_3(x - u(x, t) t)$ (`5_tests.tex` lines 21–23). -/
noncomputable def charFixedPointMap (x t w : ℝ) : ℝ :=
  burgersIC3 (x - w * t)

theorem charFixedPointMap_contracting {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 50 / Real.pi) (x : ℝ) :
    ContractingWith
      ⟨t * (Real.pi / 50), mul_nonneg ht0 (by positivity)⟩
      (charFixedPointMap x t) := by
  have hk_lt : (t * (Real.pi / 50) : ℝ) < 1 := by
    calc t * (Real.pi / 50)
        < (50 / Real.pi) * (Real.pi / 50) := mul_lt_mul_of_pos_right ht_lt (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  refine ⟨by exact_mod_cast hk_lt, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  dsimp [charFixedPointMap]
  have hlip := burgersIC3_lipschitz.dist_le_mul (x - w₁ * t) (x - w₂ * t)
  have hd : dist (x - w₁ * t) (x - w₂ * t) = t * dist w₁ w₂ := by
    rw [Real.dist_eq, Real.dist_eq, show (x - w₁ * t) - (x - w₂ * t) = t * (w₂ - w₁) by ring,
      abs_mul, abs_of_nonneg ht0, abs_sub_comm]
  rw [hd] at hlip
  calc dist (burgersIC3 (x - w₁ * t)) (burgersIC3 (x - w₂ * t))
      ≤ (Real.pi / 50) * (t * dist w₁ w₂) := hlip
    _ = (t * (Real.pi / 50)) * dist w₁ w₂ := by ring

/-- Unique implicit characteristic solution `u(x, t)` to Burgers' equation with initial datum
$u_3(x) = 1 + \sin(\pi x)/50$ for $0 \le t < 50/\pi$, defined as the Banach fixed point of
`charFixedPointMap x t` (`5_tests.tex` lines 20–23). -/
noncomputable def burgersCharSol3 (x t : ℝ) : ℝ :=
  if h : 0 ≤ t ∧ t < 50 / Real.pi then
    (charFixedPointMap_contracting h.1 h.2 x).fixedPoint (charFixedPointMap x t)
  else burgersIC3 x

/-- Exact fixed-point property: `burgersCharSol3 x t = u₃(x - burgersCharSol3 x t * t)` for all
`0 ≤ t < 50 / π`. -/
theorem burgersCharSol3_fixedPoint {x t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 50 / Real.pi) :
    burgersCharSol3 x t = burgersIC3 (x - burgersCharSol3 x t * t) := by
  dsimp [burgersCharSol3]
  split_ifs with h
  · exact ((charFixedPointMap_contracting h.1 h.2 x).fixedPoint_isFixedPt).symm
  · exact absurd ⟨ht0, ht_lt⟩ h

/-- Uniqueness of the implicit characteristic solution for `0 ≤ t < 50 / π`. -/
theorem burgersCharSol3_unique {x t w : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 50 / Real.pi)
    (hw : w = burgersIC3 (x - w * t)) : w = burgersCharSol3 x t := by
  dsimp [burgersCharSol3]
  split_ifs with h
  · exact (charFixedPointMap_contracting h.1 h.2 x).fixedPoint_unique hw.symm
  · exact absurd ⟨ht0, ht_lt⟩ h

/-- At `t = 0`, `burgersCharSol3` recovers the initial condition `burgersIC3`. -/
theorem burgersCharSol3_at_zero (x : ℝ) : burgersCharSol3 x 0 = burgersIC3 x := by
  have hpi : (0 : ℝ) < 50 / Real.pi := div_pos (by norm_num) Real.pi_pos
  have h := burgersCharSol3_fixedPoint (x := x) le_rfl hpi
  simpa using h

/-- Verification that any branch `u : ℝ × ℝ → ℝ` differentiable at `(x, t)` (with `0 < t < 50 / π`,
or differentiability along the positive-time domain `Set.Ico 0 (50 / Real.pi)`) satisfying the
implicit characteristic equation `u p = u₃(p.1 - u p * p.2)` for `0 ≤ p.2 < 50 / π` satisfies
Burgers' PDE $\partial_t u + u\,\partial_x u = 0$ (`5_tests.tex` lines 20–23). -/
theorem burgersCharSol3_hasDeriv_pde {u : ℝ × ℝ → ℝ} {x t : ℝ} (ht0 : 0 ≤ t)
    (ht_lt : t < 50 / Real.pi)
    (himp : ∀ p : ℝ × ℝ, 0 ≤ p.2 → p.2 < 50 / Real.pi →
      u p = burgersIC3 (p.1 - u p * p.2))
    {ut ux : ℝ} (hut : HasDerivWithinAt (fun s ↦ u (x, s)) ut (Set.Ico 0 (50 / Real.pi)) t)
    (hux : HasDerivAt (fun y ↦ u (y, t)) ux x) :
    ut + u (x, t) * ux = 0 := by
  let k : ℝ := (Real.pi / 50) * Real.cos (Real.pi * (x - u (x, t) * t))
  have hk_bound : |k| ≤ Real.pi / 50 := by
    dsimp [k]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 50)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hkt_lt1 : t * |k| < 1 := by
    have h1 : t * |k| ≤ t * (Real.pi / 50) := mul_le_mul_of_nonneg_left hk_bound ht0
    have h2 : t * (Real.pi / 50) < 1 := by
      calc t * (Real.pi / 50) < (50 / Real.pi) * (Real.pi / 50) :=
            mul_lt_mul_of_pos_right ht_lt (by positivity)
        _ = 1 := by field_simp [Real.pi_ne_zero]
    linarith
  have hdenom_ne : 1 + t * k ≠ 0 := by
    have h1 : t * (-|k|) ≤ t * k := mul_le_mul_of_nonneg_left (neg_abs_le k) ht0
    linarith
  let I : Set ℝ := Set.Ico 0 (50 / Real.pi)
  have htI : t ∈ I := ⟨ht0, ht_lt⟩
  have heq_t : Set.EqOn (fun s ↦ u (x, s)) (fun s ↦ burgersIC3 (x - u (x, s) * s)) I :=
    fun s hs ↦ himp (x, s) hs.1 hs.2
  have hd_arg_t : HasDerivWithinAt (fun s ↦ x - u (x, s) * s)
      (-(ut * t + u (x, t) * 1)) I t :=
    (hut.mul (hasDerivAt_id t).hasDerivWithinAt).const_sub x
  have hd_rhs_t : HasDerivWithinAt (fun s ↦ burgersIC3 (x - u (x, s) * s))
      (k * (-(ut * t + u (x, t) * 1))) I t := by
    change HasDerivWithinAt (burgersIC3 ∘ fun s ↦ x - u (x, s) * s)
      (k * (-(ut * t + u (x, t) * 1))) I t
    exact (burgersIC3_hasDerivAt (x - u (x, t) * t)).comp_hasDerivWithinAt t hd_arg_t
  have hd_rhs_t' : HasDerivWithinAt (fun s ↦ u (x, s)) (k * (-(ut * t + u (x, t) * 1))) I t :=
    hd_rhs_t.congr heq_t (heq_t htI)
  have huniq_t : UniqueDiffWithinAt ℝ I t :=
    uniqueDiffOn_Ico 0 (50 / Real.pi) t htI
  have hut_eq : ut = k * (-(ut * t + u (x, t) * 1)) := huniq_t.eq_deriv I hut hd_rhs_t'
  have hd_arg_x : HasDerivAt (fun y ↦ y - u (y, t) * t) (1 - ux * t) x :=
    (hasDerivAt_id x).sub (hux.mul_const t)
  have hd_rhs_x : HasDerivAt (fun y ↦ burgersIC3 (y - u (y, t) * t)) (k * (1 - ux * t)) x := by
    change HasDerivAt (burgersIC3 ∘ fun y ↦ y - u (y, t) * t) (k * (1 - ux * t)) x
    exact (burgersIC3_hasDerivAt (x - u (x, t) * t)).comp x hd_arg_x
  have heq_x : (fun y ↦ u (y, t)) = fun y ↦ burgersIC3 (y - u (y, t) * t) :=
    funext fun y ↦ himp (y, t) ht0 ht_lt
  have hd_rhs_x' : HasDerivAt (fun y ↦ u (y, t)) (k * (1 - ux * t)) x := by
    simpa [← heq_x] using hd_rhs_x
  have hux_eq : ux = k * (1 - ux * t) := hux.unique hd_rhs_x'
  have hut_solved : (1 + t * k) * ut = -(k * u (x, t)) := by linarith
  have hux_solved : (1 + t * k) * ux = k := by linarith
  have hcomb : (1 + t * k) * (ut + u (x, t) * ux) = 0 := by
    calc (1 + t * k) * (ut + u (x, t) * ux)
        = (1 + t * k) * ut + u (x, t) * ((1 + t * k) * ux) := by ring
      _ = -(k * u (x, t)) + u (x, t) * k := by rw [hut_solved, hux_solved]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hcomb).resolve_left hdenom_ne

private theorem burgersCharSol3_denom_pos {x t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 50 / Real.pi) :
    0 < 1 + t * ((Real.pi / 50) * Real.cos (Real.pi * (x - burgersCharSol3 x t * t))) := by
  set k : ℝ := (Real.pi / 50) * Real.cos (Real.pi * (x - burgersCharSol3 x t * t))
  have hk_bound : |k| ≤ Real.pi / 50 := by
    dsimp [k]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 50)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have ht_pi : t * (Real.pi / 50) < 1 := by
    calc t * (Real.pi / 50) < (50 / Real.pi) * (Real.pi / 50) :=
          mul_lt_mul_of_pos_right ht_lt (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  have h1 : t * |k| ≤ t * (Real.pi / 50) := mul_le_mul_of_nonneg_left hk_bound ht0
  have h2 : t * (-|k|) ≤ t * k := mul_le_mul_of_nonneg_left (neg_abs_le k) ht0
  linarith

/-- Spatial differentiability of the implicit characteristic solution `burgersCharSol3` for
`0 ≤ t < 50 / π`, with explicit partial derivative `k / (1 + t * k)` (`5_tests.tex` lines 20–23).
-/
theorem burgersCharSol3_hasDerivAt_x {x t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 50 / Real.pi) :
    let u := burgersCharSol3 x t
    let k := (Real.pi / 50) * Real.cos (Real.pi * (x - u * t))
    HasDerivAt (fun y ↦ burgersCharSol3 y t) (k / (1 + t * k)) x := by
  intro u₀ k
  let f : ℝ → ℝ := fun y ↦ burgersCharSol3 y t
  let z : ℝ → ℝ := fun y ↦ y - f y * t
  let z₀ : ℝ := x - u₀ * t
  have hdenom_ne : 1 + t * k ≠ 0 := (burgersCharSol3_denom_pos (x := x) ht0 ht_lt).ne'
  have ht_pi : t * (Real.pi / 50) < 1 := by
    calc t * (Real.pi / 50) < (50 / Real.pi) * (Real.pi / 50) :=
          mul_lt_mul_of_pos_right ht_lt (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  have h1m_pos : 0 < 1 - t * (Real.pi / 50) := by linarith
  let L : ℝ := (Real.pi / 50) / (1 - t * (Real.pi / 50))
  have hL_nonneg : 0 ≤ L := by positivity
  have hf_lip : ∀ y : ℝ, |f y - u₀| ≤ L * |y - x| := fun y ↦ by
    have hfix_y : f y = burgersIC3 (z y) := burgersCharSol3_fixedPoint ht0 ht_lt
    have hfix_x : u₀ = burgersIC3 z₀ := burgersCharSol3_fixedPoint ht0 ht_lt
    have hlip := burgersIC3_lipschitz.dist_le_mul (z y) z₀
    rw [← hfix_y, ← hfix_x, Real.dist_eq, Real.dist_eq] at hlip
    change |f y - u₀| ≤ (Real.pi / 50) * |z y - z₀| at hlip
    have hz_le : |z y - z₀| ≤ |y - x| + t * |f y - u₀| := by
      have hsub : z y - z₀ = (y - x) + -((f y - u₀) * t) := by dsimp [z, z₀]; ring
      rw [hsub]
      calc |(y - x) + -((f y - u₀) * t)|
          ≤ |y - x| + |-((f y - u₀) * t)| := abs_add_le _ _
        _ = |y - x| + t * |f y - u₀| := by
            rw [abs_neg, abs_mul, abs_of_nonneg ht0, mul_comm]
    have hstep : (1 - t * (Real.pi / 50)) * |f y - u₀| ≤ (Real.pi / 50) * |y - x| := by
      have hmul : (Real.pi / 50) * |z y - z₀| ≤ (Real.pi / 50) * (|y - x| + t * |f y - u₀|) :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
      linarith
    have hdiv := (le_div_iff₀' h1m_pos).mpr hstep
    calc |f y - u₀| ≤ (Real.pi / 50) * |y - x| / (1 - t * (Real.pi / 50)) := hdiv
      _ = L * |y - x| := by dsimp [L]; ring
  let C : ℝ := 1 + t * L
  have hC_nonneg : 0 ≤ C := by positivity
  have hz_lip : ∀ y : ℝ, |z y - z₀| ≤ C * |y - x| := fun y ↦ by
    have hsub : z y - z₀ = (y - x) + -((f y - u₀) * t) := by dsimp [z, z₀]; ring
    rw [hsub]
    calc |(y - x) + -((f y - u₀) * t)|
        ≤ |y - x| + |-((f y - u₀) * t)| := abs_add_le _ _
      _ = |y - x| + t * |f y - u₀| := by
          rw [abs_neg, abs_mul, abs_of_nonneg ht0, mul_comm]
      _ ≤ |y - x| + t * (L * |y - x|) := by gcongr; exact hf_lip y
      _ = C * |y - x| := by dsimp [C]; ring
  have hz_tendsto : Filter.Tendsto z (nhds x) (nhds z₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
    filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    rw [Real.dist_eq]
    calc |z y - z₀| ≤ C * |y - x| := hz_lip y
      _ ≤ (C + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hz_bigO : (fun y ↦ z y - z₀) =O[nhds x] (fun y ↦ y - x) := by
    refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun y ↦ ?_)
    simpa [Real.norm_eq_abs] using hz_lip y
  have hic_o := (hasDerivAt_iff_isLittleO.mp (burgersIC3_hasDerivAt z₀)).comp_tendsto hz_tendsto
  have hcomp_o :
      (fun y ↦ burgersIC3 (z y) - burgersIC3 z₀ - (z y - z₀) • k) =o[nhds x] (fun y ↦ y - x) :=
    hic_o.trans_isBigO hz_bigO
  have hscaled := hcomp_o.const_mul_left (1 + t * k)⁻¹
  refine hasDerivAt_iff_isLittleO.mpr ?_
  refine hscaled.congr' (Filter.Eventually.of_forall fun y ↦ ?_) Filter.EventuallyEq.rfl
  dsimp only
  have hfix_y : burgersIC3 (z y) = f y := (burgersCharSol3_fixedPoint ht0 ht_lt).symm
  have hfix_x : burgersIC3 z₀ = u₀ := (burgersCharSol3_fixedPoint ht0 ht_lt).symm
  rw [hfix_y, hfix_x, smul_eq_mul, smul_eq_mul]
  change (1 + t * k)⁻¹ * (f y - u₀ - (z y - z₀) * k) = f y - u₀ - (y - x) * (k / (1 + t * k))
  dsimp [z, z₀]
  field_simp [hdenom_ne]
  ring

/-- Temporal differentiability of the implicit characteristic solution `burgersCharSol3` on
`Set.Ico 0 (50 / Real.pi)`, with explicit partial derivative `-(k * u) / (1 + t * k)`
(`5_tests.tex` lines 20–23). -/
theorem burgersCharSol3_hasDerivWithinAt_t {x t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 50 / Real.pi) :
    let u := burgersCharSol3 x t
    let k := (Real.pi / 50) * Real.cos (Real.pi * (x - u * t))
    HasDerivWithinAt (fun s ↦ burgersCharSol3 x s)
      (-(k * u) / (1 + t * k)) (Set.Ico 0 (50 / Real.pi)) t := by
  intro u₀ k
  let I : Set ℝ := Set.Ico 0 (50 / Real.pi)
  let v : ℝ → ℝ := fun s ↦ burgersCharSol3 x s
  let z : ℝ → ℝ := fun s ↦ x - v s * s
  let z₀ : ℝ := x - u₀ * t
  have hdenom_ne : 1 + t * k ≠ 0 := (burgersCharSol3_denom_pos (x := x) ht0 ht_lt).ne'
  let tmax : ℝ := (t + 50 / Real.pi) / 2
  have ht_lt_max : t < tmax := by dsimp [tmax]; linarith
  have hmax_lt : tmax < 50 / Real.pi := by dsimp [tmax]; linarith
  have hmax_nonneg : 0 ≤ tmax := by linarith
  have hmax_pi : tmax * (Real.pi / 50) < 1 := by
    calc tmax * (Real.pi / 50) < (50 / Real.pi) * (Real.pi / 50) :=
          mul_lt_mul_of_pos_right hmax_lt (by positivity)
      _ = 1 := by field_simp [Real.pi_ne_zero]
  have h1m_pos : 0 < 1 - tmax * (Real.pi / 50) := by linarith
  let M : ℝ := (Real.pi / 50) * |u₀| / (1 - tmax * (Real.pi / 50))
  have hM_nonneg : 0 ≤ M := by positivity
  have hv_lip : ∀ s ∈ I, s < tmax → |v s - u₀| ≤ M * |s - t| := fun s hsI hs_lt ↦ by
    have hfix_s : v s = burgersIC3 (z s) := burgersCharSol3_fixedPoint hsI.1 hsI.2
    have hfix_t : u₀ = burgersIC3 z₀ := burgersCharSol3_fixedPoint ht0 ht_lt
    have hlip := burgersIC3_lipschitz.dist_le_mul (z s) z₀
    rw [← hfix_s, ← hfix_t, Real.dist_eq, Real.dist_eq] at hlip
    change |v s - u₀| ≤ (Real.pi / 50) * |z s - z₀| at hlip
    have hz_le : |z s - z₀| ≤ tmax * |v s - u₀| + |u₀| * |s - t| := by
      have hsub : z s - z₀ = -((v s - u₀) * s + u₀ * (s - t)) := by dsimp [z, z₀]; ring
      rw [hsub, abs_neg]
      calc |(v s - u₀) * s + u₀ * (s - t)|
          ≤ |(v s - u₀) * s| + |u₀ * (s - t)| := abs_add_le _ _
        _ = |v s - u₀| * s + |u₀| * |s - t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hsI.1]
        _ ≤ |v s - u₀| * tmax + |u₀| * |s - t| := by gcongr
        _ = tmax * |v s - u₀| + |u₀| * |s - t| := by ring
    have hstep : (1 - tmax * (Real.pi / 50)) * |v s - u₀| ≤
        (Real.pi / 50) * |u₀| * |s - t| := by
      have hmul : (Real.pi / 50) * |z s - z₀| ≤
          (Real.pi / 50) * (tmax * |v s - u₀| + |u₀| * |s - t|) :=
        mul_le_mul_of_nonneg_left hz_le (by positivity)
      linarith
    have hdiv := (le_div_iff₀' h1m_pos).mpr hstep
    calc |v s - u₀| ≤ (Real.pi / 50) * |u₀| * |s - t| / (1 - tmax * (Real.pi / 50)) := hdiv
      _ = M * |s - t| := by dsimp [M]; ring
  let C : ℝ := tmax * M + |u₀|
  have hC_nonneg : 0 ≤ C := by positivity
  have hz_lip : ∀ s ∈ I, s < tmax → |z s - z₀| ≤ C * |s - t| := fun s hsI hs_lt ↦ by
    have hsub : z s - z₀ = -((v s - u₀) * s + u₀ * (s - t)) := by dsimp [z, z₀]; ring
    rw [hsub, abs_neg]
    calc |(v s - u₀) * s + u₀ * (s - t)|
        ≤ |(v s - u₀) * s| + |u₀ * (s - t)| := abs_add_le _ _
      _ = |v s - u₀| * s + |u₀| * |s - t| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hsI.1]
      _ ≤ (M * |s - t|) * tmax + |u₀| * |s - t| := by
          have h1 : |v s - u₀| * s ≤ (M * |s - t|) * tmax :=
            mul_le_mul (hv_lip s hsI hs_lt) hs_lt.le hsI.1 (mul_nonneg hM_nonneg (abs_nonneg _))
          linarith
      _ = C * |s - t| := by dsimp [C]; ring
  have h_io : ∀ᶠ s in nhdsWithin t I, s < tmax :=
    nhdsWithin_le_nhds (isOpen_Iio.eventually_mem ht_lt_max)
  have hz_tendsto : Filter.Tendsto z (nhdsWithin t I) (nhds z₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
    have hball : ∀ᶠ s in nhdsWithin t I, s ∈ Metric.ball t (ε / (C + 1)) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)
    filter_upwards [self_mem_nhdsWithin, h_io, hball] with s hsI hs_lt hs_ball
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    rw [Real.dist_eq]
    calc |z s - z₀| ≤ C * |s - t| := hz_lip s hsI hs_lt
      _ ≤ (C + 1) * |s - t| := by nlinarith [abs_nonneg (s - t)]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hs_ball (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hz_bigO : (fun s ↦ z s - z₀) =O[nhdsWithin t I] (fun s ↦ s - t) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin, h_io] with s hsI hs_lt
    simpa [Real.norm_eq_abs] using hz_lip s hsI hs_lt
  have hic_o := (hasDerivAt_iff_isLittleO.mp (burgersIC3_hasDerivAt z₀)).comp_tendsto hz_tendsto
  have hcomp_o :
      (fun s ↦ burgersIC3 (z s) - burgersIC3 z₀ - (z s - z₀) • k) =o[nhdsWithin t I]
        (fun s ↦ s - t) :=
    hic_o.trans_isBigO hz_bigO
  have hquad_o : (fun s ↦ k * ((v s - u₀) * (s - t))) =o[nhdsWithin t I] (fun s ↦ s - t) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hK_pos : 0 < |k| * M + 1 := by positivity
    have hδ : 0 < c / (|k| * M + 1) := div_pos hc hK_pos
    have hball : ∀ᶠ s in nhdsWithin t I, s ∈ Metric.ball t (c / (|k| * M + 1)) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)
    filter_upwards [self_mem_nhdsWithin, h_io, hball] with s hsI hs_lt hs_ball
    rw [Metric.mem_ball, Real.dist_eq] at hs_ball
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul k, abs_mul (v s - u₀)]
    have hstep1 : |k| * |v s - u₀| ≤ (|k| * M + 1) * |s - t| := by
      have h1 : |k| * |v s - u₀| ≤ |k| * (M * |s - t|) :=
        mul_le_mul_of_nonneg_left (hv_lip s hsI hs_lt) (abs_nonneg k)
      nlinarith [abs_nonneg (s - t)]
    have hstep2 : (|k| * M + 1) * |s - t| ≤ c := by
      have hlt : (|k| * M + 1) * |s - t| < (|k| * M + 1) * (c / (|k| * M + 1)) :=
        mul_lt_mul_of_pos_left hs_ball hK_pos
      rw [mul_div_cancel₀ c hK_pos.ne'] at hlt
      exact hlt.le
    calc |k| * (|v s - u₀| * |s - t|) = (|k| * |v s - u₀|) * |s - t| := by ring
      _ ≤ c * |s - t| := mul_le_mul_of_nonneg_right (hstep1.trans hstep2) (abs_nonneg _)
  have hdiff_o := hcomp_o.sub hquad_o
  have hscaled := hdiff_o.const_mul_left (1 + t * k)⁻¹
  refine hasDerivWithinAt_iff_isLittleO.mpr ?_
  refine hscaled.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hsI
  have hfix_s : burgersIC3 (z s) = v s := (burgersCharSol3_fixedPoint hsI.1 hsI.2).symm
  have hfix_t : burgersIC3 z₀ = u₀ := (burgersCharSol3_fixedPoint ht0 ht_lt).symm
  rw [hfix_s, hfix_t, smul_eq_mul, smul_eq_mul]
  change (1 + t * k)⁻¹ * (v s - u₀ - (z s - z₀) * k - k * ((v s - u₀) * (s - t))) =
    v s - u₀ - (s - t) * (-(k * u₀) / (1 + t * k))
  dsimp [z, z₀]
  field_simp [hdenom_ne]
  ring

/-- Unconditional $C^1$ Burgers' PDE verification for the implicit characteristic solution
`burgersCharSol3` on `0 ≤ t < 50 / π`: both partial derivatives exist with explicit formulas and
satisfy $\partial_t u + u\,\partial_x u = 0$ (`5_tests.tex` lines 20–23). -/
theorem burgersCharSol3_satisfies_pde {x t : ℝ} (ht0 : 0 ≤ t) (ht_lt : t < 50 / Real.pi) :
    let u := burgersCharSol3 x t
    let k := (Real.pi / 50) * Real.cos (Real.pi * (x - u * t))
    HasDerivWithinAt (fun s ↦ burgersCharSol3 x s)
      (-(k * u) / (1 + t * k)) (Set.Ico 0 (50 / Real.pi)) t ∧
      HasDerivAt (fun y ↦ burgersCharSol3 y t) (k / (1 + t * k)) x ∧
      -(k * u) / (1 + t * k) + u * (k / (1 + t * k)) = 0 := by
  have ht := burgersCharSol3_hasDerivWithinAt_t (x := x) ht0 ht_lt
  have hx := burgersCharSol3_hasDerivAt_x (x := x) ht0 ht_lt
  exact ⟨ht, hx,
    burgersCharSol3_hasDeriv_pde (u := Function.uncurry burgersCharSol3) ht0 ht_lt
      (fun p hp0 hp_lt ↦ burgersCharSol3_fixedPoint hp0 hp_lt) ht hx⟩

end TestIC3

/-! ### 4. Normalized Hann Window Mollifier (`5_tests.tex` lines 24–25) -/

section HannWindow

/-- Normalized Hann window discrete mollifier (`5_tests.tex` lines 24–25) on width `w = 11`
(`p = 5`, `l ∈ [-5, 5]`): $\sigma_l = \frac{1}{5} \sin^2\bigl(\frac{\pi (l + 5)}{10}\bigr)$. -/
noncomputable def hannWindow (l : ℤ) : ℝ :=
  if l ∈ Finset.Icc (-5 : ℤ) 5 then
    (Real.sin (Real.pi * ((l : ℝ) + 5) / 10)) ^ 2 / 5
  else 0

theorem hannWindow_nonneg (l : ℤ) : 0 ≤ hannWindow l := by
  dsimp [hannWindow]
  split_ifs <;> positivity

/-- Strict positivity of the normalized Hann window mollifier on all interior indices
`l ∈ [-4, 4]`. -/
theorem hannWindow_pos_interior : ∀ l ∈ Finset.Icc (-4 : ℤ) 4, 0 < hannWindow l := by
  intro l hl
  have hmem4 : -4 ≤ l ∧ l ≤ 4 := Finset.mem_Icc.mp hl
  have hmem5 : l ∈ Finset.Icc (-5 : ℤ) 5 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [hannWindow, hmem5, ↓reduceIte]
  have hl_lo : (1 : ℝ) ≤ (l : ℝ) + 5 := by
    have : (-4 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hmem4.1
    linarith
  have hl_hi : (l : ℝ) + 5 ≤ 9 := by
    have : (l : ℝ) ≤ (4 : ℝ) := by exact_mod_cast hmem4.2
    linarith
  have harg_pos : 0 < Real.pi * ((l : ℝ) + 5) / 10 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have harg_lt : Real.pi * ((l : ℝ) + 5) / 10 < Real.pi := by
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hsin : 0 < Real.sin (Real.pi * ((l : ℝ) + 5) / 10) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  positivity

theorem hannWindow_symm (l : ℤ) : hannWindow (-l) = hannWindow l := by
  dsimp [hannWindow]
  have hmem : (-l) ∈ Finset.Icc (-5 : ℤ) 5 ↔ l ∈ Finset.Icc (-5 : ℤ) 5 := by
    simp only [Finset.mem_Icc]
    omega
  rw [if_congr hmem rfl rfl]
  split_ifs with hl
  · have harg : Real.pi * ((-l : ℤ) + 5 : ℝ) / 10 =
        Real.pi - Real.pi * ((l : ℝ) + 5) / 10 := by
      push_cast
      ring
    rw [harg, Real.sin_pi_sub]
  · rfl

theorem hannWindow_zero : hannWindow 0 = 1 / 5 := by
  have hmem : (0 : ℤ) ∈ Finset.Icc (-5 : ℤ) 5 := by decide
  rw [show hannWindow 0 = (Real.sin (Real.pi * ((0 : ℤ) + 5 : ℝ) / 10)) ^ 2 / 5 by
    simp [hannWindow, hmem]]
  have harg : Real.pi * ((0 : ℤ) + 5 : ℝ) / 10 = Real.pi / 2 := by
    push_cast
    ring
  rw [harg, Real.sin_pi_div_two]
  norm_num

theorem hannWindow_inv_zero : (hannWindow 0)⁻¹ = 5 := by
  rw [hannWindow_zero]
  norm_num

theorem hannWindow_sum : ∑ l ∈ Finset.Icc (-5 : ℤ) 5, hannWindow l = 1 := by
  have hIcc : Finset.Icc (-5 : ℤ) 5 = {-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} := by decide
  rw [hIcc]
  have hval : ∀ l ∈ ({-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ),
      hannWindow l = (Real.sin (Real.pi * ((l : ℝ) + 5) / 10)) ^ 2 / 5 := fun l hl ↦ by
    have hm : l ∈ Finset.Icc (-5 : ℤ) 5 := by rw [hIcc]; exact hl
    simp [hannWindow, hm]
  rw [Finset.sum_congr rfl hval]
  have hsum_expand :
      ∑ l ∈ ({-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5} : Finset ℤ),
          Real.sin (Real.pi * ((l : ℝ) + 5) / 10) ^ 2 / 5 =
        Real.sin (Real.pi * ((-5 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((-4 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((-3 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((-2 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((-1 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((0 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((1 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((2 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((3 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        (Real.sin (Real.pi * ((4 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5 +
        Real.sin (Real.pi * ((5 : ℤ) + 5 : ℝ) / 10) ^ 2 / 5))))))))) := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
  rw [hsum_expand]
  have hneg5 : Real.sin (Real.pi * ((-5 : ℤ) + 5 : ℝ) / 10) = 0 := by
    rw [show ((-5 : ℤ) + 5 : ℝ) = 0 by norm_num, mul_zero, zero_div, Real.sin_zero]
  have hpos5 : Real.sin (Real.pi * ((5 : ℤ) + 5 : ℝ) / 10) = 0 := by
    rw [show Real.pi * ((5 : ℤ) + 5 : ℝ) / 10 = Real.pi by push_cast; ring, Real.sin_pi]
  have h0 : Real.sin (Real.pi * ((0 : ℤ) + 5 : ℝ) / 10) = 1 := by
    rw [show Real.pi * ((0 : ℤ) + 5 : ℝ) / 10 = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_two]
  have hpair1 :
      Real.sin (Real.pi * ((-4 : ℤ) + 5 : ℝ) / 10) ^ 2 +
        Real.sin (Real.pi * ((-1 : ℤ) + 5 : ℝ) / 10) ^ 2 = 1 := by
    have h1 : Real.pi * ((-1 : ℤ) + 5 : ℝ) / 10 =
        Real.pi / 2 - Real.pi * ((-4 : ℤ) + 5 : ℝ) / 10 := by push_cast; ring
    rw [h1, Real.sin_pi_div_two_sub]
    exact Real.sin_sq_add_cos_sq _
  have hpair2 :
      Real.sin (Real.pi * ((-3 : ℤ) + 5 : ℝ) / 10) ^ 2 +
        Real.sin (Real.pi * ((-2 : ℤ) + 5 : ℝ) / 10) ^ 2 = 1 := by
    have h1 : Real.pi * ((-2 : ℤ) + 5 : ℝ) / 10 =
        Real.pi / 2 - Real.pi * ((-3 : ℤ) + 5 : ℝ) / 10 := by push_cast; ring
    rw [h1, Real.sin_pi_div_two_sub]
    exact Real.sin_sq_add_cos_sq _
  have hpair3 :
      Real.sin (Real.pi * ((1 : ℤ) + 5 : ℝ) / 10) ^ 2 +
        Real.sin (Real.pi * ((4 : ℤ) + 5 : ℝ) / 10) ^ 2 = 1 := by
    have h1 : Real.pi * ((1 : ℤ) + 5 : ℝ) / 10 =
        Real.pi - Real.pi * ((-1 : ℤ) + 5 : ℝ) / 10 := by push_cast; ring
    have h2 : Real.pi * ((4 : ℤ) + 5 : ℝ) / 10 =
        Real.pi - Real.pi * ((-4 : ℤ) + 5 : ℝ) / 10 := by push_cast; ring
    rw [h1, h2, Real.sin_pi_sub, Real.sin_pi_sub, add_comm]
    exact hpair1
  have hpair4 :
      Real.sin (Real.pi * ((2 : ℤ) + 5 : ℝ) / 10) ^ 2 +
        Real.sin (Real.pi * ((3 : ℤ) + 5 : ℝ) / 10) ^ 2 = 1 := by
    have h1 : Real.pi * ((2 : ℤ) + 5 : ℝ) / 10 =
        Real.pi - Real.pi * ((-2 : ℤ) + 5 : ℝ) / 10 := by push_cast; ring
    have h2 : Real.pi * ((3 : ℤ) + 5 : ℝ) / 10 =
        Real.pi - Real.pi * ((-3 : ℤ) + 5 : ℝ) / 10 := by push_cast; ring
    rw [h1, h2, Real.sin_pi_sub, Real.sin_pi_sub, add_comm]
    exact hpair2
  rw [hneg5, hpos5, h0]
  linear_combination (hpair1 + hpair2 + hpair3 + hpair4) / 5

end HannWindow

end Papers.arxiv_2302_08971
