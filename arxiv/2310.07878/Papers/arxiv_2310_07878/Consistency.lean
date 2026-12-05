module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smita Sahu, "Coupled Scheme for Linear and
   Hamilton-Jacobi Equations: Theoretical and Numerical Aspects", arXiv:2310.07878 (v1),
   https://arxiv.org/abs/2310.07878. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07878.Defs
public import PaperLib.NumericalAnalysis.SemiLagrangian.Characteristic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled SL+UB Scheme: Consistency Analysis (Proposition 3)

Formalizes the consistency definitions and all four switching/non-switching cases of Proposition 3
(lines 777–817) together with the Ultra-Bee flux-consistency erratum (Definition 10, lines
531–537) from Smita Sahu, *"Coupled Scheme for Linear and Hamilton-Jacobi Equations: Theoretical and
Numerical Aspects"* (`arXiv:2310.07878v1`):

1. **Case 1 ($\sigma^n_j = \sigma^{n-1}_j = 1$)**: establishes $O(\Delta x^2)$ one-step
   consistency of `slAdvectStep` via `NumericalAnalysis.abs_sub_linearGridInterp_le`, bridges
   to `NumericalAnalysis.IsLinearTransportOn` and
   `NumericalAnalysis.advectiveSLConsistencyError_le_of_orderR`, and shows `coupledWNext`
   coincides with `slAdvectStep` under $|\nu| \le 1$ when neighboring previous indicators are
   nonzero.
2. **Case 2 ($\sigma^n_j = \sigma^{n-1}_j = 0$)**: proves `isUBFluxConsistent_of_cfl` for any
   grid sequence under $|\nu| \le 1$, shows `coupledWBarNext` coincides with `ubAdvectStep` on a
   singular stencil and preserves `IsUBFluxConsistent`, and provides the explicit compactly
   supported counterexample `erratum_def_cons_eq37_counterexample` to the off-by-one
   $\overline{u}_{j-1}$ typo in `main_v3.tex:534`.
3. **Case 3 ($\sigma^n_j = 1, \sigma^{n-1}_j = 0$)**: proves the exact double-cell average
   identity `prop3_case3_projSL_double_avg_eq` for $P^{SL}$, the $O(\Delta x^2)$ midpoint-rule
   estimate `prop3_case3_midpoint_error_le` with constant $1/6$, and the coupled SL+UB consistency
   bound `prop3_case3_coupled_consistency` with constant $1/8 + 1/6 = 7/24$ across arbitrary
   neighbor indicators `σPrev (j ± 1)` (plus an $\varepsilon$-perturbed cell-average variant).
4. **Case 4 ($\sigma^n_j = 0, \sigma^{n-1}_j = 1$)**: proves the interval bound
   `prop3_case4_projUB_mem_Icc`, the sharp $O(\Delta x^2)$ trapezoidal cell-average consistency
   bound `prop3_case4_trapezoidal_error_le` with constant $1/12$, and Ultra-Bee flux consistency
   `prop3_case4_ub_flux_consistency` for `coupledUBInput` under $|\nu| \le 1$.

## Main declarations

- `Papers.arxiv_2310_07878.prop3_case1_sl_consistency`
- `Papers.arxiv_2310_07878.prop3_case1_sl_characteristic_consistency`
- `Papers.arxiv_2310_07878.prop3_case1_sl_consistency_of_orderR`
- `Papers.arxiv_2310_07878.prop3_case1_coupledWNext_eq_slAdvectStep`
- `Papers.arxiv_2310_07878.prop3_case1_coupled_consistency`
- `Papers.arxiv_2310_07878.isUBFluxConsistent_of_cfl`
- `Papers.arxiv_2310_07878.prop3_case2_coupledWBarNext_eq_ubAdvectStep`
- `Papers.arxiv_2310_07878.prop3_case2_ub_flux_consistency`
- `Papers.arxiv_2310_07878.erratum_def_cons_eq37_counterexample`
- `Papers.arxiv_2310_07878.prop3_case3_projSL_double_avg_eq`
- `Papers.arxiv_2310_07878.prop3_case3_midpoint_error_le`
- `Papers.arxiv_2310_07878.prop3_case3_coupled_consistency`
- `Papers.arxiv_2310_07878.prop3_case3_coupled_consistency_eps`
- `Papers.arxiv_2310_07878.prop3_case4_projUB_mem_Icc`
- `Papers.arxiv_2310_07878.prop3_case4_trapezoidal_error_le`
- `Papers.arxiv_2310_07878.prop3_case4_ub_flux_consistency`
- `Papers.arxiv_2310_07878.prop3_consistency`

## Source correspondence

Anchored to `main_v3.tex` (`arXiv:2310.07878v1`):
- Section 3, Definition 10 (eq. (37), lines 531–537): `isUBFluxConsistent_of_cfl`,
  `erratum_def_cons_eq37_counterexample`.
- Section 3, Proposition 3 (lines 777–817): `prop3_case1_*`, `prop3_case2_*`, `prop3_case3_*`,
  `prop3_case4_*`, `prop3_consistency`.
-/

public section

namespace Papers.arxiv_2310_07878

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### 1. Pure Semi-Lagrangian Consistency -/

section Case1SemiLagrangian

private lemma iteratedDeriv_comp_sub_const_two {u0 : ℝ → ℝ} (s y : ℝ) :
    iteratedDeriv 2 (fun x ↦ u0 (x - s)) y = iteratedDeriv 2 u0 (y - s) := by
  have hfn : (fun x ↦ u0 (x - s)) = fun x ↦ u0 ((-s) + x) := by
    ext x; ring_nf
  rw [hfn, iteratedDeriv_comp_const_add]
  dsimp only
  rw [add_comm (-s) y, ← sub_eq_add_neg]

private lemma linearTransport_eq_travellingWave {c : ℝ} {u : ℝ → ℝ → ℝ} {u0 : ℝ → ℝ}
    (hu : IsLinearTransportOn (fun _ : ℝ × ℝ ↦ c) Set.univ u u0)
    (hdiff : Differentiable ℝ (Function.uncurry u)) (x t : ℝ) :
    u x t = u0 (x - c * t) := by
  have hX : IsCharacteristicCurveOn (fun _ : ℝ × ℝ ↦ c) Set.univ
      (fun z τ s ↦ z + c * (s - τ)) :=
    (isCharacteristicCurve_const c).isCharacteristicCurveOn Set.univ
  have htr := transport_eq_init_along_characteristic convex_univ hu hX (Set.mem_univ 0)
    (Set.mem_univ t) (x := x) (fun τ _ ↦ hdiff _)
  simpa only [zero_sub, mul_neg, ← sub_eq_add_neg] using htr

/-- **Pure SL step consistency**: for `0 < dx` and `u0 ∈ C^2(ℝ)` with uniform second derivative
bound `|u0''| ≤ M₂`, the $P_1$-SL advection step applied to exact nodal samples at time `t`
approximates `u0 (x_j - c * (t + dt))` within `(1 / 8) * M₂ * dx ^ 2`. -/
theorem prop3_case1_sl_consistency {dx dt c M₂ : ℝ} (hdx : 0 < dx)
    {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 2 u0) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u0 y| ≤ M₂)
    (t : ℝ) (j : ℤ) :
    |slAdvectStep dx dt c (sampleUniformGrid dx (fun x ↦ u0 (x - c * t))) j -
        u0 (uniformGridNode dx j - c * (t + dt))| ≤
      (1 / 8 : ℝ) * M₂ * dx ^ 2 := by
  let w : ℝ → ℝ := fun x ↦ u0 (x - c * t)
  have hw : ContDiff ℝ 2 w := hu0.comp (contDiff_id.sub contDiff_const)
  have hwM2 : ∀ y : ℝ, |iteratedDeriv 2 w y| ≤ M₂ := fun y ↦ by
    rw [iteratedDeriv_comp_sub_const_two]; exact hM2 (y - c * t)
  have herr := abs_sub_linearGridInterp_le hdx hw hwM2 (uniformGridNode dx j - c * dt)
  rw [abs_sub_comm] at herr
  have hpt : w (uniformGridNode dx j - c * dt) = u0 (uniformGridNode dx j - c * (t + dt)) := by
    dsimp [w]; ring_nf
  rw [slAdvectStep_apply, ← hpt]
  exact herr

/-- **Characteristic PDE consistency bridge**: for any jointly differentiable linear transport
solution `u` of `u_t + c u_x = 0` with `u(·, 0) = u0 ∈ C^2(ℝ)` and `|u0''| ≤ M₂`, the
exact-characteristic `advectiveSLConsistencyError` agrees with the divided truncation error of
`slAdvectStep` and is bounded by `(1 / 8) * M₂ * dx ^ 2 / dt`. -/
theorem prop3_case1_sl_characteristic_consistency {dx dt c M₂ : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    {u : ℝ → ℝ → ℝ} {u0 : ℝ → ℝ}
    (hu : IsLinearTransportOn (fun _ : ℝ × ℝ ↦ c) Set.univ u u0)
    (hdiff : Differentiable ℝ (Function.uncurry u))
    (hu0 : ContDiff ℝ 2 u0) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u0 y| ≤ M₂)
    (n : ℕ) (j : ℤ) :
    let X : ℝ → ℝ → ℝ → ℝ := fun x t s ↦ x + c * (s - t)
    advectiveSLConsistencyError u (linearGridInterp dx) X dx dt n j =
      (u (uniformGridNode dx j) (uniformTimeNode dt (n + 1)) -
        slAdvectStep dx dt c
          (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n))) j) / dt ∧
      |advectiveSLConsistencyError u (linearGridInterp dx) X dx dt n j| ≤
        (1 / 8 : ℝ) * M₂ * dx ^ 2 / dt := by
  intro X
  have heq : advectiveSLConsistencyError u (linearGridInterp dx) X dx dt n j =
      (u (uniformGridNode dx j) (uniformTimeNode dt (n + 1)) -
        slAdvectStep dx dt c
          (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n))) j) / dt := by
    rw [advectiveSLConsistencyError_apply, advectiveSLUpdate_apply,
      approxCharacteristicFoot_apply, slAdvectStep_apply]
    have hfoot : X (uniformGridNode dx j) (uniformTimeNode dt (n + 1)) (uniformTimeNode dt n) =
        uniformGridNode dx j - c * dt := by
      simp only [X, uniformTimeNode_apply, Nat.cast_add, Nat.cast_one]; ring
    rw [hfoot]
  refine ⟨heq, ?_⟩
  rw [heq, abs_div, abs_of_pos hdt]
  refine div_le_div_of_nonneg_right ?_ hdt.le
  have hsol : (fun x ↦ u x (uniformTimeNode dt n)) =
      fun x ↦ u0 (x - c * uniformTimeNode dt n) := by
    ext x; exact linearTransport_eq_travellingWave hu hdiff x (uniformTimeNode dt n)
  have hnext : u (uniformGridNode dx j) (uniformTimeNode dt (n + 1)) =
      u0 (uniformGridNode dx j - c * (uniformTimeNode dt n + dt)) := by
    rw [linearTransport_eq_travellingWave hu hdiff, uniformTimeNode_succ]
  rw [hsol, hnext, abs_sub_comm]
  exact prop3_case1_sl_consistency hdx hu0 hM2 (uniformTimeNode dt n) j

/-- **General characteristic-foot bridge via `advectiveSLConsistencyError_le_of_orderR`**: for an
order-`r` characteristic foot approximation `XDelta` and `Lu`-Lipschitz initial datum
`u0 ∈ C^2(ℝ)` with `|u0''| ≤ M₂`, the advective SL consistency error satisfies
`|τ_j^n| ≤ Lu * Ct * dt^r + ((1 / 8) * M₂) * dx^2 / dt`. -/
theorem prop3_case1_sl_consistency_of_orderR {dx dt c Ct dtMax Lu M₂ : ℝ} {r : ℕ}
    (hdx : 0 < dx) (hdt : dt ∈ Set.Ioc 0 dtMax)
    {u : ℝ → ℝ → ℝ} {u0 : ℝ → ℝ} {XDelta : ℝ → ℝ → ℝ → ℝ}
    (hu : IsLinearTransportOn (fun _ : ℝ × ℝ ↦ c) Set.univ u u0)
    (hdiff : Differentiable ℝ (Function.uncurry u))
    (hu0 : ContDiff ℝ 2 u0) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u0 y| ≤ M₂)
    (hLip : ∀ y₁ y₂ : ℝ, |u0 y₁ - u0 y₂| ≤ Lu * |y₁ - y₂|)
    (hfoot : IsOrderRCharacteristicFoot (fun x t s ↦ x + c * (s - t)) XDelta r Ct dtMax)
    (n : ℕ) (j : ℤ) :
    |advectiveSLConsistencyError u (linearGridInterp dx) XDelta dx dt n j| ≤
      Lu * Ct * dt ^ r + ((1 / 8 : ℝ) * M₂) * dx ^ 2 / dt := by
  let X : ℝ → ℝ → ℝ → ℝ := fun x t s ↦ x + c * (s - t)
  have hX : IsCharacteristicCurveOn (fun _ : ℝ × ℝ ↦ c) Set.univ X :=
    (isCharacteristicCurve_const c).isCharacteristicCurveOn Set.univ
  have hu_lip : ∀ y₁ y₂ : ℝ,
      |u y₁ (uniformTimeNode dt n) - u y₂ (uniformTimeNode dt n)| ≤ Lu * |y₁ - y₂| := by
    intro y₁ y₂
    rw [linearTransport_eq_travellingWave hu hdiff y₁,
      linearTransport_eq_travellingWave hu hdiff y₂]
    have hsub := hLip (y₁ - c * uniformTimeNode dt n) (y₂ - c * uniformTimeNode dt n)
    simpa only [show (y₁ - c * uniformTimeNode dt n) - (y₂ - c * uniformTimeNode dt n) =
      y₁ - y₂ by ring] using hsub
  have hInterp : |u (approxCharacteristicFoot XDelta dx dt n j) (uniformTimeNode dt n) -
      linearGridInterp dx (sampleUniformGrid dx (fun x ↦ u x (uniformTimeNode dt n)))
        (approxCharacteristicFoot XDelta dx dt n j)| ≤ ((1 / 8 : ℝ) * M₂) * dx ^ (1 + 1) := by
    have hsol : (fun x ↦ u x (uniformTimeNode dt n)) =
        fun x ↦ u0 (x - c * uniformTimeNode dt n) := by
      ext x; exact linearTransport_eq_travellingWave hu hdiff x (uniformTimeNode dt n)
    have hpt := linearTransport_eq_travellingWave hu hdiff
      (approxCharacteristicFoot XDelta dx dt n j) (uniformTimeNode dt n)
    have hw : ContDiff ℝ 2 (fun x ↦ u0 (x - c * uniformTimeNode dt n)) :=
      hu0.comp (contDiff_id.sub contDiff_const)
    have hwM2 : ∀ y : ℝ, |iteratedDeriv 2 (fun x ↦ u0 (x - c * uniformTimeNode dt n)) y| ≤ M₂ :=
      fun y ↦ by rw [iteratedDeriv_comp_sub_const_two]; exact hM2 _
    rw [hpt, hsol, show (1 + 1 : ℕ) = 2 from rfl]
    exact abs_sub_linearGridInterp_le hdx hw hwM2 (approxCharacteristicFoot XDelta dx dt n j)
  exact advectiveSLConsistencyError_le_of_orderR convex_univ hu hX
    (Set.mem_univ (uniformTimeNode dt n)) (Set.mem_univ (uniformTimeNode dt (n + 1)))
    (fun τ _ ↦ hdiff _) hfoot hdt hu_lip hInterp

/-- **Coupled step coincides with `slAdvectStep` in the regular SL regime**: under `0 < dx` and
`|ν| ≤ 1`, when `σ^n_j = 1` and `σ^{n-1}` is nonzero on `{j - 1, j, j + 1}`, `coupledWNext`
equals `slAdvectStep dx dt c w j`. -/
theorem prop3_case1_coupledWNext_eq_slAdvectStep {δ dx dt c : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ} {j : ℤ}
    (hreg : regularityIndicator δ dx w j = 1)
    (hm1 : σPrev (j - 1) ≠ 0) (h0 : σPrev j ≠ 0) (hp1 : σPrev (j + 1) ≠ 0) :
    coupledWNext δ dx dt c w wBar σPrev j = slAdvectStep dx dt c w j := by
  rw [coupledWNext_apply, hreg]
  simp only [↓reduceIte]
  rw [slAdvectStep_eq_slCFLStep hdx hcfl, slAdvectStep_eq_slCFLStep hdx hcfl,
    slCFLStep_apply, slCFLStep_apply]
  split_ifs
  · rw [coupledSLInput_eq_self hm1, coupledSLInput_eq_self h0]
  · rw [coupledSLInput_eq_self hp1, coupledSLInput_eq_self h0]

/-- **Coupled SL+UB consistency in the non-switching regular regime**: under `0 < dx` and
`|ν| ≤ 1`, when `σ^n_j = 1` and `σ^{n-1} ≠ 0` on `{j - 1, j, j + 1}`, `coupledWNext` satisfies
the $O(\Delta x^2)$ one-step consistency bound with constant `1 / 8`. -/
theorem prop3_case1_coupled_consistency {δ dx dt c M₂ : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 2 u0)
    (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u0 y| ≤ M₂) (t : ℝ) {wBar σPrev : ℤ → ℝ} {j : ℤ}
    (hreg : regularityIndicator δ dx (sampleUniformGrid dx (fun x ↦ u0 (x - c * t))) j = 1)
    (hm1 : σPrev (j - 1) ≠ 0) (h0 : σPrev j ≠ 0) (hp1 : σPrev (j + 1) ≠ 0) :
    let w := sampleUniformGrid dx (fun x ↦ u0 (x - c * t))
    |coupledWNext δ dx dt c w wBar σPrev j - u0 (uniformGridNode dx j - c * (t + dt))| ≤
      (1 / 8 : ℝ) * M₂ * dx ^ 2 := by
  intro w
  rw [prop3_case1_coupledWNext_eq_slAdvectStep hdx hcfl hreg hm1 h0 hp1]
  exact prop3_case1_sl_consistency hdx hu0 hM2 t j

end Case1SemiLagrangian

/-! ### 2. Ultra-Bee Flux Consistency and Erratum Witness -/

section Case2UltraBee

/-- **Repaired Ultra-Bee flux consistency under CFL**: for any `|ν| ≤ 1` and any cell-average
sequence `uBar : ℤ → ℝ`, `IsUBFluxConsistent ν uBar` holds. -/
theorem isUBFluxConsistent_of_cfl {ν : ℝ} (hν : |ν| ≤ 1) (uBar : ℤ → ℝ) :
    IsUBFluxConsistent ν uBar := by
  have hν_abs := abs_le.mp hν
  rw [isUBFluxConsistent_iff]
  split_ifs with h0
  · intro j; exact ubFluxPos_mem_Icc_adj h0 hν_abs.2 uBar j
  · intro j; exact ubFluxNeg_mem_Icc_adj hν_abs.1 (lt_of_not_ge h0).le uBar j

/-- **Coupled cell-average update coincides with `ubAdvectStep` on a singular 5-cell stencil**:
when `σ^n_j = 0` and `σ^{n-1} = 0` on `Set.Icc (j - 2) (j + 2)`, `coupledWBarNext` reduces at `j`
to `ubAdvectStep (courantNumber c dt dx) wBar j`. -/
theorem prop3_case2_coupledWBarNext_eq_ubAdvectStep {δ dx dt c : ℝ}
    {w wBar σPrev : ℤ → ℝ} {j : ℤ}
    (hreg : regularityIndicator δ dx w j = 0)
    (hprev : ∀ k ∈ Set.Icc (j - 2) (j + 2), σPrev k = 0) :
    coupledWBarNext δ dx dt c w wBar σPrev j =
      ubAdvectStep (courantNumber c dt dx) wBar j := by
  rw [coupledWBarNext_apply, hreg]
  simp only [zero_ne_one, false_and, ↓reduceIte]
  exact ubAdvectStep_congr_Icc _ fun k hk ↦
    coupledUBInput_eq_self (by rw [hprev k hk]; norm_num)

/-- **Ultra-Bee flux consistency in the non-switching singular regime**: under
`|courantNumber c dt dx| ≤ 1`, when `σ^n_j = 0` and `σ^{n-1}_j = 0`, `coupledUBInput` keeps
`wBar j` at cell `j`, `coupledWBarNext` equals `ubAdvectStep` on `coupledUBInput`, and both
`coupledUBInput w wBar σPrev` and `coupledWBarNext δ dx dt c w wBar σPrev` satisfy
`IsUBFluxConsistent`. -/
theorem prop3_case2_ub_flux_consistency {δ dx dt c : ℝ}
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ} {j : ℤ}
    (hreg : regularityIndicator δ dx w j = 0) (hprev : σPrev j = 0) :
    coupledUBInput w wBar σPrev j = wBar j ∧
      coupledWBarNext δ dx dt c w wBar σPrev j =
        ubAdvectStep (courantNumber c dt dx) (coupledUBInput w wBar σPrev) j ∧
      IsUBFluxConsistent (courantNumber c dt dx) (coupledUBInput w wBar σPrev) ∧
      IsUBFluxConsistent (courantNumber c dt dx) (coupledWBarNext δ dx dt c w wBar σPrev) :=
  ⟨coupledUBInput_eq_self (by rw [hprev]; norm_num),
    by rw [coupledWBarNext_apply, hreg]; simp,
    isUBFluxConsistent_of_cfl hcfl _,
    isUBFluxConsistent_of_cfl hcfl _⟩

/-- Compactly supported counterexample to the left-neighbor flux interval: on
`uBar k = if k = 1 then 1 else if k = 2 then 2 else 0` (`0, 1, 2` at `k = 0, 1, 2`) and Courant
number `ν = 1 / 2`, `HasBoundedDiscreteTV uBar` holds and the positive-CFL interface flux at
$x_{3/2}$ evaluates to `ubFluxPos (1 / 2) uBar 1 = 2`, strictly outside
`[min (uBar 1) (uBar 0), max (uBar 1) (uBar 0)] = [0, 1]`. -/
theorem erratum_def_cons_eq37_counterexample :
    let uBar : ℤ → ℝ := fun k ↦ if k = 1 then 1 else if k = 2 then 2 else 0
    HasBoundedDiscreteTV uBar ∧
      ubFluxPos (1 / 2) uBar 1 = 2 ∧
      ubFluxPos (1 / 2) uBar 1 ∉
        Set.Icc (min (uBar 1) (uBar 0)) (max (uBar 1) (uBar 0)) := by
  intro uBar
  have htv : HasBoundedDiscreteTV uBar := by
    rw [hasBoundedDiscreteTV_iff]
    refine summable_of_ne_finset_zero (s := Finset.Icc 0 2) fun k hk ↦ ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk
    have hu0 : ∀ m : ℤ, (m < 1 ∨ 2 < m) → uBar m = 0 := fun m hm ↦ by
      dsimp [uBar]; rcases hm with h | h <;> simp [show m ≠ 1 by omega, show m ≠ 2 by omega]
    rw [hu0 (k + 1) (by omega), hu0 k (by omega), sub_self, abs_zero]
  have hval : ubFluxPos (1 / 2) uBar 1 = 2 := by
    simp only [ubFluxPos_apply, show (0 : ℝ) < 1 / 2 by norm_num, ↓reduceIte,
      ubLowerPos_apply, ubUpperPos_apply, uBar]
    norm_num
  refine ⟨htv, hval, ?_⟩
  rw [hval]
  simp [uBar]

end Case2UltraBee

/-! ### 3. $P^{SL}$ Double-Cell Average and Midpoint Consistency -/

section Case3ProjSLMidpoint

/-- **Exact double-cell average identity for `projSL`**: for `0 < dx` and `u`
interval-integrable on `[x_{j-1}, x_{j+1}]`,
`projSL (ubCellAverage dx u (j - 1)) (ubCellAverage dx u j) =
  (2 * dx)⁻¹ * ∫ x in x_{j-1}..x_{j+1}, u x`. -/
theorem prop3_case3_projSL_double_avg_eq {dx : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ} {j : ℤ}
    (hu : IntervalIntegrable u MeasureTheory.volume
      (uniformGridNode dx (j - 1)) (uniformGridNode dx (j + 1))) :
    projSL (ubCellAverage dx u (j - 1)) (ubCellAverage dx u j) =
      (2 * dx)⁻¹ * ∫ x in uniformGridNode dx (j - 1)..uniformGridNode dx (j + 1), u x := by
  have ham : uniformGridNode dx (j - 1) ≤ uniformGridNode dx j := by
    simp only [uniformGridNode_apply, Int.cast_sub, Int.cast_one]; linarith
  have hmb : uniformGridNode dx j ≤ uniformGridNode dx (j + 1) := by
    simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; linarith
  have hu1 : IntervalIntegrable u MeasureTheory.volume
      (uniformGridNode dx (j - 1)) (uniformGridNode dx j) :=
    hu.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ham hmb))
  have hu2 : IntervalIntegrable u MeasureTheory.volume
      (uniformGridNode dx j) (uniformGridNode dx (j + 1)) :=
    hu.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ham hmb))
  rw [projSL_apply, ubCellAverage_apply, ubCellAverage_apply, show j - 1 + 1 = j by omega,
    ← mul_add, intervalIntegral.integral_add_adjacent_intervals hu1 hu2]
  have hdx_ne : dx ≠ 0 := hdx.ne'
  field_simp

/-- Grid-level version of `prop3_case3_projSL_double_avg_eq` for `projSLGrid`. -/
theorem prop3_case3_projSLGrid_double_avg_eq {dx : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ} {j : ℤ}
    (hu : IntervalIntegrable u MeasureTheory.volume
      (uniformGridNode dx (j - 1)) (uniformGridNode dx (j + 1))) :
    projSLGrid (ubCellAverage dx u) j =
      (2 * dx)⁻¹ * ∫ x in uniformGridNode dx (j - 1)..uniformGridNode dx (j + 1), u x := by
  rw [projSLGrid_apply]
  exact prop3_case3_projSL_double_avg_eq hdx hu

/-- **$C^2$ midpoint-rule error bound on `[x_{j-1}, x_{j+1}]`**: for `0 < dx` and `u ∈ C^2(ℝ)`
with `|u''| ≤ M₂`, the midpoint value `u(x_j)` differs from the double-cell average
`(2 * dx)⁻¹ * ∫_{x_{j-1}}^{x_{j+1}} u(x) dx` by at most `(1 / 6) * M₂ * dx ^ 2`. -/
theorem prop3_case3_midpoint_error_le {dx M₂ : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u y| ≤ M₂) (j : ℤ) :
    |u (uniformGridNode dx j) -
        (2 * dx)⁻¹ * ∫ x in uniformGridNode dx (j - 1)..uniformGridNode dx (j + 1), u x| ≤
      (1 / 6 : ℝ) * M₂ * dx ^ 2 := by
  set xj : ℝ := uniformGridNode dx j
  have hxL : uniformGridNode dx (j - 1) = xj - dx := by
    simp only [xj, uniformGridNode_apply, Int.cast_sub, Int.cast_one]; ring
  have hxR : uniformGridNode dx (j + 1) = xj + dx := by
    simp only [xj, uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hle : xj - dx ≤ xj + dx := by linarith
  let T : ℝ → ℝ := fun x ↦ u xj + deriv u xj * (x - xj)
  let F : ℝ → ℝ := fun x ↦ u xj * x + deriv u xj * ((x - xj) ^ 2 / 2)
  have hFT : ∀ x : ℝ, HasDerivAt F (T x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ u xj * t) (u xj) x :=
      ((hasDerivAt_id x).const_mul (u xj)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t : ℝ ↦ deriv u xj * ((t - xj) ^ 2 / 2))
        (deriv u xj * (x - xj)) x := by
      have hp : HasDerivAt (fun t : ℝ ↦ ((t - xj) ^ 2 / 2))
          (((2 : ℕ) : ℝ) * (x - xj) ^ (2 - 1) * 1 / 2) x :=
        (((hasDerivAt_id x).sub_const xj).pow 2).div_const 2
      have hp' : HasDerivAt (fun t : ℝ ↦ ((t - xj) ^ 2 / 2)) (x - xj) x :=
        hp.congr_deriv (by norm_num)
      exact hp'.const_mul (deriv u xj)
    exact h1.add h2
  have hT_int : IntervalIntegrable T MeasureTheory.volume (xj - dx) (xj + dx) :=
    (by fun_prop : Continuous T).intervalIntegrable _ _
  have hu_int : IntervalIntegrable u MeasureTheory.volume (xj - dx) (xj + dx) :=
    hu.continuous.intervalIntegrable _ _
  have hT_eval : ∫ x in (xj - dx)..(xj + dx), T x = 2 * dx * u xj := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hFT x) hT_int]
    dsimp [F]; ring
  let B : ℝ → ℝ := fun x ↦ (M₂ / 2) * (x - xj) ^ 2
  let G : ℝ → ℝ := fun x ↦ (M₂ / 6) * (x - xj) ^ 3
  have hGB : ∀ x : ℝ, HasDerivAt G (B x) x := fun x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ (t - xj) ^ 3)
        (((3 : ℕ) : ℝ) * (x - xj) ^ (3 - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const xj).pow 3
    have hmul := hp.const_mul (M₂ / 6)
    exact hmul.congr_deriv (by dsimp [B]; norm_num; ring)
  have hB_int : IntervalIntegrable B MeasureTheory.volume (xj - dx) (xj + dx) :=
    (by fun_prop : Continuous B).intervalIntegrable _ _
  have hB_eval : ∫ x in (xj - dx)..(xj + dx), B x = (1 / 3 : ℝ) * M₂ * dx ^ 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hGB x) hB_int]
    dsimp [G]; ring
  have hpt : ∀ x : ℝ, |T x - u x| ≤ B x := fun x ↦ by
    have htay := TauCeti.abs_sub_taylorWithinEval_le (f := u) (n := 1) (x₀ := xj) (x := x)
      (fun _ _ ↦ hu.contDiffAt) (fun y _ ↦ hM2 y)
    have htay_eq : taylorWithinEval u 1 Set.univ xj x = T x := by
      simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
        Nat.factorial_zero, Nat.cast_one, smul_eq_mul]
      rw [show (0 + 1 : ℕ) = 1 from rfl, iteratedDeriv_one]
      dsimp [T]; ring
    rw [htay_eq, abs_sub_comm] at htay
    refine htay.trans_eq ?_
    rw [show (1 + 1 : ℕ) = 2 from rfl, Nat.factorial_two, Nat.cast_ofNat, sq_abs]
    dsimp [B]; ring
  have hdiff_eq : u xj - (2 * dx)⁻¹ * ∫ x in (xj - dx)..(xj + dx), u x =
      (2 * dx)⁻¹ * ∫ x in (xj - dx)..(xj + dx), (T x - u x) := by
    have hdx_ne : dx ≠ 0 := hdx.ne'
    rw [intervalIntegral.integral_sub hT_int hu_int, hT_eval]
    field_simp
  have h_abs_int : IntervalIntegrable (fun x ↦ |T x - u x|) MeasureTheory.volume
      (xj - dx) (xj + dx) :=
    ((by fun_prop : Continuous T).sub hu.continuous).abs.intervalIntegrable _ _
  have hle_int : ∫ x in (xj - dx)..(xj + dx), |T x - u x| ≤
      ∫ x in (xj - dx)..(xj + dx), B x :=
    intervalIntegral.integral_mono hle h_abs_int hB_int fun x ↦ hpt x
  have hnorm_int : |∫ x in (xj - dx)..(xj + dx), (T x - u x)| ≤
      ∫ x in (xj - dx)..(xj + dx), |T x - u x| := by
    have hn := intervalIntegral.norm_integral_le_integral_norm
      (f := fun x ↦ T x - u x) (μ := MeasureTheory.volume) hle
    simpa only [Real.norm_eq_abs] using hn
  rw [hxL, hxR, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr (by linarith : 0 < 2 * dx))]
  calc
    (2 * dx)⁻¹ * |∫ x in (xj - dx)..(xj + dx), (T x - u x)|
        ≤ (2 * dx)⁻¹ * ∫ x in (xj - dx)..(xj + dx), |T x - u x| :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_pos.mpr (by linarith : 0 < 2 * dx)).le
    _ ≤ (2 * dx)⁻¹ * ∫ x in (xj - dx)..(xj + dx), B x :=
          mul_le_mul_of_nonneg_left hle_int (inv_pos.mpr (by linarith : 0 < 2 * dx)).le
    _ = (2 * dx)⁻¹ * ((1 / 3 : ℝ) * M₂ * dx ^ 3) := by rw [hB_eval]
    _ = (1 / 6 : ℝ) * M₂ * dx ^ 2 := by
        have hdx_ne : dx ≠ 0 := hdx.ne'
        field_simp; ring

/-- **Nodal $P^{SL}$ reconstruction error bound**: for `0 < dx` and `u ∈ C^2(ℝ)` with
`|u''| ≤ M₂`, `|projSL (ubCellAverage dx u (j - 1)) (ubCellAverage dx u j) - u x_j| ≤
(1 / 6) * M₂ * dx ^ 2`. -/
theorem prop3_case3_projSL_error_le {dx M₂ : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u y| ≤ M₂) (j : ℤ) :
    |projSL (ubCellAverage dx u (j - 1)) (ubCellAverage dx u j) - u (uniformGridNode dx j)| ≤
      (1 / 6 : ℝ) * M₂ * dx ^ 2 := by
  rw [prop3_case3_projSL_double_avg_eq hdx (hu.continuous.intervalIntegrable _ _), abs_sub_comm]
  exact prop3_case3_midpoint_error_le hdx hu hM2 j

/-- Local stencil $\ell^\infty$-nonexpansivity of `slAdvectStep` under
`|courantNumber c dt dx| ≤ 1`: bounds `|slAdvectStep dx dt c u j - slAdvectStep dx dt c v j|`
solely from `|u k - v k| ≤ E` on `k ∈ {j - 1, j, j + 1}`. -/
theorem slAdvectStep_sub_le_of_stencil {dx dt c E : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u v : ℤ → ℝ} {j : ℤ}
    (hm1 : |u (j - 1) - v (j - 1)| ≤ E) (h0 : |u j - v j| ≤ E)
    (hp1 : |u (j + 1) - v (j + 1)| ≤ E) :
    |slAdvectStep dx dt c u j - slAdvectStep dx dt c v j| ≤ E := by
  rw [slAdvectStep_eq_slCFLStep hdx hcfl, slAdvectStep_eq_slCFLStep hdx hcfl,
    slCFLStep_apply, slCFLStep_apply]
  have hν_abs := abs_le.mp hcfl
  set ν := courantNumber c dt dx
  split_ifs with hsign
  · have hdiff : ν * u (j - 1) + (1 - ν) * u j - (ν * v (j - 1) + (1 - ν) * v j) =
        ν * (u (j - 1) - v (j - 1)) + (1 - ν) * (u j - v j) := by ring
    rw [hdiff]
    have ht1 : |ν * (u (j - 1) - v (j - 1))| = ν * |u (j - 1) - v (j - 1)| := by
      rw [abs_mul, abs_of_nonneg hsign]
    have ht2 : |(1 - ν) * (u j - v j)| = (1 - ν) * |u j - v j| := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hν_abs.2)]
    calc
      |ν * (u (j - 1) - v (j - 1)) + (1 - ν) * (u j - v j)|
          ≤ |ν * (u (j - 1) - v (j - 1))| + |(1 - ν) * (u j - v j)| := abs_add_le _ _
      _ = ν * |u (j - 1) - v (j - 1)| + (1 - ν) * |u j - v j| := by rw [ht1, ht2]
      _ ≤ ν * E + (1 - ν) * E :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 hsign)
            (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hν_abs.2))
      _ = E := by ring
  · have hneg : ν < 0 := lt_of_not_ge hsign
    have hdiff : (-ν) * u (j + 1) + (1 + ν) * u j - ((-ν) * v (j + 1) + (1 + ν) * v j) =
        (-ν) * (u (j + 1) - v (j + 1)) + (1 + ν) * (u j - v j) := by ring
    rw [hdiff]
    have ht1 : |(-ν) * (u (j + 1) - v (j + 1))| = (-ν) * |u (j + 1) - v (j + 1)| := by
      rw [abs_mul, abs_of_nonneg (neg_pos.mpr hneg).le]
    have ht2 : |(1 + ν) * (u j - v j)| = (1 + ν) * |u j - v j| := by
      rw [abs_mul, abs_of_nonneg (by linarith [hν_abs.1])]
    calc
      |(-ν) * (u (j + 1) - v (j + 1)) + (1 + ν) * (u j - v j)|
          ≤ |(-ν) * (u (j + 1) - v (j + 1))| + |(1 + ν) * (u j - v j)| := abs_add_le _ _
      _ = (-ν) * |u (j + 1) - v (j + 1)| + (1 + ν) * |u j - v j| := by rw [ht1, ht2]
      _ ≤ (-ν) * E + (1 + ν) * E :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 (neg_pos.mpr hneg).le)
            (mul_le_mul_of_nonneg_left h0 (by linarith [hν_abs.1]))
      _ = E := by ring

private lemma coupled_regular_consistency_eps {δ dx dt c M₂ ε : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 2 u0)
    (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u0 y| ≤ M₂) (t : ℝ)
    {wBar σPrev : ℤ → ℝ} {j : ℤ}
    (hreg : regularityIndicator δ dx (sampleUniformGrid dx (fun x ↦ u0 (x - c * t))) j = 1)
    (hwBar : ∀ k ∈ Set.Icc (j - 2) (j + 1),
      |wBar k - ubCellAverage dx (fun x ↦ u0 (x - c * t)) k| ≤ ε) :
    let w := sampleUniformGrid dx (fun x ↦ u0 (x - c * t))
    |coupledWNext δ dx dt c w wBar σPrev j - u0 (uniformGridNode dx j - c * (t + dt))| ≤
      (7 / 24 : ℝ) * M₂ * dx ^ 2 + ε := by
  intro w
  let ut : ℝ → ℝ := fun x ↦ u0 (x - c * t)
  have hM2_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM2 0)
  have hε_nn : 0 ≤ ε := (abs_nonneg _).trans (hwBar j ⟨by omega, by omega⟩)
  have hut : ContDiff ℝ 2 ut := hu0.comp (contDiff_id.sub contDiff_const)
  have hutM2 : ∀ y : ℝ, |iteratedDeriv 2 ut y| ≤ M₂ := fun y ↦ by
    dsimp [ut]; rw [iteratedDeriv_comp_sub_const_two]; exact hM2 _
  have hstencil_err : ∀ k : ℤ, k - 1 ∈ Set.Icc (j - 2) (j + 1) → k ∈ Set.Icc (j - 2) (j + 1) →
      |coupledSLInput w wBar σPrev k - sampleUniformGrid dx ut k| ≤
        (1 / 6 : ℝ) * M₂ * dx ^ 2 + ε := by
    intro k hkm hk
    by_cases hσk : σPrev k = 0
    · rw [coupledSLInput_eq_projSLGrid hσk, projSLGrid_apply, sampleUniformGrid_apply]
      have hdiff : projSL (wBar (k - 1)) (wBar k) - ut (uniformGridNode dx k) =
          (projSL (wBar (k - 1)) (wBar k) -
              projSL (ubCellAverage dx ut (k - 1)) (ubCellAverage dx ut k)) +
            (projSL (ubCellAverage dx ut (k - 1)) (ubCellAverage dx ut k) -
              ut (uniformGridNode dx k)) := by ring
      have hpert : |projSL (wBar (k - 1)) (wBar k) -
          projSL (ubCellAverage dx ut (k - 1)) (ubCellAverage dx ut k)| ≤ ε := by
        rw [projSL_apply, projSL_apply]
        rw [show (wBar (k - 1) + wBar k) / 2 -
            (ubCellAverage dx ut (k - 1) + ubCellAverage dx ut k) / 2 =
            ((wBar (k - 1) - ubCellAverage dx ut (k - 1)) +
              (wBar k - ubCellAverage dx ut k)) / 2 by ring,
          abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith [abs_add_le (wBar (k - 1) - ubCellAverage dx ut (k - 1))
          (wBar k - ubCellAverage dx ut k), hwBar (k - 1) hkm, hwBar k hk]
      have hmid := prop3_case3_projSL_error_le hdx hut hutM2 k
      rw [hdiff]
      calc
        |(projSL (wBar (k - 1)) (wBar k) -
              projSL (ubCellAverage dx ut (k - 1)) (ubCellAverage dx ut k)) +
            (projSL (ubCellAverage dx ut (k - 1)) (ubCellAverage dx ut k) -
              ut (uniformGridNode dx k))|
            ≤ |projSL (wBar (k - 1)) (wBar k) -
                projSL (ubCellAverage dx ut (k - 1)) (ubCellAverage dx ut k)| +
              |projSL (ubCellAverage dx ut (k - 1)) (ubCellAverage dx ut k) -
                ut (uniformGridNode dx k)| := abs_add_le _ _
        _ ≤ ε + (1 / 6 : ℝ) * M₂ * dx ^ 2 := add_le_add hpert hmid
        _ = (1 / 6 : ℝ) * M₂ * dx ^ 2 + ε := by ring
    · rw [coupledSLInput_eq_self hσk]
      change |sampleUniformGrid dx ut k - sampleUniformGrid dx ut k| ≤ _
      rw [sub_self, abs_zero]
      positivity
  have hm1 := hstencil_err (j - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h0 := hstencil_err j ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hp1 := hstencil_err (j + 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have hstep := slAdvectStep_sub_le_of_stencil hdx hcfl hm1 h0 hp1
  have hsl := prop3_case1_sl_consistency (dt := dt) (c := c) hdx hu0 hM2 t j
  rw [coupledWNext_apply, ite_eq_left_iff.mpr fun h ↦ absurd hreg h]
  have hsplit : slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j -
      u0 (uniformGridNode dx j - c * (t + dt)) =
      (slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j -
        slAdvectStep dx dt c (sampleUniformGrid dx ut) j) +
      (slAdvectStep dx dt c (sampleUniformGrid dx ut) j -
        u0 (uniformGridNode dx j - c * (t + dt))) := by ring
  rw [hsplit]
  calc
    |(slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j -
          slAdvectStep dx dt c (sampleUniformGrid dx ut) j) +
        (slAdvectStep dx dt c (sampleUniformGrid dx ut) j -
          u0 (uniformGridNode dx j - c * (t + dt)))|
        ≤ |slAdvectStep dx dt c (coupledSLInput w wBar σPrev) j -
              slAdvectStep dx dt c (sampleUniformGrid dx ut) j| +
            |slAdvectStep dx dt c (sampleUniformGrid dx ut) j -
              u0 (uniformGridNode dx j - c * (t + dt))| := abs_add_le _ _
    _ ≤ ((1 / 6 : ℝ) * M₂ * dx ^ 2 + ε) + (1 / 8 : ℝ) * M₂ * dx ^ 2 := add_le_add hstep hsl
    _ = (7 / 24 : ℝ) * M₂ * dx ^ 2 + ε := by ring

/-- **Coupled SL+UB consistency under UB-to-SL switching with $\varepsilon$-perturbed cell
averages**: under `0 < dx` and `|ν| ≤ 1`, when `σ^n_j = 1`, `σ^{n-1}_j = 0` (for arbitrary
neighbor indicators `σPrev (j ± 1)`), and `wBar` approximates exact cell averages of
`x ↦ u0 (x - c * t)` within `ε` on `Set.Icc (j - 2) (j + 1)`, `coupledSLInput` reconstructs via
`projSLGrid` at `j` and `coupledWNext` approximates `u0 (x_j - c * (t + dt))` within
`(7 / 24) * M₂ * dx ^ 2 + ε` (no loss of order). -/
theorem prop3_case3_coupled_consistency_eps {δ dx dt c M₂ ε : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 2 u0)
    (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u0 y| ≤ M₂) (t : ℝ)
    {wBar σPrev : ℤ → ℝ} {j : ℤ}
    (hreg : regularityIndicator δ dx (sampleUniformGrid dx (fun x ↦ u0 (x - c * t))) j = 1)
    (hσ0 : σPrev j = 0)
    (hwBar : ∀ k ∈ Set.Icc (j - 2) (j + 1),
      |wBar k - ubCellAverage dx (fun x ↦ u0 (x - c * t)) k| ≤ ε) :
    let w := sampleUniformGrid dx (fun x ↦ u0 (x - c * t))
    coupledSLInput w wBar σPrev j = projSLGrid wBar j ∧
      |coupledWNext δ dx dt c w wBar σPrev j - u0 (uniformGridNode dx j - c * (t + dt))| ≤
        (7 / 24 : ℝ) * M₂ * dx ^ 2 + ε :=
  ⟨coupledSLInput_eq_projSLGrid hσ0,
    coupled_regular_consistency_eps hdx hcfl hu0 hM2 t hreg hwBar⟩

/-- **Coupled SL+UB consistency under UB-to-SL switching with exact cell averages**: under
`0 < dx`, `|ν| ≤ 1`, `u0 ∈ C^2(ℝ)` with `|u0''| ≤ M₂`, `σ^n_j = 1`, and `σ^{n-1}_j = 0` (across
arbitrary neighbor indicators `σPrev (j ± 1)`), `coupledSLInput` projects via `projSLGrid` at `j`
and `coupledWNext` approximates `u0 (x_j - c * (t + dt))` within `(7 / 24) * M₂ * dx ^ 2`. -/
theorem prop3_case3_coupled_consistency {δ dx dt c M₂ : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 2 u0)
    (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u0 y| ≤ M₂) (t : ℝ)
    {σPrev : ℤ → ℝ} {j : ℤ}
    (hreg : regularityIndicator δ dx (sampleUniformGrid dx (fun x ↦ u0 (x - c * t))) j = 1)
    (hσ0 : σPrev j = 0) :
    let w := sampleUniformGrid dx (fun x ↦ u0 (x - c * t))
    let wBar := ubCellAverage dx (fun x ↦ u0 (x - c * t))
    coupledSLInput w wBar σPrev j = projSLGrid wBar j ∧
      |coupledWNext δ dx dt c w wBar σPrev j - u0 (uniformGridNode dx j - c * (t + dt))| ≤
        (7 / 24 : ℝ) * M₂ * dx ^ 2 := by
  intro w wBar
  have hwBar_zero : ∀ k ∈ Set.Icc (j - 2) (j + 1),
      |wBar k - ubCellAverage dx (fun x ↦ u0 (x - c * t)) k| ≤ 0 := by
    intro k _; simp [wBar]
  have h := prop3_case3_coupled_consistency_eps (wBar := wBar) (ε := 0)
    hdx hcfl hu0 hM2 t hreg hσ0 hwBar_zero
  exact ⟨h.1, by simpa only [add_zero] using h.2⟩

end Case3ProjSLMidpoint

/-! ### 4. $P^{UB}$ Interval Bound, Trapezoidal Consistency, and UB Flux Consistency -/

section Case4ProjUBTrapezoidal

/-- **Interval preservation for `projUBGrid`**:
`projUBGrid u j ∈ [min (u j) (u (j + 1)), max (u j) (u (j + 1))]`. -/
theorem prop3_case4_projUB_mem_Icc (u : ℤ → ℝ) (j : ℤ) :
    projUBGrid u j ∈ Set.Icc (min (u j) (u (j + 1))) (max (u j) (u (j + 1))) := by
  rw [projUBGrid_apply]
  exact projUB_mem_Icc (u j) (u (j + 1))

/-- **Sharp $O(\Delta x^2)$ trapezoidal cell-average consistency**: for `0 < dx` and
`u ∈ C^2(ℝ)` with `|u''| ≤ M₂`, the $P^{UB}$ reconstruction from adjacent nodal values
approximates the exact cell average `ubCellAverage dx u j` within `(1 / 12) * M₂ * dx ^ 2`. -/
theorem prop3_case4_trapezoidal_error_le {dx M₂ : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u y| ≤ M₂) (j : ℤ) :
    |projUB (u (uniformGridNode dx j)) (u (uniformGridNode dx (j + 1))) -
        ubCellAverage dx u j| ≤
      (1 / 12 : ℝ) * M₂ * dx ^ 2 := by
  have hM2_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM2 0)
  set a : ℝ := uniformGridNode dx j
  set b : ℝ := uniformGridNode dx (j + 1)
  have hba : b - a = dx := by
    simp only [a, b, uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hne : a ≠ b := by linarith
  have hbound : ∀ x : ℝ, |iteratedDerivWithin 2 u (Set.uIcc a b) x| ≤ M₂ := fun x ↦ by
    by_cases hx : x ∈ Set.uIcc a b
    · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hu.contDiffAt hx]
      exact hM2 x
    · have hnot : x ∉ closure (Set.uIcc a b) := by
        rwa [isClosed_uIcc.closure_eq]
      rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure hnot, abs_zero]
      exact hM2_nonneg
  have htrap := trapezoidal_error_le_of_c2 hu.contDiffOn hbound one_pos
  have herr_eq : projUB (u a) (u b) - ubCellAverage dx u j =
      dx⁻¹ * trapezoidal_error u 1 a b := by
    rw [projUB_apply, ubCellAverage_apply, trapezoidal_error, trapezoidal_integral_one, hba]
    have hdx_ne : dx ≠ 0 := hdx.ne'
    field_simp
    ring
  rw [herr_eq, abs_mul, abs_of_pos (inv_pos.mpr hdx)]
  calc
    dx⁻¹ * |trapezoidal_error u 1 a b|
        ≤ dx⁻¹ * (|b - a| ^ 3 * M₂ / (12 * (1 : ℕ) ^ 2)) :=
          mul_le_mul_of_nonneg_left htrap (inv_pos.mpr hdx).le
    _ = (1 / 12 : ℝ) * M₂ * dx ^ 2 := by
        rw [hba, abs_of_pos hdx]
        have hdx_ne : dx ≠ 0 := hdx.ne'
        field_simp
        ring

/-- Grid-level version of `prop3_case4_trapezoidal_error_le` for `projUBGrid`. -/
theorem prop3_case4_projUBGrid_error_le {dx M₂ : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u y| ≤ M₂) (j : ℤ) :
    |projUBGrid (sampleUniformGrid dx u) j - ubCellAverage dx u j| ≤
      (1 / 12 : ℝ) * M₂ * dx ^ 2 := by
  rw [projUBGrid_apply, sampleUniformGrid_apply, sampleUniformGrid_apply]
  exact prop3_case4_trapezoidal_error_le hdx hu hM2 j

/-- **Ultra-Bee flux consistency under SL-to-UB switching**: under `|ν| ≤ 1`, when
`σ^n_j = 0` and `σ^{n-1}_j = 1`, the switched cell input satisfies
`coupledUBInput w wBar σPrev j = projUBGrid w j ∈ [min (w j) (w (j + 1)), max (w j) (w (j + 1))]`,
`coupledUBInput w wBar σPrev` satisfies `IsUBFluxConsistent`, and `coupledWBarNext` reduces
at `j` to `ubAdvectStep (courantNumber c dt dx) (coupledUBInput w wBar σPrev) j`. -/
theorem prop3_case4_ub_flux_consistency {δ dx dt c : ℝ}
    (hcfl : |courantNumber c dt dx| ≤ 1) (w wBar σPrev : ℤ → ℝ) (j : ℤ)
    (hreg : regularityIndicator δ dx w j = 0) (hprev : σPrev j = 1) :
    coupledUBInput w wBar σPrev j = projUBGrid w j ∧
      coupledUBInput w wBar σPrev j ∈
        Set.Icc (min (w j) (w (j + 1))) (max (w j) (w (j + 1))) ∧
      IsUBFluxConsistent (courantNumber c dt dx) (coupledUBInput w wBar σPrev) ∧
      coupledWBarNext δ dx dt c w wBar σPrev j =
        ubAdvectStep (courantNumber c dt dx) (coupledUBInput w wBar σPrev) j := by
  have hin : coupledUBInput w wBar σPrev j = projUBGrid w j :=
    coupledUBInput_eq_projUBGrid hprev
  refine ⟨hin, ?_, isUBFluxConsistent_of_cfl hcfl _, ?_⟩
  · rw [hin]; exact prop3_case4_projUB_mem_Icc w j
  · rw [coupledWBarNext_apply, hreg]; simp

end Case4ProjUBTrapezoidal

/-! ### 5. Unified Consistency Summary -/

section Proposition3

/-- **Consistency of the coupled SL+UB scheme across all four $(\sigma^n_j, \sigma^{n-1}_j) \in
\{0, 1\}^2$ regimes**: for `0 < dx` and `|courantNumber c dt dx| ≤ 1`, all four regimes hold
simultaneously for any `u0 ∈ C^2(ℝ)` with `|u0''| ≤ M₂`:
1. Regular SL (`σ^n_j = 1, σ^{n-1}_j = 1`): $O(\Delta x^2)$ (`7/24` across mixed neighbor
   indicators, sharpening to `1/8` for arbitrary `wBar` when `σ^{n-1}_{j±1} ≠ 0`).
2. Singular UB (`σ^n_j = 0, σ^{n-1}_j = 0`): `coupledUBInput` keeps `wBar j` and both
   `coupledUBInput` and `coupledWBarNext` satisfy `IsUBFluxConsistent`.
3. UB-to-SL switch (`σ^n_j = 1, σ^{n-1}_j = 0`): `coupledSLInput` reconstructs via `projSLGrid` at
   `j` and `coupledWNext` satisfies the `(7/24) * M₂ * dx ^ 2` bound for arbitrary neighbor
   indicators `σ^{n-1}_{j±1}`.
4. SL-to-UB switch (`σ^n_j = 0, σ^{n-1}_j = 1`): `P^{UB}` lies in `[min, max]`, approximates
   the cell average within `(1/12) * M₂ * dx ^ 2`, `coupledUBInput` is `IsUBFluxConsistent`, and
   `coupledWBarNext` reduces at `j` to `ubAdvectStep (courantNumber c dt dx) (coupledUBInput
   ...)`. -/
theorem prop3_consistency {δ dx dt c M₂ : ℝ} (hdx : 0 < dx)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u0 : ℝ → ℝ} (hu0 : ContDiff ℝ 2 u0)
    (hM2 : ∀ y : ℝ, |iteratedDeriv 2 u0 y| ≤ M₂) :
    (∀ (t : ℝ) (σPrev : ℤ → ℝ) (j : ℤ),
      regularityIndicator δ dx (sampleUniformGrid dx (fun x ↦ u0 (x - c * t))) j = 1 →
      σPrev j = 1 →
      |coupledWNext δ dx dt c (sampleUniformGrid dx (fun x ↦ u0 (x - c * t)))
          (ubCellAverage dx (fun x ↦ u0 (x - c * t))) σPrev j -
          u0 (uniformGridNode dx j - c * (t + dt))| ≤
        (7 / 24 : ℝ) * M₂ * dx ^ 2 ∧
        ((σPrev (j - 1) ≠ 0 ∧ σPrev (j + 1) ≠ 0) →
          ∀ wBar : ℤ → ℝ,
            |coupledWNext δ dx dt c (sampleUniformGrid dx (fun x ↦ u0 (x - c * t)))
                wBar σPrev j - u0 (uniformGridNode dx j - c * (t + dt))| ≤
              (1 / 8 : ℝ) * M₂ * dx ^ 2)) ∧
    (∀ (w wBar σPrev : ℤ → ℝ) (j : ℤ),
      regularityIndicator δ dx w j = 0 → σPrev j = 0 →
      coupledUBInput w wBar σPrev j = wBar j ∧
        coupledWBarNext δ dx dt c w wBar σPrev j =
          ubAdvectStep (courantNumber c dt dx) (coupledUBInput w wBar σPrev) j ∧
        IsUBFluxConsistent (courantNumber c dt dx) (coupledUBInput w wBar σPrev) ∧
        IsUBFluxConsistent (courantNumber c dt dx) (coupledWBarNext δ dx dt c w wBar σPrev)) ∧
    (∀ (t : ℝ) (σPrev : ℤ → ℝ) (j : ℤ),
      regularityIndicator δ dx (sampleUniformGrid dx (fun x ↦ u0 (x - c * t))) j = 1 →
      σPrev j = 0 →
      coupledSLInput (sampleUniformGrid dx (fun x ↦ u0 (x - c * t)))
          (ubCellAverage dx (fun x ↦ u0 (x - c * t))) σPrev j =
        projSLGrid (ubCellAverage dx (fun x ↦ u0 (x - c * t))) j ∧
      |coupledWNext δ dx dt c (sampleUniformGrid dx (fun x ↦ u0 (x - c * t)))
          (ubCellAverage dx (fun x ↦ u0 (x - c * t))) σPrev j -
          u0 (uniformGridNode dx j - c * (t + dt))| ≤
        (7 / 24 : ℝ) * M₂ * dx ^ 2) ∧
    (∀ (w wBar σPrev : ℤ → ℝ) (j : ℤ),
      regularityIndicator δ dx w j = 0 → σPrev j = 1 →
      |projUBGrid (sampleUniformGrid dx u0) j - ubCellAverage dx u0 j| ≤
        (1 / 12 : ℝ) * M₂ * dx ^ 2 ∧
        coupledUBInput w wBar σPrev j ∈
          Set.Icc (min (w j) (w (j + 1))) (max (w j) (w (j + 1))) ∧
        IsUBFluxConsistent (courantNumber c dt dx) (coupledUBInput w wBar σPrev) ∧
        coupledWBarNext δ dx dt c w wBar σPrev j =
          ubAdvectStep (courantNumber c dt dx) (coupledUBInput w wBar σPrev) j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t σPrev j hreg h0
    have hwBar_zero : ∀ k ∈ Set.Icc (j - 2) (j + 1),
        |ubCellAverage dx (fun x ↦ u0 (x - c * t)) k -
          ubCellAverage dx (fun x ↦ u0 (x - c * t)) k| ≤ 0 := fun _ _ ↦ by simp
    refine ⟨by simpa only [add_zero] using
        coupled_regular_consistency_eps hdx hcfl hu0 hM2 t hreg hwBar_zero,
      fun ⟨hm1, hp1⟩ wBar ↦ prop3_case1_coupled_consistency hdx hcfl hu0 hM2 t hreg
        hm1 (by rw [h0]; norm_num) hp1⟩
  · intro w wBar σPrev j hreg hprev
    exact prop3_case2_ub_flux_consistency hcfl hreg hprev
  · intro t σPrev j hreg h0
    exact prop3_case3_coupled_consistency hdx hcfl hu0 hM2 t hreg h0
  · intro w wBar σPrev j hreg hprev
    have htrap := prop3_case4_projUBGrid_error_le hdx hu0 hM2 j
    have h4 := prop3_case4_ub_flux_consistency hcfl w wBar σPrev j hreg hprev
    exact ⟨htrap, h4.2.1, h4.2.2.1, h4.2.2.2⟩

end Proposition3

end Papers.arxiv_2310_07878
