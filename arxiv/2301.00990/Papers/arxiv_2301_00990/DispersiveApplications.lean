/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2301_00990.Equations

import PaperLib.Analysis.PDE.PeriodicDispersive.CauchyFlow
import PaperLib.Analysis.PDE.PeriodicDispersive.PeriodicCalculus
import PaperLib.Analysis.PDE.PeriodicDispersive.Resolvent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Invariants for Periodic Nonlinear Dispersive Wave Equations (`arXiv:2301.00990v1`)

This module formalizes Section 3 of `arXiv:2301.00990v1`, applying the nonlocal periodic energy
method to derive higher-order conserved quantities for the Benjamin--Bona--Mahony (BBM) equation,
the regularized long wave (RLW) equation, and the Rosenau equation under periodic boundary
conditions, together with smooth non-constant global periodic solution witnesses for each model.

## Main declarations

* **Section 3.1 (Benjamin--Bona--Mahony equation)**:
  `Papers.arxiv_2301_00990.bbmInvariant`, `Papers.arxiv_2301_00990.bbmInvariant_def`,
  `Papers.arxiv_2301_00990.bbmDisplayedFunctional`,
  `Papers.arxiv_2301_00990.bbmDisplayedFunctional_def`,
  `Papers.arxiv_2301_00990.bbmDisplayedFunctional_eq_bbmInvariant_sub`,
  `Papers.arxiv_2301_00990.hasDerivAt_bbmInvariant_zero`,
  `Papers.arxiv_2301_00990.bbmInvariant_conserved`,
  `Papers.arxiv_2301_00990.exists_nontrivial_periodic_bbmSol`, and
  `Papers.arxiv_2301_00990.bbmDisplayedFunctional_not_conserved`.
* **Section 3.2 (Regularized long wave equation)**:
  `Papers.arxiv_2301_00990.rlwInvariant`, `Papers.arxiv_2301_00990.rlwInvariant_def`,
  `Papers.arxiv_2301_00990.hasDerivAt_rlwInvariant_zero`,
  `Papers.arxiv_2301_00990.rlwInvariant_conserved`, and
  `Papers.arxiv_2301_00990.exists_nontrivial_periodic_rlwSol`.
* **Section 3.3 (Rosenau equation)**:
  `Papers.arxiv_2301_00990.rosenauInvariant`, `Papers.arxiv_2301_00990.rosenauInvariant_def`,
  `Papers.arxiv_2301_00990.hasDerivAt_rosenauInvariant_zero`,
  `Papers.arxiv_2301_00990.rosenauInvariant_conserved`, and
  `Papers.arxiv_2301_00990.exists_nontrivial_periodic_rosenauSol`.

## Source correspondence

* Section 3.1 (`main.tex`, lines 424--450): BBM equation
  `\eqref{eq2.1}`, nonlocal reformulation `\eqref{eq2.2}`--`\eqref{eq2.3}`, and invariant
  derivation.
* Section 3.2 (`main.tex`, lines 451--476): RLW equation
  `\eqref{eq2.4}`, nonlocal reformulation `\eqref{eq2.5}`--`\eqref{eq2.6}`, and high-order
  invariant.
* Section 3.3 (`main.tex`, lines 478--502): Rosenau equation
  `\eqref{eq2.7}`, nonlocal reformulation `\eqref{eq2.8}`--`\eqref{eq2.9}`, and third-order
  invariant.

## Formalization Notes

In Section 3.1 (`main.tex`, lines 444--450, `arXiv:2301.00990v1`),
line 444 establishes `(d / dt) ∫ ((1 / 3) u^3 + (1 / ε) u^2) dx = 0` (requiring `ε ≠ 0`), whereas
the displayed formula on line 448 writes `∫ (1 / 3) (u^3 + (1 / ε) u^2) dx`, factoring `1 / 3`
across both terms. Conservation holds for the line 444 functional `bbmInvariant` when `ε ≠ 0`
(`bbmInvariant_conserved`), while `bbmDisplayedFunctional` from line 448 fails to be conserved on
smooth `2π`-periodic solutions because `∫ u^2 dx` is not an invariant of `\eqref{eq2.1}`
(`bbmDisplayedFunctional_not_conserved`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00990

open Filter Function MeasureTheory PeriodicDispersive Set
open scoped ContDiff Topology

/-! ### Internal nonlocal energy and calculus helpers -/

private lemma contDiff_slice_one {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (u t) := by
  rw [← contDiffOn_univ]
  exact hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x _ ↦ ⟨ht, Set.mem_univ x⟩

/-- Shared nonlocal energy argument underlying Sections 3.1, 3.2, and 3.3: if `u_t + g_x = 0`,
`Lg = u + α u^{m + 1}` with `α ≠ 0`, `2 * c₂ = α⁻¹`, and `∫_0^T g_x * Lg = 0`, multiplying
`u_t + g_x = 0` by `u^{m + 1}` and integrating over `[0, T]` yields
`(d / dt) ∫_0^T ((1 / (m + 2)) u^{m + 2} + c₂ u^2) dx = 0`. -/
private lemma hasDerivAt_nonlocal_power_invariant_zero {I : Set ℝ} (hI : IsOpen I)
    {T α c₂ : ℝ} (hα : α ≠ 0) (hc₂ : 2 * c₂ = α⁻¹) (m : ℕ)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ I) {g Lg : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hskew : ∫ x in (0 : ℝ)..T, deriv g x * Lg x = 0)
    (hLg : ∀ x, Lg x = u t x + α * u t x ^ (m + 1))
    (hevol : ∀ x, deriv (fun s ↦ u s x) t + deriv g x = 0) :
    HasDerivAt
      (fun s ↦ ∫ x in (0 : ℝ)..T, ((1 / ((m : ℝ) + 2)) * u s x ^ (m + 2) + c₂ * u s x ^ 2))
      0 t := by
  let G : ℝ × ℝ → ℝ := fun p ↦ (1 / ((m : ℝ) + 2)) * u p.1 p.2 ^ (m + 2) + c₂ * u p.1 p.2 ^ 2
  have hG : ContDiffOn ℝ 1 G (I ×ˢ Set.univ) :=
    (contDiffOn_const.mul (hu.pow (m + 2))).add (contDiffOn_const.mul (hu.pow 2))
  let G_t : ℝ → ℝ := fun x ↦
    deriv (fun s ↦ u s x) t * u t x ^ (m + 1) + α⁻¹ * (deriv (fun s ↦ u s x) t * u t x)
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hpart : ∀ x, HasDerivAt (fun s ↦ G (s, x)) (G_t x) t := fun x ↦ by
    have hut : HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) t) t := by
      simpa only [iteratedDeriv_zero] using
        hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 0) hI hu ht x
    have hp1 : HasDerivAt (fun s ↦ (1 / ((m : ℝ) + 2)) * u s x ^ (m + 2))
        (deriv (fun s ↦ u s x) t * u t x ^ (m + 1)) t := by
      refine ((hut.fun_pow (m + 2)).const_mul (1 / ((m : ℝ) + 2))).congr_deriv ?_
      push_cast
      field_simp [hm2]
    have hp2 : HasDerivAt (fun s ↦ c₂ * u s x ^ 2)
        (α⁻¹ * (deriv (fun s ↦ u s x) t * u t x)) t := by
      refine ((hut.fun_pow 2).const_mul c₂).congr_deriv ?_
      simp only [Nat.cast_ofNat]
      linear_combination (deriv (fun s ↦ u s x) t * u t x) * hc₂
    exact hp1.fun_add hp2
  have hd : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, G (s, x)) (∫ x in (0 : ℝ)..T, G_t x) t :=
    hasDerivAt_intervalIntegral_of_contDiffOn_prod hI hG ht hpart
  have hut_cont : Continuous (u t) := (contDiff_slice_one hu ht).continuous
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hut_eq_neg : (fun x ↦ deriv (fun s ↦ u s x) t) = fun x ↦ -deriv g x :=
    funext fun x ↦ eq_neg_of_add_eq_zero_left (hevol x)
  have hut_d_cont : Continuous (fun x ↦ deriv (fun s ↦ u s x) t) := by
    rw [hut_eq_neg]
    exact hdg_cont.neg
  have hLg_cont : Continuous Lg := by
    have hfun : Lg = fun x ↦ u t x + α * u t x ^ (m + 1) := funext hLg
    rw [hfun]
    exact hut_cont.add (continuous_const.mul (hut_cont.pow (m + 1)))
  -- Step 1: multiply `u_t + g_x = 0` by `u^{m + 1}` and integrate over `[0, T]`.
  have int_ut_pow : IntervalIntegrable
      (fun x ↦ deriv (fun s ↦ u s x) t * u t x ^ (m + 1)) volume 0 T :=
    (hut_d_cont.mul (hut_cont.pow (m + 1))).intervalIntegrable 0 T
  have int_gx_pow : IntervalIntegrable (fun x ↦ deriv g x * u t x ^ (m + 1)) volume 0 T :=
    (hdg_cont.mul (hut_cont.pow (m + 1))).intervalIntegrable 0 T
  have h_step1 : (∫ x in (0 : ℝ)..T, deriv (fun s ↦ u s x) t * u t x ^ (m + 1)) +
      ∫ x in (0 : ℝ)..T, deriv g x * u t x ^ (m + 1) = 0 := by
    rw [← intervalIntegral.integral_add int_ut_pow int_gx_pow]
    have hzero_fn : (fun x ↦ deriv (fun s ↦ u s x) t * u t x ^ (m + 1) +
        deriv g x * u t x ^ (m + 1)) = fun _ ↦ 0 := funext fun x ↦ by
      calc deriv (fun s ↦ u s x) t * u t x ^ (m + 1) + deriv g x * u t x ^ (m + 1)
          = (deriv (fun s ↦ u s x) t + deriv g x) * u t x ^ (m + 1) := by ring
        _ = 0 := by rw [hevol x, zero_mul]
    simp [hzero_fn]
  -- Step 2: rewrite `u^{m + 1} = α⁻¹ * (Lg - u)` and eliminate `∫ g_x * Lg` by skew-adjointness.
  have int_gx_Lg : IntervalIntegrable (fun x ↦ deriv g x * Lg x) volume 0 T :=
    (hdg_cont.mul hLg_cont).intervalIntegrable 0 T
  have int_gx_u : IntervalIntegrable (fun x ↦ deriv g x * u t x) volume 0 T :=
    (hdg_cont.mul hut_cont).intervalIntegrable 0 T
  have h_step2 : (∫ x in (0 : ℝ)..T, deriv g x * u t x ^ (m + 1)) =
      α⁻¹ * ((∫ x in (0 : ℝ)..T, deriv g x * Lg x) -
        ∫ x in (0 : ℝ)..T, deriv g x * u t x) := by
    rw [← intervalIntegral.integral_sub int_gx_Lg int_gx_u, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hLg x]
    field_simp [hα]
    ring
  -- Step 3: substitute `∫ g_x * Lg = 0` and `-g_x = u_t`.
  have h_gx_u : (∫ x in (0 : ℝ)..T, deriv g x * u t x) =
      - ∫ x in (0 : ℝ)..T, deriv (fun s ↦ u s x) t * u t x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hx := hevol x
    linear_combination u t x * hx
  have h_step3 : (∫ x in (0 : ℝ)..T, deriv g x * u t x ^ (m + 1)) =
      α⁻¹ * ∫ x in (0 : ℝ)..T, deriv (fun s ↦ u s x) t * u t x := by
    rw [h_step2, hskew, zero_sub, h_gx_u, neg_neg]
  -- Step 4: combine with the differentiated invariant integral.
  have int_ut_u : IntervalIntegrable
      (fun x ↦ α⁻¹ * (deriv (fun s ↦ u s x) t * u t x)) volume 0 T :=
    (continuous_const.mul (hut_d_cont.mul hut_cont)).intervalIntegrable 0 T
  have h_total : ∫ x in (0 : ℝ)..T, G_t x = 0 := by
    dsimp only [G_t]
    rw [intervalIntegral.integral_add int_ut_pow int_ut_u, intervalIntegral.integral_const_mul]
    linarith [h_step1, h_step3]
  rwa [h_total] at hd

private lemma exists_pos_ne_of_hasDerivAt_ne_zero {Φ : ℝ → ℝ} {d₀ : ℝ}
    (hΦ : HasDerivAt Φ d₀ 0) (hd₀ : d₀ ≠ 0) :
    ∃ t > 0, Φ t ≠ Φ 0 := by
  by_contra h_all
  push Not at h_all
  have hslope := hΦ.tendsto_slope_zero_right
  have hev : (fun t : ℝ ↦ t⁻¹ • (Φ (0 + t) - Φ 0)) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [zero_add, h_all t ht]
  have ht0 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 d₀) := hslope.congr' hev
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact hd₀ (tendsto_nhds_unique ht0 tendsto_const_nhds)

/-! ### Section 3.1: Benjamin--Bona--Mahony equation (`main.tex:424–450`) -/

/-- The conserved third-order invariant `∫_0^T ((1 / 3) u^3 + (1 / ε) u^2) dx` of the periodic
Benjamin--Bona--Mahony equation `\eqref{eq2.1}` (`main.tex:444`). -/
def bbmInvariant (ε T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, ((1 / 3) * v x ^ 3 + (1 / ε) * v x ^ 2)

/-- Definitional unfolding of `bbmInvariant`. -/
theorem bbmInvariant_def (ε T : ℝ) (v : ℝ → ℝ) :
    bbmInvariant ε T v = ∫ x in (0 : ℝ)..T, ((1 / 3) * v x ^ 3 + (1 / ε) * v x ^ 2) := by
  rw [bbmInvariant]

/-- The functional `∫_0^T (1 / 3) (u^3 + (1 / ε) u^2) dx` displayed on `main.tex:448`, which
factors `1 / 3` across both terms of `bbmInvariant`. -/
def bbmDisplayedFunctional (ε T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, (1 / 3) * (v x ^ 3 + (1 / ε) * v x ^ 2)

/-- Definitional unfolding of `bbmDisplayedFunctional`. -/
theorem bbmDisplayedFunctional_def (ε T : ℝ) (v : ℝ → ℝ) :
    bbmDisplayedFunctional ε T v =
      ∫ x in (0 : ℝ)..T, (1 / 3) * (v x ^ 3 + (1 / ε) * v x ^ 2) := by
  rw [bbmDisplayedFunctional]

/-- Relation between `bbmDisplayedFunctional` (`main.tex:448`) and `bbmInvariant` (`main.tex:444`)
for continuous `v`: they differ by `(2 / (3 * ε)) * ∫_0^T v(x)^2 dx`. -/
theorem bbmDisplayedFunctional_eq_bbmInvariant_sub (ε T : ℝ) {v : ℝ → ℝ} (hv : Continuous v) :
    bbmDisplayedFunctional ε T v =
      bbmInvariant ε T v - (2 / (3 * ε)) * ∫ x in (0 : ℝ)..T, v x ^ 2 := by
  rw [bbmDisplayedFunctional_def, bbmInvariant_def, ← intervalIntegral.integral_const_mul]
  have int1 : IntervalIntegrable (fun x ↦ (1 / 3) * v x ^ 3 + (1 / ε) * v x ^ 2) volume 0 T :=
    ((continuous_const.mul (hv.pow 3)).add (continuous_const.mul (hv.pow 2))).intervalIntegrable 0 T
  have int2 : IntervalIntegrable (fun x ↦ (2 / (3 * ε)) * v x ^ 2) volume 0 T :=
    (continuous_const.mul (hv.pow 2)).intervalIntegrable 0 T
  rw [← intervalIntegral.integral_sub int1 int2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Time-derivative form of BBM third-order conservation (`main.tex:438–445`): for `ε ≠ 0`, `T ≠ 0`,
and any `C³` `T`-periodic solution `u` of `IsBBMSol ε I u` on an open set `I`, the map
`s ↦ bbmInvariant ε T (u s)` has derivative `0` at every `t ∈ I`. -/
theorem hasDerivAt_bbmInvariant_zero {ε : ℝ} (hε : ε ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsBBMSol ε I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ bbmInvariant ε T (u s)) 0 t := by
  obtain ⟨hg_cd, hg_per, hg_eq, hevol⟩ := (bbm_iff_nonlocal hI hT hu hper).mp hsol t ht
  have hskew := intervalIntegral_deriv_mul_helmholtz_eq_zero (μ := 1) (T := T) hg_cd hg_per
  have hα : ε / 2 ≠ 0 := div_ne_zero hε two_ne_zero
  have hc₂ : 2 * (1 / ε) = (ε / 2)⁻¹ := by field_simp [hε]
  have hd := hasDerivAt_nonlocal_power_invariant_zero hI hα hc₂ 1 (hu.of_le (by norm_num)) ht
    (hg_cd.of_le (by norm_num)) hskew (fun x ↦ by simpa only [one_mul] using hg_eq x) hevol
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp only; rw [bbmInvariant_def]; norm_num)

/-- Conservation of `bbmInvariant` (`main.tex:438–445`): for `ε ≠ 0` and `T ≠ 0`, `bbmInvariant` is
constant in time along every `C³` `T`-periodic solution of `IsBBMSol ε I u` on a preconnected open
time domain `I`. -/
theorem bbmInvariant_conserved {ε : ℝ} (hε : ε ≠ 0) {I : Set ℝ} (hI : IsOpen I)
    (hI_conn : IsPreconnected I) {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsBBMSol ε I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    bbmInvariant ε T (u t₁) = bbmInvariant ε T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun _ ht ↦ hasDerivAt_bbmInvariant_zero hε hI hT hu hper hsol ht) t₁ ht₁ t₂ ht₂

private lemma deriv_linear_add_pow_comp {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (c : ℝ) (m : ℕ) (t x : ℝ) :
    deriv (fun y ↦ u t y + c * u t y ^ (m + 1)) x =
      deriv (u t) x + (c * ((m : ℝ) + 1)) * u t x ^ m * deriv (u t) x := by
  have hut : ContDiff ℝ 1 (u t) :=
    (hu.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hd0 : HasDerivAt (u t) (deriv (u t) x) x :=
    (hut.differentiable one_ne_zero x).hasDerivAt
  have hp : HasDerivAt (fun y ↦ c * u t y ^ (m + 1))
      ((c * ((m : ℝ) + 1)) * u t x ^ m * deriv (u t) x) x := by
    refine ((hd0.fun_pow (m + 1)).const_mul c).congr_deriv ?_
    push_cast
    ring
  exact (hd0.fun_add hp).deriv

private lemma cos_ic_nonconst {u : ℝ → ℝ → ℝ} (hic : ∀ x, u 0 x = Real.cos x) :
    u 0 0 ≠ u 0 Real.pi := by
  rw [hic 0, hic Real.pi]
  norm_num [Real.cos_zero, Real.cos_pi]

private lemma isBBMSol_of_helmholtz_evolution {ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hpde : ∀ t x, deriv (fun s ↦ u s x) t -
      1 * deriv (fun s ↦ iteratedDeriv 2 (u s) x) t +
      deriv (fun y ↦ u t y + (ε / 2) * u t y ^ 2) x = 0) :
    IsBBMSol ε Set.univ u := by
  rw [isBBMSol_def]
  intro t _ x
  have h := hpde t x
  rw [deriv_linear_add_pow_comp hu (ε / 2) 1 t x] at h
  norm_num at h
  linarith

/-- Global smooth spatially non-constant `2π`-periodic solution witness for the
Benjamin--Bona--Mahony equation `IsBBMSol ε Set.univ u` (`\eqref{eq2.1}`, `main.tex:427`) starting
from `u(0, x) = cos x`. -/
theorem exists_nontrivial_periodic_bbmSol (ε : ℝ) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Periodic (u t) (2 * Real.pi)) ∧
      (∀ x, u 0 x = Real.cos x) ∧
      IsBBMSol ε Set.univ u ∧
      u 0 0 ≠ u 0 Real.pi := by
  let F : ℝ → ℝ := fun y ↦ y + (ε / 2) * y ^ 2
  have hF : ContDiff ℝ ∞ F := contDiff_id.add (contDiff_const.mul (contDiff_id.pow 2))
  obtain ⟨u, hu_cd, hu_per, hu_ic, hu_pde⟩ :=
    exists_global_helmholtz_evolution one_pos Real.two_pi_pos Real.contDiff_cos
      Real.cos_periodic hF
  exact ⟨u, hu_cd, hu_per, hu_ic, isBBMSol_of_helmholtz_evolution hu_cd hu_pde,
    cos_ic_nonconst hu_ic⟩

/-! #### Counterexample to conservation of the displayed formula `main.tex:448` -/

private def bbmCounterexampleU0 (x : ℝ) : ℝ :=
  Real.cos x + Real.sin (2 * x)

private def bbmCounterexampleW0 (x : ℝ) : ℝ :=
  -(1 / 2) * Real.sin x + (2 / 5) * Real.cos (2 * x)

private def bbmCounterexampleW1 (x : ℝ) : ℝ :=
  -(1 / 2) * Real.cos x - (4 / 5) * Real.sin (2 * x)

private lemma periodic_two_mul_sin : Periodic (fun x : ℝ ↦ Real.sin (2 * x)) (2 * Real.pi) :=
  fun x ↦ by
    dsimp only
    have h : 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h]
    exact (Real.sin_periodic.nat_mul 2) (2 * x)

private lemma periodic_two_mul_cos : Periodic (fun x : ℝ ↦ Real.cos (2 * x)) (2 * Real.pi) :=
  fun x ↦ by
    dsimp only
    have h : 2 * (x + 2 * Real.pi) = 2 * x + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [h]
    exact (Real.cos_periodic.nat_mul 2) (2 * x)

private lemma contDiff_bbmCounterexampleU0 : ContDiff ℝ ∞ bbmCounterexampleU0 := by
  rw [show bbmCounterexampleU0 = fun x ↦ Real.cos x + Real.sin (2 * x) from
    funext fun _ ↦ by rw [bbmCounterexampleU0]]
  exact Real.contDiff_cos.add (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma periodic_bbmCounterexampleU0 : Periodic bbmCounterexampleU0 (2 * Real.pi) :=
  fun x ↦ by simp only [bbmCounterexampleU0, Real.cos_periodic x, periodic_two_mul_sin x]

private lemma continuous_bbmCounterexampleW0 : Continuous bbmCounterexampleW0 := by
  rw [show bbmCounterexampleW0 = fun x ↦ -(1 / 2) * Real.sin x + (2 / 5) * Real.cos (2 * x) from
    funext fun _ ↦ by rw [bbmCounterexampleW0]]
  fun_prop

private lemma hasDerivAt_two_mul (x : ℝ) : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
  simpa using (hasDerivAt_id x).const_mul (2 : ℝ)

private lemma hasDerivAt_bbmCounterexampleU0 (x : ℝ) :
    HasDerivAt bbmCounterexampleU0 (-Real.sin x + 2 * Real.cos (2 * x)) x :=
  ((Real.hasDerivAt_cos x).fun_add (hasDerivAt_two_mul x).sin).congr_deriv (by ring)

private lemma hasDerivAt_bbmCounterexampleW0 (x : ℝ) :
    HasDerivAt bbmCounterexampleW0 (bbmCounterexampleW1 x) x :=
  (((Real.hasDerivAt_sin x).const_mul (-(1 / 2))).fun_add
    ((hasDerivAt_two_mul x).cos.const_mul (2 / 5))).congr_deriv (by rw [bbmCounterexampleW1]; ring)

private lemma hasDerivAt_bbmCounterexampleW1 (x : ℝ) :
    HasDerivAt bbmCounterexampleW1 ((1 / 2) * Real.sin x - (8 / 5) * Real.cos (2 * x)) x :=
  (((Real.hasDerivAt_cos x).const_mul (-(1 / 2))).fun_sub
    ((hasDerivAt_two_mul x).sin.const_mul (4 / 5))).congr_deriv (by ring)

/-- Periodic Green's identity reducing `∫_0^{2π} u₀(x) u_t(0, x) dx` for `u_t + g_x = 0` and
`g - g_{xx} = u₀ + (1 / 2) u₀^2` to `∫_0^{2π} w₀(x) (u₀(x) + (1 / 2) u₀(x)^2) dx`. -/
private lemma bbm_counterexample_ibp {g₀ ut₀ : ℝ → ℝ} (hg₀_cd : ContDiff ℝ 3 g₀)
    (hg₀_per : Periodic g₀ (2 * Real.pi))
    (hg₀_eq : ∀ x, g₀ x - iteratedDeriv 2 g₀ x =
      bbmCounterexampleU0 x + (1 / 2) * bbmCounterexampleU0 x ^ 2)
    (hevol₀ : ∀ x, ut₀ x + deriv g₀ x = 0) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), bbmCounterexampleU0 x * ut₀ x =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        bbmCounterexampleW0 x *
          (bbmCounterexampleU0 x + (1 / 2) * bbmCounterexampleU0 x ^ 2) := by
  have hw₀_per : Periodic bbmCounterexampleW0 (2 * Real.pi) := fun x ↦ by
    simp only [bbmCounterexampleW0, Real.sin_periodic x, periodic_two_mul_cos x]
  have hw₁_per : Periodic bbmCounterexampleW1 (2 * Real.pi) := fun x ↦ by
    simp only [bbmCounterexampleW1, Real.cos_periodic x, periodic_two_mul_sin x]
  have hu₀_cont : Continuous bbmCounterexampleU0 := contDiff_bbmCounterexampleU0.continuous
  have hw₀_cont : Continuous bbmCounterexampleW0 := continuous_bbmCounterexampleW0
  have hut₀_cont : Continuous ut₀ := by
    rw [show ut₀ = fun x ↦ -deriv g₀ x from funext fun x ↦ eq_neg_of_add_eq_zero_left (hevol₀ x)]
    exact (hg₀_cd.continuous_deriv (by norm_num)).neg
  let W : ℝ → ℝ := fun x ↦
    (bbmCounterexampleU0 x + bbmCounterexampleW1 x) * g₀ x - bbmCounterexampleW0 x * deriv g₀ x
  have hW_per : Periodic W (2 * Real.pi) :=
    ((periodic_bbmCounterexampleU0.add hw₁_per).mul hg₀_per).sub (hw₀_per.mul hg₀_per.deriv)
  let h : ℝ → ℝ := fun x ↦
    bbmCounterexampleW0 x * (bbmCounterexampleU0 x + (1 / 2) * bbmCounterexampleU0 x ^ 2) -
      bbmCounterexampleU0 x * ut₀ x
  have hW_deriv : ∀ x, HasDerivAt W (h x) x := fun x ↦ by
    have hg₀_d : HasDerivAt g₀ (deriv g₀ x) x :=
      (hg₀_cd.differentiable (by norm_num) x).hasDerivAt
    have hdg₀_d : HasDerivAt (deriv g₀) (iteratedDeriv 2 g₀ x) x := by
      rw [iteratedDeriv_succ]
      simpa only [iteratedDeriv_one] using
        (hg₀_cd.differentiable_iteratedDeriv 1 (by norm_num) x).hasDerivAt
    have hd1 := ((hasDerivAt_bbmCounterexampleU0 x).fun_add
      (hasDerivAt_bbmCounterexampleW1 x)).fun_mul hg₀_d
    have hd2 := (hasDerivAt_bbmCounterexampleW0 x).fun_mul hdg₀_d
    refine (hd1.fun_sub hd2).congr_deriv ?_
    have hw_helm : (-Real.sin x + 2 * Real.cos (2 * x)) +
        ((1 / 2) * Real.sin x - (8 / 5) * Real.cos (2 * x)) = bbmCounterexampleW0 x := by
      rw [bbmCounterexampleW0]; ring
    dsimp only [h]
    rw [hw_helm, ← hg₀_eq x, eq_neg_of_add_eq_zero_right (hevol₀ x)]
    ring
  have hprod_cont : Continuous (fun x ↦ bbmCounterexampleW0 x *
      (bbmCounterexampleU0 x + (1 / 2) * bbmCounterexampleU0 x ^ 2)) :=
    hw₀_cont.fun_mul (hu₀_cont.fun_add (continuous_const.fun_mul (hu₀_cont.pow 2)))
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic hW_deriv
    (hprod_cont.fun_sub (hu₀_cont.fun_mul hut₀_cont)) hW_per
  dsimp only [h] at hzero
  rw [intervalIntegral.integral_sub (hprod_cont.intervalIntegrable 0 _)
    ((hu₀_cont.fun_mul hut₀_cont).intervalIntegrable 0 _)] at hzero
  linarith

/-- Exact trigonometric integral evaluation via an explicit `2π`-periodic polynomial primitive in
`sin x` and `cos x`. -/
private lemma bbm_counterexample_trig_integral :
    ∫ x in (0 : ℝ)..(2 * Real.pi),
      bbmCounterexampleW0 x *
        (bbmCounterexampleU0 x + (1 / 2) * bbmCounterexampleU0 x ^ 2) =
      -(3 / 20) * Real.pi := by
  let P : ℝ → ℝ := fun x ↦
    (13 / 20) * Real.cos x ^ 2 + (41 / 60) * Real.cos x ^ 3 -
      (2 / 5) * Real.cos x ^ 4 - (13 / 25) * Real.cos x ^ 5 +
      Real.sin x * (-1 / 5 - (3 / 40) * Real.cos x + (3 / 5) * Real.cos x ^ 2 +
        (37 / 60) * Real.cos x ^ 3 - (4 / 15) * Real.cos x ^ 5)
  have hP_per : Periodic P (2 * Real.pi) := fun x ↦ by
    simp only [P, Real.sin_periodic x, Real.cos_periodic x]
  let rem : ℝ → ℝ := fun x ↦
    bbmCounterexampleW0 x *
      (bbmCounterexampleU0 x + (1 / 2) * bbmCounterexampleU0 x ^ 2) - (-3 / 40)
  have hP_deriv : ∀ x, HasDerivAt P (rem x) x := fun x ↦ by
    have hs : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
    have hc : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    have hpoly1 := ((((hc.fun_pow 2).const_mul (13 / 20)).fun_add
      ((hc.fun_pow 3).const_mul (41 / 60))).fun_sub
      ((hc.fun_pow 4).const_mul (2 / 5))).fun_sub ((hc.fun_pow 5).const_mul (13 / 25))
    have hinner := (((((hasDerivAt_const x (-1 / 5 : ℝ)).fun_sub
      (hc.const_mul (3 / 40))).fun_add ((hc.fun_pow 2).const_mul (3 / 5))).fun_add
      ((hc.fun_pow 3).const_mul (37 / 60))).fun_sub ((hc.fun_pow 5).const_mul (4 / 15)))
    refine (hpoly1.fun_add (hs.fun_mul hinner)).congr_deriv ?_
    have hu0_quad : bbmCounterexampleU0 x + (1 / 2) * bbmCounterexampleU0 x ^ 2 =
        Real.cos x + (5 / 2) * Real.cos x ^ 2 - 2 * Real.cos x ^ 4 +
          Real.sin x * (2 * Real.cos x + 2 * Real.cos x ^ 2) := by
      rw [bbmCounterexampleU0, Real.sin_two_mul]
      linear_combination 2 * Real.cos x ^ 2 * Real.sin_sq_add_cos_sq x
    have hw0_eq : bbmCounterexampleW0 x =
        -(1 / 2) * Real.sin x + (2 / 5) * (2 * Real.cos x ^ 2 - 1) := by
      rw [bbmCounterexampleW0, Real.cos_two_mul]
    dsimp only [rem]
    rw [hu0_quad, hw0_eq]
    simp only [Nat.cast_ofNat]
    linear_combination
      (3 / 40 - (1 / 5) * Real.cos x - (17 / 20) * Real.cos x ^ 2 +
        (4 / 3) * Real.cos x ^ 4) * Real.sin_sq_add_cos_sq x
  have hu₀_cont : Continuous bbmCounterexampleU0 := contDiff_bbmCounterexampleU0.continuous
  have hprod_cont : Continuous (fun x ↦ bbmCounterexampleW0 x *
      (bbmCounterexampleU0 x + (1 / 2) * bbmCounterexampleU0 x ^ 2)) :=
    continuous_bbmCounterexampleW0.mul (hu₀_cont.add (continuous_const.mul (hu₀_cont.pow 2)))
  have hzero := intervalIntegral_eq_zero_of_hasDerivAt_periodic hP_deriv
    (hprod_cont.sub continuous_const) hP_per
  dsimp only [rem] at hzero
  rw [intervalIntegral.integral_sub (hprod_cont.intervalIntegrable 0 _) intervalIntegrable_const,
    intervalIntegral.integral_const] at hzero
  simp only [sub_zero, smul_eq_mul] at hzero
  linarith

/-- Non-conservation of the displayed functional `bbmDisplayedFunctional` (`main.tex:448`): there
exists a global `C^∞` `2π`-periodic solution `u` of `IsBBMSol 1 Set.univ u` and a positive time
`t > 0` at which `bbmDisplayedFunctional 1 (2 * π) (u t) ≠ bbmDisplayedFunctional 1 (2 * π) (u 0)`.
-/
theorem bbmDisplayedFunctional_not_conserved :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Periodic (u t) (2 * Real.pi)) ∧
      IsBBMSol 1 Set.univ u ∧
      ∃ t > 0,
        bbmDisplayedFunctional 1 (2 * Real.pi) (u t) ≠
          bbmDisplayedFunctional 1 (2 * Real.pi) (u 0) := by
  let F : ℝ → ℝ := fun y ↦ y + (1 / 2) * y ^ 2
  have hF_cd : ContDiff ℝ ∞ F := contDiff_id.add (contDiff_const.mul (contDiff_id.pow 2))
  obtain ⟨u, hu_cd, hu_per, hu_ic, hu_pde⟩ :=
    exists_global_helmholtz_evolution one_pos Real.two_pi_pos contDiff_bbmCounterexampleU0
      periodic_bbmCounterexampleU0 hF_cd
  have hsol : IsBBMSol 1 Set.univ u := isBBMSol_of_helmholtz_evolution hu_cd hu_pde
  refine ⟨u, hu_cd, hu_per, hsol, ?_⟩
  have hu3 : ContDiffOn ℝ 3 (Function.uncurry u) (Set.univ ×ˢ Set.univ) :=
    (hu_cd.of_le (by simp)).contDiffOn
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.univ) :=
    (hu_cd.of_le (by simp)).contDiffOn
  have hI_deriv : HasDerivAt (fun s ↦ bbmInvariant 1 (2 * Real.pi) (u s)) 0 0 :=
    hasDerivAt_bbmInvariant_zero one_ne_zero isOpen_univ Real.two_pi_pos.ne' hu3 hu_per hsol
      (Set.mem_univ 0)
  have hM2_deriv : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), u s x ^ 2)
      (2 * ∫ x in (0 : ℝ)..(2 * Real.pi), bbmCounterexampleU0 x * deriv (fun s ↦ u s x) 0) 0 := by
    have hd := hasDerivAt_intervalIntegral_of_contDiffOn_prod isOpen_univ (hu1.pow 2)
      (T := 2 * Real.pi) (Set.mem_univ 0) (G_t := fun x ↦ 2 * (u 0 x * deriv (fun s ↦ u s x) 0))
      fun x ↦ by
        have hut : HasDerivAt (fun s ↦ u s x) (deriv (fun s ↦ u s x) 0) 0 := by
          simpa only [iteratedDeriv_zero] using
            hasDerivAt_iteratedDeriv_snd_of_contDiffOn (m := 0) isOpen_univ hu1 (Set.mem_univ 0) x
        exact (hut.fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
    refine hd.congr_deriv ?_
    rw [intervalIntegral.integral_const_mul]
    exact congrArg (2 * ·) (intervalIntegral.integral_congr fun x _ ↦ by rw [hu_ic x])
  obtain ⟨hg₀_cd, hg₀_per, hg₀_eq, hevol₀⟩ :=
    (bbm_iff_nonlocal isOpen_univ Real.two_pi_pos.ne' hu3 hu_per).mp hsol 0 (Set.mem_univ 0)
  have hJ : ∫ x in (0 : ℝ)..(2 * Real.pi), bbmCounterexampleU0 x * deriv (fun s ↦ u s x) 0 =
      -(3 / 20) * Real.pi := by
    rw [bbm_counterexample_ibp hg₀_cd hg₀_per (fun x ↦ by rw [← hu_ic x]; exact hg₀_eq x) hevol₀,
      bbm_counterexample_trig_integral]
  have hΦ_eq : (fun s ↦ bbmDisplayedFunctional 1 (2 * Real.pi) (u s)) =
      fun s ↦ bbmInvariant 1 (2 * Real.pi) (u s) -
        (2 / (3 * 1)) * ∫ x in (0 : ℝ)..(2 * Real.pi), u s x ^ 2 := by
    ext s
    have hus_cont : Continuous (u s) := (contDiff_slice_one hu1 (Set.mem_univ s)).continuous
    exact bbmDisplayedFunctional_eq_bbmInvariant_sub 1 (2 * Real.pi) hus_cont
  have hΦ_deriv : HasDerivAt (fun s ↦ bbmDisplayedFunctional 1 (2 * Real.pi) (u s))
      ((1 / 5) * Real.pi) 0 := by
    rw [hΦ_eq]
    refine (hI_deriv.fun_sub (hM2_deriv.const_mul (2 / (3 * 1)))).congr_deriv ?_
    rw [hJ]
    ring
  have hd₀_ne : (1 / 5 : ℝ) * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  exact exists_pos_ne_of_hasDerivAt_ne_zero hΦ_deriv hd₀_ne

/-! ### Section 3.2: Regularized long wave equation (`main.tex:451–476`) -/

/-- The high-order conserved functional
`∫_0^T ((1 / (p + 2)) u^{p + 2} + ((p + 1) / 2) u^2) dx` of the periodic regularized long wave
equation `\eqref{eq2.4}` (`main.tex:473`). -/
def rlwInvariant (p : ℕ) (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, ((1 / ((p : ℝ) + 2)) * v x ^ (p + 2) + (((p : ℝ) + 1) / 2) * v x ^ 2)

/-- Definitional unfolding of `rlwInvariant`. -/
theorem rlwInvariant_def (p : ℕ) (T : ℝ) (v : ℝ → ℝ) :
    rlwInvariant p T v =
      ∫ x in (0 : ℝ)..T, ((1 / ((p : ℝ) + 2)) * v x ^ (p + 2) + (((p : ℝ) + 1) / 2) * v x ^ 2) := by
  rw [rlwInvariant]

/-- Time-derivative form of RLW high-order conservation (`main.tex:462–475`): for `0 < μ`, `p : ℕ`,
`T ≠ 0`, and any `C³` `T`-periodic solution `u` of `IsRLWSol μ p I u` on an open set `I`, the map
`s ↦ rlwInvariant p T (u s)` has derivative `0` at every `t ∈ I`. -/
theorem hasDerivAt_rlwInvariant_zero {μ : ℝ} (hμ : 0 < μ) (p : ℕ) {I : Set ℝ} (hI : IsOpen I)
    {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsRLWSol μ p I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ rlwInvariant p T (u s)) 0 t := by
  obtain ⟨hg_cd, hg_per, hg_eq, hevol⟩ := (rlw_iff_nonlocal hμ p hI hT hu hper).mp hsol t ht
  have hskew := intervalIntegral_deriv_mul_helmholtz_eq_zero (μ := μ) (T := T) hg_cd hg_per
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hα : (1 / ((p : ℝ) + 1)) ≠ 0 := one_div_ne_zero hp1
  have hc₂ : 2 * (((p : ℝ) + 1) / 2) = (1 / ((p : ℝ) + 1))⁻¹ := by field_simp [hp1]
  have hd := hasDerivAt_nonlocal_power_invariant_zero hI hα hc₂ p (hu.of_le (by norm_num)) ht
    (hg_cd.of_le (by norm_num)) hskew hg_eq hevol
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (rlwInvariant_def p T (u s)).symm)

/-- Conservation of `rlwInvariant` (`main.tex:462–475`): for `0 < μ`, `p : ℕ`, and `T ≠ 0`,
`rlwInvariant` is constant in time along every `C³` `T`-periodic solution of `IsRLWSol μ p I u` on
a preconnected open time domain `I`. -/
theorem rlwInvariant_conserved {μ : ℝ} (hμ : 0 < μ) (p : ℕ) {I : Set ℝ} (hI : IsOpen I)
    (hI_conn : IsPreconnected I) {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsRLWSol μ p I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    rlwInvariant p T (u t₁) = rlwInvariant p T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun _ ht ↦ hasDerivAt_rlwInvariant_zero hμ p hI hT hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- Global smooth spatially non-constant `2π`-periodic solution witness for the regularized long
wave equation `IsRLWSol μ p Set.univ u` (`\eqref{eq2.4}`, `main.tex:454`) for every `0 < μ` and
`p : ℕ`, starting from `u(0, x) = cos x`. -/
theorem exists_nontrivial_periodic_rlwSol {μ : ℝ} (hμ : 0 < μ) (p : ℕ) :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Periodic (u t) (2 * Real.pi)) ∧
      (∀ x, u 0 x = Real.cos x) ∧
      IsRLWSol μ p Set.univ u ∧
      u 0 0 ≠ u 0 Real.pi := by
  let F : ℝ → ℝ := fun y ↦ y + (1 / ((p : ℝ) + 1)) * y ^ (p + 1)
  have hF : ContDiff ℝ ∞ F := contDiff_id.add (contDiff_const.mul (contDiff_id.pow (p + 1)))
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨u, hu_cd, hu_per, hu_ic, hu_pde⟩ :=
    exists_global_helmholtz_evolution hμ Real.two_pi_pos Real.contDiff_cos Real.cos_periodic hF
  refine ⟨u, hu_cd, hu_per, hu_ic, ?_, cos_ic_nonconst hu_ic⟩
  rw [isRLWSol_def]
  intro t _ x
  have h := hu_pde t x
  dsimp only [F] at h
  rw [deriv_linear_add_pow_comp hu_cd (1 / ((p : ℝ) + 1)) p t x, one_div_mul_cancel hp1,
    one_mul] at h
  linarith

/-! ### Section 3.3: Rosenau equation (`main.tex:478–502`) -/

/-- The conserved third-order invariant `∫_0^T ((1 / 3) u^3 + u^2) dx` of the periodic Rosenau
equation `\eqref{eq2.7}` (`main.tex:500`). -/
def rosenauInvariant (T : ℝ) (v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, ((1 / 3) * v x ^ 3 + v x ^ 2)

/-- Definitional unfolding of `rosenauInvariant`. -/
theorem rosenauInvariant_def (T : ℝ) (v : ℝ → ℝ) :
    rosenauInvariant T v = ∫ x in (0 : ℝ)..T, ((1 / 3) * v x ^ 3 + v x ^ 2) := by
  rw [rosenauInvariant]

/-- Time-derivative form of Rosenau third-order conservation (`main.tex:483–501`): for `T ≠ 0` and
any `C⁵` `T`-periodic solution `u` of `IsRosenauSol I u` on an open set `I`, the map
`s ↦ rosenauInvariant T (u s)` has derivative `0` at every `t ∈ I`. -/
theorem hasDerivAt_rosenauInvariant_zero {I : Set ℝ} (hI : IsOpen I) {T : ℝ} (hT : T ≠ 0)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 5 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsRosenauSol I u) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ rosenauInvariant T (u s)) 0 t := by
  obtain ⟨hg_cd, hg_per, hg_eq, hevol⟩ := (rosenau_iff_nonlocal hI hT hu hper).mp hsol t ht
  have hskew := intervalIntegral_deriv_mul_biharmonic_eq_zero (T := T) hg_cd hg_per
  have hα : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hc₂ : 2 * (1 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
  have hd := hasDerivAt_nonlocal_power_invariant_zero hI hα hc₂ 1 (hu.of_le (by norm_num)) ht
    (hg_cd.of_le (by norm_num)) hskew hg_eq hevol
  exact hd.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp only; rw [rosenauInvariant_def]; norm_num)

/-- Conservation of `rosenauInvariant` (`main.tex:483–501`): for `T ≠ 0`, `rosenauInvariant` is
constant in time along every `C⁵` `T`-periodic solution of `IsRosenauSol I u` on a preconnected open
time domain `I`. -/
theorem rosenauInvariant_conserved {I : Set ℝ} (hI : IsOpen I) (hI_conn : IsPreconnected I)
    {T : ℝ} (hT : T ≠ 0) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 5 (Function.uncurry u) (I ×ˢ Set.univ))
    (hper : ∀ t, Periodic (u t) T) (hsol : IsRosenauSol I u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    rosenauInvariant T (u t₁) = rosenauInvariant T (u t₂) :=
  eq_on_of_isPreconnected_hasDerivAt_zero hI_conn
    (fun _ ht ↦ hasDerivAt_rosenauInvariant_zero hI hT hu hper hsol ht) t₁ ht₁ t₂ ht₂

/-- Global smooth spatially non-constant `2π`-periodic solution witness for the Rosenau equation
`IsRosenauSol Set.univ u` (`\eqref{eq2.7}`, `main.tex:481`) starting from `u(0, x) = cos x`. -/
theorem exists_nontrivial_periodic_rosenauSol :
    ∃ u : ℝ → ℝ → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u) ∧
      (∀ t, Periodic (u t) (2 * Real.pi)) ∧
      (∀ x, u 0 x = Real.cos x) ∧
      IsRosenauSol Set.univ u ∧
      u 0 0 ≠ u 0 Real.pi := by
  let F : ℝ → ℝ := fun y ↦ y + (1 / 2) * y ^ 2
  have hF : ContDiff ℝ ∞ F := contDiff_id.add (contDiff_const.mul (contDiff_id.pow 2))
  obtain ⟨u, hu_cd, hu_per, hu_ic, hu_pde⟩ :=
    exists_global_biharmonic_evolution Real.two_pi_pos Real.contDiff_cos Real.cos_periodic hF
  refine ⟨u, hu_cd, hu_per, hu_ic, ?_, cos_ic_nonconst hu_ic⟩
  rw [isRosenauSol_def]
  intro t _ x
  have h := hu_pde t x
  dsimp only [F] at h
  rw [deriv_linear_add_pow_comp hu_cd (1 / 2) 1 t x] at h
  norm_num at h
  linarith

end Papers.arxiv_2301_00990

end
