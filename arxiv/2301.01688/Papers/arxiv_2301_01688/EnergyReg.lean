module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iasson Karafyllis, Filippos Vokos, and Miroslav Krstic, "Feedback Stabilization of Tank-Liquid
System with Robustness to Surface Tension", arXiv:2301.01688 (2023-01-04),
https://arxiv.org/abs/2301.01688v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_01688.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Energy Continuity, Interior Regularity, and Uniform Truncation Bounds

Boundary-continuous partial derivatives, continuity of the energy functionals `E`, `W`, and the
Control Lyapunov Functional `V` on `[0, ∞)`, interior higher regularity with Schwarz symmetry,
uniform `L^∞` estimates on `h_{xx}` on compact time intervals in `(0, ∞)` via the stress-flux
quantity `Ψ`, interior integrability, and uniform truncation-convergence helpers.

## Main declarations

* `Papers.arxiv_2301_01688.TankParameters.hasDerivAt_integral_h_eq_zero_of_pde`
* `Papers.arxiv_2301_01688.TankParameters.integral_h_eq_initial_of_pde`
* `Papers.arxiv_2301_01688.TankParameters.hasDerivAt_integral_h_eq_zero`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution.hasDerivAt_integral_h_eq_zero`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution.continuousOn_energyE`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution.continuousOn_energyW`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution.continuousOn_lyapV`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution`
  `.intervalIntegrable_h_mul_deriv_v_sq`
* `Papers.arxiv_2301_01688.TankParameters.IsTankClassicalSolution`
  `.intervalIntegrable_iteratedDeriv_two_h_weighted`

## Source correspondence

* `main.tex`: mass conservation (`(7)`, `(9)` at lines 142–145)
  and regularity properties used in Lemma 2 and Theorem 1.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_01688

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Real Topology

namespace TankParameters

variable {P : TankParameters}

/-! ### 1. Boundary-Continuous Partial Derivatives and Continuity of `E`, `W`, `V` -/

private lemma uniqueDiffOn_base (P : TankParameters) :
    UniqueDiffOn ℝ (Ici (0 : ℝ) ×ˢ Icc 0 P.L) :=
  (uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Icc P.L_pos)

private lemma uniqueDiffOn_space (P : TankParameters) :
    UniqueDiffOn ℝ (Ioi (0 : ℝ) ×ˢ Icc 0 P.L) :=
  isOpen_Ioi.uniqueDiffOn.prod (uniqueDiffOn_Icc P.L_pos)

/-- Continuous time partial derivative `h_t` on `[0, ∞) × [0, L]` via `fderivWithin`. -/
def htCont (P : TankParameters) (h : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry h) (Ici 0 ×ˢ Icc 0 P.L) p (1, 0)

/-- Continuous spatial partial derivative `h_x` on `[0, ∞) × [0, L]` via `fderivWithin`. -/
def hxCont (P : TankParameters) (h : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry h) (Ici 0 ×ˢ Icc 0 P.L) p (0, 1)

/-- Continuous time partial derivative `v_t` on `(0, ∞) × [0, L]` via `fderivWithin`. -/
def vtCont (P : TankParameters) (v : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry v) (Ioi 0 ×ˢ Icc 0 P.L) p (1, 0)

/-- Continuous spatial partial derivative `v_x` on `(0, ∞) × [0, L]` via `fderivWithin`. -/
def vxCont (P : TankParameters) (v : ℝ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ (Function.uncurry v) (Ioi 0 ×ˢ Icc 0 P.L) p (0, 1)

/-- Joint continuity of `htCont P h` on `[0, ∞) × [0, L]`. -/
lemma continuousOn_htCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn (htCont P h) (Ici 0 ×ˢ Icc 0 P.L) :=
  (sol.h_contDiff_base.continuousOn_fderivWithin (uniqueDiffOn_base P) le_rfl).clm_apply
    continuousOn_const

/-- Joint continuity of `hxCont P h` on `[0, ∞) × [0, L]`. -/
lemma continuousOn_hxCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn (hxCont P h) (Ici 0 ×ˢ Icc 0 P.L) :=
  (sol.h_contDiff_base.continuousOn_fderivWithin (uniqueDiffOn_base P) le_rfl).clm_apply
    continuousOn_const

/-- Joint continuity of `vtCont P v` on `(0, ∞) × [0, L]`. -/
lemma continuousOn_vtCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn (vtCont P v) (Ioi 0 ×ˢ Icc 0 P.L) :=
  (sol.v_contDiff_space.continuousOn_fderivWithin (uniqueDiffOn_space P) le_rfl).clm_apply
    continuousOn_const

/-- Joint continuity of `vxCont P v` on `(0, ∞) × [0, L]`. -/
lemma continuousOn_vxCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn (vxCont P v) (Ioi 0 ×ˢ Icc 0 P.L) :=
  (sol.v_contDiff_space.continuousOn_fderivWithin (uniqueDiffOn_space P) le_rfl).clm_apply
    continuousOn_const

/-- Spatial derivative within `[0, L]` of `h t` equals `hxCont P h (t, x)` for all `t ≥ 0` and
`x ∈ [0, L]`. -/
lemma hasDerivWithinAt_h_space {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : t ∈ Ici 0)
    {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    HasDerivWithinAt (h t) (hxCont P h (t, x)) (Icc 0 P.L) x := by
  have hfd := (sol.h_contDiff_base.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) (0, 1) (Icc 0 P.L) x :=
    (hasDerivWithinAt_const x (Icc 0 P.L) t).prodMk (hasDerivWithinAt_id x (Icc 0 P.L))
  exact hfd.comp_hasDerivWithinAt x hline fun _ hy ↦ ⟨ht, hy⟩

/-- Pointwise agreement `deriv (h t) x = hxCont P h (t, x)` on the interior `(0, L)`. -/
lemma deriv_h_eq_hxCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : t ∈ Ici 0)
    {x : ℝ} (hx : x ∈ Ioo 0 P.L) :
    deriv (h t) x = hxCont P h (t, x) :=
  ((hasDerivWithinAt_h_space sol ht (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv

/-- Left boundary value `hxCont P h (t, 0) = 0` from the `90°` contact-angle condition. -/
lemma hxCont_zero_left {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : t ∈ Ici 0) :
    hxCont P h (t, 0) = 0 := by
  have hd := (hasDerivWithinAt_h_space sol ht (left_mem_Icc.2 P.L_pos.le)).derivWithin
    ((uniqueDiffOn_Icc P.L_pos) 0 (left_mem_Icc.2 P.L_pos.le))
  rw [← hd, sol.hx_bc_left t ht]

/-- Right boundary value `hxCont P h (t, P.L) = 0` from the `90°` contact-angle condition. -/
lemma hxCont_zero_right {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : t ∈ Ici 0) :
    hxCont P h (t, P.L) = 0 := by
  have hd := (hasDerivWithinAt_h_space sol ht (right_mem_Icc.2 P.L_pos.le)).derivWithin
    ((uniqueDiffOn_Icc P.L_pos) P.L (right_mem_Icc.2 P.L_pos.le))
  rw [← hd, sol.hx_bc_right t ht]

/-- Classical time derivative of `s ↦ h s x` equals `htCont P h (t, x)` for `t > 0` and
`x ∈ [0, L]`. -/
lemma hasDerivAt_h_time {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    HasDerivAt (fun s ↦ h s x) (htCont P h (t, x)) t := by
  have hfd :=
    (sol.h_contDiff_base.differentiableOn one_ne_zero (t, x) ⟨ht.le, hx⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, 0) (Ici 0) t :=
    (hasDerivWithinAt_id t (Ici 0)).prodMk (hasDerivWithinAt_const t (Ici 0) x)
  have hcomp : HasDerivWithinAt (Function.uncurry h ∘ fun s : ℝ ↦ (s, x))
      (htCont P h (t, x)) (Ici 0) t :=
    hfd.comp_hasDerivWithinAt t hline fun _ hs ↦ by exact ⟨hs, hx⟩
  exact hcomp.hasDerivAt (Ici_mem_nhds ht)

/-- Classical time derivative of `s ↦ v s x` equals `vtCont P v (t, x)` for `t > 0` and
`x ∈ [0, L]`. -/
lemma hasDerivAt_v_time {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    HasDerivAt (fun s ↦ v s x) (vtCont P v (t, x)) t := by
  have hfd := (sol.v_contDiff_space.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, x)) (1, 0) (Ioi 0) t :=
    (hasDerivWithinAt_id t (Ioi 0)).prodMk (hasDerivWithinAt_const t (Ioi 0) x)
  have hcomp : HasDerivWithinAt (Function.uncurry v ∘ fun s : ℝ ↦ (s, x))
      (vtCont P v (t, x)) (Ioi 0) t :=
    hfd.comp_hasDerivWithinAt t hline fun _ hs ↦ by exact ⟨hs, hx⟩
  exact hcomp.hasDerivAt (Ioi_mem_nhds ht)

private lemma hasDerivWithinAt_v_space {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Icc 0 P.L) :
    HasDerivWithinAt (v t) (vxCont P v (t, x)) (Icc 0 P.L) x := by
  have hfd := (sol.v_contDiff_space.differentiableOn one_ne_zero (t, x) ⟨ht, hx⟩).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun y : ℝ ↦ (t, y)) (0, 1) (Icc 0 P.L) x :=
    (hasDerivWithinAt_const x (Icc 0 P.L) t).prodMk (hasDerivWithinAt_id x (Icc 0 P.L))
  exact hfd.comp_hasDerivWithinAt x hline fun _ hy ↦ ⟨ht, hy⟩

/-- Pointwise agreement `deriv (v t) x = vxCont P v (t, x)` on `(0, L)` for `t > 0`. -/
lemma deriv_v_eq_vxCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Ioo 0 P.L) :
    deriv (v t) x = vxCont P v (t, x) :=
  ((hasDerivWithinAt_v_space sol ht (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).deriv

private lemma continuousOn_intervalIntegral_of_continuousOn (P : TankParameters) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (Ici 0 ×ˢ Icc 0 P.L)) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..P.L, F (t, x)) (Ici 0) := by
  intro t₀ ht₀
  have hcomp : IsCompact (Icc 0 (t₀ + 1) ×ˢ Icc 0 P.L) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    (hF.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
  have hnhds : Icc 0 (t₀ + 1) ∈ 𝓝[Ici 0] t₀ :=
    mem_nhdsWithin.2 ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, ht1.le⟩⟩
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max M 0) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hc : ContinuousOn (fun x ↦ F (t, x)) (Icc 0 P.L) :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩
    rw [uIoc_of_le P.L_pos.le]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hnhds] with t ht
    filter_upwards with x hx
    rw [uIoc_of_le P.L_pos.le] at hx
    exact (hM (t, x) ⟨ht, Ioc_subset_Icc_self hx⟩).trans (le_max_left M 0)
  · filter_upwards with x hx
    rw [uIoc_of_le P.L_pos.le] at hx
    have hcont : ContinuousOn (fun t ↦ F (t, x)) (Ici 0) :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, Ioc_subset_Icc_self hx⟩
    exact hcont t₀ ht₀

/-- **Mass conservation from `(7)` and `(9)` (`main.tex` lines 142–145)**: Any `(h, v)` satisfying
the classical regularity, mass PDE `(7)` (`h_t + (h v)_x = 0`), and no-slip wall conditions `(9)`
(`v(t, 0) = v(t, L) = 0`) satisfies `d/dt (∫₀ᴸ h(t, x) dx) = 0` for all `t > 0` (proved directly
without assuming `∫₀ᴸ h(t, x) dx ≡ m`). -/
theorem hasDerivAt_integral_h_eq_zero_of_pde (P : TankParameters)
    {h v : ℝ → ℝ → ℝ}
    (h_cd : ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Icc 0 P.L))
    (v_cont : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ Icc 0 P.L))
    (v_cd : ContDiffOn ℝ 1 (Function.uncurry v) (Ioi 0 ×ˢ Icc 0 P.L))
    (mass_pde : ∀ t > 0, ∀ x ∈ Icc 0 P.L,
      derivWithin (fun s ↦ h s x) (Ici 0) t +
        derivWithin (fun y ↦ h t y * v t y) (Icc 0 P.L) x = 0)
    (v_bc_left : ∀ t ∈ Ici 0, v t 0 = 0)
    (v_bc_right : ∀ t ∈ Ici 0, v t P.L = 0)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..P.L, h s x) 0 t := by
  let htF : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ (Function.uncurry h) (Ici 0 ×ˢ Icc 0 P.L) p (1, 0)
  let hxF : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ (Function.uncurry h) (Ici 0 ×ˢ Icc 0 P.L) p (0, 1)
  let vxF : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ (Function.uncurry v) (Ioi 0 ×ˢ Icc 0 P.L) p (0, 1)
  have h_htF_cont : ContinuousOn htF (Ici 0 ×ˢ Icc 0 P.L) :=
    (h_cd.continuousOn_fderivWithin (uniqueDiffOn_base P) le_rfl).clm_apply continuousOn_const
  have h_hxF_cont : ContinuousOn hxF (Ici 0 ×ˢ Icc 0 P.L) :=
    (h_cd.continuousOn_fderivWithin (uniqueDiffOn_base P) le_rfl).clm_apply continuousOn_const
  have h_vxF_cont : ContinuousOn vxF (Ioi 0 ×ˢ Icc 0 P.L) :=
    (v_cd.continuousOn_fderivWithin (uniqueDiffOn_space P) le_rfl).clm_apply continuousOn_const
  have h_time : ∀ {s : ℝ}, 0 < s → ∀ {x : ℝ}, x ∈ Icc 0 P.L →
      HasDerivAt (fun r ↦ h r x) (htF (s, x)) s := by
    intro s hs x hx
    have hfd := (h_cd.differentiableOn one_ne_zero (s, x) ⟨hs.le, hx⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun r : ℝ ↦ (r, x)) (1, 0) (Ici 0) s :=
      (hasDerivWithinAt_id s (Ici 0)).prodMk (hasDerivWithinAt_const s (Ici 0) x)
    have hcomp : HasDerivWithinAt (Function.uncurry h ∘ fun r : ℝ ↦ (r, x))
        (htF (s, x)) (Ici 0) s :=
      hfd.comp_hasDerivWithinAt s hline fun _ hr ↦ by exact ⟨hr, hx⟩
    exact hcomp.hasDerivAt (Ici_mem_nhds hs)
  have h_space : ∀ {s : ℝ}, s ∈ Ici 0 → ∀ {x : ℝ}, x ∈ Icc 0 P.L →
      HasDerivWithinAt (h s) (hxF (s, x)) (Icc 0 P.L) x := by
    intro s hs x hx
    have hfd := (h_cd.differentiableOn one_ne_zero (s, x) ⟨hs, hx⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun y : ℝ ↦ (s, y)) (0, 1) (Icc 0 P.L) x :=
      (hasDerivWithinAt_const x (Icc 0 P.L) s).prodMk (hasDerivWithinAt_id x (Icc 0 P.L))
    exact hfd.comp_hasDerivWithinAt x hline fun _ hy ↦ ⟨hs, hy⟩
  have v_space : ∀ {s : ℝ}, 0 < s → ∀ {x : ℝ}, x ∈ Icc 0 P.L →
      HasDerivWithinAt (v s) (vxF (s, x)) (Icc 0 P.L) x := by
    intro s hs x hx
    have hfd := (v_cd.differentiableOn one_ne_zero (s, x) ⟨hs, hx⟩).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun y : ℝ ↦ (s, y)) (0, 1) (Icc 0 P.L) x :=
      (hasDerivWithinAt_const x (Icc 0 P.L) s).prodMk (hasDerivWithinAt_id x (Icc 0 P.L))
    exact hfd.comp_hasDerivWithinAt x hline fun _ hy ↦ ⟨hs, hy⟩
  have hK_sub : Icc (t / 2) (t + 1) ×ˢ Icc 0 P.L ⊆ Ici 0 ×ˢ Icc 0 P.L :=
    prod_mono
      (fun s (hs : s ∈ Icc (t / 2) (t + 1)) ↦ show (0 : ℝ) ≤ s by linarith [hs.1, ht])
      Subset.rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h_htF_cont.mono hK_sub)
  have hnhds : Ioo (t / 2) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (half_lt_self ht) (lt_add_one t)
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (h s) (volume.restrict (Ι 0 P.L)) := by
    filter_upwards [Ici_mem_nhds ht] with s hs
    have hc : ContinuousOn (h s) (Icc 0 P.L) :=
      h_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨hs, hx⟩
    rw [uIoc_of_le P.L_pos.le]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (h t) volume 0 P.L :=
    (h_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨ht.le, hx⟩).intervalIntegrable_of_Icc P.L_pos.le
  have hF'_meas : AEStronglyMeasurable (fun x ↦ htF (t, x)) (volume.restrict (Ι 0 P.L)) := by
    have hc : ContinuousOn (fun x ↦ htF (t, x)) (Icc 0 P.L) :=
      h_htF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht.le, hx⟩
    rw [uIoc_of_le P.L_pos.le]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι 0 P.L → ∀ s ∈ Ioo (t / 2) (t + 1),
      ‖htF (s, x)‖ ≤ max M 0 := by
    filter_upwards with x hx s hs
    rw [uIoc_of_le P.L_pos.le] at hx
    exact (hM (s, x) ⟨Ioo_subset_Icc_self hs, Ioc_subset_Icc_self hx⟩).trans (le_max_left M 0)
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι 0 P.L → ∀ s ∈ Ioo (t / 2) (t + 1),
      HasDerivAt (fun r ↦ h r x) (htF (s, x)) s := by
    filter_upwards with x hx s hs
    rw [uIoc_of_le P.L_pos.le] at hx
    exact h_time (by linarith [hs.1, ht]) (Ioc_subset_Icc_self hx)
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := h) (F' := fun s x ↦ htF (s, x)) (x₀ := t) (s := Ioo (t / 2) (t + 1))
    (bound := fun _ ↦ max M 0) hnhds hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff).2
  have hprod_within : ∀ x ∈ Icc 0 P.L,
      HasDerivWithinAt (fun y ↦ h t y * v t y) (hxF (t, x) * v t x + h t x * vxF (t, x))
        (Icc 0 P.L) x :=
    fun x hx ↦ (h_space ht.le hx).fun_mul (v_space ht hx)
  have hht_eq : ∀ x ∈ Icc 0 P.L,
      htF (t, x) = -(hxF (t, x) * v t x + h t x * vxF (t, x)) := by
    intro x hx
    have hpde := mass_pde t ht x hx
    have hdt : derivWithin (fun s ↦ h s x) (Ici 0) t = htF (t, x) := by
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), (h_time ht hx).deriv]
    have hdx : derivWithin (fun y ↦ h t y * v t y) (Icc 0 P.L) x =
        hxF (t, x) * v t x + h t x * vxF (t, x) :=
      (hprod_within x hx).derivWithin (uniqueDiffOn_Icc P.L_pos x hx)
    linarith
  have hcont_hv : ContinuousOn (fun y ↦ h t y * v t y) (Icc 0 P.L) :=
    (h_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ ⟨ht.le, hy⟩).mul
      (v_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht.le, hy⟩)
  have hderiv_hv : ∀ x ∈ Ioo 0 P.L,
      HasDerivAt (fun y ↦ h t y * v t y) (hxF (t, x) * v t x + h t x * vxF (t, x)) x :=
    fun x hx ↦ (hprod_within x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hii_flux : IntervalIntegrable
      (fun y ↦ hxF (t, y) * v t y + h t y * vxF (t, y)) volume 0 P.L := by
    have hc1 : ContinuousOn (fun y ↦ hxF (t, y)) (Icc 0 P.L) :=
      h_hxF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht.le, hy⟩
    have hc2 : ContinuousOn (fun y ↦ v t y) (Icc 0 P.L) :=
      v_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht.le, hy⟩
    have hc3 : ContinuousOn (fun y ↦ h t y) (Icc 0 P.L) :=
      h_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨ht.le, hy⟩
    have hc4 : ContinuousOn (fun y ↦ vxF (t, y)) (Icc 0 P.L) :=
      h_vxF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht, hy⟩
    exact ((hc1.mul hc2).add (hc3.mul hc4)).intervalIntegrable_of_Icc P.L_pos.le
  have hint_flux :
      ∫ x in (0 : ℝ)..P.L, (hxF (t, x) * v t x + h t x * vxF (t, x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le P.L_pos.le hcont_hv hderiv_hv hii_flux,
      v_bc_right t ht.le, v_bc_left t ht.le]
    ring
  have hint_zero : ∫ x in (0 : ℝ)..P.L, htF (t, x) = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..P.L, htF (t, x) =
        ∫ x in (0 : ℝ)..P.L, -(hxF (t, x) * v t x + h t x * vxF (t, x)) :=
      intervalIntegral.integral_congr fun x hx ↦
        hht_eq x (uIcc_of_le P.L_pos.le ▸ hx)
    rw [hcongr, intervalIntegral.integral_neg, hint_flux, neg_zero]
  simpa only [hint_zero] using hd_int

/-- **Total liquid mass invariance from `(7)` and `(9)` (`main.tex` lines 142–145)**: Any `(h, v)`
satisfying the classical regularity, mass PDE `(7)`, and no-slip wall conditions `(9)` preserves
total mass `∫₀ᴸ h(t, x) dx = ∫₀ᴸ h(0, x) dx` for all `t ≥ 0`. -/
theorem integral_h_eq_initial_of_pde (P : TankParameters)
    {h v : ℝ → ℝ → ℝ}
    (h_cd : ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Icc 0 P.L))
    (v_cont : ContinuousOn (Function.uncurry v) (Ici 0 ×ˢ Icc 0 P.L))
    (v_cd : ContDiffOn ℝ 1 (Function.uncurry v) (Ioi 0 ×ˢ Icc 0 P.L))
    (mass_pde : ∀ t > 0, ∀ x ∈ Icc 0 P.L,
      derivWithin (fun s ↦ h s x) (Ici 0) t +
        derivWithin (fun y ↦ h t y * v t y) (Icc 0 P.L) x = 0)
    (v_bc_left : ∀ t ∈ Ici 0, v t 0 = 0)
    (v_bc_right : ∀ t ∈ Ici 0, v t P.L = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..P.L, h t x = ∫ x in (0 : ℝ)..P.L, h 0 x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  · let M : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..P.L, h s x
    have hM_cont : ContinuousOn M (Ici 0) :=
      continuousOn_intervalIntegral_of_continuousOn P h_cd.continuousOn
    have hM_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt M 0 s :=
      fun s hs ↦ P.hasDerivAt_integral_h_eq_zero_of_pde h_cd v_cont v_cd mass_pde
        v_bc_left v_bc_right hs
    have hM_const : ∀ s₁ ∈ Ioi (0 : ℝ), ∀ s₂ ∈ Ioi (0 : ℝ), M s₁ = M s₂ :=
      fun s₁ hs₁ s₂ hs₂ ↦ isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun s hs ↦ (hM_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hM_deriv s hs).deriv) hs₁ hs₂
    have htend0 : Tendsto M (𝓝[>] 0) (𝓝 (M 0)) :=
      (hM_cont 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htendt : Tendsto M (𝓝[>] 0) (𝓝 (M t)) :=
      tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ (hM_const s hs t ht_pos).symm)
    exact tendsto_nhds_unique htendt htend0

/-- **Mass conservation (`main.tex` lines 142–145)**: For every classical solution,
`d/dt (∫₀ᴸ h(t, x) dx) = 0` for all `t > 0` as a consequence of `(7)` and `(9)`. -/
theorem hasDerivAt_integral_h_eq_zero
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..P.L, h s x) 0 t :=
  P.hasDerivAt_integral_h_eq_zero_of_pde sol.h_contDiff_base sol.v_cont sol.v_contDiff_space
    sol.mass_pde sol.v_bc_left sol.v_bc_right ht

/-- Dot-notation wrapper on `IsTankClassicalSolution` for `hasDerivAt_integral_h_eq_zero`. -/
theorem IsTankClassicalSolution.hasDerivAt_integral_h_eq_zero
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..P.L, h s x) 0 t :=
  TankParameters.hasDerivAt_integral_h_eq_zero sol ht

/-- For any classical solution and `t > 0`, `x ↦ h(t, x) * vₓ(t, x)²` is interval integrable on
`[0, L]`. -/
theorem IsTankClassicalSolution.intervalIntegrable_h_mul_deriv_v_sq
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun x ↦ h t x * deriv (v t) x ^ 2) volume 0 P.L := by
  have hc_h : ContinuousOn (h t) (Icc 0 P.L) := (sol.h_slice_contDiffOn ht.le).continuousOn
  have hc_vx : ContinuousOn (fun x ↦ vxCont P v (t, x)) (Icc 0 P.L) :=
    (continuousOn_vxCont sol).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ ⟨ht, hx⟩
  have hii : IntervalIntegrable (fun x ↦ h t x * vxCont P v (t, x) ^ 2) volume 0 P.L :=
    (hc_h.mul (hc_vx.pow 2)).intervalIntegrable_of_Icc P.L_pos.le
  refine hii.congr_ae ?_
  change ∀ᵐ x ∂volume.restrict (Ι 0 P.L),
    h t x * vxCont P v (t, x) ^ 2 = h t x * deriv (v t) x ^ 2
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [Measure.ae_ne volume P.L] with x hne hx
  rw [uIoc_of_le P.L_pos.le] at hx
  rw [deriv_v_eq_vxCont sol ht ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩]

private lemma integral_surf_eq_hxCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : t ∈ Ici 0) :
    ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv (h t) x ^ 2) - 1) =
      ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + hxCont P h (t, x) ^ 2) - 1) := by
  rw [intervalIntegral.integral_of_le P.L_pos.le, intervalIntegral.integral_of_le P.L_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by rw [deriv_h_eq_hxCont sol ht hx]

private lemma continuousOn_integral_surf {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn
      (fun t ↦ ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + hxCont P h (t, x) ^ 2) - 1)) (Ici 0) :=
  continuousOn_intervalIntegral_of_continuousOn P
    ((Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.add ((continuousOn_hxCont sol).pow 2))).sub continuousOn_const)

private lemma continuousOn_integral_h_sub_hStar_sq {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..P.L, (h t x - P.hStar) ^ 2) (Ici 0) :=
  continuousOn_intervalIntegral_of_continuousOn P
    ((sol.h_contDiff_base.continuousOn.sub continuousOn_const).pow 2)

/-- The mechanical energy `t ↦ E(h[t], v[t])` is continuous on `[0, ∞)` along any classical
solution. -/
theorem IsTankClassicalSolution.continuousOn_energyE
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn (fun t ↦ P.energyE (h t) (v t)) (Ici 0) := by
  have h1 : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2) (Ici 0) :=
    continuousOn_intervalIntegral_of_continuousOn P
      (sol.h_contDiff_base.continuousOn.mul (sol.v_cont.pow 2))
  have hE : ContinuousOn (fun t ↦
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2) +
        (P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h t x - P.hStar) ^ 2) +
        P.σ * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + hxCont P h (t, x) ^ 2) - 1))) (Ici 0) :=
    ((continuousOn_const.mul h1).add
      (continuousOn_const.mul (continuousOn_integral_h_sub_hStar_sq sol))).add
      (continuousOn_const.mul (continuousOn_integral_surf sol))
  refine hE.congr fun t ht ↦ ?_
  rw [energyE_def, integral_surf_eq_hxCont sol ht]

/-- The modified energy `t ↦ W(h[t], v[t])` is continuous on `[0, ∞)` along any classical
solution. -/
theorem IsTankClassicalSolution.continuousOn_energyW
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn (fun t ↦ P.energyW (h t) (v t)) (Ici 0) := by
  have h1_eq : ∀ t ∈ Ici (0 : ℝ),
      ∫ x in (0 : ℝ)..P.L, (h t x)⁻¹ * (h t x * v t x + P.μ * deriv (h t) x) ^ 2 =
        ∫ x in (0 : ℝ)..P.L, (h t x)⁻¹ * (h t x * v t x + P.μ * hxCont P h (t, x)) ^ 2 := by
    intro t ht
    rw [intervalIntegral.integral_of_le P.L_pos.le, intervalIntegral.integral_of_le P.L_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [deriv_h_eq_hxCont sol ht hx]
  have h1 : ContinuousOn (fun t ↦
      ∫ x in (0 : ℝ)..P.L, (h t x)⁻¹ * (h t x * v t x + P.μ * hxCont P h (t, x)) ^ 2) (Ici 0) := by
    have hF1 : ContinuousOn
        (fun p : ℝ × ℝ ↦ (h p.1 p.2)⁻¹ * (h p.1 p.2 * v p.1 p.2 + P.μ * hxCont P h p) ^ 2)
        (Ici 0 ×ˢ Icc 0 P.L) := by
      have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ (Function.uncurry h p)⁻¹) (Ici 0 ×ˢ Icc 0 P.L) :=
        sol.h_contDiff_base.continuousOn.inv₀ fun p hp ↦ (sol.h_pos p.1 hp.1 p.2 hp.2).ne'
      exact hinv.mul (((sol.h_contDiff_base.continuousOn.mul sol.v_cont).add
        (continuousOn_const.mul (continuousOn_hxCont sol))).pow 2)
    exact continuousOn_intervalIntegral_of_continuousOn P hF1
  have hW : ContinuousOn (fun t ↦
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L,
          (h t x)⁻¹ * (h t x * v t x + P.μ * hxCont P h (t, x)) ^ 2) +
        (P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h t x - P.hStar) ^ 2) +
        P.σ * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + hxCont P h (t, x) ^ 2) - 1))) (Ici 0) :=
    ((continuousOn_const.mul h1).add
      (continuousOn_const.mul (continuousOn_integral_h_sub_hStar_sq sol))).add
      (continuousOn_const.mul (continuousOn_integral_surf sol))
  refine hW.congr fun t ht ↦ ?_
  rw [energyW_def, h1_eq t ht, integral_surf_eq_hxCont sol ht]

/-- The Control Lyapunov Functional `t ↦ V(ξ(t), w(t), h[t], v[t])` is continuous on `[0, ∞)`
along any classical solution. -/
theorem IsTankClassicalSolution.continuousOn_lyapV
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) (q k δ : ℝ) :
    ContinuousOn (fun t ↦ P.lyapV q k δ (ξ t) (w t) (h t) (v t)) (Ici 0) := by
  simp_rw [lyapV_def]
  exact (((continuousOn_const.mul sol.continuousOn_energyE).add sol.continuousOn_energyW).add
    (continuousOn_const.mul (sol.xi_contDiff.continuousOn.pow 2))).add
    (continuousOn_const.mul ((sol.w_contDiff.continuousOn.add
      (continuousOn_const.mul sol.xi_contDiff.continuousOn)).pow 2))

/-! ### 2. Interior Higher Regularity, Schwarz Symmetry, and Uniform `h_{xx}` Bound -/

private lemma h_contDiffAt_int {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    ContDiffAt ℝ 3 (Function.uncurry h) (t, x) :=
  sol.h_contDiff_int.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds ⟨ht, hx⟩)

/-- Spatial slice `h t` is `C³` on the open spatial interior `(0, L)` for `t > 0`. -/
lemma h_slice_contDiffOn_int {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 3 (h t) (Ioo 0 P.L) := by
  have hmap : ContDiff ℝ 3 (fun y : ℝ ↦ (t, y)) := by fun_prop
  exact sol.h_contDiff_int.comp hmap.contDiffOn fun y hy ↦ ⟨ht, hy⟩

private lemma fderiv_h_eq_htCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    fderiv ℝ (Function.uncurry h) (t, x) (1, 0) = deriv (fun s ↦ h s x) t := by
  have hfd := ((h_contDiffAt_int sol ht hx).differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasDerivAt (fun s ↦ h s x) (fderiv ℝ (Function.uncurry h) (t, x) (1, 0)) t := by
    simpa [Function.comp_def] using
      hfd.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  exact hd.deriv.symm

private lemma fderiv_h_eq_hxCont {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    fderiv ℝ (Function.uncurry h) (t, x) (0, 1) = deriv (h t) x := by
  have hfd := ((h_contDiffAt_int sol ht hx).differentiableAt (by norm_num)).hasFDerivAt
  have hd : HasDerivAt (h t) (fderiv ℝ (Function.uncurry h) (t, x) (0, 1)) x := by
    simpa [Function.comp_def] using
      hfd.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  exact hd.deriv.symm

/-- Joint `C²` regularity of `(t, x) ↦ deriv (h t) x` on `(0, ∞) × (0, L)`. -/
lemma contDiffOn_deriv_h_int {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ deriv (h p.1) p.2) (Ioi 0 ×ˢ Ioo 0 P.L) := by
  have hfd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (0, 1))
      (Ioi 0 ×ˢ Ioo 0 P.L) :=
    (sol.h_contDiff_int.fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioo) (m := 2)
      (by norm_num)).clm_apply contDiffOn_const
  exact hfd.congr fun p hp ↦ (fderiv_h_eq_hxCont sol hp.1 hp.2).symm

/-- Joint `C²` regularity of `(t, x) ↦ deriv (fun s ↦ h s x) t` on `(0, ∞) × (0, L)`. -/
lemma contDiffOn_ht_int {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ h s p.2) p.1) (Ioi 0 ×ˢ Ioo 0 P.L) := by
  have hfd : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (1, 0))
      (Ioi 0 ×ˢ Ioo 0 P.L) :=
    (sol.h_contDiff_int.fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioo) (m := 2)
      (by norm_num)).clm_apply contDiffOn_const
  exact hfd.congr fun p hp ↦ (fderiv_h_eq_htCont sol hp.1 hp.2).symm

private lemma contDiffOn_iteratedDeriv_two_h_int {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (h p.1) p.2) (Ioi 0 ×ˢ Ioo 0 P.L) := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Ioo 0 P.L) := isOpen_Ioi.prod isOpen_Ioo
  have hfd2 : ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (Function.uncurry h)) p (0, 1) (0, 1))
      (Ioi 0 ×ˢ Ioo 0 P.L) := by
    have h1 := sol.h_contDiff_int.fderiv_of_isOpen hU (m := 2) (by norm_num)
    have h2 := h1.fderiv_of_isOpen hU (m := 1) (by norm_num)
    exact (h2.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  refine hfd2.congr fun p hp ↦ ?_
  have hc2 : ContDiffAt ℝ 2 (Function.uncurry h) p :=
    (h_contDiffAt_int sol hp.1 hp.2).of_le (by norm_num)
  have hs : fderiv ℝ (fderiv ℝ (h p.1)) p.2 1 1 =
      fderiv ℝ (fderiv ℝ (Function.uncurry h)) p (0, 1) (0, 1) := by
    simpa [Function.uncurry] using TauCeti.fderiv_fderiv_slice_right_apply hc2 1 1
  have hid := TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv (h p.1) p.2 1 1
  simp only [mul_one, one_smul] at hid
  rw [← hid, hs]

private lemma continuousOn_iteratedDeriv_two_h_slice {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (iteratedDeriv 2 (h t)) (Ioo 0 P.L) := by
  have hc := (contDiffOn_iteratedDeriv_two_h_int sol).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht, hy⟩
  exact hc.congr fun y _ ↦ rfl

/-- Differentiability of `x ↦ iteratedDeriv 2 (h t) x` on `(0, L)` for `t > 0`. -/
lemma differentiableAt_iteratedDeriv_two_h {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    DifferentiableAt ℝ (iteratedDeriv 2 (h t)) x := by
  have hmap : ContDiff ℝ 1 (fun y : ℝ ↦ (t, y)) := by fun_prop
  have hcd0 : ContDiffOn ℝ 1 (fun y ↦ iteratedDeriv 2 (h t) y) (Ioo 0 P.L) :=
    ((contDiffOn_iteratedDeriv_two_h_int sol).comp hmap.contDiffOn
      fun y hy ↦ ⟨ht, hy⟩).congr fun _ _ ↦ rfl
  exact (hcd0.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)

/-- Differentiability of `x ↦ deriv (v t) x` on `(0, L)` for `t > 0`. -/
lemma differentiableAt_deriv_v {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    DifferentiableAt ℝ (deriv (v t)) x := by
  have hv_at : ContDiffAt ℝ 2 (v t) x :=
    (sol.v_slice_contDiff t ht).contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hfd : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (v t) y 1) x :=
    (hv_at.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have heq : (fun y ↦ fderiv ℝ (v t) y 1) = deriv (v t) := funext fun y ↦ fderiv_apply_one_eq_deriv
  rw [heq] at hfd
  exact hfd.differentiableAt one_ne_zero

/-- Schwarz symmetry `∂_t (h_x) = ∂_x (h_t)` on `(0, ∞) × (0, L)`. -/
lemma hasDerivAt_deriv_h_time {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    HasDerivAt (fun s ↦ deriv (h s) x) (deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) t := by
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Ioo 0 P.L) := isOpen_Ioi.prod isOpen_Ioo
  have hc3 := h_contDiffAt_int sol ht hx
  have hsymm := TauCeti.fderiv_fderiv_apply_comm hc3
    (by simp; norm_num : minSmoothness ℝ 2 ≤ 3) (0, 1) (1, 0)
  have hcd_hx : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (0, 1))
      (Ioi 0 ×ˢ Ioo 0 P.L) :=
    (sol.h_contDiff_int.fderiv_of_isOpen hU (m := 2) (by norm_num)).clm_apply contDiffOn_const
  have hcd_ht : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (1, 0))
      (Ioi 0 ×ˢ Ioo 0 P.L) :=
    (sol.h_contDiff_int.fderiv_of_isOpen hU (m := 2) (by norm_num)).clm_apply contDiffOn_const
  have hfd_t : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (0, 1))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (0, 1)) (t, x)) (t, x) :=
    ((hcd_hx.differentiableOn (by norm_num) (t, x) ⟨ht, hx⟩).differentiableAt
      (hU.mem_nhds ⟨ht, hx⟩)).hasFDerivAt
  have hfd_x : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (1, 0))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (1, 0)) (t, x)) (t, x) :=
    ((hcd_ht.differentiableOn (by norm_num) (t, x) ⟨ht, hx⟩).differentiableAt
      (hU.mem_nhds ⟨ht, hx⟩)).hasFDerivAt
  have hd_t : HasDerivAt (fun s ↦ fderiv ℝ (Function.uncurry h) (s, x) (0, 1))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (0, 1)) (t, x) (1, 0)) t := by
    simpa [Function.comp_def] using
      hfd_t.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  have hd_x : HasDerivAt (fun y ↦ fderiv ℝ (Function.uncurry h) (t, y) (1, 0))
      (fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry h) p (1, 0)) (t, x) (0, 1)) x := by
    simpa [Function.comp_def] using
      hfd_x.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
  have hev_t : (fun s ↦ fderiv ℝ (Function.uncurry h) (s, x) (0, 1)) =ᶠ[𝓝 t]
      fun s ↦ deriv (h s) x := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact fderiv_h_eq_hxCont sol hs hx
  have hev_x : (fun y ↦ fderiv ℝ (Function.uncurry h) (t, y) (1, 0)) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun s ↦ h s y) t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact fderiv_h_eq_htCont sol ht hy
  have hd_x' := hd_x.congr_of_eventuallyEq hev_x.symm
  rw [hsymm, ← hd_x'.deriv] at hd_t
  exact hd_t.congr_of_eventuallyEq hev_t.symm

/-- Interior mass-balance identity `h_t = -(h v)_x` on `(0, ∞) × (0, L)`. -/
lemma deriv_h_time_eq_neg_deriv_hv {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t y : ℝ} (ht : 0 < t) (hy : y ∈ Ioo 0 P.L) :
    deriv (fun s ↦ h s y) t = -deriv (fun z ↦ h t z * v t z) y := by
  have hpde := sol.mass_pde t ht y (Ioo_subset_Icc_self hy)
  have hdt : derivWithin (fun s ↦ h s y) (Ici 0) t = deriv (fun s ↦ h s y) t :=
    derivWithin_of_mem_nhds (Ici_mem_nhds ht)
  have hdx : derivWithin (fun z ↦ h t z * v t z) (Icc 0 P.L) y = deriv (fun z ↦ h t z * v t z) y :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  linarith [hpde, hdt, hdx]

/-- Product-rule expansion for `(h v)_t` on `(0, ∞) × (0, L)`. -/
lemma deriv_hv_time_eq {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    deriv (fun s ↦ h s x * v s x) t =
      deriv (fun s ↦ h s x) t * v t x + h t x * deriv (fun s ↦ v s x) t := by
  have h1 := hasDerivAt_h_time sol ht (Ioo_subset_Icc_self hx)
  have h2 := hasDerivAt_v_time sol ht (Ioo_subset_Icc_self hx)
  rw [h1.deriv, h2.deriv]
  exact (h1.fun_mul h2).deriv

/-- Spatial derivative of the convective and hydrostatic momentum flux `(h v² + ½ g h²)ₓ` on
`(0, ∞) × (0, L)`. -/
lemma deriv_mom_flux_space_eq {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    deriv (fun y ↦ h t y * v t y ^ 2 + (1 / 2 : ℝ) * P.g * h t y ^ 2) x =
      deriv (h t) x * v t x ^ 2 + 2 * h t x * v t x * deriv (v t) x +
        P.g * h t x * deriv (h t) x := by
  have hh_at : HasDerivAt (h t) (deriv (h t) x) x :=
    ((h_slice_contDiffOn_int sol ht).differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hv_at : HasDerivAt (v t) (deriv (v t) x) x :=
    ((sol.v_slice_contDiff t ht).differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hv2 : HasDerivAt (fun y ↦ v t y ^ 2) (2 * v t x * deriv (v t) x) x := by
    simpa [mul_assoc] using hv_at.fun_pow 2
  have hh2 : HasDerivAt (fun y ↦ h t y ^ 2) (2 * h t x * deriv (h t) x) x := by
    simpa [mul_assoc] using hh_at.fun_pow 2
  have hd := (hh_at.fun_mul hv2).fun_add (hh2.const_mul ((1 / 2 : ℝ) * P.g))
  rw [hd.deriv]
  ring

private def psi (P : TankParameters) (h v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  P.σ * (1 + deriv (h t) x ^ 2 + h t x * iteratedDeriv 2 (h t) x) /
    (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) + P.μ * h t x * deriv (v t) x

private def psiDeriv (P : TankParameters) (h v : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (htCont P h (t, x) * v t x + h t x * vtCont P v (t, x)) +
    (hxCont P h (t, x) * v t x ^ 2 + h t x * (2 * v t x * vxCont P v (t, x)) +
      P.g * h t x * hxCont P h (t, x)) - h t x * f t

private lemma continuousOn_psiDeriv {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) :
    ContinuousOn (fun p : ℝ × ℝ ↦ psiDeriv P h v f p.1 p.2) (Ioi 0 ×ˢ Icc 0 P.L) := by
  have hh : ContinuousOn (Function.uncurry h) (Ioi 0 ×ˢ Icc 0 P.L) :=
    sol.h_contDiff_base.continuousOn.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)
  have hv : ContinuousOn (Function.uncurry v) (Ioi 0 ×ˢ Icc 0 P.L) :=
    sol.v_cont.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)
  have hht : ContinuousOn (htCont P h) (Ioi 0 ×ˢ Icc 0 P.L) :=
    (continuousOn_htCont sol).mono (prod_mono Ioi_subset_Ici_self Subset.rfl)
  have hhx : ContinuousOn (hxCont P h) (Ioi 0 ×ˢ Icc 0 P.L) :=
    (continuousOn_hxCont sol).mono (prod_mono Ioi_subset_Ici_self Subset.rfl)
  have hvt := continuousOn_vtCont sol
  have hvx := continuousOn_vxCont sol
  have hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) (Ioi 0 ×ˢ Icc 0 P.L) :=
    sol.f_cont.comp continuous_fst.continuousOn fun p hp ↦ hp.1.le
  unfold psiDeriv
  exact (((hht.mul hv).add (hh.mul hvt)).add
    (((hhx.mul (hv.pow 2)).add (hh.mul ((continuousOn_const.mul hv).mul hvx))).add
      ((continuousOn_const.mul hh).mul hhx))).sub (hh.mul hf)

private lemma hasDerivAt_psi {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    HasDerivAt (psi P h v t) (psiDeriv P h v f t x) x := by
  have hh_at : HasDerivAt (h t) (deriv (h t) x) x :=
    ((h_slice_contDiffOn_int sol ht).differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx) |>.hasDerivAt
  have hdh_at : HasDerivAt (deriv (h t)) (iteratedDeriv 2 (h t) x) x := by
    have hmap : ContDiff ℝ 2 (fun y : ℝ ↦ (t, y)) := by fun_prop
    have hcd : ContDiffOn ℝ 2 (deriv (h t)) (Ioo 0 P.L) :=
      ((contDiffOn_deriv_h_int sol).comp hmap.contDiffOn
        fun y hy ↦ ⟨ht, hy⟩).congr fun _ _ ↦ rfl
    have ha := ((hcd.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    rwa [iteratedDeriv_succ, iteratedDeriv_one]
  have hdv_at : DifferentiableAt ℝ (deriv (v t)) x := differentiableAt_deriv_v sol ht hx
  have hd2h_at : DifferentiableAt ℝ (iteratedDeriv 2 (h t)) x :=
    differentiableAt_iteratedDeriv_two_h sol ht hx
  have hw_pos : ∀ y, 0 < 1 + deriv (h t) y ^ 2 := fun y ↦ by positivity
  have hw_at : HasDerivAt (fun y ↦ 1 + deriv (h t) y ^ 2)
      (2 * deriv (h t) x * iteratedDeriv 2 (h t) x) x := by
    simpa [mul_assoc] using (hdh_at.fun_pow 2).const_add 1
  let κ : ℝ → ℝ := fun y ↦ iteratedDeriv 2 (h t) y / (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ)
  have hκ_diff : DifferentiableAt ℝ κ x :=
    hd2h_at.div ((hw_at.rpow_const (Or.inl (hw_pos x).ne')).differentiableAt)
      (Real.rpow_pos_of_pos (hw_pos x) _).ne'
  have hκ_at : HasDerivAt κ (deriv κ x) x := hκ_diff.hasDerivAt
  have hpow_neg : HasDerivAt (fun y ↦ (1 + deriv (h t) y ^ 2) ^ (-(1 / 2 : ℝ)))
      (-(deriv (h t) x * κ x)) x := by
    have hrp := hw_at.rpow_const (Or.inl (hw_pos x).ne') (p := -(1 / 2 : ℝ))
    refine hrp.congr_deriv ?_
    have hpow_eq : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hpow_eq, Real.rpow_neg (hw_pos x).le]
    dsimp only [κ]
    ring
  have hsum_at : HasDerivAt
      (fun y ↦ (1 + deriv (h t) y ^ 2) ^ (-(1 / 2 : ℝ)) + h t y * κ y)
      (h t x * deriv κ x) x := by
    have hprod := hh_at.fun_mul hκ_at
    simpa [add_comm, add_left_comm, add_assoc] using hpow_neg.fun_add hprod
  have hsum_eq : (fun y ↦ (1 + deriv (h t) y ^ 2) ^ (-(1 / 2 : ℝ)) + h t y * κ y) =
      fun y ↦ (1 + deriv (h t) y ^ 2 + h t y * iteratedDeriv 2 (h t) y) /
        (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ) := by
    ext y
    have hy_pos := hw_pos y
    have hr1 : (1 + deriv (h t) y ^ 2) ^ (-(1 / 2 : ℝ)) =
        (1 + deriv (h t) y ^ 2) / (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ) := by
      have hadd := Real.rpow_add hy_pos (1 : ℝ) (-(3 / 2 : ℝ))
      rw [Real.rpow_one, Real.rpow_neg hy_pos.le] at hadd
      rw [show (1 : ℝ) + -(3 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num] at hadd
      rw [hadd, ← div_eq_mul_inv]
    dsimp only [κ]
    rw [hr1, mul_div_assoc', ← add_div]
  have hterm1 : HasDerivAt
      (fun y ↦ P.σ * (1 + deriv (h t) y ^ 2 + h t y * iteratedDeriv 2 (h t) y) /
        (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ))
      (P.σ * h t x * deriv κ x) x := by
    have hs := (hsum_at.congr_of_eventuallyEq
      (Eventually.of_forall (congrFun hsum_eq.symm))).const_mul P.σ
    refine hs.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring) |>.congr_deriv
      (by ring)
  have hterm2 : HasDerivAt (fun y ↦ P.μ * h t y * deriv (v t) y)
      (P.μ * deriv (fun y ↦ h t y * deriv (v t) y) x) x := by
    have hd_prod : DifferentiableAt ℝ (fun y ↦ h t y * deriv (v t) y) x :=
      hh_at.differentiableAt.mul hdv_at
    have hcm := (hd_prod.hasDerivAt).const_mul P.μ
    refine hcm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  have hpsi := hterm1.fun_add hterm2
  have hpde := sol.mom_pde t ht x hx
  have h_hv_t : deriv (fun s ↦ h s x * v s x) t =
      htCont P h (t, x) * v t x + h t x * vtCont P v (t, x) := by
    have h1 := hasDerivAt_h_time sol ht (Ioo_subset_Icc_self hx)
    have h2 := hasDerivAt_v_time sol ht (Ioo_subset_Icc_self hx)
    rw [deriv_hv_time_eq sol ht hx, h1.deriv, h2.deriv]
  have h_mom_x : deriv (fun y ↦ h t y * v t y ^ 2 + (1 / 2 : ℝ) * P.g * h t y ^ 2) x =
      hxCont P h (t, x) * v t x ^ 2 + h t x * (2 * v t x * vxCont P v (t, x)) +
        P.g * h t x * hxCont P h (t, x) := by
    rw [deriv_mom_flux_space_eq sol ht hx, deriv_h_eq_hxCont sol ht.le hx,
      deriv_v_eq_vxCont sol ht hx]
    ring
  refine hpsi.congr_deriv ?_
  change P.σ * h t x * deriv κ x + P.μ * deriv (fun y ↦ h t y * deriv (v t) y) x =
    psiDeriv P h v f t x
  dsimp only [psiDeriv]
  rw [← h_hv_t, ← h_mom_x]
  dsimp only [κ] at hpde ⊢
  linarith

private lemma exists_bound_psi {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    ∃ Mψ : ℝ, 0 ≤ Mψ ∧ ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 P.L, |psi P h v t x| ≤ Mψ := by
  have hcomp_t : IsCompact (Icc t₁ t₂) := isCompact_Icc
  have hcomp_K : IsCompact (Icc t₁ t₂ ×ˢ Icc 0 P.L) := isCompact_Icc.prod isCompact_Icc
  have hK_sub_oi : Icc t₁ t₂ ×ˢ Icc 0 P.L ⊆ Ioi 0 ×ˢ Icc 0 P.L :=
    prod_mono (fun t ht ↦ ht₁.trans_le ht.1) Subset.rfl
  have hmid : (P.L / 2) ∈ Ioo 0 P.L := ⟨by linarith [P.L_pos], by linarith [P.L_pos]⟩
  have hpsi_mid_cont : ContinuousOn (fun t ↦ psi P h v t (P.L / 2)) (Icc t₁ t₂) := by
    have hdh : ContinuousOn (fun t ↦ deriv (h t) (P.L / 2)) (Icc t₁ t₂) :=
      ((contDiffOn_deriv_h_int sol).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun t (ht : t ∈ Icc t₁ t₂) ↦ ⟨ht₁.trans_le ht.1, hmid⟩).congr fun _ _ ↦ rfl
    have hd2h : ContinuousOn (fun t ↦ iteratedDeriv 2 (h t) (P.L / 2)) (Icc t₁ t₂) :=
      ((contDiffOn_iteratedDeriv_two_h_int sol).continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun t (ht : t ∈ Icc t₁ t₂) ↦ ⟨ht₁.trans_le ht.1, hmid⟩).congr fun _ _ ↦ rfl
    have hdv : ContinuousOn (fun t ↦ deriv (v t) (P.L / 2)) (Icc t₁ t₂) := by
      have hc := (continuousOn_vxCont sol).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t (ht : t ∈ Icc t₁ t₂) ↦ ⟨ht₁.trans_le ht.1, Ioo_subset_Icc_self hmid⟩
      exact hc.congr fun t ht ↦ deriv_v_eq_vxCont sol (ht₁.trans_le ht.1) hmid
    have hh : ContinuousOn (fun t ↦ h t (P.L / 2)) (Icc t₁ t₂) :=
      sol.h_contDiff_base.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t (ht : t ∈ Icc t₁ t₂) ↦ ⟨(ht₁.trans_le ht.1).le, Ioo_subset_Icc_self hmid⟩
    have hden_cont : ContinuousOn (fun t ↦ (1 + deriv (h t) (P.L / 2) ^ 2) ^ (3 / 2 : ℝ))
        (Icc t₁ t₂) :=
      (continuousOn_const.add (hdh.pow 2)).rpow_const fun _ _ ↦ Or.inl (by dsimp; positivity)
    unfold psi
    exact ((continuousOn_const.mul ((continuousOn_const.add (hdh.pow 2)).add
      (hh.mul hd2h))).div hden_cont fun _ _ ↦
        (Real.rpow_pos_of_pos (by positivity) _).ne').add
      ((continuousOn_const.mul hh).mul hdv)
  obtain ⟨M0, hM0⟩ := hcomp_t.exists_bound_of_continuousOn hpsi_mid_cont
  obtain ⟨MR, hMR⟩ := hcomp_K.exists_bound_of_continuousOn
    ((continuousOn_psiDeriv sol).mono hK_sub_oi)
  have hL_nn : 0 ≤ P.L := P.L_pos.le
  refine ⟨max M0 0 + P.L * max MR 0, by positivity, fun t ht x hx ↦ ?_⟩
  have ht_pos : 0 < t := ht₁.trans_le ht.1
  have hdiff : ∀ y ∈ uIcc (P.L / 2) x, HasDerivAt (psi P h v t) (psiDeriv P h v f t y) y := by
    intro y hy
    rw [uIcc] at hy
    exact hasDerivAt_psi sol ht_pos
      ⟨lt_of_lt_of_le (lt_min hmid.1 hx.1) hy.1, lt_of_le_of_lt hy.2 (max_lt hmid.2 hx.2)⟩
  have hcontR : ContinuousOn (fun y ↦ psiDeriv P h v f t y) (uIcc (P.L / 2) x) :=
    (continuousOn_psiDeriv sol).comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy ↦ by
        rw [uIcc] at hy
        exact ⟨ht_pos, (le_min hmid.1.le hx.1.le).trans hy.1, hy.2.trans (max_le hmid.2.le hx.2.le)⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hcontR.intervalIntegrable
  have hsub_bd : |psi P h v t x - psi P h v t (P.L / 2)| ≤ P.L * max MR 0 := by
    rw [← hftc, ← Real.norm_eq_abs]
    have hnorm : ‖∫ y in (P.L / 2)..x, psiDeriv P h v f t y‖ ≤ max MR 0 * |x - P.L / 2| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      have hy' := uIoc_subset_uIcc hy
      rw [uIcc] at hy'
      have hyI : y ∈ Icc 0 P.L :=
        ⟨(le_min hmid.1.le hx.1.le).trans hy'.1, hy'.2.trans (max_le hmid.2.le hx.2.le)⟩
      exact (hMR (t, y) ⟨ht, hyI⟩).trans (le_max_left MR 0)
    have hdist : |x - P.L / 2| ≤ P.L := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, P.L_pos]
    calc ‖∫ y in (P.L / 2)..x, psiDeriv P h v f t y‖
        ≤ max MR 0 * |x - P.L / 2| := hnorm
      _ ≤ max MR 0 * P.L := by gcongr
      _ = P.L * max MR 0 := mul_comm _ _
  have h0_bd : |psi P h v t (P.L / 2)| ≤ max M0 0 := (hM0 t ht).trans (le_max_left M0 0)
  have htri := abs_add_le (psi P h v t x - psi P h v t (P.L / 2)) (psi P h v t (P.L / 2))
  simp only [sub_add_cancel] at htri
  linarith

/-- Uniform `L^∞` bound on `iteratedDeriv 2 (h t) x` on `[t₁, t₂] × (0, L)` for `0 < t₁`. -/
lemma exists_bound_iteratedDeriv_two {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ t ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 P.L, |iteratedDeriv 2 (h t) x| ≤ M2 := by
  obtain ⟨Mψ, hMψ_nn, hpsi_bd⟩ := exists_bound_psi sol ht₁
  have hcomp_K : IsCompact (Icc t₁ t₂ ×ˢ Icc 0 P.L) := isCompact_Icc.prod isCompact_Icc
  have hK_sub_oi : Icc t₁ t₂ ×ˢ Icc 0 P.L ⊆ Ioi 0 ×ˢ Icc 0 P.L :=
    prod_mono (fun t ht ↦ ht₁.trans_le ht.1) Subset.rfl
  have hK_sub_ci : Icc t₁ t₂ ×ˢ Icc 0 P.L ⊆ Ici 0 ×ˢ Icc 0 P.L :=
    prod_mono (fun t ht ↦ (ht₁.trans_le ht.1).le) Subset.rfl
  have hinv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (Function.uncurry h p)⁻¹)
      (Icc t₁ t₂ ×ˢ Icc 0 P.L) :=
    (sol.h_contDiff_base.continuousOn.mono hK_sub_ci).inv₀ fun p hp ↦
      (sol.h_pos p.1 (hK_sub_ci hp).1 p.2 (hK_sub_ci hp).2).ne'
  obtain ⟨Minv, hMinv⟩ := hcomp_K.exists_bound_of_continuousOn hinv_cont
  obtain ⟨Mh, hMh⟩ := hcomp_K.exists_bound_of_continuousOn
    (sol.h_contDiff_base.continuousOn.mono hK_sub_ci)
  obtain ⟨Mhx, hMhx⟩ := hcomp_K.exists_bound_of_continuousOn
    ((continuousOn_hxCont sol).mono hK_sub_ci)
  obtain ⟨Mvx, hMvx⟩ := hcomp_K.exists_bound_of_continuousOn
    ((continuousOn_vxCont sol).mono hK_sub_oi)
  let M1 := max Mh 0
  let M2_hx := max Mhx 0
  let M3_vx := max Mvx 0
  let Minv' := max Minv 0
  have hmu_nn : 0 ≤ P.μ := P.mu_pos.le
  have hsig_pos : 0 < P.σ := P.sigma_pos
  let M2 := Minv' * ((1 + M2_hx ^ 2) ^ (3 / 2 : ℝ) * (Mψ + P.μ * M1 * M3_vx) / P.σ +
    (1 + M2_hx ^ 2))
  refine ⟨M2, by positivity, fun t ht x hx ↦ ?_⟩
  have ht_pos : 0 < t := ht₁.trans_le ht.1
  have hxI : x ∈ Icc 0 P.L := Ioo_subset_Icc_self hx
  have h_pos_tx : 0 < h t x := sol.h_pos t ht_pos.le x hxI
  have hinv_bd : |(h t x)⁻¹| ≤ Minv' := (hMinv (t, x) ⟨ht, hxI⟩).trans (le_max_left Minv 0)
  have hh_bd : |h t x| ≤ M1 := (hMh (t, x) ⟨ht, hxI⟩).trans (le_max_left Mh 0)
  have hhx_bd : |deriv (h t) x| ≤ M2_hx := by
    rw [deriv_h_eq_hxCont sol ht_pos.le hx]
    exact (hMhx (t, x) ⟨ht, hxI⟩).trans (le_max_left Mhx 0)
  have hvx_bd : |deriv (v t) x| ≤ M3_vx := by
    rw [deriv_v_eq_vxCont sol ht_pos hx]
    exact (hMvx (t, x) ⟨ht, hxI⟩).trans (le_max_left Mvx 0)
  have hw_le : 1 + deriv (h t) x ^ 2 ≤ 1 + M2_hx ^ 2 := by
    have hsq : deriv (h t) x ^ 2 ≤ M2_hx ^ 2 := by
      rw [← sq_abs (deriv (h t) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hhx_bd 2
    linarith
  have hrp_le : (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) ≤ (1 + M2_hx ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hw_le (by norm_num)
  have hpsi_eq : iteratedDeriv 2 (h t) x = (h t x)⁻¹ *
      ((1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) * (psi P h v t x - P.μ * h t x * deriv (v t) x) /
        P.σ - (1 + deriv (h t) x ^ 2)) := by
    have hden_ne : (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    have hsig_ne : P.σ ≠ 0 := P.sigma_pos.ne'
    have hh_ne : h t x ≠ 0 := h_pos_tx.ne'
    dsimp only [psi]
    field_simp [hden_ne, hsig_ne, hh_ne]
    ring
  have hnum_bd : |psi P h v t x - P.μ * h t x * deriv (v t) x| ≤ Mψ + P.μ * M1 * M3_vx := by
    have h1 := hpsi_bd t ht x hx
    have h2 : |P.μ * h t x * deriv (v t) x| ≤ P.μ * M1 * M3_vx := by
      rw [abs_mul, abs_mul, abs_of_pos P.mu_pos]
      have hM1_nn : 0 ≤ M1 := le_max_right _ _
      have hM3_nn : 0 ≤ M3_vx := le_max_right _ _
      calc P.μ * |h t x| * |deriv (v t) x|
          ≤ P.μ * M1 * |deriv (v t) x| := by gcongr
        _ ≤ P.μ * M1 * M3_vx := by gcongr
    have htri := abs_sub (psi P h v t x) (P.μ * h t x * deriv (v t) x)
    linarith
  have hinner_bd : |(1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) *
      (psi P h v t x - P.μ * h t x * deriv (v t) x) / P.σ - (1 + deriv (h t) x ^ 2)| ≤
      (1 + M2_hx ^ 2) ^ (3 / 2 : ℝ) * (Mψ + P.μ * M1 * M3_vx) / P.σ + (1 + M2_hx ^ 2) := by
    have htri := abs_sub ((1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) *
      (psi P h v t x - P.μ * h t x * deriv (v t) x) / P.σ) (1 + deriv (h t) x ^ 2)
    have hA : |(1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) *
        (psi P h v t x - P.μ * h t x * deriv (v t) x) / P.σ| ≤
        (1 + M2_hx ^ 2) ^ (3 / 2 : ℝ) * (Mψ + P.μ * M1 * M3_vx) / P.σ := by
      rw [abs_div, abs_mul, abs_of_pos P.sigma_pos,
        abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      gcongr
    have hB : |1 + deriv (h t) x ^ 2| ≤ 1 + M2_hx ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact hw_le
    linarith
  rw [hpsi_eq, abs_mul]
  calc |(h t x)⁻¹| * |(1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) *
        (psi P h v t x - P.μ * h t x * deriv (v t) x) / P.σ - (1 + deriv (h t) x ^ 2)|
      ≤ Minv' * |(1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) *
          (psi P h v t x - P.μ * h t x * deriv (v t) x) / P.σ - (1 + deriv (h t) x ^ 2)| := by
        gcongr
    _ ≤ M2 := by
        dsimp only [M2]
        gcongr

/-- For any classical solution and `t > 0`, `x ↦ hₓₓ(t, x)² / (1 + hₓ(t, x)²)^{3/2}` is interval
integrable on `[0, L]`. -/
theorem IsTankClassicalSolution.intervalIntegrable_iteratedDeriv_two_h_weighted
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable
      (fun x ↦ iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ))
      volume 0 P.L := by
  obtain ⟨M2, hM2_nn, hM2⟩ := exists_bound_iteratedDeriv_two sol ht (t₂ := t)
  let g : ℝ → ℝ :=
    fun x ↦ iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)
  have hdh_cont : ContinuousOn (deriv (h t)) (Ioo 0 P.L) :=
    ((contDiffOn_deriv_h_int sol).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨ht, hx⟩).congr
      fun _ _ ↦ rfl
  have hd2h_cont := continuousOn_iteratedDeriv_two_h_slice sol ht
  have hden_cont : ContinuousOn (fun x ↦ (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) (Ioo 0 P.L) :=
    (continuousOn_const.add (hdh_cont.pow 2)).rpow_const fun _ _ ↦ Or.inl (by dsimp; positivity)
  have hg_cont : ContinuousOn g (Ioo 0 P.L) :=
    (hd2h_cont.pow 2).div hden_cont fun x _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hm : AEStronglyMeasurable g (volume.restrict (Ioo 0 P.L)) :=
    hg_cont.aestronglyMeasurable measurableSet_Ioo
  have hdom : IntegrableOn (fun _ : ℝ ↦ M2 ^ 2) (Ioo 0 P.L) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hg_int : IntegrableOn g (Ioo 0 P.L) volume := by
    refine Integrable.mono' hdom hm ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx
    have hbd := hM2 t ⟨le_rfl, le_rfl⟩ x hx
    have hsq : iteratedDeriv 2 (h t) x ^ 2 ≤ M2 ^ 2 := by
      rw [← sq_abs (iteratedDeriv 2 (h t) x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    have hden_ge : 1 ≤ (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.one_rpow (3 / 2 : ℝ)]
      exact Real.rpow_le_rpow zero_le_one (by linarith [sq_nonneg (deriv (h t) x)]) (by norm_num)
    have hnn : 0 ≤ g x := div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (div_le_self (sq_nonneg _) hden_ge).trans hsq
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le P.L_pos.le).2 hg_int

/-! ### 3. Truncation, Parametric Derivatives, and Uniform Convergence Helpers -/

/-- Left endpoint `aₙ = L / (n + 3)` of the `n`-th interior truncation interval. -/
def truncA (P : TankParameters) (n : ℕ) : ℝ := P.L / (n + 3 : ℝ)

/-- Right endpoint `bₙ = L (1 - 1 / (n + 3))` of the `n`-th interior truncation interval. -/
def truncB (P : TankParameters) (n : ℕ) : ℝ := P.L * (1 - 1 / (n + 3 : ℝ))

/-- Positivity of `P.truncA n`. -/
lemma truncA_pos (P : TankParameters) (n : ℕ) : 0 < truncA P n :=
  div_pos P.L_pos (by positivity)

/-- Ordering `P.truncA n < P.truncB n`. -/
lemma truncA_lt_truncB (P : TankParameters) (n : ℕ) : truncA P n < truncB P n := by
  have h1 : (1 : ℝ) / ((n : ℝ) + 3) < 1 - 1 / ((n : ℝ) + 3) := by
    have hp : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [lt_sub_iff_add_lt, ← two_mul, mul_one_div, div_lt_one hp]
    linarith
  have h2 := mul_lt_mul_of_pos_left h1 P.L_pos
  simpa only [truncA, truncB, mul_one_div] using h2

/-- Upper bound `P.truncB n < P.L`. -/
lemma truncB_lt_L (P : TankParameters) (n : ℕ) : truncB P n < P.L := by
  have h1 : 1 - 1 / ((n : ℝ) + 3) < 1 := by
    have : 0 < 1 / ((n : ℝ) + 3) := div_pos zero_lt_one (by positivity)
    linarith
  simpa only [truncB, mul_one] using mul_lt_mul_of_pos_left h1 P.L_pos

/-- Inclusion `[[truncA P n, truncB P n]] ⊆ (0, L)`. -/
lemma uIcc_trunc_subset_Ioo (P : TankParameters) (n : ℕ) :
    uIcc (truncA P n) (truncB P n) ⊆ Ioo 0 P.L := by
  rw [uIcc_of_le (truncA_lt_truncB P n).le]
  exact fun _ hx ↦ ⟨(truncA_pos P n).trans_le hx.1, hx.2.trans_lt (truncB_lt_L P n)⟩

private lemma L_sub_truncB (P : TankParameters) (n : ℕ) :
    P.L - truncB P n = truncA P n := by
  dsimp only [truncA, truncB]
  ring

private lemma tendsto_truncA (P : TankParameters) : Tendsto (truncA P) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hden

/-- Uniform convergence on `s` of truncated integrals `∫_{aₙ}^{bₙ} F(t, x) dx` to
`∫₀ᴸ F(t, x) dx` under a uniform `L^∞` bound on `s × (0, L)`. -/
lemma tendstoUniformlyOn_trunc_integral (P : TankParameters)
    {F : ℝ → ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hii : ∀ t ∈ s, IntervalIntegrable (F t) volume 0 P.L)
    (hbd : ∀ t ∈ s, ∀ x ∈ Ioo 0 P.L, |F t x| ≤ M) :
    TendstoUniformlyOn (fun n t ↦ ∫ x in truncA P n..truncB P n, F t x)
      (fun t ↦ ∫ x in (0 : ℝ)..P.L, F t x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htend : Tendsto (fun n ↦ 2 * M * truncA P n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_truncA P).const_mul (2 * M)
  filter_upwards [htend.eventually (Iio_mem_nhds hε)] with n hn t ht
  have ha_pos := truncA_pos P n
  have hab_lt := truncA_lt_truncB P n
  have hb_lt := truncB_lt_L P n
  have h0L := hii t ht
  have h0a : IntervalIntegrable (F t) volume 0 (truncA P n) :=
    h0L.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc.2 (Or.inl ⟨ha_pos.le, (hab_lt.le.trans hb_lt.le)⟩)))
  have haL : IntervalIntegrable (F t) volume (truncA P n) P.L :=
    h0L.mono_set (uIcc_subset_uIcc
      (mem_uIcc.2 (Or.inl ⟨ha_pos.le, (hab_lt.le.trans hb_lt.le)⟩)) right_mem_uIcc)
  have hab : IntervalIntegrable (F t) volume (truncA P n) (truncB P n) :=
    haL.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc.2 (Or.inl ⟨hab_lt.le, hb_lt.le⟩)))
  have hbL : IntervalIntegrable (F t) volume (truncB P n) P.L :=
    haL.mono_set (uIcc_subset_uIcc
      (mem_uIcc.2 (Or.inl ⟨hab_lt.le, hb_lt.le⟩)) right_mem_uIcc)
  have hsplit : ∫ x in (0 : ℝ)..P.L, F t x =
      (∫ x in (0 : ℝ)..truncA P n, F t x) +
        ((∫ x in truncA P n..truncB P n, F t x) + (∫ x in truncB P n..P.L, F t x)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hab hbL,
      intervalIntegral.integral_add_adjacent_intervals h0a haL]
  have hdiff : dist (∫ x in (0 : ℝ)..P.L, F t x) (∫ x in truncA P n..truncB P n, F t x) =
      ‖(∫ x in (0 : ℝ)..truncA P n, F t x) + (∫ x in truncB P n..P.L, F t x)‖ := by
    rw [Real.dist_eq, Real.norm_eq_abs, hsplit]
    congr 1
    ring
  have hleft : ‖∫ x in (0 : ℝ)..truncA P n, F t x‖ ≤ M * truncA P n := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := truncA P n)
      (C := M) (f := F t) fun x hx ↦ by
        rw [uIoc_of_le ha_pos.le] at hx
        exact hbd t ht x ⟨hx.1, hx.2.trans_lt (hab_lt.trans hb_lt)⟩
    rwa [sub_zero, abs_of_pos ha_pos] at hle
  have hright : ‖∫ x in truncB P n..P.L, F t x‖ ≤ M * truncA P n := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := truncB P n) (b := P.L)
      (C := M) (f := F t) (by
        filter_upwards [Measure.ae_ne volume P.L] with x hne hx
        rw [uIoc_of_le hb_lt.le] at hx
        exact hbd t ht x ⟨(ha_pos.trans hab_lt).trans hx.1, lt_of_le_of_ne hx.2 hne⟩)
    rwa [abs_of_pos (sub_pos.2 hb_lt), L_sub_truncB] at hle
  calc dist (∫ x in (0 : ℝ)..P.L, F t x) (∫ x in truncA P n..truncB P n, F t x)
      = ‖(∫ x in (0 : ℝ)..truncA P n, F t x) + (∫ x in truncB P n..P.L, F t x)‖ := hdiff
    _ ≤ ‖∫ x in (0 : ℝ)..truncA P n, F t x‖ + ‖∫ x in truncB P n..P.L, F t x‖ :=
        norm_add_le _ _
    _ ≤ M * truncA P n + M * truncA P n := add_le_add hleft hright
    _ = 2 * M * truncA P n := by ring
    _ < ε := hn

/-- Uniform convergence to `0` at the truncated endpoints `aₙ` and `bₙ` for a function continuous
on `[t₁, t₂] × [0, L]` that vanishes on the walls `x = 0` and `x = L`. -/
lemma tendstoUniformlyOn_bdy_zero (P : TankParameters)
    {g : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg_cont : ContinuousOn (Function.uncurry g) (Icc t₁ t₂ ×ˢ Icc 0 P.L))
    (hg0 : ∀ t ∈ Icc t₁ t₂, g t 0 = 0) (hgL : ∀ t ∈ Icc t₁ t₂, g t P.L = 0) :
    TendstoUniformlyOn (fun n t ↦ g t (truncA P n)) (fun _ ↦ 0) atTop (Icc t₁ t₂) ∧
      TendstoUniformlyOn (fun n t ↦ g t (truncB P n)) (fun _ ↦ 0) atTop (Icc t₁ t₂) := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, huc'⟩ := huc ε hε
    filter_upwards [(tendsto_truncA P).eventually (Iio_mem_nhds hδ)] with n hn t ht
    have ha_mem : (t, truncA P n) ∈ Icc t₁ t₂ ×ˢ Icc 0 P.L :=
      ⟨ht, (truncA_pos P n).le, ((truncA_lt_truncB P n).trans (truncB_lt_L P n)).le⟩
    have h0_mem : (t, (0 : ℝ)) ∈ Icc t₁ t₂ ×ˢ Icc 0 P.L := ⟨ht, left_mem_Icc.2 P.L_pos.le⟩
    have hdist : dist (t, (0 : ℝ)) (t, truncA P n) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, zero_sub,
        abs_neg, abs_of_pos (truncA_pos P n), max_eq_right (truncA_pos P n).le] using hn
    simpa only [Function.uncurry_apply_pair, hg0 t ht] using huc' (t, 0) h0_mem (t, truncA P n)
      ha_mem hdist
  · obtain ⟨δ, hδ, huc'⟩ := huc ε hε
    filter_upwards [(tendsto_truncA P).eventually (Iio_mem_nhds hδ)] with n hn t ht
    have hb_mem : (t, truncB P n) ∈ Icc t₁ t₂ ×ˢ Icc 0 P.L :=
      ⟨ht, ((truncA_pos P n).trans (truncA_lt_truncB P n)).le, (truncB_lt_L P n).le⟩
    have hL_mem : (t, P.L) ∈ Icc t₁ t₂ ×ˢ Icc 0 P.L := ⟨ht, right_mem_Icc.2 P.L_pos.le⟩
    have hdist : dist (t, P.L) (t, truncB P n) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        L_sub_truncB, abs_of_pos (truncA_pos P n), max_eq_right (truncA_pos P n).le] using hn
    simpa only [Function.uncurry_apply_pair, hgL t ht] using huc' (t, P.L) hL_mem (t, truncB P n)
      hb_mem hdist

/-- Product of a uniformly bounded family with a sequence converging uniformly to `0` on `s`
converges uniformly to `0` on `s`. -/
lemma tendstoUniformlyOn_mul_zero {c b : ℕ → ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hc : ∀ n, ∀ t ∈ s, |c n t| ≤ M)
    (hb : TendstoUniformlyOn b (fun _ ↦ 0) atTop s) :
    TendstoUniformlyOn (fun n t ↦ c n t * b n t) (fun _ ↦ 0) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hb ⊢
  intro ε hε
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  filter_upwards [hb (ε / K) (div_pos hε hK)] with n hn t ht
  have hbn := hn t ht
  rw [dist_zero_left, Real.norm_eq_abs] at hbn ⊢
  rw [abs_mul]
  have hct : |c n t| ≤ K := (hc n t ht).trans (by dsimp only [K]; linarith [le_max_left M 0])
  calc |c n t| * |b n t|
      ≤ K * |b n t| := mul_le_mul_of_nonneg_right hct (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hbn hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Multiplying a uniformly convergent sequence of functions on `s` by a bounded function `c`
preserves uniform convergence on `s`. -/
lemma tendstoUniformlyOn_bounded_mul {c : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
    {s : Set ℝ} {M : ℝ} (hc : ∀ t ∈ s, |c t| ≤ M)
    (hF : TendstoUniformlyOn F G atTop s) :
    TendstoUniformlyOn (fun n t ↦ c t * F n t) (fun t ↦ c t * G t) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  let K : ℝ := max M 0 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  filter_upwards [hF (ε / K) (div_pos hε hK)] with n hn t ht
  have hfn := hn t ht
  rw [Real.dist_eq] at hfn ⊢
  rw [← mul_sub, abs_mul]
  have hct : |c t| ≤ K := (hc t ht).trans (by dsimp only [K]; linarith [le_max_left M 0])
  calc |c t| * |G t - F n t|
      ≤ K * |G t - F n t| := mul_le_mul_of_nonneg_right hct (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hfn hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Differentiation under a `C¹` parametric interval integral with explicit derivative `G'`. -/
lemma hasDerivAt_intervalIntegral_of_contDiffOn_eq {G : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) {t₀ a b : ℝ}
    (hsub : {t₀} ×ˢ uIcc a b ⊆ U) {G' : ℝ → ℝ}
    (hG' : ∀ x ∈ uIcc a b, HasDerivAt (fun s ↦ G (s, x)) (G' x) t₀) :
    IntervalIntegrable G' volume a b ∧
      HasDerivAt (fun s ↦ ∫ x in a..b, G (s, x)) (∫ x in a..b, G' x) t₀ := by
  obtain ⟨hii, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub
  have heq : ∀ x ∈ uIcc a b, fderiv ℝ G (t₀, x) (1, 0) = G' x := by
    intro x hx
    have hGx := ((hG.differentiableOn one_ne_zero (t₀, x) (hsub ⟨rfl, hx⟩)).differentiableAt
      (hU.mem_nhds (hsub ⟨rfl, hx⟩))).hasFDerivAt
    have h1 : HasDerivAt (fun s ↦ G (s, x)) (fderiv ℝ G (t₀, x) (1, 0)) t₀ := by
      simpa [Function.comp_def] using
        hGx.comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ x))
    exact h1.unique (hG' x hx)
  refine ⟨hii.congr_ae ?_, hd.congr_deriv (intervalIntegral.integral_congr heq)⟩
  change ∀ᵐ x ∂volume.restrict (Ι a b), fderiv ℝ G (t₀, x) (1, 0) = G' x
  rw [ae_restrict_iff' measurableSet_uIoc]
  exact Eventually.of_forall fun x hx ↦ heq x (uIoc_subset_uIcc hx)

/-- Interior spatial derivatives of the capillary slope `h_x / √(1 + h_x²)` and `h_t` on
`(0, ∞) × (0, L)`. -/
lemma hasDerivAt_sigma_u_and_ht {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo 0 P.L) :
    HasDerivAt (fun y ↦ deriv (h t) y / Real.sqrt (1 + deriv (h t) y ^ 2))
        (iteratedDeriv 2 (h t) x / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) x ∧
      DifferentiableAt ℝ
        (fun y ↦ iteratedDeriv 2 (h t) y / (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ)) x ∧
      HasDerivAt (fun y ↦ deriv (fun s ↦ h s y) t)
        (deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) x := by
  have hdh_at : HasDerivAt (deriv (h t)) (iteratedDeriv 2 (h t) x) x := by
    have hmap : ContDiff ℝ 2 (fun y : ℝ ↦ (t, y)) := by fun_prop
    have hcd : ContDiffOn ℝ 2 (deriv (h t)) (Ioo 0 P.L) :=
      ((contDiffOn_deriv_h_int sol).comp hmap.contDiffOn
        fun y hy ↦ ⟨ht, hy⟩).congr fun _ _ ↦ rfl
    have ha := ((hcd.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
    rwa [iteratedDeriv_succ, iteratedDeriv_one]
  have hd2h_at := differentiableAt_iteratedDeriv_two_h sol ht hx
  have hw_pos : 0 < 1 + deriv (h t) x ^ 2 := by positivity
  have hw_at : HasDerivAt (fun y ↦ 1 + deriv (h t) y ^ 2)
      (2 * deriv (h t) x * iteratedDeriv 2 (h t) x) x := by
    simpa [mul_assoc] using (hdh_at.fun_pow 2).const_add 1
  have hsqrt_at := hw_at.sqrt hw_pos.ne'
  have hu : HasDerivAt (fun y ↦ deriv (h t) y / Real.sqrt (1 + deriv (h t) y ^ 2))
      (iteratedDeriv 2 (h t) x / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) x := by
    have hdiv := hdh_at.fun_div hsqrt_at (Real.sqrt_pos.2 hw_pos).ne'
    refine hdiv.congr_deriv ?_
    have hrp : (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ) =
        (1 + deriv (h t) x ^ 2) * Real.sqrt (1 + deriv (h t) x ^ 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hw_pos.le (by norm_num)]
      norm_num
    have hsq : Real.sqrt (1 + deriv (h t) x ^ 2) ^ 2 = 1 + deriv (h t) x ^ 2 :=
      Real.sq_sqrt hw_pos.le
    rw [hrp]
    field_simp [(Real.sqrt_pos.2 hw_pos).ne', hw_pos.ne']
    rw [hsq]
    ring
  have hκ : DifferentiableAt ℝ
      (fun y ↦ iteratedDeriv 2 (h t) y / (1 + deriv (h t) y ^ 2) ^ (3 / 2 : ℝ)) x :=
    hd2h_at.div ((hw_at.rpow_const (Or.inl hw_pos.ne')).differentiableAt)
      (Real.rpow_pos_of_pos hw_pos _).ne'
  have hht_at : HasDerivAt (fun y ↦ deriv (fun s ↦ h s y) t)
      (deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) x := by
    have hmap : ContDiff ℝ 2 (fun y : ℝ ↦ (t, y)) := by fun_prop
    have hcd : ContDiffOn ℝ 2 (fun y ↦ deriv (fun s ↦ h s y) t) (Ioo 0 P.L) :=
      ((contDiffOn_ht_int sol).comp hmap.contDiffOn fun y hy ↦ ⟨ht, hy⟩).congr fun _ _ ↦ rfl
    exact ((hcd.differentiableOn (by norm_num) x hx).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  exact ⟨hu, hκ, hht_at⟩

/-- Uniform convergence on `[t₁, t₂]` of truncated potential-energy integrals
`∫_{aₙ}^{bₙ} (h - h*)² dx`. -/
lemma tendstoUniformlyOn_trunc_h_sub_hStar_sq {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t₁ t₂ M_h : ℝ} (ht₁ : 0 < t₁)
    (hMh : ∀ s ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 P.L, |h s x| ≤ M_h) :
    TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n, (h s x - P.hStar) ^ 2)
      (fun s ↦ ∫ x in (0 : ℝ)..P.L, (h s x - P.hStar) ^ 2) atTop (Icc t₁ t₂) := by
  refine tendstoUniformlyOn_trunc_integral P (M := (M_h + |P.hStar|) ^ 2)
    (fun s hs ↦ (sol.memS (ht₁.trans_le hs.1).le).intervalIntegrable_h_sub_hStar_sq)
    fun s hs x hx ↦ ?_
  have hh_bd : |h s x| ≤ M_h := hMh s hs x (Ioo_subset_Icc_self hx)
  have hsub : |h s x - P.hStar| ≤ M_h + |P.hStar| := by
    have := abs_sub (h s x) P.hStar
    linarith
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hsub 2

/-- Uniform convergence on `[t₁, t₂]` of truncated surface-tension integrals
`∫_{aₙ}^{bₙ} (√(1 + h_x²) - 1) dx`. -/
lemma tendstoUniformlyOn_trunc_surf {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t₁ t₂ M_hx : ℝ} (ht₁ : 0 < t₁)
    (hMhx : ∀ s ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 P.L, |hxCont P h (s, x)| ≤ M_hx) :
    TendstoUniformlyOn
      (fun n s ↦ ∫ x in truncA P n..truncB P n, Real.sqrt (1 + deriv (h s) x ^ 2) - 1)
      (fun s ↦ ∫ x in (0 : ℝ)..P.L, Real.sqrt (1 + deriv (h s) x ^ 2) - 1) atTop (Icc t₁ t₂) := by
  refine tendstoUniformlyOn_trunc_integral P (M := M_hx ^ 2)
    (fun s hs ↦ (sol.memS (ht₁.trans_le hs.1).le).intervalIntegrable_sqrt_one_add_deriv_sq_sub_one)
    fun s hs x hx ↦ ?_
  have hhx_bd : |deriv (h s) x| ≤ M_hx := by
    rw [deriv_h_eq_hxCont sol (ht₁.trans_le hs.1).le hx]
    exact hMhx s hs x (Ioo_subset_Icc_self hx)
  have hge1 : 1 ≤ Real.sqrt (1 + deriv (h s) x ^ 2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [sq_nonneg (deriv (h s) x)]
  have hle : Real.sqrt (1 + deriv (h s) x ^ 2) - 1 ≤ deriv (h s) x ^ 2 := by
    have hsq : Real.sqrt (1 + deriv (h s) x ^ 2) ≤ 1 + deriv (h s) x ^ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (deriv (h s) x)]
    linarith
  rw [abs_of_nonneg (by linarith)]
  refine hle.trans ?_
  rw [← sq_abs (deriv (h s) x)]
  exact pow_le_pow_left₀ (abs_nonneg _) hhx_bd 2

/-- Time derivative of the truncated gravitational potential energy integral `∫_{aₙ}^{bₙ} (h - h*)²`
at `t > 0`. -/
lemma hasDerivAt_trunc_h_sub_hStar_sq {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable (fun x ↦ 2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t)
        volume (truncA P n) (truncB P n) ∧
      HasDerivAt (fun s ↦ ∫ x in truncA P n..truncB P n, (h s x - P.hStar) ^ 2)
        (∫ x in truncA P n..truncB P n, 2 * (h t x - P.hStar) * deriv (fun s ↦ h s x) t) t := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 P.L
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hsub : {t} ×ˢ uIcc (truncA P n) (truncB P n) ⊆ U := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [mem_singleton_iff] at hs
    exact ⟨hs ▸ ht, uIcc_trunc_subset_Ioo P n hx⟩
  have h_cd1 : ContDiffOn ℝ 1 (Function.uncurry h) U := sol.h_contDiff_int.of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ (h p.1 p.2 - P.hStar) ^ 2) U :=
    (h_cd1.sub contDiffOn_const).pow 2
  refine hasDerivAt_intervalIntegral_of_contDiffOn_eq hU hG hsub fun x hx ↦ ?_
  have hxI := uIcc_trunc_subset_Ioo P n hx
  have h1 := hasDerivAt_h_time sol ht (Ioo_subset_Icc_self hxI)
  have h1' : HasDerivAt (fun s ↦ h s x) (deriv (fun s ↦ h s x) t) t := by
    simpa [h1.deriv] using h1
  simpa [mul_assoc] using (h1'.sub_const P.hStar).fun_pow 2

/-- Time derivative of the truncated surface-tension integral `∫_{aₙ}^{bₙ} (√(1 + h_x²) - 1)` at
`t > 0`. -/
lemma hasDerivAt_trunc_surf {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntervalIntegrable
        (fun x ↦ deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
          Real.sqrt (1 + deriv (h t) x ^ 2))
        volume (truncA P n) (truncB P n) ∧
      HasDerivAt
        (fun s ↦ ∫ x in truncA P n..truncB P n, Real.sqrt (1 + deriv (h s) x ^ 2) - 1)
        (∫ x in truncA P n..truncB P n,
          deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x /
            Real.sqrt (1 + deriv (h t) x ^ 2)) t := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 P.L
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_Ioo
  have hsub : {t} ×ˢ uIcc (truncA P n) (truncB P n) ⊆ U := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [mem_singleton_iff] at hs
    exact ⟨hs ▸ ht, uIcc_trunc_subset_Ioo P n hx⟩
  have hx_cd1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (h p.1) p.2) U :=
    (contDiffOn_deriv_h_int sol).of_le (by norm_num)
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Real.sqrt (1 + deriv (h p.1) p.2 ^ 2) - 1) U :=
    ((contDiffOn_const.add (hx_cd1.pow 2)).sqrt fun _ _ ↦ by dsimp; positivity).sub
      contDiffOn_const
  refine hasDerivAt_intervalIntegral_of_contDiffOn_eq hU hG hsub fun x hx ↦ ?_
  have hxI := uIcc_trunc_subset_Ioo P n hx
  have hdh := hasDerivAt_deriv_h_time sol ht hxI
  have hw : HasDerivAt (fun s ↦ 1 + deriv (h s) x ^ 2)
      (2 * deriv (h t) x * deriv (fun y ↦ deriv (fun s ↦ h s y) t) x) t := by
    simpa [mul_assoc] using (hdh.fun_pow 2).const_add 1
  have hs := (hw.sqrt (by positivity)).sub_const 1
  refine hs.congr_deriv ?_
  field_simp [(Real.sqrt_pos.2 (by positivity : 0 < 1 + deriv (h t) x ^ 2)).ne']

end TankParameters

end Papers.arxiv_2301_01688
