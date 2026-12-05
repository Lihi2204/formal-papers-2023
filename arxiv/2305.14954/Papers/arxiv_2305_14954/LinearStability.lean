module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
"Weakly nonlinear analysis of a two-species non-local advection-diffusion system",
arXiv:2305.14954 (2023-05-24), https://arxiv.org/abs/2305.14954.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_14954.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Section 2: Nondimensionalization, Mass Conservation, and Linear Stability

Formalizes Section 2 (`\label{sec:lin_analysis}`) of `arXiv:2305.14954`:

1. **Periodic kernel wrapping and total integral** (`\eqref{eq:kint}`, `\eqref{eq:ndconv}`):
   total integral over `[-l/2, l/2]`, symmetric kernel convolution shift `K(x - y) u(y)`,
   and periodic wrapping identity for `α < l / 2`.
2. **Mass conservation and homogeneous equilibrium** (`\eqref{eq:int_cond}`):
   differentiation under the integral sign plus integration by periodic boundary conditions gives
   constant spatial mass `∫ x in (-l / 2)..(l / 2), uᵢ x t = ∫ x in (-l / 2)..(l / 2), uᵢ x 0`,
   uniquely selecting `(p₁ / l, p₂ / l)`.
3. **Nondimensionalization** (`\eqref{eq:nd}`--`\eqref{eq:nd_bc}`, `\eqref{eq:equilibriumtilde}`):
   rescaled kernel `ndRescaledKernel`, rescaled solution `ndRescaledSol`, kernel normalization
   on `[-1, 1]`, convolution scaling, full PDE equivalence `isAdvectionDiffusionSol_iff_nd`,
   nondimensional mass conservation, and uniqueness of `ndEquilibrium`.
4. **Linearization and linear stability** (`\eqref{eq:w}`--`\eqref{eq:gamma_c}`):
   Gateaux linearization of the nondimensional PDE around `(ū₁, ū₂)`, reduction on
   `u₀ e^(λ t + i q x)` to `linearStabilityMatrix`, characteristic polynomial factorization
   and spectrum, stability for `γ = 0` and `|γ| √(ū₁ ū₂) ≤ 1`, periodic admissible
   wavenumbers `q_m = 2 π m / L`, instability thresholds `γ_m^±`, and minimality of `γ_c^±`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` Section 2 (`\label{sec:lin_analysis}`,
  `\label{eq:system1}`--`\label{eq:gamma_c}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval Matrix

namespace Papers.arxiv_2305_14954

/-! ### 1. Periodic Kernel Wrapping and Total Integral -/

/-- For a symmetric compactly supported kernel `K` on `[-α, α]` with `α < l / 2`, the integral
over the full spatial domain `[-l / 2, l / 2]` equals `1` (Equation `\eqref{eq:kint}`). -/
theorem integral_kernel_domain {α l : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) (hαl : α < l / 2) :
    ∫ x in (-l / 2)..(l / 2), K x = 1 := by
  have h1 : IntervalIntegrable K volume (-l / 2) (-α) := hK.intervalIntegrable _ _
  have h2 : IntervalIntegrable K volume (-α) α := hK.intervalIntegrable _ _
  have h3 : IntervalIntegrable K volume α (l / 2) := hK.intervalIntegrable _ _
  have hαpos := hK.alpha_pos
  have hI1 : ∫ x in (-l / 2)..(-α), K x = 0 := by
    rw [← (intervalIntegral.integral_zero : ∫ x in (-l / 2)..(-α), (0 : ℝ) = 0)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ -α} = 0)] with x hx hmem
    rw [uIoc_of_le (by linarith)] at hmem
    have hlt : x < -α := lt_of_le_of_ne hmem.2 hx
    exact hK.eq_zero_of_lt_abs (by rw [abs_of_neg (by linarith)]; linarith)
  have hI3 : ∫ x in α..(l / 2), K x = 0 := by
    rw [← (intervalIntegral.integral_zero : ∫ x in α..(l / 2), (0 : ℝ) = 0)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [uIoc_of_le (by linarith)] at hx
    exact hK.eq_zero_of_lt_abs (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1)
  calc ∫ x in (-l / 2)..(l / 2), K x
      = (∫ x in (-l / 2)..(-α), K x) + (∫ x in (-α)..α, K x) + (∫ x in α..(l / 2), K x) := by
        rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
    _ = 0 + 1 + 0 := by rw [hI1, hK.integral_eq_one, hI3]
    _ = 1 := by ring

/-- Symmetry change of variables for `periodicKernelConv`:
`(K * u)(x) = ∫ y in (x - α)..(x + α), K(x - y) * u(y) dy` (Equation `\eqref{eq:ndconv}`). -/
theorem periodicKernelConv_eq_integral_shift (α : ℝ) (K u : ℝ → ℝ) (x : ℝ) :
    periodicKernelConv α K u x = ∫ y in (x - α)..(x + α), K (x - y) * u y := by
  rw [periodicKernelConv_apply]
  have hev : (fun y ↦ K y * u (x - y)) = fun y ↦ K (x - (x - y)) * u (x - y) := by
    funext y; rw [sub_sub_cancel]
  rw [hev]
  have hsub := (intervalIntegral.integral_comp_sub_left (fun y ↦ K (x - y) * u y) x
    (a := -α) (b := α))
  rw [show x - (-α) = x + α by ring] at hsub
  exact hsub

/-- Symmetric shifted kernel form `(K * u)(x) = ∫ y in (x - α)..(x + α), K(y - x) * u(y) dy`
using evenness of `K`. -/
theorem periodicKernelConv_eq_integral_shift_symm {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) (u : ℝ → ℝ) (x : ℝ) :
    periodicKernelConv α K u x = ∫ y in (x - α)..(x + α), K (y - x) * u y := by
  rw [periodicKernelConv_eq_integral_shift]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [← neg_sub y x, hK.even]

/-- Extending the convolution integral from `[-α, α]` to the full domain `[-l/2, l/2]` when
`α < l / 2` and `u` is continuous. -/
theorem periodicKernelConv_eq_domain_integral {α l : ℝ} {K u : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) (hαl : α < l / 2) (hu_cont : Continuous u) (x : ℝ) :
    periodicKernelConv α K u x = ∫ y in (-l / 2)..(l / 2), K y * u (x - y) := by
  have h1 : IntervalIntegrable (fun y ↦ K y * u (x - y)) volume (-l / 2) (-α) :=
    (hK.intervalIntegrable _ _).mul_continuousOn
      (hu_cont.comp (continuous_const.sub continuous_id')).continuousOn
  have h2 : IntervalIntegrable (fun y ↦ K y * u (x - y)) volume (-α) α :=
    (hK.intervalIntegrable _ _).mul_continuousOn
      (hu_cont.comp (continuous_const.sub continuous_id')).continuousOn
  have h3 : IntervalIntegrable (fun y ↦ K y * u (x - y)) volume α (l / 2) :=
    (hK.intervalIntegrable _ _).mul_continuousOn
      (hu_cont.comp (continuous_const.sub continuous_id')).continuousOn
  have hαpos := hK.alpha_pos
  have hI1 : ∫ y in (-l / 2)..(-α), K y * u (x - y) = 0 := by
    rw [← (intervalIntegral.integral_zero : ∫ y in (-l / 2)..(-α), (0 : ℝ) = 0)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {y : ℝ | ¬ y ≠ -α} = 0)] with y hy hmem
    rw [uIoc_of_le (by linarith)] at hmem
    have hlt : y < -α := lt_of_le_of_ne hmem.2 hy
    rw [hK.eq_zero_of_lt_abs (by rw [abs_of_neg (by linarith)]; linarith), zero_mul]
  have hI3 : ∫ y in α..(l / 2), K y * u (x - y) = 0 := by
    rw [← (intervalIntegral.integral_zero : ∫ y in α..(l / 2), (0 : ℝ) = 0)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with y hmem
    rw [uIoc_of_le (by linarith)] at hmem
    rw [hK.eq_zero_of_lt_abs (by rw [abs_of_pos (by linarith [hmem.1])]; exact hmem.1), zero_mul]
  rw [periodicKernelConv_apply]
  calc ∫ y in (-α)..α, K y * u (x - y)
      = 0 + (∫ y in (-α)..α, K y * u (x - y)) + 0 := by ring
    _ = (∫ y in (-l / 2)..(-α), K y * u (x - y)) + (∫ y in (-α)..α, K y * u (x - y)) +
          (∫ y in α..(l / 2), K y * u (x - y)) := by rw [hI1, hI3]
    _ = ∫ y in (-l / 2)..(l / 2), K y * u (x - y) := by
        rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]

/-- Periodic wrapping of a kernel supported on `[-α, α]` (`α < l / 2`) over period `l`:
for any `l`-periodic wrapping `Kwrap` agreeing with `K` on `(-l/2, l/2]` and any `l`-periodic
continuous `u`, integrating `Kwrap (x - y) * u y` over `[-l/2, l/2]` equals
`periodicKernelConv α K u x` (`\eqref{eq:kint}`). -/
theorem periodicKernelConv_eq_wrapped_integral {α l : ℝ} {K Kwrap u : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) (hαl : α < l / 2)
    (hKw_per : Function.Periodic Kwrap l)
    (hKw_eq : Set.EqOn Kwrap K (Set.Ioc (-l / 2) (l / 2)))
    (hu : Function.Periodic u l) (hu_cont : Continuous u) (x : ℝ) :
    periodicKernelConv α K u x =
      ∫ y in (-l / 2)..(l / 2), Kwrap (x - y) * u y := by
  have hper : Function.Periodic (fun y ↦ Kwrap (x - y) * u y) l := fun y ↦ by
    dsimp only
    have hsub : x - (y + l) + l = x - y := by ring
    calc Kwrap (x - (y + l)) * u (y + l)
        = Kwrap (x - (y + l) + l) * u (y + l) := by rw [hKw_per]
      _ = Kwrap (x - y) * u y := by rw [hsub, hu y]
  have hshift := hper.intervalIntegral_add_eq (-l / 2) (x - l / 2)
  rw [show -l / 2 + l = l / 2 by ring, show x - l / 2 + l = x + l / 2 by ring] at hshift
  rw [hshift]
  have hcomp : ∫ y in (x - l / 2)..(x + l / 2), Kwrap (x - y) * u y =
      ∫ z in (-l / 2)..(l / 2), Kwrap z * u (x - z) := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun z ↦ Kwrap (x - z) * u z) x
      (a := -l / 2) (b := l / 2)
    simp only [sub_sub_cancel] at h1
    rw [show x - (-l / 2) = x + l / 2 by ring] at h1
    exact h1.symm
  rw [hcomp, periodicKernelConv_eq_domain_integral hK hαl hu_cont x]
  have hαpos := hK.alpha_pos
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with z hz
  rw [uIoc_of_le (by linarith)] at hz
  rw [hKw_eq hz]

/-! ### 2. Mass Conservation and Unique Homogeneous Equilibrium -/

private theorem isAdvectionDiffusionSol_symm {D l α γ : ℝ} {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h : IsAdvectionDiffusionSol D l α γ K u₁ u₂) :
    IsAdvectionDiffusionSol D l α γ K u₂ u₁ := by
  rw [isAdvectionDiffusionSol_iff] at h ⊢
  obtain ⟨hD, hl, hα, hαl, hK, hp₁, hp₂, hcd₁, hcd₂, hdt₁, hdt₂, hc₁, hc₂,
    hcdt₁, hcdt₂, hpde₁, hpde₂⟩ := h
  exact ⟨hD, hl, hα, hαl, hK, hp₂, hp₁, hcd₂, hcd₁, hdt₂, hdt₁, hc₂, hc₁,
    hcdt₂, hcdt₁, hpde₂, hpde₁⟩

private theorem mass_conservation_deriv_fst {D l α γ : ℝ} {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h : IsAdvectionDiffusionSol D l α γ K u₁ u₂) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ x in (-l / 2)..(l / 2), u₁ x t) 0 t₀ := by
  rw [isAdvectionDiffusionSol_iff] at h
  obtain ⟨hD, hl, hα, hαl, hK, hp₁, hp₂, hcd₁, hcd₂, hdt₁, hdt₂, hc₁, hc₂,
    hcdt₁, hcdt₂, hpde₁, hpde₂⟩ := h
  let F : ℝ → ℝ → ℝ := fun t x ↦ u₁ x t
  let F' : ℝ → ℝ → ℝ := fun t x ↦ deriv (fun s ↦ u₁ x s) t
  have hcomp_cont : Continuous (fun p : ℝ × ℝ ↦ F' p.1 p.2) :=
    hcdt₁.comp continuous_swap
  let S : Set (ℝ × ℝ) := Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (-l / 2) (l / 2)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hcomp_cont.continuousOn : ContinuousOn (fun p ↦ F' p.1 p.2) S)
  have hF_meas : ∀ᶠ t in nhds t₀,
      AEStronglyMeasurable (F t) (volume.restrict (Ι (-l / 2) (l / 2))) :=
    Filter.Eventually.of_forall fun t ↦
      ((hc₁.comp (continuous_id'.prodMk continuous_const)).aestronglyMeasurable).restrict
  have hF_int : IntervalIntegrable (F t₀) volume (-l / 2) (l / 2) :=
    (hc₁.comp (continuous_id'.prodMk continuous_const)).continuousOn.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' t₀) (volume.restrict (Ι (-l / 2) (l / 2))) :=
    ((hcomp_cont.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable).restrict
  have hbound : ∀ᵐ x ∂volume, x ∈ Ι (-l / 2) (l / 2) → ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t x‖ ≤ max M 0 := by
    refine Filter.Eventually.of_forall fun x hx t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    rw [uIoc_of_le (by linarith)] at hx
    have hmem : (t, x) ∈ S :=
      ⟨⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩, ⟨hx.1.le, hx.2⟩⟩
    exact (hM (t, x) hmem).trans (le_max_left M 0)
  have hdiff : ∀ᵐ x ∂volume, x ∈ Ι (-l / 2) (l / 2) → ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun s ↦ F s x) (F' t x) t :=
    Filter.Eventually.of_forall fun x _ t _ ↦ (hdt₁ x t).hasDerivAt
  have hderiv_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one) hF_meas hF_int hF'_meas
    hbound intervalIntegrable_const hdiff).2
  have hzero_int : ∫ x in (-l / 2)..(l / 2), F' t₀ x = 0 := by
    let g₁ : ℝ → ℝ := fun y ↦ deriv (fun z ↦ u₁ z t₀) y
    let conv₂ : ℝ → ℝ := periodicKernelConv α K (fun z ↦ u₂ z t₀)
    let g₂ : ℝ → ℝ := fun y ↦ u₁ y t₀ * deriv conv₂ y
    let flux : ℝ → ℝ := fun y ↦ D * g₁ y + γ * g₂ y
    have hconv₂_cd : ContDiff ℝ 2 conv₂ :=
      contDiff_periodicKernelConv hα.le hK.integrable (hcd₂ t₀)
    have hflux_deriv : ∀ x ∈ Set.uIcc (-l / 2) (l / 2),
        HasDerivAt flux (F' t₀ x) x := fun x _ ↦ by
      have hg₁ : HasDerivAt g₁ (iteratedDeriv 2 (fun y ↦ u₁ y t₀) x) x := by
        have hd_g₁ : Differentiable ℝ g₁ :=
          ((contDiff_succ_iff_deriv (n := 1)).mp (hcd₁ t₀)).2.2.differentiable (by norm_num)
        have hd2 : HasDerivAt g₁ (deriv g₁ x) x := (hd_g₁ x).hasDerivAt
        have hiter : deriv g₁ x = iteratedDeriv 2 (fun y ↦ u₁ y t₀) x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rwa [hiter] at hd2
      have hconv₂_d1 : Differentiable ℝ (deriv conv₂) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp hconv₂_cd).2.2.differentiable (by norm_num)
      have hu₁_d1 : Differentiable ℝ (fun y ↦ u₁ y t₀) :=
        (hcd₁ t₀).differentiable (by norm_num)
      have hg₂ : HasDerivAt g₂ (deriv g₂ x) x := ((hu₁_d1.mul hconv₂_d1) x).hasDerivAt
      have hfl : HasDerivAt flux (D * iteratedDeriv 2 (fun y ↦ u₁ y t₀) x + γ * deriv g₂ x) x :=
        (hg₁.const_mul D).add (hg₂.const_mul γ)
      rwa [← hpde₁ x t₀] at hfl
    have hint_F' : IntervalIntegrable (F' t₀) volume (-l / 2) (l / 2) :=
      (hcomp_cont.comp (continuous_const.prodMk continuous_id')).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hint_F']
    have hconv₂_per : Function.Periodic conv₂ l :=
      periodicKernelConv_periodic K (hp₂ t₀)
    have hshift : -l / 2 + l = l / 2 := by ring
    have hu₁_bd : u₁ (-l / 2) t₀ = u₁ (l / 2) t₀ := by
      simpa [hshift] using (hp₁ t₀ (-l / 2)).symm
    have hg₁_bd : g₁ (-l / 2) = g₁ (l / 2) := by
      simpa [g₁, hshift] using ((hp₁ t₀).deriv (-l / 2)).symm
    have hconv₂_bd : deriv conv₂ (-l / 2) = deriv conv₂ (l / 2) := by
      simpa [hshift] using (hconv₂_per.deriv (-l / 2)).symm
    have hflux_bd : flux (l / 2) = flux (-l / 2) := by
      simp only [flux, g₂, hu₁_bd, hg₁_bd, hconv₂_bd]
    rw [hflux_bd, sub_self]
  simpa [F, hzero_int] using hderiv_int

/-- Mass conservation derivative identity (`\eqref{eq:int_cond}`): for any dimensional solution
`(u₁, u₂)` of `IsAdvectionDiffusionSol`, the spatial integrals of `u₁` and `u₂` over `[-l/2, l/2]`
have time derivative `0` everywhere. -/
theorem mass_conservation_deriv {D l α γ : ℝ} {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h : IsAdvectionDiffusionSol D l α γ K u₁ u₂) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in (-l / 2)..(l / 2), u₁ x s) 0 t ∧
    HasDerivAt (fun s ↦ ∫ x in (-l / 2)..(l / 2), u₂ x s) 0 t :=
  ⟨mass_conservation_deriv_fst h t, mass_conservation_deriv_fst (isAdvectionDiffusionSol_symm h) t⟩

/-- Mass conservation (`\eqref{eq:int_cond}`): for any dimensional solution `(u₁, u₂)` of
`IsAdvectionDiffusionSol`, the total population sizes `∫_{-l/2}^{l/2} uᵢ(x, t) dx` are constant
in time for all `t : ℝ`. -/
theorem mass_conservation {D l α γ : ℝ} {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h : IsAdvectionDiffusionSol D l α γ K u₁ u₂) (t : ℝ) :
    (∫ x in (-l / 2)..(l / 2), u₁ x t = ∫ x in (-l / 2)..(l / 2), u₁ x 0) ∧
    (∫ x in (-l / 2)..(l / 2), u₂ x t = ∫ x in (-l / 2)..(l / 2), u₂ x 0) :=
  ⟨is_const_of_deriv_eq_zero (fun s ↦ (mass_conservation_deriv h s).1.differentiableAt)
      (fun s ↦ (mass_conservation_deriv h s).1.deriv) t 0,
   is_const_of_deriv_eq_zero (fun s ↦ (mass_conservation_deriv h s).2.differentiableAt)
      (fun s ↦ (mass_conservation_deriv h s).2.deriv) t 0⟩

/-- Uniqueness of the dimensional homogeneous equilibrium `(p₁ / l, p₂ / l)` prescribed by
total population masses `(p₁, p₂)` on `[-l/2, l/2]` (`l ≠ 0`). -/
theorem homogeneousEquilibrium_unique {p₁ p₂ l c₁ c₂ : ℝ} (hl : l ≠ 0)
    (h₁ : ∫ _ in (-l / 2)..(l / 2), c₁ = p₁)
    (h₂ : ∫ _ in (-l / 2)..(l / 2), c₂ = p₂) :
    (c₁, c₂) = homogeneousEquilibrium p₁ p₂ l := by
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show l / 2 - -l / 2 = l by ring] at h₁ h₂
  rw [homogeneousEquilibrium_def]
  ext
  · dsimp; exact eq_div_of_mul_eq hl (by linarith)
  · dsimp; exact eq_div_of_mul_eq hl (by linarith)

/-! ### 3. Nondimensionalization -/

/-- Nondimensional rescaled kernel `K̃(x̃) = α K(α x̃)` (Equation `\eqref{eq:ndK}`). -/
def ndRescaledKernel (α : ℝ) (K : ℝ → ℝ) (x : ℝ) : ℝ := α * K (α * x)

/-- Definitional unfolding of `ndRescaledKernel`. -/
theorem ndRescaledKernel_def (α : ℝ) (K : ℝ → ℝ) :
    ndRescaledKernel α K = fun x ↦ α * K (α * x) := rfl

/-- Pointwise evaluation formula for `ndRescaledKernel`. -/
@[simp, grind =]
theorem ndRescaledKernel_apply (α : ℝ) (K : ℝ → ℝ) (x : ℝ) :
    ndRescaledKernel α K x = α * K (α * x) := rfl

/-- Nondimensional rescaled population density `ũ(x̃, t̃) = l * u(α x̃, (α² / D) t̃)`
(Equation `\eqref{eq:nd}`). -/
def ndRescaledSol (D l α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  l * u (α * x) (α ^ 2 / D * t)

/-- Definitional unfolding of `ndRescaledSol`. -/
theorem ndRescaledSol_def (D l α : ℝ) (u : ℝ → ℝ → ℝ) :
    ndRescaledSol D l α u = fun x t ↦ l * u (α * x) (α ^ 2 / D * t) := rfl

/-- Pointwise evaluation formula for `ndRescaledSol`. -/
@[simp, grind =]
theorem ndRescaledSol_apply (D l α : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    ndRescaledSol D l α u x t = l * u (α * x) (α ^ 2 / D * t) := rfl

/-- Rescaling a symmetric compact kernel of radius `α > 0` gives a unit-radius symmetric compact
kernel `ndRescaledKernel α K` (`\eqref{eq:ndK}`). -/
theorem ndRescaledKernel_isSymmetricCompactKernel {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) :
    IsSymmetricCompactKernel 1 (ndRescaledKernel α K) := by
  have hα : 0 < α := hK.alpha_pos
  refine ⟨zero_lt_one, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · simp only [ndRescaledKernel_apply, mul_neg, hK.even]
  · exact mul_nonneg hα.le (hK.nonneg _)
  · simp only [ndRescaledKernel_apply]
    have habs : α < |α * x| := by
      rw [abs_mul, abs_of_pos hα]
      simpa using mul_lt_mul_of_pos_left hx hα
    rw [hK.eq_zero_of_lt_abs habs, mul_zero]
  · exact (Integrable.comp_mul_left' hK.integrable hα.ne').const_mul α
  · simp only [ndRescaledKernel_apply]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left K hα.ne', smul_eq_mul,
      mul_neg, mul_one, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul, hK.integral_eq_one]

/-- Nondimensional convolution scaling identity (`\eqref{eq:ndconv}`):
`(K * u(·, t))(α x) = (1 / l) * (K̃ * ũ(·, (D / α²) t))(x)`. -/
theorem ndRescaledConv_eq {D l α : ℝ} (hD : D ≠ 0) (hl : l ≠ 0) (hα : α ≠ 0)
    (K : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    periodicKernelConv α K (fun y ↦ u y t) (α * x) =
      (1 / l) *
        periodicKernelConv 1 (ndRescaledKernel α K)
          (fun y ↦ ndRescaledSol D l α u y (D / α ^ 2 * t)) x := by
  simp only [periodicKernelConv_apply, ndRescaledKernel_apply, ndRescaledSol_apply]
  have ht : α ^ 2 / D * (D / α ^ 2 * t) = t := by field_simp
  simp_rw [ht]
  have hmul : ∫ y in (-1 : ℝ)..1, (α * K (α * y)) * (l * u (α * (x - y)) t) =
      l * ∫ y in (-1 : ℝ)..1, α * (K (α * y) * u (α * x - α * y) t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [mul_sub]; ring
  rw [hmul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun z ↦ K z * u (α * x - z) t) hα,
    smul_eq_mul, mul_neg, mul_one]
  field_simp [hl, hα]

private theorem deriv_const_mul_comp_mul_at (c a x : ℝ) {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (a * x)) :
    deriv (fun s ↦ c * f (a * s)) x = c * a * deriv f (a * x) := by
  have hd : HasDerivAt (fun s ↦ c * f (a * s)) (c * (deriv f (a * x) * a)) x :=
    ((hf.hasDerivAt).comp x (by simpa using (hasDerivAt_id x).const_mul a)).const_mul c
  rw [hd.deriv]; ring

private theorem isAdvectionDiffusionSol_rescale {D l α γ cx ct cu : ℝ}
    {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (hcx : 0 < cx) (hct : 0 < ct) (hcu : cu ≠ 0)
    (h : IsAdvectionDiffusionSol D l α γ K u₁ u₂) :
    IsAdvectionDiffusionSol (ct / cx ^ 2 * D) (l / cx) (α / cx) (ct / (cx ^ 2 * cu) * γ)
      (fun x ↦ cx * K (cx * x))
      (fun x t ↦ cu * u₁ (cx * x) (ct * t))
      (fun x t ↦ cu * u₂ (cx * x) (ct * t)) := by
  rw [isAdvectionDiffusionSol_iff] at h ⊢
  obtain ⟨hD, hl, hα, hαl, hK, hp₁, hp₂, hcd₁, hcd₂, hdt₁, hdt₂, hc₁, hc₂,
    hcdt₁, hcdt₂, hpde₁, hpde₂⟩ := h
  have hK' : IsSymmetricCompactKernel (α / cx) (fun x ↦ cx * K (cx * x)) := by
    refine ⟨div_pos hα hcx, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
    · simp only [mul_neg, hK.even]
    · exact mul_nonneg hcx.le (hK.nonneg _)
    · dsimp only
      have habs : α < |cx * x| := by
        rw [abs_mul, abs_of_pos hcx, mul_comm]
        exact (div_lt_iff₀ hcx).mp hx
      rw [hK.eq_zero_of_lt_abs habs, mul_zero]
    · exact (Integrable.comp_mul_left' hK.integrable hcx.ne').const_mul cx
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left K hcx.ne', smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hcx.ne', one_mul,
        mul_neg, mul_div_cancel₀ _ hcx.ne', hK.integral_eq_one]
  have hconv_scale : ∀ (u : ℝ → ℝ → ℝ) (y t : ℝ),
      periodicKernelConv (α / cx) (fun z ↦ cx * K (cx * z)) (fun z ↦ cu * u (cx * z) (ct * t)) y =
        cu * periodicKernelConv α K (fun z ↦ u z (ct * t)) (cx * y) := fun u y t ↦ by
    simp only [periodicKernelConv_apply]
    have heq : ∫ z in (-(α / cx))..(α / cx), (cx * K (cx * z)) * (cu * u (cx * (y - z)) (ct * t)) =
        cu * ∫ z in (-(α / cx))..(α / cx), cx * (K (cx * z) * u (cx * y - cx * z) (ct * t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      rw [mul_sub]; ring
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun z ↦ K z * u (cx * y - z) (ct * t)) hcx.ne',
      smul_eq_mul, mul_neg, mul_div_cancel₀ _ hcx.ne']
    field_simp [hcx.ne']
  have hcoord : Continuous (fun p : ℝ × ℝ ↦ (cx * p.1, ct * p.2)) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have hpde_aux : ∀ (v₁ v₂ : ℝ → ℝ → ℝ),
      (∀ t, ContDiff ℝ 2 (fun x ↦ v₁ x t)) →
      (∀ t, ContDiff ℝ 2 (fun x ↦ v₂ x t)) →
      (∀ x, Differentiable ℝ (fun t ↦ v₁ x t)) →
      (∀ x t, deriv (fun s ↦ v₁ x s) t =
        D * iteratedDeriv 2 (fun y ↦ v₁ y t) x +
          γ * deriv (fun y ↦ v₁ y t * deriv (periodicKernelConv α K (fun z ↦ v₂ z t)) y) x) →
      ∀ x t, deriv (fun s ↦ cu * v₁ (cx * x) (ct * s)) t =
        (ct / cx ^ 2 * D) * iteratedDeriv 2 (fun y ↦ cu * v₁ (cx * y) (ct * t)) x +
          (ct / (cx ^ 2 * cu) * γ) * deriv (fun y ↦ (cu * v₁ (cx * y) (ct * t)) *
            deriv (periodicKernelConv (α / cx) (fun z ↦ cx * K (cx * z))
              (fun z ↦ cu * v₂ (cx * z) (ct * t))) y) x := by
    intro v₁ v₂ hv₁_cd hv₂_cd hv₁_dt hv_pde x t
    have hlhs : deriv (fun s ↦ cu * v₁ (cx * x) (ct * s)) t =
        cu * ct * deriv (fun s ↦ v₁ (cx * x) s) (ct * t) :=
      deriv_const_mul_comp_mul_at cu ct t (hv₁_dt (cx * x) (ct * t))
    have hiter : iteratedDeriv 2 (fun y ↦ cu * v₁ (cx * y) (ct * t)) x =
        cu * cx ^ 2 * iteratedDeriv 2 (fun y ↦ v₁ y (ct * t)) (cx * x) := by
      have hcmul : (fun y ↦ cu * v₁ (cx * y) (ct * t)) = cu • fun y ↦ v₁ (cx * y) (ct * t) := rfl
      rw [hcmul, iteratedDeriv_const_smul_field]
      have hmul2 := congrFun (TauCeti.iteratedDeriv_comp_mul_left 2 cx (fun z ↦ v₁ z (ct * t))) x
      dsimp only [smul_eq_mul] at hmul2 ⊢
      rw [hmul2]
      ring
    have hadv_fun : (fun y ↦ (cu * v₁ (cx * y) (ct * t)) *
          deriv (periodicKernelConv (α / cx) (fun z ↦ cx * K (cx * z))
            (fun z ↦ cu * v₂ (cx * z) (ct * t))) y) =
        fun y ↦ (cu ^ 2 * cx) *
          (v₁ (cx * y) (ct * t) *
            deriv (periodicKernelConv α K (fun z ↦ v₂ z (ct * t))) (cx * y)) := by
      funext y
      have hconv_fn : periodicKernelConv (α / cx) (fun z ↦ cx * K (cx * z))
          (fun z ↦ cu * v₂ (cx * z) (ct * t)) =
          fun z ↦ cu * periodicKernelConv α K (fun w ↦ v₂ w (ct * t)) (cx * z) :=
        funext fun z ↦ hconv_scale v₂ z t
      rw [hconv_fn]
      have hconv_d : DifferentiableAt ℝ (periodicKernelConv α K (fun w ↦ v₂ w (ct * t))) (cx * y) :=
        (hasDerivAt_periodicKernelConv hα.le hK.integrable ((hv₂_cd (ct * t)).of_le (by norm_num))
          (cx * y)).differentiableAt
      rw [deriv_const_mul_comp_mul_at cu cx y hconv_d]
      ring
    have hadv : deriv (fun y ↦ (cu * v₁ (cx * y) (ct * t)) *
          deriv (periodicKernelConv (α / cx) (fun z ↦ cx * K (cx * z))
            (fun z ↦ cu * v₂ (cx * z) (ct * t))) y) x =
        (cu ^ 2 * cx ^ 2) *
          deriv (fun y ↦ v₁ y (ct * t) *
            deriv (periodicKernelConv α K (fun z ↦ v₂ z (ct * t))) y) (cx * x) := by
      rw [hadv_fun]
      have hconv_cd : ContDiff ℝ 2 (periodicKernelConv α K (fun w ↦ v₂ w (ct * t))) :=
        contDiff_periodicKernelConv hα.le hK.integrable (hv₂_cd (ct * t))
      have hprod_d : DifferentiableAt ℝ
          (fun y ↦ v₁ y (ct * t) *
            deriv (periodicKernelConv α K (fun w ↦ v₂ w (ct * t))) y) (cx * x) :=
        ((hv₁_cd (ct * t)).differentiable (by norm_num) (cx * x)).mul
          (((contDiff_succ_iff_deriv (n := 1)).mp hconv_cd).2.2.differentiable (by norm_num) _)
      rw [deriv_const_mul_comp_mul_at (cu ^ 2 * cx) cx x hprod_d]
      ring
    rw [hlhs, hiter, hadv, hv_pde (cx * x) (ct * t)]
    field_simp
  refine ⟨by positivity, by positivity, by positivity, ?_, hK', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hpde_aux u₁ u₂ hcd₁ hcd₂ hdt₁ hpde₁, hpde_aux u₂ u₁ hcd₂ hcd₁ hdt₂ hpde₂⟩
  · rw [div_div, mul_comm cx 2, ← div_div]
    exact (div_lt_div_iff_of_pos_right hcx).mpr hαl
  · intro t x; dsimp only; rw [mul_add, mul_div_cancel₀ _ hcx.ne']
    exact congr_arg (cu * ·) (hp₁ (ct * t) (cx * x))
  · intro t x; dsimp only; rw [mul_add, mul_div_cancel₀ _ hcx.ne']
    exact congr_arg (cu * ·) (hp₂ (ct * t) (cx * x))
  · intro t; exact contDiff_const.mul ((hcd₁ (ct * t)).comp (contDiff_const.mul contDiff_id))
  · intro t; exact contDiff_const.mul ((hcd₂ (ct * t)).comp (contDiff_const.mul contDiff_id))
  · intro x; exact ((hdt₁ (cx * x)).comp (differentiable_id.const_mul ct)).const_mul cu
  · intro x; exact ((hdt₂ (cx * x)).comp (differentiable_id.const_mul ct)).const_mul cu
  · exact continuous_const.mul (hc₁.comp hcoord)
  · exact continuous_const.mul (hc₂.comp hcoord)
  · have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ cu * u₁ (cx * p.1) (ct * s)) p.2) =
        fun p ↦ (cu * ct) * deriv (fun s ↦ u₁ (cx * p.1) s) (ct * p.2) := by
      funext p
      exact deriv_const_mul_comp_mul_at cu ct p.2 (hdt₁ (cx * p.1) (ct * p.2))
    rw [heq]; exact continuous_const.mul (hcdt₁.comp hcoord)
  · have heq : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ cu * u₂ (cx * p.1) (ct * s)) p.2) =
        fun p ↦ (cu * ct) * deriv (fun s ↦ u₂ (cx * p.1) s) (ct * p.2) := by
      funext p
      exact deriv_const_mul_comp_mul_at cu ct p.2 (hdt₂ (cx * p.1) (ct * p.2))
    rw [heq]; exact continuous_const.mul (hcdt₂.comp hcoord)

/-- Nondimensionalization equivalence (`\eqref{eq:nd}`--`\eqref{eq:nd_bc}`): for `D, l, α > 0`,
`(u₁, u₂)` solves the dimensional PDE `IsAdvectionDiffusionSol D l α γ K u₁ u₂` if and only if
`(ndRescaledSol D l α u₁, ndRescaledSol D l α u₂)` solves the nondimensional PDE
`IsNDAdvectionDiffusionSol (l / α) (γ / (l * D)) (ndRescaledKernel α K)`. -/
theorem isAdvectionDiffusionSol_iff_nd {D l α γ : ℝ} (hD : 0 < D) (hl : 0 < l) (hα : 0 < α)
    {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} :
    IsAdvectionDiffusionSol D l α γ K u₁ u₂ ↔
      IsNDAdvectionDiffusionSol (l / α) (γ / (l * D)) (ndRescaledKernel α K)
        (ndRescaledSol D l α u₁) (ndRescaledSol D l α u₂) := by
  constructor
  · intro h
    rw [isNDAdvectionDiffusionSol_iff]
    have hsc := isAdvectionDiffusionSol_rescale hα (by positivity : 0 < α ^ 2 / D) hl.ne' h
    have hD1 : (α ^ 2 / D) / α ^ 2 * D = 1 := by field_simp
    have hα1 : α / α = 1 := div_self hα.ne'
    have hγ1 : (α ^ 2 / D) / (α ^ 2 * l) * γ = γ / (l * D) := by field_simp
    rw [hD1, hα1, hγ1] at hsc
    simpa only [ndRescaledKernel_def, ndRescaledSol_def] using hsc
  · intro h
    rw [isNDAdvectionDiffusionSol_iff] at h
    have hsc := isAdvectionDiffusionSol_rescale (inv_pos.mpr hα)
      (by positivity : 0 < D / α ^ 2) (inv_ne_zero hl.ne') h
    have heqK : (fun x ↦ α⁻¹ * ndRescaledKernel α K (α⁻¹ * x)) = K := by
      funext x
      simp only [ndRescaledKernel_apply, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      rw [inv_mul_cancel₀ hα.ne', one_mul]
    have hequ₁ : (fun x t ↦ l⁻¹ * ndRescaledSol D l α u₁ (α⁻¹ * x) (D / α ^ 2 * t)) = u₁ := by
      funext x t
      simp only [ndRescaledSol_apply, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      rw [inv_mul_cancel₀ hl.ne', one_mul, show α ^ 2 / D * (D / α ^ 2) * t = t by field_simp]
    have hequ₂ : (fun x t ↦ l⁻¹ * ndRescaledSol D l α u₂ (α⁻¹ * x) (D / α ^ 2 * t)) = u₂ := by
      funext x t
      simp only [ndRescaledSol_apply, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      rw [inv_mul_cancel₀ hl.ne', one_mul, show α ^ 2 / D * (D / α ^ 2) * t = t by field_simp]
    have hD1 : (D / α ^ 2) / (α⁻¹) ^ 2 * (1 : ℝ) = D := by field_simp
    have hl1 : l / α / α⁻¹ = l := by field_simp
    have hα1 : (1 : ℝ) / α⁻¹ = α := by rw [one_div, inv_inv]
    have hγ1 : (D / α ^ 2) / ((α⁻¹) ^ 2 * l⁻¹) * (γ / (l * D)) = γ := by field_simp
    rw [hD1, hl1, hα1, hγ1, heqK, hequ₁, hequ₂] at hsc
    exact hsc

/-- Nondimensional mass conservation (`\eqref{eq:int_condnd}`): any nondimensional solution
conserves its spatial integrals over `[-L/2, L/2]`. -/
theorem nd_mass_conservation {L γ : ℝ} {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h : IsNDAdvectionDiffusionSol L γ K u₁ u₂) (t : ℝ) :
    (∫ x in (-L / 2)..(L / 2), u₁ x t = ∫ x in (-L / 2)..(L / 2), u₁ x 0) ∧
    (∫ x in (-L / 2)..(L / 2), u₂ x t = ∫ x in (-L / 2)..(L / 2), u₂ x 0) :=
  mass_conservation (isNDAdvectionDiffusionSol_iff.mp h) t

/-- Integral rescaling identity (`\eqref{eq:int_condnd}`):
`∫_{-L/2}^{L/2} ũ(x̃, t̃) dx̃ = (l / α) ∫_{-l/2}^{l/2} u(x, t) dx` for `t = (α² / D) t̃`. -/
theorem ndRescaledSol_integral {D l α : ℝ} (hα : α ≠ 0) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    ∫ x in (-(l / α) / 2)..((l / α) / 2), ndRescaledSol D l α u x t =
      (l / α) * ∫ x in (-l / 2)..(l / 2), u x (α ^ 2 / D * t) := by
  simp only [ndRescaledSol_apply]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y ↦ u y (α ^ 2 / D * t)) hα, smul_eq_mul]
  have ha : α * (-(l / α) / 2) = -l / 2 := by field_simp
  have hb : α * ((l / α) / 2) = l / 2 := by field_simp
  rw [ha, hb]
  ring

/-- Uniqueness of the nondimensional homogeneous equilibrium `ndEquilibrium p₁ p₂ = (p₁, p₂)` from
prescribed mass `(L * p₁, L * p₂)` on `[-L/2, L/2]` (`L ≠ 0`, `\eqref{eq:equilibriumtilde}`). -/
theorem ndEquilibrium_unique {p₁ p₂ L c₁ c₂ : ℝ} (hL : L ≠ 0)
    (h₁ : ∫ _ in (-L / 2)..(L / 2), c₁ = L * p₁)
    (h₂ : ∫ _ in (-L / 2)..(L / 2), c₂ = L * p₂) :
    (c₁, c₂) = ndEquilibrium p₁ p₂ := by
  have heq := homogeneousEquilibrium_unique hL h₁ h₂
  rw [homogeneousEquilibrium_def, mul_div_cancel_left₀ _ hL, mul_div_cancel_left₀ _ hL] at heq
  rwa [ndEquilibrium_def]

/-! ### 4. Linearization and Linear Stability Analysis -/

/-- Nonlinear PDE residual for the first species in Equation `\eqref{eq:ndsystem}`:
`∂ₜ u₁ - (∂_{xx} u₁ + γ ∂_x (u₁ ∂_x (K * u₂)))`. -/
def ndPDEResidual₁ (γ : ℝ) (K : ℝ → ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u₁ x s) t -
    (iteratedDeriv 2 (fun y ↦ u₁ y t) x +
      γ * deriv (fun y ↦ u₁ y t * deriv (periodicKernelConv 1 K (fun z ↦ u₂ z t)) y) x)

/-- Definitional unfolding of `ndPDEResidual₁`. -/
theorem ndPDEResidual₁_def (γ : ℝ) (K : ℝ → ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) :
    ndPDEResidual₁ γ K u₁ u₂ = fun x t ↦
      deriv (fun s ↦ u₁ x s) t -
        (iteratedDeriv 2 (fun y ↦ u₁ y t) x +
          γ * deriv (fun y ↦ u₁ y t * deriv (periodicKernelConv 1 K (fun z ↦ u₂ z t)) y) x) :=
  rfl

/-- Pointwise evaluation formula for `ndPDEResidual₁`. -/
@[simp]
theorem ndPDEResidual₁_apply (γ : ℝ) (K : ℝ → ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    ndPDEResidual₁ γ K u₁ u₂ x t =
      deriv (fun s ↦ u₁ x s) t -
        (iteratedDeriv 2 (fun y ↦ u₁ y t) x +
          γ * deriv (fun y ↦ u₁ y t * deriv (periodicKernelConv 1 K (fun z ↦ u₂ z t)) y) x) :=
  rfl

/-- Linearized PDE residual for perturbation `(w₁, w₂)` around constant equilibrium `(u₁bar, u₂bar)`
(Equation `\eqref{eq:L}`): `∂ₜ w₁ - (∂_{xx} w₁ + γ u₁bar ∂_{xx}(K * w₂))`. -/
def ndLinearizedResidual₁ (γ u₁bar : ℝ) (K : ℝ → ℝ) (w₁ w₂ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ w₁ x s) t -
    (iteratedDeriv 2 (fun y ↦ w₁ y t) x +
      γ * u₁bar * iteratedDeriv 2 (periodicKernelConv 1 K (fun z ↦ w₂ z t)) x)

/-- Definitional unfolding of `ndLinearizedResidual₁`. -/
theorem ndLinearizedResidual₁_def (γ u₁bar : ℝ) (K : ℝ → ℝ) (w₁ w₂ : ℝ → ℝ → ℝ) :
    ndLinearizedResidual₁ γ u₁bar K w₁ w₂ = fun x t ↦
      deriv (fun s ↦ w₁ x s) t -
        (iteratedDeriv 2 (fun y ↦ w₁ y t) x +
          γ * u₁bar * iteratedDeriv 2 (periodicKernelConv 1 K (fun z ↦ w₂ z t)) x) :=
  rfl

/-- Pointwise evaluation formula for `ndLinearizedResidual₁`. -/
@[simp]
theorem ndLinearizedResidual₁_apply (γ u₁bar : ℝ) (K : ℝ → ℝ) (w₁ w₂ : ℝ → ℝ → ℝ) (x t : ℝ) :
    ndLinearizedResidual₁ γ u₁bar K w₁ w₂ x t =
      deriv (fun s ↦ w₁ x s) t -
        (iteratedDeriv 2 (fun y ↦ w₁ y t) x +
          γ * u₁bar * iteratedDeriv 2 (periodicKernelConv 1 K (fun z ↦ w₂ z t)) x) :=
  rfl

/-- Complexified linearized PDE residual for complex exponential perturbations
`w(x, t) = u₀ e^{λ t + i q x}`. -/
def ndLinearizedResidualC₁ (γ u₁bar : ℝ) (K : ℝ → ℝ) (w₁ w₂ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ w₁ x s) t -
    (iteratedDeriv 2 (fun y ↦ w₁ y t) x +
      (γ * u₁bar : ℂ) * iteratedDeriv 2 (periodicKernelConvC 1 K (fun z ↦ w₂ z t)) x)

/-- Definitional unfolding of `ndLinearizedResidualC₁`. -/
theorem ndLinearizedResidualC₁_def (γ u₁bar : ℝ) (K : ℝ → ℝ) (w₁ w₂ : ℝ → ℝ → ℂ) :
    ndLinearizedResidualC₁ γ u₁bar K w₁ w₂ = fun x t ↦
      deriv (fun s ↦ w₁ x s) t -
        (iteratedDeriv 2 (fun y ↦ w₁ y t) x +
          (γ * u₁bar : ℂ) * iteratedDeriv 2 (periodicKernelConvC 1 K (fun z ↦ w₂ z t)) x) :=
  rfl

/-- Pointwise evaluation formula for `ndLinearizedResidualC₁`. -/
@[simp]
theorem ndLinearizedResidualC₁_apply (γ u₁bar : ℝ) (K : ℝ → ℝ) (w₁ w₂ : ℝ → ℝ → ℂ) (x t : ℝ) :
    ndLinearizedResidualC₁ γ u₁bar K w₁ w₂ x t =
      deriv (fun s ↦ w₁ x s) t -
        (iteratedDeriv 2 (fun y ↦ w₁ y t) x +
          (γ * u₁bar : ℂ) * iteratedDeriv 2 (periodicKernelConvC 1 K (fun z ↦ w₂ z t)) x) :=
  rfl

/-- Exact Gateaux linearization of the nondimensional PDE at `(u₁bar, u₂bar)` in direction
`(w₁, w₂)`: differentiating `ε ↦ ndPDEResidual₁ γ K (u₁bar + ε w₁) (u₂bar + ε w₂) x t` at
`ε = 0` yields `ndLinearizedResidual₁ γ u₁bar K w₁ w₂ x t` (and symmetrically for species 2). -/
theorem linearization_nd_pde (γ u₁bar u₂bar : ℝ) {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K) {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁_x : ∀ t, ContDiff ℝ 2 (fun y ↦ w₁ y t))
    (hw₂_x : ∀ t, ContDiff ℝ 2 (fun y ↦ w₂ y t))
    (hw₁_t : ∀ x, Differentiable ℝ (fun s ↦ w₁ x s))
    (hw₂_t : ∀ x, Differentiable ℝ (fun s ↦ w₂ x s))
    (x t : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦ ndPDEResidual₁ γ K
        (fun y s ↦ u₁bar + ε * w₁ y s) (fun y s ↦ u₂bar + ε * w₂ y s) x t)
      (ndLinearizedResidual₁ γ u₁bar K w₁ w₂ x t) 0 ∧
    HasDerivAt
      (fun ε : ℝ ↦ ndPDEResidual₁ γ K
        (fun y s ↦ u₂bar + ε * w₂ y s) (fun y s ↦ u₁bar + ε * w₁ y s) x t)
      (ndLinearizedResidual₁ γ u₂bar K w₂ w₁ x t) 0 := by
  have hsingle : ∀ (a b : ℝ) (v₁ v₂ : ℝ → ℝ → ℝ),
      (∀ t, ContDiff ℝ 2 (fun y ↦ v₁ y t)) →
      (∀ t, ContDiff ℝ 2 (fun y ↦ v₂ y t)) →
      (∀ x, Differentiable ℝ (fun s ↦ v₁ x s)) →
      HasDerivAt
        (fun ε : ℝ ↦ ndPDEResidual₁ γ K
          (fun y s ↦ a + ε * v₁ y s) (fun y s ↦ b + ε * v₂ y s) x t)
        (ndLinearizedResidual₁ γ a K v₁ v₂ x t) 0 := by
    intro a b v₁ v₂ hv₁_x hv₂_x hv₁_t
    have hpoly : ∀ ε : ℝ,
        ndPDEResidual₁ γ K (fun y s ↦ a + ε * v₁ y s) (fun y s ↦ b + ε * v₂ y s) x t =
          ε * ndLinearizedResidual₁ γ a K v₁ v₂ x t -
            ε ^ 2 * (γ * deriv (fun y ↦ v₁ y t *
              deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y) x) := fun ε ↦ by
      simp only [ndPDEResidual₁_apply, ndLinearizedResidual₁_apply]
      have hdt : deriv (fun s ↦ a + ε * v₁ x s) t = ε * deriv (fun s ↦ v₁ x s) t := by
        rw [deriv_const_add, deriv_const_mul _ (hv₁_t x t)]
      have hconv : periodicKernelConv 1 K (fun z ↦ b + ε * v₂ z t) =
          fun y ↦ b + ε * periodicKernelConv 1 K (fun z ↦ v₂ z t) y := by
        have hsum : (fun z ↦ b + ε * v₂ z t) = (fun _ ↦ b) + (ε • fun z ↦ v₂ z t) := rfl
        rw [hsum, periodicKernelConv_add_right hK.integrable continuous_const
          ((hv₂_x t).continuous.const_smul ε), periodicKernelConv_smul_right]
        funext y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodicKernelConv_const hK b]
      have hconv_cd : ContDiff ℝ 2 (periodicKernelConv 1 K (fun z ↦ v₂ z t)) :=
        contDiff_periodicKernelConv zero_le_one hK.integrable (hv₂_x t)
      have hconv_d : Differentiable ℝ (periodicKernelConv 1 K (fun z ↦ v₂ z t)) :=
        hconv_cd.differentiable (by norm_num)
      have hconv_d2 : Differentiable ℝ (deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t))) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp hconv_cd).2.2.differentiable (by norm_num)
      have hv₁_d : Differentiable ℝ (fun y ↦ v₁ y t) := (hv₁_x t).differentiable (by norm_num)
      have hconv_deriv : (fun y ↦ deriv (periodicKernelConv 1 K (fun z ↦ b + ε * v₂ z t)) y) =
          fun y ↦ ε * deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y := by
        funext y
        rw [hconv, deriv_const_add, deriv_const_mul _ (hconv_d y)]
      have hxx : iteratedDeriv 2 (fun y ↦ a + ε * v₁ y t) x =
          ε * iteratedDeriv 2 (fun y ↦ v₁ y t) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hderiv1 : deriv (fun y ↦ a + ε * v₁ y t) =
            fun y ↦ ε * deriv (fun z ↦ v₁ z t) y := by
          funext y
          rw [deriv_const_add, deriv_const_mul _ (hv₁_d y)]
        rw [hderiv1, deriv_const_mul _
          (((contDiff_succ_iff_deriv (n := 1)).mp (hv₁_x t)).2.2.differentiable (by norm_num) x),
          iteratedDeriv_succ, iteratedDeriv_one]
      have hprod_fun : (fun y ↦ (a + ε * v₁ y t) *
            deriv (periodicKernelConv 1 K (fun z ↦ b + ε * v₂ z t)) y) =
          fun y ↦ (ε * a) * deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y +
            ε ^ 2 * (v₁ y t * deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y) := by
        funext y
        rw [congrFun hconv_deriv y]
        ring
      have hprod_deriv : deriv (fun y ↦ (a + ε * v₁ y t) *
            deriv (periodicKernelConv 1 K (fun z ↦ b + ε * v₂ z t)) y) x =
          (ε * a) * iteratedDeriv 2 (periodicKernelConv 1 K (fun z ↦ v₂ z t)) x +
            ε ^ 2 * deriv (fun y ↦ v₁ y t *
              deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y) x := by
        rw [hprod_fun]
        have hvd : DifferentiableAt ℝ
            (fun y ↦ v₁ y t * deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y) x :=
          (hv₁_d x).mul (hconv_d2 x)
        have hd_add : deriv (fun y ↦ (ε * a) * deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y +
              ε ^ 2 * (v₁ y t * deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y)) x =
            deriv (fun y ↦ (ε * a) * deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y) x +
              deriv (fun y ↦ ε ^ 2 *
                (v₁ y t * deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y)) x :=
          deriv_add ((hconv_d2 x).const_mul (ε * a)) (hvd.const_mul (ε ^ 2))
        rw [hd_add, deriv_const_mul _ (hconv_d2 x), deriv_const_mul _ hvd,
          iteratedDeriv_succ, iteratedDeriv_one]
      rw [hdt, hxx, hprod_deriv]
      ring
    simp_rw [hpoly]
    have hd1 : HasDerivAt (fun ε : ℝ ↦ ε * ndLinearizedResidual₁ γ a K v₁ v₂ x t)
        (ndLinearizedResidual₁ γ a K v₁ v₂ x t) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ndLinearizedResidual₁ γ a K v₁ v₂ x t)
    have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * (γ * deriv (fun y ↦ v₁ y t *
          deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y) x)) 0 0 := by
      have hsq : HasDerivAt (fun ε : ℝ ↦ ε ^ 2) 0 (0 : ℝ) := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using hsq.mul_const (γ * deriv (fun y ↦ v₁ y t *
        deriv (periodicKernelConv 1 K (fun z ↦ v₂ z t)) y) x)
    convert hd1.sub hd2 using 1
    simp
  exact ⟨hsingle u₁bar u₂bar w₁ w₂ hw₁_x hw₂_x hw₁_t,
    hsingle u₂bar u₁bar w₂ w₁ hw₂_x hw₁_x hw₂_t⟩

private theorem hasDerivAt_cexp_linear_t (lam : ℂ) (q x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ) + Complex.I * (q : ℂ) * (x : ℂ)))
      (lam * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (x : ℂ))) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have h_inner : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ) + Complex.I * (q : ℂ) * (x : ℂ)) lam t := by
    simpa using (hs.const_mul lam).add_const (Complex.I * (q : ℂ) * (x : ℂ))
  simpa [mul_comm] using h_inner.cexp

private theorem iteratedDeriv_two_cexp_linear_x (lam : ℂ) (q x t : ℝ) :
    iteratedDeriv 2
      (fun y : ℝ ↦ Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (y : ℂ))) x =
      -((q : ℂ) ^ 2) * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (x : ℂ)) := by
  have hd1 : deriv (fun y : ℝ ↦ Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (y : ℂ))) =
      fun y : ℝ ↦ (Complex.I * (q : ℂ)) *
        Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (y : ℂ)) := by
    funext y
    have hz : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) (1 : ℂ) y :=
      Complex.ofRealCLM.hasDerivAt
    have hy : HasDerivAt (fun z : ℝ ↦ lam * (t : ℂ) + Complex.I * (q : ℂ) * (z : ℂ))
        (Complex.I * (q : ℂ)) y := by
      simpa using (hz.const_mul (Complex.I * (q : ℂ))).const_add (lam * (t : ℂ))
    simpa [mul_comm] using hy.cexp.deriv
  have hd2 : deriv (fun y : ℝ ↦ (Complex.I * (q : ℂ)) *
        Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (y : ℂ))) x =
      (Complex.I * (q : ℂ)) ^ 2 *
        Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (x : ℂ)) := by
    have hz : HasDerivAt (fun z : ℝ ↦ (z : ℂ)) (1 : ℂ) x :=
      Complex.ofRealCLM.hasDerivAt
    have hy : HasDerivAt (fun z : ℝ ↦ lam * (t : ℂ) + Complex.I * (q : ℂ) * (z : ℂ))
        (Complex.I * (q : ℂ)) x := by
      simpa using (hz.const_mul (Complex.I * (q : ℂ))).const_add (lam * (t : ℂ))
    have hexp := hy.cexp.const_mul (Complex.I * (q : ℂ))
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hexp.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
  have hI2 : (Complex.I * (q : ℂ)) ^ 2 = -((q : ℂ) ^ 2) := by
    rw [mul_pow, Complex.I_sq]; ring
  rw [hI2]

/-- Evaluating the complexified linearized PDE residual on the normal mode
`w(x, t) = u₀ e^{λ t + i q x}` reduces to the matrix eigenvalue residual
`(λ I - ℒ(q)) u₀` scaled by `e^{λ t + i q x}` (Equations `\eqref{eq:w}`--`\eqref{eq:L}`). -/
theorem linearized_residual_mode_eq (γ u₁bar u₂bar : ℝ) {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K) (lam : ℂ) (q : ℝ) (u₀ : Fin 2 → ℂ) (x t : ℝ) :
    let w : Fin 2 → ℝ → ℝ → ℂ :=
      fun i y s ↦ u₀ i * Complex.exp (lam * (s : ℂ) + Complex.I * (q : ℂ) * (y : ℂ))
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (linearStabilityMatrix γ u₁bar u₂bar K q).map Complex.ofReal
    (ndLinearizedResidualC₁ γ u₁bar K (w 0) (w 1) x t =
        ((A *ᵥ u₀) 0) * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (x : ℂ))) ∧
    (ndLinearizedResidualC₁ γ u₂bar K (w 1) (w 0) x t =
        ((A *ᵥ u₀) 1) * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (x : ℂ))) := by
  dsimp only
  have hconv_eq : ∀ (c : ℂ),
      periodicKernelConvC 1 K
        (fun z ↦ c * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (z : ℂ))) =
      fun y : ℝ ↦ (c * Complex.exp (lam * (t : ℂ)) * (kernelFourierCos K q : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) := fun c ↦ by
    funext y
    have hsplit : (fun z : ℝ ↦ c * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (z : ℂ))) =
        fun z : ℝ ↦ (c * Complex.exp (lam * (t : ℂ))) *
          Complex.exp (Complex.I * (q : ℂ) * (z : ℂ)) := by
      funext z
      rw [Complex.exp_add]; ring
    rw [hsplit, periodicKernelConvC_apply]
    have hpull : ∫ z in (-1 : ℝ)..1, (K z : ℂ) * ((c * Complex.exp (lam * (t : ℂ))) *
          Complex.exp (Complex.I * (q : ℂ) * (y - z : ℝ))) =
        (c * Complex.exp (lam * (t : ℂ))) *
          periodicKernelConvC 1 K (fun w ↦ Complex.exp (Complex.I * (q : ℂ) * (w : ℂ))) y := by
      rw [periodicKernelConvC_apply, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      ring
    rw [hpull, periodicKernelConvC_exp hK q y]
    ring
  have hiter_conv : ∀ (c : ℂ),
      iteratedDeriv 2 (periodicKernelConvC 1 K
        (fun z ↦ c * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (z : ℂ)))) x =
      -((q : ℂ) ^ 2) * (kernelFourierCos K q : ℂ) * c *
        Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (x : ℂ)) := fun c ↦ by
    rw [hconv_eq c]
    have hsmul : (fun y : ℝ ↦
          (c * Complex.exp (lam * (t : ℂ)) * (kernelFourierCos K q : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * (y : ℂ))) =
        (c * Complex.exp (lam * (t : ℂ)) * (kernelFourierCos K q : ℂ)) •
          fun y : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (y : ℂ)) := rfl
    rw [hsmul, iteratedDeriv_const_smul_field]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    have h0 := iteratedDeriv_two_cexp_linear_x 0 q x 0
    simp only [zero_mul, zero_add] at h0
    rw [h0, Complex.exp_add]
    ring
  have hdt : ∀ (c : ℂ),
      deriv (fun s : ℝ ↦ c * Complex.exp (lam * (s : ℂ) + Complex.I * (q : ℂ) * (x : ℂ))) t =
      lam * c * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (x : ℂ)) := fun c ↦ by
    have h := (hasDerivAt_cexp_linear_t lam q x t).const_mul c
    simpa [mul_assoc, mul_left_comm, mul_comm] using h.deriv
  have hxx : ∀ (c : ℂ),
      iteratedDeriv 2
        (fun y : ℝ ↦ c * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (y : ℂ))) x =
      -((q : ℂ) ^ 2) * c * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (x : ℂ)) := fun c ↦ by
    have hsmul : (fun y : ℝ ↦
          c * Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (y : ℂ))) =
        c • fun y : ℝ ↦ Complex.exp (lam * (t : ℂ) + Complex.I * (q : ℂ) * (y : ℂ)) := rfl
    rw [hsmul, iteratedDeriv_const_smul_field]
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [iteratedDeriv_two_cexp_linear_x]
    ring
  constructor
  · simp only [ndLinearizedResidualC₁_apply, hdt, hxx, hiter_conv,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, linearStabilityMatrix_apply_00,
      linearStabilityMatrix_apply_01]
    simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, smul_eq_mul, mul_one, mul_zero,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]
    ring
  · simp only [ndLinearizedResidualC₁_apply, hdt, hxx, hiter_conv,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.map_apply, linearStabilityMatrix_apply_10,
      linearStabilityMatrix_apply_11]
    simp only [↓reduceIte, Fin.isValue, show (1 : Fin 2) ≠ 0 by decide, smul_eq_mul,
      mul_one, mul_zero, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_mul]
    ring

/-- Characteristic polynomial factorization for `linearStabilityMatrix γ u₁bar u₂bar K q`
(`0 ≤ u₁bar * u₂bar`, Equations `\eqref{eq:L}` and `\eqref{eq:lambdapm}`):
`χ(ℒ(q)) = (X - λ⁺(q)) (X - λ⁻(q))`. -/
theorem linearStabilityMatrix_charpoly (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ)
    (hprod : 0 ≤ u₁bar * u₂bar) :
    (linearStabilityMatrix γ u₁bar u₂bar K q).charpoly =
      (Polynomial.X - Polynomial.C (growthRatePlus γ u₁bar u₂bar K q)) *
      (Polynomial.X - Polynomial.C (growthRateMinus γ u₁bar u₂bar K q)) := by
  let M := linearStabilityMatrix γ u₁bar u₂bar K q
  rw [Matrix.charpoly_fin_two M]
  have htr : M.trace =
      growthRatePlus γ u₁bar u₂bar K q + growthRateMinus γ u₁bar u₂bar K q := by
    simp only [M, Matrix.trace_fin_two, linearStabilityMatrix_apply_00,
      linearStabilityMatrix_apply_11, growthRatePlus_def, growthRateMinus_def]
    ring
  have hdet : M.det =
      growthRatePlus γ u₁bar u₂bar K q * growthRateMinus γ u₁bar u₂bar K q := by
    simp only [M, Matrix.det_fin_two, linearStabilityMatrix_apply_00,
      linearStabilityMatrix_apply_01, linearStabilityMatrix_apply_10,
      linearStabilityMatrix_apply_11, growthRatePlus_def, growthRateMinus_def]
    have hsq_abs : |kernelFourierCos K q| ^ 2 = kernelFourierCos K q ^ 2 := sq_abs _
    have hsq_sqrt : Real.sqrt (u₁bar * u₂bar) ^ 2 = u₁bar * u₂bar := Real.sq_sqrt hprod
    calc -(q ^ 2) * -(q ^ 2) -
          -(q ^ 2 * (γ * u₁bar * kernelFourierCos K q)) *
          -(q ^ 2 * (γ * u₂bar * kernelFourierCos K q))
        = q ^ 4 * (1 - γ ^ 2 * kernelFourierCos K q ^ 2 * (u₁bar * u₂bar)) := by ring
      _ = q ^ 4 * (1 - γ ^ 2 * |kernelFourierCos K q| ^ 2 * Real.sqrt (u₁bar * u₂bar) ^ 2) := by
          rw [hsq_abs, hsq_sqrt]
      _ = -(q ^ 2) * (1 + γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)) *
            (-(q ^ 2) * (1 - γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar))) := by ring
  rw [htr, hdet]
  simp only [map_add, map_mul]
  ring

/-- The real spectrum of `linearStabilityMatrix γ u₁bar u₂bar K q` (for `0 ≤ u₁bar * u₂bar`)
consists precisely of `{growthRatePlus γ u₁bar u₂bar K q, growthRateMinus γ u₁bar u₂bar K q}`
(Equation `\eqref{eq:lambdapm}`). -/
theorem mem_spectrum_linearStabilityMatrix_iff (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q lam : ℝ)
    (hprod : 0 ≤ u₁bar * u₂bar) :
    lam ∈ spectrum ℝ (linearStabilityMatrix γ u₁bar u₂bar K q) ↔
      lam = growthRatePlus γ u₁bar u₂bar K q ∨ lam = growthRateMinus γ u₁bar u₂bar K q := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    linearStabilityMatrix_charpoly γ u₁bar u₂bar K q hprod,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- At `γ = 0`, both eigenvalues `λ⁺(q)` and `λ⁻(q)` are nonpositive for every `q : ℝ`. -/
theorem growthRate_nonpos_of_zero (u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    growthRatePlus 0 u₁bar u₂bar K q ≤ 0 ∧ growthRateMinus 0 u₁bar u₂bar K q ≤ 0 := by
  simp only [growthRatePlus_def, growthRateMinus_def, zero_mul, add_zero, sub_zero, mul_one]
  exact ⟨neg_nonpos.mpr (sq_nonneg q), neg_nonpos.mpr (sq_nonneg q)⟩

/-- Small-`|γ|` linear stability (Section 2.2): if `K` is a unit-radius symmetric compact kernel and
`|γ| * √(u₁bar * u₂bar) ≤ 1`, then `λ⁺(q) ≤ 0` and `λ⁻(q) ≤ 0` for all `q : ℝ`. -/
theorem growthRate_nonpos_of_small_abs {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K)
    {γ u₁bar u₂bar : ℝ}
    (hsmall : |γ| * Real.sqrt (u₁bar * u₂bar) ≤ 1) (q : ℝ) :
    growthRatePlus γ u₁bar u₂bar K q ≤ 0 ∧ growthRateMinus γ u₁bar u₂bar K q ≤ 0 := by
  have hK1 : |kernelFourierCos K q| ≤ 1 := abs_kernelFourierCos_le_one hK q
  have hsqrt : 0 ≤ Real.sqrt (u₁bar * u₂bar) := Real.sqrt_nonneg _
  have habs_term : |γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_abs, abs_of_nonneg hsqrt]
    calc |γ| * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)
        = (|γ| * Real.sqrt (u₁bar * u₂bar)) * |kernelFourierCos K q| := by ring
      _ ≤ 1 * 1 := mul_le_mul hsmall hK1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hbounds := abs_le.mp habs_term
  have hpos1 : 0 ≤ 1 + γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar) := by
    linarith [hbounds.1]
  have hpos2 : 0 ≤ 1 - γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar) := by
    linarith [hbounds.2]
  rw [growthRatePlus_def, growthRateMinus_def, neg_mul, neg_mul]
  exact ⟨neg_nonpos.mpr (mul_nonneg (sq_nonneg q) hpos1),
    neg_nonpos.mpr (mul_nonneg (sq_nonneg q) hpos2)⟩

/-- Every real eigenvalue in `spectrum ℝ (linearStabilityMatrix γ u₁bar u₂bar K q)` is nonpositive
when `0 ≤ u₁bar * u₂bar` and `|γ| * √(u₁bar * u₂bar) ≤ 1`. -/
theorem spectrum_linearStabilityMatrix_nonpos_of_small_abs {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K) {γ u₁bar u₂bar : ℝ} (hprod : 0 ≤ u₁bar * u₂bar)
    (hsmall : |γ| * Real.sqrt (u₁bar * u₂bar) ≤ 1) (q lam : ℝ)
    (hmem : lam ∈ spectrum ℝ (linearStabilityMatrix γ u₁bar u₂bar K q)) :
    lam ≤ 0 := by
  rw [mem_spectrum_linearStabilityMatrix_iff _ _ _ _ _ _ hprod] at hmem
  have hle := growthRate_nonpos_of_small_abs hK hsmall q
  rcases hmem with rfl | rfl
  · exact hle.1
  · exact hle.2

/-- Periodic boundary conditions select the discrete admissible wavenumbers `q_m = 2 π m / L`
(`m ∈ ℤ`, Equation `\eqref{eq:qm}`): `x ↦ e^{i q x}` is `L`-periodic (`0 < L`) if and only if
`∃ k : ℤ, q = 2 * π * k / L`. -/
theorem exp_periodic_iff {L : ℝ} (hL : 0 < L) (q : ℝ) :
    Function.Periodic (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) L ↔
      ∃ k : ℤ, q = 2 * Real.pi * (k : ℝ) / L := by
  constructor
  · intro hp
    have h0 := hp 0
    simp only [Complex.ofReal_zero, mul_zero, zero_add, Complex.exp_zero] at h0
    rw [Complex.exp_eq_one_iff] at h0
    obtain ⟨k, hk⟩ := h0
    refine ⟨k, ?_⟩
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hC : ((q * L : ℝ) : ℂ) = ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ)) := by
      have hk' : Complex.I * ((q * L : ℝ) : ℂ) =
          Complex.I * (((k : ℤ) : ℂ) * (2 * Real.pi)) := by
        calc Complex.I * ((q * L : ℝ) : ℂ)
            = Complex.I * (q : ℂ) * (L : ℂ) := by push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = Complex.I * ((k : ℂ) * (2 * Real.pi)) := by ring
      exact mul_left_cancel₀ hI hk'
    have hR : q * L = (k : ℝ) * (2 * Real.pi) := by exact_mod_cast hC
    exact eq_div_of_mul_eq hL.ne' (by linarith)
  · rintro ⟨k, rfl⟩ x
    dsimp only
    have hexp : Complex.I * ((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) * ((x + L : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * (k : ℝ) / L : ℝ) : ℂ) * (x : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      field_simp
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The zero mode `q₀ = admissibleWavenumber L 0 = 0` always has zero growth rates
`λ⁺(q₀) = 0` and `λ⁻(q₀) = 0`, so instability never occurs at `m = 0`. -/
theorem growthRate_admissibleWavenumber_zero (γ u₁bar u₂bar L : ℝ) (K : ℝ → ℝ) :
    growthRatePlus γ u₁bar u₂bar K (admissibleWavenumber L 0) = 0 ∧
    growthRateMinus γ u₁bar u₂bar K (admissibleWavenumber L 0) = 0 := by
  simp [admissibleWavenumber_zero, growthRatePlus_def, growthRateMinus_def]

/-- Linear instability criterion for an admissible mode `q_m` (`m > 0`,
`\eqref{eq:gammapm}`--`\eqref{eq:inst_cond}`): for `0 < L`, `0 < m`, `0 < u₁bar`, `0 < u₂bar`,
and `K̂(q_m) ≠ 0`, `max (λ⁺(q_m)) (λ⁻(q_m)) > 0 ↔ γ < γ_m⁻ ∨ γ_m⁺ < γ`. -/
theorem growthRate_pos_iff_threshold {L γ u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {m : ℕ}
    (hL : 0 < L) (hm : 0 < m) (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar)
    (hK : kernelFourierCos K (admissibleWavenumber L m) ≠ 0) :
    max (growthRatePlus γ u₁bar u₂bar K (admissibleWavenumber L m))
        (growthRateMinus γ u₁bar u₂bar K (admissibleWavenumber L m)) > 0 ↔
      γ < instabilityThresholdMinus u₁bar u₂bar K (admissibleWavenumber L m) ∨
      instabilityThresholdPlus u₁bar u₂bar K (admissibleWavenumber L m) < γ := by
  let q := admissibleWavenumber L m
  have hq : 0 < q := by
    dsimp only [q]
    rw [admissibleWavenumber_def]
    positivity
  have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq
  have hden : 0 < |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar) :=
    mul_pos (abs_pos.mpr hK) (Real.sqrt_pos.mpr (mul_pos hu₁ hu₂))
  rw [gt_iff_lt, lt_max_iff, growthRatePlus_def, growthRateMinus_def,
    instabilityThresholdMinus_def, instabilityThresholdPlus_def]
  have hplus : 0 < -(q ^ 2) * (1 + γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)) ↔
      γ < -(1 / (|kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar))) := by
    rw [neg_mul, neg_pos, mul_neg_iff]
    constructor
    · rintro (⟨_, h1⟩ | ⟨h2, _⟩)
      · rw [lt_neg, div_lt_iff₀ hden]
        linarith
      · exact False.elim (not_lt_of_ge hq2.le h2)
    · intro hlt
      left
      refine ⟨hq2, ?_⟩
      rw [lt_neg, div_lt_iff₀ hden] at hlt
      linarith
  have hminus : 0 < -(q ^ 2) * (1 - γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)) ↔
      1 / (|kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)) < γ := by
    rw [neg_mul, neg_pos, mul_neg_iff]
    constructor
    · rintro (⟨_, h1⟩ | ⟨h2, _⟩)
      · rw [sub_lt_zero, mul_assoc γ |kernelFourierCos K q| _] at h1
        rwa [div_lt_iff₀ hden]
      · exact False.elim (not_lt_of_ge hq2.le h2)
    · intro hgt
      left
      refine ⟨hq2, ?_⟩
      rw [div_lt_iff₀ hden] at hgt
      linarith
  exact or_congr hplus hminus

/-- Critical wavenumber threshold minimality (`\eqref{eq:gamma_c}`): if `|K̂(q_m)| ≤ |K̂(q_c)|`
with `K̂(q_m) ≠ 0`, `K̂(q_c) ≠ 0`, `0 < u₁bar`, `0 < u₂bar`, then
`|γ_c⁺| ≤ |γ_m⁺|` (equivalently `γ_m⁻ ≤ γ_c⁻ < 0 < γ_c⁺ ≤ γ_m⁺`). -/
theorem criticalThreshold_minimal {u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc qm : ℝ}
    (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar)
    (hKc : kernelFourierCos K qc ≠ 0) (hKm : kernelFourierCos K qm ≠ 0)
    (hmax : |kernelFourierCos K qm| ≤ |kernelFourierCos K qc|) :
    |instabilityThresholdPlus u₁bar u₂bar K qc| ≤ |instabilityThresholdPlus u₁bar u₂bar K qm| := by
  rw [instabilityThresholdPlus_def, instabilityThresholdPlus_def]
  have hsqrt : 0 < Real.sqrt (u₁bar * u₂bar) := Real.sqrt_pos.mpr (mul_pos hu₁ hu₂)
  have hdenc : 0 < |kernelFourierCos K qc| * Real.sqrt (u₁bar * u₂bar) :=
    mul_pos (abs_pos.mpr hKc) hsqrt
  have hdenm : 0 < |kernelFourierCos K qm| * Real.sqrt (u₁bar * u₂bar) :=
    mul_pos (abs_pos.mpr hKm) hsqrt
  rw [abs_of_pos (one_div_pos.mpr hdenc), abs_of_pos (one_div_pos.mpr hdenm)]
  exact one_div_le_one_div_of_le hdenm (mul_le_mul_of_nonneg_right hmax hsqrt.le)

/-- Consequently, when `γ ∈ [γ_c⁻, γ_c⁺]` where `q_c` maximizes `|K̂(q_m)|` over all nonzero
Fourier modes, every admissible mode `q_m` (`m : ℕ`) is linearly stable (`λ⁺(q_m) ≤ 0` and
`λ⁻(q_m) ≤ 0`, Equations `\eqref{eq:inst_cond}`--`\eqref{eq:gamma_c}`). -/
theorem growthRate_nonpos_of_between_criticalThreshold {L γ u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    {qc : ℝ} (hL : 0 < L) (hu₁ : 0 < u₁bar) (hu₂ : 0 < u₂bar)
    (hKc : kernelFourierCos K qc ≠ 0)
    (hmax : ∀ m : ℕ, 0 < m →
      |kernelFourierCos K (admissibleWavenumber L m)| ≤ |kernelFourierCos K qc|)
    (hγ_lo : instabilityThresholdMinus u₁bar u₂bar K qc ≤ γ)
    (hγ_hi : γ ≤ instabilityThresholdPlus u₁bar u₂bar K qc) (m : ℕ) :
    growthRatePlus γ u₁bar u₂bar K (admissibleWavenumber L m) ≤ 0 ∧
    growthRateMinus γ u₁bar u₂bar K (admissibleWavenumber L m) ≤ 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have ⟨hz1, hz2⟩ := growthRate_admissibleWavenumber_zero γ u₁bar u₂bar L K
    exact ⟨hz1.le, hz2.le⟩
  · by_cases hKm : kernelFourierCos K (admissibleWavenumber L m) = 0
    · simp only [growthRatePlus_def, growthRateMinus_def, hKm, abs_zero, mul_zero,
        zero_mul, add_zero, sub_zero, mul_one]
      exact ⟨neg_nonpos.mpr (sq_nonneg _), neg_nonpos.mpr (sq_nonneg _)⟩
    · have hmin := criticalThreshold_minimal hu₁ hu₂ hKc hKm (hmax m hm)
      have hsqrt : 0 < Real.sqrt (u₁bar * u₂bar) := Real.sqrt_pos.mpr (mul_pos hu₁ hu₂)
      have hdenm :
          0 < |kernelFourierCos K (admissibleWavenumber L m)| * Real.sqrt (u₁bar * u₂bar) :=
        mul_pos (abs_pos.mpr hKm) hsqrt
      have hdenc : 0 < |kernelFourierCos K qc| * Real.sqrt (u₁bar * u₂bar) :=
        mul_pos (abs_pos.mpr hKc) hsqrt
      have hpos_m : 0 < instabilityThresholdPlus u₁bar u₂bar K (admissibleWavenumber L m) := by
        rw [instabilityThresholdPlus_def]; exact one_div_pos.mpr hdenm
      have hpos_c : 0 < instabilityThresholdPlus u₁bar u₂bar K qc := by
        rw [instabilityThresholdPlus_def]; exact one_div_pos.mpr hdenc
      rw [abs_of_pos hpos_c, abs_of_pos hpos_m] at hmin
      have hneg_m : instabilityThresholdMinus u₁bar u₂bar K (admissibleWavenumber L m) ≤ γ := by
        rw [instabilityThresholdMinus_def, ← instabilityThresholdPlus_def]
        rw [instabilityThresholdMinus_def, ← instabilityThresholdPlus_def] at hγ_lo
        linarith
      have hpos_m' : γ ≤ instabilityThresholdPlus u₁bar u₂bar K (admissibleWavenumber L m) :=
        hγ_hi.trans hmin
      have hnot : ¬ (max (growthRatePlus γ u₁bar u₂bar K (admissibleWavenumber L m))
          (growthRateMinus γ u₁bar u₂bar K (admissibleWavenumber L m)) > 0) := by
        rw [growthRate_pos_iff_threshold hL hm hu₁ hu₂ hKm]
        rintro (h1 | h2) <;> linarith
      rw [not_lt, max_le_iff] at hnot
      exact hnot

end Papers.arxiv_2305_14954
