module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Rybkin, Efim Pelinovsky, Noah
   Palmer, "Inverse problem for the nonlinear long wave runup on a plane sloping beach",
   arXiv:2304.04975 (v1), https://arxiv.org/abs/2304.04975v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04975.AbelTransform
public import Papers.arxiv_2304_04975.CarrierGreenspan

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cylindrical Wave Spherical-Mean Reduction and Poisson Formula at the Origin

Formalizes the spherical-mean 1D wave reduction and Poisson formula at $\sigma = 0$ for the
cylindrical wave equation $\partial_\tau^2 \psi = \partial_\sigma^2 \psi +
\sigma^{-1}\partial_\sigma \psi$ from Section 3 of Rybkin, Pelinovsky, and Palmer
(`arXiv:2304.04975v1`). All declarations use standard Lean axioms.

## Main declarations

* `continuousOn_curriedPartialX_of_contDiffAt`, `continuousOn_curriedPartialY_of_contDiffAt`,
  `contDiffOn_slice_zero`: continuity and slice-regularity helpers for $C^1$/$C^2$ bivariate maps.
* `cylindricalSphericalMean`, `cylindricalSphericalMean_eq_abelWeightedMoment`: spherical-mean
  weighted Abel moment and its equivalence with `abelWeightedMoment`.
* `cylindrical_trig_ibp_zero`, `cylindricalWave_sphericalMean_waveEq`: trigonometric IBP identity
  and reduction of the cylindrical wave equation to the 1D wave equation.
* `cylindricalWave_poisson_at_origin`: Poisson formula at $\sigma = 0$ for $C^2$ solutions.

## Source correspondence

* `RybkinetalAML2023.tex` (`arXiv:2304.04975v1`, Section 3, lines 253–290):
  `cylindricalSphericalMean`,
  `cylindricalSphericalMean_eq_abelWeightedMoment`, `cylindrical_trig_ibp_zero`,
  `cylindricalWave_sphericalMean_waveEq`, `cylindricalWave_poisson_at_origin`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2304_04975

open MeasureTheory Filter Set
open scoped ContDiff Topology

/-! ### Continuity and Slice-Regularity Helpers -/

section SliceHelpers

/-- If $g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is $C^1$ at every point of $S$, then its
first partial derivative $\partial_x g$ is continuous on $S$. -/
theorem continuousOn_curriedPartialX_of_contDiffAt {g : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hg : ∀ p ∈ S, ContDiffAt ℝ 1 (Function.uncurry g) p) :
    ContinuousOn (fun p : ℝ × ℝ ↦ curriedPartialX g p.1 p.2) S :=
  ContinuousOn.congr (fun p hp ↦
    (((hg p hp).fderiv_right (by rfl : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt)
    fun p hp ↦ (WaterWave.fderiv_uncurry_inl ((hg p hp).differentiableAt one_ne_zero)).symm

/-- If $g : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is $C^1$ at every point of $S$, then its
second partial derivative $\partial_y g$ is continuous on $S$. -/
theorem continuousOn_curriedPartialY_of_contDiffAt {g : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hg : ∀ p ∈ S, ContDiffAt ℝ 1 (Function.uncurry g) p) :
    ContinuousOn (fun p : ℝ × ℝ ↦ curriedPartialY g p.1 p.2) S :=
  ContinuousOn.congr (fun p hp ↦
    (((hg p hp).fderiv_right (by rfl : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt)
    fun p hp ↦ (WaterWave.fderiv_uncurry_inr ((hg p hp).differentiableAt one_ne_zero)).symm

/-- If $f : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ is $C^2$ on a neighborhood $U$ of
$[0, R] \times \{0\}$ and agrees with $f_0$ along $\tau = 0$, then $f_0$ is $C^1$ on $[0, R]$. -/
theorem contDiffOn_slice_zero {f : ℝ → ℝ → ℝ} {f₀ : ℝ → ℝ} {U : Set (ℝ × ℝ)} {R : ℝ}
    (hsub0 : Icc 0 R ×ˢ {0} ⊆ U) (hf : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry f) p)
    (hic : ∀ s ∈ Icc 0 R, f s 0 = f₀ s) :
    ContDiffOn ℝ 1 f₀ (Icc 0 R) :=
  ContDiffOn.congr (f := fun s ↦ f s 0) (fun s hs ↦ (((hf (s, 0)
    (hsub0 ⟨hs, rfl⟩)).of_le one_le_two).comp s (contDiffAt_id.prodMk
      contDiffAt_const)).contDiffWithinAt) fun s hs ↦ (hic s hs).symm

end SliceHelpers

/-! ### Spherical-Mean 1D Wave Reduction -/

section SphericalMeanWave

private lemma mul_sin_mem_Icc_of_le {r R θ : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hθ : θ ∈ Icc 0 (Real.pi / 2)) : r * Real.sin θ ∈ Icc 0 R :=
  ⟨mul_nonneg hr0 (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩),
    by nlinarith [Real.sin_le_one θ]⟩

private lemma intervalIntegrable_mul_sin_comp (w : ℝ → ℝ) {f : ℝ → ℝ} {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r ≤ R) (hw : Continuous w) (hf : ContinuousOn f (Icc 0 R)) :
    IntervalIntegrable (fun θ ↦ w θ * f (r * Real.sin θ)) volume 0 (Real.pi / 2) :=
  (hw.continuousOn.mul (hf.comp (continuous_const.mul Real.continuous_sin).continuousOn
    fun θ hθ ↦ mul_sin_mem_Icc_of_le hr0 hrR (by rwa [uIcc_of_le (by positivity)] at hθ)
  )).intervalIntegrable

private lemma continuousOn_slice_of_prod {g : ℝ → ℝ → ℝ} {R τ : ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc 0 R ×ˢ {τ})) :
    ContinuousOn (fun s ↦ g s τ) (Icc 0 R) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs ↦ ⟨hs, rfl⟩

private lemma exists_closedBall_prod_subset {U : Set (ℝ × ℝ)} {R τ : ℝ}
    (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ {τ} ⊆ U) :
    ∃ δ > 0, Icc 0 R ×ˢ Metric.closedBall τ δ ⊆ U := by
  obtain ⟨V₁, V₂, _, hV₂, hIcc_sub, hτ_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hU_sub
  rcases Metric.isOpen_iff.mp hV₂ τ (hτ_sub rfl) with ⟨δ, hδ, hball⟩
  exact ⟨δ / 2, half_pos hδ, fun p hp ↦
    hprod_sub ⟨hIcc_sub hp.1, hball (Metric.closedBall_subset_ball (half_lt_self hδ) hp.2)⟩⟩

private lemma hasDerivAt_integral_param (F F' : ℝ → ℝ → ℝ) {t₀ a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (hF_cont : ContinuousOn (Function.uncurry F) (Metric.closedBall t₀ δ ×ˢ Icc a b))
    (hF'_cont : ContinuousOn (Function.uncurry F') (Metric.closedBall t₀ δ ×ˢ Icc a b))
    (hdiff : ∀ θ ∈ Ioc a b, ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (fun u ↦ F u θ) (F' t θ) t) :
    HasDerivAt (fun t ↦ ∫ θ in a..b, F t θ) (∫ θ in a..b, F' t₀ θ) t₀ := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ δ).prod isCompact_Icc).exists_bound_of_continuousOn
    hF'_cont
  have hpair (t : ℝ) : Continuous (fun θ : ℝ ↦ (t, θ)) :=
    (continuous_const (y := t)).prodMk continuous_id
  have hslice {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G)
      (Metric.closedBall t₀ δ ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ Metric.closedBall t₀ δ) :
      ContinuousOn (fun θ ↦ G t θ) (uIcc a b) :=
    hG.comp (hpair t).continuousOn fun θ hθ ↦ ⟨ht, by rwa [uIcc_of_le hab] at hθ⟩
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (uIoc a b)) (Metric.ball_mem_nhds t₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hδ) fun t ht ↦
      ((hslice hF_cont (Metric.ball_subset_closedBall ht)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_uIoc)
    (by
      rw [uIoc_of_le hab]
      exact (hslice hF_cont (Metric.mem_closedBall_self hδ.le)).intervalIntegrable.1)
    (((hslice hF'_cont (Metric.mem_closedBall_self hδ.le)).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_uIoc)
    (by rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
        exact Filter.Eventually.of_forall fun θ hθ t ht ↦
          hM (t, θ) ⟨Metric.ball_subset_closedBall ht, Ioc_subset_Icc_self hθ⟩)
    (intervalIntegrable_const (c := M)).1
    (by rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hab]
        exact Filter.Eventually.of_forall hdiff)).2
  simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab] using hmain

private lemma contDiffAt_curriedPartialX {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hψ : ∀ q ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) q) :
    ContDiffAt ℝ 1 (Function.uncurry (curriedPartialX ψ)) p := by
  have hev : Function.uncurry (curriedPartialX ψ) =ᶠ[𝓝 p]
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) q (1, 0) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (WaterWave.fderiv_uncurry_inl ((hψ q hq).differentiableAt two_ne_zero)).symm
  exact (((hψ p hp).fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hev

private lemma contDiffAt_curriedPartialY {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hψ : ∀ q ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) q) :
    ContDiffAt ℝ 1 (Function.uncurry (curriedPartialY ψ)) p := by
  have hev : Function.uncurry (curriedPartialY ψ) =ᶠ[𝓝 p]
      fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry ψ) q (0, 1) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (WaterWave.fderiv_uncurry_inr ((hψ q hq).differentiableAt two_ne_zero)).symm
  exact (((hψ p hp).fderiv_right le_rfl).clm_apply contDiffAt_const).congr_of_eventuallyEq hev

private lemma hasDerivAt_weighted_sin_curve_integral {w a b : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {t₀ R a' b' δ : ℝ}
    (hδ : 0 < δ) (ha_cont : Continuous a) (hb_cont : Continuous b)
    (hK : ∀ t ∈ Metric.closedBall t₀ δ, a t ∈ Icc 0 R ∧ Icc 0 R ×ˢ {b t} ⊆ U)
    (ha_d : ∀ t ∈ Metric.ball t₀ δ, HasDerivAt a a' t)
    (hb_d : ∀ t ∈ Metric.ball t₀ δ, HasDerivAt b b' t)
    (hw : Continuous w) (hg : ∀ p ∈ U, ContDiffAt ℝ 1 (Function.uncurry g) p) :
    HasDerivAt
      (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * g (a t * Real.sin θ) (b t))
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        w θ * (a' * Real.sin θ * curriedPartialX g (a t₀ * Real.sin θ) (b t₀) +
          b' * curriedPartialY g (a t₀ * Real.sin θ) (b t₀))) t₀ := by
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (a p.1 * Real.sin p.2, b p.1))
      (Metric.closedBall t₀ δ ×ˢ Icc 0 (Real.pi / 2)) U := fun p hp ↦
    (hK p.1 hp.1).2 ⟨mul_sin_mem_Icc_of_le (hK p.1 hp.1).1.1 (hK p.1 hp.1).1.2 hp.2, rfl⟩
  have hcomp : Continuous (fun p : ℝ × ℝ ↦ (a p.1 * Real.sin p.2, b p.1)) :=
    ((ha_cont.comp continuous_fst).mul (Real.continuous_sin.comp continuous_snd)).prodMk
      (hb_cont.comp continuous_fst)
  have hg_cont : ContinuousOn (Function.uncurry g) U := fun p hp ↦
    (hg p hp).continuousAt.continuousWithinAt
  exact hasDerivAt_integral_param
    (fun t θ ↦ w θ * g (a t * Real.sin θ) (b t))
    (fun t θ ↦ w θ * (a' * Real.sin θ * curriedPartialX g (a t * Real.sin θ) (b t) +
      b' * curriedPartialY g (a t * Real.sin θ) (b t)))
    (by positivity) hδ
    ((hw.comp continuous_snd).continuousOn.mul (hg_cont.comp hcomp.continuousOn hmap))
    ((hw.comp continuous_snd).continuousOn.mul
      ((((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).continuousOn.mul
        ((continuousOn_curriedPartialX_of_contDiffAt hg).comp hcomp.continuousOn hmap))).add
        (continuous_const.continuousOn.mul
          ((continuousOn_curriedPartialY_of_contDiffAt hg).comp hcomp.continuousOn hmap))))
    fun θ hθ t ht ↦ by
      have hmem : (a t * Real.sin θ, b t) ∈ U :=
        hmap (x := (t, θ)) ⟨Metric.ball_subset_closedBall ht, Ioc_subset_Icc_self hθ⟩
      have hc := (WaterWave.hasDerivAt_curried_comp
        ((hg _ hmem).differentiableAt one_ne_zero)
        ((ha_d t ht).mul_const (Real.sin θ)) (hb_d t ht)).const_mul (w θ)
      exact hc.congr_deriv (by ring)

private lemma hasDerivAt_weighted_sin_integral_open {w : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {r₀ R τ : ℝ}
    (hU_sub : Icc 0 R ×ˢ {τ} ⊆ U) (hr₀0 : 0 < r₀) (hr₀R : r₀ < R)
    (hw : Continuous w) (hg : ∀ p ∈ U, ContDiffAt ℝ 1 (Function.uncurry g) p) :
    HasDerivAt (fun r ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * g (r * Real.sin θ) τ)
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        w θ * (Real.sin θ * curriedPartialX g (r₀ * Real.sin θ) τ)) r₀ := by
  set δ : ℝ := min (r₀ / 2) ((R - r₀) / 2)
  have h := hasDerivAt_weighted_sin_curve_integral (t₀ := r₀) (R := R)
    (a := fun r ↦ r) (b := fun _ ↦ τ) (a' := 1) (b' := 0)
    (lt_min (half_pos hr₀0) (half_pos (sub_pos.mpr hr₀R))) continuous_id continuous_const
    (fun r hr ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr
      exact ⟨⟨by linarith [min_le_left (r₀ / 2) ((R - r₀) / 2)],
        by linarith [min_le_right (r₀ / 2) ((R - r₀) / 2)]⟩, hU_sub⟩)
    (fun r _ ↦ hasDerivAt_id r) (fun r _ ↦ hasDerivAt_const r τ) hw hg
  exact h.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ by ring)

private lemma hasDerivAt_weighted_tau_integral_open {w : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {r R τ₀ : ℝ}
    (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ {τ₀} ⊆ U) (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hw : Continuous w) (hg : ∀ p ∈ U, ContDiffAt ℝ 1 (Function.uncurry g) p) :
    HasDerivAt (fun τ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * g (r * Real.sin θ) τ)
      (∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * curriedPartialY g (r * Real.sin θ) τ₀) τ₀ := by
  obtain ⟨δ, hδ, hK⟩ := exists_closedBall_prod_subset hU hU_sub
  have h := hasDerivAt_weighted_sin_curve_integral (t₀ := τ₀) (R := R)
    (a := fun _ ↦ r) (b := fun τ ↦ τ) (a' := 0) (b' := 1) hδ continuous_const continuous_id
    (fun τ hτ ↦ ⟨⟨hr0, hrR⟩, by rintro ⟨s, _⟩ ⟨hs, rfl⟩; exact hK ⟨hs, hτ⟩⟩)
    (fun τ _ ↦ hasDerivAt_const τ r) (fun τ _ ↦ hasDerivAt_id τ) hw hg
  exact h.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ by ring)

/-- Spherical-mean weighted Abel moment
$F(r, \tau) = \int_0^r \frac{s\psi(s, \tau)}{\sqrt{r^2 - s^2}}\,ds =
r \int_0^{\pi/2} \psi(r\sin\theta, \tau)\sin\theta\,d\theta$ associated with a profile
$\psi(\sigma, \tau)$. -/
@[expose] def cylindricalSphericalMean (ψ : ℝ → ℝ → ℝ) (r τ : ℝ) : ℝ :=
  r * ∫ θ in (0 : ℝ)..(Real.pi / 2), ψ (r * Real.sin θ) τ * Real.sin θ

/-- For $r \ge 0$, `cylindricalSphericalMean ψ r τ` equals the weighted Abel moment
`abelWeightedMoment (fun s ↦ ψ s τ) r`. -/
theorem cylindricalSphericalMean_eq_abelWeightedMoment (ψ : ℝ → ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (τ : ℝ) :
    cylindricalSphericalMean ψ r τ = abelWeightedMoment (fun s ↦ ψ s τ) r := by
  rw [cylindricalSphericalMean, abelWeightedMoment_eq_integral_sin hr]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by ring

/-- Fundamental trigonometric integration-by-parts identity for the cylindrical wave operator:
$\int_0^{\pi/2} \bigl((1 - 2\sin^2\theta)\,\partial_\sigma \psi(r\sin\theta, \tau) +
r\sin\theta(1 - \sin^2\theta)\,\partial_\sigma^2 \psi(r\sin\theta, \tau)\bigr)\,d\theta = 0$
for $r \in [0, R]$ whenever $\psi$ is $C^2$ on an open neighborhood
$U \supseteq [0, R] \times \{\tau\}$. -/
theorem cylindrical_trig_ibp_zero {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {r R τ : ℝ}
    (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ {τ} ⊆ U) (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((1 - 2 * Real.sin θ ^ 2) * curriedPartialX ψ (r * Real.sin θ) τ +
        r * Real.sin θ * (1 - Real.sin θ ^ 2) * curriedPartialXX ψ (r * Real.sin θ) τ) = 0 := by
  have hderiv : ∀ θ ∈ uIcc 0 (Real.pi / 2),
      HasDerivAt (fun θ ↦ Real.sin θ * Real.cos θ * curriedPartialX ψ (r * Real.sin θ) τ)
        ((1 - 2 * Real.sin θ ^ 2) * curriedPartialX ψ (r * Real.sin θ) τ +
          r * Real.sin θ * (1 - Real.sin θ ^ 2) * curriedPartialXX ψ (r * Real.sin θ) τ) θ := by
    intro θ hθ
    rw [uIcc_of_le (by positivity)] at hθ
    have hmem : (r * Real.sin θ, τ) ∈ Icc 0 R ×ˢ ({τ} : Set ℝ) :=
      ⟨mul_sin_mem_Icc_of_le hr0 hrR hθ, mem_singleton τ⟩
    have hd1 : HasDerivAt (fun θ ↦ Real.sin θ * Real.cos θ)
        (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) θ :=
      (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have hd2 : HasDerivAt (fun θ ↦ curriedPartialX ψ (r * Real.sin θ) τ)
        (curriedPartialXX ψ (r * Real.sin θ) τ * (r * Real.cos θ)) θ :=
      (WaterWave.hasDerivAt_curriedPartialX
        (WaterWave.differentiableAt_uncurry_curriedPartialX (hψ _ (hU_sub hmem)))).comp θ
        ((Real.hasDerivAt_sin θ).const_mul r)
    refine (hd1.mul hd2).congr_deriv ?_
    have hcos2 : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq θ)
    calc (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) *
            curriedPartialX ψ (r * Real.sin θ) τ +
          Real.sin θ * Real.cos θ * (curriedPartialXX ψ (r * Real.sin θ) τ * (r * Real.cos θ))
        = (Real.cos θ ^ 2 - Real.sin θ ^ 2) * curriedPartialX ψ (r * Real.sin θ) τ +
          r * Real.sin θ * Real.cos θ ^ 2 * curriedPartialXX ψ (r * Real.sin θ) τ := by ring
      _ = _ := by rw [hcos2]; ring
  have h1_c := continuousOn_slice_of_prod (continuousOn_curriedPartialX_of_contDiffAt
    fun p hp ↦ (hψ p (hU_sub hp)).of_le one_le_two)
  have h2_c := continuousOn_slice_of_prod (continuousOn_curriedPartialX_of_contDiffAt
    fun _ hp ↦ contDiffAt_curriedPartialX hU (hU_sub hp) hψ)
  have hint :=
    (intervalIntegrable_mul_sin_comp (fun θ ↦ 1 - 2 * Real.sin θ ^ 2) hr0 hrR
      (continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))) h1_c).add
      (intervalIntegrable_mul_sin_comp (fun θ ↦ r * Real.sin θ * (1 - Real.sin θ ^ 2)) hr0 hrR
        ((continuous_const.mul Real.continuous_sin).mul
          (continuous_const.sub (Real.continuous_sin.pow 2))) h2_c)
  simpa only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, mul_zero, zero_mul,
    sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma hasDerivAt_cylindricalSphericalMean_r {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {r R τ : ℝ} (hU_sub : Icc 0 R ×ˢ {τ} ⊆ U) (hr0 : 0 < r) (hrR : r < R)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p) :
    HasDerivAt (fun r' ↦ cylindricalSphericalMean ψ r' τ)
      ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * ψ (r * Real.sin θ) τ) +
        r * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 * curriedPartialX ψ (r * Real.sin θ) τ) r := by
  have hd := hasDerivAt_weighted_sin_integral_open (w := Real.sin) (g := ψ)
    hU_sub hr0 hrR Real.continuous_sin fun p hp ↦ (hψ p hp).of_le one_le_two
  have heq : (fun r' ↦ cylindricalSphericalMean ψ r' τ) =
      fun r' ↦ r' * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * ψ (r' * Real.sin θ) τ := by
    ext r'; dsimp [cylindricalSphericalMean]; congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [heq]
  refine ((hasDerivAt_id r).mul hd).congr_deriv ?_
  rw [one_mul, id_eq]; congr 2; exact intervalIntegral.integral_congr fun θ _ ↦ by ring

private lemma hasDerivAt_cylindricalSphericalMean_rr {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {r R τ : ℝ} (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ {τ} ⊆ U) (hr0 : 0 < r) (hrR : r < R)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p) :
    HasDerivAt (fun r' ↦ curriedPartialX (cylindricalSphericalMean ψ) r' τ)
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        (2 * Real.sin θ ^ 2 * curriedPartialX ψ (r * Real.sin θ) τ +
          r * Real.sin θ ^ 3 * curriedPartialXX ψ (r * Real.sin θ) τ)) r := by
  have hdg_c := continuousOn_slice_of_prod (continuousOn_curriedPartialX_of_contDiffAt
    fun p hp ↦ (hψ p (hU_sub hp)).of_le one_le_two)
  have hd2g_c := continuousOn_slice_of_prod (continuousOn_curriedPartialX_of_contDiffAt
    fun _ hp ↦ contDiffAt_curriedPartialX hU (hU_sub hp) hψ)
  have hev : (fun r' ↦ curriedPartialX (cylindricalSphericalMean ψ) r' τ) =ᶠ[𝓝 r]
      fun r' ↦ (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * ψ (r' * Real.sin θ) τ) +
        r' * ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 * curriedPartialX ψ (r' * Real.sin θ) τ := by
    filter_upwards [Ioo_mem_nhds hr0 hrR] with r' hr'
    rw [curriedPartialX_apply, (hasDerivAt_cylindricalSphericalMean_r hU_sub hr'.1 hr'.2 hψ).deriv]
  have hd1 := hasDerivAt_weighted_sin_integral_open (w := Real.sin) (g := ψ)
    hU_sub hr0 hrR Real.continuous_sin fun p hp ↦ (hψ p hp).of_le one_le_two
  have hd2 := hasDerivAt_weighted_sin_integral_open (w := fun θ ↦ Real.sin θ ^ 2)
    (g := curriedPartialX ψ) hU_sub hr0 hrR (Real.continuous_sin.pow 2)
    fun p hp ↦ contDiffAt_curriedPartialX hU hp hψ
  refine ((hd1.add ((hasDerivAt_id r).mul hd2)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hi1 : IntervalIntegrable
      (fun θ ↦ Real.sin θ * (Real.sin θ * curriedPartialX ψ (r * Real.sin θ) τ))
      volume 0 (Real.pi / 2) := by
    convert intervalIntegrable_mul_sin_comp (fun θ ↦ Real.sin θ * Real.sin θ) hr0.le hrR.le
      (Real.continuous_sin.mul Real.continuous_sin) hdg_c using 1; ext θ; ring
  have hi2 := intervalIntegrable_mul_sin_comp (fun θ ↦ Real.sin θ ^ 2) hr0.le hrR.le
    (Real.continuous_sin.pow 2) hdg_c
  have hi3 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2 *
      (Real.sin θ * curriedPartialX (curriedPartialX ψ) (r * Real.sin θ) τ))
      volume 0 (Real.pi / 2) := by
    convert intervalIntegrable_mul_sin_comp (fun θ ↦ Real.sin θ ^ 2 * Real.sin θ) hr0.le hrR.le
      ((Real.continuous_sin.pow 2).mul Real.continuous_sin) hd2g_c using 1; ext θ; ring
  rw [one_mul, id_eq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi2 (hi3.const_mul r),
    ← intervalIntegral.integral_add hi1 (hi2.add (hi3.const_mul r))]
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    have hxx : curriedPartialXX ψ (r * Real.sin θ) τ =
        curriedPartialX (curriedPartialX ψ) (r * Real.sin θ) τ := rfl
    rw [hxx]; ring

private lemma hasDerivAt_cylindricalSphericalMean_tautau {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {r R τ : ℝ} (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ {τ} ⊆ U) (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p) :
    HasDerivAt (fun τ' ↦ curriedPartialY (cylindricalSphericalMean ψ) r τ')
      (r * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ * curriedPartialYY ψ (r * Real.sin θ) τ) τ := by
  obtain ⟨δ, hδ, hK⟩ := exists_closedBall_prod_subset hU hU_sub
  have heq : (fun τ' ↦ cylindricalSphericalMean ψ r τ') =
      fun τ' ↦ r * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * ψ (r * Real.sin θ) τ' := by
    ext τ'; dsimp [cylindricalSphericalMean]; congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hev : (fun τ' ↦ curriedPartialY (cylindricalSphericalMean ψ) r τ') =ᶠ[𝓝 τ]
      fun τ' ↦ r * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ * curriedPartialY ψ (r * Real.sin θ) τ' := by
    filter_upwards [Metric.closedBall_mem_nhds τ hδ] with τ' hτ'
    have hsub' : Icc 0 R ×ˢ {τ'} ⊆ U := by rintro ⟨s, _⟩ ⟨hs, rfl⟩; exact hK ⟨hs, hτ'⟩
    have hdτ := (hasDerivAt_weighted_tau_integral_open (w := Real.sin) (g := ψ)
      hU hsub' hr0 hrR Real.continuous_sin fun p hp ↦ (hψ p hp).of_le one_le_two).const_mul r
    rw [curriedPartialY_apply, heq, hdτ.deriv]
  have hd := hasDerivAt_weighted_tau_integral_open (w := Real.sin) (g := curriedPartialY ψ)
    hU hU_sub hr0 hrR Real.continuous_sin fun p hp ↦ contDiffAt_curriedPartialY hU hp hψ
  exact (hd.const_mul r).congr_of_eventuallyEq hev

/-- For a $C^2$ solution $\psi$ of the cylindrical wave equation
$\partial_\tau^2 \psi = \partial_\sigma^2 \psi + \sigma^{-1}\partial_\sigma \psi$ on
$(0, R) \times I$, the spherical-mean weighted Abel moment $F(r, \tau)$ solves the 1D wave
equation $\partial_\tau^2 F(r, \tau) = \partial_r^2 F(r, \tau)$ for $r \in (0, R)$ and
$\tau \in I$. -/
theorem cylindricalWave_sphericalMean_waveEq {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {r R τ : ℝ} (hU : IsOpen U) (hU_sub : Icc 0 R ×ˢ {τ} ⊆ U)
    (hr0 : 0 < r) (hrR : r < R)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hwave : ∀ s ∈ Ioo 0 R,
      curriedPartialYY ψ s τ = curriedPartialXX ψ s τ + s⁻¹ * curriedPartialX ψ s τ) :
    curriedPartialYY (cylindricalSphericalMean ψ) r τ =
      curriedPartialXX (cylindricalSphericalMean ψ) r τ := by
  rw [curriedPartialYY_apply, curriedPartialXX_apply,
    (hasDerivAt_cylindricalSphericalMean_tautau hU hU_sub hr0.le hrR.le hψ).deriv,
    (hasDerivAt_cylindricalSphericalMean_rr hU hU_sub hr0 hrR hψ).deriv]
  have h_eq :
      r * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * curriedPartialYY ψ (r * Real.sin θ) τ =
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          (r * Real.sin θ * curriedPartialXX ψ (r * Real.sin θ) τ +
            curriedPartialX ψ (r * Real.sin θ) τ) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hs0 : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hmem : r * Real.sin θ ∈ Ioo 0 R := ⟨mul_pos hr0 hs0, by nlinarith [Real.sin_le_one θ]⟩
    have hrs : r * Real.sin θ ≠ 0 := hmem.1.ne'
    rw [hwave _ hmem]; field_simp [hrs]
  rw [h_eq]; apply sub_eq_zero.mp
  have h1_c := continuousOn_slice_of_prod (continuousOn_curriedPartialX_of_contDiffAt
    fun p hp ↦ (hψ p (hU_sub hp)).of_le one_le_two)
  have h2_c : ContinuousOn (fun s ↦ curriedPartialXX ψ s τ) (Icc 0 R) :=
    continuousOn_slice_of_prod (continuousOn_curriedPartialX_of_contDiffAt
      fun _ hp ↦ contDiffAt_curriedPartialX hU (hU_sub hp) hψ)
  have hiA := (intervalIntegrable_mul_sin_comp (fun θ ↦ r * Real.sin θ) hr0.le hrR.le
      (continuous_const.mul Real.continuous_sin) h2_c).add <| by
    simpa using intervalIntegrable_mul_sin_comp (fun _ ↦ (1 : ℝ)) hr0.le hrR.le
      continuous_const h1_c
  have hiB := (intervalIntegrable_mul_sin_comp (fun θ ↦ 2 * Real.sin θ ^ 2) hr0.le hrR.le
      (continuous_const.mul (Real.continuous_sin.pow 2)) h1_c).add
    (intervalIntegrable_mul_sin_comp (fun θ ↦ r * Real.sin θ ^ 3) hr0.le hrR.le
      (continuous_const.mul (Real.continuous_sin.pow 3)) h2_c)
  rw [← intervalIntegral.integral_sub hiA hiB]
  exact (intervalIntegral.integral_congr fun θ _ ↦ by ring).trans
    (cylindrical_trig_ibp_zero hU hU_sub hr0.le hrR.le hψ)

end SphericalMeanWave

/-! ### Poisson Formula at the Origin from the Cylindrical Wave Equation -/

section CylindricalPoissonDerivation

private lemma hasDerivAt_char_weighted_integral (w : ℝ → ℝ) {g : ℝ → ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {T τ : ℝ}
    (hU : IsOpen U) (hU_sub : Icc 0 T ×ˢ {τ} ⊆ U) (hτ0 : 0 < τ) (hτT : τ < T)
    (hw : Continuous w) (hg : ∀ p ∈ U, ContDiffAt ℝ 1 (Function.uncurry g) p) :
    HasDerivAt
      (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * g ((T - t) * Real.sin θ) t)
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        w θ * ((-Real.sin θ) * curriedPartialX g ((T - τ) * Real.sin θ) τ +
          curriedPartialY g ((T - τ) * Real.sin θ) τ)) τ := by
  obtain ⟨δ₀, hδ₀, hK⟩ := exists_closedBall_prod_subset hU hU_sub
  set δ : ℝ := min (min (τ / 2) ((T - τ) / 2)) δ₀
  have h := hasDerivAt_weighted_sin_curve_integral (t₀ := τ) (R := T)
    (a := fun t ↦ T - t) (b := fun t ↦ t) (a' := -1) (b' := 1)
    (lt_min (lt_min (half_pos hτ0) (half_pos (sub_pos.mpr hτT))) hδ₀)
    (continuous_const.sub continuous_id) continuous_id
    (fun t ht ↦ by
      have ht' := Metric.mem_closedBall.mp ht
      rw [Real.dist_eq, abs_le] at ht'
      have h12 := min_le_left (min (τ / 2) ((T - τ) / 2)) δ₀
      have h1 : δ ≤ τ / 2 := h12.trans (min_le_left _ _)
      have h2 : δ ≤ (T - τ) / 2 := h12.trans (min_le_right _ _)
      exact ⟨⟨by linarith, by linarith⟩, by
        rintro ⟨s, _⟩ ⟨hs, rfl⟩
        exact hK ⟨hs, Metric.closedBall_subset_closedBall (min_le_right _ _) ht⟩⟩)
    (fun t _ ↦ ((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv (by ring))
    (fun t _ ↦ hasDerivAt_id t) hw hg
  exact h.congr_deriv (intervalIntegral.integral_congr fun θ _ ↦ by ring)

private lemma hasDerivAt_char_energy {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T τ : ℝ}
    (hU : IsOpen U) (hU_sub : Icc 0 T ×ˢ Icc 0 T ⊆ U)
    (hτ0 : 0 < τ) (hτT : τ < T)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hwave : IsCylindricalWaveSolution ψ (Ioo 0 T ×ˢ Ioo 0 T)) :
    HasDerivAt
      (fun t ↦
        (T - t) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ * curriedPartialY ψ ((T - t) * Real.sin θ) t) +
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * ψ ((T - t) * Real.sin θ) t) +
        (T - t) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.sin θ ^ 2 * curriedPartialX ψ ((T - t) * Real.sin θ) t))
      0 τ := by
  set r : ℝ := T - τ
  have hr0 : 0 < r := sub_pos.mpr hτT
  have hrT : r < T := by linarith
  have hsubτ : Icc 0 T ×ˢ {τ} ⊆ U := by
    rintro ⟨s, _⟩ ⟨hs, rfl⟩; exact hU_sub ⟨hs, ⟨hτ0.le, hτT.le⟩⟩
  have hd_r : HasDerivAt (fun t ↦ T - t) (-1) τ :=
    ((hasDerivAt_const τ T).sub (hasDerivAt_id τ)).congr_deriv (by ring)
  have hd1 := hasDerivAt_char_weighted_integral Real.sin hU hsubτ hτ0 hτT Real.continuous_sin
    (fun p hp ↦ contDiffAt_curriedPartialY hU hp hψ)
  have hd2 := hasDerivAt_char_weighted_integral Real.sin hU hsubτ hτ0 hτT Real.continuous_sin
    (fun p hp ↦ (hψ p hp).of_le one_le_two)
  have hd3 := hasDerivAt_char_weighted_integral (fun θ ↦ Real.sin θ ^ 2) hU hsubτ hτ0 hτT
    (Real.continuous_sin.pow 2) (fun p hp ↦ contDiffAt_curriedPartialX hU hp hψ)
  refine (((hd_r.mul hd1).add hd2).add (hd_r.mul hd3)).congr_deriv ?_
  have sx {g : ℝ → ℝ → ℝ} (hg : ∀ p ∈ Icc 0 T ×ˢ {τ}, ContDiffAt ℝ 1 (Function.uncurry g) p) :=
    continuousOn_slice_of_prod (continuousOn_curriedPartialX_of_contDiffAt hg)
  have sy {g : ℝ → ℝ → ℝ} (hg : ∀ p ∈ Icc 0 T ×ˢ {τ}, ContDiffAt ℝ 1 (Function.uncurry g) p) :=
    continuousOn_slice_of_prod (continuousOn_curriedPartialY_of_contDiffAt hg)
  have hψ1 : ∀ p ∈ Icc 0 T ×ˢ {τ}, ContDiffAt ℝ 1 (Function.uncurry ψ) p := fun p hp ↦
    (hψ p (hsubτ hp)).of_le one_le_two
  have hψx1 : ∀ p ∈ Icc 0 T ×ˢ {τ}, ContDiffAt ℝ 1 (Function.uncurry (curriedPartialX ψ)) p :=
    fun p hp ↦ contDiffAt_curriedPartialX hU (hsubτ hp) hψ
  have hψy1 : ∀ p ∈ Icc 0 T ×ˢ {τ}, ContDiffAt ℝ 1 (Function.uncurry (curriedPartialY ψ)) p :=
    fun p hp ↦ contDiffAt_curriedPartialY hU (hsubτ hp) hψ
  have hI_lin (w f₁ f₂ : ℝ → ℝ) (hw : Continuous w) (hf₁ : ContinuousOn f₁ (Icc 0 T))
      (hf₂ : ContinuousOn f₂ (Icc 0 T)) :
      IntervalIntegrable (fun θ ↦ w θ * ((-Real.sin θ) * f₁ (r * Real.sin θ) +
        f₂ (r * Real.sin θ))) volume 0 (Real.pi / 2) := by
    convert (intervalIntegrable_mul_sin_comp (fun θ ↦ w θ * (-Real.sin θ)) hr0.le hrT.le
      (hw.mul Real.continuous_sin.neg) hf₁).add
      (intervalIntegrable_mul_sin_comp w hr0.le hrT.le hw hf₂) using 1; ext θ; ring
  have hi1 := intervalIntegrable_mul_sin_comp Real.sin hr0.le hrT.le Real.continuous_sin (sy hψ1)
  have hi2 := hI_lin Real.sin _ _ Real.continuous_sin (sx hψy1) (sy hψy1)
  have hi3 := hI_lin Real.sin _ _ Real.continuous_sin (sx hψ1) (sy hψ1)
  have hi4 := intervalIntegrable_mul_sin_comp (fun θ ↦ Real.sin θ ^ 2) hr0.le hrT.le
    (Real.continuous_sin.pow 2) (sx hψ1)
  have hi5 := hI_lin (fun θ ↦ Real.sin θ ^ 2) _ _ (Real.continuous_sin.pow 2) (sx hψx1) (sy hψx1)
  have h12 := (hi1.const_mul (-1)).add (hi2.const_mul r)
  have h45 := (hi4.const_mul (-1)).add (hi5.const_mul r)
  rw [show T - τ = r from rfl, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi1.const_mul (-1)) (hi2.const_mul r),
    ← intervalIntegral.integral_add h12 hi3,
    ← intervalIntegral.integral_add (hi4.const_mul (-1)) (hi5.const_mul r),
    ← intervalIntegral.integral_add (h12.add hi3) h45,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_congr_fun measurableSet_Ioo (g := fun θ ↦
      (1 - 2 * Real.sin θ ^ 2) * curriedPartialX ψ (r * Real.sin θ) τ +
      r * Real.sin θ * (1 - Real.sin θ ^ 2) * curriedPartialXX ψ (r * Real.sin θ) τ)
    fun θ hθ ↦ ?_).trans ?_
  · have hs0 : 0 < Real.sin θ :=
      Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
    have hmem_Ioo : (r * Real.sin θ, τ) ∈ Ioo 0 T ×ˢ Ioo 0 T :=
      ⟨⟨mul_pos hr0 hs0, by nlinarith [Real.sin_le_one θ]⟩, ⟨hτ0, hτT⟩⟩
    have hcomm := WaterWave.curriedPartialXY_eq_curriedPartialYX_of_contDiffAt
      (hψ _ (hU_sub ⟨⟨hmem_Ioo.1.1.le, hmem_Ioo.1.2.le⟩, ⟨hτ0.le, hτT.le⟩⟩))
    have hw := hwave (r * Real.sin θ, τ) hmem_Ioo
    have hrs : r * Real.sin θ ≠ 0 := hmem_Ioo.1.1.ne'
    have hxy : curriedPartialX (curriedPartialY ψ) (r * Real.sin θ) τ =
        curriedPartialY (curriedPartialX ψ) (r * Real.sin θ) τ := hcomm
    have hyy : curriedPartialY (curriedPartialY ψ) (r * Real.sin θ) τ =
        curriedPartialX (curriedPartialX ψ) (r * Real.sin θ) τ +
          (r * Real.sin θ)⁻¹ * curriedPartialX ψ (r * Real.sin θ) τ := hw
    have hxx : curriedPartialXX ψ (r * Real.sin θ) τ =
        curriedPartialX (curriedPartialX ψ) (r * Real.sin θ) τ := rfl
    dsimp only; rw [hxy, hyy, hxx]; field_simp [hrs]; ring
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
    exact cylindrical_trig_ibp_zero hU hsubτ hr0.le hrT.le hψ

private lemma continuousOn_char_weighted_integral {w : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {T : ℝ}
    (hT0 : 0 < T) (hw : Continuous w)
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc 0 T ×ˢ Icc 0 T)) :
    ContinuousOn
      (fun t ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2), w θ * g ((T - t) * Real.sin θ) t) (Icc 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let clampT : ℝ → ℝ := fun x ↦ max 0 (min T x)
  have hcomp : Continuous (fun p : Icc 0 T × ℝ ↦
      (clampT ((T - (p.1 : ℝ)) * Real.sin p.2), (p.1 : ℝ))) :=
    ((continuous_const.max (continuous_const.min continuous_id)).comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (Real.continuous_sin.comp continuous_snd))).prodMk
      (continuous_subtype_val.comp continuous_fst)
  have hg_sub : Continuous (fun p : Icc 0 T × ℝ ↦
      g (clampT ((T - (p.1 : ℝ)) * Real.sin p.2)) (p.1 : ℝ)) :=
    continuousOn_univ.mp <| hg.comp hcomp.continuousOn fun p _ ↦
      ⟨⟨le_max_left _ _, max_le hT0.le (min_le_left _ _)⟩, p.1.2⟩
  have hc : Continuous (fun t : Icc 0 T ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
      w θ * g (clampT ((T - (t : ℝ)) * Real.sin θ)) (t : ℝ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((hw.comp continuous_snd).mul hg_sub) 0 (Real.pi / 2)
  convert hc using 1; ext ⟨t, ht⟩; dsimp [domRestrict]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le (by positivity)] at hθ
  have hmem := mul_sin_mem_Icc_of_le (sub_nonneg.mpr ht.2) (by linarith [ht.1]) hθ
  dsimp [clampT]; rw [min_eq_right hmem.2, max_eq_right hmem.1]

/-- Poisson's formula at $\sigma = 0$ for the cylindrical wave equation: if $\psi$ is $C^2$ on an
open neighborhood $U \supseteq [0, R] \times [0, R]$ ($0 < T < R$) and solves
$\partial_\tau^2 \psi = \partial_\sigma^2 \psi + \sigma^{-1}\partial_\sigma \psi$ on
$(0, T) \times (0, T)$, then
$$\psi(0, T) = \frac{d}{dT}\int_0^T \frac{s\psi(s, 0)}{\sqrt{T^2 - s^2}}\,ds +
\int_0^T \frac{s\,\partial_\tau\psi(s, 0)}{\sqrt{T^2 - s^2}}\,ds.$$ -/
theorem cylindricalWave_poisson_at_origin {ψ : ℝ → ℝ → ℝ} {U : Set (ℝ × ℝ)} {T R : ℝ}
    (hU : IsOpen U) (hT0 : 0 < T) (hTR : T < R) (hU_sub : Icc 0 R ×ˢ Icc 0 R ⊆ U)
    (hψ : ∀ p ∈ U, ContDiffAt ℝ 2 (Function.uncurry ψ) p)
    (hwave : IsCylindricalWaveSolution ψ (Ioo 0 T ×ˢ Ioo 0 T)) :
    ψ 0 T =
      deriv (fun t ↦ abelWeightedMoment (fun s ↦ ψ s 0) t) T +
        abelWeightedMoment (fun s ↦ curriedPartialY ψ s 0) T := by
  have hU_sub_T : Icc 0 T ×ˢ Icc 0 T ⊆ U :=
    (Set.prod_mono (Icc_subset_Icc_right hTR.le) (Icc_subset_Icc_right hTR.le)).trans hU_sub
  let E : ℝ → ℝ := fun t ↦
    (T - t) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ * curriedPartialY ψ ((T - t) * Real.sin θ) t) +
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ * ψ ((T - t) * Real.sin θ) t) +
    (T - t) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ 2 * curriedPartialX ψ ((T - t) * Real.sin θ) t)
  have hE_cont : ContinuousOn E (Icc 0 T) := by
    have hψ1 : ∀ p ∈ Icc 0 T ×ˢ Icc 0 T, ContDiffAt ℝ 1 (Function.uncurry ψ) p :=
      fun p hp ↦ (hψ p (hU_sub_T hp)).of_le one_le_two
    have hψ_c : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (Icc 0 T ×ˢ Icc 0 T) :=
      fun p hp ↦ (hψ1 p hp).continuousAt.continuousWithinAt
    exact (((continuous_const.sub continuous_id).continuousOn.mul
      (continuousOn_char_weighted_integral hT0 Real.continuous_sin
        (continuousOn_curriedPartialY_of_contDiffAt hψ1))).add
      (continuousOn_char_weighted_integral hT0 Real.continuous_sin hψ_c)).add
      ((continuous_const.sub continuous_id).continuousOn.mul
        (continuousOn_char_weighted_integral hT0 (Real.continuous_sin.pow 2)
          (continuousOn_curriedPartialX_of_contDiffAt hψ1)))
  have hE_eq : E T = E 0 := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ (0 : ℝ)) hT0 hE_cont
      (fun t ht ↦ hasDerivAt_char_energy hU hU_sub_T ht.1 ht.2 hψ hwave)
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp (by simpa using hc.symm)).resolve_right hT0.ne')
  have hET : E T = ψ 0 T := by
    dsimp [E]; simp only [sub_self, zero_mul, zero_add, add_zero]
    have hsin : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ = 1 := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ -Real.cos θ)
        (fun θ _ ↦ by convert (Real.hasDerivAt_cos θ).neg using 1; ring)
        (Real.continuous_sin.intervalIntegrable 0 (Real.pi / 2))
    rw [intervalIntegral.integral_mul_const, hsin, one_mul]
  have hE0 : E 0 =
      deriv (fun t ↦ abelWeightedMoment (fun s ↦ ψ s 0) t) T +
        abelWeightedMoment (fun s ↦ curriedPartialY ψ s 0) T := by
    dsimp [E]; simp only [sub_zero]
    have hsub0 : Icc 0 R ×ˢ {0} ⊆ U := by
      rintro ⟨s, _⟩ ⟨hs, rfl⟩; exact hU_sub ⟨hs, ⟨le_rfl, (hT0.trans hTR).le⟩⟩
    have hd_mom := (hasDerivAt_cylindricalSphericalMean_r hsub0 hT0 hTR hψ).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hT0) fun t ht ↦
        (cylindricalSphericalMean_eq_abelWeightedMoment ψ ht.le 0).symm)
    rw [hd_mom.deriv, abelWeightedMoment_eq_integral_sin hT0.le]; ring
  linarith

end CylindricalPoissonDerivation

end Papers.arxiv_2304_04975
