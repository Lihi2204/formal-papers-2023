module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhiyong Sun, "A gathering of Barbalat's lemmas and their (unsung) cousins", arXiv:2301.00466
   (v1), https://arxiv.org/abs/2301.00466v1. Original paper copyright (c) 2023 Zhiyong Sun,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_00466.FarkasWegner

import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Barbalat's Lemma and Derivative-$L^\infty$ / $L^2$ Cousins

This module formalizes Sections 2 and 3 of Zhiyong Sun, *A gathering of Barbalat's lemmas and
their (unsung) cousins* (`arXiv:2301.00466v1`), establishing the classical Barbalat lemma via
improper integrals, the bounded-derivative first variation, the $L^2$ and $L^p$ cousins of Tao,
Desoer–Vidyasagar, and Krstić–Kanellakopoulos–Kokotović, and concrete sharpness and non-vacuity
witnesses.

## Main declarations

* `Papers.arxiv_2301_00466.tendsto_zero_of_uniformContinuousOn_of_tendsto_integral`,
  `tendsto_zero_of_uniformContinuousOn_of_exists_tendsto_integral_real`,
  `tendsto_zero_of_uniformContinuousOn_of_exists_tendsto_integral_euclidean`:
  classical Barbalat lemma (Section 2, Lemma 1) for uniformly continuous half-line signals with
  convergent improper integral $\lim_{t \to \infty} \int_0^t f(\tau)\,d\tau$ in Banach spaces,
  $\mathbb{R}$, and Euclidean $\mathbb{R}^n$.
* `Papers.arxiv_2301_00466.tendsto_zero_of_integrableOn_of_hasDerivWithinAt_memLp_top`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_integrableOn_of_bdd_derivWithin_real`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_integrableOn_of_bdd_derivWithin_euclidean`:
  first variation of Barbalat's lemma (Section 2, Lemma 2: $f \in L^1$ and $\dot{f} \in L^\infty
  \implies f(t) \to 0$).
* `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_two_of_hasDerivWithinAt_memLp_top`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_two_of_bdd_derivWithin_real`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_two_of_bdd_derivWithin_euclidean`:
  Tao's $L^2$ alternative (Section 3, Lemma 3: $f \in L^2$ and $\dot{f} \in L^\infty \implies
  f(t) \to 0$).
* `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_two_of_uniformContinuousOn`,
  `isBoundedOnHalfLine_and_memLp_of_ge_two_of_memLp_two_of_uniformContinuousOn`,
  `Papers.arxiv_2301_00466.isBoundedOnHalfLine_and_memLp_of_memLp_two_of_hasDerivWithinAt`,
  `Papers.arxiv_2301_00466.exists_memLp_two_bdd_deriv_not_integrableOn`:
  Section 3 Remark 1 uniform-continuity strengthening, automatic $L^\infty \cap L^p$ ($p \ge 2$)
  membership, and sharpness of $p \ge 2$ via $f(t) = (1 + t)^{-1} \notin L^1([0, \infty))$.
* `Papers.arxiv_2301_00466.isBoundedOnHalfLine_and_tendsto_zero_of_hasDerivWithinAt_memLp_two`,
  `isBoundedOnHalfLine_and_tendsto_zero_of_differentiableOn_of_memLp_two_real`,
  `Papers.arxiv_2301_00466.isBoundedOnHalfLine_and_tendsto_zero_of_memLp_two_euclidean`:
  Desoer–Vidyasagar $H^1$ lemma (Section 3, Lemma 4: $f, \dot{f} \in L^2 \implies f \in L^\infty$
  and $f(t) \to 0$).
* `Papers.arxiv_2301_00466.tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_real`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_euclidean`:
  Krstić–Kanellakopoulos–Kokotović variation (Section 3, Lemma 5: $f, \dot{f} \in L^\infty$ and
  $f \in L^p$ for some $p \in [1, \infty) \implies f(t) \to 0$) via even-power inner-product
  reduction to $L^1$.
* `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_pos_of_hasDerivWithinAt_memLp_top`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_pos_of_bdd_derivWithin_real`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_memLp_pos_of_bdd_derivWithin_euclidean`:
  Tao's sub-$L^1$ generalization (Section 3, Lemma 6 & Remark 2: $f \in L^p$ for $0 < p < \infty$
  and $\dot{f} \in L^\infty \implies f(t) \to 0$).
* `Papers.arxiv_2301_00466.lemma1_oscillatory_non_integrable_witness`:
  conditionally integrable witness $f(t) = ((1 + t)\cos t - \sin t)/(1 + t)^2 \notin L^1$.

## Source correspondence

* `arXiv:2301.00466v1`, Section 2, Lemma 1 (lines 137–140, Khalil 2002):
  `tendsto_zero_of_uniformContinuousOn_of_tendsto_integral`,
  `tendsto_zero_of_uniformContinuousOn_of_exists_tendsto_integral_real`,
  `tendsto_zero_of_uniformContinuousOn_of_exists_tendsto_integral_euclidean`.
* `arXiv:2301.00466v1`, Section 2, Lemma 2 (lines 143–146):
  `tendsto_zero_of_integrableOn_of_hasDerivWithinAt_memLp_top`,
  `tendsto_zero_of_integrableOn_of_bdd_derivWithin_real`,
  `tendsto_zero_of_integrableOn_of_bdd_derivWithin_euclidean`.
* `arXiv:2301.00466v1`, Section 3, Lemma 3 (lines 151–153, Tao 1997) and Remark 1 (lines 154–161):
  `tendsto_zero_of_memLp_two_of_hasDerivWithinAt_memLp_top`,
  `tendsto_zero_of_memLp_two_of_bdd_derivWithin_real`,
  `tendsto_zero_of_memLp_two_of_bdd_derivWithin_euclidean`,
  `tendsto_zero_of_memLp_two_of_uniformContinuousOn`,
  `isBoundedOnHalfLine_and_memLp_of_ge_two_of_memLp_two_of_uniformContinuousOn`,
  `isBoundedOnHalfLine_and_memLp_of_memLp_two_of_hasDerivWithinAt`,
  `exists_memLp_two_bdd_deriv_not_integrableOn`.
* `arXiv:2301.00466v1`, Section 3, Lemma 4 (lines 164–167, Desoer & Vidyasagar 2009):
  `isBoundedOnHalfLine_and_tendsto_zero_of_hasDerivWithinAt_memLp_two`,
  `isBoundedOnHalfLine_and_tendsto_zero_of_differentiableOn_of_memLp_two_real`,
  `isBoundedOnHalfLine_and_tendsto_zero_of_memLp_two_euclidean`.
* `arXiv:2301.00466v1`, Section 3, Lemma 5 (lines 170–172, Krstić et al. 1995, Cor. A.7):
  `tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_real`,
  `tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_euclidean`.
* `arXiv:2301.00466v1`, Section 3, Lemma 6 (, lines 176–178, Tao 2003,
  Lemma 2.15) and Remark 2 (lines 179–183):
  `tendsto_zero_of_memLp_pos_of_hasDerivWithinAt_memLp_top`,
  `tendsto_zero_of_memLp_pos_of_bdd_derivWithin_real`,
  `tendsto_zero_of_memLp_pos_of_bdd_derivWithin_euclidean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00466

open Filter MeasureTheory Set Topology ODE
open scoped ENNReal RealInnerProductSpace

section ClassicalBarbalat

/-- **Barbalat's lemma** (`arXiv:2301.00466v1`, Section 2, Lemma 1; Banach-valued improper-integral
form): if `f : ℝ → E` into a real Banach space is uniformly continuous on `[0, ∞)` and its
primitive `t ↦ ∫ τ in 0..t, f τ` converges to `L` as `t → +∞`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_uniformContinuousOn_of_tendsto_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {L : E}
    (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (hf_int : Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  have hf_cont : ContinuousOn f (Set.Ici 0) := hf_uc.continuousOn
  let g : ℝ → E := fun t ↦ ∫ τ in (0 : ℝ)..t, f τ
  have hg_deriv_Ici0 : ∀ t ≥ (0 : ℝ), HasDerivWithinAt g (f t) (Set.Ici 0) t := fun t ht ↦ by
    let J : Set ℝ := Set.Icc 0 (t + 1)
    have hJ_sub : J ⊆ Set.Ici 0 := fun _ hs ↦ hs.1
    have htJ : Fact (t ∈ J) := ⟨⟨ht, by linarith⟩⟩
    have hf_int_t : IntervalIntegrable f volume 0 t :=
      (hf_cont.mono (by rw [uIcc_of_le ht]; exact fun _ hs ↦ hs.1)).intervalIntegrable
    have hf_meas : StronglyMeasurableAtFilter f (𝓝[J] t) :=
      (hf_cont.mono hJ_sub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    have hf_cwa : ContinuousWithinAt f J t := (hf_cont t ht).mono hJ_sub
    have hdJ : HasDerivWithinAt g (f t) J t :=
      intervalIntegral.integral_hasDerivWithinAt_right hf_int_t hf_meas hf_cwa
    have hJ_nhds : J ∈ 𝓝[Set.Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
        fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact hdJ.mono_of_mem_nhdsWithin hJ_nhds
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    fun t ht ↦ (hg_deriv_Ici0 t ht).continuousWithinAt
  have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt g (f t) (Set.Ici t) t :=
    fun t ht ↦ (hg_deriv_Ici0 t ht).mono (Set.Ici_subset_Ici.mpr ht)
  exact tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hg_cont hf_int hg_deriv hf_uc

/-- **Barbalat's lemma** (`arXiv:2301.00466v1`, Section 2, Lemma 1; scalar improper-integral form):
if `f : ℝ → ℝ` is uniformly continuous on `[0, ∞)` and `lim_{t → ∞} ∫_0^t f(τ) dτ` exists and is
finite, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_uniformContinuousOn_of_exists_tendsto_integral_real
    {f : ℝ → ℝ}
    (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (hf_int : ∃ L : ℝ, Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hf_int
  exact tendsto_zero_of_uniformContinuousOn_of_tendsto_integral hf_uc hL

/-- **Barbalat's lemma** (`arXiv:2301.00466v1`, Section 2, Lemma 1; Euclidean `ℝ^n`
improper-integral form): if `f : ℝ → EuclideanSpace ℝ (Fin n)` is uniformly continuous on
`[0, ∞)` and `lim_{t → ∞} ∫_0^t f(τ) dτ` exists in `ℝ^n`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_uniformContinuousOn_of_exists_tendsto_integral_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_uc : UniformContinuousOn f (Set.Ici 0))
    (hf_int : ∃ L : EuclideanSpace ℝ (Fin n),
      Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := hf_int
  exact tendsto_zero_of_uniformContinuousOn_of_tendsto_integral hf_uc hL

/-- **First variation of Barbalat's lemma** (`arXiv:2301.00466v1`, Section 2, Lemma 2;
Banach-valued `L^1` + `L^∞`-derivative form): if `f : ℝ → E` into a real Banach space is integrable
on `[0, ∞)` and has derivative `f'` within `[0, ∞)` with `f' ∈ L^∞([0, ∞))`, then `f t → 0` as
`t → +∞`. -/
theorem tendsto_zero_of_integrableOn_of_hasDerivWithinAt_memLp_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E}
    (hf_int : IntegrableOn f (Set.Ici 0) volume)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_top : MemLp f' ∞ (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_integrableOn_of_uniformContinuousOn hf_int
    (uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top hderiv hf'_top)

/-- **First variation of Barbalat's lemma** (`arXiv:2301.00466v1`, Section 2, Lemma 2; scalar
form): if `f : ℝ → ℝ` is differentiable and integrable on `[0, ∞)` with bounded half-line
derivative `derivWithin f (Set.Ici 0)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_integrableOn_of_bdd_derivWithin_real
    {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_int : IntegrableOn f (Set.Ici 0) volume)
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_integrableOn_of_uniformContinuousOn hf_int
    (uniformContinuousOn_Ici_of_differentiableOn_isBoundedOnHalfLine_derivWithin hf_diff hf'_bdd)

/-- **First variation of Barbalat's lemma** (`arXiv:2301.00466v1`, Section 2, Lemma 2; Euclidean
`ℝ^n` form): if `f : ℝ → EuclideanSpace ℝ (Fin n)` is differentiable and integrable on `[0, ∞)`
with bounded half-line derivative `derivWithin f (Set.Ici 0)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_integrableOn_of_bdd_derivWithin_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_int : IntegrableOn f (Set.Ici 0) volume)
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_integrableOn_of_uniformContinuousOn hf_int
    (uniformContinuousOn_Ici_of_differentiableOn_isBoundedOnHalfLine_derivWithin hf_diff hf'_bdd)

end ClassicalBarbalat

section BarbalatCousins

/-- **Tao's $L^2$ Barbalat alternative** (`arXiv:2301.00466v1`, Section 3, Lemma 3; Banach-valued
form): if `f : ℝ → E` into a real Banach space belongs to `L^2([0, ∞))` and has half-line
derivative `f' ∈ L^∞([0, ∞))`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_memLp_two_of_hasDerivWithinAt_memLp_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E}
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_top : MemLp f' ∞ (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_memLp_of_uniformContinuousOn two_ne_zero ENNReal.ofNat_ne_top hf_l2
    (uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top hderiv hf'_top)

/-- **Tao's $L^2$ Barbalat alternative** (`arXiv:2301.00466v1`, Section 3, Lemma 3; scalar form):
if `f : ℝ → ℝ` is differentiable on `[0, ∞)`, belongs to `L^2([0, ∞))`, and has bounded half-line
derivative `derivWithin f (Set.Ici 0)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_memLp_two_of_bdd_derivWithin_real
    {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_memLp_of_uniformContinuousOn two_ne_zero ENNReal.ofNat_ne_top hf_l2
    (uniformContinuousOn_Ici_of_differentiableOn_isBoundedOnHalfLine_derivWithin hf_diff hf'_bdd)

/-- **Tao's $L^2$ Barbalat alternative** (`arXiv:2301.00466v1`, Section 3, Lemma 3; Euclidean
`ℝ^n` form): if `f : ℝ → EuclideanSpace ℝ (Fin n)` is differentiable on `[0, ∞)`, belongs to
`L^2([0, ∞))`, and has bounded half-line derivative `derivWithin f (Set.Ici 0)`, then `f t → 0`
as `t → +∞`. -/
theorem tendsto_zero_of_memLp_two_of_bdd_derivWithin_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_memLp_of_uniformContinuousOn two_ne_zero ENNReal.ofNat_ne_top hf_l2
    (uniformContinuousOn_Ici_of_differentiableOn_isBoundedOnHalfLine_derivWithin hf_diff hf'_bdd)

/-- **$L^2$ + uniform continuity Barbalat criterion** (`arXiv:2301.00466v1`, Section 3, Remark 1,
Bullet 1): if `f : ℝ → E` belongs to `L^2([0, ∞))` and is uniformly continuous on `[0, ∞)`, then
`f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_memLp_two_of_uniformContinuousOn
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf_uc : UniformContinuousOn f (Set.Ici 0)) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_memLp_of_uniformContinuousOn two_ne_zero ENNReal.ofNat_ne_top hf_l2 hf_uc

/-- **Automatic $L^\infty \cap L^p$ ($p \ge 2$) membership from $L^2$ and uniform continuity**
(`arXiv:2301.00466v1`, Section 3, Remark 1, Bullets 2–3): any `f : ℝ → E` in `L^2([0, ∞))` that
is uniformly continuous on `[0, ∞)` is bounded on `[0, ∞)`, belongs to `L^\infty([0, ∞))`, and
belongs to `L^p([0, ∞))` for every `p ≥ 2`. -/
theorem isBoundedOnHalfLine_and_memLp_of_ge_two_of_memLp_two_of_uniformContinuousOn
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf_uc : UniformContinuousOn f (Set.Ici 0)) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      ∀ p : ℝ, 2 ≤ p → MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)) := by
  obtain ⟨hbdd, htop, _⟩ :=
    bddAbove_and_memLp_top_and_tendsto_zero_of_memLp_of_uniformContinuousOn
      two_ne_zero ENNReal.ofNat_ne_top hf_l2 hf_uc
  refine ⟨isBoundedOnHalfLine_def f ▸ hbdd, htop, fun p hp ↦ ?_⟩
  have hle : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  exact memLp_of_ge_of_memLp_of_memLp_top two_ne_zero hle hf_l2 htop

/-- **Automatic $L^\infty \cap L^p$ ($p \ge 2$) membership from $f \in L^2$ and
$\dot{f} \in L^\infty$** (`arXiv:2301.00466v1`, Section 3, Remark 1, Bullets 2–3): any
`f : ℝ → E` into a real Banach space in `L^2([0, ∞))` with half-line derivative
`f' ∈ L^\infty([0, ∞))` is bounded on `[0, ∞)`, belongs to `L^\infty([0, ∞))`, and belongs to
`L^p([0, ∞))` for every `p ≥ 2` without assuming `f ∈ L^\infty` a priori. -/
theorem isBoundedOnHalfLine_and_memLp_of_memLp_two_of_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E}
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_top : MemLp f' ∞ (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      ∀ p : ℝ, 2 ≤ p → MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)) :=
  isBoundedOnHalfLine_and_memLp_of_ge_two_of_memLp_two_of_uniformContinuousOn hf_l2
    (uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top hderiv hf'_top)

private lemma not_integrableOn_Ici_add_rpow_of_neg_one_le {s : ℝ} (hs : -1 ≤ s) (hs0 : s ≤ 0) :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 + t) ^ s) (Set.Ici 0) volume := by
  intro hint
  have hint1 : IntegrableOn (fun t : ℝ ↦ (1 + t) ^ s) (Set.Ioi 1) volume :=
    hint.mono_set fun t ht ↦ zero_le_one.trans (mem_Ioi.mp ht).le
  have h2_pos : (0 : ℝ) < 2 ^ s := Real.rpow_pos_of_pos two_pos s
  have hts : IntegrableOn (fun t : ℝ ↦ 2 ^ s * t ^ s) (Set.Ioi 1) volume := by
    refine hint1.mono'
      ((measurable_id.pow_const s).const_mul (2 ^ s)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := mem_Ioi.mp ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have h1t_pos : 0 < 1 + t := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg h2_pos.le (Real.rpow_nonneg ht_pos.le s)),
      ← Real.mul_rpow two_pos.le ht_pos.le]
    have hle : 1 + t ≤ 2 * t := by linarith
    rcases eq_or_lt_of_le hs0 with rfl | hs_neg
    · simp
    · exact Real.rpow_le_rpow_of_nonpos h1t_pos hle hs_neg.le
  have ht_only : IntegrableOn (fun t : ℝ ↦ t ^ s) (Set.Ioi 1) volume :=
    IntegrableOn.congr_fun (hts.const_mul (2 ^ s)⁻¹)
      (fun t _ ↦ inv_mul_cancel_left₀ h2_pos.ne' (t ^ s)) measurableSet_Ioi
  exact not_integrableOn_Ioi_rpow_of_neg_one_le hs ht_only

/-- **Sharpness of the range $p \ge 2$ in $L^2 \cap L^\infty \subseteq L^p$**: the smooth signal
`f(t) = (1 + t)⁻¹` on `[0, ∞)` belongs to `L^2([0, ∞))`, is bounded on `[0, ∞)` with bounded
half-line derivative `derivWithin f (Set.Ici 0)`, yet is not integrable (`∉ L^1([0, ∞))`). -/
theorem exists_memLp_two_bdd_deriv_not_integrableOn :
    ∃ f : ℝ → ℝ,
      DifferentiableOn ℝ f (Set.Ici 0) ∧
      MemLp f 2 (volume.restrict (Set.Ici 0)) ∧
      IsBoundedOnHalfLine (derivWithin f (Set.Ici 0)) ∧
      IsBoundedOnHalfLine f ∧
      ¬ IntegrableOn f (Set.Ici 0) volume := by
  let f : ℝ → ℝ := fun t ↦ (1 + t)⁻¹
  have hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (-((1 + t) ^ 2)⁻¹) (Set.Ici 0) t := by
    intro t ht
    have hne : 1 + t ≠ 0 := by linarith
    have hd : HasDerivAt f (-((1 + t) ^ 2)⁻¹) t := by
      refine (((hasDerivAt_id t).const_add 1).inv hne).congr_deriv ?_
      dsimp only [id]
      field_simp
    exact hd.hasDerivWithinAt
  have hf_diff : DifferentiableOn ℝ f (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).differentiableWithinAt
  have hf_cont : ContinuousOn f (Set.Ici 0) := hf_diff.continuousOn
  have hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, memLp_Ici_iff_integrableOn_rpow_of_continuousOn two_pos hf_cont,
      integrableOn_Ici_iff_integrableOn_Ioi]
    have hint : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ)) (Set.Ioi 0) volume :=
      integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hpos : 0 < 1 + t := by linarith
    change (t + 1) ^ (-2 : ℝ) = ‖(1 + t)⁻¹‖ ^ (2 : ℝ)
    rw [add_comm t 1, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      ← Real.rpow_neg_one (1 + t), ← Real.rpow_mul hpos.le]
    norm_num
  have hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0)) := by
    refine isBoundedOnHalfLine_iff.mpr ⟨1, fun t ht ↦ ?_⟩
    have hd_eq : derivWithin f (Set.Ici 0) t = -((1 + t) ^ 2)⁻¹ :=
      (hderiv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hd_eq, norm_neg, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    have hge : 1 ≤ (1 + t) ^ 2 := by nlinarith
    exact inv_le_one_of_one_le₀ hge
  have hf_bdd : IsBoundedOnHalfLine f := by
    refine isBoundedOnHalfLine_iff.mpr ⟨1, fun t ht ↦ ?_⟩
    have hge : 1 ≤ 1 + t := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hge))]
    exact inv_le_one_of_one_le₀ hge
  have hf_not_int : ¬ IntegrableOn f (Set.Ici 0) volume := by
    intro hint
    refine not_integrableOn_Ici_add_rpow_of_neg_one_le (le_refl (-1)) (by norm_num) ?_
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ici
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hpos : 0 < 1 + t := by linarith
    exact (Real.rpow_neg_one (1 + t)).symm
  exact ⟨f, hf_diff, hf_l2, hf'_bdd, hf_bdd, hf_not_int⟩

/-- **Desoer–Vidyasagar $H^1$ Barbalat lemma** (`arXiv:2301.00466v1`, Section 3, Lemma 4;
Banach-valued form): if `f : ℝ → E` into a real Banach space belongs to `L^2([0, ∞))` and has
half-line derivative `f' ∈ L^2([0, ∞))`, then `f` is bounded on `[0, ∞)`, belongs to
`L^∞([0, ∞))`, and satisfies `f t → 0` as `t → +∞`. -/
theorem isBoundedOnHalfLine_and_tendsto_zero_of_hasDerivWithinAt_memLp_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E}
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_l2 : MemLp f' 2 (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      Tendsto f atTop (𝓝 0) := by
  have hf_uc : UniformContinuousOn f (Set.Ici 0) :=
    uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp one_le_two hderiv hf'_l2
  obtain ⟨hbdd, htop, hlim⟩ :=
    bddAbove_and_memLp_top_and_tendsto_zero_of_memLp_of_uniformContinuousOn
      two_ne_zero ENNReal.ofNat_ne_top hf_l2 hf_uc
  exact ⟨isBoundedOnHalfLine_def f ▸ hbdd, htop, hlim⟩

/-- **Desoer–Vidyasagar $H^1$ Barbalat lemma** (`arXiv:2301.00466v1`, Section 3, Lemma 4; scalar
form): if `f : ℝ → ℝ` is differentiable on `[0, ∞)` and both `f` and
`derivWithin f (Set.Ici 0)` belong to `L^2([0, ∞))`, then `f` is bounded on `[0, ∞)`, belongs to
`L^∞([0, ∞))`, and satisfies `f t → 0` as `t → +∞`. -/
theorem isBoundedOnHalfLine_and_tendsto_zero_of_differentiableOn_of_memLp_two_real
    {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf'_l2 : MemLp (derivWithin f (Set.Ici 0)) 2 (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      Tendsto f atTop (𝓝 0) :=
  isBoundedOnHalfLine_and_tendsto_zero_of_hasDerivWithinAt_memLp_two hf_l2
    (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt) hf'_l2

/-- **Desoer–Vidyasagar $H^1$ Barbalat lemma** (`arXiv:2301.00466v1`, Section 3, Lemma 4; Euclidean
`ℝ^n` form): if `f : ℝ → EuclideanSpace ℝ (Fin n)` is differentiable on `[0, ∞)` and both `f`
and `derivWithin f (Set.Ici 0)` belong to `L^2([0, ∞))`, then `f` is bounded on `[0, ∞)`, belongs
to `L^∞([0, ∞))`, and satisfies `f t → 0` as `t → +∞`. -/
theorem isBoundedOnHalfLine_and_tendsto_zero_of_memLp_two_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_l2 : MemLp f 2 (volume.restrict (Set.Ici 0)))
    (hf'_l2 : MemLp (derivWithin f (Set.Ici 0)) 2 (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      Tendsto f atTop (𝓝 0) :=
  isBoundedOnHalfLine_and_tendsto_zero_of_hasDerivWithinAt_memLp_two hf_l2
    (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt) hf'_l2

/-- Inner-product even-power reduction for Krstić–Kanellakopoulos–Kokotović's variation: setting
`g(t) = (‖f t‖ ^ 2) ^ m` with `m = ⌊p⌋₊ + 1` (`2m > p ≥ 1`) uses `f ∈ L^p`, `f ∈ L^∞`, and
`f' ∈ L^∞` to place `g ∈ L^1([0, ∞))` and `g' ∈ L^∞([0, ∞))`, reducing convergence `f(t) → 0` to
the `L^1` + `L^∞`-derivative first variation. -/
private lemma tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_hilbert
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {p : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_bdd : IsBoundedOnHalfLine f)
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0)))
    (hp : 1 ≤ p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hf_cont : ContinuousOn f (Set.Ici 0) := hf_diff.continuousOn
  have hint_p : IntegrableOn (fun t ↦ ‖f t‖ ^ p) (Set.Ici 0) volume :=
    (memLp_Ici_iff_integrableOn_rpow_of_continuousOn hp_pos hf_cont).mp hf_lp
  obtain ⟨M₀, hM₀⟩ := isBoundedOnHalfLine_iff.mp hf_bdd
  obtain ⟨M₁, hM₁⟩ := isBoundedOnHalfLine_iff.mp hf'_bdd
  let M : ℝ := max M₀ 1
  let K : ℝ := max M₁ 0
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right M₀ 1)
  have hK_nonneg : 0 ≤ K := le_max_right M₁ 0
  have hf_le : ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ M := fun t ht ↦ (hM₀ t ht).trans (le_max_left M₀ 1)
  have hf'_le : ∀ t ≥ (0 : ℝ), ‖derivWithin f (Set.Ici 0) t‖ ≤ K :=
    fun t ht ↦ (hM₁ t ht).trans (le_max_left M₁ 0)
  let m : ℕ := Nat.floor p + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hp_lt_2m : p < ((2 * m : ℕ) : ℝ) := by
    have hlt : p < (m : ℝ) := by
      dsimp [m]
      push_cast
      exact Nat.lt_floor_add_one p
    have hm_le : (m : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
      push_cast
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    exact hlt.trans_le hm_le
  have hsub_pos : 0 < ((2 * m : ℕ) : ℝ) - p := sub_pos.mpr hp_lt_2m
  let g : ℝ → ℝ := fun t ↦ (‖f t‖ ^ 2) ^ m
  let g' : ℝ → ℝ :=
    fun t ↦ (m : ℝ) * (‖f t‖ ^ 2) ^ (m - 1) * (2 * ⟪f t, derivWithin f (Set.Ici 0) t⟫)
  have hg_eq_pow : ∀ t, g t = ‖f t‖ ^ (2 * m) := fun t ↦ by
    dsimp [g]
    rw [← pow_mul]
  have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ici 0) t := fun t ht ↦ by
    have hd_sq : HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 2)
        (2 * ⟪f t, derivWithin f (Set.Ici 0) t⟫) (Set.Ici 0) t :=
      (hf_diff t ht).hasDerivWithinAt.norm_sq
    exact hd_sq.fun_pow m
  have hg_cont : ContinuousOn g (Set.Ici 0) := continuousOn_of_hasDerivWithinAt_Ici hg_deriv
  have hg_int : IntegrableOn g (Set.Ici 0) volume := by
    refine (hint_p.const_mul (M ^ (((2 * m : ℕ) : ℝ) - p))).mono'
      (hg_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [hg_eq_pow t, Real.norm_of_nonneg (pow_nonneg (norm_nonneg (f t)) _)]
    rcases eq_or_lt_of_le (norm_nonneg (f t)) with h0 | hpos
    · rw [← h0, zero_pow (Nat.mul_pos two_pos hm_pos).ne']
      positivity
    · calc ‖f t‖ ^ (2 * m)
          = ‖f t‖ ^ (((2 * m : ℕ) : ℝ)) := (Real.rpow_natCast ‖f t‖ (2 * m)).symm
        _ = ‖f t‖ ^ (((2 * m : ℕ) : ℝ) - p + p) := by rw [sub_add_cancel]
        _ = ‖f t‖ ^ (((2 * m : ℕ) : ℝ) - p) * ‖f t‖ ^ p :=
            Real.rpow_add hpos _ p
        _ ≤ M ^ (((2 * m : ℕ) : ℝ) - p) * ‖f t‖ ^ p := by
            gcongr
            exact hf_le t ht
  have hg'_bdd : BddAbove ((fun t ↦ ‖g' t‖) '' Set.Ici 0) := by
    refine ⟨2 * (m : ℝ) * (M ^ 2) ^ (m - 1) * (M * K), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hinner : |⟪f t, derivWithin f (Set.Ici 0) t⟫| ≤ M * K :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hf_le t ht) (hf'_le t ht) (norm_nonneg _) hM_pos.le)
    have hsq_le : ‖f t‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (f t)) (hf_le t ht) 2
    have hpow_le : (‖f t‖ ^ 2) ^ (m - 1) ≤ (M ^ 2) ^ (m - 1) :=
      pow_le_pow_left₀ (sq_nonneg _) hsq_le (m - 1)
    change ‖g' t‖ ≤ 2 * (m : ℝ) * (M ^ 2) ^ (m - 1) * (M * K)
    rw [Real.norm_eq_abs]
    dsimp only [g']
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg m),
      abs_of_nonneg (pow_nonneg (sq_nonneg _) _), abs_of_nonneg two_pos.le]
    calc (m : ℝ) * (‖f t‖ ^ 2) ^ (m - 1) * (2 * |⟪f t, derivWithin f (Set.Ici 0) t⟫|)
        ≤ (m : ℝ) * (M ^ 2) ^ (m - 1) * (2 * (M * K)) := by
          gcongr
      _ = 2 * (m : ℝ) * (M ^ 2) ^ (m - 1) * (M * K) := by ring
  have hg'_top : MemLp g' ∞ (volume.restrict (Set.Ici 0)) :=
    memLp_top_Ici_of_hasDerivWithinAt_of_bddAbove hg_deriv hg'_bdd
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_integrableOn_of_hasDerivWithinAt_memLp_top hg_int hg_deriv hg'_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg_lim (ε ^ (2 * m))
    (pow_pos hε (2 * m))
  refine ⟨T, fun t ht ↦ ?_⟩
  have hgt : ‖f t‖ ^ (2 * m) < ε ^ (2 * m) := by
    have h1 := hT t ht
    rwa [hg_eq_pow t, Real.dist_eq, sub_zero,
      abs_of_nonneg (pow_nonneg (norm_nonneg (f t)) _)] at h1
  rw [dist_zero_right]
  by_contra hge
  have hle : ε ^ (2 * m) ≤ ‖f t‖ ^ (2 * m) :=
    pow_le_pow_left₀ hε.le (not_lt.mp hge) (2 * m)
  linarith

/-- **Krstić–Kanellakopoulos–Kokotović variation of Barbalat's lemma** (`arXiv:2301.00466v1`,
Section 3, Lemma 5; scalar form): if `f : ℝ → ℝ` is differentiable on `[0, ∞)`, both `f` and
`derivWithin f (Set.Ici 0)` are bounded on `[0, ∞)`, and `f ∈ L^p([0, ∞))` for some
`p ∈ [1, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_real
    {f : ℝ → ℝ} {p : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_bdd : IsBoundedOnHalfLine f)
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0)))
    (hp : 1 ≤ p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_hilbert
    hf_diff hf_bdd hf'_bdd hp hf_lp

/-- **Krstić–Kanellakopoulos–Kokotović variation of Barbalat's lemma** (`arXiv:2301.00466v1`,
Section 3, Lemma 5; Euclidean `ℝ^n` form): if `f : ℝ → EuclideanSpace ℝ (Fin n)` is
differentiable on `[0, ∞)`, both `f` and `derivWithin f (Set.Ici 0)` are bounded on `[0, ∞)`, and
`f ∈ L^p([0, ∞))` for some `p ∈ [1, ∞)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf_bdd : IsBoundedOnHalfLine f)
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0)))
    (hp : 1 ≤ p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_isBoundedOnHalfLine_of_memLp_ge_one_hilbert
    hf_diff hf_bdd hf'_bdd hp hf_lp

/-- **Tao's $L^p$ Barbalat lemma for $0 < p < \infty$** (`arXiv:2301.00466v1`, Section 3, Lemma 6 &
Remark 2; Banach-valued form): if `f : ℝ → E` into a real Banach space belongs to `L^p([0, ∞))`
for some `0 < p` and has half-line derivative `f' ∈ L^∞([0, ∞))`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_memLp_pos_of_hasDerivWithinAt_memLp_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {p : ℝ} (hp : 0 < p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_top : MemLp f' ∞ (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_memLp_real_of_uniformContinuousOn hp hf_lp
    (uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top hderiv hf'_top)

/-- **Tao's $L^p$ Barbalat lemma for $0 < p < \infty$** (`arXiv:2301.00466v1`, Section 3, Lemma 6 &
Remark 2; scalar form): if `f : ℝ → ℝ` is differentiable on `[0, ∞)`, belongs to `L^p([0, ∞))`
for some `0 < p`, and has bounded half-line derivative `derivWithin f (Set.Ici 0)`, then
`f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_memLp_pos_of_bdd_derivWithin_real
    {f : ℝ → ℝ} {p : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hp : 0 < p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)))
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_memLp_real_of_uniformContinuousOn hp hf_lp
    (uniformContinuousOn_Ici_of_differentiableOn_isBoundedOnHalfLine_derivWithin hf_diff hf'_bdd)

/-- **Tao's $L^p$ Barbalat lemma for $0 < p < \infty$** (`arXiv:2301.00466v1`, Section 3, Lemma 6 &
Remark 2; Euclidean `ℝ^n` form): if `f : ℝ → EuclideanSpace ℝ (Fin n)` is differentiable on
`[0, ∞)`, belongs to `L^p([0, ∞))` for some `0 < p`, and has bounded half-line derivative
`derivWithin f (Set.Ici 0)`, then `f t → 0` as `t → +∞`. -/
theorem tendsto_zero_of_memLp_pos_of_bdd_derivWithin_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hp : 0 < p)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)))
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_zero_of_memLp_real_of_uniformContinuousOn hp hf_lp
    (uniformContinuousOn_Ici_of_differentiableOn_isBoundedOnHalfLine_derivWithin hf_diff hf'_bdd)

end BarbalatCousins

section Witnesses

private lemma not_integrableOn_cos_div_one_add :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.cos t / (1 + t)) (Set.Ici 0) volume := by
  intro hcos_int
  have hcos_norm : IntegrableOn (fun t : ℝ ↦ ‖Real.cos t / (1 + t)‖) (Set.Ici 0) volume :=
    hcos_int.norm
  let J : ℕ → Set ℝ :=
    fun k ↦ Set.Icc (2 * Real.pi * (k : ℝ)) (2 * Real.pi * (k : ℝ) + Real.pi / 3)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hJ_sub : ∀ k : ℕ, J k ⊆ Set.Ici 0 := fun k t ht ↦
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (k : ℝ)).trans ht.1
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := by
    have hord : ∀ i j : ℕ, i < j → ∀ t : ℝ, t ∈ J i → t ∈ J j → False := by
      intro i j hlt t hti htj
      have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have h1 : t ≤ 2 * Real.pi * (i : ℝ) + Real.pi / 3 := hti.2
      have h2 : 2 * Real.pi * ((i : ℝ) + 1) ≤ t :=
        (mul_le_mul_of_nonneg_left hij1 (by positivity)).trans htj.1
      linarith
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro t ⟨hti, htj⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hord i j hlt t hti htj
    · exact hord j i hgt t htj hti
  have hJ_lb : ∀ k : ℕ, 1 / (12 * ((k : ℝ) + 1)) ≤
      ∫ t in J k, ‖Real.cos t / (1 + t)‖ := by
    intro k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let c : ℝ := 1 / (4 * Real.pi * ((k : ℝ) + 1))
    have hpt : ∀ t ∈ J k, c ≤ ‖Real.cos t / (1 + t)‖ := by
      intro t ht
      let u : ℝ := t - 2 * Real.pi * (k : ℝ)
      have hu0 : 0 ≤ u := sub_nonneg.mpr ht.1
      have hu1 : u ≤ Real.pi / 3 := by dsimp [u]; linarith [ht.2]
      have hcos_eq : Real.cos t = Real.cos u := by
        have ht_eq : t = u + (k : ℝ) * (2 * Real.pi) := by dsimp [u]; ring
        rw [ht_eq, Real.cos_add_nat_mul_two_pi]
      have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos u := by
        rw [← Real.cos_pi_div_three]
        exact Real.antitoneOn_cos ⟨hu0, by linarith⟩ ⟨by positivity, by linarith⟩ hu1
      have ht0 : 0 ≤ t := mem_Ici.mp (hJ_sub k ht)
      have h1t_pos : 0 < 1 + t := by linarith
      have h1t_le : 1 + t ≤ 2 * Real.pi * ((k : ℝ) + 1) := by
        have hpi3 : 1 + Real.pi / 3 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
        linarith [ht.2]
      have hcos_nn : 0 ≤ Real.cos u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hcos_ge
      rw [hcos_eq, norm_div, Real.norm_of_nonneg hcos_nn, Real.norm_of_nonneg h1t_pos.le]
      calc c = (1 / 2) / (2 * Real.pi * ((k : ℝ) + 1)) := by dsimp [c]; field_simp; ring
        _ ≤ Real.cos u / (2 * Real.pi * ((k : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hcos_ge (by positivity)
        _ ≤ Real.cos u / (1 + t) :=
            div_le_div_of_nonneg_left hcos_nn h1t_pos h1t_le
    have hmono := setIntegral_mono_on (integrableOn_const (by simp [J]))
      (hcos_norm.mono_set (hJ_sub k)) measurableSet_Icc hpt
    have hconst_val : ∫ _ in J k, c = 1 / (12 * ((k : ℝ) + 1)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]
      dsimp [c]; field_simp; ring
    linarith
  have hsum_bdd : ∀ N : ℕ,
      (1 / 12 : ℝ) * (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)) ≤
        ∫ t in Set.Ici 0, ‖Real.cos t / (1 + t)‖ := by
    intro N
    have hunion_sub : (⋃ k ∈ Finset.range N, J k) ⊆ Set.Ici 0 :=
      Set.iUnion₂_subset fun k _ ↦ hJ_sub k
    have hsum_le : ∑ k ∈ Finset.range N, (1 / (12 * ((k : ℝ) + 1))) ≤
        ∑ k ∈ Finset.range N, ∫ t in J k, ‖Real.cos t / (1 + t)‖ :=
      Finset.sum_le_sum fun k _ ↦ hJ_lb k
    have hunion_eq : (∑ k ∈ Finset.range N, ∫ t in J k, ‖Real.cos t / (1 + t)‖) =
        ∫ t in (⋃ k ∈ Finset.range N, J k), ‖Real.cos t / (1 + t)‖ :=
      (integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Icc)
        (hJ_disj.set_pairwise _)
        (fun k _ ↦ hcos_norm.mono_set (hJ_sub k))).symm
    have hunion_le : ∫ t in (⋃ k ∈ Finset.range N, J k), ‖Real.cos t / (1 + t)‖ ≤
        ∫ t in Set.Ici 0, ‖Real.cos t / (1 + t)‖ :=
      setIntegral_mono_set hcos_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hunion_sub.eventuallySubset
    have hfactor : (1 / 12 : ℝ) * (∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)) =
        ∑ k ∈ Finset.range N, (1 / (12 * ((k : ℝ) + 1))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ one_div_mul_one_div 12 ((k : ℝ) + 1)
    linarith
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
    (12 * (∫ t in Set.Ici 0, ‖Real.cos t / (1 + t)‖) + 1)).exists
  linarith [hsum_bdd N]

/-- **Oscillatory non-integrable witness for the improper-integral Barbalat lemma**: the signal
`f(t) = ((1 + t) * cos t - sin t) / (1 + t) ^ 2` satisfies `f 0 = 1`, is uniformly continuous on
`[0, ∞)`, is not Lebesgue integrable on `[0, ∞)`, has primitive
`∫ τ in 0..t, f τ = sin t / (1 + t) → 0` for `t ≥ 0`, and converges to `0` as `t → +∞`. -/
theorem lemma1_oscillatory_non_integrable_witness :
    let f : ℝ → ℝ := fun t ↦ ((1 + t) * Real.cos t - Real.sin t) / (1 + t) ^ 2
    f 0 = 1 ∧
      UniformContinuousOn f (Set.Ici 0) ∧
      ¬ IntegrableOn f (Set.Ici 0) volume ∧
      (∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, f τ = Real.sin t / (1 + t)) ∧
      Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 0) ∧
      Tendsto f atTop (𝓝 0) := by
  intro f
  have hf0 : f 0 = 1 := by simp [f]
  have hf_split : ∀ t ≥ (0 : ℝ), f t = Real.cos t / (1 + t) - Real.sin t / (1 + t) ^ 2 := by
    intro t ht
    have hne : 1 + t ≠ 0 := by linarith
    dsimp [f]; field_simp
  let f' : ℝ → ℝ := fun t ↦
    -Real.sin t / (1 + t) - 2 * Real.cos t / (1 + t) ^ 2 +
      2 * Real.sin t / (1 + t) ^ 3
  have hf_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t := by
    intro t ht
    have hne : 1 + t ≠ 0 := by linarith
    have h1t : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hd_num := ((h1t.mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t))
    have hd_quot := hd_num.div (h1t.pow 2) (pow_ne_zero 2 hne)
    refine hd_quot.hasDerivWithinAt.congr_deriv ?_
    dsimp [f']; field_simp; ring
  have hf'_bdd : BddAbove ((fun t ↦ ‖f' t‖) '' Set.Ici 0) := by
    refine ⟨5, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 : 1 ≤ 1 + t := by linarith [mem_Ici.mp ht]
    have hb1 : ‖-Real.sin t / (1 + t)‖ ≤ 1 := by
      rw [norm_div, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
      exact (div_le_one (by linarith)).mpr ((Real.abs_sin_le_one t).trans h1)
    have hb2 : ‖2 * Real.cos t / (1 + t) ^ 2‖ ≤ 2 := by
      rw [norm_div, norm_mul, Real.norm_of_nonneg two_pos.le, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity)]
      exact div_le_of_le_mul₀ (by positivity) two_pos.le
        (by nlinarith [Real.abs_cos_le_one t])
    have hb3 : ‖2 * Real.sin t / (1 + t) ^ 3‖ ≤ 2 := by
      rw [norm_div, norm_mul, Real.norm_of_nonneg two_pos.le, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity)]
      exact div_le_of_le_mul₀ (by positivity) two_pos.le
        (by nlinarith [Real.abs_sin_le_one t])
    dsimp [f']
    calc ‖-Real.sin t / (1 + t) - 2 * Real.cos t / (1 + t) ^ 2 +
            2 * Real.sin t / (1 + t) ^ 3‖
        ≤ ‖-Real.sin t / (1 + t) - 2 * Real.cos t / (1 + t) ^ 2‖ +
            ‖2 * Real.sin t / (1 + t) ^ 3‖ := norm_add_le _ _
      _ ≤ ‖-Real.sin t / (1 + t)‖ + ‖2 * Real.cos t / (1 + t) ^ 2‖ +
            ‖2 * Real.sin t / (1 + t) ^ 3‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 1 + 2 + 2 := by linarith
      _ = 5 := by norm_num
  have hf_uc : UniformContinuousOn f (Set.Ici 0) :=
    uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top hf_deriv
      (memLp_top_Ici_of_hasDerivWithinAt_of_bddAbove hf_deriv hf'_bdd)
  have hf_prim : ∀ t ≥ 0, ∫ τ in (0 : ℝ)..t, f τ = Real.sin t / (1 + t) := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.Ici 0 := by rw [uIcc_of_le ht]; exact fun _ hs ↦ hs.1
    have hprim_deriv : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivAt (fun s : ℝ ↦ Real.sin s / (1 + s)) (f τ) τ := by
      intro τ hτ
      have hne : 1 + τ ≠ 0 := by linarith [mem_Ici.mp (hsub hτ)]
      refine ((Real.hasDerivAt_sin τ).div ((hasDerivAt_id τ).const_add 1) hne).congr_deriv ?_
      dsimp [f]; ring
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hprim_deriv
      (hf_uc.continuousOn.mono hsub).intervalIntegrable
  have hf_int_lim : Tendsto (fun t ↦ ∫ τ in (0 : ℝ)..t, f τ) atTop (𝓝 0) := by
    have hsin_lim : Tendsto (fun t : ℝ ↦ Real.sin t / (1 + t)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ (1 + t)⁻¹) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hpos : 0 < 1 + t := by linarith
        rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hpos.le, ← one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) hpos.le
      · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    exact hsin_lim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hf_prim t ht).symm)
  have hf_not_int : ¬ IntegrableOn f (Set.Ici 0) volume := by
    intro hf_int
    have hsin_int : IntegrableOn (fun t : ℝ ↦ Real.sin t / (1 + t) ^ 2) (Set.Ici 0) volume := by
      have hrpow_int : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ)) (Set.Ici 0) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
      refine hrpow_int.mono'
        ((Real.continuous_sin.continuousOn.div
          ((continuous_const.add continuous_id).pow 2).continuousOn
          fun t ht ↦ pow_ne_zero 2 (by dsimp; linarith [mem_Ici.mp ht])).aestronglyMeasurable
          measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have hpos : 0 < 1 + t := by linarith [mem_Ici.mp ht]
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        add_comm t 1, Real.rpow_neg hpos.le, Real.rpow_ofNat, ← one_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) (by positivity)
    refine not_integrableOn_cos_div_one_add ?_
    refine (hf_int.add hsin_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ici
    change f t + Real.sin t / (1 + t) ^ 2 = Real.cos t / (1 + t)
    rw [hf_split t (mem_Ici.mp ht), sub_add_cancel]
  exact ⟨hf0, hf_uc, hf_not_int, hf_prim, hf_int_lim,
    tendsto_zero_of_uniformContinuousOn_of_tendsto_integral hf_uc hf_int_lim⟩

end Witnesses

end Papers.arxiv_2301_00466
