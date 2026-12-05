module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhiyong Sun, "A gathering of Barbalat's lemmas and their (unsung) cousins", arXiv:2301.00466
   (v1), https://arxiv.org/abs/2301.00466v1. Original paper copyright (c) 2023 Zhiyong Sun,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2301_00466.HalfLineLp

import PaperLib.Analysis.ODE.BarbalatSplit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $L^q$-Derivative Uniform Continuity and the Farkas–Wegner Barbalat Theorem

This module formalizes the Hölder and uniform continuity engine for half-line signals with
derivatives in $L^q([0, \infty))$ ($q \in [1, \infty]$) together with Section 4 (Lemma 7 and
Remark 3) of Zhiyong Sun, *A gathering of Barbalat's lemmas and their (unsung) cousins*
(`arXiv:2301.00466v1`):

1. **Uniform and Hölder continuity from $L^q$ derivatives**:
   $(1 - 1/q)$-Hölder continuity on $[0, \infty)$ for $\dot{f} \in L^q([0, \infty))$
   ($1 < q < \infty$) and unified uniform continuity on $[0, \infty)$ for all $q \in [1, \infty]$.
2. **Farkas–Wegner Barbalat lemma (Lemma 7)**:
   for $p \in [1, \infty)$ and $q \in (1, \infty]$, $f \in L^p([0, \infty))$ and
   $\dot{f} \in L^q([0, \infty))$ imply $f \in L^\infty([0, \infty))$, uniform continuity on
   $[0, \infty)$, and $\lim_{t \to \infty} f(t) = 0$ (in Banach spaces, $\mathbb{R}$, and
   Euclidean $\mathbb{R}^n$).
3. **Remark 3 extensions ($q = 1$ limit formula, Remark 3 Bullet 3, and $p \in (0, \infty)$)**:
   existence and formula $f(0) + \int_0^\infty \dot{f}(s)\,ds$ for $\lim_{t \to \infty} f(t)$
   when $\dot{f} \in L^1([0, \infty))$, direct vanishing via asymptotic limit existence when
   $f \in L^p([0, \infty))$ ($0 < p < \infty$), and the unified $L^p$–$L^q$ theorem for all
   $p \in (0, \infty)$ and $q \in [1, \infty]$.
4. **Algebraic sub-$L^2$ witness**:
   $f(t) = (1 + t)^{-1/2} \notin L^1 \cup L^2$ with $f \in L^4$, $\dot{f} \in L^2 \cap L^\infty$,
   and $f(t) \to 0$.

## Main declarations

* `Papers.arxiv_2301_00466.uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top`,
  `uniformContinuousOn_Ici_of_differentiableOn_isBoundedOnHalfLine_derivWithin`,
  `Papers.arxiv_2301_00466.norm_sub_le_eLpNorm_mul_rpow_of_hasDerivWithinAt`,
  `Papers.arxiv_2301_00466.uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp`:
  Hölder increment bound and uniform continuity on $[0, \infty)$ for $\dot{f} \in L^q([0, \infty))$.
* `Papers.arxiv_2301_00466.bdd_and_uc_and_tendsto_zero_of_memLp_of_hasDerivWithinAt`,
  `Papers.arxiv_2301_00466.bdd_and_uc_and_tendsto_zero_of_differentiableOn_real`,
  `Papers.arxiv_2301_00466.bdd_and_uc_and_tendsto_zero_of_differentiableOn_euclidean`:
  Farkas–Wegner Barbalat lemma (Lemma 7) for $p \in [1, \infty)$, $q \in (1, \infty]$.
* `Papers.arxiv_2301_00466.tendsto_add_setIntegral_of_hasDerivWithinAt_of_integrableOn`,
  `Papers.arxiv_2301_00466.exists_tendsto_of_hasDerivWithinAt_of_integrableOn`,
  `Papers.arxiv_2301_00466.tendsto_zero_of_hasDerivWithinAt_of_integrableOn_of_memLp`,
  `bdd_and_uc_and_tendsto_zero_of_memLp_of_hasDerivWithinAt_ge_one`,
  `bdd_and_uc_and_tendsto_zero_of_memLp_pos_of_hasDerivWithinAt_ge_one`:
  Section 4 Remark 3 $q = 1$ limit existence, direct limit-vanishing (Bullet 3), and unified
  $p \in (0, \infty)$, $q \in [1, \infty]$ Barbalat theorems.
* `Papers.arxiv_2301_00466.farkas_wegner_sub_l2_algebraic_witness`:
  active sub-$L^2$ algebraic decay witness.

## Source correspondence

* `arXiv:2301.00466v1`, Section 4, Lemma 7:
  `bdd_and_uc_and_tendsto_zero_of_memLp_of_hasDerivWithinAt`,
  `bdd_and_uc_and_tendsto_zero_of_differentiableOn_real`,
  `bdd_and_uc_and_tendsto_zero_of_differentiableOn_euclidean`.
* `arXiv:2301.00466v1`, Section 4, Remark 3, Bullet 3 ($q = 1$ limit existence and vanishing):
  `tendsto_add_setIntegral_of_hasDerivWithinAt_of_integrableOn`,
  `exists_tendsto_of_hasDerivWithinAt_of_integrableOn`,
  `tendsto_zero_of_hasDerivWithinAt_of_integrableOn_of_memLp`,
  `bdd_and_uc_and_tendsto_zero_of_memLp_of_hasDerivWithinAt_ge_one`.
* `arXiv:2301.00466v1`, Section 4, Remark 3, Bullet 5 ($p \in (0, \infty)$ relaxation):
  `bdd_and_uc_and_tendsto_zero_of_memLp_pos_of_hasDerivWithinAt_ge_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00466

open Filter MeasureTheory Set Topology ODE
open scoped ENNReal

section DerivativeLqUniformContinuity

/-- Sufficient condition for half-line uniform continuity (`L^∞` derivative form): if `f : ℝ → E`
into a real Banach space has half-line derivative `f' t` within `[0, ∞)` for all `t ≥ 0` and
`f' ∈ L^∞([0, ∞))`, then `f` is uniformly continuous on `[0, ∞)`. -/
theorem uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E}
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_top : MemLp f' ∞ (volume.restrict (Set.Ici 0))) :
    UniformContinuousOn f (Set.Ici 0) := by
  refine uniformContinuousOn_of_hasDerivWithinAt_add (ξ := 0) (ν := f')
    (continuousOn_of_hasDerivWithinAt_Ici hderiv) (fun t ht ↦ ?_) integrableOn_zero hf'_top
  have hsub : Set.Ioi t ⊆ Set.Ici 0 := fun s hs ↦ ht.le.trans (mem_Ioi.mp hs).le
  simpa using (hderiv t ht.le).mono hsub

/-- Sufficient condition for half-line uniform continuity (`DifferentiableOn` and pointwise bounded
derivative form): if `f : ℝ → E` into a real Banach space is differentiable on `[0, ∞)` and
`derivWithin f (Set.Ici 0)` is bounded on `[0, ∞)`, then `f` is uniformly continuous on `[0, ∞)`. -/
theorem uniformContinuousOn_Ici_of_differentiableOn_isBoundedOnHalfLine_derivWithin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0))) :
    UniformContinuousOn f (Set.Ici 0) := by
  have hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (derivWithin f (Set.Ici 0) t) (Set.Ici 0) t :=
    fun t ht ↦ (hf_diff t ht).hasDerivWithinAt
  have hbdd : BddAbove ((fun t ↦ ‖derivWithin f (Set.Ici 0) t‖) '' Set.Ici 0) :=
    (isBoundedOnHalfLine_def (derivWithin f (Set.Ici 0))) ▸ hf'_bdd
  exact uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top hderiv
    (memLp_top_Ici_of_hasDerivWithinAt_of_bddAbove hderiv hbdd)

private lemma intervalIntegrable_of_memLp_ge_one_Ici {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hg : MemLp g q (volume.restrict (Set.Ici 0))) {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    IntervalIntegrable g volume b c := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc]
  have hsub : Set.Icc b c ⊆ Set.Ici 0 := fun _ ht ↦ hb.trans ht.1
  have hg_cc : MemLp g q (volume.restrict (Set.Icc b c)) :=
    hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (Set.Icc b c)) := ⟨by simp⟩
  exact memLp_one_iff_integrable.mp (hg_cc.mono_exponent hq)

private lemma integral_eq_sub_of_hasDerivWithinAt_Ici_of_memLp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_lq : MemLp f' q (volume.restrict (Set.Ici 0)))
    {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) :
    ∫ t in b..c, f' t = f c - f b := by
  have hf_cont : ContinuousOn f (Set.Ici 0) := continuousOn_of_hasDerivWithinAt_Ici hderiv
  have hsub : Set.Icc b c ⊆ Set.Ici 0 := fun _ ht ↦ hb.trans ht.1
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hbc (hf_cont.mono hsub)
    (fun t ht ↦ (hderiv t (hb.trans ht.1.le)).mono
      fun s hs ↦ (hb.trans ht.1.le).trans (mem_Ioi.mp hs).le)
    (intervalIntegrable_of_memLp_ge_one_Ici hq hf'_lq hb hbc)

/-- **Hölder increment estimate from an $L^q$ derivative** (`1 < q < ∞`): if `f : ℝ → E` into a
real Banach space has derivative `f' t` within `[0, ∞)` for all `t ≥ 0` and
`f' ∈ L^q([0, ∞))` for `1 < q`, then for all `0 ≤ b ≤ c`,
`‖f c - f b‖ ≤ ‖f'‖_{L^q([0, ∞))} * (c - b) ^ (1 - 1 / q)`. -/
theorem norm_sub_le_eLpNorm_mul_rpow_of_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {q b c : ℝ}
    (hq : 1 < q) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_lq : MemLp f' (ENNReal.ofReal q) (volume.restrict (Set.Ici 0))) :
    ‖f c - f b‖ ≤
      (eLpNorm f' (ENNReal.ofReal q) (volume.restrict (Set.Ici 0))).toReal *
        (c - b) ^ (1 - 1 / q) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hexp_pos : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq_pos).mpr hq)
  set q_enn : ℝ≥0∞ := ENNReal.ofReal q
  have hq_ge_one : 1 ≤ q_enn := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.le
  have hftc : ∫ t in b..c, f' t = f c - f b :=
    integral_eq_sub_of_hasDerivWithinAt_Ici_of_memLp hq_ge_one hderiv hf'_lq hb hbc
  set μ : Measure ℝ := volume.restrict (Set.Icc b c)
  have hsub : Set.Icc b c ⊆ Set.Ici 0 := fun _ ht ↦ hb.trans ht.1
  have hf'_cc : MemLp f' q_enn μ :=
    hf'_lq.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hf'_int : Integrable f' μ := memLp_one_iff_integrable.mp (hf'_cc.mono_exponent hq_ge_one)
  have hnorm_le_l1 : ‖f c - f b‖ ≤ (eLpNorm f' 1 μ).toReal := by
    have h1 : ‖f c - f b‖ ≤ ∫ t in Set.Icc b c, ‖f' t‖ := by
      rw [← hftc, intervalIntegral.integral_of_le hbc, ← integral_Icc_eq_integral_Ioc]
      exact norm_integral_le_integral_norm f'
    have h2 : ∫ t in Set.Icc b c, ‖f' t‖ = (eLpNorm f' 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm hf'_int.aestronglyMeasurable]
      exact integral_norm_eq_lintegral_eNorm hf'_int.aestronglyMeasurable
    exact h1.trans_eq h2
  have hholder : eLpNorm f' 1 μ ≤
      eLpNorm f' q_enn (volume.restrict (Set.Ici 0)) *
        ENNReal.ofReal (c - b) ^ (1 - 1 / q) := by
    have hstep := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq_ge_one hf'_cc.aestronglyMeasurable
    have hvol : μ Set.univ = ENNReal.ofReal (c - b) := by
      simp [μ, Real.volume_Icc]
    have htoReal : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / q_enn.toReal = 1 - 1 / q := by
      simp [q_enn, ENNReal.toReal_ofReal hq_pos.le]
    rw [hvol, htoReal] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (eLpNorm_mono_measure f' (Measure.restrict_mono hsub le_rfl)) zero_le)
  have hrhs_fin : eLpNorm f' q_enn (volume.restrict (Set.Ici 0)) *
      ENNReal.ofReal (c - b) ^ (1 - 1 / q) ≠ ∞ :=
    ENNReal.mul_ne_top hf'_lq.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg hexp_pos.le ENNReal.ofReal_ne_top)
  calc ‖f c - f b‖
      ≤ (eLpNorm f' 1 μ).toReal := hnorm_le_l1
    _ ≤ (eLpNorm f' q_enn (volume.restrict (Set.Ici 0)) *
          ENNReal.ofReal (c - b) ^ (1 - 1 / q)).toReal :=
        ENNReal.toReal_mono hrhs_fin hholder
    _ = (eLpNorm f' q_enn (volume.restrict (Set.Ici 0))).toReal *
          (c - b) ^ (1 - 1 / q) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hbc)]

/-- **Unified half-line uniform continuity from an $L^q$ derivative** (`q ∈ [1, ∞]`): if
`f : ℝ → E` into a real Banach space has derivative `f' t` within `[0, ∞)` for all `t ≥ 0` and
`f' ∈ L^q([0, ∞))` for some `1 ≤ q` (`q : ℝ≥0∞`), then `f` is uniformly continuous on `[0, ∞)`. -/
theorem uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_lq : MemLp f' q (volume.restrict (Set.Ici 0))) :
    UniformContinuousOn f (Set.Ici 0) := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · exact uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp_top hderiv hf'_lq
  rcases eq_or_lt_of_le hq with rfl | hq_gt
  · have hf'_int : IntegrableOn f' (Set.Ici 0) volume := memLp_one_iff_integrable.mp hf'_lq
    refine uniformContinuousOn_of_hasDerivWithinAt_add (ξ := f') (ν := 0)
      (continuousOn_of_hasDerivWithinAt_Ici hderiv) (fun t ht ↦ ?_) hf'_int (memLp_top_const 0)
    have hsub : Set.Ioi t ⊆ Set.Ici 0 := fun s hs ↦ ht.le.trans (mem_Ioi.mp hs).le
    simpa using (hderiv t ht.le).mono hsub
  · have hq_real : 1 < q.toReal := by
      have h1 : (1 : ℝ≥0∞).toReal < q.toReal :=
        (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top).mpr hq_gt
      simpa using h1
    have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_top
    have hf'_real : MemLp f' (ENNReal.ofReal q.toReal) (volume.restrict (Set.Ici 0)) := by
      rwa [hq_eq]
    let α : ℝ := 1 - 1 / q.toReal
    have hα_pos : 0 < α :=
      sub_pos.mpr ((div_lt_one (zero_lt_one.trans hq_real)).mpr hq_real)
    let C : ℝ := (eLpNorm f' (ENNReal.ofReal q.toReal) (volume.restrict (Set.Ici 0))).toReal
    have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    let δ : ℝ := (ε / (C + 1)) ^ (1 / α)
    have hratio_pos : 0 < ε / (C + 1) := div_pos hε (by linarith)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hratio_pos (1 / α)
    refine ⟨δ, hδ_pos, fun x hx y hy hxy ↦ ?_⟩
    have hordered : ∀ b c, 0 ≤ b → b ≤ c → c - b < δ → ‖f c - f b‖ < ε := by
      intro b c hb hbc hcb
      have hbd :=
        norm_sub_le_eLpNorm_mul_rpow_of_hasDerivWithinAt hq_real hb hbc hderiv hf'_real
      have hrpow_lt : (c - b) ^ α < ε / (C + 1) := by
        calc (c - b) ^ α
            < δ ^ α := Real.rpow_lt_rpow (sub_nonneg.mpr hbc) hcb hα_pos
          _ = ε / (C + 1) := by
            dsimp [δ]
            rw [← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
      have hC_lt : C * (c - b) ^ α ≤ (C + 1) * (c - b) ^ α := by
        have hr_nonneg : 0 ≤ (c - b) ^ α := Real.rpow_nonneg (sub_nonneg.mpr hbc) α
        nlinarith
      have hprod_lt : (C + 1) * (c - b) ^ α < ε := by
        have hpos : (0 : ℝ) < C + 1 := by linarith
        have hmul := mul_lt_mul_of_pos_left hrpow_lt hpos
        have hEq : (C + 1) * (ε / (C + 1)) = ε := mul_div_cancel₀ ε hpos.ne'
        linarith
      exact hbd.trans_lt (hC_lt.trans_lt hprod_lt)
    rcases le_total x y with hle | hle
    · rw [dist_comm, dist_eq_norm]
      refine hordered x y hx hle ?_
      rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
    · rw [dist_eq_norm]
      refine hordered y x hy hle ?_
      rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy

end DerivativeLqUniformContinuity

section FarkasWegner

/-- **Farkas–Wegner Barbalat lemma** (`arXiv:2301.00466v1`, Section 4, Lemma 7; $p \in [1, \infty)$,
$q \in (1, \infty]$, Banach-valued form): if `f : ℝ → E` into a real Banach space belongs to
`L^p([0, ∞))` with `1 ≤ p` and has half-line derivative `f' ∈ L^q([0, ∞))` with `1 < q`, then
`f` is bounded on `[0, ∞)`, belongs to `L^∞([0, ∞))`, is uniformly continuous on `[0, ∞)`, and
satisfies `f t → 0` as `t → +∞`. -/
theorem bdd_and_uc_and_tendsto_zero_of_memLp_of_hasDerivWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {p : ℝ} {q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 < q)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_lq : MemLp f' q (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      UniformContinuousOn f (Set.Ici 0) ∧
      Tendsto f atTop (𝓝 0) := by
  have hf_uc : UniformContinuousOn f (Set.Ici 0) :=
    uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp hq.le hderiv hf'_lq
  obtain ⟨hbdd, htop, hlim⟩ :=
    bddAbove_and_memLp_top_and_tendsto_zero_of_memLp_of_uniformContinuousOn
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne' ENNReal.ofReal_ne_top hf_lp hf_uc
  exact ⟨isBoundedOnHalfLine_def f ▸ hbdd, htop, hf_uc, hlim⟩

/-- **Farkas–Wegner Barbalat lemma** (`arXiv:2301.00466v1`, Section 4, Lemma 7; $p \in [1, \infty)$,
$q \in (1, \infty]$, scalar form): if `f : ℝ → ℝ` is differentiable on `[0, ∞)`,
`f ∈ L^p([0, ∞))` for `1 ≤ p`, and `derivWithin f (Set.Ici 0) ∈ L^q([0, ∞))` for `1 < q`, then
`f` is bounded on `[0, ∞)`, belongs to `L^∞([0, ∞))`, is uniformly continuous on `[0, ∞)`, and
satisfies `f t → 0` as `t → +∞`. -/
theorem bdd_and_uc_and_tendsto_zero_of_differentiableOn_real
    {f : ℝ → ℝ} {p : ℝ} {q : ℝ≥0∞}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hp : 1 ≤ p) (hq : 1 < q)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)))
    (hf'_lq : MemLp (derivWithin f (Set.Ici 0)) q (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      UniformContinuousOn f (Set.Ici 0) ∧
      Tendsto f atTop (𝓝 0) :=
  bdd_and_uc_and_tendsto_zero_of_memLp_of_hasDerivWithinAt
    hp hq hf_lp (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt) hf'_lq

/-- **Farkas–Wegner Barbalat lemma** (`arXiv:2301.00466v1`, Section 4, Lemma 7; $p \in [1, \infty)$,
$q \in (1, \infty]$, Euclidean `ℝ^n` form): if `f : ℝ → EuclideanSpace ℝ (Fin n)` is
differentiable on `[0, ∞)`, `f ∈ L^p([0, ∞))` for `1 ≤ p`, and
`derivWithin f (Set.Ici 0) ∈ L^q([0, ∞))` for `1 < q`, then `f` is bounded on `[0, ∞)`, belongs to
`L^∞([0, ∞))`, is uniformly continuous on `[0, ∞)`, and satisfies `f t → 0` as `t → +∞`. -/
theorem bdd_and_uc_and_tendsto_zero_of_differentiableOn_euclidean
    {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)} {p : ℝ} {q : ℝ≥0∞}
    (hf_diff : DifferentiableOn ℝ f (Set.Ici 0))
    (hp : 1 ≤ p) (hq : 1 < q)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)))
    (hf'_lq : MemLp (derivWithin f (Set.Ici 0)) q (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      UniformContinuousOn f (Set.Ici 0) ∧
      Tendsto f atTop (𝓝 0) :=
  bdd_and_uc_and_tendsto_zero_of_memLp_of_hasDerivWithinAt
    hp hq hf_lp (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt) hf'_lq

/-- **Limit formula from an integrable derivative** ($q = 1$): if `f : ℝ → E` into a real Banach
space has derivative `f' t` within `[0, ∞)` for all `t ≥ 0` and `f'` is integrable on `[0, ∞)`,
then `f t → f 0 + ∫ s in [0, ∞), f' s` as `t → +∞`. -/
theorem tendsto_add_setIntegral_of_hasDerivWithinAt_of_integrableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E}
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_int : IntegrableOn f' (Set.Ici 0) volume) :
    Tendsto f atTop (𝓝 (f 0 + ∫ s in Set.Ici (0 : ℝ), f' s)) := by
  have hf'_l1 : MemLp f' 1 (volume.restrict (Set.Ici 0)) := memLp_one_iff_integrable.mpr hf'_int
  have hlim_int : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, f' s) atTop
      (𝓝 (∫ s in Set.Ici (0 : ℝ), f' s)) := by
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (hf'_int.mono_set Ioi_subset_Ici_self) tendsto_id
  have hlim_add : Tendsto (fun t ↦ f 0 + ∫ s in (0 : ℝ)..t, f' s) atTop
      (𝓝 (f 0 + ∫ s in Set.Ici (0 : ℝ), f' s)) :=
    tendsto_const_nhds.add hlim_int
  refine hlim_add.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [integral_eq_sub_of_hasDerivWithinAt_Ici_of_memLp le_rfl hderiv hf'_l1 le_rfl ht,
    add_sub_cancel]

/-- **Existence of finite asymptotic limit from an integrable derivative** ($q = 1$): if
`f : ℝ → E` into a real Banach space has derivative `f' t` within `[0, ∞)` for all `t ≥ 0` and
`f'` is integrable on `[0, ∞)`, then `lim_{t → ∞} f(t)` exists in `E`. -/
theorem exists_tendsto_of_hasDerivWithinAt_of_integrableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E}
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_int : IntegrableOn f' (Set.Ici 0) volume) :
    ∃ L : E, Tendsto f atTop (𝓝 L) :=
  ⟨f 0 + ∫ s in Set.Ici (0 : ℝ), f' s,
    tendsto_add_setIntegral_of_hasDerivWithinAt_of_integrableOn hderiv hf'_int⟩

/-- **Direct vanishing for $q = 1$ via asymptotic limit existence** (`arXiv:2301.00466v1`,
Section 4, Remark 3, Bullet 3): if `f : ℝ → E` into a real Banach space has half-line derivative
`f' ∈ L^1([0, ∞))` and `f ∈ L^p([0, ∞))` for some `0 < p < ∞` (`p ≠ 0`, `p ≠ ∞`), then
`lim_{t → ∞} f(t)` exists by integrability of `f'` and therefore vanishes by `f ∈ L^p([0, ∞))`. -/
theorem tendsto_zero_of_hasDerivWithinAt_of_integrableOn_of_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {p : ℝ≥0∞}
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_int : IntegrableOn f' (Set.Ici 0) volume)
    (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hf_lp : MemLp f p (volume.restrict (Set.Ici 0))) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_tendsto_of_hasDerivWithinAt_of_integrableOn hderiv hf'_int
  exact (tendsto_zero_of_tendsto_of_memLp hp0 hptop hf_lp hL).2

/-- **Extended Farkas–Wegner Barbalat lemma including $q = 1$** ($p \in [1, \infty)$,
$q \in [1, \infty]$): if `f : ℝ → E` into a real Banach space belongs to `L^p([0, ∞))` with
`1 ≤ p` and has half-line derivative `f' ∈ L^q([0, ∞))` with `1 ≤ q`, then `f` is bounded on
`[0, ∞)`, belongs to `L^∞([0, ∞))`, is uniformly continuous on `[0, ∞)`, and satisfies `f t → 0`
as `t → +∞`. -/
theorem bdd_and_uc_and_tendsto_zero_of_memLp_of_hasDerivWithinAt_ge_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {p : ℝ} {q : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_lq : MemLp f' q (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      UniformContinuousOn f (Set.Ici 0) ∧
      Tendsto f atTop (𝓝 0) := by
  have hf_uc : UniformContinuousOn f (Set.Ici 0) :=
    uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp hq hderiv hf'_lq
  obtain ⟨hbdd, htop, hlim⟩ :=
    bddAbove_and_memLp_top_and_tendsto_zero_of_memLp_of_uniformContinuousOn
      (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne' ENNReal.ofReal_ne_top hf_lp hf_uc
  exact ⟨isBoundedOnHalfLine_def f ▸ hbdd, htop, hf_uc, hlim⟩

/-- **Unified Farkas–Wegner–Tao Barbalat theorem** ($p \in (0, \infty)$ and $q \in [1, \infty]$):
if `f : ℝ → E` into a real Banach space belongs to `L^p([0, ∞))` for some `0 < p` and has half-line
derivative `f' ∈ L^q([0, ∞))` for some `1 ≤ q`, then `f` is bounded on `[0, ∞)`, belongs to
`L^∞([0, ∞))`, is uniformly continuous on `[0, ∞)`, and satisfies `f t → 0` as `t → +∞`. -/
theorem bdd_and_uc_and_tendsto_zero_of_memLp_pos_of_hasDerivWithinAt_ge_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {p : ℝ} {q : ℝ≥0∞}
    (hp : 0 < p) (hq : 1 ≤ q)
    (hf_lp : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ici 0)))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t)
    (hf'_lq : MemLp f' q (volume.restrict (Set.Ici 0))) :
    IsBoundedOnHalfLine f ∧
      MemLp f ∞ (volume.restrict (Set.Ici 0)) ∧
      UniformContinuousOn f (Set.Ici 0) ∧
      Tendsto f atTop (𝓝 0) := by
  have hf_uc : UniformContinuousOn f (Set.Ici 0) :=
    uniformContinuousOn_Ici_of_hasDerivWithinAt_memLp hq hderiv hf'_lq
  obtain ⟨hbdd, htop, hlim⟩ :=
    bddAbove_and_memLp_top_and_tendsto_zero_of_memLp_of_uniformContinuousOn
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hf_lp hf_uc
  exact ⟨isBoundedOnHalfLine_def f ▸ hbdd, htop, hf_uc, hlim⟩

end FarkasWegner

section Witnesses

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

/-- **Algebraic sub-$L^2$ decay witness for the Farkas–Wegner theorem**: the signal
`f(t) = (1 + t) ^ (-1 / 2)` on `[0, ∞)` is differentiable on `[0, ∞)`, belongs neither to
`L^1([0, ∞))` nor to `L^2([0, ∞))`, yet belongs to `L^4([0, ∞))` with half-line derivative in
`L^2([0, ∞)) ∩ L^∞([0, ∞))`, and converges to `0` as `t → +∞`. -/
theorem farkas_wegner_sub_l2_algebraic_witness :
    let f : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(1 / 2 : ℝ))
    DifferentiableOn ℝ f (Set.Ici 0) ∧
      ¬ IntegrableOn f (Set.Ici 0) volume ∧
      ¬ MemLp f 2 (volume.restrict (Set.Ici 0)) ∧
      MemLp f (ENNReal.ofReal 4) (volume.restrict (Set.Ici 0)) ∧
      MemLp (derivWithin f (Set.Ici 0)) 2 (volume.restrict (Set.Ici 0)) ∧
      IsBoundedOnHalfLine (derivWithin f (Set.Ici 0)) ∧
      Tendsto f atTop (𝓝 0) := by
  intro f
  have hderiv : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt f (-(1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ))) (Set.Ici 0) t := by
    intro t ht
    have hpos : 0 < 1 + t := by linarith
    have hd := ((hasDerivAt_id t).const_add 1).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
    refine hd.hasDerivWithinAt.congr_deriv ?_
    norm_num
  have hf_diff : DifferentiableOn ℝ f (Set.Ici 0) :=
    fun t ht ↦ (hderiv t ht).differentiableWithinAt
  have hf_cont : ContinuousOn f (Set.Ici 0) := hf_diff.continuousOn
  have hf_not_l1 : ¬ IntegrableOn f (Set.Ici 0) volume :=
    not_integrableOn_Ici_add_rpow_of_neg_one_le (by norm_num) (by norm_num)
  have hf_not_l2 : ¬ MemLp f 2 (volume.restrict (Set.Ici 0)) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, memLp_Ici_iff_integrableOn_rpow_of_continuousOn two_pos hf_cont]
    intro hint
    refine not_integrableOn_Ici_add_rpow_of_neg_one_le (le_refl (-1)) (by norm_num) ?_
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ici
    have ht0 : 0 ≤ t := mem_Ici.mp ht
    have hpos : 0 < 1 + t := by linarith
    change ‖(1 + t) ^ (-(1 / 2 : ℝ))‖ ^ (2 : ℝ) = (1 + t) ^ (-1 : ℝ)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le]
    norm_num
  have hf_l4 : MemLp f (ENNReal.ofReal 4) (volume.restrict (Set.Ici 0)) := by
    rw [memLp_Ici_iff_integrableOn_rpow_of_continuousOn (by norm_num) hf_cont,
      integrableOn_Ici_iff_integrableOn_Ioi]
    have hint : IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ)) (Set.Ioi 0) volume :=
      integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hpos : 0 < 1 + t := by linarith
    change (t + 1) ^ (-2 : ℝ) = ‖(1 + t) ^ (-(1 / 2 : ℝ))‖ ^ (4 : ℝ)
    rw [add_comm t 1, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_mul hpos.le]
    norm_num
  have hf'_eq : ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin f (Set.Ici 0) t = -(1 / 2 : ℝ) * (1 + t) ^ (-(3 / 2 : ℝ)) :=
    fun t ht ↦ (hderiv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hf'_l2 : MemLp (derivWithin f (Set.Ici 0)) 2 (volume.restrict (Set.Ici 0)) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, memLp_Ici_iff_integrableOn_rpow_of_aestronglyMeasurable two_pos
      (aestronglyMeasurable_derivWithin_Ici hf_diff),
      integrableOn_Ici_iff_integrableOn_Ioi]
    have hint : IntegrableOn (fun t : ℝ ↦ (1 / 4 : ℝ) * (t + 1) ^ (-3 : ℝ)) (Set.Ioi 0) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)).const_mul (1 / 4)
    refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hpos : 0 < 1 + t := by linarith
    change (1 / 4 : ℝ) * (t + 1) ^ (-3 : ℝ) = ‖derivWithin f (Set.Ici 0) t‖ ^ (2 : ℝ)
    rw [hf'_eq t ht_pos.le, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_mul hpos.le, add_comm t 1]
    norm_num
  have hf'_bdd : IsBoundedOnHalfLine (derivWithin f (Set.Ici 0)) := by
    refine isBoundedOnHalfLine_iff.mpr ⟨1 / 2, fun t ht ↦ ?_⟩
    have hge : 1 ≤ 1 + t := by linarith
    rw [hf'_eq t ht, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hge) _)]
    have hrpow_le : (1 + t) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge (by norm_num)
    linarith
  obtain ⟨_, _, _, hlim⟩ :=
    bdd_and_uc_and_tendsto_zero_of_differentiableOn_real
      hf_diff (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 : ℝ≥0∞) < 2) hf_l4 hf'_l2
  exact ⟨hf_diff, hf_not_l1, hf_not_l2, hf_l4, hf'_l2, hf'_bdd, hlim⟩

end Witnesses

end Papers.arxiv_2301_00466
