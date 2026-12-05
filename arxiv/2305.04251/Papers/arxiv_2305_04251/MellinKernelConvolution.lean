module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v1 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2305_04251.MellinKernel

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mellin Convolution Theorem for the Kernel Operator `\mathcal{E}(\xi)` (`\eqref{eq:ME}`)

This module proves that for any function `g : ℝ → ℂ` on `(0, ∞)` satisfying power-law boundary
and decay bounds `HasMellinKernelDecay g q p` (`0 < q`, `0 < p ≤ 1`), the multiplicative-convolution
kernel operator `mellinKernelOp α g` (`\eqref{eq:E}`) is continuous on `(0, ∞)`, Mellin-convergent
on the strip `0 < \mathrm{Re}(s) < p`, and satisfies the Mellin identity (`\eqref{eq:ME}`) from
Gianni Pagnini and Claudio Runfola, *Mellin definition of the fractional Laplacian*
(`arXiv:2305.04251`, `main.tex`, Section 3.2):
$$\mathcal{M}(\mathcal{K}_\alpha g)(s) =
  -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}\,\mathcal{M} g(s).$$

## Main declarations

- `Papers.«arxiv-2305.04251».HasMellinKernelDecay`: regularity and power-law growth/decay bounds
  on `(0, ∞)` ensuring convergence of `mellinKernelOp α g` and its Mellin transform.
- `Papers.«arxiv-2305.04251».HasMellinKernelDecay.mellinConvergent`: Mellin convergence of `g` on
  `0 < \mathrm{Re}(s) < p`.
- `Papers.«arxiv-2305.04251».HasMellinKernelDecay.hilbertTransformPV_oddExt_eq_folded`:
  scale-invariant folded integral representation of the principal-value Hilbert transform of the
  odd extension `y ↦ \mathrm{sgn}(y) g(|y|)`.
- `Papers.«arxiv-2305.04251».HasMellinKernelDecay.continuousOn_mellinKernelOp`: continuity of
  `mellinKernelOp α g` on `(0, ∞)`.
- `Papers.«arxiv-2305.04251».HasMellinKernelDecay.mellin_hilbertTransformPV_oddExt` and
  `Papers.«arxiv-2305.04251».HasMellinKernelDecay.mellin_mellinKernelOp`: Mellin-convolution
  identity (`\eqref{eq:ME}`) on `0 < \mathrm{Re}(s) < p`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2305_04251

/-! ### Growth and regularity predicate `HasMellinKernelDecay` -/

section KernelConvolution

/-- Regularity and power-law growth/decay bounds on `(0, ∞)` ensuring convergence of the
Mellin-convolution kernel operator `mellinKernelOp α g` (`\eqref{eq:E}`) and its Mellin transform
identity `\mathcal{M}(\mathcal{K}_\alpha g)(s) = -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}
\mathcal{M} g(s)` (`\eqref{eq:ME}`) on the strip `0 < \mathrm{Re}(s) < p`. -/
structure HasMellinKernelDecay (g : ℝ → ℂ) (q p : ℝ) : Prop where
  hq : 0 < q
  hp0 : 0 < p
  hp1 : p ≤ 1
  cont_Ici : ContinuousOn g (Ici 0)
  map_zero : g 0 = 0
  diff_Ioi : ∀ r : ℝ, 0 < r → DifferentiableAt ℝ g r
  cont_deriv_Ioi : ContinuousOn (deriv g) (Ioi 0)
  exists_bounds : ∃ C₀ D₀ C₁ D₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ D₀ ∧ 0 ≤ C₁ ∧ 0 ≤ D₁ ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 → ‖g r‖ ≤ C₀ * r ^ q) ∧
    (∀ r : ℝ, 0 < r → r ≤ 1 → ‖deriv g r‖ ≤ D₀ * r ^ (q - 1)) ∧
    (∀ r : ℝ, 1 ≤ r → ‖g r‖ ≤ C₁ * r ^ (-p)) ∧
    (∀ r : ℝ, 1 ≤ r → ‖deriv g r‖ ≤ D₁ * r ^ (-p - 1))

private lemma exists_bound_infty {g : ℝ → ℂ} {q p : ℝ} (hg : HasMellinKernelDecay g q p) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ r : ℝ, 1 ≤ r → ‖g r‖ ≤ C₁ * r ^ (-p) := by
  obtain ⟨_, _, C₁, _, _, _, hC₁, _, _, _, hb₁, _⟩ := hg.exists_bounds
  exact ⟨C₁, hC₁, hb₁⟩

private lemma exists_deriv_bounds {g : ℝ → ℂ} {q p : ℝ} (hg : HasMellinKernelDecay g q p) :
    ∃ D₀ D₁ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧
      (∀ r : ℝ, 0 < r → r ≤ 1 → ‖deriv g r‖ ≤ D₀ * r ^ (q - 1)) ∧
      (∀ r : ℝ, 1 ≤ r → ‖deriv g r‖ ≤ D₁ * r ^ (-p - 1)) := by
  obtain ⟨_, D₀, _, D₁, _, hD₀, _, hD₁, _, hd₀, _, hd₁⟩ := hg.exists_bounds
  exact ⟨D₀, D₁, hD₀, hD₁, hd₀, hd₁⟩

private noncomputable def oddExt (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.sign y : ℂ) * g |y|

private lemma oddExt_neg (g : ℝ → ℂ) (y : ℝ) : oddExt g (-y) = -oddExt g y := by
  simp [oddExt, Real.sign_neg]

private lemma oddExt_of_pos (g : ℝ → ℂ) {y : ℝ} (hy : 0 < y) : oddExt g y = g y := by
  simp [oddExt, Real.sign_of_pos hy, abs_of_pos hy]

private lemma oddExt_of_neg (g : ℝ → ℂ) {y : ℝ} (hy : y < 0) : oddExt g y = -g (-y) := by
  simp [oddExt, Real.sign_of_neg hy, abs_of_neg hy]

private lemma oddExt_continuous {g : ℝ → ℂ} {q p : ℝ} (hg : HasMellinKernelDecay g q p) :
    Continuous (oddExt g) := by
  have hpos : ContinuousOn (oddExt g) (Ici 0) := by
    refine hg.cont_Ici.congr fun y (hy : 0 ≤ y) ↦ ?_
    rcases eq_or_lt_of_le hy with rfl | hy0
    · simp [oddExt, hg.map_zero]
    · exact oddExt_of_pos g hy0
  have hneg : ContinuousOn (oddExt g) (Iic 0) := by
    have hc : ContinuousOn (fun y : ℝ ↦ -g (-y)) (Iic 0) :=
      (hg.cont_Ici.comp continuous_neg.continuousOn
        (fun y (hy : y ∈ Iic (0 : ℝ)) ↦ show -y ∈ Ici (0 : ℝ) from neg_nonneg.mpr hy)).neg
    refine hc.congr fun y (hy : y ≤ 0) ↦ ?_
    rcases eq_or_lt_of_le hy with rfl | hy0
    · simp [oddExt, hg.map_zero]
    · exact oddExt_of_neg g hy0
  have hunion : ContinuousOn (oddExt g) (Iic 0 ∪ Ici 0) :=
    ContinuousOn.union_of_isClosed hneg hpos isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at hunion
  exact continuousOn_univ.mp hunion

private lemma oddExt_differentiableAt_ne_zero {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) {y : ℝ} (hy : y ≠ 0) :
    DifferentiableAt ℝ (oddExt g) y := by
  rcases lt_or_gt_of_ne hy with hy0 | hy0
  · have hev : oddExt g =ᶠ[𝓝 y] fun t : ℝ ↦ -g (-t) := by
      filter_upwards [Iio_mem_nhds hy0] with t ht
      exact oddExt_of_neg g ht
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    exact ((hg.diff_Ioi (-y) (neg_pos.mpr hy0)).comp y (differentiableAt_id.neg)).neg
  · have hev : oddExt g =ᶠ[𝓝 y] g := by
      filter_upwards [Ioi_mem_nhds hy0] with t ht
      exact oddExt_of_pos g ht
    exact (hg.diff_Ioi y hy0).congr_of_eventuallyEq hev

private lemma oddExt_deriv_ne_zero {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) {y : ℝ} (hy : y ≠ 0) :
    deriv (oddExt g) y = deriv g |y| := by
  rcases lt_or_gt_of_ne hy with hy0 | hy0
  · have hev : oddExt g =ᶠ[𝓝 y] fun t : ℝ ↦ -g (-t) := by
      filter_upwards [Iio_mem_nhds hy0] with t ht
      exact oddExt_of_neg g ht
    rw [hev.deriv_eq, deriv.fun_neg', abs_of_neg hy0]
    dsimp only
    have hd : HasDerivAt (fun t : ℝ ↦ g (-t)) ((-1 : ℝ) • deriv g (-y)) y :=
      (hg.diff_Ioi (-y) (neg_pos.mpr hy0)).hasDerivAt.scomp y (hasDerivAt_neg y)
    rw [hd.deriv, neg_smul, one_smul, neg_neg]
  · have hev : oddExt g =ᶠ[𝓝 y] g := by
      filter_upwards [Ioi_mem_nhds hy0] with t ht
      exact oddExt_of_pos g ht
    rw [hev.deriv_eq, abs_of_pos hy0]

private lemma oddExt_norm_bound_infty {g : ℝ → ℂ} {p C₁ : ℝ}
    (hb₁ : ∀ r : ℝ, 1 ≤ r → ‖g r‖ ≤ C₁ * r ^ (-p))
    {y : ℝ} (hy : 1 ≤ |y|) : ‖oddExt g y‖ ≤ C₁ * |y| ^ (-p) := by
  have hy0 : y ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hy)
  rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
  · rw [oddExt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.sign_of_neg hy_neg, abs_neg, abs_one, one_mul]
    exact hb₁ |y| hy
  · rw [oddExt, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Real.sign_of_pos hy_pos, abs_one, one_mul]
    exact hb₁ |y| hy

private lemma oddExt_deriv_bound_zero {g : ℝ → ℂ} {q p : ℝ} (hg : HasMellinKernelDecay g q p)
    {D₀ : ℝ} (hd₀ : ∀ r : ℝ, 0 < r → r ≤ 1 → ‖deriv g r‖ ≤ D₀ * r ^ (q - 1))
    {y : ℝ} (hy0 : 0 < |y|) (hy1 : |y| ≤ 1) : ‖deriv (oddExt g) y‖ ≤ D₀ * |y| ^ (q - 1) := by
  rw [oddExt_deriv_ne_zero hg (abs_pos.mp hy0)]
  exact hd₀ |y| hy0 hy1

private lemma oddExt_deriv_bound_infty {g : ℝ → ℂ} {q p : ℝ} (hg : HasMellinKernelDecay g q p)
    {D₁ : ℝ} (hd₁ : ∀ r : ℝ, 1 ≤ r → ‖deriv g r‖ ≤ D₁ * r ^ (-p - 1))
    {y : ℝ} (hy1 : 1 ≤ |y|) : ‖deriv (oddExt g) y‖ ≤ D₁ * |y| ^ (-p - 1) := by
  rw [oddExt_deriv_ne_zero hg (abs_pos.mp (zero_lt_one.trans_le hy1))]
  exact hd₁ |y| hy1

/-- Mellin convergence of `g` on the open strip `0 < s.re < p`
under `HasMellinKernelDecay g q p`. -/
theorem HasMellinKernelDecay.mellinConvergent {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) {s : ℂ} (hs0 : 0 < s.re) (hsp : s.re < p) :
    MellinConvergent g s := by
  obtain ⟨C₀, _, C₁, _, _, _, _, _, hb₀, _, hb₁, _⟩ := hg.exists_bounds
  rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun r : ℝ ↦ C₀ * r ^ (s.re + q - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith [hg.hq])).1.const_mul C₀
    refine hdom.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
      exact (Complex.continuous_ofReal.continuousOn.cpow_const
        fun r (hr : r ∈ Ioc (0 : ℝ) 1) ↦ Or.inl (by simpa using hr.1)).smul
        (hg.cont_Ici.mono fun _ h ↦ h.1.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1, Complex.sub_re, Complex.one_re]
      calc r ^ (s.re - 1) * ‖g r‖
          ≤ r ^ (s.re - 1) * (C₀ * r ^ q) :=
            mul_le_mul_of_nonneg_left (hb₀ r hr.1 hr.2) (Real.rpow_nonneg hr.1.le _)
        _ = C₀ * (r ^ (s.re - 1) * r ^ q) := by ring
        _ = C₀ * r ^ (s.re + q - 1) := by
            rw [← Real.rpow_add hr.1]; congr 2; ring
  · have hdom : IntegrableOn (fun r : ℝ ↦ C₁ * r ^ (s.re - p - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C₁
    refine hdom.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      exact (Complex.continuous_ofReal.continuousOn.cpow_const
        fun r (hr : r ∈ Ioi (1 : ℝ)) ↦
          Or.inl (by simpa using zero_lt_one.trans hr)).smul
        (hg.cont_Ici.mono (Ioi_subset_Ici zero_le_one))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr
      rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.sub_re, Complex.one_re]
      calc r ^ (s.re - 1) * ‖g r‖
          ≤ r ^ (s.re - 1) * (C₁ * r ^ (-p)) :=
            mul_le_mul_of_nonneg_left (hb₁ r hr.le) (Real.rpow_nonneg hr0.le _)
        _ = C₁ * (r ^ (s.re - 1) * r ^ (-p)) := by ring
        _ = C₁ * r ^ (s.re - p - 1) := by
            rw [← Real.rpow_add hr0]; congr 2; ring

private lemma integrable_oddExt_norm_rpow {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) {σ : ℝ} (hσ0 : 0 < σ) (hσp : σ < p) :
    IntegrableOn (fun y : ℝ ↦ y ^ (σ - 1) * ‖oddExt g y‖) (Ioi 0) := by
  have hm := (hg.mellinConvergent (s := (σ : ℂ)) (by simpa using hσ0) (by simpa using hσp)).norm
  refine hm.congr (ae_restrict_mem measurableSet_Ioi |>.mono fun y (hy : 0 < y) ↦ ?_)
  dsimp only
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, Complex.ofReal_re,
    Complex.one_re, oddExt_of_pos g hy]

private lemma integrableOn_cauchy_of_decay {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ}
    (hA : MeasurableSet A) (hAsub : A ⊆ {s' : ℝ | δ ≤ |r - s'|}) :
    IntegrableOn (fun s' : ℝ ↦ oddExt g s' / ((r - s' : ℝ) : ℂ)) A := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_infty hg
  let M : ℝ := max (2 * |r| + 1) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMr : 2 * |r| + 1 ≤ M := le_max_left _ _
  have hcont_all : ContinuousOn (fun s' : ℝ ↦ oddExt g s' / ((r - s' : ℝ) : ℂ)) A :=
    (oddExt_continuous hg).continuousOn.div
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
      fun s' hs' ↦ Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le (hAsub hs')))
  have hsplit : A = (A ∩ Icc (-M) M) ∪ ((A ∩ Ioi M) ∪ (A ∩ Iio (-M))) := by
    ext s'; simp only [mem_union, mem_inter_iff, mem_Icc, mem_Ioi, mem_Iio]
    constructor
    · intro hs'
      by_cases h1 : s' ≤ M
      · by_cases h2 : -M ≤ s'
        · exact Or.inl ⟨hs', h2, h1⟩
        · exact Or.inr (Or.inr ⟨hs', not_le.mp h2⟩)
      · exact Or.inr (Or.inl ⟨hs', not_le.mp h1⟩)
    · rintro (⟨hs', _⟩ | ⟨hs', _⟩ | ⟨hs', _⟩) <;> exact hs'
  rw [hsplit]
  refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
  · have hcomp : IsCompact (Icc (-M) M ∩ {s' : ℝ | δ ≤ |r - s'|}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const
        (continuous_abs.comp (continuous_const.sub continuous_id)))
    have hcont_c : ContinuousOn (fun s' : ℝ ↦ oddExt g s' / ((r - s' : ℝ) : ℂ))
        (Icc (-M) M ∩ {s' : ℝ | δ ≤ |r - s'|}) :=
      (oddExt_continuous hg).continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
        fun s' hs' ↦ Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le hs'.2))
    refine (hcont_c.integrableOn_compact hcomp).mono_set ?_
    intro s' hs'
    exact ⟨hs'.2, hAsub hs'.1⟩
  · have hdom : IntegrableOn (fun s' : ℝ ↦ (2 * C₁) * s' ^ (-p - 1)) (Ioi M) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hg.hp0]) (zero_lt_one.trans_le hM1)).const_mul _
    refine (hdom.mono_set inter_subset_right).mono'
      ((hcont_all.mono inter_subset_left).aestronglyMeasurable
        (hA.inter measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem (hA.inter measurableSet_Ioi)] with s' ⟨hs'A, (hs'M : M < s')⟩
    have hs'pos : 0 < s' := zero_lt_one.trans_le (hM1.trans hs'M.le)
    have hs'1 : 1 ≤ |s'| := by rw [abs_of_pos hs'pos]; exact hM1.trans hs'M.le
    have hdiff_ge : s' / 2 ≤ |r - s'| := by
      have := abs_sub_abs_le_abs_sub s' r
      rw [abs_sub_comm, abs_of_pos hs'pos] at this
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc ‖oddExt g s'‖ / |r - s'|
        ≤ (C₁ * s' ^ (-p)) / (s' / 2) :=
          div_le_div₀ (by positivity)
            (by simpa [abs_of_pos hs'pos] using oddExt_norm_bound_infty hb₁ hs'1)
            (by positivity) hdiff_ge
      _ = (2 * C₁) * (s' ^ (-p) * s'⁻¹) := by ring
      _ = (2 * C₁) * s' ^ (-p - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hs'pos]
          ring_nf
  · have hdom : IntegrableOn (fun s' : ℝ ↦ (2 * C₁) * (-s') ^ (-p - 1)) (Iio (-M)) := by
      have hpos : IntegrableOn (fun t : ℝ ↦ (2 * C₁) * t ^ (-p - 1)) (Ioi M) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith [hg.hp0]) (zero_lt_one.trans_le hM1)).const_mul _
      have hmp := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi M)
        (f := fun t : ℝ ↦ (2 * C₁) * t ^ (-p - 1))
      have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioi M = Iio (-M) := by
        ext x; simp [lt_neg]
      rw [hpre] at hmp
      exact hmp.mpr hpos
    refine (hdom.mono_set inter_subset_right).mono'
      ((hcont_all.mono inter_subset_left).aestronglyMeasurable
        (hA.inter measurableSet_Iio)) ?_
    filter_upwards [ae_restrict_mem (hA.inter measurableSet_Iio)] with s' ⟨hs'A, (hs'M : s' < -M)⟩
    have hs'neg : s' < 0 := by linarith [zero_lt_one.trans_le hM1]
    have hns'pos : 0 < -s' := neg_pos.mpr hs'neg
    have hs'1 : 1 ≤ |s'| := by rw [abs_of_neg hs'neg]; linarith
    have hdiff_ge : (-s') / 2 ≤ |r - s'| := by
      have := abs_sub_abs_le_abs_sub (-s') (-r)
      rw [abs_of_pos hns'pos, abs_neg, neg_sub_neg] at this
      linarith
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    calc ‖oddExt g s'‖ / |r - s'|
        ≤ (C₁ * (-s') ^ (-p)) / ((-s') / 2) :=
          div_le_div₀ (by positivity)
            (by simpa [abs_of_neg hs'neg] using oddExt_norm_bound_infty hb₁ hs'1)
            (by positivity) hdiff_ge
      _ = (2 * C₁) * ((-s') ^ (-p) * (-s')⁻¹) := by ring
      _ = (2 * C₁) * (-s') ^ (-p - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hns'pos]
          ring_nf

private lemma integrableOn_folded_Ioi_of_decay {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ (oddExt g (r - t) - oddExt g (r + t)) / (t : ℂ)) (Ioi 0) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_infty hg
  have hcont_d : ContinuousOn (deriv (oddExt g)) (Icc (r / 2) (3 * r / 2)) := by
    refine (hg.cont_deriv_Ioi.mono fun y (hy : y ∈ Icc (r / 2) (3 * r / 2)) ↦
      show 0 < y by linarith [hy.1]).congr fun y hy ↦ ?_
    rw [oddExt_deriv_ne_zero hg (by linarith [hy.1]), abs_of_pos (by linarith [hy.1])]
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL r ⟨by linarith, by linarith⟩)
  let B : ℝ := max (2 * r + 1) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBr : 2 * r + 1 ≤ B := le_max_left _ _
  have hB_gt : r / 2 < B := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ (oddExt g (r - t) - oddExt g (r + t)) / (t : ℂ)) (Ioi 0) :=
    ((((oddExt_continuous hg).comp (continuous_const.sub continuous_id)).sub
      ((oddExt_continuous hg).comp (continuous_const.add continuous_id))).continuousOn).div
      Complex.continuous_ofReal.continuousOn fun _ (ht : 0 < _) ↦
        Complex.ofReal_ne_zero.mpr ht.ne'
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (r / 2) ∪ (Ioc (r / 2) B ∪ Ioi B) := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht0
      by_cases h1 : t ≤ r / 2
      · exact Or.inl ⟨ht0, h1⟩
      · by_cases h2 : t ≤ B
        · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
        · exact Or.inr (Or.inr (not_le.mp h2))
    · rintro (⟨ht0, _⟩ | ⟨ht1, _⟩ | ht2) <;> linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
  · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * L)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.1.le, div_le_iff₀ ht.1]
    have hmvt := (convex_Icc (r - t) (r + t)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (oddExt_differentiableAt_ne_zero hg
        (by linarith [hy.1, ht.2])).hasDerivAt.hasDerivWithinAt)
      (fun y hy ↦ hL y ⟨by linarith [hy.1, ht.2], by linarith [hy.2, ht.2]⟩)
      (right_mem_Icc.mpr (by linarith [ht.1])) (left_mem_Icc.mpr (by linarith [ht.1]))
    rw [Real.norm_of_nonpos (by linarith [ht.1] : r - t - (r + t) ≤ 0)] at hmvt
    linarith
  · exact (hcont.mono fun t (ht : t ∈ Icc (r / 2) B) ↦
      show 0 < t by linarith [ht.1]).integrableOn_compact isCompact_Icc
      |>.mono_set Ioc_subset_Icc_self
  · have hdom : IntegrableOn (fun t : ℝ ↦ (2 * C₁ * (2 : ℝ) ^ p) * t ^ (-p - 1)) (Ioi B) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith [hg.hp0]) (zero_lt_one.trans_le hB1)).const_mul _
    refine hdom.mono'
      ((hcont.mono (Ioi_subset_Ioi (by positivity))).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : B < t)
    have ht0 : 0 < t := zero_lt_one.trans_le (hB1.trans ht.le)
    have htmr_pos : 0 < t - r := by linarith
    have htmr_ge : t / 2 ≤ t - r := by linarith
    have htmr_1 : 1 ≤ |r - t| := by
      rw [abs_sub_comm, abs_of_pos htmr_pos]; linarith
    have htpr_1 : 1 ≤ |r + t| := by
      rw [abs_of_pos (by linarith : 0 < r + t)]; linarith
    have hb1' : ‖oddExt g (r - t)‖ ≤ C₁ * (2 : ℝ) ^ p * t ^ (-p) := by
      calc ‖oddExt g (r - t)‖ ≤ C₁ * |r - t| ^ (-p) := oddExt_norm_bound_infty hb₁ htmr_1
        _ = C₁ * (t - r) ^ (-p) := by rw [abs_sub_comm, abs_of_pos htmr_pos]
        _ ≤ C₁ * (t / 2) ^ (-p) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) htmr_ge (by linarith [hg.hp0])) hC₁
        _ = C₁ * (2 : ℝ) ^ p * t ^ (-p) := by
            rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by positivity),
              Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
            ring_nf
    have hb2' : ‖oddExt g (r + t)‖ ≤ C₁ * (2 : ℝ) ^ p * t ^ (-p) := by
      have h1 : 1 ≤ (2 : ℝ) ^ p := Real.one_le_rpow (by norm_num) hg.hp0.le
      calc ‖oddExt g (r + t)‖ ≤ C₁ * |r + t| ^ (-p) := oddExt_norm_bound_infty hb₁ htpr_1
        _ = C₁ * (r + t) ^ (-p) := by rw [abs_of_pos (by linarith : 0 < r + t)]
        _ ≤ C₁ * t ^ (-p) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith [hg.hp0])) hC₁
        _ ≤ C₁ * ((2 : ℝ) ^ p * t ^ (-p)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _) h1) hC₁
        _ = C₁ * (2 : ℝ) ^ p * t ^ (-p) := by ring_nf
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    calc ‖oddExt g (r - t) - oddExt g (r + t)‖ / t
        ≤ (‖oddExt g (r - t)‖ + ‖oddExt g (r + t)‖) / t := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (2 * C₁ * (2 : ℝ) ^ p * t ^ (-p)) / t := by
          gcongr; linarith
      _ = (2 * C₁ * (2 : ℝ) ^ p) * (t ^ (-p) * t⁻¹) := by ring
      _ = (2 * C₁ * (2 : ℝ) ^ p) * t ^ (-p - 1) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]
          ring_nf

private lemma integral_cauchy_trunc_eq_folded_of_decay {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ s' in {s' : ℝ | δ ≤ |r - s'|}, oddExt g s' / ((r - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, (oddExt g (r - t) - oddExt g (r + t)) / (t : ℂ) := by
  have hset : {s' : ℝ | δ ≤ |r - s'|} = Iic (r - δ) ∪ Ici (r + δ) := by
    ext s'; simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hdisj : Disjoint (Iic (r - δ)) (Ici (r + δ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iic.mp h1, mem_Ici.mp h2]
  rw [hset, setIntegral_union hdisj measurableSet_Ici
    (integrableOn_cauchy_of_decay hg r hδ measurableSet_Iic fun _ hx ↦ hset ▸ Or.inl hx)
    (integrableOn_cauchy_of_decay hg r hδ measurableSet_Ici fun _ hx ↦ hset ▸ Or.inr hx)]
  have hL : (∫ s' in Iic (r - δ), oddExt g s' / ((r - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, oddExt g (r - t) / (t : ℂ) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ r]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : r - t ∈ Iic (r - δ) ↔ t ∈ Ici δ := by
      simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_sub_cancel]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hR : (∫ s' in Ici (r + δ), oddExt g s' / ((r - s' : ℝ) : ℂ)) =
      ∫ t in Ici δ, -(oddExt g (r + t) / (t : ℂ)) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_add_left_eq_self (μ := volume) _ r]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : r + t ∈ Ici (r + δ) ↔ t ∈ Ici δ := by
      simp only [mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only; by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_add_cancel_left,
        Complex.ofReal_neg, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hint_shift : IntegrableOn (fun t : ℝ ↦ oddExt g (r - t) / (t : ℂ)) (Ici δ) := by
    have hmp := (Measure.measurePreserving_sub_left volume r).integrableOn_comp_preimage
      (Homeomorph.subLeft r).measurableEmbedding (s := Iic (r - δ))
      (f := fun s' : ℝ ↦ oddExt g s' / ((r - s' : ℝ) : ℂ))
    have hpre : (fun t : ℝ ↦ r - t) ⁻¹' Iic (r - δ) = Ici δ := by
      ext t; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    rw [hpre] at hmp
    refine (hmp.mpr (integrableOn_cauchy_of_decay hg r hδ measurableSet_Iic
      fun _ hx ↦ hset ▸ Or.inl hx)).congr_fun (fun t _ ↦ ?_) measurableSet_Ici
    dsimp only [Function.comp_def]
    rw [sub_sub_cancel]
  have hint_shift_add : IntegrableOn (fun t : ℝ ↦ -(oddExt g (r + t) / (t : ℂ))) (Ici δ) := by
    have hmp := (MeasureTheory.measurePreserving_add_left volume r).integrableOn_comp_preimage
      (Homeomorph.addLeft r).measurableEmbedding (s := Ici (r + δ))
      (f := fun s' : ℝ ↦ oddExt g s' / ((r - s' : ℝ) : ℂ))
    have hpre : (fun t : ℝ ↦ r + t) ⁻¹' Ici (r + δ) = Ici δ := by
      ext t; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith
    rw [hpre] at hmp
    refine (hmp.mpr (integrableOn_cauchy_of_decay hg r hδ measurableSet_Ici
      fun _ hx ↦ hset ▸ Or.inr hx)).congr_fun (fun t _ ↦ ?_) measurableSet_Ici
    dsimp only [Function.comp_def]
    rw [sub_add_cancel_left, Complex.ofReal_neg, div_neg]
  rw [hL, hR, ← integral_add hint_shift hint_shift_add]
  exact setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ by ring

/-- Scale-invariant folded integral representation of `Complex.hilbertTransformPV` for the odd
extension `y ↦ \mathrm{sgn}(y) g(|y|)` at `r > 0`:
`\mathcal{H}(y \mapsto \mathrm{sgn}(y) g(|y|))(r) =
  \frac{1}{\pi} \int_0^\infty \frac{u(r(1 - \tau)) - u(r(1 + \tau))}{\tau}\,d\tau`. -/
theorem HasMellinKernelDecay.hilbertTransformPV_oddExt_eq_folded {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) {r : ℝ} (hr : 0 < r) :
    Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|) r =
      (Real.pi : ℂ)⁻¹ *
        ∫ τ in Ioi (0 : ℝ),
          ((Real.sign (r * (1 - τ)) : ℂ) * g |r * (1 - τ)| -
            (Real.sign (r * (1 + τ)) : ℂ) * g |r * (1 + τ)|) / (τ : ℂ) := by
  change Complex.hilbertTransformPV (oddExt g) r =
    (Real.pi : ℂ)⁻¹ *
      ∫ τ in Ioi (0 : ℝ), (oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))) / (τ : ℂ)
  have hfolded : Complex.hilbertTransformPV (oddExt g) r =
      (Real.pi : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), (oddExt g (r - t) - oddExt g (r + t)) / (t : ℂ) := by
    let f₀ : ℝ → ℂ := fun t ↦ (oddExt g (r - t) - oddExt g (r + t)) / (t : ℂ)
    have hf₀ : IntegrableOn f₀ (Ioi 0) := integrableOn_folded_Ioi_of_decay hg hr
    have hlim : Tendsto (fun δ : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ici δ).indicator f₀ t)
        (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), f₀ t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f₀ t‖)
        (Eventually.of_forall fun _ ↦ hf₀.aestronglyMeasurable.indicator measurableSet_Ici)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hf₀.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
      exact (indicator_of_mem hδ.2.le f₀).symm
    have htrunc : Tendsto
        (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
          ∫ s' in {s' : ℝ | δ ≤ |r - s'|}, oddExt g s' / ((r - s' : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), f₀ t)) := by
      refine (hlim.const_mul (Real.pi : ℂ)⁻¹).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      rw [setIntegral_indicator measurableSet_Ici, inter_eq_right.mpr (Ici_subset_Ioi.mpr hδ),
        integral_cauchy_trunc_eq_folded_of_decay hg r hδ]
    exact htrunc.limUnder_eq
  rw [hfolded]
  congr 1
  let φ : ℝ → ℝ := fun τ ↦ r * τ
  have hφ_inj : InjOn φ (Ioi 0) := fun _ _ _ _ h ↦ mul_left_cancel₀ hr.ne' h
  have hφ_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivWithinAt φ r (Ioi 0) τ := fun τ _ ↦ by
    have hd : HasDerivAt φ r τ := by simpa using (hasDerivAt_id τ).const_mul r
    exact hd.hasDerivWithinAt
  have hφ_img : φ '' Ioi 0 = Ioi 0 := by
    ext t; simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨τ, hτ, rfl⟩; exact mul_pos hr hτ
    · intro ht; exact ⟨r⁻¹ * t, mul_pos (inv_pos.mpr hr) ht, mul_inv_cancel_left₀ hr.ne' t⟩
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj
    (fun t : ℝ ↦ (oddExt g (r - t) - oddExt g (r + t)) / (t : ℂ))
  rw [hφ_img] at hch
  rw [hch]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) ↦ ?_
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [abs_of_pos hr, Complex.real_smul]
  dsimp only [φ]
  rw [Complex.ofReal_mul, show r - r * τ = r * (1 - τ) by ring,
    show r + r * τ = r * (1 + τ) by ring]
  field_simp [hr_c]

private lemma integral_Ioi_eq_mul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (h : ℝ → E) :
    (∫ y in Ioi (0 : ℝ), h y) = ∫ r in Ioi (0 : ℝ), |c| • h (c * r) := by
  let φ : ℝ → ℝ := fun r ↦ c * r
  have hφ_inj : InjOn φ (Ioi 0) := fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ c (Ioi 0) r := fun r _ ↦ by
    have hd : HasDerivAt φ c r := by simpa using (hasDerivAt_id r).const_mul c
    exact hd.hasDerivWithinAt
  have hφ_img : φ '' Ioi 0 = Ioi 0 := by
    ext y; simp only [mem_image, mem_Ioi, φ]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr
    · intro hy; exact ⟨c⁻¹ * y, mul_pos (inv_pos.mpr hc) hy, mul_inv_cancel_left₀ hc.ne' y⟩
  have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj h
  rwa [hφ_img] at hch

private lemma integrableOn_Ioi_comp_mul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) {f : ℝ → E} (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun r : ℝ ↦ f (c * r)) (Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ ↦ |c| • f (c * r)) (Ioi 0) := by
    have hch := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_Ioi (a := (0 : ℝ)))
      (fun r _ ↦ (by simpa using (hasDerivAt_id r).const_mul c :
        HasDerivAt (fun x : ℝ ↦ c * x) c r).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ hc.ne' h) f
    have himg : (fun x : ℝ ↦ c * x) '' Ioi 0 = Ioi 0 := by
      ext y; simp only [mem_image, mem_Ioi]
      exact ⟨by rintro ⟨r, hr, rfl⟩; exact mul_pos hc hr,
        fun hy ↦ ⟨c⁻¹ * y, mul_pos (inv_pos.mpr hc) hy, mul_inv_cancel_left₀ hc.ne' y⟩⟩
    exact hch.mp (himg.symm ▸ hf)
  refine (h1.smul c⁻¹).congr (Eventually.of_forall fun r ↦ ?_)
  dsimp only [Pi.smul_apply]
  rw [abs_of_pos hc, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

private lemma rpow_mul_const_Ioi_complex {c : ℝ} (hc : 0 < c) (s : ℂ) (f : ℝ → ℂ) :
    (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * f (c * r)) =
      (c : ℂ) ^ (-s) * mellin f s := by
  have hscale : mellin f s =
      ∫ r in Ioi (0 : ℝ), |c| • (((c * r : ℝ) : ℂ) ^ (s - 1) • f (c * r)) := by
    rw [mellin]
    exact integral_Ioi_eq_mul_const hc (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • f y)
  have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hrew : (∫ r in Ioi (0 : ℝ), |c| • (((c * r : ℝ) : ℂ) ^ (s - 1) • f (c * r))) =
      (c : ℂ) ^ s * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * f (c * r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [abs_of_pos hc, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hc.le hr.le]
    have hcp : (c : ℂ) * (c : ℂ) ^ (s - 1) = (c : ℂ) ^ s := by
      have h1 : (c : ℂ) * (c : ℂ) ^ (s - 1) = (c : ℂ) ^ (1 : ℂ) * (c : ℂ) ^ (s - 1) := by
        rw [Complex.cpow_one]
      rw [h1, ← Complex.cpow_add _ _ hc_c]
      congr 1; ring
    calc (c : ℂ) * ((c : ℂ) ^ (s - 1) * (r : ℂ) ^ (s - 1) * f (c * r))
        = ((c : ℂ) * (c : ℂ) ^ (s - 1)) * ((r : ℂ) ^ (s - 1) * f (c * r)) := by ring
      _ = (c : ℂ) ^ s * ((r : ℂ) ^ (s - 1) * f (c * r)) := by rw [hcp]
  rw [hscale, hrew, ← mul_assoc, ← Complex.cpow_add _ _ hc_c, neg_add_cancel, Complex.cpow_zero,
    one_mul]

private lemma rpow_mul_const_Ioi_real {c : ℝ} (hc : 0 < c) (σ : ℝ) (f : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r ^ (σ - 1) * f (c * r)) =
      c ^ (-σ) * ∫ y in Ioi (0 : ℝ), y ^ (σ - 1) * f y := by
  have hscale : (∫ y in Ioi (0 : ℝ), y ^ (σ - 1) * f y) =
      ∫ r in Ioi (0 : ℝ), |c| • ((c * r) ^ (σ - 1) * f (c * r)) :=
    integral_Ioi_eq_mul_const hc (fun y : ℝ ↦ y ^ (σ - 1) * f y)
  have hrew : (∫ r in Ioi (0 : ℝ), |c| • ((c * r) ^ (σ - 1) * f (c * r))) =
      c ^ σ * ∫ r in Ioi (0 : ℝ), r ^ (σ - 1) * f (c * r) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [abs_of_pos hc, smul_eq_mul, Real.mul_rpow hc.le hr.le]
    have hcp : c * c ^ (σ - 1) = c ^ σ := by
      have h1 : c * c ^ (σ - 1) = c ^ (1 : ℝ) * c ^ (σ - 1) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hc]
      congr 1; ring
    calc c * (c ^ (σ - 1) * r ^ (σ - 1) * f (c * r))
        = (c * c ^ (σ - 1)) * (r ^ (σ - 1) * f (c * r)) := by ring
      _ = c ^ σ * (r ^ (σ - 1) * f (c * r)) := by rw [hcp]
  rw [hscale, hrew, ← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]

/-- Continuity of `mellinKernelOp α g` on `(0, ∞)` under `HasMellinKernelDecay g q p`. -/
theorem HasMellinKernelDecay.continuousOn_mellinKernelOp {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) (α : ℝ) :
    ContinuousOn (mellinKernelOp α g) (Ioi 0) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_infty hg
  have hH_cont : ContinuousOn (Complex.hilbertTransformPV (oddExt g)) (Ioi 0) := by
    intro r₀ (hr₀ : 0 < r₀)
    let a : ℝ := r₀ / 2
    let b : ℝ := 2 * r₀
    have ha : 0 < a := by positivity
    have hab : a ≤ b := by dsimp [a, b]; linarith
    suffices hIcc : ContinuousOn (Complex.hilbertTransformPV (oddExt g)) (Icc a b) from
      (hIcc.continuousAt
        (Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))).continuousWithinAt
    have hcont_d : ContinuousOn (deriv (oddExt g)) (Icc (a / 2) (3 * b / 2)) := by
      refine (hg.cont_deriv_Ioi.mono fun y (hy : y ∈ Icc (a / 2) (3 * b / 2)) ↦
        show 0 < y by linarith [hy.1]).congr fun y hy ↦ ?_
      rw [oddExt_deriv_ne_zero hg (by linarith [hy.1]), abs_of_pos (by linarith [hy.1])]
    obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL a ⟨by linarith, by linarith⟩)
    let T : ℝ := max 2 (2 / a + 1)
    have hT2 : 2 ≤ T := le_max_left _ _
    have hTa : 2 / a + 1 ≤ T := le_max_right _ _
    have hcont_u : ContinuousOn (oddExt g) (Icc (b * (1 - T)) (b * (1 + T))) :=
      (oddExt_continuous hg).continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_u
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by nlinarith, by nlinarith⟩)
    let F : ℝ → ℝ → ℂ := fun r τ ↦ (oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))) / (τ : ℂ)
    let bound : ℝ → ℝ := fun τ ↦
      if τ ≤ 1 / 2 then 2 * b * L
      else if τ ≤ T then 4 * M
      else (2 * C₁ * (a / 2) ^ (-p)) * τ ^ (-p - 1)
    have hbound_int : IntegrableOn bound (Ioi 0) := by
      have hsplit : Ioi (0 : ℝ) = Ioc 0 (1 / 2) ∪ (Ioc (1 / 2) T ∪ Ioi T) := by
        ext τ; simp only [mem_Ioi, mem_union, mem_Ioc]
        constructor
        · intro hτ0
          by_cases h1 : τ ≤ 1 / 2
          · exact Or.inl ⟨hτ0, h1⟩
          · by_cases h2 : τ ≤ T
            · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
            · exact Or.inr (Or.inr (not_le.mp h2))
        · rintro (⟨hτ0, _⟩ | ⟨hτ1, _⟩ | hτ2) <;> linarith
      rw [hsplit]
      refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
      · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * b * L)).congr_fun
          (fun τ hτ ↦ ?_) measurableSet_Ioc
        dsimp only [bound]
        split_ifs <;> linarith [hτ.2]
      · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 4 * M)).congr_fun
          (fun τ hτ ↦ ?_) measurableSet_Ioc
        dsimp only [bound]
        split_ifs <;> linarith [hτ.1, hτ.2]
      · refine ((integrableOn_Ioi_rpow_of_lt (by linarith [hg.hp0] : -p - 1 < -1)
          (by linarith : (0 : ℝ) < T)).const_mul (2 * C₁ * (a / 2) ^ (-p))).congr
          (ae_restrict_mem measurableSet_Ioi |>.mono fun τ (hτ : T < τ) ↦ ?_)
        dsimp only [bound]
        split_ifs <;> linarith
    have hdom_cont : ContinuousOn (fun r : ℝ ↦ ∫ τ in Ioi (0 : ℝ), F r τ) (Icc a b) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · intro r hr
        have hcr : ContinuousOn (F r) (Ioi 0) :=
          ((((oddExt_continuous hg).comp
              (continuous_const.mul (continuous_const.sub continuous_id))).sub
            ((oddExt_continuous hg).comp
              (continuous_const.mul (continuous_const.add continuous_id)))).continuousOn).div
            Complex.continuous_ofReal.continuousOn fun _ (hτ : 0 < _) ↦
              Complex.ofReal_ne_zero.mpr hτ.ne'
        exact hcr.aestronglyMeasurable measurableSet_Ioi
      · intro r hr
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
        dsimp only [F, bound]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le]
        by_cases h1 : τ ≤ 1 / 2
        · simp only [h1, ↓reduceIte]
          rw [div_le_iff₀ hτ]
          have hmvt :=
            (convex_Icc (r * (1 - τ)) (r * (1 + τ))).norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun y hy ↦ (oddExt_differentiableAt_ne_zero hg
                (by nlinarith [hr.1, hy.1])).hasDerivAt.hasDerivWithinAt)
            (fun y hy ↦ hL y ⟨by nlinarith [hr.1, hy.1], by nlinarith [hr.2, hy.2]⟩)
            (right_mem_Icc.mpr (by nlinarith [hr.1, hτ]))
            (left_mem_Icc.mpr (by nlinarith [hr.1, hτ]))
          rw [Real.norm_of_nonpos (by nlinarith [hr.1, hτ] : r * (1 - τ) - r * (1 + τ) ≤ 0)] at hmvt
          calc ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖
              ≤ L * -(r * (1 - τ) - r * (1 + τ)) := hmvt
            _ = L * (2 * r * τ) := by ring
            _ ≤ L * (2 * b * τ) := mul_le_mul_of_nonneg_left (by nlinarith [hr.2, hτ]) hL0
            _ = 2 * b * L * τ := by ring
        · simp only [h1, ↓reduceIte]
          push Not at h1
          by_cases h2 : τ ≤ T
          · simp only [h2, ↓reduceIte]
            have hb_pos : 0 < b := ha.trans_le hab
            have h1T : 1 - T ≤ 0 := by linarith
            have hm1 : r * (1 - τ) ∈ Icc (b * (1 - T)) (b * (1 + T)) :=
              ⟨by nlinarith [hr.1, hr.2, hτ, h2, h1T], by nlinarith [hr.1, hr.2, hτ, hT2]⟩
            have hm2 : r * (1 + τ) ∈ Icc (b * (1 - T)) (b * (1 + T)) :=
              ⟨by nlinarith [hr.1, hτ, hT2], by nlinarith [hr.1, hr.2, hτ, h2]⟩
            calc ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖ / τ
                ≤ (‖oddExt g (r * (1 - τ))‖ + ‖oddExt g (r * (1 + τ))‖) / τ := by
                  gcongr; exact norm_sub_le _ _
              _ ≤ (‖oddExt g (r * (1 - τ))‖ + ‖oddExt g (r * (1 + τ))‖) / (1 / 2) :=
                  div_le_div_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))
                    (by norm_num) h1.le
              _ ≤ (M + M) / (1 / 2) := by gcongr; exacts [hM _ hm1, hM _ hm2]
              _ = 4 * M := by ring
          · simp only [h2, ↓reduceIte]
            push Not at h2
            have h2a : 2 ≤ a * T := by
              have := (div_le_iff₀ ha).mp (by linarith : 2 / a ≤ T)
              linarith
            have haT2 : 1 ≤ a * (T / 2) := by linarith
            have htm1_ge : τ / 2 ≤ τ - 1 := by linarith
            have hr_tm1 : 1 ≤ |r * (1 - τ)| := by
              rw [abs_mul, abs_of_pos (ha.trans_le hr.1), abs_sub_comm,
                abs_of_pos (by linarith : 0 < τ - 1)]
              have : a * (τ / 2) ≥ a * (T / 2) := by gcongr
              nlinarith [hr.1]
            have hr_tp1 : 1 ≤ |r * (1 + τ)| := by
              rw [abs_mul, abs_of_pos (ha.trans_le hr.1), abs_of_pos (by linarith : 0 < 1 + τ)]
              have : a * (1 + τ) ≥ a * (τ / 2) := by nlinarith
              have : a * (τ / 2) ≥ a * (T / 2) := by gcongr
              nlinarith [hr.1]
            have hb1' : ‖oddExt g (r * (1 - τ))‖ ≤ C₁ * (a / 2) ^ (-p) * τ ^ (-p) := by
              calc ‖oddExt g (r * (1 - τ))‖
                  ≤ C₁ * |r * (1 - τ)| ^ (-p) := oddExt_norm_bound_infty hb₁ hr_tm1
                _ = C₁ * (r * (τ - 1)) ^ (-p) := by
                    rw [abs_mul, abs_of_pos (ha.trans_le hr.1), abs_sub_comm,
                      abs_of_pos (by linarith : 0 < τ - 1)]
                _ ≤ C₁ * ((a / 2) * τ) ^ (-p) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hr.1])
                        (by linarith [hg.hp0])) hC₁
                _ = C₁ * (a / 2) ^ (-p) * τ ^ (-p) := by
                    rw [Real.mul_rpow (by positivity) hτ.le]; ring
            have hb2' : ‖oddExt g (r * (1 + τ))‖ ≤ C₁ * (a / 2) ^ (-p) * τ ^ (-p) := by
              calc ‖oddExt g (r * (1 + τ))‖
                  ≤ C₁ * |r * (1 + τ)| ^ (-p) := oddExt_norm_bound_infty hb₁ hr_tp1
                _ = C₁ * (r * (1 + τ)) ^ (-p) := by
                    rw [abs_mul, abs_of_pos (ha.trans_le hr.1),
                      abs_of_pos (by linarith : 0 < 1 + τ)]
                _ ≤ C₁ * ((a / 2) * τ) ^ (-p) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hr.1])
                        (by linarith [hg.hp0])) hC₁
                _ = C₁ * (a / 2) ^ (-p) * τ ^ (-p) := by
                    rw [Real.mul_rpow (by positivity) hτ.le]; ring
            calc ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖ / τ
                ≤ (‖oddExt g (r * (1 - τ))‖ + ‖oddExt g (r * (1 + τ))‖) / τ := by
                  gcongr; exact norm_sub_le _ _
              _ ≤ (2 * C₁ * (a / 2) ^ (-p) * τ ^ (-p)) / τ := by
                  gcongr; linarith
              _ = (2 * C₁ * (a / 2) ^ (-p)) * (τ ^ (-p) * τ⁻¹) := by ring
              _ = (2 * C₁ * (a / 2) ^ (-p)) * τ ^ (-p - 1) := by
                  rw [← Real.rpow_neg_one, ← Real.rpow_add hτ]
                  ring_nf
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
        dsimp only [F]
        exact ((((oddExt_continuous hg).comp (continuous_id.mul continuous_const)).sub
          ((oddExt_continuous hg).comp (continuous_id.mul continuous_const))).div_const
          (τ : ℂ)).continuousOn
    refine (hdom_cont.const_smul ((Real.pi : ℂ)⁻¹)).congr fun r hr ↦ ?_
    change Complex.hilbertTransformPV (oddExt g) r = (Real.pi : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), F r τ
    exact hg.hilbertTransformPV_oddExt_eq_folded (ha.trans_le hr.1)
  have hg_cont_Ioi : ContinuousOn g (Ioi 0) := hg.cont_Ici.mono Ioi_subset_Ici_self
  refine (continuousOn_const.mul hH_cont).sub (continuousOn_const.mul hg_cont_Ioi)

/-- **Mellin transform of `Complex.hilbertTransformPV` of an odd extension**:
for `g` satisfying `HasMellinKernelDecay g q p` (`0 < q`, `0 < p ≤ 1`) and `0 < s.re < p`,
`Complex.hilbertTransformPV (y ↦ \mathrm{sgn}(y) g(|y|))` is Mellin-convergent at `s` and
`\mathcal{M}(\mathcal{H}(y \mapsto \mathrm{sgn}(y) g(|y|)))(s) =
  -\cot(\frac{\pi}{2} s)\,\mathcal{M} g(s)`. -/
theorem HasMellinKernelDecay.mellin_hilbertTransformPV_oddExt {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) {s : ℂ} (hs0 : 0 < s.re) (hsp : s.re < p) :
    MellinConvergent (Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|)) s ∧
      mellin (Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|)) s =
        -Complex.cot ((Real.pi : ℂ) / 2 * s) * mellin g s := by
  obtain ⟨D₀, D₁, hD₀, hD₁, hd₀, hd₁⟩ := exists_deriv_bounds hg
  change MellinConvergent (Complex.hilbertTransformPV (oddExt g)) s ∧
    mellin (Complex.hilbertTransformPV (oddExt g)) s =
      -Complex.cot ((Real.pi : ℂ) / 2 * s) * mellin g s
  have hs1 : s.re < 1 := lt_of_lt_of_le hsp hg.hp1
  let K : ℝ × ℝ → ℂ := fun z ↦
    (z.1 : ℂ) ^ (s - 1) * ((oddExt g (z.1 * (1 - z.2)) - oddExt g (z.1 * (1 + z.2))) / (z.2 : ℂ))
  have hK_cont : ContinuousOn K (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    have h1 : ContinuousOn (fun z : ℝ × ℝ ↦ (z.1 : ℂ) ^ (s - 1)) (Ioi 0 ×ˢ Ioi 0) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.cpow_const
        fun z (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ Or.inl (by simpa using hz.1)
    have h2 : ContinuousOn
        (fun z : ℝ × ℝ ↦ (oddExt g (z.1 * (1 - z.2)) - oddExt g (z.1 * (1 + z.2))) / (z.2 : ℂ))
        (Ioi 0 ×ˢ Ioi 0) :=
      ((((oddExt_continuous hg).comp
          (continuous_fst.mul (continuous_const.sub continuous_snd))).sub
        ((oddExt_continuous hg).comp
          (continuous_fst.mul (continuous_const.add continuous_snd)))).continuousOn).div
        (Complex.continuous_ofReal.comp continuous_snd).continuousOn
        fun z (hz : z ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ Complex.ofReal_ne_zero.mpr hz.2.ne'
    exact h1.mul h2
  have hK_meas : AEStronglyMeasurable K
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    exact hK_cont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have h_small_τ : ∃ M₁ ≥ (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
      IntegrableOn (fun r : ℝ ↦ K (r, τ)) (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), ‖K (r, τ)‖) ≤ M₁ := by
    let A₀ : ℝ := D₀ * (1 / 2 : ℝ) ^ (q - 1)
    have hA₀ : 0 ≤ A₀ := mul_nonneg hD₀ (Real.rpow_nonneg (by positivity) _)
    let B₀ : ℝ := max D₀ D₁
    have hB₀ : 0 ≤ B₀ := le_max_of_le_left hD₀
    have hcont_d12 : ContinuousOn (deriv (oddExt g)) (Icc (1 / 2 : ℝ) 3) := by
      refine (hg.cont_deriv_Ioi.mono fun y (hy : y ∈ Icc (1 / 2 : ℝ) 3) ↦
        show 0 < y by linarith [hy.1]).congr fun y hy ↦ ?_
      rw [oddExt_deriv_ne_zero hg (by linarith [hy.1]), abs_of_pos (by linarith [hy.1])]
    obtain ⟨A₁, hA₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d12
    have hA₁0 : 0 ≤ A₁ := (norm_nonneg _).trans (hA₁ 1 ⟨by norm_num, by norm_num⟩)
    let A₂ : ℝ := D₁ * (1 / 2 : ℝ) ^ (-p - 1)
    have hA₂ : 0 ≤ A₂ := mul_nonneg hD₁ (Real.rpow_nonneg (by positivity) _)
    let domR : ℝ → ℝ := fun r ↦
      if r ≤ 1 then (2 * A₀) * r ^ (s.re + q - 1) + (2 * B₀) * r ^ s.re
      else if r ≤ 2 then (2 * A₁) * r ^ s.re
      else (2 * A₂) * r ^ (s.re - p - 1)
    have hdomR_int : IntegrableOn domR (Ioi 0) := by
      have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ (Ioc 1 2 ∪ Ioi 2) := by
        ext r; simp only [mem_Ioi, mem_union, mem_Ioc]
        refine ⟨fun hr0 ↦ ?_, ?_⟩
        · by_cases h1 : r ≤ 1
          · exact Or.inl ⟨hr0, h1⟩
          · by_cases h2 : r ≤ 2
            · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
            · exact Or.inr (Or.inr (not_le.mp h2))
        · rintro (⟨hr0, _⟩ | ⟨hr1, _⟩ | hr2) <;> linarith
      rw [hsplit]
      refine IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_)
      · have hi1 : IntegrableOn (fun r : ℝ ↦ (2 * A₀) * r ^ (s.re + q - 1)) (Ioc 0 1) :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by linarith [hg.hq] : -1 < s.re + q - 1)).1.const_mul _
        have hi2 : IntegrableOn (fun r : ℝ ↦ (2 * B₀) * r ^ s.re) (Ioc 0 1) :=
          (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re)).1.const_mul _
        refine (hi1.add hi2).congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
        dsimp only [domR, Pi.add_apply]; split_ifs <;> linarith [hr.2]
      · refine (((intervalIntegral.intervalIntegrable_rpow'
          (by linarith : -1 < s.re)).1.mono_set (Ioc_subset_Ioc_left zero_le_one)).const_mul
          (2 * A₁)).congr (ae_restrict_mem measurableSet_Ioc |>.mono fun r hr ↦ ?_)
        dsimp only [domR]
        split_ifs <;> linarith [hr.1, hr.2]
      · refine ((integrableOn_Ioi_rpow_of_lt (by linarith [hg.hp0] : s.re - p - 1 < -1)
          (by norm_num : (0 : ℝ) < 2)).const_mul (2 * A₂)).congr
          (ae_restrict_mem measurableSet_Ioi |>.mono fun r (hr : 2 < r) ↦ ?_)
        dsimp only [domR]
        split_ifs <;> linarith
    refine ⟨∫ r in Ioi (0 : ℝ), domR r,
      setIntegral_nonneg measurableSet_Ioi fun r (hr0 : 0 < r) ↦ ?_,
      fun τ hτ0 hτ12 ↦ ?_⟩
    · dsimp only [domR]
      split_ifs
      · exact add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _))
          (mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _))
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _)
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le _)
    · have hpoint : ∀ r : ℝ, 0 < r → ‖K (r, τ)‖ ≤ domR r := by
        intro r hr0
        dsimp only [K, domR]
        rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.sub_re,
          Complex.one_re, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
        by_cases hr1 : r ≤ 1
        · simp only [hr1, ↓reduceIte]
          have hL : ∀ y ∈ Icc (r * (1 - τ)) (r * (1 + τ)),
              ‖deriv (oddExt g) y‖ ≤ A₀ * r ^ (q - 1) + B₀ := by
            intro y hy
            have hy_ge : r / 2 ≤ y := by nlinarith [hy.1]
            have hy_pos : 0 < y := by linarith
            by_cases hy1 : y ≤ 1
            · have hb := oddExt_deriv_bound_zero hg hd₀ (by rwa [abs_of_pos hy_pos])
                (by rwa [abs_of_pos hy_pos])
              rw [abs_of_pos hy_pos] at hb
              by_cases hq1 : q - 1 ≤ 0
              · have hpow : y ^ (q - 1) ≤ (1 / 2 : ℝ) ^ (q - 1) * r ^ (q - 1) := by
                  rw [← Real.mul_rpow (by positivity) hr0.le]
                  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hq1
                have hle1 : ‖deriv (oddExt g) y‖ ≤ A₀ * r ^ (q - 1) := by
                  calc ‖deriv (oddExt g) y‖ ≤ D₀ * y ^ (q - 1) := hb
                    _ ≤ D₀ * ((1 / 2 : ℝ) ^ (q - 1) * r ^ (q - 1)) :=
                        mul_le_mul_of_nonneg_left hpow hD₀
                    _ = A₀ * r ^ (q - 1) := by dsimp [A₀]; ring
                linarith
              · push Not at hq1
                have hy_pow1 : y ^ (q - 1) ≤ 1 := Real.rpow_le_one hy_pos.le hy1 hq1.le
                have hle2 : ‖deriv (oddExt g) y‖ ≤ B₀ := by
                  calc ‖deriv (oddExt g) y‖ ≤ D₀ * y ^ (q - 1) := hb
                    _ ≤ D₀ * 1 := mul_le_mul_of_nonneg_left hy_pow1 hD₀
                    _ = D₀ := mul_one _
                    _ ≤ B₀ := le_max_left _ _
                have hnn : 0 ≤ A₀ * r ^ (q - 1) := mul_nonneg hA₀ (Real.rpow_nonneg hr0.le _)
                linarith
            · push Not at hy1
              have hb := oddExt_deriv_bound_infty hg hd₁ (by rw [abs_of_pos hy_pos]; exact hy1.le)
              rw [abs_of_pos hy_pos] at hb
              have hy_pow : y ^ (-p - 1) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hy1.le (by linarith [hg.hp0])
              have hle2 : ‖deriv (oddExt g) y‖ ≤ B₀ := by
                calc ‖deriv (oddExt g) y‖ ≤ D₁ * y ^ (-p - 1) := hb
                  _ ≤ D₁ * 1 := mul_le_mul_of_nonneg_left hy_pow hD₁
                  _ = D₁ := mul_one _
                  _ ≤ B₀ := le_max_right _ _
              have hnn : 0 ≤ A₀ * r ^ (q - 1) := mul_nonneg hA₀ (Real.rpow_nonneg hr0.le _)
              linarith
          have hmvt :=
            (convex_Icc (r * (1 - τ)) (r * (1 + τ))).norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun y hy ↦ (oddExt_differentiableAt_ne_zero hg
                (by nlinarith [hy.1])).hasDerivAt.hasDerivWithinAt)
              hL (right_mem_Icc.mpr (by nlinarith)) (left_mem_Icc.mpr (by nlinarith))
          rw [Real.norm_of_nonpos (by nlinarith : r * (1 - τ) - r * (1 + τ) ≤ 0)] at hmvt
          have hdiv : ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖ / τ ≤
              (A₀ * r ^ (q - 1) + B₀) * (2 * r) := by
            rw [div_le_iff₀ hτ0]
            calc ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖
                ≤ (A₀ * r ^ (q - 1) + B₀) * -(r * (1 - τ) - r * (1 + τ)) := hmvt
              _ = (A₀ * r ^ (q - 1) + B₀) * (2 * r) * τ := by ring
          calc r ^ (s.re - 1) * (‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖ / τ)
              ≤ r ^ (s.re - 1) * ((A₀ * r ^ (q - 1) + B₀) * (2 * r)) :=
                mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hr0.le _)
            _ = (2 * A₀) * (r ^ (s.re - 1) * r ^ (q - 1) * r ^ (1 : ℝ)) +
                  (2 * B₀) * (r ^ (s.re - 1) * r ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; ring
            _ = (2 * A₀) * r ^ (s.re + q - 1) + (2 * B₀) * r ^ s.re := by
                rw [← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
                congr 2 <;> congr 1 <;> ring
        · simp only [hr1, ↓reduceIte]
          push Not at hr1
          by_cases hr2 : r ≤ 2
          · simp only [hr2, ↓reduceIte]
            have hmvt :=
              (convex_Icc (r * (1 - τ)) (r * (1 + τ))).norm_image_sub_le_of_norm_hasDerivWithin_le
                (fun y hy ↦ (oddExt_differentiableAt_ne_zero hg
                  (by nlinarith [hy.1])).hasDerivAt.hasDerivWithinAt)
                (fun y hy ↦ hA₁ y ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩)
                (right_mem_Icc.mpr (by nlinarith)) (left_mem_Icc.mpr (by nlinarith))
            rw [Real.norm_of_nonpos (by nlinarith : r * (1 - τ) - r * (1 + τ) ≤ 0)] at hmvt
            have hdiv : ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖ / τ ≤
                A₁ * (2 * r) := by
              rw [div_le_iff₀ hτ0]
              calc ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖
                  ≤ A₁ * -(r * (1 - τ) - r * (1 + τ)) := hmvt
                _ = A₁ * (2 * r) * τ := by ring
            calc r ^ (s.re - 1) * (‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖ / τ)
                ≤ r ^ (s.re - 1) * (A₁ * (2 * r)) :=
                  mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hr0.le _)
              _ = (2 * A₁) * (r ^ (s.re - 1) * r ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
              _ = (2 * A₁) * r ^ s.re := by
                  rw [← Real.rpow_add hr0]; congr 2; ring
          · simp only [hr2, ↓reduceIte]
            push Not at hr2
            have hmvt :=
              (convex_Icc (r * (1 - τ)) (r * (1 + τ))).norm_image_sub_le_of_norm_hasDerivWithin_le
                (fun y hy ↦ (oddExt_differentiableAt_ne_zero hg
                  (by nlinarith [hy.1])).hasDerivAt.hasDerivWithinAt)
                (fun y hy ↦ by
                  have hy_pos : 0 < y := by nlinarith [hy.1]
                  have hy1 : 1 ≤ y := by nlinarith [hy.1]
                  have hb := oddExt_deriv_bound_infty hg hd₁
                    (by rw [abs_of_pos hy_pos]; exact hy1)
                  rw [abs_of_pos hy_pos] at hb
                  have hpow : y ^ (-p - 1) ≤ (1 / 2 : ℝ) ^ (-p - 1) * r ^ (-p - 1) := by
                    rw [← Real.mul_rpow (by positivity) hr0.le]
                    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hy.1])
                      (by linarith [hg.hp0])
                  calc ‖deriv (oddExt g) y‖ ≤ D₁ * y ^ (-p - 1) := hb
                    _ ≤ D₁ * ((1 / 2 : ℝ) ^ (-p - 1) * r ^ (-p - 1)) :=
                        mul_le_mul_of_nonneg_left hpow hD₁
                    _ = A₂ * r ^ (-p - 1) := by dsimp [A₂]; ring)
                (right_mem_Icc.mpr (by nlinarith)) (left_mem_Icc.mpr (by nlinarith))
            rw [Real.norm_of_nonpos (by nlinarith : r * (1 - τ) - r * (1 + τ) ≤ 0)] at hmvt
            have hdiv : ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖ / τ ≤
                (A₂ * r ^ (-p - 1)) * (2 * r) := by
              rw [div_le_iff₀ hτ0]
              calc ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖
                  ≤ (A₂ * r ^ (-p - 1)) * -(r * (1 - τ) - r * (1 + τ)) := hmvt
                _ = (A₂ * r ^ (-p - 1)) * (2 * r) * τ := by ring
            calc r ^ (s.re - 1) * (‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖ / τ)
                ≤ r ^ (s.re - 1) * ((A₂ * r ^ (-p - 1)) * (2 * r)) :=
                  mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hr0.le _)
              _ = (2 * A₂) * (r ^ (s.re - 1) * r ^ (-p - 1) * r ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
              _ = (2 * A₂) * r ^ (s.re - p - 1) := by
                  rw [← Real.rpow_add hr0, ← Real.rpow_add hr0]
                  congr 2; ring
      have hint_r : IntegrableOn (fun r : ℝ ↦ K (r, τ)) (Ioi 0) := by
        refine hdomR_int.mono' ?_ ?_
        · exact (hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ show (r, τ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from
              ⟨hr, hτ0⟩)).aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
          exact hpoint r hr
      refine ⟨hint_r, setIntegral_mono_on hint_r.norm hdomR_int measurableSet_Ioi fun r hr ↦ ?_⟩
      exact hpoint r hr
  let Cu : ℝ := ∫ y in Ioi (0 : ℝ), y ^ (s.re - 1) * ‖oddExt g y‖
  have hCu_int : IntegrableOn (fun y : ℝ ↦ y ^ (s.re - 1) * ‖oddExt g y‖) (Ioi 0) :=
    integrable_oddExt_norm_rpow hg hs0 hsp
  have hscale_real : ∀ {c : ℝ} (hc : 0 < c),
      IntegrableOn (fun r : ℝ ↦ r ^ (s.re - 1) * ‖oddExt g (c * r)‖) (Ioi 0) := by
    intro c hc
    have hs' := integrableOn_Ioi_comp_mul_const hc hCu_int
    refine (hs'.const_mul (c ^ (-(s.re - 1)))).congr
      (ae_restrict_mem measurableSet_Ioi |>.mono fun r (hr : 0 < r) ↦ ?_)
    dsimp only
    rw [Real.mul_rpow hc.le hr.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hc,
      neg_add_cancel, Real.rpow_zero, one_mul]
  have h_ne_one : ∀ τ : ℝ, 0 < τ → τ ≠ 1 →
      IntegrableOn (fun r : ℝ ↦ K (r, τ)) (Ioi 0) ∧
        (∫ r in Ioi (0 : ℝ), ‖K (r, τ)‖) ≤
          Cu * (τ⁻¹ * |1 - τ| ^ (-s.re) + τ⁻¹ * (1 + τ) ^ (-s.re)) := by
    intro τ hτ0 hτ1
    have h1m_pos : 0 < |1 - τ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hτ1))
    have h1p_pos : 0 < 1 + τ := by linarith
    have hi1 : IntegrableOn (fun r : ℝ ↦ r ^ (s.re - 1) * ‖oddExt g (|1 - τ| * r)‖) (Ioi 0) :=
      hscale_real h1m_pos
    have hi2 : IntegrableOn (fun r : ℝ ↦ r ^ (s.re - 1) * ‖oddExt g ((1 + τ) * r)‖) (Ioi 0) :=
      hscale_real h1p_pos
    have hdom : IntegrableOn (fun r : ℝ ↦
        τ⁻¹ * (r ^ (s.re - 1) * ‖oddExt g (|1 - τ| * r)‖ +
          r ^ (s.re - 1) * ‖oddExt g ((1 + τ) * r)‖)) (Ioi 0) :=
      (hi1.add hi2).const_mul τ⁻¹
    have hpoint : ∀ r : ℝ, 0 < r →
        ‖K (r, τ)‖ ≤ τ⁻¹ * (r ^ (s.re - 1) * ‖oddExt g (|1 - τ| * r)‖ +
          r ^ (s.re - 1) * ‖oddExt g ((1 + τ) * r)‖) := by
      intro r hr0
      dsimp only [K]
      rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.sub_re,
        Complex.one_re, Complex.norm_real, Real.norm_of_nonneg hτ0.le, div_eq_inv_mul]
      have hodd_abs : ‖oddExt g (r * (1 - τ))‖ = ‖oddExt g (|1 - τ| * r)‖ := by
        rcases lt_or_gt_of_ne hτ1 with hlt | hgt
        · rw [abs_of_pos (by linarith : 0 < 1 - τ), mul_comm]
        · rw [abs_of_neg (by linarith : 1 - τ < 0), neg_sub,
            show (τ - 1) * r = -(r * (1 - τ)) by ring, oddExt_neg, norm_neg]
      have hcomm : r * (1 + τ) = (1 + τ) * r := mul_comm _ _
      calc r ^ (s.re - 1) * (τ⁻¹ * ‖oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))‖)
          ≤ r ^ (s.re - 1) * (τ⁻¹ * (‖oddExt g (r * (1 - τ))‖ + ‖oddExt g (r * (1 + τ))‖)) := by
            gcongr; exact norm_sub_le _ _
        _ = τ⁻¹ * (r ^ (s.re - 1) * ‖oddExt g (|1 - τ| * r)‖ +
              r ^ (s.re - 1) * ‖oddExt g ((1 + τ) * r)‖) := by
            rw [hodd_abs, hcomm]; ring
    have hint_r : IntegrableOn (fun r : ℝ ↦ K (r, τ)) (Ioi 0) := by
      refine hdom.mono' ?_ ?_
      · exact (hK_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ show (r, τ) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from
            ⟨hr, hτ0⟩)).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
        exact hpoint r hr
    refine ⟨hint_r, ?_⟩
    calc (∫ r in Ioi (0 : ℝ), ‖K (r, τ)‖)
        ≤ ∫ r in Ioi (0 : ℝ),
            τ⁻¹ * (r ^ (s.re - 1) * ‖oddExt g (|1 - τ| * r)‖ +
              r ^ (s.re - 1) * ‖oddExt g ((1 + τ) * r)‖) :=
          setIntegral_mono_on hint_r.norm hdom measurableSet_Ioi fun r hr ↦ hpoint r hr
      _ = τ⁻¹ * ((∫ r in Ioi (0 : ℝ), r ^ (s.re - 1) * ‖oddExt g (|1 - τ| * r)‖) +
            (∫ r in Ioi (0 : ℝ), r ^ (s.re - 1) * ‖oddExt g ((1 + τ) * r)‖)) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ = Cu * (τ⁻¹ * |1 - τ| ^ (-s.re) + τ⁻¹ * (1 + τ) ^ (-s.re)) := by
          rw [rpow_mul_const_Ioi_real h1m_pos s.re (fun y ↦ ‖oddExt g y‖),
            rpow_mul_const_Ioi_real h1p_pos s.re (fun y ↦ ‖oddExt g y‖)]
          dsimp only [Cu]; ring
  obtain ⟨M₁, hM₁0, hM₁⟩ := h_small_τ
  have hae1 : ∀ᵐ τ : ℝ ∂volume, τ ≠ 1 := by
    rw [ae_iff]; simp
  have hK_prod : Integrable K ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_imp_of_ae_restrict (ae_restrict_of_ae (ae_restrict_of_ae hae1))] with τ hτ0 hτ1
      exact (h_ne_one τ hτ0 (hτ1 hτ0)).1
    · let outerTail : ℝ → ℝ := fun τ ↦
        Cu * (τ⁻¹ * |1 - τ| ^ (-s.re) + τ⁻¹ * (1 + τ) ^ (-s.re))
      have houterTail_cont : ∀ {S : Set ℝ}, (∀ τ ∈ S, 0 < τ ∧ τ ≠ 1) →
          ContinuousOn outerTail S := fun hS ↦
        continuousOn_const.mul
          (((continuousOn_id.inv₀ fun τ hτ ↦ (hS τ hτ).1.ne').mul
            ((continuous_abs.comp (continuous_const.sub continuous_id)).continuousOn.rpow_const
              fun τ hτ ↦ Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr (hS τ hτ).2.symm)))).add
            ((continuousOn_id.inv₀ fun τ hτ ↦ (hS τ hτ).1.ne').mul
              ((continuousOn_const.add continuousOn_id).rpow_const
                fun τ hτ ↦ Or.inl (by
                  dsimp only [Pi.add_apply, id_eq]; linarith [(hS τ hτ).1]))))
      let outerDom : ℝ → ℝ := fun τ ↦ if τ ≤ 1 / 2 then M₁ else outerTail τ
      have houter_int : IntegrableOn outerDom (Ioi 0) := by
        have hsplit : Ioi (0 : ℝ) = Ioc 0 (1 / 2) ∪ (Ioc (1 / 2) 1 ∪ (Ioc 1 2 ∪ Ioi 2)) := by
          ext τ; simp only [mem_Ioi, mem_union, mem_Ioc]
          constructor
          · intro hτ0
            by_cases h1 : τ ≤ 1 / 2
            · exact Or.inl ⟨hτ0, h1⟩
            · by_cases h2 : τ ≤ 1
              · exact Or.inr (Or.inl ⟨not_le.mp h1, h2⟩)
              · by_cases h3 : τ ≤ 2
                · exact Or.inr (Or.inr (Or.inl ⟨not_le.mp h2, h3⟩))
                · exact Or.inr (Or.inr (Or.inr (not_le.mp h3)))
          · rintro (⟨hτ0, _⟩ | ⟨hτ1, _⟩ | ⟨hτ2, _⟩ | hτ3) <;> linarith
        rw [hsplit]
        refine IntegrableOn.union ?_ (IntegrableOn.union ?_ (IntegrableOn.union ?_ ?_))
        · refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := M₁)).congr_fun
            (fun τ hτ ↦ ?_) measurableSet_Ioc
          dsimp only [outerDom]; split_ifs <;> linarith [hτ.2]
        · have h1m_int :
              IntegrableOn (fun τ : ℝ ↦ (2 * Cu) * (1 - τ) ^ (-s.re)) (Ioo (1 / 2) 1) := by
            have hr : IntegrableOn (fun u : ℝ ↦ u ^ (-s.re)) (Ioo 0 1) := by
              rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
              exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
            have hmp :=
              (Measure.measurePreserving_sub_left volume (1 : ℝ)).integrableOn_comp_preimage
                (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
                (s := Ioo 0 1) (f := fun u : ℝ ↦ u ^ (-s.re))
            have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
              ext x; simp only [mem_preimage, mem_Ioo]
              constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
            rw [hpre] at hmp
            exact ((hmp.mpr hr).mono_set
              fun x hx ↦ ⟨by linarith [(mem_Ioo.mp hx).1], (mem_Ioo.mp hx).2⟩).const_mul (2 * Cu)
          have h1p_int : IntegrableOn (fun _ : ℝ ↦ 2 * Cu) (Ioo (1 / 2) 1) :=
            integrableOn_const (hs := measure_Ioo_lt_top.ne)
          rw [← Ioo_union_right (by norm_num : (1 / 2 : ℝ) < 1)]
          refine IntegrableOn.union ?_
            (integrableOn_singleton (x := 1) (hfx := by norm_num) (hx := by simp))
          refine (h1m_int.add h1p_int).mono'
            (ContinuousOn.aestronglyMeasurable
              ((houterTail_cont fun _ hτ ↦
                ⟨by linarith [(mem_Ioo.mp hτ).1], (mem_Ioo.mp hτ).2.ne⟩).congr
                fun τ (hτ : τ ∈ Ioo (1 / 2) 1) ↦ by
                  dsimp only [outerDom]; split_ifs <;> linarith [hτ.1])
              measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hCu0 : 0 ≤ Cu := setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦
            mul_nonneg (Real.rpow_nonneg hy.le _) (norm_nonneg _)
          have h1m_nn : 0 ≤ (1 - τ) ^ (-s.re) := Real.rpow_nonneg (by linarith [hτ.2]) _
          have h1p_nn : 0 ≤ (1 + τ) ^ (-s.re) := Real.rpow_nonneg (by linarith [hτ.1]) _
          have h1p_le : (1 + τ) ^ (-s.re) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hτ.1]) (by linarith)
          have hinv_le : τ⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith [hτ.1]) (by norm_num)]; linarith [hτ.1]
          have hnonneg : 0 ≤ outerTail τ :=
            mul_nonneg hCu0 (add_nonneg
              (mul_nonneg (inv_nonneg.mpr (by linarith [hτ.1])) (Real.rpow_nonneg (abs_nonneg _) _))
              (mul_nonneg (inv_nonneg.mpr (by linarith [hτ.1])) h1p_nn))
          dsimp only [outerDom]; split_ifs
          · linarith [hτ.1]
          · rw [Real.norm_of_nonneg hnonneg]; dsimp only [outerTail]
            rw [abs_of_nonneg (by linarith [hτ.2])]
            calc Cu * (τ⁻¹ * (1 - τ) ^ (-s.re) + τ⁻¹ * (1 + τ) ^ (-s.re))
                ≤ Cu * (2 * (1 - τ) ^ (-s.re) + 2 * 1) :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add (mul_le_mul_of_nonneg_right hinv_le h1m_nn)
                      (mul_le_mul hinv_le h1p_le h1p_nn (by norm_num))) hCu0
              _ = 2 * Cu * (1 - τ) ^ (-s.re) + 2 * Cu := by ring
        · have h1m_int : IntegrableOn (fun τ : ℝ ↦ Cu * (τ - 1) ^ (-s.re)) (Ioo 1 2) := by
            have hr : IntegrableOn (fun u : ℝ ↦ u ^ (-s.re)) (Ioo 0 1) := by
              rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
              exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
            let φ : ℝ → ℝ := fun t ↦ t - 1
            have hφ_inj : InjOn φ (Ioo 1 2) := fun _ _ _ _ h ↦ sub_left_inj.mp h
            have hφ_deriv : ∀ t ∈ Ioo (1 : ℝ) 2, HasDerivWithinAt φ 1 (Ioo 1 2) t := fun t _ ↦ by
              simpa [φ] using ((hasDerivAt_id t).sub_const (1 : ℝ)).hasDerivWithinAt
            have hφ_img : φ '' Ioo 1 2 = Ioo 0 1 := by
              ext y; simp only [mem_image, mem_Ioo, φ]
              constructor
              · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; constructor <;> linarith
              · rintro ⟨hy0, hy1⟩; exact ⟨y + 1, ⟨by linarith, by linarith⟩, by ring⟩
            have h1 : IntegrableOn (fun t : ℝ ↦ |(1 : ℝ)| • (φ t) ^ (-s.re)) (Ioo 1 2) :=
              (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
                measurableSet_Ioo hφ_deriv hφ_inj (fun u : ℝ ↦ u ^ (-s.re))).mp (hφ_img.symm ▸ hr)
            refine (h1.const_mul Cu).congr (Eventually.of_forall fun t ↦ ?_)
            dsimp only [Function.comp_def, φ]; rw [abs_one, one_smul]
          have h1p_int : IntegrableOn (fun _ : ℝ ↦ Cu) (Ioo 1 2) :=
            integrableOn_const (hs := measure_Ioo_lt_top.ne)
          rw [← Ioo_union_right (by norm_num : (1 : ℝ) < 2)]
          refine IntegrableOn.union ?_
            (integrableOn_singleton (x := 2) (hfx := by norm_num) (hx := by simp))
          refine (h1m_int.add h1p_int).mono'
            (ContinuousOn.aestronglyMeasurable
              ((houterTail_cont fun _ hτ ↦
                ⟨by linarith [(mem_Ioo.mp hτ).1], (mem_Ioo.mp hτ).1.ne'⟩).congr
                fun τ (hτ : τ ∈ Ioo 1 2) ↦ by
                  dsimp only [outerDom]; split_ifs <;> linarith [hτ.1])
              measurableSet_Ioo) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hCu0 : 0 ≤ Cu := setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦
            mul_nonneg (Real.rpow_nonneg hy.le _) (norm_nonneg _)
          have h1m_nn : 0 ≤ (τ - 1) ^ (-s.re) := Real.rpow_nonneg (by linarith [hτ.1]) _
          have h1p_nn : 0 ≤ (1 + τ) ^ (-s.re) := Real.rpow_nonneg (by linarith [hτ.1]) _
          have h1p_le : (1 + τ) ^ (-s.re) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hτ.1]) (by linarith)
          have hinv_le : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ.1.le
          have hnonneg : 0 ≤ outerTail τ :=
            mul_nonneg hCu0 (add_nonneg
              (mul_nonneg (inv_nonneg.mpr (by linarith [hτ.1])) (Real.rpow_nonneg (abs_nonneg _) _))
              (mul_nonneg (inv_nonneg.mpr (by linarith [hτ.1])) h1p_nn))
          dsimp only [outerDom]; split_ifs
          · linarith [hτ.1]
          · rw [Real.norm_of_nonneg hnonneg]; dsimp only [outerTail]
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.1])]
            calc Cu * (τ⁻¹ * (τ - 1) ^ (-s.re) + τ⁻¹ * (1 + τ) ^ (-s.re))
                ≤ Cu * (1 * (τ - 1) ^ (-s.re) + 1 * 1) :=
                  mul_le_mul_of_nonneg_left
                    (add_le_add (mul_le_mul_of_nonneg_right hinv_le h1m_nn)
                      (mul_le_mul hinv_le h1p_le h1p_nn zero_le_one)) hCu0
              _ = Cu * (τ - 1) ^ (-s.re) + Cu := by ring
        · have hdom : IntegrableOn (fun τ : ℝ ↦ (Cu * ((2 : ℝ) ^ s.re + 1)) * τ ^ (-s.re - 1))
              (Ioi 2) :=
            (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 2)).const_mul _
          refine hdom.mono'
            (ContinuousOn.aestronglyMeasurable
              ((houterTail_cont fun _ (hτ : 2 < _) ↦ ⟨by linarith, by linarith⟩).congr
                fun τ (hτ : 2 < τ) ↦ by dsimp only [outerDom]; split_ifs <;> linarith)
              measurableSet_Ioi) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 2 < τ)
          have hCu0 : 0 ≤ Cu := setIntegral_nonneg measurableSet_Ioi fun y (hy : 0 < y) ↦
            mul_nonneg (Real.rpow_nonneg hy.le _) (norm_nonneg _)
          have hτ0 : 0 < τ := by linarith
          have h1m_le : (τ - 1) ^ (-s.re) ≤ (2 : ℝ) ^ s.re * τ ^ (-s.re) := by
            calc (τ - 1) ^ (-s.re) ≤ (τ / 2) ^ (-s.re) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
              _ = (2 : ℝ) ^ s.re * τ ^ (-s.re) := by
                  rw [div_eq_mul_inv, Real.mul_rpow hτ0.le (by norm_num : (0 : ℝ) ≤ 2⁻¹),
                    Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
          have h1p_le : (1 + τ) ^ (-s.re) ≤ τ ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos hτ0 (by linarith) (by linarith)
          have hnonneg : 0 ≤ outerTail τ :=
            mul_nonneg hCu0 (add_nonneg
              (mul_nonneg (inv_nonneg.mpr hτ0.le) (Real.rpow_nonneg (abs_nonneg _) _))
              (mul_nonneg (inv_nonneg.mpr hτ0.le) (Real.rpow_nonneg (by linarith) _)))
          dsimp only [outerDom]; split_ifs
          · linarith
          · rw [Real.norm_of_nonneg hnonneg]; dsimp only [outerTail]
            rw [abs_sub_comm, abs_of_pos (by linarith : 0 < τ - 1)]
            calc Cu * (τ⁻¹ * (τ - 1) ^ (-s.re) + τ⁻¹ * (1 + τ) ^ (-s.re))
                ≤ Cu * (τ⁻¹ * ((2 : ℝ) ^ s.re * τ ^ (-s.re)) + τ⁻¹ * τ ^ (-s.re)) := by gcongr
              _ = (Cu * ((2 : ℝ) ^ s.re + 1)) * (τ ^ (-s.re) * τ⁻¹) := by ring
              _ = (Cu * ((2 : ℝ) ^ s.re + 1)) * τ ^ (-s.re - 1) := by
                  rw [← Real.rpow_neg_one, ← Real.rpow_add hτ0]; ring_nf
      have hK_swap_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K (p.2, p.1))
          ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
        rw [Measure.prod_restrict]
        exact (hK_cont.comp continuous_swap.continuousOn
          fun p (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ↦ show (p.2, p.1) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
            from ⟨hp.2, hp.1⟩).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      refine houter_int.mono' hK_swap_meas.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_imp_of_ae_restrict (ae_restrict_of_ae (ae_restrict_of_ae hae1))] with τ hτ0 hτ1
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      dsimp only [outerDom]; split_ifs with h12
      · exact (hM₁ τ hτ0 h12).2
      · exact (h_ne_one τ hτ0 (hτ1 hτ0)).2
  have hconv_H : MellinConvergent (Complex.hilbertTransformPV (oddExt g)) s := by
    have hleft := hK_prod.integral_prod_left
    refine IntegrableOn.congr_fun (hleft.const_mul (Real.pi : ℂ)⁻¹) (fun r (hr : 0 < r) ↦ ?_)
      measurableSet_Ioi
    unfold oddExt
    rw [smul_eq_mul, hg.hilbertTransformPV_oddExt_eq_folded hr]
    change (Real.pi : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), K (r, τ) =
      (r : ℂ) ^ (s - 1) * ((Real.pi : ℂ)⁻¹ *
        ∫ τ in Ioi (0 : ℝ), (oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))) / (τ : ℂ))
    dsimp only [K]; rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_; ring
  have hfubini : mellin (Complex.hilbertTransformPV (oddExt g)) s =
      (Real.pi : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), K (r, τ) := by
    have hrew : mellin (Complex.hilbertTransformPV (oddExt g)) s =
        (Real.pi : ℂ)⁻¹ * ∫ r in Ioi (0 : ℝ), ∫ τ in Ioi (0 : ℝ), K (r, τ) := by
      rw [mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      unfold oddExt
      rw [smul_eq_mul, hg.hilbertTransformPV_oddExt_eq_folded hr]
      change (r : ℂ) ^ (s - 1) * ((Real.pi : ℂ)⁻¹ *
        ∫ τ in Ioi (0 : ℝ), (oddExt g (r * (1 - τ)) - oddExt g (r * (1 + τ))) / (τ : ℂ)) =
        (Real.pi : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), K (r, τ)
      dsimp only [K]; rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_; ring
    rw [hrew, MeasureTheory.integral_integral_swap hK_prod]
  have hg_conv : IntegrableOn (fun y : ℝ ↦ (y : ℂ) ^ (s - 1) • g y) (Ioi 0) :=
    hg.mellinConvergent hs0 hsp
  have hscale_complex : ∀ {c : ℝ} (hc : 0 < c),
      IntegrableOn (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) * g (c * r)) (Ioi 0) := by
    intro c hc
    have hs' := integrableOn_Ioi_comp_mul_const hc hg_conv
    refine (hs'.const_mul ((c : ℂ) ^ (-(s - 1)))).congr
      (ae_restrict_mem measurableSet_Ioi |>.mono fun r (hr : 0 < r) ↦ ?_)
    dsimp only
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hr.le,
      ← mul_assoc, ← mul_assoc, ← Complex.cpow_add _ _ hc_c, neg_add_cancel,
      Complex.cpow_zero, one_mul]
  have hinner_01 : ∀ τ ∈ Ioo (0 : ℝ) 1,
      (∫ r in Ioi (0 : ℝ), K (r, τ)) =
        ((((1 - τ : ℝ) : ℂ) ^ (-s) - ((1 + τ : ℝ) : ℂ) ^ (-s)) / (τ : ℂ)) * mellin g s := by
    intro τ hτ
    have h1m : 0 < 1 - τ := by linarith [hτ.2]
    have h1p : 0 < 1 + τ := by linarith [hτ.1]
    have hi1 := hscale_complex h1m; have hi2 := hscale_complex h1p
    have hcongr : (∫ r in Ioi (0 : ℝ), K (r, τ)) =
        (τ : ℂ)⁻¹ * ((∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * g ((1 - τ) * r)) -
          (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * g ((1 + τ) * r))) := by
      rw [← integral_sub hi1 hi2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      dsimp only [K]
      rw [oddExt_of_pos g (mul_pos hr h1m), oddExt_of_pos g (mul_pos hr h1p),
        mul_comm r (1 - τ), mul_comm r (1 + τ), div_eq_inv_mul]; ring
    rw [hcongr, rpow_mul_const_Ioi_complex h1m, rpow_mul_const_Ioi_complex h1p,
      div_eq_inv_mul]; ring
  have hinner_1i : ∀ τ ∈ Ioi (1 : ℝ),
      (∫ r in Ioi (0 : ℝ), K (r, τ)) =
        -((((τ - 1 : ℝ) : ℂ) ^ (-s) + ((1 + τ : ℝ) : ℂ) ^ (-s)) / (τ : ℂ)) * mellin g s := by
    intro τ (hτ : 1 < τ)
    have htm1 : 0 < τ - 1 := by linarith
    have h1p : 0 < 1 + τ := by linarith
    have hi1 := hscale_complex htm1; have hi2 := hscale_complex h1p
    have hcongr : (∫ r in Ioi (0 : ℝ), K (r, τ)) =
        -(τ : ℂ)⁻¹ * ((∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * g ((τ - 1) * r)) +
          (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) * g ((1 + τ) * r))) := by
      rw [← integral_add hi1 hi2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      dsimp only [K]
      rw [oddExt_of_neg g (by nlinarith), oddExt_of_pos g (mul_pos hr h1p),
        show -(r * (1 - τ)) = (τ - 1) * r by ring, mul_comm r (1 + τ), div_eq_inv_mul]; ring
    rw [hcongr, rpow_mul_const_Ioi_complex htm1, rpow_mul_const_Ioi_complex h1p,
      div_eq_inv_mul]; ring
  have hsub_1i : (∫ τ in Ioi (1 : ℝ),
      (((τ - 1 : ℝ) : ℂ) ^ (-s) + ((1 + τ : ℝ) : ℂ) ^ (-s)) / (τ : ℂ)) =
      ∫ x in Ioo (0 : ℝ) 1,
        (x : ℂ) ^ (s - 1) * (((1 - x : ℝ) : ℂ) ^ (-s) + ((1 + x : ℝ) : ℂ) ^ (-s)) := by
    let ψ : ℝ → ℝ := fun x ↦ x⁻¹
    have hψ_inj : InjOn ψ (Ioo 0 1) := fun _ _ _ _ h ↦ inv_inj.mp h
    have hψ_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt ψ (-(x⁻¹ ^ 2)) (Ioo 0 1) x := by
      intro x hx
      have hd := (hasDerivAt_id x).inv hx.1.ne'
      have hd' : HasDerivAt ψ (-(x⁻¹ ^ 2)) x := by
        have heq : (-1 / id x ^ 2 : ℝ) = -(x⁻¹ ^ 2) := by
          change -1 / x ^ 2 = -(x⁻¹ ^ 2); ring
        rwa [heq] at hd
      exact hd'.hasDerivWithinAt
    have hψ_img : ψ '' Ioo 0 1 = Ioi 1 := by
      ext τ; simp only [mem_image, mem_Ioo, mem_Ioi, ψ]
      constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact one_lt_inv₀ hx0 |>.mpr hx1
      · intro hτ
        exact ⟨τ⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hτ), inv_lt_one_of_one_lt₀ hτ⟩, inv_inv τ⟩
    have hch := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo hψ_deriv hψ_inj
      (fun τ : ℝ ↦ (((τ - 1 : ℝ) : ℂ) ^ (-s) + ((1 + τ : ℝ) : ℂ) ^ (-s)) / (τ : ℂ))
    rw [hψ_img] at hch
    rw [hch]
    refine setIntegral_congr_fun measurableSet_Ioo fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ ?_
    have hx0 : 0 < x := hx.1
    have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    have h1m_pos : 0 < 1 - x := by linarith [hx.2]
    have h1p_pos : 0 < 1 + x := by linarith [hx.1]
    have habs : |-(x⁻¹ ^ 2)| = x⁻¹ ^ 2 := by rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    rw [habs, Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_inv]
    dsimp only [ψ]
    push_cast
    have hinv_pow : ((x : ℂ)⁻¹) ^ (-s) = (x : ℂ) ^ s := by
      rw [← Complex.ofReal_inv]
      have hmul : ((x⁻¹ : ℝ) : ℂ) ^ (-s) * ((x⁻¹ : ℝ) : ℂ) ^ s = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hx0.ne')),
          neg_add_cancel, Complex.cpow_zero]
      have hmul2 : (x : ℂ) ^ s * ((x⁻¹ : ℝ) : ℂ) ^ s = 1 := by
        rw [← Complex.mul_cpow_ofReal_nonneg hx0.le (inv_nonneg.mpr hx0.le),
          ← Complex.ofReal_mul, mul_inv_cancel₀ hx0.ne', Complex.ofReal_one, Complex.one_cpow]
      calc ((x⁻¹ : ℝ) : ℂ) ^ (-s)
          = ((x⁻¹ : ℝ) : ℂ) ^ (-s) * ((x : ℂ) ^ s * ((x⁻¹ : ℝ) : ℂ) ^ s) := by
            rw [hmul2, mul_one]
        _ = (x : ℂ) ^ s * (((x⁻¹ : ℝ) : ℂ) ^ (-s) * ((x⁻¹ : ℝ) : ℂ) ^ s) := by ring
        _ = (x : ℂ) ^ s := by rw [hmul, mul_one]
    have h1m_pow : ((x : ℂ)⁻¹ - 1) ^ (-s) = (1 - (x : ℂ)) ^ (-s) * (x : ℂ) ^ s := by
      have harg : (x : ℂ)⁻¹ - 1 = ((1 - x : ℝ) : ℂ) * (x : ℂ)⁻¹ := by
        push_cast; field_simp [hx_c]
      rw [harg, ← Complex.ofReal_inv,
        Complex.mul_cpow_ofReal_nonneg h1m_pos.le (inv_nonneg.mpr hx0.le),
        Complex.ofReal_inv, hinv_pow, Complex.ofReal_sub, Complex.ofReal_one]
    have h1p_pow : (1 + (x : ℂ)⁻¹) ^ (-s) = (1 + (x : ℂ)) ^ (-s) * (x : ℂ) ^ s := by
      have harg : 1 + (x : ℂ)⁻¹ = ((1 + x : ℝ) : ℂ) * (x : ℂ)⁻¹ := by
        push_cast; field_simp [hx_c]; ring
      rw [harg, ← Complex.ofReal_inv,
        Complex.mul_cpow_ofReal_nonneg h1p_pos.le (inv_nonneg.mpr hx0.le),
        Complex.ofReal_inv, hinv_pow, Complex.ofReal_add, Complex.ofReal_one]
    have hx_pow : ((x : ℂ)⁻¹ ^ 2) * ((x : ℂ) ^ s / (x : ℂ)⁻¹) = (x : ℂ) ^ (s - 1) := by
      have h1 : ((x : ℂ)⁻¹ ^ 2) * ((x : ℂ) ^ s / (x : ℂ)⁻¹) = (x : ℂ) ^ s * (x : ℂ)⁻¹ := by
        field_simp [hx_c]
      have h2 : (x : ℂ)⁻¹ = (x : ℂ) ^ (-1 : ℂ) := (Complex.cpow_neg_one (x : ℂ)).symm
      rw [h1, h2, ← Complex.cpow_add _ _ hx_c, ← sub_eq_add_neg]
    calc ((x : ℂ)⁻¹ ^ 2) * ((((x : ℂ)⁻¹ - 1) ^ (-s) + (1 + (x : ℂ)⁻¹) ^ (-s)) / (x : ℂ)⁻¹)
        = (((x : ℂ)⁻¹ ^ 2) * ((x : ℂ) ^ s / (x : ℂ)⁻¹)) *
            ((1 - (x : ℂ)) ^ (-s) + (1 + (x : ℂ)) ^ (-s)) := by
          rw [h1m_pow, h1p_pow]; ring
      _ = (x : ℂ) ^ (s - 1) * ((1 - (x : ℂ)) ^ (-s) + (1 + (x : ℂ)) ^ (-s)) := by rw [hx_pow]
  have houter_K : IntegrableOn (fun τ : ℝ ↦ ∫ r in Ioi (0 : ℝ), K (r, τ)) (Ioi 0) :=
    hK_prod.integral_prod_right
  have hsplit_tau : (∫ τ in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), K (r, τ)) =
      (∫ τ in Ioo (0 : ℝ) 1, ∫ r in Ioi (0 : ℝ), K (r, τ)) +
        (∫ τ in Ioi (1 : ℝ), ∫ r in Ioi (0 : ℝ), K (r, τ)) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.setIntegral_union
        (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (mem_Ioc.mp h1).2 (mem_Ioi.mp h2))
        measurableSet_Ioi
        (houter_K.mono_set Ioc_subset_Ioi_self)
        (houter_K.mono_set (Ioi_subset_Ioi zero_le_one)),
      Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  refine ⟨hconv_H, ?_⟩
  rw [hfubini, hsplit_tau,
    setIntegral_congr_fun measurableSet_Ioo hinner_01,
    setIntegral_congr_fun measurableSet_Ioi hinner_1i]
  simp_rw [neg_mul]
  rw [integral_mul_const, integral_neg, integral_mul_const, hsub_1i,
    ← sub_eq_add_neg, ← sub_mul,
    integral_Ioo_one_sub_cpow_sub_one_add_cpow_div_id hs0 hs1]
  field_simp [hpi_ne]

/-- **Mellin convolution identity for `\mathcal{E}(\xi)` (`\eqref{eq:ME}`)**:
for `g` satisfying `HasMellinKernelDecay g q p` (`0 < q`, `0 < p ≤ 1`) and `0 < s.re < p`,
`mellinKernelOp α g` is Mellin-convergent at `s` and
`\mathcal{M}(\mathcal{K}_\alpha g)(s) =
  -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}\,\mathcal{M} g(s)`. -/
theorem HasMellinKernelDecay.mellin_mellinKernelOp {g : ℝ → ℂ} {q p : ℝ}
    (hg : HasMellinKernelDecay g q p) (α : ℝ) {s : ℂ} (hs0 : 0 < s.re) (hsp : s.re < p) :
    MellinConvergent (mellinKernelOp α g) s ∧
      mellin (mellinKernelOp α g) s =
        -(Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) /
            Complex.sin ((Real.pi : ℂ) / 2 * s)) *
          mellin g s := by
  have hs1 : s.re < 1 := lt_of_lt_of_le hsp hg.hp1
  obtain ⟨hconvH, hmH⟩ := hg.mellin_hilbertTransformPV_oddExt hs0 hsp
  have hconvg : MellinConvergent g s := hg.mellinConvergent hs0 hsp
  have h1_int : IntegrableOn (fun r : ℝ ↦
      (r : ℂ) ^ (s - 1) • (-((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
        Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|) r)) (Ioi 0) := by
    refine (hconvH.const_mul (-((Real.sin (Real.pi * α / 2) : ℝ) : ℂ))).congr
      (Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [smul_eq_mul, smul_eq_mul]; ring
  have h2_int : IntegrableOn (fun r : ℝ ↦
      (r : ℂ) ^ (s - 1) • (((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) * g r)) (Ioi 0) := by
    refine (hconvg.const_mul ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ)).congr
      (Eventually.of_forall fun r ↦ ?_)
    dsimp only; rw [smul_eq_mul, smul_eq_mul]; ring
  have hconvK : MellinConvergent (mellinKernelOp α g) s := by
    refine (h1_int.sub h2_int).congr (Eventually.of_forall fun r ↦ ?_)
    dsimp only [Pi.sub_apply]; rw [mellinKernelOp_def, smul_sub]
  have hsin_s : Complex.sin ((Real.pi : ℂ) / 2 * s) ≠ 0 := by
    intro hsin; rw [Complex.sin_eq_zero_iff] at hsin; obtain ⟨k, hk⟩ := hsin
    have hre := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.div_ofNat_im, Complex.ofReal_im, zero_div, mul_zero, sub_zero,
      Complex.intCast_re] at hre
    have hk_eq : s.re = 2 * (k : ℝ) :=
      mul_left_cancel₀ Real.pi_pos.ne' (by linarith : Real.pi * s.re = Real.pi * (2 * (k : ℝ)))
    rcases le_or_gt k 0 with hk0 | hk0
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      linarith
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
      linarith
  have hm_eq : mellin (mellinKernelOp α g) s =
      (((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
          (Complex.cos ((Real.pi : ℂ) / 2 * s) / Complex.sin ((Real.pi : ℂ) / 2 * s)) -
        ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ)) * mellin g s := by
    rw [mellin]
    have hfun : (fun r : ℝ ↦ (r : ℂ) ^ (s - 1) • mellinKernelOp α g r) = fun r : ℝ ↦
        (r : ℂ) ^ (s - 1) • (-((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
          Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|) r) -
        (r : ℂ) ^ (s - 1) • (((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) * g r) := by
      ext r; rw [mellinKernelOp_def, smul_sub]
    rw [hfun, integral_sub h1_int h2_int]
    have hi1 : (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) • (-((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
          Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|) r)) =
        -((Real.sin (Real.pi * α / 2) : ℝ) : ℂ) *
          mellin (Complex.hilbertTransformPV (fun y : ℝ ↦ (Real.sign y : ℂ) * g |y|)) s := by
      rw [mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [smul_eq_mul, smul_eq_mul]; ring
    have hi2 : (∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) •
          (((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) * g r)) =
        ((Real.cos (Real.pi * α / 2) : ℝ) : ℂ) * mellin g s := by
      rw [mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [smul_eq_mul, smul_eq_mul]; ring
    rw [hi1, hi2, hmH, Complex.cot_eq_cos_div_sin]; ring
  exact ⟨hconvK, by rw [hm_eq, mellin_kernel_trig_identity α hsin_s]⟩

end KernelConvolution
end Papers.arxiv_2305_04251
