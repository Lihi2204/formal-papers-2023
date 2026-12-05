module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08674.Archimedean

import PaperLib.Analysis.Fourier.CompactPoissonResidue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Cuspidal Weights, Sobolev Bounds, and Fiber Density Lower Bound (§4, Lemma 4.1)

Formalization of Section 4 (first part, `main.tex:1901--2008`) of Victor Y. Wang, *Prime Hasse
principles via Diophantine second moments* (`arXiv:2304.08674v1`), under standard Lean axioms:

1. **Smooth cutoffs**: `stdCuspidalW0`, `stdCuspidalW2`, and `exists_cuspidal_cutoffs` ($w_0, w_2
   \in C^\infty_c(\mathbb{R})$).
2. **Regularity, support, cleanliness, and annular bounds**: `cuspidalWeight_nonneg`,
   `contDiff_cuspidalWeight`, `hasCompactSupport_cuspidalWeight`,
   `isVeryCleanWeight_cuspidalWeight`, `isCleanWeight_cuspidalWeight`, and
   `exists_annularSupportBound_cuspidalWeight_le` ($B(\nu^\star) \ll R$).
3. **Sobolev bounds and source erratum**: `exists_sobolevSupNorm_zero_cuspidalWeight_le`
   ($\|\nu^\star\|_{0, \infty} \ll 1$), `exists_sobolevSupNorm_cuspidalWeight_le`
   ($\|\nu^\star\|_{k, \infty} \ll_k R^{2 k}$), and sharpness counterexamples
   `exists_cuspidalWeight_sobolevSupNorm_one_ge_mul_sq` /
   `not_uniform_sobolevSupNorm_one_cuspidalWeight` /
   `not_uniform_sobolevSupNorm_one_stdCuspidalWeight` refuting $\|\nu^\star\|_{k, \infty} \ll_k 1$.
4. **$L^2$ and fiber density bounds**: `exists_l2NormSq_cuspidalWeight_le` ($\|\nu^\star\|_{L^2}^2
   \ll \log R$) and `exists_mul_log_le_fiberRealDensity_cuspidalWeight`
   ($\sigma_{\infty, a, \nu^\star}(X) \gg \log R$, Lemma 4.1).

## Main declarations

- Cutoffs: `Papers.arxiv_2304_08674.stdCuspidalW0`, `Papers.arxiv_2304_08674.stdCuspidalW2`,
  `Papers.arxiv_2304_08674.exists_cuspidal_cutoffs`.
- Regularity & support: `Papers.arxiv_2304_08674.cuspidalWeight_nonneg`,
  `Papers.arxiv_2304_08674.contDiff_cuspidalWeight`,
  `Papers.arxiv_2304_08674.hasCompactSupport_cuspidalWeight`,
  `Papers.arxiv_2304_08674.isVeryCleanWeight_cuspidalWeight`,
  `Papers.arxiv_2304_08674.isCleanWeight_cuspidalWeight`,
  `Papers.arxiv_2304_08674.exists_annularSupportBound_cuspidalWeight_le`.
- Sobolev bounds & erratum:
  `Papers.arxiv_2304_08674.exists_sobolevSupNorm_zero_cuspidalWeight_le`,
  `Papers.arxiv_2304_08674.exists_sobolevSupNorm_cuspidalWeight_le`,
  `Papers.arxiv_2304_08674.exists_cuspidalWeight_sobolevSupNorm_one_ge_mul_sq`,
  `Papers.arxiv_2304_08674.not_uniform_sobolevSupNorm_one_cuspidalWeight`,
  `Papers.arxiv_2304_08674.not_uniform_sobolevSupNorm_one_stdCuspidalWeight`.
- $L^2$ & fiber density: `Papers.arxiv_2304_08674.exists_l2NormSq_cuspidalWeight_le`,
  `Papers.arxiv_2304_08674.exists_mul_log_le_fiberRealDensity_cuspidalWeight`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`):
  - `main.tex:1903--1916`: `stdCuspidalW0`, `stdCuspidalW2`, `exists_cuspidal_cutoffs`,
    `cuspidalWeight_nonneg`, `contDiff_cuspidalWeight`, `hasCompactSupport_cuspidalWeight`,
    `isVeryCleanWeight_cuspidalWeight`, `isCleanWeight_cuspidalWeight`.
  - `main.tex:1921--1925, 1929--1937`: `exists_sobolevSupNorm_zero_cuspidalWeight_le`,
    `exists_annularSupportBound_cuspidalWeight_le`, `exists_l2NormSq_cuspidalWeight_le`.
  - `main.tex:1927--1928` (repaired erratum): `exists_sobolevSupNorm_cuspidalWeight_le`,
    `exists_cuspidalWeight_sobolevSupNorm_one_ge_mul_sq`,
    `not_uniform_sobolevSupNorm_one_cuspidalWeight`,
    `not_uniform_sobolevSupNorm_one_stdCuspidalWeight`.
  - `\label{LEM:log-growth-of-real-densities-for-constructed-nu^star}` (`main.tex:1940--2008`):
    `exists_mul_log_le_fiberRealDensity_cuspidalWeight`.

## Formalization Notes

* `main.tex:1927--1928`: The claim $\|\nu^\star\|_{k, \infty} \ll_k 1$ uniformly in $R \ge 2$ is
  false for every $k \ge 1$ under the standing hypotheses on $(w_0, w_2)$. Because $w_0(F_0(y))$
  is not rescaled by $r$, $\partial_{y_0}(w_0 \circ F_0)(y) = 3 y_0^2 w_0'(F_0(y))$ has size
  $\asymp R^2$ where $F_0(y) = t_0$ ($w_0'(t_0) \ne 0$) and $|y_l|, |y_i + y_j| \asymp R$. The
  sharp bound is $\|\nu^\star\|_{k, \infty} \ll_k R^{2 k}$
  (`exists_sobolevSupNorm_cuspidalWeight_le`).
-/

public section

open Diophantine Filter Finset Function MeasureTheory
open scoped ContDiff Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Concrete Smooth Cutoffs (`main.tex:1903--1904`) -/

private noncomputable def unitPlateau : ℝ → ℝ :=
  Classical.choose Fourier.exists_smooth_unit_plateau
private lemma unitPlateau_contDiff : ContDiff ℝ ∞ unitPlateau :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).1
private lemma unitPlateau_tsupport_subset : tsupport unitPlateau ⊆ Set.Icc (-2) 2 :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).2.2.1
private lemma unitPlateau_nonneg (x : ℝ) : 0 ≤ unitPlateau x :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).2.2.2.1 x
private lemma unitPlateau_eq_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : unitPlateau x = 1 :=
  (Classical.choose_spec Fourier.exists_smooth_unit_plateau).2.2.2.2.2.1 x hx

/-- Concrete smooth compactly supported cutoff $w_0 \in C^\infty_c(\mathbb{R})$ with $w_0 \ge 0$
everywhere and $w_0 \ge 1$ on $[-2, 2]$. -/
noncomputable def stdCuspidalW0 (t : ℝ) : ℝ :=
  unitPlateau (t / 2)

/-- Smoothness `ContDiff ℝ ∞ stdCuspidalW0`. -/
theorem contDiff_stdCuspidalW0 : ContDiff ℝ ∞ stdCuspidalW0 :=
  unitPlateau_contDiff.comp (contDiff_id.div_const 2)

/-- Support inclusion `tsupport stdCuspidalW0 ⊆ [-4, 4]`. -/
theorem tsupport_stdCuspidalW0_subset : tsupport stdCuspidalW0 ⊆ Set.Icc (-4 : ℝ) 4 :=
  closure_minimal (fun _ ht ↦ by
    have h := unitPlateau_tsupport_subset (subset_tsupport _ (Function.mem_support.mp ht))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩) isClosed_Icc

/-- Compact support of `stdCuspidalW0`. -/
theorem hasCompactSupport_stdCuspidalW0 : HasCompactSupport stdCuspidalW0 :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans tsupport_stdCuspidalW0_subset)

/-- Nonnegativity of `stdCuspidalW0`. -/
theorem stdCuspidalW0_nonneg (t : ℝ) : 0 ≤ stdCuspidalW0 t := unitPlateau_nonneg (t / 2)

/-- Lower bound $w_0(t) \ge 1$ on $[-2, 2]$. -/
theorem stdCuspidalW0_ge_one {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) : 1 ≤ stdCuspidalW0 t :=
  (unitPlateau_eq_one ⟨by linarith [ht.1], by linarith [ht.2]⟩).ge

/-- Concrete smooth compactly supported cutoff $w_2 \in C^\infty_c(\mathbb{R})$ with $w_2 \ge 0$
everywhere, $w_2 \ge 1$ on $[1, 10]$, and $\mathrm{Supp}(w_2) \subseteq [1/2, 20] \subseteq
\mathbb{R}_{> 0}$. -/
noncomputable def stdCuspidalW2 (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1) * unitPlateau (t / 10)

/-- Smoothness `ContDiff ℝ ∞ stdCuspidalW2`. -/
theorem contDiff_stdCuspidalW2 : ContDiff ℝ ∞ stdCuspidalW2 :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).mul (unitPlateau_contDiff.comp (contDiff_id.div_const 10))

/-- Support inclusion `tsupport stdCuspidalW2 ⊆ [1 / 2, 20]`. -/
theorem tsupport_stdCuspidalW2_subset :
    tsupport stdCuspidalW2 ⊆ Set.Icc (1 / 2 : ℝ) 20 := by
  refine closure_minimal (fun t ht ↦ ?_) isClosed_Icc
  rw [Function.mem_support] at ht
  have hst : 1 / 2 < t := by
    by_contra! hle
    exact ht (by rw [stdCuspidalW2, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
  have hup := unitPlateau_tsupport_subset (subset_tsupport _ (right_ne_zero_of_mul ht))
  exact ⟨hst.le, by linarith [hup.2]⟩

/-- Positivity of support `tsupport stdCuspidalW2 ⊆ Set.Ioi 0`. -/
theorem tsupport_stdCuspidalW2_subset_Ioi :
    tsupport stdCuspidalW2 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦
  lt_of_lt_of_le (by norm_num) (tsupport_stdCuspidalW2_subset ht).1

/-- Compact support of `stdCuspidalW2`. -/
theorem hasCompactSupport_stdCuspidalW2 : HasCompactSupport stdCuspidalW2 :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_tsupport _).trans tsupport_stdCuspidalW2_subset)

/-- Nonnegativity of `stdCuspidalW2`. -/
theorem stdCuspidalW2_nonneg (t : ℝ) : 0 ≤ stdCuspidalW2 t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (unitPlateau_nonneg _)

/-- Lower bound $w_2(t) \ge 1$ on $[1, 10]$. -/
theorem stdCuspidalW2_ge_one {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 10) : 1 ≤ stdCuspidalW2 t := by
  rw [stdCuspidalW2, Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    unitPlateau_eq_one ⟨by linarith [ht.1], by linarith [ht.2]⟩, one_mul]

/-- Existence of smooth compactly supported cutoffs $w_0, w_2 \in C^\infty_c(\mathbb{R})$
satisfying the standing hypotheses of §4 (`main.tex:1903--1904`). -/
theorem exists_cuspidal_cutoffs :
    ∃ w₀ w₂ : ℝ → ℝ,
      ContDiff ℝ ∞ w₀ ∧ HasCompactSupport w₀ ∧ (∀ t, 0 ≤ w₀ t) ∧
        (∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ w₀ t) ∧
      ContDiff ℝ ∞ w₂ ∧ HasCompactSupport w₂ ∧ (∀ t, 0 ≤ w₂ t) ∧
        (∀ t ∈ Set.Icc (1 : ℝ) 10, 1 ≤ w₂ t) ∧ tsupport w₂ ⊆ Set.Ioi (0 : ℝ) :=
  ⟨stdCuspidalW0, stdCuspidalW2, contDiff_stdCuspidalW0, hasCompactSupport_stdCuspidalW0,
    stdCuspidalW0_nonneg, fun _ ↦ stdCuspidalW0_ge_one, contDiff_stdCuspidalW2,
    hasCompactSupport_stdCuspidalW2, stdCuspidalW2_nonneg, fun _ ↦ stdCuspidalW2_ge_one,
    tsupport_stdCuspidalW2_subset_Ioi⟩

/-! ### 2. Regularity, Support, Cleanliness, and Annular Bounds (`main.tex:1916, 1929`) -/

private lemma exists_tsupport_w2_subset_Icc {w₂ : ℝ → ℝ}
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧ tsupport w₂ ⊆ Set.Icc c₀ C₀ := by
  by_cases hne : (tsupport w₂).Nonempty
  · obtain ⟨t_min, ht_min, hmin⟩ := hw2_supp.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨t_max, _, hmax⟩ := hw2_supp.exists_isMaxOn hne continuous_id.continuousOn
    exact ⟨t_min, t_max, hw2_pos ht_min, hmin ‹_›, fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, 1, one_pos, le_rfl, by simp [hne]⟩

private lemma exists_tsupport_w0_subset_Icc {w₀ : ℝ → ℝ} (hw0_supp : HasCompactSupport w₀) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ tsupport w₀ ⊆ Set.Icc (-K₀) K₀ := by
  obtain ⟨R₀, hR₀⟩ := hw0_supp.isBounded.subset_closedBall (0 : ℝ)
  exact ⟨max R₀ 1, by positivity, fun t ht ↦ abs_le.mp
    ((by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ ht :
      |t| ≤ R₀).trans (le_max_left _ _))⟩

private lemma absCutoff_contDiff {w₂ : ℝ → ℝ} (hw2_cd : ContDiff ℝ ∞ w₂)
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ w₂ |t|) := by
  obtain ⟨c₀, _, hc₀, _, htsupp⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · refine (hw2_cd.comp contDiff_neg).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with s hs; simp [abs_of_neg (Set.mem_Iio.mp hs)]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hc₀) hc₀] with s hs
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ by linarith [(htsupp hm).1, abs_lt.mpr hs]
  · refine hw2_cd.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [abs_of_pos (Set.mem_Ioi.mp hs)]

private noncomputable def cuspidalKer (w₂ : ℝ → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (∏ l : Fin 3, w₂ |u l|) * (w₂ |u 0 + u 1| * w₂ |u 0 + u 2| * w₂ |u 1 + u 2|)

private lemma cuspidalKer_nonneg {w₂ : ℝ → ℝ} (hw2_nn : ∀ t, 0 ≤ w₂ t) (u : Fin 3 → ℝ) :
    0 ≤ cuspidalKer w₂ u :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hw2_nn _)
    (mul_nonneg (mul_nonneg (hw2_nn _) (hw2_nn _)) (hw2_nn _))

private lemma contDiff_cuspidalKer {w₂ : ℝ → ℝ} (hw2_cd : ContDiff ℝ ∞ w₂)
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ContDiff ℝ ∞ (cuspidalKer w₂) := by
  have habs := absCutoff_contDiff hw2_cd hw2_supp hw2_pos
  have hsum : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun u : Fin 3 → ℝ ↦ w₂ |u i + u j|) := fun i j ↦
    habs.comp ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).add (contDiff_apply ℝ _ j))
  exact (contDiff_prod fun l _ ↦ habs.comp (contDiff_apply ℝ _ l)).mul
    (((hsum 0 1).mul (hsum 0 2)).mul (hsum 1 2))

private lemma hasCompactSupport_cuspidalKer {w₂ : ℝ → ℝ}
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    HasCompactSupport (cuspidalKer w₂) := by
  obtain ⟨_, C₀, _, _, htsupp⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ : Fin 3 ↦ (isCompact_Icc : IsCompact (Set.Icc (-C₀) C₀)))
    fun u hu i _ ↦ ?_
  rw [Function.mem_support, cuspidalKer] at hu
  exact abs_le.mp (htsupp (subset_tsupport _ fun h0 ↦
    left_ne_zero_of_mul hu (Finset.prod_eq_zero (Finset.mem_univ i) h0))).2

private noncomputable def cuspidalScaleInt (w₂ : ℝ → ℝ) (R : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  ∫ r in Set.Icc (1 : ℝ) R, r⁻¹ * cuspidalKer w₂ (r⁻¹ • y)

private lemma cuspidalWeight_eq_mul_scaleInt (w₀ w₂ : ℝ → ℝ) (R : ℝ) (y : Fin 3 → ℝ) :
    cuspidalWeight w₀ w₂ R y = w₀ (sumThreeCubes y) * cuspidalScaleInt w₂ R y := by
  rw [cuspidalWeight_apply, cuspidalScaleInt]; congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun r hr ↦ ?_
  have habs : ∀ t : ℝ, |r⁻¹ * t| = |t| / r := fun t ↦ by
    rw [abs_mul, abs_inv, abs_of_pos (lt_of_lt_of_le one_pos hr.1), div_eq_inv_mul]
  simp only [cuspidalKer, Pi.smul_apply, smul_eq_mul, ← mul_add, habs]; ring

/-- Nonnegativity $0 \le \nu^\star(y)$ everywhere when $w_0, w_2 \ge 0$. -/
theorem cuspidalWeight_nonneg {w₀ w₂ : ℝ → ℝ} (hw0_nn : ∀ t, 0 ≤ w₀ t) (hw2_nn : ∀ t, 0 ≤ w₂ t)
    (R : ℝ) (y : Fin 3 → ℝ) : 0 ≤ cuspidalWeight w₀ w₂ R y := by
  rw [cuspidalWeight_eq_mul_scaleInt]
  exact mul_nonneg (hw0_nn _) (setIntegral_nonneg measurableSet_Icc fun r hr ↦
    mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le one_pos hr.1).le) (cuspidalKer_nonneg hw2_nn _))

private lemma continuousOn_inv_Icc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun r : ℝ ↦ r⁻¹) (Set.Icc a b) :=
  continuousOn_id.inv₀ fun _ hr ↦ (lt_of_lt_of_le ha hr.1).ne'

private lemma tsupport_cuspidalWeight_bounds {w₀ w₂ : ℝ → ℝ} {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (htsupp : tsupport w₂ ⊆ Set.Icc c₀ C₀)
    {R : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ tsupport (cuspidalWeight w₀ w₂ R)) :
    1 ≤ R ∧ (∀ l : Fin 3, c₀ ≤ |y l| ∧ |y l| ≤ C₀ * R) ∧
      ∀ i j : Fin 3, i < j → c₀ ≤ |y i + y j| ∧ |y i + y j| ≤ C₀ * R := by
  have hR1 : 1 ≤ R := by
    by_contra! hlt
    have hz : cuspidalWeight w₀ w₂ R = 0 := by
      ext z; simp [cuspidalWeight_apply, Set.Icc_eq_empty (not_le.mpr hlt)]
    rw [hz, tsupport_zero] at hy; exact hy
  have hcoord : ∀ (f : (Fin 3 → ℝ) → ℝ), Continuous f →
      (∀ z r, 1 ≤ r → r ≤ R → w₂ (|f z| / r) = 0 →
        (∏ l : Fin 3, w₂ (|z l| / r)) *
          (w₂ (|z 0 + z 1| / r) * w₂ (|z 0 + z 2| / r) * w₂ (|z 1 + z 2| / r)) = 0) →
      c₀ ≤ |f y| ∧ |f y| ≤ C₀ * R := fun f hf hkill ↦ by
    have hvan : ∀ (S : Set (Fin 3 → ℝ)), IsOpen S → y ∈ S →
        (∀ z ∈ S, ∀ r ∈ Set.Icc (1 : ℝ) R, w₂ (|f z| / r) = 0) → False := fun S hS hyS hfz ↦
      (notMem_tsupport_iff_eventuallyEq.mpr (by
        filter_upwards [hS.mem_nhds hyS] with z hz
        rw [Pi.zero_apply, cuspidalWeight_apply, setIntegral_eq_zero_of_forall_eq_zero
          (fun r hr ↦ by rw [hkill z r hr.1 hr.2 (hfz z hz r hr), zero_div]), mul_zero])) hy
    refine ⟨by_contra fun hlt ↦ hvan {z | |f z| < c₀} (isOpen_lt hf.abs continuous_const)
      (not_le.mp hlt) fun z hz r hr ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := (htsupp hm).1; have := div_le_self (abs_nonneg (f z)) hr.1
        linarith [Set.mem_ofPred_eq.mp hz],
      by_contra fun hlt ↦ hvan {z | C₀ * R < |f z|} (isOpen_lt continuous_const hf.abs)
        (not_le.mp hlt) fun z hz r hr ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have h1 := (div_le_iff₀ (lt_of_lt_of_le one_pos hr.1)).mp (htsupp hm).2
          have hC₀ : 0 ≤ C₀ := hc₀.le.trans ((htsupp hm).1.trans (htsupp hm).2)
          linarith [mul_le_mul_of_nonneg_left hr.2 hC₀, Set.mem_ofPred_eq.mp hz]⟩
  refine ⟨hR1, fun l ↦ hcoord (fun z ↦ z l) (continuous_apply l) (fun z r _ _ hz ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ l) hz, zero_mul]), fun i j hij ↦
    hcoord (fun z ↦ z i + z j) ((continuous_apply i).add (continuous_apply j)) fun z r _ _ hz ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]⟩

/-- Compact support of `cuspidalWeight w₀ w₂ R` whenever `tsupport w₂ ⊆ (0, ∞)` is compact. -/
theorem hasCompactSupport_cuspidalWeight (w₀ : ℝ → ℝ) {w₂ : ℝ → ℝ}
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) (R : ℝ) :
    HasCompactSupport (cuspidalWeight w₀ w₂ R) := by
  obtain ⟨c₀, C₀, hc₀, hle, htsupp⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ : Fin 3 ↦
    (isCompact_Icc : IsCompact (Set.Icc (-(C₀ * max R 1)) (C₀ * max R 1)))) fun y hy l _ ↦
    abs_le.mp (((tsupport_cuspidalWeight_bounds hc₀ htsupp (subset_tsupport _ hy)).2.1 l).2.trans
      (mul_le_mul_of_nonneg_left (le_max_left R 1) (hc₀.le.trans hle)))

/-- Cleanliness `IsVeryCleanWeight (cuspidalWeight w₀ w₂ R)` whenever `tsupport w₂ ⊆ (0, ∞)` is
compact. -/
theorem isVeryCleanWeight_cuspidalWeight (w₀ : ℝ → ℝ) {w₂ : ℝ → ℝ}
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) (R : ℝ) :
    IsVeryCleanWeight (cuspidalWeight w₀ w₂ R) := by
  obtain ⟨c₀, _, hc₀, _, htsupp⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  rw [isVeryCleanWeight_iff, Set.disjoint_left]
  intro y hy hprod
  change y 0 * y 1 * y 2 * (y 0 + y 1) * (y 0 + y 2) * (y 1 + y 2) = 0 at hprod
  have hb := tsupport_cuspidalWeight_bounds hc₀ htsupp hy
  have hne : ∀ t : ℝ, c₀ ≤ |t| → t ≠ 0 := fun t ht h0 ↦ by rw [h0, abs_zero] at ht; linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hne _ (hb.2.1 0).1) (hne _ (hb.2.1 1).1)) (hne _ (hb.2.1 2).1))
    (hne _ (hb.2.2 0 1 (by decide)).1)) (hne _ (hb.2.2 0 2 (by decide)).1))
    (hne _ (hb.2.2 1 2 (by decide)).1) hprod

/-- Cleanliness `IsCleanWeight (cuspidalWeight w₀ w₂ R)` whenever `tsupport w₂ ⊆ (0, ∞)` is
compact. -/
theorem isCleanWeight_cuspidalWeight (w₀ : ℝ → ℝ) {w₂ : ℝ → ℝ}
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) (R : ℝ) :
    IsCleanWeight (cuspidalWeight w₀ w₂ R) :=
  (isVeryCleanWeight_cuspidalWeight w₀ hw2_supp hw2_pos R).isCleanWeight

/-- Annular support bound $B(\nu^\star) \ll R$ (`main.tex:1929`). -/
theorem exists_annularSupportBound_cuspidalWeight_le (w₀ : ℝ → ℝ) {w₂ : ℝ → ℝ}
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {R : ℝ}, 2 ≤ R →
      annularSupportBound (cuspidalWeight w₀ w₂ R) ≤ C * Nat.ceil R := by
  obtain ⟨c₀, C₀, hc₀, _, htsupp⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  set C : ℕ := max 1 (max (Nat.ceil C₀) (Nat.ceil c₀⁻¹))
  refine ⟨C, le_max_left _ _, fun {R} hR ↦ ?_⟩
  have hR1 : 1 ≤ Nat.ceil R :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by linarith [Nat.ceil_eq_zero.mp h0]
  refine annularSupportBound_le_of_isAnnularSupportBound
    (isAnnularSupportBound_iff.mpr ⟨Nat.mul_pos (by omega) hR1, fun y hy ↦ ?_⟩)
  have hb := tsupport_cuspidalWeight_bounds hc₀ htsupp hy
  have hC_c0 : c₀⁻¹ ≤ (C : ℝ) := (Nat.le_ceil c₀⁻¹).trans
    (by exact_mod_cast (le_max_right (Nat.ceil C₀) _).trans (le_max_right 1 _))
  have hC_C0 : C₀ ≤ (C : ℝ) := (Nat.le_ceil C₀).trans
    (by exact_mod_cast (le_max_left _ (Nat.ceil c₀⁻¹)).trans (le_max_right 1 _))
  have hc0_B : c₀⁻¹ ≤ ((C * Nat.ceil R : ℕ) : ℝ) := hC_c0.trans
    (by push_cast; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hR1))
  refine ⟨(inv_le_of_inv_le₀ hc₀ hc0_B).trans
    ((hb.2.1 0).1.trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm y 0)),
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ Real.norm_eq_abs _ ▸
      (hb.2.1 l).2.trans (by
        push_cast; exact mul_le_mul hC_C0 (Nat.le_ceil R) (by linarith) (by positivity))⟩

private lemma contDiff_sumThreeCubes_real : ContDiff ℝ ∞ (sumThreeCubes (R := ℝ)) := by
  rw [show (sumThreeCubes (R := ℝ)) = fun u ↦ u 0 ^ 3 + u 1 ^ 3 + u 2 ^ 3 from
    funext sumThreeCubes_def]
  exact (((contDiff_apply ℝ _ 0).pow 3).add ((contDiff_apply ℝ _ 1).pow 3)).add
    ((contDiff_apply ℝ _ 2).pow 3)

private lemma continuous_cuspidalKer {w₂ : ℝ → ℝ} (hw2_cont : Continuous w₂) :
    Continuous (cuspidalKer w₂) := by
  have habs : Continuous (fun t : ℝ ↦ w₂ |t|) := hw2_cont.comp continuous_abs
  have h1 : Continuous (fun u : Fin 3 → ℝ ↦ ∏ l : Fin 3, w₂ |u l|) := by
    simp_rw [Fin.prod_univ_three]
    exact ((habs.comp (continuous_apply 0)).mul (habs.comp (continuous_apply 1))).mul
      (habs.comp (continuous_apply 2))
  have hsum : ∀ i j : Fin 3, Continuous (fun u : Fin 3 → ℝ ↦ w₂ |u i + u j|) := fun i j ↦
    habs.comp ((continuous_apply i).add (continuous_apply j))
  exact h1.mul (((hsum 0 1).mul (hsum 0 2)).mul (hsum 1 2))

private lemma continuous_cuspidalScaleInt {w₂ : ℝ → ℝ} (hw2_cont : Continuous w₂) (R : ℝ) :
    Continuous (cuspidalScaleInt w₂ R) := by
  rw [← continuousOn_univ, ← contDiffOn_zero (𝕜 := ℝ)]
  have hinv : ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ ↦ p.2⁻¹) (Set.univ ×ˢ Set.Icc (1 : ℝ) R) :=
    continuousOn_snd.inv₀ fun _ hp ↦ (lt_of_lt_of_le one_pos hp.2.1).ne'
  have hcd : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω)
      (uncurry fun (y : Fin 3 → ℝ) (r : ℝ) ↦ r⁻¹ * cuspidalKer w₂ (r⁻¹ • y))
      (Set.univ ×ˢ Set.Icc (1 : ℝ) R) := by
    rw [WithTop.coe_zero, contDiffOn_zero]
    exact hinv.mul
      ((continuous_cuspidalKer hw2_cont).comp_continuousOn (hinv.smul continuousOn_fst))
  exact ContDiffOn.parametric_integral (n := (0 : ℕ∞)) isOpen_univ isCompact_Icc Set.Subset.rfl
    hcd isCompact_Icc.measure_lt_top.ne

private lemma continuous_cuspidalWeight {w₀ w₂ : ℝ → ℝ} (hw0_cont : Continuous w₀)
    (hw2_cont : Continuous w₂) (R : ℝ) : Continuous (cuspidalWeight w₀ w₂ R) :=
  (show cuspidalWeight w₀ w₂ R = fun y ↦ w₀ (sumThreeCubes y) * cuspidalScaleInt w₂ R y from
    funext (cuspidalWeight_eq_mul_scaleInt w₀ w₂ R)) ▸
    (hw0_cont.comp contDiff_sumThreeCubes_real.continuous).mul
      (continuous_cuspidalScaleInt hw2_cont R)

private lemma contDiff_cuspidalScaleInt {w₂ : ℝ → ℝ} (hw2_cd : ContDiff ℝ ∞ w₂)
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) (R : ℝ) :
    ContDiff ℝ ∞ (cuspidalScaleInt w₂ R) := by
  rw [← contDiffOn_univ]
  have hinv : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun p : (Fin 3 → ℝ) × ℝ ↦ p.2⁻¹)
      (Set.univ ×ˢ Set.Icc (1 : ℝ) R) :=
    contDiff_snd.contDiffOn.inv fun _ hp ↦ (lt_of_lt_of_le one_pos hp.2.1).ne'
  exact ContDiffOn.parametric_integral (n := (⊤ : ℕ∞)) isOpen_univ isCompact_Icc Set.Subset.rfl
    (hinv.mul ((contDiff_cuspidalKer hw2_cd hw2_supp hw2_pos).comp_contDiffOn
      (hinv.smul contDiff_fst.contDiffOn))) isCompact_Icc.measure_lt_top.ne

/-- Smoothness `ContDiff ℝ ∞ (cuspidalWeight w₀ w₂ R)` for all $R \in \mathbb{R}$. -/
theorem contDiff_cuspidalWeight {w₀ w₂ : ℝ → ℝ} (hw0_cd : ContDiff ℝ ∞ w₀)
    (hw2_cd : ContDiff ℝ ∞ w₂) (hw2_supp : HasCompactSupport w₂)
    (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) (R : ℝ) :
    ContDiff ℝ ∞ (cuspidalWeight w₀ w₂ R) :=
  (show cuspidalWeight w₀ w₂ R = fun y ↦ w₀ (sumThreeCubes y) * cuspidalScaleInt w₂ R y from
    funext (cuspidalWeight_eq_mul_scaleInt w₀ w₂ R)) ▸
    (hw0_cd.comp contDiff_sumThreeCubes_real).mul
      (contDiff_cuspidalScaleInt hw2_cd hw2_supp hw2_pos R)

/-! ### 3. Sobolev Norm Bounds and Source Erratum (`main.tex:1921--1928`) -/

private lemma hasDerivAt_update_eq_fderiv {s : ℕ} (i : Fin s) {f : (Fin s → ℝ) → ℝ}
    {u : Fin s → ℝ} (hf : DifferentiableAt ℝ f u) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update u i t))
      (fderiv ℝ f u (Pi.single i 1)) (u i) := by
  classical
  have hupd : ∀ t : ℝ, Function.update u i t = u + (t - u i) • Pi.single i (1 : ℝ) := fun t ↦ by
    ext j; by_cases hji : j = i <;> simp [hji]
  have hlin : HasDerivAt (fun t : ℝ ↦ u + (t - u i) • Pi.single i (1 : ℝ))
      (Pi.single i (1 : ℝ)) (u i) := by
    simpa using (((hasDerivAt_id (u i)).sub_const (u i)).smul_const
      (Pi.single i (1 : ℝ))).const_add u
  simp_rw [hupd]
  exact HasFDerivAt.comp_hasDerivAt (u i)
    ((by simp : u + (u i - u i) • Pi.single i (1 : ℝ) = u).symm ▸ hf.hasFDerivAt) hlin

private lemma partialDerivCoord_eq_fderiv {s : ℕ} (i : Fin s) {f : (Fin s → ℝ) → ℝ}
    {u : Fin s → ℝ} (hf : DifferentiableAt ℝ f u) :
    partialDerivCoord i f u = fderiv ℝ f u (Pi.single i 1) := by
  rw [partialDerivCoord_apply, (hasDerivAt_update_eq_fderiv i hf).deriv]

private lemma partialDerivCoord_contDiff_and_norm_le {s : ℕ} (i : Fin s)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialDerivCoord i f) ∧
      ∀ (m : ℕ) (u : Fin s → ℝ),
        ‖iteratedFDeriv ℝ m (partialDerivCoord i f) u‖ ≤ ‖iteratedFDeriv ℝ (m + 1) f u‖ := by
  classical
  obtain ⟨hdiff, hf'⟩ := contDiff_infty_iff_fderiv.mp hf
  have heq : partialDerivCoord i f = fun u ↦ (fderiv ℝ f u) (Pi.single i (1 : ℝ)) :=
    funext fun u ↦ partialDerivCoord_eq_fderiv i (hdiff u)
  refine ⟨by rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp hf', fun m u ↦ ?_⟩
  rw [heq]
  have hle := norm_iteratedFDeriv_clm_apply_const (hf'.contDiffAt (x := u))
    (c := Pi.single i (1 : ℝ)) (n := m) (by simp)
  have h1 : ‖(Pi.single i (1 : ℝ) : Fin s → ℝ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
      simp only [Pi.single_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
  rw [norm_iteratedFDeriv_fderiv] at hle
  exact hle.trans (mul_le_of_le_one_left (norm_nonneg _) h1)

private lemma iteratedPartialDeriv_contDiff_and_norm_le {s : ℕ} (i : Fin s) (k : ℕ) :
    ∀ {f : (Fin s → ℝ) → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (iteratedPartialDeriv i k f) ∧
        ∀ (m : ℕ) (u : Fin s → ℝ),
          ‖iteratedFDeriv ℝ m (iteratedPartialDeriv i k f) u‖ ≤
            ‖iteratedFDeriv ℝ (m + k) f u‖ := by
  induction k with
  | zero => intro f hf; rw [iteratedPartialDeriv_zero]; exact ⟨hf, fun _ _ ↦ le_rfl⟩
  | succ k ih =>
    intro f hf; obtain ⟨hcd_k, hle_k⟩ := ih hf
    obtain ⟨hcd_1, hle_1⟩ := partialDerivCoord_contDiff_and_norm_le i hcd_k
    rw [iteratedPartialDeriv_succ]
    exact ⟨hcd_1, fun m u ↦ (hle_1 m u).trans (by
      rw [show m + (k + 1) = m + 1 + k by omega]; exact hle_k _ u)⟩

private lemma abs_multiPartialDeriv_le_norm_iteratedFDeriv {s : ℕ} (α : Fin s → ℕ)
    {f : (Fin s → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (u : Fin s → ℝ) :
    |multiPartialDeriv α f u| ≤ ‖iteratedFDeriv ℝ (∑ i, α i) f u‖ := by
  have hfold : ∀ l : List (Fin s),
      ContDiff ℝ ∞ (l.foldr (fun i g ↦ iteratedPartialDeriv i (α i) g) f) ∧
        ∀ (m : ℕ) (x : Fin s → ℝ),
          ‖iteratedFDeriv ℝ m (l.foldr (fun i g ↦ iteratedPartialDeriv i (α i) g) f) x‖ ≤
            ‖iteratedFDeriv ℝ (m + (l.map α).sum) f x‖ := fun l ↦ by
    induction l with
    | nil => exact ⟨hf, fun _ _ ↦ by simp only [List.foldr_nil]; rfl⟩
    | cons i l ih =>
      obtain ⟨hcd_i, hle_i⟩ := iteratedPartialDeriv_contDiff_and_norm_le i (α i) ih.1
      refine ⟨hcd_i, fun m x ↦ (hle_i m x).trans ?_⟩
      rw [show (List.map α (i :: l)).sum = α i + (l.map α).sum by simp, ← add_assoc]
      exact ih.2 (m + α i) x
  have hmain := (hfold (List.ofFn (id : Fin s → Fin s))).2 0 u
  rw [← multiPartialDeriv_def, zero_add, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
    List.map_ofFn, List.sum_ofFn] at hmain
  simpa using hmain

private lemma tsupport_partialDerivCoord_subset {s : ℕ} (i : Fin s) (f : (Fin s → ℝ) → ℝ) :
    tsupport (partialDerivCoord i f) ⊆ tsupport f :=
  closure_minimal (fun u hu ↦ by
    by_contra hnot
    have hcont : Continuous (fun t : ℝ ↦ Function.update u i t) := by
      classical exact continuous_const.update i continuous_id
    have hmap : Tendsto (fun t : ℝ ↦ Function.update u i t) (𝓝 (u i)) (𝓝 u) := by
      classical simpa [Function.update_self] using hcont.tendsto (u i)
    have hev : (fun t : ℝ ↦ f (Function.update u i t)) =ᶠ[𝓝 (u i)] 0 := by
      filter_upwards [hmap.eventually (notMem_tsupport_iff_eventuallyEq.mp hnot)] with t ht
      exact ht
    exact hu (by rw [partialDerivCoord_apply, hev.deriv_eq]; simp)) (isClosed_tsupport f)

private lemma tsupport_multiPartialDeriv_subset {s : ℕ} (α : Fin s → ℕ) (f : (Fin s → ℝ) → ℝ) :
    tsupport (multiPartialDeriv α f) ⊆ tsupport f := by
  have hstep : ∀ (j : Fin s) (m : ℕ) (g : (Fin s → ℝ) → ℝ),
      tsupport (iteratedPartialDeriv j m g) ⊆ tsupport g := fun j m ↦ by
    induction m with
    | zero => intro g; simp
    | succ m ih =>
      intro g; rw [iteratedPartialDeriv_succ]
      exact (tsupport_partialDerivCoord_subset j _).trans (ih g)
  rw [multiPartialDeriv_def]
  induction (List.ofFn (id : Fin s → Fin s)) with
  | nil => exact Set.Subset.rfl
  | cons i _ ih => exact (hstep i (α i) _).trans ih

private lemma tsupport_cuspidalKer_coord_subset {w₂ : ℝ → ℝ} {c₀ C₀ : ℝ}
    (htsupp : tsupport w₂ ⊆ Set.Icc c₀ C₀) (l : Fin 3) {u : Fin 3 → ℝ}
    (hu : u ∈ tsupport (cuspidalKer w₂)) : c₀ ≤ |u l| ∧ |u l| ≤ C₀ := by
  by_contra hnot
  exact (notMem_tsupport_iff_eventuallyEq.mpr (by
    filter_upwards [((continuous_apply l).abs.continuousAt).eventually
      (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hnot (htsupp hm))] with v hv
    simp only [Pi.zero_apply] at hv ⊢
    rw [cuspidalKer, Finset.prod_eq_zero (Finset.mem_univ l) hv, zero_mul])) hu

private lemma setIntegral_inv_pow_norm_ker_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w₂ : ℝ → ℝ} {c₀ C₀ M R : ℝ} (hc₀ : 0 < c₀) (hle : c₀ ≤ C₀)
    (htsupp : tsupport w₂ ⊆ Set.Icc c₀ C₀) {g : (Fin 3 → ℝ) → E} (hg_cont : Continuous g)
    (hg_supp : tsupport g ⊆ tsupport (cuspidalKer w₂)) (hM0 : 0 ≤ M) (hgM : ∀ u, ‖g u‖ ≤ M)
    (m : ℕ) (y : Fin 3 → ℝ) :
    ∫ r in Set.Icc (1 : ℝ) R, ‖(r⁻¹ ^ (m + 1)) • g (r⁻¹ • y)‖ ≤ M * Real.log (C₀ / c₀) := by
  have hlog0 : 0 ≤ Real.log (C₀ / c₀) := Real.log_nonneg ((one_le_div hc₀).mpr hle)
  set J : Set ℝ := Set.Icc (|y 0| / C₀) (|y 0| / c₀)
  have hint_norm :
      IntegrableOn (fun r : ℝ ↦ ‖(r⁻¹ ^ (m + 1)) • g (r⁻¹ • y)‖) (Set.Icc (1 : ℝ) R) :=
    (((continuousOn_inv_Icc one_pos).pow (m + 1)).smul (hg_cont.comp_continuousOn
      ((continuousOn_inv_Icc one_pos).smul continuousOn_const))).norm.integrableOn_Icc
  have hdom_int : IntegrableOn (J.indicator fun r : ℝ ↦ M * r⁻¹) (Set.Icc (1 : ℝ) R) :=
    (continuousOn_const.mul (continuousOn_inv_Icc one_pos)).integrableOn_Icc.indicator
      measurableSet_Icc
  refine (setIntegral_mono_on hint_norm hdom_int measurableSet_Icc fun r hr ↦ ?_).trans ?_
  · have hrpos : 0 < r := lt_of_lt_of_le one_pos hr.1
    by_cases hmem : r⁻¹ • y ∈ tsupport (cuspidalKer w₂)
    · have h0 : |(r⁻¹ • y) 0| = |y 0| / r := by
        change |r⁻¹ * y 0| = |y 0| / r
        rw [abs_mul, abs_inv, abs_of_pos hrpos, inv_mul_eq_div]
      have hc := h0 ▸ tsupport_cuspidalKer_coord_subset htsupp 0 hmem
      have hrJ : r ∈ J :=
        ⟨(div_le_iff₀ (lt_of_lt_of_le hc₀ hle)).mpr
            (((div_le_iff₀ hrpos).mp hc.2).trans (by rw [mul_comm])),
          (le_div_iff₀ hc₀).mpr (by rw [mul_comm]; exact (le_div_iff₀ hrpos).mp hc.1)⟩
      rw [Set.indicator_of_mem hrJ, norm_smul, Real.norm_eq_abs, abs_pow, abs_inv,
        abs_of_pos hrpos]
      have hpow : r⁻¹ ^ (m + 1) ≤ r⁻¹ := (pow_succ' r⁻¹ m).symm ▸ mul_le_of_le_one_right
        (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr.1))
      exact (mul_le_mul hpow (hgM _) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (hg_supp hm), smul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hM0 (inv_nonneg.mpr hrpos.le)) _
  · by_cases hlt : |y 0| < c₀
    · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ Set.indicator_of_notMem (fun hm ↦ by
        have : |y 0| / c₀ < 1 := (div_lt_one hc₀).mpr hlt; linarith [hr.1, hm.2]) _]
      exact mul_nonneg hM0 hlog0
    · push Not at hlt
      have ha : 0 < |y 0| / C₀ := div_pos (lt_of_lt_of_le hc₀ hlt) (lt_of_lt_of_le hc₀ hle)
      have hb : 0 < |y 0| / c₀ := div_pos (lt_of_lt_of_le hc₀ hlt) hc₀
      rw [setIntegral_indicator measurableSet_Icc]
      refine (setIntegral_mono_set
        ((continuousOn_const.mul (continuousOn_inv_Icc ha)).integrableOn_Icc :
          IntegrableOn (fun r : ℝ ↦ M * r⁻¹) J)
        (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
          mul_nonneg hM0 (inv_nonneg.mpr (lt_of_lt_of_le ha hr.1).le))
        (Filter.Eventually.of_forall Set.inter_subset_right)).trans_eq ?_
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_left (abs_nonneg _) hc₀ hle)]
      simp only [Pi.mul_apply]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb,
        show (|y 0| / c₀) / (|y 0| / C₀) = C₀ / c₀ by
          have hx0 : |y 0| ≠ 0 := (lt_of_lt_of_le hc₀ hlt).ne'; field_simp]

private lemma exists_abs_cuspidalScaleInt_le {w₂ : ℝ → ℝ} (hw2_cont : Continuous w₂)
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ y : Fin 3 → ℝ, |cuspidalScaleInt w₂ R y| ≤ B := by
  obtain ⟨c₀, C₀, hc₀, hle, htsupp⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  have hker_cont := continuous_cuspidalKer hw2_cont
  obtain ⟨M₀, hM₀⟩ := (hasCompactSupport_cuspidalKer hw2_supp hw2_pos).exists_bound_of_continuous
    hker_cont
  refine ⟨max M₀ 0 * Real.log (C₀ / c₀),
    mul_nonneg (le_max_right _ _) (Real.log_nonneg ((one_le_div hc₀).mpr hle)), fun {R} _ y ↦ ?_⟩
  rw [cuspidalScaleInt, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [show ∀ r : ℝ, ‖r⁻¹ * cuspidalKer w₂ (r⁻¹ • y)‖ =
      ‖(r⁻¹ ^ (0 + 1)) • cuspidalKer w₂ (r⁻¹ • y)‖ from fun r ↦ by simp [smul_eq_mul]]
  exact setIntegral_inv_pow_norm_ker_le hc₀ hle htsupp hker_cont Set.Subset.rfl (le_max_right _ _)
    (fun u ↦ (hM₀ u).trans (le_max_left _ _)) 0 y

/-- Uniform $L^\infty$ bound $\|\nu^\star\|_{0, \infty} \ll 1$ (`main.tex:1921--1925`). -/
theorem exists_sobolevSupNorm_zero_cuspidalWeight_le {w₀ w₂ : ℝ → ℝ}
    (hw0_cont : Continuous w₀) (hw0_supp : HasCompactSupport w₀)
    (hw2_cont : Continuous w₂) (hw2_supp : HasCompactSupport w₂)
    (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 2 ≤ R →
      sobolevSupNorm 0 (cuspidalWeight w₀ w₂ R) ≤ C := by
  obtain ⟨M₀, hM₀⟩ := hw0_supp.exists_bound_of_continuous hw0_cont
  obtain ⟨B, hB0, hB⟩ := exists_abs_cuspidalScaleInt_le hw2_cont hw2_supp hw2_pos
  refine ⟨max M₀ 0 * B, mul_nonneg (le_max_right _ _) hB0, fun {R} hR ↦ ?_⟩
  rw [sobolevSupNorm_zero]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  dsimp only; rw [cuspidalWeight_eq_mul_scaleInt, abs_mul]
  exact mul_le_mul ((Real.norm_eq_abs _ ▸ hM₀ _).trans (le_max_left _ _))
    (hB (by linarith) y) (abs_nonneg _) (le_max_right _ _)

private lemma iteratedFDeriv_cuspidalScale_term {Ψ : (Fin 3 → ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ)
    (r : ℝ) (m : ℕ) (y : Fin 3 → ℝ) :
    iteratedFDeriv ℝ m (fun z : Fin 3 → ℝ ↦ r⁻¹ * Ψ (r⁻¹ • z)) y =
      (r⁻¹ ^ (m + 1)) • iteratedFDeriv ℝ m Ψ (r⁻¹ • y) := by
  let S : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := r⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)
  have hfun : (fun z : Fin 3 → ℝ ↦ r⁻¹ * Ψ (r⁻¹ • z)) = r⁻¹ • (Ψ ∘ S) := by
    ext z; simp [S, smul_eq_mul]
  rw [hfun, iteratedFDeriv_const_smul_apply ((hΨ.comp S.contDiff).contDiffAt.of_le (by simp)),
    S.iteratedFDeriv_comp_right hΨ y (WithTop.coe_le_coe.mpr le_top)]
  ext v
  simp only [smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    S, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [(iteratedFDeriv ℝ m Ψ (r⁻¹ • y)).map_smul_univ (fun _ : Fin m ↦ r⁻¹) v]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ']; ring

private lemma iteratedFDeriv_cuspidalScaleInt {w₂ : ℝ → ℝ} (hw2_cd : ContDiff ℝ ∞ w₂)
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ))
    (R : ℝ) (m : ℕ) (y : Fin 3 → ℝ) :
    iteratedFDeriv ℝ m (cuspidalScaleInt w₂ R) y =
      ∫ r in Set.Icc (1 : ℝ) R,
        (r⁻¹ ^ (m + 1)) • iteratedFDeriv ℝ m (cuspidalKer w₂) (r⁻¹ • y) := by
  set Ψ := cuspidalKer w₂
  have hΨ_cd := contDiff_cuspidalKer hw2_cd hw2_supp hw2_pos
  have hΨ_supp := hasCompactSupport_cuspidalKer hw2_supp hw2_pos
  let bound : ℕ → ℝ → ℝ := fun i _ ↦
    Classical.choose (hΨ_supp.exists_bound_iteratedFDeriv hΨ_cd i)
  let F : (Fin 3 → ℝ) → ℝ → ℝ := fun z r ↦ r⁻¹ * Ψ (r⁻¹ • z)
  let p : (Fin 3 → ℝ) → ℝ → FormalMultilinearSeries ℝ (Fin 3 → ℝ) ℝ :=
    fun z r i ↦ (r⁻¹ ^ (i + 1)) • iteratedFDeriv ℝ i Ψ (r⁻¹ • z)
  have hF_cd : ∀ r : ℝ, ContDiff ℝ ∞ (fun w ↦ F w r) := fun r ↦
    contDiff_const.mul (hΨ_cd.comp (r⁻¹ • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contDiff)
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (μ := volume.restrict (Set.Icc (1 : ℝ) R)) (s := Set.univ) (n := ((⊤ : ℕ∞) : ℕ∞ω))
    (F := F) (bound := bound) (p := p) isOpen_univ
    (fun _ _ i _ ↦ (((continuousOn_inv_Icc one_pos).pow (i + 1)).smul
      ((hΨ_cd.continuous_iteratedFDeriv (by simp)).comp_continuousOn
        ((continuousOn_inv_Icc one_pos).smul continuousOn_const))).aestronglyMeasurable
      measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun r hr z _ i _ ↦ by
      have hrpos : 0 < r := lt_of_lt_of_le one_pos hr.1
      change ‖(r⁻¹ ^ (i + 1)) • iteratedFDeriv ℝ i Ψ (r⁻¹ • z)‖ ≤ bound i r
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hrpos]
      have hbi := (Classical.choose_spec (hΨ_supp.exists_bound_iteratedFDeriv hΨ_cd i)).2 i le_rfl
      exact (mul_le_mul (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr.1))
        (hbi _) (norm_nonneg _) zero_le_one).trans_eq (by simp [bound]))
    (fun _ _ ↦ integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (Filter.Eventually.of_forall fun r ↦ by
      rw [show (fun x ↦ p x r) = fun x ↦ ftaylorSeries ℝ (fun w ↦ F w r) x from
        funext fun x ↦ funext fun i ↦ (iteratedFDeriv_cuspidalScale_term hΨ_cd r i x).symm.trans
          ((contDiff_iff_ftaylorSeries.mp (hF_cd r)).eq_iteratedFDeriv (m := i) (by simp) x).symm]
      exact (contDiff_iff_ftaylorSeries.mp (hF_cd r)).hasFTaylorSeriesUpToOn Set.univ)
  have heq := htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := m) (by simp)
    uniqueDiffOn_univ (Set.mem_univ y)
  rwa [iteratedFDerivWithin_univ, eq_comm] at heq

private lemma exists_norm_iteratedFDeriv_cuspidalScaleInt_le {w₂ : ℝ → ℝ}
    (hw2_cd : ContDiff ℝ ∞ w₂) (hw2_supp : HasCompactSupport w₂)
    (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {R : ℝ}, 1 ≤ R → ∀ y : Fin 3 → ℝ,
      ‖iteratedFDeriv ℝ m (cuspidalScaleInt w₂ R) y‖ ≤ B := by
  obtain ⟨c₀, C₀, hc₀, hle, htsupp⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  have hΨ_cd := contDiff_cuspidalKer hw2_cd hw2_supp hw2_pos
  obtain ⟨M, hM0, hM⟩ :=
    (hasCompactSupport_cuspidalKer hw2_supp hw2_pos).exists_bound_iteratedFDeriv hΨ_cd m
  refine ⟨M * Real.log (C₀ / c₀),
    mul_nonneg hM0 (Real.log_nonneg ((one_le_div hc₀).mpr hle)), fun {R} _ y ↦ ?_⟩
  rw [iteratedFDeriv_cuspidalScaleInt hw2_cd hw2_supp hw2_pos R m y]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_inv_pow_norm_ker_le hc₀ hle htsupp
    (hΨ_cd.continuous_iteratedFDeriv (by simp)) (tsupport_iteratedFDeriv_subset m)
    hM0 (fun u ↦ hM m le_rfl u) m y)

private lemma iteratedDeriv_cube (t : ℝ) :
    iteratedDeriv 1 (fun s : ℝ ↦ s ^ 3) t = 3 * t ^ 2 ∧
    iteratedDeriv 2 (fun s : ℝ ↦ s ^ 3) t = 6 * t ∧
    iteratedDeriv 3 (fun s : ℝ ↦ s ^ 3) t = 6 ∧
    ∀ m, 4 ≤ m → iteratedDeriv m (fun s : ℝ ↦ s ^ 3) t = 0 := by
  have h1 : iteratedDeriv 1 (fun x : ℝ ↦ x ^ 3) = fun s ↦ 3 * s ^ 2 := funext fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_zero, (hasDerivAt_pow 3 s).deriv]; ring
  have h2 : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 3) = fun s ↦ 6 * s := funext fun s ↦ by
    rw [iteratedDeriv_succ, h1, ((hasDerivAt_pow 2 s).const_mul 3).deriv]; ring
  have h3 : iteratedDeriv 3 (fun x : ℝ ↦ x ^ 3) = fun _ ↦ 6 := funext fun s ↦ by
    rw [iteratedDeriv_succ, h2, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  have h4 : ∀ k : ℕ, iteratedDeriv (k + 4) (fun x : ℝ ↦ x ^ 3) = fun _ ↦ 0 := fun k ↦ by
    induction k with
    | zero => ext _; rw [zero_add, iteratedDeriv_succ, h3, deriv_const]
    | succ k ih =>
      ext _; rw [show k + 1 + 4 = (k + 4) + 1 by omega, iteratedDeriv_succ, ih, deriv_const]
  exact ⟨congrFun h1 t, congrFun h2 t, congrFun h3 t, fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; exact congrFun (h4 k) t⟩

private lemma norm_iteratedFDeriv_sumThreeCubes_le {C₀ R : ℝ} (hR : 1 ≤ R)
    {y : Fin 3 → ℝ} (hy : ‖y‖ ≤ C₀ * R) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (sumThreeCubes (R := ℝ)) y‖ ≤ 18 * (max C₀ 1) ^ 2 * R ^ 2 := by
  set C₁ := max C₀ 1
  have hC₁ : 1 ≤ C₁ := le_max_right _ _
  have hcd_cube : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ 3) := by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ)).pow 3
  have hterm : ∀ l : Fin 3,
      ‖iteratedFDeriv ℝ i (fun z : Fin 3 → ℝ ↦ z l ^ 3) y‖ ≤ 6 * C₁ ^ 2 * R ^ 2 := fun l ↦ by
    let p : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) l
    have hp_norm : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [p, Real.norm_eq_abs, one_mul] using norm_le_pi_norm z l
    rw [show (fun z : Fin 3 → ℝ ↦ z l ^ 3) = (fun t : ℝ ↦ t ^ 3) ∘ p from rfl,
      p.iteratedFDeriv_comp_right hcd_cube y (WithTop.coe_le_coe.mpr le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hprod : ∏ _ : Fin i, ‖p‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hp_norm
    refine (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans ?_
    rw [mul_one, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    simp only [p, ContinuousLinearMap.proj_apply]
    have hyl : |y l| ≤ C₁ * R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm y l).trans
      (hy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
    obtain ⟨d1, d2, d3, d4⟩ := iteratedDeriv_cube (y l)
    rcases Nat.lt_trichotomy i 2 with hi2 | rfl | hi2
    · obtain rfl : i = 1 := by omega
      rw [d1, abs_mul, abs_of_nonneg (by positivity), abs_sq, ← sq_abs]
      nlinarith [abs_nonneg (y l)]
    · rw [d2, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [le_self_pow₀ hC₁ (by decide : 2 ≠ 0), le_self_pow₀ hR (by decide : 2 ≠ 0)]
    · rcases eq_or_lt_of_le (show 3 ≤ i by omega) with rfl | hi3
      · rw [d3, abs_of_nonneg (by positivity)]
        nlinarith [one_le_pow₀ hC₁ (n := 2), one_le_pow₀ hR (n := 2)]
      · rw [d4 i hi3, abs_zero]; positivity
  have hcd : ∀ l : Fin 3, ContDiff ℝ (i : ℕ∞ω) (fun z : Fin 3 → ℝ ↦ z l ^ 3) :=
    fun l ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) l).pow 3
  have hadd01 : iteratedFDeriv ℝ i
        ((fun z : Fin 3 → ℝ ↦ z 0 ^ 3) + (fun z : Fin 3 → ℝ ↦ z 1 ^ 3)) y =
      iteratedFDeriv ℝ i (fun z : Fin 3 → ℝ ↦ z 0 ^ 3) y +
        iteratedFDeriv ℝ i (fun z : Fin 3 → ℝ ↦ z 1 ^ 3) y :=
    iteratedFDeriv_add_apply (hcd 0).contDiffAt (hcd 1).contDiffAt
  have hadd012 : iteratedFDeriv ℝ i
        (((fun z : Fin 3 → ℝ ↦ z 0 ^ 3) + (fun z : Fin 3 → ℝ ↦ z 1 ^ 3)) +
          (fun z : Fin 3 → ℝ ↦ z 2 ^ 3)) y =
      iteratedFDeriv ℝ i ((fun z : Fin 3 → ℝ ↦ z 0 ^ 3) + (fun z : Fin 3 → ℝ ↦ z 1 ^ 3)) y +
        iteratedFDeriv ℝ i (fun z : Fin 3 → ℝ ↦ z 2 ^ 3) y :=
    iteratedFDeriv_add_apply ((hcd 0).contDiffAt.add (hcd 1).contDiffAt) (hcd 2).contDiffAt
  rw [show (sumThreeCubes (R := ℝ)) = ((fun z : Fin 3 → ℝ ↦ z 0 ^ 3) +
        (fun z : Fin 3 → ℝ ↦ z 1 ^ 3)) + (fun z : Fin 3 → ℝ ↦ z 2 ^ 3) from
      funext sumThreeCubes_def, hadd012, hadd01]
  exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
    (by linarith [hterm 0, hterm 1, hterm 2]))

/-- Sharp Sobolev bound $\|\nu^\star\|_{k, \infty} \ll_k R^{2 k}$ for all $k \in \mathbb{N}$
(`main.tex:1927--1928`, repaired). -/
theorem exists_sobolevSupNorm_cuspidalWeight_le {w₀ w₂ : ℝ → ℝ}
    (hw0_cd : ContDiff ℝ ∞ w₀) (hw0_supp : HasCompactSupport w₀)
    (hw2_cd : ContDiff ℝ ∞ w₂) (hw2_supp : HasCompactSupport w₂)
    (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 2 ≤ R →
      sobolevSupNorm k (cuspidalWeight w₀ w₂ R) ≤ C * R ^ (2 * k) := by
  obtain ⟨c₀, C₀, hc₀, hle, htsupp⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  have hC₀ : 0 ≤ C₀ := hc₀.le.trans hle
  obtain ⟨Cw0, hCw0, hw0_bound⟩ := hw0_supp.exists_bound_iteratedFDeriv hw0_cd k
  choose B hB_nn hB_le using fun j : ℕ ↦
    exists_norm_iteratedFDeriv_cuspidalScaleInt_le hw2_cd hw2_supp hw2_pos j
  let Bmax : ℝ :=
    Finset.sup' (Finset.range (k + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ B
  have hBmax_nn : 0 ≤ Bmax :=
    (hB_nn 0).trans (Finset.le_sup' B (Finset.mem_range.mpr (Nat.zero_lt_succ k)))
  have hB_le_max : ∀ {R : ℝ}, 1 ≤ R → ∀ {j : ℕ}, j ≤ k → ∀ y : Fin 3 → ℝ,
      ‖iteratedFDeriv ℝ j (cuspidalScaleInt w₂ R) y‖ ≤ Bmax := fun hR j hj y ↦
    (hB_le j hR y).trans (Finset.le_sup' B (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  set D₀ : ℝ := 18 * (max C₀ 1) ^ 2
  have hD₀ : 1 ≤ D₀ := by have := one_le_pow₀ (le_max_right C₀ 1) (n := 2); linarith
  set K₀ : ℝ := (k.factorial : ℝ) * Cw0 * D₀ ^ k
  set C : ℝ := ((k + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) * K₀ * Bmax
  refine ⟨C, by positivity, fun {R} hR ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  rw [sobolevSupNorm_def]
  refine Finset.sup'_le _ _ fun α hα ↦ csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩; dsimp only
  have hm_le : ∑ i, α i ≤ k := mem_multiIndicesLe_iff.mp hα
  by_cases hy : y ∈ tsupport (cuspidalWeight w₀ w₂ R)
  · have hb := tsupport_cuspidalWeight_bounds hc₀ htsupp hy
    have hynorm : ‖y‖ ≤ C₀ * R := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦
      Real.norm_eq_abs _ ▸ (hb.2.1 l).2
    set m := ∑ i, α i
    refine (abs_multiPartialDeriv_le_norm_iteratedFDeriv α
      (contDiff_cuspidalWeight hw0_cd hw2_cd hw2_supp hw2_pos R) y).trans ?_
    rw [show cuspidalWeight w₀ w₂ R = fun z ↦ w₀ (sumThreeCubes z) * cuspidalScaleInt w₂ R z from
      funext (cuspidalWeight_eq_mul_scaleInt w₀ w₂ R)]
    refine (norm_iteratedFDeriv_mul_le (hw0_cd.comp contDiff_sumThreeCubes_real)
      (contDiff_cuspidalScaleInt hw2_cd hw2_supp hw2_pos R) y (by simp)).trans ?_
    have hw0_term : ∀ i ≤ m,
        ‖iteratedFDeriv ℝ i (fun z : Fin 3 → ℝ ↦ w₀ (sumThreeCubes z)) y‖ ≤ K₀ * R ^ (2 * k) := by
      intro i him; have hik : i ≤ k := him.trans hm_le
      have hcomp := norm_iteratedFDeriv_comp_le hw0_cd contDiff_sumThreeCubes_real
        (n := i) (by simp) y (C := Cw0) (D := D₀ * R ^ 2)
        (fun j hj ↦ hw0_bound j (hj.trans hik) _)
        (fun j hj1 _ ↦ (norm_iteratedFDeriv_sumThreeCubes_le hR1 hynorm hj1).trans
          (le_self_pow₀ (by nlinarith [one_le_pow₀ hR1 (n := 2)])
            (Nat.one_le_iff_ne_zero.mp hj1)))
      refine hcomp.trans ?_
      rw [show (D₀ * R ^ 2) ^ i = D₀ ^ i * R ^ (2 * i) by rw [mul_pow, ← pow_mul, mul_comm 2 i]]
      have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hik
      have hDi : D₀ ^ i ≤ D₀ ^ k := pow_le_pow_right₀ hD₀ hik
      have hRi : R ^ (2 * i) ≤ R ^ (2 * k) := pow_le_pow_right₀ hR1 (by omega)
      exact (by gcongr : (i.factorial : ℝ) * Cw0 * (D₀ ^ i * R ^ (2 * i)) ≤
        (k.factorial : ℝ) * Cw0 * (D₀ ^ k * R ^ (2 * k))).trans_eq (by ring)
    refine (Finset.sum_le_sum (g := fun _ ↦ (2 ^ k : ℝ) * (K₀ * R ^ (2 * k)) * Bmax)
      fun i hi ↦ ?_).trans ?_
    · have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hch : (m.choose i : ℝ) ≤ (2 ^ k : ℝ) := by
        exact_mod_cast (Nat.choose_le_two_pow m i).trans (Nat.pow_le_pow_right (by decide) hm_le)
      exact mul_le_mul (mul_le_mul hch (hw0_term i him) (norm_nonneg _) (by positivity))
        (hB_le_max hR1 (by omega) y) (norm_nonneg _) (by positivity)
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hm_le
      exact (mul_le_mul_of_nonneg_right hm1 (by positivity)).trans_eq (by simp only [C]; ring)
  · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hy (tsupport_multiPartialDeriv_subset α _ hm),
      abs_zero]; positivity

private lemma exists_deriv_ne_zero_of_ge_one_hasCompactSupport {w₀ : ℝ → ℝ}
    (hw0_cd : ContDiff ℝ ∞ w₀) (hw0_supp : HasCompactSupport w₀)
    (hw0_ge : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ w₀ t) :
    ∃ t₀ : ℝ, 2 < t₀ ∧ deriv w₀ t₀ ≠ 0 := by
  obtain ⟨K₀, _, htsupp⟩ := exists_tsupport_w0_subset_Icc hw0_supp
  set T : ℝ := max K₀ 2 + 1; have hT2 : 2 < T := by linarith [le_max_right K₀ 2]
  have hw0_T : w₀ T = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    linarith [le_max_left K₀ 2, (htsupp hm).2]
  obtain ⟨t₀, ht₀, hslope⟩ := exists_deriv_eq_slope w₀ hT2 hw0_cd.continuous.continuousOn
    fun _ _ ↦ (hw0_cd.differentiable (by simp)).differentiableAt.differentiableWithinAt
  refine ⟨t₀, ht₀.1, ?_⟩
  rw [hslope, hw0_T, zero_sub]
  exact div_ne_zero (neg_ne_zero.mpr (by linarith [hw0_ge 2 (by norm_num)]))
    (sub_ne_zero.mpr hT2.ne')

private lemma partialDerivCoord_zero_cuspidalWeight {w₀ w₂ : ℝ → ℝ}
    (hw0_cd : ContDiff ℝ ∞ w₀) (hw2_cd : ContDiff ℝ ∞ w₂)
    (hw2_supp : HasCompactSupport w₂) (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ))
    (R : ℝ) (y : Fin 3 → ℝ) :
    partialDerivCoord 0 (cuspidalWeight w₀ w₂ R) y =
      deriv w₀ (sumThreeCubes y) * (3 * y 0 ^ 2) * cuspidalScaleInt w₂ R y +
        w₀ (sumThreeCubes y) * partialDerivCoord 0 (cuspidalScaleInt w₂ R) y := by
  have hd_cube : HasDerivAt (fun t : ℝ ↦ sumThreeCubes (Function.update y 0 t))
      (3 * y 0 ^ 2) (y 0) := by
    simp_rw [show ∀ t : ℝ, sumThreeCubes (Function.update y 0 t) = t ^ 3 + y 1 ^ 3 + y 2 ^ 3 from
      fun t ↦ by simp [sumThreeCubes_def]]
    simpa using (((hasDerivAt_pow 3 (y 0)).add_const (y 1 ^ 3)).add_const (y 2 ^ 3))
  have hy_upd : Function.update y 0 (y 0) = y := Function.update_eq_self 0 y
  have hd_w0 : HasDerivAt (fun t : ℝ ↦ w₀ (sumThreeCubes (Function.update y 0 t)))
      (deriv w₀ (sumThreeCubes y) * (3 * y 0 ^ 2)) (y 0) := by
    have h :=
      (hw0_cd.differentiable (by simp)).differentiableAt.hasDerivAt.comp (y 0) hd_cube
    rwa [hy_upd] at h
  have hd_sc : HasDerivAt (fun t : ℝ ↦ cuspidalScaleInt w₂ R (Function.update y 0 t))
      (partialDerivCoord 0 (cuspidalScaleInt w₂ R) y) (y 0) := by
    have hdiff := ((contDiff_cuspidalScaleInt hw2_cd hw2_supp hw2_pos R).differentiable
      (by simp)).differentiableAt (x := y)
    rw [partialDerivCoord_eq_fderiv 0 hdiff]; exact hasDerivAt_update_eq_fderiv 0 hdiff
  rw [partialDerivCoord_apply,
    show (fun t : ℝ ↦ cuspidalWeight w₀ w₂ R (Function.update y 0 t)) =
      fun t ↦ w₀ (sumThreeCubes (Function.update y 0 t)) *
        cuspidalScaleInt w₂ R (Function.update y 0 t) from
      funext fun t ↦ cuspidalWeight_eq_mul_scaleInt w₀ w₂ R (Function.update y 0 t)]
  change deriv ((fun t ↦ w₀ (sumThreeCubes (Function.update y 0 t))) *
    (fun t ↦ cuspidalScaleInt w₂ R (Function.update y 0 t))) (y 0) = _
  rw [(hd_w0.mul hd_sc).deriv, hy_upd]

private lemma multiPartialDeriv_unit0_eq {f : (Fin 3 → ℝ) → ℝ} :
    multiPartialDeriv ![1, 0, 0] f = partialDerivCoord 0 f := by
  rw [multiPartialDeriv_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp [iteratedPartialDeriv_succ, iteratedPartialDeriv_zero]

private lemma one_le_cuspidalKer_of_bounds {w₂ : ℝ → ℝ}
    (hw2_ge : ∀ t ∈ Set.Icc (1 : ℝ) 10, 1 ≤ w₂ t) {r : ℝ} (hr : 0 < r) {u : Fin 3 → ℝ}
    (h0 : -(10 * r) ≤ u 0 ∧ u 0 ≤ -r) (h1 : r ≤ u 1 ∧ u 1 ≤ 10 * r)
    (h2 : r ≤ u 2 ∧ u 2 ≤ 10 * r) (h01 : -(10 * r) ≤ u 0 + u 1 ∧ u 0 + u 1 ≤ -r)
    (h02 : -(10 * r) ≤ u 0 + u 2 ∧ u 0 + u 2 ≤ -r)
    (h12 : r ≤ u 1 + u 2 ∧ u 1 + u 2 ≤ 10 * r) :
    1 ≤ cuspidalKer w₂ (r⁻¹ • u) := by
  have hpos : ∀ {s : ℝ}, r ≤ s ∧ s ≤ 10 * r → 1 ≤ w₂ |r⁻¹ * s| := fun hs ↦ by
    rw [abs_mul, abs_inv, abs_of_pos hr, abs_of_nonneg (by linarith [hs.1]), inv_mul_eq_div]
    exact hw2_ge _ ⟨(one_le_div hr).mpr hs.1, (div_le_iff₀ hr).mpr hs.2⟩
  have hneg : ∀ {s : ℝ}, -(10 * r) ≤ s ∧ s ≤ -r → 1 ≤ w₂ |r⁻¹ * s| := fun hs ↦ by
    rw [abs_mul, abs_inv, abs_of_pos hr, abs_of_nonpos (by linarith [hs.2]), inv_mul_eq_div]
    exact hw2_ge _ ⟨(one_le_div hr).mpr (by linarith [hs.2]),
      (div_le_iff₀ hr).mpr (by linarith [hs.1])⟩
  simp only [cuspidalKer, Fin.prod_univ_three, Pi.smul_apply, smul_eq_mul, ← mul_add]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hneg h0) (hpos h1)) (hpos h2))
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hneg h01) (hneg h02)) (hpos h12))

/-- Sharpness counterexample to `main.tex:1927--1928`: for any fixed $(w_0, w_2)$ satisfying the
standing hypotheses, $\|\nu^\star\|_{1, \infty} \ge c R^2$ for all sufficiently large $R$. -/
theorem exists_cuspidalWeight_sobolevSupNorm_one_ge_mul_sq {w₀ w₂ : ℝ → ℝ}
    (hw0_cd : ContDiff ℝ ∞ w₀) (hw0_supp : HasCompactSupport w₀)
    (hw0_ge : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ w₀ t)
    (hw2_cd : ContDiff ℝ ∞ w₂) (hw2_supp : HasCompactSupport w₂)
    (hw2_nn : ∀ t, 0 ≤ w₂ t) (hw2_ge : ∀ t ∈ Set.Icc (1 : ℝ) 10, 1 ≤ w₂ t)
    (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℝ, 2 ≤ R₀ ∧
      ∀ {R : ℝ}, R₀ ≤ R → c * R ^ 2 ≤ sobolevSupNorm 1 (cuspidalWeight w₀ w₂ R) := by
  obtain ⟨t₀, _, ht₀_deriv⟩ :=
    exists_deriv_ne_zero_of_ge_one_hasCompactSupport hw0_cd hw0_supp hw0_ge
  obtain ⟨Mw0, hMw0⟩ := hw0_supp.exists_bound_of_continuous hw0_cd.continuous
  obtain ⟨B₁, _, hB₁⟩ := exists_norm_iteratedFDeriv_cuspidalScaleInt_le hw2_cd hw2_supp hw2_pos 1
  set M_err : ℝ := max Mw0 0 * B₁
  set c_raw : ℝ := (75 / 4 : ℝ) * |deriv w₀ t₀| * Real.log 1.01
  have hlog_pos : 0 < Real.log 1.01 := Real.log_pos (by norm_num)
  have hc_raw_pos : 0 < c_raw := by positivity
  set R₀ : ℝ := max 4 (max (2 * (10 * |t₀| + 1)) (Real.sqrt (2 * M_err / c_raw) + 1))
  refine ⟨c_raw / 2, half_pos hc_raw_pos, R₀, le_trans (by norm_num) (le_max_left (4 : ℝ) _),
    fun {R} hR ↦ ?_⟩
  have hR4 : 4 ≤ R := (le_max_left _ _).trans hR
  have hR_t0 : 2 * (10 * |t₀| + 1) ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_err : Real.sqrt (2 * M_err / c_raw) + 1 ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hR
  set r₀ : ℝ := R / 2; have hr₀_eq : r₀ = R / 2 := rfl
  have hr₀_pos : 0 < r₀ := by linarith [hr₀_eq]
  have ht0_abs : |t₀| ≤ 0.1 * r₀ ^ 3 := by
    have : 10 * |t₀| ≤ r₀ ^ 3 := (by linarith [hr₀_eq] : 10 * |t₀| ≤ r₀).trans
      (le_self_pow₀ (by linarith [hr₀_eq]) (by decide))
    linarith
  set y₀ : ℝ := -5 * r₀; set y₁ : ℝ := 3.95 * r₀
  set y₂ : ℝ := Real.signedCbrt (t₀ - y₀ ^ 3 - y₁ ^ 3); set y : Fin 3 → ℝ := ![y₀, y₁, y₂]
  have hsum_y : sumThreeCubes y = t₀ := by
    simp only [sumThreeCubes_def, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, y₂]
    rw [Real.signedCbrt_pow_three]; dsimp only [y₀, y₁]; ring
  have hy2_bounds : 3.98 * r₀ ≤ y₂ ∧ y₂ ≤ 3.99 * r₀ := by
    rw [← Real.signedCbrt_cube (3.98 * r₀), ← Real.signedCbrt_cube (3.99 * r₀)]
    refine ⟨Real.signedCbrt_le_signedCbrt_iff.mpr ?_, Real.signedCbrt_le_signedCbrt_iff.mpr ?_⟩
    · have := (abs_le.mp ht0_abs).1; dsimp only [y₀, y₁]; nlinarith [pow_pos hr₀_pos 3]
    · have := (abs_le.mp ht0_abs).2; dsimp only [y₀, y₁]; nlinarith [pow_pos hr₀_pos 3]
  have hscale_lb : Real.log 1.01 ≤ cuspidalScaleInt w₂ R y := by
    have hsub : Set.Icc r₀ (1.01 * r₀) ⊆ Set.Icc (1 : ℝ) R :=
      fun _ hr ↦ ⟨by linarith [hr.1, hr₀_eq], by linarith [hr.2, hr₀_eq]⟩
    have hker_int :
        IntegrableOn (fun r : ℝ ↦ r⁻¹ * cuspidalKer w₂ (r⁻¹ • y)) (Set.Icc (1 : ℝ) R) :=
      ((continuousOn_inv_Icc one_pos).mul
        ((continuous_cuspidalKer hw2_cd.continuous).comp_continuousOn
          ((continuousOn_inv_Icc one_pos).smul continuousOn_const))).integrableOn_Icc
    have hinv_le : ∀ r ∈ Set.Icc r₀ (1.01 * r₀),
        r⁻¹ ≤ r⁻¹ * cuspidalKer w₂ (r⁻¹ • y) := fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_lt_of_le hr₀_pos hr.1
      refine le_mul_of_one_le_right (inv_nonneg.mpr hr_pos.le)
        (one_le_cuspidalKer_of_bounds hw2_ge hr_pos
          ⟨by dsimp [y, y₀]; linarith [hr.1], by dsimp [y, y₀]; linarith [hr.2]⟩
          ⟨by dsimp [y, y₁]; linarith [hr.2], by dsimp [y, y₁]; linarith [hr.1]⟩
          ⟨by dsimp [y]; linarith [hr.2, hy2_bounds.1],
            by dsimp [y]; linarith [hr.1, hy2_bounds.2]⟩
          ⟨by dsimp [y, y₀, y₁]; linarith [hr.1], by dsimp [y, y₀, y₁]; linarith [hr.2]⟩
          ⟨by dsimp [y, y₀]; linarith [hr.1, hy2_bounds.1],
            by dsimp [y, y₀]; linarith [hr.2, hy2_bounds.2]⟩
          ⟨by dsimp [y, y₁]; linarith [hr.2, hy2_bounds.1],
            by dsimp [y, y₁]; linarith [hr.1, hy2_bounds.2]⟩)
    have hlog_eq : ∫ r in Set.Icc r₀ (1.01 * r₀), r⁻¹ = Real.log 1.01 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
        integral_inv_of_pos hr₀_pos (by linarith), show (1.01 * r₀) / r₀ = 1.01 by field_simp]
    rw [← hlog_eq, cuspidalScaleInt]
    refine (setIntegral_mono_on (continuousOn_inv_Icc hr₀_pos).integrableOn_Icc
      (hker_int.mono_set hsub) measurableSet_Icc hinv_le).trans
      (setIntegral_mono_set hker_int (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
        mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le one_pos hr.1).le)
          (cuspidalKer_nonneg hw2_nn _)) (Filter.Eventually.of_forall fun _ h ↦ hsub h))
  have hsc_bd : |partialDerivCoord 0 (cuspidalScaleInt w₂ R) y| ≤ B₁ := by
    have h1 := abs_multiPartialDeriv_le_norm_iteratedFDeriv ![1, 0, 0]
      (contDiff_cuspidalScaleInt hw2_cd hw2_supp hw2_pos R) y
    rw [multiPartialDeriv_unit0_eq, show (∑ i : Fin 3, (![1, 0, 0] : Fin 3 → ℕ) i) = 1 by decide]
      at h1
    exact h1.trans (hB₁ (by linarith) y)
  have herr_term :
      |w₀ (sumThreeCubes y) * partialDerivCoord 0 (cuspidalScaleInt w₂ R) y| ≤ M_err :=
    (abs_mul _ _).trans_le (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw0 _).trans (le_max_left _ _))
      hsc_bd (abs_nonneg _) (le_max_right _ _))
  have hmain_term : c_raw * R ^ 2 ≤
      |deriv w₀ (sumThreeCubes y) * (3 * y 0 ^ 2) * cuspidalScaleInt w₂ R y| := by
    rw [hsum_y, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * y 0 ^ 2),
      abs_of_nonneg (hlog_pos.le.trans hscale_lb),
      show 3 * y 0 ^ 2 = (75 / 4 : ℝ) * R ^ 2 by change 3 * (-5 * (R / 2)) ^ 2 = _; ring]
    exact (by simp only [c_raw]; ring :
      c_raw * R ^ 2 = |deriv w₀ t₀| * ((75 / 4 : ℝ) * R ^ 2) * Real.log 1.01).le.trans (by gcongr)
  have hR_sq_err : M_err ≤ (c_raw / 2) * R ^ 2 := by
    linarith [(div_le_iff₀ hc_raw_pos).mp ((Real.sq_sqrt (by positivity)).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : Real.sqrt (2 * M_err / c_raw) ≤ R)
        2))]
  have hderiv_lb : (c_raw / 2) * R ^ 2 ≤ |partialDerivCoord 0 (cuspidalWeight w₀ w₂ R) y| := by
    rw [partialDerivCoord_zero_cuspidalWeight hw0_cd hw2_cd hw2_supp hw2_pos R y]
    have htri := abs_sub_abs_le_abs_sub
      (deriv w₀ (sumThreeCubes y) * (3 * y 0 ^ 2) * cuspidalScaleInt w₂ R y)
      (-(w₀ (sumThreeCubes y) * partialDerivCoord 0 (cuspidalScaleInt w₂ R) y))
    rw [sub_neg_eq_add, abs_neg] at htri; linarith
  exact hderiv_lb.trans (by
    rw [← multiPartialDeriv_unit0_eq]
    exact abs_multiPartialDeriv_le_sobolevSupNorm (by decide)
      (contDiff_cuspidalWeight hw0_cd hw2_cd hw2_supp hw2_pos R)
      (hasCompactSupport_cuspidalWeight w₀ hw2_supp hw2_pos R) y)

/-- Refutation of `main.tex:1927--1928`: no uniform $C^1$ bound $\|\nu^\star\|_{1, \infty} \le C$
holds over $R \ge 2$ for any $(w_0, w_2)$ satisfying the standing hypotheses. -/
theorem not_uniform_sobolevSupNorm_one_cuspidalWeight {w₀ w₂ : ℝ → ℝ}
    (hw0_cd : ContDiff ℝ ∞ w₀) (hw0_supp : HasCompactSupport w₀)
    (hw0_ge : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ w₀ t)
    (hw2_cd : ContDiff ℝ ∞ w₂) (hw2_supp : HasCompactSupport w₂)
    (hw2_nn : ∀ t, 0 ≤ w₂ t) (hw2_ge : ∀ t ∈ Set.Icc (1 : ℝ) 10, 1 ≤ w₂ t)
    (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ¬ ∃ C : ℝ, ∀ {R : ℝ}, 2 ≤ R → sobolevSupNorm 1 (cuspidalWeight w₀ w₂ R) ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨c, hc, R₀, hR₀, hlb⟩ := exists_cuspidalWeight_sobolevSupNorm_one_ge_mul_sq
    hw0_cd hw0_supp hw0_ge hw2_cd hw2_supp hw2_nn hw2_ge hw2_pos
  set R : ℝ := max R₀ (Real.sqrt ((|C| + 1) / c) + 1)
  have hR_sq : (|C| + 1) / c ≤ R ^ 2 :=
    (Real.sq_sqrt (div_nonneg (by positivity) hc.le)).symm.le.trans
      (by gcongr; linarith [le_max_right R₀ (Real.sqrt ((|C| + 1) / c) + 1)])
  linarith [(div_le_iff₀ hc).mp hR_sq, hlb (R := R) (le_max_left _ _),
    hC (R := R) (hR₀.trans (le_max_left _ _)), le_abs_self C]

/-- Concrete specialization of `not_uniform_sobolevSupNorm_one_cuspidalWeight` to
`(stdCuspidalW0, stdCuspidalW2)`. -/
theorem not_uniform_sobolevSupNorm_one_stdCuspidalWeight :
    ¬ ∃ C : ℝ, ∀ {R : ℝ}, 2 ≤ R →
      sobolevSupNorm 1 (cuspidalWeight stdCuspidalW0 stdCuspidalW2 R) ≤ C :=
  not_uniform_sobolevSupNorm_one_cuspidalWeight contDiff_stdCuspidalW0
    hasCompactSupport_stdCuspidalW0 (fun _ ht ↦ stdCuspidalW0_ge_one ht)
    contDiff_stdCuspidalW2 hasCompactSupport_stdCuspidalW2 stdCuspidalW2_nonneg
    (fun _ ht ↦ stdCuspidalW2_ge_one ht) tsupport_stdCuspidalW2_subset_Ioi

/-! ### 4. $L^2$ Norm Bound (`main.tex:1930--1937`) -/

private noncomputable def consThreeMeasurableEquiv : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (@MeasurableEquiv.finTwoArrow ℝ _).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm

private lemma consThreeMeasurableEquiv_apply (p : ℝ × (ℝ × ℝ)) :
    consThreeMeasurableEquiv p = ![p.1, p.2.1, p.2.2] := by ext i; fin_cases i <;> rfl

private lemma measurePreserving_consThree :
    MeasurePreserving consThreeMeasurableEquiv volume volume :=
  ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private lemma integral_indicator_Icc_sq_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ q : ℝ × ℝ, (Set.Icc a b ×ˢ Set.Icc a b).indicator (fun _ ↦ c) q = (b - a) ^ 2 * c := by
  rw [integral_indicator (measurableSet_Icc.prod measurableSet_Icc), setIntegral_const,
    smul_eq_mul, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  ring

private lemma integral_indicator_Icc_mul_inv {R : ℝ} (hR : 1 ≤ R) (c : ℝ) :
    ∫ r : ℝ, (Set.Icc (1 : ℝ) R).indicator (fun r ↦ c * r⁻¹) r = c * Real.log R := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR, intervalIntegral.integral_const_mul,
    integral_inv_of_pos one_pos (by linarith), div_one]

private def cuspidalSuppSet (K₀ c₀ C₀ R : ℝ) : Set ((Fin 3 → ℝ) × ℝ) :=
  {p | p.2 ∈ Set.Icc (1 : ℝ) R ∧ |sumThreeCubes p.1| ≤ K₀ ∧
    ∀ l : Fin 3, c₀ * p.2 ≤ |p.1 l| ∧ |p.1 l| ≤ C₀ * p.2}

private noncomputable def cuspidalSuppInd (K₀ c₀ C₀ R : ℝ) : (Fin 3 → ℝ) × ℝ → ℝ :=
  (cuspidalSuppSet K₀ c₀ C₀ R).indicator fun p ↦ p.2⁻¹

private lemma cuspidalSuppInd_nonneg (K₀ c₀ C₀ R : ℝ) (p : (Fin 3 → ℝ) × ℝ) :
    0 ≤ cuspidalSuppInd K₀ c₀ C₀ R p :=
  Set.indicator_nonneg (s := cuspidalSuppSet K₀ c₀ C₀ R)
    (fun _ hq ↦ inv_nonneg.mpr (lt_of_lt_of_le one_pos hq.1.1).le) p

private lemma isClosed_cuspidalSuppSet (K₀ c₀ C₀ R : ℝ) :
    IsClosed (cuspidalSuppSet K₀ c₀ C₀ R) := by
  rw [show cuspidalSuppSet K₀ c₀ C₀ R = (Set.Icc (1 : ℝ) R).preimage Prod.snd ∩
      {p : (Fin 3 → ℝ) × ℝ | |sumThreeCubes p.1| ≤ K₀} ∩ ⋂ l : Fin 3,
        ({p : (Fin 3 → ℝ) × ℝ | c₀ * p.2 ≤ |p.1 l|} ∩ {p | |p.1 l| ≤ C₀ * p.2}) by
    ext p; simp [cuspidalSuppSet, and_assoc]]
  refine ((isClosed_Icc.preimage continuous_snd).inter (isClosed_le
    (contDiff_sumThreeCubes_real.continuous.comp continuous_fst).abs continuous_const)).inter
    (isClosed_iInter fun l ↦ (isClosed_le (continuous_const.mul continuous_snd)
      ((continuous_apply l).comp continuous_fst).abs).inter (isClosed_le
        ((continuous_apply l).comp continuous_fst).abs (continuous_const.mul continuous_snd)))

private lemma measurable_cuspidalSuppInd (K₀ c₀ C₀ R : ℝ) :
    Measurable (cuspidalSuppInd K₀ c₀ C₀ R) :=
  continuous_snd.measurable.inv.indicator (isClosed_cuspidalSuppSet K₀ c₀ C₀ R).measurableSet

private lemma cuspidalSuppInd_abs_le_one (K₀ c₀ C₀ R : ℝ) (p : (Fin 3 → ℝ) × ℝ) :
    |cuspidalSuppInd K₀ c₀ C₀ R p| ≤ 1 := by
  by_cases hp : p ∈ cuspidalSuppSet K₀ c₀ C₀ R
  · rw [cuspidalSuppInd, Set.indicator_of_mem hp, abs_inv,
      abs_of_pos (lt_of_lt_of_le one_pos hp.1.1)]
    exact inv_le_one_of_one_le₀ hp.1.1
  · simp [cuspidalSuppInd, hp]

private lemma integrable_of_indicator_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Set α} (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) {g : α → ℝ} (hg : Measurable g)
    (M : ℝ) (hsupp : ∀ x, x ∉ S → g x = 0) (hbd : ∀ x ∈ S, |g x| ≤ M) :
    Integrable g μ :=
  ((integrableOn_const (C := M) hμ).integrable_indicator hS).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ S
      · simpa [hx] using hbd x hx
      · simp [hx, hsupp x hx])

private lemma integral_cuspidalSuppSet_slice_le {K₀ c₀ C₀ R r : ℝ}
    (hK₀ : 0 < K₀) (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hr : r ∈ Set.Icc (1 : ℝ) R) :
    ∫ y : Fin 3 → ℝ, cuspidalSuppInd K₀ c₀ C₀ R (y, r) ≤
      (32 * K₀ * C₀ ^ 2 / (3 * c₀ ^ 2)) * r⁻¹ := by
  have hrpos : 0 < r := lt_of_lt_of_le one_pos hr.1
  set Box3 : Set (Fin 3 → ℝ) := Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-(C₀ * r)) (C₀ * r)
  have hBox3_comp : IsCompact Box3 := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hy_int : Integrable (fun y : Fin 3 → ℝ ↦ cuspidalSuppInd K₀ c₀ C₀ R (y, r)) :=
    integrable_of_indicator_bound hBox3_comp.measurableSet hBox3_comp.measure_lt_top.ne
      ((measurable_cuspidalSuppInd K₀ c₀ C₀ R).comp (measurable_id.prodMk measurable_const)) 1
      (fun _ hyB ↦ Set.indicator_of_notMem (s := cuspidalSuppSet K₀ c₀ C₀ R)
        (fun hm ↦ hyB fun l _ ↦ abs_le.mp (hm.2.2 l).2) _)
      fun y _ ↦ cuspidalSuppInd_abs_le_one K₀ c₀ C₀ R (y, r)
  rw [← measurePreserving_consThree.integral_comp' (fun y ↦ cuspidalSuppInd K₀ c₀ C₀ R (y, r))]
  have hp_int : Integrable (fun p : ℝ × (ℝ × ℝ) ↦
      cuspidalSuppInd K₀ c₀ C₀ R (consThreeMeasurableEquiv p, r)) (volume.prod volume) :=
    Measure.volume_eq_prod ℝ (ℝ × ℝ) ▸
      measurePreserving_consThree.integrable_comp_of_integrable hy_int
  rw [Measure.volume_eq_prod, integral_prod_symm _ hp_int]
  simp_rw [consThreeMeasurableEquiv_apply]
  set δ : ℝ := 4 * K₀ / (3 * c₀ ^ 2 * r ^ 2)
  set Box2 : Set (ℝ × ℝ) := Set.Icc (-(C₀ * r)) (C₀ * r) ×ˢ Set.Icc (-(C₀ * r)) (C₀ * r)
  have hBox2_int : Integrable (Box2.indicator fun _ : ℝ × ℝ ↦ (2 * δ) * r⁻¹) :=
    (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ cuspidalSuppInd_nonneg K₀ c₀ C₀ R _)
    hBox2_int (Filter.Eventually.of_forall fun q ↦ ?_)).trans ?_
  · dsimp only
    by_cases hq : q ∈ Box2
    · set c : ℝ := Real.signedCbrt (-(q.1 ^ 3 + q.2 ^ 3))
      set J : Set ℝ := Set.Icc (c - δ) (c + δ)
      have hJ_int : Integrable (J.indicator fun _ : ℝ ↦ r⁻¹) :=
        (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator
          measurableSet_Icc
      refine (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ cuspidalSuppInd_nonneg K₀ c₀ C₀ R _)
        hJ_int (Filter.Eventually.of_forall fun y₀ ↦ ?_)).trans ?_
      · dsimp only [cuspidalSuppInd]
        by_cases hy₀ : (![y₀, q.1, q.2], r) ∈ cuspidalSuppSet K₀ c₀ C₀ R
        · have hid : sumThreeCubes ![y₀, q.1, q.2] = (y₀ - c) * (y₀ ^ 2 + y₀ * c + c ^ 2) := by
            rw [sumThreeCubes_def]
            have hc3 := Real.signedCbrt_pow_three (-(q.1 ^ 3 + q.2 ^ 3))
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.tail_cons, Matrix.head_cons]
            linear_combination hc3
          have hquad : (3 / 4 : ℝ) * (c₀ * r) ^ 2 ≤ y₀ ^ 2 + y₀ * c + c ^ 2 := by
            have hsq : (c₀ * r) ^ 2 ≤ y₀ ^ 2 := by
              rw [← sq_abs y₀]; exact pow_le_pow_left₀ (by positivity) (hy₀.2.2 0).1 2
            nlinarith [sq_nonneg (c + y₀ / 2)]
          have hprod : |y₀ - c| * ((3 / 4 : ℝ) * (c₀ * r) ^ 2) ≤ K₀ :=
            ((mul_le_mul_of_nonneg_left (hquad.trans (le_abs_self _)) (abs_nonneg _)).trans_eq
              (abs_mul _ _).symm).trans (by rw [← hid]; exact hy₀.2.1)
          have habs := abs_le.mp
            (((le_div_iff₀ (by positivity : 0 < (3 / 4 : ℝ) * (c₀ * r) ^ 2)).mpr hprod).trans_eq
              (show K₀ / ((3 / 4 : ℝ) * (c₀ * r) ^ 2) = δ by dsimp only [δ]; ring))
          rw [Set.indicator_of_mem hy₀,
            Set.indicator_of_mem (s := J) ⟨by linarith, by linarith⟩]
        · rw [Set.indicator_of_notMem hy₀]
          exact Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hrpos.le) _
      · rw [Set.indicator_of_mem hq, integral_indicator measurableSet_Icc, setIntegral_const,
          smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith [show 0 ≤ δ by positivity])]
        exact le_of_eq (by ring)
    · have hzero : ∫ y₀ : ℝ, cuspidalSuppInd K₀ c₀ C₀ R (![y₀, q.1, q.2], r) = 0 :=
        integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y₀ ↦ Set.indicator_of_notMem
          (fun hm ↦ hq ⟨abs_le.mp (hm.2.2 1).2, abs_le.mp (hm.2.2 2).2⟩) _)
      rw [hzero, Set.indicator_of_notMem hq]
  · rw [integral_indicator_Icc_sq_const (by linarith [mul_nonneg hC₀ hrpos.le]) ((2 * δ) * r⁻¹)]
    have : c₀ ≠ 0 := hc₀.ne'; have : r ≠ 0 := hrpos.ne'; dsimp only [δ]
    exact le_of_eq (by field_simp; ring)

/-- $L^2$ norm squared bound $\|\nu^\star\|_{L^2(\mathbb{R}^3)}^2 \ll \log R$
(`main.tex:1930--1937`). -/
theorem exists_l2NormSq_cuspidalWeight_le {w₀ w₂ : ℝ → ℝ}
    (hw0_cont : Continuous w₀) (hw0_supp : HasCompactSupport w₀)
    (hw2_cont : Continuous w₂) (hw2_supp : HasCompactSupport w₂)
    (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 2 ≤ R →
      l2NormSq (cuspidalWeight w₀ w₂ R) ≤ C * Real.log R := by
  obtain ⟨M_inf, hM_inf0, hM_inf⟩ :=
    exists_sobolevSupNorm_zero_cuspidalWeight_le hw0_cont hw0_supp hw2_cont hw2_supp hw2_pos
  obtain ⟨K₀, hK₀, htsupp0⟩ := exists_tsupport_w0_subset_Icc hw0_supp
  obtain ⟨c₀, C₀, hc₀, hle, htsupp2⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  have hC₀ : 0 ≤ C₀ := hc₀.le.trans hle
  obtain ⟨Mw0, hMw0⟩ := hw0_supp.exists_bound_of_continuous hw0_cont
  set M0 : ℝ := max Mw0 0; have hM0 : 0 ≤ M0 := le_max_right _ _
  obtain ⟨Mk0, hMk0⟩ :=
    (hasCompactSupport_cuspidalKer hw2_supp hw2_pos).exists_bound_of_continuous
      (continuous_cuspidalKer hw2_cont)
  set Mk : ℝ := max Mk0 0; have hMk : 0 ≤ Mk := le_max_right _ _
  set C_geo : ℝ := 32 * K₀ * C₀ ^ 2 / (3 * c₀ ^ 2)
  refine ⟨M_inf * (M0 * Mk * C_geo), by positivity, fun {R} hR ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hν_cont := continuous_cuspidalWeight hw0_cont hw2_cont R
  have hν_supp := hasCompactSupport_cuspidalWeight w₀ hw2_supp hw2_pos R
  have hstep1 : l2NormSq (cuspidalWeight w₀ w₂ R) ≤
      M_inf * ∫ y : Fin 3 → ℝ, |cuspidalWeight w₀ w₂ R y| := by
    rw [l2NormSq_def, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hν_cont.integrable_of_hasCompactSupport hν_supp).norm.const_mul M_inf)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [← sq_abs (cuspidalWeight w₀ w₂ R y), sq]
    exact mul_le_mul_of_nonneg_right
      ((abs_apply_le_sobolevSupNorm_zero hν_cont hν_supp y).trans (hM_inf hR)) (abs_nonneg _)
  set G := cuspidalSuppInd K₀ c₀ C₀ R
  set K_box : Set ((Fin 3 → ℝ) × ℝ) :=
    (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (-(C₀ * R)) (C₀ * R)) ×ˢ Set.Icc (1 : ℝ) R
  have hK_comp : IsCompact K_box := (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
  have hG_int : Integrable G (volume.prod volume) := integrable_of_indicator_bound
    hK_comp.measurableSet (Measure.volume_eq_prod (Fin 3 → ℝ) ℝ ▸ hK_comp.measure_lt_top.ne)
    (measurable_cuspidalSuppInd K₀ c₀ C₀ R) 1
    (fun _ hpB ↦ Set.indicator_of_notMem (s := cuspidalSuppSet K₀ c₀ C₀ R)
      (fun hm ↦ hpB ⟨fun l _ ↦ abs_le.mp ((hm.2.2 l).2.trans
        (mul_le_mul_of_nonneg_left hm.1.2 hC₀)), hm.1⟩) _)
    fun p _ ↦ cuspidalSuppInd_abs_le_one K₀ c₀ C₀ R p
  have hstep2 : ∫ y : Fin 3 → ℝ, |cuspidalWeight w₀ w₂ R y| ≤
      (M0 * Mk) * ∫ y : Fin 3 → ℝ, ∫ r : ℝ, G (y, r) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hG_int.integral_prod_left.const_mul (M0 * Mk)) (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [cuspidalWeight_eq_mul_scaleInt, abs_mul]
    by_cases hsum : |sumThreeCubes y| ≤ K₀
    · have hsc_le : |cuspidalScaleInt w₂ R y| ≤ Mk * ∫ r : ℝ, G (y, r) := by
        rw [cuspidalScaleInt, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hint_G : Integrable (fun r : ℝ ↦ G (y, r)) := integrable_of_indicator_bound
          measurableSet_Icc isCompact_Icc.measure_lt_top.ne
          ((measurable_cuspidalSuppInd K₀ c₀ C₀ R).comp (measurable_const.prodMk measurable_id)) 1
          (fun _ hrI ↦
            Set.indicator_of_notMem (s := cuspidalSuppSet K₀ c₀ C₀ R) (fun hm ↦ hrI hm.1) _)
          fun r _ ↦ cuspidalSuppInd_abs_le_one K₀ c₀ C₀ R (y, r)
        rw [← integral_const_mul, ← integral_indicator measurableSet_Icc]
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
            Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
          (hint_G.const_mul Mk) (Filter.Eventually.of_forall fun r ↦ ?_)
        dsimp only
        by_cases hr : r ∈ Set.Icc (1 : ℝ) R
        · have hrpos : 0 < r := lt_of_lt_of_le one_pos hr.1
          rw [Set.indicator_of_mem hr]
          by_cases hker : r⁻¹ • y ∈ tsupport (cuspidalKer w₂)
          · have hsupp_yr : (y, r) ∈ cuspidalSuppSet K₀ c₀ C₀ R := ⟨hr, hsum, fun l ↦ by
              have hl := tsupport_cuspidalKer_coord_subset htsupp2 l hker
              have hyl : |(r⁻¹ • y) l| = |y l| / r := by
                change |r⁻¹ * y l| = |y l| / r
                rw [abs_mul, abs_inv, abs_of_pos hrpos, inv_mul_eq_div]
              rw [hyl] at hl; exact ⟨(le_div_iff₀ hrpos).mp hl.1, (div_le_iff₀ hrpos).mp hl.2⟩⟩
            dsimp only [G, cuspidalSuppInd]
            rw [Set.indicator_of_mem hsupp_yr, Real.norm_eq_abs, abs_mul, abs_inv,
              abs_of_pos hrpos, mul_comm Mk r⁻¹]
            exact mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs _ ▸ hMk0 _).trans (le_max_left _ _)) (by positivity)
          · rw [image_eq_zero_of_notMem_tsupport hker, mul_zero, norm_zero]
            exact mul_nonneg hMk (cuspidalSuppInd_nonneg K₀ c₀ C₀ R _)
        · rw [Set.indicator_of_notMem hr]
          exact mul_nonneg hMk (cuspidalSuppInd_nonneg K₀ c₀ C₀ R _)
      exact (mul_le_mul ((Real.norm_eq_abs _ ▸ hMw0 _).trans (le_max_left _ _))
        hsc_le (abs_nonneg _) hM0).trans_eq (by ring)
    · rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hsum (abs_le.mpr (htsupp0 hm)),
        abs_zero, zero_mul]
      exact mul_nonneg (mul_nonneg hM0 hMk)
        (integral_nonneg fun _ ↦ cuspidalSuppInd_nonneg K₀ c₀ C₀ R _)
  have hstep3 : ∫ y : Fin 3 → ℝ, ∫ r : ℝ, G (y, r) ≤ C_geo * Real.log R := by
    rw [(integral_prod G hG_int).symm.trans (integral_prod_symm G hG_int),
      ← integral_indicator_Icc_mul_inv hR1 C_geo]
    have hdom_r : Integrable ((Set.Icc (1 : ℝ) R).indicator fun r : ℝ ↦ C_geo * r⁻¹) :=
      (continuousOn_const.mul
        (continuousOn_inv_Icc one_pos)).integrableOn_Icc.integrable_indicator measurableSet_Icc
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
        integral_nonneg fun _ ↦ cuspidalSuppInd_nonneg K₀ c₀ C₀ R _)
      hdom_r (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    by_cases hr : r ∈ Set.Icc (1 : ℝ) R
    · rw [Set.indicator_of_mem hr]; exact integral_cuspidalSuppSet_slice_le hK₀ hc₀ hC₀ hr
    · dsimp only [G, cuspidalSuppInd]
      rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun _ ↦
          Set.indicator_of_notMem (s := cuspidalSuppSet K₀ c₀ C₀ R) (fun hm ↦ hr hm.1) _),
        Set.indicator_of_notMem hr]
  exact hstep1.trans ((mul_le_mul_of_nonneg_left (hstep2.trans
    (mul_le_mul_of_nonneg_left hstep3 (mul_nonneg hM0 hMk))) hM_inf0).trans_eq (by ring))

/-! ### 5. Fiber Real-Density Lower Bound (Lemma 4.1, `main.tex:1940--2008`) -/

/-- Fiber real-density lower bound $\sigma_{\infty, a, \nu^\star}(X) \gg \log R$
for $|a| \le X^3$, $X > 0$, $R \ge 2$ (`LEM:log-growth-of-real-densities-for-constructed-nu^star`,
`main.tex:1940--2008`). -/
theorem exists_mul_log_le_fiberRealDensity_cuspidalWeight {w₀ w₂ : ℝ → ℝ}
    (hw0_cont : Continuous w₀) (hw0_ge : ∀ t ∈ Set.Icc (-2 : ℝ) 2, 1 ≤ w₀ t)
    (hw2_cont : Continuous w₂) (hw2_supp : HasCompactSupport w₂)
    (hw2_nn : ∀ t, 0 ≤ w₂ t) (hw2_ge : ∀ t ∈ Set.Icc (1 : ℝ) 10, 1 ≤ w₂ t)
    (hw2_pos : tsupport w₂ ⊆ Set.Ioi (0 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {R : ℝ}, 2 ≤ R → ∀ {X : ℝ}, 0 < X → ∀ {a : ℝ}, |a| ≤ X ^ 3 →
      c * Real.log R ≤ fiberRealDensity a (cuspidalWeight w₀ w₂ R) X := by
  refine ⟨(0.01 : ℝ) ^ 2 / 108, by norm_num, fun {R} hR {X} hX {a} ha ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨c₀, _, hc₀, _, htsupp2⟩ := exists_tsupport_w2_subset_Icc hw2_supp hw2_pos
  have hν_cont := continuous_cuspidalWeight hw0_cont hw2_cont R
  have hν_supp := hasCompactSupport_cuspidalWeight w₀ hw2_supp hw2_pos R
  rw [fiberRealDensity_eq_surface_integral hν_cont hν_supp hc₀
    (fun y hy ↦ ((tsupport_cuspidalWeight_bounds hc₀ htsupp2 hy).2.1 0).1) a hX]
  set t : ℝ := a / X ^ 3
  have ht_abs : |t| ≤ 1 := by
    rw [abs_div, abs_of_pos (pow_pos hX 3)]; exact (div_le_one (pow_pos hX 3)).mpr ha
  have hw0_t : 1 ≤ w₀ t :=
    hw0_ge t ⟨by linarith [(abs_le.mp ht_abs).1], by linarith [(abs_le.mp ht_abs).2]⟩
  set y0 : ℝ × ℝ → ℝ := fun y ↦ Real.signedCbrt (t - y.1 ^ 3 - y.2 ^ 3)
  set P : Set ((ℝ × ℝ) × ℝ) := {p | p.2 ∈ Set.Icc (1 : ℝ) R ∧
    p.1.1 ∈ Set.Icc (3.99 * p.2) (4 * p.2) ∧ p.1.2 ∈ Set.Icc (3.99 * p.2) (4 * p.2)}
  have hP_closed : IsClosed P := by
    have hc : ∀ f : (ℝ × ℝ) × ℝ → ℝ, Continuous f →
        IsClosed {p | f p ∈ Set.Icc (3.99 * p.2) (4 * p.2)} := fun f hf ↦
      (isClosed_le (continuous_const.mul continuous_snd) hf).inter
        (isClosed_le hf (continuous_const.mul continuous_snd))
    exact (isClosed_Icc.preimage continuous_snd).inter ((hc _ (continuous_fst.comp
      continuous_fst)).inter (hc _ (continuous_snd.comp continuous_fst)))
  set H : (ℝ × ℝ) × ℝ → ℝ := P.indicator fun p ↦ (108 * p.2 ^ 3)⁻¹
  have hH_nn : ∀ p, 0 ≤ H p := Set.indicator_nonneg (s := P) fun _ hp ↦
    inv_nonneg.mpr (by have := lt_of_lt_of_le one_pos hp.1.1; positivity)
  have hH_meas : Measurable H :=
    (continuous_const.mul (continuous_snd.pow 3)).measurable.inv.indicator hP_closed.measurableSet
  have hH_le1 : ∀ p, |H p| ≤ 1 := fun p ↦ by
    dsimp only [H]
    by_cases hp : p ∈ P
    · have hp_pos : 0 < p.2 := lt_of_lt_of_le one_pos hp.1.1
      rw [Set.indicator_of_mem hp, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith [one_le_pow₀ hp.1.1 (n := 3)])
    · rw [Set.indicator_of_notMem hp, abs_zero]; exact zero_le_one
  set K_box : Set ((ℝ × ℝ) × ℝ) :=
    (Set.Icc (0 : ℝ) (4 * R) ×ˢ Set.Icc (0 : ℝ) (4 * R)) ×ˢ Set.Icc (1 : ℝ) R
  have hK_comp : IsCompact K_box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hH_int : Integrable H (volume.prod volume) := integrable_of_indicator_bound
    hK_comp.measurableSet (Measure.volume_eq_prod (ℝ × ℝ) ℝ ▸ hK_comp.measure_lt_top.ne) hH_meas 1
    (fun _ hpB ↦ Set.indicator_of_notMem (s := P) (fun hp ↦ hpB
      ⟨⟨⟨by nlinarith [hp.1.1, hp.2.1.1], by nlinarith [hp.1.2, hp.2.1.2]⟩,
        ⟨by nlinarith [hp.1.1, hp.2.2.1], by nlinarith [hp.1.2, hp.2.2.2]⟩⟩, hp.1⟩) _)
    fun p _ ↦ hH_le1 p
  have hsurf_int : Integrable (fun y : ℝ × ℝ ↦
      cuspidalWeight w₀ w₂ R ![y0 y, y.1, y.2] * |3 * y0 y ^ 2|⁻¹) := by
    obtain ⟨R₀, hR₀⟩ := hν_supp.isBounded.subset_closedBall (0 : Fin 3 → ℝ)
    set Rb : ℝ := max R₀ 0
    set Mb : ℝ := sobolevSupNorm 0 (cuspidalWeight w₀ w₂ R) * (3 * c₀ ^ 2)⁻¹
    have hy0_cont : Continuous y0 := Real.continuous_signedCbrt.comp
      ((continuous_const.sub (continuous_fst.pow 3)).sub (continuous_snd.pow 3))
    have hvec : Continuous (fun y : ℝ × ℝ ↦ (![y0 y, y.1, y.2] : Fin 3 → ℝ)) :=
      continuous_pi fun i ↦ by fin_cases i; exacts [hy0_cont, continuous_fst, continuous_snd]
    have hbd_box : ∀ {y : ℝ × ℝ}, cuspidalWeight w₀ w₂ R ![y0 y, y.1, y.2] ≠ 0 →
        y ∈ (Set.Icc (-Rb) Rb ×ˢ Set.Icc (-Rb) Rb) ∧ c₀ ≤ |y0 y| := fun {y} h0 ↦ by
      have hmem := subset_tsupport _ (Function.mem_support.mpr h0)
      have hnorm : ‖(![y0 y, y.1, y.2] : Fin 3 → ℝ)‖ ≤ Rb :=
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem :
          ‖(![y0 y, y.1, y.2] : Fin 3 → ℝ)‖ ≤ R₀).trans (le_max_left _ _)
      have hbd : ∀ i : Fin 3, |(![y0 y, y.1, y.2] : Fin 3 → ℝ) i| ≤ Rb := fun i ↦
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (![y0 y, y.1, y.2] : Fin 3 → ℝ) i).trans hnorm
      exact ⟨⟨abs_le.mp (hbd 1), abs_le.mp (hbd 2)⟩,
        ((tsupport_cuspidalWeight_bounds hc₀ htsupp2 hmem).2.1 0).1⟩
    refine integrable_of_indicator_bound (measurableSet_Icc.prod measurableSet_Icc)
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne ((hν_cont.comp hvec).measurable.mul
        (continuous_const.mul (hy0_cont.pow 2)).abs.measurable.inv) Mb (fun y hyB ↦ by
          by_cases h0 : cuspidalWeight w₀ w₂ R ![y0 y, y.1, y.2] = 0
          · rw [h0, zero_mul]
          · exact False.elim (hyB (hbd_box h0).1))
      fun y _ ↦ by
        by_cases h0 : cuspidalWeight w₀ w₂ R ![y0 y, y.1, y.2] = 0
        · rw [h0, zero_mul, abs_zero]
          exact mul_nonneg (sobolevSupNorm_nonneg 0 _) (by positivity)
        · rw [abs_mul, abs_inv, abs_abs]
          have hc0_sq : 3 * c₀ ^ 2 ≤ |3 * y0 y ^ 2| := by
            rw [abs_of_nonneg (by positivity), ← sq_abs (y0 y)]
            nlinarith [pow_le_pow_left₀ hc₀.le (hbd_box h0).2 2]
          exact mul_le_mul (abs_apply_le_sobolevSupNorm_zero hν_cont hν_supp _)
            (inv_anti₀ (by positivity) hc0_sq) (by positivity) (sobolevSupNorm_nonneg 0 _)
  have hlog_eq : ((0.01 : ℝ) ^ 2 / 108) * Real.log R = ∫ y : ℝ × ℝ, ∫ r : ℝ, H (y, r) := by
    rw [(integral_prod H hH_int).symm.trans (integral_prod_symm H hH_int)]
    have hr_slice : ∀ r : ℝ, ∫ y : ℝ × ℝ, H (y, r) =
        (Set.Icc (1 : ℝ) R).indicator (fun r ↦ ((0.01 : ℝ) ^ 2 / 108) * r⁻¹) r := fun r ↦ by
      by_cases hr : r ∈ Set.Icc (1 : ℝ) R
      · have hrpos : 0 < r := lt_of_lt_of_le one_pos hr.1
        have hHeq : (fun y : ℝ × ℝ ↦ H (y, r)) =
            (Set.Icc (3.99 * r) (4 * r) ×ˢ Set.Icc (3.99 * r) (4 * r)).indicator
              (fun _ ↦ (108 * r ^ 3)⁻¹) := by
          ext y
          simp only [H, Set.indicator_apply, Set.mem_prod, P, Set.mem_ofPred_eq, hr, true_and]
        rw [hHeq, integral_indicator_Icc_sq_const (by linarith : 3.99 * r ≤ 4 * r),
          Set.indicator_of_mem hr]
        have : r ≠ 0 := hrpos.ne'; field_simp; ring
      · rw [integral_eq_zero_of_ae (Filter.Eventually.of_forall fun _ ↦
          Set.indicator_of_notMem (s := P) (fun h ↦ hr h.1) _), Set.indicator_of_notMem hr]
    simp_rw [hr_slice]; rw [integral_indicator_Icc_mul_inv hR1]
  rw [hlog_eq]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ hH_nn _) hsurf_int
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; set u : Fin 3 → ℝ := ![y0 y, y.1, y.2]
  have hsum_u : sumThreeCubes u = t := by
    simp only [sumThreeCubes_def, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, y0]
    rw [Real.signedCbrt_pow_three]; ring
  have hsc_int : IntegrableOn (fun r : ℝ ↦ (r⁻¹ * cuspidalKer w₂ (r⁻¹ • u)) * |3 * y0 y ^ 2|⁻¹)
      (Set.Icc (1 : ℝ) R) :=
    (((continuousOn_inv_Icc one_pos).mul ((continuous_cuspidalKer hw2_cont).comp_continuousOn
      ((continuousOn_inv_Icc one_pos).smul continuousOn_const))).mul
        continuousOn_const).integrableOn_Icc
  have hH_slice : ∫ r : ℝ, H (y, r) ≤
      ∫ r in Set.Icc (1 : ℝ) R, (r⁻¹ * cuspidalKer w₂ (r⁻¹ • u)) * |3 * y0 y ^ 2|⁻¹ := by
    have hH_eq_icc : ∫ r : ℝ, H (y, r) = ∫ r in Set.Icc (1 : ℝ) R, H (y, r) := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext r; by_cases hr : r ∈ Set.Icc (1 : ℝ) R
      · rw [Set.indicator_of_mem hr]
      · rw [Set.indicator_of_notMem hr]
        exact Set.indicator_of_notMem (s := P) (fun hm ↦ hr hm.1) _
    have hH_int_r : IntegrableOn (fun r : ℝ ↦ H (y, r)) (Set.Icc (1 : ℝ) R) :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := (1 : ℝ))).mono'
        (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ ↦ by
          rw [Real.norm_eq_abs]; exact hH_le1 _)
    rw [hH_eq_icc]
    refine setIntegral_mono_on hH_int_r hsc_int measurableSet_Icc fun r hr ↦ ?_
    have hrpos : 0 < r := lt_of_lt_of_le one_pos hr.1; dsimp only [H]
    by_cases hp : (y, r) ∈ P
    · have hy1 : y.1 ∈ Set.Icc (3.99 * r) (4 * r) := hp.2.1
      have hy2 : y.2 ∈ Set.Icc (3.99 * r) (4 * r) := hp.2.2
      have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr.1
      have hy0_lo : -6 * r ≤ y0 y := by
        rw [← Real.signedCbrt_cube (-6 * r)]; refine Real.signedCbrt_le_signedCbrt_iff.mpr ?_
        have h13 := pow_le_pow_left₀ (by linarith [hy1.1]) hy1.2 3
        have h23 := pow_le_pow_left₀ (by linarith [hy2.1]) hy2.2 3
        nlinarith [(abs_le.mp ht_abs).1]
      have hy0_hi : y0 y ≤ -5 * r := by
        rw [← Real.signedCbrt_cube (-5 * r)]; refine Real.signedCbrt_le_signedCbrt_iff.mpr ?_
        have h13 := pow_le_pow_left₀ (by linarith) hy1.1 3
        have h23 := pow_le_pow_left₀ (by linarith) hy2.1 3
        nlinarith [(abs_le.mp ht_abs).2]
      have hker1 : 1 ≤ cuspidalKer w₂ (r⁻¹ • u) := one_le_cuspidalKer_of_bounds hw2_ge hrpos
        ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
        ⟨by dsimp [u]; linarith [hy1.1], by dsimp [u]; linarith [hy1.2]⟩
        ⟨by dsimp [u]; linarith [hy2.1], by dsimp [u]; linarith [hy2.2]⟩
        ⟨by dsimp [u]; linarith [hy1.1], by dsimp [u]; linarith [hy1.2]⟩
        ⟨by dsimp [u]; linarith [hy2.1], by dsimp [u]; linarith [hy2.2]⟩
        ⟨by dsimp [u]; linarith [hy1.1, hy2.1], by dsimp [u]; linarith [hy1.2, hy2.2]⟩
      have hjac_le : |3 * y0 y ^ 2| ≤ 108 * r ^ 2 := by
        rw [abs_of_nonneg (by positivity), ← sq_abs (y0 y), abs_of_nonpos (by linarith)]
        nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ -y0 y) (by linarith : -y0 y ≤ 6 * r) 2]
      have hjac_pos : 0 < |3 * y0 y ^ 2| := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_pos (by norm_num) (sq_pos_of_neg (by linarith))
      rw [Set.indicator_of_mem hp, show (108 * r ^ 3)⁻¹ = r⁻¹ * (108 * r ^ 2)⁻¹ by ring]
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hker1)
        (by positivity)).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hjac_pos hjac_le)
          (mul_nonneg (by positivity) (cuspidalKer_nonneg hw2_nn _)))
    · rw [Set.indicator_of_notMem hp]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hrpos.le) (cuspidalKer_nonneg hw2_nn _))
        (by positivity)
  have hsc_nn : 0 ≤ cuspidalScaleInt w₂ R u := setIntegral_nonneg measurableSet_Icc fun r hr ↦
    mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le one_pos hr.1).le) (cuspidalKer_nonneg hw2_nn _)
  refine hH_slice.trans ((integral_mul_const _ _).le.trans ?_)
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hsc_nn hw0_t)
    (by positivity)).trans_eq (by rw [cuspidalWeight_eq_mul_scaleInt, hsum_u])

end Papers.arxiv_2304_08674
