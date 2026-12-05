module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Cirilo Alvarez, Nilton Rojas,
   "Statistical Hypothesis Testing for Information Value (IV)", arXiv:2309.13183,
   https://arxiv.org/abs/2309.13183. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.MultivariateSalicru
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2309_13183.Defs
public import Papers.arxiv_2309_13183.PlugInVarianceAndSimplex
public import Papers.arxiv_2309_13183.NullChiSquaredTest

import Mathlib.Topology.ContinuousMap.Bounded.Basic
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import Papers.arxiv_2309_13183.AsymptoticNormality
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.ChiSquared.Quantile
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Null Degeneracy of the Paper Plug-in Variance and Unstudentized Normal Approximation

This module formalizes the first part of the null-hypothesis disproof of Corollary 1 in
`sample.tex` (lines 202–217): under $H_0 : \mathbf{p} = \mathbf{q}$,
the scaled plug-in variance `(n * m / (n + m)) * streamPlugInSigmaHat n m` converges in
distribution to `2 * W` (`W ~ chiSquaredMeasure (r - 1)`), so `streamPlugInSigmaHat n m → 0` in
probability and `√(nm/(n+m)) * streamJeffreysDiv n m` collapses in probability and distribution to
`Measure.dirac 0`, ruling out any non-degenerate Gaussian limit. The studentized statistic disproof,
`\eqref{RC}` asymptotic rejection probabilities, and Section 3 simulation contrast continue in
`Papers.arxiv_2309_13183.StudentizedNullAndSection3`.

## Main declarations

* `Papers.arxiv_2309_13183.plugInPaperV1Contrast`,
  `Papers.arxiv_2309_13183.plugInPaperV1Contrast_quad_error`: truncated-simplex parametrization
  of `plugInPaperV1` and its second-order Taylor expansion `2 * mahalanobisForm` around `(p, p)`.
* `Papers.arxiv_2309_13183.scaled_streamPlugInSigmaHat_tendstoInDistribution_two_mul_chiSquared`:
  under $H_0 : \mathbf{p} = \mathbf{q}$, `(n * m / (n + m)) * streamPlugInSigmaHat n m ω.1 ω.2`
  converges in distribution to `2 * W` where `W ~ chiSquaredMeasure (r - 1)`.
* `Papers.arxiv_2309_13183.streamPlugInSigmaHat_tendsto_prob_zero`: under $H_0$,
  `streamPlugInSigmaHat n m → 0` in probability.
* `Papers.arxiv_2309_13183.null_sqrt_streamJeffreysDiv_tendsto_prob_zero`,
  `Papers.arxiv_2309_13183.null_sqrt_streamJeffreysDiv_tendstoInDistribution_dirac_zero`,
  `null_sqrt_streamJeffreysDiv_not_tendstoInDistribution_nondegenerate_gaussian`:
  the Corollary 1 statistic `\sqrt{nm/(n+m)} J(\hat{p}_n, \hat{q}_m)` collapses in probability and
  distribution to `0` (`Measure.dirac 0`) and cannot converge to any non-degenerate Gaussian.

## Source correspondence

* `sample.tex` lines 202–217 (Corollary 1 and `\eqref{RC}`).

## Formalization Notes

* Corollary 1 in `sample.tex` (`arXiv:2309.13183`, lines 202–217): under
  $H_0 : \mathbf{p} = \mathbf{q}$ both `plugInPaperV1` and `plugInPaperV2` vanish identically,
  `\sqrt{nm/(n+m)} J(\hat{p}_n, \hat{q}_m)` collapses in probability to `0`, and
  `(nm/(n+m)) \hat{\Sigma}_{n,m}` converges in distribution to `2 \chi^2_{r-1}`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2309_13183

section NullDegeneracyDisproofs

private lemma plugInPaperV1_simplexContrast_eq_var_add_chi2 {r : ℕ}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin (r - 1))} (hr : 1 ≤ r)
    (hθ₁_pos : ∀ j : Fin r, 0 < embedSimplexVec θ₁ j) :
    let u := embedSimplexVec θ₁
    let v := embedSimplexVec θ₂
    (∑ j : Fin r, u j * (1 - u j) * ((1 + Real.log (u j / v j)) ^ 2 + (v j / u j) ^ 2)) -
      2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
        (u ij.1 * u ij.2 * (1 + Real.log (u ij.1 / v ij.1)) *
          (1 + Real.log (u ij.2 / v ij.2)) + v ij.1 * v ij.2) =
      (∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
        (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2) +
      ∑ j : Fin r, (v j - u j) ^ 2 / u j := by
  intro u v
  let a : Fin r → ℝ := fun j ↦ 1 + Real.log (u j / v j)
  let f : Fin r → Fin r → ℝ := fun i j ↦ u i * u j * a i * a j + v i * v j
  have hu_sum : ∑ j : Fin r, u j = 1 := sum_embedSimplexVec hr θ₁
  have hv_sum : ∑ j : Fin r, v j = 1 := sum_embedSimplexVec hr θ₂
  have hu_ne : ∀ j, u j ≠ 0 := fun j ↦ (hθ₁_pos j).ne'
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r × Fin r))
    (fun ij ↦ ij.1 = ij.2) (fun ij ↦ f ij.1 ij.2)).symm
  have hpart2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun ij : Fin r × Fin r ↦ ¬ij.1 = ij.2)
    (fun ij ↦ ij.1 < ij.2) (fun ij ↦ f ij.1 ij.2)).symm
  have hflt1 : (Finset.univ.filter fun ij : Fin r × Fin r ↦ ¬ij.1 = ij.2).filter
      (fun ij ↦ ij.1 < ij.2) = Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2) := by
    ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  have hflt2 : (Finset.univ.filter fun ij : Fin r × Fin r ↦ ¬ij.1 = ij.2).filter
      (fun ij ↦ ¬ij.1 < ij.2) = Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.2 < ij.1) := by
    ext ij; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hnlt⟩ ↦ lt_of_le_of_ne (not_lt.mp hnlt) (Ne.symm hne),
      fun h ↦ ⟨h.ne', not_lt.mpr h.le⟩⟩
  have hdiag_bij : ∑ j : Fin r, f j j =
      (Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 = ij.2)).sum
        (fun ij ↦ f ij.1 ij.2) := by
    refine Finset.sum_nbij (fun j : Fin r ↦ (j, j)) (fun j _ ↦ by simp)
      (fun a _ b _ h ↦ (Prod.mk.inj h).1) (fun ij hij ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact ⟨ij.1, Finset.mem_coe.mpr (Finset.mem_univ _), Prod.ext rfl hij⟩
  have hswap : (Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.2 < ij.1)).sum
      (fun ij ↦ f ij.1 ij.2) =
      (Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2)).sum (fun ij ↦ f ij.1 ij.2) := by
    refine Finset.sum_nbij Prod.swap (fun ij hij ↦ by simpa [Finset.mem_filter] using hij)
      (fun a _ b _ h ↦ Prod.swap_injective h)
      (fun ij hij ↦ ⟨ij.swap, by simpa [Finset.mem_filter] using hij, Prod.swap_swap ij⟩)
      (fun ij _ ↦ by dsimp [f]; ring)
  have hprod : ∑ i : Fin r, ∑ j : Fin r, f i j =
      (∑ j : Fin r, f j j) +
        2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2), f ij.1 ij.2 := by
    rw [← Fintype.sum_prod_type', hpart, hpart2, hflt1, hflt2, hdiag_bij, hswap]; ring
  have hsum_f : ∑ i : Fin r, ∑ j : Fin r, f i j = (∑ j : Fin r, u j * a j) ^ 2 + 1 := by
    rw [← one_pow 2, ← hv_sum]; simp only [f, Finset.sum_add_distrib, sq, Finset.sum_mul]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  have hdiag : ∑ j : Fin r, u j * (1 - u j) * (a j ^ 2 + (v j / u j) ^ 2) +
      ∑ j : Fin r, (u j * u j * a j * a j + v j * v j) =
      ∑ j : Fin r, u j * a j ^ 2 + ∑ j : Fin r, v j ^ 2 / u j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by have hj := hu_ne j; field_simp [hj]; ring
  have hlog : ∑ j : Fin r, u j * a j ^ 2 - (∑ j : Fin r, u j * a j) ^ 2 =
      ∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
        (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 := by
    have ha1 : ∑ j : Fin r, u j * a j ^ 2 = 1 + 2 * ∑ j : Fin r, u j * Real.log (u j / v j) +
        ∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 := by
      simp_rw [show ∀ j, u j * a j ^ 2 = u j + 2 * (u j * Real.log (u j / v j)) +
        u j * (Real.log (u j / v j)) ^ 2 from fun j ↦ by dsimp [a]; ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, hu_sum]
    have ha2 : ∑ j : Fin r, u j * a j = 1 + ∑ j : Fin r, u j * Real.log (u j / v j) := by
      simp_rw [show ∀ j, u j * a j = u j + u j * Real.log (u j / v j) from
        fun j ↦ by dsimp [a]; ring, Finset.sum_add_distrib, hu_sum]
    rw [ha1, ha2]; ring
  have hchi : ∑ j : Fin r, v j ^ 2 / u j - 1 = ∑ j : Fin r, (v j - u j) ^ 2 / u j := by
    simp_rw [show ∀ j, (v j - u j) ^ 2 / u j = v j ^ 2 / u j - 2 * v j + u j from
      fun j ↦ by have hj := hu_ne j; field_simp [hj]; ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hv_sum, hu_sum]
    ring
  have h2lt : 2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2), f ij.1 ij.2 =
      (∑ j : Fin r, u j * a j) ^ 2 + 1 -
        ∑ j : Fin r, (u j * u j * a j * a j + v j * v j) := by linarith [hprod, hsum_f]
  linarith [h2lt, hdiag, hlog, hchi]

/-- Truncated-simplex parametrization of the paper's plug-in variance term `plugInPaperV1`. -/
noncomputable def plugInPaperV1Contrast {r : ℕ}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin (r - 1))) : ℝ :=
  (∑ j : Fin r, embedSimplexVec θ₁ j * (1 - embedSimplexVec θ₁ j) *
    ((1 + Real.log (embedSimplexVec θ₁ j / embedSimplexVec θ₂ j)) ^ 2 +
      (embedSimplexVec θ₂ j / embedSimplexVec θ₁ j) ^ 2)) -
  2 * ∑ ij ∈ Finset.univ.filter (fun ij : Fin r × Fin r ↦ ij.1 < ij.2),
    (embedSimplexVec θ₁ ij.1 * embedSimplexVec θ₁ ij.2 *
      (1 + Real.log (embedSimplexVec θ₁ ij.1 / embedSimplexVec θ₂ ij.1)) *
      (1 + Real.log (embedSimplexVec θ₁ ij.2 / embedSimplexVec θ₂ ij.2)) +
      embedSimplexVec θ₂ ij.1 * embedSimplexVec θ₂ ij.2)

/-- Evaluation of `plugInPaperV1Contrast` on embedded `streamSimplex` estimates. -/
theorem plugInPaperV1Contrast_streamSimplex {r : ℕ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (x y : ℕ → Fin r) :
    plugInPaperV1Contrast (dropLastSimplex (streamSimplex n hn x))
        (dropLastSimplex (streamSimplex m hm y)) =
      plugInPaperV1 (streamSimplex n hn x) (streamSimplex m hm y) := by
  simp only [plugInPaperV1Contrast, plugInPaperV1_def, embedSimplexVec_dropLastSimplex]

/-- Vanishing of `plugInPaperV1Contrast` along the diagonal on positive simplices. -/
theorem plugInPaperV1Contrast_self {r : ℕ} (hr : 1 ≤ r)
    {θ : EuclideanSpace ℝ (Fin (r - 1))} (hθ : ∀ j : Fin r, 0 < embedSimplexVec θ j) :
    plugInPaperV1Contrast θ θ = 0 := by
  have hid := plugInPaperV1_simplexContrast_eq_var_add_chi2 hr hθ (θ₂ := θ)
  change plugInPaperV1Contrast θ θ = _ at hid
  rw [hid]
  have h1 : ∀ j : Fin r,
      embedSimplexVec θ j * (Real.log (embedSimplexVec θ j / embedSimplexVec θ j)) ^ 2 = 0 :=
    fun j ↦ by simp [(hθ j).ne']
  have h2 : ∀ j : Fin r,
      embedSimplexVec θ j * Real.log (embedSimplexVec θ j / embedSimplexVec θ j) = 0 :=
    fun j ↦ by simp [(hθ j).ne']
  have h3 : ∀ j : Fin r,
      (embedSimplexVec θ j - embedSimplexVec θ j) ^ 2 / embedSimplexVec θ j = 0 :=
    fun j ↦ by simp
  simp_rw [h1, h2, h3, Finset.sum_const_zero]; ring

/-- Second-order Taylor expansion of `plugInPaperV1Contrast` around `(p, p)` matches
`2 * mahalanobisForm (multinomialTruncCov p)`. -/
theorem plugInPaperV1Contrast_quad_error {r : ℕ} (p : Convexity.StdSimplex ℝ≥0 (Fin r))
    (hp : IsPositiveSimplex p) :
    Tendsto (fun uv : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      (plugInPaperV1Contrast uv.1 uv.2 -
        2 * mahalanobisForm (multinomialTruncCov p) (uv.1 - uv.2)) / ‖uv.1 - uv.2‖ ^ 2)
      (𝓝 (dropLastSimplex p, dropLastSimplex p) ⊓ 𝓟 {uv | uv.1 ≠ uv.2}) (𝓝 0) := by
  have hr : 1 ≤ r := stdSimplex_one_le p
  let θ₀ := dropLastSimplex p
  have hpos_j : ∀ j : Fin r, ∀ᶠ uv : EuclideanSpace ℝ (Fin (r - 1)) ×
      EuclideanSpace ℝ (Fin (r - 1)) in 𝓝 (θ₀, θ₀),
      (p.weights j : ℝ) / 2 ≤ embedSimplexVec uv.1 j ∧
      (p.weights j : ℝ) / 2 ≤ embedSimplexVec uv.2 j ∧
      embedSimplexVec uv.1 j ≤ 2 := fun j ↦ by
    have hpj : 0 < (p.weights j : ℝ) := hp j
    have hp_le : (p.weights j : ℝ) ≤ 1 := by
      have := Finset.single_le_sum (fun (i : Fin r) _ ↦ NNReal.coe_nonneg (p.weights i))
        (Finset.mem_univ j)
      simp only [show ∑ i : Fin r, (p.weights i : ℝ) = 1 from by exact_mod_cast p.total_of_fintype]
        at this
      exact this
    have hc1 : ContinuousAt (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
        EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec uv.1 j) (θ₀, θ₀) :=
      ((continuous_embedSimplexVec j).comp continuous_fst).continuousAt
    have hc2 : ContinuousAt (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
        EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec uv.2 j) (θ₀, θ₀) :=
      ((continuous_embedSimplexVec j).comp continuous_snd).continuousAt
    have he1 : embedSimplexVec (θ₀, θ₀).1 j = (p.weights j : ℝ) :=
      embedSimplexVec_dropLastSimplex p j
    have he2 : embedSimplexVec (θ₀, θ₀).2 j = (p.weights j : ℝ) :=
      embedSimplexVec_dropLastSimplex p j
    have h1 := hc1.eventually (Ioo_mem_nhds (a := (p.weights j : ℝ) / 2) (b := 2)
      (by dsimp only; rw [he1]; linarith) (by dsimp only; rw [he1]; linarith))
    have h2 := hc2.eventually (Ioi_mem_nhds (a := (p.weights j : ℝ) / 2)
      (by dsimp only; rw [he2]; linarith))
    filter_upwards [h1, h2] with uv h1u h2u
    exact ⟨h1u.1.le, h2u.le, h1u.2.le⟩
  have hpos_all : ∀ᶠ uv in 𝓝 (θ₀, θ₀),
      ∀ j : Fin r, (p.weights j : ℝ) / 2 ≤ embedSimplexVec uv.1 j ∧
        (p.weights j : ℝ) / 2 ≤ embedSimplexVec uv.2 j ∧ embedSimplexVec uv.1 j ≤ 2 :=
    eventually_all.mpr hpos_j
  let C4 : ℝ := (2 * ((r : ℝ) + 1) ^ 2 * ∑ j : Fin r, (2 / (p.weights j : ℝ)) ^ 2) ^ 2
  let boundFun : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) → ℝ := fun uv ↦
    ((r : ℝ) + 1) ^ 2 * (∑ j : Fin r,
      (2 * |(embedSimplexVec uv.1 j)⁻¹ - (p.weights j : ℝ)⁻¹| +
       4 * (2 / (p.weights j : ℝ)) ^ 3 * |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j| +
       2 * (2 / (p.weights j : ℝ)) ^ 4 * |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j| ^ 2)) +
    C4 * ‖uv.1 - uv.2‖ ^ 2
  have hbound_tend : Tendsto boundFun (𝓝 (θ₀, θ₀)) (𝓝 0) := by
    have hsum_tend : Tendsto (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
        EuclideanSpace ℝ (Fin (r - 1)) ↦ ∑ j : Fin r,
          (2 * |(embedSimplexVec uv.1 j)⁻¹ - (p.weights j : ℝ)⁻¹| +
           4 * (2 / (p.weights j : ℝ)) ^ 3 * |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j| +
           2 * (2 / (p.weights j : ℝ)) ^ 4 * |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j| ^ 2))
        (𝓝 (θ₀, θ₀)) (𝓝 0) := by
      have ht_zero : ∀ j : Fin r, Tendsto (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
          EuclideanSpace ℝ (Fin (r - 1)) ↦
          2 * |(embedSimplexVec uv.1 j)⁻¹ - (p.weights j : ℝ)⁻¹| +
           4 * (2 / (p.weights j : ℝ)) ^ 3 * |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j| +
           2 * (2 / (p.weights j : ℝ)) ^ 4 * |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j| ^ 2)
          (𝓝 (θ₀, θ₀)) (𝓝 0) := fun j ↦ by
        have hc1 : ContinuousAt (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
            EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec uv.1 j) (θ₀, θ₀) :=
          ((continuous_embedSimplexVec j).comp continuous_fst).continuousAt
        have hc2 : ContinuousAt (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
            EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec uv.2 j) (θ₀, θ₀) :=
          ((continuous_embedSimplexVec j).comp continuous_snd).continuousAt
        have hpj_ne : (p.weights j : ℝ) ≠ 0 := (hp j).ne'
        have he1 : embedSimplexVec (θ₀, θ₀).1 j = (p.weights j : ℝ) :=
          embedSimplexVec_dropLastSimplex p j
        have he2 : embedSimplexVec (θ₀, θ₀).2 j = (p.weights j : ℝ) :=
          embedSimplexVec_dropLastSimplex p j
        have ht1 : Tendsto (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
            EuclideanSpace ℝ (Fin (r - 1)) ↦
            2 * |(embedSimplexVec uv.1 j)⁻¹ - (p.weights j : ℝ)⁻¹|) (𝓝 (θ₀, θ₀)) (𝓝 0) := by
          have hc_inv : ContinuousAt (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
              EuclideanSpace ℝ (Fin (r - 1)) ↦
              |(embedSimplexVec uv.1 j)⁻¹ - (p.weights j : ℝ)⁻¹|) (θ₀, θ₀) :=
            ((hc1.inv₀ (by simpa [he1] using hpj_ne)).sub
              (continuousAt_const (y := (p.weights j : ℝ)⁻¹))).abs
          have ht0 : Tendsto (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
              EuclideanSpace ℝ (Fin (r - 1)) ↦
              |(embedSimplexVec uv.1 j)⁻¹ - (p.weights j : ℝ)⁻¹|) (𝓝 (θ₀, θ₀)) (𝓝 0) := by
            simpa [he1] using hc_inv.tendsto
          simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul ht0
        have ht_diff : Tendsto (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
            EuclideanSpace ℝ (Fin (r - 1)) ↦
            |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j|) (𝓝 (θ₀, θ₀)) (𝓝 0) := by
          simpa [he1, he2] using (hc1.sub hc2).abs.tendsto
        have ht3 := (tendsto_const_nhds (x := 4 * (2 / (p.weights j : ℝ)) ^ 3)).mul ht_diff
        have ht4 := (tendsto_const_nhds (x := 2 * (2 / (p.weights j : ℝ)) ^ 4)).mul (ht_diff.pow 2)
        simpa using (ht1.add ht3).add ht4
      have hfin : ∀ s : Finset (Fin r), Tendsto (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
          EuclideanSpace ℝ (Fin (r - 1)) ↦ ∑ j ∈ s,
            (2 * |(embedSimplexVec uv.1 j)⁻¹ - (p.weights j : ℝ)⁻¹| +
             4 * (2 / (p.weights j : ℝ)) ^ 3 *
               |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j| +
             2 * (2 / (p.weights j : ℝ)) ^ 4 *
               |embedSimplexVec uv.1 j - embedSimplexVec uv.2 j| ^ 2))
          (𝓝 (θ₀, θ₀)) (𝓝 0) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simpa [Finset.sum_insert ha] using (ht_zero a).add ih
      exact hfin Finset.univ
    have hnorm_tend : Tendsto (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
        EuclideanSpace ℝ (Fin (r - 1)) ↦ ‖uv.1 - uv.2‖ ^ 2) (𝓝 (θ₀, θ₀)) (𝓝 0) := by
      have hc : Continuous (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
          EuclideanSpace ℝ (Fin (r - 1)) ↦ ‖uv.1 - uv.2‖ ^ 2) :=
        ((continuous_fst.sub continuous_snd).norm).pow 2
      simpa using (hc.continuousAt (x := (θ₀, θ₀))).tendsto
    simpa [boundFun] using ((tendsto_const_nhds.mul hsum_tend).add
      (tendsto_const_nhds.mul hnorm_tend))
  have hev_le : ∀ᶠ uv in 𝓝 (θ₀, θ₀) ⊓ 𝓟 {uv | uv.1 ≠ uv.2},
      |(plugInPaperV1Contrast uv.1 uv.2 -
        2 * mahalanobisForm (multinomialTruncCov p) (uv.1 - uv.2)) / ‖uv.1 - uv.2‖ ^ 2| ≤
      boundFun uv := by
    rw [eventually_inf_principal]
    filter_upwards [hpos_all] with uv hmem huv_ne
    have hnorm_pos : 0 < ‖uv.1 - uv.2‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv_ne))
    have hpos1 : ∀ j, 0 < embedSimplexVec uv.1 j := fun j ↦
      lt_of_lt_of_le (half_pos (hp j)) (hmem j).1
    have hpos2 : ∀ j, 0 < embedSimplexVec uv.2 j := fun j ↦
      lt_of_lt_of_le (half_pos (hp j)) (hmem j).2.1
    have hid := plugInPaperV1_simplexContrast_eq_var_add_chi2 hr hpos1 (θ₂ := uv.2)
    change plugInPaperV1Contrast uv.1 uv.2 = _ at hid
    rw [abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos, hid,
      mahalanobisForm_multinomialTruncCov hp]
    let u := embedSimplexVec uv.1
    let v := embedSimplexVec uv.2
    have hsum_zero : ∑ j : Fin r, (u j - v j) = 0 := by
      rw [Finset.sum_sub_distrib, sum_embedSimplexVec hr uv.1, sum_embedSimplexVec hr uv.2,
        sub_self]
    have hlog_sandwich : ∀ j : Fin r,
        0 ≤ Real.log (u j / v j) - (u j - v j) / u j ∧
        Real.log (u j / v j) - (u j - v j) / u j ≤
          (u j - v j) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2 := by
      intro j
      obtain ⟨hlo, hhi⟩ := log_div_between (hpos1 j) (hpos2 j)
      have hid_uv : (u j - v j) / v j - (u j - v j) / u j = (u j - v j) ^ 2 / (u j * v j) := by
        have hu0 : u j ≠ 0 := (hpos1 j).ne'
        have hv0 : v j ≠ 0 := (hpos2 j).ne'
        field_simp [hu0, hv0]
      have hmul_lb : ((p.weights j : ℝ) / 2) ^ 2 ≤ u j * v j := by
        nlinarith [(hmem j).1, (hmem j).2.1, hp j]
      have hinv_le : (u j * v j)⁻¹ ≤ (2 / (p.weights j : ℝ)) ^ 2 := by
        have h1 : (((p.weights j : ℝ) / 2) ^ 2)⁻¹ = (2 / (p.weights j : ℝ)) ^ 2 := by
          field_simp [(hp j).ne']
        have hp_half_sq : 0 < ((p.weights j : ℝ) / 2) ^ 2 := sq_pos_of_pos (half_pos (hp j))
        exact h1 ▸ inv_anti₀ hp_half_sq hmul_lb
      refine ⟨by linarith, ?_⟩
      calc Real.log (u j / v j) - (u j - v j) / u j
          ≤ (u j - v j) ^ 2 / (u j * v j) := by linarith
        _ = (u j - v j) ^ 2 * (u j * v j)⁻¹ := div_eq_mul_inv _ _
        _ ≤ (u j - v j) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
    have hlog_sub_eq : ∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
          ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ) =
        ∑ j : Fin r, (u j * (Real.log (u j / v j)) ^ 2 - (u j - v j) ^ 2 / (p.weights j : ℝ)) :=
      (Finset.sum_sub_distrib _ _).symm
    have hchi_sub_eq : ∑ j : Fin r, (v j - u j) ^ 2 / u j -
          ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ) =
        ∑ j : Fin r, ((u j - v j) ^ 2 * ((u j)⁻¹ - (p.weights j : ℝ)⁻¹)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (v j - u j) ^ 2 = (u j - v j) ^ 2 from by ring, div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hpartA : |∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
          ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)| ≤
        ∑ j : Fin r, (u j - v j) ^ 2 *
          (|(u j)⁻¹ - (p.weights j : ℝ)⁻¹| +
           4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j| +
           2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2) := by
      rw [hlog_sub_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      let d := Real.log (u j / v j) - (u j - v j) / u j
      obtain ⟨hd0, hd_le⟩ := hlog_sandwich j
      have hlog_eq : Real.log (u j / v j) = (u j - v j) / u j + d := by dsimp [d]; ring
      have hsq_id : u j * (Real.log (u j / v j)) ^ 2 - (u j - v j) ^ 2 / (p.weights j : ℝ) =
          (u j - v j) ^ 2 * ((u j)⁻¹ - (p.weights j : ℝ)⁻¹) +
            2 * (u j - v j) * d + u j * d ^ 2 := by
        have hu0 : u j ≠ 0 := (hpos1 j).ne'
        have hp0 : (p.weights j : ℝ) ≠ 0 := (hp j).ne'
        rw [hlog_eq]; field_simp [hu0, hp0]; ring
      rw [hsq_id]
      have h1 : |(u j - v j) ^ 2 * ((u j)⁻¹ - (p.weights j : ℝ)⁻¹)| =
          (u j - v j) ^ 2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹| := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h2 : |2 * (u j - v j) * d| ≤
          (u j - v j) ^ 2 * (4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j|) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hd0]
        have hp_le1 : (p.weights j : ℝ) ≤ 1 := by
          have := Finset.single_le_sum (fun (i : Fin r) _ ↦ NNReal.coe_nonneg (p.weights i))
            (Finset.mem_univ j)
          have htot : ∑ i : Fin r, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
          simpa only [htot] using this
        have hge2 : (2 : ℝ) ≤ 2 / (p.weights j : ℝ) := by rw [le_div_iff₀ (hp j)]; linarith
        have hpow : (2 / (p.weights j : ℝ)) ^ 2 ≤ 2 * (2 / (p.weights j : ℝ)) ^ 3 := by
          nlinarith [sq_nonneg (2 / (p.weights j : ℝ))]
        calc 2 * |u j - v j| * d
            ≤ 2 * |u j - v j| * ((u j - v j) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hd_le (by positivity)
          _ ≤ 2 * |u j - v j| * ((u j - v j) ^ 2 * (2 * (2 / (p.weights j : ℝ)) ^ 3)) := by
              gcongr
          _ = (u j - v j) ^ 2 * (4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j|) := by ring
      have h3 : |u j * d ^ 2| ≤
          (u j - v j) ^ 2 * (2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2) := by
        rw [abs_mul, abs_of_pos (hpos1 j), abs_of_nonneg (sq_nonneg d)]
        have hd_sq : d ^ 2 ≤ ((u j - v j) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2) ^ 2 :=
          sq_le_sq' (by linarith) hd_le
        calc u j * d ^ 2
            ≤ 2 * ((u j - v j) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2) ^ 2 :=
              mul_le_mul (hmem j).2.2 hd_sq (sq_nonneg d) (by positivity)
          _ = (u j - v j) ^ 2 * (2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2) := by
              rw [sq_abs]; ring
      calc |(u j - v j) ^ 2 * ((u j)⁻¹ - (p.weights j : ℝ)⁻¹) + 2 * (u j - v j) * d + u j * d ^ 2|
          ≤ |(u j - v j) ^ 2 * ((u j)⁻¹ - (p.weights j : ℝ)⁻¹) + 2 * (u j - v j) * d| +
              |u j * d ^ 2| := abs_add_le _ _
        _ ≤ |(u j - v j) ^ 2 * ((u j)⁻¹ - (p.weights j : ℝ)⁻¹)| + |2 * (u j - v j) * d| +
              |u j * d ^ 2| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by linarith
    have hpartB : |∑ j : Fin r, (v j - u j) ^ 2 / u j -
          ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)| ≤
        ∑ j : Fin r, (u j - v j) ^ 2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹| := by
      rw [hchi_sub_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hpartC : (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 ≤ C4 * ‖uv.1 - uv.2‖ ^ 4 := by
      have hid_sum : ∑ j : Fin r, u j * Real.log (u j / v j) =
          ∑ j : Fin r, u j * (Real.log (u j / v j) - (u j - v j) / u j) := by
        have hterm : ∀ j : Fin r, u j * (Real.log (u j / v j) - (u j - v j) / u j) =
            u j * Real.log (u j / v j) - (u j - v j) := fun j ↦ by
          have hu0 : u j ≠ 0 := (hpos1 j).ne'
          rw [mul_sub, mul_div_cancel₀ _ hu0]
        simp_rw [hterm]
        rw [Finset.sum_sub_distrib, hsum_zero, sub_zero]
      have hterm_le : ∀ j : Fin r,
          |u j * (Real.log (u j / v j) - (u j - v j) / u j)| ≤
            2 * ((r : ℝ) + 1) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2 * ‖uv.1 - uv.2‖ ^ 2 := by
        intro j
        obtain ⟨hd0, hd_le⟩ := hlog_sandwich j
        rw [abs_mul, abs_of_pos (hpos1 j), abs_of_nonneg hd0]
        calc u j * (Real.log (u j / v j) - (u j - v j) / u j)
            ≤ 2 * ((u j - v j) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2) :=
              mul_le_mul (hmem j).2.2 hd_le hd0 (by positivity)
          _ ≤ 2 * ((((r : ℝ) + 1) ^ 2 * ‖uv.1 - uv.2‖ ^ 2) * (2 / (p.weights j : ℝ)) ^ 2) := by
              gcongr; exact embedSimplexVec_sub_sq_le uv.1 uv.2 j
          _ = 2 * ((r : ℝ) + 1) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2 * ‖uv.1 - uv.2‖ ^ 2 := by ring
      have hsum_abs : |∑ j : Fin r, u j * Real.log (u j / v j)| ≤
          (2 * ((r : ℝ) + 1) ^ 2 * ∑ j : Fin r, (2 / (p.weights j : ℝ)) ^ 2) *
            ‖uv.1 - uv.2‖ ^ 2 := by
        rw [hid_sum]
        calc |∑ j : Fin r, u j * (Real.log (u j / v j) - (u j - v j) / u j)|
            ≤ ∑ j : Fin r, |u j * (Real.log (u j / v j) - (u j - v j) / u j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin r,
                2 * ((r : ℝ) + 1) ^ 2 * (2 / (p.weights j : ℝ)) ^ 2 * ‖uv.1 - uv.2‖ ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ hterm_le j
          _ = (2 * ((r : ℝ) + 1) ^ 2 * ∑ j : Fin r, (2 / (p.weights j : ℝ)) ^ 2) *
                ‖uv.1 - uv.2‖ ^ 2 := by
              rw [Finset.mul_sum, Finset.sum_mul]
      calc (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2
          = |∑ j : Fin r, u j * Real.log (u j / v j)| ^ 2 := (sq_abs _).symm
        _ ≤ ((2 * ((r : ℝ) + 1) ^ 2 * ∑ j : Fin r, (2 / (p.weights j : ℝ)) ^ 2) *
              ‖uv.1 - uv.2‖ ^ 2) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (∑ j, u j * Real.log (u j / v j))]) hsum_abs
        _ = C4 * ‖uv.1 - uv.2‖ ^ 4 := by dsimp [C4]; ring
    have hsplit_main :
        (∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
            (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 +
            ∑ j : Fin r, (v j - u j) ^ 2 / u j) -
          2 * ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ) =
        ((∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
            ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)) +
          (∑ j : Fin r, (v j - u j) ^ 2 / u j -
            ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ))) -
          (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 := by ring
    have htri :
        |(∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
            (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 +
            ∑ j : Fin r, (v j - u j) ^ 2 / u j) -
          2 * ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)| ≤
        |∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
            ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)| +
          |∑ j : Fin r, (v j - u j) ^ 2 / u j -
            ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)| +
          (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 := by
      rw [hsplit_main]
      refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
    have hsum_AB :
        (∑ j : Fin r, (u j - v j) ^ 2 *
          (|(u j)⁻¹ - (p.weights j : ℝ)⁻¹| +
           4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j| +
           2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2)) +
        ∑ j : Fin r, (u j - v j) ^ 2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹| ≤
        ((r : ℝ) + 1) ^ 2 * (∑ j : Fin r,
          (2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹| +
           4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j| +
           2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2)) * ‖uv.1 - uv.2‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      calc ∑ j : Fin r, ((u j - v j) ^ 2 *
            (|(u j)⁻¹ - (p.weights j : ℝ)⁻¹| +
             4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j| +
             2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2) +
            (u j - v j) ^ 2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹|)
          = ∑ j : Fin r, (u j - v j) ^ 2 *
              (2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹| +
               4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j| +
               2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j : Fin r, (((r : ℝ) + 1) ^ 2 * ‖uv.1 - uv.2‖ ^ 2) *
              (2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹| +
               4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j| +
               2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (embedSimplexVec_sub_sq_le uv.1 uv.2 j) (by positivity)
        _ = ((r : ℝ) + 1) ^ 2 * (∑ j : Fin r,
              (2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹| +
               4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j| +
               2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2)) * ‖uv.1 - uv.2‖ ^ 2 := by
            simp_rw [← Finset.mul_sum]; ring
    calc |(∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
            (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 +
            ∑ j : Fin r, (v j - u j) ^ 2 / u j) -
          2 * ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)|
        ≤ |∑ j : Fin r, u j * (Real.log (u j / v j)) ^ 2 -
              ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)| +
            |∑ j : Fin r, (v j - u j) ^ 2 / u j -
              ∑ j : Fin r, (u j - v j) ^ 2 / (p.weights j : ℝ)| +
            (∑ j : Fin r, u j * Real.log (u j / v j)) ^ 2 := htri
      _ ≤ ((r : ℝ) + 1) ^ 2 * (∑ j : Fin r,
              (2 * |(u j)⁻¹ - (p.weights j : ℝ)⁻¹| +
               4 * (2 / (p.weights j : ℝ)) ^ 3 * |u j - v j| +
               2 * (2 / (p.weights j : ℝ)) ^ 4 * |u j - v j| ^ 2)) * ‖uv.1 - uv.2‖ ^ 2 +
            C4 * ‖uv.1 - uv.2‖ ^ 4 := by linarith
      _ = boundFun uv * ‖uv.1 - uv.2‖ ^ 2 := by dsimp [boundFun, u, v]; ring
  have hbound_inf : Tendsto boundFun (𝓝 (θ₀, θ₀) ⊓ 𝓟 {uv | uv.1 ≠ uv.2}) (𝓝 0) :=
    Tendsto.mono_left hbound_tend inf_le_left
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hbound_inf.neg) hbound_inf
    (hev_le.mono fun _ h ↦ (abs_le.mp h).1) (hev_le.mono fun _ h ↦ (abs_le.mp h).2)

private lemma measurable_plugInPaperV1Contrast {r : ℕ} :
    Measurable (fun uv : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      plugInPaperV1Contrast uv.1 uv.2) := by
  simp only [plugInPaperV1Contrast]
  have hm1 : ∀ j : Fin r, Measurable (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
      EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec uv.1 j) := fun j ↦
    (continuous_embedSimplexVec j).measurable.comp measurable_fst
  have hm2 : ∀ j : Fin r, Measurable (fun uv : EuclideanSpace ℝ (Fin (r - 1)) ×
      EuclideanSpace ℝ (Fin (r - 1)) ↦ embedSimplexVec uv.2 j) := fun j ↦
    (continuous_embedSimplexVec j).measurable.comp measurable_snd
  refine Measurable.sub ?_ (Measurable.const_mul (Finset.measurable_sum _ fun ij _ ↦ ?_) 2)
  · refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact ((hm1 j).mul (measurable_const.sub (hm1 j))).mul
      (((measurable_const.add (Real.measurable_log.comp ((hm1 j).div (hm2 j)))).pow_const 2).add
        (((hm2 j).div (hm1 j)).pow_const 2))
  · exact (((((hm1 ij.1).mul (hm1 ij.2)).mul
        (measurable_const.add (Real.measurable_log.comp ((hm1 ij.1).div (hm2 ij.1))))).mul
        (measurable_const.add (Real.measurable_log.comp ((hm1 ij.2).div (hm2 ij.2))))).add
        ((hm2 ij.1).mul (hm2 ij.2)))

/-- Measurability of the stream plug-in variance `streamPlugInSigmaHat n m`. -/
theorem measurable_streamPlugInSigmaHat {r : ℕ} (n m : ℕ) :
    Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamPlugInSigmaHat n m ω.1 ω.2) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Subsingleton ((ℕ → Fin 0) × (ℕ → Fin 0)) :=
      ⟨fun a b ↦ Prod.ext (funext fun k ↦ (a.1 k).elim0) (funext fun k ↦ (a.2 k).elim0)⟩
    exact measurable_of_finite _
  · let _ : NeZero r := ⟨hr.ne'⟩
    by_cases hn : 0 < n
    · by_cases hm : 0 < m
      · have hfn : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ streamPlugInSigmaHat n m ω.1 ω.2) =
            fun ω ↦
              ((m : ℝ) * plugInPaperV1Contrast
                  (dropLastSimplex (streamSimplexOrSingle n ω.1))
                  (dropLastSimplex (streamSimplexOrSingle m ω.2)) +
                (n : ℝ) * plugInPaperV1Contrast
                  (dropLastSimplex (streamSimplexOrSingle m ω.2))
                  (dropLastSimplex (streamSimplexOrSingle n ω.1))) / ((n : ℝ) + (m : ℝ)) := by
          ext ω
          simp only [streamPlugInSigmaHat_def, dite_eq_left hn, dite_eq_left hm,
            plugInPaperSigmaHat_def, plugInPaperV2_def, streamSimplexOrSingle_eq_of_pos hn,
            streamSimplexOrSingle_eq_of_pos hm, plugInPaperV1Contrast_streamSimplex]
        rw [hfn]
        have h1 : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
            dropLastSimplex (streamSimplexOrSingle n ω.1)) :=
          (measurable_dropLastSimplex_streamSimplexOrSingle n).comp measurable_fst
        have h2 : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
            dropLastSimplex (streamSimplexOrSingle m ω.2)) :=
          (measurable_dropLastSimplex_streamSimplexOrSingle m).comp measurable_snd
        exact (((measurable_plugInPaperV1Contrast.comp (h1.prodMk h2)).const_mul (m : ℝ)).add
          ((measurable_plugInPaperV1Contrast.comp (h2.prodMk h1)).const_mul (n : ℝ))).div_const _
      · simp only [streamPlugInSigmaHat_def, dite_eq_left hn, dite_eq_right hm]
        exact measurable_const
    · simp only [streamPlugInSigmaHat_def, dite_eq_right hn]
      exact measurable_const

/-- Measurability of the studentized paper statistic `paperStudentizedStat n m`. -/
theorem measurable_paperStudentizedStat {r : ℕ} (n m : ℕ) :
    Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ paperStudentizedStat n m ω.1 ω.2) := by
  have hfn : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ paperStudentizedStat n m ω.1 ω.2) =
      fun ω ↦ if 0 < streamPlugInSigmaHat n m ω.1 ω.2 then
        √(((n : ℝ) * (m : ℝ)) / ((n : ℝ) + (m : ℝ))) * streamJeffreysDiv n m ω.1 ω.2 /
          √(streamPlugInSigmaHat n m ω.1 ω.2)
      else 0 := funext fun ω ↦ paperStudentizedStat_def n m ω.1 ω.2
  rw [hfn]
  have hs := measurable_streamPlugInSigmaHat (r := r) n m
  have hj := measurable_streamJeffreysDiv (r := r) n m
  exact Measurable.ite (measurableSet_lt measurable_const hs)
    ((hj.const_mul _).div (Real.continuous_sqrt.measurable.comp hs)) measurable_const

private lemma measurable_paperRCThreshold {r : ℕ} (n m : ℕ) (α : ℝ) :
    Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ paperRCThreshold n m α ω.1 ω.2) := by
  have hfn : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦ paperRCThreshold n m α ω.1 ω.2) =
      fun ω ↦ (gaussianReal 0 (Real.toNNReal (((n : ℝ) + (m : ℝ)) / ((n : ℝ) * (m : ℝ)) *
        streamPlugInSigmaHat n m ω.1 ω.2))).quantile (1 - α) :=
    funext fun ω ↦ paperRCThreshold_def n m α ω.1 ω.2
  rw [hfn]
  have hs := measurable_streamPlugInSigmaHat (r := r) n m
  have hm_quant : Measurable (fun v : ℝ≥0 ↦ (gaussianReal 0 v).quantile (1 - α)) := by
    by_cases hu : 1 - α ∈ Ioo (0 : ℝ) 1
    · have heq : (fun v : ℝ≥0 ↦ (gaussianReal 0 v).quantile (1 - α)) =
          fun v : ℝ≥0 ↦ √(2 * (v : ℝ)) * Real.erfInv (2 * (1 - α) - 1) := by
        ext v; simp [TauCeti.Probability.quantile_gaussianReal 0 v hu]
      rw [heq]
      exact (Real.continuous_sqrt.measurable.comp
        (continuous_const.mul NNReal.continuous_coe).measurable).mul measurable_const
    · rcases le_or_gt (1 - α) 0 with h1 | h1
      · have heq : (fun v : ℝ≥0 ↦ (gaussianReal 0 v).quantile (1 - α)) = fun _ ↦ 0 := by
          ext v; exact Measure.quantile_of_nonpos (gaussianReal 0 v) h1
        rw [heq]; exact measurable_const
      · have hge : 1 ≤ 1 - α := by by_contra! hlt; exact hu ⟨h1, hlt⟩
        by_cases hgt : 1 < 1 - α
        · have heq : (fun v : ℝ≥0 ↦ (gaussianReal 0 v).quantile (1 - α)) = fun _ ↦ 0 := by
            ext v; exact Measure.quantile_of_one_lt (gaussianReal 0 v) hgt
          rw [heq]; exact measurable_const
        · have h1eq : 1 - α = 1 := le_antisymm (not_lt.mp hgt) hge
          have heq : (fun v : ℝ≥0 ↦ (gaussianReal 0 v).quantile (1 - α)) = fun _ ↦ 0 := by
            ext v; rw [h1eq]
            by_cases hv : v = 0
            · subst hv; rw [gaussianReal_zero_var, Measure.quantile_dirac 0 zero_lt_one le_rfl]
            · have hle : ∀ x : ℝ, cdf (gaussianReal 0 v) x < 1 := fun x ↦ by
                rw [TauCeti.Probability.cdf_gaussianReal_eq 0 hv]
                have hlt1 : TauCeti.Real.erf ((x - 0) / √(2 * (v : ℝ))) < 1 :=
                  TauCeti.Real.erf_lt_one _
                linarith
              have hset : {x : ℝ | 1 ≤ cdf (gaussianReal 0 v) x} = ∅ :=
                Set.eq_empty_of_forall_notMem fun x hx ↦ not_le_of_gt (hle x) hx
              rw [Measure.quantile_def, hset, Real.sInf_empty]
          rw [heq]; exact measurable_const
  exact hm_quant.comp (continuous_real_toNNReal.measurable.comp (hs.const_mul _))

/-- Continuity of the Mahalanobis quadratic form `mahalanobisForm S`. -/
theorem continuous_mahalanobisForm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) : Continuous (mahalanobisForm S) := by
  have heq : mahalanobisForm S =
      fun x : EuclideanSpace ℝ κ ↦ ⟪x, LinearMap.toContinuousLinearMap S⁻¹.toEuclideanLin x⟫ :=
    funext fun x ↦ mahalanobisForm_def S x
  rw [heq]
  exact continuous_id.inner (LinearMap.toContinuousLinearMap S⁻¹.toEuclideanLin).continuous

/-- Transfer of `TendstoInDistribution` between two limit random variables with equal law. -/
theorem tendstoInDistribution_congr_law {ι E Ω₁ Ω₂ : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter ι}
    (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂) (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₁ P P₁ ↔ TendstoInDistribution X l Z₂ P P₂ := by
  have hpm : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨fun h ↦ ⟨h.forall_aemeasurable, hZ₂, hpm ▸ h.tendsto⟩,
    fun h ↦ ⟨h.forall_aemeasurable, hZ₁, hpm.symm ▸ h.tendsto⟩⟩

/-- Under $H_0 : p = q$, the scaled plug-in variance `(n * m / (n + m)) * streamPlugInSigmaHat n m`
converges in distribution to `2 * W` where `W ~ chiSquaredMeasure (r - 1)`. -/
theorem scaled_streamPlugInSigmaHat_tendstoInDistribution_two_mul_chiSquared
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι Ω' : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)) P') :
    TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamPlugInSigmaHat (n k) (m k) ω.1 ω.2)
      l (fun ω' ↦ 2 * W ω')
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)) P' := by
  let _ : NeZero r := ⟨by omega⟩
  let _ : Nonempty (Fin (r - 1)) := ⟨⟨0, by omega⟩⟩
  let P := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p
  let θ : ℕ → (ℕ → Fin r) → EuclideanSpace ℝ (Fin (r - 1)) := fun k x ↦
    dropLastSimplex (streamSimplexOrSingle k x)
  have hclt := tendstoInDistribution_sqrt_mul_dropLastSimplex_orSingle p
  have h₁ := hclt.comp_tendsto hn
  have h₂ := hclt.comp_tendsto hm
  have hS := posDef_multinomialTruncCov hp
  have hZ₀ : HasLaw (id : EuclideanSpace ℝ (Fin (r - 1)) → EuclideanSpace ℝ (Fin (r - 1)))
      (multivariateGaussian 0 (multinomialTruncCov p))
      (multivariateGaussian 0 (multinomialTruncCov p)) := HasLaw.id
  have hW' : HasLaw W (TauCeti.Probability.chiSquaredMeasure (Fintype.card (Fin (r - 1)))) P' := by
    simpa only [Fintype.card_fin] using hW
  have hD_diag : ∀ᶠ x in 𝓝 (dropLastSimplex p), plugInPaperV1Contrast x x = 0 := by
    have hpos : ∀ᶠ x in 𝓝 (dropLastSimplex p), ∀ j : Fin r, 0 < embedSimplexVec x j :=
      eventually_all.mpr fun j ↦
        ((continuous_embedSimplexVec j).continuousAt.eventually
          (lt_mem_nhds (by simpa using hp j)))
    exact hpos.mono fun x hx ↦ plugInPaperV1Contrast_self (stdSimplex_one_le p) hx
  have hD_quad : Tendsto (fun q : EuclideanSpace ℝ (Fin (r - 1)) × EuclideanSpace ℝ (Fin (r - 1)) ↦
      (plugInPaperV1Contrast q.1 q.2 -
        (2 * (1 / 4 : ℝ))⁻¹ * mahalanobisForm (multinomialTruncCov p) (q.1 - q.2)) /
        ‖q.1 - q.2‖ ^ 2)
      (𝓝 (dropLastSimplex p, dropLastSimplex p) ⊓ 𝓟 {q | q.1 ≠ q.2}) (𝓝 0) := by
    simpa only [show (2 * (1 / 4 : ℝ))⁻¹ = 2 by norm_num] using
      plugInPaperV1Contrast_quad_error p hp
  have h₁_prod : TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦ √(n k : ℝ) • (θ (n k) ω.1 - dropLastSimplex p))
      l id (fun _ ↦ P.prod P) (multivariateGaussian 0 (multinomialTruncCov p)) := by
    have hm1 : ∀ k, Measurable (fun x : ℕ → Fin r ↦
        √(n k : ℝ) • (dropLastSimplex (streamSimplexOrSingle (n k) x) - dropLastSimplex p)) :=
      fun k ↦ ((measurable_dropLastSimplex_streamSimplexOrSingle (n k)).sub
        measurable_const).const_smul (√(n k : ℝ))
    refine ⟨fun k ↦ ((hm1 k).comp measurable_fst).aemeasurable, aemeasurable_id,
      h₁.tendsto.congr fun k ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    have heq : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(n k : ℝ) • (θ (n k) ω.1 - dropLastSimplex p)) =
        (fun x : ℕ → Fin r ↦ √(n k : ℝ) •
          (dropLastSimplex (streamSimplexOrSingle (n k) x) - dropLastSimplex p)) ∘ Prod.fst := rfl
    change P.map (fun x ↦ √(n k : ℝ) •
        (dropLastSimplex (streamSimplexOrSingle (n k) x) - dropLastSimplex p)) =
      (P.prod P).map (fun ω ↦ √(n k : ℝ) • (θ (n k) ω.1 - dropLastSimplex p))
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable (hm1 k).aemeasurable
        measurable_fst.aemeasurable, Measure.map_fst_prod]
    simp [measure_univ]
  have h₂_prod : TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦ √(m k : ℝ) • (θ (m k) ω.2 - dropLastSimplex p))
      l id (fun _ ↦ P.prod P) (multivariateGaussian 0 (multinomialTruncCov p)) := by
    have hm2 : ∀ k, Measurable (fun x : ℕ → Fin r ↦
        √(m k : ℝ) • (dropLastSimplex (streamSimplexOrSingle (m k) x) - dropLastSimplex p)) :=
      fun k ↦ ((measurable_dropLastSimplex_streamSimplexOrSingle (m k)).sub
        measurable_const).const_smul (√(m k : ℝ))
    refine ⟨fun k ↦ ((hm2 k).comp measurable_snd).aemeasurable, aemeasurable_id,
      h₂.tendsto.congr fun k ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    have heq : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(m k : ℝ) • (θ (m k) ω.2 - dropLastSimplex p)) =
        (fun x : ℕ → Fin r ↦ √(m k : ℝ) •
          (dropLastSimplex (streamSimplexOrSingle (m k) x) - dropLastSimplex p)) ∘ Prod.snd := rfl
    change P.map (fun x ↦ √(m k : ℝ) •
        (dropLastSimplex (streamSimplexOrSingle (m k) x) - dropLastSimplex p)) =
      (P.prod P).map (fun ω ↦ √(m k : ℝ) • (θ (m k) ω.2 - dropLastSimplex p))
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable (hm2 k).aemeasurable
        measurable_snd.aemeasurable, Measure.map_snd_prod]
    simp [measure_univ]
  have hcons₁ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤ ‖θ (n k) ω.1 - dropLastSimplex p‖}) l (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)) h₁_prod hε
  have hcons₂ (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤ ‖θ (m k) ω.2 - dropLastSimplex p‖}) l (𝓝 0) :=
    tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)) h₂_prod hε
  have hZ := ProbabilityTheory.tendstoInDistribution_twoSample_sub_multivariateGaussian
    hS.posSemidef hn hm h₁ h₂ hZ₀
  have hZ_swap : TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.2 - θ (n k) ω.1))
      l id (fun _ ↦ P.prod P) (multivariateGaussian 0 (multinomialTruncCov p)) := by
    have hsw := ProbabilityTheory.tendstoInDistribution_twoSample_sub_multivariateGaussian
      hS.posSemidef hm hn h₂ h₁ hZ₀
    have hm_sw : ∀ k, Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
          (θ (m k) ω.2 - θ (n k) ω.1)) := fun k ↦
      (((measurable_dropLastSimplex_streamSimplexOrSingle (m k)).comp measurable_snd).sub
        ((measurable_dropLastSimplex_streamSimplexOrSingle (n k)).comp
          measurable_fst)).const_smul
        (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))))
    refine ⟨fun k ↦ (hm_sw k).aemeasurable, aemeasurable_id, hsw.tendsto.congr fun k ↦ ?_⟩
    apply ProbabilityMeasure.toMeasure_injective
    have hm_map : Measurable (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
          (θ (m k) ω.1 - θ (n k) ω.2)) :=
      (((measurable_dropLastSimplex_streamSimplexOrSingle (m k)).comp measurable_fst).sub
        ((measurable_dropLastSimplex_streamSimplexOrSingle (n k)).comp
          measurable_snd)).const_smul
        (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))))
    have heq : (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.2 - θ (n k) ω.1)) =
        (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
          √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
            (θ (m k) ω.1 - θ (n k) ω.2)) ∘ Prod.swap := rfl
    change (P.prod P).map (fun ω ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.1 - θ (n k) ω.2)) =
      (P.prod P).map (fun ω ↦
        √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.2 - θ (n k) ω.1))
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable hm_map.aemeasurable
        measurable_swap.aemeasurable, Measure.prod_swap]
  let T : ι → (ℕ → Fin r) × (ℕ → Fin r) → ℝ := fun k ω ↦
    2 * mahalanobisForm (multinomialTruncCov p)
      (√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) • (θ (n k) ω.1 - θ (m k) ω.2))
  have hT_dist : TendstoInDistribution T l (fun ω' ↦ 2 * W ω') (fun _ ↦ P.prod P) P' := by
    have hQ := hZ.continuous_comp (g := fun x ↦ 2 * mahalanobisForm (multinomialTruncCov p) x)
      (continuous_const.mul (continuous_mahalanobisForm (multinomialTruncCov p)))
    have hQ_law := hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ₀
    have h2W_law : HasLaw (fun ω' ↦ 2 * W ω')
        ((TauCeti.Probability.chiSquaredMeasure (Fintype.card (Fin (r - 1)))).map (2 * ·)) P' :=
      ⟨(measurable_const_mul (2 : ℝ)).comp_aemeasurable hW'.aemeasurable, by
        change (P'.map ((2 * ·) ∘ W)) = _
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (2 : ℝ)).aemeasurable
          hW'.aemeasurable, hW'.map_eq]⟩
    have h2Q_law' : HasLaw (fun x ↦ 2 * mahalanobisForm (multinomialTruncCov p) (id x))
        ((TauCeti.Probability.chiSquaredMeasure (Fintype.card (Fin (r - 1)))).map (2 * ·))
        (multivariateGaussian 0 (multinomialTruncCov p)) :=
      ⟨(measurable_const_mul (2 : ℝ)).comp_aemeasurable hQ_law.aemeasurable, by
        change ((multivariateGaussian 0 (multinomialTruncCov p)).map
          ((2 * ·) ∘ fun x ↦ mahalanobisForm (multinomialTruncCov p) (id x))) = _
        rw [← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul (2 : ℝ)).aemeasurable
          hQ_law.aemeasurable, hQ_law.map_eq]⟩
    exact (tendstoInDistribution_congr_law h2Q_law'.aemeasurable h2W_law.aemeasurable
      (h2Q_law'.map_eq.trans h2W_law.map_eq.symm)).mp hQ
  have herr₁ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤
      |twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
          (θ (n k) ω.1) (θ (m k) ω.2) -
        mahalanobisForm (multinomialTruncCov p)
          (√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) •
            (θ (n k) ω.1 - θ (m k) ω.2))|}) l (𝓝 0) := fun ε hε ↦
    tendsto_measureReal_abs_twoSampleDivergenceStat_sub_mahalanobisForm_ge
      (by norm_num) hcons₁ hcons₂ hZ hD_diag hD_quad hε
  have herr₂ : ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (P.prod P).real {ω | ε ≤
      |twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
          (θ (m k) ω.2) (θ (n k) ω.1) -
        mahalanobisForm (multinomialTruncCov p)
          (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
            (θ (m k) ω.2 - θ (n k) ω.1))|}) l (𝓝 0) := fun ε hε ↦
    tendsto_measureReal_abs_twoSampleDivergenceStat_sub_mahalanobisForm_ge
      (by norm_num) hcons₂ hcons₁ hZ_swap hD_diag hD_quad hε
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hT_dist
    (fun k ↦ ((measurable_streamPlugInSigmaHat (n k) (m k)).const_mul _).aemeasurable)
    fun ε hε ↦ ?_
  have h1 := herr₁ (ε / 4) (by positivity)
  have h2 := herr₂ (ε / 4) (by positivity)
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using h1.add h2)
  filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
  by_contra hnot
  push Not at hnot
  have hmah_symm : mahalanobisForm (multinomialTruncCov p)
      (√(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) • (θ (m k) ω.2 - θ (n k) ω.1)) =
      mahalanobisForm (multinomialTruncCov p)
        (√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) • (θ (n k) ω.1 - θ (m k) ω.2)) := by
    have hvec : √(((m k : ℝ) * (n k : ℝ)) / ((m k : ℝ) + (n k : ℝ))) •
        (θ (m k) ω.2 - θ (n k) ω.1) =
        -(√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) •
          (θ (n k) ω.1 - θ (m k) ω.2)) := by
      rw [mul_comm (m k : ℝ) (n k : ℝ), add_comm (m k : ℝ) (n k : ℝ), ← smul_neg, neg_sub]
    rw [hvec, mahalanobisForm_neg]
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr hnk
  have hm_pos : (0 : ℝ) < m k := Nat.cast_pos.mpr hmk
  have hnm_pos : (0 : ℝ) < (n k : ℝ) + (m k : ℝ) := add_pos hn_pos hm_pos
  have heq_main : ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
      streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 =
      ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * (2 * twoSampleDivergenceStat (n k) (m k) (1 / 4)
        plugInPaperV1Contrast (θ (n k) ω.1) (θ (m k) ω.2)) +
      ((n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * (2 * twoSampleDivergenceStat (m k) (n k) (1 / 4)
        plugInPaperV1Contrast (θ (m k) ω.2) (θ (n k) ω.1)) := by
    simp only [streamPlugInSigmaHat_def, dite_eq_left hnk, dite_eq_left hmk,
      plugInPaperSigmaHat_def, plugInPaperV2_def, twoSampleDivergenceStat_def, θ,
      streamSimplexOrSingle_eq_of_pos hnk, streamSimplexOrSingle_eq_of_pos hmk,
      plugInPaperV1Contrast_streamSimplex]
    field_simp [hnm_pos.ne']
    ring
  have hT_split : T k ω =
      ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * (2 * mahalanobisForm (multinomialTruncCov p)
        (√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) • (θ (n k) ω.1 - θ (m k) ω.2))) +
      ((n k : ℝ) / ((n k : ℝ) + (m k : ℝ))) * (2 * mahalanobisForm (multinomialTruncCov p)
        (√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) • (θ (n k) ω.1 - θ (m k) ω.2))) := by
    dsimp [T]; field_simp [hnm_pos.ne']; ring
  have hdiff : |((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
      streamPlugInSigmaHat (n k) (m k) ω.1 ω.2 - T k ω| < ε := by
    let Q₀ := mahalanobisForm (multinomialTruncCov p)
      (√(((n k : ℝ) * (m k : ℝ)) / ((n k : ℝ) + (m k : ℝ))) • (θ (n k) ω.1 - θ (m k) ω.2))
    let d₁ := twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
      (θ (n k) ω.1) (θ (m k) ω.2) - Q₀
    let d₂ := twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
      (θ (m k) ω.2) (θ (n k) ω.1) - Q₀
    have hd1 : |d₁| < ε / 4 := hnot.1
    have hd2 : |d₂| < ε / 4 := by
      have h' := hnot.2
      rwa [hmah_symm] at h'
    have hm_le : (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) ≤ 1 :=
      (div_le_one hnm_pos).mpr (le_add_of_nonneg_left hn_pos.le)
    have hn_le : (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) ≤ 1 :=
      (div_le_one hnm_pos).mpr (le_add_of_nonneg_right hm_pos.le)
    rw [heq_main, hT_split]
    have hd1_eq : twoSampleDivergenceStat (n k) (m k) (1 / 4) plugInPaperV1Contrast
        (θ (n k) ω.1) (θ (m k) ω.2) = d₁ + Q₀ := by dsimp [d₁]; ring
    have hd2_eq : twoSampleDivergenceStat (m k) (n k) (1 / 4) plugInPaperV1Contrast
        (θ (m k) ω.2) (θ (n k) ω.1) = d₂ + Q₀ := by dsimp [d₂]; ring
    change |((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * twoSampleDivergenceStat (n k) (m k)
          (1 / 4) plugInPaperV1Contrast (θ (n k) ω.1) (θ (m k) ω.2)) +
        (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * twoSampleDivergenceStat (m k) (n k)
          (1 / 4) plugInPaperV1Contrast (θ (m k) ω.2) (θ (n k) ω.1))) -
      ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q₀) +
        (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q₀))| < ε
    rw [hd1_eq, hd2_eq]
    calc |((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * (d₁ + Q₀)) +
            (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * (d₂ + Q₀))) -
          ((m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q₀) +
            (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * Q₀))|
        = |(m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₁) +
            (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₂)| := by ring_nf
      _ ≤ |(m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₁)| +
            |(n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * d₂)| := abs_add_le _ _
      _ = (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * |d₁|) +
            (n k : ℝ) / ((n k : ℝ) + (m k : ℝ)) * (2 * |d₂|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (div_nonneg hm_pos.le hnm_pos.le),
            abs_of_nonneg (div_nonneg hn_pos.le hnm_pos.le), abs_of_pos two_pos]
      _ ≤ 1 * (2 * |d₁|) + 1 * (2 * |d₂|) := by gcongr
      _ < 1 * (2 * (ε / 4)) + 1 * (2 * (ε / 4)) := by linarith
      _ = ε := by ring
  exact not_le_of_gt hdiff hω
private lemma tendsto_measureReal_abs_div_tendsto_zero {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ι) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (k : ι) → Ω k → ℝ} {Z : Ω' → ℝ} {a : ι → ℝ}
    (hX : TendstoInDistribution X l Z P P') (ha : Tendsto a l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ (P k).real {ω | ε ≤ |X k ω / a k|}) l (𝓝 0) := by
  have hainv : Tendsto (fun k ↦ (a k)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp ha
  have hprod := hX.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun k _ ↦ (a k)⁻¹) (c := (0 : ℝ)) (g := fun p : ℝ × ℝ ↦ p.1 * p.2)
    (continuous_fst.mul continuous_snd) (fun _ ↦ aemeasurable_const)
    fun δ hδ ↦ tendsto_const_nhds.congr' (by
      filter_upwards [hainv.eventually (Metric.ball_mem_nhds 0 hδ)] with k hk
      have hnot : ¬ δ ≤ dist (a k)⁻¹ 0 := not_le.mpr (Metric.mem_ball.mp hk)
      simp only [hnot]
      simp)
  have hzero : TendstoInDistribution (fun k ω ↦ X k ω / a k) l (fun _ ↦ (0 : ℝ)) P P' :=
    hprod.congr (fun k ↦ .of_forall fun ω ↦ div_eq_mul_inv (X k ω) (a k))
      (.of_forall fun _ ↦ by simp)
  -- Use bounded continuous cutoff `f x = min 1 (max 0 (|x| / ε))`? No, even better:
  -- `f x = min 1 (max 0 (2 * |x| / ε - 1))`: `0` on `|x| ≤ ε / 2`, `1` on `|x| ≥ ε`, `0 ≤ f ≤ 1`.
  let f : BoundedContinuousFunction ℝ ℝ :=
    { toFun := fun x ↦ min 1 (max 0 (2 * |x| / ε - 1))
      continuous_toFun := continuous_const.min (continuous_const.max
        (((continuous_const.mul continuous_abs).div_const ε).sub continuous_const))
      map_bounded' := ⟨1, fun x y ↦ by
        rw [Real.dist_eq]
        have hx0 : 0 ≤ min (1 : ℝ) (max 0 (2 * |x| / ε - 1)) :=
          le_min zero_le_one (le_max_left _ _)
        have hx1 : min (1 : ℝ) (max 0 (2 * |x| / ε - 1)) ≤ 1 := min_le_left _ _
        have hy0 : 0 ≤ min (1 : ℝ) (max 0 (2 * |y| / ε - 1)) :=
          le_min zero_le_one (le_max_left _ _)
        have hy1 : min (1 : ℝ) (max 0 (2 * |y| / ε - 1)) ≤ 1 := min_le_left _ _
        exact abs_le.mpr ⟨by linarith, by linarith⟩⟩ }
  have hf_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hzero.tendsto) f
  have hf_rhs : ∫ x, f x ∂((P'.map (fun _ ↦ (0 : ℝ)) : Measure ℝ)) = 0 := by
    rw [Measure.map_const, measure_univ, one_smul, integral_dirac]
    simp only [BoundedContinuousFunction.coe_mk, f, abs_zero, mul_zero,
      zero_div, zero_sub]
    norm_num
  simp only [ProbabilityMeasure.coe_mk] at hf_int
  rw [hf_rhs] at hf_int
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hf_int
  filter_upwards with k
  have hmY : AEMeasurable (fun ω ↦ X k ω / a k) (P k) := hzero.forall_aemeasurable k
  rw [integral_map hmY f.continuous.aestronglyMeasurable]
  have hf_nn : ∀ ω, 0 ≤ f (X k ω / a k) := fun ω ↦ le_min zero_le_one (le_max_left _ _)
  have hf_ge1 : ∀ ω, ε ≤ |X k ω / a k| → (1 : ℝ) ≤ f (X k ω / a k) := fun ω hω ↦ by
    dsimp [f]
    refine le_min (le_refl 1) (le_max_of_le_right ?_)
    have hdiv : 1 ≤ |X k ω / a k| / ε := (one_le_div hε).mpr hω
    rw [mul_div_assoc]
    linarith
  have h_int_f : Integrable (fun ω ↦ f (X k ω / a k)) (P k) :=
    Integrable.of_bound (f.continuous.measurable.comp_aemeasurable hmY).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn ω)]
        exact min_le_left _ _)
  have hS_null : NullMeasurableSet {ω | ε ≤ |X k ω / a k|} (P k) :=
    nullMeasurableSet_le aemeasurable_const (continuous_abs.measurable.comp_aemeasurable hmY)
  have hind_int : Integrable ({ω | ε ≤ |X k ω / a k|}.indicator (fun _ ↦ (1 : ℝ))) (P k) :=
    (integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator₀ hS_null
  have hind : ∀ ω, {ω | ε ≤ |X k ω / a k|}.indicator (fun _ ↦ (1 : ℝ)) ω ≤ f (X k ω / a k) := by
    intro ω
    by_cases hω : ω ∈ {ω | ε ≤ |X k ω / a k|}
    · simp only [Set.indicator_of_mem hω]; exact hf_ge1 ω hω
    · simp only [Set.indicator_of_notMem hω]; exact hf_nn ω
  calc (P k).real {ω | ε ≤ |X k ω / a k|}
      = ∫ ω, {ω | ε ≤ |X k ω / a k|}.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P k) := by
        rw [integral_indicator₀ hS_null]
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
          Set.univ_inter, smul_eq_mul, mul_one]
    _ ≤ ∫ ω, f (X k ω / a k) ∂(P k) :=
        integral_mono hind_int h_int_f hind

/-- Under $H_0 : p = q$, the plug-in variance `streamPlugInSigmaHat n m` converges in probability
to `0`. -/
theorem streamPlugInSigmaHat_tendsto_prob_zero
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) | ε ≤ |streamPlugInSigmaHat (n k) (m k) ω.1 ω.2|})
      l (𝓝 0) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (r - 1))
  have hscaled := scaled_streamPlugInSigmaHat_tendstoInDistribution_two_mul_chiSquared hr hp hn hm
    (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)))
  have hharm := tendsto_harmonic_atTop hn hm
  have hdiv := tendsto_measureReal_abs_div_tendsto_zero hscaled hharm hε
  refine hdiv.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
  congr 1; ext ω
  have hf : ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) ≠ 0 := by positivity
  simp only [Set.mem_ofPred_eq]
  rw [mul_div_cancel_left₀ _ hf]

/-- Under $H_0 : p = q$, `√(nm/(n+m)) * streamJeffreysDiv n m` converges in probability to `0`. -/
theorem null_sqrt_streamJeffreysDiv_tendsto_prob_zero
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦
      ((Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)).real
        {ω : (ℕ → Fin r) × (ℕ → Fin r) |
          ε ≤ |√((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2|})
      l (𝓝 0) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (r - 1))
  have hchi := null_chiSquared_jDivergence_tendstoInDistribution hr hp hn hm
    (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure ((r - 1 : ℕ) : ℝ)))
  have hsqrt_harm :
      Tendsto (fun k ↦ √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)))) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_harmonic_atTop hn hm)
  have hdiv := tendsto_measureReal_abs_div_tendsto_zero hchi hsqrt_harm hε
  refine hdiv.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with k hnk hmk
  congr 1; ext ω
  have hfac_pos : 0 < (n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)) := by positivity
  have hsqrt_pos : 0 < √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) :=
    Real.sqrt_pos.mpr hfac_pos
  have heq : ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
      streamJeffreysDiv (n k) (m k) ω.1 ω.2 /
      √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) =
      √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
      streamJeffreysDiv (n k) (m k) ω.1 ω.2 := by
    have hmul := Real.mul_self_sqrt hfac_pos.le
    calc ((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2 /
          √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)))
        = (√((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ)))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2 /
            √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) := by rw [hmul]
      _ = √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2 := by
          rw [mul_assoc, mul_div_cancel_left₀ _ hsqrt_pos.ne']
  simp only [Set.mem_ofPred_eq, heq]

/-- Under $H_0 : p = q$, `√(nm/(n+m)) * streamJeffreysDiv n m` converges in distribution to
`Measure.dirac 0`. -/
theorem null_sqrt_streamJeffreysDiv_tendstoInDistribution_dirac_zero
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) :
    TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2)
      l (id : ℝ → ℝ)
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p))
      (Measure.dirac 0) := by
  let P_prod := (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
    (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p)
  have hconst : TendstoInDistribution (fun _ (_ : (ℕ → Fin r) × (ℕ → Fin r)) ↦ (0 : ℝ))
      l (id : ℝ → ℝ) (fun _ ↦ P_prod) (Measure.dirac 0) := by
    refine ⟨fun _ ↦ aemeasurable_const, aemeasurable_id, ?_⟩
    have hmap : (⟨P_prod.map (fun _ ↦ (0 : ℝ)),
          (Measure.isProbabilityMeasure_map_iff aemeasurable_const).mpr inferInstance⟩ :
          ProbabilityMeasure ℝ) =
        (⟨(Measure.dirac (0 : ℝ)).map id,
          (Measure.isProbabilityMeasure_map_iff aemeasurable_id).mpr inferInstance⟩ :
          ProbabilityMeasure ℝ) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.coe_mk]
      rw [Measure.map_const, measure_univ, one_smul, Measure.map_id]
    simpa only [hmap] using tendsto_const_nhds
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hconst
    (fun k ↦ ((measurable_streamJeffreysDiv (n k) (m k)).const_mul _).aemeasurable)
    fun ε hε ↦ ?_
  simpa only [Real.dist_eq, sub_zero] using
    null_sqrt_streamJeffreysDiv_tendsto_prob_zero hr hp hn hm hε

/-- Disproof of non-degenerate Gaussian asymptotics under $H_0 : p = q$:
`√(nm/(n+m)) * streamJeffreysDiv n m` cannot converge in distribution to `gaussianReal 0 v` for
any `v ≠ 0` along a nontrivial countably generated filter `l`. -/
theorem null_sqrt_streamJeffreysDiv_not_tendstoInDistribution_nondegenerate_gaussian
    {r : ℕ} (hr : 2 ≤ r) {p : Convexity.StdSimplex ℝ≥0 (Fin r)} (hp : IsPositiveSimplex p)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {n m : ι → ℕ}
    (hn : Tendsto n l atTop) (hm : Tendsto m l atTop) {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ TendstoInDistribution
      (fun k (ω : (ℕ → Fin r) × (ℕ → Fin r)) ↦
        √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
          streamJeffreysDiv (n k) (m k) ω.1 ω.2)
      l (id : ℝ → ℝ)
      (fun _ ↦ (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p))
      (gaussianReal 0 v) := by
  intro hgauss
  have hdir := null_sqrt_streamJeffreysDiv_tendstoInDistribution_dirac_zero hr hp hn hm
  -- Evaluate CDF at `x = -1`: under `dirac 0`, `cdf = 0`, whereas under `gaussianReal 0 v`
  -- (`v ≠ 0`) `cdf (-1) > 0`!
  let _ : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have h1 : Tendsto (fun k ↦ cdf ((Measure.infinitePi fun _ : ℕ ↦
      TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p) |>.map
        (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
          √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2)) (-1))
      l (𝓝 (cdf (gaussianReal 0 v) (-1))) := by
    have hcont : ContinuousAt (cdf ((gaussianReal 0 v).map id)) (-1) := by
      rw [Measure.map_id]
      exact (Measure.continuous_cdf_of_noAtoms (gaussianReal 0 v)).continuousAt
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using
      ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hgauss.tendsto hcont
  have h2 : Tendsto (fun k ↦ cdf ((Measure.infinitePi fun _ : ℕ ↦
      TauCeti.Probability.categoricalMeasure p).prod
        (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.categoricalMeasure p) |>.map
        (fun ω : (ℕ → Fin r) × (ℕ → Fin r) ↦
          √((n k : ℝ) * (m k : ℝ) / ((n k : ℝ) + (m k : ℝ))) *
            streamJeffreysDiv (n k) (m k) ω.1 ω.2)) (-1))
      l (𝓝 (cdf (Measure.dirac (0 : ℝ)) (-1))) := by
    have hcont : ContinuousAt (cdf ((Measure.dirac (0 : ℝ)).map id)) (-1) := by
      rw [Measure.map_id, Measure.continuousAt_cdf_iff,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using
      ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hdir.tendsto hcont
  have heq : cdf (gaussianReal 0 v) (-1) = cdf (Measure.dirac (0 : ℝ)) (-1) :=
    tendsto_nhds_unique h1 h2
  have hdir_val : cdf (Measure.dirac (0 : ℝ)) (-1) = 0 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  have hgauss_pos : 0 < cdf (gaussianReal 0 v) (-1) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq 0 hv (-1)]
    have hneg1 : -1 < TauCeti.Real.erf ((-1 - 0) / √(2 * (v : ℝ))) :=
      TauCeti.Real.neg_one_lt_erf _
    linarith
  linarith


end NullDegeneracyDisproofs

end Papers.arxiv_2309_13183
