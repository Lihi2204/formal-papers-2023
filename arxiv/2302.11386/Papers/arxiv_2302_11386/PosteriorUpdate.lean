module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaohe Luo, Warren B. Powell, "Entropy Minimization for Optimization of Expensive, Unimodal
Functions", arXiv:2302.11386, https://arxiv.org/abs/2302.11386. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_11386.Defs

/-!
# Posterior Density Update and Bayes' Theorem Derivation for SBES

Measure-theoretic posterior density update for the belief over the global maximizer location in
Sampled Belief Entropy Search (SBES) by Xiaohe Luo and Warren B. Powell (`arXiv:2302.11386v1`),
covering the normalizing constants `U_1` and `U_0`, piecewise region likelihoods and posterior
densities, cumulative distribution integrals on measurable subsets of `ℝ`, explicit derivation of
the piecewise posterior densities from Bayes' theorem, normalization to unit integral, and
probability measure instances.

## Main declarations

* **Normalizing constants (Section A)**:
  `sbesNormOne_add_sbesNormZero`, `sbesNormOne_mem_Icc`, `sbesNormZero_mem_Icc`,
  `sbesNormOne_mem_Ioo`, `sbesNormZero_mem_Ioo`.
* **Region likelihoods and piecewise posterior densities (Section B)**:
  `regionLikelihoodOne_add_regionLikelihoodZero`, `regionLikelihoodOne_of_le`,
  `regionLikelihoodOne_of_lt_of_lt`, `regionLikelihoodOne_of_ge`, `regionLikelihoodZero_of_le`,
  `regionLikelihoodZero_of_lt_of_lt`, `regionLikelihoodZero_of_ge`, `regionLikelihoodOne_nonneg`,
  `regionLikelihoodZero_nonneg`, `integrableOn_regionLikelihoodOne_mul`,
  `integrableOn_regionLikelihoodZero_mul`, `sbesPosteriorDensityOne_eq_regionLikelihoodOne_div`,
  `sbesPosteriorDensityZero_eq_regionLikelihoodZero_div`, `sbesPosteriorDensityOne_of_le`,
  `sbesPosteriorDensityOne_of_lt_of_lt`, `sbesPosteriorDensityOne_of_ge`,
  `sbesPosteriorDensityZero_of_le`, `sbesPosteriorDensityZero_of_lt_of_lt`,
  `sbesPosteriorDensityZero_of_ge`, `sbesPosteriorDensityOne_nonneg`,
  `sbesPosteriorDensityZero_nonneg`, `integrableOn_sbesPosteriorDensityOne`,
  `integrableOn_sbesPosteriorDensityZero`.
* **CDF integrals and Bayes' rule derivation (Section C)**:
  `isProbabilityMeasure_withDensity_restrict`, `setIntegral_Iic_eq_cdf`,
  `setIntegral_Ioo_eq_cdf_sub`, `setIntegral_Ici_eq_one_sub_cdf`,
  `integral_regionLikelihoodOne_mul_eq_sbesNormOne`,
  `integral_regionLikelihoodZero_mul_eq_sbesNormZero`, `sbesPosteriorDensityOne_eq_bayes_rule`,
  `sbesPosteriorDensityZero_eq_bayes_rule`.
* **Normalization and posterior probability measures (Section D)**:
  `integral_sbesPosteriorDensityOne_eq_one`, `integral_sbesPosteriorDensityZero_eq_one`,
  `isProbabilityMeasure_sbesPosteriorMeasureOne`, `isProbabilityMeasure_sbesPosteriorMeasureZero`,
  `isProbabilityMeasure_sbesStateMeasure`.

## Source correspondence

Formalizes the posterior belief update from `main.tex`
(`arXiv:2302.11386v1`):
* Section 2.2.3 (`\label{prob_x}`, `\eqref{def_posterior}`, `\eqref{def_yhat}`,
  `\eqref{formula_posterior}`): Bayes' rule derivation via `regionLikelihoodOne`,
  `regionLikelihoodZero`, and normalizing integrals `sbesNormOne`, `sbesNormZero`.
* Section 3.2, item 1 (`\label{five_elements}`, `\eqref{eq:3.1}`, `\eqref{eq:u1}`, `\eqref{eq:3.2}`,
  `\eqref{eq:u0}`): piecewise posterior density formulas `sbesPosteriorDensityOne`,
  `sbesPosteriorDensityZero` and probability measure verification.

## Formalization Notes

None for the posterior update equations themselves; as noted in the piecewise evaluation lemmas
`*_of_ge`, selecting the third region `xR ≤ x` requires `xL < xR` (`h ≠ z`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2302_11386

/-! ### Section A: Normalizing Constants `U_1` and `U_0` -/

private lemma sbesNormZero_eq_one_sub (g gBar : ℝ) (F : ℝ → ℝ) (xL xR : ℝ) :
    sbesNormZero g gBar F xL xR = sbesNormOne (1 - g) (1 - gBar) F xL xR := by
  rw [sbesNormZero_def, sbesNormOne_def]
  ring

/-- The two posterior normalizing constants `sbesNormOne` and `sbesNormZero` sum to `1`. -/
@[simp, grind =]
theorem sbesNormOne_add_sbesNormZero (g gBar : ℝ) (F : ℝ → ℝ) (xL xR : ℝ) :
    sbesNormOne g gBar F xL xR + sbesNormZero g gBar F xL xR = 1 := by
  rw [sbesNormOne_def, sbesNormZero_def]
  ring

/-- When `g, gBar ∈ [0, 1]` and `0 ≤ F xL ≤ F xR ≤ 1`, `sbesNormOne` lies in `[0, 1]`. -/
theorem sbesNormOne_mem_Icc {g gBar : ℝ} {F : ℝ → ℝ} {xL xR : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hgBar : gBar ∈ Set.Icc 0 1)
    (hFL : 0 ≤ F xL) (hFLR : F xL ≤ F xR) (hFR : F xR ≤ 1) :
    sbesNormOne g gBar F xL xR ∈ Set.Icc 0 1 := by
  rw [sbesNormOne_def]
  constructor <;> nlinarith [hg.1, hg.2, hgBar.1, hgBar.2]

/-- When `g, gBar ∈ [0, 1]` and `0 ≤ F xL ≤ F xR ≤ 1`, `sbesNormZero` lies in `[0, 1]`. -/
theorem sbesNormZero_mem_Icc {g gBar : ℝ} {F : ℝ → ℝ} {xL xR : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hgBar : gBar ∈ Set.Icc 0 1)
    (hFL : 0 ≤ F xL) (hFLR : F xL ≤ F xR) (hFR : F xR ≤ 1) :
    sbesNormZero g gBar F xL xR ∈ Set.Icc 0 1 := by
  rw [sbesNormZero_eq_one_sub]
  exact sbesNormOne_mem_Icc ⟨by linarith [hg.2], by linarith [hg.1]⟩
    ⟨by linarith [hgBar.2], by linarith [hgBar.1]⟩ hFL hFLR hFR

private lemma sbesNormOne_pos_of_mem_Ioo {g gBar : ℝ} {F : ℝ → ℝ} {xL xR : ℝ}
    (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hFL : 0 ≤ F xL) (hFLR : F xL ≤ F xR) (hFR : F xR ≤ 1) :
    0 < sbesNormOne g gBar F xL xR := by
  rw [sbesNormOne_def]
  rcases le_or_gt (1 / 3 : ℝ) (F xL) with h1 | h1
  · nlinarith [hg.1, hg.2, hgBar.1, hgBar.2]
  · rcases le_or_gt (1 / 3 : ℝ) (F xR - F xL) with h2 | h2
    · nlinarith [hg.1, hg.2, hgBar.1, hgBar.2]
    · nlinarith [hg.1, hg.2, hgBar.1, hgBar.2]

/-- When `g, gBar ∈ (0, 1)` and `0 ≤ F xL ≤ F xR ≤ 1`, `sbesNormOne` lies strictly in `(0, 1)`. -/
theorem sbesNormOne_mem_Ioo {g gBar : ℝ} {F : ℝ → ℝ} {xL xR : ℝ}
    (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hFL : 0 ≤ F xL) (hFLR : F xL ≤ F xR) (hFR : F xR ≤ 1) :
    sbesNormOne g gBar F xL xR ∈ Set.Ioo 0 1 := by
  have h1 := sbesNormOne_pos_of_mem_Ioo hg hgBar hFL hFLR hFR
  have h0 : 0 < sbesNormZero g gBar F xL xR := by
    rw [sbesNormZero_eq_one_sub]
    exact sbesNormOne_pos_of_mem_Ioo ⟨by linarith [hg.2], by linarith [hg.1]⟩
      ⟨by linarith [hgBar.2], by linarith [hgBar.1]⟩ hFL hFLR hFR
  exact ⟨h1, by linarith [sbesNormOne_add_sbesNormZero g gBar F xL xR]⟩

/-- When `g, gBar ∈ (0, 1)` and `0 ≤ F xL ≤ F xR ≤ 1`, `sbesNormZero` lies strictly in `(0, 1)`. -/
theorem sbesNormZero_mem_Ioo {g gBar : ℝ} {F : ℝ → ℝ} {xL xR : ℝ}
    (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hFL : 0 ≤ F xL) (hFLR : F xL ≤ F xR) (hFR : F xR ≤ 1) :
    sbesNormZero g gBar F xL xR ∈ Set.Ioo 0 1 := by
  rw [sbesNormZero_eq_one_sub]
  exact sbesNormOne_mem_Ioo ⟨by linarith [hg.2], by linarith [hg.1]⟩
    ⟨by linarith [hgBar.2], by linarith [hgBar.1]⟩ hFL hFLR hFR

/-! ### Section B: Region Likelihoods and Piecewise Posterior Densities -/

private lemma regionLikelihoodZero_eq_one_sub (g gBar xL xR x : ℝ) :
    regionLikelihoodZero g gBar xL xR x = regionLikelihoodOne (1 - g) (1 - gBar) xL xR x := by
  rw [regionLikelihoodZero_def, regionLikelihoodOne_def]
  split_ifs <;> ring

/-- The region likelihoods for the two complementary comparative outcomes sum to `1`. -/
@[simp, grind =]
theorem regionLikelihoodOne_add_regionLikelihoodZero (g gBar xL xR x : ℝ) :
    regionLikelihoodOne g gBar xL xR x + regionLikelihoodZero g gBar xL xR x = 1 := by
  rw [regionLikelihoodZero_eq_one_sub, regionLikelihoodOne_def, regionLikelihoodOne_def]
  split_ifs <;> ring

/-- Evaluation of `regionLikelihoodOne` on the left region `x ≤ xL`. -/
theorem regionLikelihoodOne_of_le (g gBar xL xR : ℝ) {x : ℝ} (hx : x ≤ xL) :
    regionLikelihoodOne g gBar xL xR x = 1 - g := by
  rw [regionLikelihoodOne_def, ite_eq_left hx]

/-- Evaluation of `regionLikelihoodOne` on the middle region `xL < x < xR`. -/
theorem regionLikelihoodOne_of_lt_of_lt (g gBar xL xR : ℝ) {x : ℝ}
    (hxL : xL < x) (hxR : x < xR) :
    regionLikelihoodOne g gBar xL xR x = 1 - gBar := by
  rw [regionLikelihoodOne_def]
  split_ifs with h1 h2
  · exact absurd h1 (not_le_of_gt hxL)
  · rfl
  · exact absurd ⟨hxL, hxR⟩ h2

/-- Evaluation of `regionLikelihoodOne` on the right region `xR ≤ x` when `xL < xR`. -/
theorem regionLikelihoodOne_of_ge (g gBar : ℝ) {xL xR x : ℝ}
    (hLR : xL < xR) (hx : xR ≤ x) :
    regionLikelihoodOne g gBar xL xR x = g := by
  rw [regionLikelihoodOne_def]
  split_ifs with h1 h2
  · exact absurd (hLR.trans_le hx) (not_lt.mpr h1)
  · exact absurd hx (not_le_of_gt h2.2)
  · rfl

/-- Evaluation of `regionLikelihoodZero` on the left region `x ≤ xL`. -/
theorem regionLikelihoodZero_of_le (g gBar xL xR : ℝ) {x : ℝ} (hx : x ≤ xL) :
    regionLikelihoodZero g gBar xL xR x = g := by
  rw [regionLikelihoodZero_eq_one_sub, regionLikelihoodOne_of_le (1 - g) (1 - gBar) xL xR hx]
  ring

/-- Evaluation of `regionLikelihoodZero` on the middle region `xL < x < xR`. -/
theorem regionLikelihoodZero_of_lt_of_lt (g gBar xL xR : ℝ) {x : ℝ}
    (hxL : xL < x) (hxR : x < xR) :
    regionLikelihoodZero g gBar xL xR x = gBar := by
  rw [regionLikelihoodZero_eq_one_sub,
    regionLikelihoodOne_of_lt_of_lt (1 - g) (1 - gBar) xL xR hxL hxR]
  ring

/-- Evaluation of `regionLikelihoodZero` on the right region `xR ≤ x` when `xL < xR`. -/
theorem regionLikelihoodZero_of_ge (g gBar : ℝ) {xL xR x : ℝ}
    (hLR : xL < xR) (hx : xR ≤ x) :
    regionLikelihoodZero g gBar xL xR x = 1 - g := by
  rw [regionLikelihoodZero_eq_one_sub, regionLikelihoodOne_of_ge (1 - g) (1 - gBar) hLR hx]

/-- Nonnegativity of `regionLikelihoodOne` when `g, gBar ∈ [0, 1]`. -/
theorem regionLikelihoodOne_nonneg {g gBar : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hgBar : gBar ∈ Set.Icc 0 1) (xL xR x : ℝ) :
    0 ≤ regionLikelihoodOne g gBar xL xR x := by
  rw [regionLikelihoodOne_def]
  split_ifs
  · linarith [hg.2]
  · linarith [hgBar.2]
  · exact hg.1

/-- Nonnegativity of `regionLikelihoodZero` when `g, gBar ∈ [0, 1]`. -/
theorem regionLikelihoodZero_nonneg {g gBar : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hgBar : gBar ∈ Set.Icc 0 1) (xL xR x : ℝ) :
    0 ≤ regionLikelihoodZero g gBar xL xR x := by
  rw [regionLikelihoodZero_eq_one_sub]
  exact regionLikelihoodOne_nonneg ⟨by linarith [hg.2], by linarith [hg.1]⟩
    ⟨by linarith [hgBar.2], by linarith [hgBar.1]⟩ xL xR x

private lemma integrable_piecewise_three {μ : Measure ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (xL xR : ℝ) :
    Integrable ((Set.Iic xL).piecewise f₁ ((Set.Ioo xL xR).piecewise f₂ f₃)) μ := by
  rw [← Set.indicator_add_compl_eq_piecewise, ← Set.indicator_add_compl_eq_piecewise]
  have h23 : Integrable ((Set.Ioo xL xR).indicator f₂ + (Set.Ioo xL xR)ᶜ.indicator f₃) μ :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr h₂.integrableOn).add
      ((integrable_indicator_iff measurableSet_Ioo.compl).mpr h₃.integrableOn)
  exact ((integrable_indicator_iff measurableSet_Iic).mpr h₁.integrableOn).add
    ((integrable_indicator_iff measurableSet_Iic.compl).mpr h23.integrableOn)

/-- Integrability of `x ↦ regionLikelihoodOne g gBar xL xR x * p x` on `X` whenever `p` is
integrable on `X`. -/
theorem integrableOn_regionLikelihoodOne_mul {X : Set ℝ} {p : ℝ → ℝ}
    (hp_int : IntegrableOn p X volume) (g gBar xL xR : ℝ) :
    IntegrableOn (fun x ↦ regionLikelihoodOne g gBar xL xR x * p x) X volume := by
  have hpiece : (fun x ↦ regionLikelihoodOne g gBar xL xR x * p x) =
      (Set.Iic xL).piecewise (fun x ↦ (1 - g) * p x)
        ((Set.Ioo xL xR).piecewise (fun x ↦ (1 - gBar) * p x) (fun x ↦ g * p x)) := by
    ext x
    simp only [regionLikelihoodOne_def, Set.piecewise, Set.mem_Iic, Set.mem_Ioo]
    split_ifs <;> rfl
  rw [hpiece]
  exact integrable_piecewise_three (hp_int.const_mul _) (hp_int.const_mul _) (hp_int.const_mul _)
    xL xR

/-- Integrability of `x ↦ regionLikelihoodZero g gBar xL xR x * p x` on `X` whenever `p` is
integrable on `X`. -/
theorem integrableOn_regionLikelihoodZero_mul {X : Set ℝ} {p : ℝ → ℝ}
    (hp_int : IntegrableOn p X volume) (g gBar xL xR : ℝ) :
    IntegrableOn (fun x ↦ regionLikelihoodZero g gBar xL xR x * p x) X volume := by
  simp_rw [regionLikelihoodZero_eq_one_sub]
  exact integrableOn_regionLikelihoodOne_mul hp_int (1 - g) (1 - gBar) xL xR

/-- Expresses `sbesPosteriorDensityOne` in terms of `regionLikelihoodOne` and `sbesNormOne`. -/
theorem sbesPosteriorDensityOne_eq_regionLikelihoodOne_div (p F : ℝ → ℝ) (g gBar xL xR x : ℝ) :
    sbesPosteriorDensityOne p F g gBar xL xR x =
      regionLikelihoodOne g gBar xL xR x / sbesNormOne g gBar F xL xR * p x := by
  rw [sbesPosteriorDensityOne_def, regionLikelihoodOne_def]
  split_ifs <;> rfl

/-- Expresses `sbesPosteriorDensityZero` in terms of `regionLikelihoodZero` and `sbesNormZero`. -/
theorem sbesPosteriorDensityZero_eq_regionLikelihoodZero_div (p F : ℝ → ℝ) (g gBar xL xR x : ℝ) :
    sbesPosteriorDensityZero p F g gBar xL xR x =
      regionLikelihoodZero g gBar xL xR x / sbesNormZero g gBar F xL xR * p x := by
  rw [sbesPosteriorDensityZero_def, regionLikelihoodZero_def]
  split_ifs <;> rfl

private lemma sbesPosteriorDensityZero_eq_one_sub (p F : ℝ → ℝ) (g gBar xL xR : ℝ) :
    sbesPosteriorDensityZero p F g gBar xL xR =
      sbesPosteriorDensityOne p F (1 - g) (1 - gBar) xL xR := by
  ext x
  rw [sbesPosteriorDensityZero_def, sbesPosteriorDensityOne_def, sbesNormZero_eq_one_sub]
  split_ifs <;> ring

/-- Evaluation of `sbesPosteriorDensityOne` on the left region `x ≤ xL`. -/
theorem sbesPosteriorDensityOne_of_le (p F : ℝ → ℝ) (g gBar xL xR : ℝ) {x : ℝ} (hx : x ≤ xL) :
    sbesPosteriorDensityOne p F g gBar xL xR x =
      (1 - g) / sbesNormOne g gBar F xL xR * p x := by
  rw [sbesPosteriorDensityOne_eq_regionLikelihoodOne_div, regionLikelihoodOne_of_le _ _ _ _ hx]

/-- Evaluation of `sbesPosteriorDensityOne` on the middle region `xL < x < xR`. -/
theorem sbesPosteriorDensityOne_of_lt_of_lt (p F : ℝ → ℝ) (g gBar xL xR : ℝ) {x : ℝ}
    (hxL : xL < x) (hxR : x < xR) :
    sbesPosteriorDensityOne p F g gBar xL xR x =
      (1 - gBar) / sbesNormOne g gBar F xL xR * p x := by
  rw [sbesPosteriorDensityOne_eq_regionLikelihoodOne_div,
    regionLikelihoodOne_of_lt_of_lt _ _ _ _ hxL hxR]

/-- Evaluation of `sbesPosteriorDensityOne` on the right region `xR ≤ x` when `xL < xR`. -/
theorem sbesPosteriorDensityOne_of_ge (p F : ℝ → ℝ) (g gBar : ℝ) {xL xR x : ℝ}
    (hLR : xL < xR) (hx : xR ≤ x) :
    sbesPosteriorDensityOne p F g gBar xL xR x =
      g / sbesNormOne g gBar F xL xR * p x := by
  rw [sbesPosteriorDensityOne_eq_regionLikelihoodOne_div, regionLikelihoodOne_of_ge _ _ hLR hx]

/-- Evaluation of `sbesPosteriorDensityZero` on the left region `x ≤ xL`. -/
theorem sbesPosteriorDensityZero_of_le (p F : ℝ → ℝ) (g gBar xL xR : ℝ) {x : ℝ} (hx : x ≤ xL) :
    sbesPosteriorDensityZero p F g gBar xL xR x =
      g / sbesNormZero g gBar F xL xR * p x := by
  rw [sbesPosteriorDensityZero_eq_regionLikelihoodZero_div, regionLikelihoodZero_of_le _ _ _ _ hx]

/-- Evaluation of `sbesPosteriorDensityZero` on the middle region `xL < x < xR`. -/
theorem sbesPosteriorDensityZero_of_lt_of_lt (p F : ℝ → ℝ) (g gBar xL xR : ℝ) {x : ℝ}
    (hxL : xL < x) (hxR : x < xR) :
    sbesPosteriorDensityZero p F g gBar xL xR x =
      gBar / sbesNormZero g gBar F xL xR * p x := by
  rw [sbesPosteriorDensityZero_eq_regionLikelihoodZero_div,
    regionLikelihoodZero_of_lt_of_lt _ _ _ _ hxL hxR]

/-- Evaluation of `sbesPosteriorDensityZero` on the right region `xR ≤ x` when `xL < xR`. -/
theorem sbesPosteriorDensityZero_of_ge (p F : ℝ → ℝ) (g gBar : ℝ) {xL xR x : ℝ}
    (hLR : xL < xR) (hx : xR ≤ x) :
    sbesPosteriorDensityZero p F g gBar xL xR x =
      (1 - g) / sbesNormZero g gBar F xL xR * p x := by
  rw [sbesPosteriorDensityZero_eq_regionLikelihoodZero_div, regionLikelihoodZero_of_ge _ _ hLR hx]

/-- Nonnegativity of `sbesPosteriorDensityOne` on `X` when `g, gBar ∈ [0, 1]` and
`0 ≤ F xL ≤ F xR ≤ 1`. -/
theorem sbesPosteriorDensityOne_nonneg {X : Set ℝ} {p F : ℝ → ℝ}
    (hp_nn : ∀ x ∈ X, 0 ≤ p x) {g gBar xL xR : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hgBar : gBar ∈ Set.Icc 0 1)
    (hFL : 0 ≤ F xL) (hFLR : F xL ≤ F xR) (hFR : F xR ≤ 1) :
    ∀ x ∈ X, 0 ≤ sbesPosteriorDensityOne p F g gBar xL xR x := by
  have hu : 0 ≤ sbesNormOne g gBar F xL xR := (sbesNormOne_mem_Icc hg hgBar hFL hFLR hFR).1
  intro x hx
  rw [sbesPosteriorDensityOne_eq_regionLikelihoodOne_div]
  exact mul_nonneg (div_nonneg (regionLikelihoodOne_nonneg hg hgBar xL xR x) hu) (hp_nn x hx)

/-- Nonnegativity of `sbesPosteriorDensityZero` on `X` when `g, gBar ∈ [0, 1]` and
`0 ≤ F xL ≤ F xR ≤ 1`. -/
theorem sbesPosteriorDensityZero_nonneg {X : Set ℝ} {p F : ℝ → ℝ}
    (hp_nn : ∀ x ∈ X, 0 ≤ p x) {g gBar xL xR : ℝ}
    (hg : g ∈ Set.Icc 0 1) (hgBar : gBar ∈ Set.Icc 0 1)
    (hFL : 0 ≤ F xL) (hFLR : F xL ≤ F xR) (hFR : F xR ≤ 1) :
    ∀ x ∈ X, 0 ≤ sbesPosteriorDensityZero p F g gBar xL xR x := by
  rw [sbesPosteriorDensityZero_eq_one_sub]
  exact sbesPosteriorDensityOne_nonneg hp_nn
    ⟨by linarith [hg.2], by linarith [hg.1]⟩
    ⟨by linarith [hgBar.2], by linarith [hgBar.1]⟩ hFL hFLR hFR

/-- Lebesgue integrability of `sbesPosteriorDensityOne` on `X` whenever `p` is integrable on `X`. -/
theorem integrableOn_sbesPosteriorDensityOne {X : Set ℝ} {p : ℝ → ℝ}
    (hp_int : IntegrableOn p X volume) (F : ℝ → ℝ) (g gBar xL xR : ℝ) :
    IntegrableOn (sbesPosteriorDensityOne p F g gBar xL xR) X volume := by
  have heq : sbesPosteriorDensityOne p F g gBar xL xR =
      fun x ↦ (regionLikelihoodOne g gBar xL xR x * p x) / sbesNormOne g gBar F xL xR := by
    ext x
    rw [sbesPosteriorDensityOne_eq_regionLikelihoodOne_div, div_mul_eq_mul_div]
  rw [heq]
  exact (integrableOn_regionLikelihoodOne_mul hp_int g gBar xL xR).div_const _

/-- Lebesgue integrability of `sbesPosteriorDensityZero` on `X` whenever `p` is integrable on
`X`. -/
theorem integrableOn_sbesPosteriorDensityZero {X : Set ℝ} {p : ℝ → ℝ}
    (hp_int : IntegrableOn p X volume) (F : ℝ → ℝ) (g gBar xL xR : ℝ) :
    IntegrableOn (sbesPosteriorDensityZero p F g gBar xL xR) X volume := by
  rw [sbesPosteriorDensityZero_eq_one_sub]
  exact integrableOn_sbesPosteriorDensityOne hp_int F (1 - g) (1 - gBar) xL xR

/-! ### Section C: Measure-Theoretic CDF Integrals and Bayes' Rule Derivation -/

/-- A nonnegative integrable density `p` on measurable `X` with unit integral induces a probability
measure `(volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))`. -/
theorem isProbabilityMeasure_withDensity_restrict {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1) :
    IsProbabilityMeasure ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_restrict_of_forall_mem hX hp_nn),
    hp_one, ENNReal.ofReal_one]

/-- On measurable `X`, the set integral of a probability density `p` over `X ∩ (-∞, a]` equals the
cumulative distribution function at `a`. -/
theorem setIntegral_Iic_eq_cdf {X : Set ℝ} {p : ℝ → ℝ} (hX : MeasurableSet X)
    (hp_nn : ∀ x ∈ X, 0 ≤ p x) (hp_int : IntegrableOn p X volume)
    (hp_one : ∫ x in X, p x = 1) (a : ℝ) :
    ∫ x in X ∩ Set.Iic a, p x =
      cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))) a := by
  let μ := (volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_restrict hX hp_nn hp_int hp_one
  have hsub : IntegrableOn p (X ∩ Set.Iic a) volume := hp_int.mono_set Set.inter_subset_left
  have hnn : ∀ᵐ x ∂volume.restrict (X ∩ Set.Iic a), 0 ≤ p x :=
    ae_restrict_of_forall_mem (hX.inter measurableSet_Iic) fun x hx ↦ hp_nn x hx.1
  have hint_nn : 0 ≤ ∫ x in X ∩ Set.Iic a, p x :=
    setIntegral_nonneg (hX.inter measurableSet_Iic) fun x hx ↦ hp_nn x hx.1
  rw [show cdf μ a = μ.real (Set.Iic a) from cdf_eq_real μ a, measureReal_def,
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.inter_comm (Set.Iic a) X, ← ofReal_integral_eq_lintegral_ofReal hsub hnn,
    ENNReal.toReal_ofReal hint_nn]

/-- On measurable `X`, the set integral of a probability density `p` over `X ∩ (xL, xR)` for
`xL ≤ xR` equals `F(xR) - F(xL)`. -/
theorem setIntegral_Ioo_eq_cdf_sub {X : Set ℝ} {p : ℝ → ℝ} (hX : MeasurableSet X)
    (hp_nn : ∀ x ∈ X, 0 ≤ p x) (hp_int : IntegrableOn p X volume)
    (hp_one : ∫ x in X, p x = 1) {xL xR : ℝ} (hLR : xL ≤ xR) :
    ∫ x in X ∩ Set.Ioo xL xR, p x =
      cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))) xR -
        cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))) xL := by
  have hae : (X ∩ Set.Ioo xL xR : Set ℝ) =ᵐ[volume] (X ∩ Set.Ioc xL xR : Set ℝ) :=
    Filter.EventuallyEqSet.inter .rfl Ioo_ae_eq_Ioc
  have hunion : (X ∩ Set.Iic xL) ∪ (X ∩ Set.Ioc xL xR) = X ∩ Set.Iic xR := by
    rw [← Set.inter_union_distrib_left, Set.Iic_union_Ioc_eq_Iic hLR]
  have hdisj : Disjoint (X ∩ Set.Iic xL) (X ∩ Set.Ioc xL xR) :=
    Set.disjoint_of_subset_right Set.inter_subset_right
      (Set.disjoint_of_subset_left Set.inter_subset_right (Set.Iic_disjoint_Ioc le_rfl))
  have hsum := setIntegral_union hdisj (hX.inter measurableSet_Ioc)
    (hp_int.mono_set Set.inter_subset_left) (hp_int.mono_set Set.inter_subset_left)
  rw [hunion, setIntegral_Iic_eq_cdf hX hp_nn hp_int hp_one xL,
    setIntegral_Iic_eq_cdf hX hp_nn hp_int hp_one xR] at hsum
  rw [setIntegral_congr_set hae]
  linarith

/-- On measurable `X`, the set integral of a probability density `p` over `X ∩ [a, ∞)` equals
`1 - F(a)`. -/
theorem setIntegral_Ici_eq_one_sub_cdf {X : Set ℝ} {p : ℝ → ℝ} (hX : MeasurableSet X)
    (hp_nn : ∀ x ∈ X, 0 ≤ p x) (hp_int : IntegrableOn p X volume)
    (hp_one : ∫ x in X, p x = 1) (a : ℝ) :
    ∫ x in X ∩ Set.Ici a, p x =
      1 - cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))) a := by
  have hae : (X ∩ Set.Ici a : Set ℝ) =ᵐ[volume] (X ∩ Set.Ioi a : Set ℝ) :=
    Filter.EventuallyEqSet.inter .rfl Ioi_ae_eq_Ici.symm
  have hunion : (X ∩ Set.Iic a) ∪ (X ∩ Set.Ioi a) = X := by
    rw [← Set.inter_union_distrib_left, Set.Iic_union_Ioi, Set.inter_univ]
  have hdisj : Disjoint (X ∩ Set.Iic a) (X ∩ Set.Ioi a) :=
    Set.disjoint_of_subset_right Set.inter_subset_right
      (Set.disjoint_of_subset_left Set.inter_subset_right (Set.Iic_disjoint_Ioi le_rfl))
  have hsum := setIntegral_union hdisj (hX.inter measurableSet_Ioi)
    (hp_int.mono_set Set.inter_subset_left) (hp_int.mono_set Set.inter_subset_left)
  rw [hunion, hp_one, setIntegral_Iic_eq_cdf hX hp_nn hp_int hp_one a] at hsum
  rw [setIntegral_congr_set hae]
  linarith

private lemma setIntegral_three_regions {X : Set ℝ} {φ : ℝ → ℝ} (hX : MeasurableSet X)
    (hφ : IntegrableOn φ X volume) {xL xR : ℝ} (hLR : xL < xR) :
    ∫ x in X, φ x =
      (∫ x in X ∩ Set.Iic xL, φ x) + (∫ x in X ∩ Set.Ioo xL xR, φ x) +
        (∫ x in X ∩ Set.Ici xR, φ x) := by
  let A₁ := X ∩ Set.Iic xL
  let A₂ := X ∩ Set.Ioo xL xR
  let A₃ := X ∩ Set.Ici xR
  have hd12 : Disjoint A₁ A₂ := Set.disjoint_iff.mpr fun x ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦
    not_lt_of_ge h1 h2.1
  have hd12_3 : Disjoint (A₁ ∪ A₂) A₃ := Set.disjoint_iff.mpr fun x ⟨h12, ⟨_, h3⟩⟩ ↦ by
    rcases h12 with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact not_lt_of_ge (h3.trans h1) hLR
    · exact not_lt_of_ge h3 h2.2
  have hunion : (A₁ ∪ A₂) ∪ A₃ = X := by
    ext x
    simp only [A₁, A₂, A₃, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ici]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · rcases le_or_gt x xL with h1 | h1
      · exact Or.inl (Or.inl ⟨hx, h1⟩)
      · rcases lt_or_ge x xR with h2 | h2
        · exact Or.inl (Or.inr ⟨hx, h1, h2⟩)
        · exact Or.inr ⟨hx, h2⟩
  conv_lhs => rw [← hunion]
  rw [setIntegral_union hd12_3 (hX.inter measurableSet_Ici)
      ((hφ.mono_set Set.inter_subset_left).union (hφ.mono_set Set.inter_subset_left))
      (hφ.mono_set Set.inter_subset_left),
    setIntegral_union hd12 (hX.inter measurableSet_Ioo)
      (hφ.mono_set Set.inter_subset_left) (hφ.mono_set Set.inter_subset_left)]

/-- Marginal likelihood integral for comparative outcome `yHat = 1`: integrating
`regionLikelihoodOne g gBar xL xR x * p x` against Lebesgue measure over measurable `X` yields
`sbesNormOne g gBar (cdf μ) xL xR`. -/
theorem integral_regionLikelihoodOne_mul_eq_sbesNormOne {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    (g gBar : ℝ) {xL xR : ℝ} (hLR : xL < xR) :
    ∫ x in X, regionLikelihoodOne g gBar xL xR x * p x =
      sbesNormOne g gBar
        (cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x)))) xL xR := by
  let F : ℝ → ℝ := cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x)))
  rw [setIntegral_three_regions hX (integrableOn_regionLikelihoodOne_mul hp_int g gBar xL xR) hLR]
  have h1 : ∫ x in X ∩ Set.Iic xL, regionLikelihoodOne g gBar xL xR x * p x =
      (1 - g) * F xL := by
    have hcongr : Set.EqOn (fun x ↦ regionLikelihoodOne g gBar xL xR x * p x)
        (fun x ↦ (1 - g) * p x) (X ∩ Set.Iic xL) := fun x hx ↦ by
      dsimp only
      rw [regionLikelihoodOne_of_le g gBar xL xR hx.2]
    rw [setIntegral_congr_fun (hX.inter measurableSet_Iic) hcongr, integral_const_mul,
      setIntegral_Iic_eq_cdf hX hp_nn hp_int hp_one xL]
  have h2 : ∫ x in X ∩ Set.Ioo xL xR, regionLikelihoodOne g gBar xL xR x * p x =
      (1 - gBar) * (F xR - F xL) := by
    have hcongr : Set.EqOn (fun x ↦ regionLikelihoodOne g gBar xL xR x * p x)
        (fun x ↦ (1 - gBar) * p x) (X ∩ Set.Ioo xL xR) := fun x hx ↦ by
      dsimp only
      rw [regionLikelihoodOne_of_lt_of_lt g gBar xL xR hx.2.1 hx.2.2]
    rw [setIntegral_congr_fun (hX.inter measurableSet_Ioo) hcongr, integral_const_mul,
      setIntegral_Ioo_eq_cdf_sub hX hp_nn hp_int hp_one hLR.le]
  have h3 : ∫ x in X ∩ Set.Ici xR, regionLikelihoodOne g gBar xL xR x * p x =
      g * (1 - F xR) := by
    have hcongr : Set.EqOn (fun x ↦ regionLikelihoodOne g gBar xL xR x * p x)
        (fun x ↦ g * p x) (X ∩ Set.Ici xR) := fun x hx ↦ by
      dsimp only
      rw [regionLikelihoodOne_of_ge g gBar hLR hx.2]
    rw [setIntegral_congr_fun (hX.inter measurableSet_Ici) hcongr, integral_const_mul,
      setIntegral_Ici_eq_one_sub_cdf hX hp_nn hp_int hp_one xR]
  rw [h1, h2, h3, sbesNormOne_def]

/-- Marginal likelihood integral for comparative outcome `yHat = 0`: integrating
`regionLikelihoodZero g gBar xL xR x * p x` against Lebesgue measure over measurable `X` yields
`sbesNormZero g gBar (cdf μ) xL xR`. -/
theorem integral_regionLikelihoodZero_mul_eq_sbesNormZero {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    (g gBar : ℝ) {xL xR : ℝ} (hLR : xL < xR) :
    ∫ x in X, regionLikelihoodZero g gBar xL xR x * p x =
      sbesNormZero g gBar
        (cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x)))) xL xR := by
  simp_rw [regionLikelihoodZero_eq_one_sub]
  rw [integral_regionLikelihoodOne_mul_eq_sbesNormOne hX hp_nn hp_int hp_one (1 - g) (1 - gBar) hLR,
    sbesNormZero_eq_one_sub]

/-- Explicit Bayes' rule identity for `sbesPosteriorDensityOne`: when `F` is the prior CDF induced
by density `p` on measurable `X` and `xL < xR`, the piecewise density equals the normalized product
of `regionLikelihoodOne` and `p`. -/
theorem sbesPosteriorDensityOne_eq_bayes_rule {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    (g gBar : ℝ) {xL xR : ℝ} (hLR : xL < xR) (x : ℝ) :
    sbesPosteriorDensityOne p
        (cdf ((volume.restrict X).withDensity (fun t ↦ ENNReal.ofReal (p t))))
        g gBar xL xR x =
      regionLikelihoodOne g gBar xL xR x * p x /
        ∫ t in X, regionLikelihoodOne g gBar xL xR t * p t := by
  rw [integral_regionLikelihoodOne_mul_eq_sbesNormOne hX hp_nn hp_int hp_one g gBar hLR,
    sbesPosteriorDensityOne_eq_regionLikelihoodOne_div, div_mul_eq_mul_div]

/-- Explicit Bayes' rule identity for `sbesPosteriorDensityZero`: when `F` is the prior CDF induced
by density `p` on measurable `X` and `xL < xR`, the piecewise density equals the normalized product
of `regionLikelihoodZero` and `p`. -/
theorem sbesPosteriorDensityZero_eq_bayes_rule {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    (g gBar : ℝ) {xL xR : ℝ} (hLR : xL < xR) (x : ℝ) :
    sbesPosteriorDensityZero p
        (cdf ((volume.restrict X).withDensity (fun t ↦ ENNReal.ofReal (p t))))
        g gBar xL xR x =
      regionLikelihoodZero g gBar xL xR x * p x /
        ∫ t in X, regionLikelihoodZero g gBar xL xR t * p t := by
  rw [integral_regionLikelihoodZero_mul_eq_sbesNormZero hX hp_nn hp_int hp_one g gBar hLR,
    sbesPosteriorDensityZero_eq_regionLikelihoodZero_div, div_mul_eq_mul_div]

/-! ### Section D: Normalization and Posterior Probability Measures -/

/-- For any probability density `p` on measurable `X`, `g, gBar ∈ (0, 1)`, and `xL < xR`, the
updated posterior density `sbesPosteriorDensityOne` integrates to `1` over `X`. -/
theorem integral_sbesPosteriorDensityOne_eq_one {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    {g gBar xL xR : ℝ} (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hLR : xL < xR) :
    ∫ x in X, sbesPosteriorDensityOne p
      (cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))))
      g gBar xL xR x = 1 := by
  let μ := (volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hu : sbesNormOne g gBar (cdf μ) xL xR ∈ Set.Ioo 0 1 :=
    sbesNormOne_mem_Ioo hg hgBar (cdf_nonneg μ xL) (monotone_cdf μ hLR.le) (cdf_le_one μ xR)
  simp_rw [sbesPosteriorDensityOne_eq_bayes_rule hX hp_nn hp_int hp_one g gBar hLR]
  rw [integral_div,
    integral_regionLikelihoodOne_mul_eq_sbesNormOne hX hp_nn hp_int hp_one g gBar hLR,
    div_self hu.1.ne']

/-- For any probability density `p` on measurable `X`, `g, gBar ∈ (0, 1)`, and `xL < xR`, the
updated posterior density `sbesPosteriorDensityZero` integrates to `1` over `X`. -/
theorem integral_sbesPosteriorDensityZero_eq_one {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    {g gBar xL xR : ℝ} (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hLR : xL < xR) :
    ∫ x in X, sbesPosteriorDensityZero p
      (cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))))
      g gBar xL xR x = 1 := by
  rw [sbesPosteriorDensityZero_eq_one_sub]
  exact integral_sbesPosteriorDensityOne_eq_one hX hp_nn hp_int hp_one
    ⟨by linarith [hg.2], by linarith [hg.1]⟩
    ⟨by linarith [hgBar.2], by linarith [hgBar.1]⟩ hLR

/-- The posterior measure `sbesPosteriorMeasureOne` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_sbesPosteriorMeasureOne {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    {g gBar xL xR : ℝ} (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hLR : xL < xR) :
    IsProbabilityMeasure (sbesPosteriorMeasureOne X p
      (cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))))
      g gBar xL xR) := by
  let μ := (volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))
  rw [sbesPosteriorMeasureOne_def]
  exact isProbabilityMeasure_withDensity_restrict hX
    (sbesPosteriorDensityOne_nonneg hp_nn ⟨hg.1.le, hg.2.le⟩ ⟨hgBar.1.le, hgBar.2.le⟩
      (cdf_nonneg μ xL) (monotone_cdf μ hLR.le) (cdf_le_one μ xR))
    (integrableOn_sbesPosteriorDensityOne hp_int (cdf μ) g gBar xL xR)
    (integral_sbesPosteriorDensityOne_eq_one hX hp_nn hp_int hp_one hg hgBar hLR)

/-- The posterior measure `sbesPosteriorMeasureZero` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_sbesPosteriorMeasureZero {X : Set ℝ} {p : ℝ → ℝ}
    (hX : MeasurableSet X) (hp_nn : ∀ x ∈ X, 0 ≤ p x)
    (hp_int : IntegrableOn p X volume) (hp_one : ∫ x in X, p x = 1)
    {g gBar xL xR : ℝ} (hg : g ∈ Set.Ioo 0 1) (hgBar : gBar ∈ Set.Ioo 0 1)
    (hLR : xL < xR) :
    IsProbabilityMeasure (sbesPosteriorMeasureZero X p
      (cdf ((volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))))
      g gBar xL xR) := by
  let μ := (volume.restrict X).withDensity (fun x ↦ ENNReal.ofReal (p x))
  rw [sbesPosteriorMeasureZero_def]
  exact isProbabilityMeasure_withDensity_restrict hX
    (sbesPosteriorDensityZero_nonneg hp_nn ⟨hg.1.le, hg.2.le⟩ ⟨hgBar.1.le, hgBar.2.le⟩
      (cdf_nonneg μ xL) (monotone_cdf μ hLR.le) (cdf_le_one μ xR))
    (integrableOn_sbesPosteriorDensityZero hp_int (cdf μ) g gBar xL xR)
    (integral_sbesPosteriorDensityZero_eq_one hX hp_nn hp_int hp_one hg hgBar hLR)

/-- For measurable `X`, `S.measure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_sbesStateMeasure {ι : Type*} [Fintype ι] {X : Set ℝ}
    (hX : MeasurableSet X) (S : SBESState ι X) :
    IsProbabilityMeasure S.measure := by
  rw [SBESState.measure_def]
  exact isProbabilityMeasure_withDensity_restrict hX S.density_nonneg S.density_integrable
    S.density_integral_one

end Papers.arxiv_2302_11386
