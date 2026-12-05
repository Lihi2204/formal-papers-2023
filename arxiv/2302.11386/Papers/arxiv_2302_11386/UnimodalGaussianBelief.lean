module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaohe Luo, Warren B. Powell, "Entropy Minimization for Optimization of Expensive, Unimodal
Functions", arXiv:2302.11386, https://arxiv.org/abs/2302.11386. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_11386.Defs

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Unimodal Optimization, Gaussian Noise Model, Region Probabilities, and Sampled Beliefs

Foundational theory under standard Lean axioms for the Sampled Belief Entropy Search (SBES)
framework of Xiaohe Luo and Warren B. Powell (`arXiv:2302.11386v1`), covering strict and weak
unimodality, elimination properties, the additive Gaussian observation noise model and expected
final-reward bound, region assignment probabilities and truth tables, Erratum 1 counterexamples,
and the sampled-belief Bayesian updating formulas.

## Main declarations

* **Unimodality, elimination, and noise ratio (Section A)**:
  `IsStrictUnimodalOn.isMaxOn`, `IsStrictUnimodalOn.eq_of_isMaxOn`,
  `IsStrictUnimodalOn.isUnimodalAt`, `IsUnimodalAt.lt_of_lt`, `IsUnimodalAt.le_of_le_left`,
  `IsUnimodalAt.le_of_le_right`, `IsStrictUnimodalOn.lt_of_le_of_lt`,
  `IsStrictUnimodalOn.lt_of_lt`, `IsStrictUnimodalOn.lt_of_le_left`,
  `IsStrictUnimodalOn.lt_of_le_right`, `noiseRatio_nonneg`, `noiseRatio_pos`.
* **Gaussian noise model and objective (Section B)**:
  `mean_eq_of_hasLaw_gaussianReal`, `variance_eq_of_hasLaw_gaussianReal`,
  `hasLaw_add_const_gaussianReal`, `unbiased_and_homoscedastic_of_gaussianNoise`,
  `isMaxOn_expectation_of_isStrictUnimodalOn`, `eq_of_isMaxOn_expectation`,
  `expectedFinalReward_le_max`, `hasLaw_sub_of_indepFun_gaussianReal`,
  `measureReal_gt_of_indepFun_gaussianReal`, `measureReal_le_of_indepFun_gaussianReal`,
  `measureReal_gt_add_measureReal_le_eq_one`.
* **Region assignment probabilities, truth tables, and Erratum 1 (Section C)**:
  `regionCorrectProb_eq_cdf`, `regionCorrectProb_symm`, `half_le_regionCorrectProb`,
  `regionCorrectProb_lt_one`, `measureReal_eq_regionCorrectProb_of_gt`,
  `measureReal_eq_regionCorrectProb_of_le`, `measureReal_gt_eq_regionCorrectProb_of_le_left`,
  `measureReal_le_eq_regionCorrectProb_of_ge_right`, `middleRegionProb_symm`,
  `middleRegionProb_mem_Ioo`, `middleRegionProb_eq_measureReal_gt_of_lt_lt`,
  `measureReal_le_eq_one_sub_middleRegionProb_of_lt_lt`,
  `exists_strictUnimodal_le_left_not_f_left_le_right`,
  `exists_strictUnimodal_ge_right_not_f_right_le_left`.
* **Sampled belief model and Bayesian updates (Section D)**:
  `sampledBeliefApprox_le_of_le`, `le_sampledBeliefApprox_of_le`, `uniformBelief_pos`,
  `sum_uniformBelief`, `bayesUpdateDenom_pos`, `bayesUpdateWeights_nonneg`,
  `sum_bayesUpdateWeights`, `bayesUpdateWeights_pos`, `curveCorrectProb_eq_cdf_abs`,
  `curveCorrectProb_symm`, `half_le_curveCorrectProb`, `curveCorrectProb_lt_one`,
  `updatedCorrectProb_symm`, `half_le_updatedCorrectProb`, `updatedCorrectProb_lt_one`,
  `condThetaProb_nonneg`, `sum_condThetaProb_of_nonempty`, `updatedMiddleProb_nonneg`,
  `updatedMiddleProb_le_one`, `updatedMiddleProb_mem_Ioo`.

## Source correspondence

Formalizes Sections 2.1, 2.2.1, 2.2.2, and Section 3.2 (items 3-4) of
`main.tex` (`arXiv:2302.11386v1`):
* `\label{problem_def}` (Section 2.1, items (1)-(3) and `\eqref{final_reward}`) and
  `\eqref{eq:noise_ratio}` (Section 5.1).
* `\label{prob_assign}` (Section 2.2.2, `\eqref{eq:g_fun}`, `\eqref{eq:2}`, truth tables 1-2).
* `\label{sample_belief}` (Section 2.2.1, `\eqref{def:prob_theta}`-`\eqref{update_sample_belief}`)
  and `\label{five_elements}` (Section 3.2, items 3-4 for `g_k`, `g^{n+1}`, `\bar{g}^{n+1}`).

## Formalization Notes

* Section 2.2.2 (`\label{prob_assign}`, line 216 of `main.tex`, `arXiv:2302.11386v1`): the remark
  justifying the second truth table reverses both inequalities, stating that `{x^* ≤ x_l}`
  implies `{f(x_l) ≤ f(x_r)}` and `{x_r ≤ x^*}` implies `{f(x_r) ≤ f(x_l)}`. On strictly
  unimodal functions with `x_l < x_r`, `{x^* ≤ x_l}` instead implies `f(x_r) < f(x_l)` and
  `{x_r ≤ x^*}` implies `f(x_l) < f(x_r)` (matching the truth table itself). Both claims are
  refuted by `exists_strictUnimodal_le_left_not_f_left_le_right` and
  `exists_strictUnimodal_ge_right_not_f_right_le_left` on `f(x) = 1 - (x - c)^2` over `[0, 1]`.
  The prose also writes `x_r ≤ x^* ≤ x_r` in place of `x_l < x^* < x_r`, and requires `x_l < x_r`
  for `f(x_l) ≤ f(x_r) ⟹ x_l < x^*`.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2302_11386

/-! ### Section A: Strict and Weak Unimodality, Elimination, and Noise Ratio -/

/-- A strictly unimodal function on `X` at `xStar` attains its global maximum on `X` at
`xStar`. -/
theorem IsStrictUnimodalOn.isMaxOn {f : ℝ → ℝ} {X : Set ℝ} {xStar : ℝ}
    (h : IsStrictUnimodalOn f X xStar) : IsMaxOn f X xStar := by
  obtain ⟨hxStar, hmono, hanti⟩ := (isStrictUnimodalOn_iff f X xStar).mp h
  intro x hx
  rcases le_total x xStar with hle | hle
  · exact hmono.monotoneOn ⟨hx, hle⟩ ⟨hxStar, le_rfl⟩ hle
  · exact hanti.antitoneOn ⟨hxStar, le_rfl⟩ ⟨hx, hle⟩ hle

/-- A strictly unimodal function on `X` has a unique global maximizer on `X`. -/
theorem IsStrictUnimodalOn.eq_of_isMaxOn {f : ℝ → ℝ} {X : Set ℝ} {xStar x : ℝ}
    (h : IsStrictUnimodalOn f X xStar) (hx : x ∈ X) (hmax : IsMaxOn f X x) : x = xStar := by
  obtain ⟨hxStar, hmono, hanti⟩ := (isStrictUnimodalOn_iff f X xStar).mp h
  have hle : f xStar ≤ f x := hmax hxStar
  rcases lt_trichotomy x xStar with hlt | rfl | hgt
  · exact absurd (hmono ⟨hx, hlt.le⟩ ⟨hxStar, le_rfl⟩ hlt) (not_lt_of_ge hle)
  · rfl
  · exact absurd (hanti ⟨hxStar, le_rfl⟩ ⟨hx, hgt.le⟩ hgt) (not_lt_of_ge hle)

/-- Global strict unimodality on `Set.univ` implies weak unimodality `IsUnimodalAt`. -/
theorem IsStrictUnimodalOn.isUnimodalAt {f : ℝ → ℝ} {xStar : ℝ}
    (h : IsStrictUnimodalOn f Set.univ xStar) : IsUnimodalAt f xStar := by
  obtain ⟨_, hmono, hanti⟩ := (isStrictUnimodalOn_iff f Set.univ xStar).mp h
  exact (isUnimodalAt_def f xStar).mpr
    ⟨by simpa using hmono.monotoneOn, by simpa using hanti.antitoneOn⟩

/-- Unimodal elimination for `IsUnimodalAt`: if `x ≤ y` and `f y < f x`, then `xStar < y`. -/
theorem IsUnimodalAt.lt_of_lt {f : ℝ → ℝ} {xStar x y : ℝ}
    (h : IsUnimodalAt f xStar) (hxy : x ≤ y) (hf : f y < f x) : xStar < y := by
  by_contra hle
  have hy : y ≤ xStar := not_lt.mp hle
  exact not_le_of_gt hf (((isUnimodalAt_def f xStar).mp h).1 (hxy.trans hy) hy hxy)

/-- Weak unimodality is antitone to the right of the mode: if `m₀ ≤ x ≤ y`, then `g y ≤ g x`. -/
theorem IsUnimodalAt.le_of_le_left {g : ℝ → ℝ} {m₀ x y : ℝ}
    (hg : IsUnimodalAt g m₀) (hm : m₀ ≤ x) (hxy : x ≤ y) : g y ≤ g x :=
  ((isUnimodalAt_def g m₀).mp hg).2 hm (hm.trans hxy) hxy

/-- Weak unimodality is monotone to the left of the mode: if `x ≤ y ≤ m₀`, then `g x ≤ g y`. -/
theorem IsUnimodalAt.le_of_le_right {g : ℝ → ℝ} {m₀ x y : ℝ}
    (hg : IsUnimodalAt g m₀) (hxy : x ≤ y) (hm : y ≤ m₀) : g x ≤ g y :=
  ((isUnimodalAt_def g m₀).mp hg).1 (hxy.trans hm) hm hxy

/-- Strict unimodal elimination on `X`: if `x < y` and `f x ≤ f y`, then `x < xStar`. -/
theorem IsStrictUnimodalOn.lt_of_le_of_lt {f : ℝ → ℝ} {X : Set ℝ} {xStar x y : ℝ}
    (h : IsStrictUnimodalOn f X xStar) (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x < y) (hf : f x ≤ f y) : x < xStar := by
  obtain ⟨_, _, hanti⟩ := (isStrictUnimodalOn_iff f X xStar).mp h
  by_contra hle
  have hxStar : xStar ≤ x := not_lt.mp hle
  exact not_le_of_gt (hanti ⟨hx, hxStar⟩ ⟨hy, hxStar.trans hxy.le⟩ hxy) hf

/-- Strict unimodal elimination on `X`: if `x ≤ y` and `f y < f x`, then `xStar < y`. -/
theorem IsStrictUnimodalOn.lt_of_lt {f : ℝ → ℝ} {X : Set ℝ} {xStar x y : ℝ}
    (h : IsStrictUnimodalOn f X xStar) (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≤ y) (hf : f y < f x) : xStar < y := by
  obtain ⟨_, hmono, _⟩ := (isStrictUnimodalOn_iff f X xStar).mp h
  by_contra hle
  have hyStar : y ≤ xStar := not_lt.mp hle
  exact not_le_of_gt hf (hmono.monotoneOn ⟨hx, hxy.trans hyStar⟩ ⟨hy, hyStar⟩ hxy)

/-- On the right of the maximizer (`xStar ≤ x < y`), a strictly unimodal function satisfies
`f y < f x`. -/
theorem IsStrictUnimodalOn.lt_of_le_left {f : ℝ → ℝ} {X : Set ℝ} {xStar x y : ℝ}
    (h : IsStrictUnimodalOn f X xStar) (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x < y) (hle : xStar ≤ x) : f y < f x := by
  obtain ⟨_, _, hanti⟩ := (isStrictUnimodalOn_iff f X xStar).mp h
  exact hanti ⟨hx, hle⟩ ⟨hy, hle.trans hxy.le⟩ hxy

/-- On the left of the maximizer (`x < y ≤ xStar`), a strictly unimodal function satisfies
`f x < f y`. -/
theorem IsStrictUnimodalOn.lt_of_le_right {f : ℝ → ℝ} {X : Set ℝ} {xStar x y : ℝ}
    (h : IsStrictUnimodalOn f X xStar) (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x < y) (hle : y ≤ xStar) : f x < f y := by
  obtain ⟨_, hmono, _⟩ := (isStrictUnimodalOn_iff f X xStar).mp h
  exact hmono ⟨hx, hxy.le.trans hle⟩ ⟨hy, hle⟩ hxy

/-- Nonnegativity of `noiseRatio` when `0 ≤ σ`. -/
theorem noiseRatio_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (fMax fMin : ℝ) :
    0 ≤ noiseRatio σ fMax fMin := by
  rw [noiseRatio_def]
  exact div_nonneg hσ (abs_nonneg _)

/-- Strict positivity of `noiseRatio` when `0 < σ` and `fMax ≠ fMin`. -/
theorem noiseRatio_pos {σ fMax fMin : ℝ} (hσ : 0 < σ) (hf : fMax ≠ fMin) :
    0 < noiseRatio σ fMax fMin := by
  rw [noiseRatio_def]
  exact div_pos hσ (abs_pos.mpr (sub_ne_zero.mpr hf))

/-! ### Section B: Gaussian Noise Model and Optimization Objective -/

/-- A random variable with Gaussian law `gaussianReal m v` has expectation `m`. -/
theorem mean_eq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) :
    ∫ ω, X ω ∂P = m := by
  rw [hX.integral_eq, integral_id_gaussianReal]

/-- A random variable with Gaussian law `gaussianReal m v` has variance `v`. -/
theorem variance_eq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) P) :
    Var[X; P] = v := by
  rw [hX.variance_eq, variance_id_gaussianReal]

/-- Adding a deterministic value `f x` to centered Gaussian noise `N(0, σ²)` yields a Gaussian
observation `N(f x, σ²)`. -/
theorem hasLaw_add_const_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : Ω → ℝ} {σ : ℝ} (f : ℝ → ℝ) (x : ℝ)
    (heps : HasLaw eps (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ f x + eps ω) (gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩) P := by
  simpa only [zero_add] using gaussianReal_const_add heps (f x)

/-- Under additive `N(0, σ²)` noise, observations are unbiased (`E[f x + eps x] = f x`) and
homoscedastic with constant variance `σ²`. -/
theorem unbiased_and_homoscedastic_of_gaussianNoise {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ → ℝ} {X : Set ℝ} {eps : ℝ → Ω → ℝ} {σ : ℝ}
    (heps : ∀ x ∈ X, HasLaw (eps x) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    (∀ x ∈ X, ∫ ω, (f x + eps x ω) ∂P = f x) ∧
      (∀ x ∈ X, Var[fun ω ↦ f x + eps x ω; P] = σ ^ 2) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact mean_eq_of_hasLaw_gaussianReal (hasLaw_add_const_gaussianReal f x (heps x hx))
  · exact (variance_eq_of_hasLaw_gaussianReal
      (hasLaw_add_const_gaussianReal f x (heps x hx))).trans rfl

/-- Under unbiased noisy observations of a strictly unimodal function `f` on `X` with mode
`xStar`, the expected observation `x ↦ E[fHat x]` attains its maximum on `X` at `xStar`. -/
theorem isMaxOn_expectation_of_isStrictUnimodalOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {X : Set ℝ} {xStar : ℝ}
    (hf : IsStrictUnimodalOn f X xStar) (hunb : ∀ x ∈ X, ∫ ω, fHat x ω ∂P = f x) :
    IsMaxOn (fun x ↦ ∫ ω, fHat x ω ∂P) X xStar := by
  have hxStar : xStar ∈ X := ((isStrictUnimodalOn_iff f X xStar).mp hf).1
  rw [isMaxOn_iff]
  intro x hx
  rw [hunb x hx, hunb xStar hxStar]
  exact hf.isMaxOn hx

/-- Under unbiased noisy observations of a strictly unimodal function `f` on `X` with mode
`xStar`, any maximizer `x ∈ X` of `y ↦ E[fHat y]` equals `xStar`. -/
theorem eq_of_isMaxOn_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {X : Set ℝ} {xStar x : ℝ}
    (hf : IsStrictUnimodalOn f X xStar) (hunb : ∀ y ∈ X, ∫ ω, fHat y ω ∂P = f y)
    (hx : x ∈ X) (hmax : IsMaxOn (fun y ↦ ∫ ω, fHat y ω ∂P) X x) : x = xStar := by
  refine hf.eq_of_isMaxOn hx ?_
  rw [isMaxOn_iff] at hmax ⊢
  intro y hy
  rw [← hunb y hy, ← hunb x hx]
  exact hmax y hy

/-- For Gaussian observations `fHat x ~ N(f x, v)` of a strictly unimodal function `f` on `X` at
`xStar`, any candidate solution `xPiN ∈ X` satisfies `E[fHat xPiN] ≤ f xStar`, with equality if
and only if `xPiN = xStar`. -/
theorem expectedFinalReward_le_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {X : Set ℝ} {xStar xPiN : ℝ} {v : ℝ≥0}
    (hf : IsStrictUnimodalOn f X xStar)
    (hgauss : ∀ x ∈ X, HasLaw (fHat x) (gaussianReal (f x) v) P) (hxPiN : xPiN ∈ X) :
    ∫ ω, fHat xPiN ω ∂P ≤ f xStar ∧ (∫ ω, fHat xPiN ω ∂P = f xStar ↔ xPiN = xStar) := by
  have hunb : ∀ x ∈ X, ∫ ω, fHat x ω ∂P = f x :=
    fun x hx ↦ mean_eq_of_hasLaw_gaussianReal (hgauss x hx)
  have hxStar : xStar ∈ X := ((isStrictUnimodalOn_iff f X xStar).mp hf).1
  refine ⟨?_, ⟨fun heq ↦ ?_, ?_⟩⟩
  · rw [hunb xPiN hxPiN]
    exact hf.isMaxOn hxPiN
  · refine eq_of_isMaxOn_expectation hf hunb hxPiN ?_
    rw [isMaxOn_iff]
    intro y hy
    rw [hunb y hy, heq]
    exact hf.isMaxOn hy
  · rintro rfl
    exact hunb xPiN hxPiN

/-- The difference of two independent Gaussian random variables with laws `N(m₁, v₁)` and
`N(m₂, v₂)` has Gaussian law `N(m₁ - m₂, v₁ + v₂)`. -/
theorem hasLaw_sub_of_indepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    HasLaw (fun ω ↦ X ω - Y ω) (gaussianReal (m₁ - m₂) (v₁ + v₂)) P := by
  have hsub : HasLaw (fun ω ↦ X ω + -Y ω) (gaussianReal m₁ v₁ ∗ gaussianReal (-m₂) v₂) P :=
    hXY.neg_right.hasLaw_fun_add hX (gaussianReal_neg hY)
  simpa [sub_eq_add_neg, gaussianReal_conv_gaussianReal] using hsub

private lemma var_add_sq_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    (⟨σ ^ 2, sq_nonneg σ⟩ + ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by
  have hv : (0 : ℝ≥0) < ⟨σ ^ 2, sq_nonneg σ⟩ := by exact_mod_cast sq_pos_of_pos hσ
  exact (add_pos hv hv).ne'

private lemma sqrt_var_add_sq {σ : ℝ} (hσ : 0 < σ) :
    √((⟨σ ^ 2, sq_nonneg σ⟩ + ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) = √2 * σ := by
  have hsum : ((⟨σ ^ 2, sq_nonneg σ⟩ + ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) = 2 * σ ^ 2 := by
    change σ ^ 2 + σ ^ 2 = 2 * σ ^ 2
    ring
  rw [hsum, Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]

/-- For independent Gaussian observations `X ~ N(m₁, σ²)` and `Y ~ N(m₂, σ²)` with `0 < σ`,
the probability `P(X > Y)` equals `Φ((m₁ - m₂) / (√2 * σ))`. -/
theorem measureReal_gt_of_indepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {m₁ m₂ σ : ℝ} (hσ : 0 < σ) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw Y (gaussianReal m₂ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {ω | X ω > Y ω} = cdf (gaussianReal 0 1) ((m₁ - m₂) / (√2 * σ)) := by
  have hsub := hasLaw_sub_of_indepFun_gaussianReal hXY hX hY
  have hset : {ω | X ω > Y ω} = {ω | (X ω - Y ω) ∈ Set.Ioi (0 : ℝ)} := by
    ext ω; simp [sub_pos]
  rw [hset, hsub.measureReal_eq (p := fun t : ℝ ↦ t ∈ Set.Ioi (0 : ℝ)) measurableSet_Ioi]
  change (gaussianReal (m₁ - m₂) (⟨σ ^ 2, sq_nonneg σ⟩ + ⟨σ ^ 2, sq_nonneg σ⟩)).real
      (Set.Ioi 0) = _
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (m₁ - m₂) (var_add_sq_ne_zero hσ) 0,
    sub_zero, sqrt_var_add_sq hσ]

/-- For independent Gaussian observations `X ~ N(m₁, σ²)` and `Y ~ N(m₂, σ²)` with `0 < σ`,
the probability `P(X ≤ Y)` equals `Φ(-(m₁ - m₂) / (√2 * σ))`. -/
theorem measureReal_le_of_indepFun_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {m₁ m₂ σ : ℝ} (hσ : 0 < σ) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw Y (gaussianReal m₂ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    P.real {ω | X ω ≤ Y ω} = cdf (gaussianReal 0 1) (-(m₁ - m₂) / (√2 * σ)) := by
  have hsub := hasLaw_sub_of_indepFun_gaussianReal hXY hX hY
  have hv := var_add_sq_ne_zero hσ
  have hset : {ω | X ω ≤ Y ω} = {ω | X ω - Y ω ≤ 0} := by
    ext ω; simp
  rw [hset, TauCeti.Probability.measureReal_le_of_hasLaw_gaussianReal (m₁ - m₂) hv hsub 0,
    ← TauCeti.Probability.cdf_gaussianReal_eq (m₁ - m₂) hv 0,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (m₁ - m₂) hv 0,
    zero_sub, sqrt_var_add_sq hσ]

/-- Complement sum identity `P(X > Y) + P(X ≤ Y) = 1` for a.e.-measurable real random variables on
a probability space. -/
theorem measureReal_gt_add_measureReal_le_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    P.real {ω | X ω > Y ω} + P.real {ω | X ω ≤ Y ω} = 1 := by
  have hs : NullMeasurableSet {ω | X ω ≤ Y ω} P := nullMeasurableSet_le hX hY
  have hcomp : {ω | X ω > Y ω} = {ω | X ω ≤ Y ω}ᶜ := by
    ext ω
    simp [not_le]
  rw [hcomp, add_comm, measureReal_add_measureReal_compl₀ hs, probReal_univ]

/-! ### Section C: Region Assignment Probabilities, Truth Tables, and Erratum 1 -/

/-- Closed-form standard Gaussian CDF evaluation of `regionCorrectProb` for independent Gaussian
observations of equal positive variance `σ²`. -/
theorem regionCorrectProb_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {x y σ : ℝ} (hσ : 0 < σ)
    (hXY : IndepFun (fHat x) (fHat y) P)
    (hX : HasLaw (fHat x) (gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw (fHat y) (gaussianReal (f y) ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    regionCorrectProb P f fHat x y = cdf (gaussianReal 0 1) (|f x - f y| / (√2 * σ)) := by
  rw [regionCorrectProb_def]
  split_ifs with hgt
  · rw [measureReal_gt_of_indepFun_gaussianReal hσ hXY hX hY,
      abs_of_pos (sub_pos.mpr hgt)]
  · rw [measureReal_le_of_indepFun_gaussianReal hσ hXY hX hY,
      abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hgt))]

/-- Symmetry `g(x, y) = g(y, x)` for independent Gaussian observations at distinct points (and
trivially at `x = y`) with `0 < σ`. -/
theorem regionCorrectProb_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {x y σ : ℝ} (hσ : 0 < σ)
    (hind : x ≠ y → IndepFun (fHat x) (fHat y) P)
    (hX : HasLaw (fHat x) (gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw (fHat y) (gaussianReal (f y) ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    regionCorrectProb P f fHat x y = regionCorrectProb P f fHat y x := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  · have hXY := hind hne
    rw [regionCorrectProb_eq_cdf hσ hXY hX hY,
      regionCorrectProb_eq_cdf hσ hXY.symm hY hX, abs_sub_comm]

/-- Lower bound `1 / 2 ≤ g(x, y)` for Gaussian observations with `0 < σ` that are independent when
`x ≠ y`. -/
theorem half_le_regionCorrectProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {x y σ : ℝ} (hσ : 0 < σ)
    (hind : x ≠ y → IndepFun (fHat x) (fHat y) P)
    (hX : HasLaw (fHat x) (gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw (fHat y) (gaussianReal (f y) ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    1 / 2 ≤ regionCorrectProb P f fHat x y := by
  rcases eq_or_ne x y with rfl | hne
  · have hprob : IsProbabilityMeasure P :=
      hX.isProbabilityMeasure_iff.mpr (instIsProbabilityMeasureGaussianReal _ _)
    rw [regionCorrectProb_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _))]
    have hset : {ω | fHat x ω ≤ fHat x ω} = Set.univ := by ext ω; simp
    rw [hset, probReal_univ]
    norm_num
  · rw [regionCorrectProb_eq_cdf hσ (hind hne) hX hY,
      ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact monotone_cdf _ (by positivity)

/-- Strict upper bound `g(x, y) < 1` for independent Gaussian observations with `0 < σ`. -/
theorem regionCorrectProb_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {x y σ : ℝ} (hσ : 0 < σ)
    (hXY : IndepFun (fHat x) (fHat y) P)
    (hX : HasLaw (fHat x) (gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw (fHat y) (gaussianReal (f y) ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    regionCorrectProb P f fHat x y < 1 := by
  rw [regionCorrectProb_eq_cdf hσ hXY hX hY]
  exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _

/-- First truth-table identity when `f x > f y`: `P(fHat x > fHat y) = g(x, y)` and
`P(fHat x ≤ fHat y) = 1 - g(x, y)`. -/
theorem measureReal_eq_regionCorrectProb_of_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {x y : ℝ}
    (hx : AEMeasurable (fHat x) P) (hy : AEMeasurable (fHat y) P) (hgt : f x > f y) :
    P.real {ω | fHat x ω > fHat y ω} = regionCorrectProb P f fHat x y ∧
      P.real {ω | fHat x ω ≤ fHat y ω} = 1 - regionCorrectProb P f fHat x y := by
  have hg : regionCorrectProb P f fHat x y = P.real {ω | fHat x ω > fHat y ω} := by
    rw [regionCorrectProb_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot]
  refine ⟨hg.symm, ?_⟩
  linarith [measureReal_gt_add_measureReal_le_eq_one hx hy, hg]

/-- First truth-table identity when `f x ≤ f y`: `P(fHat x ≤ fHat y) = g(x, y)` and
`P(fHat x > fHat y) = 1 - g(x, y)`. -/
theorem measureReal_eq_regionCorrectProb_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {x y : ℝ}
    (hx : AEMeasurable (fHat x) P) (hy : AEMeasurable (fHat y) P) (hle : f x ≤ f y) :
    P.real {ω | fHat x ω ≤ fHat y ω} = regionCorrectProb P f fHat x y ∧
      P.real {ω | fHat x ω > fHat y ω} = 1 - regionCorrectProb P f fHat x y := by
  have hg : regionCorrectProb P f fHat x y = P.real {ω | fHat x ω ≤ fHat y ω} := by
    rw [regionCorrectProb_def, ite_eq_right_iff.mpr fun hgt ↦ absurd hgt (not_lt_of_ge hle)]
  refine ⟨hg.symm, ?_⟩
  linarith [measureReal_gt_add_measureReal_le_eq_one hx hy, hg]

/-- Second truth-table identity on the right of the mode (`xStar ≤ xL < xR`):
`P(fHat xL > fHat xR) = g(xL, xR)` and `P(fHat xL ≤ fHat xR) = 1 - g(xL, xR)`. -/
theorem measureReal_gt_eq_regionCorrectProb_of_le_left {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ}
    {X : Set ℝ} {xStar xL xR : ℝ} (hf : IsStrictUnimodalOn f X xStar)
    (hxL : xL ∈ X) (hxR : xR ∈ X) (hlt : xL < xR) (hle : xStar ≤ xL)
    (hL : AEMeasurable (fHat xL) P) (hR : AEMeasurable (fHat xR) P) :
    P.real {ω | fHat xL ω > fHat xR ω} = regionCorrectProb P f fHat xL xR ∧
      P.real {ω | fHat xL ω ≤ fHat xR ω} = 1 - regionCorrectProb P f fHat xL xR :=
  measureReal_eq_regionCorrectProb_of_gt hL hR (hf.lt_of_le_left hxL hxR hlt hle)

/-- Second truth-table identity on the left of the mode (`xL < xR ≤ xStar`):
`P(fHat xL ≤ fHat xR) = g(xL, xR)` and `P(fHat xL > fHat xR) = 1 - g(xL, xR)`. -/
theorem measureReal_le_eq_regionCorrectProb_of_ge_right {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ}
    {X : Set ℝ} {xStar xL xR : ℝ} (hf : IsStrictUnimodalOn f X xStar)
    (hxL : xL ∈ X) (hxR : xR ∈ X) (hlt : xL < xR) (hle : xR ≤ xStar)
    (hL : AEMeasurable (fHat xL) P) (hR : AEMeasurable (fHat xR) P) :
    P.real {ω | fHat xL ω ≤ fHat xR ω} = regionCorrectProb P f fHat xL xR ∧
      P.real {ω | fHat xL ω > fHat xR ω} = 1 - regionCorrectProb P f fHat xL xR :=
  measureReal_eq_regionCorrectProb_of_le hL hR (hf.lt_of_le_right hxL hxR hlt hle).le

/-- Unconditional symmetry `\bar{g}(x, y) = \bar{g}(y, x)`. -/
theorem middleRegionProb_symm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (fHat : ℝ → Ω → ℝ) (xStar x y : ℝ) :
    middleRegionProb P fHat xStar x y = middleRegionProb P fHat xStar y x := by
  simp only [middleRegionProb_def, min_comm, max_comm]

/-- For Gaussian observations with `0 < σ` that are independent when `x ≠ y`, `\bar{g}(x, y)`
lies strictly in `(0, 1)`. -/
theorem middleRegionProb_mem_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ → ℝ} {fHat : ℝ → Ω → ℝ} {xStar x y σ : ℝ} (hσ : 0 < σ)
    (hind : x ≠ y → IndepFun (fHat x) (fHat y) P)
    (hX : HasLaw (fHat x) (gaussianReal (f x) ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hY : HasLaw (fHat y) (gaussianReal (f y) ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    middleRegionProb P fHat xStar x y ∈ Set.Ioo 0 1 := by
  rw [middleRegionProb_def]
  split_ifs with hmid
  · have hne : x ≠ y := by
      rintro rfl
      simp only [min_self, max_self] at hmid
      linarith [hmid.1, hmid.2]
    have hXY := hind hne
    have hl : P.real {ω | fHat (min x y) ω > fHat (max x y) ω} =
        cdf (gaussianReal 0 1) ((f (min x y) - f (max x y)) / (√2 * σ)) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]
        exact measureReal_gt_of_indepFun_gaussianReal hσ hXY hX hY
      · rw [min_eq_right hlt.le, max_eq_left hlt.le]
        exact measureReal_gt_of_indepFun_gaussianReal hσ hXY.symm hY hX
    rw [hl]
    exact ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩
  · constructor <;> norm_num

/-- In the middle region `xL < xStar < xR`, `middleRegionProb P fHat xStar xL xR` equals
`P(fHat xL > fHat xR)`. -/
theorem middleRegionProb_eq_measureReal_gt_of_lt_lt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (fHat : ℝ → Ω → ℝ) {xStar xL xR : ℝ}
    (hL : xL < xStar) (hR : xStar < xR) :
    middleRegionProb P fHat xStar xL xR = P.real {ω | fHat xL ω > fHat xR ω} := by
  have hLR : xL < xR := hL.trans hR
  rw [middleRegionProb_def, min_eq_left hLR.le, max_eq_right hLR.le,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hL, hR⟩ hnot)]

/-- In the middle region `xL < xStar < xR`, `P(fHat xL ≤ fHat xR)` equals
`1 - middleRegionProb P fHat xStar xL xR`. -/
theorem measureReal_le_eq_one_sub_middleRegionProb_of_lt_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {fHat : ℝ → Ω → ℝ} {xStar xL xR : ℝ}
    (hL : xL < xStar) (hR : xStar < xR)
    (hmL : AEMeasurable (fHat xL) P) (hmR : AEMeasurable (fHat xR) P) :
    P.real {ω | fHat xL ω ≤ fHat xR ω} = 1 - middleRegionProb P fHat xStar xL xR := by
  rw [middleRegionProb_eq_measureReal_gt_of_lt_lt P fHat hL hR]
  linarith [measureReal_gt_add_measureReal_le_eq_one hmL hmR]

private lemma isStrictUnimodalOn_neg_sq_shift (X : Set ℝ) {c : ℝ} (hc : c ∈ X) :
    IsStrictUnimodalOn (fun x ↦ 1 - (x - c) ^ 2) X c := by
  rw [isStrictUnimodalOn_iff]
  refine ⟨hc, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · dsimp only
    have hyc : y ≤ c := Set.mem_Iic.mp hy.2
    have hxc : x ≤ c := Set.mem_Iic.mp hx.2
    have hsq : (y - c) ^ 2 < (x - c) ^ 2 := by nlinarith
    linarith
  · dsimp only
    have hcx : c ≤ x := Set.mem_Ici.mp hx.2
    have hcy : c ≤ y := Set.mem_Ici.mp hy.2
    have hsq : (x - c) ^ 2 < (y - c) ^ 2 := by nlinarith
    linarith

/-- Counterexample refuting the prose claim that `xStar ≤ xL` implies `f xL ≤ f xR` for a strictly
unimodal function with `xL < xR`: witnessed by `f(x) = 1 - (x - 1 / 4)^2` on `[0, 1]`. -/
theorem exists_strictUnimodal_le_left_not_f_left_le_right :
    ∃ (f : ℝ → ℝ) (X : Set ℝ) (xStar xL xR : ℝ),
      IsStrictUnimodalOn f X xStar ∧ xL ∈ X ∧ xR ∈ X ∧ xL < xR ∧ xStar ≤ xL ∧ ¬ (f xL ≤ f xR) := by
  refine ⟨fun x ↦ 1 - (x - 1 / 4) ^ 2, Set.Icc 0 1, 1 / 4, 1 / 2, 3 / 4, ?_⟩
  refine ⟨isStrictUnimodalOn_neg_sq_shift (Set.Icc 0 1) (by constructor <;> norm_num),
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  norm_num

/-- Counterexample refuting the prose claim that `xR ≤ xStar` implies `f xR ≤ f xL` for a strictly
unimodal function with `xL < xR`: witnessed by `f(x) = 1 - (x - 3 / 4)^2` on `[0, 1]`. -/
theorem exists_strictUnimodal_ge_right_not_f_right_le_left :
    ∃ (f : ℝ → ℝ) (X : Set ℝ) (xStar xL xR : ℝ),
      IsStrictUnimodalOn f X xStar ∧ xL ∈ X ∧ xR ∈ X ∧ xL < xR ∧ xR ≤ xStar ∧ ¬ (f xR ≤ f xL) := by
  refine ⟨fun x ↦ 1 - (x - 3 / 4) ^ 2, Set.Icc 0 1, 3 / 4, 1 / 4, 1 / 2, ?_⟩
  refine ⟨isStrictUnimodalOn_neg_sq_shift (Set.Icc 0 1) (by constructor <;> norm_num),
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, ?_⟩
  norm_num

/-! ### Section D: Sampled Belief Model and Bayesian Weight Updates -/

/-- Upper convex-combination bound for `sampledBeliefApprox`: if `0 ≤ p k`, `∑ k, p k = 1`,
and `f k x ≤ B` for every candidate curve `k`, then `sampledBeliefApprox p f x ≤ B`. -/
theorem sampledBeliefApprox_le_of_le {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k : ι, p k = 1) {f : ι → ℝ → ℝ} {x B : ℝ}
    (hf : ∀ k, f k x ≤ B) : sampledBeliefApprox p f x ≤ B := by
  rw [sampledBeliefApprox_def]
  calc ∑ k : ι, p k * f k x
      ≤ ∑ k : ι, p k * B := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hf k) (hp k)
    _ = (∑ k : ι, p k) * B := (Finset.sum_mul _ _ _).symm
    _ = B := by rw [hsum, one_mul]

/-- Lower convex-combination bound for `sampledBeliefApprox`: if `0 ≤ p k`, `∑ k, p k = 1`,
and `b ≤ f k x` for every candidate curve `k`, then `b ≤ sampledBeliefApprox p f x`. -/
theorem le_sampledBeliefApprox_of_le {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k : ι, p k = 1) {f : ι → ℝ → ℝ} {x b : ℝ}
    (hf : ∀ k, b ≤ f k x) : b ≤ sampledBeliefApprox p f x := by
  rw [sampledBeliefApprox_def]
  calc b = (∑ k : ι, p k) * b := by rw [hsum, one_mul]
    _ = ∑ k : ι, p k * b := Finset.sum_mul _ _ _
    _ ≤ ∑ k : ι, p k * f k x := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hf k) (hp k)

/-- Every coordinate of `uniformBelief` is strictly positive. -/
theorem uniformBelief_pos (ι : Type*) [Fintype ι] (k : ι) : 0 < uniformBelief ι k := by
  rw [uniformBelief_apply]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨k⟩))

/-- The uniform belief weights sum to `1` on any nonempty finite index type. -/
theorem sum_uniformBelief (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∑ k : ι, uniformBelief ι k = 1 := by
  simp [Fintype.card_pos.ne']

/-- Positivity of `bayesUpdateDenom` for `0 < σ` and nonnegative weights with at least one
positive entry. -/
theorem bayesUpdateDenom_pos {ι : Type*} [Fintype ι] {p : ι → ℝ} {f : ι → ℝ → ℝ}
    {σ z y : ℝ} (hσ : 0 < σ) (hp : ∀ k, 0 ≤ p k) (hp_pos : ∃ k, 0 < p k) :
    0 < bayesUpdateDenom p f σ z y := by
  obtain ⟨k₀, hk₀⟩ := hp_pos
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
    Subtype.ext_iff.not.mpr (by simp [hσ.ne'])
  have hterm : 0 < gaussianPDFReal (f k₀ z) ⟨σ ^ 2, sq_nonneg σ⟩ y * p k₀ :=
    mul_pos (gaussianPDFReal_pos (f k₀ z) ⟨σ ^ 2, sq_nonneg σ⟩ y hv) hk₀
  have hle := Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (gaussianPDFReal_nonneg (f k z) ⟨σ ^ 2, sq_nonneg σ⟩ y) (hp k))
    (Finset.mem_univ k₀)
  rw [bayesUpdateDenom_def]
  exact lt_of_lt_of_le hterm hle

/-- Nonnegativity of Bayesian updated weights when the prior weights are nonnegative. -/
theorem bayesUpdateWeights_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (f : ι → ℝ → ℝ) (σ z y : ℝ) (k : ι) : 0 ≤ bayesUpdateWeights p f σ z y k := by
  rw [bayesUpdateWeights_def, bayesUpdateDenom_def]
  refine div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hp k)) ?_
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hp j)

/-- The Bayesian updated weights sum to `1` when `0 < σ` and the nonnegative prior has a positive
weight. -/
theorem sum_bayesUpdateWeights {ι : Type*} [Fintype ι] {p : ι → ℝ} {f : ι → ℝ → ℝ}
    {σ z y : ℝ} (hσ : 0 < σ) (hp : ∀ k, 0 ≤ p k) (hp_pos : ∃ k, 0 < p k) :
    ∑ k : ι, bayesUpdateWeights p f σ z y k = 1 := by
  have hden : bayesUpdateDenom p f σ z y ≠ 0 :=
    (bayesUpdateDenom_pos hσ hp hp_pos).ne'
  simp only [bayesUpdateWeights_def, ← Finset.sum_div, ← bayesUpdateDenom_def]
  exact div_self hden

/-- Strict positivity of an updated Bayesian weight when `0 < σ`, all prior weights are
nonnegative, and `0 < p k`. -/
theorem bayesUpdateWeights_pos {ι : Type*} [Fintype ι] {p : ι → ℝ} {f : ι → ℝ → ℝ}
    {σ z y : ℝ} (hσ : 0 < σ) (hp : ∀ j, 0 ≤ p j) {k : ι} (hk : 0 < p k) :
    0 < bayesUpdateWeights p f σ z y k := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
    Subtype.ext_iff.not.mpr (by simp [hσ.ne'])
  rw [bayesUpdateWeights_def]
  exact div_pos (mul_pos (gaussianPDFReal_pos _ _ _ hv) hk)
    (bayesUpdateDenom_pos hσ hp ⟨k, hk⟩)

/-- Absolute-value standard Gaussian CDF formula `g_k(x, y) = Φ(|f(x) - f(y)| / (√2 * σ))`. -/
theorem curveCorrectProb_eq_cdf_abs (f : ℝ → ℝ) (σ x y : ℝ) :
    curveCorrectProb f σ x y = cdf (gaussianReal 0 1) (|f x - f y| / (√2 * σ)) := by
  rw [curveCorrectProb_def]
  split_ifs with hge
  · rw [neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel,
      abs_of_nonneg (sub_nonneg.mpr hge)]
  · rw [abs_of_neg (sub_neg.mpr (not_le.mp hge))]

/-- Symmetry `g_k(x, y) = g_k(y, x)`. -/
theorem curveCorrectProb_symm (f : ℝ → ℝ) (σ x y : ℝ) :
    curveCorrectProb f σ x y = curveCorrectProb f σ y x := by
  rw [curveCorrectProb_eq_cdf_abs f σ x y, curveCorrectProb_eq_cdf_abs f σ y x, abs_sub_comm]

/-- Lower bound `1 / 2 ≤ g_k(x, y)` for `0 < σ`. -/
theorem half_le_curveCorrectProb (f : ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    1 / 2 ≤ curveCorrectProb f σ x y := by
  rw [curveCorrectProb_eq_cdf_abs f σ x y,
    ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  exact monotone_cdf _ (div_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hσ.le))

/-- Strict upper bound `g_k(x, y) < 1`. -/
theorem curveCorrectProb_lt_one (f : ℝ → ℝ) (σ x y : ℝ) :
    curveCorrectProb f σ x y < 1 := by
  rw [curveCorrectProb_def]
  split_ifs
  · linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
      (-(f x - f y) / (√2 * σ))]
  · exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _

/-- Symmetry `g^{n+1}(x, y) = g^{n+1}(y, x)`. -/
theorem updatedCorrectProb_symm {ι : Type*} [Fintype ι] (p : ι → ℝ) (f : ι → ℝ → ℝ)
    (σ x y : ℝ) :
    updatedCorrectProb p f σ x y = updatedCorrectProb p f σ y x := by
  simp only [updatedCorrectProb_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [curveCorrectProb_symm (f k) σ]

/-- Lower bound `1 / 2 ≤ g^{n+1}(x, y)` for `0 < σ` and probability weights `p`. -/
theorem half_le_updatedCorrectProb {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k : ι, p k = 1) (f : ι → ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (x y : ℝ) :
    1 / 2 ≤ updatedCorrectProb p f σ x y := by
  have hle : ∑ k : ι, p k * (1 / 2 : ℝ) ≤ updatedCorrectProb p f σ x y := by
    rw [updatedCorrectProb_def]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (half_le_curveCorrectProb (f k) hσ x y) (hp k)
  simpa [← Finset.sum_mul, hsum] using hle

/-- Strict upper bound `g^{n+1}(x, y) < 1` for probability weights `p`. -/
theorem updatedCorrectProb_lt_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k : ι, p k = 1) (f : ι → ℝ → ℝ) (σ x y : ℝ) :
    updatedCorrectProb p f σ x y < 1 := by
  have hex : ∃ k : ι, 0 < p k := by
    by_contra hnone
    push Not at hnone
    have hle : ∑ k : ι, p k ≤ 0 := Finset.sum_nonpos fun k _ ↦ hnone k
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  rw [updatedCorrectProb_def, ← hsum]
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · exact mul_le_of_le_one_right (hp k) (curveCorrectProb_lt_one (f k) σ x y).le
  · exact mul_lt_of_lt_one_right hk₀ (curveCorrectProb_lt_one (f k₀) σ x y)

/-- Nonnegativity of `condThetaProb` for nonnegative belief weights `p`. -/
theorem condThetaProb_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (xStar : ι → ℝ) (x y : ℝ) (k : ι) : 0 ≤ condThetaProb p xStar x y k := by
  rw [condThetaProb_def]
  split_ifs
  · refine div_nonneg (hp k) (Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs
    · exact hp j
    · exact le_rfl
  · exact le_rfl

private lemma sum_condThetaProb_le_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (xStar : ι → ℝ) (x y : ℝ) : ∑ k : ι, condThetaProb p xStar x y k ≤ 1 := by
  let S : ℝ := ∑ j : ι, if x < xStar j ∧ xStar j < y then p j else 0
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ by
    split_ifs
    · exact hp j
    · exact le_rfl
  have hsum : ∑ k : ι, condThetaProb p xStar x y k =
      (∑ k : ι, if x < xStar k ∧ xStar k < y then p k else 0) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [condThetaProb_def]
    split_ifs <;> simp [S]
  rw [hsum]
  rcases hS.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · rw [div_self hpos.ne']

/-- When all weights `p` are positive and at least one maximizer `xStar k` lies in `(x, y)`, the
conditional probabilities `condThetaProb p xStar x y` sum to `1`. -/
theorem sum_condThetaProb_of_nonempty {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ j, 0 < p j)
    (xStar : ι → ℝ) {x y : ℝ} (hne : ∃ k, x < xStar k ∧ xStar k < y) :
    ∑ k : ι, condThetaProb p xStar x y k = 1 := by
  obtain ⟨k₀, hk₀⟩ := hne
  let S : ℝ := ∑ j : ι, if x < xStar j ∧ xStar j < y then p j else 0
  have hterm : 0 < if x < xStar k₀ ∧ xStar k₀ < y then p k₀ else 0 := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
    exact hp k₀
  have hle := Finset.single_le_sum
    (f := fun j : ι ↦ if x < xStar j ∧ xStar j < y then p j else 0)
    (fun j _ ↦ by
      split_ifs
      · exact (hp j).le
      · exact le_rfl)
    (Finset.mem_univ k₀)
  have hS : 0 < S := lt_of_lt_of_le hterm hle
  have hsum : ∑ k : ι, condThetaProb p xStar x y k =
      (∑ k : ι, if x < xStar k ∧ xStar k < y then p k else 0) / S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [condThetaProb_def]
    split_ifs <;> simp [S]
  rw [hsum]
  exact div_self hS.ne'

/-- Nonnegativity of `updatedMiddleProb` for nonnegative belief weights `p`. -/
theorem updatedMiddleProb_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (xStar : ι → ℝ) (f : ι → ℝ → ℝ) (σ x y : ℝ) :
    0 ≤ updatedMiddleProb p xStar f σ x y := by
  rw [updatedMiddleProb_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (condThetaProb_nonneg hp xStar x y k) ?_
  linarith [cdf_le_one (gaussianReal 0 1) (-(f k x - f k y) / (√2 * σ))]

/-- Upper bound `updatedMiddleProb ≤ 1` for nonnegative belief weights `p`. -/
theorem updatedMiddleProb_le_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k)
    (xStar : ι → ℝ) (f : ι → ℝ → ℝ) (σ x y : ℝ) :
    updatedMiddleProb p xStar f σ x y ≤ 1 := by
  rw [updatedMiddleProb_def]
  calc ∑ k : ι, condThetaProb p xStar x y k *
          (1 - cdf (gaussianReal 0 1) (-(f k x - f k y) / (√2 * σ)))
      ≤ ∑ k : ι, condThetaProb p xStar x y k := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right
          (condThetaProb_nonneg hp xStar x y k) ?_
        linarith [cdf_nonneg (gaussianReal 0 1) (-(f k x - f k y) / (√2 * σ))]
    _ ≤ 1 := sum_condThetaProb_le_one hp xStar x y

/-- When all weights `p` are positive and at least one maximizer `xStar k` lies in `(x, y)`,
`updatedMiddleProb` belongs strictly to `(0, 1)`. -/
theorem updatedMiddleProb_mem_Ioo {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∀ k, 0 < p k)
    (xStar : ι → ℝ) (f : ι → ℝ → ℝ) (σ x y : ℝ)
    (hne : ∃ k, x < xStar k ∧ xStar k < y) :
    updatedMiddleProb p xStar f σ x y ∈ Set.Ioo 0 1 := by
  obtain ⟨k₀, hk₀⟩ := hne
  let S : ℝ := ∑ j : ι, if x < xStar j ∧ xStar j < y then p j else 0
  have hS : 0 < S := by
    have hterm : 0 < if x < xStar k₀ ∧ xStar k₀ < y then p k₀ else 0 := by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
      exact hp k₀
    exact lt_of_lt_of_le hterm <| Finset.single_le_sum
      (f := fun j : ι ↦ if x < xStar j ∧ xStar j < y then p j else 0)
      (fun j _ ↦ by
        split_ifs
        · exact (hp j).le
        · exact le_rfl)
      (Finset.mem_univ k₀)
  have hc_pos : 0 < condThetaProb p xStar x y k₀ := by
    rw [condThetaProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h]
    exact div_pos (hp k₀) hS
  have hterm_pos : ∀ k : ι,
      0 < 1 - cdf (gaussianReal 0 1) (-(f k x - f k y) / (√2 * σ)) := fun k ↦ by
    rw [neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hterm_lt : ∀ k : ι,
      1 - cdf (gaussianReal 0 1) (-(f k x - f k y) / (√2 * σ)) < 1 := fun k ↦ by
    linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero
      (-(f k x - f k y) / (√2 * σ))]
  constructor
  · rw [updatedMiddleProb_def]
    refine lt_of_lt_of_le (mul_pos hc_pos (hterm_pos k₀)) ?_
    exact Finset.single_le_sum
      (fun k _ ↦ mul_nonneg (condThetaProb_nonneg (fun j ↦ (hp j).le) xStar x y k)
        (hterm_pos k).le)
      (Finset.mem_univ k₀)
  · calc updatedMiddleProb p xStar f σ x y
        < ∑ k : ι, condThetaProb p xStar x y k := by
          rw [updatedMiddleProb_def]
          refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
          · exact mul_le_of_le_one_right
              (condThetaProb_nonneg (fun j ↦ (hp j).le) xStar x y k) (hterm_lt k).le
          · exact mul_lt_of_lt_one_right hc_pos (hterm_lt k₀)
      _ = 1 := sum_condThetaProb_of_nonempty hp xStar ⟨k₀, hk₀⟩

end Papers.arxiv_2302_11386
