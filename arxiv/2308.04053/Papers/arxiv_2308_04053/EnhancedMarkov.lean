module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan del Castillo, "Enhancing Markov and
   Chebyshev's inequalities", arXiv:2308.04053 (v1), https://arxiv.org/abs/2308.04053. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density

/-!
# Restricted Expectation and Enhanced Markov, Chebyshev, and Chernoff Inequalities

This module formalizes Section 2 of Joan del Castillo,
*"Enhancing Markov and Chebyshev's inequalities"* (`arXiv:2308.04053v1`).

## Main declarations

- `Papers.arxiv_2308_04053.restrictedExpectation`: the restricted expectation
  $E_\nu(X) = E(X \mathbf{1}_{\{X > \nu\}})$ of a real random variable $X$ above a threshold $\nu$.
- `Papers.arxiv_2308_04053.restrictedExpectation_zero_of_nonneg`: for an a.e. nonnegative random
  variable $X$, $E_0(X) = E(X)$.
- `Papers.arxiv_2308_04053.restrictedExpectation_eq_setIntegral_pdf`: density representation
  $E_\nu(X) = \int_{(\nu, \infty)} x f(x)\,dx$ when the law of $X$ has density $f$.
- `Papers.arxiv_2308_04053.enhanced_markov_inequality`: the enhanced Markov inequality
  $\Pr\{X > \nu\} \le E_\nu(X)/\nu \le E(X)/\nu$ for an a.e. nonnegative integrable random
  variable $X$ and $\nu > 0$.
- `Papers.arxiv_2308_04053.enhanced_chebyshev_inequality`: the enhanced Chebyshev inequality
  $\Pr\{X > \nu\} \le E_{\varphi(\nu)}(\varphi(X))/\varphi(\nu) \le E(\varphi(X))/\varphi(\nu)$
  for a strictly increasing nonnegative function $\varphi$ with $\varphi(\nu) > 0$.
- `Papers.arxiv_2308_04053.enhanced_moment_inequality`: higher-moment specialization
  $\Pr\{X > \nu\} \le E_{\nu^k}(X^k)/\nu^k \le E(X^k)/\nu^k$ for $k \ge 1$.
- `Papers.arxiv_2308_04053.enhanced_chernoff_bound`: Chernoff bound specialization
  $\Pr\{X > \nu\} \le E_{\exp(t\nu)}(\exp(tX)) e^{-t\nu} \le E(\exp(tX)) e^{-t\nu}$ for $t > 0$.

## Source correspondence

- `MarkovCastillo.tex`, Section 2 ("Improving the accuracy of Markov's inequality"), equations
  `(2.1)`–`(2.7)`, Theorem 1, and Corollary 2.

## Formalization notes

In `MarkovCastillo.tex` (`arXiv:2308.04053v1`), equation `(2.2)` states
$\Pr\{X > \nu\} = \Pr\{\varphi(X) > \varphi(\nu)\}$ and Corollary 2 states
$\Pr\{X > \nu\} \le E_\nu(\varphi(X))/\varphi(\nu) \le E(\varphi(X))/\varphi(\nu)$ for any
nondecreasing nonnegative function $\varphi$ (and equations `(2.6)`–`(2.7)` similarly write
$E_\nu(X^k)$ and $E_\nu(\exp(tX))$ without explicit $k \ge 1$ or $t > 0$ conditions).
Formalizing these statements requires three refinements: (i) strict monotonicity of $\varphi$
(so $X > \nu \iff \varphi(X) > \varphi(\nu)$), (ii) positivity $\varphi(\nu) > 0$ (preventing
division by zero), and (iii) evaluating the restricted expectation of $\varphi(X)$ at threshold
$\varphi(\nu)$ rather than $\nu$ (matching the proof's application of Theorem 1 to $\varphi(X)$
at $\varphi(\nu)$, and yielding thresholds $\nu^k$ and $\exp(t\nu)$ in equations `(2.6)` and
`(2.7)`). See `README.md#formalization-notes` and `Papers/arxiv_2308_04053/Errata.lean` for
counterexamples.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2308_04053

section Pointwise

variable {Ω : Type*}

/-- Refined pointwise indicator bound (equation `(2.5)`):
$\nu \mathbf{1}_{\{X > \nu\}} \le X \mathbf{1}_{\{X > \nu\}}$. -/
lemma nu_mul_indicator_le_mul_indicator (X : Ω → ℝ) (ν : ℝ) (ω : Ω) :
    {ω | ν < X ω}.indicator (fun _ ↦ ν) ω ≤ {ω | ν < X ω}.indicator X ω := by
  by_cases hω : ν < X ω
  · have hmem : ω ∈ {ω | ν < X ω} := hω
    simp [indicator_of_mem hmem, le_of_lt hω]
  · have hnmem : ω ∉ {ω | ν < X ω} := hω
    simp [indicator_of_notMem hnmem]

/-- Event identity (equation `(2.2)`): when $\varphi : \mathbb{R} \to \mathbb{R}$ is strictly
increasing, $\{X > \nu\} = \{\varphi(X) > \varphi(\nu)\}$. -/
lemma event_gt_comp_eq_of_strictMono (X : Ω → ℝ) {φ : ℝ → ℝ} (hφ : StrictMono φ) (ν : ℝ) :
    {ω | φ ν < φ (X ω)} = {ω | ν < X ω} := by
  ext ω
  exact hφ.lt_iff_lt

end Pointwise

section RestrictedExpectation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The restricted expectation $E_\nu(X) = E(X \mathbf{1}_{\{X > \nu\}})$ of a real-valued random
variable $X$ above threshold $\nu$ with respect to a measure $P$. -/
@[expose] noncomputable def restrictedExpectation (X : Ω → ℝ) (ν : ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, {ω | ν < X ω}.indicator X ω ∂P

/-- Definitional unfolding lemma for `restrictedExpectation`. -/
lemma restrictedExpectation_def (X : Ω → ℝ) (ν : ℝ) (P : Measure Ω) :
    restrictedExpectation X ν P = ∫ ω, {ω | ν < X ω}.indicator X ω ∂P :=
  rfl

@[simp]
lemma restrictedExpectation_zero_measure (X : Ω → ℝ) (ν : ℝ) :
    restrictedExpectation X ν (0 : Measure Ω) = 0 := by
  simp [restrictedExpectation_def]

@[simp]
lemma restrictedExpectation_zero_fun (ν : ℝ) (P : Measure Ω) :
    restrictedExpectation (0 : Ω → ℝ) ν P = 0 := by
  simp [restrictedExpectation_def]

/-- When `{ω | ν < X ω}` is null-measurable, the restricted expectation equals the set integral
$\int_{\{X > \nu\}} X\,dP$. -/
lemma restrictedExpectation_eq_setIntegral {X : Ω → ℝ} {ν : ℝ} {P : Measure Ω}
    (hs : NullMeasurableSet {ω | ν < X ω} P) :
    restrictedExpectation X ν P = ∫ ω in {ω | ν < X ω}, X ω ∂P := by
  rw [restrictedExpectation_def, integral_indicator₀ hs]

/-- Pointwise indicator bound (equation `(2.3)`): for $X \ge 0$ and $\nu \in \mathbb{R}$,
$\nu \mathbf{1}_{\{X > \nu\}} \le X$. -/
lemma nu_mul_indicator_le {X : Ω → ℝ} {P : Measure Ω} (hX : 0 ≤ᵐ[P] X) (ν : ℝ) :
    ∀ᵐ ω ∂P, {ω | ν < X ω}.indicator (fun _ ↦ ν) ω ≤ X ω := by
  filter_upwards [hX] with ω hXω
  dsimp only [Pi.zero_apply] at hXω
  by_cases hω : ν < X ω
  · have hmem : ω ∈ {ω | ν < X ω} := hω
    simp [indicator_of_mem hmem, le_of_lt hω]
  · have hnmem : ω ∉ {ω | ν < X ω} := hω
    simpa [indicator_of_notMem hnmem] using hXω

/-- Pointwise upper bound $X \mathbf{1}_{\{X > \nu\}} \le X$ for a.e. nonnegative $X$. -/
lemma indicator_le_self_of_nonneg {X : Ω → ℝ} {P : Measure Ω} (hX : 0 ≤ᵐ[P] X) (ν : ℝ) :
    ∀ᵐ ω ∂P, {ω | ν < X ω}.indicator X ω ≤ X ω := by
  filter_upwards [hX] with ω hXω
  dsimp only [Pi.zero_apply] at hXω
  by_cases hω : ν < X ω
  · have hmem : ω ∈ {ω | ν < X ω} := hω
    simp [indicator_of_mem hmem]
  · have hnmem : ω ∉ {ω | ν < X ω} := hω
    simpa [indicator_of_notMem hnmem] using hXω

/-- For an a.e. nonnegative random variable $X$, the restricted expectation $E_\nu(X)$ is
nonnegative for every threshold $\nu \in \mathbb{R}$. -/
lemma restrictedExpectation_nonneg {X : Ω → ℝ} {P : Measure Ω} (hX : 0 ≤ᵐ[P] X) (ν : ℝ) :
    0 ≤ restrictedExpectation X ν P := by
  rw [restrictedExpectation_def]
  apply integral_nonneg_of_ae
  filter_upwards [hX] with ω hXω
  dsimp only [Pi.zero_apply] at hXω
  by_cases hω : ν < X ω
  · have hmem : ω ∈ {ω | ν < X ω} := hω
    simpa [indicator_of_mem hmem] using hXω
  · have hnmem : ω ∉ {ω | ν < X ω} := hω
    simp [indicator_of_notMem hnmem]

/-- For an a.e. nonnegative random variable $X$, $E_0(X) = E(X)$. -/
theorem restrictedExpectation_zero_of_nonneg {X : Ω → ℝ} {P : Measure Ω} (hX : 0 ≤ᵐ[P] X) :
    restrictedExpectation X 0 P = ∫ ω, X ω ∂P := by
  rw [restrictedExpectation_def]
  apply integral_congr_ae
  filter_upwards [hX] with ω hXω
  dsimp only [Pi.zero_apply] at hXω
  by_cases hω : (0 : ℝ) < X ω
  · have hmem : ω ∈ {ω | (0 : ℝ) < X ω} := hω
    simp [indicator_of_mem hmem]
  · have hnmem : ω ∉ {ω | (0 : ℝ) < X ω} := hω
    have h0 : X ω = 0 := le_antisymm (not_lt.mp hω) hXω
    rw [indicator_of_notMem hnmem, h0]

/-- For an a.e. nonnegative integrable random variable $X$, $E_\nu(X) \le E(X)$. -/
theorem restrictedExpectation_le_integral {X : Ω → ℝ} {P : Measure Ω}
    (hX : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) (ν : ℝ) :
    restrictedExpectation X ν P ≤ ∫ ω, X ω ∂P := by
  rw [restrictedExpectation_def]
  refine integral_mono_of_nonneg ?_ hX_int (indicator_le_self_of_nonneg hX ν)
  filter_upwards [hX] with ω hXω
  dsimp only [Pi.zero_apply] at hXω
  by_cases hω : ν < X ω
  · have hmem : ω ∈ {ω | ν < X ω} := hω
    simpa [indicator_of_mem hmem] using hXω
  · have hnmem : ω ∉ {ω | ν < X ω} := hω
    simp [indicator_of_notMem hnmem]

/-- Antitonicity of restricted expectation in the threshold $\nu$: if $\nu_1 \le \nu_2$, then
$E_{\nu_2}(X) \le E_{\nu_1}(X)$ for a.e. nonnegative integrable $X$. -/
theorem restrictedExpectation_anti {X : Ω → ℝ} {P : Measure Ω}
    (hX : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂) :
    restrictedExpectation X ν₂ P ≤ restrictedExpectation X ν₁ P := by
  rw [restrictedExpectation_def, restrictedExpectation_def]
  have hs₁ : NullMeasurableSet {ω | ν₁ < X ω} P :=
    hX_int.aemeasurable.nullMeasurable measurableSet_Ioi
  have h1_int : Integrable ({ω | ν₁ < X ω}.indicator X) P := hX_int.indicator₀ hs₁
  refine integral_mono_of_nonneg ?_ h1_int ?_
  · filter_upwards [hX] with ω hXω
    dsimp only [Pi.zero_apply] at hXω
    by_cases h2 : ν₂ < X ω
    · have hmem2 : ω ∈ {ω | ν₂ < X ω} := h2
      simpa [indicator_of_mem hmem2] using hXω
    · have hnmem2 : ω ∉ {ω | ν₂ < X ω} := h2
      simp [indicator_of_notMem hnmem2]
  · filter_upwards [hX] with ω hXω
    dsimp only [Pi.zero_apply] at hXω
    by_cases h2 : ν₂ < X ω
    · have h1 : ν₁ < X ω := lt_of_le_of_lt hν h2
      have hmem2 : ω ∈ {ω | ν₂ < X ω} := h2
      have hmem1 : ω ∈ {ω | ν₁ < X ω} := h1
      simp [indicator_of_mem hmem2, indicator_of_mem hmem1]
    · have hnmem2 : ω ∉ {ω | ν₂ < X ω} := h2
      by_cases h1 : ν₁ < X ω
      · have hmem1 : ω ∈ {ω | ν₁ < X ω} := h1
        simpa [indicator_of_notMem hnmem2, indicator_of_mem hmem1] using hXω
      · have hnmem1 : ω ∉ {ω | ν₁ < X ω} := h1
        simp [indicator_of_notMem hnmem2, indicator_of_notMem hnmem1]

/-- Density representation (equation `(2.4)`): if the pushforward measure `P.map X` has density
$f : \mathbb{R} \to \mathbb{R}$ with respect to Lebesgue measure (`volume`), then
$E_\nu(X) = \int_{(\nu, \infty)} x f(x)\,dx$. -/
theorem restrictedExpectation_eq_setIntegral_pdf {X : Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ}
    (hX_meas : AEMeasurable X P) (hf_nonneg : 0 ≤ f) (hf_meas : Measurable f)
    (h_law : P.map X = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) (ν : ℝ) :
    restrictedExpectation X ν P = ∫ x in Ioi ν, x * f x := by
  have h_comp : ∀ ω, {ω | ν < X ω}.indicator X ω = (Ioi ν).indicator id (X ω) := by
    intro ω
    by_cases hω : ν < X ω
    · have hmem : ω ∈ {ω | ν < X ω} := hω
      simp [indicator_of_mem hmem, show X ω ∈ Ioi ν from hω]
    · have hnmem : ω ∉ {ω | ν < X ω} := hω
      simp [indicator_of_notMem hnmem, show X ω ∉ Ioi ν from hω]
  simp_rw [restrictedExpectation_def, h_comp]
  rw [← integral_map hX_meas
      (stronglyMeasurable_id.indicator measurableSet_Ioi).aestronglyMeasurable,
    h_law, TauCeti.Probability.integral_withDensity_ofReal
      hf_meas.aemeasurable (ae_of_all _ hf_nonneg)]
  have h_ind : (fun x : ℝ ↦ f x • (Ioi ν).indicator id x) =
      (Ioi ν).indicator (fun x ↦ x * f x) := by
    ext x
    by_cases hx : x ∈ Ioi ν
    · simp [indicator_of_mem hx, mul_comm]
    · simp [indicator_of_notMem hx]
  rw [h_ind, integral_indicator measurableSet_Ioi]

/-- Left inequality of Theorem 1: for an integrable random variable
$X$ and $\nu > 0$, $\Pr\{X > \nu\} \le E_\nu(X)/\nu$. -/
theorem enhanced_markov_inequality_left {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX_int : Integrable X P) {ν : ℝ} (hν : 0 < ν) :
    P.real {ω | ν < X ω} ≤ restrictedExpectation X ν P / ν := by
  have hs : NullMeasurableSet {ω | ν < X ω} P :=
    hX_int.aemeasurable.nullMeasurable measurableSet_Ioi
  have h_ind_int : Integrable ({ω | ν < X ω}.indicator X) P := hX_int.indicator₀ hs
  have h_const_int : Integrable ({ω | ν < X ω}.indicator (fun _ ↦ ν)) P :=
    (integrable_const ν).indicator₀ hs
  have h_mono : ∫ ω, {ω | ν < X ω}.indicator (fun _ ↦ ν) ω ∂P ≤
      restrictedExpectation X ν P := by
    rw [restrictedExpectation_def]
    exact integral_mono h_const_int h_ind_int (nu_mul_indicator_le_mul_indicator X ν)
  have h_lhs : ∫ ω, {ω | ν < X ω}.indicator (fun _ ↦ ν) ω ∂P = P.real {ω | ν < X ω} * ν := by
    rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul]
  rw [h_lhs] at h_mono
  exact (le_div_iff₀ hν).mpr h_mono

/-- Right inequality of Theorem 1: for an a.e. nonnegative
integrable random variable $X$ and $\nu > 0$, $E_\nu(X)/\nu \le E(X)/\nu$. -/
theorem enhanced_markov_inequality_right {X : Ω → ℝ} {P : Measure Ω}
    (hX : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) {ν : ℝ} (hν : 0 < ν) :
    restrictedExpectation X ν P / ν ≤ (∫ ω, X ω ∂P) / ν :=
  div_le_div_of_nonneg_right (restrictedExpectation_le_integral hX hX_int ν) (le_of_lt hν)

/-- **Theorem 1**: For an a.e. nonnegative integrable random variable $X$ and
$\nu > 0$,
$$\Pr\{X > \nu\} \le \frac{E_\nu(X)}{\nu} \le \frac{E(X)}{\nu}.$$ -/
theorem enhanced_markov_inequality {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) {ν : ℝ} (hν : 0 < ν) :
    P.real {ω | ν < X ω} ≤ restrictedExpectation X ν P / ν ∧
      restrictedExpectation X ν P / ν ≤ (∫ ω, X ω ∂P) / ν :=
  ⟨enhanced_markov_inequality_left hX_int hν, enhanced_markov_inequality_right hX hX_int hν⟩

/-- Non-strict threshold variant of Theorem 1: for an a.e. nonnegative integrable
random variable $X$ and $\nu > 0$,
$$\Pr\{X \ge \nu\} \le \frac{E(X \mathbf{1}_{\{X \ge \nu\}})}{\nu} \le \frac{E(X)}{\nu}.$$ -/
theorem enhanced_markov_inequality_ge {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : 0 ≤ᵐ[P] X) (hX_int : Integrable X P) {ν : ℝ} (hν : 0 < ν) :
    P.real {ω | ν ≤ X ω} ≤ (∫ ω, {ω | ν ≤ X ω}.indicator X ω ∂P) / ν ∧
      (∫ ω, {ω | ν ≤ X ω}.indicator X ω ∂P) / ν ≤ (∫ ω, X ω ∂P) / ν := by
  have hs : NullMeasurableSet {ω | ν ≤ X ω} P :=
    hX_int.aemeasurable.nullMeasurable measurableSet_Ici
  have h_ind_int : Integrable ({ω | ν ≤ X ω}.indicator X) P := hX_int.indicator₀ hs
  have h_const_int : Integrable ({ω | ν ≤ X ω}.indicator (fun _ ↦ ν)) P :=
    (integrable_const ν).indicator₀ hs
  refine ⟨?_, ?_⟩
  · have h_mono : ∫ ω, {ω | ν ≤ X ω}.indicator (fun _ ↦ ν) ω ∂P ≤
        ∫ ω, {ω | ν ≤ X ω}.indicator X ω ∂P := by
      refine integral_mono h_const_int h_ind_int fun ω ↦ ?_
      by_cases hω : ν ≤ X ω
      · have hmem : ω ∈ {ω | ν ≤ X ω} := hω
        simpa [indicator_of_mem hmem] using hω
      · have hnmem : ω ∉ {ω | ν ≤ X ω} := hω
        simp [indicator_of_notMem hnmem]
    rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul] at h_mono
    exact (le_div_iff₀ hν).mpr h_mono
  · refine div_le_div_of_nonneg_right (integral_mono_of_nonneg ?_ hX_int ?_) (le_of_lt hν)
    · filter_upwards [hX] with ω hXω
      dsimp only [Pi.zero_apply] at hXω
      by_cases hω : ν ≤ X ω
      · have hmem : ω ∈ {ω | ν ≤ X ω} := hω
        simpa [indicator_of_mem hmem] using hXω
      · have hnmem : ω ∉ {ω | ν ≤ X ω} := hω
        simp [indicator_of_notMem hnmem]
    · filter_upwards [hX] with ω hXω
      dsimp only [Pi.zero_apply] at hXω
      by_cases hω : ν ≤ X ω
      · have hmem : ω ∈ {ω | ν ≤ X ω} := hω
        simp [indicator_of_mem hmem]
      · have hnmem : ω ∉ {ω | ν ≤ X ω} := hω
        simpa [indicator_of_notMem hnmem] using hXω

/-- When $\varphi : \mathbb{R} \to \mathbb{R}$ is strictly increasing, the restricted expectation
$E_{\varphi(\nu)}(\varphi(X))$ equals $E(\varphi(X) \mathbf{1}_{\{X > \nu\}})$. -/
lemma restrictedExpectation_comp_eq_of_strictMono (X : Ω → ℝ) (P : Measure Ω) {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (ν : ℝ) :
    restrictedExpectation (φ ∘ X) (φ ν) P = ∫ ω, {ω | ν < X ω}.indicator (φ ∘ X) ω ∂P := by
  have hset : {ω | φ ν < (φ ∘ X) ω} = {ω | ν < X ω} := event_gt_comp_eq_of_strictMono X hφ ν
  rw [restrictedExpectation_def, hset]

/-- **Corollary 2**: For a random variable $X$, threshold $\nu \in \mathbb{R}$,
and a strictly increasing nonnegative function $\varphi : \mathbb{R} \to \mathbb{R}$ with
$\varphi(\nu) > 0$ and $\varphi \circ X$ integrable,
$$\Pr\{X > \nu\} \le \frac{E_{\varphi(\nu)}(\varphi(X))}{\varphi(\nu)}
  \le \frac{E(\varphi(X))}{\varphi(\nu)}.$$ -/
theorem enhanced_chebyshev_inequality {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ_mono : StrictMono φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφX_int : Integrable (φ ∘ X) P) {ν : ℝ} (hφν : 0 < φ ν) :
    P.real {ω | ν < X ω} ≤ restrictedExpectation (φ ∘ X) (φ ν) P / φ ν ∧
      restrictedExpectation (φ ∘ X) (φ ν) P / φ ν ≤ (∫ ω, φ (X ω) ∂P) / φ ν := by
  have h_nonneg : 0 ≤ᵐ[P] (φ ∘ X) := ae_of_all P fun ω ↦ hφ_nonneg (X ω)
  have h_markov := enhanced_markov_inequality h_nonneg hφX_int hφν
  have hset : {ω | φ ν < (φ ∘ X) ω} = {ω | ν < X ω} := event_gt_comp_eq_of_strictMono X hφ_mono ν
  rw [hset] at h_markov
  exact h_markov

/-- Non-strict monotone variant of Corollary 2: for any monotone nonnegative function
$\varphi : \mathbb{R} \to \mathbb{R}$ with $\varphi(\nu) > 0$ and $\varphi \circ X$ integrable,
$$\Pr\{X \ge \nu\}
  \le \frac{E(\varphi(X)\mathbf{1}_{\{\varphi(X) \ge \varphi(\nu)\}})}{\varphi(\nu)}
  \le \frac{E(\varphi(X))}{\varphi(\nu)}.$$ -/
theorem enhanced_chebyshev_inequality_monotone {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ_mono : Monotone φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφX_int : Integrable (φ ∘ X) P) {ν : ℝ} (hφν : 0 < φ ν) :
    P.real {ω | ν ≤ X ω} ≤
      (∫ ω, {ω | φ ν ≤ φ (X ω)}.indicator (φ ∘ X) ω ∂P) / φ ν ∧
      (∫ ω, {ω | φ ν ≤ φ (X ω)}.indicator (φ ∘ X) ω ∂P) / φ ν ≤ (∫ ω, φ (X ω) ∂P) / φ ν := by
  have h_nonneg : 0 ≤ᵐ[P] (φ ∘ X) := ae_of_all P fun ω ↦ hφ_nonneg (X ω)
  have h_markov := enhanced_markov_inequality_ge h_nonneg hφX_int hφν
  have h_sub : {ω | ν ≤ X ω} ⊆ {ω | φ ν ≤ φ (X ω)} := fun ω hω ↦ hφ_mono hω
  exact ⟨le_trans (measureReal_mono h_sub) h_markov.1, h_markov.2⟩

/-- **Higher-moment enhanced inequality** (equation `(2.6)`): for an a.e. nonnegative random
variable $X$, threshold $\nu > 0$, and integer $k \ge 1$ with $X^k$ integrable,
$$\Pr\{X > \nu\} \le \frac{E_{\nu^k}(X^k)}{\nu^k} \le \frac{E(X^k)}{\nu^k}.$$ -/
theorem enhanced_moment_inequality {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : 0 ≤ᵐ[P] X) {ν : ℝ} (hν : 0 < ν) {k : ℕ} (hk : 1 ≤ k)
    (hXk_int : Integrable (fun ω ↦ X ω ^ k) P) :
    P.real {ω | ν < X ω} ≤ restrictedExpectation (fun ω ↦ X ω ^ k) (ν ^ k) P / ν ^ k ∧
      restrictedExpectation (fun ω ↦ X ω ^ k) (ν ^ k) P / ν ^ k ≤
        (∫ ω, X ω ^ k ∂P) / ν ^ k := by
  have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
  have h_ev : {ω | ν ^ k < X ω ^ k} =ᵐ[P] {ω | ν < X ω} := by
    filter_upwards [hX] with ω hXω
    dsimp only [Pi.zero_apply] at hXω
    exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ k hXω h,
      fun h ↦ pow_lt_pow_left₀ h (le_of_lt hν) hk_ne⟩
  have h_nonneg : 0 ≤ᵐ[P] (fun ω ↦ X ω ^ k) := by
    filter_upwards [hX] with ω hXω
    dsimp only [Pi.zero_apply] at hXω
    exact pow_nonneg hXω k
  have h_markov := enhanced_markov_inequality h_nonneg hXk_int (pow_pos hν k)
  rw [measureReal_congr h_ev] at h_markov
  exact h_markov

/-- **Enhanced Chernoff bound** (equation `(2.7)`): for a random variable $X$, threshold
$\nu \in \mathbb{R}$, and $t > 0$ such that $\exp(t X)$ is integrable,
$$\Pr\{X > \nu\} \le E_{\exp(t\nu)}(\exp(tX)) e^{-t\nu} \le E(\exp(tX)) e^{-t\nu}.$$ -/
theorem enhanced_chernoff_bound {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℝ} (ht : 0 < t) (hexp_int : Integrable (fun ω ↦ Real.exp (t * X ω)) P) (ν : ℝ) :
    P.real {ω | ν < X ω} ≤
      restrictedExpectation (fun ω ↦ Real.exp (t * X ω)) (Real.exp (t * ν)) P *
        Real.exp (-t * ν) ∧
      restrictedExpectation (fun ω ↦ Real.exp (t * X ω)) (Real.exp (t * ν)) P *
        Real.exp (-t * ν) ≤
        (∫ ω, Real.exp (t * X ω) ∂P) * Real.exp (-t * ν) := by
  let φ : ℝ → ℝ := fun x ↦ Real.exp (t * x)
  have hφ_mono : StrictMono φ := fun x y hxy ↦
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy ht)
  have hφ_nonneg : ∀ x, 0 ≤ φ x := fun x ↦ Real.exp_nonneg _
  have h_cheb := enhanced_chebyshev_inequality hφ_mono hφ_nonneg hexp_int (Real.exp_pos (t * ν))
  have h_inv : ∀ y : ℝ, y / Real.exp (t * ν) = y * Real.exp (-t * ν) := fun y ↦ by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  rw [h_inv, h_inv] at h_cheb
  exact h_cheb

end RestrictedExpectation

end Papers.arxiv_2308_04053

end
