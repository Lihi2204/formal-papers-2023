module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.Coupling.PseudoMinorization

/-!
# Probability-Scale Total Variation Kernel Inequalities

Helper bounds on the canonical `[0, 1]`-normalized total variation distance
`ProbabilityTheory.probTvDist` (defined in
`PaperLib.Probability.StatisticalMechanics.LocalSpecification`) used in the formalization of
`arXiv:2310.05792v1`.

## Main declarations

* `Papers.arxiv_2310_05792.probTvDist_eq_div_two`
* `Papers.arxiv_2310_05792.probTvDist_le_iff`
* `Papers.arxiv_2310_05792.probTvDist_le_iff_sub`
* `Papers.arxiv_2310_05792.probTvDist_eq_iSup_sub`
* `Papers.arxiv_2310_05792.abs_integral_sub_integral_le_two_mul_probTvDist_of_forall`
* `Papers.arxiv_2310_05792.probTvDist_comp_le`
* `Papers.arxiv_2310_05792.probTvDist_comp_same_le_integral_of_le`
* `Papers.arxiv_2310_05792.probTvDist_comp_le_add_integral_of_le`
* `Papers.arxiv_2310_05792.probTvDist_comp_le_add_integral`
* `Papers.arxiv_2310_05792.probTvDist_comp_le_add_integral_of_measurable`
* `Papers.arxiv_2310_05792.probTvDist_comp_le_add_of_forall_le`

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `introduction.tex`, line 129 (`\tv{\mu}{\nu}`): `probTvDist_eq_iSup_sub`.
* `appendix.tex`, `\label{lem:tv_summation_bound}` (one-step kernel TV building blocks):
  `probTvDist_comp_le`, `probTvDist_comp_le_add_integral_of_le`, `probTvDist_comp_le_add_integral`,
  `probTvDist_comp_le_add_of_forall_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2310_05792

section ProbTvBounds

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Bridge between `ProbabilityTheory.probTvDist` and `MeasureTheory.tvDist μ ν / 2`. -/
theorem probTvDist_eq_div_two (μ ν : Measure Z) :
    probTvDist μ ν = MeasureTheory.tvDist μ ν / 2 := by
  rw [probTvDist_def]
  ring

/-- One-sided eventwise bound `μ.real A - ν.real A ≤ probTvDist μ ν` for probability measures. -/
theorem measureReal_sub_le_probTvDist (μ ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set Z} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ probTvDist μ ν :=
  (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist μ ν hA)

/-- Upper-bound characterization of `probTvDist` by absolute event-mass differences. -/
theorem probTvDist_le_iff (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} :
    probTvDist μ ν ≤ c ↔ ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ c := by
  by_cases hc : 0 ≤ c
  · rw [probTvDist_eq_div_two]
    exact tvDist_div_two_le_iff (by simp) hc
  · refine ⟨fun h ↦ absurd ((probTvDist_nonneg μ ν).trans h) hc, fun hall ↦ ?_⟩
    exact absurd (by simpa using hall ∅ .empty : (0 : ℝ) ≤ c) hc

/-- Upper-bound characterization of `probTvDist` by one-sided event-mass excesses. -/
theorem probTvDist_le_iff_sub (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} :
    probTvDist μ ν ≤ c ↔ ∀ A, MeasurableSet A → μ.real A - ν.real A ≤ c := by
  rw [probTvDist_le_iff]
  refine ⟨fun h A hA ↦ (le_abs_self _).trans (h A hA),
    fun h A hA ↦ abs_sub_le_iff.mpr ⟨h A hA, ?_⟩⟩
  have hcpl := h Aᶜ hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hcpl
  linarith

/-- One-sided eventwise supremum representation
`probTvDist μ ν = ⨆ (A : Set Z) (_ : MeasurableSet A), (μ.real A - ν.real A)` for probability
measures. -/
theorem probTvDist_eq_iSup_sub (μ ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν = ⨆ (A : Set Z) (_ : MeasurableSet A), (μ.real A - ν.real A) := by
  have hbdd : BddAbove (range fun A : Set Z ↦ ⨆ (_ : MeasurableSet A), (μ.real A - ν.real A)) := by
    refine ⟨probTvDist μ ν, ?_⟩
    rintro _ ⟨A, rfl⟩
    by_cases hA : MeasurableSet A
    · simpa [hA] using measureReal_sub_le_probTvDist μ ν hA
    · simp [hA, probTvDist_nonneg]
  refine le_antisymm ((probTvDist_le_iff_sub μ ν).mpr fun A hA ↦ ?_) (ciSup_le fun A ↦ ?_)
  · exact (by simp [hA] : μ.real A - ν.real A = _).le.trans (le_ciSup hbdd A)
  · by_cases hA : MeasurableSet A
    · simpa [hA] using measureReal_sub_le_probTvDist μ ν hA
    · simp [hA, probTvDist_nonneg]

/-- Bounded-observable total-variation expectation inequality from a pointwise uniform bound
`∀ z, |f z| ≤ G`. -/
theorem abs_integral_sub_integral_le_two_mul_probTvDist_of_forall (μ ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Z → ℝ} {G : ℝ}
    (hf : Measurable f) (hfbdd : ∀ z, |f z| ≤ G) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ 2 * G * probTvDist μ ν := by
  obtain ⟨z₀⟩ := μ.nonempty_of_neZero
  have hG : 0 ≤ G := (abs_nonneg (f z₀)).trans (hfbdd z₀)
  exact abs_integral_sub_integral_le_two_mul_probTvDist μ ν hf hG
    (Eventually.of_forall hfbdd) (Eventually.of_forall hfbdd)

/-- **Markov kernel non-expansiveness in `probTvDist`**: pushing two probability measures forward
along a Markov kernel does not increase `probTvDist`. -/
theorem probTvDist_comp_le (κ : Kernel Z W) [IsMarkovKernel κ] (μ ν : Measure Z)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ probTvDist μ ν := by
  simp only [probTvDist_eq_div_two]
  exact div_le_div_of_nonneg_right (tvDist_comp_le κ (by simp)) zero_le_two

private lemma measureReal_bind_eq_integral (κ : Kernel Z W) [IsMarkovKernel κ]
    (μ : Measure Z) {A : Set W} (hA : MeasurableSet A) :
    (κ ∘ₘ μ).real A = ∫ z, (κ z).real A ∂μ := by
  rw [measureReal_def, Measure.bind_apply hA κ.aemeasurable,
    ← integral_toReal (κ.measurable_coe hA).aemeasurable
      (Eventually.of_forall fun z ↦ measure_lt_top (κ z) A)]
  rfl

private lemma integrable_kernel_real_apply (κ : Kernel Z W) [IsMarkovKernel κ]
    (μ : Measure Z) [IsProbabilityMeasure μ] {A : Set W} (hA : MeasurableSet A) :
    Integrable (fun z ↦ (κ z).real A) μ :=
  Integrable.of_bound (κ.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one)

/-- Same-input kernel pushforward `probTvDist` bound under domination by a `μ`-integrable function
`g` (requiring no measurability of `z ↦ probTvDist (κ₁ z) (κ₂ z)`). -/
theorem probTvDist_comp_same_le_integral_of_le (κ₁ κ₂ : Kernel Z W)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (μ : Measure Z) [IsProbabilityMeasure μ]
    {g : Z → ℝ} (hg : Integrable g μ) (hle : ∀ z, probTvDist (κ₁ z) (κ₂ z) ≤ g z) :
    probTvDist (κ₁ ∘ₘ μ) (κ₂ ∘ₘ μ) ≤ ∫ z, g z ∂μ := by
  refine (probTvDist_le_iff_sub (κ₁ ∘ₘ μ) (κ₂ ∘ₘ μ)).mpr fun A hA ↦ ?_
  rw [measureReal_bind_eq_integral κ₁ μ hA, measureReal_bind_eq_integral κ₂ μ hA,
    ← integral_sub (integrable_kernel_real_apply κ₁ μ hA) (integrable_kernel_real_apply κ₂ μ hA)]
  exact integral_mono
    ((integrable_kernel_real_apply κ₁ μ hA).sub (integrable_kernel_real_apply κ₂ μ hA)) hg
    fun z ↦ (measureReal_sub_le_probTvDist (κ₁ z) (κ₂ z) hA).trans (hle z)

/-- **One-step inhomogeneous Markov kernel `probTvDist` inequality** (integrable majorant form): if
`probTvDist (κ₁ z) (κ₂ z) ≤ g z` for a `μ₁`-integrable `g`, then
`probTvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤ (∫ z, g z ∂μ₁) + probTvDist μ₁ μ₂`. -/
theorem probTvDist_comp_le_add_integral_of_le (κ₁ κ₂ : Kernel Z W)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (μ₁ μ₂ : Measure Z)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {g : Z → ℝ}
    (hg : Integrable g μ₁) (hle : ∀ z, probTvDist (κ₁ z) (κ₂ z) ≤ g z) :
    probTvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤ (∫ z, g z ∂μ₁) + probTvDist μ₁ μ₂ :=
  (probTvDist_triangle (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂)).trans
    (add_le_add (probTvDist_comp_same_le_integral_of_le κ₁ κ₂ μ₁ hg hle)
      (probTvDist_comp_le κ₂ μ₁ μ₂))

/-- **One-step inhomogeneous Markov kernel `probTvDist` inequality** (direct integrable form): if
`z ↦ probTvDist (κ₁ z) (κ₂ z)` is `μ₁`-integrable, then
`probTvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤ (∫ z, probTvDist (κ₁ z) (κ₂ z) ∂μ₁) + probTvDist μ₁ μ₂`. -/
theorem probTvDist_comp_le_add_integral (κ₁ κ₂ : Kernel Z W)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (μ₁ μ₂ : Measure Z)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hint : Integrable (fun z ↦ probTvDist (κ₁ z) (κ₂ z)) μ₁) :
    probTvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤
      (∫ z, probTvDist (κ₁ z) (κ₂ z) ∂μ₁) + probTvDist μ₁ μ₂ :=
  probTvDist_comp_le_add_integral_of_le κ₁ κ₂ μ₁ μ₂ hint (fun _ ↦ le_rfl)

/-- **One-step inhomogeneous Markov kernel `probTvDist` inequality** (measurable form): if
`z ↦ probTvDist (κ₁ z) (κ₂ z)` is measurable, it is automatically integrable (`≤ 1`) and
`probTvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤ (∫ z, probTvDist (κ₁ z) (κ₂ z) ∂μ₁) + probTvDist μ₁ μ₂`. -/
theorem probTvDist_comp_le_add_integral_of_measurable (κ₁ κ₂ : Kernel Z W)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (μ₁ μ₂ : Measure Z)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hmeas : Measurable (fun z ↦ probTvDist (κ₁ z) (κ₂ z))) :
    probTvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤
      (∫ z, probTvDist (κ₁ z) (κ₂ z) ∂μ₁) + probTvDist μ₁ μ₂ := by
  refine probTvDist_comp_le_add_integral κ₁ κ₂ μ₁ μ₂
    (Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun z ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]
  exact probTvDist_le_one (κ₁ z) (κ₂ z)

/-- **One-step inhomogeneous Markov kernel `probTvDist` inequality** (uniform bound form, requiring
no measurability of `probTvDist`): if `probTvDist (κ₁ z) (κ₂ z) ≤ c` for all `z`, then
`probTvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤ c + probTvDist μ₁ μ₂`. -/
theorem probTvDist_comp_le_add_of_forall_le (κ₁ κ₂ : Kernel Z W)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (μ₁ μ₂ : Measure Z)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {c : ℝ}
    (hc : ∀ z, probTvDist (κ₁ z) (κ₂ z) ≤ c) :
    probTvDist (κ₁ ∘ₘ μ₁) (κ₂ ∘ₘ μ₂) ≤ c + probTvDist μ₁ μ₂ := by
  simpa using probTvDist_comp_le_add_integral_of_le κ₁ κ₂ μ₁ μ₂ (integrable_const c) hc

end ProbTvBounds

end Papers.arxiv_2310_05792
