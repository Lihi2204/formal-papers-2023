module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Hernandez, Angel Garcia-Fernandez,
   Simon Maskell, "Non-Myopic Sensor Control for Target Search and Track Using a Sample-Based
   GOSPA Implementation", arXiv:2308.07088, https://arxiv.org/abs/2308.07088. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.Gospa
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.MeasureTheory.Integral.Bind

/-!
# Multi-Step MS-GOSPA, MMS-GOSPA, and AMMS-GOSPA Error Decomposition

This module formalizes the predictive GOSPA error metrics from Sections 3 and 4.1 of
Hernandez, Garcia-Fernandez, and Maskell (`arXiv:2308.07088`), together with causal trajectory
measurement laws constructed from Markov observation kernels and the general min-expectation
interchange inequality used in non-myopic dynamic programming.

## Main declarations

- `Papers.arxiv_2308_07088.msGospa`, `Papers.arxiv_2308_07088.mmsGospaOn`,
  `Papers.arxiv_2308_07088.mmsGospa`, `Papers.arxiv_2308_07088.ammsGospa`:
  Mean Squared GOSPA (MS-GOSPA), Minimum MS-GOSPA (MMS-GOSPA), and Average MMS-GOSPA
  (AMMS-GOSPA) errors on finite target-state sets.
- `Papers.arxiv_2308_07088.msGospa_empty_le_of_card_ge_two`,
  `Papers.arxiv_2308_07088.mmsGospa_eq_min_empty_singleton`:
  reduction proving that when ground-truth sets have cardinality at most `1` a.e., no estimate of
  cardinality `≥ 2` can strictly improve upon `∅`.
- `Papers.arxiv_2308_07088.prefixFun`, `Papers.arxiv_2308_07088.trajMeasure`,
  `Papers.arxiv_2308_07088.trajMeasure_prefix_map`:
  causal sequential observation probability measure over `Fin T → Z` and marginal consistency.
- `Papers.arxiv_2308_07088.msGospaMulti`, `Papers.arxiv_2308_07088.mmsGospaMulti`,
  `Papers.arxiv_2308_07088.ammsGospaMulti`,
  `Papers.arxiv_2308_07088.mmsGospaMulti_eq_sum`,
  `Papers.arxiv_2308_07088.ammsGospaMulti_eq_sum`:
  time-step decomposition of multi-step MMS-GOSPA and AMMS-GOSPA errors.
- `Papers.arxiv_2308_07088.iInf_integral_ge_integral_iInf_finite`,
  `Papers.arxiv_2308_07088.iInf_integral_eq_integral_iInf_iff_exists_ae_min`:
  interchange inequality `∫ ω, ⨅ b, Φ ω b ∂μ ≤ ⨅ b, ∫ ω, Φ ω b ∂μ` with exact iff equality
  criterion.

## Source correspondence

- `arXiv_manuscript_Oct_2023.tex` (`arXiv:2308.07088`, Section 3,
  eqs. `(292)-(318)`): `msGospa`, `mmsGospa`, `ammsGospa`.
- Section 4.1 (, eqs. `(384)-(425)`): `trajMeasure`, `msGospaMulti`,
  `mmsGospaMulti_eq_sum`, `ammsGospaMulti_eq_sum`.
- Section 6.2.1 footnote (lines `1006-1012`): `iInf_integral_ge_integral_iInf_finite`,
  `iInf_integral_eq_integral_iInf_iff_exists_ae_min`.

## Formalization Notes

Section 6.2.1 footnote (lines `1006-1012`) claims equality holds only if `Φ` is independent of
`z_t` and states a strict sum inequality; `iInf_integral_eq_integral_iInf_iff_exists_ae_min`
gives the exact common-a.e.-minimizer equivalence, and a compiling counterexample appears in
`Papers/arxiv_2308_07088/Errata.lean` and `README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2308_07088

section SingleStepErrors

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace (Finset α)]

/-- Mean squared GOSPA (`p = 2, α = 2`) error of an estimate `Xhat` under target-set
distribution `μ` and cutoff `c`. -/
noncomputable def msGospa (c : ℝ) (μ : Measure (Finset α)) (Xhat : Finset α) : ℝ :=
  ∫ X, Metric.gospaDist c 2 X Xhat ^ 2 ∂μ

/-- Definitional unfolding of `msGospa`. -/
lemma msGospa_def (c : ℝ) (μ : Measure (Finset α)) (Xhat : Finset α) :
    msGospa c μ Xhat = ∫ X, Metric.gospaDist c 2 X Xhat ^ 2 ∂μ := by rfl

/-- `msGospa` is always nonnegative. -/
lemma msGospa_nonneg (c : ℝ) (μ : Measure (Finset α)) (Xhat : Finset α) :
    0 ≤ msGospa c μ Xhat := by
  rw [msGospa_def]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Minimum mean squared GOSPA error restricted to a candidate collection `𝒞`. -/
noncomputable def mmsGospaOn (c : ℝ) (μ : Measure (Finset α)) (𝒞 : Set (Finset α)) : ℝ :=
  ⨅ Xhat : 𝒞, msGospa c μ Xhat.1

/-- Definitional unfolding of `mmsGospaOn`. -/
lemma mmsGospaOn_def (c : ℝ) (μ : Measure (Finset α)) (𝒞 : Set (Finset α)) :
    mmsGospaOn c μ 𝒞 = ⨅ Xhat : 𝒞, msGospa c μ Xhat.1 := by rfl

/-- Minimum mean squared GOSPA error over all finite target-state estimates. -/
noncomputable def mmsGospa (c : ℝ) (μ : Measure (Finset α)) : ℝ :=
  ⨅ Xhat : Finset α, msGospa c μ Xhat

/-- Definitional unfolding of `mmsGospa`. -/
lemma mmsGospa_def (c : ℝ) (μ : Measure (Finset α)) :
    mmsGospa c μ = ⨅ Xhat : Finset α, msGospa c μ Xhat := by rfl

/-- `mmsGospaOn` is nonnegative whenever `𝒞` is nonempty. -/
lemma mmsGospaOn_nonneg (c : ℝ) (μ : Measure (Finset α)) {𝒞 : Set (Finset α)}
    (h𝒞 : 𝒞.Nonempty) : 0 ≤ mmsGospaOn c μ 𝒞 := by
  have : Nonempty 𝒞 := h𝒞.to_subtype
  rw [mmsGospaOn_def]
  exact le_ciInf fun Xhat ↦ msGospa_nonneg c μ Xhat.1

/-- `mmsGospa` is always nonnegative. -/
lemma mmsGospa_nonneg (c : ℝ) (μ : Measure (Finset α)) : 0 ≤ mmsGospa c μ := by
  rw [mmsGospa_def]
  exact le_ciInf fun Xhat ↦ msGospa_nonneg c μ Xhat

private lemma bddBelow_range_msGospa (c : ℝ) (μ : Measure (Finset α)) :
    BddBelow (Set.range (msGospa c μ)) :=
  ⟨0, by rintro _ ⟨Xhat, rfl⟩; exact msGospa_nonneg c μ Xhat⟩

/-- Any finite set `Xhat` achieves at least `mmsGospa`. -/
lemma mmsGospa_le_msGospa (c : ℝ) (μ : Measure (Finset α)) (Xhat : Finset α) :
    mmsGospa c μ ≤ msGospa c μ Xhat := by
  rw [mmsGospa_def]
  exact ciInf_le (bddBelow_range_msGospa c μ) Xhat

/-- Any candidate `Xhat ∈ 𝒞` achieves at least `mmsGospaOn`. -/
lemma mmsGospaOn_le_msGospa (c : ℝ) (μ : Measure (Finset α)) {𝒞 : Set (Finset α)}
    {Xhat : Finset α} (hX : Xhat ∈ 𝒞) : mmsGospaOn c μ 𝒞 ≤ msGospa c μ Xhat := by
  rw [mmsGospaOn_def]
  have hbdd : BddBelow (Set.range fun Y : 𝒞 ↦ msGospa c μ Y.1) :=
    ⟨(0 : ℝ), by rintro _ ⟨Y, rfl⟩; exact msGospa_nonneg c μ Y.1⟩
  exact ciInf_le hbdd ⟨Xhat, hX⟩

/-- Unconstrained `mmsGospa` is bounded above by `mmsGospaOn` for any nonempty `𝒞`. -/
lemma mmsGospa_le_mmsGospaOn (c : ℝ) (μ : Measure (Finset α)) {𝒞 : Set (Finset α)}
    (h𝒞 : 𝒞.Nonempty) : mmsGospa c μ ≤ mmsGospaOn c μ 𝒞 := by
  have : Nonempty 𝒞 := h𝒞.to_subtype
  rw [mmsGospaOn_def]
  exact le_ciInf fun Xhat ↦ mmsGospa_le_msGospa c μ Xhat.1

section AverageErrors

variable {Z : Type*} [MeasurableSpace Z]

/-- Average MMS-GOSPA error with respect to measurement law `ν` and posterior map `post`. -/
noncomputable def ammsGospa (c : ℝ) (post : Z → Measure (Finset α)) (ν : Measure Z) : ℝ :=
  ∫ z, mmsGospa c (post z) ∂ν

/-- Definitional unfolding of `ammsGospa`. -/
lemma ammsGospa_def (c : ℝ) (post : Z → Measure (Finset α)) (ν : Measure Z) :
    ammsGospa c post ν = ∫ z, mmsGospa c (post z) ∂ν := by rfl

/-- Average candidate-restricted MMS-GOSPA error with respect to `ν`. -/
noncomputable def ammsGospaOn (c : ℝ) (post : Z → Measure (Finset α))
    (ν : Measure Z) (𝒞 : Z → Set (Finset α)) : ℝ :=
  ∫ z, mmsGospaOn c (post z) (𝒞 z) ∂ν

/-- Definitional unfolding of `ammsGospaOn`. -/
lemma ammsGospaOn_def (c : ℝ) (post : Z → Measure (Finset α))
    (ν : Measure Z) (𝒞 : Z → Set (Finset α)) :
    ammsGospaOn c post ν 𝒞 = ∫ z, mmsGospaOn c (post z) (𝒞 z) ∂ν := by rfl

/-- `ammsGospa` is always nonnegative. -/
lemma ammsGospa_nonneg (c : ℝ) (post : Z → Measure (Finset α)) (ν : Measure Z) :
    0 ≤ ammsGospa c post ν := by
  rw [ammsGospa_def]
  exact integral_nonneg fun z ↦ mmsGospa_nonneg c (post z)

/-- `ammsGospaOn` is nonnegative whenever each candidate set `𝒞 z` is nonempty. -/
lemma ammsGospaOn_nonneg (c : ℝ) (post : Z → Measure (Finset α)) (ν : Measure Z)
    {𝒞 : Z → Set (Finset α)} (h𝒞 : ∀ z, (𝒞 z).Nonempty) :
    0 ≤ ammsGospaOn c post ν 𝒞 := by
  rw [ammsGospaOn_def]
  exact integral_nonneg fun z ↦ mmsGospaOn_nonneg c (post z) (h𝒞 z)

end AverageErrors

omit [MeasurableSpace (Finset α)] in
private lemma gospaDist_sq_empty_le_of_card_le_one {c : ℝ} (hc : 0 < c)
    {X Xhat : Finset α} (hX : X.card ≤ 1) (hXhat : 2 ≤ Xhat.card) :
    Metric.gospaDist c 2 X ∅ ^ 2 ≤ Metric.gospaDist c 2 X Xhat ^ 2 := by
  have hp2 : (0 : ℝ) < 2 := by norm_num
  have h1 : Metric.gospaDist c 2 X ∅ ^ (2 : ℝ) = Metric.gospaDistPow c 2 X ∅ :=
    Metric.gospaDist_rpow hc hp2 X ∅
  have h2 : Metric.gospaDist c 2 X Xhat ^ (2 : ℝ) = Metric.gospaDistPow c 2 X Xhat :=
    Metric.gospaDist_rpow hc hp2 X Xhat
  rw [Real.rpow_two] at h1 h2
  rw [h1, h2]
  obtain ⟨γ, hγ, hcost⟩ := Metric.exists_gospaAssignment_eq_gospaDistPow hc.le 2 X Xhat
  rw [← hcost, Metric.gospaCost_def]
  have hsum_nonneg : 0 ≤ ∑ q ∈ γ, dist q.1 q.2 ^ (2 : ℝ) :=
    Finset.sum_nonneg fun q _ ↦ Real.rpow_nonneg dist_nonneg 2
  have hX0 : X = ∅ ∨ ∃ x, X = {x} := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hX with h0 | h1c
    · exact Or.inl (Finset.card_eq_zero.mp h0)
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1c
      exact Or.inr ⟨x, hx⟩
  rcases hX0 with rfl | ⟨x, rfl⟩
  · have hpow0 : Metric.gospaDistPow c 2 (∅ : Finset α) ∅ = 0 := by
      rw [← h1, Metric.gospaDist_empty_empty]
      norm_num
    rw [hpow0]
    have hc2 : 0 ≤ c ^ (2 : ℝ) / 2 := by positivity
    have hXhat0 : (0 : ℝ) ≤ (Xhat.card : ℝ) - γ.card :=
      sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_right)
    have h0' : (0 : ℝ) ≤ ((∅ : Finset α).card : ℝ) - γ.card :=
      sub_nonneg.mpr (Nat.cast_le.mpr hγ.card_le_left)
    exact add_nonneg hsum_nonneg (mul_nonneg hc2 (add_nonneg h0' hXhat0))
  · have hpow1 : Metric.gospaDistPow c 2 ({x} : Finset α) ∅ = c ^ (2 : ℝ) / 2 := by
      rw [← h1, Metric.gospaDist_two_singleton_empty hc x, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hpow1]
    have hγcard : γ.card ≤ 1 := by simpa using hγ.card_le_left
    have hdiff :
        (1 : ℝ) ≤ (({x} : Finset α).card : ℝ) - γ.card + ((Xhat.card : ℝ) - γ.card) := by
      simp only [Finset.card_singleton, Nat.cast_one]
      have h1r : (γ.card : ℝ) ≤ 1 := by exact_mod_cast hγcard
      have h2r : (2 : ℝ) ≤ Xhat.card := by exact_mod_cast hXhat
      linarith
    have hc2 : 0 ≤ c ^ (2 : ℝ) / 2 := by positivity
    simp only [Real.rpow_two]
    have hmul : c ^ 2 / 2 ≤
        c ^ 2 / 2 * ((({x} : Finset α).card : ℝ) - γ.card + ((Xhat.card : ℝ) - γ.card)) := by
      nlinarith
    simp only [Real.rpow_two] at hsum_nonneg
    linarith

/-- On any probability distribution supported on finite sets of cardinality at most `1`, no
estimate `Xhat` of cardinality `≥ 2` can achieve strictly lower MS-GOSPA than the empty
estimate `∅`. -/
theorem msGospa_empty_le_of_card_ge_two {c : ℝ} (hc : 0 < c) {μ : Measure (Finset α)}
    (hcard : ∀ᵐ X ∂μ, X.card ≤ 1) {Xhat : Finset α} (hXhat : 2 ≤ Xhat.card)
    (hint0 : Integrable (fun X ↦ Metric.gospaDist c 2 X ∅ ^ 2) μ)
    (hintX : Integrable (fun X ↦ Metric.gospaDist c 2 X Xhat ^ 2) μ) :
    msGospa c μ ∅ ≤ msGospa c μ Xhat := by
  rw [msGospa_def, msGospa_def]
  refine integral_mono_ae hint0 hintX ?_
  filter_upwards [hcard] with X hX
  exact gospaDist_sq_empty_le_of_card_le_one hc hX hXhat

/-- When ground-truth target sets have cardinality at most `1` a.e. and single-target GOSPA
squared errors are integrable, unconstrained `mmsGospa` equals the infimum over `∅` and
singleton estimates `{y}`. -/
theorem mmsGospa_eq_min_empty_singleton {c : ℝ} (hc : 0 < c) {μ : Measure (Finset α)}
    (hcard : ∀ᵐ X ∂μ, X.card ≤ 1)
    (hint : ∀ Xhat : Finset α, Integrable (fun X ↦ Metric.gospaDist c 2 X Xhat ^ 2) μ) :
    mmsGospa c μ = min (msGospa c μ ∅) (⨅ y : α, msGospa c μ {y}) := by
  by_cases hα : Nonempty α
  · refine le_antisymm ?_ ?_
    · refine le_min (mmsGospa_le_msGospa c μ ∅) ?_
      exact le_ciInf fun y ↦ mmsGospa_le_msGospa c μ {y}
    · rw [mmsGospa_def]
      refine le_ciInf fun Xhat ↦ ?_
      by_cases h0 : Xhat.card = 0
      · rw [Finset.card_eq_zero.mp h0]
        exact min_le_left _ _
      · by_cases h1 : Xhat.card = 1
        · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp h1
          exact (min_le_right _ _).trans
            (ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact msGospa_nonneg _ _ _⟩ y)
        · have hge2 : 2 ≤ Xhat.card := by omega
          exact (min_le_left _ _).trans
            (msGospa_empty_le_of_card_ge_two hc hcard hge2 (hint ∅) (hint Xhat))
  · have hempty : ∀ Xhat : Finset α, Xhat = ∅ := by
      intro Xhat
      by_contra hne
      obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hα ⟨x⟩
    have hinf : mmsGospa c μ = msGospa c μ ∅ := by
      refine le_antisymm (mmsGospa_le_msGospa c μ ∅) ?_
      rw [mmsGospa_def]
      exact le_ciInf fun Xhat ↦ by rw [hempty Xhat]
    have hsing : (⨅ y : α, msGospa c μ {y}) = 0 := by
      have : IsEmpty α := not_nonempty_iff.mp hα
      simp
    have hms0 : msGospa c μ ∅ = 0 := by
      rw [msGospa_def]
      have hfn : (fun X : Finset α ↦ Metric.gospaDist c 2 X ∅ ^ 2) = fun _ ↦ 0 := by
        ext X
        rw [hempty X, Metric.gospaDist_empty_empty]
        simp
      rw [hfn, integral_zero]
    rw [hinf, hsing, hms0, min_self]

end SingleStepErrors

section MinExpectationInterchange

private lemma finset_inf'_eq_ciInf {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = ⨅ b : B, f b := by
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun b ↦ Finset.inf'_le f (Finset.mem_univ b)
  · exact Finset.le_inf' Finset.univ_nonempty _ fun b _ ↦
      ciInf_le (Finite.bddBelow_range f) b

private lemma finset_inf'_insert_eq {B : Type*} [DecidableEq B] (a : B) (s : Finset B)
    (hs : s.Nonempty) (f : B → ℝ) :
    (insert a s).inf' (Finset.insert_nonempty a s) f = f a ⊓ s.inf' hs f := by
  refine le_antisymm ?_ ?_
  · refine le_inf (Finset.inf'_le f (Finset.mem_insert_self a s)) ?_
    exact Finset.le_inf' hs f fun b hb ↦ Finset.inf'_le f (Finset.mem_insert_of_mem hb)
  · refine Finset.le_inf' (Finset.insert_nonempty a s) f fun b hb ↦ ?_
    rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact inf_le_left
    · exact inf_le_right.trans (Finset.inf'_le f hbs)

private lemma integrable_finset_inf' {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : Ω → B → ℝ} (hΦ : ∀ b, Integrable (fun ω ↦ Φ ω b) μ) :
    ∀ s : Finset B, ∀ hs : s.Nonempty, Integrable (fun ω ↦ s.inf' hs (fun b ↦ Φ ω b)) μ := by
  classical
  intro s
  induction s using Finset.induction with
  | empty =>
      intro hs
      exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s ha ih =>
      intro _
      by_cases hs' : s.Nonempty
      · have heq : (fun ω ↦ (insert a s).inf' (Finset.insert_nonempty a s) (fun b ↦ Φ ω b)) =
            fun ω ↦ Φ ω a ⊓ s.inf' hs' (fun b ↦ Φ ω b) := by
          ext ω
          exact finset_inf'_insert_eq a s hs' (fun b ↦ Φ ω b)
        rw [heq]
        exact (hΦ a).inf (ih hs')
      · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
        simpa using hΦ a

/-- The pointwise infimum of finitely many integrable functions is integrable. -/
lemma integrable_iInf_finite {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Finite B] [Nonempty B] {Φ : Ω → B → ℝ} (hΦ : ∀ b, Integrable (fun ω ↦ Φ ω b) μ) :
    Integrable (fun ω ↦ ⨅ b : B, Φ ω b) μ := by
  have : Fintype B := Fintype.ofFinite B
  have heq : (fun ω ↦ ⨅ b : B, Φ ω b) =
      fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun b ↦ Φ ω b) := by
    ext ω
    exact (finset_inf'_eq_ciInf (fun b ↦ Φ ω b)).symm
  rw [heq]
  exact integrable_finset_inf' hΦ Finset.univ Finset.univ_nonempty

/-- Fundamental min-expectation interchange inequality:
`∫ ω, (⨅ b, Φ ω b) ∂μ ≤ ⨅ b, ∫ ω, Φ ω b ∂μ`. -/
theorem iInf_integral_ge_integral_iInf_finite {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Finite B] [Nonempty B] {Φ : Ω → B → ℝ} (hΦ : ∀ b, Integrable (fun ω ↦ Φ ω b) μ) :
    ∫ ω, (⨅ b : B, Φ ω b) ∂μ ≤ ⨅ b : B, ∫ ω, Φ ω b ∂μ := by
  have hint : Integrable (fun ω ↦ ⨅ b : B, Φ ω b) μ := integrable_iInf_finite hΦ
  refine le_ciInf fun b ↦ ?_
  refine integral_mono hint (hΦ b) fun ω ↦ ?_
  exact ciInf_le (Finite.bddBelow_range _) b

/-- Equality holds in `iInf_integral_ge_integral_iInf_finite` whenever a single choice `b₀`
minimizes `Φ ω` almost everywhere. -/
theorem iInf_integral_eq_integral_iInf_of_ae_min {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Finite B] [Nonempty B] {Φ : Ω → B → ℝ} (hΦ : ∀ b, Integrable (fun ω ↦ Φ ω b) μ)
    {b₀ : B} (hb₀ : ∀ᵐ ω ∂μ, ∀ b : B, Φ ω b₀ ≤ Φ ω b) :
    ∫ ω, (⨅ b : B, Φ ω b) ∂μ = ⨅ b : B, ∫ ω, Φ ω b ∂μ := by
  refine le_antisymm (iInf_integral_ge_integral_iInf_finite hΦ) ?_
  refine (ciInf_le (Finite.bddBelow_range fun b ↦ ∫ ω, Φ ω b ∂μ) b₀).trans_eq ?_
  refine integral_congr_ae ?_
  filter_upwards [hb₀] with ω hω
  exact le_antisymm (le_ciInf hω) (ciInf_le (Finite.bddBelow_range (Φ ω)) b₀)

/-- Equality holds in `iInf_integral_ge_integral_iInf_finite` when `Φ` does not depend on `ω`. -/
theorem iInf_integral_eq_integral_iInf_of_const {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Nonempty Ω] [Finite B] [Nonempty B] {Φ : Ω → B → ℝ}
    (hΦ : ∀ b, Integrable (fun ω ↦ Φ ω b) μ)
    (hconst : ∀ ω₁ ω₂ b, Φ ω₁ b = Φ ω₂ b) :
    ∫ ω, (⨅ b : B, Φ ω b) ∂μ = ⨅ b : B, ∫ ω, Φ ω b ∂μ := by
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_min_image Finset.univ (Φ ω₀) Finset.univ_nonempty
  exact iInf_integral_eq_integral_iInf_of_ae_min hΦ (b₀ := b₀)
    (ae_of_all μ fun ω b ↦ by rw [hconst ω ω₀ b₀, hconst ω ω₀ b]; exact hb₀ b (Finset.mem_univ b))

/-- Exact characterization of equality in `iInf_integral_ge_integral_iInf_finite`:
`∫ ω, (⨅ b, Φ ω b) ∂μ = ⨅ b, ∫ ω, Φ ω b ∂μ` holds if and only if some fixed `b₀ : B`
minimizes `Φ ω` almost everywhere with respect to `μ`. -/
theorem iInf_integral_eq_integral_iInf_iff_exists_ae_min {Ω B : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Finite B] [Nonempty B] {Φ : Ω → B → ℝ}
    (hΦ : ∀ b, Integrable (fun ω ↦ Φ ω b) μ) :
    ∫ ω, (⨅ b : B, Φ ω b) ∂μ = ⨅ b : B, ∫ ω, Φ ω b ∂μ ↔
      ∃ b₀ : B, ∀ᵐ ω ∂μ, ∀ b : B, Φ ω b₀ ≤ Φ ω b := by
  refine ⟨fun heq ↦ ?_, fun ⟨b₀, hb₀⟩ ↦ iInf_integral_eq_integral_iInf_of_ae_min hΦ hb₀⟩
  have : Fintype B := Fintype.ofFinite B
  obtain ⟨b₀, _, hb₀⟩ :=
    Finset.exists_min_image Finset.univ (fun b ↦ ∫ ω, Φ ω b ∂μ) Finset.univ_nonempty
  refine ⟨b₀, ?_⟩
  have hint : Integrable (fun ω ↦ ⨅ b : B, Φ ω b) μ := integrable_iInf_finite hΦ
  have hmin : ∫ ω, Φ ω b₀ ∂μ = ⨅ b : B, ∫ ω, Φ ω b ∂μ :=
    le_antisymm (le_ciInf fun b ↦ hb₀ b (Finset.mem_univ b))
      (ciInf_le (Finite.bddBelow_range _) b₀)
  have hdiff0 : ∫ ω, (Φ ω b₀ - ⨅ b : B, Φ ω b) ∂μ = 0 := by
    rw [integral_sub (hΦ b₀) hint, heq, hmin, sub_self]
  have hnn : 0 ≤ᵐ[μ] fun ω ↦ Φ ω b₀ - ⨅ b : B, Φ ω b :=
    ae_of_all μ fun ω ↦ sub_nonneg.mpr (ciInf_le (Finite.bddBelow_range _) b₀)
  have hae : (fun ω ↦ Φ ω b₀ - ⨅ b : B, Φ ω b) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn ((hΦ b₀).sub hint)).mp hdiff0
  filter_upwards [hae] with ω hω b
  have hEq : Φ ω b₀ = ⨅ c : B, Φ ω c := sub_eq_zero.mp hω
  rw [hEq]
  exact ciInf_le (Finite.bddBelow_range _) b

end MinExpectationInterchange

section CausalTrajectory

variable {Z A : Type*} [MeasurableSpace Z]

/-- Restriction of a length-`T` trajectory to its length-`t` prefix (`t ≤ T`). -/
def prefixFun {X : Type*} {T : ℕ} (t : ℕ) (ht : t ≤ T) (f : Fin T → X) : Fin t → X :=
  fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 ht⟩

/-- Unfolding of `prefixFun`. -/
lemma prefixFun_def {X : Type*} {T : ℕ} (t : ℕ) (ht : t ≤ T) (f : Fin T → X) :
    prefixFun t ht f = fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 ht⟩ := by rfl

@[simp]
lemma prefixFun_apply {X : Type*} {T : ℕ} (t : ℕ) (ht : t ≤ T) (f : Fin T → X) (i : Fin t) :
    prefixFun t ht f i = f ⟨i.1, lt_of_lt_of_le i.2 ht⟩ := by rfl

@[simp]
lemma prefixFun_refl {X : Type*} (T : ℕ) (f : Fin T → X) :
    prefixFun T le_rfl f = f := by
  ext i
  rfl

lemma prefixFun_init {X : Type*} {t : ℕ} (f : Fin (t + 1) → X) :
    prefixFun t (Nat.le_succ t) f = Fin.init f := by
  ext i
  rfl

lemma prefixFun_comp {X : Type*} {t₁ t₂ T : ℕ} (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ T) (f : Fin T → X) :
    prefixFun t₁ h₁ (prefixFun t₂ h₂ f) = prefixFun t₁ (h₁.trans h₂) f := by
  ext i
  rfl

lemma measurable_prefixFun {X : Type*} [MeasurableSpace X] {T : ℕ} (t : ℕ) (ht : t ≤ T) :
    Measurable (prefixFun t ht : (Fin T → X) → (Fin t → X)) :=
  Measurable.of_eval fun (i : Fin t) ↦
    measurable_pi_apply (⟨i.1, lt_of_lt_of_le i.2 ht⟩ : Fin T)

private lemma measurable_finInit {X : Type*} [MeasurableSpace X] {t : ℕ} :
    Measurable (Fin.init : (Fin (t + 1) → X) → (Fin t → X)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castSucc i)

private lemma measurable_finSnoc_right {X : Type*} [MeasurableSpace X] {t : ℕ} (h : Fin t → X) :
    Measurable (fun x : X ↦ Fin.snoc (α := fun _ ↦ X) h x) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_id
  · simp [Fin.snoc_castSucc]

private lemma measurable_finSnoc_uncurry {X : Type*} [MeasurableSpace X] {t : ℕ} :
    Measurable (fun p : (Fin t → X) × X ↦ Fin.snoc (α := fun _ ↦ X) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

/-- Joint trajectory law on `Fin t → Z` induced recursively by causal step Markov kernels
`step k a : Kernel (Fin k → Z) Z`. -/
noncomputable def trajMeasure
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z) :
    (t : ℕ) → (Fin t → A) → Measure (Fin t → Z)
  | 0, _ => Measure.dirac (fun i ↦ Fin.elim0 i)
  | t + 1, a => (trajMeasure step t (Fin.init a)).bind
      fun h ↦ (step t a h).map (Fin.snoc (α := fun _ ↦ Z) h)

/-- Step-unfolding equation for `trajMeasure`. -/
lemma trajMeasure_succ
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (t : ℕ) (a : Fin (t + 1) → A) :
    trajMeasure step (t + 1) a =
      (trajMeasure step t (Fin.init a)).bind
        fun h ↦ (step t a h).map (Fin.snoc (α := fun _ ↦ Z) h) := by rfl

private lemma measurable_trajStep
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)]
    (t : ℕ) (a : Fin (t + 1) → A) :
    Measurable (fun h : Fin t → Z ↦ (step t a h).map (Fin.snoc (α := fun _ ↦ Z) h)) := by
  let κ : Kernel (Fin t → Z) (Fin (t + 1) → Z) :=
    (Kernel.id ×ₖ step t a).map (fun p : (Fin t → Z) × Z ↦ Fin.snoc (α := fun _ ↦ Z) p.1 p.2)
  have heq : (fun h : Fin t → Z ↦ (step t a h).map (Fin.snoc (α := fun _ ↦ Z) h)) = κ := by
    ext h s hs
    rw [Kernel.map_apply' _ measurable_finSnoc_uncurry _ hs, Kernel.prod_apply]
    simp only [Kernel.id_apply]
    rw [Measure.dirac_prod, Measure.map_apply (measurable_finSnoc_right h) hs,
      Measure.map_apply (measurable_const.prodMk measurable_id : Measurable (Prod.mk h))
        (hs.preimage measurable_finSnoc_uncurry)]
    rfl
  rw [heq]
  exact κ.measurable

private lemma isProbabilityMeasure_bind_of_prob {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {K : X → Measure Y}
    (hK : Measurable K) (hprob : ∀ x, IsProbabilityMeasure (K x)) :
    IsProbabilityMeasure (μ.bind K) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
  simp [fun x ↦ (hprob x).measure_univ]

/-- Every `trajMeasure` is a probability measure whenever each step kernel is Markov. -/
instance instIsProbabilityMeasureTrajMeasure
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (t : ℕ) (a : Fin t → A) :
    IsProbabilityMeasure (trajMeasure step t a) := by
  induction t with
  | zero =>
      change IsProbabilityMeasure (Measure.dirac _)
      infer_instance
  | succ t ih =>
      rw [trajMeasure_succ]
      have : IsProbabilityMeasure (trajMeasure step t (Fin.init a)) := ih (Fin.init a)
      refine isProbabilityMeasure_bind_of_prob (measurable_trajStep step t a) fun h ↦ ?_
      exact (Measure.isProbabilityMeasure_map_iff (measurable_finSnoc_right h).aemeasurable).mpr
        inferInstance

/-- Dropping the last measurement recovers the `t`-step trajectory law under `Fin.init a`. -/
theorem trajMeasure_init_map
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (t : ℕ) (a : Fin (t + 1) → A) :
    (trajMeasure step (t + 1) a).map Fin.init = trajMeasure step t (Fin.init a) := by
  rw [trajMeasure_succ,
    Measure.map_bind (measurable_trajStep step t a).aemeasurable measurable_finInit.aemeasurable]
  have hmap : (fun h : Fin t → Z ↦
      ((step t a h).map (Fin.snoc (α := fun _ ↦ Z) h)).map Fin.init) =
      fun h ↦ Measure.dirac h := by
    ext h s hs
    rw [Measure.map_map measurable_finInit (measurable_finSnoc_right h)]
    have hcomp : (Fin.init ∘ fun x : Z ↦ Fin.snoc (α := fun _ ↦ Z) h x) = fun _ ↦ h := by
      ext x
      simp [Fin.init_snoc]
    rw [hcomp, Measure.map_const, measure_univ, one_smul]
  rw [hmap, Measure.bind_dirac]

private lemma trajMeasure_prefix_map_aux
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (t k T : ℕ) (hk : T - t = k) (ht : t ≤ T)
    (a : Fin T → A) :
    (trajMeasure step T a).map (prefixFun t ht) = trajMeasure step t (prefixFun t ht a) := by
  induction k generalizing T a with
  | zero =>
      obtain rfl : T = t := by omega
      have h0 : prefixFun T ht = (id : (Fin T → Z) → (Fin T → Z)) := by
        ext z i
        rfl
      have h0A : prefixFun T ht a = a := by
        ext i
        rfl
      rw [h0, h0A, Measure.map_id]
  | succ k ih =>
      obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
      have ht' : t ≤ T' := by omega
      have hk' : T' - t = k := by omega
      have hcomp : (prefixFun t ht : (Fin (T' + 1) → Z) → (Fin t → Z)) =
          prefixFun t ht' ∘ Fin.init := by
        ext z i
        rfl
      have hcompA : prefixFun t ht a = prefixFun t ht' (Fin.init a) := by
        ext i
        rfl
      rw [hcomp, ← Measure.map_map (measurable_prefixFun t ht') measurable_finInit,
        trajMeasure_init_map, ih T' hk' ht' (Fin.init a), hcompA]

/-- Marginal consistency: pushing the length-`T` trajectory law forward to any prefix of length
`t ≤ T` yields the length-`t` trajectory law under the corresponding action prefix. -/
theorem trajMeasure_prefix_map
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] {T : ℕ} (t : ℕ) (ht : t ≤ T) (a : Fin T → A) :
    (trajMeasure step T a).map (prefixFun t ht) = trajMeasure step t (prefixFun t ht a) :=
  trajMeasure_prefix_map_aux step t (T - t) T rfl ht a

/-- Integral disintegration over the last step of `trajMeasure`. -/
theorem integral_trajMeasure_step
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)] (t : ℕ) (a : Fin (t + 1) → A)
    {f : (Fin (t + 1) → Z) → ℝ} (hf : Integrable f (trajMeasure step (t + 1) a)) :
    ∫ z, f z ∂(trajMeasure step (t + 1) a) =
      ∫ h, ∫ x, f (Fin.snoc (α := fun _ ↦ Z) h x) ∂(step t a h)
        ∂(trajMeasure step t (Fin.init a)) := by
  rw [trajMeasure_succ] at hf ⊢
  rw [Measure.integral_bind (measurable_trajStep step t a).aemeasurable hf]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ h ∂(trajMeasure step t (Fin.init a)),
      Integrable f ((step t a h).map (Fin.snoc (α := fun _ ↦ Z) h)) :=
    (Measure.integrable_bind_iff (measurable_trajStep step t a) hf.aestronglyMeasurable).mp hf |>.1
  filter_upwards [hae] with h hh
  exact integral_map (measurable_finSnoc_right h).aemeasurable hh.aestronglyMeasurable

end CausalTrajectory

section MultiStepDecomposition

variable {α Z A : Type*} [PseudoMetricSpace α] [MeasurableSpace (Finset α)]

/-- Discounted multi-step MS-GOSPA error for estimate sequence `Xhat : (t : Fin T) → Finset α`. -/
noncomputable def msGospaMulti (c lam : ℝ) (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (Xhat : (t : Fin T) → Finset α) (z : Fin T → Z) (a : Fin T → A) : ℝ :=
  ∑ t : Fin T, lam ^ t.1 *
    msGospa c (post t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a)) (Xhat t)

/-- Definitional unfolding of `msGospaMulti`. -/
lemma msGospaMulti_def (c lam : ℝ) (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (Xhat : (t : Fin T) → Finset α) (z : Fin T → Z) (a : Fin T → A) :
    msGospaMulti c lam T post Xhat z a =
      ∑ t : Fin T, lam ^ t.1 *
        msGospa c (post t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a)) (Xhat t) := by
  rfl

/-- Discounted multi-step MMS-GOSPA error at measurement history `z` and actions `a`. -/
noncomputable def mmsGospaMulti (c lam : ℝ) (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (z : Fin T → Z) (a : Fin T → A) : ℝ :=
  ⨅ Xhat : (t : Fin T) → Finset α, msGospaMulti c lam T post Xhat z a

/-- Definitional unfolding of `mmsGospaMulti`. -/
lemma mmsGospaMulti_def (c lam : ℝ) (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (z : Fin T → Z) (a : Fin T → A) :
    mmsGospaMulti c lam T post z a =
      ⨅ Xhat : (t : Fin T) → Finset α, msGospaMulti c lam T post Xhat z a := by
  rfl

/-- Discounted multi-step AMMS-GOSPA error over causal trajectory law `trajMeasure step T a`. -/
noncomputable def ammsGospaMulti [MeasurableSpace Z] (c lam : ℝ) (T : ℕ)
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (a : Fin T → A) : ℝ :=
  ∫ z, mmsGospaMulti c lam T post z a ∂(trajMeasure step T a)

/-- Definitional unfolding of `ammsGospaMulti`. -/
lemma ammsGospaMulti_def [MeasurableSpace Z] (c lam : ℝ) (T : ℕ)
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (a : Fin T → A) :
    ammsGospaMulti c lam T step post a =
      ∫ z, mmsGospaMulti c lam T post z a ∂(trajMeasure step T a) := by
  rfl

private lemma iInf_finset_sum_pi {ι : Type*} {β : ι → Type*}
    [∀ i, Nonempty (β i)] (f : (i : ι) → β i → ℝ)
    (hbdd : ∀ i, BddBelow (Set.range (f i))) (s : Finset ι) :
    (⨅ x : (i : ι) → β i, ∑ i ∈ s, f i (x i)) = ∑ i ∈ s, ⨅ y : β i, f i y := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have hge : ∑ i ∈ insert a s, (⨅ y : β i, f i y) ≤
          ⨅ x : (i : ι) → β i, ∑ i ∈ insert a s, f i (x i) := by
        refine le_ciInf fun x ↦ ?_
        exact Finset.sum_le_sum fun i _ ↦ ciInf_le (hbdd i) (x i)
      refine le_antisymm ?_ hge
      rw [Finset.sum_insert ha, ← ih]
      have hbdd_ins : BddBelow (Set.range fun x : (i : ι) → β i ↦ ∑ i ∈ insert a s, f i (x i)) := by
        refine ⟨∑ i ∈ insert a s, (hbdd i).some, ?_⟩
        rintro _ ⟨x, rfl⟩
        exact Finset.sum_le_sum fun i _ ↦ (hbdd i).some_mem ⟨x i, rfl⟩
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun y ↦ ?_
      rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
      refine le_ciInf fun x ↦ ?_
      rw [sub_le_iff_le_add]
      have hupd : ∑ i ∈ insert a s, f i (Function.update x a y i) =
          (∑ i ∈ s, f i (x i)) + f a y := by
        rw [Finset.sum_insert ha, Function.update_self, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [Function.update_of_ne hne]
      rw [← hupd]
      exact ciInf_le hbdd_ins (Function.update x a y)

/-- Multi-step MMS-GOSPA decomposes additively across time steps (`Section 4.1`, eq. `(396)`). -/
theorem mmsGospaMulti_eq_sum {c lam : ℝ} (hlam : 0 ≤ lam) (T : ℕ)
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (z : Fin T → Z) (a : Fin T → A) :
    mmsGospaMulti c lam T post z a =
      ∑ t : Fin T, lam ^ t.1 *
        mmsGospa c (post t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a)) := by
  rw [mmsGospaMulti_def]
  simp_rw [msGospaMulti_def]
  have hpow : ∀ t : Fin T, 0 ≤ lam ^ t.1 := fun t ↦ pow_nonneg hlam t.1
  have hbdd : ∀ t : Fin T, BddBelow (Set.range fun X : Finset α ↦
      lam ^ t.1 * msGospa c (post t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a)) X) :=
    fun t ↦ ⟨0, by rintro _ ⟨X, rfl⟩; exact mul_nonneg (hpow t) (msGospa_nonneg _ _ _)⟩
  rw [iInf_finset_sum_pi _ hbdd Finset.univ]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Real.mul_iInf_of_nonneg (hpow t), mmsGospa_def]

private lemma integrable_and_integral_finset_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (fun ω ↦ f a ω) μ := hf a (Finset.mem_insert_self a s)
      have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine ⟨?_, ?_⟩
      · exact (ha_int.add hs.1).congr (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert ha])
      · simp only [Finset.sum_insert ha]
        rw [integral_add ha_int hs.1, hs.2]

private lemma integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ :=
  (integrable_and_integral_finset_sum s hf).2

/-- Multi-step AMMS-GOSPA decomposes as the discounted sum of single-step AMMS-GOSPA errors
under the marginal trajectory laws (`Section 4.1`, eq. `(419)`). -/
theorem ammsGospaMulti_eq_sum [MeasurableSpace Z] {c lam : ℝ} (hlam : 0 ≤ lam) (T : ℕ)
    (step : (k : ℕ) → (Fin (k + 1) → A) → Kernel (Fin k → Z) Z)
    [∀ k a, IsMarkovKernel (step k a)]
    (post : (t : Fin T) → (Fin (t.1 + 1) → Z) → (Fin (t.1 + 1) → A) → Measure (Finset α))
    (a : Fin T → A)
    (hint : ∀ t : Fin T, Integrable (fun z_pref : Fin (t.1 + 1) → Z ↦
      mmsGospa c (post t z_pref (prefixFun (t.1 + 1) t.2 a)))
      (trajMeasure step (t.1 + 1) (prefixFun (t.1 + 1) t.2 a))) :
    ammsGospaMulti c lam T step post a =
      ∑ t : Fin T, lam ^ t.1 *
        ammsGospa c (fun z_pref ↦ post t z_pref (prefixFun (t.1 + 1) t.2 a))
          (trajMeasure step (t.1 + 1) (prefixFun (t.1 + 1) t.2 a)) := by
  rw [ammsGospaMulti_def]
  have heq : (fun z ↦ mmsGospaMulti c lam T post z a) =
      fun z ↦ ∑ t : Fin T, lam ^ t.1 *
        mmsGospa c (post t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a)) := by
    ext z
    exact mmsGospaMulti_eq_sum hlam T post z a
  rw [heq]
  have hint_comp : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      Integrable (fun z : Fin T → Z ↦ lam ^ t.1 *
        mmsGospa c (post t (prefixFun (t.1 + 1) t.2 z) (prefixFun (t.1 + 1) t.2 a)))
        (trajMeasure step T a) := by
    intro t _
    have hmap := trajMeasure_prefix_map step (t.1 + 1) t.2 a
    have hint_map : Integrable (fun z_pref ↦
        mmsGospa c (post t z_pref (prefixFun (t.1 + 1) t.2 a)))
        ((trajMeasure step T a).map (prefixFun (t.1 + 1) t.2)) := by
      rw [hmap]
      exact hint t
    exact (hint_map.comp_measurable (measurable_prefixFun (t.1 + 1) t.2)).const_mul _
  rw [integral_finset_sum_local Finset.univ hint_comp]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [integral_const_mul, ammsGospa_def]
  have hmeas : AEStronglyMeasurable (fun z_pref ↦
      mmsGospa c (post t z_pref (prefixFun (t.1 + 1) t.2 a)))
      ((trajMeasure step T a).map (prefixFun (t.1 + 1) t.2)) := by
    rw [trajMeasure_prefix_map step (t.1 + 1) t.2 a]
    exact (hint t).aestronglyMeasurable
  rw [← trajMeasure_prefix_map step (t.1 + 1) t.2 a,
    integral_map (measurable_prefixFun (t.1 + 1) t.2).aemeasurable hmeas]

end MultiStepDecomposition

end Papers.arxiv_2308_07088
