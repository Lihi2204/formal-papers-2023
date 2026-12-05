module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Litvinov, "On Egorov's Theorem for
   Infinite Measure", arXiv:2309.08608, https://arxiv.org/abs/2309.08608. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Almost Everywhere Convergence, Almost Uniform Convergence, and Finite-Measure Egorov

Foundational definitions and finite-measure results for Semyon Litvinov's
*On Egorov's Theorem for Infinite Measure* (`arXiv:2309.08608`):

1. **Definitions of a.e. and a.u. convergence**: `Papers.arxiv_2309_08608.TendstoAE`,
   `Papers.arxiv_2309_08608.TendstoAlmostUniform`, and their API equivalences with Mathlib's
   `∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))`, `MeasureTheory.TendstoUniformlyOn`,
   and real-valued `MeasureTheory.lpNorm` convergence in `ℒ^∞(μ)`.
2. **Tail exceedance condition**: `Papers.arxiv_2309_08608.HasTailFiniteExceedance`, with
   countable-union and zero-reduction characterizations.
3. **Finite-measure Egorov theorem and infinite-measure counterexamples**:
   `Papers.arxiv_2309_08608.egorov_finite_measure` (from Mathlib's
   `MeasureTheory.tendstoUniformlyOn_of_ae_tendsto`) and the Lebesgue-measure counterexamples
   `χ_{(n-1, n]}` and `χ_{[n, ∞)}` on `(0, ∞)`.

## Source correspondence

Corresponds to Section 1 (and Section 2 `a.u. ⇒ a.e.`) of
`main.tex` (`arXiv:2309.08608`):

* Definition 1.1 (`(A.E.)` and `(A.U.)`): `TendstoAE`, `TendstoAlmostUniform`,
  `tendstoAE_iff_ae_tendsto`, `tendstoAlmostUniform_iff_tendstoUniformlyOn`.
* Theorem 1.1: `egorov_finite_measure`.
* Equation `(1)`: `HasTailFiniteExceedance`, `hasTailFiniteExceedance_iff_iUnion`.
* Unnumbered infinite-measure counterexamples on `(0, ∞)`: `PosReal`, `posLebesgue`, `seqIoc`,
  `seqIci`, `tendstoAE_seqIoc_zero`, `not_tendstoAlmostUniform_seqIoc_zero`,
  `tendstoAE_seqIci_zero`, `not_tendstoAlmostUniform_seqIci_zero`.
* Section 2 implication (`a.u. ⇒ a.e.`): `tendstoAE_of_tendstoAlmostUniform`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_08608

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A sequence `f : ℕ → Ω → ℝ` converges to `g : Ω → ℝ` *almost everywhere* with respect to `μ`
if there exists a measurable set `E` with `μ (univ \ E) = 0` such that `f n ω → g ω` for every
`ω ∈ E`. -/
def TendstoAE (μ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ μ (univ \ E) = 0 ∧
    ∀ ω ∈ E, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))

/-- Definitional unfolding of `TendstoAE`. -/
theorem tendstoAE_def (μ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) :
    TendstoAE μ f g ↔ ∃ E : Set Ω, MeasurableSet E ∧ μ (univ \ E) = 0 ∧
      ∀ ω ∈ E, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := Iff.rfl

/-- `TendstoAE` is equivalent to Mathlib's `∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))`.
Notice that `toMeasurable` yields a measurable full-measure set even without measurability of `f`
or `g`. -/
@[simp, grind =]
theorem tendstoAE_iff_ae_tendsto {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    TendstoAE μ f g ↔ ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := by
  refine ⟨fun ⟨E, _, hE0, hconv⟩ ↦ ?_, fun hae ↦ ?_⟩
  · rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hE0
    exact ⟨mem_univ ω, fun hmem ↦ hω (hconv ω hmem)⟩
  · let N := toMeasurable μ {ω | ¬ Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))}
    refine ⟨Nᶜ, (measurableSet_toMeasurable μ _).compl, ?_, fun ω hω ↦ ?_⟩
    · have hsub : univ \ Nᶜ = N := by ext ω; simp
      rw [hsub, measure_toMeasurable]
      exact ae_iff.mp hae
    · exact by_contra fun hnot ↦ hω (subset_toMeasurable μ _ hnot)

/-- Reducing `TendstoAE` to convergence to `0` of `f n - g`. -/
theorem tendstoAE_sub_zero_iff {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    TendstoAE μ (fun n ω ↦ f n ω - g ω) 0 ↔ TendstoAE μ f g := by
  simp only [tendstoAE_iff_ae_tendsto, Pi.zero_apply]
  refine eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  exact tendsto_sub_nhds_zero_iff

/-- A sequence `f : ℕ → Ω → ℝ` converges to `g : Ω → ℝ` *almost uniformly* with respect to `μ`
if for every `ε > 0` there exists a measurable set `E` with `μ (univ \ E) < ENNReal.ofReal ε` such
that `‖(f n - g) * χ_E‖_∞ → 0` as `n → ∞`, expressed via `eLpNormEssSup` on `ℝ≥0∞` so that
unbounded initial terms do not degenerate to `0`. -/
def TendstoAlmostUniform (μ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ E : Set Ω, MeasurableSet E ∧ μ (univ \ E) < ENNReal.ofReal ε ∧
    Tendsto (fun n ↦ eLpNormEssSup (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) μ) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoAlmostUniform`. -/
theorem tendstoAlmostUniform_def (μ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) :
    TendstoAlmostUniform μ f g ↔
      ∀ ε : ℝ, 0 < ε → ∃ E : Set Ω, MeasurableSet E ∧ μ (univ \ E) < ENNReal.ofReal ε ∧
        Tendsto (fun n ↦ eLpNormEssSup (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) μ)
          atTop (𝓝 0) := Iff.rfl

omit [MeasurableSpace Ω] in
private lemma mul_indicator_one_eq_indicator (E : Set Ω) (h : Ω → ℝ) :
    (fun ω ↦ h ω * E.indicator 1 ω) = E.indicator h := by
  ext ω
  by_cases hω : ω ∈ E <;> simp [hω]

/-- `TendstoAlmostUniform` expressed with `Set.indicator` inside `eLpNormEssSup`. -/
theorem tendstoAlmostUniform_iff_indicator {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    TendstoAlmostUniform μ f g ↔
      ∀ ε : ℝ, 0 < ε → ∃ E : Set Ω, MeasurableSet E ∧ μ (univ \ E) < ENNReal.ofReal ε ∧
        Tendsto (fun n ↦ eLpNormEssSup (E.indicator (fun ω ↦ f n ω - g ω)) μ) atTop (𝓝 0) := by
  simp only [tendstoAlmostUniform_def, mul_indicator_one_eq_indicator]

/-- `TendstoAlmostUniform` with an arbitrary `ε : ℝ≥0∞`, `0 < ε`, and `μ (univ \ E) ≤ ε`. -/
theorem tendstoAlmostUniform_iff_le_ennreal {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    TendstoAlmostUniform μ f g ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set Ω, MeasurableSet E ∧ μ (univ \ E) ≤ ε ∧
        Tendsto (fun n ↦ eLpNormEssSup (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) μ)
          atTop (𝓝 0) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases eq_or_ne ε ⊤ with rfl | htop
    · obtain ⟨E, hEm, -, ht⟩ := h 1 one_pos
      exact ⟨E, hEm, le_top, ht⟩
    · obtain ⟨E, hEm, hlt, ht⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' htop)
      exact ⟨E, hEm, hlt.le.trans_eq (ENNReal.ofReal_toReal htop), ht⟩
  · obtain ⟨E, hEm, hle, ht⟩ := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    exact ⟨E, hEm, hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)), ht⟩

/-- Reducing `TendstoAlmostUniform` to convergence to `0` of `f n - g`. -/
theorem tendstoAlmostUniform_sub_zero_iff {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    TendstoAlmostUniform μ (fun n ω ↦ f n ω - g ω) 0 ↔ TendstoAlmostUniform μ f g := by
  simp [tendstoAlmostUniform_def]

/-- Bridge between `eLpNormEssSup (E.indicator h) μ` and `lpNorm` when `h` is measurable and
eventually essentially bounded on `E`. -/
theorem tendstoAlmostUniform_iff_lpNorm {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g) :
    TendstoAlmostUniform μ f g ↔
      ∀ ε : ℝ, 0 < ε → ∃ E : Set Ω, MeasurableSet E ∧ μ (univ \ E) < ENNReal.ofReal ε ∧
        (∀ᶠ n in atTop, MemLp (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) ∞ μ) ∧
        Tendsto (fun n ↦ lpNorm (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) ∞ μ)
          atTop (𝓝 0) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨E, hEm, hμE, ht⟩ := h ε hε
    refine ⟨E, hEm, hμE, ?_, ?_⟩
    · filter_upwards [ht.eventually (eventually_lt_nhds zero_lt_one)] with n hn
      have hmeas : AEStronglyMeasurable (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) μ := by
        rw [mul_indicator_one_eq_indicator]
        exact (((hf n).sub hg).indicator hEm).aestronglyMeasurable
      rw [memLp_iff, eLpNorm_exponent_top hmeas]
      exact hn.trans ENNReal.one_lt_top
    · have ht' : Tendsto (fun n ↦ (eLpNormEssSup (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω)
          μ).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
      rw [ENNReal.toReal_zero] at ht'
      refine ht'.congr' ?_
      filter_upwards [ht.eventually (eventually_lt_nhds zero_lt_one)] with n _
      have hmeas : AEStronglyMeasurable (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) μ := by
        rw [mul_indicator_one_eq_indicator]
        exact (((hf n).sub hg).indicator hEm).aestronglyMeasurable
      rw [lpNorm, eLpNorm_exponent_top hmeas]
  · obtain ⟨E, hEm, hμE, hmem, ht⟩ := h ε hε
    refine ⟨E, hEm, hμE, ?_⟩
    have ht' : Tendsto (fun n ↦ ENNReal.ofReal
        (lpNorm (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) ∞ μ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp ht
    refine ht'.congr' ?_
    filter_upwards [hmem] with n hn
    rw [ofReal_lpNorm hn, eLpNorm_exponent_top hn.aestronglyMeasurable]

/-- `TendstoAlmostUniform` is equivalent to classical almost-uniform convergence
(`TendstoUniformlyOn` outside sets of arbitrarily small measure). -/
theorem tendstoAlmostUniform_iff_tendstoUniformlyOn {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    TendstoAlmostUniform μ f g ↔
      ∀ ε : ℝ, 0 < ε → ∃ E : Set Ω, MeasurableSet E ∧ μ (univ \ E) < ENNReal.ofReal ε ∧
        TendstoUniformlyOn f g atTop E := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨E, hEm, hμE, ht⟩ := h ε hε
    have h_ae_lt : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ∀ᵐ ω ∂μ, ω ∈ E → |f n ω - g ω| < 1 / ((m : ℝ) + 1) := by
      intro m
      have hm_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_lt_nhds hm_pos))
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle : ∀ᵐ ω ∂μ, ‖(f n ω - g ω) * E.indicator 1 ω‖ₑ ≤
          eLpNormEssSup (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) μ :=
        ae_le_eLpNormEssSup
      filter_upwards [hle] with ω hω hωE
      have hlt : ‖(f n ω - g ω) * E.indicator 1 ω‖ₑ < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
        hω.trans_lt (hN n hn)
      simp only [indicator_of_mem hωE, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt
    choose N hN using h_ae_lt
    have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ n ≥ N m, ω ∈ E → |f n ω - g ω| < 1 / ((m : ℝ) + 1) := by
      rw [ae_all_iff]
      intro m
      rw [ae_all_iff]
      intro n
      by_cases hn : N m ≤ n
      · exact (hN m n hn).mono fun _ hω _ ↦ hω
      · exact Eventually.of_forall fun _ hfalse ↦ absurd hfalse hn
    let B := toMeasurable μ {ω | ¬ (∀ m : ℕ, ∀ n ≥ N m, ω ∈ E → |f n ω - g ω| < 1 / ((m : ℝ) + 1))}
    have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ _
    have hB_zero : μ B = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp hall
    refine ⟨E \ B, hEm.diff hB_meas, ?_, ?_⟩
    · calc
        μ (univ \ (E \ B)) ≤ μ ((univ \ E) ∪ B) := measure_mono fun ω hω ↦ by
          by_cases hE : ω ∈ E
          · right
            by_contra hB
            exact hω.2 ⟨hE, hB⟩
          · exact Or.inl ⟨mem_univ ω, hE⟩
        _ ≤ μ (univ \ E) + μ B := measure_union_le _ _
        _ = μ (univ \ E) := by rw [hB_zero, add_zero]
        _ < ENNReal.ofReal ε := hμE
    · rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
      rw [eventually_atTop]
      refine ⟨N m, fun n hn ω ⟨hωE, hωB⟩ ↦ ?_⟩
      have hgood : ∀ m' : ℕ, ∀ n' ≥ N m', ω ∈ E → |f n' ω - g ω| < 1 / ((m' : ℝ) + 1) :=
        by_contra fun hnot ↦ hωB (subset_toMeasurable μ _ hnot)
      rw [dist_comm, Real.dist_eq]
      exact (hgood m n hn hωE).trans hm
  · obtain ⟨E, hEm, hμE, hunif⟩ := h ε hε
    refine ⟨E, hEm, hμE, ?_⟩
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    rcases eq_or_ne δ ⊤ with rfl | htop
    · exact ⟨0, fun _ _ ↦ le_top⟩
    have hδ_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif δ.toReal hδ_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun ω ↦ ?_)
    by_cases hωE : ω ∈ E
    · have hdist := (hN n hn ω hωE).le
      rw [dist_comm, Real.dist_eq] at hdist
      simp only [indicator_of_mem hωE, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_le_iff_le_toReal htop).2 hdist
    · simp [indicator_of_notMem hωE]

/-- Almost uniform convergence implies almost everywhere convergence. -/
theorem tendstoAE_of_tendstoAlmostUniform {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (h : TendstoAlmostUniform μ f g) : TendstoAE μ f g := by
  rw [tendstoAE_iff_ae_tendsto]
  have hsets : ∀ k : ℕ, ∃ E : Set Ω, MeasurableSet E ∧
      μ (univ \ E) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      Tendsto (fun n ↦ eLpNormEssSup (fun ω ↦ (f n ω - g ω) * E.indicator 1 ω) μ) atTop (𝓝 0) :=
    fun k ↦ h (1 / ((k : ℝ) + 1)) (by positivity)
  choose E hEm hμE hconv using hsets
  have h_ae_E : ∀ k : ℕ, ∀ᵐ ω ∂μ, ω ∈ E k → Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := by
    intro k
    have h_ae_m : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ∀ᵐ ω ∂μ, ω ∈ E k → |f n ω - g ω| < 1 / ((m : ℝ) + 1) := by
      intro m
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hconv k).eventually
        (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))))
      refine ⟨N, fun n hn ↦ ?_⟩
      filter_upwards [ae_le_eLpNormEssSup (μ := μ)
        (f := fun ω ↦ (f n ω - g ω) * (E k).indicator 1 ω)] with ω hω hωE
      have hlt : ‖(f n ω - g ω) * (E k).indicator 1 ω‖ₑ < ENNReal.ofReal (1 / ((m : ℝ) + 1)) :=
        hω.trans_lt (hN n hn)
      simp only [indicator_of_mem hωE, Pi.one_apply, mul_one, Real.eNorm_eq_ofReal_abs] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt
    choose N hN using h_ae_m
    have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ n ≥ N m, ω ∈ E k → |f n ω - g ω| < 1 / ((m : ℝ) + 1) := by
      rw [ae_all_iff]
      intro m
      rw [ae_all_iff]
      intro n
      by_cases hn : N m ≤ n
      · exact (hN m n hn).mono fun _ hω _ ↦ hω
      · exact Eventually.of_forall fun _ hfalse ↦ absurd hfalse hn
    filter_upwards [hall] with ω hω hωE
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    exact ⟨N m, fun n hn ↦ by rw [Real.dist_eq]; exact (hω m n hn hωE).trans hm⟩
  have hall_k : ∀ᵐ ω ∂μ, ∀ k : ℕ, ω ∈ E k → Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) :=
    ae_all_iff.mpr h_ae_E
  have hcover : μ (⋂ k : ℕ, univ \ E k) = 0 := by
    rw [← nonpos_iff_eq_zero]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases eq_or_ne δ ⊤ with rfl | htop
    · simp
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hδ.ne' htop)
    calc
      μ (⋂ k : ℕ, univ \ E k) ≤ μ (univ \ E k) := measure_mono (iInter_subset _ k)
      _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := (hμE k).le
      _ ≤ δ := (ENNReal.ofReal_le_iff_le_toReal htop).2 hk.le
      _ = 0 + δ := (zero_add δ).symm
  have hae_union : ∀ᵐ ω ∂μ, ∃ k : ℕ, ω ∈ E k := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) hcover
    simp only [mem_ofPred_eq, not_exists, mem_iInter, Set.mem_sdiff, mem_univ, true_and] at hω ⊢
    exact hω
  filter_upwards [hall_k, hae_union] with ω hω ⟨k, hk⟩
  exact hω k hk

/-- Almost everywhere limits are unique almost everywhere. -/
theorem ae_eq_of_tendstoAE_of_tendstoAE {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g h : Ω → ℝ}
    (hg : TendstoAE μ f g) (hh : TendstoAE μ f h) : g =ᵐ[μ] h := by
  rw [tendstoAE_iff_ae_tendsto] at hg hh
  filter_upwards [hg, hh] with ω hωg hωh
  exact tendsto_nhds_unique hωg hωh

/-- Tail finite-measure exceedance condition for `f` relative to `g`: for every `λ > 0` there
exists `n_λ : ℕ` such that `μ {ω | λ ≤ ⨆ n ≥ n_λ, |f n ω - g ω|} < ∞`, using the `ℝ≥0∞`-valued
supremum `⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|` so that unbounded sequences on
positive-measure sets are never collapsed to `0` by Lean's conditionally complete `ℝ`-`iSup`. -/
def HasTailFiniteExceedance (μ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ N : ℕ,
    μ {ω | ENNReal.ofReal r ≤ ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|} < ⊤

/-- Definitional unfolding of `HasTailFiniteExceedance`. -/
theorem hasTailFiniteExceedance_def (μ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) :
    HasTailFiniteExceedance μ f g ↔
      ∀ r : ℝ, 0 < r → ∃ N : ℕ,
        μ {ω | ENNReal.ofReal r ≤ ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |f n ω - g ω|} < ⊤ :=
  Iff.rfl

omit [MeasurableSpace Ω] in
/-- Characterization of `{ω | ENNReal.ofReal r ≤ ⨆ n ≥ N, ENNReal.ofReal |h n ω|}` via strict
half-threshold countable union. -/
theorem tailExceedance_subset_iUnion_half {h : ℕ → Ω → ℝ} {r : ℝ} (hr : 0 < r) (N : ℕ) :
    {ω | ENNReal.ofReal r ≤ ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |h n ω|} ⊆
      ⋃ (n : ℕ) (_ : N ≤ n), {ω | r / 2 < |h n ω|} := by
  intro ω hω
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop] at hω ⊢
  by_contra hnot
  push Not at hnot
  have hle : (⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |h n ω|) ≤ ENNReal.ofReal (r / 2) :=
    iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal (hnot n hn)
  have hlt : ENNReal.ofReal (r / 2) < ENNReal.ofReal r :=
    (ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr)
  exact absurd (hω.trans hle) (not_le_of_gt hlt)

omit [MeasurableSpace Ω] in
/-- Converse inclusion: `{ω | r ≤ |h n ω|}` for `n ≥ N` lies in the tail supremum exceedance
set. -/
theorem iUnion_subset_tailExceedance {h : ℕ → Ω → ℝ} {r : ℝ} (N : ℕ) :
    (⋃ (n : ℕ) (_ : N ≤ n), {ω | r ≤ |h n ω|}) ⊆
      {ω | ENNReal.ofReal r ≤ ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |h n ω|} := by
  intro ω hω
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hω ⊢
  obtain ⟨n, hn, hle⟩ := hω
  exact (ENNReal.ofReal_le_ofReal hle).trans (le_iSup₂ (f := fun n (_ : N ≤ n) ↦
    ENNReal.ofReal |h n ω|) n hn)

/-- Measurability of the tail exceedance set `{ω | ENNReal.ofReal r ≤ ⨆ n ≥ N, ...}`. -/
@[measurability]
theorem measurableSet_tailExceedance {h : ℕ → Ω → ℝ} (hh : ∀ n, Measurable (h n))
    (r : ℝ) (N : ℕ) :
    MeasurableSet {ω | ENNReal.ofReal r ≤ ⨆ (n : ℕ) (_ : N ≤ n), ENNReal.ofReal |h n ω|} := by
  refine measurableSet_le measurable_const (Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦ ?_)
  exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hh n))

/-- Measurable-set characterization of `HasTailFiniteExceedance` using countable unions instead
of extended-real suprema. -/
theorem hasTailFiniteExceedance_iff_iUnion {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    HasTailFiniteExceedance μ f g ↔
      ∀ r : ℝ, 0 < r → ∃ N : ℕ,
        μ (⋃ (n : ℕ) (_ : N ≤ n), {ω | r ≤ |f n ω - g ω|}) < ⊤ := by
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h r hr
    exact ⟨N, (measure_mono (iUnion_subset_tailExceedance N)).trans_lt hN⟩
  · obtain ⟨N, hN⟩ := h (r / 2) (half_pos hr)
    refine ⟨N, (measure_mono (tailExceedance_subset_iUnion_half hr N)).trans_lt ?_⟩
    refine (measure_mono (iUnion₂_mono fun n _ ω hlt ↦ ?_)).trans_lt hN
    exact le_of_lt (mem_ofPred_eq.mp hlt)

/-- Reducing `HasTailFiniteExceedance` to convergence to `0` of `f n - g`. -/
theorem hasTailFiniteExceedance_sub_zero_iff {μ : Measure Ω} {f : ℕ → Ω → ℝ} {g : Ω → ℝ} :
    HasTailFiniteExceedance μ (fun n ω ↦ f n ω - g ω) 0 ↔ HasTailFiniteExceedance μ f g := by
  simp [HasTailFiniteExceedance]

end Definitions

section FiniteEgorov

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Classical Egorov theorem on a finite measure space `μ Set.univ < ⊤`: almost everywhere
convergence of measurable functions implies almost uniform convergence. -/
theorem egorov_finite_measure {μ : Measure Ω} (hμ : μ Set.univ < ⊤)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hfg : TendstoAE μ f g) : TendstoAlmostUniform μ f g := by
  rw [tendstoAlmostUniform_iff_tendstoUniformlyOn]
  intro ε hε
  obtain ⟨t, -, ht_meas, ht_le, hunif⟩ := MeasureTheory.tendstoUniformlyOn_of_ae_tendsto
    (fun n ↦ (hf n).stronglyMeasurable) hg.stronglyMeasurable MeasurableSet.univ hμ.ne
    (by filter_upwards [tendstoAE_iff_ae_tendsto.1 hfg] with ω hω _ using hω)
    (ENNReal.ofReal_pos.mpr (half_pos hε))
  refine ⟨univ \ t, MeasurableSet.univ.diff ht_meas, ?_, hunif⟩
  have hdiff : univ \ (univ \ t) = t := by ext ω; simp
  rw [hdiff]
  exact ht_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))

end FiniteEgorov

section InfiniteCounterexamples

/-- The positive half-line `(0, ∞)` equipped with its subspace Borel `σ`-algebra. -/
abbrev PosReal := Set.Ioi (0 : ℝ)

/-- Lebesgue measure restricted to `(0, ∞)` pulled back to `PosReal`. -/
def posLebesgue : Measure PosReal :=
  Measure.comap Subtype.val volume

/-- Definitional unfolding of `posLebesgue`. -/
theorem posLebesgue_def : posLebesgue = Measure.comap Subtype.val volume := rfl

/-- Measurable sets on `PosReal` push forward to measurable sets on `ℝ` with the same measure. -/
@[simp]
theorem posLebesgue_apply {E : Set PosReal} (hE : MeasurableSet E) :
    posLebesgue E = volume (Subtype.val '' E) := by
  rw [posLebesgue_def, Measure.comap_apply _ Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.2 hs)
    _ hE]

/-- The whole space `PosReal = (0, ∞)` has infinite Lebesgue measure. -/
theorem posLebesgue_univ : posLebesgue (Set.univ : Set PosReal) = ⊤ := by
  rw [posLebesgue_apply MeasurableSet.univ, image_univ, Subtype.range_coe, Real.volume_Ioi]

/-- Moving unit-interval indicator sequence `n ↦ χ_{(n, n + 1]}` on `(0, ∞)` (0-based indexing of
`χ_{(n - 1, n]}` for `n ≥ 1`). -/
def seqIoc (n : ℕ) (ω : PosReal) : ℝ :=
  if (n : ℝ) < ω.1 ∧ ω.1 ≤ (n : ℝ) + 1 then 1 else 0

/-- Definitional unfolding of `seqIoc`. -/
theorem seqIoc_def (n : ℕ) (ω : PosReal) :
    seqIoc n ω = if (n : ℝ) < ω.1 ∧ ω.1 ≤ (n : ℝ) + 1 then 1 else 0 := rfl

/-- Each `seqIoc n` is measurable. -/
theorem measurable_seqIoc (n : ℕ) : Measurable (seqIoc n) := by
  have hset : MeasurableSet {ω : PosReal | (n : ℝ) < ω.1 ∧ ω.1 ≤ (n : ℝ) + 1} :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_le measurable_subtype_coe measurable_const)
  exact Measurable.ite hset measurable_const measurable_const

/-- `seqIoc` converges everywhere (hence a.e.) to `0` on `(0, ∞)`. -/
theorem tendstoAE_seqIoc_zero : TendstoAE posLebesgue seqIoc 0 := by
  rw [tendstoAE_iff_ae_tendsto]
  refine Eventually.of_forall fun ω ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ω.1
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hlt : ω.1 < (n : ℝ) := hN.trans_le (Nat.cast_le.2 hn)
  simp [seqIoc, not_lt_of_gt hlt]

/-- `seqIoc` fails to converge almost uniformly to `0` on `(0, ∞)`. -/
theorem not_tendstoAlmostUniform_seqIoc_zero : ¬ TendstoAlmostUniform posLebesgue seqIoc 0 := by
  intro hau
  obtain ⟨E, hEm, hμE, ht⟩ := hau 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ht.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / 2))))
  have hIoc_lt : posLebesgue {ω : PosReal | (N : ℝ) < ω.1 ∧ ω.1 ≤ (N : ℝ) + 1} = 1 := by
    have hm : MeasurableSet {ω : PosReal | (N : ℝ) < ω.1 ∧ ω.1 ≤ (N : ℝ) + 1} :=
      (measurableSet_lt measurable_const measurable_subtype_coe).inter
        (measurableSet_le measurable_subtype_coe measurable_const)
    rw [posLebesgue_apply hm]
    have himg : Subtype.val '' {ω : PosReal | (N : ℝ) < ω.1 ∧ ω.1 ≤ (N : ℝ) + 1} =
        Set.Ioc (N : ℝ) ((N : ℝ) + 1) := by
      ext x
      simp only [mem_image, mem_ofPred_eq, mem_Ioc]
      refine ⟨fun ⟨ω, hω, hEq⟩ ↦ hEq ▸ hω, fun ⟨hx1, hx2⟩ ↦ ?_⟩
      exact ⟨⟨x, lt_of_le_of_lt (Nat.cast_nonneg N) hx1⟩, ⟨hx1, hx2⟩, rfl⟩
    rw [himg, Real.volume_Ioc]
    simp
  have hae := ae_le_eLpNormEssSup (μ := posLebesgue)
    (f := fun ω ↦ (seqIoc N ω - (0 : PosReal → ℝ) ω) * E.indicator 1 ω)
  have hlt := hN N le_rfl
  have hzero : posLebesgue ({ω : PosReal | (N : ℝ) < ω.1 ∧ ω.1 ≤ (N : ℝ) + 1} ∩ E) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
    intro hle
    have hlt' : ‖(seqIoc N ω - 0) * E.indicator 1 ω‖ₑ < ENNReal.ofReal (1 / 2) := hle.trans_lt hlt
    simp only [seqIoc, sub_zero, indicator_of_mem hω.2, Pi.one_apply, mul_one] at hlt'
    rw [ite_eq_left (mem_ofPred_eq.mp hω.1), eNorm_one] at hlt'
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := hlt'
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.one_ne_top] at h1
    norm_num at h1
  have hle : posLebesgue {ω : PosReal | (N : ℝ) < ω.1 ∧ ω.1 ≤ (N : ℝ) + 1} ≤
      posLebesgue (univ \ E) := by
    calc
      posLebesgue {ω : PosReal | (N : ℝ) < ω.1 ∧ ω.1 ≤ (N : ℝ) + 1}
        ≤ posLebesgue (({ω : PosReal | (N : ℝ) < ω.1 ∧ ω.1 ≤ (N : ℝ) + 1} ∩ E) ∪
            (univ \ E)) := measure_mono fun ω hω ↦ by
          by_cases hE : ω ∈ E
          · exact Or.inl ⟨hω, hE⟩
          · exact Or.inr ⟨mem_univ ω, hE⟩
      _ ≤ posLebesgue ({ω : PosReal | (N : ℝ) < ω.1 ∧ ω.1 ≤ (N : ℝ) + 1} ∩ E) +
            posLebesgue (univ \ E) := measure_union_le _ _
      _ = posLebesgue (univ \ E) := by rw [hzero, zero_add]
  rw [hIoc_lt] at hle
  have hlt1 : (1 : ℝ≥0∞) < 1 := hle.trans_lt (by simpa using hμE)
  exact lt_irrefl 1 hlt1

/-- Moving half-line indicator sequence `n ↦ χ_{[n, ∞)}` on `(0, ∞)`. -/
def seqIci (n : ℕ) (ω : PosReal) : ℝ :=
  if (n : ℝ) ≤ ω.1 then 1 else 0

/-- Definitional unfolding of `seqIci`. -/
theorem seqIci_def (n : ℕ) (ω : PosReal) :
    seqIci n ω = if (n : ℝ) ≤ ω.1 then 1 else 0 := rfl

/-- Each `seqIci n` is measurable. -/
theorem measurable_seqIci (n : ℕ) : Measurable (seqIci n) :=
  Measurable.ite (measurableSet_le measurable_const measurable_subtype_coe)
    measurable_const measurable_const

/-- `seqIci` converges everywhere (hence a.e.) to `0` on `(0, ∞)`. -/
theorem tendstoAE_seqIci_zero : TendstoAE posLebesgue seqIci 0 := by
  rw [tendstoAE_iff_ae_tendsto]
  refine Eventually.of_forall fun ω ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ω.1
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hlt : ω.1 < (n : ℝ) := hN.trans_le (Nat.cast_le.2 hn)
  simp [seqIci, not_le_of_gt hlt]

/-- `seqIci` fails to converge almost uniformly to `0` on `(0, ∞)`. -/
theorem not_tendstoAlmostUniform_seqIci_zero : ¬ TendstoAlmostUniform posLebesgue seqIci 0 := by
  intro hau
  obtain ⟨E, hEm, hμE, ht⟩ := hau 1 one_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ht.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / 2))))
  have hIci_top : posLebesgue {ω : PosReal | (N : ℝ) ≤ ω.1} = ⊤ := by
    have hm : MeasurableSet {ω : PosReal | (N : ℝ) ≤ ω.1} :=
      measurableSet_le measurable_const measurable_subtype_coe
    rw [posLebesgue_apply hm]
    have himg : Set.Ici (max (N : ℝ) 1) ⊆ Subtype.val '' {ω : PosReal | (N : ℝ) ≤ ω.1} := by
      intro x hx
      refine ⟨⟨x, lt_of_lt_of_le zero_lt_one ((le_max_right (N : ℝ) 1).trans hx)⟩,
        (le_max_left (N : ℝ) 1).trans hx, rfl⟩
    exact top_unique ((Real.volume_Ici.symm).trans_le (measure_mono himg))
  have hae := ae_le_eLpNormEssSup (μ := posLebesgue)
    (f := fun ω ↦ (seqIci N ω - (0 : PosReal → ℝ) ω) * E.indicator 1 ω)
  have hlt := hN N le_rfl
  have hzero : posLebesgue ({ω : PosReal | (N : ℝ) ≤ ω.1} ∩ E) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 hae)
    intro hle
    have hlt' : ‖(seqIci N ω - 0) * E.indicator 1 ω‖ₑ < ENNReal.ofReal (1 / 2) := hle.trans_lt hlt
    simp only [seqIci, sub_zero, indicator_of_mem hω.2, Pi.one_apply, mul_one] at hlt'
    rw [ite_eq_left (mem_ofPred_eq.mp hω.1), eNorm_one] at hlt'
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := hlt'
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.one_ne_top] at h1
    norm_num at h1
  have htop : ⊤ ≤ posLebesgue (univ \ E) := by
    calc
      ⊤ = posLebesgue {ω : PosReal | (N : ℝ) ≤ ω.1} := hIci_top.symm
      _ ≤ posLebesgue (({ω : PosReal | (N : ℝ) ≤ ω.1} ∩ E) ∪ (univ \ E)) :=
          measure_mono fun ω hω ↦ by
            by_cases hE : ω ∈ E
            · exact Or.inl ⟨hω, hE⟩
            · exact Or.inr ⟨mem_univ ω, hE⟩
      _ ≤ posLebesgue ({ω : PosReal | (N : ℝ) ≤ ω.1} ∩ E) + posLebesgue (univ \ E) :=
          measure_union_le _ _
      _ = posLebesgue (univ \ E) := by rw [hzero, zero_add]
  have hlt_top : posLebesgue (univ \ E) < ⊤ :=
    hμE.trans_le ((ENNReal.ofReal_le_ofReal le_rfl).trans ENNReal.ofReal_lt_top.le)
  exact absurd (htop.trans_lt hlt_top) (lt_irrefl ⊤)

end InfiniteCounterexamples

end Papers.arxiv_2309_08608
