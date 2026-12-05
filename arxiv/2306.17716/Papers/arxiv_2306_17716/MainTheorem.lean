module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2306_17716.BadExample
public import Papers.arxiv_2306_17716.Comparison
public import Papers.arxiv_2306_17716.TieBreak
public import Papers.arxiv_2306_17716.TwoPointGambler
public import Papers.arxiv_2306_17716.TwoPointProphet

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Main Theorem: 2-Competitiveness of Algorithm 1 for Rank-2 Uniform Matroids (Section 1.6)

This module proves Theorem 1.1 of Pashkovich and Sayutina: the single-sample
threshold mechanism (Algorithm 1) is `2`-competitive for uniform matroids of rank `2`.

We first establish Theorem 1.1 in the two-point model (`\label{thm:main}`, Section 1.6) for
arbitrary item counts `n : ℕ` and monotone nonnegative weight functions, then lift the result via
`Papers.arxiv_2306_17716.TieBreak` to both extended-real (`ℝ≥0∞` Lebesgue integral `∫⁻`, valid
for arbitrary nonnegative distributions without finite-mean assumptions) and Bochner real-valued
(`∫`, guarded by `Integrable`) settings:

1. **Pointwise / correlated SSPI**
   (`Papers.arxiv_2306_17716.lintegral_pointwise_sspi_rank_two_competitive` and
   `Papers.arxiv_2306_17716.pointwise_sspi_rank_two_competitive`):
   for any `Prod.swap`-invariant joint item distributions
   `D : Fin n → MeasureTheory.Measure (ℝ × ℝ)` with a.e. nonnegative coordinates and independent
   `[0, 1]` tie-breakers, the offline prophet's expected value is at most twice Algorithm 1's
   expected value under any arrival order `σ`.
2. **General independent SSPI** (`Papers.arxiv_2306_17716.lintegral_sspi_rank_two_competitive`
   and `Papers.arxiv_2306_17716.sspi_rank_two_competitive`):
   for arbitrary independent nonnegative probability measures `μ : Fin n → MeasureTheory.Measure ℝ`
   (including atomic distributions with ties) with independent `[0, 1]` tie-breakers, the offline
   prophet's expected value is at most twice Algorithm 1's expected value.
3. **Tie-breaker-free SSPI for atomless distributions**
   (`lintegral_sspi_rank_two_competitive_of_nullSingletonClass`,
   `lintegral_algorithmOneRule_rank_two_competitive_of_nullSingletonClass`,
   `sspi_rank_two_competitive_of_nullSingletonClass`, and
   `algorithmOneRule_rank_two_competitive_of_nullSingletonClass`):
   when each `μ i` has `MeasureTheory.NullSingletonClass`, ties occur with probability zero and the
   `2`-competitiveness inequality holds directly on `onlineAcceptedSet (algorithmOneRule 2 n)`
   without auxiliary tie-breakers.

## Main declarations

* `Papers.arxiv_2306_17716.twoPoint_prophet_le_two_gambler_of_two_le`: `2`-competitiveness in
  the two-point model for `2 ≤ n` and arbitrary monotone nonnegative weights.
* `Papers.arxiv_2306_17716.twoPoint_prophet_le_two_gambler`: `2`-competitiveness in the
  two-point model for all `n : ℕ`.
* `Papers.arxiv_2306_17716.twoPoint_integral_prophet_le_two_gambler`,
  `Papers.arxiv_2306_17716.twoPoint_prophet_le_two_algorithmOneRule`: real-valued two-point
  `2`-competitiveness for `onlineThresholdSelect 2 σ` and
  `onlineAcceptedSet (algorithmOneRule 2 n)`.
* `Papers.arxiv_2306_17716.lintegral_pointwise_sspi_rank_two_competitive`,
  `Papers.arxiv_2306_17716.lintegral_sspi_rank_two_competitive`,
  `Papers.arxiv_2306_17716.lintegral_sspi_rank_two_competitive_of_nullSingletonClass`,
  `Papers.arxiv_2306_17716.lintegral_algorithmOneRule_rank_two_competitive_of_nullSingletonClass`:
  extended-real (`ℝ≥0∞`) `2`-competitiveness for arbitrary nonnegative distributions without
  finite-mean assumptions.
* `Papers.arxiv_2306_17716.integrable_pointwise_prophetSelect_of_integrable`,
  `Papers.arxiv_2306_17716.integrable_prophetSelect_of_integrable`: Bochner integrability of
  the offline prophet's gain when each item distribution has finite expectation.
* `Papers.arxiv_2306_17716.pointwise_sspi_rank_two_competitive`: Bochner real-valued pointwise
  (correlated) `2`-competitiveness for `Prod.swap`-invariant joint item distributions.
* `Papers.arxiv_2306_17716.sspi_rank_two_competitive`: Bochner real-valued general independent
  nonnegative `2`-competitiveness with `[0, 1]` tie-breaking.
* `Papers.arxiv_2306_17716.sspi_rank_two_competitive_of_nullSingletonClass`,
  `Papers.arxiv_2306_17716.algorithmOneRule_rank_two_competitive_of_nullSingletonClass`: Bochner
  real-valued tie-breaker-free `2`-competitiveness for atomless (`NullSingletonClass`)
  distributions.
* `Papers.arxiv_2306_17716.mainTheorem_twoPoint_fin2_witness`,
  `Papers.arxiv_2306_17716.mainTheorem_uniform_fin3_witness`,
  `Papers.arxiv_2306_17716.mainTheorem_discrete_ties_witness`: concrete non-degenerate witnesses.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* Section 1, Theorem 1.1 (`\label{thm:main}`, lines 45–68) & Section 1.6 ("Putting Everything
  Together", lines 423–482): `Papers.arxiv_2306_17716.twoPoint_prophet_le_two_gambler`,
  `Papers.arxiv_2306_17716.twoPoint_prophet_le_two_algorithmOneRule`,
  `Papers.arxiv_2306_17716.lintegral_pointwise_sspi_rank_two_competitive`,
  `Papers.arxiv_2306_17716.lintegral_sspi_rank_two_competitive`,
  `Papers.arxiv_2306_17716.lintegral_algorithmOneRule_rank_two_competitive_of_nullSingletonClass`,
  `Papers.arxiv_2306_17716.pointwise_sspi_rank_two_competitive`,
  `Papers.arxiv_2306_17716.sspi_rank_two_competitive`, and
  `Papers.arxiv_2306_17716.algorithmOneRule_rank_two_competitive_of_nullSingletonClass`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset
open MeasureTheory (volume)

namespace Papers.arxiv_2306_17716

open ProbabilityTheory

/-! ### 1. Rank-2 Two-Point Competitiveness (Section 1.6) -/

/-- Two-point `2`-competitiveness for `2 ≤ n`: for any monotone nonnegative
weight function `weight : α → ℝ` and any arrival permutation `σ`, the prophet's expected gain is
at most twice the gambler's expected gain. -/
theorem twoPoint_prophet_le_two_gambler_of_two_le {α : Type*} [LinearOrder α] {n : ℕ}
    (dflt : α) {y z : Fin n → α} (hyz : ∀ i, z i < y i)
    (hinj : Function.Injective (Sum.elim y z)) (hn : 2 ≤ n) (weight : α → ℝ)
    (hweight_nonneg : ∀ a, 0 ≤ weight a) (hweight_mono : Monotone weight)
    (σ : Equiv.Perm (Fin n)) :
    (∫ b : Fin n → Bool,
        ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
          weight (twoPointRealization y z b i)
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ≤
    2 * (∫ b : Fin n → Bool,
        ∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b),
          weight (twoPointRealization y z b i)
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) := by
  have hjY_lt := twoPointFirstZY_lt_firstZ hyz hinj hn
  have hj_lt_k := twoPointFirstZ_lt_secondZ y z hn
  have hp := twoPoint_expected_prophet_gain hyz hinj hn weight
  have hcomp := weighted_prophet_le_two_gambler_fin (N := 2 * n)
    (jStar := (twoPointFirstZ y z hn).1 + 1) (kStar := (twoPointSecondZ y z hn).1 + 1)
    (jY := (twoPointFirstZY y z hn).1 + 1) (by omega) (by omega) (by omega) (by omega)
    (w := fun j : Fin (2 * n) ↦ weight (twoPointWeightSeq y z j))
    (fun j ↦ hweight_nonneg _)
    (hweight_mono.comp_antitone (twoPointWeightSeq_strictAnti hinj).antitone)
  have hq := twoPoint_expected_gambler_gain_ge dflt hyz hinj hn weight hweight_nonneg
    hweight_mono σ
  linarith

private lemma twoPoint_pointwise_fin1 {α : Type*} [LinearOrder α] {n : ℕ} (hn1 : n = 1)
    (dflt : α) {y z : Fin n → α} (hyz : ∀ i, z i < y i)
    (weight : α → ℝ) (hdflt : (∀ i, dflt ≤ z i) ∧ weight dflt = 0)
    (hweight_nonneg : ∀ a, 0 ≤ weight a) (σ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    (∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
        weight (twoPointRealization y z b i)) ≤
      2 * (∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b),
        weight (twoPointRealization y z b i)) := by
  subst hn1
  obtain ⟨hdflt_le, hw_dflt⟩ := hdflt
  have hT : algThreshold dflt 2 (twoPointSample y z b) = dflt := algThreshold_of_not (by omega)
  have hcard_filt : #{i : Fin 1 | dflt < twoPointRealization y z b i} ≤ 2 :=
    (Finset.card_le_univ _).trans (by simp)
  rw [hT, onlineThresholdSelect_eq_filter_of_le σ hcard_filt]
  have hP_univ : prophetSelect 2 (twoPointRealization y z b) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [prophetSelect_card]; simp)
  rw [hP_univ]
  by_cases hd_lt : dflt < twoPointRealization y z b 0
  · have hfilt : Finset.univ.filter (fun i : Fin 1 ↦ dflt < twoPointRealization y z b i) =
        Finset.univ := by ext i; fin_cases i; simp [hd_lt]
    rw [hfilt]; linarith [Finset.sum_nonneg (s := Finset.univ)
      fun i _ ↦ hweight_nonneg (twoPointRealization y z b i)]
  · have hb0 : b 0 = true := by
      cases hb : b 0
      · have hlt : dflt < twoPointRealization y z b 0 := by
          rw [twoPointRealization_def, hb]; exact lt_of_le_of_lt (hdflt_le 0) (hyz 0)
        exact absurd hlt hd_lt
      · rfl
    have hzeq : z 0 = dflt := le_antisymm
      (not_lt.mp fun hlt ↦ hd_lt (by rw [twoPointRealization_def, hb0]; exact hlt)) (hdflt_le 0)
    have hlhs : ∑ i : Fin 1, weight (twoPointRealization y z b i) = 0 := by
      rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
        twoPointRealization_def, hb0]; simp [hzeq, hw_dflt]
    rw [hlhs]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ hweight_nonneg _)

/-- Two-point `2`-competitiveness for all `n : ℕ`: when `n = 1` and the
default threshold `dflt` satisfies `dflt ≤ z i` with `weight dflt = 0`, the prophet's expected
gain is at most twice the gambler's expected gain. -/
theorem twoPoint_prophet_le_two_gambler {α : Type*} [LinearOrder α] {n : ℕ}
    (dflt : α) {y z : Fin n → α} (hyz : ∀ i, z i < y i)
    (hinj : Function.Injective (Sum.elim y z)) (weight : α → ℝ)
    (hdflt : n = 1 → (∀ i, dflt ≤ z i) ∧ weight dflt = 0)
    (hweight_nonneg : ∀ a, 0 ≤ weight a) (hweight_mono : Monotone weight)
    (σ : Equiv.Perm (Fin n)) :
    (∫ b : Fin n → Bool,
        ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
          weight (twoPointRealization y z b i)
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ≤
    2 * (∫ b : Fin n → Bool,
        ∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold dflt 2 (twoPointSample y z b)) (twoPointRealization y z b),
          weight (twoPointRealization y z b i)
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn_eq : n = 0 := by omega
    subst hn_eq
    have hS : ∀ S : Finset (Fin 0), S = ∅ := fun S ↦ Finset.eq_empty_of_isEmpty S
    simp [hS]
  · rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite
      (twoPoint_pointwise_fin1 rfl dflt hyz weight (hdflt rfl) hweight_nonneg σ)
  · exact twoPoint_prophet_le_two_gambler_of_two_le dflt hyz hinj (by omega) weight
      hweight_nonneg hweight_mono σ

/-- Real-valued two-point `2`-competitiveness with nonnegative values
`0 ≤ z i < y i` and default threshold `0`. -/
theorem twoPoint_integral_prophet_le_two_gambler {n : ℕ} {y z : Fin n → ℝ}
    (hyz : ∀ i, z i < y i) (hz : ∀ i, 0 ≤ z i)
    (hinj : Function.Injective (Sum.elim y z)) (σ : Equiv.Perm (Fin n)) :
    (∫ b : Fin n → Bool,
        ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
          twoPointRealization y z b i
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ≤
    2 * (∫ b : Fin n → Bool,
        ∑ i ∈ onlineThresholdSelect 2 σ
            (algThreshold 0 2 (twoPointSample y z b)) (twoPointRealization y z b),
          twoPointRealization y z b i
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) := by
  let w : ℝ → ℝ := fun a ↦ max a 0
  have hw_nonneg : ∀ a : ℝ, 0 ≤ w a := fun a ↦ le_max_right a 0
  have hw_mono : Monotone w := fun _ _ h ↦ max_le_max_right 0 h
  have hdflt : n = 1 → (∀ i, (0 : ℝ) ≤ z i) ∧ w 0 = 0 := fun _ ↦ ⟨hz, max_eq_right le_rfl⟩
  have hmain := twoPoint_prophet_le_two_gambler (0 : ℝ) hyz hinj w hdflt hw_nonneg hw_mono σ
  have hreal_nonneg : ∀ (b : Fin n → Bool) (i : Fin n), 0 ≤ twoPointRealization y z b i := by
    intro b i; rw [twoPointRealization_def]; split_ifs
    · exact hz i
    · exact le_trans (hz i) (hyz i).le
  have hw_eq : ∀ (b : Fin n → Bool) (i : Fin n),
      w (twoPointRealization y z b i) = twoPointRealization y z b i :=
    fun b i ↦ max_eq_left (hreal_nonneg b i)
  simpa only [hw_eq] using hmain

/-- Causal online specialization of two-point `2`-competitiveness to
`onlineAcceptedSet (algorithmOneRule 2 n)`. -/
theorem twoPoint_prophet_le_two_algorithmOneRule {n : ℕ} {y z : Fin n → ℝ}
    (hyz : ∀ i, z i < y i) (hz : ∀ i, 0 ≤ z i)
    (hinj : Function.Injective (Sum.elim y z)) :
    (∫ b : Fin n → Bool,
        ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
          twoPointRealization y z b i
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) ≤
    2 * (∫ b : Fin n → Bool,
        ∑ i ∈ onlineAcceptedSet (algorithmOneRule 2 n)
            (twoPointSample y z b) (twoPointRealization y z b),
          twoPointRealization y z b i
      ∂(uniformOn (Set.univ : Set (Fin n → Bool)))) := by
  simpa only [onlineAcceptedSet_algorithmOneRule 2 n] using
    twoPoint_integral_prophet_le_two_gambler hyz hz hinj (Equiv.refl (Fin n))

/-! ### 2. General and Pointwise SSPI Theorems (Section 1.6) -/

/-- Extended-real (`ℝ≥0∞`) pointwise (correlated) single-sample `2`-competitiveness for rank-2
uniform matroids: for any `Prod.swap`-invariant joint item
distributions `D : Fin n → MeasureTheory.Measure (ℝ × ℝ)` with a.e. nonnegative coordinates and
independent `[0, 1]` tie-breakers, the offline prophet's Lebesgue expected value is at most twice
Algorithm 1's Lebesgue expected value under any arrival order `σ` (requiring no finite-mean
assumption). -/
theorem lintegral_pointwise_sspi_rank_two_competitive {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D i)]
    (hD_swap : ∀ i, MeasureTheory.Measure.map Prod.swap (D i) = D i)
    (hD_nonneg : ∀ i, ∀ᵐ p ∂(D i), 0 ≤ p.1 ∧ 0 ≤ p.2)
    (σ : Equiv.Perm (Fin n)) :
    (∫⁻ sr, ENNReal.ofReal (∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
      ∂((MeasureTheory.Measure.pi D).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)))) ≤
    2 * (∫⁻ sr_uv,
      ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold (toLex (0, 0)) 2 (tieBreakLex sr_uv.1.1 sr_uv.2.1))
          (tieBreakLex sr_uv.1.2 sr_uv.2.2), sr_uv.1.2 i)
      ∂(((MeasureTheory.Measure.pi D).map
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).prod
        (unitTieBreakMeasure n))) := by
  let P_D := (MeasureTheory.Measure.pi D).map
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  have : MeasureTheory.IsProbabilityMeasure P_D := by dsimp [P_D]; infer_instance
  let f_sr : (Fin n → ℝ) × (Fin n → ℝ) → ℝ≥0∞ :=
    fun sr ↦ ENNReal.ofReal (∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
  let f_gamb : TieBreakCfg n → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
    (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
    (tieBreakLex p.1.2 p.2.2), p.1.2 i)
  have hf_sr_meas : Measurable f_sr :=
    ENNReal.measurable_ofReal.comp ((measurable_sum_prophetSelect (k := 2)).comp measurable_snd)
  have hf_gamb_meas : Measurable f_gamb :=
    ENNReal.measurable_ofReal.comp (measurable_tieBreak_gambler σ)
  have hmp := measurePreserving_cfgTupleEquiv D
  change ∫⁻ sr, f_sr sr ∂P_D ≤ 2 * ∫⁻ p, f_gamb p ∂(P_D.prod (unitTieBreakMeasure n))
  rw [← (hmp.lintegral_comp (hf_sr_meas.comp measurable_fst)).trans
      (lintegral_comp_fst P_D (unitTieBreakMeasure n) hf_sr_meas),
    ← hmp.lintegral_comp hf_gamb_meas]
  exact lintegral_flipCfg_prophet_le_two_gambler
    (fun hyz hinj w hdflt hw_nn hw_mono σ' ↦
      twoPoint_prophet_le_two_gambler (toLex (0, (0 : unitInterval)))
        hyz hinj w hdflt hw_nn hw_mono σ')
    D hD_swap hD_nonneg σ (fun _ ↦ rfl) (fun _ ↦ rfl) (hf_sr_meas.comp measurable_fst) hf_gamb_meas

/-- Extended-real (`ℝ≥0∞`) single-sample `2`-competitiveness for rank-2
uniform matroids: for any `n` independent nonnegative random variables
`μ : Fin n → MeasureTheory.Measure ℝ` and independent `[0, 1]` tie-breakers, the offline
prophet's Lebesgue expected value is at most twice Algorithm 1's Lebesgue expected value under any
arrival order `σ` (requiring no finite-mean assumption). -/
theorem lintegral_sspi_rank_two_competitive {n : ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    (hμ_nonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x)
    (σ : Equiv.Perm (Fin n)) :
    (∫⁻ sr, ENNReal.ofReal (∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) ≤
    2 * (∫⁻ sr_uv,
      ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold (toLex (0, 0)) 2 (tieBreakLex sr_uv.1.1 sr_uv.2.1))
          (tieBreakLex sr_uv.1.2 sr_uv.2.2), sr_uv.1.2 i)
      ∂(((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)).prod
        (unitTieBreakMeasure n))) := by
  let D : Fin n → MeasureTheory.Measure (ℝ × ℝ) := fun i ↦ (μ i).prod (μ i)
  have hpi_eq : (MeasureTheory.Measure.pi D).map
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) =
      (MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ) :=
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ μ).map_eq
  have hmain := lintegral_pointwise_sspi_rank_two_competitive D
    (fun _ ↦ MeasureTheory.Measure.prod_swap) (fun i ↦ ae_prod_self_nonneg (μ i) (hμ_nonneg i)) σ
  rwa [hpi_eq] at hmain

/-- Extended-real (`ℝ≥0∞`) tie-breaker-free single-sample `2`-competitiveness
for atomless distributions: when each `μ i` has `MeasureTheory.NullSingletonClass`, ties occur
with probability zero and the Lebesgue expected value inequality holds directly on real values
without auxiliary tie-breakers or finite-mean assumptions. -/
theorem lintegral_sspi_rank_two_competitive_of_nullSingletonClass {n : ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)]
    (hμ_nonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x)
    (σ : Equiv.Perm (Fin n)) :
    (∫⁻ sr, ENNReal.ofReal (∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) ≤
    2 * (∫⁻ sr, ENNReal.ofReal
        (∑ i ∈ onlineThresholdSelect 2 σ (algThreshold 0 2 sr.1) sr.2, sr.2 i)
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) := by
  let P_μ := (MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)
  have hlint := lintegral_sspi_rank_two_competitive μ hμ_nonneg σ
  have hae_eq : ∀ᵐ p : TieBreakCfg n ∂(P_μ.prod (unitTieBreakMeasure n)),
      ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
          (tieBreakLex p.1.2 p.2.2), p.1.2 i) =
        ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold 0 2 p.1.1) p.1.2, p.1.2 i) := by
    have h1 := MeasureTheory.measurePreserving_fst (μ := P_μ) (ν := unitTieBreakMeasure n)
      |>.quasiMeasurePreserving.tendsto_ae.eventually (ae_injective_sum_elim μ)
    filter_upwards [h1] with p hinj
    rw [sum_onlineThresholdSelect_tieBreakLex_eq_of_injective hinj p.2.1 p.2.2 σ]
  have hlint_rhs : ∫⁻ p : TieBreakCfg n, ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
        (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
        (tieBreakLex p.1.2 p.2.2), p.1.2 i) ∂(P_μ.prod (unitTieBreakMeasure n)) =
      ∫⁻ sr, ENNReal.ofReal (∑ i ∈ onlineThresholdSelect 2 σ
        (algThreshold 0 2 sr.1) sr.2, sr.2 i) ∂P_μ := by
    rw [MeasureTheory.lintegral_congr_ae hae_eq]
    exact lintegral_comp_fst P_μ (unitTieBreakMeasure n)
      (ENNReal.measurable_ofReal.comp (measurable_sum_onlineThresholdSelect σ))
  rwa [hlint_rhs] at hlint

/-- Extended-real (`ℝ≥0∞`) causal online specialization of single-sample `2`-competitiveness for
atomless distributions without finite-mean assumptions. -/
theorem lintegral_algorithmOneRule_rank_two_competitive_of_nullSingletonClass {n : ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)]
    (hμ_nonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x) :
    (∫⁻ sr, ENNReal.ofReal (∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) ≤
    2 * (∫⁻ sr, ENNReal.ofReal
        (∑ i ∈ onlineAcceptedSet (algorithmOneRule 2 n) sr.1 sr.2, sr.2 i)
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) := by
  simpa only [onlineAcceptedSet_algorithmOneRule 2 n] using
    lintegral_sspi_rank_two_competitive_of_nullSingletonClass μ hμ_nonneg (Equiv.refl (Fin n))

private lemma integrable_prophetSelect_of_coord_integrable {n : ℕ}
    (Q : MeasureTheory.Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    [MeasureTheory.IsProbabilityMeasure Q]
    (hae_nn : ∀ᵐ sr ∂Q, ∀ i : Fin n, 0 ≤ sr.2 i)
    (hcoord_int : ∀ i : Fin n,
      MeasureTheory.Integrable (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦ sr.2 i) Q) :
    MeasureTheory.Integrable
      (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i ∈ prophetSelect 2 sr.2, sr.2 i) Q := by
  have hsum_int : MeasureTheory.Integrable
      (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i : Fin n, sr.2 i) Q :=
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hcoord_int i
  refine MeasureTheory.integrable_of_le_of_le
    ((measurable_sum_prophetSelect (k := 2)).comp measurable_snd).aestronglyMeasurable
    ?_ ?_ (MeasureTheory.integrable_const 0) hsum_int
  · filter_upwards [hae_nn] with sr hr; exact Finset.sum_nonneg fun i _ ↦ hr i
  · filter_upwards [hae_nn] with sr hr; exact Finset.sum_le_univ_sum_of_nonneg hr

/-- Whenever each `Prod.swap`-invariant joint item distribution `D i` has a.e. nonnegative
coordinates and integrable first coordinate, the offline prophet's total value is
Bochner-integrable. -/
theorem integrable_pointwise_prophetSelect_of_integrable {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D i)]
    (hD_swap : ∀ i, MeasureTheory.Measure.map Prod.swap (D i) = D i)
    (hD_nonneg : ∀ i, ∀ᵐ p ∂(D i), 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hD_int : ∀ i, MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ p.1) (D i)) :
    MeasureTheory.Integrable
      (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
      ((MeasureTheory.Measure.pi D).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))) := by
  let P_D := (MeasureTheory.Measure.pi D).map
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  have : MeasureTheory.IsProbabilityMeasure P_D := by dsimp [P_D]; infer_instance
  refine integrable_prophetSelect_of_coord_integrable P_D ?_ fun i ↦ ?_
  · filter_upwards [ae_pi_pair_nonneg D hD_nonneg] with sr hsr i; exact (hsr i).2
  · have hmp_swap : MeasureTheory.MeasurePreserving Prod.swap (D i) (D i) :=
      ⟨measurable_swap, hD_swap i⟩
    have hsnd_int : MeasureTheory.Integrable Prod.snd (D i) :=
      hmp_swap.integrable_comp_of_integrable (hD_int i)
    have hpi_int : MeasureTheory.Integrable (fun γ : Fin n → ℝ × ℝ ↦ (γ i).2)
        (MeasureTheory.Measure.pi D) :=
      (MeasureTheory.measurePreserving_eval D i).integrable_comp_of_integrable hsnd_int
    exact (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurableEmbedding
      |>.integrable_map_iff.mpr hpi_int

/-- Whenever each item distribution `μ i` has finite expectation (`Integrable id (μ i)`) and is
a.e. nonnegative, the offline prophet's total value is Bochner-integrable. -/
theorem integrable_prophetSelect_of_integrable {n : ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    (hμ_nonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x)
    (hμ_int : ∀ i, MeasureTheory.Integrable id (μ i)) :
    MeasureTheory.Integrable
      (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
      ((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)) :=
  integrable_prophetSelect_of_coord_integrable _ (ae_pi_real_nonneg μ hμ_nonneg) fun i ↦
    ((MeasureTheory.measurePreserving_eval μ i).comp MeasureTheory.measurePreserving_snd)
      |>.integrable_comp_of_integrable (hμ_int i)

/-- Pointwise (correlated) single-sample `2`-competitiveness for rank-2
uniform matroids: for any `Prod.swap`-invariant joint item distributions
`D : Fin n → MeasureTheory.Measure (ℝ × ℝ)` with a.e. nonnegative coordinates, integrable
marginals, and independent `[0, 1]` tie-breakers, the offline prophet's Bochner expected value is
at most twice Algorithm 1's Bochner expected value under any arrival order `σ`. -/
theorem pointwise_sspi_rank_two_competitive {n : ℕ}
    (D : Fin n → MeasureTheory.Measure (ℝ × ℝ))
    [∀ i, MeasureTheory.IsProbabilityMeasure (D i)]
    (hD_swap : ∀ i, MeasureTheory.Measure.map Prod.swap (D i) = D i)
    (hD_nonneg : ∀ i, ∀ᵐ p ∂(D i), 0 ≤ p.1 ∧ 0 ≤ p.2)
    (hD_int : ∀ i, MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ p.1) (D i))
    (σ : Equiv.Perm (Fin n)) :
    (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i
      ∂((MeasureTheory.Measure.pi D).map
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)))) ≤
    2 * (∫ sr_uv,
      ∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold (toLex (0, 0)) 2 (tieBreakLex sr_uv.1.1 sr_uv.2.1))
          (tieBreakLex sr_uv.1.2 sr_uv.2.2), sr_uv.1.2 i
      ∂(((MeasureTheory.Measure.pi D).map
          (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))).prod
        (unitTieBreakMeasure n))) := by
  let P_D := (MeasureTheory.Measure.pi D).map
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  have : MeasureTheory.IsProbabilityMeasure P_D := by dsimp [P_D]; infer_instance
  let P := P_D.prod (unitTieBreakMeasure n)
  let f : TieBreakCfg n → ℝ := fun p ↦ ∑ i ∈ prophetSelect 2 p.1.2, p.1.2 i
  let g : TieBreakCfg n → ℝ := fun p ↦ ∑ i ∈ onlineThresholdSelect 2 σ
    (algThreshold (toLex (0, 0)) 2 (tieBreakLex p.1.1 p.2.1))
    (tieBreakLex p.1.2 p.2.2), p.1.2 i
  have hf_sr_int := integrable_pointwise_prophetSelect_of_integrable D hD_swap hD_nonneg hD_int
  have hf_eq : ∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i ∂P_D = ∫ p, f p ∂P :=
    (integral_comp_fst P_D (unitTieBreakMeasure n) hf_sr_int).symm
  have hae_nn : ∀ᵐ p ∂P, ∀ i : Fin n, 0 ≤ p.1.2 i := by
    filter_upwards [MeasureTheory.measurePreserving_fst.quasiMeasurePreserving.tendsto_ae.eventually
      (ae_pi_pair_nonneg D hD_nonneg)] with p hp i
    exact (hp i).2
  have hg_nonneg : 0 ≤ᵐ[P] g := by
    filter_upwards [hae_nn] with p hp; exact Finset.sum_nonneg fun i _ ↦ hp i
  have hg_le_f : g ≤ᵐ[P] f := by
    filter_upwards [hae_nn] with p hp
    exact sum_onlineThresholdSelect_tieBreakLex_le_prophetSelect hp p.2.1 p.2.2 σ
  have hlint_P : ∫⁻ p, ENNReal.ofReal (f p) ∂P ≤ 2 * ∫⁻ p, ENNReal.ofReal (g p) ∂P :=
    (lintegral_comp_fst P_D (unitTieBreakMeasure n)
      (F := fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ENNReal.ofReal (∑ i ∈ prophetSelect 2 sr.2, sr.2 i))
      (ENNReal.measurable_ofReal.comp
        ((measurable_sum_prophetSelect (k := 2)).comp measurable_snd)))
      |>.trans_le (lintegral_pointwise_sspi_rank_two_competitive D hD_swap hD_nonneg σ)
  rw [hf_eq]
  exact integral_le_two_mul_of_lintegral (hf_sr_int.comp_fst (unitTieBreakMeasure n))
    (measurable_tieBreak_gambler σ) hg_nonneg hg_le_f hlint_P

/-- Single-sample `2`-competitiveness for rank-2 uniform matroids: for any
`n` independent nonnegative random variables `μ : Fin n → MeasureTheory.Measure ℝ` with finite
expectations and independent `[0, 1]` tie-breakers, the offline prophet's Bochner expected value is
at most twice the Bochner expected value collected by Algorithm 1 under any arrival order `σ`. -/
theorem sspi_rank_two_competitive {n : ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    (hμ_nonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x)
    (hμ_int : ∀ i, MeasureTheory.Integrable id (μ i))
    (σ : Equiv.Perm (Fin n)) :
    (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) ≤
    2 * (∫ sr_uv,
      ∑ i ∈ onlineThresholdSelect 2 σ
          (algThreshold (toLex (0, 0)) 2 (tieBreakLex sr_uv.1.1 sr_uv.2.1))
          (tieBreakLex sr_uv.1.2 sr_uv.2.2), sr_uv.1.2 i
      ∂(((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)).prod
        (unitTieBreakMeasure n))) := by
  let D : Fin n → MeasureTheory.Measure (ℝ × ℝ) := fun i ↦ (μ i).prod (μ i)
  have hpi_eq : (MeasureTheory.Measure.pi D).map
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) =
      (MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ) :=
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) μ μ).map_eq
  have hmain := pointwise_sspi_rank_two_competitive D (fun _ ↦ MeasureTheory.Measure.prod_swap)
    (fun i ↦ ae_prod_self_nonneg (μ i) (hμ_nonneg i)) (fun i ↦ (hμ_int i).comp_fst (μ i)) σ
  rwa [hpi_eq] at hmain

/-- Tie-breaker-free single-sample `2`-competitiveness for atomless
distributions: when each `μ i` has `MeasureTheory.NullSingletonClass` and finite expectation, ties
occur with probability zero and Algorithm 1 is `2`-competitive directly on real values without
auxiliary tie-breakers. -/
theorem sspi_rank_two_competitive_of_nullSingletonClass {n : ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)]
    (hμ_nonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x)
    (hμ_int : ∀ i, MeasureTheory.Integrable id (μ i))
    (σ : Equiv.Perm (Fin n)) :
    (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) ≤
    2 * (∫ sr, ∑ i ∈ onlineThresholdSelect 2 σ (algThreshold 0 2 sr.1) sr.2, sr.2 i
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) := by
  let P_μ := (MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)
  have hae_r_nn := ae_pi_real_nonneg μ hμ_nonneg
  have hg_nonneg : 0 ≤ᵐ[P_μ] fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦
      ∑ i ∈ onlineThresholdSelect 2 σ (algThreshold 0 2 sr.1) sr.2, sr.2 i := by
    filter_upwards [hae_r_nn] with sr hr; exact Finset.sum_nonneg fun i _ ↦ hr i
  have hg_le_f : (fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ i ∈ onlineThresholdSelect 2 σ (algThreshold 0 2 sr.1) sr.2, sr.2 i) ≤ᵐ[P_μ]
      fun sr : (Fin n → ℝ) × (Fin n → ℝ) ↦ ∑ i ∈ prophetSelect 2 sr.2, sr.2 i := by
    filter_upwards [hae_r_nn] with sr hr
    exact sum_le_sum_prophetSelect_real hr (onlineThresholdSelect_indep 2 _ _ _)
  exact integral_le_two_mul_of_lintegral (integrable_prophetSelect_of_integrable μ hμ_nonneg hμ_int)
    (measurable_sum_onlineThresholdSelect σ) hg_nonneg hg_le_f
    (lintegral_sspi_rank_two_competitive_of_nullSingletonClass μ hμ_nonneg σ)

/-- Causal online specialization of single-sample `2`-competitiveness for
atomless distributions: for any `n` independent nonnegative atomless item distributions `μ` with
finite expectations, the offline prophet's Bochner expected value is at most twice the Bochner
expected value accepted by `onlineAcceptedSet (algorithmOneRule 2 n)`. -/
theorem algorithmOneRule_rank_two_competitive_of_nullSingletonClass {n : ℕ}
    (μ : Fin n → MeasureTheory.Measure ℝ)
    [∀ i, MeasureTheory.IsProbabilityMeasure (μ i)]
    [∀ i, MeasureTheory.NullSingletonClass (μ i)]
    (hμ_nonneg : ∀ i, ∀ᵐ x ∂(μ i), 0 ≤ x)
    (hμ_int : ∀ i, MeasureTheory.Integrable id (μ i)) :
    (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) ≤
    2 * (∫ sr, ∑ i ∈ onlineAcceptedSet (algorithmOneRule 2 n) sr.1 sr.2, sr.2 i
      ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) := by
  simpa only [onlineAcceptedSet_algorithmOneRule 2 n] using
    sspi_rank_two_competitive_of_nullSingletonClass μ hμ_nonneg hμ_int (Equiv.refl (Fin n))

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

private lemma fin2_threshold_sum_eval (s r : Fin 2 → ℝ) (t : ℝ)
    (hs_inj : Function.Injective s) (ht_pos : t < s 0) (ht_eq : s 1 = t)
    (S : Finset (Fin 2)) (hS : S = Finset.univ.filter (fun i : Fin 2 ↦ t < r i)) :
    ∑ i ∈ onlineThresholdSelect 2 (Equiv.refl (Fin 2)) (algThreshold 0 2 s) r, r i =
      ∑ i ∈ S, r i := by
  have hT : algThreshold 0 2 s = t := by
    rw [algThreshold_eq_iff_of_injective (by decide) (by decide) hs_inj]
    refine ⟨⟨1, ht_eq⟩, ?_⟩
    have hf : Finset.univ.filter (fun i : Fin 2 ↦ t < s i) = {0} := by
      ext i; fin_cases i <;> simp [ht_pos, ht_eq]
    rw [hf]; simp
  have hc : #{i : Fin 2 | t < r i} ≤ 2 := (Finset.card_le_univ _).trans (by simp)
  rw [hT, onlineThresholdSelect_eq_filter_of_le (Equiv.refl (Fin 2)) hc, ← hS]

/-- Concrete `n = 2` two-point witness for `twoPoint_prophet_le_two_algorithmOneRule` on
`y = ![4, 2]`, `z = ![3, 1]`, evaluating both expectations explicitly (`5 ≤ 2 * (9 / 2)`). -/
theorem mainTheorem_twoPoint_fin2_witness :
    let y : Fin 2 → ℝ := ![4, 2]
    let z : Fin 2 → ℝ := ![3, 1]
    let P := uniformOn (Set.univ : Set (Fin 2 → Bool))
    (∀ i : Fin 2, z i < y i) ∧
      (∀ i : Fin 2, 0 ≤ z i) ∧
      Function.Injective (Sum.elim y z) ∧
      (∫ b : Fin 2 → Bool,
          ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
            twoPointRealization y z b i ∂P) = 5 ∧
      (∫ b : Fin 2 → Bool,
          ∑ i ∈ onlineAcceptedSet (algorithmOneRule 2 2)
              (twoPointSample y z b) (twoPointRealization y z b),
            twoPointRealization y z b i ∂P) = 9 / 2 ∧
      (∫ b : Fin 2 → Bool,
          ∑ i ∈ prophetSelect 2 (twoPointRealization y z b),
            twoPointRealization y z b i ∂P) ≤
      2 * (∫ b : Fin 2 → Bool,
          ∑ i ∈ onlineAcceptedSet (algorithmOneRule 2 2)
              (twoPointSample y z b) (twoPointRealization y z b),
            twoPointRealization y z b i ∂P) := by
  dsimp only
  obtain ⟨hyz, hinj, hprop⟩ := twoPointProphet_fin2_witness
  have hz : ∀ i : Fin 2, (0 : ℝ) ≤ (![3, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hcomp := twoPoint_prophet_le_two_algorithmOneRule hyz hz hinj
  let y2 : Fin 2 → ℝ := ![4, 2]
  let z2 : Fin 2 → ℝ := ![3, 1]
  have hgam : (∫ b : Fin 2 → Bool,
        ∑ i ∈ onlineAcceptedSet (algorithmOneRule 2 2)
            (twoPointSample y2 z2 b) (twoPointRealization y2 z2 b),
          twoPointRealization y2 z2 b i
      ∂(uniformOn (Set.univ : Set (Fin 2 → Bool)))) = 9 / 2 := by
    simp_rw [onlineAcceptedSet_algorithmOneRule 2 2, integral_uniformOn_bool]
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by
      ext b; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h0 : b 0 <;> cases h1 : b 1 <;>
        [left; (right; left); (right; right; left); (right; right; right)] <;>
        (ext i; fin_cases i <;> simp [h0, h1])
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]
    have hsr : ∀ b₀ b₁ : Bool,
        twoPointSample y2 z2 ![b₀, b₁] = ![if b₀ then 4 else 3, if b₁ then 2 else 1] ∧
        twoPointRealization y2 z2 ![b₀, b₁] = ![if b₀ then 3 else 4, if b₁ then 1 else 2] :=
      fun b₀ b₁ ↦ ⟨by ext i; fin_cases i <;> cases b₀ <;> cases b₁ <;>
          simp [y2, z2, twoPointSample_def],
        by ext i; fin_cases i <;> cases b₀ <;> cases b₁ <;>
          simp [y2, z2, twoPointRealization_def]⟩
    have hstep : ∀ (b₀ b₁ : Bool) (S : Finset (Fin 2)),
        S = Finset.univ.filter (fun i : Fin 2 ↦
          (if b₁ then (2 : ℝ) else 1) < ![if b₀ then 3 else 4, if b₁ then 1 else 2] i) →
        ∑ i ∈ onlineThresholdSelect 2 (Equiv.refl (Fin 2))
            (algThreshold 0 2 (twoPointSample y2 z2 ![b₀, b₁]))
            (twoPointRealization y2 z2 ![b₀, b₁]),
          twoPointRealization y2 z2 ![b₀, b₁] i =
        ∑ i ∈ S, ![if b₀ then 3 else 4, if b₁ then 1 else 2] i := by
      intro b₀ b₁ S hS
      rw [(hsr b₀ b₁).1, (hsr b₀ b₁).2]
      refine fin2_threshold_sum_eval _ _ (if b₁ then 2 else 1)
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> cases b₀ <;> cases b₁ <;> simp_all)
        (by cases b₀ <;> cases b₁ <;> norm_num) (by simp) S hS
    rw [hstep false false {0, 1} (by ext i; fin_cases i <;> simp),
      hstep false true {0} (by ext i; fin_cases i <;> simp; norm_num),
      hstep true false {0, 1} (by ext i; fin_cases i <;> simp),
      hstep true true {0} (by ext i; fin_cases i <;> simp; norm_num),
      Finset.sum_pair (by decide), Finset.sum_singleton]; norm_num
  exact ⟨hyz, hz, hinj, hprop, hgam, hcomp⟩

/-- Concrete continuous intended-domain witness (`n = 3` i.i.d. `Uniform[0, 1]` items) verifying
integrability and instantiating `algorithmOneRule_rank_two_competitive_of_nullSingletonClass`. -/
theorem mainTheorem_uniform_fin3_witness :
    let μ : Fin 3 → MeasureTheory.Measure ℝ :=
      fun _ ↦ (volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    (∀ i, MeasureTheory.IsProbabilityMeasure (μ i)) ∧
      (∀ i, MeasureTheory.NullSingletonClass (μ i)) ∧
      MeasureTheory.Integrable
        (fun sr : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
        ((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)) ∧
      (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i
        ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) ≤
      2 * (∫ sr, ∑ i ∈ onlineAcceptedSet (algorithmOneRule 2 3) sr.1 sr.2, sr.2 i
        ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) := by
  dsimp only
  let μ₀ : MeasureTheory.Measure ℝ :=
    (volume : MeasureTheory.Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hprob : MeasureTheory.IsProbabilityMeasure μ₀ :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hnonneg : ∀ᵐ x ∂μ₀, 0 ≤ x := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx; exact hx.1
  have hint_id : MeasureTheory.Integrable id μ₀ := by
    refine MeasureTheory.integrable_of_le_of_le measurable_id.aestronglyMeasurable
      hnonneg ?_ (MeasureTheory.integrable_const 0) (MeasureTheory.integrable_const 1)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with x hx; exact hx.2
  have hnull : MeasureTheory.NullSingletonClass μ₀ := by dsimp only [μ₀]; infer_instance
  exact ⟨fun _ ↦ hprob, fun _ ↦ hnull,
    integrable_prophetSelect_of_integrable (fun _ ↦ μ₀) (fun _ ↦ hnonneg) (fun _ ↦ hint_id),
    algorithmOneRule_rank_two_competitive_of_nullSingletonClass
      (fun _ ↦ μ₀) (fun _ ↦ hnonneg) (fun _ ↦ hint_id)⟩

/-- Concrete discrete intended-domain witness with point-mass ties (`badExampleRandMeasure 1 4`,
having atoms at `1` and `4`) instantiating `sspi_rank_two_competitive` and
`integrable_prophetSelect_of_integrable`. -/
theorem mainTheorem_discrete_ties_witness :
    let μ : Fin 3 → MeasureTheory.Measure ℝ := badExampleRandMeasure 1 4
    MeasureTheory.Integrable
        (fun sr : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ ∑ i ∈ prophetSelect 2 sr.2, sr.2 i)
        ((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)) ∧
      (∫ sr, ∑ i ∈ prophetSelect 2 sr.2, sr.2 i
        ∂((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ))) ≤
      2 * (∫ sr_uv,
        ∑ i ∈ onlineThresholdSelect 2 (Equiv.refl (Fin 3))
            (algThreshold (toLex (0, 0)) 2 (tieBreakLex sr_uv.1.1 sr_uv.2.1))
            (tieBreakLex sr_uv.1.2 sr_uv.2.2), sr_uv.1.2 i
        ∂(((MeasureTheory.Measure.pi μ).prod (MeasureTheory.Measure.pi μ)).prod
          (unitTieBreakMeasure 3))) := by
  dsimp only
  have hnn : ∀ i : Fin 3, ∀ᵐ x ∂(badExampleRandMeasure 1 4 i), 0 ≤ x :=
    badExampleRandMeasure_ae_nonneg (by norm_num) (by norm_num)
  have hint : ∀ i : Fin 3, MeasureTheory.Integrable id (badExampleRandMeasure 1 4 i) := by
    have hd : ∀ c : ℝ, MeasureTheory.Integrable id (MeasureTheory.Measure.dirac c) :=
      fun _ ↦ MeasureTheory.integrable_dirac (by simp)
    intro i; fin_cases i
    · exact hd 1
    · exact hd 1
    · exact ((hd 0).smul_measure (by norm_num)).add_measure ((hd 4).smul_measure (by norm_num))
  exact ⟨integrable_prophetSelect_of_integrable (badExampleRandMeasure 1 4) hnn hint,
    sspi_rank_two_competitive (badExampleRandMeasure 1 4) hnn hint (Equiv.refl (Fin 3))⟩

end Papers.arxiv_2306_17716
