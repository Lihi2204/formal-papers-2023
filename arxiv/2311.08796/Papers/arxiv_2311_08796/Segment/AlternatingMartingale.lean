module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nina Gantert, Fabian Michel, Guilherme Reis, "Interacting Edge-Reinforced Random Walks",
arXiv:2311.08796 (v1), https://arxiv.org/abs/2311.08796. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Martingale.Convergence
public import Papers.arxiv_2311_08796.Segment.CanonicalLaw

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampled 4-Step Martingale, Limit Proportion, and CLT Moment Estimates for Alternating LERRW

Sampled 4-step left-edge weight proportion `altMartingale` ($M_n^{\mathrm{alt}} = N_{4n}$), its
filtrations (`altHistorySubfiltration`, `altNaturalFiltration`) and limit candidate `altLimit`
($M_\infty^{\mathrm{alt}}$), the bounded martingale property and almost sure convergence of
$M_n^{\mathrm{alt}}$ and $N_n$ to $M_\infty^{\mathrm{alt}}$ (Theorem `thm:main-alternating` (i)),
and the increment domination and conditional squared-increment asymptotics preparing the
conditional central limit theorem under standard Lean axioms, formalized from Gantert--Michel--Reis
(`arXiv:2311.08796v1`, §3.1 & §3.3).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2311_08796

/-! ### Bounds, Filtrations, and Limit Candidate for `altMartingale` -/

/-- Unapplied unfolding identity `altMartingale X n = leftProportion X (4 * n)`. -/
theorem altMartingale_eq_leftProportion {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) :
    altMartingale X n = leftProportion X (4 * n) := funext fun ω ↦ altMartingale_def X n ω
/-- Strict positivity `0 < altMartingale X n ω`. -/
theorem altMartingale_pos {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    0 < altMartingale X n ω := by rw [altMartingale_def]; exact leftProportion_pos X (4 * n) ω
/-- Strict upper bound `altMartingale X n ω < 1`. -/
theorem altMartingale_lt_one {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    altMartingale X n ω < 1 := by rw [altMartingale_def]; exact leftProportion_lt_one X (4 * n) ω
/-- Membership of `altMartingale X n ω` in `(0, 1)`. -/
theorem altMartingale_mem_Ioo {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    altMartingale X n ω ∈ Set.Ioo 0 1 := ⟨altMartingale_pos X n ω, altMartingale_lt_one X n ω⟩
/-- Nonnegativity `0 ≤ altMartingale X n ω`. -/
theorem altMartingale_nonneg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    0 ≤ altMartingale X n ω := (altMartingale_pos X n ω).le
/-- Upper bound `altMartingale X n ω ≤ 1`. -/
theorem altMartingale_le_one {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    altMartingale X n ω ≤ 1 := (altMartingale_lt_one X n ω).le
/-- Right-edge weight proportion at time `4 * n` equals `1 - altMartingale X n ω`. -/
theorem one_sub_altMartingale {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    1 - altMartingale X n ω =
      segmentWeight X (4 * n) 0 ω /
        (segmentWeight X (4 * n) (-1) ω + segmentWeight X (4 * n) 0 ω) := by
  rw [altMartingale_def]; exact one_sub_leftProportion X (4 * n) ω
/-- Subfiltration `(ℋ_{4n})_{n ≥ 0}` sampling `segmentHistory` at the 4-step meeting times. -/
noncomputable def altHistorySubfiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) : Filtration ℕ mΩ where
  seq n := segmentHistory X hX (4 * n)
  mono' _ _ hmn := (segmentHistory X hX).mono (Nat.mul_le_mul_left 4 hmn)
  le' n := (segmentHistory X hX).le (4 * n)
/-- Evaluation of `altHistorySubfiltration` at index `n`. -/
@[simp] theorem altHistorySubfiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    altHistorySubfiltration X hX n = segmentHistory X hX (4 * n) := by rfl
/-- Inclusion `proportionSubfiltration X hX n ≤ altHistorySubfiltration X hX n`. -/
theorem proportionSubfiltration_le_altHistorySubfiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    proportionSubfiltration X hX n ≤ altHistorySubfiltration X hX n := by
  rw [proportionSubfiltration_apply, altHistorySubfiltration_apply]
  exact proportionFiltration_le_segmentHistory X hX (4 * n)
/-- Ambient measurability of `altMartingale X n`. -/
theorem measurable_altMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    Measurable (altMartingale X n) := by
  rw [altMartingale_eq_leftProportion]; exact measurable_leftProportion hX (4 * n)

/-- Integrability of `altMartingale X n` under any finite measure `P`. -/
theorem integrable_altMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (P : Measure Ω)
    [IsFiniteMeasure P] (n : ℕ) :
    Integrable (altMartingale X n) P :=
  Integrable.of_bound (measurable_altMartingale hX n).aestronglyMeasurable 1 <|
    ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (altMartingale_nonneg X n ω)]
      exact altMartingale_le_one X n ω

/-- Membership of `altMartingale X n` in `L^p(P)` for every `p` under any finite measure `P`. -/
theorem memLp_altMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (P : Measure Ω)
    [IsFiniteMeasure P] (p : ℝ≥0∞) (n : ℕ) :
    MemLp (altMartingale X n) p P :=
  MemLp.of_bound (measurable_altMartingale hX n).aestronglyMeasurable 1 <|
    ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (altMartingale_nonneg X n ω)]
      exact altMartingale_le_one X n ω

/-- Uniform `L^p` norm bound `eLpNorm (altMartingale X n) p P ≤ 1` under a probability measure. -/
theorem eLpNorm_altMartingale_le_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (P : Measure Ω)
    [IsProbabilityMeasure P] (p : ℝ≥0∞) (n : ℕ) :
    eLpNorm (altMartingale X n) p P ≤ 1 := by
  refine (eLpNorm_le_of_ae_bound (C := 1) (measurable_altMartingale hX n).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (altMartingale_nonneg X n ω)]
    exact altMartingale_le_one X n ω
  · simp

/-- Natural filtration `ℱ_n^{\mathrm{alt}} = σ(M_0^{\mathrm{alt}}, …, M_n^{\mathrm{alt}})` generated
by `altMartingale X`. -/
noncomputable def altNaturalFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) : Filtration ℕ mΩ :=
  Filtration.natural (altMartingale X) fun n ↦ (measurable_altMartingale hX n).stronglyMeasurable

/-- Unfolding identity for `altNaturalFiltration`. -/
theorem altNaturalFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) :
    altNaturalFiltration X hX = Filtration.natural (altMartingale X)
      (fun n ↦ (measurable_altMartingale hX n).stronglyMeasurable) := by rfl

/-- Inclusion `altNaturalFiltration X hX n ≤ proportionSubfiltration X hX n` for every `n`. -/
theorem altNaturalFiltration_le_proportionSubfiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (X : Fin 2 → ℕ → Ω → ℤ) (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    altNaturalFiltration X hX n ≤ proportionSubfiltration X hX n := by
  rw [altNaturalFiltration_def]
  exact iSup₂_le fun k hk ↦ Measurable.comap_le <|
    ((stronglyMeasurable_altMartingale_proportionSubfiltration hX k).measurable).mono
      ((proportionSubfiltration X hX).mono hk) le_rfl

/-- Pointwise limit candidate `M_∞^{\mathrm{alt}}(ω) := (limsup_n ENNReal.ofReal (M_n^{\mathrm{alt}}
(ω))).toReal`. -/
noncomputable def altLimit {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) : ℝ :=
  (Filter.limsup (fun n ↦ ENNReal.ofReal (altMartingale X n ω)) atTop).toReal

/-- Unfolding identity for `altLimit`. -/
theorem altLimit_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    altLimit X ω =
      (Filter.limsup (fun n ↦ ENNReal.ofReal (altMartingale X n ω)) atTop).toReal := by rfl

/-- Strong measurability of `altLimit X` with respect to `⨆ n, proportionSubfiltration X hX n`. -/
theorem stronglyMeasurable_altLimit_iSup_proportionSubfiltration {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    StronglyMeasurable[⨆ n, proportionSubfiltration X hX n] (altLimit X) := by
  have hm : ∀ n, Measurable[⨆ k, proportionSubfiltration X hX k] (altMartingale X n) := fun n ↦
    ((stronglyMeasurable_altMartingale_proportionSubfiltration hX n).measurable).mono
      (le_iSup (fun k ↦ proportionSubfiltration X hX k) n) le_rfl
  exact ((Measurable.limsup fun n ↦ (hm n).ennreal_ofReal).ennreal_toReal).stronglyMeasurable

/-- Strong measurability of `altLimit X` with respect to `⨆ n, proportionFiltration X hX n`. -/
theorem stronglyMeasurable_altLimit_iSup_proportionFiltration {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    StronglyMeasurable[⨆ n, proportionFiltration X hX n] (altLimit X) := by
  rw [← iSup_proportionSubfiltration_eq X hX]
  exact stronglyMeasurable_altLimit_iSup_proportionSubfiltration hX

/-- Ambient measurability of `altLimit X`. -/
theorem measurable_altLimit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) :
    Measurable (altLimit X) :=
  (stronglyMeasurable_altLimit_iSup_proportionSubfiltration hX).measurable.mono
    (iSup_le fun n ↦ (proportionSubfiltration X hX).le n) le_rfl

/-- Nonnegativity `0 ≤ altLimit X ω`. -/
theorem altLimit_nonneg {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    0 ≤ altLimit X ω := ENNReal.toReal_nonneg

/-- Upper bound `altLimit X ω ≤ 1`. -/
theorem altLimit_le_one {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    altLimit X ω ≤ 1 := by
  rw [altLimit_def, ← ENNReal.toReal_one]; refine ENNReal.toReal_mono ENNReal.one_ne_top ?_
  rw [Filter.limsup_eq]
  exact sInf_le (eventually_atTop.mpr ⟨0, fun n _ ↦
    ENNReal.ofReal_le_one.mpr (altMartingale_le_one X n ω)⟩)

/-- Integrability of `altLimit X` under any finite measure `P`. -/
theorem integrable_altLimit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (P : Measure Ω)
    [IsFiniteMeasure P] :
    Integrable (altLimit X) P :=
  Integrable.of_bound (measurable_altLimit hX).aestronglyMeasurable 1 <|
    ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (altLimit_nonneg X ω)]
      exact altLimit_le_one X ω

/-- Whenever `M_n^{\mathrm{alt}}(ω) → L`, `altLimit X ω = L`. -/
theorem altLimit_eq_of_tendsto {Ω : Type*} {X : Fin 2 → ℕ → Ω → ℤ} {ω : Ω} {L : ℝ}
    (ht : Tendsto (fun n ↦ altMartingale X n ω) atTop (𝓝 L)) :
    altLimit X ω = L := by
  have hL0 : 0 ≤ L := ge_of_tendsto' ht fun n ↦ altMartingale_nonneg X n ω
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (altMartingale X n ω)) atTop (𝓝 (ENNReal.ofReal L)) :=
    (ENNReal.continuous_ofReal.tendsto L).comp ht
  rw [altLimit_def, hof.limsup_eq, ENNReal.toReal_ofReal hL0]

/-! ### Algebraic Identities for the 4-Step Conditional Moments -/

private theorem four_step_proportion_mean_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / (a + b)) * ((a + 1) / (a + b + 1)) * ((a + 4) / (a + 4 + b)) +
    (b / (a + b)) * ((b + 1) / (a + b + 1)) * (a / (a + (b + 4))) +
    (b / (a + b)) * (a / (a + b + 1)) * ((a + 2) / (a + 2 + (b + 2))) +
    (a / (a + b)) * (b / (a + b + 1)) * ((a + 2) / (a + 2 + (b + 2))) = a / (a + b) := by
  have h1 : a + b ≠ 0 := by linarith
  have h2 : a + b + 1 ≠ 0 := by linarith
  have h3 : a + 4 + b ≠ 0 := by linarith
  have h4 : a + (b + 4) ≠ 0 := by linarith
  have h5 : a + 2 + (b + 2) ≠ 0 := by linarith
  field_simp; ring

private theorem four_step_proportion_sq_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a / (a + b)) * ((a + 1) / (a + b + 1)) * (((a + 4) / (a + 4 + b)) ^ 2) +
    (b / (a + b)) * ((b + 1) / (a + b + 1)) * ((a / (a + (b + 4))) ^ 2) +
    (b / (a + b)) * (a / (a + b + 1)) * (((a + 2) / (a + 2 + (b + 2))) ^ 2) +
    (a / (a + b)) * (b / (a + b + 1)) * (((a + 2) / (a + 2 + (b + 2))) ^ 2) =
      (1 - 8 / (a + b + 2) ^ 2) * (a / (a + b)) ^ 2 +
      (8 / (a + b + 2) ^ 2) * (a / (a + b)) -
      (8 / (a + b + 2) ^ 2) * (a / (a + b)) * (b / (a + b)) *
        ((3 * (a + b) ^ 2 + 12 * (a + b) + 8) / ((a + b + 1) * (a + b + 4) ^ 2)) := by
  have h1 : a + b ≠ 0 := by linarith
  have h2 : a + b + 1 ≠ 0 := by linarith
  have h3 : a + b + 2 ≠ 0 := by linarith
  have h4 : a + b + 4 ≠ 0 := by linarith
  have h5 : a + 4 + b ≠ 0 := by linarith
  have h6 : a + (b + 4) ≠ 0 := by linarith
  have h7 : a + 2 + (b + 2) ≠ 0 := by linarith
  field_simp; ring

/-- Remainder term `Δ_{n+1}` in the conditional second-moment expansion of `altMartingale`,
indexed at step `n → n + 1`. -/
noncomputable def altSqRemainder {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  -(1 / (2 * ((n : ℝ) + 1) ^ 2)) * altMartingale X n ω * (1 - altMartingale X n ω) *
    ((3 * (4 * (n : ℝ) + 2) ^ 2 + 12 * (4 * (n : ℝ) + 2) + 8) /
      ((4 * (n : ℝ) + 3) * (4 * (n : ℝ) + 6) ^ 2))

/-- Unfolding identity for `altSqRemainder`. -/
theorem altSqRemainder_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    altSqRemainder X n ω =
      -(1 / (2 * ((n : ℝ) + 1) ^ 2)) * altMartingale X n ω * (1 - altMartingale X n ω) *
        ((3 * (4 * (n : ℝ) + 2) ^ 2 + 12 * (4 * (n : ℝ) + 2) + 8) /
          ((4 * (n : ℝ) + 3) * (4 * (n : ℝ) + 6) ^ 2)) := by rfl

/-- Scaled squared martingale increment `(n + 1)^2 (M_n^{\mathrm{alt}} - M_{n+1}^{\mathrm{alt}})^2`
at step `n → n + 1`. -/
noncomputable def altScaledSqDiff {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) + 1) ^ 2 * (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 2

/-- Unfolding identity for `altScaledSqDiff`. -/
theorem altScaledSqDiff_def {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    altScaledSqDiff X n ω =
      ((n : ℝ) + 1) ^ 2 * (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 2 := by rfl

/-- Strong measurability of `altScaledSqDiff X n` with respect to
`proportionSubfiltration X hX (n + 1)`. -/
theorem stronglyMeasurable_altScaledSqDiff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (n : ℕ) :
    StronglyMeasurable[proportionSubfiltration X hX (n + 1)] (altScaledSqDiff X n) := by
  have hm0 : StronglyMeasurable[proportionSubfiltration X hX (n + 1)] (altMartingale X n) :=
    (stronglyMeasurable_altMartingale_proportionSubfiltration hX n).mono
      ((proportionSubfiltration X hX).mono (Nat.le_succ n))
  have hm1 : StronglyMeasurable[proportionSubfiltration X hX (n + 1)] (altMartingale X (n + 1)) :=
    stronglyMeasurable_altMartingale_proportionSubfiltration hX (n + 1)
  have heq : altScaledSqDiff X n =
      fun ω ↦ ((n : ℝ) + 1) ^ 2 * ((altMartingale X n - altMartingale X (n + 1)) ^ 2) ω := by rfl
  rw [heq]
  exact ((hm0.sub hm1).pow 2).const_mul (((n : ℝ) + 1) ^ 2)

/-- Membership of `altScaledSqDiff X n` in `L^p(P)` under any finite measure `P`. -/
theorem memLp_altScaledSqDiff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin 2 → ℕ → Ω → ℤ} (hX : ∀ i n, Measurable (X i n)) (P : Measure Ω)
    [IsFiniteMeasure P] (p : ℝ≥0∞) (n : ℕ) :
    MemLp (altScaledSqDiff X n) p P := by
  have hm : AEStronglyMeasurable (altScaledSqDiff X n) P :=
    ((stronglyMeasurable_altScaledSqDiff hX n).mono
      ((proportionSubfiltration X hX).le (n + 1))).aestronglyMeasurable
  refine MemLp.of_bound hm (((n : ℝ) + 1) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  have hdiff : |altMartingale X n ω - altMartingale X (n + 1) ω| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [altMartingale_nonneg X n ω, altMartingale_le_one X (n + 1) ω],
      by linarith [altMartingale_le_one X n ω, altMartingale_nonneg X (n + 1) ω]⟩
  have hsq : (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 2 ≤ 1 := by
    nlinarith [sq_abs (altMartingale X n ω - altMartingale X (n + 1) ω), hdiff,
      abs_nonneg (altMartingale X n ω - altMartingale X (n + 1) ω)]
  rw [altScaledSqDiff_def, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) + 1)]

/-! ### Alternating Martingale Convergence and Pre-Staged CLT Estimates -/

namespace IsAlternatingSegmentERRW

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {X : Fin 2 → ℕ → Ω → ℤ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Conditional expectation `P[M_{n+1}^{\mathrm{alt}} | ℋ_{4n}] =ᵐ[P] M_n^{\mathrm{alt}}`. -/
theorem condExp_altMartingale_succ_altHistorySubfiltration
    (h : IsAlternatingSegmentERRW X P) (n : ℕ) :
    P[altMartingale X (n + 1) | altHistorySubfiltration X h.measurable_X n] =ᵐ[P]
      altMartingale X n := by
  have heq1 : altMartingale X (n + 1) = fun ω ↦
      segmentWeight X (4 * (n + 1)) (-1) ω /
        (segmentWeight X (4 * (n + 1)) (-1) ω + segmentWeight X (4 * (n + 1)) 0 ω) := by
    ext ω; rw [altMartingale_def, leftProportion_def]
  rw [altHistorySubfiltration_apply, heq1]
  filter_upwards [h.condExp_four_step (fun a b ↦ a / (a + b)) n] with ω hω
  rw [altMartingale_def, leftProportion_def]
  exact hω.trans (four_step_proportion_mean_eq (segmentWeight_pos X (4 * n) (-1) ω)
    (segmentWeight_pos X (4 * n) 0 ω))

/-- Conditional expectation `P[M_{n+1}^{\mathrm{alt}} | ℱ_n] =ᵐ[P] M_n^{\mathrm{alt}}` with respect
to `proportionSubfiltration` (`ℱ_n = 𝒢_{4n}`). -/
theorem condExp_altMartingale_succ_proportionSubfiltration
    (h : IsAlternatingSegmentERRW X P) (n : ℕ) :
    P[altMartingale X (n + 1) | proportionSubfiltration X h.measurable_X n] =ᵐ[P]
      altMartingale X n := by
  have heq1 : altMartingale X (n + 1) = fun ω ↦
      segmentWeight X (4 * (n + 1)) (-1) ω /
        (segmentWeight X (4 * (n + 1)) (-1) ω + segmentWeight X (4 * (n + 1)) 0 ω) := by
    ext ω; rw [altMartingale_def, leftProportion_def]
  rw [proportionSubfiltration_apply, heq1]
  filter_upwards [h.condExp_four_step_proportionFiltration (fun a b ↦ a / (a + b)) n] with ω hω
  rw [altMartingale_def, leftProportion_def]
  exact hω.trans (four_step_proportion_mean_eq (segmentWeight_pos X (4 * n) (-1) ω)
    (segmentWeight_pos X (4 * n) 0 ω))

/-- `(M_n^{\mathrm{alt}})_{n ≥ 0}` is a martingale with respect to `altHistorySubfiltration`
(`(ℋ_{4n})_{n ≥ 0}`). -/
theorem martingale_altMartingale_altHistorySubfiltration (h : IsAlternatingSegmentERRW X P) :
    Martingale (altMartingale X) (altHistorySubfiltration X h.measurable_X) P :=
  martingale_nat
    (fun n ↦ (stronglyMeasurable_altMartingale_proportionSubfiltration h.measurable_X n).mono
      (proportionSubfiltration_le_altHistorySubfiltration X h.measurable_X n))
    (integrable_altMartingale h.measurable_X P)
    fun n ↦ (h.condExp_altMartingale_succ_altHistorySubfiltration n).symm

/-- `(M_n^{\mathrm{alt}})_{n ≥ 0}` is a martingale with respect to `proportionSubfiltration`
(`ℱ_n = 𝒢_{4n}`). -/
theorem martingale_altMartingale_proportionSubfiltration (h : IsAlternatingSegmentERRW X P) :
    Martingale (altMartingale X) (proportionSubfiltration X h.measurable_X) P :=
  martingale_nat
    (stronglyMeasurable_altMartingale_proportionSubfiltration h.measurable_X)
    (integrable_altMartingale h.measurable_X P)
    fun n ↦ (h.condExp_altMartingale_succ_proportionSubfiltration n).symm

/-- `(M_n^{\mathrm{alt}})_{n ≥ 0}` is a martingale with respect to its natural filtration
`altNaturalFiltration`. -/
theorem martingale_altMartingale (h : IsAlternatingSegmentERRW X P) :
    Martingale (altMartingale X) (altNaturalFiltration X h.measurable_X) P := by
  have hadp := Filtration.stronglyAdapted_natural fun n ↦
    (measurable_altMartingale h.measurable_X n).stronglyMeasurable
  refine martingale_nat hadp (integrable_altMartingale h.measurable_X P) fun n ↦ ?_
  have hle := altNaturalFiltration_le_proportionSubfiltration X h.measurable_X n
  have htower := (condExp_condExp_of_le hle ((proportionSubfiltration X h.measurable_X).le n)
    (f := altMartingale X (n + 1))).symm.trans
    (condExp_congr_ae (h.condExp_altMartingale_succ_proportionSubfiltration n))
  exact ((EventuallyEq.of_eq (condExp_of_stronglyMeasurable
    ((altNaturalFiltration X h.measurable_X).le n) (hadp n)
    (integrable_altMartingale h.measurable_X P n))).symm).trans htower.symm

/-- `M_n^{\mathrm{alt}}` converges almost surely to `altLimit X` as `n → ∞`. -/
theorem ae_tendsto_altMartingale (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ altMartingale X n ω) atTop (𝓝 (altLimit X ω)) := by
  have hbdd : ⨆ n, eLpNorm (altMartingale X n) 1 P < ⊤ :=
    (iSup_le fun n ↦ eLpNorm_altMartingale_le_one h.measurable_X P 1 n).trans_lt ENNReal.one_lt_top
  filter_upwards [h.martingale_altMartingale.submartingale.exists_ae_tendsto_of_bdd hbdd] with ω
    ⟨L, hL⟩
  rwa [altLimit_eq_of_tendsto hL]

/-- Spatial reflection symmetry of `altLimit`: almost surely, `altLimit (-X) = 1 - altLimit X`. -/
theorem altLimit_neg_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, altLimit (fun i m ω' ↦ -X i m ω') ω = 1 - altLimit X ω := by
  filter_upwards [h.ae_tendsto_altMartingale, h.neg.ae_tendsto_altMartingale] with ω hXω _
  have hsub : Tendsto (fun n ↦ altMartingale (fun i m ω' ↦ -X i m ω') n ω)
      atTop (𝓝 (1 - altLimit X ω)) := by
    simpa only [altMartingale_neg] using tendsto_const_nhds.sub hXω
  rw [altLimit_eq_of_tendsto hsub]

/-- `leftProportion X n` converges almost surely to `altLimit X` as `n → ∞`. -/
theorem ae_tendsto_leftProportion_alt (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ leftProportion X n ω) atTop (𝓝 (altLimit X ω)) := by
  have hdiv : Tendsto (fun m : ℕ ↦ m / 4) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨4 * b, fun m hm ↦ by omega⟩
  have hbound0 : Tendsto (fun m : ℕ ↦ (6 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [h.validSegmentStep_ae, h.ae_tendsto_altMartingale] with ω hv hM
  have hsub : Tendsto (fun m ↦ altMartingale X (m / 4) ω) atTop (𝓝 (altLimit X ω)) :=
    hM.comp hdiv
  have hrem : Tendsto (fun m : ℕ ↦ leftProportion X m ω - altMartingale X (m / 4) ω)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩) hbound0
    rw [Real.norm_eq_abs]
    have hm_eq : 4 * (m / 4) + m % 4 = m := by omega
    have hmod : m % 4 ≤ 3 := by omega
    have hstep := abs_leftProportion_add_sub_le_div_sum (X := X) (n := 4 * (m / 4)) (k := m % 4)
      (ω := ω) fun j _ ↦ hv _
    rw [hm_eq, segmentWeight_sum_eq fun j _ ↦ hv j, ← altMartingale_def] at hstep
    have hmod_r : ((m % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hmod
    have hden_ge : ((m : ℝ) + 1) ≤ 2 * (((4 * (m / 4) : ℕ) : ℝ) + 2) := by
      have hnat : m + 1 ≤ 2 * (4 * (m / 4) + 2) := by omega
      exact_mod_cast hnat
    have hden0 : ((4 * (m / 4) : ℕ) : ℝ) + 2 ≠ 0 := by positivity
    calc |leftProportion X m ω - altMartingale X (m / 4) ω|
        ≤ ((m % 4 : ℕ) : ℝ) / (((4 * (m / 4) : ℕ) : ℝ) + 2) := hstep
      _ ≤ 3 / (((4 * (m / 4) : ℕ) : ℝ) + 2) :=
          div_le_div_of_nonneg_right hmod_r (by positivity)
      _ = 6 / (2 * (((4 * (m / 4) : ℕ) : ℝ) + 2)) := by field_simp [hden0]; ring
      _ ≤ 6 / ((m : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
  simpa using hrem.add hsub

/-- `|leftProportion X n - altLimit X| → 0` almost surely as `n → ∞`. -/
theorem ae_tendsto_abs_leftProportion_sub_altLimit (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ |leftProportion X n ω - altLimit X ω|) atTop (𝓝 0) := by
  filter_upwards [h.ae_tendsto_leftProportion_alt] with ω hω
  simpa using (hω.sub (tendsto_const_nhds (x := altLimit X ω))).abs

/-- Almost surely, `|M_n^{\mathrm{alt}} - M_{n+1}^{\mathrm{alt}}| ≤ 4 / (4n + 2)` for every `n`. -/
theorem abs_altMartingale_sub_succ_le_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      |altMartingale X n ω - altMartingale X (n + 1) ω| ≤ 4 / (4 * (n : ℝ) + 2) := by
  filter_upwards [h.validSegmentStep_ae] with ω hv n
  rw [abs_sub_comm, altMartingale_def, altMartingale_def, show 4 * (n + 1) = 4 * n + 4 by ring]
  have hstep := abs_leftProportion_add_sub_le_div_sum (X := X) (n := 4 * n) (k := 4) (ω := ω)
    fun j _ ↦ hv _
  rw [segmentWeight_sum_eq fun j _ ↦ hv j] at hstep
  simpa [Nat.cast_mul] using hstep

/-- Almost surely, `√(n + 1) |M_n^{\mathrm{alt}} - M_{n+1}^{\mathrm{alt}}| < 1` for all `n : ℕ`. -/
theorem sqrt_mul_abs_altMartingale_diff_lt_one_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      Real.sqrt ((n : ℝ) + 1) * |altMartingale X n ω - altMartingale X (n + 1) ω| < 1 := by
  filter_upwards [h.abs_altMartingale_sub_succ_le_ae] with ω hbd n
  cases n with
  | zero =>
    have h0 : altMartingale X 0 ω = 1 / 2 := altMartingale_zero X ω
    have hpos : 0 < altMartingale X 1 ω := altMartingale_pos X 1 ω
    have hlt1 : altMartingale X 1 ω < 1 := altMartingale_lt_one X 1 ω
    have habs : |altMartingale X 0 ω - altMartingale X 1 ω| < 1 / 2 := by
      rw [h0, abs_lt]; constructor <;> linarith
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, one_mul]
    linarith
  | succ k =>
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hsq : (4 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 <
        (4 * ((k + 1 : ℕ) : ℝ) + 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    have hlt : 4 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) < 4 * ((k + 1 : ℕ) : ℝ) + 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    calc Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) *
          |altMartingale X (k + 1) ω - altMartingale X (k + 1 + 1) ω|
        ≤ Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) * (4 / (4 * ((k + 1 : ℕ) : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (hbd (k + 1)) (Real.sqrt_nonneg _)
      _ = 4 * Real.sqrt (((k + 1 : ℕ) : ℝ) + 1) / (4 * ((k + 1 : ℕ) : ℝ) + 2) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr hlt

/-- Lebesgue integral bound `∫⁻ (⨆ n, √(n + 1) |M_{n+1}^{\mathrm{alt}} - M_n^{\mathrm{alt}}|) ∂P
≤ 1`. -/
theorem lintegral_iSup_sqrt_mul_abs_altMartingale_diff_le_one
    (h : IsAlternatingSegmentERRW X P) :
    ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal
      (Real.sqrt ((n : ℝ) + 1) * |altMartingale X (n + 1) ω - altMartingale X n ω|)) ∂P ≤ 1 := by
  have hae : ∀ᵐ ω ∂P, (⨆ n : ℕ, ENNReal.ofReal
      (Real.sqrt ((n : ℝ) + 1) * |altMartingale X (n + 1) ω - altMartingale X n ω|)) ≤ 1 := by
    filter_upwards [h.sqrt_mul_abs_altMartingale_diff_lt_one_ae] with ω hω
    exact iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr <| by
      rw [abs_sub_comm]; exact (hω n).le
  exact (lintegral_mono_ae hae).trans (by simp)

/-- Integrability of `⨆_{n > 1} √n |M_{n-1}^{\mathrm{alt}} - M_n^{\mathrm{alt}}|`. -/
theorem integrable_iSup_sqrt_mul_abs_altMartingale_diff
    (h : IsAlternatingSegmentERRW X P) :
    Integrable (fun ω ↦ ⨆ n : {n : ℕ // 1 < n},
      Real.sqrt (n.1 : ℝ) * |altMartingale X (n.1 - 1) ω - altMartingale X n.1 ω|) P := by
  let g : {n : ℕ // 1 < n} → Ω → ℝ := fun n ω ↦
    Real.sqrt (n.1 : ℝ) * |altMartingale X (n.1 - 1) ω - altMartingale X n.1 ω|
  let f : Ω → ℝ := fun ω ↦ ⨆ n : {n : ℕ // 1 < n}, g n ω
  let f' : Ω → ℝ := fun ω ↦ (⨆ n : {n : ℕ // 1 < n}, ENNReal.ofReal (g n ω)).toReal
  have hg_meas : ∀ n : {n : ℕ // 1 < n}, Measurable (g n) := fun n ↦
    (continuous_abs.measurable.comp ((measurable_altMartingale h.measurable_X (n.1 - 1)).sub
      (measurable_altMartingale h.measurable_X n.1))).const_mul (Real.sqrt (n.1 : ℝ))
  have hf'_meas : Measurable f' :=
    (Measurable.iSup fun n ↦ (hg_meas n).ennreal_ofReal).ennreal_toReal
  have hae : ∀ᵐ ω ∂P, f ω = f' ω ∧ ‖f ω‖ ≤ 1 := by
    filter_upwards [h.sqrt_mul_abs_altMartingale_diff_lt_one_ae] with ω hω
    have hg_nonneg : ∀ n : {n : ℕ // 1 < n}, 0 ≤ g n ω := fun n ↦ by
      dsimp [g]; positivity
    have hg_le : ∀ n : {n : ℕ // 1 < n}, g n ω ≤ 1 := fun ⟨n, hn⟩ ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simpa [g, Nat.cast_add, Nat.cast_one] using (hω k).le
    have hbdd_range : BddAbove (Set.range fun n : {n : ℕ // 1 < n} ↦ g n ω) :=
      ⟨1, Set.forall_mem_range.mpr hg_le⟩
    have hf_nonneg : 0 ≤ f ω := by
      let n₀ : {n : ℕ // 1 < n} := ⟨2, by decide⟩
      exact (hg_nonneg n₀).trans (le_ciSup hbdd_range n₀)
    have hf_le : f ω ≤ 1 := ciSup_le hg_le
    have hsup_le : (⨆ n : {n : ℕ // 1 < n}, ENNReal.ofReal (g n ω)) ≤ 1 :=
      iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr (hg_le n)
    have hsup_ne_top : (⨆ n : {n : ℕ // 1 < n}, ENNReal.ofReal (g n ω)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hsup_le
    have h_eq : f ω = f' ω := by
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun n ↦ ?_
        rw [← ENNReal.toReal_ofReal (hg_nonneg n)]
        exact ENNReal.toReal_mono hsup_ne_top
          (le_iSup (fun m : {n : ℕ // 1 < n} ↦ ENNReal.ofReal (g m ω)) n)
      · exact ENNReal.toReal_le_of_le_ofReal hf_nonneg <|
          iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd_range n)
    refine ⟨h_eq, ?_⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg hf_nonneg]
  have hf_eq : f =ᵐ[P] f' := hae.mono fun _ hω ↦ hω.1
  have hf_meas : AEStronglyMeasurable f P := hf'_meas.aestronglyMeasurable.congr hf_eq.symm
  exact Integrable.of_bound hf_meas 1 (hae.mono fun _ hω ↦ hω.2)

/-- Integrability and Bochner integral bound
`𝔼[⨆_{n > 1} √n |M_{n-1}^{\mathrm{alt}} - M_n^{\mathrm{alt}}|] ≤ 1`. -/
theorem integral_iSup_sqrt_mul_abs_altMartingale_diff_le_one
    (h : IsAlternatingSegmentERRW X P) :
    Integrable (fun ω ↦ ⨆ n : {n : ℕ // 1 < n},
      Real.sqrt (n.1 : ℝ) * |altMartingale X (n.1 - 1) ω - altMartingale X n.1 ω|) P ∧
    ∫ ω, (⨆ n : {n : ℕ // 1 < n},
      Real.sqrt (n.1 : ℝ) * |altMartingale X (n.1 - 1) ω - altMartingale X n.1 ω|) ∂P ≤ 1 := by
  have hf_le : ∀ᵐ ω ∂P, (⨆ n : {n : ℕ // 1 < n},
      Real.sqrt (n.1 : ℝ) * |altMartingale X (n.1 - 1) ω - altMartingale X n.1 ω|) ≤ 1 := by
    filter_upwards [h.sqrt_mul_abs_altMartingale_diff_lt_one_ae] with ω hω
    refine ciSup_le fun ⟨n, hn⟩ ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simpa [Nat.cast_add, Nat.cast_one] using (hω k).le
  exact ⟨h.integrable_iSup_sqrt_mul_abs_altMartingale_diff,
    (integral_mono_ae h.integrable_iSup_sqrt_mul_abs_altMartingale_diff
      (integrable_const (1 : ℝ)) hf_le).trans (by simp)⟩

/-- Almost surely, `(altScaledSqDiff X n ω)^2 / (n + 1)^2 ≤ 16 / (n + 1)^2` for every `n : ℕ`. -/
theorem altScaledSqDiff_sq_div_le_ae (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ,
      altScaledSqDiff X n ω ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 16 / ((n : ℝ) + 1) ^ 2 := by
  filter_upwards [h.abs_altMartingale_sub_succ_le_ae] with ω hbd n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep : |altMartingale X n ω - altMartingale X (n + 1) ω| ≤ 2 / ((n : ℝ) + 1) :=
    (hbd n).trans <| by
      have hden0 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      have hden1 : 4 * (n : ℝ) + 2 ≠ 0 := by positivity
      rw [show (4 : ℝ) / (4 * (n : ℝ) + 2) = 2 / (2 * (n : ℝ) + 1) by
        field_simp [hden0, hden1]; ring]
      exact div_le_div_of_nonneg_left (by norm_num) hn1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpow4 : (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 4 ≤
      16 / ((n : ℝ) + 1) ^ 4 := by
    have h4 : |altMartingale X n ω - altMartingale X (n + 1) ω| ^ 4 ≤
        (2 / ((n : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hstep 4
    have habs4 : |altMartingale X n ω - altMartingale X (n + 1) ω| ^ 4 =
        (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 4 := by
      calc |altMartingale X n ω - altMartingale X (n + 1) ω| ^ 4
          = (|altMartingale X n ω - altMartingale X (n + 1) ω| ^ 2) ^ 2 := by ring
        _ = ((altMartingale X n ω - altMartingale X (n + 1) ω) ^ 2) ^ 2 := by rw [sq_abs]
        _ = (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 4 := by ring
    rw [habs4, div_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] at h4
    exact h4
  have hrew : altScaledSqDiff X n ω ^ 2 / ((n : ℝ) + 1) ^ 2 =
      ((n : ℝ) + 1) ^ 2 * (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 4 := by
    rw [altScaledSqDiff_def]; field_simp [hn1.ne']
  rw [hrew]
  calc ((n : ℝ) + 1) ^ 2 * (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 4
      ≤ ((n : ℝ) + 1) ^ 2 * (16 / ((n : ℝ) + 1) ^ 4) :=
        mul_le_mul_of_nonneg_left hpow4 (sq_nonneg _)
    _ = 16 / ((n : ℝ) + 1) ^ 2 := by field_simp [hn1.ne']

/-- Summability of `𝔼[(altScaledSqDiff X n)^2] / (n + 1)^2` for Crimaldi's tail-series lemma. -/
theorem summable_integral_sq_altScaledSqDiff_div (h : IsAlternatingSegmentERRW X P) :
    Summable (fun n : ℕ ↦ (∫ ω, altScaledSqDiff X n ω ^ 2 ∂P) / ((n : ℝ) + 1) ^ 2) := by
  have hinv : Summable (fun n : ℕ ↦ (16 : ℝ) / ((n : ℝ) + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
      16).congr fun n ↦ by push_cast; ring
  refine Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) (fun n ↦ ?_) hinv
  rw [← integral_div]
  have hint : Integrable (fun ω ↦ altScaledSqDiff X n ω ^ 2 / ((n : ℝ) + 1) ^ 2) P :=
    ((memLp_altScaledSqDiff h.measurable_X P 2 n).integrable_sq).div_const _
  have hae : ∀ᵐ ω ∂P, altScaledSqDiff X n ω ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ 16 / ((n : ℝ) + 1) ^ 2 := by
    filter_upwards [h.altScaledSqDiff_sq_div_le_ae] with ω hω; exact hω n
  exact (integral_mono_ae hint (integrable_const _) hae).trans (by simp)

/-- Pathwise summability of `(altScaledSqDiff X n ω)^2 / (n + 1)^2` almost surely. -/
theorem ae_summable_sq_altScaledSqDiff_div (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, Summable (fun n : ℕ ↦ altScaledSqDiff X n ω ^ 2 / ((n : ℝ) + 1) ^ 2) := by
  have hinv : Summable (fun n : ℕ ↦ (16 : ℝ) / ((n : ℝ) + 1) ^ 2) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
      16).congr fun n ↦ by push_cast; ring
  filter_upwards [h.altScaledSqDiff_sq_div_le_ae] with ω hω
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hω hinv

/-- Conditional second-moment expansion:
`P[(M_{n+1}^{\mathrm{alt}})^2 | ℱ_n] =ᵐ[P] (1 - 1/(2(n+1)^2)) (M_n^{\mathrm{alt}})^2 +
(1/(2(n+1)^2)) M_n^{\mathrm{alt}} + altSqRemainder X n`. -/
theorem condExp_altMartingale_sq (h : IsAlternatingSegmentERRW X P) (n : ℕ) :
    P[fun ω ↦ altMartingale X (n + 1) ω ^ 2 | proportionSubfiltration X h.measurable_X n] =ᵐ[P]
      fun ω ↦
        (1 - 1 / (2 * ((n : ℝ) + 1) ^ 2)) * altMartingale X n ω ^ 2 +
        (1 / (2 * ((n : ℝ) + 1) ^ 2)) * altMartingale X n ω + altSqRemainder X n ω := by
  have heq1 : (fun ω ↦ altMartingale X (n + 1) ω ^ 2) = fun ω ↦
      (segmentWeight X (4 * (n + 1)) (-1) ω /
        (segmentWeight X (4 * (n + 1)) (-1) ω + segmentWeight X (4 * (n + 1)) 0 ω)) ^ 2 := by
    ext ω; rw [altMartingale_def, leftProportion_def]
  rw [proportionSubfiltration_apply, heq1]
  filter_upwards [h.condExp_four_step_proportionFiltration (fun a b ↦ (a / (a + b)) ^ 2) n,
    h.segmentWeight_sum_ae] with ω hce hsum
  let a := segmentWeight X (4 * n) (-1) ω
  let b := segmentWeight X (4 * n) 0 ω
  have ha : 0 < a := segmentWeight_pos X (4 * n) (-1) ω
  have hb : 0 < b := segmentWeight_pos X (4 * n) 0 ω
  have hab : a + b = 4 * (n : ℝ) + 2 := by simpa [a, b, Nat.cast_mul] using hsum (4 * n)
  have hM : altMartingale X n ω = a / (a + b) := by rw [altMartingale_def, leftProportion_def]
  have h1M : 1 - altMartingale X n ω = b / (a + b) := one_sub_altMartingale X n ω
  have h8 : 8 / (a + b + 2) ^ 2 = 1 / (2 * ((n : ℝ) + 1) ^ 2) := by
    rw [hab, show 4 * (n : ℝ) + 2 + 2 = 4 * ((n : ℝ) + 1) by ring]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]; ring
  refine hce.trans ((four_step_proportion_sq_eq ha hb).trans ?_)
  rw [← hM, ← h1M, h8, altSqRemainder_def, hab]
  ring_nf

/-- Deterministic decay `|(n + 1)^2 Δ_{n+1}(ω)| ≤ 3 / (2 (4n + 3))`. -/
theorem abs_mul_altSqRemainder_le {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) :
    |((n : ℝ) + 1) ^ 2 * altSqRemainder X n ω| ≤ 3 / (2 * (4 * (n : ℝ) + 3)) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hprod : 0 ≤ altMartingale X n ω * (1 - altMartingale X n ω) :=
    mul_nonneg (altMartingale_nonneg X n ω) (sub_nonneg.mpr (altMartingale_le_one X n ω))
  have hprod_le : altMartingale X n ω * (1 - altMartingale X n ω) ≤ 1 := by
    nlinarith [altMartingale_nonneg X n ω, altMartingale_le_one X n ω]
  let S : ℝ := 4 * (n : ℝ) + 2
  have hS_pos : 0 < S := by positivity
  have hfrac_le : (3 * S ^ 2 + 12 * S + 8) / ((S + 1) * (S + 4) ^ 2) ≤ 3 / (S + 1) := by
    have hnum : 3 * S ^ 2 + 12 * S + 8 ≤ 3 * (S + 4) ^ 2 := by nlinarith
    calc (3 * S ^ 2 + 12 * S + 8) / ((S + 1) * (S + 4) ^ 2)
        ≤ (3 * (S + 4) ^ 2) / ((S + 1) * (S + 4) ^ 2) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ = 3 / (S + 1) := by
          have hS4 : (S + 4) ^ 2 ≠ 0 := by positivity
          have hS1 : S + 1 ≠ 0 := by positivity
          field_simp [hS1, hS4]
  have hsimp : ((n : ℝ) + 1) ^ 2 * altSqRemainder X n ω =
      -((1 / 2 : ℝ) * (altMartingale X n ω * (1 - altMartingale X n ω)) *
        ((3 * S ^ 2 + 12 * S + 8) / ((S + 1) * (S + 4) ^ 2))) := by
    rw [altSqRemainder_def]
    change ((n : ℝ) + 1) ^ 2 * (-(1 / (2 * ((n : ℝ) + 1) ^ 2)) * altMartingale X n ω *
      (1 - altMartingale X n ω) * ((3 * S ^ 2 + 12 * S + 8) /
        ((4 * (n : ℝ) + 3) * (4 * (n : ℝ) + 6) ^ 2))) = _
    rw [show 4 * (n : ℝ) + 3 = S + 1 by dsimp [S]; ring,
      show 4 * (n : ℝ) + 6 = S + 4 by dsimp [S]; ring]
    field_simp [hn1]
  have hS1_ne : S + 1 ≠ 0 := by positivity
  have hden_ne : 4 * (n : ℝ) + 3 ≠ 0 := by positivity
  rw [hsimp, abs_neg, abs_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) * (altMartingale X n ω * (1 - altMartingale X n ω)) *
        ((3 * S ^ 2 + 12 * S + 8) / ((S + 1) * (S + 4) ^ 2))
      ≤ (1 / 2 : ℝ) * 1 * (3 / (S + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) hfrac_le (by positivity)
          (by norm_num)
    _ = 3 / (2 * (4 * (n : ℝ) + 3)) := by dsimp [S] at hS1_ne ⊢; field_simp [hS1_ne, hden_ne]; ring

/-- Pointwise limit `(n + 1)^2 Δ_{n+1}(ω) → 0` as `n → ∞`. -/
theorem tendsto_mul_altSqRemainder {Ω : Type*} (X : Fin 2 → ℕ → Ω → ℤ) (ω : Ω) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2 * altSqRemainder X n ω) atTop (𝓝 0) := by
  have hbound0 : Tendsto (fun n : ℕ ↦ 3 / (2 * (4 * (n : ℝ) + 3))) atTop (𝓝 0) := by
    have hat : Tendsto (fun n : ℕ ↦ 2 * (4 * (n : ℝ) + 3)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    simpa using tendsto_const_nhds.div_atTop hat
  refine squeeze_zero_norm (fun n ↦ ?_) hbound0
  rw [Real.norm_eq_abs]; exact abs_mul_altSqRemainder_le X n ω

/-- Explicit formula for `P[(n + 1)^2 (M_n^{\mathrm{alt}} - M_{n+1}^{\mathrm{alt}})^2 | ℱ_n]`. -/
theorem condExp_altScaledSqDiff (h : IsAlternatingSegmentERRW X P) (n : ℕ) :
    P[altScaledSqDiff X n | proportionSubfiltration X h.measurable_X n] =ᵐ[P]
      fun ω ↦ (1 / 2 : ℝ) * altMartingale X n ω * (1 - altMartingale X n ω) +
        ((n : ℝ) + 1) ^ 2 * altSqRemainder X n ω := by
  have hle := (proportionSubfiltration X h.measurable_X).le n
  have hMn_sm := stronglyMeasurable_altMartingale_proportionSubfiltration h.measurable_X n
  have hMn_mem : MemLp (altMartingale X n) 2 P := memLp_altMartingale h.measurable_X P 2 n
  have hMn1_mem : MemLp (altMartingale X (n + 1)) 2 P :=
    memLp_altMartingale h.measurable_X P 2 (n + 1)
  let sq0 : Ω → ℝ := fun ω ↦ altMartingale X n ω ^ 2
  let sq1 : Ω → ℝ := fun ω ↦ altMartingale X (n + 1) ω ^ 2
  let prd : Ω → ℝ := altMartingale X n * altMartingale X (n + 1)
  have hint_sq0 : Integrable sq0 P := hMn_mem.integrable_sq
  have hint_sq1 : Integrable sq1 P := hMn1_mem.integrable_sq
  have hint_mul : Integrable prd P := hMn_mem.integrable_mul hMn1_mem
  have hce_sq0 : P[sq0 | proportionSubfiltration X h.measurable_X n] = sq0 :=
    condExp_of_stronglyMeasurable hle (hMn_sm.pow 2) hint_sq0
  have hce_mul : P[prd | proportionSubfiltration X h.measurable_X n] =ᵐ[P] sq0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hMn_sm hint_mul
      (hMn1_mem.integrable one_le_two), h.condExp_altMartingale_succ_proportionSubfiltration n]
      with ω hpull hmart
    change P[prd | proportionSubfiltration X h.measurable_X n] ω =
      altMartingale X n ω * P[altMartingale X (n + 1) |
        proportionSubfiltration X h.measurable_X n] ω at hpull
    rw [hpull, hmart]; dsimp [sq0]; ring
  have hdiff_sq : P[fun ω ↦ (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 2 |
      proportionSubfiltration X h.measurable_X n] =ᵐ[P]
      fun ω ↦ P[sq1 | proportionSubfiltration X h.measurable_X n] ω - sq0 ω := by
    have hexp : (fun ω ↦ (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 2) =
        (sq0 - (2 : ℝ) • prd) + sq1 := by
      ext ω; simp [sq0, sq1, prd, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp]
    have h2_int : Integrable ((2 : ℝ) • prd) P := hint_mul.smul 2
    filter_upwards [condExp_add (hint_sq0.sub h2_int) hint_sq1
      (proportionSubfiltration X h.measurable_X n),
      condExp_sub hint_sq0 h2_int (proportionSubfiltration X h.measurable_X n),
      condExp_smul (μ := P) (2 : ℝ) prd (proportionSubfiltration X h.measurable_X n), hce_mul]
      with ω hadd hsub hsmul hmul
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hadd hsub hsmul
    rw [hadd, hsub, hce_sq0, hsmul, hmul]; ring
  have hsmul_eq : altScaledSqDiff X n =
      (((n : ℝ) + 1) ^ 2) • fun ω ↦ (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 2 := by
    ext ω; simp [altScaledSqDiff_def, smul_eq_mul]
  rw [hsmul_eq]
  filter_upwards [condExp_smul (μ := P) (((n : ℝ) + 1) ^ 2)
    (fun ω ↦ (altMartingale X n ω - altMartingale X (n + 1) ω) ^ 2)
    (proportionSubfiltration X h.measurable_X n), hdiff_sq, h.condExp_altMartingale_sq n]
    with ω hsm hds hsq
  simp only [Pi.smul_apply, smul_eq_mul] at hsm
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hsm, hds]; dsimp only [sq0, sq1]; rw [hsq]; field_simp [hn1]; ring

/-- Almost sure conditional variance convergence:
`P[(n + 1)^2 (M_n^{\mathrm{alt}} - M_{n+1}^{\mathrm{alt}})^2 | ℱ_n] → (1 / 2) M_∞^{\mathrm{alt}}
(1 - M_∞^{\mathrm{alt}})` almost surely as `n → ∞`. -/
theorem ae_tendsto_condExp_altScaledSqDiff (h : IsAlternatingSegmentERRW X P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ P[altScaledSqDiff X n | proportionSubfiltration X h.measurable_X n] ω)
      atTop (𝓝 ((1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω))) := by
  filter_upwards [ae_all_iff.mpr h.condExp_altScaledSqDiff, h.ae_tendsto_altMartingale] with ω
    hce hM
  have hrhs : Tendsto (fun n ↦ (1 / 2 : ℝ) * altMartingale X n ω * (1 - altMartingale X n ω) +
      ((n : ℝ) + 1) ^ 2 * altSqRemainder X n ω)
      atTop (𝓝 ((1 / 2 : ℝ) * altLimit X ω * (1 - altLimit X ω))) := by
    simpa using ((tendsto_const_nhds.mul hM).mul (tendsto_const_nhds.sub hM)).add
      (tendsto_mul_altSqRemainder X ω)
  exact hrhs.congr fun n ↦ (hce n).symm

/-- Combined martingale and almost sure convergence statement for alternating walker selection:
`(M_n^{\mathrm{alt}})_{n ≥ 0}` is a `[0, 1]`-valued martingale converging a.s. to `altLimit X`,
and `|N_n - M_∞^{\mathrm{alt}}| → 0` almost surely. -/
theorem altWalkersMartingaleMain (h : IsAlternatingSegmentERRW X P) :
    Martingale (altMartingale X) (proportionSubfiltration X h.measurable_X) P ∧
    (∀ n ω, 0 ≤ altMartingale X n ω ∧ altMartingale X n ω ≤ 1) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ altMartingale X n ω) atTop (𝓝 (altLimit X ω))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ |leftProportion X n ω - altLimit X ω|) atTop (𝓝 0)) :=
  ⟨h.martingale_altMartingale_proportionSubfiltration,
    fun n ω ↦ ⟨altMartingale_nonneg X n ω, altMartingale_le_one X n ω⟩,
    h.ae_tendsto_altMartingale,
    h.ae_tendsto_abs_leftProportion_sub_altLimit⟩

end IsAlternatingSegmentERRW

/-! ### Unconditional Canonical Specializations on `(multiCoord, alternatingSegmentMeasure)` -/

/-- Unconditional canonical martingale property of `altMartingale multiCoord` with respect to
`proportionSubfiltration` under `alternatingSegmentMeasure`. -/
theorem martingale_altMartingale_canonical :
    Martingale (altMartingale (multiCoord (K := 2)))
      (proportionSubfiltration (multiCoord (K := 2)) measurable_multiCoord)
      alternatingSegmentMeasure :=
  isAlternatingSegmentERRW_canonical.martingale_altMartingale_proportionSubfiltration

/-- Unconditional almost sure convergence of `altMartingale multiCoord` to `altLimit multiCoord`
under `alternatingSegmentMeasure`. -/
theorem ae_tendsto_altMartingale_canonical :
    ∀ᵐ ω ∂alternatingSegmentMeasure,
      Tendsto (fun n ↦ altMartingale multiCoord n ω) atTop (𝓝 (altLimit multiCoord ω)) :=
  isAlternatingSegmentERRW_canonical.ae_tendsto_altMartingale

/-- Unconditional almost sure convergence `|leftProportion multiCoord n - altLimit multiCoord| → 0`
under `alternatingSegmentMeasure`. -/
theorem ae_tendsto_abs_leftProportion_sub_altLimit_canonical :
    ∀ᵐ ω ∂alternatingSegmentMeasure,
      Tendsto (fun n ↦ |leftProportion multiCoord n ω - altLimit multiCoord ω|) atTop (𝓝 0) :=
  isAlternatingSegmentERRW_canonical.ae_tendsto_abs_leftProportion_sub_altLimit

end Papers.arxiv_2311_08796

end
