module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Brown-Sarre, Gerardo González Robert,
   Mumtaz Hussain, "Metrical properties of weighted products of consecutive L\"uroth digits",
   arXiv:2306.06886 (arXiv:2306.06886v1), https://arxiv.org/abs/2306.06886v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_06886.LurothBasics

import PaperLib.Probability.BorelCantelli.DyadicParameter
import PaperLib.Probability.BorelCantelli.KochenStone
import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Philipp's Quantitative Borel–Cantelli Lemma and the Lüroth Borel–Bernstein Theorem

This module proves Philipp's quantitative Borel–Cantelli lemma via a finite Rademacher–Menshov
dyadic maximal inequality, deduces the zero–one Borel–Cantelli dichotomy for pullbacks of level-$k$
Lüroth cylinder unions under iterates of the Lüroth map, and establishes the unweighted
Borel–Bernstein zero–one law for Lüroth series (`arXiv:2306.06886v1`), proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2306_06886.eventHitCount`, `Papers.arxiv_2306_06886.measurePartialSum`:
  the $1$-indexed event occupation count $A(N, t) = \#\{n \in \{1, \dots, N\} : t \in E_n\}$ and
  cumulative probability sum $\varphi(N) = \sum_{n=1}^N \mu(E_n)$.
* `Papers.arxiv_2306_06886.philipp_borel_cantelli`,
  `Papers.arxiv_2306_06886.philipp_borel_cantelli_forall_lag`,
  `Papers.arxiv_2306_06886.philipp_borel_cantelli_add_one`,
  `Papers.arxiv_2306_06886.measure_limsup_eq_one_of_philipp`: Philipp's quantitative
  Borel–Cantelli asymptotic bound under a fixed correlation lag $k$ (and under the paper's
  universal-lag phrasing), the unconditional $+1$ error-floor variant, and the full-measure limsup
  consequence.
* `Papers.arxiv_2306_06886.isProbabilityMeasure_volume_restrict_Ioc`,
  `Papers.arxiv_2306_06886.not_philipp_borel_cantelli_without_divergence`: explicit probability
  counterexample on $(0, 1]$ showing that without $\sum_{n=1}^{\infty} \mu(E_n) = \infty$, the
  unguarded error bound $\sqrt{\varphi(N)} \log^{3/2 + \varepsilon} \varphi(N)$ can vanish
  identically for $N \ge 2$ while $|A(N, t) - \varphi(N)| = 1$ on a set of measure $1/2$.
* `Papers.arxiv_2306_06886.IsLevelCylinderUnion`,
  `Papers.arxiv_2306_06886.volume_limsup_preimage_lurothMap_eq_zero`,
  `Papers.arxiv_2306_06886.volume_limsup_preimage_lurothMap_eq_one`,
  `Papers.arxiv_2306_06886.volume_limsup_preimage_lurothMap_dichotomy`: unions of level-$k$
  Lüroth cylinders and their zero–one Lebesgue measure dichotomy under $\mathcal{L}$-pullbacks.
* `Papers.arxiv_2306_06886.volume_lurothLimsupSet_eq_zero`,
  `Papers.arxiv_2306_06886.volume_lurothLimsupSet_eq_one`,
  `Papers.arxiv_2306_06886.volume_lurothLimsupSet_dichotomy`: the Jager–de Vroedt Borel–Bernstein
  theorem for $\mathcal{E}(\Psi)$ for any positive threshold function $\Psi : \mathbb{N} \to
  (0, \infty)$.

## Source correspondence

* Section 1 (`\label{TEO:BB:L}`, lines 67–85): Borel–Bernstein zero–one law for Lüroth series
  (`volume_lurothLimsupSet_eq_zero`, `volume_lurothLimsupSet_eq_one`,
  `volume_lurothLimsupSet_dichotomy`).
* Section 3 (`\label{TEO:PhilipBC}`, lines 274–294): occupation counts and partial measure sums
  (`eventHitCount`, `measurePartialSum`), Philipp's quantitative Borel–Cantelli theorem
  (`philipp_borel_cantelli`, `philipp_borel_cantelli_forall_lag`,
  `philipp_borel_cantelli_add_one`), and full-measure limsup corollary
  (`measure_limsup_eq_one_of_philipp`).
* Section 3 (`\label{LEMMA:BHKW:3.1}`, lines 296–342): unions of level-$k$ cylinders
  (`IsLevelCylinderUnion`) and the zero–one Lebesgue measure law for $\limsup \mathcal{L}^{-n} A_n$
  (`volume_limsup_preimage_lurothMap_eq_zero`, `volume_limsup_preimage_lurothMap_eq_one`,
  `volume_limsup_preimage_lurothMap_pred_eq_zero`, `volume_limsup_preimage_lurothMap_pred_eq_one`).

## Formalization Notes

* In Section 3 (`\label{TEO:PhilipBC}`, lines 274–294), the statement omits the divergence
  hypothesis $\sum_{n=1}^{\infty} \mu(E_n) = \infty$ (or an additive $+1$ error floor, as in
  Philipp 1967, Theorem 3): when $\varphi(N) = \sum_{n=1}^N \mu(E_n) = 1$ for all $N \ge 2$,
  $\log \varphi(N) = 0$ makes $\sqrt{\varphi(N)} \log^{3/2 + \varepsilon} \varphi(N) = 0$, whereas
  independent events $E_1 = (0, 1/2]$ and $E_2 = (0, 1/4] \cup (1/2, 3/4]$ on $((0, 1], \lambda)$
  satisfy $|A(N, t) - 1| = 1$ on $(0, 1/4] \cup (3/4, 1]$ of measure $1/2$
  (`not_philipp_borel_cantelli_without_divergence`). Both the divergent-series repair
  (`philipp_borel_cantelli`) and the unconditional $+1$ repair (`philipp_borel_cantelli_add_one`)
  are proved here.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2306_06886

/-! ### 1. Occupation Counts, Partial Measure Sums, and Philipp's Quantitative Borel–Cantelli -/

private lemma map_succ_range_eq_Icc (N : ℕ) :
    (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩ = Finset.Icc 1 N := by
  ext n
  simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk, Finset.mem_Icc]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨n - 1, by omega, by omega⟩⟩

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ k ∈ Finset.range N, f (k + 1) := by
  rw [← map_succ_range_eq_Icc, Finset.sum_map]; rfl

/-- The $1$-indexed event occupation count
$A(N, x) = \#\{n \in \{1, \dots, N\} \mid x \in E_n\}$. -/
noncomputable def eventHitCount {X : Type*} (E : ℕ → Set X) (N : ℕ) (x : X) : ℕ := by
  classical exact ((Finset.Icc 1 N).filter (fun n ↦ x ∈ E n)).card

/-- Explicit filter-cardinality formula for `eventHitCount`. -/
theorem eventHitCount_def {X : Type*} (E : ℕ → Set X) (N : ℕ) (x : X)
    [DecidablePred (fun n ↦ x ∈ E n)] :
    eventHitCount E N x = ((Finset.Icc 1 N).filter (fun n ↦ x ∈ E n)).card := by
  unfold eventHitCount
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Real-valued indicator-sum representation of `eventHitCount`. -/
theorem eventHitCount_coe_eq_sum_indicator {X : Type*} (E : ℕ → Set X) (N : ℕ) (x : X) :
    (eventHitCount E N x : ℝ) = ∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : X → ℝ) x := by
  classical
  rw [eventHitCount_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : x ∈ E n <;> simp [h]

/-- Natural-number indicator-sum representation of `eventHitCount`. -/
theorem eventHitCount_eq_sum_indicator {X : Type*} (E : ℕ → Set X) (N : ℕ) (x : X) :
    eventHitCount E N x = ∑ n ∈ Finset.Icc 1 N, (E n).indicator (1 : X → ℕ) x := by
  classical
  rw [eventHitCount_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : x ∈ E n <;> simp [h]

@[simp, grind =]
theorem eventHitCount_zero {X : Type*} (E : ℕ → Set X) (x : X) :
    eventHitCount E 0 x = 0 := by
  rw [eventHitCount_eq_sum_indicator]; simp

/-- Stepwise recurrence for `eventHitCount` at $N + 1$. -/
theorem eventHitCount_succ {X : Type*} (E : ℕ → Set X) (N : ℕ) (x : X) :
    eventHitCount E (N + 1) x = eventHitCount E N x + (E (N + 1)).indicator (1 : X → ℕ) x := by
  rw [eventHitCount_eq_sum_indicator, eventHitCount_eq_sum_indicator, sum_Icc_one_eq_sum_range,
    sum_Icc_one_eq_sum_range, Finset.sum_range_succ]

/-- Stepwise real-valued recurrence for `eventHitCount` at $N + 1$. -/
theorem eventHitCount_succ_coe {X : Type*} (E : ℕ → Set X) (N : ℕ) (x : X) :
    (eventHitCount E (N + 1) x : ℝ) =
      (eventHitCount E N x : ℝ) + (E (N + 1)).indicator (1 : X → ℝ) x := by
  rw [eventHitCount_coe_eq_sum_indicator, eventHitCount_coe_eq_sum_indicator,
    sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range, Finset.sum_range_succ]

/-- For every sample point $x$, $N \mapsto A(N, x)$ is monotone. -/
theorem monotone_eventHitCount {X : Type*} (E : ℕ → Set X) (x : X) :
    Monotone (fun N ↦ eventHitCount E N x) :=
  monotone_nat_of_le_succ fun N ↦ by rw [eventHitCount_succ]; exact Nat.le_add_right _ _

/-- Cumulative real measure $\varphi(N) = \sum_{n=1}^N \mu(E_n)$. -/
noncomputable def measurePartialSum {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (E : ℕ → Set X) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, μ.real (E n)

theorem measurePartialSum_def {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (E : ℕ → Set X) (N : ℕ) :
    measurePartialSum μ E N = ∑ n ∈ Finset.Icc 1 N, μ.real (E n) := by rfl

@[simp, grind =]
theorem measurePartialSum_zero {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (E : ℕ → Set X) : measurePartialSum μ E 0 = 0 := by
  simp [measurePartialSum_def]

/-- Stepwise recurrence $\varphi(N + 1) = \varphi(N) + \mu(E_{N+1})$. -/
theorem measurePartialSum_succ {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (E : ℕ → Set X) (N : ℕ) :
    measurePartialSum μ E (N + 1) = measurePartialSum μ E N + μ.real (E (N + 1)) := by
  rw [measurePartialSum_def, measurePartialSum_def, sum_Icc_one_eq_sum_range,
    sum_Icc_one_eq_sum_range, Finset.sum_range_succ]

/-- Cumulative partial measure sums are non-negative. -/
theorem measurePartialSum_nonneg {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (E : ℕ → Set X) (N : ℕ) : 0 ≤ measurePartialSum μ E N :=
  Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg

/-- The sequence $N \mapsto \varphi(N)$ is monotone. -/
theorem monotone_measurePartialSum {X : Type*} [MeasurableSpace X] (μ : MeasureTheory.Measure X)
    (E : ℕ → Set X) : Monotone (measurePartialSum μ E) :=
  monotone_nat_of_le_succ fun N ↦ by
    rw [measurePartialSum_succ]
    exact le_add_of_nonneg_right MeasureTheory.measureReal_nonneg

section PhilippMachinery

variable {X : Type*} [MeasurableSpace X]

private lemma tendsto_measurePartialSum_atTop {μ : MeasureTheory.Measure X} {E : ℕ → Set X}
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (E (n + 1)))) :
    Filter.Tendsto (measurePartialSum μ E) Filter.atTop Filter.atTop := by
  have hφ_eq : measurePartialSum μ E = fun N : ℕ ↦ ∑ j ∈ Finset.range N, μ.real (E (j + 1)) :=
    funext fun N ↦ sum_Icc_one_eq_sum_range N (fun n ↦ μ.real (E n))
  rw [hφ_eq]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
    fun _ ↦ MeasureTheory.measureReal_nonneg).1 hdiv

private noncomputable def centeredBlockSum (μ : MeasureTheory.Measure X) (E : ℕ → Set X)
    (M N : ℕ) (t : X) : ℝ :=
  ∑ n ∈ Finset.Ico (M + 1) (N + 1), ((E n).indicator (1 : X → ℝ) t - μ.real (E n))

private lemma centeredBlockSum_self (μ : MeasureTheory.Measure X) (E : ℕ → Set X) (M : ℕ) (t : X) :
    centeredBlockSum μ E M M t = 0 := by
  simp [centeredBlockSum]

private lemma centeredBlockSum_zero_left (μ : MeasureTheory.Measure X) (E : ℕ → Set X) (N : ℕ)
    (t : X) :
    centeredBlockSum μ E 0 N t = (eventHitCount E N t : ℝ) - measurePartialSum μ E N := by
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext n; simp
  rw [centeredBlockSum, zero_add, hIco, Finset.sum_sub_distrib,
    ← eventHitCount_coe_eq_sum_indicator, ← measurePartialSum_def]

private lemma centeredBlockSum_add_consecutive (μ : MeasureTheory.Measure X) (E : ℕ → Set X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (t : X) :
    centeredBlockSum μ E a c t = centeredBlockSum μ E a b t + centeredBlockSum μ E b c t := by
  simp only [centeredBlockSum]
  exact (Finset.sum_Ico_consecutive _ (Nat.add_le_add_right hab 1)
    (Nat.add_le_add_right hbc 1)).symm

private lemma measurePartialSum_sub_eq_sum_Ico (μ : MeasureTheory.Measure X) (E : ℕ → Set X)
    {M N : ℕ} (hMN : M ≤ N) :
    measurePartialSum μ E N - measurePartialSum μ E M =
      ∑ n ∈ Finset.Ico (M + 1) (N + 1), μ.real (E n) := by
  have h1 : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by ext n; simp
  have h2 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by ext n; simp
  rw [measurePartialSum_def, measurePartialSum_def, h1, h2]
  have hcon := Finset.sum_Ico_consecutive (fun n ↦ μ.real (E n)) (Nat.le_add_left 1 M)
    (Nat.add_le_add_right hMN 1)
  linarith

private lemma measurable_centeredBlockSum (μ : MeasureTheory.Measure X) {E : ℕ → Set X}
    (hE : ∀ n ≥ 1, MeasurableSet (E n)) (M N : ℕ) :
    Measurable (centeredBlockSum μ E M N) := by
  unfold centeredBlockSum
  refine Finset.measurable_sum _ fun n hn ↦ ?_
  have hn1 : 1 ≤ n := by have := (Finset.mem_Ico.1 hn).1; omega
  exact (measurable_const.indicator (hE n hn1)).sub measurable_const

private lemma abs_centeredBlockSum_le (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] (E : ℕ → Set X) (M N : ℕ) (t : X) :
    |centeredBlockSum μ E M N t| ≤ (N + 1 : ℝ) := by
  unfold centeredBlockSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Ico (M + 1) (N + 1),
      |(E n).indicator (1 : X → ℝ) t - μ.real (E n)| ≤ 1 := fun n _ ↦ by
    have hμ0 : 0 ≤ μ.real (E n) := MeasureTheory.measureReal_nonneg
    have hμ1 : μ.real (E n) ≤ 1 := MeasureTheory.measureReal_le_one
    by_cases ht : t ∈ E n
    · rw [Set.indicator_of_mem ht, Pi.one_apply, abs_le]; constructor <;> linarith
    · rw [Set.indicator_of_notMem ht, zero_sub, abs_neg, abs_of_nonneg hμ0]; exact hμ1
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  exact_mod_cast (Nat.sub_le (N + 1) (M + 1))

private lemma sum_filter_lt_le_tsum {C : ℕ → ℝ} (hC_nn : ∀ j ≥ 1, 0 ≤ C j)
    (hC_sum : Summable (fun j : ℕ ↦ C (j + 1))) (I : Finset ℕ) (hI : ∀ n ∈ I, 1 ≤ n) (m : ℕ) :
    (∑ n ∈ I, if n < m then C (m - n) else 0) ≤ ∑' j : ℕ, C (j + 1) := by
  rw [← Finset.sum_filter]
  let g : ℕ → ℕ := fun n ↦ m - 1 - n
  have hg_inj : Set.InjOn g (I.filter (· < m) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
    dsimp [g] at hab; omega
  have hg_eq : ∑ n ∈ I.filter (· < m), C (m - n) =
      ∑ j ∈ (I.filter (· < m)).image g, C (j + 1) := by
    rw [Finset.sum_image hg_inj]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_filter] at hn
    have hn1 := hI n hn.1
    congr 1; dsimp [g]; omega
  rw [hg_eq]
  exact hC_sum.sum_le_tsum _ fun j _ ↦ hC_nn (j + 1) (Nat.succ_pos j)

private lemma integral_sq_centeredBlockSum_le {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set X} (hE : ∀ n ≥ 1, MeasurableSet (E n))
    {C : ℕ → ℝ} (hC_nn : ∀ j ≥ 1, 0 ≤ C j) (hC_sum : Summable (fun j : ℕ ↦ C (j + 1)))
    (hcorr : ∀ n m : ℕ, 1 ≤ n → n < m →
      μ.real (E n ∩ E m) ≤ μ.real (E n) * μ.real (E m) + μ.real (E m) * C (m - n))
    {M N : ℕ} (hMN : M ≤ N) :
    ∫ t, (centeredBlockSum μ E M N t) ^ 2 ∂μ ≤
      (1 + 2 * ∑' j : ℕ, C (j + 1)) *
        (measurePartialSum μ E N - measurePartialSum μ E M) := by
  let I : Finset ℕ := Finset.Ico (M + 1) (N + 1)
  have hI1 : ∀ n ∈ I, 1 ≤ n := fun n hn ↦ by have := (Finset.mem_Ico.1 hn).1; omega
  have hI_meas : ∀ n ∈ I, MeasurableSet (E n) := fun n hn ↦ hE n (hI1 n hn)
  set μI : ℝ := ∑ n ∈ I, μ.real (E n)
  let Y : X → ℝ := fun t ↦ ∑ n ∈ I, (E n).indicator (1 : X → ℝ) t
  have hS_eq : (fun t ↦ (centeredBlockSum μ E M N t) ^ 2) =
      fun t ↦ (Y t ^ 2 - 2 * μI * Y t) + μI ^ 2 := by
    ext t
    have hsub : centeredBlockSum μ E M N t = Y t - μI := by
      simp [centeredBlockSum, I, Y, μI, Finset.sum_sub_distrib]
    rw [hsub]; ring
  have hintY2 : MeasureTheory.Integrable (fun t ↦ Y t ^ 2) μ :=
    ProbabilityTheory.integrable_sq_sum_indicator_one μ I E hI_meas
  have hintY : MeasureTheory.Integrable (fun t ↦ 2 * μI * Y t) μ :=
    (ProbabilityTheory.integrable_sum_indicator_one μ I E hI_meas).const_mul (2 * μI)
  have hintDiff : MeasureTheory.Integrable (fun t ↦ Y t ^ 2 - 2 * μI * Y t) μ :=
    hintY2.sub hintY
  rw [hS_eq, MeasureTheory.integral_add hintDiff (MeasureTheory.integrable_const (μI ^ 2)),
    MeasureTheory.integral_sub hintY2 hintY, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
    ProbabilityTheory.integral_sq_sum_indicator_one μ I E hI_meas,
    ProbabilityTheory.integral_sum_indicator_one μ I E hI_meas]
  have hcov : (∑ i ∈ I, ∑ j ∈ I, μ.real (E i ∩ E j) - 2 * μI * μI + μI ^ 2) =
      ∑ n ∈ I, ∑ m ∈ I, (μ.real (E n ∩ E m) - μ.real (E n) * μ.real (E m)) := by
    have hsq : μI ^ 2 = ∑ n ∈ I, ∑ m ∈ I, μ.real (E n) * μ.real (E m) := by
      dsimp [μI]; rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.mul_sum _ _ _
    rw [show ∑ i ∈ I, ∑ j ∈ I, μ.real (E i ∩ E j) - 2 * μI * μI + μI ^ 2 =
        (∑ n ∈ I, ∑ m ∈ I, μ.real (E n ∩ E m)) - μI ^ 2 by ring, hsq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_sub_distrib _ _).symm
  rw [hcov, measurePartialSum_sub_eq_sum_Ico μ E hMN]
  have hp : ∀ n ∈ I, ∀ m ∈ I,
      μ.real (E n ∩ E m) - μ.real (E n) * μ.real (E m) ≤
        (if n = m then μ.real (E n) else 0) +
          (if n < m then μ.real (E m) * C (m - n) else 0) +
          (if m < n then μ.real (E n) * C (n - m) else 0) := by
    intro n hn m hm
    rcases lt_trichotomy n m with hlt | rfl | hgt
    · have hne : n ≠ m := hlt.ne
      have hng : ¬ m < n := not_lt.2 hlt.le
      rw [ite_eq_right hne, ite_eq_left hlt, ite_eq_right hng, zero_add, add_zero]
      linarith [hcorr n m (hI1 n hn) hlt]
    · simp only [↓reduceIte, lt_self_iff_false, add_zero, Set.inter_self]
      nlinarith [sq_nonneg (μ.real (E n))]
    · have hne : n ≠ m := hgt.ne'
      have hnl : ¬ n < m := not_lt.2 hgt.le
      rw [ite_eq_right hne, ite_eq_right hnl, ite_eq_left hgt, zero_add, zero_add,
        Set.inter_comm, mul_comm (μ.real (E n))]
      linarith [hcorr m n (hI1 m hm) hgt]
  have hsum_le :
      (∑ n ∈ I, ∑ m ∈ I, (μ.real (E n ∩ E m) - μ.real (E n) * μ.real (E m))) ≤
        (∑ n ∈ I, ∑ m ∈ I, if n = m then μ.real (E n) else 0) +
          (∑ n ∈ I, ∑ m ∈ I, if n < m then μ.real (E m) * C (m - n) else 0) +
          (∑ n ∈ I, ∑ m ∈ I, if m < n then μ.real (E n) * C (n - m) else 0) := by
    refine (Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun m hm ↦ hp n hn m hm).trans_eq ?_
    simp only [Finset.sum_add_distrib]
  have hdiag : (∑ n ∈ I, ∑ m ∈ I, if n = m then μ.real (E n) else 0) = μI := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp [hn]
  have hsymm : (∑ n ∈ I, ∑ m ∈ I, if m < n then μ.real (E n) * C (n - m) else 0) =
      ∑ n ∈ I, ∑ m ∈ I, if n < m then μ.real (E m) * C (m - n) else 0 := Finset.sum_comm
  have hoff : (∑ n ∈ I, ∑ m ∈ I, if n < m then μ.real (E m) * C (m - n) else 0) ≤
      μI * ∑' j : ℕ, C (j + 1) := by
    rw [Finset.sum_comm]
    calc
      (∑ m ∈ I, ∑ n ∈ I, if n < m then μ.real (E m) * C (m - n) else 0)
        = ∑ m ∈ I, μ.real (E m) * ∑ n ∈ I, if n < m then C (m - n) else 0 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
      _ ≤ ∑ m ∈ I, μ.real (E m) * ∑' j : ℕ, C (j + 1) := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (sum_filter_lt_le_tsum hC_nn hC_sum I hI1 m) MeasureTheory.measureReal_nonneg
      _ = μI * ∑' j : ℕ, C (j + 1) := by rw [← Finset.sum_mul]
  linarith

private noncomputable def dyadicDom (μ : MeasureTheory.Measure X) (E : ℕ → Set X) :
    ℕ → (ℕ → ℕ) → X → ℝ
  | 0, _, _ => 0
  | d + 1, m, t =>
    max (dyadicDom μ E d m t)
      (|centeredBlockSum μ E (m 0) (m (2 ^ d)) t| + dyadicDom μ E d (fun i ↦ m (2 ^ d + i)) t)

private lemma dyadicDom_nonneg (μ : MeasureTheory.Measure X) (E : ℕ → Set X) :
    ∀ (d : ℕ) (m : ℕ → ℕ) (t : X), 0 ≤ dyadicDom μ E d m t
  | 0, _, _ => le_rfl
  | d + 1, m, t => le_trans (dyadicDom_nonneg μ E d m t) (le_max_left _ _)

private lemma abs_centeredBlockSum_le_dyadicDom (μ : MeasureTheory.Measure X) (E : ℕ → Set X) :
    ∀ (d : ℕ) {m : ℕ → ℕ}, Monotone m → ∀ {j : ℕ}, j < 2 ^ d → ∀ t : X,
      |centeredBlockSum μ E (m 0) (m j) t| ≤ dyadicDom μ E d m t
  | 0, m, _, j, hj, t => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [dyadicDom, centeredBlockSum_self]
  | d + 1, m, hm, j, hj, t => by
    by_cases hlt : j < 2 ^ d
    · exact (abs_centeredBlockSum_le_dyadicDom μ E d hm hlt t).trans (le_max_left _ _)
    · push Not at hlt
      let j' : ℕ := j - 2 ^ d
      have hj_eq : j = 2 ^ d + j' := by omega
      have hj'_lt : j' < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        omega
      have hm' : Monotone (fun i ↦ m (2 ^ d + i)) := fun a b hab ↦ hm (by omega)
      have hsplit := centeredBlockSum_add_consecutive μ E
        (hm (Nat.zero_le (2 ^ d))) (hm (Nat.le_add_right (2 ^ d) j')) t
      rw [hj_eq, hsplit]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add_right
        (abs_centeredBlockSum_le_dyadicDom μ E d hm' hj'_lt t) _).trans ?_
      exact le_max_right _ _

private lemma measurable_dyadicDom (μ : MeasureTheory.Measure X) {E : ℕ → Set X}
    (hE : ∀ n ≥ 1, MeasurableSet (E n)) :
    ∀ (d : ℕ) (m : ℕ → ℕ), Measurable (dyadicDom μ E d m)
  | 0, _ => measurable_const
  | d + 1, m =>
    (measurable_dyadicDom μ hE d m).max
      ((continuous_abs.measurable.comp (measurable_centeredBlockSum μ hE (m 0) (m (2 ^ d)))).add
        (measurable_dyadicDom μ hE d (fun i ↦ m (2 ^ d + i))))

private lemma exists_bound_dyadicDom (μ : MeasureTheory.Measure X)
    [MeasureTheory.IsProbabilityMeasure μ] (E : ℕ → Set X) :
    ∀ (d : ℕ) (m : ℕ → ℕ), ∃ B : ℝ, ∀ t : X, |dyadicDom μ E d m t| ≤ B
  | 0, _ => ⟨0, fun _ ↦ by simp [dyadicDom]⟩
  | d + 1, m => by
    obtain ⟨B₁, hB₁⟩ := exists_bound_dyadicDom μ E d m
    obtain ⟨B₂, hB₂⟩ := exists_bound_dyadicDom μ E d (fun i ↦ m (2 ^ d + i))
    refine ⟨max B₁ ((m (2 ^ d) + 1 : ℝ) + B₂), fun t ↦ ?_⟩
    rw [abs_of_nonneg (dyadicDom_nonneg μ E (d + 1) m t)]
    change max (dyadicDom μ E d m t)
        (|centeredBlockSum μ E (m 0) (m (2 ^ d)) t| +
          dyadicDom μ E d (fun i ↦ m (2 ^ d + i)) t) ≤ _
    refine max_le ((le_abs_self _).trans ((hB₁ t).trans (le_max_left _ _))) ?_
    refine (add_le_add (abs_centeredBlockSum_le μ E (m 0) (m (2 ^ d)) t)
      ((le_abs_self _).trans (hB₂ t))).trans (le_max_right _ _)

private lemma integrable_sq_dyadicDom {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set X}
    (hE : ∀ n ≥ 1, MeasurableSet (E n)) (d : ℕ) (m : ℕ → ℕ) :
    MeasureTheory.Integrable (fun t ↦ (dyadicDom μ E d m t) ^ 2) μ := by
  obtain ⟨B, hB⟩ := exists_bound_dyadicDom μ E d m
  refine MeasureTheory.Integrable.of_bound
    ((measurable_dyadicDom μ hE d m).pow_const 2).aestronglyMeasurable (B ^ 2)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB t) 2

private lemma integrable_sq_centeredBlockSum {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set X}
    (hE : ∀ n ≥ 1, MeasurableSet (E n)) (M N : ℕ) :
    MeasureTheory.Integrable (fun t ↦ (centeredBlockSum μ E M N t) ^ 2) μ := by
  refine MeasureTheory.Integrable.of_bound
    ((measurable_centeredBlockSum μ hE M N).pow_const 2).aestronglyMeasurable ((N + 1 : ℝ) ^ 2)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_centeredBlockSum_le μ E M N t) 2

private lemma rademacher_menshov_dyadicDom {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set X} (hE : ∀ n ≥ 1, MeasurableSet (E n))
    {C : ℕ → ℝ} (hC_nn : ∀ j ≥ 1, 0 ≤ C j) (hC_sum : Summable (fun j : ℕ ↦ C (j + 1)))
    (hcorr : ∀ n m : ℕ, 1 ≤ n → n < m →
      μ.real (E n ∩ E m) ≤ μ.real (E n) * μ.real (E m) + μ.real (E m) * C (m - n)) :
    ∀ (d : ℕ) {m : ℕ → ℕ}, Monotone m →
      ∫ t, (dyadicDom μ E d m t) ^ 2 ∂μ ≤
        (d : ℝ) ^ 2 * (1 + 2 * ∑' j : ℕ, C (j + 1)) *
          (measurePartialSum μ E (m (2 ^ d)) - measurePartialSum μ E (m 0))
  | 0, m, _ => by simp [dyadicDom]
  | 1, m, hm => by
    have hfun : (fun t ↦ (dyadicDom μ E 1 m t) ^ 2) =
        fun t ↦ (centeredBlockSum μ E (m 0) (m 1) t) ^ 2 := by
      ext t; simp [dyadicDom]
    rw [hfun, pow_one]
    have hK0 : 0 ≤ 1 + 2 * ∑' j : ℕ, C (j + 1) :=
      add_nonneg zero_le_one
        (mul_nonneg zero_le_two (tsum_nonneg fun j ↦ hC_nn (j + 1) (Nat.succ_pos j)))
    have hφ_le : measurePartialSum μ E (m 1) ≤ measurePartialSum μ E (m 2) :=
      monotone_measurePartialSum μ E (hm (by omega))
    refine (integral_sq_centeredBlockSum_le hE hC_nn hC_sum hcorr (hm (Nat.zero_le 1))).trans ?_
    push_cast
    rw [one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) hK0
  | d + 2, m, hm => by
    let k : ℕ := d + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp [k]; positivity
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    let m' : ℕ → ℕ := fun i ↦ m (2 ^ k + i)
    have hm' : Monotone m' := fun a b hab ↦ hm (by omega)
    set K₀ : ℝ := 1 + 2 * ∑' j : ℕ, C (j + 1)
    have hK₀ : 0 ≤ K₀ := add_nonneg zero_le_one
      (mul_nonneg zero_le_two (tsum_nonneg fun j ↦ hC_nn (j + 1) (Nat.succ_pos j)))
    have hp : ∀ t : X, (dyadicDom μ E (k + 1) m t) ^ 2 ≤
        (dyadicDom μ E k m t) ^ 2 + ((k : ℝ) + 1) * (centeredBlockSum μ E (m 0) (m (2 ^ k)) t) ^ 2 +
          (((k : ℝ) + 1) / (k : ℝ)) * (dyadicDom μ E k m' t) ^ 2 := fun t ↦ by
      set a := dyadicDom μ E k m t
      set b := |centeredBlockSum μ E (m 0) (m (2 ^ k)) t|
      set c := dyadicDom μ E k m' t
      have hmax : (max a (b + c)) ^ 2 ≤ a ^ 2 + (b + c) ^ 2 := by
        rcases le_total a (b + c) with h | h
        · rw [max_eq_right h]; linarith [sq_nonneg a]
        · rw [max_eq_left h]; linarith [sq_nonneg (b + c)]
      have hbc : (b + c) ^ 2 ≤ ((k : ℝ) + 1) * b ^ 2 + (((k : ℝ) + 1) / (k : ℝ)) * c ^ 2 := by
        refine (mul_le_mul_iff_of_pos_right hk_pos).1 ?_
        have h1 : (((k : ℝ) + 1) * b ^ 2 + (((k : ℝ) + 1) / (k : ℝ)) * c ^ 2) * (k : ℝ) -
            (b + c) ^ 2 * (k : ℝ) = ((k : ℝ) * b - c) ^ 2 := by field_simp [hk_ne]; ring
        linarith [sq_nonneg ((k : ℝ) * b - c)]
      rw [sq_abs] at hbc
      change (max a (b + c)) ^ 2 ≤ _
      linarith
    have hint1 := integrable_sq_dyadicDom (μ := μ) hE k m
    have hint2 := (integrable_sq_centeredBlockSum (μ := μ) hE (m 0) (m (2 ^ k))).const_mul
      ((k : ℝ) + 1)
    have hint12 : MeasureTheory.Integrable
        (fun t ↦ (dyadicDom μ E k m t) ^ 2 +
          ((k : ℝ) + 1) * (centeredBlockSum μ E (m 0) (m (2 ^ k)) t) ^ 2) μ := hint1.add hint2
    have hint3 := (integrable_sq_dyadicDom (μ := μ) hE k m').const_mul (((k : ℝ) + 1) / (k : ℝ))
    have hint_le : (∫ t, (dyadicDom μ E (k + 1) m t) ^ 2 ∂μ) ≤
        ∫ t, ((dyadicDom μ E k m t) ^ 2 +
          ((k : ℝ) + 1) * (centeredBlockSum μ E (m 0) (m (2 ^ k)) t) ^ 2) +
          (((k : ℝ) + 1) / (k : ℝ)) * (dyadicDom μ E k m' t) ^ 2 ∂μ :=
      MeasureTheory.integral_mono (integrable_sq_dyadicDom (μ := μ) hE (k + 1) m)
        (hint12.add hint3) hp
    rw [MeasureTheory.integral_add hint12 hint3, MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hint_le
    have ih1 := rademacher_menshov_dyadicDom hE hC_nn hC_sum hcorr k hm
    have ih2 := rademacher_menshov_dyadicDom hE hC_nn hC_sum hcorr k hm'
    have hS := integral_sq_centeredBlockSum_le hE hC_nn hC_sum hcorr (hm (Nat.zero_le (2 ^ k)))
    set Δ₁ := measurePartialSum μ E (m (2 ^ k)) - measurePartialSum μ E (m 0)
    have hΔ₂_eq : measurePartialSum μ E (m' (2 ^ k)) - measurePartialSum μ E (m' 0) =
        measurePartialSum μ E (m (2 ^ (k + 1))) - measurePartialSum μ E (m (2 ^ k)) := by
      dsimp [m']; rw [Nat.add_zero, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by ring]
    set Δ₂ := measurePartialSum μ E (m (2 ^ (k + 1))) - measurePartialSum μ E (m (2 ^ k))
    have hΔ₁_nn : 0 ≤ Δ₁ := sub_nonneg.2 (monotone_measurePartialSum μ E (hm (Nat.zero_le _)))
    have hΔ₂_nn : 0 ≤ Δ₂ := sub_nonneg.2
      (monotone_measurePartialSum μ E (hm (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))))
    have h2 : ((k : ℝ) + 1) * (∫ t, (centeredBlockSum μ E (m 0) (m (2 ^ k)) t) ^ 2 ∂μ) ≤
        ((k : ℝ) + 1) * (K₀ * Δ₁) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    have h3 : (((k : ℝ) + 1) / (k : ℝ)) * (∫ t, (dyadicDom μ E k m' t) ^ 2 ∂μ) ≤
        ((k : ℝ) + 1) * (k : ℝ) * K₀ * Δ₂ := by
      have hmul : (((k : ℝ) + 1) / (k : ℝ)) * (∫ t, (dyadicDom μ E k m' t) ^ 2 ∂μ) ≤
          (((k : ℝ) + 1) / (k : ℝ)) * ((k : ℝ) ^ 2 * K₀ * Δ₂) := by
        rw [← hΔ₂_eq]; exact mul_le_mul_of_nonneg_left ih2 (by positivity)
      exact hmul.trans_eq (by field_simp [hk_ne])
    have hsum_rhs := hint_le.trans (add_le_add (add_le_add ih1 h2) h3)
    have hsum_Δ : measurePartialSum μ E (m (2 ^ (k + 1))) - measurePartialSum μ E (m 0) =
        Δ₁ + Δ₂ := by dsimp [Δ₁, Δ₂]; ring
    change ∫ t, (dyadicDom μ E (k + 1) m t) ^ 2 ∂μ ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 * K₀ *
        (measurePartialSum μ E (m (2 ^ (k + 1))) - measurePartialSum μ E (m 0))
    refine hsum_rhs.trans ?_
    rw [hsum_Δ]
    have hdiff_nn : 0 ≤ ((k : ℝ) * Δ₁ + ((k : ℝ) + 1) * Δ₂) * K₀ := by positivity
    exact sub_nonneg.1 (by convert hdiff_nn using 1; dsimp [K₀, k]; push_cast; ring)

private lemma upgrade_fixed_lag {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ]
    {E : ℕ → Set X} {C : ℕ → ℝ} (k : ℕ)
    (hC_nn : ∀ j ≥ 1, 0 ≤ C j) (hC_sum : Summable (fun j : ℕ ↦ C (j + 1)))
    (hcorr : ∀ n m : ℕ, 1 ≤ n → n + k < m →
      μ.real (E n ∩ E m) ≤ μ.real (E n) * μ.real (E m) + μ.real (E m) * C (m - n)) :
    ∃ C' : ℕ → ℝ, (∀ j ≥ 1, 0 ≤ C' j) ∧ Summable (fun j : ℕ ↦ C' (j + 1)) ∧
      ∀ n m : ℕ, 1 ≤ n → n < m →
        μ.real (E n ∩ E m) ≤ μ.real (E n) * μ.real (E m) + μ.real (E m) * C' (m - n) := by
  let C' : ℕ → ℝ := fun j ↦ if j ≤ k then 1 else C j
  refine ⟨C', fun j hj ↦ ?_, ?_, fun n m hn hnm ↦ ?_⟩
  · dsimp [C']
    split_ifs
    · exact zero_le_one
    · exact hC_nn j hj
  · rw [← summable_nat_add_iff k]
    refine ((summable_nat_add_iff k).2 hC_sum).congr fun j ↦ ?_
    dsimp [C']
    have hgt : ¬ j + k + 1 ≤ k := by omega
    rw [ite_eq_right hgt]
  · dsimp [C']
    by_cases hle : m - n ≤ k
    · rw [ite_eq_left hle, mul_one]
      have hinter : μ.real (E n ∩ E m) ≤ μ.real (E m) :=
        MeasureTheory.measureReal_mono Set.inter_subset_right (MeasureTheory.measure_ne_top μ _)
      have hprod : 0 ≤ μ.real (E n) * μ.real (E m) :=
        mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg
      linarith
    · rw [ite_eq_right hle]
      exact hcorr n m hn (by omega)

end PhilippMachinery

/-- Philipp's quantitative Borel–Cantelli lemma under a fixed correlation lag $k$ and divergent
measure sum $\sum_{n=1}^{\infty} \mu(E_n) = \infty$. -/
theorem philipp_borel_cantelli {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set X} {C : ℕ → ℝ} (k : ℕ)
    (hE : ∀ n ≥ 1, MeasurableSet (E n))
    (hC_nn : ∀ j ≥ 1, 0 ≤ C j)
    (hC_sum : Summable (fun j : ℕ ↦ C (j + 1)))
    (hcorr : ∀ n m : ℕ, 1 ≤ n → n + k < m →
      μ.real (E n ∩ E m) ≤ μ.real (E n) * μ.real (E m) + μ.real (E m) * C (m - n))
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (E (n + 1)))) :
    ∀ᵐ t ∂μ, ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ ↦ (eventHitCount E N t : ℝ) - measurePartialSum μ E N)
        (fun N : ℕ ↦ Real.sqrt (measurePartialSum μ E N) *
          (Real.log (measurePartialSum μ E N)) ^ ((3 : ℝ) / 2 + ε)) := by
  classical
  obtain ⟨C', hC'_nn, hC'_sum, hcorr'⟩ := upgrade_fixed_lag k hC_nn hC_sum hcorr
  let φ : ℕ → ℝ := measurePartialSum μ E
  have hφ0 : φ 0 = 0 := measurePartialSum_zero μ E
  have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := tendsto_measurePartialSum_atTop hdiv
  have hex : ∀ r : ℕ, ∃ N : ℕ, (r : ℝ) ≤ φ N :=
    fun r ↦ (hφ_top.eventually_ge_atTop (r : ℝ)).exists
  let ν : ℕ → ℕ := fun r ↦ Nat.find (hex r)
  have hν_ge : ∀ r : ℕ, (r : ℝ) ≤ φ (ν r) := fun r ↦ Nat.find_spec (hex r)
  have hν_mono : Monotone ν := fun r₁ r₂ hr ↦
    Nat.find_min' (hex r₁) ((Nat.cast_le.2 hr).trans (hν_ge r₂))
  have hν_zero : ν 0 = 0 := by
    rw [← Nat.le_zero]; exact Nat.find_min' (hex 0) (by simp [φ])
  have hφ_step : ∀ N : ℕ, φ (N + 1) ≤ φ N + 1 := fun N ↦ by
    dsimp [φ]; rw [measurePartialSum_succ]
    linarith [MeasureTheory.measureReal_le_one (μ := μ) (s := E (N + 1))]
  have hν_lt : ∀ r : ℕ, φ (ν r) < (r : ℝ) + 1 := fun r ↦ by
    rcases Nat.eq_zero_or_pos (ν r) with h0 | hpos
    · rw [h0, hφ0]; positivity
    · have hprev : φ (ν r - 1) < (r : ℝ) :=
        lt_of_not_ge (Nat.find_min (hex r) (Nat.sub_lt hpos zero_lt_one))
      have hst := hφ_step (ν r - 1)
      rw [Nat.sub_add_cancel hpos] at hst
      linarith
  have hν_le_of_le : ∀ r N : ℕ, (r : ℝ) ≤ φ N → ν r ≤ N := fun r _ h ↦ Nat.find_min' (hex r) h
  have hle_ν_of_lt : ∀ r N : ℕ, φ N < (r : ℝ) → N ≤ ν r := fun r N h ↦ by
    by_contra! hgt
    linarith [hν_ge r, monotone_measurePartialSum μ E hgt.le]
  set K₀ : ℝ := 1 + 2 * ∑' j : ℕ, C' (j + 1)
  have hK₀_pos : 0 < K₀ := by
    have hnn : 0 ≤ ∑' j : ℕ, C' (j + 1) := tsum_nonneg fun j ↦ hC'_nn (j + 1) (Nat.succ_pos j)
    dsimp [K₀]; linarith
  let Φ : X → ℕ → ℝ := fun t d ↦
    (centeredBlockSum μ E 0 (ν (2 ^ d)) t) ^ 2 +
      (dyadicDom μ E d (fun i ↦ ν (2 ^ d + i)) t) ^ 2
  have hΦ_nn : ∀ t d, 0 ≤ Φ t d := fun t d ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  let Ψ_bd : ℕ → ℝ := fun d ↦ 2 * K₀ * (2 : ℝ) ^ d * ((d : ℝ) + 1) ^ 2
  have hΦ_int : ∀ d : ℕ, MeasureTheory.Integrable (fun t ↦ ‖Φ t d‖) μ := fun d ↦ by
    have heq : (fun t ↦ ‖Φ t d‖) = fun t ↦ Φ t d :=
      funext fun t ↦ Real.norm_of_nonneg (hΦ_nn t d)
    rw [heq]
    exact (integrable_sq_centeredBlockSum hE 0 (ν (2 ^ d))).add
      (integrable_sq_dyadicDom hE d (fun i ↦ ν (2 ^ d + i)))
  have hΦ_int_le : ∀ d : ℕ, (∫ t, ‖Φ t d‖ ∂μ) ≤ Ψ_bd d := fun d ↦ by
    have heq : (fun t ↦ ‖Φ t d‖) = fun t ↦ Φ t d :=
      funext fun t ↦ Real.norm_of_nonneg (hΦ_nn t d)
    rw [heq, MeasureTheory.integral_add (integrable_sq_centeredBlockSum hE 0 (ν (2 ^ d)))
      (integrable_sq_dyadicDom hE d (fun i ↦ ν (2 ^ d + i)))]
    have h1 := integral_sq_centeredBlockSum_le hE hC'_nn hC'_sum hcorr' (Nat.zero_le (ν (2 ^ d)))
    have hm_sh : Monotone (fun i ↦ ν (2 ^ d + i)) := fun a b hab ↦ hν_mono (by omega)
    have h2 := rademacher_menshov_dyadicDom hE hC'_nn hC'_sum hcorr' d hm_sh
    have h2d_one : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hΔ1 : φ (ν (2 ^ d)) - φ 0 ≤ 2 * (2 : ℝ) ^ d := by
      have := hν_lt (2 ^ d)
      rw [hφ0, sub_zero]
      push_cast at this; linarith
    have hΔ2 : φ (ν (2 ^ d + 2 ^ d)) - φ (ν (2 ^ d)) ≤ 2 * (2 : ℝ) ^ d := by
      have hu := hν_lt (2 ^ d + 2 ^ d)
      have hl := hν_ge (2 ^ d)
      push_cast at hu hl; linarith
    have hb1 : ∫ t, (centeredBlockSum μ E 0 (ν (2 ^ d)) t) ^ 2 ∂μ ≤ K₀ * (2 * (2 : ℝ) ^ d) :=
      h1.trans (mul_le_mul_of_nonneg_left hΔ1 hK₀_pos.le)
    have hb2 : ∫ t, (dyadicDom μ E d (fun i ↦ ν (2 ^ d + i)) t) ^ 2 ∂μ ≤
        (d : ℝ) ^ 2 * K₀ * (2 * (2 : ℝ) ^ d) :=
      h2.trans (mul_le_mul_of_nonneg_left hΔ2 (mul_nonneg (sq_nonneg _) hK₀_pos.le))
    dsimp [Ψ_bd]
    have hd_pos : 0 ≤ (d : ℝ) * (2 * K₀ * (2 : ℝ) ^ d) := by positivity
    nlinarith
  let w : ℕ → ℝ := fun d ↦ (d : ℝ) + 1
  have hw_pos : ∀ d : ℕ, 0 < w d := fun d ↦ by dsimp [w]; positivity
  have hae_rat : ∀ᵐ t ∂μ, ∀ q : {q : ℚ // 0 < q}, ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ d : ℕ,
      ‖Φ t d‖ ≤ C₁ * (w d) ^ (1 + 2 * (q.1 : ℝ)) * Ψ_bd d := by
    refine eventually_countable_forall.2 fun q ↦ ?_
    have hq_pos : (0 : ℝ) < (q.1 : ℝ) := Rat.cast_pos.2 q.2
    have hsum_q : Summable (fun d : ℕ ↦ (w d) ^ (-(1 + 2 * (q.1 : ℝ)))) := by
      have hp : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + 2 * (q.1 : ℝ)))) :=
        Real.summable_nat_rpow.2 (by linarith)
      exact ((summable_nat_add_iff 1).2 hp).congr fun d ↦ by simp [w]
    exact MeasureTheory.ae_exists_forall_norm_le_of_integral_norm_le hw_pos hsum_q hΦ_int hΦ_int_le
  filter_upwards [hae_rat] with t ht ε hε
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := ht ⟨q, by exact_mod_cast hq0⟩
  have hΦ_le : ∀ d : ℕ, Φ t d ≤ (2 * K₀ * C₁) * (2 : ℝ) ^ d * ((d : ℝ) + 1) ^ (3 + 2 * ε) := by
    intro d
    have h1 := hC₁ d
    rw [Real.norm_of_nonneg (hΦ_nn t d)] at h1
    have hw1 : 1 ≤ w d := by dsimp [w]; linarith [Nat.cast_nonneg (α := ℝ) d]
    have hw_nn : 0 < w d := hw_pos d
    have hpow_eq : (w d) ^ (1 + 2 * (q : ℝ)) * (w d) ^ (2 : ℕ) = (w d) ^ (3 + 2 * (q : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hw_nn]
      congr 1; push_cast; ring
    have hpow_le : (w d) ^ (3 + 2 * (q : ℝ)) ≤ (w d) ^ (3 + 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
    calc
      Φ t d ≤ C₁ * (w d) ^ (1 + 2 * (q : ℝ)) * (2 * K₀ * (2 : ℝ) ^ d * (w d) ^ (2 : ℕ)) := h1
      _ = (2 * K₀ * C₁) * (2 : ℝ) ^ d * ((w d) ^ (1 + 2 * (q : ℝ)) * (w d) ^ (2 : ℕ)) := by ring
      _ = (2 * K₀ * C₁) * (2 : ℝ) ^ d * (w d) ^ (3 + 2 * (q : ℝ)) := by rw [hpow_eq]
      _ ≤ (2 * K₀ * C₁) * (2 : ℝ) ^ d * (w d) ^ (3 + 2 * ε) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₂ : ℝ := (4 * K₀ * C₁) * (2 / Real.log 2) ^ (3 + 2 * ε)
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hgrid : ∀ r : ℕ, 2 ≤ r →
      |centeredBlockSum μ E 0 (ν r) t| ≤
        Real.sqrt C₂ * Real.sqrt (r : ℝ) * (Real.log (r : ℝ)) ^ ((3 : ℝ) / 2 + ε) := by
    intro r hr2
    let d : ℕ := Nat.log 2 r
    have hpow_le : 2 ^ d ≤ r := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : r < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self one_lt_two r
    have hd1 : 1 ≤ d := by
      by_contra! hd0
      have hd_eq : d = 0 := by omega
      rw [hd_eq] at hlt_pow; omega
    let j : ℕ := r - 2 ^ d
    have hr_eq : r = 2 ^ d + j := by omega
    have hj_lt : j < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega
    have hm_sh : Monotone (fun i ↦ ν (2 ^ d + i)) := fun a b hab ↦ hν_mono (by omega)
    have hsplit : centeredBlockSum μ E 0 (ν r) t =
        centeredBlockSum μ E 0 (ν (2 ^ d)) t +
          centeredBlockSum μ E (ν (2 ^ d)) (ν (2 ^ d + j)) t := by
      have h0 : 0 = ν 0 := hν_zero.symm
      rw [hr_eq]
      conv_lhs => rw [h0]
      conv_rhs => arg 1; rw [h0]
      exact centeredBlockSum_add_consecutive μ E (hν_mono (Nat.zero_le _))
        (hν_mono (Nat.le_add_right _ _)) t
    have hdom := abs_centeredBlockSum_le_dyadicDom μ E d hm_sh hj_lt t
    have hsq_le : (centeredBlockSum μ E 0 (ν r) t) ^ 2 ≤ 2 * Φ t d := by
      rw [hsplit]
      set u := centeredBlockSum μ E 0 (ν (2 ^ d)) t
      set v := centeredBlockSum μ E (ν (2 ^ d)) (ν (2 ^ d + j)) t
      have hv2 : v ^ 2 ≤ (dyadicDom μ E d (fun i ↦ ν (2 ^ d + i)) t) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) hdom 2
      have huv : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
      dsimp [Φ]; linarith
    have hd_log : (d : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log (r : ℝ) := by
      have hcast_pow : (2 : ℝ) ^ d ≤ (r : ℝ) := by exact_mod_cast hpow_le
      have hlog_le : (d : ℝ) * Real.log 2 ≤ Real.log (r : ℝ) := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hcast_pow
      have hd_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hdiv := (le_div_iff₀ hlog2_pos).2 hlog_le
      calc
        (d : ℝ) + 1 ≤ 2 * (d : ℝ) := by linarith
        _ ≤ 2 * (Real.log (r : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_left hdiv zero_le_two
        _ = (2 / Real.log 2) * Real.log (r : ℝ) := by ring
    have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
    have hlogr_pos : 0 < Real.log (r : ℝ) := Real.log_pos hr_gt1
    have hrpow_log : ((d : ℝ) + 1) ^ (3 + 2 * ε) ≤
        (2 / Real.log 2) ^ (3 + 2 * ε) * (Real.log (r : ℝ)) ^ (3 + 2 * ε) := by
      rw [← Real.mul_rpow (by positivity) hlogr_pos.le]
      exact Real.rpow_le_rpow (by positivity) hd_log (by linarith)
    have hcast_pow : (2 : ℝ) ^ d ≤ (r : ℝ) := by exact_mod_cast hpow_le
    have hsq_r : (centeredBlockSum μ E 0 (ν r) t) ^ 2 ≤
        C₂ * (r : ℝ) * (Real.log (r : ℝ)) ^ (3 + 2 * ε) := by
      calc
        (centeredBlockSum μ E 0 (ν r) t) ^ 2
          ≤ 2 * ((2 * K₀ * C₁) * (2 : ℝ) ^ d * ((d : ℝ) + 1) ^ (3 + 2 * ε)) :=
            hsq_le.trans (mul_le_mul_of_nonneg_left (hΦ_le d) zero_le_two)
        _ = (4 * K₀ * C₁) * (2 : ℝ) ^ d * ((d : ℝ) + 1) ^ (3 + 2 * ε) := by ring
        _ ≤ (4 * K₀ * C₁) * (r : ℝ) *
              ((2 / Real.log 2) ^ (3 + 2 * ε) * (Real.log (r : ℝ)) ^ (3 + 2 * ε)) := by gcongr
        _ = C₂ * (r : ℝ) * (Real.log (r : ℝ)) ^ (3 + 2 * ε) := by dsimp [C₂]; ring
    have hsqrt_le := Real.sqrt_le_sqrt hsq_r
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mul_nonneg hC₂_pos.le (Nat.cast_nonneg r)),
      Real.sqrt_mul hC₂_pos.le, Real.sqrt_eq_rpow ((Real.log (r : ℝ)) ^ (3 + 2 * ε)),
      ← Real.rpow_mul hlogr_pos.le] at hsqrt_le
    have hexp_eq : (3 + 2 * ε) * (1 / 2 : ℝ) = (3 : ℝ) / 2 + ε := by ring
    rwa [hexp_eq] at hsqrt_le
  set K_fin : ℝ := Real.sqrt C₂ + Real.sqrt C₂ * Real.sqrt 2 * (2 : ℝ) ^ ((3 : ℝ) / 2 + ε) + 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨K_fin, ?_⟩
  filter_upwards [hφ_top.eventually_ge_atTop (max 4 (Real.exp 1))] with N hN
  have hφ4 : 4 ≤ φ N := (le_max_left 4 (Real.exp 1)).trans hN
  have hφe : Real.exp 1 ≤ φ N := (le_max_right 4 (Real.exp 1)).trans hN
  have hφ_pos : 0 < φ N := by linarith
  let r : ℕ := ⌊φ N⌋₊
  have hr_ge4 : 4 ≤ r := (Nat.le_floor_iff hφ_pos.le).2 (by exact_mod_cast hφ4)
  have hr_le_φ : (r : ℝ) ≤ φ N := Nat.floor_le hφ_pos.le
  have hφ_lt_r1 : φ N < ((r + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one (φ N)
  have hA_lo : (eventHitCount E (ν r) t : ℝ) ≤ (eventHitCount E N t : ℝ) := by
    exact_mod_cast monotone_eventHitCount E t (hν_le_of_le r N hr_le_φ)
  have hA_hi : (eventHitCount E N t : ℝ) ≤ (eventHitCount E (ν (r + 1)) t : ℝ) := by
    exact_mod_cast monotone_eventHitCount E t (hle_ν_of_lt (r + 1) N hφ_lt_r1)
  have hφ_νr_ge : (r : ℝ) ≤ φ (ν r) := hν_ge r
  have hφ_νr1_lt : φ (ν (r + 1)) < ((r + 1 : ℕ) : ℝ) + 1 := hν_lt (r + 1)
  have hS_N : |(eventHitCount E N t : ℝ) - φ N| ≤
      |centeredBlockSum μ E 0 (ν r) t| + |centeredBlockSum μ E 0 (ν (r + 1)) t| + 2 := by
    rw [centeredBlockSum_zero_left, centeredBlockSum_zero_left]
    have h1 := neg_abs_le ((eventHitCount E (ν r) t : ℝ) - φ (ν r))
    have h2 := le_abs_self ((eventHitCount E (ν (r + 1)) t : ℝ) - φ (ν (r + 1)))
    have h3 := abs_nonneg ((eventHitCount E (ν r) t : ℝ) - φ (ν r))
    have h4 := abs_nonneg ((eventHitCount E (ν (r + 1)) t : ℝ) - φ (ν (r + 1)))
    push_cast at hφ_lt_r1 hφ_νr1_lt
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hlog_φ_ge1 : 1 ≤ Real.log (φ N) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hφe
  have hlogr_nn : 0 ≤ Real.log (r : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  have hlogr_le : Real.log (r : ℝ) ≤ Real.log (φ N) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < r)) hr_le_φ
  have hterm1 : |centeredBlockSum μ E 0 (ν r) t| ≤
      Real.sqrt C₂ * (Real.sqrt (φ N) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε)) := by
    refine (hgrid r (by omega)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr_le_φ) (Real.sqrt_nonneg _))
      (Real.rpow_le_rpow hlogr_nn hlogr_le (by linarith)) (by positivity) (by positivity)
  have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ 2 * φ N := by
    have hr4_real : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge4
    push_cast; linarith
  have hlog_r1_le : Real.log ((r + 1 : ℕ) : ℝ) ≤ 2 * Real.log (φ N) := by
    have hle1 : Real.log ((r + 1 : ℕ) : ℝ) ≤ Real.log (2 * φ N) :=
      Real.log_le_log (by positivity) hr1_le
    rw [Real.log_mul two_ne_zero hφ_pos.ne'] at hle1
    have hlog2_le : Real.log 2 ≤ Real.log (φ N) := Real.log_le_log zero_lt_two (by linarith)
    linarith
  have hlog_r1_nn : 0 ≤ Real.log ((r + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r + 1))
  have hterm2 : |centeredBlockSum μ E 0 (ν (r + 1)) t| ≤
      (Real.sqrt C₂ * Real.sqrt 2 * (2 : ℝ) ^ ((3 : ℝ) / 2 + ε)) *
        (Real.sqrt (φ N) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε)) := by
    refine (hgrid (r + 1) (by omega)).trans ?_
    have hsq : Real.sqrt ((r + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * Real.sqrt (φ N) := by
      rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt hr1_le
    have hrp : (Real.log ((r + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2 + ε) ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2 + ε) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε) := by
      rw [← Real.mul_rpow zero_le_two (by linarith)]
      exact Real.rpow_le_rpow hlog_r1_nn hlog_r1_le (by linarith)
    calc
      Real.sqrt C₂ * Real.sqrt ((r + 1 : ℕ) : ℝ) *
          (Real.log ((r + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2 + ε)
        ≤ Real.sqrt C₂ * (Real.sqrt 2 * Real.sqrt (φ N)) *
            ((2 : ℝ) ^ ((3 : ℝ) / 2 + ε) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)) hrp
            (by positivity) (by positivity)
      _ = (Real.sqrt C₂ * Real.sqrt 2 * (2 : ℝ) ^ ((3 : ℝ) / 2 + ε)) *
            (Real.sqrt (φ N) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε)) := by ring
  have hterm3 : (2 : ℝ) ≤ 2 * (Real.sqrt (φ N) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε)) := by
    have hsq1 : 1 ≤ Real.sqrt (φ N) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hrp1 : 1 ≤ (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε) :=
      Real.one_le_rpow hlog_φ_ge1 (by linarith)
    nlinarith
  have hrhs_nn : 0 ≤ Real.sqrt (φ N) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
  change ‖(eventHitCount E N t : ℝ) - φ N‖ ≤
    K_fin * ‖Real.sqrt (φ N) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + ε)‖
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn]
  dsimp [K_fin]; linarith

/-- Specialization of `philipp_borel_cantelli` to the universal-lag correlation hypothesis
$\forall k \ge 1, \forall n \ge 1, n + k < m \implies \mu(E_n \cap E_m) \le \mu(E_n)\mu(E_m) +
\mu(E_m) C_{m-n}$. -/
theorem philipp_borel_cantelli_forall_lag {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set X}
    {C : ℕ → ℝ} (hE : ∀ n ≥ 1, MeasurableSet (E n)) (hC_nn : ∀ j ≥ 1, 0 ≤ C j)
    (hC_sum : Summable (fun j : ℕ ↦ C (j + 1)))
    (hcorr : ∀ k m n : ℕ, 1 ≤ k → 1 ≤ n → n + k < m →
      μ.real (E n ∩ E m) ≤ μ.real (E n) * μ.real (E m) + μ.real (E m) * C (m - n))
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (E (n + 1)))) :
    ∀ᵐ t ∂μ, ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ ↦ (eventHitCount E N t : ℝ) - measurePartialSum μ E N)
        (fun N : ℕ ↦ Real.sqrt (measurePartialSum μ E N) *
          (Real.log (measurePartialSum μ E N)) ^ ((3 : ℝ) / 2 + ε)) :=
  philipp_borel_cantelli 1 hE hC_nn hC_sum (fun n m hn hnm ↦ hcorr 1 m n le_rfl hn hnm) hdiv

/-- Full-measure limsup consequence of Philipp's quantitative Borel–Cantelli theorem: under the
hypotheses of `philipp_borel_cantelli`, $\mu(\limsup_{n \to \infty} E_{n+1}) = 1$. -/
theorem measure_limsup_eq_one_of_philipp {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set X}
    {C : ℕ → ℝ} (k : ℕ) (hE : ∀ n ≥ 1, MeasurableSet (E n)) (hC_nn : ∀ j ≥ 1, 0 ≤ C j)
    (hC_sum : Summable (fun j : ℕ ↦ C (j + 1)))
    (hcorr : ∀ n m : ℕ, 1 ≤ n → n + k < m →
      μ.real (E n ∩ E m) ≤ μ.real (E n) * μ.real (E m) + μ.real (E m) * C (m - n))
    (hdiv : ¬ Summable (fun n : ℕ ↦ μ.real (E (n + 1)))) :
    μ (Filter.limsup (fun n : ℕ ↦ E (n + 1)) Filter.atTop) = 1 := by
  let φ : ℕ → ℝ := measurePartialSum μ E
  have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := tendsto_measurePartialSum_atTop hdiv
  have hlo_real :
      (fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ ((3 : ℝ) / 2 + 1 / 2)) =o[Filter.atTop]
        fun x : ℝ ↦ x := by
    have hexp : (3 : ℝ) / 2 + 1 / 2 = 2 := by norm_num
    rw [hexp]
    have h1 := isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 : (fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ (2 : ℝ)) =o[Filter.atTop]
        fun x : ℝ ↦ Real.sqrt x * x ^ (1 / 2 : ℝ) :=
      (Asymptotics.isBigO_refl Real.sqrt Filter.atTop).mul_isLittleO h1
    refine h2.trans_eventuallyEq ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx]
  have hlo_φ :
      (fun N : ℕ ↦ Real.sqrt (φ N) * (Real.log (φ N)) ^ ((3 : ℝ) / 2 + 1 / 2)) =o[Filter.atTop]
        φ := hlo_real.comp_tendsto hφ_top
  set L : Set X := Filter.limsup (fun n : ℕ ↦ E (n + 1)) Filter.atTop
  have hae : ∀ᵐ t ∂μ, t ∈ L := by
    filter_upwards [philipp_borel_cantelli k hE hC_nn hC_sum hcorr hdiv] with t ht
    have half_bound := ((ht (1 / 2) (by norm_num)).trans_isLittleO hlo_φ).bound
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hcount_eq : (fun N : ℕ ↦ (eventHitCount E N t : ℝ)) =
        fun N : ℕ ↦ ProbabilityTheory.prefixEventCount (fun n ↦ E (n + 1)) N t := by
      ext N
      rw [eventHitCount_coe_eq_sum_indicator, sum_Icc_one_eq_sum_range,
        ProbabilityTheory.prefixEventCount_apply]
    rw [ProbabilityTheory.mem_limsup_iff_tendsto_prefixEventCount, ← hcount_eq]
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (hφ_top.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [half_bound, hφ_top.eventually_ge_atTop 0] with N hN hφ0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hφ0] at hN
    linarith [(abs_le.1 hN).1]
  have h0 : μ Lᶜ = 0 := MeasureTheory.ae_iff.1 hae
  refine le_antisymm MeasureTheory.prob_le_one ?_
  calc
    (1 : ℝ≥0∞) = μ Set.univ := MeasureTheory.measure_univ.symm
    _ = μ (L ∪ Lᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ L + μ Lᶜ := MeasureTheory.measure_union_le L Lᶜ
    _ = μ L := by rw [h0, add_zero]

/-- Unconditional $+1$ version of Philipp's quantitative Borel–Cantelli theorem, valid without
assuming $\sum_{n=1}^{\infty} \mu(E_n) = \infty$. -/
theorem philipp_borel_cantelli_add_one {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsProbabilityMeasure μ] {E : ℕ → Set X}
    {C : ℕ → ℝ} (k : ℕ) (hE : ∀ n ≥ 1, MeasurableSet (E n)) (hC_nn : ∀ j ≥ 1, 0 ≤ C j)
    (hC_sum : Summable (fun j : ℕ ↦ C (j + 1)))
    (hcorr : ∀ n m : ℕ, 1 ≤ n → n + k < m →
      μ.real (E n ∩ E m) ≤ μ.real (E n) * μ.real (E m) + μ.real (E m) * C (m - n)) :
    ∀ᵐ t ∂μ, ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ ↦ (eventHitCount E N t : ℝ) - measurePartialSum μ E N)
        (fun N : ℕ ↦ Real.sqrt (measurePartialSum μ E N) *
          (Real.log (max (measurePartialSum μ E N) (Real.exp 1))) ^ ((3 : ℝ) / 2 + ε) + 1) := by
  by_cases hsum : Summable (fun n : ℕ ↦ μ.real (E (n + 1)))
  · have htsum_ne : (∑' n : ℕ, μ (E (n + 1))) ≠ ∞ :=
      (ProbabilityTheory.tsum_measure_ne_top_iff_summable_measureReal
        (fun n ↦ E (n + 1))).2 hsum
    filter_upwards [MeasureTheory.ae_finite_setOfPred_mem (μ := μ) htsum_ne] with t hfin ε _
    classical
    let F : Finset ℕ := hfin.toFinset
    let B : ℝ := (F.card : ℝ) + ∑' n : ℕ, μ.real (E (n + 1))
    rw [Asymptotics.isBigO_iff]
    refine ⟨B, Filter.Eventually.of_forall fun N ↦ ?_⟩
    have hcnt_le : (eventHitCount E N t : ℝ) ≤ (F.card : ℝ) := by
      have hcard : ((Finset.range N).filter (fun n ↦ t ∈ E (n + 1))).card ≤ F.card :=
        Finset.card_le_card fun n hn ↦ hfin.mem_toFinset.2 (Finset.mem_filter.1 hn).2
      have heq : eventHitCount E N t = ((Finset.range N).filter (fun n ↦ t ∈ E (n + 1))).card := by
        rw [eventHitCount_def, ← map_succ_range_eq_Icc, Finset.filter_map, Finset.card_map]; rfl
      exact_mod_cast (heq ▸ hcard)
    have hφ_le : measurePartialSum μ E N ≤ ∑' n : ℕ, μ.real (E (n + 1)) := by
      rw [measurePartialSum_def, sum_Icc_one_eq_sum_range]
      exact hsum.sum_le_tsum _ fun _ _ ↦ MeasureTheory.measureReal_nonneg
    have hcnt_nn : 0 ≤ (eventHitCount E N t : ℝ) := Nat.cast_nonneg _
    have hφ_nn : 0 ≤ measurePartialSum μ E N := measurePartialSum_nonneg μ E N
    have hlhs : |(eventHitCount E N t : ℝ) - measurePartialSum μ E N| ≤ B := by
      dsimp [B]; exact abs_le.2 ⟨by linarith, by linarith⟩
    have hlog_ge1 : 1 ≤ Real.log (max (measurePartialSum μ E N) (Real.exp 1)) := by
      conv_lhs => rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (le_max_right _ _)
    have hrhs_ge1 : 1 ≤ Real.sqrt (measurePartialSum μ E N) *
        (Real.log (max (measurePartialSum μ E N) (Real.exp 1))) ^ ((3 : ℝ) / 2 + ε) + 1 := by
      have hprod_nn : 0 ≤ Real.sqrt (measurePartialSum μ E N) *
          (Real.log (max (measurePartialSum μ E N) (Real.exp 1))) ^ ((3 : ℝ) / 2 + ε) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
      linarith
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) hlhs
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
    nlinarith
  · have hφ_top := tendsto_measurePartialSum_atTop hsum
    filter_upwards [philipp_borel_cantelli k hE hC_nn hC_sum hcorr hsum] with t ht ε hε
    refine (ht ε hε).trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [hφ_top.eventually_ge_atTop (Real.exp 1)] with N hN
    rw [one_mul, max_eq_left hN]
    have hlog1 : 1 ≤ Real.log (measurePartialSum μ E N) := by
      conv_lhs => rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hN
    have hprod_nn : 0 ≤ Real.sqrt (measurePartialSum μ E N) *
        (Real.log (measurePartialSum μ E N)) ^ ((3 : ℝ) / 2 + ε) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_of_nonneg hprod_nn, Real.norm_of_nonneg (by linarith)]
    linarith

/-- Lebesgue measure restricted to $(0, 1]$ is a probability measure. -/
theorem isProbabilityMeasure_volume_restrict_Ioc :
    MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- Explicit counterexample on $((0, 1], \lambda)$ showing that without $\sum_{n=1}^{\infty}
\mu(E_n) = \infty$, the unguarded error bound $\sqrt{\varphi(N)} \log^{3/2 + \varepsilon}\varphi(N)$
in Philipp's lemma fails on a set of measure $1/2$. -/
theorem not_philipp_borel_cantelli_without_divergence :
    let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
    let E : ℕ → Set ℝ := fun n ↦
      if n = 1 then Set.Ioc 0 (1 / 2)
      else if n = 2 then Set.Ioc 0 (1 / 4) ∪ Set.Ioc (1 / 2) (3 / 4)
      else ∅
    let C : ℕ → ℝ := fun _ ↦ 0
    MeasureTheory.IsProbabilityMeasure μ₀ ∧
      (∀ n ≥ 1, MeasurableSet (E n)) ∧
      (∀ j ≥ 1, 0 ≤ C j) ∧
      Summable (fun j : ℕ ↦ C (j + 1)) ∧
      (∀ k m n : ℕ, 1 ≤ n → n + k < m →
        μ₀.real (E n ∩ E m) ≤ μ₀.real (E n) * μ₀.real (E m) + μ₀.real (E m) * C (m - n)) ∧
      (∀ N ≥ 2, measurePartialSum μ₀ E N = 1) ∧
      μ₀.real (Set.Ioc 0 (1 / 4) ∪ Set.Ioc (3 / 4) 1) = 1 / 2 ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) (1 / 4) ∪ Set.Ioc (3 / 4) 1, ∀ N ≥ 2,
        |(eventHitCount E N t : ℝ) - 1| = 1) ∧
      ¬ (∀ᵐ t ∂μ₀, ∀ ε : ℝ, 0 < ε →
        Asymptotics.IsBigO Filter.atTop
          (fun N : ℕ ↦ (eventHitCount E N t : ℝ) - measurePartialSum μ₀ E N)
          (fun N : ℕ ↦ Real.sqrt (measurePartialSum μ₀ E N) *
            (Real.log (measurePartialSum μ₀ E N)) ^ ((3 : ℝ) / 2 + ε))) := by
  intro μ₀ E C
  let _ : MeasureTheory.IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_Ioc
  have hμ₀_Ioc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → μ₀.real (Set.Ioc a b) = b - a := by
    intro a b ha hab hb
    have hsub : Set.Ioc a b ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc ha hb
    rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hsub, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  have hE1 : μ₀.real (E 1) = 1 / 2 := by
    change μ₀.real (Set.Ioc 0 (1 / 2)) = 1 / 2
    rw [hμ₀_Ioc le_rfl (by norm_num) (by norm_num)]; norm_num
  have hE2 : μ₀.real (E 2) = 1 / 2 := by
    change μ₀.real (Set.Ioc 0 (1 / 4) ∪ Set.Ioc (1 / 2) (3 / 4)) = 1 / 2
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 4)) (Set.Ioc (1 / 2) (3 / 4)) :=
      Set.disjoint_left.2 fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    rw [MeasureTheory.measureReal_union hdisj measurableSet_Ioc,
      hμ₀_Ioc le_rfl (by norm_num) (by norm_num), hμ₀_Ioc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hEn_gt2 : ∀ n, 3 ≤ n → E n = ∅ := fun n hn ↦ by
    dsimp [E]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hE12 : μ₀.real (E 1 ∩ E 2) = 1 / 4 := by
    have hinter : E 1 ∩ E 2 = Set.Ioc 0 (1 / 4) := by
      ext x
      change x ∈ Set.Ioc 0 (1 / 2) ∧ (x ∈ Set.Ioc 0 (1 / 4) ∪ Set.Ioc (1 / 2) (3 / 4)) ↔
        x ∈ Set.Ioc 0 (1 / 4)
      simp only [Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ⟨⟨h0, h12⟩, h⟩ ↦ h.elim id fun ⟨hgt, _⟩ ↦ (lt_irrefl x (h12.trans_lt hgt)).elim,
        fun ⟨h0, h14⟩ ↦ ⟨⟨h0, by linarith⟩, Or.inl ⟨h0, h14⟩⟩⟩
    rw [hinter, hμ₀_Ioc le_rfl (by norm_num) (by norm_num)]; norm_num
  have hmeas : ∀ n ≥ 1, MeasurableSet (E n) := fun n _ ↦ by
    dsimp [E]; split_ifs
    exacts [measurableSet_Ioc, measurableSet_Ioc.union measurableSet_Ioc, MeasurableSet.empty]
  have hcorr : ∀ k m n : ℕ, 1 ≤ n → n + k < m →
      μ₀.real (E n ∩ E m) ≤ μ₀.real (E n) * μ₀.real (E m) + μ₀.real (E m) * C (m - n) := by
    intro k m n hn hnm
    dsimp [C]; rw [mul_zero, add_zero]
    by_cases hm3 : 3 ≤ m
    · rw [hEn_gt2 m hm3, Set.inter_empty, MeasureTheory.measureReal_empty, mul_zero]
    · obtain ⟨rfl, rfl⟩ : n = 1 ∧ m = 2 := ⟨by omega, by omega⟩
      rw [hE12, hE1, hE2]; norm_num
  have hφ_eq1 : ∀ N ≥ 2, measurePartialSum μ₀ E N = 1 := by
    intro N hN; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    induction m with
    | zero =>
      rw [Nat.zero_add, measurePartialSum_succ, measurePartialSum_succ, measurePartialSum_zero,
        zero_add, hE1, hE2]; norm_num
    | succ m ih =>
      rw [Nat.succ_add, measurePartialSum_succ, ih (by omega), hEn_gt2 (m + 2 + 1) (by omega),
        MeasureTheory.measureReal_empty, add_zero]
  let S_bad : Set ℝ := Set.Ioc 0 (1 / 4) ∪ Set.Ioc (3 / 4) 1
  have hS_meas : μ₀.real S_bad = 1 / 2 := by
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (1 / 4)) (Set.Ioc (3 / 4) 1) :=
      Set.disjoint_left.2 fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    rw [MeasureTheory.measureReal_union hdisj measurableSet_Ioc,
      hμ₀_Ioc le_rfl (by norm_num) (by norm_num), hμ₀_Ioc (by norm_num) (by norm_num) le_rfl]
    norm_num
  have hhit_bad : ∀ t ∈ S_bad, ∀ N ≥ 2, |(eventHitCount E N t : ℝ) - 1| = 1 := by
    intro t ht N hN
    have hcnt2 : ∀ M ≥ 2, eventHitCount E M t = eventHitCount E 2 t := by
      intro M hM; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Nat.succ_add, eventHitCount_succ, ih (by omega), hEn_gt2 (m + 2 + 1) (by omega),
          Set.indicator_empty, add_zero]
    rw [hcnt2 N hN, eventHitCount_succ, eventHitCount_succ, eventHitCount_zero, zero_add]
    rcases ht with ⟨h0, h14⟩ | ⟨h34, _⟩
    · rw [Set.indicator_of_mem (show t ∈ E 1 from ⟨h0, by linarith⟩),
        Set.indicator_of_mem (show t ∈ E 2 from Or.inl ⟨h0, h14⟩)]; norm_num
    · rw [Set.indicator_of_notMem (show t ∉ E 1 from fun h ↦ by linarith [h.2]),
        Set.indicator_of_notMem (show t ∉ E 2 from fun h ↦
          h.elim (fun h' ↦ by linarith [h'.2]) (fun h' ↦ by linarith [h'.2]))]; norm_num
  refine ⟨inferInstance, hmeas, fun _ _ ↦ le_rfl, summable_zero, hcorr, hφ_eq1, hS_meas,
    hhit_bad, fun hae ↦ ?_⟩
  have hsub_compl : S_bad ⊆ {t : ℝ | ¬ ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ ↦ (eventHitCount E N t : ℝ) - measurePartialSum μ₀ E N)
        (fun N : ℕ ↦ Real.sqrt (measurePartialSum μ₀ E N) *
          (Real.log (measurePartialSum μ₀ E N)) ^ ((3 : ℝ) / 2 + ε))} := by
    intro t ht hall
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.1 (hall (1 / 2) (by norm_num))
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hc
    have hN_bound := hN₀ (max N₀ 2) (le_max_left N₀ 2)
    have hN2 : 2 ≤ max N₀ 2 := le_max_right N₀ 2
    rw [hφ_eq1 _ hN2, Real.log_one, Real.zero_rpow (by norm_num), mul_zero, norm_zero, mul_zero,
      Real.norm_eq_abs, hhit_bad t ht _ hN2] at hN_bound
    linarith
  have hμ_zero := MeasureTheory.measure_mono_null hsub_compl (MeasureTheory.ae_iff.1 hae)
  have hreal_zero : μ₀.real S_bad = 0 := by simp [MeasureTheory.measureReal_def, hμ_zero]
  linarith [hS_meas, hreal_zero]

/-! ### 2. Zero–One Law for Pullbacks of Level-$k$ Lüroth Cylinder Unions -/

/-- A subset $A \subseteq \mathbb{R}$ is a union of admissible level-$k$ Lüroth cylinders
$I_k(\mathbf{c})$ ($c_j \ge 2$). Since $\mathrm{Fin}\, k \to \mathbb{N}$ is countable, any such
union is automatically at most countable and pairwise disjoint. -/
def IsLevelCylinderUnion (k : ℕ) (A : Set ℝ) : Prop :=
  ∃ S : Set (Fin k → ℕ), (∀ c ∈ S, ∀ j, 2 ≤ c j) ∧ A = ⋃ c ∈ S, lurothCylinder c

theorem isLevelCylinderUnion_def (k : ℕ) (A : Set ℝ) :
    IsLevelCylinderUnion k A =
      (∃ S : Set (Fin k → ℕ), (∀ c ∈ S, ∀ j, 2 ≤ c j) ∧ A = ⋃ c ∈ S, lurothCylinder c) := by rfl

@[simp, grind =]
theorem isLevelCylinderUnion_iff (k : ℕ) (A : Set ℝ) :
    IsLevelCylinderUnion k A ↔
      ∃ S : Set (Fin k → ℕ), (∀ c ∈ S, ∀ j, 2 ≤ c j) ∧ A = ⋃ c ∈ S, lurothCylinder c := Iff.rfl

/-- Every union of level-$k$ Lüroth cylinders is contained in $(0, 1]$. -/
theorem IsLevelCylinderUnion.subset_Ioc {k : ℕ} {A : Set ℝ} (hA : IsLevelCylinderUnion k A) :
    A ⊆ Set.Ioc 0 1 := by
  obtain ⟨S, _, rfl⟩ := hA
  exact Set.iUnion₂_subset fun c _ ↦ lurothCylinder_subset_Ioc c

/-- Every union of level-$k$ Lüroth cylinders is Borel measurable. -/
theorem IsLevelCylinderUnion.measurableSet {k : ℕ} {A : Set ℝ} (hA : IsLevelCylinderUnion k A) :
    MeasurableSet A := by
  obtain ⟨S, _, rfl⟩ := hA
  exact MeasurableSet.biUnion (Set.to_countable S) fun c _ ↦ measurableSet_lurothCylinder c

/-- Exact countable-additivity formula for the real Lebesgue measure of a union of level-$k$
Lüroth cylinders indexed by $S \subseteq (\mathrm{Fin}\, k \to \mathbb{N})$. -/
theorem volumeReal_biUnion_lurothCylinder {k : ℕ} (S : Set (Fin k → ℕ)) :
    MeasureTheory.volume.real (⋃ c ∈ S, lurothCylinder c) =
      ∑' c : S, MeasureTheory.volume.real (lurothCylinder c.1) := by
  have : Countable S := Set.to_countable S
  have hdisj : Pairwise fun c₁ c₂ : S ↦ Disjoint (lurothCylinder c₁.1) (lurothCylinder c₂.1) :=
    fun _ _ hne ↦ disjoint_lurothCylinder (Subtype.coe_injective.ne hne)
  have hsub : (⋃ c : S, lurothCylinder c.1) ⊆ Set.Ioc 0 1 :=
    Set.iUnion_subset fun c ↦ lurothCylinder_subset_Ioc c.1
  have hfin : (∑' c : S, MeasureTheory.volume (lurothCylinder c.1)) ≠ ∞ := by
    rw [← MeasureTheory.measure_iUnion hdisj (fun c ↦ measurableSet_lurothCylinder c.1)]
    exact ((MeasureTheory.measure_mono hsub).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
  rw [Set.biUnion_eq_iUnion, MeasureTheory.measureReal_def,
    MeasureTheory.measure_iUnion hdisj (fun c ↦ measurableSet_lurothCylinder c.1),
    ENNReal.tsum_toReal_eq fun c ↦ ne_top_of_tsum_ne_top hfin c]
  rfl

/-- Representation of `MeasureTheory.volume.real A` as a countable sum of cylinder measures for
`IsLevelCylinderUnion k A`. -/
theorem IsLevelCylinderUnion.volumeReal_eq_tsum {k : ℕ} {A : Set ℝ}
    (hA : IsLevelCylinderUnion k A) :
    ∃ S : Set (Fin k → ℕ), (∀ c ∈ S, ∀ j, 2 ≤ c j) ∧ A = ⋃ c ∈ S, lurothCylinder c ∧
      MeasureTheory.volume.real A = ∑' c : S, MeasureTheory.volume.real (lurothCylinder c.1) := by
  obtain ⟨S, hS, rfl⟩ := hA
  exact ⟨S, hS, rfl, volumeReal_biUnion_lurothCylinder S⟩

private lemma volume_inter_preimage_iterate_of_isLevelCylinderUnion {k u : ℕ} (hk : 1 ≤ k)
    (hku : k ≤ u) {A B : Set ℝ} (hA : IsLevelCylinderUnion k A) (hB : MeasurableSet B)
    (hBIoc : B ⊆ Set.Ioc 0 1) :
    MeasureTheory.volume (A ∩ lurothMap^[u] ⁻¹' B) =
      MeasureTheory.volume A * MeasureTheory.volume B := by
  obtain ⟨S, hS, rfl⟩ := hA
  have : Countable S := Set.to_countable S
  have hdisj_cyl : Pairwise fun c₁ c₂ : S ↦ Disjoint (lurothCylinder c₁.1) (lurothCylinder c₂.1) :=
    fun _ _ hne ↦ disjoint_lurothCylinder (Subtype.coe_injective.ne hne)
  have hset : (⋃ c ∈ S, lurothCylinder c) ∩ lurothMap^[u] ⁻¹' B =
      ⋃ c : S, (lurothMap^[u] ⁻¹' B) ∩ lurothCylinder c.1 := by
    ext x; simp [and_comm]
  have hdisj_inter : Pairwise fun c₁ c₂ : S ↦
      Disjoint ((lurothMap^[u] ⁻¹' B) ∩ lurothCylinder c₁.1)
        ((lurothMap^[u] ⁻¹' B) ∩ lurothCylinder c₂.1) :=
    fun _ _ hne ↦ (hdisj_cyl hne).mono Set.inter_subset_right Set.inter_subset_right
  have hmeas_inter : ∀ c : S, MeasurableSet ((lurothMap^[u] ⁻¹' B) ∩ lurothCylinder c.1) :=
    fun c ↦ (hB.preimage (measurable_lurothMap.iterate u)).inter (measurableSet_lurothCylinder c.1)
  rw [hset, MeasureTheory.measure_iUnion hdisj_inter hmeas_inter, Set.biUnion_eq_iUnion,
    MeasureTheory.measure_iUnion hdisj_cyl (fun c ↦ measurableSet_lurothCylinder c.1)]
  have hterm : ∀ c : S, MeasureTheory.volume ((lurothMap^[u] ⁻¹' B) ∩ lurothCylinder c.1) =
      MeasureTheory.volume B * MeasureTheory.volume (lurothCylinder c.1) :=
    fun c ↦ volume_preimage_iterate_inter_lurothCylinder hk hku (hS c.1 c.2) hB hBIoc
  simp_rw [hterm, ENNReal.tsum_mul_left, mul_comm]

private lemma preimage_lurothMap_iterate_subset_Ioc {B : Set ℝ} (hB : B ⊆ Set.Ioc 0 1) {m : ℕ}
    (hm : 1 ≤ m) : lurothMap^[m] ⁻¹' B ⊆ Set.Ioc 0 1 := by
  intro x hx
  by_contra hnot
  have h0 : lurothMap^[m] x = 0 := lurothMap_iterate_of_notMem_Ioc hnot hm
  exact lt_irrefl (0 : ℝ) (h0 ▸ hB hx).1

private lemma restrict_Ioc_preimage_lurothMap_iterate (u : ℕ) {B : Set ℝ} (hB : MeasurableSet B)
    (hBIoc : B ⊆ Set.Ioc 0 1) :
    (MeasureTheory.volume.restrict (Set.Ioc 0 1)) (lurothMap^[u] ⁻¹' B) =
      MeasureTheory.volume B := by
  have hpres := (measurePreserving_lurothMap_iterate_Ioc u).measure_preimage hB.nullMeasurableSet
  rw [hpres, MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hBIoc]

private lemma limsup_atTop_subset_iUnion {X : Type*} (s : ℕ → Set X) :
    Filter.limsup s Filter.atTop ⊆ ⋃ n : ℕ, s n := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  intro x hx
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hx ⊢
  obtain ⟨n, _, hxn⟩ := hx 0
  exact ⟨n, hxn⟩

/-- Convergence half of the Borel–Cantelli law for level-$k$ Lüroth cylinder unions: if
$\sum_{n=1}^{\infty} \lambda(A_n) < \infty$, then
$\lambda(\limsup_{n \to \infty} \mathcal{L}^{-(n+1)}(A_{n+1})) = 0$. -/
theorem volume_limsup_preimage_lurothMap_eq_zero {k : ℕ} {A : ℕ → Set ℝ}
    (hA : ∀ n ≥ 1, IsLevelCylinderUnion k (A n))
    (hsum : Summable (fun n : ℕ ↦ MeasureTheory.volume.real (A (n + 1)))) :
    MeasureTheory.volume
        (Filter.limsup (fun n : ℕ ↦ lurothMap^[n + 1] ⁻¹' A (n + 1)) Filter.atTop) = 0 := by
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 1)
  let _ : MeasureTheory.IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_Ioc
  let E : ℕ → Set ℝ := fun m ↦ lurothMap^[m] ⁻¹' A m
  have hE_sub : ∀ m ≥ 1, E m ⊆ Set.Ioc 0 1 :=
    fun m hm ↦ preimage_lurothMap_iterate_subset_Ioc (hA m hm).subset_Ioc hm
  have hμ₀_eq : ∀ m ≥ 1, μ₀ (E m) = MeasureTheory.volume (A m) := fun m hm ↦
    restrict_Ioc_preimage_lurothMap_iterate m (hA m hm).measurableSet (hA m hm).subset_Ioc
  have hsum_E : Summable (fun n : ℕ ↦ μ₀.real (E (n + 1))) :=
    hsum.congr fun n ↦ by simp [MeasureTheory.measureReal_def, hμ₀_eq (n + 1) (Nat.succ_pos n)]
  have hL_sub : Filter.limsup (fun n : ℕ ↦ E (n + 1)) Filter.atTop ⊆ Set.Ioc 0 1 :=
    (limsup_atTop_subset_iUnion _).trans (Set.iUnion_subset fun n ↦ hE_sub (n + 1) (Nat.succ_pos n))
  have hzero := ProbabilityTheory.measure_limsup_eq_zero_of_summable_measureReal (μ := μ₀) hsum_E
  rwa [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hL_sub] at hzero

/-- Divergence half of the Borel–Cantelli law for level-$k$ Lüroth cylinder unions: if
$\sum_{n=1}^{\infty} \lambda(A_n) = \infty$, then
$\lambda(\limsup_{n \to \infty} \mathcal{L}^{-(n+1)}(A_{n+1})) = 1$. -/
theorem volume_limsup_preimage_lurothMap_eq_one {k : ℕ} (hk : 1 ≤ k) {A : ℕ → Set ℝ}
    (hA : ∀ n ≥ 1, IsLevelCylinderUnion k (A n))
    (hdiv : ¬ Summable (fun n : ℕ ↦ MeasureTheory.volume.real (A (n + 1)))) :
    MeasureTheory.volume
        (Filter.limsup (fun n : ℕ ↦ lurothMap^[n + 1] ⁻¹' A (n + 1)) Filter.atTop) = 1 := by
  let μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 1)
  let _ : MeasureTheory.IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_Ioc
  let E : ℕ → Set ℝ := fun m ↦ lurothMap^[m] ⁻¹' A m
  have hE_sub : ∀ m ≥ 1, E m ⊆ Set.Ioc 0 1 :=
    fun m hm ↦ preimage_lurothMap_iterate_subset_Ioc (hA m hm).subset_Ioc hm
  have hE_meas : ∀ m ≥ 1, MeasurableSet (E m) :=
    fun m hm ↦ (hA m hm).measurableSet.preimage (measurable_lurothMap.iterate m)
  have hμ₀_eq : ∀ m ≥ 1, μ₀ (E m) = MeasureTheory.volume (A m) := fun m hm ↦
    restrict_Ioc_preimage_lurothMap_iterate m (hA m hm).measurableSet (hA m hm).subset_Ioc
  have hdiv_E : ¬ Summable (fun n : ℕ ↦ μ₀.real (E (n + 1))) := fun hs ↦
    hdiv (hs.congr fun n ↦ by
      simp [MeasureTheory.measureReal_def, hμ₀_eq (n + 1) (Nat.succ_pos n)])
  have hcorr : ∀ n m : ℕ, 1 ≤ n → n + k < m →
      μ₀.real (E n ∩ E m) ≤ μ₀.real (E n) * μ₀.real (E m) + μ₀.real (E m) * (0 : ℝ) := by
    intro n m hn hnm
    have hm1 : 1 ≤ m := by omega
    have hku : k ≤ m - n := by omega
    let D : Set ℝ := A n ∩ lurothMap^[m - n] ⁻¹' A m
    have hD_meas : MeasurableSet D := (hA n hn).measurableSet.inter
      ((hA m hm1).measurableSet.preimage (measurable_lurothMap.iterate (m - n)))
    have hD_sub : D ⊆ Set.Ioc 0 1 := Set.inter_subset_left.trans (hA n hn).subset_Ioc
    have hinter_eq : E n ∩ E m = lurothMap^[n] ⁻¹' D := by
      ext x
      simp only [E, D, Set.mem_inter_iff, Set.mem_preimage]
      have hiter : lurothMap^[m] x = lurothMap^[m - n] (lurothMap^[n] x) := by
        conv_lhs => rw [show m = (m - n) + n by omega]
        exact Function.iterate_add_apply _ _ _ _
      rw [hiter]
    have hμ₀_inter : μ₀ (E n ∩ E m) = MeasureTheory.volume (A n) * MeasureTheory.volume (A m) := by
      rw [hinter_eq, restrict_Ioc_preimage_lurothMap_iterate n hD_meas hD_sub]
      exact volume_inter_preimage_iterate_of_isLevelCylinderUnion hk hku (hA n hn)
        (hA m hm1).measurableSet (hA m hm1).subset_Ioc
    have hreal_inter : μ₀.real (E n ∩ E m) = μ₀.real (E n) * μ₀.real (E m) := by
      simp [MeasureTheory.measureReal_def, hμ₀_inter, hμ₀_eq n hn, hμ₀_eq m hm1, ENNReal.toReal_mul]
    rw [hreal_inter, mul_zero, add_zero]
  have hone := measure_limsup_eq_one_of_philipp (μ := μ₀) (C := fun _ ↦ 0) k hE_meas
    (fun _ _ ↦ le_rfl) summable_zero hcorr hdiv_E
  have hL_sub : Filter.limsup (fun n : ℕ ↦ E (n + 1)) Filter.atTop ⊆ Set.Ioc 0 1 :=
    (limsup_atTop_subset_iUnion _).trans (Set.iUnion_subset fun n ↦ hE_sub (n + 1) (Nat.succ_pos n))
  rwa [MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hL_sub] at hone

/-- Zero–one dichotomy for $\lambda(\limsup_{n \to \infty} \mathcal{L}^{-(n+1)}(A_{n+1}))$ on
sequences of level-$k$ Lüroth cylinder unions. -/
theorem volume_limsup_preimage_lurothMap_dichotomy {k : ℕ} (hk : 1 ≤ k) {A : ℕ → Set ℝ}
    (hA : ∀ n ≥ 1, IsLevelCylinderUnion k (A n))
    [Decidable (Summable (fun n : ℕ ↦ MeasureTheory.volume.real (A (n + 1))))] :
    MeasureTheory.volume
        (Filter.limsup (fun n : ℕ ↦ lurothMap^[n + 1] ⁻¹' A (n + 1)) Filter.atTop) =
      if Summable (fun n : ℕ ↦ MeasureTheory.volume.real (A (n + 1))) then 0 else 1 := by
  split_ifs with hsum
  · exact volume_limsup_preimage_lurothMap_eq_zero hA hsum
  · exact volume_limsup_preimage_lurothMap_eq_one hk hA hsum

private lemma volume_limsup_iterate_succ_eq_iterate {k : ℕ} {A : ℕ → Set ℝ}
    (hA : ∀ n ≥ 1, IsLevelCylinderUnion k (A n)) :
    MeasureTheory.volume
        (Filter.limsup (fun n : ℕ ↦ lurothMap^[n + 1] ⁻¹' A (n + 1)) Filter.atTop) =
      MeasureTheory.volume
        (Filter.limsup (fun n : ℕ ↦ lurothMap^[n] ⁻¹' A (n + 1)) Filter.atTop) := by
  set L₀ : Set ℝ := Filter.limsup (fun n : ℕ ↦ lurothMap^[n] ⁻¹' A (n + 1)) Filter.atTop
  set L₁ : Set ℝ := Filter.limsup (fun n : ℕ ↦ lurothMap^[n + 1] ⁻¹' A (n + 1)) Filter.atTop
  have hpre : lurothMap ⁻¹' L₀ = L₁ := by
    simp only [L₀, L₁, Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.iSup_eq_iUnion,
      Set.preimage_iInter, Set.preimage_iUnion]
    rfl
  have hL₀_sub : L₀ ⊆ Set.Ioc 0 1 := by
    refine (limsup_atTop_subset_iUnion _).trans (Set.iUnion_subset fun n ↦ ?_)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using (hA 1 le_rfl).subset_Ioc
    · exact preimage_lurothMap_iterate_subset_Ioc (hA (n + 1) (Nat.succ_pos n)).subset_Ioc hn
  have hL₁_sub : L₁ ⊆ Set.Ioc 0 1 :=
    (limsup_atTop_subset_iUnion _).trans (Set.iUnion_subset fun n ↦
      preimage_lurothMap_iterate_subset_Ioc (hA (n + 1) (Nat.succ_pos n)).subset_Ioc
        (Nat.succ_pos n))
  have hL₀_meas : MeasurableSet L₀ := by
    rw [show L₀ = ⋂ N : ℕ, ⋃ n ≥ N, lurothMap^[n] ⁻¹' A (n + 1) by
      simp [L₀, Filter.limsup_eq_iInf_iSup_of_nat]]
    exact MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦
      (hA (n + 1) (Nat.succ_pos n)).measurableSet.preimage (measurable_lurothMap.iterate n)
  have hpres := measurePreserving_lurothMap_Ioc.measure_preimage hL₀_meas.nullMeasurableSet
  rwa [hpre, MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    MeasureTheory.Measure.restrict_apply' measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left hL₁_sub, Set.inter_eq_self_of_subset_left hL₀_sub] at hpres

/-- Convergence Borel–Cantelli law for $\limsup_{n \to \infty} \mathcal{L}^{-n}(A_{n+1})$
(matching $d_{n+1}(x) = d_1(\mathcal{L}^n(x))$). -/
theorem volume_limsup_preimage_lurothMap_pred_eq_zero {k : ℕ} {A : ℕ → Set ℝ}
    (hA : ∀ n ≥ 1, IsLevelCylinderUnion k (A n))
    (hsum : Summable (fun n : ℕ ↦ MeasureTheory.volume.real (A (n + 1)))) :
    MeasureTheory.volume
        (Filter.limsup (fun n : ℕ ↦ lurothMap^[n] ⁻¹' A (n + 1)) Filter.atTop) = 0 := by
  rw [← volume_limsup_iterate_succ_eq_iterate hA]
  exact volume_limsup_preimage_lurothMap_eq_zero hA hsum

/-- Divergence Borel–Cantelli law for $\limsup_{n \to \infty} \mathcal{L}^{-n}(A_{n+1})$
(matching $d_{n+1}(x) = d_1(\mathcal{L}^n(x))$). -/
theorem volume_limsup_preimage_lurothMap_pred_eq_one {k : ℕ} (hk : 1 ≤ k) {A : ℕ → Set ℝ}
    (hA : ∀ n ≥ 1, IsLevelCylinderUnion k (A n))
    (hdiv : ¬ Summable (fun n : ℕ ↦ MeasureTheory.volume.real (A (n + 1)))) :
    MeasureTheory.volume
        (Filter.limsup (fun n : ℕ ↦ lurothMap^[n] ⁻¹' A (n + 1)) Filter.atTop) = 1 := by
  rw [← volume_limsup_iterate_succ_eq_iterate hA]
  exact volume_limsup_preimage_lurothMap_eq_one hk hA hdiv

/-- Zero–one dichotomy for $\lambda(\limsup_{n \to \infty} \mathcal{L}^{-n}(A_{n+1}))$ on
sequences of level-$k$ Lüroth cylinder unions. -/
theorem volume_limsup_preimage_lurothMap_pred_dichotomy {k : ℕ} (hk : 1 ≤ k) {A : ℕ → Set ℝ}
    (hA : ∀ n ≥ 1, IsLevelCylinderUnion k (A n))
    [Decidable (Summable (fun n : ℕ ↦ MeasureTheory.volume.real (A (n + 1))))] :
    MeasureTheory.volume
        (Filter.limsup (fun n : ℕ ↦ lurothMap^[n] ⁻¹' A (n + 1)) Filter.atTop) =
      if Summable (fun n : ℕ ↦ MeasureTheory.volume.real (A (n + 1))) then 0 else 1 := by
  rw [← volume_limsup_iterate_succ_eq_iterate hA]
  exact volume_limsup_preimage_lurothMap_dichotomy hk hA

/-! ### 3. The Borel–Bernstein Zero–One Theorem for Lüroth Series -/

private noncomputable def tailThresholdUnion (Ψ : ℕ → ℝ) (n : ℕ) : Set ℝ :=
  ⋃ c ∈ {c : Fin 1 → ℕ | max 2 ⌈Ψ n⌉₊ ≤ c 0}, lurothCylinder c

private lemma isLevelCylinderUnion_tailThresholdUnion (Ψ : ℕ → ℝ) (n : ℕ) :
    IsLevelCylinderUnion 1 (tailThresholdUnion Ψ n) :=
  ⟨{c : Fin 1 → ℕ | max 2 ⌈Ψ n⌉₊ ≤ c 0},
    fun c hc j ↦ by fin_cases j; exact (le_max_left 2 _).trans hc, rfl⟩

private lemma tailThresholdUnion_eq_setOf (Ψ : ℕ → ℝ) (n : ℕ) :
    tailThresholdUnion Ψ n = {x ∈ Set.Ioc 0 1 | max 2 ⌈Ψ n⌉₊ ≤ lurothDigit 1 x} := by
  ext x
  simp only [tailThresholdUnion, Set.mem_iUnion, Set.mem_ofPred_eq, mem_lurothCylinder_iff]
  constructor
  · rintro ⟨c, hc, hx, hdig⟩
    exact ⟨hx, by simpa using hc.trans_eq (hdig 0).symm⟩
  · rintro ⟨hx, hle⟩
    refine ⟨![lurothDigit 1 x], by simpa using hle, hx, fun j ↦ ?_⟩
    fin_cases j; simp

private lemma volumeReal_tailThresholdUnion (Ψ : ℕ → ℝ) (n : ℕ) :
    MeasureTheory.volume.real (tailThresholdUnion Ψ n) =
      1 / (((max 2 ⌈Ψ n⌉₊ : ℕ) : ℝ) - 1) := by
  rw [tailThresholdUnion_eq_setOf, volumeReal_setOf_le_lurothDigit le_rfl (le_max_left 2 _)]

private lemma lurothLimsupSet_eq_limsup_tailThresholdUnion (Ψ : ℕ → ℝ) :
    lurothLimsupSet Ψ =
      Filter.limsup (fun n : ℕ ↦ lurothMap^[n] ⁻¹' tailThresholdUnion Ψ (n + 1)) Filter.atTop := by
  ext x
  rw [mem_lurothLimsupSet_iff_frequently, Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_preimage, tailThresholdUnion_eq_setOf, Set.mem_ofPred_eq, lurothDigit_one,
    Filter.frequently_atTop]
  constructor
  · rintro ⟨hx, hfreq⟩ N
    obtain ⟨m, hmN, hΨm⟩ := hfreq (N + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    refine ⟨n, by omega, lurothMap_iterate_mem_Ioc hx n, ?_⟩
    have hd : lurothDigit (n + 1) x = lurothFirstDigit (lurothMap^[n] x) :=
      lurothDigit_of_one_le (Nat.succ_pos n) x
    rw [← hd]
    exact max_le (two_le_lurothDigit hx (Nat.succ_pos n)) (Nat.ceil_le.2 hΨm)
  · intro hall
    have hx : x ∈ Set.Ioc 0 1 := by
      obtain ⟨n, _, hmem, _⟩ := hall 1
      by_contra hnot
      exact lt_irrefl (0 : ℝ) (lurothMap_iterate_of_notMem_Ioc hnot (by omega) ▸ hmem).1
    refine ⟨hx, fun N ↦ ?_⟩
    obtain ⟨n, hnN, _, hle⟩ := hall N
    refine ⟨n + 1, by omega, ?_⟩
    rw [lurothDigit_of_one_le (Nat.succ_pos n) x]
    exact Nat.ceil_le.1 ((le_max_right 2 _).trans hle)

private lemma summable_tailThresholdUnion_iff {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n) :
    Summable (fun n : ℕ ↦ MeasureTheory.volume.real (tailThresholdUnion Ψ (n + 1))) ↔
      Summable (fun n : ℕ ↦ (Ψ (n + 1))⁻¹) := by
  constructor
  · intro hsum
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (zero_lt_one' ℝ)))
    rw [← summable_nat_add_iff N] at hsum ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ inv_nonneg.2 (hΨ _ (Nat.succ_pos _)).le) (fun k ↦ ?_)
      hsum
    have hlt1 := hN (k + N) (Nat.le_add_left N k)
    rw [volumeReal_tailThresholdUnion] at hlt1 ⊢
    set y : ℝ := Ψ (k + N + 1)
    have hy_pos : 0 < y := hΨ (k + N + 1) (Nat.succ_pos _)
    have hgt2 : 2 < ⌈y⌉₊ := by
      by_contra! hle2; rw [max_eq_left hle2] at hlt1; norm_num at hlt1
    rw [max_eq_right hgt2.le, ← one_div]
    have hden_pos : (0 : ℝ) < (⌈y⌉₊ : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (⌈y⌉₊ : ℝ) := by exact_mod_cast hgt2
      linarith
    exact one_div_le_one_div_of_le hden_pos (by linarith [Nat.ceil_lt_add_one hy_pos.le])
  · intro hsum
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    rw [← summable_nat_add_iff N] at hsum ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun k ↦ ?_)
      (hsum.mul_left 2)
    have hlt_half := hN (k + N) (Nat.le_add_left N k)
    rw [volumeReal_tailThresholdUnion]
    set y : ℝ := Ψ (k + N + 1)
    have hy_pos : 0 < y := hΨ (k + N + 1) (Nat.succ_pos _)
    have hy_gt2 : 2 < y := by
      by_contra! hle2
      linarith [show 1 / (2 : ℝ) ≤ y⁻¹ from one_div y ▸ one_div_le_one_div_of_le hy_pos hle2]
    have hceil_ge3 : 2 ≤ ⌈y⌉₊ := by
      exact_mod_cast (hy_gt2.trans_le (Nat.le_ceil y)).le
    rw [max_eq_right hceil_ge3]
    calc
      1 / ((⌈y⌉₊ : ℝ) - 1) ≤ 1 / (y / 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.le_ceil y])
      _ = 2 * y⁻¹ := by field_simp

/-- Convergence case of the Borel–Bernstein theorem for Lüroth series: for any positive function
$\Psi : \mathbb{N} \to (0, \infty)$ with $\sum_{n=1}^{\infty} \Psi(n)^{-1} < \infty$, one has
$\lambda(\mathcal{E}(\Psi)) = 0$. -/
theorem volume_lurothLimsupSet_eq_zero {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hsum : Summable (fun n : ℕ ↦ (Ψ (n + 1))⁻¹)) :
    MeasureTheory.volume (lurothLimsupSet Ψ) = 0 := by
  rw [lurothLimsupSet_eq_limsup_tailThresholdUnion]
  exact volume_limsup_preimage_lurothMap_pred_eq_zero
    (fun n _ ↦ isLevelCylinderUnion_tailThresholdUnion Ψ n)
    ((summable_tailThresholdUnion_iff hΨ).2 hsum)

/-- Divergence case of the Borel–Bernstein theorem for Lüroth series: for any positive function
$\Psi : \mathbb{N} \to (0, \infty)$ with $\sum_{n=1}^{\infty} \Psi(n)^{-1} = \infty$, one has
$\lambda(\mathcal{E}(\Psi)) = 1$. -/
theorem volume_lurothLimsupSet_eq_one {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    (hdiv : ¬ Summable (fun n : ℕ ↦ (Ψ (n + 1))⁻¹)) :
    MeasureTheory.volume (lurothLimsupSet Ψ) = 1 := by
  rw [lurothLimsupSet_eq_limsup_tailThresholdUnion]
  exact volume_limsup_preimage_lurothMap_pred_eq_one le_rfl
    (fun n _ ↦ isLevelCylinderUnion_tailThresholdUnion Ψ n)
    (mt (summable_tailThresholdUnion_iff hΨ).1 hdiv)

/-- Complete Borel–Bernstein zero–one dichotomy for the Lebesgue measure of $\mathcal{E}(\Psi)$ for
any positive function $\Psi : \mathbb{N} \to (0, \infty)$. -/
theorem volume_lurothLimsupSet_dichotomy {Ψ : ℕ → ℝ} (hΨ : ∀ n ≥ 1, 0 < Ψ n)
    [Decidable (Summable (fun n : ℕ ↦ (Ψ (n + 1))⁻¹))] :
    MeasureTheory.volume (lurothLimsupSet Ψ) =
      if Summable (fun n : ℕ ↦ (Ψ (n + 1))⁻¹) then 0 else 1 := by
  split_ifs with hsum
  · exact volume_lurothLimsupSet_eq_zero hΨ hsum
  · exact volume_lurothLimsupSet_eq_one hΨ hsum

end Papers.arxiv_2306_06886
end
