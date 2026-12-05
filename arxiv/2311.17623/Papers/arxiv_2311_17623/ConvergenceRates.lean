module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LeftRightLim
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.ShiftCriterion

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Complete Convergence, `r`-Quick Convergence, and Rates for Convex M-Estimators

This module formalizes Section 5 of Ferger (`arXiv:2311.17623v1`, equations `(38)`–`(45)`, `(48)`,
and `(50)`–`(53)`, excluding `(46)`–`(47)`, Corollary 4, and Remark `\label{conj}` in
`AsymptoticTailBounds.lean`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Complete and `r`-complete convergence (`(38)`, `(40)`, `(41)`)**: `ConvergesCompletely`,
   `ConvergesRCompletely`, almost sure convergence via the first Borel–Cantelli lemma, and
   complete convergence of `sup_{k ≥ n} |m̂_k - m|` when `m` is the unique minimizer of `M`.
2. **Polynomial `r`-complete and a.s. convergence rates (`Corollary 1`,
   `(39)`–`(43)`)**: under a linear lower bound `|D^+ M(m + x)| ≥ c |x|` on `[-δ, δ]` and
   finite one-sided limits of `a, b` at `0`, `n^γ sup_{k ≥ n} |m̂_k - m| → 0`
   both `P`-`r`-completely (for all `γ < 1 / 2` and all `r > 0`) and `P`-almost surely.
3. **Law of the iterated-log-scale `O(n^{-1/2} \sqrt{\log n})` bound (`Corollary 2`, `(44)`)**:
   `sup_{k ≥ n} |m̂_k - m| ≤ K n^{-1/2} \sqrt{\log n}` eventually `P`-a.s.
4. **Strassen `r`-quick convergence (`(45)`, `Corollary 3`)**: `lastExitTime`,
   the threshold equivalence `(45)`, `ConvergesRQuickly`, and `r`-quick convergence of `m̂_n`
   for all `r > 0` when `m` is unique.
5. **Primitive loss `v_φ` and pivotal `Lemma 1` (`(48)`, `(50)`–`(53)`)**:
   convexity, one-sided derivatives `D^+ v_φ(u) = φ(u)` (for right-continuous monotone `φ`) and
   `D^- v_φ(u) = φ(u-)` at jump points as well as continuity points, the differentiability
   equivalence `DifferentiableAt ℝ (primitiveLoss φ) u ↔ ContinuousAt φ u`, and verification of
   the linear lower bound `(39)` with `c = (1 / 2) ∫ φ'(m - s) Q(ds) > 0`.

## Main declarations

* `Papers.arxiv_2311_17623.ConvergesCompletely`,
  `Papers.arxiv_2311_17623.ConvergesRCompletely`: complete and `r`-complete convergence.
* `Papers.arxiv_2311_17623.ae_tendsto_of_convergesCompletely`,
  `Papers.arxiv_2311_17623.convergesCompletely_sup_smallestConvexMEstimator`,
  `Papers.arxiv_2311_17623.ae_tendsto_sup_abs_smallestConvexMEstimator_sub_zero`,
  `Papers.arxiv_2311_17623.ae_tendsto_smallestConvexMEstimator_of_unique_argmin`: equation `(38)`
  and almost sure consistency.
* `Papers.arxiv_2311_17623.HasLinearRightDerivLowerBound`,
  `Papers.arxiv_2311_17623.convergesRCompletely_of_linearRightDerivLowerBound`,
  `Papers.arxiv_2311_17623.ae_tendsto_rpow_mul_sup_abs_sub_zero`: Corollary 1 and almost sure
  `o(n^{-γ})` supremal convergence rate.
* `Papers.arxiv_2311_17623.ae_eventually_sup_abs_le_sqrt_log`: Corollary 2 (`(44)`).
* `Papers.arxiv_2311_17623.lastExitTime`, `Papers.arxiv_2311_17623.ConvergesRQuickly`,
  `Papers.arxiv_2311_17623.convergesRQuickly_of_unique_argmin`: equation `(45)` and Corollary 3.
* `Papers.arxiv_2311_17623.primitiveLoss`,
  `Papers.arxiv_2311_17623.rightDeriv_primitiveLoss_eq_of_continuousWithinAt`,
  `Papers.arxiv_2311_17623.leftDeriv_primitiveLoss_eq`,
  `Papers.arxiv_2311_17623.differentiableAt_primitiveLoss_iff_continuousAt`,
  `Papers.arxiv_2311_17623.exists_linearRightDerivLowerBound_of_hasDerivAt_lt_one`,
  `Papers.arxiv_2311_17623.exists_linearRightDerivLowerBound_of_hasDerivAt`: equation `(48)`,
  jump-point derivatives, differentiability equivalence, and Lemma 1 (`(50)`–`(53)`).

## Source correspondence

* `supremal.tex`, Section 5.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Complete and `r`-complete convergence (`Section 5`, `(38)`, `(40)`, `(41)`) -/

section CompleteConvergence

/-- Complete convergence `Z_n → W` `P`-completely (Hsu–Robbins 1947; Ferger `arXiv:2311.17623v1`,
Section 5, `(38)`): `∑_{n=0}^∞ P(|Z_n - W| > ε) < ∞` for every `ε > 0`. -/
def ConvergesCompletely {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (W : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ P.real {ω | ε < |Z n ω - W ω|}

/-- Definitional unfolding of `ConvergesCompletely`. -/
theorem convergesCompletely_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (W : Ω → ℝ) :
    ConvergesCompletely P Z W ↔
      ∀ ε : ℝ, 0 < ε → Summable fun n : ℕ ↦ P.real {ω | ε < |Z n ω - W ω|} :=
  Iff.rfl

/-- `r`-complete convergence `Z_n → W` `P`-`r`-completely (Ferger `arXiv:2311.17623v1`,
Section 5, `(40)`): `∑_{n=0}^∞ (n + 1)^{r - 1} P(|Z_n - W| > ε) < ∞` for every `ε > 0`. -/
def ConvergesRCompletely {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ) (Z : ℕ → Ω → ℝ) (W : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) * P.real {ω | ε < |Z n ω - W ω|}

/-- Definitional unfolding of `ConvergesRCompletely`. -/
theorem convergesRCompletely_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ) (Z : ℕ → Ω → ℝ) (W : Ω → ℝ) :
    ConvergesRCompletely P r Z W ↔
      ∀ ε : ℝ, 0 < ε →
        Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) * P.real {ω | ε < |Z n ω - W ω|} :=
  Iff.rfl

/-- Complete convergence is the `r = 1` specialization of `r`-complete convergence. -/
theorem convergesCompletely_iff_convergesRCompletely_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : ℕ → Ω → ℝ) (W : Ω → ℝ) :
    ConvergesCompletely P Z W ↔ ConvergesRCompletely P 1 Z W := by
  simp [ConvergesCompletely, ConvergesRCompletely]

private lemma tsum_measure_ne_top_of_summable_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {E : ℕ → Set Ω}
    (hsum : Summable fun n : ℕ ↦ P.real (E n)) :
    (∑' n : ℕ, P (E n)) ≠ ∞ := by
  have heq : (fun n : ℕ ↦ P (E n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (E n)) :=
    funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E n))).symm
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  exact ENNReal.ofReal_ne_top

private lemma eventually_notMem_of_notMem_limsup {Ω : Type*} {E : ℕ → Set Ω} {ω : Ω}
    (h : ω ∉ limsup E atTop) : ∀ᶠ n : ℕ in atTop, ω ∉ E n := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.mem_iInter] at h
  push Not at h
  obtain ⟨N, hN⟩ := h
  refine eventually_atTop.mpr ⟨N, fun n hn hmem ↦ hN ?_⟩
  rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
  refine ⟨n, ?_⟩
  rw [Set.iSup_eq_iUnion, Set.mem_iUnion]
  exact ⟨hn, hmem⟩

/-- Complete convergence implies almost sure convergence via the first Borel–Cantelli lemma. -/
theorem ae_tendsto_of_convergesCompletely {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : ℕ → Ω → ℝ} {W : Ω → ℝ}
    (hcc : ConvergesCompletely P Z W) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (W ω)) := by
  let E : ℕ → ℕ → Set Ω := fun k n ↦ {ω | 1 / ((k + 1 : ℕ) : ℝ) < |Z n ω - W ω|}
  have hnull : ∀ k : ℕ, P (limsup (E k) atTop) = 0 := fun k ↦
    measure_limsup_atTop_eq_zero
      (tsum_measure_ne_top_of_summable_real (hcc (1 / ((k + 1 : ℕ) : ℝ)) (by positivity)))
  filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null hnull)] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk' : 1 / ((k + 1 : ℕ) : ℝ) < ε := by simpa [Nat.cast_add, Nat.cast_one] using hk
  have hev := eventually_notMem_of_notMem_limsup fun hmem ↦ hω (mem_iUnion.mpr ⟨k, hmem⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnot_mem := hN n hn
  simp only [E, mem_ofPred_eq, not_lt] at hnot_mem
  rw [Real.dist_eq]
  exact hnot_mem.trans_lt hk'

/-- **Equation `(38)`** (Ferger `arXiv:2311.17623v1`): when `m` is the unique
minimizer of `M`, the supremal tail probabilities `P(sup_{k ≥ n} |m̂_k - m| > ε)` are summable
for every `ε > 0`. -/
theorem convergesCompletely_sup_smallestConvexMEstimator
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, ε < |smallestConvexMEstimator h t₀ X k ω - m|} := by
  have hm : m ∈ argminSet (criterionFun Q h t₀) := huniq ▸ mem_singleton m
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  set A : ℝ := max (b ε - a ε) (b (-ε) - a (-ε))
  set d : ℝ := min (rightDeriv (criterionFun Q h t₀) (m + ε))
    (-rightDeriv (criterionFun Q h t₀) (m - ε))
  have hA1 : 0 < b ε - a ε := sub_pos.mpr (hbdd ε hε.ne').1
  have hA_pos : 0 < A := lt_max_of_lt_left hA1
  have hd_pos : 0 < d := min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hε
  set c : ℝ := 2 * A ^ (-2 : ℝ) * d ^ 2
  have hc_pos : 0 < c := by positivity
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos))).mul_left (2 * Real.exp (-c)))
  have htail := sup_abs_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
    hemp hbdd (Nat.le_add_left 1 n) hε
  refine htail.trans_eq ?_
  have hexp : -2 * A ^ (-2 : ℝ) * ((n + 1 : ℕ) : ℝ) * d ^ 2 = -c + -c * (n : ℝ) := by
    dsimp [c]; push_cast; ring
  rw [hexp, Real.exp_add, Real.exp_mul, mul_assoc, Real.rpow_natCast]

/-- Almost sure convergence of the tail suprema `sup_{k ≥ n} |m̂_k - m| → 0` when `m` is the
unique minimizer of `M` (`Section 5`, line 446, following `(38)`). -/
theorem ae_tendsto_sup_abs_smallestConvexMEstimator_sub_zero
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h t₀ X k.1 ω - m|) atTop (𝓝 0) := by
  refine ae_tendsto_of_convergesCompletely fun ε hε ↦ Summable.of_nonneg_of_le
    (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (convergesCompletely_sup_smallestConvexMEstimator hmeas hcvx hint huniq hX hindep hlaw hemp
      hbdd hε)
  by_contra hle
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hle
  have hbdd_sup : BddAbove (Set.range fun k : {k : ℕ // n ≤ k} ↦
      |smallestConvexMEstimator h t₀ X k.1 ω - m|) :=
    ⟨ε, Set.forall_mem_range.mpr fun k ↦ hle k.1 k.2⟩
  have h0 : 0 ≤ ⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h t₀ X k.1 ω - m| :=
    (abs_nonneg _).trans (le_ciSup hbdd_sup ⟨n, le_rfl⟩)
  rw [mem_ofPred_eq, sub_zero, abs_of_nonneg h0] at hω
  exact hω.not_ge (ciSup_le fun k ↦ hle k.1 k.2)

/-- Almost sure consistency of `smallestConvexMEstimator` when `m` is the unique minimizer of
`M` (`Section 5`, following `(38)`). -/
theorem ae_tendsto_smallestConvexMEstimator_of_unique_argmin
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ smallestConvexMEstimator h t₀ X n ω) atTop (𝓝 m) := by
  refine ae_tendsto_of_convergesCompletely fun ε hε ↦ ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (convergesCompletely_sup_smallestConvexMEstimator hmeas hcvx hint huniq hX hindep hlaw hemp
      hbdd hε)
  exact measureReal_mono fun ω hω ↦ ⟨n, le_rfl, hω⟩

end CompleteConvergence

/-! ### 2. Polynomial `r`-complete rate (`Corollary 1`, `(39)`–`(43)`) -/

section PolynomialRate

/-- Linear lower bound `(39)` on the right derivative of `M` near `m`:
`0 < c`, `0 < δ`, and `c |x| ≤ |D^+ M(m + x)|` for all `x ∈ [-δ, δ]`. -/
def HasLinearRightDerivLowerBound (M : ℝ → ℝ) (m c δ : ℝ) : Prop :=
  0 < c ∧ 0 < δ ∧ ∀ x ∈ Set.Icc (-δ) δ, c * |x| ≤ |rightDeriv M (m + x)|

/-- Definitional unfolding of `HasLinearRightDerivLowerBound`. -/
theorem hasLinearRightDerivLowerBound_def (M : ℝ → ℝ) (m c δ : ℝ) :
    HasLinearRightDerivLowerBound M m c δ ↔
      0 < c ∧ 0 < δ ∧ ∀ x ∈ Set.Icc (-δ) δ, c * |x| ≤ |rightDeriv M (m + x)| :=
  Iff.rfl

/-- **Equation `(42)`** (Ferger `arXiv:2311.17623v1`): if `M` is convex,
`m ∈ argminSet M`, and `HasLinearRightDerivLowerBound M m c δ`, then
`c x ≤ min (D^+ M(m + x)) (-D^+ M(m - x))` for all `x ∈ (0, δ]`. -/
lemma min_rightDeriv_ge_of_linearLowerBound {M : ℝ → ℝ} (hM : ConvexOn ℝ univ M)
    {m c δ : ℝ} (hm : m ∈ argminSet M) (hlb : HasLinearRightDerivLowerBound M m c δ)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 δ) :
    c * x ≤ min (rightDeriv M (m + x)) (-rightDeriv M (m - x)) := by
  obtain ⟨_, _, hbound⟩ := hlb
  have hm_deriv := (mem_argminSet_iff_deriv hM m).mp hm
  refine le_min ?_ ?_
  · have hrd_nn : 0 ≤ rightDeriv M (m + x) :=
      hm_deriv.2.trans (monotone_rightDeriv hM (by linarith [hx.1]))
    have h1 := hbound x ⟨by linarith [hx.1], hx.2⟩
    rwa [abs_of_pos hx.1, abs_of_nonneg hrd_nn] at h1
  · have hrd_np : rightDeriv M (m - x) ≤ 0 :=
      (rightDeriv_le_leftDeriv_of_lt hM (by linarith [hx.1])).trans hm_deriv.1
    have h1 := hbound (-x) ⟨neg_le_neg hx.2, by linarith [hx.1]⟩
    have harg : m + -x = m - x := sub_eq_add_neg m x
    rw [harg, abs_neg, abs_of_pos hx.1, abs_of_nonpos hrd_np] at h1
    exact h1

private lemma summable_nat_add_rpow_neg_two (N : ℕ) :
    Summable fun n : ℕ ↦ (((n + N : ℕ) + 1 : ℝ) ^ (-2 : ℝ)) := by
  have hbase : Summable fun k : ℕ ↦ ((k : ℝ) ^ (-2 : ℝ)) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (2 : ℝ))).congr fun k ↦
      (Real.rpow_neg (Nat.cast_nonneg k) 2).symm
  refine ((summable_nat_add_iff (N + 1)).mpr hbase).congr fun n ↦ ?_
  push_cast; ring_nf

private lemma summable_rpow_mul_exp_neg_rpow {r L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) * Real.exp (-L * ((n + 1 : ℝ) ^ p)) := by
  have hlo := (isLittleO_rpow_exp_pos_mul_atTop ((r + 1) / p) hL).bound zero_lt_one
  obtain ⟨B, hB⟩ := eventually_atTop.mp hlo
  have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ p)) atTop atTop :=
    (tendsto_rpow_atTop hp).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (eventually_ge_atTop (max B 1)))
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_nat_add_rpow_neg_two N)
  have hn_pos : (0 : ℝ) < ((n + N : ℕ) + 1 : ℝ) := by positivity
  have hu_ge : max B 1 ≤ ((n + N : ℕ) + 1 : ℝ) ^ p := by
    simpa [Nat.cast_add, Nat.cast_one] using hN (n + N) (Nat.le_add_left N n)
  have hu_pos : 0 < ((n + N : ℕ) + 1 : ℝ) ^ p :=
    zero_lt_one.trans_le ((le_max_right B 1).trans hu_ge)
  have hbound := hB (((n + N : ℕ) + 1 : ℝ) ^ p) ((le_max_left B 1).trans hu_ge)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu_pos.le _),
    Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.rpow_mul hn_pos.le,
    mul_div_cancel₀ _ hp.ne'] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound
    (Real.exp_pos (-L * (((n + N : ℕ) + 1 : ℝ) ^ p))).le
  have hexp_cancel :
      Real.exp (L * (((n + N : ℕ) + 1 : ℝ) ^ p)) *
        Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p)) = 1 := by
    rw [← Real.exp_add,
      show L * (((n + N : ℕ) + 1 : ℝ) ^ p) + -L * (((n + N : ℕ) + 1 : ℝ) ^ p) = 0 by ring,
      Real.exp_zero]
  have hrpow_split :
      ((n + N : ℕ) + 1 : ℝ) ^ (r + 1) =
        ((n + N : ℕ) + 1 : ℝ) ^ (r - 1) * ((n + N : ℕ) + 1 : ℝ) ^ (2 : ℝ) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  rw [hexp_cancel] at hmul
  rw [hrpow_split] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hn_pos.le (-2 : ℝ))
  have hrpow_inv :
      ((n + N : ℕ) + 1 : ℝ) ^ (2 : ℝ) * ((n + N : ℕ) + 1 : ℝ) ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
  have hreassoc :
      ((n + N : ℕ) + 1 : ℝ) ^ (r - 1) * ((n + N : ℕ) + 1 : ℝ) ^ (2 : ℝ) *
        Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p)) *
        ((n + N : ℕ) + 1 : ℝ) ^ (-2 : ℝ) =
      ((n + N : ℕ) + 1 : ℝ) ^ (r - 1) * Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p)) *
        (((n + N : ℕ) + 1 : ℝ) ^ (2 : ℝ) * ((n + N : ℕ) + 1 : ℝ) ^ (-2 : ℝ)) := by ring
  calc ((n + N : ℕ) + 1 : ℝ) ^ (r - 1) * Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p))
      = (((n + N : ℕ) + 1 : ℝ) ^ (r - 1) * ((n + N : ℕ) + 1 : ℝ) ^ (2 : ℝ) *
          Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p))) *
          ((n + N : ℕ) + 1 : ℝ) ^ (-2 : ℝ) := by
        rw [hreassoc, hrpow_inv, mul_one]
    _ ≤ 1 * ((n + N : ℕ) + 1 : ℝ) ^ (-2 : ℝ) := hmul2
    _ = ((n + N : ℕ) + 1 : ℝ) ^ (-2 : ℝ) := one_mul _

private lemma tendsto_width_nhdsGT_zero {a b : ℝ → ℝ} {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus)) :
    Tendsto (fun x ↦ max (b x - a x) (b (-x) - a (-x))) (𝓝[>] 0)
      (𝓝 (max (b_plus - a_plus) (b_minus - a_minus))) := by
  have hneg0 : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hneg0, eventually_nhdsWithin_of_forall fun _ hx ↦ neg_lt_zero.mpr hx⟩
  exact (hb_plus.sub ha_plus).max ((hb_minus.comp hneg).sub (ha_minus.comp hneg))

/-- **Corollary 1** (Ferger `arXiv:2311.17623v1`, `(40)`–`(43)`):
polynomial `r`-complete convergence rate `sup_{k ≥ n} |m̂_k - m| = o(n^{-γ})` `P`-`r`-completely
for all `γ < 1 / 2` and all `r : ℝ` (in particular all `r > 0`) under a linear right-derivative
lower bound at `m`. -/
theorem convergesRCompletely_of_linearRightDerivLowerBound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus))
    {c δ : ℝ} (hlb : HasLinearRightDerivLowerBound (criterionFun Q h t₀) m c δ)
    {γ r : ℝ} (hγ : γ < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
      P.real {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |smallestConvexMEstimator h t₀ X k ω - m|} := by
  have hpos_case : ∀ {γ' : ℝ}, 0 < γ' → γ' < 1 / 2 →
      Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
        P.real {ω | ∃ k ≥ n,
          ε < ((n + 1 : ℝ) ^ γ') * |smallestConvexMEstimator h t₀ X k ω - m|} := by
    intro γ' hγ'_pos hγ'_lt
    have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
    obtain ⟨hc_pos, hδ_pos, hlb_bound⟩ := hlb
    set A : ℝ → ℝ := fun x ↦ max (b x - a x) (b (-x) - a (-x))
    set A₁ : ℝ := max (max (b_plus - a_plus) (b_minus - a_minus)) 1 + 1
    have hA₁_pos : 0 < A₁ := by positivity
    have hA_lim_lt : max (b_plus - a_plus) (b_minus - a_minus) < A₁ :=
      lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    let x : ℕ → ℝ := fun n ↦ ε * ((n + 1 : ℝ) ^ (-γ'))
    have hx_pos : ∀ n : ℕ, 0 < x n := fun n ↦ by positivity
    have hx_tend : Tendsto x atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ε * 0 := (mul_zero ε).symm
      rw [h0]
      exact tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hγ'_pos).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    have hx_nhdsGT : Tendsto x atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx_tend, Eventually.of_forall hx_pos⟩
    have hev_δ : ∀ᶠ n : ℕ in atTop, x n ≤ δ := hx_tend.eventually (eventually_le_nhds hδ_pos)
    have hev_A : ∀ᶠ n : ℕ in atTop, A (x n) ≤ A₁ :=
      ((tendsto_width_nhdsGT_zero ha_plus ha_minus hb_plus hb_minus).comp hx_nhdsGT).eventually
        (eventually_le_nhds hA_lim_lt)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_δ.and hev_A)
    let N : ℕ := max 1 N₀
    let p : ℝ := 1 - 2 * γ'
    have hp_pos : 0 < p := by dsimp [p]; linarith
    let L : ℝ := A₁ ^ (-2 : ℝ) * c ^ 2 * ε ^ 2
    have hL_pos : 0 < L := by positivity
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le
      (f := fun n : ℕ ↦ 2 *
        (((n + N : ℕ) + 1 : ℝ) ^ (r - 1) * Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p))))
      (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((summable_rpow_mul_exp_neg_rpow hL_pos hp_pos).comp_injective
        (fun i j hij ↦ by omega)).mul_left 2)
    have hnN : N₀ ≤ n + N := (le_max_right 1 N₀).trans (Nat.le_add_left N n)
    have hn1 : 1 ≤ n + N := (le_max_left 1 N₀).trans (Nat.le_add_left N n)
    obtain ⟨hx_le_δ, hA_le⟩ := hN₀ (n + N) hnN
    have hn_pos : (0 : ℝ) < ((n + N : ℕ) + 1 : ℝ) := by positivity
    have hev_eq :
        {ω | ∃ k ≥ n + N, ε < (((n + N : ℕ) + 1 : ℝ) ^ γ') *
          |smallestConvexMEstimator h t₀ X k ω - m|} =
        {ω | ∃ k ≥ n + N, x (n + N) < |smallestConvexMEstimator h t₀ X k ω - m|} := by
      ext ω
      simp only [mem_ofPred_eq, x]
      constructor <;> rintro ⟨k, hk, hlt⟩ <;> refine ⟨k, hk, ?_⟩
      · have hmul := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hn_pos (-γ'))
        rwa [mul_comm (((n + N : ℕ) + 1 : ℝ) ^ (-γ')) ε, ← mul_assoc,
          ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
      · have hmul := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hn_pos γ')
        rwa [← mul_assoc, mul_comm (((n + N : ℕ) + 1 : ℝ) ^ γ') ε, mul_assoc,
          ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    rw [hev_eq]
    have htail := sup_abs_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
      hemp hbdd hn1 (hx_pos (n + N))
    have hA_xn_pos : 0 < A (x (n + N)) :=
      lt_max_of_lt_left (sub_pos.mpr (hbdd (x (n + N)) (hx_pos (n + N)).ne').1)
    have hinv : A₁ ^ (-2 : ℝ) ≤ (A (x (n + N))) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hA_xn_pos hA_le (by norm_num)
    have hdlb : c * x (n + N) ≤
        min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
          (-rightDeriv (criterionFun Q h t₀) (m - x (n + N))) :=
      min_rightDeriv_ge_of_linearLowerBound hM_cvx hm ⟨hc_pos, hδ_pos, hlb_bound⟩
        ⟨hx_pos (n + N), hx_le_δ⟩
    have hsq_le : (c * x (n + N)) ^ 2 ≤
        (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
          (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc_pos.le (hx_pos (n + N)).le) hdlb 2
    have hn_half : (1 / 2 : ℝ) * (((n + N : ℕ) + 1 : ℝ)) ≤ ((n + N : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast hn1
      push_cast at this ⊢; linarith
    have hexp_ge : L * (((n + N : ℕ) + 1 : ℝ) ^ p) ≤
        2 * (A (x (n + N))) ^ (-2 : ℝ) * ((n + N : ℕ) : ℝ) *
          (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
            (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ 2 := by
      have h1 : A₁ ^ (-2 : ℝ) * (((n + N : ℕ) + 1 : ℝ)) * (c * x (n + N)) ^ 2 ≤
          2 * (A (x (n + N))) ^ (-2 : ℝ) * ((n + N : ℕ) : ℝ) *
            (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
              (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ 2 := by
        have hstep1 : A₁ ^ (-2 : ℝ) * (((n + N : ℕ) + 1 : ℝ)) ≤
            2 * (A (x (n + N))) ^ (-2 : ℝ) * ((n + N : ℕ) : ℝ) := by
          have := mul_le_mul hinv hn_half (by positivity) (Real.rpow_nonneg hA_xn_pos.le _)
          linarith
        exact mul_le_mul hstep1 hsq_le (sq_nonneg _) (by positivity)
      refine (le_of_eq ?_).trans h1
      dsimp [L, x, p]
      have hrpow_sq : (((n + N : ℕ) + 1 : ℝ) ^ (-γ')) ^ 2 =
          ((n + N : ℕ) + 1 : ℝ) ^ (-2 * γ') := by
        rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      have hrpow_prod : (((n + N : ℕ) + 1 : ℝ)) * (((n + N : ℕ) + 1 : ℝ) ^ (-2 * γ')) =
          ((n + N : ℕ) + 1 : ℝ) ^ (1 - 2 * γ') := by
        calc (((n + N : ℕ) + 1 : ℝ)) * (((n + N : ℕ) + 1 : ℝ) ^ (-2 * γ'))
            = ((n + N : ℕ) + 1 : ℝ) ^ (1 : ℝ) * ((n + N : ℕ) + 1 : ℝ) ^ (-2 * γ') := by
              rw [Real.rpow_one]
          _ = ((n + N : ℕ) + 1 : ℝ) ^ (1 + -2 * γ') := (Real.rpow_add hn_pos 1 (-2 * γ')).symm
          _ = ((n + N : ℕ) + 1 : ℝ) ^ (1 - 2 * γ') := by congr 1; ring
      calc A₁ ^ (-2 : ℝ) * c ^ 2 * ε ^ 2 * ((n + N : ℕ) + 1 : ℝ) ^ (1 - 2 * γ')
          = A₁ ^ (-2 : ℝ) * (c ^ 2 * ε ^ 2 *
              (((n + N : ℕ) + 1 : ℝ) * (((n + N : ℕ) + 1 : ℝ) ^ (-2 * γ')))) := by
            rw [hrpow_prod]; ring
        _ = A₁ ^ (-2 : ℝ) * ((n + N : ℕ) + 1 : ℝ) *
              (c * (ε * ((n + N : ℕ) + 1 : ℝ) ^ (-γ'))) ^ 2 := by
            rw [← hrpow_sq]; ring
    have hexp_le :
        2 * Real.exp (-2 * (A (x (n + N))) ^ (-2 : ℝ) * ((n + N : ℕ) : ℝ) *
          (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
            (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ 2) ≤
        2 * Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    calc ((n + N : ℕ) + 1 : ℝ) ^ (r - 1) *
          P.real {ω | ∃ k ≥ n + N, x (n + N) < |smallestConvexMEstimator h t₀ X k ω - m|}
        ≤ ((n + N : ℕ) + 1 : ℝ) ^ (r - 1) *
            (2 * Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p))) :=
          mul_le_mul_of_nonneg_left (htail.trans hexp_le) (Real.rpow_nonneg hn_pos.le _)
      _ = 2 * (((n + N : ℕ) + 1 : ℝ) ^ (r - 1) *
            Real.exp (-L * (((n + N : ℕ) + 1 : ℝ) ^ p))) := by ring
  by_cases hγ_pos : 0 < γ
  · exact hpos_case hγ_pos hγ
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hpos_case (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2))
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
    rintro ω ⟨k, hk, hlt⟩
    refine ⟨k, hk, hlt.trans_le ?_⟩
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (abs_nonneg _)

/-- **Almost sure polynomial convergence rate** (Ferger `arXiv:2311.17623v1`, Section 5,
lines 499–500): under the assumptions of Corollary 1,
`((n + 1 : ℝ) ^ γ) * sup_{k ≥ n} |m̂_k - m| → 0` `P`-almost surely for every `γ < 1 / 2`. -/
theorem ae_tendsto_rpow_mul_sup_abs_sub_zero
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus))
    {c δ : ℝ} (hlb : HasLinearRightDerivLowerBound (criterionFun Q h t₀) m c δ)
    {γ : ℝ} (hγ : γ < 1 / 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ γ) *
      ⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h t₀ X k.1 ω - m|) atTop (𝓝 0) := by
  let E : ℕ → ℕ → Set Ω := fun j n ↦
    {ω | ∃ k ≥ n, (1 / ((j + 1 : ℕ) : ℝ)) <
      ((n + 1 : ℝ) ^ γ) * |smallestConvexMEstimator h t₀ X k ω - m|}
  have hsum : ∀ j : ℕ, Summable fun n : ℕ ↦ P.real (E j n) := by
    intro j
    have h1 := convergesRCompletely_of_linearRightDerivLowerBound hmeas hcvx hint hm hX hindep
      hlaw hemp hbdd ha_plus ha_minus hb_plus hb_minus hlb hγ (r := 1)
      (by positivity : (0 : ℝ) < 1 / ((j + 1 : ℕ) : ℝ))
    simpa [E] using h1
  have hnull : ∀ j : ℕ, P (limsup (E j) atTop) = 0 := fun j ↦
    measure_limsup_atTop_eq_zero (tsum_measure_ne_top_of_summable_real (hsum j))
  filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null hnull)] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have hj' : 1 / ((j + 1 : ℕ) : ℝ) < ε := by simpa [Nat.cast_add, Nat.cast_one] using hj
  have hev := eventually_notMem_of_notMem_limsup fun hmem ↦ hω (mem_iUnion.mpr ⟨j, hmem⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnot_mem := hN n hn
  simp only [E, mem_ofPred_eq, not_exists, not_and, not_lt] at hnot_mem
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) ^ γ := Real.rpow_pos_of_pos (by positivity) γ
  have hpt_le : ∀ k : {k : ℕ // n ≤ k},
      |smallestConvexMEstimator h t₀ X k.1 ω - m| ≤
        (1 / ((j + 1 : ℕ) : ℝ)) / ((n + 1 : ℝ) ^ γ) :=
    fun k ↦ (le_div_iff₀' hn_pos).mpr (hnot_mem k.1 k.2)
  have hsup_le :
      (⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h t₀ X k.1 ω - m|) ≤
        (1 / ((j + 1 : ℕ) : ℝ)) / ((n + 1 : ℝ) ^ γ) :=
    ciSup_le hpt_le
  have hbdd_sup :
      BddAbove (Set.range fun k : {k : ℕ // n ≤ k} ↦
        |smallestConvexMEstimator h t₀ X k.1 ω - m|) :=
    ⟨(1 / ((j + 1 : ℕ) : ℝ)) / ((n + 1 : ℝ) ^ γ), Set.forall_mem_range.mpr hpt_le⟩
  have hsup_nn :
      0 ≤ ⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h t₀ X k.1 ω - m| :=
    (abs_nonneg _).trans (le_ciSup hbdd_sup ⟨n, le_rfl⟩)
  have hprod_nn :
      0 ≤ ((n + 1 : ℝ) ^ γ) *
        ⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h t₀ X k.1 ω - m| :=
    mul_nonneg hn_pos.le hsup_nn
  have hprod_le :
      ((n + 1 : ℝ) ^ γ) *
        (⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h t₀ X k.1 ω - m|) ≤
        1 / ((j + 1 : ℕ) : ℝ) := by
    calc ((n + 1 : ℝ) ^ γ) *
            (⨆ k : {k : ℕ // n ≤ k}, |smallestConvexMEstimator h t₀ X k.1 ω - m|)
        ≤ ((n + 1 : ℝ) ^ γ) * ((1 / ((j + 1 : ℕ) : ℝ)) / ((n + 1 : ℝ) ^ γ)) :=
          mul_le_mul_of_nonneg_left hsup_le hn_pos.le
      _ = 1 / ((j + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn]
  exact hprod_le.trans_lt hj'

end PolynomialRate

/-! ### 3. Law of the iterated-log-scale bound (`Corollary 2`, `(44)`) -/

section LogRate

private lemma tendsto_sqrt_log_mul_rpow_neg_half :
    Tendsto (fun y : ℝ ↦ Real.sqrt (Real.log y) * y ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (pow_pos (half_pos hε) 2))
  refine ⟨max B 1, fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ y := (le_max_right B 1).trans hy
  have hy_pos : 0 < y := zero_lt_one.trans_le hy1
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
  have h1 := hB y ((le_max_left B 1).trans hy)
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.rpow_nonneg hy_pos.le _)] at h1
  have hsqrt : Real.sqrt (Real.log y) ≤ (ε / 2) * y ^ (1 / 4 : ℝ) := by
    calc Real.sqrt (Real.log y)
        ≤ Real.sqrt ((ε / 2) ^ 2 * y ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt h1
      _ = (ε / 2) * (y ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (half_pos hε).le, Real.sqrt_eq_rpow]
      _ = (ε / 2) * y ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hy_pos.le]; norm_num
  have hprod : Real.sqrt (Real.log y) * y ^ (-(1 / 2 : ℝ)) ≤ (ε / 2) * y ^ (-(1 / 4 : ℝ)) := by
    calc Real.sqrt (Real.log y) * y ^ (-(1 / 2 : ℝ))
        ≤ ((ε / 2) * y ^ (1 / 4 : ℝ)) * y ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg hy_pos.le _)
      _ = (ε / 2) * (y ^ (1 / 4 : ℝ) * y ^ (-(1 / 2 : ℝ))) := by ring
      _ = (ε / 2) * y ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hy_pos]; congr 2; norm_num
  have hmul_le : (ε / 2) * y ^ (-(1 / 4 : ℝ)) ≤ ε / 2 := by
    have hrpow_le_one : y ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrpow_le_one (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hy_pos.le _))]
  exact (hprod.trans hmul_le).trans_lt (half_lt_self hε)

/-- **Corollary 2** (Ferger `arXiv:2311.17623v1`, `(44)`): under the assumptions
of `Corollary 1`, there exists `K > 0` such that `P`-almost surely
`sup_{k ≥ n} |m̂_k - m| ≤ K (n + 1)^{-1/2} \sqrt{\log (n + 1)}` for eventually all `n`. -/
theorem ae_eventually_sup_abs_le_sqrt_log
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {a_plus a_minus b_plus b_minus : ℝ}
    (ha_plus : Tendsto a (𝓝[>] 0) (𝓝 a_plus)) (ha_minus : Tendsto a (𝓝[<] 0) (𝓝 a_minus))
    (hb_plus : Tendsto b (𝓝[>] 0) (𝓝 b_plus)) (hb_minus : Tendsto b (𝓝[<] 0) (𝓝 b_minus))
    {c δ : ℝ} (hlb : HasLinearRightDerivLowerBound (criterionFun Q h t₀) m c δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k ≥ n,
      |smallestConvexMEstimator h t₀ X k ω - m| ≤
        K * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.log (n + 1)) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  obtain ⟨hc_pos, hδ_pos, hlb_bound⟩ := hlb
  set A : ℝ → ℝ := fun x ↦ max (b x - a x) (b (-x) - a (-x))
  set A₁ : ℝ := max (max (b_plus - a_plus) (b_minus - a_minus)) 1 + 1
  have hA₁_pos : 0 < A₁ := by positivity
  have hA_lim_lt : max (b_plus - a_plus) (b_minus - a_minus) < A₁ :=
    lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  let K : ℝ := max (2 * A₁ / c) 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, ?_⟩
  let x : ℕ → ℝ := fun n ↦ K * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.log (n + 1))
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = K * 0 := (mul_zero K).symm
    have hfn : x = fun n : ℕ ↦
        K * (Real.sqrt (Real.log (n + 1 : ℝ)) * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      ext n; dsimp [x]; ring
    rw [hfn, h0]
    exact tendsto_const_nhds.mul (tendsto_sqrt_log_mul_rpow_neg_half.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hx_pos_ge1 : ∀ n ≥ 1, 0 < x n := by
    intro n hn
    have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    dsimp [x]; positivity
  have hx_nhdsGT : Tendsto x atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx_tend, eventually_atTop.mpr ⟨1, fun n hn ↦ hx_pos_ge1 n hn⟩⟩
  have hev_δ : ∀ᶠ n : ℕ in atTop, x n ≤ δ := hx_tend.eventually (eventually_le_nhds hδ_pos)
  have hev_A : ∀ᶠ n : ℕ in atTop, A (x n) ≤ A₁ :=
    ((tendsto_width_nhdsGT_zero ha_plus ha_minus hb_plus hb_minus).comp hx_nhdsGT).eventually
      (eventually_le_nhds hA_lim_lt)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_δ.and hev_A)
  let N : ℕ := max 1 N₀
  let E : ℕ → Set Ω := fun n ↦ {ω | ∃ k ≥ n, x n < |smallestConvexMEstimator h t₀ X k ω - m|}
  have hsum_E : Summable fun n : ℕ ↦ P.real (E n) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((summable_nat_add_rpow_neg_two N).mul_left 2)
    have hnN : N₀ ≤ n + N := (le_max_right 1 N₀).trans (Nat.le_add_left N n)
    have hn1 : 1 ≤ n + N := (le_max_left 1 N₀).trans (Nat.le_add_left N n)
    obtain ⟨hx_le_δ, hA_le⟩ := hN₀ (n + N) hnN
    have hn_pos : (0 : ℝ) < ((n + N : ℕ) + 1 : ℝ) := by positivity
    have htail := sup_abs_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
      hemp hbdd hn1 (hx_pos_ge1 (n + N) hn1)
    have hA_xn_pos : 0 < A (x (n + N)) :=
      lt_max_of_lt_left (sub_pos.mpr (hbdd (x (n + N)) (hx_pos_ge1 (n + N) hn1).ne').1)
    have hinv : A₁ ^ (-2 : ℝ) ≤ (A (x (n + N))) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hA_xn_pos hA_le (by norm_num)
    have hdlb : c * x (n + N) ≤
        min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
          (-rightDeriv (criterionFun Q h t₀) (m - x (n + N))) :=
      min_rightDeriv_ge_of_linearLowerBound hM_cvx hm ⟨hc_pos, hδ_pos, hlb_bound⟩
        ⟨hx_pos_ge1 (n + N) hn1, hx_le_δ⟩
    have hsq_le : (c * x (n + N)) ^ 2 ≤
        (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
          (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc_pos.le (hx_pos_ge1 (n + N) hn1).le) hdlb 2
    have hn_half : (1 / 2 : ℝ) * (((n + N : ℕ) + 1 : ℝ)) ≤ ((n + N : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast hn1
      push_cast at this ⊢; linarith
    have hlog_nn : 0 ≤ Real.log (((n + N : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + N + 1))
    have hx_sq : (((n + N : ℕ) : ℝ) + 1) * (x (n + N)) ^ 2 =
        K ^ 2 * Real.log (((n + N : ℕ) : ℝ) + 1) := by
      dsimp [x]
      have hrpow_sq : ((((n + N : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2 =
          (((n + N : ℕ) : ℝ) + 1)⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
          Real.rpow_neg_one]
      calc (((n + N : ℕ) : ℝ) + 1) *
              (K * (((n + N : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (Real.log (((n + N : ℕ) : ℝ) + 1))) ^ 2
          = K ^ 2 * ((((n + N : ℕ) : ℝ) + 1) *
              ((((n + N : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2) *
              (Real.sqrt (Real.log (((n + N : ℕ) : ℝ) + 1))) ^ 2 := by ring
        _ = K ^ 2 * ((((n + N : ℕ) : ℝ) + 1) * (((n + N : ℕ) : ℝ) + 1)⁻¹) *
              Real.log (((n + N : ℕ) : ℝ) + 1) := by
            rw [hrpow_sq, Real.sq_sqrt hlog_nn]
        _ = K ^ 2 * Real.log (((n + N : ℕ) : ℝ) + 1) := by
            rw [mul_inv_cancel₀ hn_pos.ne', mul_one]
    have hconst_ge : 2 ≤ A₁ ^ (-2 : ℝ) * c ^ 2 * K ^ 2 := by
      have hK_mul : 2 * A₁ ≤ c * K := by
        have h1 := (div_le_iff₀ hc_pos).mp (le_max_left (2 * A₁ / c) 1)
        linarith [mul_comm K c]
      have hsq : 4 * A₁ ^ 2 ≤ c ^ 2 * K ^ 2 := by nlinarith
      have hA_inv : A₁ ^ (-2 : ℝ) * A₁ ^ 2 = 1 := by
        rw [Real.rpow_neg hA₁_pos.le, Real.rpow_two, inv_mul_cancel₀ (sq_pos_of_pos hA₁_pos).ne']
      calc (2 : ℝ) ≤ 4 * 1 := by norm_num
        _ = A₁ ^ (-2 : ℝ) * (4 * A₁ ^ 2) := by rw [← hA_inv]; ring
        _ ≤ A₁ ^ (-2 : ℝ) * (c ^ 2 * K ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hA₁_pos.le _)
        _ = A₁ ^ (-2 : ℝ) * c ^ 2 * K ^ 2 := by ring
    have hexp_ge : 2 * Real.log (((n + N : ℕ) : ℝ) + 1) ≤
        2 * (A (x (n + N))) ^ (-2 : ℝ) * ((n + N : ℕ) : ℝ) *
          (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
            (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ 2 := by
      have h1 : A₁ ^ (-2 : ℝ) * (((n + N : ℕ) : ℝ) + 1) * (c * x (n + N)) ^ 2 ≤
          2 * (A (x (n + N))) ^ (-2 : ℝ) * ((n + N : ℕ) : ℝ) *
            (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
              (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ 2 := by
        have hstep1 : A₁ ^ (-2 : ℝ) * (((n + N : ℕ) : ℝ) + 1) ≤
            2 * (A (x (n + N))) ^ (-2 : ℝ) * ((n + N : ℕ) : ℝ) := by
          have := mul_le_mul hinv hn_half (by positivity) (Real.rpow_nonneg hA_xn_pos.le _)
          linarith
        exact mul_le_mul hstep1 hsq_le (sq_nonneg _) (by positivity)
      calc 2 * Real.log (((n + N : ℕ) : ℝ) + 1)
          ≤ (A₁ ^ (-2 : ℝ) * c ^ 2 * K ^ 2) * Real.log (((n + N : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right hconst_ge hlog_nn
        _ = A₁ ^ (-2 : ℝ) * c ^ 2 * (K ^ 2 * Real.log (((n + N : ℕ) : ℝ) + 1)) := by ring
        _ = A₁ ^ (-2 : ℝ) * (((n + N : ℕ) : ℝ) + 1) * (c * x (n + N)) ^ 2 := by
            rw [← hx_sq]; ring
        _ ≤ _ := h1
    have hexp_le :
        2 * Real.exp (-2 * (A (x (n + N))) ^ (-2 : ℝ) * ((n + N : ℕ) : ℝ) *
          (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
            (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ 2) ≤
        2 * (((n + N : ℕ) + 1 : ℝ) ^ (-2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
    exact htail.trans hexp_le
  have hnull : P (limsup E atTop) = 0 :=
    measure_limsup_atTop_eq_zero (tsum_measure_ne_top_of_summable_real hsum_E)
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
  refine (eventually_notMem_of_notMem_limsup hω).mono fun n hn k hk ↦ ?_
  simp only [E, mem_ofPred_eq, not_exists, not_and, not_lt, x] at hn
  exact hn k hk

end LogRate

/-! ### 4. Strassen `r`-quick convergence (`Section 5`, `(45)`, `Corollary 3`) -/

section RQuickConvergence

/-- Last exit time `L_ε` in `ℕ∞` (Ferger `arXiv:2311.17623v1`, Section 5, `(45)`), using
1-based index `k + 1` so `L_ε = 0` when `{k | ε < |Z_k - m|} = ∅`, `L_ε = k + 1` for the
largest `k` with `ε < |Z_k - m|`, and `L_ε = ⊤` when `{k | ε < |Z_k - m|}` is infinite. -/
noncomputable def lastExitTime {Ω : Type*} (Z : ℕ → Ω → ℝ) (m ε : ℝ) (ω : Ω) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : ε < |Z k ω - m|), ((k + 1 : ℕ) : ℕ∞)

/-- **Equation `(45)`** (integer threshold form): for `N ≥ 1`, `L_ε < N` iff
`|Z_k - m| ≤ ε` for all `k` with `N ≤ k + 1` (equivalently `k ≥ N - 1`). -/
theorem lastExitTime_lt_coe_iff {Ω : Type*} (Z : ℕ → Ω → ℝ) (m ε : ℝ) (ω : Ω)
    {N : ℕ} (hN : 1 ≤ N) :
    lastExitTime Z m ε ω < (N : ℕ∞) ↔ ∀ k : ℕ, N ≤ k + 1 → |Z k ω - m| ≤ ε := by
  constructor
  · intro hlt k hk
    by_contra hgt
    push Not at hgt
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω :=
      le_iSup₂ (f := fun (j : ℕ) (_ : ε < |Z j ω - m|) ↦ ((j + 1 : ℕ) : ℕ∞)) k hgt
    have hlt_nat : k + 1 < N := Nat.cast_lt.mp (hle.trans_lt hlt)
    omega
  · intro hall
    have hle_pred : lastExitTime Z m ε ω ≤ ((N - 1 : ℕ) : ℕ∞) := by
      refine iSup₂_le fun k hk ↦ Nat.cast_le.mpr ?_
      have hk_lt : k + 1 < N := by
        by_contra hge
        push Not at hge
        exact not_le_of_gt hk (hall k hge)
      omega
    exact hle_pred.trans_lt (Nat.cast_lt.mpr (by omega))

/-- Negated form of `(45)`: for `N ≥ 1`, `N ≤ L_ε` iff `∃ k, N ≤ k + 1 ∧ ε < |Z_k - m|`. -/
theorem coe_le_lastExitTime_iff {Ω : Type*} (Z : ℕ → Ω → ℝ) (m ε : ℝ) (ω : Ω)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℕ∞) ≤ lastExitTime Z m ε ω ↔ ∃ k : ℕ, N ≤ k + 1 ∧ ε < |Z k ω - m| := by
  rw [← not_lt, lastExitTime_lt_coe_iff Z m ε ω hN]
  push Not
  rfl

/-- **Equation `(45)`** (Ferger `arXiv:2311.17623v1`): for every `z > 0`,
`L_ε < ⌈z⌉₊ ↔ ∀ k, ⌈z⌉₊ ≤ k + 1 → |Z_k - m| ≤ ε`. -/
theorem lastExitTime_lt_natCeil_iff {Ω : Type*} (Z : ℕ → Ω → ℝ) (m ε : ℝ) (ω : Ω)
    {z : ℝ} (hz : 0 < z) :
    lastExitTime Z m ε ω < (⌈z⌉₊ : ℕ∞) ↔ ∀ k : ℕ, ⌈z⌉₊ ≤ k + 1 → |Z k ω - m| ≤ ε :=
  lastExitTime_lt_coe_iff Z m ε ω (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz).ne')

/-- Strassen `r`-quick convergence `Z_n → m` `P`-`r`-quickly (Strassen 1967; Ferger
`arXiv:2311.17623v1`, Section 5): for every `ε > 0`, `L_ε < ∞` `P`-a.s. and `𝔼[L_ε^r] < ∞`. -/
def ConvergesRQuickly {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ) (Z : ℕ → Ω → ℝ) (m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ᵐ ω ∂P, lastExitTime Z m ε ω ≠ ⊤) ∧
      Integrable (fun ω ↦ ((lastExitTime Z m ε ω).toNat : ℝ) ^ r) P

/-- Definitional unfolding of `ConvergesRQuickly`. -/
theorem convergesRQuickly_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (r : ℝ) (Z : ℕ → Ω → ℝ) (m : ℝ) :
    ConvergesRQuickly P r Z m ↔
      ∀ ε : ℝ, 0 < ε →
        (∀ᵐ ω ∂P, lastExitTime Z m ε ω ≠ ⊤) ∧
          Integrable (fun ω ↦ ((lastExitTime Z m ε ω).toNat : ℝ) ^ r) P :=
  Iff.rfl

private lemma aemeasurable_smallestConvexMEstimator
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω}
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) {t₀ : ℝ}
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω))) (k : ℕ) :
    AEMeasurable (smallestConvexMEstimator h t₀ X k) P := by
  by_cases hk : k = 0
  · subst hk
    have hconst : smallestConvexMEstimator h t₀ X 0 = fun _ ↦ smallestArgmin (fun _ ↦ 0) := by
      ext ω; simp only [smallestConvexMEstimator_def]; congr 1; ext t; simp [empiricalCriterion_def]
    rw [hconst]; exact aemeasurable_const
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    suffices hnull : NullMeasurable (smallestConvexMEstimator h t₀ X k) P from hnull.aemeasurable
    intro s hs
    have hgen : MeasurableSet[MeasurableSpace.generateFrom (Set.range Set.Ioi)] s := by
      rwa [← borel_eq_generateFrom_Ioi]
    refine MeasurableSpace.generateFrom_induction
      (p := fun u _ ↦ NullMeasurableSet ((smallestConvexMEstimator h t₀ X k) ⁻¹' u) P)
      (range Ioi) ?_ ?_ ?_ ?_ s hgen
    · rintro _ ⟨t, rfl⟩ _
      have hrd_meas : Measurable (fun ω ↦ rightDeriv (empiricalCriterion h t₀ X k ω) t) := by
        have heq : (fun ω ↦ rightDeriv (empiricalCriterion h t₀ X k ω) t) =
            fun ω ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) t := by
          ext ω; exact rightDeriv_empiricalCriterion h t₀ X hcvx k ω t
        rw [heq]
        exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦
          (measurable_rightDeriv hmeas hcvx t).comp (hX i))
      have hae_set : (smallestConvexMEstimator h t₀ X k) ⁻¹' Ioi t =ᵐ[P]
          {ω | rightDeriv (empiricalCriterion h t₀ X k ω) t < 0} := by
        filter_upwards [hemp k hk1] with ω hω
        simp only [mem_preimage, mem_Ioi, smallestConvexMEstimator_def]
        exact lt_smallestArgmin_iff_rightDeriv_neg
          (convexOn_empiricalCriterion h t₀ X hcvx k ω) hω.1 hω.2 t
      exact (hrd_meas measurableSet_Iio).nullMeasurableSet.congr hae_set.symm
    · exact nullMeasurableSet_empty
    · intro u _ ih; exact ih.compl
    · intro f _ ih
      rw [Set.preimage_iUnion]
      exact NullMeasurableSet.iUnion ih

private lemma aemeasurable_lastExitTime
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P) (m ε : ℝ) :
    AEMeasurable (lastExitTime Z m ε) P := by
  suffices hnull : NullMeasurable (lastExitTime Z m ε) P from hnull.aemeasurable
  have hge_null : ∀ N : ℕ, 1 ≤ N → NullMeasurableSet {ω | (N : ℕ∞) ≤ lastExitTime Z m ε ω} P := by
    intro N hN1
    have heq : {ω | (N : ℕ∞) ≤ lastExitTime Z m ε ω} =
        ⋃ (k : ℕ) (_ : N ≤ k + 1), {ω | ε < |Z k ω - m|} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      exact coe_le_lastExitTime_iff Z m ε ω hN1
    rw [heq]
    refine NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦ ?_
    exact ((continuous_abs.measurable.comp (measurable_id.sub measurable_const)).comp_aemeasurable
      (hZ k)).nullMeasurable measurableSet_Ioi
  have hpt_null : ∀ x : ℕ∞, NullMeasurableSet ((lastExitTime Z m ε) ⁻¹' {x}) P := by
    intro x
    induction x with
    | top =>
      have heq : (lastExitTime Z m ε) ⁻¹' {⊤} =
          ⋂ n : ℕ, {ω | ((n + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
        refine ⟨fun h n ↦ by simp [h], fun hall ↦ ?_⟩
        by_contra hne
        have h1 := hall (lastExitTime Z m ε ω).toNat
        rw [← ENat.natCast_toNat hne] at h1
        have h2 : (lastExitTime Z m ε ω).toNat + 1 ≤ (lastExitTime Z m ε ω).toNat :=
          Nat.cast_le.mp h1
        omega
      rw [heq]
      exact NullMeasurableSet.iInter fun n ↦ hge_null (n + 1) (Nat.le_add_left 1 n)
    | coe n =>
      by_cases hn : n = 0
      · subst hn
        have heq : (lastExitTime Z m ε) ⁻¹' {((0 : ℕ) : ℕ∞)} =
            {ω | (1 : ℕ∞) ≤ lastExitTime Z m ε ω}ᶜ := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq, not_le]
          refine ⟨fun h ↦ by simp [h], fun hlt ↦ ?_⟩
          cases hval : lastExitTime Z m ε ω with
          | top => rw [hval] at hlt; exact absurd hlt (not_lt.mpr le_top)
          | coe k =>
            rw [hval] at hlt
            have hk0 : k = 0 := by have : k < 1 := Nat.cast_lt.mp hlt; omega
            subst hk0; rfl
        rw [heq]; exact (hge_null 1 le_rfl).compl
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have heq : (lastExitTime Z m ε) ⁻¹' {(n : ℕ∞)} =
            {ω | (n : ℕ∞) ≤ lastExitTime Z m ε ω} \
              {ω | ((n + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω} := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff]
          refine ⟨fun h ↦ ?_, ?_⟩
          · change (n : ℕ∞) ≤ lastExitTime Z m ε ω ∧ ¬ (((n + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω)
            rw [h]; exact ⟨le_rfl, not_le.mpr (Nat.cast_lt.mpr (by omega))⟩
          · rintro ⟨hle, hlt⟩
            change (n : ℕ∞) ≤ lastExitTime Z m ε ω at hle
            change ¬ (((n + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω) at hlt
            cases hval : lastExitTime Z m ε ω with
            | top => rw [hval] at hlt; exact absurd le_top hlt
            | coe k =>
              rw [hval] at hle hlt
              have h1 : n ≤ k := Nat.cast_le.mp hle
              have h2 : k < n + 1 := Nat.cast_lt.mp (not_le.mp hlt)
              have h3 : k = n := by omega
              subst h3; rfl
        rw [heq]; exact (hge_null n hn1).diff (hge_null (n + 1) (by omega))
  intro s _
  have hunion : (lastExitTime Z m ε) ⁻¹' s = ⋃ x ∈ s, (lastExitTime Z m ε) ⁻¹' {x} := by
    ext ω; simp
  rw [hunion]
  exact NullMeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ hpt_null x

private lemma integrable_of_nonneg_of_summable_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hmeas : AEStronglyMeasurable Y P) (hnonneg : ∀ ω, 0 ≤ Y ω)
    (htail : Summable fun n : ℕ ↦ P.real {ω | ((n + 1 : ℕ) : ℝ) ≤ Y ω}) :
    Integrable Y P := by
  refine ⟨hmeas, ?_⟩
  let E : ℕ → Set Ω := fun n ↦ {ω | ((n + 1 : ℕ) : ℝ) ≤ Y ω}
  let E' : ℕ → Set Ω := fun n ↦ toMeasurable P (E n)
  have hE'_meas : ∀ n : ℕ, MeasurableSet (E' n) := fun n ↦ measurableSet_toMeasurable P (E n)
  have hpt : ∀ ω : Ω,
      ‖Y ω‖ₑ ≤ (1 : ℝ≥0∞) + ∑' n : ℕ, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [Real.eNorm_eq_ofReal (hnonneg ω)]
    let m : ℕ := ⌊Y ω⌋₊
    have hle_m : ENNReal.ofReal (Y ω) ≤ (m : ℝ≥0∞) + 1 := by
      have h1 : ENNReal.ofReal (Y ω) ≤ ENNReal.ofReal ((m : ℝ) + 1) :=
        ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one (Y ω)).le
      rwa [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one] at h1
    have hsum_ge : (m : ℝ≥0∞) ≤ ∑' n : ℕ, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      have hfin : ∑ n ∈ Finset.range m, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = (m : ℝ≥0∞) := by
        have hall : ∀ n ∈ Finset.range m, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := by
          intro n hn
          refine indicator_of_mem (subset_toMeasurable P (E n) ?_) _
          have hcast : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hn
          exact hcast.trans (Nat.floor_le (hnonneg ω))
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← hfin]
      exact sum_le_tsum (Finset.range m)
    calc ENNReal.ofReal (Y ω) ≤ (m : ℝ≥0∞) + 1 := hle_m
      _ = 1 + (m : ℝ≥0∞) := add_comm _ _
      _ ≤ 1 + ∑' n : ℕ, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := add_le_add_right hsum_ge 1
  have hlint_bound : (∫⁻ ω, ‖Y ω‖ₑ ∂P) ≤
      (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) + ∑' n : ℕ, ∫⁻ ω, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const,
      lintegral_tsum fun n ↦ (measurable_const.indicator (hE'_meas n)).aemeasurable]
  refine lt_of_le_of_lt hlint_bound (ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩)
  have heq : (fun n : ℕ ↦ ∫⁻ ω, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) =
      fun n : ℕ ↦ P (E n) := funext fun n ↦ by
    rw [lintegral_indicator_const (hE'_meas n), one_mul, measure_toMeasurable (E n)]
  rw [heq]
  exact lt_top_iff_ne_top.mpr (tsum_measure_ne_top_of_summable_real htail)

/-- **Corollary 3** (Ferger `arXiv:2311.17623v1`): when `m` is the unique
minimizer of `M`, `smallestConvexMEstimator` converges `P`-`r`-quickly to `m` for every
`r > 0`. -/
theorem convergesRQuickly_of_unique_argmin
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {a b : ℝ → ℝ} (hbdd : HasBoundedRightDeriv Q h m a b)
    {r : ℝ} (hr : 0 < r) :
    ConvergesRQuickly P r (smallestConvexMEstimator h t₀ X) m := by
  intro ε hε
  have hm : m ∈ argminSet (criterionFun Q h t₀) := huniq ▸ mem_singleton m
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  let L : Ω → ℕ∞ := lastExitTime (smallestConvexMEstimator h t₀ X) m ε
  have hcc := convergesCompletely_sup_smallestConvexMEstimator hmeas hcvx hint huniq hX hindep hlaw
    hemp hbdd hε
  have hae_fin : ∀ᵐ ω ∂P, L ω ≠ ⊤ := by
    have htop_zero : P.real {ω | L ω = ⊤} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine ge_of_tendsto' hcc.tendsto_atTop_zero fun n ↦ measureReal_mono fun ω hω ↦ ?_
      rw [mem_ofPred_eq] at hω ⊢
      have hge : ((n + 1 : ℕ) : ℕ∞) ≤ L ω := by simp [hω]
      obtain ⟨k, hk, hgt⟩ := (coe_le_lastExitTime_iff _ m ε ω (Nat.le_add_left 1 n)).mp hge
      exact ⟨k, by omega, hgt⟩
    rw [ae_iff]
    simp only [ne_eq, Decidable.not_not]
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp htop_zero
  refine ⟨hae_fin, ?_⟩
  let Y : Ω → ℝ := fun ω ↦ ((L ω).toNat : ℝ) ^ r
  have hY_meas : AEStronglyMeasurable Y P :=
    (Measurable.of_discrete (f := fun x : ℕ∞ ↦ (x.toNat : ℝ) ^ r).comp_aemeasurable
      (aemeasurable_lastExitTime
        (aemeasurable_smallestConvexMEstimator hmeas hcvx hX hemp) m ε)).aestronglyMeasurable
  set A : ℝ := max (b ε - a ε) (b (-ε) - a (-ε))
  set d : ℝ := min (rightDeriv (criterionFun Q h t₀) (m + ε))
    (-rightDeriv (criterionFun Q h t₀) (m - ε))
  have hA_pos : 0 < A := lt_max_of_lt_left (sub_pos.mpr (hbdd ε hε.ne').1)
  have hd_pos : 0 < d := min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hε
  set c : ℝ := 2 * A ^ (-2 : ℝ) * d ^ 2
  have hc_pos : 0 < c := by positivity
  refine integrable_of_nonneg_of_summable_tail hY_meas
    (fun ω ↦ Real.rpow_nonneg (Nat.cast_nonneg _) r) ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    ((summable_rpow_mul_exp_neg_rpow (r := 1) hc_pos (one_div_pos.mpr hr)).mul_left
      (2 * Real.exp c))
  simp only [sub_self, Real.rpow_zero, one_mul]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set z : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / r)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hn_pos (1 / r)
  have hceil_pos : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz_pos).ne'
  have hae_sub : {ω | ((n + 1 : ℕ) : ℝ) ≤ Y ω} ≤ᵐ[P]
      {ω | ∃ k ≥ ⌈z⌉₊ - 1, ε < |smallestConvexMEstimator h t₀ X k ω - m|} := by
    filter_upwards [hae_fin] with ω hω hle
    dsimp [Y] at hle
    have h1 : z ≤ ((L ω).toNat : ℝ) := by
      have hpow : (((n + 1 : ℕ) : ℝ) ^ (1 / r)) ≤ (((L ω).toNat : ℝ) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow hn_pos.le hle (one_div_nonneg.mpr hr.le)
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr.ne',
        Real.rpow_one] at hpow
    have h3 : (⌈z⌉₊ : ℕ∞) ≤ L ω := by
      rw [← ENat.natCast_toNat hω]; exact Nat.cast_le.mpr (Nat.ceil_le.mpr h1)
    obtain ⟨k, hk, hgt⟩ := (coe_le_lastExitTime_iff _ m ε ω hceil_pos).mp h3
    exact ⟨k, by omega, hgt⟩
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_sub)).trans ?_
  by_cases hN_le : ⌈z⌉₊ ≤ 1
  · have hz_le_one : z ≤ 1 := by exact_mod_cast Nat.ceil_le.mp hN_le
    have h1 : P.real {ω | ∃ k ≥ ⌈z⌉₊ - 1, ε < |smallestConvexMEstimator h t₀ X k ω - m|} ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))
    have hexp1 : Real.exp 0 ≤ Real.exp (c - c * z) := Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_zero, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at hexp1
    dsimp only [z] at hexp1
    rw [← neg_mul, Nat.cast_add_one] at hexp1
    change P.real {ω | ∃ k ≥ ⌈z⌉₊ - 1, ε < |smallestConvexMEstimator h t₀ X k ω - m|} ≤ _
    linarith [Real.exp_pos c, Real.exp_pos (-c * ((n : ℝ) + 1) ^ (1 / r))]
  · have hN1 : 1 ≤ ⌈z⌉₊ - 1 := by omega
    have htail := sup_abs_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
      hemp hbdd hN1 hε
    refine htail.trans ?_
    have hceil_ge : ((n + 1 : ℕ) : ℝ) ^ (1 / r) - 1 ≤ ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by
      change z - 1 ≤ ((⌈z⌉₊ - 1 : ℕ) : ℝ)
      rw [Nat.cast_sub hceil_pos]; push_cast; linarith [Nat.le_ceil z]
    have harg : -2 * A ^ (-2 : ℝ) * ((⌈z⌉₊ - 1 : ℕ) : ℝ) * d ^ 2 =
        -c * ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by dsimp [c]; ring
    rw [harg, mul_assoc, ← Real.exp_add]
    rw [Nat.cast_add_one] at hceil_ge
    have hmul_c : -c * ((⌈z⌉₊ - 1 : ℕ) : ℝ) ≤ c + -c * ((n : ℝ) + 1) ^ (1 / r) := by
      linarith [mul_le_mul_of_nonneg_left hceil_ge hc_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_c) (by norm_num)

end RQuickConvergence

/-! ### 5. Primitive loss `v_φ` and `Lemma 1` (`(48)`, `(50)`–`(53)`) -/

section PrimitiveLoss

/-- The primitive loss `v_φ(u) = ∫_0^u φ(s) ds` generated by a monotone function `φ : ℝ → ℝ`
(Ferger `arXiv:2311.17623v1`, Section 5, `(48)`). -/
noncomputable def primitiveLoss (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, φ s

/-- Definitional unfolding of `primitiveLoss`. -/
theorem primitiveLoss_def (φ : ℝ → ℝ) (u : ℝ) :
    primitiveLoss φ u = ∫ s in (0 : ℝ)..u, φ s := by
  simp [primitiveLoss]

/-- If `φ : ℝ → ℝ` is monotone nondecreasing, then `primitiveLoss φ` is convex on `ℝ`. -/
theorem convexOn_primitiveLoss {φ : ℝ → ℝ} (hφ : Monotone φ) :
    ConvexOn ℝ univ (primitiveLoss φ) := by
  refine convexOn_iff_slope_mono_adjacent.mpr ⟨convex_univ, fun x y z _ _ hxy hyz ↦ ?_⟩
  have hxy_sub : primitiveLoss φ y - primitiveLoss φ x = ∫ s in x..y, φ s := by
    simp only [primitiveLoss_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := x) (c := y) hφ.intervalIntegrable hφ.intervalIntegrable]
  have hyz_sub : primitiveLoss φ z - primitiveLoss φ y = ∫ s in y..z, φ s := by
    simp only [primitiveLoss_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (a := (0 : ℝ)) (b := y) (c := z) hφ.intervalIntegrable hφ.intervalIntegrable]
  have hle_left : (primitiveLoss φ y - primitiveLoss φ x) / (y - x) ≤ φ y := by
    rw [hxy_sub, div_le_iff₀ (sub_pos.mpr hxy)]
    have hint_le : ∫ s in x..y, φ s ≤ ∫ _ in x..y, φ y :=
      intervalIntegral.integral_mono_on_of_le_Ioo hxy.le hφ.intervalIntegrable
        (intervalIntegrable_const (μ := volume) (c := φ y))
        fun s hs ↦ hφ hs.2.le
    have hconst : (∫ _ in x..y, φ y) = (y - x) * φ y := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    linarith
  have hle_right : φ y ≤ (primitiveLoss φ z - primitiveLoss φ y) / (z - y) := by
    rw [hyz_sub, le_div_iff₀ (sub_pos.mpr hyz)]
    have hint_le : ∫ _ in y..z, φ y ≤ ∫ s in y..z, φ s :=
      intervalIntegral.integral_mono_on_of_le_Ioo hyz.le
        (intervalIntegrable_const (μ := volume) (c := φ y))
        hφ.intervalIntegrable fun s hs ↦ hφ hs.1.le
    have hconst : (∫ _ in y..z, φ y) = (z - y) * φ y := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    linarith
  exact hle_left.trans hle_right

/-- At any continuity point `u` of a monotone function `φ : ℝ → ℝ`, `primitiveLoss φ` is
differentiable with derivative `φ u`, so both `D^+ v_φ(u)` and `D^- v_φ(u)` equal `φ u`. -/
theorem rightDeriv_primitiveLoss_eq_of_continuousAt {φ : ℝ → ℝ} (hφ : Monotone φ)
    {u : ℝ} (hcont : ContinuousAt φ u) :
    HasDerivAt (primitiveLoss φ) (φ u) u ∧
      rightDeriv (primitiveLoss φ) u = φ u ∧
      leftDeriv (primitiveLoss φ) u = φ u := by
  have hd : HasDerivAt (primitiveLoss φ) (φ u) u :=
    intervalIntegral.integral_hasDerivAt_right hφ.intervalIntegrable
      hφ.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hcont
  exact ⟨hd, (rightDeriv_eq_deriv hd.differentiableAt).trans hd.deriv,
    (leftDeriv_eq_deriv hd.differentiableAt).trans hd.deriv⟩

/-- At any right-continuity point `u` of a monotone function `φ : ℝ → ℝ`, `primitiveLoss φ`
has right derivative `φ u` (`Section 5`, `(48)`). -/
theorem hasDerivWithinAt_Ioi_primitiveLoss {φ : ℝ → ℝ} (hφ : Monotone φ)
    {u : ℝ} (hrc : ContinuousWithinAt φ (Set.Ici u) u) :
    HasDerivWithinAt (primitiveLoss φ) (φ u) (Set.Ioi u) u := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hlim_hi : Tendsto φ (𝓝[>] u) (𝓝 (φ u)) := hrc.mono Ioi_subset_Ici_self
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    rw [mem_Ioi] at hy
    have hsub : primitiveLoss φ y - primitiveLoss φ u = ∫ s in u..y, φ s := by
      simp only [primitiveLoss_def]
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := u) (c := y) hφ.intervalIntegrable hφ.intervalIntegrable]
    rw [slope_def_field, hsub, le_div_iff₀ (sub_pos.mpr hy)]
    have hint_le : ∫ _ in u..y, φ u ≤ ∫ s in u..y, φ s :=
      intervalIntegral.integral_mono_on_of_le_Ioo hy.le intervalIntegrable_const
        hφ.intervalIntegrable fun s hs ↦ hφ hs.1.le
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
    exact hint_le
  · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    rw [mem_Ioi] at hy
    have hsub : primitiveLoss φ y - primitiveLoss φ u = ∫ s in u..y, φ s := by
      simp only [primitiveLoss_def]
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := u) (c := y) hφ.intervalIntegrable hφ.intervalIntegrable]
    rw [slope_def_field, hsub, div_le_iff₀ (sub_pos.mpr hy)]
    have hint_le : ∫ s in u..y, φ s ≤ ∫ _ in u..y, φ y :=
      intervalIntegral.integral_mono_on_of_le_Ioo hy.le hφ.intervalIntegrable
        intervalIntegrable_const fun s hs ↦ hφ hs.2.le
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
    exact hint_le

/-- Right derivative of `primitiveLoss φ` at any right-continuity point `u` of monotone `φ`:
`D^+ v_φ(u) = φ(u)` (`Section 5`, line 627). -/
theorem rightDeriv_primitiveLoss_eq_of_continuousWithinAt {φ : ℝ → ℝ} (hφ : Monotone φ)
    {u : ℝ} (hrc : ContinuousWithinAt φ (Set.Ici u) u) :
    rightDeriv (primitiveLoss φ) u = φ u :=
  (hasDerivWithinAt_Ioi_primitiveLoss hφ hrc).derivWithin (uniqueDiffWithinAt_Ioi u)

/-- For any monotone function `φ : ℝ → ℝ` and `u : ℝ`, `primitiveLoss φ` has left derivative
`Function.leftLim φ u` (`Section 5`, `(48)`). -/
theorem hasDerivWithinAt_Iio_primitiveLoss {φ : ℝ → ℝ} (hφ : Monotone φ) (u : ℝ) :
    HasDerivWithinAt (primitiveLoss φ) (Function.leftLim φ u) (Set.Iio u) u := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio]
  have hlim_lo : Tendsto φ (𝓝[<] u) (𝓝 (Function.leftLim φ u)) := hφ.tendsto_leftLim u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    rw [mem_Iio] at hy
    have hsub : primitiveLoss φ u - primitiveLoss φ y = ∫ s in y..u, φ s := by
      simp only [primitiveLoss_def]
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := y) (c := u) hφ.intervalIntegrable hφ.intervalIntegrable]
    have hslope : slope (primitiveLoss φ) u y = (∫ s in y..u, φ s) / (u - y) := by
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, hsub]
    rw [hslope, le_div_iff₀ (sub_pos.mpr hy)]
    have hint_le : ∫ _ in y..u, φ y ≤ ∫ s in y..u, φ s :=
      intervalIntegral.integral_mono_on_of_le_Ioo hy.le intervalIntegrable_const
        hφ.intervalIntegrable fun s hs ↦ hφ hs.1.le
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
    exact hint_le
  · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    rw [mem_Iio] at hy
    have hsub : primitiveLoss φ u - primitiveLoss φ y = ∫ s in y..u, φ s := by
      simp only [primitiveLoss_def]
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := y) (c := u) hφ.intervalIntegrable hφ.intervalIntegrable]
    have hslope : slope (primitiveLoss φ) u y = (∫ s in y..u, φ s) / (u - y) := by
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, hsub]
    rw [hslope, div_le_iff₀ (sub_pos.mpr hy)]
    have hint_le : ∫ s in y..u, φ s ≤ ∫ _ in y..u, Function.leftLim φ u :=
      intervalIntegral.integral_mono_on_of_le_Ioo hy.le hφ.intervalIntegrable
        intervalIntegrable_const fun s hs ↦ hφ.le_leftLim hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
    exact hint_le

/-- Left derivative of `primitiveLoss φ` for any monotone `φ : ℝ → ℝ`:
`D^- v_φ(u) = φ(u-)` (`Section 5`, line 627). -/
theorem leftDeriv_primitiveLoss_eq {φ : ℝ → ℝ} (hφ : Monotone φ) (u : ℝ) :
    leftDeriv (primitiveLoss φ) u = Function.leftLim φ u :=
  (hasDerivWithinAt_Iio_primitiveLoss hφ u).derivWithin (uniqueDiffWithinAt_Iio u)

private lemma hasDerivWithinAt_Ioi_primitiveLoss_rightLim {φ : ℝ → ℝ} (hφ : Monotone φ) (u : ℝ) :
    HasDerivWithinAt (primitiveLoss φ) (Function.rightLim φ u) (Set.Ioi u) u := by
  rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hφ.tendsto_rightLim u) ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    rw [mem_Ioi] at hy
    have hsub : primitiveLoss φ y - primitiveLoss φ u = ∫ s in u..y, φ s := by
      simp only [primitiveLoss_def]
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := u) (c := y) hφ.intervalIntegrable hφ.intervalIntegrable]
    rw [slope_def_field, hsub, le_div_iff₀ (sub_pos.mpr hy)]
    have hint_le : ∫ _ in u..y, Function.rightLim φ u ≤ ∫ s in u..y, φ s :=
      intervalIntegral.integral_mono_on_of_le_Ioo hy.le intervalIntegrable_const
        hφ.intervalIntegrable fun s hs ↦ hφ.rightLim_le hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
    exact hint_le
  · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
    rw [mem_Ioi] at hy
    have hsub : primitiveLoss φ y - primitiveLoss φ u = ∫ s in u..y, φ s := by
      simp only [primitiveLoss_def]
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := (0 : ℝ)) (b := u) (c := y) hφ.intervalIntegrable hφ.intervalIntegrable]
    rw [slope_def_field, hsub, div_le_iff₀ (sub_pos.mpr hy)]
    have hint_le : ∫ s in u..y, φ s ≤ ∫ _ in u..y, φ y :=
      intervalIntegral.integral_mono_on_of_le_Ioo hy.le hφ.intervalIntegrable
        intervalIntegrable_const fun s hs ↦ hφ hs.2.le
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_le
    exact hint_le

private lemma rightDeriv_primitiveLoss_eq_rightLim {φ : ℝ → ℝ} (hφ : Monotone φ) (u : ℝ) :
    rightDeriv (primitiveLoss φ) u = Function.rightLim φ u :=
  (hasDerivWithinAt_Ioi_primitiveLoss_rightLim hφ u).derivWithin (uniqueDiffWithinAt_Ioi u)

/-- **Differentiability characterization of `primitiveLoss`** (`Section 5`, line 629): for any
monotone function `φ : ℝ → ℝ`, `primitiveLoss φ` is differentiable at `u` if and only if `φ`
is continuous at `u`. -/
theorem differentiableAt_primitiveLoss_iff_continuousAt
    {φ : ℝ → ℝ} (hφ : Monotone φ) (u : ℝ) :
    DifferentiableAt ℝ (primitiveLoss φ) u ↔ ContinuousAt φ u := by
  constructor
  · intro hd
    rw [hφ.continuousAt_iff_leftLim_eq_rightLim, ← leftDeriv_primitiveLoss_eq hφ u,
      ← rightDeriv_primitiveLoss_eq_rightLim hφ u, leftDeriv_eq_deriv hd, rightDeriv_eq_deriv hd]
  · intro hcont
    exact (rightDeriv_primitiveLoss_eq_of_continuousAt hφ hcont).1.differentiableAt

/-- Shifted right derivative of `primitiveLoss φ` at any right-continuity point. -/
theorem rightDeriv_primitiveLoss_sub_eq_of_continuousWithinAt {φ : ℝ → ℝ} (hφ : Monotone φ)
    {s t : ℝ} (hrc : ContinuousWithinAt φ (Set.Ici (t - s)) (t - s)) :
    rightDeriv (fun u ↦ primitiveLoss φ (u - s)) t = φ (t - s) := by
  have h1 : HasDerivWithinAt (fun u ↦ primitiveLoss φ (u - s)) (φ (t - s)) (Set.Ioi t) t := by
    have hcomp := (hasDerivWithinAt_Ioi_primitiveLoss hφ hrc).comp t
      ((hasDerivWithinAt_id t (Set.Ioi t)).sub_const s) (fun u hu ↦ sub_lt_sub_right hu s)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  exact h1.derivWithin (uniqueDiffWithinAt_Ioi t)

/-- Shifted left derivative of `primitiveLoss φ` for any monotone `φ : ℝ → ℝ`. -/
theorem leftDeriv_primitiveLoss_sub_eq {φ : ℝ → ℝ} (hφ : Monotone φ) (s t : ℝ) :
    leftDeriv (fun u ↦ primitiveLoss φ (u - s)) t = Function.leftLim φ (t - s) := by
  have h1 : HasDerivWithinAt (fun u ↦ primitiveLoss φ (u - s))
      (Function.leftLim φ (t - s)) (Set.Iio t) t := by
    have hcomp := (hasDerivWithinAt_Iio_primitiveLoss hφ (t - s)).comp t
      ((hasDerivWithinAt_id t (Set.Iio t)).sub_const s) (fun u hu ↦ sub_lt_sub_right hu s)
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp
  exact h1.derivWithin (uniqueDiffWithinAt_Iio t)

/-- **Lemma 1 (general constant `κ ∈ (0, 1)`)** (Ferger `arXiv:2311.17623v1`,
`(50)`–`(53)`, lines 693–695): if `φ` is everywhere differentiable with `0 < φ'(u) ≤ C`,
`D^+ M(m) = 0` for `v = v_φ`, and `0 < κ < 1`, then
`HasLinearRightDerivLowerBound (shiftCriterion Q (primitiveLoss φ)) m c δ` holds for
`c = κ ∫ φ'(m - s) Q(ds) > 0` and some `δ > 0`. -/
theorem exists_linearRightDerivLowerBound_of_hasDerivAt_lt_one
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {φ : ℝ → ℝ}
    (hdiff : Differentiable ℝ φ)
    (hderiv_pos : ∀ u : ℝ, 0 < deriv φ u) (hbdd_deriv : ∃ C : ℝ, ∀ u : ℝ, deriv φ u ≤ C)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    {m : ℝ} (hm0 : rightDeriv (shiftCriterion Q (primitiveLoss φ)) m = 0)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ δ : ℝ, 0 < δ ∧
      HasLinearRightDerivLowerBound (shiftCriterion Q (primitiveLoss φ)) m
        (κ * ∫ s, deriv φ (m - s) ∂Q) δ ∧
      0 < κ * ∫ s, deriv φ (m - s) ∂Q := by
  have hφ : Monotone φ := monotone_of_deriv_nonneg hdiff fun u ↦ (hderiv_pos u).le
  obtain ⟨C, hC⟩ := hbdd_deriv
  have hv_cvx : ConvexOn ℝ univ (primitiveLoss φ) := convexOn_primitiveLoss hφ
  have hderiv_int : Integrable (fun s ↦ deriv φ (m - s)) Q := by
    refine (integrable_const (max C 0)).mono'
      ((measurable_deriv φ).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hderiv_pos (m - s)).le]
    exact (hC (m - s)).trans (le_max_left C 0)
  have hint_pos : 0 < ∫ s, deriv φ (m - s) ∂Q := by
    rw [integral_pos_iff_support_of_nonneg (fun s ↦ (hderiv_pos (m - s)).le) hderiv_int]
    have hsupp : Function.support (fun s ↦ deriv φ (m - s)) = univ :=
      Set.eq_univ_of_forall fun s ↦ Function.mem_support.mpr (hderiv_pos (m - s)).ne'
    rw [hsupp]
    exact (measure_univ (μ := Q)).symm ▸ zero_lt_one
  set c : ℝ := κ * ∫ s, deriv φ (m - s) ∂Q
  have hc_pos : 0 < c := by positivity
  let q : ℝ → ℝ → ℝ := fun x s ↦ (φ (m + x - s) - φ (m - s)) / x
  have hq_meas : ∀ x : ℝ, AEStronglyMeasurable (q x) Q := fun x ↦
    (((hdiff.continuous.measurable.comp (measurable_const.sub measurable_id)).sub
      (hdiff.continuous.measurable.comp (measurable_const.sub measurable_id))).div
      measurable_const).aestronglyMeasurable
  have hq_bound : ∀ x : ℝ, ∀ s : ℝ, q x s ∈ Set.Icc 0 (max C 0) := by
    intro x s
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope φ (show m + x - s < m - s by linarith)
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hq_eq : q x s = deriv φ ξ := by
        dsimp [q]
        rw [hξ, show (m - s) - (m + x - s) = -x by ring,
          show φ (m - s) - φ (m + x - s) = -(φ (m + x - s) - φ (m - s)) by ring, neg_div_neg_eq]
      rw [hq_eq]
      exact ⟨(hderiv_pos ξ).le, (hC ξ).trans (le_max_left C 0)⟩
    · simp only [q, add_zero, sub_self, zero_div, mem_Icc]
      exact ⟨le_rfl, le_max_right C 0⟩
    · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope φ (show m - s < m + x - s by linarith)
        hdiff.continuous.continuousOn hdiff.differentiableOn
      have hq_eq : q x s = deriv φ ξ := by
        dsimp [q]; rw [hξ, show (m + x - s) - (m - s) = x by ring]
      rw [hq_eq]
      exact ⟨(hderiv_pos ξ).le, (hC ξ).trans (le_max_left C 0)⟩
  have hq_lim : ∀ s : ℝ, Tendsto (fun x ↦ q x s) (𝓝[≠] 0) (𝓝 (deriv φ (m - s))) := by
    intro s
    have hd := hasDerivAt_iff_tendsto_slope.mp (hdiff (m - s)).hasDerivAt
    have hmap : Tendsto (fun x : ℝ ↦ m + x - s) (𝓝[≠] 0) (𝓝[≠] (m - s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hcont : Continuous (fun x : ℝ ↦ m + x - s) :=
          (continuous_const.add continuous_id).sub continuous_const
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx ↦ by
          rw [mem_compl_iff, mem_singleton_iff] at hx
          change m + x - s ≠ m - s
          intro heq; exact hx (by linarith)⟩
    refine (hd.comp hmap).congr fun x ↦ ?_
    simp only [Function.comp_def, slope_def_field, q]
    rw [show m + x - s - (m - s) = x by ring]
  have hdct : Tendsto (fun x ↦ ∫ s, q x s ∂Q) (𝓝[≠] 0) (𝓝 (∫ s, deriv φ (m - s) ∂Q)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0)
      (Eventually.of_forall hq_meas)
      (Eventually.of_forall fun x ↦ Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (hq_bound x s).1]; exact (hq_bound x s).2)
      (integrable_const _) (Eventually.of_forall hq_lim)
  have hev := hdct.eventually (eventually_gt_nhds (show c < ∫ s, deriv φ (m - s) ∂Q by
    dsimp [c]; exact mul_lt_of_lt_one_left hint_pos hκ1))
  rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, ⟨hc_pos, half_pos hδ₀_pos, fun x hx ↦ ?_⟩, hc_pos⟩
  rcases eq_or_ne x 0 with rfl | hx_ne
  · simp
  · have hx_mem : x ∈ Metric.ball (0 : ℝ) δ₀ ∩ ({0} : Set ℝ)ᶜ := by
      refine ⟨?_, hx_ne⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      rw [mem_Icc] at hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hq_ge : c ≤ ∫ s, q x s ∂Q := (hδ₀ hx_mem).le
    have hrd_pt : ∀ t : ℝ, rightDeriv (primitiveLoss φ) t = φ t := fun t ↦
      (rightDeriv_primitiveLoss_eq_of_continuousAt hφ (hdiff.continuous.continuousAt (x := t))).2.1
    have hrd_x : rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) =
        ∫ s, φ (m + x - s) ∂Q := by
      rw [rightDeriv_shiftCriterion hv_cvx hint (m + x)]
      simp only [hrd_pt]
    have hrd_m : rightDeriv (shiftCriterion Q (primitiveLoss φ)) m = ∫ s, φ (m - s) ∂Q := by
      rw [rightDeriv_shiftCriterion hv_cvx hint m]
      simp only [hrd_pt]
    have hint_t : ∀ t : ℝ, Integrable (fun s ↦ φ (t - s)) Q := by
      intro t
      have h_eq : (fun s ↦ rightDeriv (fun u ↦ primitiveLoss φ (u - s)) t) =
          fun s ↦ φ (t - s) := funext fun s ↦ by
        have hd : HasDerivAt (fun u ↦ primitiveLoss φ (u - s)) (φ (t - s)) t := by
          have h1 := (rightDeriv_primitiveLoss_eq_of_continuousAt hφ
            (hdiff.continuous.continuousAt (x := t - s))).1
          simpa only [Function.comp_def, id_eq, mul_one] using
            h1.comp t ((hasDerivAt_id' t).sub_const s)
        exact (rightDeriv_eq_deriv hd.differentiableAt).trans hd.deriv
      exact h_eq ▸ (hint t).1
    have hfactor : rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) =
        x * ∫ s, q x s ∂Q := by
      have hdiff_eq : rightDeriv (shiftCriterion Q (primitiveLoss φ)) (m + x) -
          rightDeriv (shiftCriterion Q (primitiveLoss φ)) m =
          ∫ s, (φ (m + x - s) - φ (m - s)) ∂Q := by
        rw [hrd_x, hrd_m, ← integral_sub (hint_t (m + x)) (hint_t m)]
      rw [hm0, sub_zero] at hdiff_eq
      rw [hdiff_eq]
      dsimp [q]
      rw [integral_div, mul_div_cancel₀ _ hx_ne]
    rw [hfactor, abs_mul, abs_of_nonneg (hc_pos.le.trans hq_ge), mul_comm]
    exact mul_le_mul_of_nonneg_left hq_ge (abs_nonneg x)

/-- **Lemma 1** (Ferger `arXiv:2311.17623v1`, `(50)`–`(53)`): if `φ` is
everywhere differentiable with `0 < φ'(u) ≤ C` and `D^+ M(m) = 0` for `v = v_φ`, then
`HasLinearRightDerivLowerBound (shiftCriterion Q (primitiveLoss φ)) m c δ` holds for
`c = (1 / 2) ∫ φ'(m - s) Q(ds) > 0` and some `δ > 0`. -/
theorem exists_linearRightDerivLowerBound_of_hasDerivAt
    {Q : Measure ℝ} [IsProbabilityMeasure Q] {φ : ℝ → ℝ}
    (hdiff : Differentiable ℝ φ)
    (hderiv_pos : ∀ u : ℝ, 0 < deriv φ u) (hbdd_deriv : ∃ C : ℝ, ∀ u : ℝ, deriv φ u ≤ C)
    (hint : HasIntegrableOneSidedDerivs Q (fun x u ↦ primitiveLoss φ (u - x)))
    {m : ℝ} (hm0 : rightDeriv (shiftCriterion Q (primitiveLoss φ)) m = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      HasLinearRightDerivLowerBound (shiftCriterion Q (primitiveLoss φ)) m
        ((1 / 2 : ℝ) * ∫ s, deriv φ (m - s) ∂Q) δ ∧
      0 < (1 / 2 : ℝ) * ∫ s, deriv φ (m - s) ∂Q :=
  exists_linearRightDerivLowerBound_of_hasDerivAt_lt_one
    hdiff hderiv_pos hbdd_deriv hint hm0 (by norm_num) (by norm_num)

end PrimitiveLoss

end Papers.arxiv_2311_17623
