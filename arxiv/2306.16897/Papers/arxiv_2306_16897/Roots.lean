module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2306_16897.Model
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Rouche
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Complex Probability-Generating Functions and Step-Equation Root Counting

Complex probability-generating functions for natural-valued random variables, the Laurent and
cleared-denominator step generating functions for integer random-walk increments `X - Y`, and the
exact multiplicity root count in the punctured closed unit disk under strict net profit, proved
under standard Lean axioms.

## Main declarations

- `natPgf`, `stepGenFun`, `clearedStepGenFun`: complex probability-generating function of a
  `ℕ`-valued random variable, Laurent generating function of `X - Y`, and cleared-denominator
  power series `G_X(s) ∑_{k ≤ m} P(Y = k) s^{m - k}`, with `clearedStepGenFun_eq_natPgf_add`
  identifying `clearedStepGenFun P X Y m` with `natPgf P (fun ω ↦ X ω + (m - Y ω))`.
- `lem_roots_number_closedBall`: when `natPgf P X` converges past the unit circle (`R > 1`) and
  strict net profit `0 < E[Y - X]` holds, `clearedStepGenFun P X Y m z - z ^ m` is analytic on a
  neighborhood of `Metric.closedBall 0 1` and has total root multiplicity `m - 1` in
  `{s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}`.
- `stepPeriod`, `lem_roots_number_general`, `lem_roots_number_ball_of_aperiodic`: for arbitrary
  integrable claims `X` without any radius assumption beyond `1`, polynomial truncations and
  Hurwitz's theorem yield `m - d` interior roots (counted with `analyticOrderNatAt` on
  `Metric.ball 0 1`) plus `d - 1` nontrivial `d`-th root-of-unity boundary solutions on
  `Metric.sphere 0 1 \ {1}`, totaling `m - 1`.
- `roots_number_without_net_profit_counterexample`: canonical `Measure.infinitePi` counterexample
  showing that without the net-profit condition `0 < E[Y - X]`, the root count in
  `{s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}` can equal `m` rather than `m - 1`.

## Source correspondence

All references are to `sn-article.tex`:
- Eq. `(6)` and lines 143–146: `natPgf`, `stepGenFun`, `stepGenFun_eq_mul_natPgf`.
- Lines 537–541 and 762: `clearedStepGenFun`, `clearedStepGenFun_eq_natPgf_add`, `natPgf_conj`.
- Lemma 3 (lines 515–542): `lem_roots_number_closedBall`, `lem_roots_number_general`,
  `lem_roots_number_ball_of_aperiodic`.

## Formalization Notes

In `sn-article.tex` (`arXiv:2306.16897v1`), Lemma 3 (lines 515–522) omits
the standing strict net-profit assumption `E[c θ - X] > 0` (used implicitly when citing
`[Sec. 4]{GJ}` in line 524). Without `E[c θ - X] > 0`, Rouché's theorem on `G_W(s) - λ s^m` for
`λ > 1` still gives `m` roots in `|s| < 1`, but none of those `m` roots approaches `s = 1` from
inside the unit disk as `λ → 1⁺`, leaving `m` roots in `{s : ℂ | |s| ≤ 1, s ≠ 0, s ≠ 1}` instead
of `m - 1`; this is formally witnessed by `roots_number_without_net_profit_counterexample`. Also,
for general `L^1` claims whose generating function is not analytic across `|s| = 1`,
`analyticOrderNatAt` applies on `Metric.ball 0 1` while boundary roots on `Metric.sphere 0 1 \ {1}`
are characterized explicitly as the `d - 1` nontrivial `d`-th roots of unity in
`lem_roots_number_general`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped ENNReal MeasureTheory

/-! ### 1. Complex probability-generating and step-generating functions -/

section GeneratingFunctions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complex probability-generating function `∑' k : ℕ, P.real {ω | X ω = k} * s ^ k`. -/
@[nolint defsWithUnderscore]
def natPgf (P : Measure Ω) (X : Ω → ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (P.real {ω | X ω = k} : ℂ) * s ^ k

/-- Definitional expansion of `natPgf`. -/
theorem natPgf_def (P : Measure Ω) (X : Ω → ℕ) (s : ℂ) :
    natPgf P X s = ∑' k : ℕ, (P.real {ω | X ω = k} : ℂ) * s ^ k := by rfl

/-- At `s = 0`, `natPgf P X 0` equals the atom probability `P.real {ω | X ω = 0}`. -/
@[simp]
theorem natPgf_zero (P : Measure Ω) (X : Ω → ℕ) :
    natPgf P X 0 = (P.real {ω | X ω = 0} : ℂ) := by
  rw [natPgf_def, tsum_eq_single 0]
  · simp
  · intro k hk; simp [zero_pow hk]

private lemma map_measureReal_singleton {P : Measure Ω} {X : Ω → ℕ} (hX : AEMeasurable X P)
    (k : ℕ) : (P.map X).real {k} = P.real {ω | X ω = k} := by
  rw [measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hX (measurableSet_singleton k)]; rfl

private lemma summable_measureReal_eq_nat {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ}
    (hX : AEMeasurable X P) : Summable fun k : ℕ ↦ P.real {ω | X ω = k} := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  refine (TauCeti.Probability.hasSum_pgf (P.map X) (t := 1) (by norm_num)).summable.congr fun k ↦ ?_
  rw [one_pow, mul_one, map_measureReal_singleton hX k]

private lemma tsum_measureReal_eq_nat {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : AEMeasurable X P) : (∑' k : ℕ, P.real {ω | X ω = k}) = 1 := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  have h := TauCeti.Probability.pgf_eq_tsum (P.map X) (t := 1) (by norm_num)
  rw [TauCeti.Probability.pgf_map hX 1, TauCeti.Probability.pgf_one, probReal_univ] at h
  exact (tsum_congr fun k ↦ by rw [one_pow, mul_one, map_measureReal_singleton hX k]).trans h.symm

/-- Summability of the complex generating-function series on the closed unit disk `‖s‖ ≤ 1`. -/
theorem summable_natPgf_term {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ}
    (hX : AEMeasurable X P) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    Summable fun k : ℕ ↦ (P.real {ω | X ω = k} : ℂ) * s ^ k := by
  refine Summable.of_norm_bounded (summable_measureReal_eq_nat hX) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg s) hs)

/-- At `s = 1`, `natPgf P X 1 = 1` on a probability space. -/
theorem natPgf_one {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : AEMeasurable X P) : natPgf P X 1 = 1 := by
  rw [natPgf_def]; simp_rw [one_pow, mul_one, ← Complex.ofReal_tsum]
  rw [tsum_measureReal_eq_nat hX, Complex.ofReal_one]

/-- On the closed unit disk `‖s‖ ≤ 1`, `‖natPgf P X s‖ ≤ 1` on a probability space. -/
theorem norm_natPgf_le_one {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ}
    (hX : AEMeasurable X P) {s : ℂ} (hs : ‖s‖ ≤ 1) : ‖natPgf P X s‖ ≤ 1 := by
  rw [natPgf_def]
  refine (norm_tsum_le_tsum_norm (summable_natPgf_term hX hs).norm).trans
    ((Summable.tsum_le_tsum (fun k ↦ ?_) (summable_natPgf_term hX hs).norm
      (summable_measureReal_eq_nat hX)).trans_eq (tsum_measureReal_eq_nat hX))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg s) hs)

/-- Compatibility of `natPgf` on `[-1, 1]` with `TauCeti.Probability.pgf`. -/
theorem natPgf_ofReal_eq_pgf {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ}
    (hX : AEMeasurable X P) {t : ℝ} (ht : |t| ≤ 1) :
    natPgf P X (t : ℂ) = (TauCeti.Probability.pgf X P t : ℂ) := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  rw [natPgf_def, ← TauCeti.Probability.pgf_map hX t,
    TauCeti.Probability.pgf_eq_tsum (P.map X) ht, Complex.ofReal_tsum]
  exact tsum_congr fun k ↦ by
    rw [map_measureReal_singleton hX k, Complex.ofReal_mul, Complex.ofReal_pow]

/-- When `Y ≤ m` a.s., `natPgf P Y s` reduces to a finite polynomial of degree at most `m`. -/
theorem natPgf_eq_sum_of_ae_le {P : Measure Ω} {Y : Ω → ℕ} {m : ℕ}
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (s : ℂ) :
    natPgf P Y s = ∑ k ∈ Finset.range (m + 1), (P.real {ω | Y ω = k} : ℂ) * s ^ k := by
  rw [natPgf_def]; refine tsum_eq_sum fun k hk ↦ ?_
  have hgt : m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  have h0 : P {ω | Y ω = k} = 0 :=
    measure_mono_null (s := {ω | Y ω = k}) (t := {ω | ¬ Y ω ≤ m})
      (fun ω (hω : Y ω = k) (hle : Y ω ≤ m) ↦ by omega) (ae_iff.1 hm)
  simp [measureReal_def, h0]

/-- Formal power-series representation of `natPgf P X` on a ball of radius `R > 0`. -/
theorem hasFPowerSeriesOnBall_natPgf_of_summable {P : Measure Ω} {X : Ω → ℕ} {R : ℝ}
    (hR : 0 < R) (hsum : Summable fun k : ℕ ↦ P.real {ω | X ω = k} * R ^ k) :
    HasFPowerSeriesOnBall (natPgf P X)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (P.real {ω | X ω = k} : ℂ)) 0
      (ENNReal.ofReal R) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun k ↦ (P.real {ω | X ω = k} : ℂ)
  have hrad : ENNReal.ofReal R ≤ p.radius :=
    p.le_radius_of_summable_norm (r := Real.toNNReal R) (hsum.congr fun k ↦ by
      simp [p, abs_of_nonneg measureReal_nonneg, Real.coe_toNNReal R hR.le])
  refine ⟨hrad, ENNReal.ofReal_pos.2 hR, fun {z} hz ↦ ?_⟩
  rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hz
  have hz_sum : Summable fun k : ℕ ↦ (P.real {ω | X ω = k} : ℂ) * z ^ k := by
    refine Summable.of_norm_bounded hsum fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le k) measureReal_nonneg
  simpa [p, natPgf_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    hz_sum.hasSum

/-- Formal power-series representation of `natPgf P X` on the open unit ball. -/
theorem hasFPowerSeriesOnBall_natPgf (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℕ) :
    HasFPowerSeriesOnBall (natPgf P X)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (P.real {ω | X ω = k} : ℂ)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun k ↦ (P.real {ω | X ω = k} : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    simpa using p.le_radius_of_bound (P.real Set.univ) (r := 1) fun k ↦ by
      simp only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg measureReal_nonneg, NNReal.coe_one, one_pow, mul_one]
      exact measureReal_mono (Set.subset_univ _)
  refine ⟨hrad, zero_lt_one, fun {z} hz ↦ ?_⟩
  rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one] at hz
  have hz_sum : Summable fun k : ℕ ↦ (P.real {ω | X ω = k} : ℂ) * z ^ k := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (P.real Set.univ)) fun k ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_mul_of_nonneg_right (measureReal_mono (Set.subset_univ _))
      (pow_nonneg (norm_nonneg z) k)
  simpa [p, natPgf_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
    hz_sum.hasSum

/-- Analyticity of `natPgf P X` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_natPgf_ball (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → ℕ) :
    AnalyticOnNhd ℂ (natPgf P X) (Metric.ball 0 1) := by
  have h := (hasFPowerSeriesOnBall_natPgf P X).analyticOnNhd
  have hset : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    ext z; rw [mem_eball_zero_iff, mem_ball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one]
  rwa [hset] at h

/-- Continuity of `natPgf P X` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_natPgf_closedBall {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℕ}
    (hX : AEMeasurable X P) : ContinuousOn (natPgf P X) (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (fun k ↦ by fun_prop) (summable_measureReal_eq_nat hX) fun k z hz ↦ ?_
  rw [mem_closedBall_zero_iff] at hz
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
  exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg z) hz)

/-- Conjugate symmetry `natPgf P X (conj s) = conj (natPgf P X s)` for all `s : ℂ`. -/
theorem natPgf_conj (P : Measure Ω) (X : Ω → ℕ) (s : ℂ) :
    natPgf P X (starRingEnd ℂ s) = starRingEnd ℂ (natPgf P X s) := by
  rw [natPgf_def, natPgf_def, Complex.conj_tsum]; exact tsum_congr fun k ↦ by simp

/-- Laurent probability-generating function `∑' j : ℤ, (stepPmf P X Y j : ℂ) * s ^ j` of `X - Y`. -/
@[nolint defsWithUnderscore]
def stepGenFun (P : Measure Ω) (X Y : Ω → ℕ) (s : ℂ) : ℂ :=
  ∑' j : ℤ, (stepPmf P X Y j : ℂ) * s ^ j

/-- Definitional expansion of `stepGenFun`. -/
theorem stepGenFun_def (P : Measure Ω) (X Y : Ω → ℕ) (s : ℂ) :
    stepGenFun P X Y s = ∑' j : ℤ, (stepPmf P X Y j : ℂ) * s ^ j := by rfl

/-- Cleared-denominator step generating function
`natPgf P X s * ∑ k ∈ Finset.range (m + 1), P.real {ω | Y ω = k} * s ^ (m - k)`. -/
@[nolint defsWithUnderscore]
def clearedStepGenFun (P : Measure Ω) (X Y : Ω → ℕ) (m : ℕ) (s : ℂ) : ℂ :=
  natPgf P X s * ∑ k ∈ Finset.range (m + 1), (P.real {ω | Y ω = k} : ℂ) * s ^ (m - k)

/-- Definitional expansion of `clearedStepGenFun`. -/
theorem clearedStepGenFun_def (P : Measure Ω) (X Y : Ω → ℕ) (m : ℕ) (s : ℂ) :
    clearedStepGenFun P X Y m s =
      natPgf P X s * ∑ k ∈ Finset.range (m + 1), (P.real {ω | Y ω = k} : ℂ) * s ^ (m - k) := by
  rfl

/-- At `s = 0`, `clearedStepGenFun P X Y m 0 = P.real {ω | X ω = 0} * P.real {ω | Y ω = m}`. -/
@[simp]
theorem clearedStepGenFun_zero (P : Measure Ω) (X Y : Ω → ℕ) (m : ℕ) :
    clearedStepGenFun P X Y m 0 =
      (P.real {ω | X ω = 0} : ℂ) * (P.real {ω | Y ω = m} : ℂ) := by
  rw [clearedStepGenFun_def, natPgf_zero]; congr 1
  rw [Finset.sum_eq_single m]
  · simp
  · intro k hk hkm
    have hne : m - k ≠ 0 := by simp only [Finset.mem_range] at hk; omega
    rw [zero_pow hne, mul_zero]
  · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) hm

/-- For `s ≠ 0` and `Y ≤ m` a.s., `clearedStepGenFun P X Y m s` equals
`s ^ m * (natPgf P X s * natPgf P Y s⁻¹)`. -/
theorem clearedStepGenFun_eq_mul_natPgf {P : Measure Ω} {X Y : Ω → ℕ} {m : ℕ}
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) {s : ℂ} (hs : s ≠ 0) :
    clearedStepGenFun P X Y m s = s ^ m * (natPgf P X s * natPgf P Y s⁻¹) := by
  rw [clearedStepGenFun_def, natPgf_eq_sum_of_ae_le hm s⁻¹]
  calc
    natPgf P X s * ∑ k ∈ Finset.range (m + 1), (P.real {ω | Y ω = k} : ℂ) * s ^ (m - k) =
        natPgf P X s * (s ^ m * ∑ k ∈ Finset.range (m + 1),
          (P.real {ω | Y ω = k} : ℂ) * (s⁻¹) ^ k) := by
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [inv_pow, mul_left_comm (s ^ m),
        ← pow_sub₀ s hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = s ^ m * (natPgf P X s * ∑ k ∈ Finset.range (m + 1),
          (P.real {ω | Y ω = k} : ℂ) * (s⁻¹) ^ k) := by ring

private lemma measureReal_add_sub_eq {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (n : ℕ) :
    P.real {ω | X ω + (m - Y ω) = n} =
      ∑ l ∈ Finset.range (m + 1),
        if m ≤ n + l then P.real {ω | X ω = n - (m - l)} * P.real {ω | Y ω = l} else 0 := by
  let A : ℕ → Set Ω := fun l ↦
    if m ≤ n + l then {ω | X ω = n - (m - l)} ∩ {ω | Y ω = l} else ∅
  have hU : {ω | X ω + (m - Y ω) = n} =ᵐ[P] ⋃ l ∈ Finset.range (m + 1), A l := by
    rw [eventuallyEqSet_iff]; filter_upwards [hm] with ω hYm
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, A]
    refine ⟨fun h ↦ ⟨Y ω, by have : X ω + (m - Y ω) = n := h; omega, ?_⟩, fun ⟨l, _, hω⟩ ↦ ?_⟩
    · have hω : X ω + (m - Y ω) = n := h
      have hle : m ≤ n + Y ω := by omega
      simp only [hle, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq]; exact ⟨by omega, trivial⟩
    · split_ifs at hω with hle
      · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω; omega
      · exact False.elim hω
  have hdisj : Set.Pairwise (Finset.range (m + 1) : Set ℕ) fun a b ↦ AEDisjoint P (A a) (A b) := by
    intro a _ b _ hab; refine (Set.disjoint_left.2 fun ω h1 h2 ↦ ?_).aedisjoint
    dsimp only [A] at h1 h2; split_ifs at h1 h2
    · exact hab (h1.2.symm.trans h2.2)
    all_goals exact False.elim ‹_›
  have hmeas : ∀ l ∈ Finset.range (m + 1), NullMeasurableSet (A l) P := fun l _ ↦ by
    dsimp only [A]; split_ifs
    · exact (hX.nullMeasurable (measurableSet_singleton _)).inter
        (hY.nullMeasurable (measurableSet_singleton _))
    · exact MeasurableSet.empty.nullMeasurableSet
  rw [measureReal_congr hU, measureReal_def, measure_biUnion_finset₀ hdisj hmeas,
    ENNReal.toReal_sum (fun l _ ↦ measure_ne_top P (A l))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [A]; split_ifs
  · have hind := hXY.measure_inter_preimage_eq_mul {n - (m - l)} {l}
      (measurableSet_singleton _) (measurableSet_singleton _)
    change (P (X ⁻¹' {n - (m - l)} ∩ Y ⁻¹' {l})).toReal = _; rw [hind, ENNReal.toReal_mul]; rfl
  · simp

private lemma hasSum_shift_ite (a : ℕ → ℂ) (s b S : ℂ) (m l : ℕ) (hl : l ≤ m)
    (ha : HasSum (fun k ↦ a k * s ^ k) S) :
    HasSum (fun n ↦ if m ≤ n + l then a (n - (m - l)) * b * s ^ n else 0)
      (S * (b * s ^ (m - l))) := by
  let f : ℕ → ℂ := fun n ↦ if m ≤ n + l then a (n - (m - l)) * b * s ^ n else 0
  have hzero : ∑ i ∈ Finset.range (m - l), f i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hnot : ¬ m ≤ i + l := by have := Finset.mem_range.1 hi; omega
    simp [f, hnot]
  have hshift : HasSum (fun k ↦ f (k + (m - l))) (S * (b * s ^ (m - l))) := by
    refine (ha.mul_right (b * s ^ (m - l))).congr_fun fun k ↦ ?_
    have hle : m ≤ k + (m - l) + l := by omega
    simp only [f, hle, ↓reduceIte, Nat.add_sub_cancel, pow_add]; ring
  have hfull := (hasSum_nat_add_iff (f := f) (m - l)).mp hshift
  rwa [hzero, add_zero] at hfull

/-- On a probability space with independent `X, Y` and `Y ≤ m` a.s., `clearedStepGenFun P X Y m`
equals `natPgf P (fun ω ↦ X ω + (m - Y ω))` everywhere on `ℂ`. -/
theorem clearedStepGenFun_eq_natPgf_add {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ} {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (s : ℂ) :
    clearedStepGenFun P X Y m s = natPgf P (fun ω ↦ X ω + (m - Y ω)) s := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [clearedStepGenFun_zero, natPgf_zero, measureReal_add_sub_eq hXY hX hY hm 0,
      Finset.sum_eq_single m]
    · simp
    · intro l hl hlm; have hnot : ¬ m ≤ l := by simp only [Finset.mem_range] at hl; omega
      simp [hnot]
    · intro hm_not; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self m)) hm_not
  · by_cases hsum : Summable fun k : ℕ ↦ (P.real {ω | X ω = k} : ℂ) * s ^ k
    · have hX_hasSum : HasSum (fun k ↦ (P.real {ω | X ω = k} : ℂ) * s ^ k) (natPgf P X s) := by
        rw [natPgf_def]; exact hsum.hasSum
      have term_hasSum : ∀ l ∈ Finset.range (m + 1),
          HasSum (fun n : ℕ ↦
            if m ≤ n + l then
              (P.real {ω | X ω = n - (m - l)} : ℂ) * (P.real {ω | Y ω = l} : ℂ) * s ^ n
            else 0)
            (natPgf P X s * ((P.real {ω | Y ω = l} : ℂ) * s ^ (m - l))) := fun l hl ↦
        hasSum_shift_ite (fun k ↦ (P.real {ω | X ω = k} : ℂ)) s (P.real {ω | Y ω = l} : ℂ)
          (natPgf P X s) m l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hX_hasSum
      have htot := hasSum_sum term_hasSum
      rw [← Finset.mul_sum, ← clearedStepGenFun_def] at htot
      rw [natPgf_def]; refine (htot.congr_fun fun n ↦ ?_).tsum_eq.symm
      rw [measureReal_add_sub_eq hXY hX hY hm n, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> simp [mul_assoc]
    · rw [clearedStepGenFun_def, natPgf_def, tsum_eq_zero_of_not_summable hsum, zero_mul]
      have hY_sum : ∑ l ∈ Finset.range (m + 1), P.real {ω | Y ω = l} = 1 := by
        have h1 := natPgf_one hY; rw [natPgf_eq_sum_of_ae_le hm 1] at h1
        simpa [← Complex.ofReal_sum] using congrArg Complex.re h1
      obtain ⟨l₀, hl₀_mem, hl₀_pos⟩ :
          ∃ l₀ ∈ Finset.range (m + 1), 0 < P.real {ω | Y ω = l₀} := by
        by_contra! hall; linarith [Finset.sum_nonpos fun l hl ↦ hall l hl]
      have hnotW : ¬ Summable fun n : ℕ ↦
          (P.real {ω | X ω + (m - Y ω) = n} : ℂ) * s ^ n := fun hW ↦ by
        have hWn := (summable_nat_add_iff (m - l₀)).2 hW.norm
        have hpos_c : 0 < P.real {ω | Y ω = l₀} * ‖s‖ ^ (m - l₀) :=
          mul_pos hl₀_pos (pow_pos (norm_pos_iff.2 hs0) _)
        have hXnorm : Summable fun k : ℕ ↦ P.real {ω | X ω = k} * ‖s‖ ^ k := by
          refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
            (hWn.mul_left (P.real {ω | Y ω = l₀} * ‖s‖ ^ (m - l₀))⁻¹)
          have hterm : P.real {ω | X ω = k} * P.real {ω | Y ω = l₀} ≤
              P.real {ω | X ω + (m - Y ω) = k + (m - l₀)} := by
            rw [measureReal_add_sub_eq hXY hX hY hm (k + (m - l₀))]
            have hle_l₀ : m ≤ k + (m - l₀) + l₀ := by omega
            refine (Finset.single_le_sum (fun l _ ↦ ?_) hl₀_mem).trans_eq' (by simp [hle_l₀])
            split_ifs <;> positivity
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow,
            pow_add, le_inv_mul_iff₀ hpos_c]
          calc
            P.real {ω | Y ω = l₀} * ‖s‖ ^ (m - l₀) * (P.real {ω | X ω = k} * ‖s‖ ^ k) =
                (P.real {ω | X ω = k} * P.real {ω | Y ω = l₀}) *
                  (‖s‖ ^ k * ‖s‖ ^ (m - l₀)) := by ring
            _ ≤ P.real {ω | X ω + (m - Y ω) = k + (m - l₀)} * (‖s‖ ^ k * ‖s‖ ^ (m - l₀)) :=
              mul_le_mul_of_nonneg_right hterm (by positivity)
        exact hsum <| Summable.of_norm <| hXnorm.congr fun k ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
      rw [natPgf_def, tsum_eq_zero_of_not_summable hnotW]

private lemma stepPmf_sub_natCast_eq {P : Measure Ω} {X Y : Ω → ℕ} {m : ℕ}
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (n : ℕ) :
    stepPmf P X Y ((n : ℤ) - (m : ℤ)) = P.real {ω | X ω + (m - Y ω) = n} := by
  rw [stepPmf_def]; refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hm] with ω hYm
  omega

/-- For `s ≠ 0` and `Y ≤ m` a.s., `stepGenFun P X Y s = (s ^ m)⁻¹ * natPgf P (X + (m - Y)) s`. -/
theorem stepGenFun_eq_inv_pow_mul_natPgf_add {P : Measure Ω} {X Y : Ω → ℕ} {m : ℕ}
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) {s : ℂ} (hs : s ≠ 0) :
    stepGenFun P X Y s = (s ^ m)⁻¹ * natPgf P (fun ω ↦ X ω + (m - Y ω)) s := by
  rw [stepGenFun_def]
  let g : ℕ → ℤ := fun n ↦ (n : ℤ) - (m : ℤ)
  have hg : Function.Injective g := fun a b h ↦ by simp only [g] at h; omega
  rw [← hg.tsum_eq (fun j hj ↦ by
    by_contra hnot
    have hlt : j < -(m : ℤ) := by
      by_contra hge; exact hnot ⟨(j + (m : ℤ)).toNat, by simp only [g]; omega⟩
    exact hj (by dsimp only; rw [stepPmf_eq_zero_of_lt hm hlt, Complex.ofReal_zero, zero_mul]))]
  rw [natPgf_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by
    simp only [g, stepPmf_sub_natCast_eq hm n, zpow_sub₀ hs, zpow_natCast]; ring

/-- Factorization `stepGenFun P X Y s = natPgf P X s * natPgf P Y s⁻¹` for `s ≠ 0`. -/
theorem stepGenFun_eq_mul_natPgf {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) {s : ℂ} (hs : s ≠ 0) :
    stepGenFun P X Y s = natPgf P X s * natPgf P Y s⁻¹ := by
  rw [stepGenFun_eq_inv_pow_mul_natPgf_add hm hs, ← clearedStepGenFun_eq_natPgf_add hXY hX hY hm s,
    clearedStepGenFun_eq_mul_natPgf hm hs, inv_mul_cancel_left₀ (pow_ne_zero m hs)]

/-- Relation `clearedStepGenFun P X Y m s = s ^ m * stepGenFun P X Y s` for `s ≠ 0`. -/
theorem clearedStepGenFun_eq_mul_stepGenFun {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ} {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m) {s : ℂ} (hs : s ≠ 0) :
    clearedStepGenFun P X Y m s = s ^ m * stepGenFun P X Y s := by
  rw [stepGenFun_eq_mul_natPgf hXY hX hY hm hs, clearedStepGenFun_eq_mul_natPgf hm hs]

/-- For `s ≠ 0`, `stepGenFun P X Y s = 1` iff `clearedStepGenFun P X Y m s = s ^ m`. -/
theorem stepGenFun_eq_one_iff {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ} {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m) {s : ℂ} (hs : s ≠ 0) :
    stepGenFun P X Y s = 1 ↔ clearedStepGenFun P X Y m s = s ^ m := by
  rw [clearedStepGenFun_eq_mul_stepGenFun hXY hX hY hm hs]
  have hsm : s ^ m ≠ 0 := pow_ne_zero m hs
  exact ⟨fun h ↦ by rw [h, mul_one], fun h ↦ mul_left_cancel₀ hsm (by rw [h, mul_one])⟩

/-- For `s ≠ 0` and `Y ≤ m` a.s., `natPgf P X s * natPgf P Y s⁻¹ = 1` iff
`clearedStepGenFun P X Y m s = s ^ m`. -/
theorem mul_natPgf_inv_eq_one_iff {P : Measure Ω} {X Y : Ω → ℕ} {m : ℕ}
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) {s : ℂ} (hs : s ≠ 0) :
    natPgf P X s * natPgf P Y s⁻¹ = 1 ↔ clearedStepGenFun P X Y m s = s ^ m := by
  rw [clearedStepGenFun_eq_mul_natPgf hm hs]
  have hsm : s ^ m ≠ 0 := pow_ne_zero m hs
  exact ⟨fun h ↦ by rw [h, mul_one], fun h ↦ mul_left_cancel₀ hsm (by rw [h, mul_one])⟩

/-- Analyticity of `clearedStepGenFun P X Y m` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_clearedStepGenFun_ball (P : Measure Ω) [IsFiniteMeasure P]
    (X Y : Ω → ℕ) (m : ℕ) :
    AnalyticOnNhd ℂ (clearedStepGenFun P X Y m) (Metric.ball 0 1) :=
  (analyticOnNhd_natPgf_ball P X).mul fun _ _ ↦
    Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow _)

/-- Continuity of `clearedStepGenFun P X Y m` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_clearedStepGenFun_closedBall {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : Ω → ℕ} (hX : AEMeasurable X P) (m : ℕ) :
    ContinuousOn (clearedStepGenFun P X Y m) (Metric.closedBall 0 1) :=
  (continuousOn_natPgf_closedBall hX).mul (by fun_prop)

/-- At `s = 1`, `clearedStepGenFun P X Y m 1 = 1` when `Y ≤ m` a.s. on a probability space. -/
theorem clearedStepGenFun_one {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ} {m : ℕ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m) :
    clearedStepGenFun P X Y m 1 = 1 := by
  rw [clearedStepGenFun_eq_mul_natPgf hm one_ne_zero, inv_one, one_pow, natPgf_one hX,
    natPgf_one hY, mul_one, mul_one]

/-- Conjugate symmetry of `clearedStepGenFun`. -/
theorem clearedStepGenFun_conj (P : Measure Ω) (X Y : Ω → ℕ) (m : ℕ) (s : ℂ) :
    clearedStepGenFun P X Y m (starRingEnd ℂ s) =
      starRingEnd ℂ (clearedStepGenFun P X Y m s) := by
  rw [clearedStepGenFun_def, clearedStepGenFun_def, map_mul, natPgf_conj, map_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp

end GeneratingFunctions

/-! ### 2. Closed-disk root count via Rouché's theorem when `R > 1` -/

section ClosedBallRootCount

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tsum_measureReal_mul_natCast {P : Measure Ω} {W : Ω → ℕ} (hW : AEMeasurable W P)
    (hint : Integrable (fun ω ↦ (W ω : ℝ)) P) :
    Summable (fun k : ℕ ↦ P.real {ω | W ω = k} * (k : ℝ)) ∧
      (∑' k : ℕ, P.real {ω | W ω = k} * (k : ℝ)) = ∫ ω, (W ω : ℝ) ∂P := by
  have hm : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  have hint_map : Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map W) :=
    (integrable_map_measure hm.aestronglyMeasurable hW).2 hint
  refine ⟨(MeasureTheory.summable_measureReal_mul_norm_of_integrable hint_map).congr fun k ↦ by
      rw [map_measureReal_singleton hW k, Real.norm_of_nonneg (Nat.cast_nonneg k)], ?_⟩
  rw [← integral_map hW hm.aestronglyMeasurable, MeasureTheory.integral_countable hint_map]
  exact tsum_congr fun k ↦ by rw [map_measureReal_singleton hW k, smul_eq_mul]

private lemma integrable_natCast_of_summable_pow {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℕ}
    (hW : AEMeasurable W P) {R : ℝ} (hR : 1 < R)
    (hsum : Summable fun k : ℕ ↦ P.real {ω | W ω = k} * R ^ k) :
    Integrable (fun ω ↦ (W ω : ℝ)) P := by
  have hbound : ∀ k : ℕ, (k : ℝ) ≤ (R - 1)⁻¹ * R ^ k := fun k ↦ by
    rw [le_inv_mul_iff₀ (sub_pos.2 hR)]
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast; rw [pow_succ]; have h1 : 1 ≤ R ^ k := one_le_pow₀ hR.le; nlinarith
  have hsum1 : Summable fun k : ℕ ↦ P.real {ω | W ω = k} * (k : ℝ) :=
    Summable.of_nonneg_of_le (fun k ↦ by positivity)
      (fun k ↦ (mul_le_mul_of_nonneg_left (hbound k) measureReal_nonneg).trans_eq (by ring))
      (hsum.mul_left (R - 1)⁻¹)
  have hm : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  refine (integrable_map_measure hm.aestronglyMeasurable hW).1 ⟨hm.aestronglyMeasurable, ?_⟩
  have : IsFiniteMeasure (P.map W) := Measure.isFiniteMeasure_map P W
  rw [hasFiniteIntegral_def, ← Measure.restrict_univ (μ := P.map W),
    MeasureTheory.lintegral_countable _ Set.countable_univ,
    tsum_univ (fun k : ℕ ↦ ‖(k : ℝ)‖ₑ * (P.map W) {k})]
  have heq : (∑' k : ℕ, ‖(k : ℝ)‖ₑ * (P.map W) {k}) =
      ∑' k : ℕ, ENNReal.ofReal (P.real {ω | W ω = k} * (k : ℝ)) :=
    tsum_congr fun k ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (Nat.cast_nonneg k),
        ← ofReal_measureReal (measure_ne_top (P.map W) {k}), map_measureReal_singleton hW k,
        ENNReal.ofReal_mul measureReal_nonneg, mul_comm]
  rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum1]
  exact ENNReal.ofReal_lt_top

private lemma finsum_analyticOrderNatAt_neg_pow {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    (∑ᶠ z ∈ Metric.ball (0 : ℂ) ρ, analyticOrderNatAt (fun w : ℂ ↦ -w ^ m) z) = m := by
  have hord0 : analyticOrderNatAt (fun w : ℂ ↦ -w ^ m) 0 = m := by
    have hA : AnalyticAt ℂ (fun w : ℂ ↦ -w ^ m) 0 := (analyticAt_id.pow m).neg
    have heq : analyticOrderAt (fun w : ℂ ↦ -w ^ m) 0 = (m : ℕ∞) :=
      hA.analyticOrderAt_eq_natCast.2 ⟨fun _ ↦ -1, analyticAt_const, by norm_num,
        Filter.Eventually.of_forall fun z ↦ by simp [smul_eq_mul]⟩
    simp [analyticOrderNatAt, heq]
  rw [finsum_mem_eq_sum_of_subset _ (t := ({0} : Finset ℂ))]
  · simp [hord0]
  · rintro z ⟨_, hz⟩; rw [Finset.coe_singleton, Set.mem_singleton_iff]
    by_contra hz0
    by_cases hm0 : m = 0
    · subst hm0; exact hz (by simp [analyticOrderNatAt, analyticAt_const.analyticOrderAt_eq_zero.2])
    · have hA : AnalyticAt ℂ (fun w : ℂ ↦ -w ^ m) z := (analyticAt_id.pow m).neg
      have h0 := hA.analyticOrderAt_eq_zero.2 (neg_ne_zero.2 (pow_ne_zero m hz0))
      exact hz (by simp [analyticOrderNatAt, h0])
  · intro z hz; rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz; exact hz ▸ mem_ball_self hρ

private lemma natPgf_roots_closedBall {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℕ}
    {m : ℕ} (hW : AEMeasurable W P) (hm1 : 1 ≤ m) (hW0 : 0 < P.real {ω | W ω = 0})
    (hmean : ∫ ω, (W ω : ℝ) ∂P < (m : ℝ))
    (hR : ∃ R > 1, Summable fun k : ℕ ↦ P.real {ω | W ω = k} * R ^ k) :
    AnalyticOnNhd ℂ (fun z ↦ natPgf P W z - z ^ m) (Metric.closedBall 0 1) ∧
      (∑ᶠ s ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1},
        analyticOrderNatAt (fun z ↦ natPgf P W z - z ^ m) s) = m - 1 := by
  obtain ⟨R, hR1, hsumR⟩ := hR
  have hR0 : 0 < R := zero_lt_one.trans hR1
  have hintW : Integrable (fun ω ↦ (W ω : ℝ)) P :=
    integrable_natCast_of_summable_pow hW hR1 hsumR
  have hFP := hasFPowerSeriesOnBall_natPgf_of_summable (P := P) (X := W) hR0 hsumR
  have hanaW_R : AnalyticOnNhd ℂ (natPgf P W) (Metric.ball 0 R) := by
    have h := hFP.analyticOnNhd
    have hset : Metric.eball (0 : ℂ) (ENNReal.ofReal R) = Metric.ball (0 : ℂ) R := by
      ext z; rw [mem_eball_zero_iff, mem_ball_zero_iff, ← ofReal_norm,
        ENNReal.ofReal_lt_ofReal_iff hR0]
    rwa [hset] at h
  let F : ℂ → ℂ := fun z ↦ natPgf P W z - z ^ m
  have hanaF_R : AnalyticOnNhd ℂ F (Metric.ball 0 R) := hanaW_R.sub fun _ _ ↦ analyticAt_id.pow m
  have h1_eball : ‖(1 : ℂ)‖ₑ < ENNReal.ofReal R := by
    rw [← ofReal_norm, norm_one, ENNReal.ofReal_lt_ofReal_iff hR0]; exact hR1
  have hderivW1 : deriv (natPgf P W) 1 = ((∫ ω, (W ω : ℝ) ∂P : ℝ) : ℂ) := by
    have hd := hFP.iteratedDeriv_eq_tsum_descFactorial_mul_pow h1_eball 1
    rw [iteratedDeriv_one] at hd
    rw [hd, ← (tsum_measureReal_mul_natCast hW hintW).2, Complex.ofReal_tsum]
    exact tsum_congr fun k ↦ by simp [mul_comm]
  have hF1_zero : F 1 = 0 := by simp [F, natPgf_one hW]
  let d_re : ℝ := (∫ ω, (W ω : ℝ) ∂P) - (m : ℝ)
  have hd_neg : d_re < 0 := sub_neg.2 hmean
  have hderivF1 : HasDerivAt F (d_re : ℂ) 1 := by
    have hd1 := (hanaW_R 1 (by simp [hR1])).differentiableAt.hasDerivAt
    convert hd1.sub (hasDerivAt_pow m (1 : ℂ)) using 1
    rw [hderivW1]; simp [d_re]
  have hslope := Metric.tendsto_nhds.1 (hasDerivAt_iff_tendsto_slope.1 hderivF1)
    (-d_re / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ, hδ0, hδ⟩ := hslope
  let ρ : ℝ := 1 + min (δ / 2) ((R - 1) / 2)
  have hρ1 : 1 < ρ := by linarith [lt_min (half_pos hδ0) (half_pos (sub_pos.2 hR1))]
  have hρR : ρ < R := by linarith [min_le_right (δ / 2) ((R - 1) / 2)]
  have hstrict : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ≤ ρ → ‖natPgf P W z‖ < ‖z ^ m‖ := by
    intro z hz1 hzρ; set r := ‖z‖; have hrR : r < R := hzρ.trans_lt hρR
    have hr_dist : dist (r : ℂ) 1 < δ := by
      rw [← Complex.ofReal_one, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_pos.2 hz1).le]
      linarith [min_le_left (δ / 2) ((R - 1) / 2)]
    have hsl := hδ hr_dist (Complex.ofReal_ne_one.2 hz1.ne')
    rw [Complex.dist_eq] at hsl
    have hre_sl : (slope F 1 (r : ℂ)).re < 0 := by
      have hle := (Complex.re_le_norm (slope F 1 (r : ℂ) - (d_re : ℂ))).trans_lt hsl
      simp only [Complex.sub_re, Complex.ofReal_re] at hle; linarith
    have hFr_re : (F (r : ℂ)).re < 0 := by
      rw [slope_def_field, hF1_zero, sub_zero, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul] at hre_sl
      have hpos : 0 < (r - 1)⁻¹ := inv_pos.2 (sub_pos.2 hz1)
      nlinarith
    have hsum_r : Summable fun k : ℕ ↦ P.real {ω | W ω = k} * r ^ k :=
      Summable.of_nonneg_of_le (fun k ↦ by positivity)
        (fun k ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg z) hrR.le k) measureReal_nonneg) hsumR
    have hFr_eq : (F (r : ℂ)).re = (∑' k : ℕ, P.real {ω | W ω = k} * r ^ k) - r ^ m := by
      simp only [F, natPgf_def]
      have hre_tsum : (∑' k : ℕ, (P.real {ω | W ω = k} : ℂ) * (r : ℂ) ^ k) =
          ((∑' k : ℕ, P.real {ω | W ω = k} * r ^ k : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]; exact tsum_congr fun k ↦ by push_cast; rfl
      rw [hre_tsum]; norm_cast
    have hsum_z : Summable fun k : ℕ ↦ (P.real {ω | W ω = k} : ℂ) * z ^ k := by
      refine Summable.of_norm_bounded hsum_r fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    rw [natPgf_def, norm_pow]
    refine (norm_tsum_le_tsum_norm hsum_z.norm).trans_lt ?_
    have heq_norm : (∑' k : ℕ, ‖(P.real {ω | W ω = k} : ℂ) * z ^ k‖) =
        ∑' k : ℕ, P.real {ω | W ω = k} * r ^ k :=
      tsum_congr fun k ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    rw [heq_norm]; linarith
  have hanaF_cbρ : AnalyticOnNhd ℂ F (Metric.closedBall 0 ρ) :=
    hanaF_R.mono (closedBall_subset_ball hρR)
  have hrouche : (∑ᶠ z ∈ Metric.ball (0 : ℂ) ρ, analyticOrderNatAt F z) = m := by
    have hr := TauCeti.rouche (c := (0 : ℂ)) (R := ρ)
      (f := fun z : ℂ ↦ -z ^ m) (g := F) (fun _ _ ↦ (analyticAt_id.pow m).neg) hanaF_cbρ
      (fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz
        have hsub : -z ^ m - F z = -natPgf P W z := by dsimp only [F]; ring
        rw [hsub, norm_neg, norm_neg]; exact hstrict z (hz.symm ▸ hρ1) (hz.symm ▸ le_rfl))
    rw [← hr, finsum_analyticOrderNatAt_neg_pow (zero_lt_one.trans hρ1)]
  have hF0_ne : F 0 ≠ 0 := by
    simp only [F, natPgf_zero, zero_pow (by omega : m ≠ 0), sub_zero]
    exact Complex.ofReal_ne_zero.2 hW0.ne'
  obtain ⟨S, hS_mem, hS_sum⟩ := hanaF_cbρ.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
    (mem_closedBall_self (zero_lt_one.trans hρ1).le) hF0_ne
  have hord1 : analyticOrderNatAt F 1 = 1 := by
    have hne : deriv F 1 ≠ 0 := by rw [hderivF1.deriv]; exact Complex.ofReal_ne_zero.2 hd_neg.ne
    have h1 := (hanaF_R 1 (by simp [hR1])).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hF1_zero hne
    simp [analyticOrderNatAt, h1]
  refine ⟨hanaF_R.mono (closedBall_subset_ball hR1), ?_⟩
  rw [finsum_mem_eq_sum_of_subset _ (t := S.erase 1)]
  · have hadd := Finset.sum_erase_add S (analyticOrderNatAt F)
      ((hS_mem 1).2 ⟨by simp [hρ1], hF1_zero⟩)
    rw [← hS_sum, hrouche, hord1] at hadd; exact Nat.eq_sub_of_add_eq hadd
  · rintro z ⟨⟨hz1, _, hzne1⟩, hz_supp⟩
    exact Finset.mem_coe.2 <| Finset.mem_erase.2
      ⟨hzne1, (hS_mem z).2 ⟨mem_ball_zero_iff.2 (hz1.trans_lt hρ1),
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.1 hz_supp)⟩⟩
  · intro z hz
    obtain ⟨hzne1, hzS⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hz)
    obtain ⟨hz_ball, hz0⟩ := (hS_mem z).1 hzS
    refine ⟨?_, fun h0 ↦ hF0_ne (h0 ▸ hz0), hzne1⟩
    by_contra hgt
    exact (hstrict z (not_le.1 hgt) (mem_ball_zero_iff.1 hz_ball).le).ne
      (congrArg norm (sub_eq_zero.1 hz0))

private lemma integral_add_sub_lt {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    {m : ℕ} (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m)
    (hintX : Integrable (fun ω ↦ (X ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P) :
    Integrable (fun ω ↦ ((X ω + (m - Y ω) : ℕ) : ℝ)) P ∧
      ∫ ω, ((X ω + (m - Y ω) : ℕ) : ℝ) ∂P < (m : ℝ) := by
  have hmY : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  have hintY : Integrable (fun ω ↦ (Y ω : ℝ)) P := by
    refine (integrable_const (m : ℝ)).mono' (hmY.comp_aemeasurable hY).aestronglyMeasurable ?_
    filter_upwards [hm] with ω hω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hω
  have hintYX : Integrable (fun ω ↦ (Y ω : ℝ) - (X ω : ℝ)) P := hintY.sub hintX
  have hae : (fun ω ↦ ((X ω + (m - Y ω) : ℕ) : ℝ)) =ᵐ[P]
      fun ω ↦ (m : ℝ) - ((Y ω : ℝ) - (X ω : ℝ)) := by
    filter_upwards [hm] with ω hω; push_cast [Nat.cast_sub hω]; ring
  refine ⟨((integrable_const (m : ℝ)).sub hintYX).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub (integrable_const (m : ℝ)) hintYX]
  simp only [integral_const, probReal_univ, one_smul]; linarith

/-- Root-counting theorem on the closed unit disk when `natPgf P X` converges past radius `1`:
under strict net profit `0 < ∫ (Y - X) ∂P`, `Y ≤ m` a.s. (`1 ≤ m`), `P(X = 0) > 0`, and
`P(Y = m) > 0`, `clearedStepGenFun P X Y m z - z ^ m` is analytic on a neighborhood of
`Metric.closedBall 0 1` and has total root multiplicity `m - 1` in
`{s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}`. -/
theorem lem_roots_number_closedBall {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hm1 : 1 ≤ m) (hm : ∀ᵐ ω ∂P, Y ω ≤ m)
    (hX0 : 0 < P.real {ω | X ω = 0}) (hYm : 0 < P.real {ω | Y ω = m})
    (hnet : 0 < ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P)
    (hR : ∃ R > 1, Summable fun k : ℕ ↦ P.real {ω | X ω = k} * R ^ k) :
    AnalyticOnNhd ℂ (fun z ↦ clearedStepGenFun P X Y m z - z ^ m) (Metric.closedBall 0 1) ∧
      (∑ᶠ s ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1},
        analyticOrderNatAt (fun z ↦ clearedStepGenFun P X Y m z - z ^ m) s) = m - 1 ∧
      (∀ s : ℂ, ‖s‖ ≤ 1 → s ≠ 0 →
        (stepGenFun P X Y s = 1 ↔ clearedStepGenFun P X Y m s = s ^ m)) := by
  obtain ⟨R, hR1, hsumX⟩ := hR
  let W : Ω → ℕ := fun ω ↦ X ω + (m - Y ω)
  have hW : AEMeasurable W P := hX.add ((measurable_const.sub measurable_id).comp_aemeasurable hY)
  have hfun : (fun z ↦ clearedStepGenFun P X Y m z - z ^ m) = fun z ↦ natPgf P W z - z ^ m :=
    funext fun z ↦ by rw [clearedStepGenFun_eq_natPgf_add hXY hX hY hm z]
  have hW0 : 0 < P.real {ω | W ω = 0} := by
    have h0 := clearedStepGenFun_eq_natPgf_add hXY hX hY hm 0
    rw [clearedStepGenFun_zero, natPgf_zero, ← Complex.ofReal_mul, Complex.ofReal_inj] at h0
    simpa only [W, ← h0] using mul_pos hX0 hYm
  have hintX : Integrable (fun ω ↦ (X ω : ℝ)) P :=
    integrable_natCast_of_summable_pow hX hR1 hsumX
  have hmeanW : ∫ ω, (W ω : ℝ) ∂P < (m : ℝ) := (integral_add_sub_lt hY hm hintX hnet).2
  have hsumW : Summable fun n : ℕ ↦ P.real {ω | W ω = n} * R ^ n := by
    have hterm : ∀ l ∈ Finset.range (m + 1),
        Summable fun n : ℕ ↦
          if m ≤ n + l then P.real {ω | X ω = n - (m - l)} * P.real {ω | Y ω = l} * R ^ n
          else 0 := fun l hl ↦ by
      have hshift : Summable fun k : ℕ ↦
          P.real {ω | X ω = k} * P.real {ω | Y ω = l} * R ^ (k + (m - l)) :=
        (hsumX.mul_right (P.real {ω | Y ω = l} * R ^ (m - l))).congr fun k ↦ by rw [pow_add]; ring
      refine (summable_nat_add_iff (m - l)).1 (hshift.congr fun k ↦ ?_)
      have hle : m ≤ k + (m - l) + l := by have := Finset.mem_range.1 hl; omega
      simp [hle]
    refine (summable_sum hterm).congr fun n ↦ ?_
    rw [measureReal_add_sub_eq hXY hX hY hm n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring
  obtain ⟨hana, hcnt⟩ := natPgf_roots_closedBall hW hm1 hW0 hmeanW ⟨R, hR1, hsumW⟩
  rw [hfun]; exact ⟨hana, hcnt, fun s _ hs0 ↦ stepGenFun_eq_one_iff hXY hX hY hm hs0⟩

end ClosedBallRootCount

/-! ### 3. General `L^1` root count via polynomial truncations and Hurwitz's theorem -/

section GeneralRootCount

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Greatest divisor of `m` dividing every atom location of `X + (m - Y)` of positive probability,
governing the number `d - 1` of unit-circle root-of-unity solutions to the step equation. -/
@[nolint defsWithUnderscore]
def stepPeriod (P : Measure Ω) (X Y : Ω → ℕ) (m : ℕ) : ℕ :=
  sSup {d : ℕ | d ∈ m.divisors ∧ ∀ k : ℕ, P.real {ω | X ω + (m - Y ω) = k} ≠ 0 → d ∣ k}

/-- Definitional expansion of `stepPeriod`. -/
theorem stepPeriod_def (P : Measure Ω) (X Y : Ω → ℕ) (m : ℕ) :
    stepPeriod P X Y m =
      sSup {d : ℕ | d ∈ m.divisors ∧ ∀ k : ℕ, P.real {ω | X ω + (m - Y ω) = k} ≠ 0 → d ∣ k} := by
  rfl

private def natPgfPeriod (P : Measure Ω) (W : Ω → ℕ) (m : ℕ) : ℕ :=
  sSup {d : ℕ | d ∈ m.divisors ∧ ∀ k : ℕ, P.real {ω | W ω = k} ≠ 0 → d ∣ k}

private lemma natPgfPeriod_props {P : Measure Ω} {W : Ω → ℕ} {m : ℕ} (hm1 : 1 ≤ m) :
    1 ≤ natPgfPeriod P W m ∧ natPgfPeriod P W m ∣ m ∧
      (∀ k : ℕ, P.real {ω | W ω = k} ≠ 0 → natPgfPeriod P W m ∣ k) ∧
      (∀ q : ℕ, q ∣ m → (∀ k : ℕ, P.real {ω | W ω = k} ≠ 0 → q ∣ k) →
        q ∣ natPgfPeriod P W m) := by
  let S : Set ℕ := {d : ℕ | d ∈ m.divisors ∧ ∀ k : ℕ, P.real {ω | W ω = k} ≠ 0 → d ∣ k}
  have h1_mem : 1 ∈ S := ⟨Nat.mem_divisors.2 ⟨one_dvd m, by omega⟩, fun _ _ ↦ one_dvd _⟩
  have hS_bdd : BddAbove S := ⟨m, fun d hd ↦ Nat.le_of_dvd hm1 (Nat.mem_divisors.1 hd.1).1⟩
  have hd_mem : natPgfPeriod P W m ∈ S := Nat.sSup_mem ⟨1, h1_mem⟩ hS_bdd
  have hdvd_m : natPgfPeriod P W m ∣ m := (Nat.mem_divisors.1 hd_mem.1).1
  refine ⟨Nat.pos_of_dvd_of_pos hdvd_m hm1, hdvd_m, hd_mem.2, fun q hqm hqk ↦ ?_⟩
  let L := Nat.lcm q (natPgfPeriod P W m)
  have hL_dvd_m : L ∣ m := Nat.lcm_dvd hqm hdvd_m
  have hL_mem : L ∈ S := ⟨Nat.mem_divisors.2 ⟨hL_dvd_m, by omega⟩,
    fun k hk ↦ Nat.lcm_dvd (hqk k hk) (hd_mem.2 k hk)⟩
  have hL_le : L ≤ natPgfPeriod P W m := le_csSup hS_bdd hL_mem
  have hd_eq : natPgfPeriod P W m = L :=
    le_antisymm (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hL_dvd_m hm1) (Nat.dvd_lcm_right _ _)) hL_le
  rw [hd_eq]
  exact Nat.dvd_lcm_left _ _

private lemma eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hn : ‖z‖ = 1) (hr : z.re = 1) :
    z = 1 := by
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    simpa [Complex.normSq_apply, hn] using Complex.normSq_eq_norm_sq z
  rw [hr, mul_one] at hsq; exact Complex.ext hr (mul_self_eq_zero.1 (by linarith))

private lemma natPgf_sphere_eq_pow_iff {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℕ}
    {m : ℕ} (hW : AEMeasurable W P) (hm1 : 1 ≤ m) (hW0 : 0 < P.real {ω | W ω = 0})
    {s : ℂ} (hs : s ∈ Metric.sphere (0 : ℂ) 1) :
    natPgf P W s = s ^ m ↔ s ^ natPgfPeriod P W m = 1 := by
  obtain ⟨_, hdm, hdk, hdmax⟩ := natPgfPeriod_props (P := P) (W := W) hm1
  rw [mem_sphere_zero_iff_norm] at hs
  refine ⟨fun heq ↦ ?_, fun hpow ↦ ?_⟩
  · have hsm_ne : s ^ m ≠ 0 := pow_ne_zero m (norm_pos_iff.1 (hs ▸ zero_lt_one))
    have hinv : (s ^ m)⁻¹ * natPgf P W s = 1 :=
      inv_mul_cancel₀ hsm_ne ▸ congrArg ((s ^ m)⁻¹ * ·) heq
    rw [natPgf_def, ← tsum_mul_left] at hinv
    have hsum_c : Summable fun k : ℕ ↦ (s ^ m)⁻¹ * ((P.real {ω | W ω = k} : ℂ) * s ^ k) :=
      (summable_natPgf_term hW hs.le).mul_left _
    have hre1 : ∑' k : ℕ, P.real {ω | W ω = k} * ((s ^ m)⁻¹ * s ^ k).re = 1 := by
      have h := congrArg Complex.re hinv; rw [Complex.re_tsum hsum_c, Complex.one_re] at h
      refine (tsum_congr fun k ↦ ?_).trans h
      rw [show (s ^ m)⁻¹ * ((P.real {ω | W ω = k} : ℂ) * s ^ k) =
        (P.real {ω | W ω = k} : ℂ) * ((s ^ m)⁻¹ * s ^ k) by ring, Complex.re_ofReal_mul]
    have hnonneg : ∀ k : ℕ, 0 ≤ P.real {ω | W ω = k} * (1 - ((s ^ m)⁻¹ * s ^ k).re) := fun k ↦ by
      refine mul_nonneg measureReal_nonneg (sub_nonneg.2 ((Complex.re_le_norm _).trans_eq ?_))
      rw [norm_mul, norm_inv, norm_pow, norm_pow, hs, one_pow, one_pow, inv_one, mul_one]
    have hsum_diff : Summable fun k : ℕ ↦
        P.real {ω | W ω = k} * (1 - ((s ^ m)⁻¹ * s ^ k).re) := by
      refine Summable.of_nonneg_of_le hnonneg (fun k ↦ mul_le_mul_of_nonneg_left ?_
        measureReal_nonneg) ((summable_measureReal_eq_nat hW).mul_right 2)
      have h := Complex.abs_re_le_norm ((s ^ m)⁻¹ * s ^ k)
      rw [norm_mul, norm_inv, norm_pow, norm_pow, hs, one_pow, one_pow, inv_one, mul_one] at h
      linarith [(abs_le.1 h).1]
    have htsum0 : ∑' k : ℕ, P.real {ω | W ω = k} * (1 - ((s ^ m)⁻¹ * s ^ k).re) = 0 := by
      have hsum_re : Summable fun k : ℕ ↦ P.real {ω | W ω = k} * ((s ^ m)⁻¹ * s ^ k).re :=
        (Complex.reCLM.summable hsum_c).congr fun k ↦ by
          change Complex.re ((s ^ m)⁻¹ * ((P.real {ω | W ω = k} : ℂ) * s ^ k)) = _
          rw [show (s ^ m)⁻¹ * ((P.real {ω | W ω = k} : ℂ) * s ^ k) =
            (P.real {ω | W ω = k} : ℂ) * ((s ^ m)⁻¹ * s ^ k) by ring, Complex.re_ofReal_mul]
      rw [show (fun k : ℕ ↦ P.real {ω | W ω = k} * (1 - ((s ^ m)⁻¹ * s ^ k).re)) =
          fun k : ℕ ↦ P.real {ω | W ω = k} - P.real {ω | W ω = k} * ((s ^ m)⁻¹ * s ^ k).re
        from funext fun _ ↦ by ring,
        Summable.tsum_sub (summable_measureReal_eq_nat hW) hsum_re,
        tsum_measureReal_eq_nat hW, hre1, sub_self]
    have hterm0 : ∀ k : ℕ, P.real {ω | W ω = k} * (1 - ((s ^ m)⁻¹ * s ^ k).re) = 0 :=
      fun k ↦ le_antisymm ((hsum_diff.le_tsum k fun j _ ↦ hnonneg j).trans_eq htsum0) (hnonneg k)
    have hsm1 : s ^ m = 1 := by
      have h0 := hterm0 0; rw [pow_zero, mul_one, mul_eq_zero] at h0
      exact inv_eq_one.1 (eq_one_of_norm_eq_one_of_re_eq_one
        (by rw [norm_inv, norm_pow, hs, one_pow, inv_one]) (by linarith [h0.resolve_left hW0.ne']))
    have hsk1 : ∀ k : ℕ, P.real {ω | W ω = k} ≠ 0 → s ^ k = 1 := fun k hk ↦ by
      have hk0 := (mul_eq_zero.1 (hterm0 k)).resolve_left hk; rw [hsm1, inv_one, one_mul] at hk0
      exact eq_one_of_norm_eq_one_of_re_eq_one (by rw [norm_pow, hs, one_pow]) (by linarith)
    exact orderOf_dvd_iff_pow_eq_one.1 (hdmax (orderOf s) (orderOf_dvd_iff_pow_eq_one.2 hsm1)
      fun k hk ↦ orderOf_dvd_iff_pow_eq_one.2 (hsk1 k hk))
  · obtain ⟨m', hm'⟩ := hdm; rw [hm', pow_mul, hpow, one_pow, natPgf_def]
    refine (tsum_congr fun k ↦ ?_).trans (by rw [← natPgf_def P W 1]; exact natPgf_one hW)
    by_cases hk : P.real {ω | W ω = k} = 0
    · simp [hk]
    · obtain ⟨q, hq⟩ := hdk k hk; rw [hq, pow_mul, hpow, one_pow, one_pow]

private lemma sum_mul_geom_eq {R : Type*} [CommRing R] (a : ℕ → R) (z : R) (M : ℕ) :
    (∑ k ∈ Finset.range (M + 1), a k * ∑ n ∈ Finset.range k, z ^ n) =
      ∑ n ∈ Finset.range M, (∑ k ∈ Finset.Ioc n M, a k) * z ^ n := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : ∑ n ∈ Finset.range M, (∑ k ∈ Finset.Ioc n (M + 1), a k) * z ^ n =
        (∑ n ∈ Finset.range M, (∑ k ∈ Finset.Ioc n M, a k) * z ^ n) +
          ∑ n ∈ Finset.range M, a (M + 1) * z ^ n := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.sum_Ioc_succ_top (Finset.mem_range.1 hn).le, add_mul]
    have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := M),
      Finset.sum_range_succ (f := fun n ↦ (∑ k ∈ Finset.Ioc n (M + 1), a k) * z ^ n) M,
      hsplit, hIoc, Finset.sum_singleton, mul_add, Finset.mul_sum]
    ring

private lemma sum_range_mul_const_pow {R : Type*} [CommRing R] (b : ℕ → R) (z : R) (d N : ℕ) :
    (∑ n ∈ Finset.range (d * N), b (n / d) * z ^ n) =
      (∑ j ∈ Finset.range d, z ^ j) * ∑ q ∈ Finset.range N, b q * z ^ (d * q) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]; congr 1
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.add_comm (d * N) j, Nat.add_mul_div_left j N hd_pos,
        Nat.div_eq_zero_iff.2 (.inr (Finset.mem_range.1 hj)), zero_add, pow_add]; ring

private lemma trunc_natPgf_factorization {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℕ}
    {m d m' : ℕ} (hW : AEMeasurable W P) (hd1 : 1 ≤ d) (hdm : d * m' = m)
    (hdk : ∀ k : ℕ, P.real {ω | W ω = k} ≠ 0 → d ∣ k) (N : ℕ) :
    let WN : Ω → ℕ := fun ω ↦ min (W ω) (d * N)
    (d : ℝ) * (∑ q ∈ Finset.range N, P.real {ω | d * q < W ω}) = ∫ ω, (WN ω : ℝ) ∂P ∧
      ∀ z : ℂ, natPgf P WN z - z ^ m =
        (1 - z ^ d) * ((∑ q ∈ Finset.range m', z ^ (d * q)) -
          ∑ q ∈ Finset.range N, (P.real {ω | d * q < W ω} : ℂ) * z ^ (d * q)) := by
  intro WN
  have hWN_meas : AEMeasurable WN P := (measurable_id.min measurable_const).comp_aemeasurable hW
  have hWN_le : ∀ᵐ ω ∂P, WN ω ≤ d * N := Filter.Eventually.of_forall fun _ ↦ Nat.min_le_right _ _
  have hdvd_ae : ∀ᵐ ω ∂P, d ∣ W ω := by
    rw [ae_iff]
    have hsub : {ω | ¬ d ∣ W ω} = ⋃ k ∈ {k : ℕ | ¬ d ∣ k}, {ω | W ω = k} := by ext ω; simp
    rw [hsub, measure_biUnion_null_iff (Set.to_countable _)]; intro k hk; by_contra hne
    exact hk (hdk k (by
      rw [measureReal_def]; exact ENNReal.toReal_ne_zero.2 ⟨hne, measure_ne_top P _⟩))
  have htail_eq : ∀ n < d * N,
      (∑ k ∈ Finset.Ioc n (d * N), P.real {ω | WN ω = k}) = P.real {ω | d * (n / d) < W ω} := by
    intro n hn; let A : ℕ → Set Ω := fun k ↦ {ω | WN ω = k}
    have hU : {ω | d * (n / d) < W ω} =ᵐ[P] ⋃ k ∈ Finset.Ioc n (d * N), A k := by
      rw [eventuallyEqSet_iff]; filter_upwards [hdvd_ae] with ω ⟨r, hr⟩
      simp only [Set.mem_iUnion, Finset.mem_Ioc, exists_prop, A, Set.mem_ofPred_eq, WN, hr]
      refine ⟨fun hlt ↦ ?_, fun ⟨k, ⟨hnk, _⟩, hk⟩ ↦
        (Nat.mul_div_le n d).trans_lt ((hk ▸ hnk).trans_le (Nat.min_le_left _ _))⟩
      have hqr : n / d + 1 ≤ r := (Nat.mul_lt_mul_left hd1).1 hlt
      have hnr : n < d * r := by
        calc
          n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
          _ < d * (n / d) + d := Nat.add_lt_add_left (Nat.mod_lt n hd1) (d * (n / d))
          _ = d * (n / d + 1) := (Nat.mul_succ d (n / d)).symm
          _ ≤ d * r := Nat.mul_le_mul_left d hqr
      exact ⟨min (d * r) (d * N), ⟨lt_min hnr hn, Nat.min_le_right _ _⟩, rfl⟩
    have hdisj : Set.Pairwise (Finset.Ioc n (d * N) : Set ℕ) fun a b ↦ AEDisjoint P (A a) (A b) :=
      fun _ _ _ _ hab ↦ (Set.disjoint_left.2 fun _ (h1 : WN _ = _) (h2 : WN _ = _) ↦
        hab (h1.symm.trans h2)).aedisjoint
    rw [measureReal_congr hU, measureReal_def,
      measure_biUnion_finset₀ hdisj (fun k _ ↦ hWN_meas.nullMeasurable (measurableSet_singleton k)),
      ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P (A k))]; rfl
  refine ⟨?_, fun z ↦ ?_⟩
  · have hintWN : Integrable (fun ω ↦ (WN ω : ℝ)) P := by
      refine (integrable_const ((d * N : ℕ) : ℝ)).mono'
        ((measurable_of_countable _).comp_aemeasurable hWN_meas).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.min_le_right (W ω) (d * N)
    rw [← (tsum_measureReal_mul_natCast hWN_meas hintWN).2]
    have htsum_fin : (∑' k : ℕ, P.real {ω | WN ω = k} * (k : ℝ)) =
        ∑ k ∈ Finset.range (d * N + 1), P.real {ω | WN ω = k} *
          ∑ _n ∈ Finset.range k, (1 : ℝ) ^ _n := by
      rw [tsum_eq_sum (s := Finset.range (d * N + 1)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        have h0 : P {ω | WN ω = k} = 0 := by
          rw [show {ω | WN ω = k} = ∅ by
            ext ω; simp only [Set.mem_empty_iff_false, iff_false]
            change ¬ min (W ω) (d * N) = k; omega, measure_empty]
        simp [measureReal_def, h0]]
      exact Finset.sum_congr rfl fun k _ ↦ by simp
    rw [htsum_fin, sum_mul_geom_eq, show (∑ n ∈ Finset.range (d * N),
          (∑ k ∈ Finset.Ioc n (d * N), P.real {ω | WN ω = k}) * (1 : ℝ) ^ n) =
        ∑ n ∈ Finset.range (d * N), P.real {ω | d * (n / d) < W ω} * (1 : ℝ) ^ n from
      Finset.sum_congr rfl fun n hn ↦ by rw [htail_eq n (Finset.mem_range.1 hn)],
      sum_range_mul_const_pow (fun q ↦ P.real {ω | d * q < W ω}) (1 : ℝ) d N]
    simp
  · have htot1 : (∑ k ∈ Finset.range (d * N + 1), (P.real {ω | WN ω = k} : ℂ)) = 1 := by
      have h1 := natPgf_one hWN_meas; rw [natPgf_eq_sum_of_ae_le hWN_le 1] at h1
      simpa using h1
    have h1_sub : 1 - natPgf P WN z =
        (1 - z ^ d) * ∑ q ∈ Finset.range N, (P.real {ω | d * q < W ω} : ℂ) * z ^ (d * q) := by
      calc
        1 - natPgf P WN z =
            (∑ k ∈ Finset.range (d * N + 1),
              ((P.real {ω | WN ω = k} : ℂ) - (P.real {ω | WN ω = k} : ℂ) * z ^ k)) := by
          rw [natPgf_eq_sum_of_ae_le hWN_le z, Finset.sum_sub_distrib, htot1]
        _ = (1 - z) * ∑ k ∈ Finset.range (d * N + 1),
              (P.real {ω | WN ω = k} : ℂ) * ∑ n ∈ Finset.range k, z ^ n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          linear_combination (P.real {ω | WN ω = k} : ℂ) * (mul_neg_geom_sum z k).symm
        _ = (1 - z ^ d) * ∑ q ∈ Finset.range N, (P.real {ω | d * q < W ω} : ℂ) * z ^ (d * q) := by
          rw [sum_mul_geom_eq,
            show (∑ n ∈ Finset.range (d * N),
                (∑ k ∈ Finset.Ioc n (d * N), (P.real {ω | WN ω = k} : ℂ)) * z ^ n) =
              ∑ n ∈ Finset.range (d * N), (P.real {ω | d * (n / d) < W ω} : ℂ) * z ^ n from
              Finset.sum_congr rfl fun n hn ↦ by
                rw [← Complex.ofReal_sum, htail_eq n (Finset.mem_range.1 hn)],
            sum_range_mul_const_pow (fun q ↦ (P.real {ω | d * q < W ω} : ℂ)) z d N,
            ← mul_assoc, mul_neg_geom_sum z d]
    have hzm : 1 - z ^ m = (1 - z ^ d) * ∑ q ∈ Finset.range m', z ^ (d * q) := by
      simpa [← hdm, pow_mul] using (mul_neg_geom_sum (z ^ d) m').symm
    linear_combination hzm - h1_sub

private lemma finsum_ball_analyticOrderNatAt_mul_one_sub_pow {F g : ℂ → ℂ} {d : ℕ} {r : ℝ}
    (hd1 : 1 ≤ d) (hr1 : r < 1) (hg : AnalyticOnNhd ℂ g (Metric.ball 0 1))
    (hg0 : g 0 ≠ 0) (hg_ann : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 → g z ≠ 0)
    (hFg : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = (1 - z ^ d) * g z) :
    (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt F s) =
      ∑ᶠ s ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt g s := by
  have hcongr : ∀ z ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt F z = analyticOrderNatAt g z := by
    intro z hzb
    have hev : F =ᶠ[𝓝 z] ((fun w : ℂ ↦ 1 - w ^ d) * g) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hzb) hFg
    have hA1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ d) z :=
      analyticAt_const.sub (analyticAt_id.pow d)
    have hne1 : 1 - z ^ d ≠ 0 := sub_ne_zero.2 fun h ↦
      (pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.1 hzb) (by omega : d ≠ 0)).ne'
        (by rw [← norm_pow, ← h, norm_one])
    have ht1 : analyticOrderAt (fun w : ℂ ↦ 1 - w ^ d) z = 0 := hA1.analyticOrderAt_eq_zero.2 hne1
    have ht2 : analyticOrderAt g z ≠ ⊤ :=
      hg.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 1).isPreconnected
        (mem_ball_self zero_lt_one) hzb
        (by simp [(hg 0 (mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.2 hg0])
    rw [TauCeti.analyticOrderNatAt_congr hev,
      analyticOrderNatAt_mul hA1 (hg z hzb) (by simp [ht1]) ht2]
    simp [analyticOrderNatAt, ht1]
  rw [finsum_mem_congr rfl hcongr, ← finsum_mem_inter_support (analyticOrderNatAt g) (ball 0 1),
    ← finsum_mem_inter_support (analyticOrderNatAt g) (ball 0 r)]
  refine finsum_mem_congr ?_ fun _ _ ↦ rfl
  ext z; simp only [Set.mem_inter_iff, mem_ball_zero_iff, Function.mem_support]
  refine ⟨fun ⟨hz1, hne⟩ ↦ ⟨?_, hne⟩, fun ⟨hzr, hne⟩ ↦ ⟨hzr.trans hr1, hne⟩⟩
  by_contra hge
  have hgz0 : g z = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hne
  exact hg_ann z (not_lt.1 hge) hz1 hgz0

private lemma natPgf_roots_general {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℕ}
    {m : ℕ} (hW : AEMeasurable W P) (hm1 : 1 ≤ m) (hW0 : 0 < P.real {ω | W ω = 0})
    (hintW : Integrable (fun ω ↦ (W ω : ℝ)) P) (hmean : ∫ ω, (W ω : ℝ) ∂P < (m : ℝ)) :
    let d := natPgfPeriod P W m
    (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1, analyticOrderNatAt (fun z ↦ natPgf P W z - z ^ m) s) = m - d ∧
      {s : ℂ | s ∈ Metric.sphere (0 : ℂ) 1 ∧ s ≠ 1 ∧ natPgf P W s = s ^ m} =
        ((Polynomial.nthRootsFinset d (1 : ℂ)).erase 1 : Set ℂ) ∧
      Nat.card {s : ℂ | s ∈ Metric.sphere (0 : ℂ) 1 ∧ s ≠ 1 ∧ natPgf P W s = s ^ m} = d - 1 := by
  intro d
  obtain ⟨hd1, hdm, hdk, _⟩ := natPgfPeriod_props (P := P) (W := W) hm1
  obtain ⟨m', hm'_eq⟩ := hdm
  have hm_eq : d * m' = m := hm'_eq.symm
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd1
  have hWN_int_le : ∀ N : ℕ,
      ∑ q ∈ Finset.range N, P.real {ω | d * q < W ω} ≤ (∫ ω, (W ω : ℝ) ∂P) / (d : ℝ) := fun N ↦ by
    rw [le_div_iff₀ hd_pos, mul_comm, (trunc_natPgf_factorization hW hd1 hm_eq hdk N).1]
    refine integral_mono ?_ hintW fun ω ↦ by exact_mod_cast Nat.min_le_left (W ω) (d * N)
    refine (integrable_const ((d * N : ℕ) : ℝ)).mono'
      ((measurable_of_countable _).comp_aemeasurable
        ((measurable_id.min measurable_const).comp_aemeasurable hW)).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.min_le_right (W ω) (d * N)
  have hsum_tail : Summable fun q : ℕ ↦ P.real {ω | d * q < W ω} :=
    summable_of_sum_range_le (fun _ ↦ measureReal_nonneg) hWN_int_le
  have htsum_lt : (∑' q : ℕ, P.real {ω | d * q < W ω}) < (m' : ℝ) :=
    (hsum_tail.tsum_le_of_sum_range_le hWN_int_le).trans_lt
      ((div_lt_iff₀ hd_pos).2 (by rw [mul_comm, ← Nat.cast_mul, hm_eq]; exact hmean))
  let Q : ℂ → ℂ := fun z ↦ (∑ q ∈ Finset.range m', z ^ (d * q)) -
    ∑' q : ℕ, (P.real {ω | d * q < W ω} : ℂ) * z ^ (d * q)
  let QN : ℕ → ℂ → ℂ := fun N z ↦ (∑ q ∈ Finset.range m', z ^ (d * q)) -
    ∑ q ∈ Finset.range N, (P.real {ω | d * q < W ω} : ℂ) * z ^ (d * q)
  have hQ_cont : ContinuousOn Q (Metric.closedBall 0 1) := by
    refine ContinuousOn.sub (by fun_prop)
      (continuousOn_tsum (fun _ ↦ by fun_prop) hsum_tail fun q z hz ↦ ?_)
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg z) hz)
  have hQ_unif : TendstoUniformlyOn QN Q atTop (Metric.closedBall 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(tendsto_sum_nat_add fun q : ℕ ↦ P.real {ω | d * q < W ω}).eventually
      (gt_mem_nhds hε)] with N hN z hz
    rw [mem_closedBall_zero_iff] at hz
    have hsum_z : Summable fun q : ℕ ↦ (P.real {ω | d * q < W ω} : ℂ) * z ^ (d * q) := by
      refine Summable.of_norm_bounded hsum_tail fun q ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
      exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg z) hz)
    have hsum_sh : Summable fun q : ℕ ↦
        (P.real {ω | d * (q + N) < W ω} : ℂ) * z ^ (d * (q + N)) :=
      (summable_nat_add_iff N).2 hsum_z
    have hdiff : dist (Q z) (QN N z) =
        ‖∑' q : ℕ, (P.real {ω | d * (q + N) < W ω} : ℂ) * z ^ (d * (q + N))‖ := by
      rw [dist_eq_norm, show Q z - QN N z =
          -(∑' q : ℕ, (P.real {ω | d * (q + N) < W ω} : ℂ) * z ^ (d * (q + N))) from by
        dsimp only [Q, QN]; linear_combination hsum_z.sum_add_tsum_nat_add N, norm_neg]
    rw [hdiff]
    refine (norm_tsum_le_tsum_norm hsum_sh.norm).trans_lt (lt_of_le_of_lt ?_ hN)
    refine Summable.tsum_le_tsum (fun q ↦ ?_) hsum_sh.norm ((summable_nat_add_iff N).2 hsum_tail)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
    exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg z) hz)
  have hF_fact : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      natPgf P W z - z ^ m = (1 - z ^ d) * Q z := by
    intro z hz; rw [mem_closedBall_zero_iff] at hz
    have hpart : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (d * N),
        (P.real {ω | W ω = k} : ℂ) * z ^ k) atTop (𝓝 (natPgf P W z)) := by
      rw [natPgf_def]
      exact (summable_natPgf_term hW hz).hasSum.tendsto_sum_nat.comp
        ((strictMono_mul_left_of_pos hd1).tendsto_atTop)
    have htail_prob : Tendsto (fun N : ℕ ↦ P.real {ω | d * N ≤ W ω}) atTop (𝓝 0) := by
      have h0 := (tendsto_sum_nat_add fun k : ℕ ↦ P.real {ω | W ω = k}).comp
        ((strictMono_mul_left_of_pos hd1).tendsto_atTop)
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) h0
      have hsub : {ω | d * N ≤ W ω} = ⋃ j : ℕ, {ω | W ω = j + d * N} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
        exact ⟨fun h ↦ ⟨W ω - d * N, by omega⟩, fun ⟨_, h⟩ ↦ by omega⟩
      have hdisj : Pairwise fun a b : ℕ ↦ Disjoint {ω | W ω = a + d * N} {ω | W ω = b + d * N} :=
        fun _ _ hab ↦ Set.disjoint_left.2 fun _ (h1 : W _ = _) (h2 : W _ = _) ↦
          hab (Nat.add_right_cancel (h1.symm.trans h2))
      rw [hsub, measureReal_def, measure_iUnion₀ hdisj.aedisjoint
        (fun j ↦ hW.nullMeasurable (measurableSet_singleton _)),
        ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top P _)]; exact le_rfl
    have heq_N : ∀ N : ℕ, natPgf P (fun ω ↦ min (W ω) (d * N)) z =
        (∑ k ∈ Finset.range (d * N), (P.real {ω | W ω = k} : ℂ) * z ^ k) +
          (P.real {ω | d * N ≤ W ω} : ℂ) * z ^ (d * N) := fun N ↦ by
      rw [natPgf_eq_sum_of_ae_le (m := d * N)
        (Filter.Eventually.of_forall fun _ ↦ Nat.min_le_right _ _) z, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < d * N := Finset.mem_range.1 hk
        rw [show {ω | min (W ω) (d * N) = k} = {ω | W ω = k} by
          ext ω; simp only [Set.mem_ofPred_eq]; omega]
      · rw [show {ω | min (W ω) (d * N) = d * N} = {ω | d * N ≤ W ω} by
          ext ω; simp only [Set.mem_ofPred_eq]; omega]
    have ht1 : Tendsto (fun N : ℕ ↦ natPgf P (fun ω ↦ min (W ω) (d * N)) z - z ^ m)
        atTop (𝓝 (natPgf P W z - z ^ m)) := by
      refine Tendsto.sub_const ?_ _; simp_rw [heq_N]
      simpa using hpart.add (tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg, norm_pow]
          exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (norm_nonneg z) hz))
          htail_prob)
    rw [show (fun N : ℕ ↦ natPgf P (fun ω ↦ min (W ω) (d * N)) z - z ^ m) =
        fun N : ℕ ↦ (1 - z ^ d) * QN N z from
      funext fun N ↦ (trunc_natPgf_factorization hW hd1 hm_eq hdk N).2 z] at ht1
    exact tendsto_nhds_unique ht1 ((hQ_unif.tendsto_at (mem_closedBall_zero_iff.2 hz)).const_mul _)
  have hQ_ana : AnalyticOnNhd ℂ Q (Metric.ball 0 1) := fun z hz ↦ by
    have hne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - w ^ d ≠ 0 := fun w hw ↦
      sub_ne_zero.2 fun h ↦ (pow_lt_one₀ (norm_nonneg w) (mem_ball_zero_iff.1 hw)
        (by omega : d ≠ 0)).ne' (by rw [← norm_pow, ← h, norm_one])
    have hev : Q =ᶠ[𝓝 z] fun w ↦ (natPgf P W w - w ^ m) / (1 - w ^ d) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by
        dsimp only
        rw [hF_fact w (ball_subset_closedBall hw), mul_div_cancel_left₀ _ (hne w hw)]
    exact (((analyticOnNhd_natPgf_ball P W z hz).sub (analyticAt_id.pow m)).div
      (analyticAt_const.sub (analyticAt_id.pow d)) (hne z hz)).congr hev.symm
  have hQ_sphere_ne : ∀ s ∈ Metric.sphere (0 : ℂ) 1, Q s ≠ 0 := fun s hs hQs ↦ by
    by_cases hsd : s ^ d = 1
    · have hpow : ∀ q : ℕ, s ^ (d * q) = 1 := fun q ↦ by rw [pow_mul, hsd, one_pow]
      have hval : Q s = (((m' : ℝ) - ∑' q : ℕ, P.real {ω | d * q < W ω} : ℝ) : ℂ) := by
        simp only [Q, hpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← Complex.ofReal_tsum, Complex.ofReal_sub, Complex.ofReal_natCast]
      rw [hval, Complex.ofReal_eq_zero] at hQs; linarith
    · have hFs : natPgf P W s - s ^ m = 0 := by
        rw [hF_fact s (sphere_subset_closedBall hs), hQs, mul_zero]
      exact hsd ((natPgf_sphere_eq_pow_iff hW hm1 hW0 hs).1 (sub_eq_zero.1 hFs))
  have hQ0_ne : Q 0 ≠ 0 := by
    have h0 := hF_fact 0 (mem_closedBall_self zero_le_one)
    rw [natPgf_zero, zero_pow (by omega : m ≠ 0), zero_pow (by omega : d ≠ 0), sub_zero,
      sub_zero, one_mul] at h0
    rw [← h0]; exact Complex.ofReal_ne_zero.2 hW0.ne'
  obtain ⟨r, _hr0, hr1, hQ_ann⟩ :
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → Q z ≠ 0 := by
    let K : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) 1 | Q z = 0}
    have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hQ_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      (fun _ hz ↦ hz.1)
    by_cases hK_ne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz₀K.1) fun heq ↦
        hQ_sphere_ne z₀ (mem_sphere_zero_iff_norm.2 heq) hz₀K.2
      refine ⟨(‖z₀‖ + 1) / 2, by positivity, by linarith, fun z hrz hz1 hQz ↦ ?_⟩
      have hle : ‖z‖ ≤ ‖z₀‖ := hz₀max ⟨mem_closedBall_zero_iff.2 hz1, hQz⟩
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      refine ⟨1 / 2, by norm_num, by norm_num, fun z _ hz1 hQz ↦ ?_⟩
      have : z ∈ K := ⟨mem_closedBall_zero_iff.2 hz1, hQz⟩; rwa [hK_ne] at this
  have hAnn_comp : IsCompact {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun _ hz ↦ mem_closedBall_zero_iff.2 hz.2
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := hAnn_comp.exists_isMinOn ⟨1, by simp [hr1.le]⟩
    (continuous_norm.comp_continuousOn (hQ_cont.mono fun _ hz ↦ mem_closedBall_zero_iff.2 hz.2))
  have hev_hurwitz := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    (c := (0 : ℂ)) (r := r) (g := Q) (F := QN) (l := atTop)
    (hQ_ana.mono (closedBall_subset_ball hr1))
    (Filter.Eventually.of_forall fun _ _ _ ↦
      (Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_id.pow _).sub
        (Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow _)))
    (hQ_unif.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr1.le)))
    (fun z hz ↦ hQ_ann z (mem_sphere_zero_iff_norm.1 hz).symm.le
      ((mem_sphere_zero_iff_norm.1 hz).trans_le hr1.le))
  have hev_ann := (Metric.tendstoUniformlyOn_iff.1 hQ_unif) ‖Q z_min‖
    (norm_pos_iff.2 (hQ_ann z_min hz_min_mem.1 hz_min_mem.2))
  obtain ⟨N, hN1, hN_hur, hN_ann⟩ :=
    ((eventually_ge_atTop 1).and (hev_hurwitz.and hev_ann)).exists
  let WN : Ω → ℕ := fun ω ↦ min (W ω) (d * N)
  have hWN_meas : AEMeasurable WN P := (measurable_id.min measurable_const).comp_aemeasurable hW
  have hWN0 : 0 < P.real {ω | WN ω = 0} := by
    have hdN_pos : 0 < d * N := Nat.mul_pos hd1 hN1
    rwa [show {ω | WN ω = 0} = {ω | W ω = 0} by
      ext ω; change min (W ω) (d * N) = 0 ↔ W ω = 0; omega]
  have hWN_mean : ∫ ω, (WN ω : ℝ) ∂P < (m : ℝ) := by
    have hle := mul_le_mul_of_nonneg_left (hWN_int_le N) hd_pos.le
    rw [(trunc_natPgf_factorization hW hd1 hm_eq hdk N).1, mul_div_cancel₀ _ hd_pos.ne'] at hle
    exact hle.trans_lt hmean
  have hWN_sum : Summable fun k : ℕ ↦ P.real {ω | WN ω = k} * (2 : ℝ) ^ k :=
    summable_of_ne_finset_zero (s := Finset.range (d * N + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      have h0 : P {ω | WN ω = k} = 0 := by
        rw [show {ω | WN ω = k} = ∅ by
          ext ω; simp only [Set.mem_empty_iff_false, iff_false]
          change ¬ min (W ω) (d * N) = k; omega, measure_empty]
      simp [measureReal_def, h0]
  obtain ⟨hFN_ana, hFN_cnt⟩ :=
    natPgf_roots_closedBall hWN_meas hm1 hWN0 hWN_mean ⟨2, by norm_num, hWN_sum⟩
  let FN : ℂ → ℂ := fun z ↦ natPgf P WN z - z ^ m
  have hFN_eq : ∀ z : ℂ, FN z = (1 - z ^ d) * QN N z :=
    (trunc_natPgf_factorization hW hd1 hm_eq hdk N).2
  have hQN_ann : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ 1 → QN N z ≠ 0 := fun z hrz hz1 h0 ↦ by
    have hd_lt := hN_ann z (mem_closedBall_zero_iff.2 hz1)
    rw [dist_eq_norm, h0, sub_zero] at hd_lt; exact hd_lt.not_ge (hz_min ⟨hrz, hz1⟩)
  have hQN0_ne : QN N 0 ≠ 0 := by
    have h0 := hFN_eq 0
    simp only [FN, natPgf_zero, zero_pow (by omega : m ≠ 0), zero_pow (by omega : d ≠ 0),
      sub_zero, one_mul] at h0
    rw [← h0]; exact Complex.ofReal_ne_zero.2 hWN0.ne'
  have hQN_ana : AnalyticOnNhd ℂ (QN N) Set.univ := fun _ _ ↦
    (Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_id.pow _).sub
      (Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow _))
  let Rset : Finset ℂ := (Polynomial.nthRootsFinset d (1 : ℂ)).erase 1
  have hRset_card : Rset.card = d - 1 := by
    rw [Finset.card_erase_of_mem ((Polynomial.mem_nthRootsFinset hd1 1).2 (one_pow d)),
      (Complex.isPrimitiveRoot_exp d (by omega)).card_nthRootsFinset]
  have hFN0_ne : FN 0 ≠ 0 := by
    simp only [FN, natPgf_zero, zero_pow (by omega : m ≠ 0), sub_zero]
    exact Complex.ofReal_ne_zero.2 hWN0.ne'
  have hFN_ana2 : AnalyticOnNhd ℂ FN (Metric.closedBall 0 (3 / 2 : ℝ)) := fun z _ ↦ by
    have hev : FN =ᶠ[𝓝 z] fun w ↦ (1 - w ^ d) * QN N w := Filter.Eventually.of_forall hFN_eq
    exact ((analyticAt_const.sub (analyticAt_id.pow d)).mul (hQN_ana z trivial)).congr hev.symm
  obtain ⟨S_fin, hS_fin_mem, _⟩ :=
    hFN_ana2.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
      (mem_closedBall_self (by norm_num)) hFN0_ne
  have hfin_supp : ({s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1} ∩
      Function.support (analyticOrderNatAt FN)).Finite :=
    S_fin.finite_toSet.subset fun z ⟨hz, hs⟩ ↦
      (hS_fin_mem z).2 ⟨mem_ball_zero_iff.2 (hz.1.trans_lt (by norm_num)),
        apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.1 hs)⟩
  let S_int := {s : ℂ | ‖s‖ < 1 ∧ s ≠ 0} ∩ Function.support (analyticOrderNatAt FN)
  let S_bdy := {s : ℂ | ‖s‖ = 1 ∧ s ≠ 1} ∩ Function.support (analyticOrderNatAt FN)
  have hsplit_set : {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1} ∩
      Function.support (analyticOrderNatAt FN) = S_int ∪ S_bdy := by
    ext z; simp only [S_int, S_bdy, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun ⟨⟨hz1, hz0, hzne1⟩, hs⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_or_eq_of_le hz1 with hlt | heq
      · exact .inl ⟨⟨hlt, hz0⟩, hs⟩
      · exact .inr ⟨⟨heq, hzne1⟩, hs⟩
    · rcases h with ⟨⟨hlt, hz0⟩, hs⟩ | ⟨⟨heq, hzne1⟩, hs⟩
      · exact ⟨⟨hlt.le, hz0, fun h1 ↦ by simp [h1] at hlt⟩, hs⟩
      · exact ⟨⟨heq.le, fun h0 ↦ by simp [h0] at heq, hzne1⟩, hs⟩
  have hFN_int : (∑ᶠ s ∈ S_int, analyticOrderNatAt FN s) =
      ∑ᶠ s ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt (QN N) s := by
    rw [finsum_mem_inter_support, ← finsum_ball_analyticOrderNatAt_mul_one_sub_pow hd1 hr1
      (hQN_ana.mono (Set.subset_univ _)) hQN0_ne (fun z hrz hz1 ↦ hQN_ann z hrz hz1.le)
      (fun z _ ↦ hFN_eq z),
      ← finsum_mem_inter_support (analyticOrderNatAt FN) {s : ℂ | ‖s‖ < 1 ∧ s ≠ 0},
      ← finsum_mem_inter_support (analyticOrderNatAt FN) (ball 0 1)]
    refine finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_ball_zero_iff,
      Function.mem_support]
    exact ⟨fun ⟨⟨hz1, _⟩, hs⟩ ↦ ⟨hz1, hs⟩, fun ⟨hz1, hs⟩ ↦
      ⟨⟨hz1, fun h0 ↦ hFN0_ne (h0 ▸ apply_eq_zero_of_analyticOrderNatAt_ne_zero hs)⟩, hs⟩⟩
  have hFN_bdy : (∑ᶠ s ∈ S_bdy, analyticOrderNatAt FN s) = d - 1 := by
    rw [finsum_mem_inter_support, finsum_mem_eq_sum_of_subset _ (t := Rset), ← hRset_card,
      Finset.card_eq_sum_ones]
    · refine Finset.sum_congr rfl fun z hzR ↦ ?_
      have hzd : z ^ d = 1 := (Polynomial.mem_nthRootsFinset hd1 1).1 (Finset.mem_erase.1 hzR).2
      have hzn1 : ‖z‖ = 1 := (pow_left_inj₀ (norm_nonneg z) zero_le_one (by omega : d ≠ 0)).1
        (by rw [← norm_pow, hzd, norm_one, one_pow])
      have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzn1
      have hd_FN : HasDerivAt FN (-((d : ℂ) * z ^ (d - 1)) * QN N z) z := by
        have hd1' : HasDerivAt (fun w : ℂ ↦ 1 - w ^ d) (0 - (d : ℂ) * z ^ (d - 1)) z :=
          (hasDerivAt_const z (1 : ℂ)).sub (hasDerivAt_pow d z)
        have hd2' := (hQN_ana z trivial).differentiableAt.hasDerivAt
        have hmul := hd1'.mul hd2'
        rw [sub_eq_zero.2 hzd.symm, zero_mul, add_zero, zero_sub] at hmul
        exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall hFN_eq)
      have hd_ne : deriv FN z ≠ 0 := by
        rw [hd_FN.deriv]
        exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (Nat.cast_ne_zero.2 (by omega))
          (pow_ne_zero _ hz0))) (hQN_ann z (hzn1.symm ▸ hr1.le) hzn1.le)
      have hzero_FN : FN z = 0 := by rw [hFN_eq z, hzd, sub_self, zero_mul]
      have h1 : analyticOrderAt FN z = 1 :=
        (hFN_ana z (mem_closedBall_zero_iff.2 hzn1.le)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
          hzero_FN hd_ne
      simp [analyticOrderNatAt, h1]
    · rintro z ⟨⟨hzn1, hzne1⟩, hs⟩
      have h0 : FN z = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.1 hs)
      rw [hFN_eq z, mul_eq_zero] at h0
      have h1zd := h0.resolve_right (hQN_ann z (hzn1.symm ▸ hr1.le) hzn1.le)
      exact Finset.mem_coe.2 <| Finset.mem_erase.2
        ⟨hzne1, (Polynomial.mem_nthRootsFinset hd1 1).2 (sub_eq_zero.1 h1zd).symm⟩
    · intro z hzR
      obtain ⟨hzne1, hzd_mem⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hzR)
      have hzd : z ^ d = 1 := (Polynomial.mem_nthRootsFinset hd1 1).1 hzd_mem
      exact ⟨(pow_left_inj₀ (norm_nonneg z) zero_le_one (by omega : d ≠ 0)).1
        (by rw [← norm_pow, hzd, norm_one, one_pow]), hzne1⟩
  have hFN_tot : (∑ᶠ s ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}, analyticOrderNatAt FN s) =
      (∑ᶠ s ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt (QN N) s) + (d - 1) := by
    have hdisj_ib : Disjoint S_int S_bdy :=
      Set.disjoint_left.2 fun _ (h1 : _ ∈ S_int) (h2 : _ ∈ S_bdy) ↦ h1.1.1.ne h2.1.1
    rw [← finsum_mem_inter_support (analyticOrderNatAt FN), hsplit_set,
      finsum_mem_union hdisj_ib
        (hfin_supp.subset (hsplit_set ▸ Set.subset_union_left))
        (hfin_supp.subset (hsplit_set ▸ Set.subset_union_right)),
      hFN_int, hFN_bdy]
  have hQ_cnt_r : (∑ᶠ s ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt Q s) = m - d := by
    rw [← hN_hur]; rw [hFN_cnt] at hFN_tot
    have : d ≤ m := Nat.le_of_dvd hm1 ⟨m', hm'_eq⟩; omega
  have hbdy_eq : {s : ℂ | s ∈ Metric.sphere (0 : ℂ) 1 ∧ s ≠ 1 ∧ natPgf P W s = s ^ m} =
      (Rset : Set ℂ) := by
    ext s; simp only [Set.mem_ofPred_eq, Rset, Finset.coe_erase, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_coe]
    refine ⟨fun ⟨hs, hs1, heq⟩ ↦
      ⟨(Polynomial.mem_nthRootsFinset hd1 1).2 ((natPgf_sphere_eq_pow_iff hW hm1 hW0 hs).1 heq),
        hs1⟩, fun ⟨hsd_mem, hs1⟩ ↦ ?_⟩
    have hsd : s ^ d = 1 := (Polynomial.mem_nthRootsFinset hd1 1).1 hsd_mem
    have hsn : s ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 <|
      (pow_left_inj₀ (norm_nonneg s) zero_le_one (by omega : d ≠ 0)).1
        (by rw [← norm_pow, hsd, norm_one, one_pow])
    exact ⟨hsn, hs1, (natPgf_sphere_eq_pow_iff hW hm1 hW0 hsn).2 hsd⟩
  refine ⟨(finsum_ball_analyticOrderNatAt_mul_one_sub_pow hd1 hr1 hQ_ana hQ0_ne
    (fun z hrz hz1 ↦ hQ_ann z hrz hz1.le)
    (fun z hz ↦ hF_fact z (ball_subset_closedBall hz))).trans hQ_cnt_r, hbdy_eq, ?_⟩
  rw [hbdy_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, hRset_card]

/-- General `L^1` root-counting theorem (with zero radius assumption beyond `1`): under strict net
profit `0 < ∫ (Y - X) ∂P` and `Integrable X`, let `d = stepPeriod P X Y m`; then
`clearedStepGenFun P X Y m z - z ^ m` has `m - d` roots (counted with `analyticOrderNatAt`, all
nonzero) in `Metric.ball 0 1` and `d - 1` unit-circle roots on `Metric.sphere 0 1 \ {1}` (namely
the nontrivial `d`-th roots of unity), totaling `m - 1`. -/
theorem lem_roots_number_general {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hm1 : 1 ≤ m) (hm : ∀ᵐ ω ∂P, Y ω ≤ m)
    (hX0 : 0 < P.real {ω | X ω = 0}) (hYm : 0 < P.real {ω | Y ω = m})
    (hintX : Integrable (fun ω ↦ (X ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P) :
    1 ≤ stepPeriod P X Y m ∧ stepPeriod P X Y m ∣ m ∧
      (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1,
        analyticOrderNatAt (fun z ↦ clearedStepGenFun P X Y m z - z ^ m) s) =
        m - stepPeriod P X Y m ∧
      {s : ℂ | s ∈ Metric.sphere (0 : ℂ) 1 ∧ s ≠ 1 ∧ clearedStepGenFun P X Y m s = s ^ m} =
        ((Polynomial.nthRootsFinset (stepPeriod P X Y m) (1 : ℂ)).erase 1 : Set ℂ) ∧
      (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1,
        analyticOrderNatAt (fun z ↦ clearedStepGenFun P X Y m z - z ^ m) s) +
        Nat.card {s : ℂ | s ∈ Metric.sphere (0 : ℂ) 1 ∧ s ≠ 1 ∧
          clearedStepGenFun P X Y m s = s ^ m} = m - 1 := by
  let W : Ω → ℕ := fun ω ↦ X ω + (m - Y ω)
  have hW : AEMeasurable W P := hX.add ((measurable_const.sub measurable_id).comp_aemeasurable hY)
  have hfun : (fun z ↦ clearedStepGenFun P X Y m z - z ^ m) = fun z ↦ natPgf P W z - z ^ m :=
    funext fun z ↦ by rw [clearedStepGenFun_eq_natPgf_add hXY hX hY hm z]
  have hd_eq : stepPeriod P X Y m = natPgfPeriod P W m := rfl
  have hW0 : 0 < P.real {ω | W ω = 0} := by
    have h0 := clearedStepGenFun_eq_natPgf_add hXY hX hY hm 0
    rw [clearedStepGenFun_zero, natPgf_zero, ← Complex.ofReal_mul, Complex.ofReal_inj] at h0
    simpa only [W, ← h0] using mul_pos hX0 hYm
  obtain ⟨hintW, hmeanW⟩ := integral_add_sub_lt hY hm hintX hnet
  obtain ⟨hd1, hdm, _, _⟩ := natPgfPeriod_props (P := P) (W := W) hm1
  obtain ⟨hint_cnt, hbdy_set, hbdy_card⟩ := natPgf_roots_general hW hm1 hW0 hintW hmeanW
  have hset_eq : {s : ℂ | s ∈ Metric.sphere (0 : ℂ) 1 ∧ s ≠ 1 ∧
      clearedStepGenFun P X Y m s = s ^ m} =
      {s : ℂ | s ∈ Metric.sphere (0 : ℂ) 1 ∧ s ≠ 1 ∧ natPgf P W s = s ^ m} := by
    ext s; simp only [Set.mem_ofPred_eq, clearedStepGenFun_eq_natPgf_add hXY hX hY hm s]; rfl
  rw [hd_eq, hfun, hset_eq]
  have hd_le : natPgfPeriod P W m ≤ m := Nat.le_of_dvd hm1 hdm
  exact ⟨hd1, hdm, hint_cnt, hbdy_set, by rw [hint_cnt, hbdy_card]; omega⟩

/-- Aperiodic specialization (`stepPeriod P X Y m = 1`): all `m - 1` roots lie strictly inside the
open punctured unit disk `Metric.ball 0 1 \ {0}`, with zero roots on `Metric.sphere 0 1 \ {1}`. -/
theorem lem_roots_number_ball_of_aperiodic {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hm1 : 1 ≤ m) (hm : ∀ᵐ ω ∂P, Y ω ≤ m)
    (hX0 : 0 < P.real {ω | X ω = 0}) (hYm : 0 < P.real {ω | Y ω = m})
    (hintX : Integrable (fun ω ↦ (X ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P) (haper : stepPeriod P X Y m = 1) :
    (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1,
      analyticOrderNatAt (fun z ↦ clearedStepGenFun P X Y m z - z ^ m) s) = m - 1 ∧
      (∀ s ∈ Metric.sphere (0 : ℂ) 1, s ≠ 1 → clearedStepGenFun P X Y m s ≠ s ^ m) := by
  obtain ⟨_, _, hcnt, hbdy, _⟩ :=
    lem_roots_number_general hXY hX hY hm1 hm hX0 hYm hintX hnet
  rw [haper] at hcnt hbdy
  refine ⟨hcnt, fun s hs hs1 heq ↦ ?_⟩
  have hmem : s ∈ ((Polynomial.nthRootsFinset 1 (1 : ℂ)).erase 1 : Set ℂ) :=
    hbdy ▸ ⟨hs, hs1, heq⟩
  obtain ⟨hne1, h1⟩ := Finset.mem_erase.1 (Finset.mem_coe.1 hmem)
  exact hne1 (by simpa using (Polynomial.mem_nthRootsFinset Nat.one_pos (1 : ℂ)).1 h1)

/-- Sufficient condition `0 < P.real {ω | X ω + (m - Y ω) = 1}` (in particular holding whenever
`0 < P.real {ω | X ω = 1}` since `0 < P.real {ω | Y ω = m}`) ensuring `stepPeriod P X Y m = 1`
and hence `m - 1` strictly interior roots in `Metric.ball 0 1`. -/
theorem lem_roots_number_ball_of_prob_one_pos {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ} {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hm1 : 1 ≤ m) (hm : ∀ᵐ ω ∂P, Y ω ≤ m)
    (hX0 : 0 < P.real {ω | X ω = 0}) (hYm : 0 < P.real {ω | Y ω = m})
    (hintX : Integrable (fun ω ↦ (X ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P)
    (h1_pos : 0 < P.real {ω | X ω + (m - Y ω) = 1}) :
    stepPeriod P X Y m = 1 ∧
      (∑ᶠ s ∈ Metric.ball (0 : ℂ) 1,
        analyticOrderNatAt (fun z ↦ clearedStepGenFun P X Y m z - z ^ m) s) = m - 1 ∧
      (∀ s ∈ Metric.sphere (0 : ℂ) 1, s ≠ 1 → clearedStepGenFun P X Y m s ≠ s ^ m) := by
  have haper : stepPeriod P X Y m = 1 :=
    Nat.dvd_one.1 ((natPgfPeriod_props (P := P) (W := fun ω ↦ X ω + (m - Y ω)) hm1).2.2.1 1
      h1_pos.ne')
  exact ⟨haper, lem_roots_number_ball_of_aperiodic hXY hX hY hm1 hm hX0 hYm hintX hnet haper⟩

end GeneralRootCount

/-! ### 4. Counterexample without strict net profit -/

section NetProfitCounterexample

private lemma oneQuarter_add_threeQuarters : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by
  rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Canonical `Measure.infinitePi` counterexample (`m = 1`, `Y ≡ 1`, `X ∈ {0, 2}` with weights
`1 / 4` and `3 / 4`, so `E[Y - X] = -1 / 2 < 0`) satisfying all literally stated hypotheses of
the step root-counting lemma while having `1 = m` (`≠ m - 1 = 0`) root (`s = 1 / 3`) in
`{s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}`. -/
theorem roots_number_without_net_profit_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : Ω → ℕ),
      Measurable X ∧ Measurable Y ∧ IndepFun X Y P ∧
      (∀ᵐ ω ∂P, Y ω ≤ 1) ∧ 0 < P.real {ω | X ω = 0} ∧ 0 < P.real {ω | Y ω = 1} ∧
      Integrable (fun ω ↦ (X ω : ℝ)) P ∧ Integrable (fun ω ↦ (Y ω : ℝ)) P ∧
      ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P ≤ 0 ∧
      (∑ᶠ s ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1},
        analyticOrderNatAt (fun z ↦ clearedStepGenFun P X Y 1 z - z ^ 1) s) = 1 ∧
      clearedStepGenFun P X Y 1 (1 / 3 : ℂ) = (1 / 3 : ℂ) ^ 1 ∧
      stepGenFun P X Y (1 / 3 : ℂ) = 1 := by
  let pmfX := twoPointNatPmf 0 2 (by decide) (1 / 4) (3 / 4) oneQuarter_add_threeQuarters
  let P : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ pmfX.toMeasure
  let X : (ℕ → ℕ) → ℕ := fun ω ↦ ω 0
  let Y : (ℕ → ℕ) → ℕ := fun _ ↦ 1
  have hX_meas : Measurable X := measurable_pi_apply 0
  have hY_meas : Measurable Y := measurable_const
  have hXY : IndepFun X Y P := indepFun_const_right (X := X) (1 : ℕ)
  have hprobs := twoPointNatPmf_eval0_real (a := 0) (b := 2) (by decide)
    (p := 1 / 4) (q := 3 / 4) oneQuarter_add_threeQuarters 0
  have hX0_eq : P.real {ω | X ω = 0} = 1 / 4 := by
    have h := hprobs.1; norm_num [ENNReal.toReal_div] at h; simpa [P, pmfX, X] using h
  have hX2_eq : P.real {ω | X ω = 2} = 3 / 4 := by
    have h := hprobs.2; norm_num [ENNReal.toReal_div] at h; simpa [P, pmfX, X] using h
  have hX1_eq : P.real {ω | X ω = 1} = 0 := by
    have h0 : P {ω | X ω = 1} = 0 :=
      measure_mono_null (s := {ω | X ω = 1}) (t := {ω | ¬ (ω 0 = 0 ∨ ω 0 = 2)})
        (fun ω (h1 : ω 0 = 1) h02 ↦ by omega)
        (ae_iff.1 (ae_mem_twoPoint_infinitePi (by decide) oneQuarter_add_threeQuarters 0))
    simp [measureReal_def, h0]
  have hX_le2 : ∀ᵐ ω ∂P, X ω ≤ 2 := by
    filter_upwards [ae_mem_twoPoint_infinitePi (a := 0) (b := 2) (by decide)
      (p := 1 / 4) (q := 3 / 4) oneQuarter_add_threeQuarters 0] with ω hω
    rcases hω with h | h <;> simp [X, h]
  have hY0_eq : P.real {ω | Y ω = 0} = 0 := by simp [Y]
  have hY1_eq : P.real {ω | Y ω = 1} = 1 := by simp [Y, probReal_univ]
  obtain ⟨hintX, hEX⟩ := twoPointNatPmf_integral_cast (a := 0) (b := 2) (by decide)
    oneQuarter_add_threeQuarters
  have hintY : Integrable (fun ω ↦ (Y ω : ℝ)) P := by simp [Y]
  have hEX' : ∫ ω, (X ω : ℝ) ∂P = 3 / 2 := by
    change ∫ ω, (ω 0 : ℝ) ∂P = 3 / 2; rw [hEX]; norm_num [ENNReal.toReal_div]
  have hdrift_le : ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P ≤ 0 := by
    rw [show (fun ω ↦ (Y ω : ℝ) - (X ω : ℝ)) = fun ω ↦ 1 - (X ω : ℝ) by simp [Y],
      integral_sub (integrable_const 1) hintX, integral_const, probReal_univ, one_smul, hEX']
    norm_num
  have hF_eq : ∀ z : ℂ, clearedStepGenFun P X Y 1 z - z ^ 1 =
      (3 / 4 : ℂ) * (z - 1) * (z - 1 / 3) := fun z ↦ by
    rw [clearedStepGenFun_def, natPgf_eq_sum_of_ae_le hX_le2 z]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hX0_eq, hX1_eq, hX2_eq, hY0_eq, hY1_eq]
    norm_num; ring
  have hroot_third : clearedStepGenFun P X Y 1 (1 / 3 : ℂ) = (1 / 3 : ℂ) ^ 1 :=
    sub_eq_zero.1 (by rw [hF_eq]; ring)
  have hord_third :
      analyticOrderNatAt (fun z ↦ clearedStepGenFun P X Y 1 z - z ^ 1) (1 / 3 : ℂ) = 1 := by
    let G : ℂ → ℂ := fun z ↦ (3 / 4 : ℂ) * (z - 1) * (z - 1 / 3)
    have hAG : AnalyticAt ℂ G (1 / 3 : ℂ) := by fun_prop
    have hd : HasDerivAt G ((3 / 4 : ℂ) * ((1 / 3 : ℂ) - 1)) (1 / 3 : ℂ) := by
      have hd1 : HasDerivAt (fun z : ℂ ↦ (3 / 4 : ℂ) * (z - 1)) (3 / 4 : ℂ) (1 / 3 : ℂ) := by
        simpa using ((hasDerivAt_id (1 / 3 : ℂ)).sub_const (1 : ℂ)).const_mul (3 / 4 : ℂ)
      have hd2 : HasDerivAt (fun z : ℂ ↦ z - (1 / 3 : ℂ)) 1 (1 / 3 : ℂ) := by
        simpa using (hasDerivAt_id (1 / 3 : ℂ)).sub_const (1 / 3 : ℂ)
      convert hd1.mul hd2 using 1; ring
    have h1 : analyticOrderAt G (1 / 3 : ℂ) = 1 :=
      hAG.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [G]) (by rw [hd.deriv]; norm_num)
    rw [TauCeti.analyticOrderNatAt_congr (Filter.Eventually.of_forall hF_eq)]
    change (analyticOrderAt G (1 / 3 : ℂ)).toNat = 1
    rw [h1]; rfl
  refine ⟨ℕ → ℕ, inferInstance, P, inferInstance, X, Y, hX_meas, hY_meas,
    hXY, Filter.Eventually.of_forall fun _ ↦ le_rfl,
    by linarith, by linarith, hintX, hintY, hdrift_le, ?_, hroot_third,
    (stepGenFun_eq_one_iff hXY hX_meas.aemeasurable hY_meas.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) (by norm_num)).2 hroot_third⟩
  rw [finsum_mem_eq_sum_of_subset _ (t := ({(1 / 3 : ℂ)} : Finset ℂ))]
  · rw [Finset.sum_singleton]; exact hord_third
  · rintro z ⟨⟨_, _, hzne1⟩, hs⟩
    have hz0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero (Function.mem_support.1 hs)
    rw [hF_eq z, mul_eq_zero, mul_eq_zero] at hz0
    rw [Finset.coe_singleton, Set.mem_singleton_iff]
    rcases hz0 with (⟨hbad | hz1⟩) | hz3
    · norm_num at hbad
    · exact absurd (sub_eq_zero.1 hz1) hzne1
    · exact sub_eq_zero.1 hz3
  · intro z hz
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz; subst hz
    exact ⟨by norm_num, by norm_num, by norm_num⟩

end NetProfitCounterexample

end Papers.arxiv_2306_16897
