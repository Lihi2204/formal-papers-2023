module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalibor Volny, "Martingale approximation of
   non-stationary stochastic processes", arXiv:2311.03134, https://arxiv.org/abs/2311.03134,
   DOI: https://doi.org/10.1142/S0219493706001694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03134/README.md.
-/

public import Papers.arxiv_2311_03134.FunctionSpace
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Source Statement Discrepancy Counterexamples

This module constructs explicit probability-space witnesses documenting two statement
discrepancies in Dalibor Volný, *Martingale approximation of non-stationary stochastic processes*
(`arXiv:2311.03134`):

1. **Proposition 1.4, condition `(7)` denominator (`erratum_prop_1_4_denominator_counterexample`)**:
   On the canonical i.i.d. Rademacher sequence space `(ℕ → ℝ, infinitePi rademacherMeasure)`,
   taking `Z ≡ 1` (`MemLp Z 2 μ`) and deterministic `U_n = √(n log log n)` for `n ≥ 3` (`0` for
   `n ≤ 2`) satisfies the literal inequality `μ(|U_n| > x) ≤ μ(|Z| > x / √(n log log n))` for
   every `n ≥ 3` and `x > 0`, while `|U_n| / √(n log log n) = 1` everywhere for `n ≥ 3`. Replacing
   the denominator `√(n log log n)` by `√(log log n)` (for `n ≥ 3`) restores the Borel–Cantelli
   summability step in the proof.
2. **Proposition 4(ii), boundary shift and two-sided prefactor
   (`erratum_prop_4_ii_shift_counterexample`, `erratum_prop_4_ii_two_sided_counterexample`)**:
   - Because `∑_{i=1}^n X_i = ∑_{i=1}^n Y_i + U_1 - U_{n+1}` involves two coboundary terms bounded
     by `b`, the shift is `x - 2 * b / n` rather than `x - b / n` (witnessed at `n = 1`, `a = 1`,
     `b = 1`, `x = 3 / 2` on `Unit`).
   - Because the event `{|∑_{i=1}^n X_i| > x * n}` is two-sided, two-sided Azuma–Hoeffding carries
     a leading factor of `2` (witnessed even for `b = 0` at `n = 1`, `a = 1`,
     `x = 1 / 2` on `Bool`).

## Main declarations

* `Papers.arxiv_2311_03134.rademacherSeqMeasure`
* `Papers.arxiv_2311_03134.erratumProp14Dominator`,
  `Papers.arxiv_2311_03134.erratumProp14Coboundary`,
  `Papers.arxiv_2311_03134.erratumProp14MartDiff`,
  `Papers.arxiv_2311_03134.erratumProp14Process`,
  `Papers.arxiv_2311_03134.erratum_prop_1_4_denominator_counterexample`
* `Papers.arxiv_2311_03134.erratumProp4ShiftMartDiff`,
  `Papers.arxiv_2311_03134.erratumProp4ShiftCoboundary`,
  `Papers.arxiv_2311_03134.erratumProp4ShiftProcess`,
  `Papers.arxiv_2311_03134.erratum_prop_4_ii_shift_counterexample`
* `Papers.arxiv_2311_03134.fairBoolMeasure`,
  `Papers.arxiv_2311_03134.fairBoolFiltration`,
  `Papers.arxiv_2311_03134.erratumProp4TwoSidedMartDiff`,
  `Papers.arxiv_2311_03134.erratumProp4TwoSidedCoboundary`,
  `Papers.arxiv_2311_03134.erratumProp4TwoSidedProcess`,
  `Papers.arxiv_2311_03134.erratum_prop_4_ii_two_sided_counterexample`

## Source correspondence

* `main.tex`, Proposition 4(ii) (`lines 505–509`) and
  Proposition 1.4 (`lines 597–603`, `693–703`).

## Formalization Notes

* Formalizes the compiling counterexamples for the two discrepancies above.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2311_03134

/-! ### Iterated logarithm positivity for `n ≥ 3` -/

section IteratedLog

private lemma three_gt_exp_one : Real.exp 1 < (3 : ℝ) :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1)
    (lt_of_lt_of_le three_gt_exp_one (by exact_mod_cast hn))

private lemma log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.log (Real.log (n : ℝ)) :=
  Real.log_pos (one_lt_log_of_three_le hn)

private lemma sqrt_mul_log_log_pos_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (log_log_pos_of_three_le hn))

end IteratedLog

/-! ### Counterexample 1: Proposition 1.4 condition `(7)` denominator -/

section Prop14Denominator

/-- Canonical product probability measure of i.i.d. Rademacher variables on `ℕ → ℝ`. -/
noncomputable def rademacherSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)

instance : IsProbabilityMeasure rademacherSeqMeasure := by
  unfold rademacherSeqMeasure
  infer_instance

/-- Constant unit random variable `Z ≡ 1` on `ℕ → ℝ`. -/
def erratumProp14Dominator (_ : ℕ → ℝ) : ℝ := 1

/-- Deterministic coboundary sequence `U_n = √(n log log n)` for `n ≥ 3` (`0` for `n ≤ 2`). -/
noncomputable def erratumProp14Coboundary (n : ℤ) (_ : ℕ → ℝ) : ℝ :=
  if (3 : ℤ) ≤ n then Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) else 0

/-- Coordinate martingale difference sequence `Y_n(ω) = ω(n)` for `n ≥ 0` (`0` for `n < 0`). -/
def erratumProp14MartDiff (n : ℤ) (ω : ℕ → ℝ) : ℝ :=
  if (0 : ℤ) ≤ n then ω n.toNat else 0

/-- Coboundary-perturbed process `X_n = Y_n + U_n - U_{n+1}`. -/
noncomputable def erratumProp14Process (n : ℤ) (ω : ℕ → ℝ) : ℝ :=
  erratumProp14MartDiff n ω + erratumProp14Coboundary n ω - erratumProp14Coboundary (n + 1) ω

/-- `erratumProp14Dominator` belongs to `L²(rademacherSeqMeasure)`. -/
theorem memLp_erratumProp14Dominator :
    MemLp erratumProp14Dominator 2 rademacherSeqMeasure :=
  memLp_const (1 : ℝ)

/-- Every term `erratumProp14Coboundary i` belongs to `L²(rademacherSeqMeasure)`. -/
theorem memLp_erratumProp14Coboundary (i : ℤ) :
    MemLp (erratumProp14Coboundary i) 2 rademacherSeqMeasure :=
  memLp_const _

private lemma rademacherMeasure_sq_ae_eq_one :
    (fun x : ℝ ↦ x ^ 2) =ᵐ[TauCeti.Probability.rademacherMeasure] fun _ ↦ (1 : ℝ) := by
  rw [Filter.EventuallyEq, ae_iff, TauCeti.Probability.rademacherMeasure_eq]
  simp [Measure.dirac_apply]

private lemma memLp_eval_rademacherSeqMeasure (k : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω k) 2 rademacherSeqMeasure := by
  have hmap : Measure.map (fun ω : ℕ → ℝ ↦ ω k) rademacherSeqMeasure =
      TauCeti.Probability.rademacherMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_pi_apply k).aemeasurable).mp ?_
  rw [hmap]
  refine (memLp_const (1 : ℝ)).congr_norm aestronglyMeasurable_id ?_
  filter_upwards [rademacherMeasure_sq_ae_eq_one] with x hx
  have hsq : |x| ^ 2 = 1 := by simpa [sq_abs] using hx
  have habs : |x| = 1 := by
    nlinarith [abs_nonneg x]
  simp [Real.norm_eq_abs, habs]

/-- Every term `erratumProp14MartDiff i` belongs to `L²(rademacherSeqMeasure)`. -/
theorem memLp_erratumProp14MartDiff (i : ℤ) :
    MemLp (erratumProp14MartDiff i) 2 rademacherSeqMeasure := by
  unfold erratumProp14MartDiff
  split_ifs
  · exact memLp_eval_rademacherSeqMeasure i.toNat
  · exact MemLp.zero

/-- For all `n ≥ 3` and `x : ℝ`, the literal inequality `(7)` from `main.tex` line 599 holds
between `erratumProp14Coboundary n` and `erratumProp14Dominator`. -/
theorem erratumProp14_literal_tail_bound (n : ℕ) (hn : 3 ≤ n) (x : ℝ) :
    rademacherSeqMeasure {ω | x < |erratumProp14Coboundary (n : ℤ) ω|} ≤
      rademacherSeqMeasure
        {ω | x / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) <
          |erratumProp14Dominator ω|} := by
  set φ : ℝ := Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))
  have hφ : 0 < φ := sqrt_mul_log_log_pos_of_three_le hn
  have hnZ : (3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hU : ∀ ω, |erratumProp14Coboundary (n : ℤ) ω| = φ := fun ω ↦ by
    simp only [erratumProp14Coboundary, hnZ, ↓reduceIte, Int.cast_natCast, φ]
    exact abs_of_pos hφ
  have hZ : ∀ ω, |erratumProp14Dominator ω| = 1 := fun _ ↦ by
    simp [erratumProp14Dominator]
  rcases lt_or_ge x φ with hlt | hge
  · have huniv : {ω | x / φ < |erratumProp14Dominator ω|} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hZ]
      exact (div_lt_one hφ).mpr hlt
    rw [huniv, measure_univ]
    exact prob_le_one
  · have hempty : {ω | x < |erratumProp14Coboundary (n : ℤ) ω|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hU]
      exact hge
    rw [hempty, measure_empty]
    exact zero_le

/-- For every `n ≥ 3` and every `ω`, `|U_n(ω)| / √(n log log n) = 1`, falsifying `(10)`. -/
theorem erratumProp14_normalized_ratio_eq_one (n : ℕ) (hn : 3 ≤ n) (ω : ℕ → ℝ) :
    |erratumProp14Coboundary (n : ℤ) ω| /
      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) = 1 := by
  have hφ : 0 < Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    sqrt_mul_log_log_pos_of_three_le hn
  have hnZ : (3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  simp only [erratumProp14Coboundary, hnZ, ↓reduceIte, Int.cast_natCast, abs_of_pos hφ]
  exact div_self hφ.ne'

/-- **Counterexample to the literal denominator in Proposition 1.4, condition `(7)`**:
On `(ℕ → ℝ, rademacherSeqMeasure)`, `(erratumProp14Process, erratumProp14MartDiff,
erratumProp14Coboundary)` satisfy `X_i = Y_i + U_i - U_{i+1}` with square-integrable `Y_i, U_i`
and `Z ≡ 1 ∈ L²(μ)` satisfying `μ(|U_n| > x) ≤ μ(|Z| > x / √(n log log n))` for all `n ≥ 3`
and `x > 0`, yet `|U_n(ω)| / √(n log log n) = 1` everywhere for `n ≥ 3`. -/
theorem erratum_prop_1_4_denominator_counterexample :
    (∀ i : ℤ, MemLp (erratumProp14MartDiff i) 2 rademacherSeqMeasure) ∧
      (∀ i : ℤ, MemLp (erratumProp14Coboundary i) 2 rademacherSeqMeasure) ∧
      (∀ i : ℤ, ∀ ω, erratumProp14Process i ω =
        erratumProp14MartDiff i ω + erratumProp14Coboundary i ω -
          erratumProp14Coboundary (i + 1) ω) ∧
      MemLp erratumProp14Dominator 2 rademacherSeqMeasure ∧
      (∀ n : ℕ, 3 ≤ n → ∀ x > 0,
        rademacherSeqMeasure {ω | x < |erratumProp14Coboundary (n : ℤ) ω|} ≤
          rademacherSeqMeasure
            {ω | x / Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) <
              |erratumProp14Dominator ω|}) ∧
      (∀ ω, ∀ n : ℕ, 3 ≤ n →
        |erratumProp14Coboundary (n : ℤ) ω| /
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) = 1) :=
  ⟨memLp_erratumProp14MartDiff,
    memLp_erratumProp14Coboundary,
    fun _ _ ↦ rfl,
    memLp_erratumProp14Dominator,
    fun n hn x _ ↦ erratumProp14_literal_tail_bound n hn x,
    fun ω n hn ↦ erratumProp14_normalized_ratio_eq_one n hn ω⟩

end Prop14Denominator

/-! ### Counterexample 2: Proposition 4(ii) boundary shift `x - b / n` vs `x - 2 * b / n` -/

section Prop4iiShift

/-- Zero martingale difference sequence on `Unit`. -/
def erratumProp4ShiftMartDiff (_ : ℤ) (_ : Unit) : ℝ := 0

/-- Deterministic coboundary sequence `U_1 = 1` and `U_i = -1` for `i ≠ 1` on `Unit`. -/
def erratumProp4ShiftCoboundary (i : ℤ) (_ : Unit) : ℝ :=
  if i = 1 then 1 else -1

/-- Coboundary process `X_i = Y_i + U_i - U_{i+1}` on `Unit`. -/
def erratumProp4ShiftProcess (i : ℤ) (ω : Unit) : ℝ :=
  erratumProp4ShiftMartDiff i ω + erratumProp4ShiftCoboundary i ω -
    erratumProp4ShiftCoboundary (i + 1) ω

/-- `erratumProp4ShiftMartDiff` is a martingale difference sequence with respect to the trivial
filtration `⊥` on `(Unit, Measure.dirac ())`. -/
theorem isMartingaleDiffSeq_erratumProp4ShiftMartDiff :
    IsMartingaleDiffSeq (⊥ : MeasureTheory.Filtration ℤ inferInstance)
      (Measure.dirac ()) erratumProp4ShiftMartDiff := by
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ integrable_const 0, fun _ ↦ ?_⟩
  change (Measure.dirac ())[(0 : Unit → ℝ) | ⊥] =ᵐ[Measure.dirac ()] 0
  rw [condExp_zero]

/-- **Counterexample to the `x - b / n` shift in Proposition 4(ii)**:
With `n = 1`, `a = 1`, `b = 1`, and `x = 3 / 2 > b / n`, `Y_i ≡ 0` (`‖Y_i‖_∞ ≤ 1`) and
`U_i ∈ {-1, 1}` (`‖U_i‖_∞ ≤ 1`) yield `X_1 = U_1 - U_2 = 2`, so
`μ(|∑_{i=1}^1 X_i| > (3 / 2) * 1) = 1 > exp(-1 * (3 / 2 - 1 / 1)^2 / (2 * 1^2))`. -/
theorem erratum_prop_4_ii_shift_counterexample :
    let μ : Measure Unit := Measure.dirac ()
    IsMartingaleDiffSeq (⊥ : MeasureTheory.Filtration ℤ inferInstance) μ erratumProp4ShiftMartDiff ∧
      (∀ i : ℤ, eLpNorm (erratumProp4ShiftMartDiff i) ⊤ μ ≤ 1) ∧
      (∀ i : ℤ, eLpNorm (erratumProp4ShiftCoboundary i) ⊤ μ ≤ 1) ∧
      (∀ i : ℤ, ∀ ω, erratumProp4ShiftProcess i ω =
        erratumProp4ShiftMartDiff i ω + erratumProp4ShiftCoboundary i ω -
          erratumProp4ShiftCoboundary (i + 1) ω) ∧
      Real.exp (-(1 : ℝ) * (3 / 2 - 1 / 1) ^ 2 / (2 * 1 ^ 2)) <
        μ.real
          {ω | (3 / 2) * (1 : ℝ) < |∑ i ∈ Finset.Icc (1 : ℤ) 1, erratumProp4ShiftProcess i ω|} := by
  intro μ
  refine ⟨isMartingaleDiffSeq_erratumProp4ShiftMartDiff, fun i ↦ ?_, fun i ↦ ?_, fun _ _ ↦ rfl, ?_⟩
  · have h0 : erratumProp4ShiftMartDiff i = 0 := rfl
    rw [h0, eLpNorm_zero]
    exact zero_le
  · refine (eLpNorm_le_of_ae_bound (C := 1) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ ↦ ?_)).trans (by norm_num)
    change ‖erratumProp4ShiftCoboundary i ()‖ ≤ 1
    by_cases hi : i = 1 <;> simp [erratumProp4ShiftCoboundary, hi]
  · have hset : {ω : Unit | (3 / 2) * (1 : ℝ) <
        |∑ i ∈ Finset.Icc (1 : ℤ) 1, erratumProp4ShiftProcess i ω|} = Set.univ := by
      ext ⟨⟩
      simp only [Finset.Icc_self, Finset.sum_singleton, erratumProp4ShiftProcess,
        erratumProp4ShiftMartDiff, erratumProp4ShiftCoboundary, ↓reduceIte,
        show (1 : ℤ) + 1 ≠ 1 by decide, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      norm_num
    rw [hset, probReal_univ, Real.exp_lt_one_iff]
    norm_num

end Prop4iiShift

/-! ### Counterexample 3: Proposition 4(ii) missing factor `2` for two-sided tails -/

section Prop4iiTwoSided

/-- Fair coin probability measure on `Bool`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure fairBoolMeasure where
  measure_univ := by
    simp only [fairBoolMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Two-step filtration on `Bool` equal to `⊥` for `i ≤ 0` and `⊤` for `i ≥ 1`. -/
def fairBoolFiltration : MeasureTheory.Filtration ℤ (inferInstance : MeasurableSpace Bool) where
  seq i := if i ≤ 0 then ⊥ else ⊤
  mono' i j hij := by
    dsimp only
    split_ifs with hi hj hj
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  le' i := by
    split_ifs
    · exact bot_le
    · exact le_rfl

/-- Martingale difference sequence `Y_1(ω) = ±1` on `Bool` and `Y_i = 0` for `i ≠ 1`. -/
def erratumProp4TwoSidedMartDiff (i : ℤ) (ω : Bool) : ℝ :=
  if i = 1 then cond ω 1 (-1) else 0

/-- Identically zero coboundary sequence on `Bool`. -/
def erratumProp4TwoSidedCoboundary (_ : ℤ) (_ : Bool) : ℝ := 0

/-- Process `X_i = Y_i + U_i - U_{i+1}` on `Bool`. -/
def erratumProp4TwoSidedProcess (i : ℤ) (ω : Bool) : ℝ :=
  erratumProp4TwoSidedMartDiff i ω + erratumProp4TwoSidedCoboundary i ω -
    erratumProp4TwoSidedCoboundary (i + 1) ω

/-- `erratumProp4TwoSidedMartDiff` is a martingale difference sequence with respect to
`(fairBoolFiltration, fairBoolMeasure)`. -/
theorem isMartingaleDiffSeq_erratumProp4TwoSidedMartDiff :
    IsMartingaleDiffSeq fairBoolFiltration fairBoolMeasure erratumProp4TwoSidedMartDiff := by
  refine ⟨fun i ↦ ?_, fun i ↦ Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun ω ↦ ?_), fun i ↦ ?_⟩
  · by_cases hi0 : i ≤ 0
    · have hzero : erratumProp4TwoSidedMartDiff i = 0 := by
        ext ω
        have hi1 : i ≠ 1 := by omega
        simp [erratumProp4TwoSidedMartDiff, hi1]
      rw [hzero]
      exact stronglyMeasurable_const
    · have htop : fairBoolFiltration i = ⊤ := ite_eq_right_iff.mpr fun h ↦ absurd h hi0
      rw [htop]
      exact Measurable.of_discrete.stronglyMeasurable
  · simp only [erratumProp4TwoSidedMartDiff, Real.norm_eq_abs]
    split_ifs
    · cases ω <;> norm_num
    · norm_num
  · by_cases hi : i = 1
    · subst hi
      have h0 : fairBoolFiltration (1 - 1) = ⊥ := rfl
      rw [h0, condExp_bot']
      refine Filter.EventuallyEq.of_eq (funext fun _ ↦ ?_)
      have hint : ∀ b : Bool,
          Integrable (fun x : Bool ↦ cond x (1 : ℝ) (-1)) ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
        fun b ↦ (integrable_dirac (by simp)).smul_measure (by norm_num)
      simp only [Pi.zero_apply, fairBoolMeasure, erratumProp4TwoSidedMartDiff, ↓reduceIte]
      rw [integral_add_measure (hint true) (hint false), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]
      simp [smul_eq_mul]
    · have hzero : erratumProp4TwoSidedMartDiff i = 0 := by
        ext ω
        simp [erratumProp4TwoSidedMartDiff, hi]
      rw [hzero, condExp_zero]

/-- **Counterexample to the missing factor `2` in Proposition 4(ii)**:
With `n = 1`, `a = 1`, `b = 0` (`U_i ≡ 0`), and `x = 1 / 2 > 0`, the symmetric Rademacher
martingale difference `Y_1 = ±1` on `(Bool, fairBoolMeasure)` satisfies `|X_1| = 1 > 1 / 2`
everywhere, so `μ(|∑_{i=1}^1 X_i| > (1 / 2) * 1) = 1 > exp(-1 * (1 / 2 - 0)^2 / (2 * 1^2))`. -/
theorem erratum_prop_4_ii_two_sided_counterexample :
    IsMartingaleDiffSeq fairBoolFiltration fairBoolMeasure erratumProp4TwoSidedMartDiff ∧
      (∀ i : ℤ, eLpNorm (erratumProp4TwoSidedMartDiff i) ⊤ fairBoolMeasure ≤ 1) ∧
      (∀ i : ℤ, eLpNorm (erratumProp4TwoSidedCoboundary i) ⊤ fairBoolMeasure ≤ 0) ∧
      (∀ i : ℤ, ∀ ω, erratumProp4TwoSidedProcess i ω =
        erratumProp4TwoSidedMartDiff i ω + erratumProp4TwoSidedCoboundary i ω -
          erratumProp4TwoSidedCoboundary (i + 1) ω) ∧
      Real.exp (-(1 : ℝ) * (1 / 2 - 0 / 1) ^ 2 / (2 * 1 ^ 2)) <
        fairBoolMeasure.real
          {ω | (1 / 2) * (1 : ℝ) <
            |∑ i ∈ Finset.Icc (1 : ℤ) 1, erratumProp4TwoSidedProcess i ω|} := by
  refine ⟨isMartingaleDiffSeq_erratumProp4TwoSidedMartDiff, fun i ↦ ?_, fun i ↦ ?_,
    fun _ _ ↦ rfl, ?_⟩
  · refine (eLpNorm_le_of_ae_bound (C := 1) Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)).trans (by norm_num)
    simp only [erratumProp4TwoSidedMartDiff, Real.norm_eq_abs]
    split_ifs
    · cases ω <;> norm_num
    · norm_num
  · have h0 : erratumProp4TwoSidedCoboundary i = 0 := rfl
    rw [h0, eLpNorm_zero]
  · have hset : {ω : Bool | (1 / 2) * (1 : ℝ) <
        |∑ i ∈ Finset.Icc (1 : ℤ) 1, erratumProp4TwoSidedProcess i ω|} = Set.univ := by
      ext ω
      cases ω <;>
        simp only [Finset.Icc_self, Finset.sum_singleton, erratumProp4TwoSidedProcess,
          erratumProp4TwoSidedMartDiff, erratumProp4TwoSidedCoboundary, ↓reduceIte,
          Bool.cond_true, Bool.cond_false, Set.mem_ofPred_eq, Set.mem_univ, iff_true] <;>
        norm_num
    rw [hset, probReal_univ, Real.exp_lt_one_iff]
    norm_num

end Prop4iiTwoSided

end Papers.arxiv_2311_03134
