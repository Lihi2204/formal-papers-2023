module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.MainResults
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Two-Regime Mixture Source Distribution for Agnostic MDL Tightness

Constructs the two-regime mixture source `twoRegimeSource α β hα hβ` (`paper_tightness.tex:12`)
with `X 0 ~ Ber(α)`, remaining bits `X (n + 1) ~ Ber(1 / 2)` independently, `Y = X 1` when
`X 0 = false`, and `Y ~ Ber(β)` independently when `X 0 = true`, along with the Bayes-optimal
program `twoRegimeBayesProg`.

## Main declarations
* `twoRegimeMarginal`, `twoRegimeSource`, `fst_twoRegimeSource`
* `nonAtomicMarginal_twoRegimeSource`, `labelConsistent_twoRegimeSource`
* `twoRegime_integrable_logb_disambigPrefixLen`, `twoRegime_tendsto_logb_quenchedPrefixLen_div`
* `twoRegimeBayesProg`, `isTotalProg_twoRegimeBayesProg`, `evalProgBool_twoRegimeBayesProg`
* `twoRegime_popErrorFn_eq`, `isBayesPredictor_twoRegimeSource`, `bayesError_twoRegimeSource`

## Source correspondence
`paper_tightness.tex` (, line 12,
`arXiv:2302.07263v1`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_07263

open Computability MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section TwoRegimeModel

/-- Input marginal on `ℕ → Bool`: `X 0 ~ Ber(α)` and `X (n + 1) ~ Ber(1 / 2)` independently. -/
noncomputable def twoRegimeMarginal (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun n : ℕ ↦
    if n = 0 then ProbabilityTheory.bernoulliMeasure true false ⟨α, hα⟩
    else ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

lemma twoRegimeMarginal_def (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    twoRegimeMarginal α hα = Measure.infinitePi fun n : ℕ ↦
      if n = 0 then ProbabilityTheory.bernoulliMeasure true false ⟨α, hα⟩
      else ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ := by rfl

/-- `twoRegimeMarginal α hα` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureTwoRegimeMarginal (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (twoRegimeMarginal α hα) := by
  rw [twoRegimeMarginal_def]; infer_instance

/-- Two-regime mixture source on `(ℕ → Bool) × Bool` (`paper_tightness.tex:12`):
`X ~ twoRegimeMarginal α hα`, `Y = X 1` when `X 0 = false`, and `Y ~ Ber(β)` independently
when `X 0 = true`. -/
noncomputable def twoRegimeSource (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    Measure ((ℕ → Bool) × Bool) :=
  ((twoRegimeMarginal α hα).prod
    (ProbabilityTheory.bernoulliMeasure true false ⟨β, hβ⟩)).map
    (fun p ↦ (p.1, if p.1 0 = false then p.1 1 else p.2))

lemma twoRegimeSource_def (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    twoRegimeSource α β hα hβ =
      ((twoRegimeMarginal α hα).prod
        (ProbabilityTheory.bernoulliMeasure true false ⟨β, hβ⟩)).map
        (fun p ↦ (p.1, if p.1 0 = false then p.1 1 else p.2)) := by rfl

private lemma twoRegime_m_bit0 : Measurable fun x : ℕ → Bool ↦ x 0 := measurable_pi_apply 0
private lemma twoRegime_m_bit1 : Measurable fun x : ℕ → Bool ↦ x 1 := measurable_pi_apply 1

private lemma measurable_twoRegimeMap :
    Measurable fun p : (ℕ → Bool) × Bool ↦ (p.1, if p.1 0 = false then p.1 1 else p.2) :=
  measurable_fst.prodMk <| Measurable.ite
    ((twoRegime_m_bit0.comp measurable_fst) (measurableSet_singleton false))
    (twoRegime_m_bit1.comp measurable_fst) measurable_snd

/-- `twoRegimeSource α β hα hβ` is a probability measure on `(ℕ → Bool) × Bool`. -/
instance instIsProbabilityMeasureTwoRegimeSource (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) : IsProbabilityMeasure (twoRegimeSource α β hα hβ) :=
  ⟨by rw [twoRegimeSource_def, Measure.map_apply measurable_twoRegimeMap MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- The input marginal of `twoRegimeSource α β hα hβ` is `twoRegimeMarginal α hα`. -/
@[simp] theorem fst_twoRegimeSource (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    (twoRegimeSource α β hα hβ).fst = twoRegimeMarginal α hα := by
  rw [Measure.fst, twoRegimeSource_def, Measure.map_map measurable_fst measurable_twoRegimeMap]
  exact Measure.fst_prod

private lemma bernoulliMeasure_singleton_eq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (y : Bool) :
    (ProbabilityTheory.bernoulliMeasure true false ⟨p, hp⟩) {y} =
      ENNReal.ofReal (if y then p else 1 - p) := by
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  cases y <;> [rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      Bool.false_ne_true.symm rfl];
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl
      Bool.false_ne_true]] <;> simp

/-- Measurability of `{x : ℕ → Bool | x 0 = b}`. -/
lemma twoRegime_mset_bit0 (b : Bool) : MeasurableSet {x : ℕ → Bool | x 0 = b} :=
  twoRegime_m_bit0 (measurableSet_singleton b)

/-- Measurability of `{xy : (ℕ → Bool) × Bool | xy.1 0 = b}`. -/
lemma twoRegime_mset_xy0 (b : Bool) : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = b} :=
  (twoRegime_m_bit0.comp measurable_fst) (measurableSet_singleton b)

/-- Marginal probability of `X 0 = b` under `twoRegimeMarginal α hα`. -/
lemma twoRegimeMarginal_bit0 (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (b : Bool) :
    twoRegimeMarginal α hα {x : ℕ → Bool | x 0 = b} = ENNReal.ofReal (if b then α else 1 - α) ∧
      (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = b} = if b then α else 1 - α := by
  have hm : twoRegimeMarginal α hα {x : ℕ → Bool | x 0 = b} =
      ENNReal.ofReal (if b then α else 1 - α) := by
    rw [show {x : ℕ → Bool | x 0 = b} = Set.pi (Finset.range 1) (fun _ ↦ {b}) by
        ext x; simp,
      twoRegimeMarginal_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
    simp [bernoulliMeasure_singleton_eq hα b]
  refine ⟨hm, ?_⟩
  have hnn : 0 ≤ if b then α else 1 - α := by cases b <;> simp <;> linarith [hα.1, hα.2]
  rw [Measure.real, hm, ENNReal.toReal_ofReal hnn]

private lemma twoRegimeMarginal_tail_cylinder (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (b : ℕ)
    (x : ℕ → Bool) :
    twoRegimeMarginal α hα (Set.pi (Finset.Ico 1 (b + 1)) fun n ↦ {x n}) = (1 / 2 : ℝ≥0∞) ^ b := by
  rw [twoRegimeMarginal_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]
  have hfac : ∀ n ∈ Finset.Ico 1 (b + 1),
      (if n = 0 then ProbabilityTheory.bernoulliMeasure true false ⟨α, hα⟩
       else ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) {x n} = 1 / 2 :=
    fun n hn ↦ by
      have hne : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
      rw [ite_eq_right hne, bernoulliMeasure_singleton_eq]
      cases x n <;> norm_num [ENNReal.ofReal_div_of_pos]
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel]

private lemma mset_prefixBits_eq (k : ℕ) :
    MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | prefixBits k q.1 = prefixBits k q.2} := by
  have mp : Measurable fun x : ℕ → Bool ↦ prefixBits k x :=
    (show (fun x : ℕ → Bool ↦ prefixBits k x) = fun x ↦ List.ofFn fun i : Fin k ↦ x i from
      funext fun x ↦ prefixBits_def k x) ▸ (Measurable.of_discrete (α := Fin k → Bool)
        (f := List.ofFn)).comp (measurable_pi_iff.2 fun i : Fin k ↦ measurable_pi_apply i.1)
  exact ((mp.comp measurable_fst).prodMk (mp.comp measurable_snd))
    (MeasurableSet.of_discrete (s := {p : List Bool × List Bool | p.1 = p.2}))

/-- Shifted prefix-collision bound under `twoRegimeMarginal α hα`:
`P(X[:b+1] = X'[:b+1]) ≤ (1 / 2) ^ b` for every `α ∈ [0, 1]`. -/
theorem twoRegime_prod_prefixBits_le (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (b : ℕ) :
    ((twoRegimeMarginal α hα).prod (twoRegimeMarginal α hα))
      {q : (ℕ → Bool) × (ℕ → Bool) | prefixBits (b + 1) q.1 = prefixBits (b + 1) q.2} ≤
      (1 / 2 : ℝ≥0∞) ^ b := by
  rw [Measure.prod_apply (mset_prefixBits_eq (b + 1))]
  have hslice (x : ℕ → Bool) :
      twoRegimeMarginal α hα {y | prefixBits (b + 1) x = prefixBits (b + 1) y} ≤
        (1 / 2 : ℝ≥0∞) ^ b := by
    refine (measure_mono fun y hy ↦ ?_).trans_eq (twoRegimeMarginal_tail_cylinder α hα b x)
    simp only [mem_ofPred_eq, prefixBits_def, List.ofFn_inj, funext_iff] at hy
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_Ico, mem_singleton_iff]
    exact fun n ⟨_, hlt⟩ ↦ (hy ⟨n, hlt⟩).symm
  simp_rw [preimage_ofPred_eq]
  exact (lintegral_mono hslice).trans_eq (by simp)

/-- Input marginal of `twoRegimeSource α β hα hβ` is non-atomic for all `α, β ∈ [0, 1]`. -/
theorem nonAtomicMarginal_twoRegimeSource (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) : NonAtomicMarginal (twoRegimeSource α β hα hβ) := by
  rw [nonAtomicMarginal_iff, fst_twoRegimeSource]
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) (Filter.Eventually.of_forall fun b ↦ ?_)) bot_le
  exact (measure_mono fun q (hq : q ∈ {q : (ℕ → Bool) × (ℕ → Bool) | q.1 = q.2}) ↦
    show prefixBits (b + 1) q.1 = prefixBits (b + 1) q.2 by rw [mem_ofPred_eq.mp hq]).trans
    (twoRegime_prod_prefixBits_le α hα b)

/-- `twoRegimeSource α β hα hβ` is label-consistent for all `α, β`. -/
theorem labelConsistent_twoRegimeSource (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) : LabelConsistent (twoRegimeSource α β hα hβ) :=
  (nonAtomicMarginal_twoRegimeSource α β hα hβ).labelConsistent

private lemma twoRegime_tail_disambig_le (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (m b : ℕ) :
    iidSampleMeasure (twoRegimeSource α β hα hβ) m
      {S : Fin m → (ℕ → Bool) × Bool | b + 1 < disambigPrefixLen S} ≤
      ((m * m : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ b := by
  classical
  let D := twoRegimeSource α β hα hβ
  let P := iidSampleMeasure D m
  let E (q : Fin m × Fin m) : Set (Fin m → (ℕ → Bool) × Bool) :=
    if q.1 = q.2 then ∅ else {S | prefixBits (b + 1) (S q.1).1 = prefixBits (b + 1) (S q.2).1}
  refine (measure_mono fun S hS ↦ ?_).trans ((measure_biUnion_finset_le Finset.univ E).trans ?_)
  · have hnd := (disambiguates_iff.not).mp fun hd ↦ Nat.not_lt.mpr (disambigPrefixLen_le hd) hS
    push Not at hnd; rcases hnd with ⟨i, j, hp, hne⟩
    exact mem_biUnion (Finset.mem_univ (i, j))
      (by simp [E, show i ≠ j from fun h ↦ hne (by rw [h]), hp])
  · refine (Finset.sum_le_sum fun ⟨i, j⟩ _ ↦ ?_).trans_eq (show
        (∑ _q : Fin m × Fin m, (1 / 2 : ℝ≥0∞) ^ b) =
          ((m * m : ℕ) : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ b by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])
    by_cases hij : i = j; · simp [E, hij]
    have hpair : MeasurePreserving (fun S : Fin m → (ℕ → Bool) × Bool ↦ ((S i).1, (S j).1))
        P ((twoRegimeMarginal α hα).prod (twoRegimeMarginal α hα)) :=
      (MeasurePreserving.prod ⟨measurable_fst, fst_twoRegimeSource α β hα hβ⟩
        ⟨measurable_fst, fst_twoRegimeSource α β hα hβ⟩).comp
        (iidSampleMeasure_def (D := D) (m := m) ▸ TauCeti.measurePreserving_eval_pair _ hij)
    simp only [E, hij, ↓reduceIte]
    rw [show {S | prefixBits (b + 1) (S i).1 = prefixBits (b + 1) (S j).1} =
        (fun S : Fin m → (ℕ → Bool) × Bool ↦ ((S i).1, (S j).1)) ⁻¹'
          {q | prefixBits (b + 1) q.1 = prefixBits (b + 1) q.2} from rfl,
      hpair.measure_preimage (mset_prefixBits_eq (b + 1)).nullMeasurableSet]
    exact twoRegime_prod_prefixBits_le α hα b

/-- Lebesgue integral bound `∫⁻ b(S) ≤ 4 m^2` under `twoRegimeSource α β hα hβ`. -/
lemma twoRegime_lintegral_disambigPrefixLen_le (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    ∫⁻ S, (disambigPrefixLen S : ℝ≥0∞) ∂(iidSampleMeasure (twoRegimeSource α β hα hβ) m) ≤
      4 * ((m * m : ℕ) : ℝ≥0∞) := by
  let D := twoRegimeSource α β hα hβ; let P := iidSampleMeasure D m
  have hm (k : ℕ) : MeasurableSet {S' : Fin m → (ℕ → Bool) × Bool | k < disambigPrefixLen S'} :=
    measurable_disambigPrefixLen (MeasurableSet.of_discrete : MeasurableSet (Ioi k))
  have htail (k : ℕ) : P {S | k < disambigPrefixLen S} ≤
      (2 * ((m * m : ℕ) : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) ^ k := by
    cases k with
    | zero =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hempty : {S : Fin 0 → (ℕ → Bool) × Bool | 0 < disambigPrefixLen S} = ∅ := by
          ext S; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, Nat.le_zero]
          exact Nat.eq_zero_of_le_zero (disambigPrefixLen_le (disambiguates_iff.mpr fun i ↦
            Fin.elim0 i))
        simp [hempty]
      · have h1m : (1 : ℝ≥0∞) ≤ 2 * ((m * m : ℕ) : ℝ≥0∞) := by
          have : (1 : ℝ≥0∞) ≤ ((m * m : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.mul_pos hm_pos hm_pos
          exact this.trans (le_mul_of_one_le_left bot_le (by norm_num))
        exact (measure_mono (subset_univ _)).trans (by simpa using h1m)
    | succ b =>
      have hpow : (1 / 2 : ℝ≥0∞) ^ b = 2 * (1 / 2 : ℝ≥0∞) ^ (b + 1) := by
        rw [pow_succ', ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
          one_mul]
      refine (twoRegime_tail_disambig_le α β hα hβ m b).trans_eq ?_
      rw [hpow, mul_left_comm, mul_assoc]
  calc ∫⁻ S, (disambigPrefixLen S : ℝ≥0∞) ∂P
      = ∫⁻ S, ∑' k : ℕ, {S' | k < disambigPrefixLen S'}.indicator 1 S ∂P :=
        lintegral_congr fun S ↦ by
          rw [tsum_eq_sum (s := Finset.range (disambigPrefixLen S)) fun k hk ↦ by
              simp [Finset.mem_range.not.mp hk],
            Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (Finset.mem_range.mp hk) _,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, Pi.one_apply, mul_one]
    _ = ∑' k : ℕ, ∫⁻ S, {S' | k < disambigPrefixLen S'}.indicator 1 S ∂P :=
        lintegral_tsum fun k ↦ (measurable_const.indicator (hm k)).aemeasurable
    _ ≤ ∑' k : ℕ, (2 * ((m * m : ℕ) : ℝ≥0∞)) * (1 / 2 : ℝ≥0∞) ^ k :=
        tsum_le_tsum fun k ↦ (lintegral_indicator_one (hm k)).trans_le (htail k)
    _ = 4 * ((m * m : ℕ) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]; simp only [one_div]; rw [ENNReal.tsum_geometric_two,
          mul_comm _ (2 : ℝ≥0∞), ← mul_assoc]; norm_num

/-- Integrability of `disambigPrefixLen S` under `twoRegimeSource α β hα hβ`. -/
lemma twoRegime_integrable_disambigPrefixLen (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    Integrable (fun S ↦ (disambigPrefixLen S : ℝ))
      (iidSampleMeasure (twoRegimeSource α β hα hβ) m) :=
  ⟨((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
    measurable_disambigPrefixLen).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun S ↦
      (by simp : ‖(disambigPrefixLen S : ℝ)‖ₑ = (disambigPrefixLen S : ℝ≥0∞))]
    exact (twoRegime_lintegral_disambigPrefixLen_le α β hα hβ m).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.natCast_ne_top _).lt_top)⟩

/-- `log₂ (disambigPrefixLen S)` is integrable under `twoRegimeSource α β hα hβ`. -/
theorem twoRegime_integrable_logb_disambigPrefixLen (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) {m : ℕ} (_hm : 1 ≤ m) :
    Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ))
      (iidSampleMeasure (twoRegimeSource α β hα hβ) m) := by
  refine ((twoRegime_integrable_disambigPrefixLen α β hα hβ m).div_const (Real.log 2)).mono'
    ((Measurable.of_discrete : Measurable fun n : ℕ ↦ Real.logb 2 (n : ℝ)).comp
      measurable_disambigPrefixLen).aestronglyMeasurable (ae_of_all _ fun S ↦ ?_)
  rcases Nat.eq_zero_or_pos (disambigPrefixLen S) with h0 | hpos; · simp [h0]
  have hx : (1 : ℝ) ≤ (disambigPrefixLen S : ℝ) := by exact_mod_cast hpos
  rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) hx), Real.logb]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hx)])
    (Real.log_pos (by norm_num)).le

private lemma tendsto_logb_lin_div (a b : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ (a * Real.logb 2 (m : ℝ) + b) / m) Filter.atTop (nhds 0) := by
  have h := ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (a / Real.log 2)).add
    (by simpa [div_eq_mul_inv, mul_comm] using tendsto_one_div_atTop_nhds_zero_nat.const_mul b)
  simp only [mul_zero, add_zero] at h
  exact h.congr' (Filter.eventually_atTop.mpr ⟨1, fun m _ ↦ by simp [Real.logb]; ring⟩)

/-- Subexponential quenched prefix length `log₂ (quenchedPrefixLen D m) / m → 0` for
`D = twoRegimeSource α β hα hβ`. -/
theorem twoRegime_tendsto_logb_quenchedPrefixLen_div (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    Filter.Tendsto
      (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen (twoRegimeSource α β hα hβ) m) / m)
      Filter.atTop (nhds 0) := by
  let D := twoRegimeSource α β hα hβ
  have hna : NonAtomicMarginal D := nonAtomicMarginal_twoRegimeSource α β hα hβ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_logb_lin_div 2 2)
    (Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ div_nonneg
      (Real.logb_nonneg (by norm_num) (one_le_quenchedPrefixLen
        (ae_one_le_disambigPrefixLen_of_nonAtomicMarginal hna hm))) (Nat.cast_nonneg m)⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩)
  have h1 := ae_one_le_disambigPrefixLen_of_nonAtomicMarginal hna hm
  have hint := twoRegime_integrable_disambigPrefixLen α β hα hβ m
  have hint_le : ∫ S, (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure D m) ≤ 4 * (m : ℝ) * m := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)
      hint.aestronglyMeasurable, lintegral_congr fun S ↦ ENNReal.ofReal_natCast _]
    simpa [mul_assoc] using ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.natCast_ne_top _)) (twoRegime_lintegral_disambigPrefixLen_le α β hα hβ m)
  have hint_pos : 0 < ∫ S, (disambigPrefixLen S : ℝ) ∂(iidSampleMeasure D m) :=
    lt_of_lt_of_le zero_lt_one <| by
      have hmono := integral_mono_ae (integrable_const (1 : ℝ)) hint
        (h1.mono fun _ hS ↦ by dsimp only; exact_mod_cast hS)
      simpa [probReal_univ] using hmono
  have hm_pos : (0 : ℝ) < m := by positivity
  refine div_le_div_of_nonneg_right ((logb_quenchedPrefixLen_le_logb_expectation h1 hint).trans
    ((Real.logb_le_logb_of_le (by norm_num) hint_pos hint_le).trans_eq ?_)) (Nat.cast_nonneg m)
  rw [Real.logb_mul (by positivity) hm_pos.ne', Real.logb_mul (by norm_num) hm_pos.ne',
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)]; push_cast; ring

/-- Total valid oracle program computing `fun x ↦ if x 0 = false then x 1 else false`. -/
noncomputable def twoRegimeBayesProg : List Bool :=
  encodeCompactProg (ofComputablePrefixFn
    ((Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
      (Primrec.cond Primrec.snd (Primrec.const (some false))
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.const 1))).to₂)).to_comp) []

lemma twoRegimeBayesProg_def : twoRegimeBayesProg =
    encodeCompactProg (ofComputablePrefixFn
      ((Primrec.option_bind (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0))
        (Primrec.cond Primrec.snd (Primrec.const (some false))
          (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.const 1))).to₂)).to_comp) [] := by rfl

@[simp] lemma twoRegimeBayesProg_mem_validOracleProg :
    twoRegimeBayesProg ∈ ValidOracleProg := by
  rw [twoRegimeBayesProg_def]; exact encodeCompactProg_mem_validOracleProg _ _

/-- `twoRegimeBayesProg` halts with `if x 0 = false then x 1 else false` on every oracle `x`. -/
@[simp] theorem evalOracleProg_twoRegimeBayesProg (x : ℕ → Bool) :
    evalOracleProg twoRegimeBayesProg x = Part.some (if x 0 = false then x 1 else false) := by
  rw [twoRegimeBayesProg_def, evalOracleProg_encodeCompactProg_ofComputablePrefixFn,
    Part.eq_some_iff]
  let f (s : ℕ) : Option Bool :=
    ((prefixBits s x)[0]?).bind fun b0 ↦ cond b0 (some false) (prefixBits s x)[1]?
  change ∃ h : (Nat.rfindOpt f).Dom, (Nat.rfindOpt f).get h = _
  have h2 : f 2 = some (if x 0 = false then x 1 else false) := by
    cases hx0 : x 0 <;> simp [f, prefixBits_def, hx0]
  have hdom : (Nat.rfindOpt f).Dom := Nat.rfindOpt_dom.mpr ⟨2, _, h2⟩
  refine ⟨hdom, ?_⟩
  rcases Nat.rfindOpt_spec (Part.get_mem hdom) with ⟨_ | _ | s, hs⟩
  · rw [Option.mem_def] at hs; simp [f, prefixBits_def] at hs
  · rw [Option.mem_def] at hs; cases hx0 : x 0
    · simp [f, prefixBits_def, hx0] at hs
    · simpa [f, prefixBits_def, hx0] using hs.symm
  · rw [Option.mem_def] at hs
    have hs' : f (s + 2) = some (if x 0 = false then x 1 else false) := by
      cases hx0 : x 0 <;> simp [f, prefixBits_def, hx0]
    exact Option.some.inj (hs.symm.trans hs')

/-- `twoRegimeBayesProg` is a total valid oracle program. -/
theorem isTotalProg_twoRegimeBayesProg : IsTotalProg twoRegimeBayesProg :=
  ⟨twoRegimeBayesProg_mem_validOracleProg,
    fun x ↦ by rw [evalOracleProg_twoRegimeBayesProg x]; trivial⟩

/-- Boolean evaluation of `twoRegimeBayesProg` equals `if x 0 = false then x 1 else false`. -/
@[simp] theorem evalProgBool_twoRegimeBayesProg (x : ℕ → Bool) :
    evalProgBool twoRegimeBayesProg x = if x 0 = false then x 1 else false :=
  evalProgBool_eq_some (evalOracleProg_twoRegimeBayesProg x)

/-- Joint event probability under `twoRegimeSource α β hα hβ` on the deterministic regime
`X 0 = false` (`Y = X 1`). -/
lemma twoRegime_apply_false (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    {E : Set (ℕ → Bool)} (hE : MeasurableSet E) (y : Bool) :
    twoRegimeSource α β hα hβ {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ xy.1 ∈ E ∧ xy.2 = y} =
      twoRegimeMarginal α hα {x : ℕ → Bool | x 0 = false ∧ x 1 = y ∧ x ∈ E} := by
  have hmeas : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ xy.1 ∈ E ∧ xy.2 = y} := by
    rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ xy.1 ∈ E ∧ xy.2 = y} =
        {xy | xy.1 0 = false} ∩ (Prod.fst ⁻¹' E ∩ Prod.snd ⁻¹' {y}) by ext ⟨x, z⟩; simp]
    exact (twoRegime_mset_xy0 false).inter ((measurable_fst hE).inter
      (measurable_snd (measurableSet_singleton y)))
  have hpre : (fun p : (ℕ → Bool) × Bool ↦ (p.1, if p.1 0 = false then p.1 1 else p.2)) ⁻¹'
      {xy | xy.1 0 = false ∧ xy.1 ∈ E ∧ xy.2 = y} =
      {x : ℕ → Bool | x 0 = false ∧ x 1 = y ∧ x ∈ E} ×ˢ (univ : Set Bool) := by
    ext ⟨x, z⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨hx0, hxE, hxy⟩ ↦ ⟨hx0, by simpa [hx0] using hxy, hxE⟩,
      fun ⟨hx0, hx1, hxE⟩ ↦ ⟨hx0, hxE, by simpa [hx0] using hx1⟩⟩
  rw [twoRegimeSource_def, Measure.map_apply measurable_twoRegimeMap hmeas, hpre,
    Measure.prod_prod, measure_univ, mul_one]

/-- Real-valued joint event probability on `X 0 = false` under `twoRegimeSource α β hα hβ`. -/
lemma twoRegime_real_false (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    {E : Set (ℕ → Bool)} (hE : MeasurableSet E) (y : Bool) :
    (twoRegimeSource α β hα hβ).real
        {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ xy.1 ∈ E ∧ xy.2 = y} =
      (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = false ∧ x 1 = y ∧ x ∈ E} := by
  rw [Measure.real, twoRegime_apply_false α β hα hβ hE y]; rfl

/-- Joint event probability under `twoRegimeSource α β hα hβ` on the noisy regime
`X 0 = true` (`Y ~ Ber(β)` independently of `X`). -/
lemma twoRegime_apply_true (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    {E : Set (ℕ → Bool)} (hE : MeasurableSet E) (y : Bool) :
    twoRegimeSource α β hα hβ {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.1 ∈ E ∧ xy.2 = y} =
      twoRegimeMarginal α hα ({x | x 0 = true} ∩ E) *
        ENNReal.ofReal (if y then β else 1 - β) := by
  have hmeas : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.1 ∈ E ∧ xy.2 = y} := by
    rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.1 ∈ E ∧ xy.2 = y} =
        {xy | xy.1 0 = true} ∩ (Prod.fst ⁻¹' E ∩ Prod.snd ⁻¹' {y}) by ext ⟨x, z⟩; simp]
    exact (twoRegime_mset_xy0 true).inter ((measurable_fst hE).inter
      (measurable_snd (measurableSet_singleton y)))
  have hpre : (fun p : (ℕ → Bool) × Bool ↦ (p.1, if p.1 0 = false then p.1 1 else p.2)) ⁻¹'
      {xy | xy.1 0 = true ∧ xy.1 ∈ E ∧ xy.2 = y} =
      ({x : ℕ → Bool | x 0 = true} ∩ E) ×ˢ {y} := by
    ext ⟨x, z⟩; simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun ⟨hx0, hxE, hxy⟩ ↦ ⟨⟨hx0, hxE⟩, by simpa [hx0] using hxy⟩,
      fun ⟨⟨hx0, hxE⟩, hzy⟩ ↦ ⟨hx0, hxE, by simpa [hx0] using hzy⟩⟩
  rw [twoRegimeSource_def, Measure.map_apply measurable_twoRegimeMap hmeas, hpre, Measure.prod_prod,
    bernoulliMeasure_singleton_eq hβ y]

/-- Real-valued joint event probability on `X 0 = true` under `twoRegimeSource α β hα hβ`. -/
lemma twoRegime_real_true (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    {E : Set (ℕ → Bool)} (hE : MeasurableSet E) (y : Bool) :
    (twoRegimeSource α β hα hβ).real
        {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.1 ∈ E ∧ xy.2 = y} =
      (twoRegimeMarginal α hα).real ({x | x 0 = true} ∩ E) * (if y then β else 1 - β) := by
  have hy : 0 ≤ if y then β else 1 - β := by cases y <;> simp <;> linarith [hβ.1, hβ.2]
  rw [Measure.real, twoRegime_apply_true α β hα hβ hE y, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hy]; rfl

/-- Real-valued marginal probability of `(X 0 = true, Y = y)` under `twoRegimeSource α β`. -/
lemma twoRegime_real_true_univ (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (y : Bool) :
    (twoRegimeSource α β hα hβ).real {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y} =
      α * (if y then β else 1 - β) := by
  have h := twoRegime_real_true α β hα hβ MeasurableSet.univ y
  rw [inter_univ, (twoRegimeMarginal_bit0 α hα true).2] at h; simpa using h

/-- Real-valued marginal probability of `X 0 = b` under `twoRegimeSource α β`. -/
lemma twoRegime_real_x0 (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) (b : Bool) :
    (twoRegimeSource α β hα hβ).real {xy : (ℕ → Bool) × Bool | xy.1 0 = b} =
      if b then α else 1 - α := by
  rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = b} = Prod.fst ⁻¹' {x | x 0 = b} from rfl,
    Measure.real, ← Measure.map_apply measurable_fst (twoRegime_mset_bit0 b),
    show (twoRegimeSource α β hα hβ).map Prod.fst = (twoRegimeSource α β hα hβ).fst from rfl,
    fst_twoRegimeSource, ← Measure.real_def, (twoRegimeMarginal_bit0 α hα b).2]

/-- Partition of `{x | x 0 = b}` under `twoRegimeMarginal α hα` by a measurable Boolean
function `P`. -/
lemma twoRegime_split_bit (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (b : Bool) {P : (ℕ → Bool) → Bool}
    (hP : Measurable P) :
    (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = b ∧ P x = false} +
      (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = b ∧ P x = true} =
      if b then α else 1 - α := by
  have hdisj : Disjoint {x : ℕ → Bool | x 0 = b ∧ P x = false}
      {x : ℕ → Bool | x 0 = b ∧ P x = true} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [mem_ofPred_eq] at h1 h2; exact Bool.false_ne_true (h1.2.symm.trans h2.2)
  rw [← measureReal_union hdisj ((twoRegime_mset_bit0 b).inter (hP (measurableSet_singleton true))),
    show {x : ℕ → Bool | x 0 = b ∧ P x = false} ∪ {x | x 0 = b ∧ P x = true} =
      {x | x 0 = b} by ext x; cases h : P x <;> simp [h],
    (twoRegimeMarginal_bit0 α hα b).2]

/-- Population error formula for any measurable predictor `f` under `twoRegimeSource α β hα hβ`. -/
theorem twoRegime_popErrorFn_eq (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    {f : (ℕ → Bool) → Bool} (hf : Measurable f) :
    popErrorFn (twoRegimeSource α β hα hβ) f =
      (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = false ∧ f x ≠ x 1} +
        (1 - 2 * β) * (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = true ∧ f x = true} +
        α * β := by
  let D := twoRegimeSource α β hα hβ
  let S₀ (f0 y : Bool) : Set ((ℕ → Bool) × Bool) :=
    {xy | xy.1 0 = false ∧ xy.1 ∈ {x | f x = f0} ∧ xy.2 = y}
  let S₁ (f0 y : Bool) : Set ((ℕ → Bool) × Bool) :=
    {xy | xy.1 0 = true ∧ xy.1 ∈ {x | f x = f0} ∧ xy.2 = y}
  have hm (b : Bool) : MeasurableSet {x : ℕ → Bool | f x = b} := hf (measurableSet_singleton b)
  have hS₀ (f0 y : Bool) : MeasurableSet (S₀ f0 y) := by
    rw [show S₀ f0 y = {xy | xy.1 0 = false} ∩
        (Prod.fst ⁻¹' {x | f x = f0} ∩ Prod.snd ⁻¹' {y}) by ext ⟨x, z⟩; simp [S₀]]
    exact (twoRegime_mset_xy0 false).inter
      ((measurable_fst (hm f0)).inter (measurable_snd (measurableSet_singleton y)))
  have hS₁ (f0 y : Bool) : MeasurableSet (S₁ f0 y) := by
    rw [show S₁ f0 y = {xy | xy.1 0 = true} ∩
        (Prod.fst ⁻¹' {x | f x = f0} ∩ Prod.snd ⁻¹' {y}) by ext ⟨x, z⟩; simp [S₁]]
    exact (twoRegime_mset_xy0 true).inter
      ((measurable_fst (hm f0)).inter (measurable_snd (measurableSet_singleton y)))
  have hd01 : Disjoint (S₀ false true) (S₀ true false) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by simp_all [S₀]
  have hd2 : Disjoint (S₀ false true ∪ S₀ true false) (S₁ true false) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by rcases h1 with h | h <;> simp_all [S₀, S₁]
  have hd3 : Disjoint ((S₀ false true ∪ S₀ true false) ∪ S₁ true false) (S₁ false true) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by rcases h1 with (h | h) | h <;> simp_all [S₀, S₁]
  have hpart : {xy : (ℕ → Bool) × Bool | f xy.1 ≠ xy.2} =
      ((S₀ false true ∪ S₀ true false) ∪ S₁ true false) ∪ S₁ false true := by
    ext ⟨x, y⟩; simp only [S₀, S₁, mem_ofPred_eq, mem_union]
    cases x 0 <;> cases f x <;> cases y <;> decide
  have h0_eq : (twoRegimeMarginal α hα).real {x | x 0 = false ∧ x 1 = true ∧ f x = false} +
      (twoRegimeMarginal α hα).real {x | x 0 = false ∧ x 1 = false ∧ f x = true} =
      (twoRegimeMarginal α hα).real {x | x 0 = false ∧ f x ≠ x 1} := by
    have hd_false : Disjoint {x : ℕ → Bool | x 0 = false ∧ x 1 = true ∧ f x = false}
        {x : ℕ → Bool | x 0 = false ∧ x 1 = false ∧ f x = true} :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ by simp_all
    have hm_false : MeasurableSet {x : ℕ → Bool | x 0 = false ∧ x 1 = false ∧ f x = true} := by
      rw [show {x : ℕ → Bool | x 0 = false ∧ x 1 = false ∧ f x = true} =
          {x | x 0 = false} ∩ ({x | x 1 = false} ∩ {x | f x = true}) by ext x; simp]
      exact (twoRegime_mset_bit0 false).inter
        ((twoRegime_m_bit1 (measurableSet_singleton false)).inter (hm true))
    rw [← measureReal_union hd_false hm_false]
    congr 1; ext x; cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hf' : f x <;> simp_all
  rw [popErrorFn_def]; change D.real _ = _
  rw [hpart, measureReal_union hd3 (hS₁ false true), measureReal_union hd2 (hS₁ true false),
    measureReal_union hd01 (hS₀ true false), twoRegime_real_false α β hα hβ (hm false) true,
    twoRegime_real_false α β hα hβ (hm true) false, twoRegime_real_true α β hα hβ (hm true) false,
    twoRegime_real_true α β hα hβ (hm false) true]
  simp only [Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq]
  have hsplit := twoRegime_split_bit α hα true hf
  simp only [↓reduceIte] at hsplit
  rw [show ({x : ℕ → Bool | x 0 = true} ∩ {x | f x = true}) = {x | x 0 = true ∧ f x = true} by
      ext; simp,
    show ({x : ℕ → Bool | x 0 = true} ∩ {x | f x = false}) = {x | x 0 = true ∧ f x = false} by
      ext; simp]
  change _ + _ + _ * (1 - β) + _ * β = _
  rw [show (twoRegimeMarginal α hα).real {x | x 0 = true ∧ f x = false} =
      α - (twoRegimeMarginal α hα).real {x | x 0 = true ∧ f x = true} by linarith, h0_eq]; ring

/-- Program-level population error formula under `twoRegimeSource α β hα hβ`. -/
lemma twoRegime_popError_eq (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1)
    (w : List Bool) :
    popError (twoRegimeSource α β hα hβ) w =
      (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = false ∧ evalProgBool w x ≠ x 1} +
        (1 - 2 * β) *
          (twoRegimeMarginal α hα).real {x : ℕ → Bool | x 0 = true ∧ evalProgBool w x = true} +
        α * β := by
  rw [popError_def]; exact twoRegime_popErrorFn_eq α β hα hβ (measurable_evalProgBool w)

/-- Population error of `twoRegimeBayesProg` under `twoRegimeSource α β hα hβ` is `α * β`. -/
@[simp] theorem popError_twoRegimeBayesProg (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    popError (twoRegimeSource α β hα hβ) twoRegimeBayesProg = α * β := by
  rw [twoRegime_popError_eq]
  simp only [evalProgBool_twoRegimeBayesProg]
  rw [show {x : ℕ → Bool | x 0 = false ∧ (if x 0 = false then x 1 else false) ≠ x 1} = ∅ by
      ext x; simp (config := {contextual := true}),
    show {x : ℕ → Bool | x 0 = true ∧ (if x 0 = false then x 1 else false) = true} = ∅ by
      ext x; simp (config := {contextual := true}),
    measureReal_empty]; ring

/-- When `β ≤ 1 / 2`, `evalProgBool twoRegimeBayesProg` is Bayes-optimal for `twoRegimeSource`. -/
theorem isBayesPredictor_twoRegimeSource (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (hβhalf : β ≤ 1 / 2) :
    IsBayesPredictor (twoRegimeSource α β hα hβ) (evalProgBool twoRegimeBayesProg) := by
  refine isBayesPredictor_iff.mpr ⟨measurable_evalProgBool _, fun f hf ↦ ?_⟩
  rw [← popError_def, popError_twoRegimeBayesProg, twoRegime_popErrorFn_eq α β hα hβ hf]
  nlinarith [show 0 ≤ 1 - 2 * β by linarith,
    measureReal_nonneg (μ := twoRegimeMarginal α hα) (s := {x | x 0 = false ∧ f x ≠ x 1}),
    measureReal_nonneg (μ := twoRegimeMarginal α hα) (s := {x | x 0 = true ∧ f x = true})]

/-- When `β ≤ 1 / 2`, the Bayes error of `twoRegimeSource α β hα hβ` equals `α * β`
(`paper_tightness.tex:12`). -/
theorem bayesError_twoRegimeSource (α β : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (hβhalf : β ≤ 1 / 2) :
    bayesError (twoRegimeSource α β hα hβ) = α * β := by
  rw [← (isBayesPredictor_twoRegimeSource α β hα hβ hβhalf).popErrorFn_eq_bayesError,
    ← popError_def, popError_twoRegimeBayesProg]

end TwoRegimeModel

end Papers.arxiv_2302_07263

end
