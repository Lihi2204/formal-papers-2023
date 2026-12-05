module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zheng, "Twisted recurrence for
   dynamical systems with exponential decay of correlations", arXiv:2301.04736,
   https://arxiv.org/abs/2301.04736. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2301_04736.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.ProductMeasure

/-!
# Symbolic Digit Coding and Base-$\beta$ Models on `[0, 1]`

Generic finite-alphabet digit codings, base-`b` Lebesgue invariance and `L¹`-vs-`BV` exponential
correlation decay for `betaMapI`, and general binary Bernoulli symbolic measures on the unit
interval `I := Set.Icc (0 : ℝ) 1`, used for intended-domain examples and counterexamples in
Jiajie Zheng's paper *"Twisted recurrence for dynamical systems with exponential decay of
correlations"* (`arXiv:2301.04736`), under standard Lean axioms.

## Main declarations

- **Integer $\beta$-map and Lebesgue volume**: `betaMapI`, `measurable_betaMapI`,
  `restrictIccVolume`, `support_restrictIccVolume`, `isAhlforsRegular_restrictIccVolume`,
  `isUpperAhlforsRegular_restrictIccVolume`, `hasBallRadiusProperty_restrictIccVolume`,
  `measurePreserving_betaMapI_restrictIccVolume`,
  `hasL1BVCorrelationDecay_restrictIccVolume_betaMapI`.
- **Generic base-`b` digit coding**: `digitSeqGen`, `digitMapGen`, `continuous_digitMapGen`,
  `measurable_digitMapGen`, `cylLeftGen`, `cylSetGen`, `cylIccGen`,
  `digitSeqGen_mem_Icc_of_mem_cyl`, `cylLeftGen_sep_of_ne_gap`, `measure_cylSetGen`,
  `measure_preimage_cylIccGen`, `baseCode`, `uniformFinMeasure`,
  `map_uniformDigitMap_eq_restrictIccVolume`.
- **Symbolic Bernoulli digit model**: `bernoulliSeqMeasure`, `boolDigit`, `digitSeq`, `digitMap`,
  `continuous_digitMap`, `measurable_digitMap`, `symbolicMeasure`,
  `nullSingletonClass_symbolicMeasure`, `hasBallRadiusProperty_symbolicMeasure`,
  `measurePreserving_shift_bernoulliSeqMeasure`, `betaMapI_digitMap_ae`,
  `measurePreserving_betaMapI_symbolicMeasure`, `hasL1BVCorrelationDecay_symbolicMeasure`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2301_04736

/-! ### Integer $\beta$-Map and Lebesgue Volume on `[0, 1]` -/

section BetaAndVolume

/-- The integer $\beta$-transformation $T_b(x) = \mathrm{fract}(bx)$ on `I := Set.Icc (0 : ℝ) 1`. -/
noncomputable def betaMapI (b : ℕ) (x : I) : I :=
  ⟨Int.fract ((b : ℝ) * x), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- Definitional unfolding of `betaMapI`. -/
theorem betaMapI_def (b : ℕ) :
    betaMapI b = fun x : I ↦
      ⟨Int.fract ((b : ℝ) * x), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := rfl

/-- Pointwise evaluation formula for `betaMapI`. -/
theorem betaMapI_apply (b : ℕ) (x : I) :
    betaMapI b x = ⟨Int.fract ((b : ℝ) * x), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := rfl

/-- Coercion of `betaMapI b x` to `ℝ`. -/
@[simp, grind =]
theorem coe_betaMapI (b : ℕ) (x : I) : (betaMapI b x : ℝ) = Int.fract ((b : ℝ) * x) := rfl

/-- Every integer $\beta$-map `betaMapI b` is Borel measurable on `I`. -/
theorem measurable_betaMapI (b : ℕ) : Measurable (betaMapI b) :=
  (measurable_fract.comp (measurable_const.mul measurable_subtype_coe)).subtype_mk

/-- Normalized Lebesgue volume restricted to `I := Set.Icc (0 : ℝ) 1`. -/
noncomputable def restrictIccVolume : Measure I := Measure.comap Subtype.val volume

/-- Definitional unfolding of `restrictIccVolume`. -/
theorem restrictIccVolume_def : restrictIccVolume = Measure.comap Subtype.val volume := rfl

/-- Measure of a Borel subset `s ⊆ I` under `restrictIccVolume`. -/
@[simp, grind =]
theorem restrictIccVolume_apply {s : Set I} (hs : MeasurableSet s) :
    restrictIccVolume s = volume (Subtype.val '' s) :=
  Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ h ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr h)
    volume hs

/-- Normalized Lebesgue volume `restrictIccVolume` is a probability measure on `I`. -/
instance instIsProbabilityMeasureRestrictIccVolume : IsProbabilityMeasure restrictIccVolume :=
  ⟨by rw [restrictIccVolume_apply MeasurableSet.univ, Set.image_univ, Subtype.range_coe,
    Real.volume_Icc]; norm_num⟩

/-- Singletons have measure zero under `restrictIccVolume`. -/
instance instNullSingletonClassRestrictIccVolume : NullSingletonClass restrictIccVolume :=
  ⟨fun x ↦ by
    rw [restrictIccVolume_apply (MeasurableSet.singleton x), Set.image_singleton,
      measure_singleton]⟩

/-- `restrictIccVolume` satisfies the target ball radius property. -/
theorem hasBallRadiusProperty_restrictIccVolume : HasBallRadiusProperty restrictIccVolume :=
  NullSingletonClass.hasBallRadiusProperty

private lemma volume_half_ball_le {x : I} {r δ : ℝ} (hδ0 : 0 < δ) (hδr : δ ≤ r)
    (hδ1 : δ ≤ 1 / 2) : ENNReal.ofReal δ ≤ restrictIccVolume (Metric.ball x r) := by
  rw [restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
  rcases le_or_gt (x : ℝ) (1 / 2) with hx | hx
  · exact (by rw [Real.volume_Ioo]; ring_nf : ENNReal.ofReal δ = volume (Set.Ioo (x : ℝ) (x + δ))
      ).trans_le (measure_mono fun y hy ↦ ⟨⟨y, x.2.1.trans hy.1.le, by linarith [hy.2]⟩,
      by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
         exact ⟨by linarith [hy.1, hδ0], by linarith [hy.2]⟩, rfl⟩)
  · exact (by rw [Real.volume_Ioo]; ring_nf : ENNReal.ofReal δ = volume (Set.Ioo ((x : ℝ) - δ) x)
      ).trans_le (measure_mono fun y hy ↦ ⟨⟨y, by linarith [hy.1], hy.2.le.trans x.2.2⟩,
      by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
         exact ⟨by linarith [hy.1], by linarith [hy.2, hδ0]⟩, rfl⟩)

/-- The topological support of `restrictIccVolume` is all of `I`. -/
theorem support_restrictIccVolume : restrictIccVolume.support = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true]; rw [Measure.mem_support_iff_forall]
  intro U hU; obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU
  exact (ENNReal.ofReal_pos.mpr (lt_min hr_pos (by norm_num))).trans_le
    ((volume_half_ball_le (lt_min hr_pos (by norm_num)) (min_le_left _ _)
      (min_le_right _ _)).trans (measure_mono hr_sub))

/-- `restrictIccVolume` is Ahlfors `1`-regular on `I`. -/
theorem isAhlforsRegular_restrictIccVolume : IsAhlforsRegular restrictIccVolume 1 := by
  refine ⟨zero_lt_one, 2, by norm_num, fun x _ r hr ↦ ?_⟩; rw [Real.rpow_one]
  refine ⟨volume_half_ball_le (by linarith [hr.1]) (by linarith [hr.1]) (by linarith [hr.2]), ?_⟩
  rw [restrictIccVolume_apply Metric.isOpen_ball.measurableSet]
  refine (measure_mono ?_).trans (le_of_eq (by rw [Real.volume_Ioo]; congr 1; ring) :
    volume (Set.Ioo ((x : ℝ) - r) ((x : ℝ) + r)) ≤ ENNReal.ofReal (2 * r))
  rintro _ ⟨y, hy, rfl⟩; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hy
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- `restrictIccVolume` is upper Ahlfors `1`-regular on `I`. -/
theorem isUpperAhlforsRegular_restrictIccVolume : IsUpperAhlforsRegular restrictIccVolume 1 :=
  isAhlforsRegular_restrictIccVolume.isUpperAhlforsRegular

end BetaAndVolume

/-! ### Generic Finite-Alphabet Digit Expansion and Correlation Decay -/

section GenericSymbolic

private lemma digit_cast_le_sub_one {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd : ∀ a, d a < b) (a : α) : (d a : ℝ) ≤ (b : ℝ) - 1 := by
  have h : (d a : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt (hd a)
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at h

private lemma geom_range_sum (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((b : ℝ) - 1) / (b : ℝ) ^ (k + 1)) = 1 - (b : ℝ)⁻¹ ^ n := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  induction n with | zero => simp | succ n ih =>
    rw [Finset.sum_range_succ, ih, show ((b : ℝ) - 1) / (b : ℝ) ^ (n + 1) =
      (b : ℝ)⁻¹ ^ n - (b : ℝ)⁻¹ ^ (n + 1) by rw [inv_pow, inv_pow, pow_succ']; field_simp]; ring

private lemma geometric_tail_hasSum (b : ℕ) (hb : 2 ≤ b) :
    HasSum (fun k : ℕ ↦ ((b : ℝ) - 1) / (b : ℝ) ^ (k + 1)) 1 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ div_nonneg (sub_nonneg.mpr hb1)
    (by positivity)) 1).mpr ?_
  simp_rw [geom_range_sum b hb]; simpa using tendsto_const_nhds.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b) : (1 : ℝ) < b)))

private lemma summable_digitSeqGen {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ) (hd : ∀ a, d a < b)
    (ω : ℕ → α) : Summable (fun k : ℕ ↦ (d (ω k) : ℝ) / (b : ℝ) ^ (k + 1)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun k ↦ by have h1 := digit_cast_le_sub_one hb d hd (ω k); gcongr)
    (geometric_tail_hasSum b hb).summable

/-- Generic base-`b` digit series `∑' k, d(ω k) / b ^ (k + 1)`. -/
noncomputable def digitSeqGen {α : Type*} (b : ℕ) (d : α → ℕ) (ω : ℕ → α) : ℝ :=
  ∑' k : ℕ, (d (ω k) : ℝ) / (b : ℝ) ^ (k + 1)

/-- Definitional unfolding of `digitSeqGen`. -/
theorem digitSeqGen_def {α : Type*} (b : ℕ) (d : α → ℕ) (ω : ℕ → α) :
    digitSeqGen b d ω = ∑' k : ℕ, (d (ω k) : ℝ) / (b : ℝ) ^ (k + 1) := rfl

/-- Nonnegativity of the generic base-`b` digit series `digitSeqGen`. -/
theorem digitSeqGen_nonneg {α : Type*} (b : ℕ) (d : α → ℕ) (ω : ℕ → α) :
    0 ≤ digitSeqGen b d ω := tsum_nonneg fun _ ↦ by positivity

/-- Upper bound `digitSeqGen b d ω ≤ 1` when `b ≥ 2` and all digits are `< b`. -/
theorem digitSeqGen_le_one {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd : ∀ a, d a < b) (ω : ℕ → α) : digitSeqGen b d ω ≤ 1 :=
  (Summable.tsum_le_tsum (fun k ↦ by have h1 := digit_cast_le_sub_one hb d hd (ω k); gcongr)
    (summable_digitSeqGen hb d hd ω) (geometric_tail_hasSum b hb).summable).trans_eq
    (geometric_tail_hasSum b hb).tsum_eq

/-- Generic coding map `(ℕ → α) → I` associated to a digit map `d : α → {0, ..., b - 1}`. -/
noncomputable def digitMapGen {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd : ∀ a, d a < b) (ω : ℕ → α) : I :=
  ⟨digitSeqGen b d ω, digitSeqGen_nonneg b d ω, digitSeqGen_le_one hb d hd ω⟩

/-- Definitional unfolding of `digitMapGen`. -/
theorem digitMapGen_def {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ) (hd : ∀ a, d a < b) :
    digitMapGen hb d hd = fun ω ↦
      ⟨digitSeqGen b d ω, digitSeqGen_nonneg b d ω, digitSeqGen_le_one hb d hd ω⟩ := rfl

/-- Coercion of `digitMapGen` to `ℝ`. -/
@[simp, grind =]
theorem coe_digitMapGen {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ) (hd : ∀ a, d a < b)
    (ω : ℕ → α) : (digitMapGen hb d hd ω : ℝ) = digitSeqGen b d ω := rfl

/-- Continuity of `digitMapGen` on a discrete finite-alphabet shift space. -/
theorem continuous_digitMapGen {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ) (hd : ∀ a, d a < b) : Continuous (digitMapGen hb d hd) :=
  Continuous.subtype_mk (continuous_tsum (fun k ↦ ((continuous_of_discreteTopology
    (f := fun a : α ↦ (d a : ℝ))).comp (continuous_apply k)).div_const _)
    (geometric_tail_hasSum b hb).summable (fun k ω ↦ by
      dsimp only [Function.comp_def]; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := digit_cast_le_sub_one hb d hd (ω k); gcongr)) _

/-- Measurability of `digitMapGen` on a discrete measurable shift space. -/
theorem measurable_digitMapGen {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ) (hd : ∀ a, d a < b) : Measurable (digitMapGen hb d hd) :=
  Measurable.subtype_mk (Measurable.tsum fun k ↦ ((Measurable.of_discrete
    (f := fun x : α ↦ (d x : ℝ))).comp (measurable_pi_apply k)).div_const _)

/-- Left endpoint in `ℝ` of the `n`-th cylinder indexed by `τ : Fin n → α`. -/
noncomputable def cylLeftGen {α : Type*} (b : ℕ) (d : α → ℕ) (n : ℕ) (τ : Fin n → α) :
    ℝ := ∑ k : Fin n, (d (τ k) : ℝ) / (b : ℝ) ^ (k.1 + 1)

/-- Definitional unfolding of `cylLeftGen`. -/
theorem cylLeftGen_def {α : Type*} (b : ℕ) (d : α → ℕ) (n : ℕ) (τ : Fin n → α) :
    cylLeftGen b d n τ = ∑ k : Fin n, (d (τ k) : ℝ) / (b : ℝ) ^ (k.1 + 1) := rfl

/-- Cylinder event `{ω : ℕ → α | ∀ k : Fin n, ω k = τ k}` in sequence space. -/
def cylSetGen {α : Type*} (n : ℕ) (τ : Fin n → α) : Set (ℕ → α) :=
  {ω : ℕ → α | ∀ k : Fin n, ω k = τ k}

/-- Definitional unfolding of `cylSetGen`. -/
theorem cylSetGen_def {α : Type*} (n : ℕ) (τ : Fin n → α) :
    cylSetGen n τ = {ω : ℕ → α | ∀ k : Fin n, ω k = τ k} := rfl

private lemma cylLeftGen_nonneg {α : Type*} (b : ℕ) (d : α → ℕ) (n : ℕ) (τ : Fin n → α) :
    0 ≤ cylLeftGen b d n τ := Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma cylLeftGen_add_inv_pow_le_one {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd : ∀ a, d a < b) (n : ℕ) (τ : Fin n → α) : cylLeftGen b d n τ + (b : ℝ)⁻¹ ^ n ≤ 1 := by
  have hle : cylLeftGen b d n τ ≤ ∑ k : Fin n, ((b : ℝ) - 1) / (b : ℝ) ^ (k.1 + 1) :=
    Finset.sum_le_sum fun k _ ↦ by have h1 := digit_cast_le_sub_one hb d hd (τ k); gcongr
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ ((b : ℝ) - 1) / (b : ℝ) ^ (k + 1)),
    geom_range_sum b hb n] at hle; linarith

private noncomputable def cylLeftI {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd : ∀ a, d a < b) (n : ℕ) (τ : Fin n → α) : I :=
  ⟨cylLeftGen b d n τ, cylLeftGen_nonneg b d n τ, by
    linarith [cylLeftGen_add_inv_pow_le_one hb d hd n τ, (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹ ^ n)]⟩

private noncomputable def cylRightI {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd : ∀ a, d a < b) (n : ℕ) (τ : Fin n → α) : I :=
  ⟨cylLeftGen b d n τ + (b : ℝ)⁻¹ ^ n,
    by linarith [cylLeftGen_nonneg b d n τ, (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹ ^ n)],
    cylLeftGen_add_inv_pow_le_one hb d hd n τ⟩

private lemma cylLeftI_lt_cylRightI {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd : ∀ a, d a < b) (n : ℕ) (τ : Fin n → α) :
    cylLeftI hb d hd n τ < cylRightI hb d hd n τ := Subtype.mk_lt_mk.mpr
  (lt_add_of_pos_right _ (pow_pos (inv_pos.mpr (by exact_mod_cast (by omega : 0 < b))) n))

/-- Closed cylinder subinterval in `I` of length `b⁻¹ ^ n` associated to `τ : Fin n → α`. -/
noncomputable def cylIccGen {α : Type*} (b : ℕ) (d : α → ℕ) (n : ℕ) (τ : Fin n → α) : Set I :=
  Subtype.val ⁻¹' Set.Icc (cylLeftGen b d n τ) (cylLeftGen b d n τ + (b : ℝ)⁻¹ ^ n)

/-- Real-coordinate membership characterization for `cylIccGen`. -/
@[simp, grind =]
theorem mem_cylIccGen_iff {α : Type*} {b : ℕ} {d : α → ℕ} {n : ℕ} {τ : Fin n → α} {x : I} :
    x ∈ cylIccGen b d n τ ↔
      (x : ℝ) ∈ Set.Icc (cylLeftGen b d n τ) (cylLeftGen b d n τ + (b : ℝ)⁻¹ ^ n) :=
  Iff.rfl

/-- Any sequence in `cylSetGen n τ` maps under `digitSeqGen b d` into the cylinder interval. -/
theorem digitSeqGen_mem_Icc_of_mem_cyl {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd : ∀ a, d a < b) {n : ℕ} {τ : Fin n → α} {ω : ℕ → α} (hω : ω ∈ cylSetGen n τ) :
    digitSeqGen b d ω ∈ Set.Icc (cylLeftGen b d n τ) (cylLeftGen b d n τ + (b : ℝ)⁻¹ ^ n) := by
  have hb_nn : (0 : ℝ) ≤ (b : ℝ)⁻¹ ^ n := pow_nonneg (inv_nonneg.mpr (by positivity)) n
  have hpref : (∑ k ∈ Finset.range n, (d (ω k) : ℝ) / (b : ℝ) ^ (k + 1)) = cylLeftGen b d n τ := by
    rw [cylLeftGen, ← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hω k]
  have htail_eq : (∑' k : ℕ, (d (ω (k + n)) : ℝ) / (b : ℝ) ^ (k + n + 1)) =
      (b : ℝ)⁻¹ ^ n * ∑' k : ℕ, (d (ω (k + n)) : ℝ) / (b : ℝ) ^ (k + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
      rw [inv_pow, show k + n + 1 = n + (k + 1) by omega, pow_add]; ring
  have htail_le : (∑' k : ℕ, (d (ω (k + n)) : ℝ) / (b : ℝ) ^ (k + 1)) ≤ 1 :=
    digitSeqGen_le_one hb d hd (fun k ↦ ω (k + n))
  change ∑' k : ℕ, (d (ω k) : ℝ) / (b : ℝ) ^ (k + 1) ∈ _
  rw [← (summable_digitSeqGen hb d hd ω).sum_add_tsum_nat_add n, hpref, htail_eq]
  exact ⟨by linarith [mul_nonneg hb_nn (tsum_nonneg fun _ ↦ by positivity :
      0 ≤ ∑' k : ℕ, (d (ω (k + n)) : ℝ) / (b : ℝ) ^ (k + 1))],
    by linarith [mul_le_of_le_one_right hb_nn htail_le]⟩

/-- Separation between distinct `n`-cylinder left endpoints when adjacent digits have gap `Δ`. -/
theorem cylLeftGen_sep_of_ne_gap {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd_inj : Function.Injective d) (hd : ∀ a, d a < b) {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hgap : ∀ a₁ a₂, d a₁ < d a₂ → d a₁ + Δ ≤ d a₂) :
    ∀ {n : ℕ} {τ₁ τ₂ : Fin n → α}, τ₁ ≠ τ₂ →
      cylLeftGen b d n τ₁ + (Δ : ℝ) * (b : ℝ)⁻¹ ^ n ≤ cylLeftGen b d n τ₂ ∨
        cylLeftGen b d n τ₂ + (Δ : ℝ) * (b : ℝ)⁻¹ ^ n ≤ cylLeftGen b d n τ₁ := by
  have hsucc : ∀ {m : ℕ} (τ : Fin (m + 1) → α), cylLeftGen b d (m + 1) τ =
      (d (τ 0) : ℝ) / b + (b : ℝ)⁻¹ * cylLeftGen b d m (fun i ↦ τ i.succ) := fun τ ↦ by
    rw [cylLeftGen, cylLeftGen, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1; · simp
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Fin.val_succ, pow_succ', div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  intro n; induction n with
  | zero => intro τ₁ τ₂ hne; exact absurd (Subsingleton.elim τ₁ τ₂) hne
  | succ n ih =>
    intro τ₁ τ₂ hne
    have haux : ∀ u₁ u₂ : Fin (n + 1) → α, d (u₁ 0) < d (u₂ 0) →
        cylLeftGen b d (n + 1) u₁ + (Δ : ℝ) * (b : ℝ)⁻¹ ^ (n + 1) ≤
          cylLeftGen b d (n + 1) u₂ := fun u₁ u₂ hlt ↦ by
      rw [hsucc u₁, hsucc u₂]
      have hd1 : (d (u₁ 0) : ℝ) + Δ ≤ d (u₂ 0) := by exact_mod_cast hgap _ _ hlt
      have h1 : (d (u₁ 0) : ℝ) / b + (Δ : ℝ) * (b : ℝ)⁻¹ ≤ (d (u₂ 0) : ℝ) / b := by
        rw [← div_eq_mul_inv, ← add_div]; gcongr
      have h2 := mul_le_mul_of_nonneg_left (cylLeftGen_add_inv_pow_le_one hb d hd n
        (fun i ↦ u₁ i.succ)) (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹)
      rw [mul_add, mul_one, ← pow_succ'] at h2
      have hpow : (b : ℝ)⁻¹ ^ (n + 1) ≤ (b : ℝ)⁻¹ := pow_le_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ b))) (Nat.succ_ne_zero n)
      have hmul : (Δ : ℝ) * (b : ℝ)⁻¹ ^ (n + 1) ≤
          (b : ℝ)⁻¹ ^ (n + 1) + ((Δ : ℝ) - 1) * (b : ℝ)⁻¹ := by
        have : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
        nlinarith
      have htail2 : 0 ≤ (b : ℝ)⁻¹ * cylLeftGen b d n (fun i ↦ u₂ i.succ) :=
        mul_nonneg (by positivity) (cylLeftGen_nonneg _ _ _ _)
      linarith
    rcases eq_or_ne (τ₁ 0) (τ₂ 0) with h0 | h0
    · rcases ih (fun h ↦ hne (funext (Fin.cases h0 fun i ↦ congrFun h i))) with h | h
      · left; rw [hsucc, hsucc, h0]
        have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹)
        rw [mul_add, ← mul_assoc, mul_comm (b : ℝ)⁻¹ (Δ : ℝ), mul_assoc, ← pow_succ'] at h'
        linarith
      · right; rw [hsucc, hsucc, h0]
        have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹)
        rw [mul_add, ← mul_assoc, mul_comm (b : ℝ)⁻¹ (Δ : ℝ), mul_assoc, ← pow_succ'] at h'
        linarith
    · rcases lt_or_gt_of_ne (hd_inj.ne h0) with hlt | hgt
      exacts [Or.inl (haux τ₁ τ₂ hlt), Or.inr (haux τ₂ τ₁ hgt)]

private lemma cylLeftGen_sep_of_ne {α : Type*} {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd_inj : Function.Injective d) (hd : ∀ a, d a < b) {n : ℕ} {τ₁ τ₂ : Fin n → α}
    (hne : τ₁ ≠ τ₂) :
    cylLeftGen b d n τ₁ + (b : ℝ)⁻¹ ^ n ≤ cylLeftGen b d n τ₂ ∨
      cylLeftGen b d n τ₂ + (b : ℝ)⁻¹ ^ n ≤ cylLeftGen b d n τ₁ := by
  simpa using cylLeftGen_sep_of_ne_gap hb d hd_inj hd (Δ := 1) le_rfl (fun _ _ h ↦ h) hne

private lemma sum_eVariationOn_le_of_ordered_intervals {ι : Type*} (g : I → ℝ) (S : Finset ι)
    (l r : ι → I) (J : ι → Set I) (hJ : ∀ τ ∈ S, J τ ⊆ Set.Icc (l τ) (r τ))
    (hlt : ∀ τ ∈ S, l τ < r τ)
    (hsep : ∀ τ₁ ∈ S, ∀ τ₂ ∈ S, τ₁ ≠ τ₂ → r τ₁ ≤ l τ₂ ∨ r τ₂ ≤ l τ₁) :
    ∑ τ ∈ S, eVariationOn g (J τ) ≤ eVariationOn g (⋃ τ ∈ S, J τ) := by
  classical
  have h : ∀ k : ℕ, ∀ T : Finset ι, T.card = k → (∀ τ ∈ T, J τ ⊆ Set.Icc (l τ) (r τ)) →
      (∀ τ ∈ T, l τ < r τ) → (∀ τ₁ ∈ T, ∀ τ₂ ∈ T, τ₁ ≠ τ₂ → r τ₁ ≤ l τ₂ ∨ r τ₂ ≤ l τ₁) →
      ∑ τ ∈ T, eVariationOn g (J τ) ≤ eVariationOn g (⋃ τ ∈ T, J τ) := fun k ↦ by
    induction k with
    | zero => intro T hc _ _ _; rw [Finset.card_eq_zero.mp hc]; simp
    | succ k ih =>
      intro T hc hJT hltT hsepT
      obtain ⟨τ₀, hτ₀, hmin⟩ := T.exists_min_image l (Finset.card_pos.mp (by omega))
      have hr0 : ∀ τ ∈ T.erase τ₀, r τ₀ ≤ l τ := fun τ hτ ↦
        (hsepT τ₀ hτ₀ τ (Finset.mem_erase.mp hτ).2 (Finset.mem_erase.mp hτ).1.symm).resolve_right
          fun h ↦ absurd (lt_of_le_of_lt (hmin τ (Finset.mem_erase.mp hτ).2)
            ((hltT τ (Finset.mem_erase.mp hτ).2).trans_le h)) (lt_irrefl _)
      have hih := ih (T.erase τ₀) (by rw [Finset.card_erase_of_mem hτ₀, hc]; omega)
        (fun τ hτ ↦ hJT τ (Finset.mem_erase.mp hτ).2) (fun τ hτ ↦ hltT τ (Finset.mem_erase.mp hτ).2)
        (fun τ₁ h₁ τ₂ h₂ ↦ hsepT τ₁ (Finset.mem_erase.mp h₁).2 τ₂ (Finset.mem_erase.mp h₂).2)
      calc ∑ τ ∈ T, eVariationOn g (J τ)
          = eVariationOn g (J τ₀) + ∑ τ ∈ T.erase τ₀, eVariationOn g (J τ) :=
            (Finset.add_sum_erase T _ hτ₀).symm
        _ ≤ eVariationOn g (J τ₀) + eVariationOn g (⋃ τ ∈ T.erase τ₀, J τ) := add_le_add le_rfl hih
        _ ≤ eVariationOn g (J τ₀ ∪ ⋃ τ ∈ T.erase τ₀, J τ) := eVariationOn.add_le_union g
            fun x hx y hy ↦ let ⟨τ, hτ, hyJ⟩ := Set.mem_iUnion₂.mp hy
            (hJT τ₀ hτ₀ hx).2.trans ((hr0 τ hτ).trans (hJT τ (Finset.mem_erase.mp hτ).2 hyJ).1)
        _ = eVariationOn g (⋃ τ ∈ T, J τ) := by
            rw [← Finset.set_biUnion_insert, Finset.insert_erase hτ₀]
  exact h S.card S rfl hJ hlt hsep

private lemma sum_eVariationOn_cylIccGen_le {α : Type*} [Fintype α] {b : ℕ} (hb : 2 ≤ b)
    (d : α → ℕ) (hd_inj : Function.Injective d) (hd : ∀ a, d a < b) (g : I → ℝ) (n : ℕ) :
    ∑ τ : Fin n → α, eVariationOn g (cylIccGen b d n τ) ≤ eVariationOn g Set.univ :=
  (sum_eVariationOn_le_of_ordered_intervals g Finset.univ (cylLeftI hb d hd n)
    (cylRightI hb d hd n) (cylIccGen b d n) (fun _ _ _ hx ↦ ⟨hx.1, hx.2⟩)
    (fun τ _ ↦ cylLeftI_lt_cylRightI hb d hd n τ) fun _ _ _ _ hne ↦
      (cylLeftGen_sep_of_ne hb d hd_inj hd hne).elim (fun h ↦ Or.inl (Subtype.mk_le_mk.mpr h))
        (fun h ↦ Or.inr (Subtype.mk_le_mk.mpr h))).trans (eVariationOn.mono g (Set.subset_univ _))

/-- Product measure of a cylinder event `cylSetGen n τ` under i.i.d. `Measure.infinitePi`. -/
theorem measure_cylSetGen {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : Measure α) [IsProbabilityMeasure p] (n : ℕ) (τ : Fin n → α) :
    Measure.infinitePi (fun _ : ℕ ↦ p) (cylSetGen n τ) = ∏ k : Fin n, p {τ k} := by
  classical
  have hcyl : cylSetGen n τ = (Finset.range n : Set ℕ).pi
      (fun k ↦ if hk : k < n then {τ ⟨k, hk⟩} else Set.univ) := by
    ext ω; simp only [cylSetGen, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ by rw [dite_eq_left hk]; exact h ⟨k, hk⟩,
      fun h ⟨k, hk⟩ ↦ by have hk' := h k hk; rwa [dite_eq_left hk] at hk'⟩
  rw [hcyl, Measure.infinitePi_pi _ fun k hk ↦ by
    rw [dite_eq_left (Finset.mem_range.mp (Finset.mem_coe.mp hk))]; exact MeasurableSet.singleton _]
  simp_rw [apply_dite p]
  exact ((Fin.prod_univ_eq_prod_range
    (fun k ↦ if hk : k < n then p {τ ⟨k, hk⟩} else p Set.univ) n).symm).trans
    (Finset.prod_congr rfl fun k _ ↦ by rw [dite_eq_left k.2])

/-- Measurability of the cylinder event `cylSetGen n τ`. -/
theorem measurableSet_cylSetGen {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (n : ℕ) (τ : Fin n → α) : MeasurableSet (cylSetGen n τ) := by
  rw [show cylSetGen n τ = ⋂ k : Fin n, (fun ω : ℕ → α ↦ ω k.1) ⁻¹' {τ k} by
    ext ω; simp [cylSetGen]]
  exact MeasurableSet.iInter fun k ↦
    (MeasurableSet.singleton (τ k)).preimage (measurable_pi_apply _)

private lemma measure_tail_const_eq_zero {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Measure α) [IsProbabilityMeasure p] {r : ℝ} (hr : r < 1)
    (hp : ∀ a : α, p {a} ≤ ENNReal.ofReal r) (a₀ : α) :
    Measure.infinitePi (fun _ : ℕ ↦ p) {ω : ℕ → α | ∀ k : ℕ, ω (k + 1) = a₀} = 0 := by
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.ofReal_lt_one.mpr hr)) (Eventually.of_forall fun m ↦ ?_))
  have hsub : {ω : ℕ → α | ∀ k : ℕ, ω (k + 1) = a₀} ⊆
      (Finset.Ico 1 (m + 1) : Set ℕ).pi (fun _ ↦ {a₀}) := fun ω hω k hk ↦ by
    obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 :=
      ⟨k - 1, by have := (Finset.mem_Ico.mp (Finset.mem_coe.mp hk)).1; omega⟩
    exact hω k'
  exact (measure_mono hsub).trans (by
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.singleton a₀)]
    simp only [Finset.prod_const, Nat.card_Ico, add_tsub_cancel_right]; gcongr; exact hp a₀)

private lemma betaMapI_digitMapGen_ae {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd_inj : Function.Injective d) (hd : ∀ a, d a < b) (p : Measure α) [IsProbabilityMeasure p]
    {r : ℝ} (hr : r < 1) (hp : ∀ a : α, p {a} ≤ ENNReal.ofReal r) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ p)),
      betaMapI b (digitMapGen hb d hd ω) = digitMapGen hb d hd (fun k ↦ ω (k + 1)) := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null fun a₀ ↦
    measure_tail_const_eq_zero p hr hp a₀ : Measure.infinitePi (fun _ : ℕ ↦ p)
      (⋃ a₀ : α, {ω : ℕ → α | ∀ k : ℕ, ω (k + 1) = a₀}) = 0)] with ω hω
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℕ, d (ω (k + 1)) < b - 1 := by
    by_contra! hge; exact hω (Set.mem_iUnion.mpr ⟨ω 1, fun k ↦ hd_inj (le_antisymm
      (Nat.le_pred_of_lt (hd _)) (hge k) |>.trans (le_antisymm (Nat.le_pred_of_lt (hd _))
        (hge 0)).symm)⟩)
  let ω' : ℕ → α := fun k ↦ ω (k + 1)
  have htail_lt : digitSeqGen b d ω' < 1 := by
    have hdom := geometric_tail_hasSum b hb
    refine (Summable.tsum_lt_tsum (i := k₀) (fun k ↦ by
      have := digit_cast_le_sub_one hb d hd (ω' k); gcongr) (by
      have h1 : (d (ω' k₀) : ℝ) < (b : ℝ) - 1 := by
        have hcast : (d (ω' k₀) : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hk₀
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
      gcongr) (summable_digitSeqGen hb d hd ω') hdom.summable).trans_eq hdom.tsum_eq
  have hshift_eq : (b : ℝ) * digitSeqGen b d ω = (d (ω 0) : ℝ) + digitSeqGen b d ω' := by
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    rw [digitSeqGen, (summable_digitSeqGen hb d hd ω).tsum_eq_zero_add, mul_add, pow_one,
      mul_div_cancel₀ _ hb_pos.ne', ← tsum_mul_left]
    congr 1; exact tsum_congr fun k ↦ by dsimp only [ω']; rw [pow_succ']; field_simp [hb_pos.ne']
  ext; rw [coe_betaMapI]; change Int.fract ((b : ℝ) * digitSeqGen b d ω) = digitSeqGen b d ω'
  rw [hshift_eq, show (d (ω 0) : ℝ) = ((d (ω 0) : ℤ) : ℝ) by norm_cast, Int.fract_intCast_add,
    Int.fract_eq_self]; exact ⟨digitSeqGen_nonneg b d ω', htail_lt⟩

private lemma nullSingletonClass_map_digitMapGen {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DiscreteMeasurableSpace α] {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd_inj : Function.Injective d) (hd : ∀ a, d a < b) (p : Measure α) [IsProbabilityMeasure p]
    {r : ℝ} (hr : r < 1) (hp : ∀ a : α, p {a} ≤ ENNReal.ofReal r) :
    NullSingletonClass ((Measure.infinitePi (fun _ : ℕ ↦ p)).map (digitMapGen hb d hd)) := by
  classical
  have := Fintype.ofFinite α
  let ν := Measure.infinitePi (fun _ : ℕ ↦ p); let φ := digitMapGen hb d hd
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞) * (ENNReal.ofReal r) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hr))
        (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
  refine ⟨fun x ↦ nonpos_iff_eq_zero.mp (ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_))⟩
  let S : Finset (Fin n → α) := Finset.univ.filter (fun τ ↦ x ∈ cylIccGen b d n τ)
  have hsep_min : ∀ T : Finset (Fin n → α), ∀ τ₀ ∈ T,
      (∀ τ ∈ T, cylLeftI hb d hd n τ₀ ≤ cylLeftI hb d hd n τ) →
      ∀ τ ∈ T.erase τ₀, cylRightI hb d hd n τ₀ ≤ cylLeftI hb d hd n τ := fun T τ₀ _ hmin τ hτ ↦
    (cylLeftGen_sep_of_ne hb d hd_inj hd (Finset.mem_erase.mp hτ).1.symm).elim
      (fun h ↦ Subtype.mk_le_mk.mpr h) fun h ↦ absurd (lt_of_le_of_lt
        ((Subtype.mk_le_mk.mpr h).trans (hmin τ (Finset.mem_erase.mp hτ).2))
        (cylLeftI_lt_cylRightI hb d hd n τ)) (lt_irrefl _)
  have hS_card : S.card ≤ 2 := by
    by_contra! hgt
    obtain ⟨τ₀, hτ₀, hmin₀⟩ :=
      S.exists_min_image (cylLeftI hb d hd n) (Finset.card_pos.mp (by omega))
    obtain ⟨τ₁, hτ₁, hmin₁⟩ := (S.erase τ₀).exists_min_image (cylLeftI hb d hd n)
      (by rw [← Finset.card_pos, Finset.card_erase_of_mem hτ₀]; omega)
    obtain ⟨τ₂, hτ₂⟩ := (by rw [← Finset.card_pos, Finset.card_erase_of_mem hτ₁,
      Finset.card_erase_of_mem hτ₀]; omega : ((S.erase τ₀).erase τ₁).Nonempty)
    exact not_lt_of_ge ((Finset.mem_filter.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp hτ₂).2).2).2.1.trans (Finset.mem_filter.mp hτ₀).2.2)
      (lt_of_le_of_lt (hsep_min S τ₀ hτ₀ hmin₀ τ₁ hτ₁) (lt_of_lt_of_le
        (cylLeftI_lt_cylRightI hb d hd n τ₁) (hsep_min (S.erase τ₀) τ₁ hτ₁ hmin₁ τ₂ hτ₂)))
  calc (ν.map φ) {x} = ν (φ ⁻¹' {x}) :=
        Measure.map_apply (measurable_digitMapGen hb d hd) (MeasurableSet.singleton x)
    _ ≤ ν (⋃ τ ∈ S, cylSetGen n τ) := measure_mono fun ω hω ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hω; let τ : Fin n → α := fun k ↦ ω k.1
        refine Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_cylIccGen_iff.mpr ?_⟩, fun _ ↦ rfl⟩
        rw [← hω]
        exact digitSeqGen_mem_Icc_of_mem_cyl hb d hd (fun _ ↦ rfl)
    _ ≤ ∑ τ ∈ S, ν (cylSetGen n τ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ S, (ENNReal.ofReal r) ^ n := Finset.sum_le_sum fun τ _ ↦ by
        rw [measure_cylSetGen]; exact (Finset.prod_le_prod fun _ _ ↦ hp _).trans_eq (by simp)
    _ ≤ 2 * (ENNReal.ofReal r) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast hS_card

/-- Under atomless pushforward, the preimage of `cylIccGen b d n τ` has the same measure as
`cylSetGen n τ`. -/
theorem measure_preimage_cylIccGen {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd_inj : Function.Injective d) (hd : ∀ a, d a < b) (p : Measure α)
    (hns : NullSingletonClass ((Measure.infinitePi (fun _ : ℕ ↦ p)).map (digitMapGen hb d hd)))
    (n : ℕ) (τ : Fin n → α) :
    Measure.infinitePi (fun _ : ℕ ↦ p) (digitMapGen hb d hd ⁻¹' cylIccGen b d n τ) =
      Measure.infinitePi (fun _ : ℕ ↦ p) (cylSetGen n τ) := by
  let ν := Measure.infinitePi (fun _ : ℕ ↦ p); let φ := digitMapGen hb d hd
  let ptL := cylLeftI hb d hd n τ; let ptR := cylRightI hb d hd n τ
  have hpt_null : ν (φ ⁻¹' ({ptL, ptR} : Set I)) = 0 := by
    have hL := hns.measure_singleton ptL; have hR := hns.measure_singleton ptR
    rw [Measure.map_apply (measurable_digitMapGen hb d hd) (MeasurableSet.singleton _)] at hL hR
    exact le_antisymm ((measure_mono (by rw [Set.insert_eq, Set.preimage_union])).trans
      ((measure_union_le _ _).trans_eq (by rw [hL, hR, add_zero]))) bot_le
  have hsub1 : cylSetGen n τ ⊆ φ ⁻¹' cylIccGen b d n τ := fun _ hω ↦
    mem_cylIccGen_iff.mpr (digitSeqGen_mem_Icc_of_mem_cyl hb d hd hω)
  have hsub2 : φ ⁻¹' cylIccGen b d n τ ⊆ cylSetGen n τ ∪ φ ⁻¹' ({ptL, ptR} : Set I) :=
    fun ω hω ↦ by
      by_cases hmem : ω ∈ cylSetGen n τ; · exact Or.inl hmem
      · right; let τ' : Fin n → α := fun k ↦ ω k.1
        have hτ' := digitSeqGen_mem_Icc_of_mem_cyl hb d hd
          (show ω ∈ cylSetGen n τ' from fun _ ↦ rfl)
        rw [Set.mem_preimage, mem_cylIccGen_iff] at hω
        rw [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases cylLeftGen_sep_of_ne hb d hd_inj hd
            (fun heq ↦ hmem (fun k ↦ congrFun heq k) : τ' ≠ τ) with h | h
        · exact Or.inl (Subtype.ext (le_antisymm (hτ'.2.trans h) hω.1))
        · exact Or.inr (Subtype.ext (le_antisymm hω.2 (h.trans hτ'.1)))
  exact le_antisymm ((measure_mono hsub2).trans
    ((measure_union_le _ _).trans_eq (by rw [hpt_null, add_zero]))) (measure_mono hsub1)

private lemma bv_trunc_integral_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {b : ℕ} (hb : 2 ≤ b) (d : α → ℕ)
    (hd_inj : Function.Injective d) (hd : ∀ a, d a < b) (p : Measure α)
    [IsProbabilityMeasure p] {r : ℝ} (hr0 : 0 ≤ r) (hp : ∀ a : α, p {a} ≤ ENNReal.ofReal r)
    (n : ℕ) {g : I → ℝ} (hg : BoundedVariationOn g Set.univ) (G Gₙ H : (ℕ → α) → ℝ)
    (hH : Integrable H (Measure.infinitePi fun _ ↦ p))
    (hHG : Integrable (fun ω ↦ H ω * G ω) (Measure.infinitePi fun _ ↦ p))
    (hHGₙ : Integrable (fun ω ↦ H ω * Gₙ ω) (Measure.infinitePi fun _ ↦ p))
    (hdiff : ∀ ω, |G ω - Gₙ ω| ≤ ∑ τ : Fin n → α, (eVariationOn g (cylIccGen b d n τ)).toReal *
      (cylSetGen n τ).indicator (1 : (ℕ → α) → ℝ) ω)
    (hind : ∀ τ : Fin n → α, ProbabilityTheory.IndepFun (fun ω ↦ |H ω|)
      ((cylSetGen n τ).indicator (1 : (ℕ → α) → ℝ)) (Measure.infinitePi fun _ ↦ p)) :
    |∫ ω, H ω * (G ω - Gₙ ω) ∂(Measure.infinitePi fun _ ↦ p)| ≤
      (∫ ω, |H ω| ∂(Measure.infinitePi fun _ ↦ p)) * (eVariationOn g Set.univ).toReal * r ^ n := by
  let ν := Measure.infinitePi (fun _ : ℕ ↦ p); have hcyl := measurableSet_cylSetGen (α := α) n
  have hint_rhs : ∀ τ : Fin n → α, Integrable (fun ω ↦
      (eVariationOn g (cylIccGen b d n τ)).toReal *
        (|H ω| * (cylSetGen n τ).indicator (1 : (ℕ → α) → ℝ) ω)) ν := fun τ ↦
    (hH.abs.mul_bdd (measurable_const.indicator (hcyl τ)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ cylSetGen n τ <;> simp [hω] :
        ∀ᵐ ω ∂ν, ‖(cylSetGen n τ).indicator (1 : (ℕ → α) → ℝ) ω‖ ≤ (1 : ℝ))).const_mul _
  have hint_mono := integral_mono (show Integrable (fun ω ↦ |H ω * (G ω - Gₙ ω)|) ν from
      ((hHG.sub hHGₙ).congr (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)).abs)
    (integrable_finsetSum _ fun τ _ ↦ hint_rhs τ) (fun ω ↦ by
      rw [abs_mul]; calc |H ω| * |G ω - Gₙ ω| ≤ |H ω| * ∑ τ, _ :=
            mul_le_mul_of_nonneg_left (hdiff ω) (abs_nonneg _)
        _ = ∑ τ, _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [integral_finsetSum _ (fun τ _ ↦ hint_rhs τ)] at hint_mono
  simp_rw [fun τ : Fin n → α ↦ show ∫ ω, (eVariationOn g (cylIccGen b d n τ)).toReal *
      (|H ω| * (cylSetGen n τ).indicator (1 : (ℕ → α) → ℝ) ω) ∂ν =
      (eVariationOn g (cylIccGen b d n τ)).toReal *
        ((∫ ω, |H ω| ∂ν) * ν.real (cylSetGen n τ)) by
    rw [integral_const_mul, (hind τ).integral_fun_mul_eq_mul_integral hH.abs.aestronglyMeasurable
      (measurable_const.indicator (hcyl τ)).aestronglyMeasurable, integral_indicator_one (hcyl τ)]]
    at hint_mono
  have hprob : ∀ τ : Fin n → α, ν.real (cylSetGen n τ) ≤ r ^ n := fun τ ↦
    (ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (show ν (cylSetGen n τ) ≤
      (ENNReal.ofReal r) ^ n from by
      rw [measure_cylSetGen]; exact (Finset.prod_le_prod fun _ _ ↦ hp _).trans_eq (by simp))
      ).trans_eq (by rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0])
  have hsum_var : (∑ τ : Fin n → α, (eVariationOn g (cylIccGen b d n τ)).toReal) ≤
      (eVariationOn g Set.univ).toReal := by
    rw [← ENNReal.toReal_sum fun τ _ ↦
      ne_top_of_le_ne_top hg (eVariationOn.mono g (Set.subset_univ _))]
    exact ENNReal.toReal_mono hg (sum_eVariationOn_cylIccGen_le hb d hd_inj hd g n)
  have hH_abs_nn : 0 ≤ ∫ ω, |H ω| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
  calc |∫ ω, H ω * (G ω - Gₙ ω) ∂ν| ≤ ∫ ω, |H ω * (G ω - Gₙ ω)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∑ τ, (eVariationOn g (cylIccGen b d n τ)).toReal * ((∫ ω, |H ω| ∂ν) * r ^ n) :=
        hint_mono.trans (Finset.sum_le_sum fun τ _ ↦ by gcongr; exact hprob τ)
    _ ≤ (eVariationOn g Set.univ).toReal * ((∫ ω, |H ω| ∂ν) * r ^ n) := by
        rw [← Finset.sum_mul]; gcongr
    _ = (∫ ω, |H ω| ∂ν) * (eVariationOn g Set.univ).toReal * r ^ n := by ring

private lemma hasL1BVCorrelationDecay_digitMapGen {α : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [DiscreteMeasurableSpace α] {b : ℕ}
    (hb : 2 ≤ b) (d : α → ℕ) (hd_inj : Function.Injective d) (hd : ∀ a, d a < b)
    (p : Measure α) [IsProbabilityMeasure p] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hp : ∀ a : α, p {a} ≤ ENNReal.ofReal r) :
    HasL1BVCorrelationDecay ((Measure.infinitePi (fun _ : ℕ ↦ p)).map (digitMapGen hb d hd))
      (betaMapI b) (fun n ↦ 2 * r ^ n) := by
  classical
  have := Fintype.ofFinite α
  let ν := Measure.infinitePi (fun _ : ℕ ↦ p); let φ := digitMapGen hb d hd
  let μ := ν.map φ; let shift : (ℕ → α) → (ℕ → α) := fun ω k ↦ ω (k + 1)
  have hφ := measurable_digitMapGen hb d hd
  have hshift_mp : MeasurePreserving shift ν ν :=
    ⟨Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1),
      Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective⟩
  have hae_step := betaMapI_digitMapGen_ae hb d hd_inj hd p hr1 hp
  have hae_iter : ∀ n : ℕ, ∀ᵐ ω ∂ν, (betaMapI b)^[n] (φ ω) = φ (shift^[n] ω) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      filter_upwards [ih, (hshift_mp.iterate n).quasiMeasurePreserving.ae hae_step] with ω h1 h2
      rw [Function.iterate_succ_apply' (betaMapI b), Function.iterate_succ_apply' shift, h1, h2]
  have hshift_iter : ∀ n : ℕ, (shift^[n] : (ℕ → α) → (ℕ → α)) = fun ω k ↦ ω (k + n) := fun n ↦ by
    induction n with | zero => ext ω k; simp | succ n ih =>
      ext ω k; rw [Function.iterate_succ_apply', ih]; exact congrArg ω (by omega)
  have hT_mp : MeasurePreserving (betaMapI b) μ μ := ⟨measurable_betaMapI b, by
    change (ν.map φ).map (betaMapI b) = ν.map φ
    rw [Measure.map_map (measurable_betaMapI b) hφ, Function.comp_def, Measure.map_congr hae_step]
    exact (Measure.map_map hφ hshift_mp.measurable).symm.trans
      (congrArg (Measure.map φ) hshift_mp.map_eq)⟩
  let a₀ : α := Classical.arbitrary α; intro n f g hf hg
  let f' := hf.aestronglyMeasurable.mk f
  have hf'_meas := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_ae := hf.aestronglyMeasurable.ae_eq_mk
  rw [integral_congr_ae hf_ae, integral_congr_ae (hf_ae.mono fun x hx ↦ congrArg abs hx),
    show ∫ x, f ((betaMapI b)^[n] x) * g x ∂μ = ∫ x, f' ((betaMapI b)^[n] x) * g x ∂μ from
      integral_congr_ae (((hT_mp.iterate n).quasiMeasurePreserving.ae_eq_comp hf_ae).mono
        fun x hx ↦ congrArg (· * g x) hx)]
  let F : (ℕ → α) → ℝ := fun ω ↦ f' (φ (shift^[n] ω)); let G : (ℕ → α) → ℝ := fun ω ↦ g (φ ω)
  let trunc : (ℕ → α) → (ℕ → α) := fun ω k ↦ if k < n then ω k else a₀
  let Gₙ : (ℕ → α) → ℝ := fun ω ↦ g (φ (trunc ω))
  have hg_meas := boundedVariationOn_measurable hg; have hshiftn_mp := hshift_mp.iterate n
  have hcomp_mp : MeasurePreserving (φ ∘ shift^[n]) ν μ := ⟨hφ.comp hshiftn_mp.measurable,
    by rw [← Measure.map_map hφ hshiftn_mp.measurable, hshiftn_mp.map_eq]⟩
  have hF_int : Integrable F ν :=
    (integrable_map_measure hf'_meas.aestronglyMeasurable hcomp_mp.measurable.aemeasurable).mp
      (by rw [hcomp_mp.map_eq]; exact hf.congr hf_ae)
  have htrunc_meas : Measurable trunc := Measurable.of_eval fun k ↦ by
    by_cases hk : k < n; · simpa only [trunc, hk, ↓reduceIte] using measurable_pi_apply k
    · simpa only [trunc, hk, ↓reduceIte] using measurable_const
  have hgbdd : ∀ {ψ : (ℕ → α) → I}, Measurable ψ → Integrable (fun ω ↦ g (ψ ω)) ν := fun hψ ↦
    Integrable.of_bound (hg_meas.comp hψ).aestronglyMeasurable (bvNorm g)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_le_bvNorm hg _)
  have hFgbdd : ∀ {ψ : (ℕ → α) → I}, Measurable ψ → Integrable (fun ω ↦ F ω * g (ψ ω)) ν :=
    fun hψ ↦ hF_int.mul_bdd (hg_meas.comp hψ).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_le_bvNorm hg _)
  have hG_int : Integrable G ν := hgbdd hφ
  have hGₙ_int : Integrable Gₙ ν := hgbdd (hφ.comp htrunc_meas)
  have hFG_int : Integrable (fun ω ↦ F ω * G ω) ν := hFgbdd hφ
  have hFGₙ_int : Integrable (fun ω ↦ F ω * Gₙ ω) ν := hFgbdd (hφ.comp htrunc_meas)
  have hint_lhs : ∫ x, f' ((betaMapI b)^[n] x) * g x ∂μ = ∫ ω, F ω * G ω ∂ν := by
    have hmap := integral_map (μ := ν) (φ := φ) hφ.aemeasurable
      (f := fun x ↦ f' ((betaMapI b)^[n] x) * g x)
      ((hf'_meas.comp ((measurable_betaMapI b).iterate n)).mul hg_meas).aestronglyMeasurable
    rw [show μ = ν.map φ from rfl, hmap]
    exact integral_congr_ae ((hae_iter n).mono fun ω hω ↦ by dsimp only [F, G]; rw [hω])
  have hint_shift : ∀ ψ : I → ℝ, Measurable ψ → ∫ x, ψ x ∂μ = ∫ ω, ψ (φ (shift^[n] ω)) ∂ν :=
    fun ψ hψ ↦ by rw [← hcomp_mp.map_eq, integral_map (μ := ν) (φ := φ ∘ shift^[n])
      hcomp_mp.measurable.aemeasurable hψ.aestronglyMeasurable]; rfl
  have hint_g : ∫ x, g x ∂μ = ∫ ω, G ω ∂ν := by
    rw [show μ = ν.map φ from rfl,
      integral_map (μ := ν) (φ := φ) hφ.aemeasurable (f := g) hg_meas.aestronglyMeasurable]
  rw [hint_lhs, hint_shift f' hf'_meas, hint_shift (fun x ↦ |f' x|)
    (continuous_abs.measurable.comp hf'_meas), hint_g]
  let Z : ℕ → (ℕ → α) → α := fun i ω ↦ ω i
  have hmZ : ∀ i ∈ Set.Iio n ∪ Set.Ici n, Measurable (Z i) := fun _ _ ↦ measurable_pi_apply _
  have hLR : ∀ {X Y : (ℕ → α) → ℝ},
      Measurable[TauCeti.Probability.blockSigma Z (Set.Iio n)] X →
      Measurable[TauCeti.Probability.blockSigma Z (Set.Ici n)] Y →
      ProbabilityTheory.IndepFun Y X ν := fun hX hY ↦
    (TauCeti.Probability.indepFun_of_measurable_blockSigma ((ProbabilityTheory.iIndepFun_infinitePi
      (X := fun _ (y : α) ↦ y) (fun _ ↦ measurable_id)).precomp Subtype.val_injective)
      hmZ (Set.Iio_disjoint_Ici le_rfl) hX hY).symm
  have htrunc_mLeft : Measurable[TauCeti.Probability.blockSigma Z (Set.Iio n)] trunc :=
    @Measurable.of_eval (ℕ → α) ℕ (fun _ ↦ α)
      (TauCeti.Probability.blockSigma Z (Set.Iio n)) (fun _ ↦ inferInstance) trunc fun k ↦ by
      by_cases hk : k < n
      · rw [show (fun ω ↦ trunc ω k) = Z k from funext fun ω ↦ by simp [trunc, hk, Z]]
        exact TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iio.mpr hk)
      · rw [show (fun ω ↦ trunc ω k) = fun _ ↦ a₀ from funext fun ω ↦ by simp [trunc, hk]]
        exact measurable_const
  have hF_mRight : Measurable[TauCeti.Probability.blockSigma Z (Set.Ici n)] F :=
    (hf'_meas.comp hφ).comp <| by
      rw [hshift_iter n]
      refine @Measurable.of_eval (ℕ → α) ℕ (fun _ ↦ α)
        (TauCeti.Probability.blockSigma Z (Set.Ici n)) (fun _ ↦ inferInstance)
        (fun ω k ↦ ω (k + n)) fun k ↦ ?_
      change Measurable[TauCeti.Probability.blockSigma Z (Set.Ici n)] (Z (k + n))
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Ici.mpr (Nat.le_add_left n k))
  have hind_int : ∫ ω, F ω * Gₙ ω ∂ν = (∫ ω, F ω ∂ν) * (∫ ω, Gₙ ω ∂ν) :=
    (hLR ((hg_meas.comp hφ).comp htrunc_mLeft) hF_mRight).integral_fun_mul_eq_mul_integral
      (hf'_meas.comp (hφ.comp hshiftn_mp.measurable)).aestronglyMeasurable
      hGₙ_int.aestronglyMeasurable
  have hcyl_mLeft : ∀ τ : Fin n → α,
      MeasurableSet[TauCeti.Probability.blockSigma Z (Set.Iio n)] (cylSetGen n τ) := fun τ ↦ by
    rw [show cylSetGen n τ = ⋂ k : Fin n, Z k.1 ⁻¹' {τ k} by ext ω; simp [cylSetGen, Z]]
    exact MeasurableSet.iInter fun k ↦ (MeasurableSet.singleton (τ k)).preimage
      (TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_Iio.mpr k.2))
  have hdiff_bound : ∀ ω : ℕ → α, |G ω - Gₙ ω| ≤ ∑ τ : Fin n → α,
      (eVariationOn g (cylIccGen b d n τ)).toReal *
        (cylSetGen n τ).indicator (1 : (ℕ → α) → ℝ) ω := fun ω ↦ by
    let τ₀ : Fin n → α := fun k ↦ ω k.1
    have hdist : |G ω - Gₙ ω| ≤ (eVariationOn g (cylIccGen b d n τ₀)).toReal := by
      simpa only [G, Gₙ, Real.dist_eq] using (hg.mono (Set.subset_univ _)).dist_le
        (mem_cylIccGen_iff.mpr (digitSeqGen_mem_Icc_of_mem_cyl hb d hd (fun _ ↦ rfl)))
        (mem_cylIccGen_iff.mpr (digitSeqGen_mem_Icc_of_mem_cyl hb d hd fun k ↦ by
          simp only [trunc, τ₀, k.2, ↓reduceIte]))
    rwa [Finset.sum_eq_single τ₀
      (fun τ _ hne ↦ by
        simp [show ω ∉ cylSetGen n τ from fun h ↦ hne (funext fun k ↦ (h k).symm)])
      (fun h ↦ absurd (Finset.mem_univ τ₀) h),
      Set.indicator_of_mem (show ω ∈ cylSetGen n τ₀ from fun _ ↦ rfl), Pi.one_apply, mul_one]
  have hint_diff1 := bv_trunc_integral_le hb d hd_inj hd p hr0 hp n hg G Gₙ F
    hF_int hFG_int hFGₙ_int hdiff_bound fun τ ↦
    hLR (measurable_const.indicator (hcyl_mLeft τ)) (continuous_abs.measurable.comp hF_mRight)
  have hG_bound : |∫ ω, (Gₙ ω - G ω) ∂ν| ≤ (eVariationOn g Set.univ).toReal * r ^ n := by
    have haux := bv_trunc_integral_le hb d hd_inj hd p hr0 hp n hg G Gₙ (fun _ ↦ 1)
      (integrable_const _) (by simpa only [one_mul] using hG_int)
      (by simpa only [one_mul] using hGₙ_int) hdiff_bound fun τ ↦
      hLR (measurable_const.indicator (hcyl_mLeft τ)) measurable_const
    simp_rw [one_mul, abs_one, integral_const, smul_eq_mul, mul_one, Measure.real_def,
      measure_univ, ENNReal.toReal_one] at haux
    rw [show (fun ω ↦ Gₙ ω - G ω) = fun ω ↦ -(G ω - Gₙ ω) from funext fun ω ↦ by ring,
      integral_neg, abs_neg]
    simpa only [one_mul] using haux
  have hint_diff2 : |(∫ ω, F ω ∂ν) * ∫ ω, (Gₙ ω - G ω) ∂ν| ≤
      (∫ ω, |F ω| ∂ν) * (eVariationOn g Set.univ).toReal * r ^ n := by
    rw [abs_mul]; exact (mul_le_mul abs_integral_le_integral_abs hG_bound (abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _)).trans_eq (by ring)
  have hvar_le_bv : (eVariationOn g Set.univ).toReal ≤ bvNorm g :=
    by rw [bvNorm_def]; exact le_add_of_nonneg_right (Real.iSup_nonneg fun _ ↦ abs_nonneg _)
  rw [show ∫ ω, F ω * G ω ∂ν - (∫ ω, F ω ∂ν) * (∫ ω, G ω ∂ν) =
      ∫ ω, F ω * (G ω - Gₙ ω) ∂ν + (∫ ω, F ω ∂ν) * ∫ ω, (Gₙ ω - G ω) ∂ν by
    rw [show (fun ω ↦ F ω * (G ω - Gₙ ω)) = fun ω ↦ F ω * G ω - F ω * Gₙ ω from
      funext fun ω ↦ by ring, integral_sub hFG_int hFGₙ_int, integral_sub hGₙ_int hG_int,
      hind_int]; ring]
  calc |∫ ω, F ω * (G ω - Gₙ ω) ∂ν + (∫ ω, F ω ∂ν) * ∫ ω, (Gₙ ω - G ω) ∂ν|
      ≤ |∫ ω, F ω * (G ω - Gₙ ω) ∂ν| + |(∫ ω, F ω ∂ν) * ∫ ω, (Gₙ ω - G ω) ∂ν| := abs_add_le _ _
    _ ≤ (∫ ω, |F ω| ∂ν) * (eVariationOn g Set.univ).toReal * (2 * r ^ n) :=
        by linarith [hint_diff1, hint_diff2]
    _ ≤ (∫ ω, |F ω| ∂ν) * bvNorm g * (2 * r ^ n) := by gcongr

end GenericSymbolic

/-! ### Base-$b$ Uniform Coding and Lebesgue Invariance/Decay for `betaMapI` -/

section BaseBUniform

/-- Base-`b` integer coding of a finite digit tuple `τ : Fin n → Fin b`. -/
def baseCode (b : ℕ) : (n : ℕ) → (Fin n → Fin b) → ℕ
  | 0, _ => 0
  | n + 1, τ => b * baseCode b n (fun k ↦ τ k.castSucc) + (τ (Fin.last n)).1

/-- Injectivity of `baseCode b n`. -/
theorem baseCode_injective (b : ℕ) (n : ℕ) : Function.Injective (baseCode b n) := by
  induction n with
  | zero => intro _ _ _; ext k; exact Fin.elim0 k
  | succ n ih =>
    intro τ₁ τ₂ heq
    have hb0 : 0 < b :=
      Nat.pos_of_ne_zero fun h ↦ by subst h; exact Nat.not_lt_zero _ (τ₁ (Fin.last n)).2
    rw [baseCode, baseCode] at heq
    have hmod : (τ₁ (Fin.last n)).1 = (τ₂ (Fin.last n)).1 := by
      have h := congrArg (· % b) heq
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (τ₁ (Fin.last n)).2,
        Nat.mod_eq_of_lt (τ₂ (Fin.last n)).2] at h
    have hprev := ih (Nat.mul_left_cancel hb0 (by omega :
      b * baseCode b n (fun k ↦ τ₁ k.castSucc) = b * baseCode b n (fun k ↦ τ₂ k.castSucc)))
    ext ⟨k, hk⟩; rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
    exacts [congrArg (fun τ ↦ (τ ⟨k, hlt⟩).1) hprev, hmod]

/-- Every natural number `m < b ^ n` has a base-`b` digit representation `τ : Fin n → Fin b`. -/
theorem exists_baseCode_eq {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ∀ m < b ^ n, ∃ τ : Fin n → Fin b, baseCode b n τ = m := by
  induction n with
  | zero => intro m hm; rw [pow_zero] at hm; exact ⟨Fin.elim0, (Nat.lt_one_iff.mp hm).symm⟩
  | succ n ih =>
    intro m hm; rw [pow_succ', mul_comm] at hm
    obtain ⟨τ, hτ⟩ := ih (m / b) ((Nat.div_lt_iff_lt_mul hb).mpr hm)
    let τ' : Fin (n + 1) → Fin b :=
      fun k ↦ if hk : k.1 < n then τ ⟨k.1, hk⟩ else ⟨m % b, Nat.mod_lt m hb⟩
    exact ⟨τ', by rw [baseCode, show (fun k : Fin n ↦ τ' k.castSucc) = τ from
      funext fun k ↦ by simp [τ', k.2], hτ, show (τ' (Fin.last n)).1 = m % b by simp [τ'],
      Nat.div_add_mod]⟩

/-- Cylinder left endpoint for `Fin b` digits equals `(baseCode b n τ : ℝ) / b ^ n`. -/
theorem cylLeftGen_fin_eq_div {b : ℕ} (n : ℕ) (τ : Fin n → Fin b) :
    cylLeftGen b Fin.val n τ = (baseCode b n τ : ℝ) / (b : ℝ) ^ n := by
  rcases eq_or_ne b 0 with rfl | hb0
  · cases n with | zero => simp [cylLeftGen, baseCode] | succ n => exact Fin.elim0 (τ 0)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb0
  induction n with
  | zero => simp [cylLeftGen, baseCode]
  | succ n ih =>
    rw [cylLeftGen, Fin.sum_univ_castSucc, baseCode, show (∑ k : Fin n, ((τ k.castSucc).1 : ℝ) /
      (b : ℝ) ^ (k.castSucc.1 + 1)) = cylLeftGen b Fin.val n (fun k ↦ τ k.castSucc) from rfl, ih]
    push_cast; rw [pow_succ']; field_simp [hb_pos.ne']

/-- Uniform probability measure on `Fin b`. -/
noncomputable def uniformFinMeasure (b : ℕ) : Measure (Fin b) :=
  Measure.uniformOfFinset Finset.univ

/-- Definitional unfolding of `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (b : ℕ) :
    uniformFinMeasure b = Measure.uniformOfFinset Finset.univ := rfl

/-- `uniformFinMeasure b` is a probability measure whenever `0 < b`. -/
theorem isProbabilityMeasure_uniformFinMeasure {b : ℕ} (hb : 0 < b) :
    IsProbabilityMeasure (uniformFinMeasure b) := ⟨by
  rw [uniformFinMeasure, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr hb.ne') (ENNReal.natCast_ne_top b)⟩

/-- Measure of a singleton under `uniformFinMeasure b`. -/
theorem uniformFinMeasure_singleton {b : ℕ} (a : Fin b) :
    uniformFinMeasure b {a} = (b : ℝ≥0∞)⁻¹ := by
  rw [uniformFinMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

private lemma uniformFinMeasure_singleton_le {b : ℕ} (hb : 0 < b) (a : Fin b) :
    uniformFinMeasure b {a} ≤ ENNReal.ofReal (b : ℝ)⁻¹ := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  rw [uniformFinMeasure_singleton, ENNReal.ofReal_inv_of_pos hb_pos, ENNReal.ofReal_natCast]

/-- Pushforward of the i.i.d. uniform measure on `ℕ → Fin b` along `digitMapGen` equals
`restrictIccVolume`. -/
theorem map_uniformDigitMap_eq_restrictIccVolume {b : ℕ} (hb : 2 ≤ b) :
    (Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure b)).map
        (digitMapGen hb Fin.val (fun a ↦ a.2)) = restrictIccVolume := by
  have hb0 : 0 < b := by omega
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb0
  have _ := isProbabilityMeasure_uniformFinMeasure hb0
  let p := uniformFinMeasure b; let ν := Measure.infinitePi (fun _ : ℕ ↦ p)
  let φ := digitMapGen hb Fin.val (fun a ↦ a.2); let μ := ν.map φ
  have hφ := measurable_digitMapGen hb Fin.val (fun a ↦ a.2)
  have hr : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hns := nullSingletonClass_map_digitMapGen hb Fin.val Fin.val_injective (fun a ↦ a.2) p hr
    (uniformFinMeasure_singleton_le hb0)
  have hgrid : ∀ n m : ℕ, m ≤ b ^ n → μ (Subtype.val ⁻¹' Set.Iic ((m : ℝ) / (b : ℝ) ^ n)) =
      ENNReal.ofReal ((m : ℝ) / (b : ℝ) ^ n) := fun n m hm ↦ by
    let S : Finset (Fin n → Fin b) := Finset.univ.filter (fun τ ↦ baseCode b n τ < m)
    have hS_card : S.card = m := by
      rw [← Finset.card_image_of_injective S (baseCode_injective b n), show S.image (baseCode b n) =
        Finset.range m from by
          ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range, S]
          exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun hk ↦
            let ⟨τ, hτ⟩ := exists_baseCode_eq hb0 n k (hk.trans_le hm); ⟨τ, hτ ▸ hk, hτ⟩⟩,
        Finset.card_range]
    have hpt : ν (φ ⁻¹' {⟨(m : ℝ) / (b : ℝ) ^ n, by positivity,
        (div_le_one (pow_pos hb_pos n)).mpr (by exact_mod_cast hm)⟩}) = 0 := by
      rw [← Measure.map_apply hφ (MeasurableSet.singleton _)]; exact hns.measure_singleton _
    have hsub1 : (⋃ τ ∈ S, cylSetGen n τ) ⊆
        φ ⁻¹' (Subtype.val ⁻¹' Set.Iic ((m : ℝ) / (b : ℝ) ^ n)) := fun ω hω ↦ by
      obtain ⟨τ, hτ, hωτ⟩ := Set.mem_iUnion₂.mp hω
      have hcast : (baseCode b n τ : ℝ) + 1 ≤ m := by exact_mod_cast (Finset.mem_filter.mp hτ).2
      exact (digitSeqGen_mem_Icc_of_mem_cyl hb Fin.val (fun a ↦ a.2) hωτ).2.trans
        (by rw [cylLeftGen_fin_eq_div, inv_pow, inv_eq_one_div, ← add_div]; gcongr)
    have hsub2 : φ ⁻¹' (Subtype.val ⁻¹' Set.Iic ((m : ℝ) / (b : ℝ) ^ n)) ⊆
        (⋃ τ ∈ S, cylSetGen n τ) ∪ φ ⁻¹' {⟨(m : ℝ) / (b : ℝ) ^ n, by positivity,
          (div_le_one (pow_pos hb_pos n)).mpr (by exact_mod_cast hm)⟩} := fun ω hω_le ↦ by
      by_cases hmemU : ω ∈ ⋃ τ ∈ S, cylSetGen n τ; · exact Or.inl hmemU
      · right; let τ : Fin n → Fin b := fun k ↦ ω k.1
        have hcast : (m : ℝ) ≤ baseCode b n τ := by exact_mod_cast (not_lt.mp fun hlt ↦
          hmemU (Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
            fun _ ↦ rfl⟩))
        exact Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm hω_le
          ((by rw [cylLeftGen_fin_eq_div]; gcongr : (m : ℝ) / (b : ℝ) ^ n ≤
            cylLeftGen b Fin.val n τ).trans (digitSeqGen_mem_Icc_of_mem_cyl hb Fin.val
              (fun a ↦ a.2) (τ := τ) (fun _ ↦ rfl)).1))))
    have hU_meas : ν (⋃ τ ∈ S, cylSetGen n τ) = ENNReal.ofReal ((m : ℝ) / (b : ℝ) ^ n) := by
      rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (funext fun k ↦ (h1 k).symm.trans (h2 k))) (fun τ _ ↦ measurableSet_cylSetGen n τ)]
      simp_rw [fun τ : Fin n → Fin b ↦ show ν (cylSetGen n τ) = ((b : ℝ≥0∞)⁻¹) ^ n by
        rw [measure_cylSetGen]; simp [p, uniformFinMeasure_singleton]]
      rw [Finset.sum_const, nsmul_eq_mul, hS_card, ENNReal.ofReal_div_of_pos (pow_pos hb_pos n),
        ENNReal.ofReal_natCast, ENNReal.ofReal_pow hb_pos.le, ENNReal.ofReal_natCast,
        div_eq_mul_inv, ENNReal.inv_pow]
    rw [Measure.map_apply hφ (measurableSet_Iic.preimage measurable_subtype_coe),
      le_antisymm ((measure_mono hsub2).trans ((measure_union_le _ _).trans_eq
        (by rw [hpt, add_zero]))) (measure_mono hsub1), hU_meas]
  refine (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
    (Measure.ext_of_Iic (μ.map Subtype.val) (restrictIccVolume.map Subtype.val) fun x ↦ ?_)
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic,
    Measure.map_apply measurable_subtype_coe measurableSet_Iic]
  rcases lt_or_ge x 0 with hx0 | hx0
  · simp [show (Subtype.val ⁻¹' Set.Iic x : Set I) = ∅ by ext y; simp [hx0.trans_le y.2.1]]
  · rcases le_or_gt 1 x with hx1 | hx1
    · simp [show (Subtype.val ⁻¹' Set.Iic x : Set I) = Set.univ by ext y; simp [y.2.2.trans hx1]]
    · have hbounds : ∀ n : ℕ, ENNReal.ofReal (x - (b : ℝ)⁻¹ ^ n) ≤ μ (Subtype.val ⁻¹' Set.Iic x) ∧
          μ (Subtype.val ⁻¹' Set.Iic x) ≤ ENNReal.ofReal (x + (b : ℝ)⁻¹ ^ n) := fun n ↦ by
        let m := Nat.floor (x * (b : ℝ) ^ n); have hbn := pow_pos hb_pos n
        have hm_nn : 0 ≤ x * (b : ℝ) ^ n := mul_nonneg hx0 hbn.le
        have hm_lt : m < b ^ n := by
          have hlt : (m : ℝ) < (b ^ n : ℕ) := by
            push_cast; exact (Nat.floor_le hm_nn).trans_lt (by nlinarith)
          exact Nat.cast_lt.mp hlt
        exact ⟨(ENNReal.ofReal_le_ofReal (show x - (b : ℝ)⁻¹ ^ n ≤ (m : ℝ) / (b : ℝ) ^ n from by
            rw [inv_pow, le_div_iff₀ hbn, sub_mul, inv_mul_cancel₀ hbn.ne']
            linarith [Nat.lt_floor_add_one (x * (b : ℝ) ^ n)])).trans
            ((hgrid n m hm_lt.le).symm.trans_le (measure_mono (Set.preimage_mono
              (Set.Iic_subset_Iic.mpr ((div_le_iff₀ hbn).mpr (Nat.floor_le hm_nn)))))),
          ((measure_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr (by
            rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ hbn]
            exact (Nat.lt_floor_add_one _).le)))).trans_eq (hgrid n (m + 1) hm_lt)).trans
            (ENNReal.ofReal_le_ofReal (show ((m + 1 : ℕ) : ℝ) / (b : ℝ) ^ n ≤ x + (b : ℝ)⁻¹ ^ n
              from by
              rw [Nat.cast_add, Nat.cast_one, inv_pow, div_le_iff₀ hbn, add_mul,
                inv_mul_cancel₀ hbn.ne']; linarith [Nat.floor_le hm_nn]))⟩
      have htend0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr
      have hμ_x : μ (Subtype.val ⁻¹' Set.Iic x) = ENNReal.ofReal x := le_antisymm
        (ge_of_tendsto (by simpa only [Function.comp_def, add_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add htend0))
          (Eventually.of_forall fun n ↦ (hbounds n).2))
        (le_of_tendsto (by simpa only [Function.comp_def, sub_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub htend0))
          (Eventually.of_forall fun n ↦ (hbounds n).1))
      rw [hμ_x, restrictIccVolume_apply (measurableSet_Iic.preimage measurable_subtype_coe),
        Subtype.image_preimage_coe, Set.inter_comm,
        show Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) x by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hx1.le⟩⟩,
        Real.volume_Icc, sub_zero]

/-- For every integer `b ≥ 1`, `betaMapI b` preserves `restrictIccVolume`. -/
theorem measurePreserving_betaMapI_restrictIccVolume {b : ℕ} (hb : 1 ≤ b) :
    MeasurePreserving (betaMapI b) restrictIccVolume restrictIccVolume := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · refine ⟨measurable_betaMapI 1, ?_⟩
    have hae : betaMapI 1 =ᵐ[restrictIccVolume] id := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : I))] with x hx
      ext; rw [coe_betaMapI, Nat.cast_one, one_mul, Int.fract_eq_self.mpr ⟨x.2.1,
        lt_of_le_of_ne x.2.2 (fun h ↦ hx (Subtype.ext h))⟩]; rfl
    rw [Measure.map_congr hae, Measure.map_id]
  · have hb2' : 2 ≤ b := hb2; have hb0 : 0 < b := by omega
    have _ := isProbabilityMeasure_uniformFinMeasure hb0
    let ν := Measure.infinitePi (fun _ : ℕ ↦ uniformFinMeasure b)
    let φ := digitMapGen hb2' Fin.val (fun a ↦ a.2)
    have hφ := measurable_digitMapGen hb2' Fin.val (fun a ↦ a.2)
    have hr : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
    have hshift_mp : MeasurePreserving (fun (ω : ℕ → Fin b) k ↦ ω (k + 1)) ν ν :=
      ⟨Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1),
        Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective⟩
    refine ⟨measurable_betaMapI b, ?_⟩
    rw [← map_uniformDigitMap_eq_restrictIccVolume hb2', Measure.map_map (measurable_betaMapI b) hφ,
      Function.comp_def, Measure.map_congr (betaMapI_digitMapGen_ae hb2' Fin.val Fin.val_injective
        (fun a ↦ a.2) (uniformFinMeasure b) hr (uniformFinMeasure_singleton_le hb0))]
    change Measure.map (φ ∘ fun ω k ↦ ω (k + 1)) ν = ν.map φ
    rw [← Measure.map_map hφ hshift_mp.measurable, hshift_mp.map_eq]

/-- For every integer `b ≥ 2`, `(restrictIccVolume, betaMapI b)` has exponential `L¹`-vs-`BV`
correlation decay with rate `2 * (b⁻¹) ^ n`. -/
theorem hasL1BVCorrelationDecay_restrictIccVolume_betaMapI {b : ℕ} (hb : 2 ≤ b) :
    HasL1BVCorrelationDecay restrictIccVolume (betaMapI b) (fun n ↦ 2 * ((b : ℝ)⁻¹) ^ n) := by
  have hb0 : 0 < b := by omega
  have _ := isProbabilityMeasure_uniformFinMeasure hb0
  have _ : Nonempty (Fin b) := ⟨⟨0, hb0⟩⟩
  have hr : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hdec := hasL1BVCorrelationDecay_digitMapGen hb Fin.val Fin.val_injective (fun a ↦ a.2)
    (uniformFinMeasure b) (by positivity) hr (uniformFinMeasure_singleton_le hb0)
  rwa [map_uniformDigitMap_eq_restrictIccVolume hb] at hdec

end BaseBUniform

/-! ### General Symbolic Bernoulli Model `(b, d₀, d₁, w)` -/

section SymbolicBernoulli

/-- Countable product of i.i.d. Bernoulli measures with parameter `w : I` (`true` gets mass `w`,
`false` gets mass `1 - w`). -/
noncomputable def bernoulliSeqMeasure (w : I) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false w

/-- Definitional unfolding of `bernoulliSeqMeasure`. -/
theorem bernoulliSeqMeasure_def (w : I) :
    bernoulliSeqMeasure w =
      Measure.infinitePi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false w := rfl

/-- The infinite product Bernoulli measure `bernoulliSeqMeasure w` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliSeqMeasure (w : I) :
    IsProbabilityMeasure (bernoulliSeqMeasure w) := by
  rw [bernoulliSeqMeasure_def]; infer_instance

/-- Digit selector mapping `false ↦ d₀` and `true ↦ d₁`. -/
def boolDigit (d₀ d₁ : ℕ) (c : Bool) : ℕ := if c then d₁ else d₀

/-- Evaluation of `boolDigit` on `false`. -/
@[simp]
theorem boolDigit_false (d₀ d₁ : ℕ) : boolDigit d₀ d₁ false = d₀ := rfl

/-- Evaluation of `boolDigit` on `true`. -/
@[simp]
theorem boolDigit_true (d₀ d₁ : ℕ) : boolDigit d₀ d₁ true = d₁ := rfl

/-- Bound `boolDigit d₀ d₁ c < b` when `d₀ < d₁ < b`. -/
theorem boolDigit_lt {b d₀ d₁ : ℕ} (hd01 : d₀ < d₁) (hd1b : d₁ < b) (c : Bool) :
    boolDigit d₀ d₁ c < b := by cases c <;> simp [hd01.trans hd1b, hd1b]

/-- Injectivity of `boolDigit d₀ d₁` when `d₀ < d₁`. -/
theorem boolDigit_injective {d₀ d₁ : ℕ} (hd01 : d₀ < d₁) :
    Function.Injective (boolDigit d₀ d₁) := fun c₁ c₂ h ↦ by
  cases c₁ <;> cases c₂ <;> simp_all

/-- Base-`b` digit expansion `∑' k, d(ω k) / b^(k+1)` using digits `d₀` for `false` and `d₁` for
`true`. -/
noncomputable def digitSeq (b d₀ d₁ : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑' k : ℕ, ((if ω k then d₁ else d₀ : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)

/-- Definitional unfolding of `digitSeq`. -/
theorem digitSeq_def (b d₀ d₁ : ℕ) (ω : ℕ → Bool) :
    digitSeq b d₀ d₁ ω = ∑' k : ℕ, ((if ω k then d₁ else d₀ : ℕ) : ℝ) / (b : ℝ) ^ (k + 1) := rfl

/-- Equivalence between `digitSeq b d₀ d₁` and `digitSeqGen b (boolDigit d₀ d₁)`. -/
theorem digitSeq_eq_digitSeqGen (b d₀ d₁ : ℕ) (ω : ℕ → Bool) :
    digitSeq b d₀ d₁ ω = digitSeqGen b (boolDigit d₀ d₁) ω := by
  rw [digitSeq_def, digitSeqGen_def]
  exact tsum_congr fun k ↦ by cases ω k <;> simp

/-- Summability of the base-`b` digit series for `b ≥ 2` and `d₀ < d₁ < b`. -/
theorem summable_digitSeq {b d₀ d₁ : ℕ} (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b)
    (ω : ℕ → Bool) :
    Summable (fun k : ℕ ↦ ((if ω k then d₁ else d₀ : ℕ) : ℝ) / (b : ℝ) ^ (k + 1)) :=
  summable_digitSeqGen hb (boolDigit d₀ d₁) (boolDigit_lt hd01 hd1b) ω

/-- Nonnegativity of `digitSeq`. -/
theorem digitSeq_nonneg (b d₀ d₁ : ℕ) (ω : ℕ → Bool) : 0 ≤ digitSeq b d₀ d₁ ω :=
  digitSeqGen_nonneg b (boolDigit d₀ d₁) ω

/-- Upper bound `digitSeq b d₀ d₁ ω ≤ 1` when `2 ≤ b` and `d₀ < d₁ < b`. -/
theorem digitSeq_le_one {b d₀ d₁ : ℕ} (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b)
    (ω : ℕ → Bool) : digitSeq b d₀ d₁ ω ≤ 1 :=
  digitSeqGen_le_one hb (boolDigit d₀ d₁) (boolDigit_lt hd01 hd1b) ω

/-- Continuous coding map from `ℕ → Bool` into `I` given by base-`b` digits `d₀ < d₁ < b`. -/
noncomputable def digitMap (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b)
    (ω : ℕ → Bool) : I :=
  ⟨digitSeq b d₀ d₁ ω, digitSeq_nonneg b d₀ d₁ ω, digitSeq_le_one hb hd01 hd1b ω⟩

/-- Definitional unfolding of `digitMap`. -/
theorem digitMap_def (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b) :
    digitMap b d₀ d₁ hb hd01 hd1b = fun ω ↦
      ⟨digitSeq b d₀ d₁ ω, digitSeq_nonneg b d₀ d₁ ω, digitSeq_le_one hb hd01 hd1b ω⟩ := rfl

/-- Coercion of `digitMap` to `ℝ`. -/
@[simp, grind =]
theorem coe_digitMap (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b) (ω : ℕ → Bool) :
    (digitMap b d₀ d₁ hb hd01 hd1b ω : ℝ) = digitSeq b d₀ d₁ ω := rfl

/-- Identification of `digitMap b d₀ d₁` with `digitMapGen hb (boolDigit d₀ d₁)`. -/
theorem digitMap_eq_digitMapGen (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b) :
    digitMap b d₀ d₁ hb hd01 hd1b =
      digitMapGen hb (boolDigit d₀ d₁) (boolDigit_lt hd01 hd1b) := by ext ω; rfl

/-- `digitMap` is continuous with respect to the product topology on `ℕ → Bool`. -/
theorem continuous_digitMap (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b) :
    Continuous (digitMap b d₀ d₁ hb hd01 hd1b) := by
  rw [digitMap_eq_digitMapGen]
  exact continuous_digitMapGen hb (boolDigit d₀ d₁) (boolDigit_lt hd01 hd1b)

/-- `digitMap` is Borel measurable on `ℕ → Bool`. -/
theorem measurable_digitMap (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b) :
    Measurable (digitMap b d₀ d₁ hb hd01 hd1b) := by
  rw [digitMap_eq_digitMapGen]
  exact measurable_digitMapGen hb (boolDigit d₀ d₁) (boolDigit_lt hd01 hd1b)

/-- Pushforward of `bernoulliSeqMeasure w` along `digitMap b d₀ d₁`. -/
noncomputable def symbolicMeasure (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b)
    (w : I) : Measure I :=
  (bernoulliSeqMeasure w).map (digitMap b d₀ d₁ hb hd01 hd1b)

/-- Definitional unfolding of `symbolicMeasure`. -/
theorem symbolicMeasure_def (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b)
    (w : I) :
    symbolicMeasure b d₀ d₁ hb hd01 hd1b w =
      (bernoulliSeqMeasure w).map (digitMap b d₀ d₁ hb hd01 hd1b) := rfl

/-- The symbolic digit measure `symbolicMeasure b d₀ d₁ hb hd01 hd1b w` is a probability
measure on `I`. -/
instance instIsProbabilityMeasureSymbolicMeasure (b d₀ d₁ : ℕ) (hb : 2 ≤ b) (hd01 : d₀ < d₁)
    (hd1b : d₁ < b) (w : I) :
    IsProbabilityMeasure (symbolicMeasure b d₀ d₁ hb hd01 hd1b w) := by
  rw [symbolicMeasure_def]; infer_instance

/-- Measure of a singleton `{c}` under `bernoulliMeasure true false w`. -/
theorem bernoulliMeasure_singleton (w : I) (c : Bool) :
    ProbabilityTheory.bernoulliMeasure true false w {c} =
      if c then ENNReal.ofReal (w : ℝ) else ENNReal.ofReal (1 - w) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem w (MeasurableSet.singleton false)
      (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq]
  · simp only [↓reduceIte]
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem w (MeasurableSet.singleton true)
      (by simp) (by simp), ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private lemma bernoulliMeasure_singleton_le (w : I) (c : Bool) :
    ProbabilityTheory.bernoulliMeasure true false w {c} ≤
      ENNReal.ofReal (max (w : ℝ) (1 - w)) := by
  rw [bernoulliMeasure_singleton]
  cases c
  · exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- Fair Bernoulli probability of a singleton `{c}` equals `2⁻¹`. -/
theorem bernoulliMeasure_half_singleton (c : Bool) :
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ {c} = (2 : ℝ≥0∞)⁻¹ := by
  rw [bernoulliMeasure_singleton]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  · simp only [↓reduceIte]
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma max_sub_lt_one {w : ℝ} (hw : w ∈ Set.Ioo 0 1) : max w (1 - w) < 1 :=
  max_lt hw.2 (by linarith [hw.1])

/-- When `w ∈ (0, 1)`, `symbolicMeasure` has no atoms (`NullSingletonClass`). -/
theorem nullSingletonClass_symbolicMeasure {b d₀ d₁ : ℕ} (hb : 2 ≤ b) (hd01 : d₀ < d₁)
    (hd1b : d₁ < b) {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    NullSingletonClass (symbolicMeasure b d₀ d₁ hb hd01 hd1b w) := by
  rw [symbolicMeasure_def, digitMap_eq_digitMapGen, bernoulliSeqMeasure_def]
  exact nullSingletonClass_map_digitMapGen hb (boolDigit d₀ d₁) (boolDigit_injective hd01)
    (boolDigit_lt hd01 hd1b) (ProbabilityTheory.bernoulliMeasure true false w)
    (max_sub_lt_one hw) (bernoulliMeasure_singleton_le w)

/-- When `w ∈ (0, 1)`, `symbolicMeasure` satisfies the target ball radius property. -/
theorem hasBallRadiusProperty_symbolicMeasure {b d₀ d₁ : ℕ} (hb : 2 ≤ b) (hd01 : d₀ < d₁)
    (hd1b : d₁ < b) {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    HasBallRadiusProperty (symbolicMeasure b d₀ d₁ hb hd01 hd1b w) := by
  have _ := nullSingletonClass_symbolicMeasure hb hd01 hd1b hw
  exact NullSingletonClass.hasBallRadiusProperty

/-- The left shift `ω ↦ (fun k ↦ ω (k + 1))` preserves `bernoulliSeqMeasure w`. -/
theorem measurePreserving_shift_bernoulliSeqMeasure (w : I) :
    MeasurePreserving (fun (ω : ℕ → Bool) k ↦ ω (k + 1))
      (bernoulliSeqMeasure w) (bernoulliSeqMeasure w) :=
  ⟨Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1), by
    rw [bernoulliSeqMeasure_def]; exact Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective⟩

/-- For `w ∈ (0, 1)`, `betaMapI b` intertwines with the left shift `bernoulliSeqMeasure w`-a.e. -/
theorem betaMapI_digitMap_ae {b d₀ d₁ : ℕ} (hb : 2 ≤ b) (hd01 : d₀ < d₁) (hd1b : d₁ < b)
    {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    ∀ᵐ ω ∂(bernoulliSeqMeasure w),
      betaMapI b (digitMap b d₀ d₁ hb hd01 hd1b ω) =
        digitMap b d₀ d₁ hb hd01 hd1b (fun k ↦ ω (k + 1)) := by
  simp_rw [digitMap_eq_digitMapGen]
  exact betaMapI_digitMapGen_ae hb (boolDigit d₀ d₁) (boolDigit_injective hd01)
    (boolDigit_lt hd01 hd1b) (ProbabilityTheory.bernoulliMeasure true false w)
    (max_sub_lt_one hw) (bernoulliMeasure_singleton_le w)

/-- When `w ∈ (0, 1)`, `betaMapI b` preserves `symbolicMeasure b d₀ d₁ ... w`. -/
theorem measurePreserving_betaMapI_symbolicMeasure {b d₀ d₁ : ℕ} (hb : 2 ≤ b) (hd01 : d₀ < d₁)
    (hd1b : d₁ < b) {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    MeasurePreserving (betaMapI b)
      (symbolicMeasure b d₀ d₁ hb hd01 hd1b w) (symbolicMeasure b d₀ d₁ hb hd01 hd1b w) := by
  refine ⟨measurable_betaMapI b, ?_⟩
  have hφ := measurable_digitMap b d₀ d₁ hb hd01 hd1b
  have hshift := measurePreserving_shift_bernoulliSeqMeasure w
  rw [symbolicMeasure_def, Measure.map_map (measurable_betaMapI b) hφ, Function.comp_def,
    Measure.map_congr (betaMapI_digitMap_ae hb hd01 hd1b hw)]
  change Measure.map (digitMap b d₀ d₁ hb hd01 hd1b ∘ fun ω k ↦ ω (k + 1))
    (bernoulliSeqMeasure w) = (bernoulliSeqMeasure w).map (digitMap b d₀ d₁ hb hd01 hd1b)
  rw [← Measure.map_map hφ hshift.measurable, hshift.map_eq]

/-- Exponential `L¹`-vs-`BV` correlation decay for `symbolicMeasure` under `betaMapI b`, with rate
`2 * (max w (1 - w)) ^ n`. -/
theorem hasL1BVCorrelationDecay_symbolicMeasure {b d₀ d₁ : ℕ} (hb : 2 ≤ b) (hd01 : d₀ < d₁)
    (hd1b : d₁ < b) {w : I} (hw : (w : ℝ) ∈ Set.Ioo 0 1) :
    HasL1BVCorrelationDecay (symbolicMeasure b d₀ d₁ hb hd01 hd1b w) (betaMapI b)
      (fun n ↦ 2 * (max (w : ℝ) (1 - w)) ^ n) := by
  rw [symbolicMeasure_def, digitMap_eq_digitMapGen, bernoulliSeqMeasure_def]
  exact hasL1BVCorrelationDecay_digitMapGen hb (boolDigit d₀ d₁) (boolDigit_injective hd01)
    (boolDigit_lt hd01 hd1b) (ProbabilityTheory.bernoulliMeasure true false w)
    (le_max_of_le_left w.2.1) (max_sub_lt_one hw) (bernoulliMeasure_singleton_le w)

end SymbolicBernoulli

end Papers.arxiv_2301_04736
