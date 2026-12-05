module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kanstantsin Pashkovich, Alice Sayutina, "Single Sample Prophet Inequality for Uniform Matroids of
Rank 2", arXiv:2306.17716 (v1), https://arxiv.org/abs/2306.17716v1. Original paper copyright (c)
2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2306_17716.Algorithm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Point Single-Sample Prophet Inequality Model (Section 1.3)

This module formalizes the two-point single-sample prophet inequality model from Section 1.3:
independent coin flips selecting `(s_i, r_i) ∈ {(y_i, z_i), (z_i, y_i)}` with probability `1 / 2`
each, the strictly descending ordering `w_1 > ... > w_{2n}` of all `2n` values, the `Y`/`Z` and
`S`/`R` element classifications, the first two `Z`-element indices `j^*` and `k^*` together with
their paired `Y`-element indices `j^y` and `k^y`, and the master cylinder-counting probability
formula for prefix `S`-element subsets.

## Main declarations

* `Papers.arxiv_2306_17716.twoPointSample`, `Papers.arxiv_2306_17716.twoPointRealization`:
  sample and
  realization tuples indexed by coin-flip configurations `b : Fin n → Bool`.
* `Papers.arxiv_2306_17716.twoPointMeasure`, `Papers.arxiv_2306_17716.map_uniformOn_twoPoint`:
  single-item
  joint distribution placing mass `1 / 2` on `(y i, z i)` and `1 / 2` on `(z i, y i)`, and its
  product representation as the pushforward of `uniformOn Set.univ`.
* `Papers.arxiv_2306_17716.twoPointDescOrder`, `Papers.arxiv_2306_17716.twoPointWeightSeq`:
  descending ordering
  `w_1 > ... > w_{2n}` of all `2n` values `{y_i, z_i}`.
* `Papers.arxiv_2306_17716.twoPointItemOf`, `Papers.arxiv_2306_17716.twoPointIsY`,
  `Papers.arxiv_2306_17716.twoPointIsZ`, `Papers.arxiv_2306_17716.twoPointYPos`,
  `Papers.arxiv_2306_17716.twoPointZPos`, `Papers.arxiv_2306_17716.twoPointIsS`,
`Papers.arxiv_2306_17716.twoPointIsR`: `Y`/`Z` and `S`/`R` element classifications and pairing
  maps.
* `Papers.arxiv_2306_17716.twoPointFirstZ`, `Papers.arxiv_2306_17716.twoPointSecondZ`,
`Papers.arxiv_2306_17716.twoPointFirstZY`, `Papers.arxiv_2306_17716.twoPointSecondZY`: indices
  `j^*`, `k^*`,
  `j^y`, and `k^y` of the first two `Z`-elements and their paired `Y`-elements.
* `Papers.arxiv_2306_17716.uniformOn_twoPoint_prefix_family`: exact cylinder-counting probability
  formula
  for prefix `S`-element configurations under `uniformOn Set.univ`.

## Source correspondence

All labels below refer to `version3.tex` (`arXiv:2306.17716v1`):

* Section 1.3 ("Model", lines 82–100): `Papers.arxiv_2306_17716.twoPointSample`,
  `Papers.arxiv_2306_17716.twoPointRealization`, `Papers.arxiv_2306_17716.twoPointMeasure`,
  `Papers.arxiv_2306_17716.twoPointDescOrder`, `Papers.arxiv_2306_17716.twoPointWeightSeq`,
  `Papers.arxiv_2306_17716.twoPointFirstZ`, `Papers.arxiv_2306_17716.twoPointSecondZ`,
  `Papers.arxiv_2306_17716.twoPointFirstZY`, and `Papers.arxiv_2306_17716.twoPointSecondZY`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2306_17716

open ProbabilityTheory

/-! ### 1. Two-point sample/realization model and product measure -/

/-- Sample tuple in the two-point model for coin-flip configuration `b : Fin n → Bool`: item `i`
has sample `y i` when `b i = true` and `z i` when `b i = false`. -/
def twoPointSample {α : Type*} {n : ℕ} (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) : α :=
  if b i then y i else z i

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointSample`. -/
theorem twoPointSample_def {α : Type*} {n : ℕ} (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) :
    twoPointSample y z b i = if b i then y i else z i := rfl

/-- Realization tuple in the two-point model for coin-flip configuration `b : Fin n → Bool`: item
`i` has realization `z i` when `b i = true` and `y i` when `b i = false`. -/
def twoPointRealization {α : Type*} {n : ℕ} (y z : Fin n → α) (b : Fin n → Bool)
    (i : Fin n) : α :=
  if b i then z i else y i

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointRealization`. -/
theorem twoPointRealization_def {α : Type*} {n : ℕ} (y z : Fin n → α) (b : Fin n → Bool)
    (i : Fin n) :
    twoPointRealization y z b i = if b i then z i else y i := rfl

/-- Joint distribution on `α × α` for item `i` in the two-point model, placing probability `1 / 2`
on `(y i, z i)` and probability `1 / 2` on `(z i, y i)`. -/
noncomputable def twoPointMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) : MeasureTheory.Measure (α × α) :=
  (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (y i, z i) +
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (z i, y i)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointMeasure`. -/
theorem twoPointMeasure_def {α : Type*} [MeasurableSpace α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointMeasure y z i =
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (y i, z i) +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (z i, y i) := rfl

instance instIsProbabilityMeasureTwoPointMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    MeasureTheory.IsProbabilityMeasure (twoPointMeasure y z i) := by
  refine ⟨?_⟩
  rw [twoPointMeasure_def, add_apply, smul_apply, smul_apply,
    MeasureTheory.measure_univ, MeasureTheory.measure_univ, smul_eq_mul, mul_one]
  simpa using ENNReal.inv_two_add_inv_two

/-- Evaluating `uniformOn (Set.univ : Set (Fin n → Bool))` on any subset `E` equals
`(E.card : ℝ) / (2 : ℝ) ^ n`. -/
theorem uniformOn_bool_real {n : ℕ} (E : Set (Fin n → Bool)) [DecidablePred (· ∈ E)] :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real E =
      ((Finset.univ.filter (fun b : Fin n → Bool ↦ b ∈ E)).card : ℝ) / (2 : ℝ) ^ n := by
  let F : Finset (Fin n → Bool) := Finset.univ.filter (fun b ↦ b ∈ E)
  have hE : (uniformOn (Set.univ : Set (Fin n → Bool))) E =
      (uniformOn (Set.univ : Set (Fin n → Bool))) (F : Set (Fin n → Bool)) := by
    congr 1; ext b; simp [F]
  have hu := uniformOn_apply_finset (s := (Finset.univ : Finset (Fin n → Bool))) (t := F)
  rw [Finset.coe_univ, Finset.univ_inter] at hu
  have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  rw [MeasureTheory.measureReal_def, hE, hu, huniv, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- Expectation of any function `f : (Fin n → Bool) → ℝ` under `uniformOn Set.univ`. -/
theorem integral_uniformOn_bool {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    ∫ b, f b ∂(uniformOn (Set.univ : Set (Fin n → Bool))) =
      ((2 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Bool, f b := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  have hsing : ∀ b : Fin n → Bool,
      (uniformOn (Set.univ : Set (Fin n → Bool))).real {b} = ((2 : ℝ) ^ n)⁻¹ := by
    intro b
    have hu := uniformOn_apply_finset (s := (Finset.univ : Finset (Fin n → Bool))) (t := {b})
    rw [Finset.coe_univ, Finset.univ_inter, Finset.coe_singleton] at hu
    have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
    rw [MeasureTheory.measureReal_def, hu, huniv, Finset.card_singleton, ENNReal.toReal_div,
      ENNReal.toReal_natCast, Nat.cast_one, ENNReal.toReal_natCast, Nat.cast_pow,
      Nat.cast_ofNat, one_div]
  simp_rw [hsing, smul_eq_mul, ← Finset.mul_sum]

private lemma uniformOn_bool_single_eval {α : Type*} [MeasurableSpace α]
    (a b : α) {s : Set α} (hs : MeasurableSet s) :
    MeasureTheory.Measure.map (fun b₀ : Bool ↦ if b₀ then a else b)
      (uniformOn (Set.univ : Set Bool)) s =
      ((1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac a +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac b) s := by
  classical
  have hmeas : Measurable (fun b₀ : Bool ↦ if b₀ then a else b) :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  rw [MeasureTheory.Measure.map_apply hmeas hs, add_apply, smul_apply, smul_apply,
    MeasureTheory.Measure.dirac_apply' _ hs, MeasureTheory.Measure.dirac_apply' _ hs]
  let F : Finset Bool := Finset.univ.filter (fun b₀ : Bool ↦ (if b₀ then a else b) ∈ s)
  have hset : ((fun b₀ : Bool ↦ if b₀ then a else b) ⁻¹' s) = (F : Set Bool) := by
    ext b₀; simp [F]
  have hu : uniformOn (Set.univ : Set Bool) (F : Set Bool) = (F.card : ℝ≥0∞) / 2 := by
    have h1 := uniformOn_apply_finset (s := (Finset.univ : Finset Bool)) (t := F)
    rw [Finset.coe_univ, Finset.univ_inter] at h1
    have hcard : (Finset.univ : Finset Bool).card = 2 := by decide
    rw [h1, hcard]
    norm_num
  rw [hset, hu]
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have hF : F = {true, false} := by
      ext b₀; cases b₀ <;> simp [F, ha, hb]
    rw [hF, Finset.card_pair (by decide), Set.indicator_of_mem ha, Set.indicator_of_mem hb]
    simp [ENNReal.div_self (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num),
      ENNReal.inv_two_add_inv_two]
  · have hF : F = {true} := by
      ext b₀; cases b₀ <;> simp [F, ha, hb]
    rw [hF, Finset.card_singleton, Set.indicator_of_mem ha, Set.indicator_of_notMem hb]
    simp [div_eq_mul_inv]
  · have hF : F = {false} := by
      ext b₀; cases b₀ <;> simp [F, ha, hb]
    rw [hF, Finset.card_singleton, Set.indicator_of_notMem ha, Set.indicator_of_mem hb]
    simp [div_eq_mul_inv]
  · have hF : F = ∅ := by
      ext b₀; cases b₀ <;> simp [F, ha, hb]
    rw [hF, Finset.card_empty, Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]
    simp

/-- Pushing forward `uniformOn (Set.univ : Set (Fin n → Bool))` along
`b ↦ fun i ↦ (twoPointSample y z b i, twoPointRealization y z b i)` yields the product measure
`MeasureTheory.Measure.pi (twoPointMeasure y z)`. -/
theorem map_uniformOn_twoPoint {α : Type*} [MeasurableSpace α]
    {n : ℕ} (y z : Fin n → α) :
    MeasureTheory.Measure.map
        (fun b : Fin n → Bool ↦ fun i : Fin n ↦
          (twoPointSample y z b i, twoPointRealization y z b i))
        (uniformOn (Set.univ : Set (Fin n → Bool))) =
      MeasureTheory.Measure.pi (twoPointMeasure y z) := by
  have huniv_pi : (Set.univ : Set (Fin n → Bool)) =
      Set.univ.pi (fun _ : Fin n ↦ (Set.univ : Set Bool)) := by
    ext b; simp
  let f : Fin n → Bool → α × α := fun i b₀ ↦ if b₀ then (y i, z i) else (z i, y i)
  have hmeas_elem : ∀ i : Fin n, Measurable (f i) := fun i ↦
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hpi : (fun b : Fin n → Bool ↦ fun i : Fin n ↦
      (twoPointSample y z b i, twoPointRealization y z b i)) =
      fun b i ↦ f i (b i) := by
    funext b i
    rw [twoPointSample_def, twoPointRealization_def]
    cases b i <;> rfl
  rw [hpi, huniv_pi, uniformOn_pi,
    MeasureTheory.Measure.pi_map_pi (f := f) (fun i ↦ (hmeas_elem i).aemeasurable)]
  congr 1
  funext i
  refine MeasureTheory.Measure.ext fun s hs ↦ ?_
  rw [twoPointMeasure_def]
  exact uniformOn_bool_single_eval (y i, z i) (z i, y i) hs

/-! ### 2. Descending order `w_1 > ... > w_{2n}` and `Y`/`Z`/`S`/`R` classification -/

/-- Auxiliary equivalence identifying `Fin (2 * n)` with `Fin n ⊕ Fin n`. -/
def twoPointSumEquiv (n : ℕ) : Fin (2 * n) ≃ (Fin n ⊕ Fin n) :=
  (finCongr (two_mul n)).trans finSumFinEquiv.symm

/-- Bijection `Fin (2 * n) ≃ Fin n ⊕ Fin n` sorting all `2n` values `{y_i, z_i}` in strictly
descending order (`Sum.inl i` represents `y i` and `Sum.inr i` represents `z i`). -/
noncomputable def twoPointDescOrder {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) : Fin (2 * n) ≃ (Fin n ⊕ Fin n) :=
  (Tuple.sortDesc (Sum.elim y z ∘ twoPointSumEquiv n)).trans (twoPointSumEquiv n)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointDescOrder`. -/
theorem twoPointDescOrder_def {α : Type*} [LinearOrder α] {n : ℕ} (y z : Fin n → α) :
    twoPointDescOrder y z =
      (Tuple.sortDesc (Sum.elim y z ∘ twoPointSumEquiv n)).trans (twoPointSumEquiv n) := rfl

/-- The descending value sequence `w_j` (`0`-indexed by `j : Fin (2 * n)`). -/
noncomputable def twoPointWeightSeq {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) : α :=
  Sum.elim y z (twoPointDescOrder y z j)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointWeightSeq`. -/
theorem twoPointWeightSeq_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) :
    twoPointWeightSeq y z j = Sum.elim y z (twoPointDescOrder y z j) := rfl

/-- When all `2n` values `y_i, z_i` are distinct, the sorted sequence `twoPointWeightSeq y z` is
strictly decreasing (`w_1 > w_2 > ... > w_{2n}`). -/
theorem twoPointWeightSeq_strictAnti {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z)) :
    StrictAnti (twoPointWeightSeq y z) := by
  let f : Fin (2 * n) → α := Sum.elim y z ∘ twoPointSumEquiv n
  have hf_inj : Function.Injective f := hinj.comp (twoPointSumEquiv n).injective
  have hanti : Antitone (f ∘ Tuple.sortDesc f) := Tuple.antitone_sortDesc f
  have hstrict : StrictAnti (f ∘ Tuple.sortDesc f) :=
    hanti.strictAnti_of_injective (hf_inj.comp (Tuple.sortDesc f).injective)
  intro a b hab
  rw [twoPointWeightSeq_def, twoPointWeightSeq_def, twoPointDescOrder_def]
  exact hstrict hab

/-- Strict order-reversing equivalence for `twoPointWeightSeq` under distinctness. -/
theorem twoPointWeightSeq_lt_iff_gt {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (a b : Fin (2 * n)) :
    twoPointWeightSeq y z a < twoPointWeightSeq y z b ↔ b < a := by
  have hanti := twoPointWeightSeq_strictAnti hinj
  constructor
  · intro h
    rcases lt_trichotomy b a with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · exact absurd (hanti hgt) (not_lt.mpr h.le)
  · intro h
    exact hanti h

/-- The underlying item index `i : Fin n` corresponding to element `j : Fin (2 * n)`. -/
noncomputable def twoPointItemOf {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) : Fin n :=
  Sum.elim id id (twoPointDescOrder y z j)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointItemOf`. -/
theorem twoPointItemOf_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) :
    twoPointItemOf y z j = Sum.elim id id (twoPointDescOrder y z j) := rfl

/-- Predicate testing whether element `j : Fin (2 * n)` is a `Y`-element (`w_j = y_i`). -/
noncomputable def twoPointIsY {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) : Bool :=
  (twoPointDescOrder y z j).isLeft

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointIsY`. -/
theorem twoPointIsY_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) :
    twoPointIsY y z j = (twoPointDescOrder y z j).isLeft := rfl

/-- Predicate testing whether element `j : Fin (2 * n)` is a `Z`-element (`w_j = z_i`). -/
noncomputable def twoPointIsZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) : Bool :=
  (twoPointDescOrder y z j).isRight

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointIsZ`. -/
theorem twoPointIsZ_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) :
    twoPointIsZ y z j = (twoPointDescOrder y z j).isRight := rfl

/-- Position in `Fin (2 * n)` of the `Y`-element `y i` for item `i : Fin n`. -/
noncomputable def twoPointYPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) : Fin (2 * n) :=
  (twoPointDescOrder y z).symm (Sum.inl i)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointYPos`. -/
theorem twoPointYPos_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointYPos y z i = (twoPointDescOrder y z).symm (Sum.inl i) := rfl

/-- Position in `Fin (2 * n)` of the `Z`-element `z i` for item `i : Fin n`. -/
noncomputable def twoPointZPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) : Fin (2 * n) :=
  (twoPointDescOrder y z).symm (Sum.inr i)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointZPos`. -/
theorem twoPointZPos_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointZPos y z i = (twoPointDescOrder y z).symm (Sum.inr i) := rfl

@[simp]
theorem twoPointIsZ_eq_not_isY {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (j : Fin (2 * n)) :
    twoPointIsZ y z j = !twoPointIsY y z j := by
  rw [twoPointIsZ_def, twoPointIsY_def]
  cases twoPointDescOrder y z j <;> rfl

@[simp]
theorem twoPointItemOf_yPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointItemOf y z (twoPointYPos y z i) = i := by
  simp [twoPointItemOf_def, twoPointYPos_def]

@[simp]
theorem twoPointItemOf_zPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointItemOf y z (twoPointZPos y z i) = i := by
  simp [twoPointItemOf_def, twoPointZPos_def]

@[simp]
theorem twoPointIsY_yPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointIsY y z (twoPointYPos y z i) = true := by
  rw [twoPointIsY_def, twoPointYPos_def, Equiv.apply_symm_apply]
  rfl

theorem twoPointIsZ_zPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointIsZ y z (twoPointZPos y z i) = true := by
  rw [twoPointIsZ_def, twoPointZPos_def, Equiv.apply_symm_apply]
  rfl

@[simp]
theorem twoPointIsY_zPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointIsY y z (twoPointZPos y z i) = false := by
  rw [twoPointIsY_def, twoPointZPos_def, Equiv.apply_symm_apply]
  rfl

theorem twoPointIsZ_yPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointIsZ y z (twoPointYPos y z i) = false := by
  rw [twoPointIsZ_def, twoPointYPos_def, Equiv.apply_symm_apply]
  rfl

@[simp]
theorem twoPointWeightSeq_yPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointWeightSeq y z (twoPointYPos y z i) = y i := by
  simp [twoPointWeightSeq_def, twoPointYPos_def]

@[simp]
theorem twoPointWeightSeq_zPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (i : Fin n) :
    twoPointWeightSeq y z (twoPointZPos y z i) = z i := by
  simp [twoPointWeightSeq_def, twoPointZPos_def]

theorem twoPointYPos_eq_of_isY {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} {j : Fin (2 * n)} (h : twoPointIsY y z j = true) :
    twoPointYPos y z (twoPointItemOf y z j) = j := by
  rw [twoPointIsY_def] at h
  rw [twoPointYPos_def, twoPointItemOf_def]
  cases hd : twoPointDescOrder y z j with
  | inl i =>
    have h1 : (twoPointDescOrder y z).symm (Sum.inl i) = j :=
      (twoPointDescOrder y z).symm_apply_eq.mpr hd.symm
    simpa using h1
  | inr i =>
    simp [hd] at h

theorem twoPointZPos_eq_of_isZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} {j : Fin (2 * n)} (h : twoPointIsZ y z j = true) :
    twoPointZPos y z (twoPointItemOf y z j) = j := by
  rw [twoPointIsZ_def] at h
  rw [twoPointZPos_def, twoPointItemOf_def]
  cases hd : twoPointDescOrder y z j with
  | inl i =>
    simp [hd] at h
  | inr i =>
    have h1 : (twoPointDescOrder y z).symm (Sum.inr i) = j :=
      (twoPointDescOrder y z).symm_apply_eq.mpr hd.symm
    simpa using h1

theorem twoPointYPos_lt_zPos {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (i : Fin n) :
    twoPointYPos y z i < twoPointZPos y z i := by
  have hw := twoPointWeightSeq_strictAnti hinj
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hsum : (Sum.inr i : Fin n ⊕ Fin n) = Sum.inl i := by
      have := congrArg (twoPointDescOrder y z) heq
      simp [twoPointYPos_def, twoPointZPos_def] at this
    cases hsum
  · have hltw := hw hlt
    simp only [twoPointWeightSeq_zPos, twoPointWeightSeq_yPos] at hltw
    exact not_lt.mpr (hyz i).le hltw

/-- Predicate testing whether element `j : Fin (2 * n)` is an `S`-element under `b`. -/
noncomputable def twoPointIsS {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (j : Fin (2 * n)) : Bool :=
  if twoPointIsY y z j then b (twoPointItemOf y z j) else !b (twoPointItemOf y z j)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointIsS`. -/
theorem twoPointIsS_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (j : Fin (2 * n)) :
    twoPointIsS y z b j =
      if twoPointIsY y z j then b (twoPointItemOf y z j) else !b (twoPointItemOf y z j) := rfl

/-- Predicate testing whether element `j : Fin (2 * n)` is an `R`-element under `b`. -/
noncomputable def twoPointIsR {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (j : Fin (2 * n)) : Bool :=
  !twoPointIsS y z b j

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointIsR`. -/
theorem twoPointIsR_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (j : Fin (2 * n)) :
    twoPointIsR y z b j = !twoPointIsS y z b j := rfl

@[simp]
theorem twoPointIsS_yPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) :
    twoPointIsS y z b (twoPointYPos y z i) = b i := by
  simp [twoPointIsS_def]

@[simp]
theorem twoPointIsS_zPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) :
    twoPointIsS y z b (twoPointZPos y z i) = !b i := by
  simp [twoPointIsS_def]

@[simp]
theorem twoPointIsR_yPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) :
    twoPointIsR y z b (twoPointYPos y z i) = !b i := by
  simp [twoPointIsR_def]

@[simp]
theorem twoPointIsR_zPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) :
    twoPointIsR y z b (twoPointZPos y z i) = b i := by
  simp [twoPointIsR_def]

/-- Position in `Fin (2 * n)` of the sample value `twoPointSample y z b i` for item `i`. -/
noncomputable def twoPointSamplePos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) : Fin (2 * n) :=
  if b i then twoPointYPos y z i else twoPointZPos y z i

/-- Position in `Fin (2 * n)` of the realization value `twoPointRealization y z b i`
for item `i`. -/
noncomputable def twoPointRealPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) : Fin (2 * n) :=
  if b i then twoPointZPos y z i else twoPointYPos y z i

theorem twoPointSample_eq_weightSeq_samplePos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) :
    twoPointSample y z b i = twoPointWeightSeq y z (twoPointSamplePos y z b i) := by
  rw [twoPointSample_def, twoPointSamplePos]
  cases b i <;> simp

theorem twoPointRealization_eq_weightSeq_realPos {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (i : Fin n) :
    twoPointRealization y z b i = twoPointWeightSeq y z (twoPointRealPos y z b i) := by
  rw [twoPointRealization_def, twoPointRealPos]
  cases b i <;> simp

theorem twoPointSamplePos_injective {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) :
    Function.Injective (twoPointSamplePos y z b) := by
  intro i₁ i₂ h
  have hitem := congrArg (twoPointItemOf y z) h
  dsimp only [twoPointSamplePos] at hitem
  cases h1 : b i₁ <;> cases h2 : b i₂ <;>
    rw [h1, h2] at hitem <;>
    simpa only [ite_true, Bool.false_eq_true, ite_false,
      twoPointItemOf_yPos, twoPointItemOf_zPos] using hitem

theorem twoPointRealPos_injective {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) :
    Function.Injective (twoPointRealPos y z b) := by
  intro i₁ i₂ h
  have hitem := congrArg (twoPointItemOf y z) h
  dsimp only [twoPointRealPos] at hitem
  cases h1 : b i₁ <;> cases h2 : b i₂ <;>
    rw [h1, h2] at hitem <;>
    simpa only [ite_true, Bool.false_eq_true, ite_false,
      twoPointItemOf_yPos, twoPointItemOf_zPos] using hitem

theorem twoPointSample_injective {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z)) (b : Fin n → Bool) :
    Function.Injective (twoPointSample y z b) := by
  intro i₁ i₂ h
  rw [twoPointSample_eq_weightSeq_samplePos, twoPointSample_eq_weightSeq_samplePos] at h
  exact twoPointSamplePos_injective y z b ((twoPointWeightSeq_strictAnti hinj).injective h)

theorem twoPointRealization_injective {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z)) (b : Fin n → Bool) :
    Function.Injective (twoPointRealization y z b) := by
  intro i₁ i₂ h
  rw [twoPointRealization_eq_weightSeq_realPos, twoPointRealization_eq_weightSeq_realPos] at h
  exact twoPointRealPos_injective y z b ((twoPointWeightSeq_strictAnti hinj).injective h)

theorem exists_sample_eq_weightSeq_iff {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (b : Fin n → Bool) (t : Fin (2 * n)) :
    (∃ i : Fin n, twoPointSample y z b i = twoPointWeightSeq y z t) ↔
      twoPointIsS y z b t = true := by
  constructor
  · rintro ⟨i, hi⟩
    rw [twoPointSample_eq_weightSeq_samplePos] at hi
    have hpos : twoPointSamplePos y z b i = t := (twoPointWeightSeq_strictAnti hinj).injective hi
    subst hpos
    dsimp only [twoPointSamplePos]
    cases hb : b i <;> simp [hb]
  · intro hs
    refine ⟨twoPointItemOf y z t, ?_⟩
    rw [twoPointSample_eq_weightSeq_samplePos]
    congr 1
    dsimp only [twoPointSamplePos]
    by_cases hy : twoPointIsY y z t = true
    · have hb : b (twoPointItemOf y z t) = true := by
        simpa [twoPointIsS_def, hy] using hs
      simp [hb, twoPointYPos_eq_of_isY hy]
    · have hz : twoPointIsZ y z t = true := by
        rw [twoPointIsZ_eq_not_isY]
        cases h' : twoPointIsY y z t <;> simp_all
      have hb : b (twoPointItemOf y z t) = false := by
        have hyf : twoPointIsY y z t = false := Bool.eq_false_iff.mpr hy
        simpa [twoPointIsS_def, hyf] using hs
      simp [hb, twoPointZPos_eq_of_isZ hz]

theorem exists_real_eq_weightSeq_iff {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (b : Fin n → Bool) (j : Fin (2 * n)) :
    (∃ i : Fin n, twoPointRealization y z b i = twoPointWeightSeq y z j) ↔
      twoPointIsR y z b j = true := by
  constructor
  · rintro ⟨i, hi⟩
    rw [twoPointRealization_eq_weightSeq_realPos] at hi
    have hpos : twoPointRealPos y z b i = j := (twoPointWeightSeq_strictAnti hinj).injective hi
    subst hpos
    dsimp only [twoPointRealPos]
    cases hb : b i <;> simp [hb]
  · intro hr
    refine ⟨twoPointItemOf y z j, ?_⟩
    rw [twoPointRealization_eq_weightSeq_realPos]
    congr 1
    dsimp only [twoPointRealPos]
    by_cases hy : twoPointIsY y z j = true
    · have hb : b (twoPointItemOf y z j) = false := by
        simpa [twoPointIsR_def, twoPointIsS_def, hy] using hr
      simp [hb, twoPointYPos_eq_of_isY hy]
    · have hz : twoPointIsZ y z j = true := by
        rw [twoPointIsZ_eq_not_isY]
        cases h' : twoPointIsY y z j <;> simp_all
      have hb : b (twoPointItemOf y z j) = true := by
        have hyf : twoPointIsY y z j = false := Bool.eq_false_iff.mpr hy
        simpa [twoPointIsR_def, twoPointIsS_def, hyf] using hr
      simp [hb, twoPointZPos_eq_of_isZ hz]

theorem real_eq_weightSeq_iff {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (b : Fin n → Bool) (i : Fin n) (j : Fin (2 * n)) :
    twoPointRealization y z b i = twoPointWeightSeq y z j ↔
      twoPointIsR y z b j = true ∧ twoPointItemOf y z j = i := by
  constructor
  · intro h
    have hr : twoPointIsR y z b j = true :=
      (exists_real_eq_weightSeq_iff hinj b j).mp ⟨i, h⟩
    rw [twoPointRealization_eq_weightSeq_realPos] at h
    have hpos := (twoPointWeightSeq_strictAnti hinj).injective h
    have hitem : twoPointItemOf y z j = i := by
      rw [← hpos]
      dsimp only [twoPointRealPos]
      cases b i <;> simp
    exact ⟨hr, hitem⟩
  · rintro ⟨hr, rfl⟩
    obtain ⟨i', hi'⟩ := (exists_real_eq_weightSeq_iff hinj b j).mpr hr
    have hpos := (twoPointWeightSeq_strictAnti hinj).injective
      ((twoPointRealization_eq_weightSeq_realPos y z b i').symm.trans hi')
    have hitem : twoPointItemOf y z j = i' := by
      rw [← hpos]
      dsimp only [twoPointRealPos]
      cases b i' <;> simp
    rwa [hitem]

theorem card_sample_gt_weightSeq {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (b : Fin n → Bool) (t : Fin (2 * n)) :
    #{i : Fin n | twoPointWeightSeq y z t < twoPointSample y z b i} =
      #{u : Fin (2 * n) | u < t ∧ twoPointIsS y z b u = true} := by
  refine Finset.card_bij (fun i _ ↦ twoPointSamplePos y z b i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [twoPointSample_eq_weightSeq_samplePos] at hi
    refine ⟨(twoPointWeightSeq_lt_iff_gt hinj _ _).mp hi, ?_⟩
    dsimp only [twoPointSamplePos]
    cases hb : b i <;> simp [hb]
  · intro i₁ _ i₂ _ h
    exact twoPointSamplePos_injective y z b h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨i, hi⟩ := (exists_sample_eq_weightSeq_iff hinj b u).mpr hu.2
    have hpos : twoPointSamplePos y z b i = u :=
      (twoPointWeightSeq_strictAnti hinj).injective
        ((twoPointSample_eq_weightSeq_samplePos y z b i).symm.trans hi)
    refine ⟨i, ?_, hpos⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      twoPointSample_eq_weightSeq_samplePos, hpos]
    exact twoPointWeightSeq_strictAnti hinj hu.1

theorem card_real_gt_weightSeq {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (b : Fin n → Bool) (j : Fin (2 * n)) :
    #{i : Fin n | twoPointWeightSeq y z j < twoPointRealization y z b i} =
      #{u : Fin (2 * n) | u < j ∧ twoPointIsR y z b u = true} := by
  refine Finset.card_bij (fun i _ ↦ twoPointRealPos y z b i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [twoPointRealization_eq_weightSeq_realPos] at hi
    refine ⟨(twoPointWeightSeq_lt_iff_gt hinj _ _).mp hi, ?_⟩
    dsimp only [twoPointRealPos]
    cases hb : b i <;> simp [hb]
  · intro i₁ _ i₂ _ h
    exact twoPointRealPos_injective y z b h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨i, hi⟩ := (exists_real_eq_weightSeq_iff hinj b u).mpr hu.2
    have hpos : twoPointRealPos y z b i = u :=
      (twoPointWeightSeq_strictAnti hinj).injective
        ((twoPointRealization_eq_weightSeq_realPos y z b i).symm.trans hi)
    refine ⟨i, ?_, hpos⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      twoPointRealization_eq_weightSeq_realPos, hpos]
    exact twoPointWeightSeq_strictAnti hinj hu.1

theorem card_real_between_weightSeq {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (b : Fin n → Bool) (j t : Fin (2 * n)) :
    #{i : Fin n | twoPointWeightSeq y z t < twoPointRealization y z b i ∧
        twoPointRealization y z b i < twoPointWeightSeq y z j} =
      #{u : Fin (2 * n) | j < u ∧ u < t ∧ twoPointIsR y z b u = true} := by
  refine Finset.card_bij (fun i _ ↦ twoPointRealPos y z b i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [twoPointRealization_eq_weightSeq_realPos] at hi
    refine ⟨(twoPointWeightSeq_lt_iff_gt hinj _ _).mp hi.2,
      (twoPointWeightSeq_lt_iff_gt hinj _ _).mp hi.1, ?_⟩
    dsimp only [twoPointRealPos]
    cases hb : b i <;> simp [hb]
  · intro i₁ _ i₂ _ h
    exact twoPointRealPos_injective y z b h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨i, hi⟩ := (exists_real_eq_weightSeq_iff hinj b u).mpr hu.2.2
    have hpos : twoPointRealPos y z b i = u :=
      (twoPointWeightSeq_strictAnti hinj).injective
        ((twoPointRealization_eq_weightSeq_realPos y z b i).symm.trans hi)
    refine ⟨i, ?_, hpos⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      twoPointRealization_eq_weightSeq_realPos, hpos]
    exact ⟨twoPointWeightSeq_strictAnti hinj hu.2.1, twoPointWeightSeq_strictAnti hinj hu.1⟩

/-- Expressing the sum of `weight (r i)` over any selection `I : Finset (Fin n)` as a sum over
all `2n` elements `j : Fin (2 * n)`. -/
theorem sum_selection_eq_sum_elements {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hinj : Function.Injective (Sum.elim y z))
    (weight : α → ℝ) (b : Fin n → Bool) (I : Finset (Fin n)) :
    ∑ i ∈ I, weight (twoPointRealization y z b i) =
      ∑ j : Fin (2 * n),
        (if twoPointIsR y z b j = true ∧ twoPointItemOf y z j ∈ I then (1 : ℝ) else 0) *
          weight (twoPointWeightSeq y z j) := by
  have hbij : ∑ i ∈ I, weight (twoPointRealization y z b i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * n) ↦
        twoPointIsR y z b j = true ∧ twoPointItemOf y z j ∈ I),
        weight (twoPointWeightSeq y z j) := by
    refine Finset.sum_bij (fun i _ ↦ twoPointRealPos y z b i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos : twoPointItemOf y z (twoPointRealPos y z b i) = i := by
        dsimp only [twoPointRealPos]
        cases b i <;> simp
      have hr : twoPointIsR y z b (twoPointRealPos y z b i) = true := by
        dsimp only [twoPointRealPos]
        cases hb : b i <;> simp [hb]
      exact ⟨hr, hpos.symm ▸ hi⟩
    · intro i₁ _ i₂ _ h
      exact twoPointRealPos_injective y z b h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hi⟩ := (exists_real_eq_weightSeq_iff hinj b j).mpr hj.1
      have hpos : twoPointRealPos y z b i = j :=
        (twoPointWeightSeq_strictAnti hinj).injective
          ((twoPointRealization_eq_weightSeq_realPos y z b i).symm.trans hi)
      have hitem : twoPointItemOf y z j = i := by
        rw [← hpos]
        dsimp only [twoPointRealPos]
        cases b i <;> simp
      refine ⟨i, hitem ▸ hj.2, hpos⟩
    · intro i _
      rw [twoPointRealization_eq_weightSeq_realPos]
  rw [hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-! ### 3. First two `Z`-elements `j^*`, `k^*` and their paired `Y`-elements `j^y`, `k^y` -/

/-- The `Finset` of all `Z`-element indices in `Fin (2 * n)`. -/
noncomputable def twoPointZElements {α : Type*} [LinearOrder α] {n : ℕ} (y z : Fin n → α) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun u : Fin (2 * n) ↦ twoPointIsZ y z u = true)

theorem twoPointZElements_card {α : Type*} [LinearOrder α] {n : ℕ} (y z : Fin n → α) :
    (twoPointZElements y z).card = n := by
  refine (Finset.card_bij (fun i _ ↦ twoPointZPos y z i) ?_ ?_ ?_).symm.trans
    (Finset.card_fin n)
  · intro i _
    simp [twoPointZElements]
  · intro i₁ _ i₂ _ h
    simpa using congrArg (twoPointItemOf y z) h
  · intro u hu
    simp only [twoPointZElements, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ⟨twoPointItemOf y z u, Finset.mem_univ _, twoPointZPos_eq_of_isZ hu⟩

/-- The `0`-based index `j^*` of the smallest `Z`-element among `0, ..., 2n - 1` (for `2 ≤ n`). -/
noncomputable def twoPointFirstZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) : Fin (2 * n) :=
  (twoPointZElements y z).min' (Finset.card_pos.mp (by rw [twoPointZElements_card]; omega))

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointFirstZ`. -/
theorem twoPointFirstZ_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointFirstZ y z hn =
      (twoPointZElements y z).min'
        (Finset.card_pos.mp (by rw [twoPointZElements_card]; omega)) := rfl

/-- The `0`-based index `k^*` of the second smallest `Z`-element among `0, ..., 2n - 1`
(for `2 ≤ n`). -/
noncomputable def twoPointSecondZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) : Fin (2 * n) :=
  ((twoPointZElements y z).erase (twoPointFirstZ y z hn)).min' (by
    refine Finset.card_pos.mp ?_
    have hmem : twoPointFirstZ y z hn ∈ twoPointZElements y z := by
      rw [twoPointFirstZ_def]
      exact Finset.min'_mem _ _
    rw [Finset.card_erase_of_mem hmem, twoPointZElements_card]
    omega)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointSecondZ`. -/
theorem twoPointSecondZ_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointSecondZ y z hn =
      ((twoPointZElements y z).erase (twoPointFirstZ y z hn)).min' (by
        refine Finset.card_pos.mp ?_
        have hmem : twoPointFirstZ y z hn ∈ twoPointZElements y z := by
          rw [twoPointFirstZ_def]
          exact Finset.min'_mem _ _
        rw [Finset.card_erase_of_mem hmem, twoPointZElements_card]
        omega) := rfl

/-- The `0`-based index `j^y` of the `Y`-element paired with `j^*`. -/
noncomputable def twoPointFirstZY {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) : Fin (2 * n) :=
  twoPointYPos y z (twoPointItemOf y z (twoPointFirstZ y z hn))

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointFirstZY`. -/
theorem twoPointFirstZY_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointFirstZY y z hn =
      twoPointYPos y z (twoPointItemOf y z (twoPointFirstZ y z hn)) := rfl

/-- The `0`-based index `k^y` of the `Y`-element paired with `k^*`. -/
noncomputable def twoPointSecondZY {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) : Fin (2 * n) :=
  twoPointYPos y z (twoPointItemOf y z (twoPointSecondZ y z hn))

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointSecondZY`. -/
theorem twoPointSecondZY_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointSecondZY y z hn =
      twoPointYPos y z (twoPointItemOf y z (twoPointSecondZ y z hn)) := rfl

theorem twoPointIsZ_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointIsZ y z (twoPointFirstZ y z hn) = true := by
  have hmem : twoPointFirstZ y z hn ∈ twoPointZElements y z := by
    rw [twoPointFirstZ_def]
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

@[simp]
theorem twoPointIsY_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointIsY y z (twoPointFirstZ y z hn) = false := by
  have hz := twoPointIsZ_firstZ y z hn
  rw [twoPointIsZ_eq_not_isY] at hz
  simpa using hz

theorem twoPointIsZ_secondZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointIsZ y z (twoPointSecondZ y z hn) = true := by
  have hmem : twoPointSecondZ y z hn ∈ (twoPointZElements y z).erase (twoPointFirstZ y z hn) := by
    rw [twoPointSecondZ_def]
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmem)).2

@[simp]
theorem twoPointIsY_secondZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointIsY y z (twoPointSecondZ y z hn) = false := by
  have hz := twoPointIsZ_secondZ y z hn
  rw [twoPointIsZ_eq_not_isY] at hz
  simpa using hz

theorem twoPointIsY_of_lt_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} {hn : 2 ≤ n} {u : Fin (2 * n)} (hu : u < twoPointFirstZ y z hn) :
    twoPointIsY y z u = true := by
  have hnotz : u ∉ twoPointZElements y z := fun hmem ↦
    not_le.mpr hu (by rw [twoPointFirstZ_def]; exact Finset.min'_le _ u hmem)
  simp only [twoPointZElements, Finset.mem_filter, Finset.mem_univ, true_and,
    twoPointIsZ_eq_not_isY] at hnotz
  cases hy : twoPointIsY y z u <;> simp_all

theorem twoPointIsY_of_lt_secondZ_ne {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} {hn : 2 ≤ n} {u : Fin (2 * n)}
    (hu : u < twoPointSecondZ y z hn) (hne : u ≠ twoPointFirstZ y z hn) :
    twoPointIsY y z u = true := by
  have hnotz : u ∉ (twoPointZElements y z).erase (twoPointFirstZ y z hn) := fun hmem ↦
    not_le.mpr hu (by rw [twoPointSecondZ_def]; exact Finset.min'_le _ u hmem)
  rw [Finset.mem_erase] at hnotz
  have hnotz' : u ∉ twoPointZElements y z := fun hmem ↦ hnotz ⟨hne, hmem⟩
  simp only [twoPointZElements, Finset.mem_filter, Finset.mem_univ, true_and,
    twoPointIsZ_eq_not_isY] at hnotz'
  cases hy : twoPointIsY y z u <;> simp_all

theorem twoPointFirstZ_lt_secondZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointFirstZ y z hn < twoPointSecondZ y z hn := by
  have hmem : twoPointSecondZ y z hn ∈ (twoPointZElements y z).erase (twoPointFirstZ y z hn) := by
    rw [twoPointSecondZ_def]
    exact Finset.min'_mem _ _
  have hne : twoPointSecondZ y z hn ≠ twoPointFirstZ y z hn := Finset.ne_of_mem_erase hmem
  have hle : twoPointFirstZ y z hn ≤ twoPointSecondZ y z hn := by
    rw [twoPointFirstZ_def]
    exact Finset.min'_le _ _ (Finset.mem_of_mem_erase hmem)
  exact lt_of_le_of_ne hle hne.symm

theorem twoPointFirstZY_lt_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) :
    twoPointFirstZY y z hn < twoPointFirstZ y z hn := by
  rw [twoPointFirstZY_def]
  have hlt := twoPointYPos_lt_zPos hyz hinj (twoPointItemOf y z (twoPointFirstZ y z hn))
  rwa [twoPointZPos_eq_of_isZ (twoPointIsZ_firstZ y z hn)] at hlt

theorem twoPointSecondZY_lt_secondZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) :
    twoPointSecondZY y z hn < twoPointSecondZ y z hn := by
  rw [twoPointSecondZY_def]
  have hlt := twoPointYPos_lt_zPos hyz hinj (twoPointItemOf y z (twoPointSecondZ y z hn))
  rwa [twoPointZPos_eq_of_isZ (twoPointIsZ_secondZ y z hn)] at hlt

theorem twoPointFirstZ_ne_secondZY {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointFirstZ y z hn ≠ twoPointSecondZY y z hn := by
  intro h
  have hz := twoPointIsZ_firstZ y z hn
  rw [h, twoPointSecondZY_def, twoPointIsZ_yPos] at hz
  cases hz

theorem twoPointFirstZY_ne_secondZY {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointFirstZY y z hn ≠ twoPointSecondZY y z hn := by
  intro h
  have hitem := congrArg (twoPointItemOf y z) h
  simp only [twoPointFirstZY_def, twoPointSecondZY_def, twoPointItemOf_yPos] at hitem
  have hz1 := twoPointZPos_eq_of_isZ (twoPointIsZ_firstZ y z hn)
  have hz2 := twoPointZPos_eq_of_isZ (twoPointIsZ_secondZ y z hn)
  have heq : twoPointFirstZ y z hn = twoPointSecondZ y z hn := by
    rw [← hz1, ← hz2, hitem]
  exact (twoPointFirstZ_lt_secondZ y z hn).ne heq

/-! ### 4. Prefix cylinder counting formula -/

/-- The prefix set `{u : Fin (2 * n) | u.1 < L}` of the `L` largest elements. -/
def twoPointPrefix (n L : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun u : Fin (2 * n) ↦ u.1 < L)

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointPrefix`. -/
theorem twoPointPrefix_def (n L : ℕ) :
    twoPointPrefix n L = Finset.univ.filter (fun u : Fin (2 * n) ↦ u.1 < L) := rfl

@[simp]
theorem mem_twoPointPrefix_iff {n L : ℕ} (u : Fin (2 * n)) :
    u ∈ twoPointPrefix n L ↔ u.1 < L := by
  rw [twoPointPrefix_def, Finset.mem_filter]
  simp

/-- The set of `S`-elements in `Fin (2 * n)` under configuration `b`. -/
noncomputable def twoPointSSet {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun u : Fin (2 * n) ↦ twoPointIsS y z b u = true)

@[simp]
theorem mem_twoPointSSet_iff {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (b : Fin n → Bool) (u : Fin (2 * n)) :
    u ∈ twoPointSSet y z b ↔ twoPointIsS y z b u = true := by
  rw [twoPointSSet, Finset.mem_filter]
  simp

/-- The number of `Z`-elements in the prefix `twoPointPrefix n L`. -/
noncomputable def twoPointZPrefixCard {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (L : ℕ) : ℕ :=
  ((twoPointPrefix n L).filter (fun u : Fin (2 * n) ↦ twoPointIsZ y z u = true)).card

/-- Definitional unfolding of `Papers.arxiv_2306_17716.twoPointZPrefixCard`. -/
theorem twoPointZPrefixCard_def {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (L : ℕ) :
    twoPointZPrefixCard y z L =
      ((twoPointPrefix n L).filter (fun u : Fin (2 * n) ↦ twoPointIsZ y z u = true)).card := rfl

/-- Consistency predicate on a prefix `S`-element subset `C ⊆ twoPointPrefix n L`: for every
`Z`-element `u ∈ twoPointPrefix n L`, `u ∈ C ↔ yPos (itemOf u) ∉ C`. -/
def twoPointConsistent {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (L : ℕ) (C : Finset (Fin (2 * n))) : Prop :=
  ∀ u ∈ twoPointPrefix n L, twoPointIsZ y z u = true →
    (u ∈ C ↔ twoPointYPos y z (twoPointItemOf y z u) ∉ C)

theorem twoPointFirstZY_mem_sSet_iff {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) (b : Fin n → Bool) :
    twoPointFirstZY y z hn ∈ twoPointSSet y z b ↔ twoPointFirstZ y z hn ∉ twoPointSSet y z b := by
  rw [mem_twoPointSSet_iff, mem_twoPointSSet_iff, twoPointFirstZY_def]
  have hz_eq := twoPointZPos_eq_of_isZ (twoPointIsZ_firstZ y z hn)
  have h1 : twoPointIsS y z b (twoPointYPos y z (twoPointItemOf y z (twoPointFirstZ y z hn))) =
      b (twoPointItemOf y z (twoPointFirstZ y z hn)) := twoPointIsS_yPos _ _ _ _
  have h2 : twoPointIsS y z b (twoPointFirstZ y z hn) =
      !b (twoPointItemOf y z (twoPointFirstZ y z hn)) := by
    have := twoPointIsS_zPos y z b (twoPointItemOf y z (twoPointFirstZ y z hn))
    rwa [hz_eq] at this
  rw [h1, h2]
  cases b (twoPointItemOf y z (twoPointFirstZ y z hn)) <;> simp

theorem twoPointSecondZY_mem_sSet_iff {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) (b : Fin n → Bool) :
    twoPointSecondZY y z hn ∈ twoPointSSet y z b ↔ twoPointSecondZ y z hn ∉ twoPointSSet y z b := by
  rw [mem_twoPointSSet_iff, mem_twoPointSSet_iff, twoPointSecondZY_def]
  have hz_eq := twoPointZPos_eq_of_isZ (twoPointIsZ_secondZ y z hn)
  have h1 : twoPointIsS y z b (twoPointYPos y z (twoPointItemOf y z (twoPointSecondZ y z hn))) =
      b (twoPointItemOf y z (twoPointSecondZ y z hn)) := twoPointIsS_yPos _ _ _ _
  have h2 : twoPointIsS y z b (twoPointSecondZ y z hn) =
      !b (twoPointItemOf y z (twoPointSecondZ y z hn)) := by
    have := twoPointIsS_zPos y z b (twoPointItemOf y z (twoPointSecondZ y z hn))
    rwa [hz_eq] at this
  rw [h1, h2]
  cases b (twoPointItemOf y z (twoPointSecondZ y z hn)) <;> simp

theorem twoPointPrefix_card {n L : ℕ} (hL : L ≤ 2 * n) :
    (twoPointPrefix n L).card = L := by
  refine (Finset.card_bij (fun (u : Fin (2 * n)) _ ↦ u.1) ?_ ?_ ?_).trans (Nat.card_Iio L)
  · intro u hu
    exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hu).2
  · intro u₁ _ u₂ _ h
    exact Fin.ext h
  · intro m hm
    have hm' : m < L := Finset.mem_Iio.mp hm
    exact ⟨⟨m, lt_of_lt_of_le hm' hL⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩

private lemma card_itemOf_prefix_add_zPrefix {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (L : ℕ) :
    ((twoPointPrefix n L).image (twoPointItemOf y z)).card + twoPointZPrefixCard y z L = L ∨
      2 * n < L := by
  by_cases hL : L ≤ 2 * n
  · left
    let U := twoPointPrefix n L
    let I := U.image (twoPointItemOf y z)
    let ZU := U.filter (fun u ↦ twoPointIsZ y z u = true)
    have hfiber : U.card = ∑ i ∈ I, #{u ∈ U | twoPointItemOf y z u = i} :=
      Finset.card_eq_sum_card_fiberwise (fun u hu ↦ Finset.mem_image_of_mem _ hu)
    have hZ_bij : ZU.card = #{i ∈ I | twoPointZPos y z i ∈ U} := by
      refine Finset.card_bij (fun u _ ↦ twoPointItemOf y z u) ?_ ?_ ?_
      · intro u hu
        simp only [ZU, Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_image_of_mem _ hu.1, ?_⟩
        rw [twoPointZPos_eq_of_isZ hu.2]
        exact hu.1
      · intro u₁ hu₁ u₂ hu₂ h
        have hz₁ := (Finset.mem_filter.mp hu₁).2
        have hz₂ := (Finset.mem_filter.mp hu₂).2
        rw [← twoPointZPos_eq_of_isZ hz₁, ← twoPointZPos_eq_of_isZ hz₂, h]
      · intro i hi
        simp only [Finset.mem_filter] at hi
        refine ⟨twoPointZPos y z i, ?_, twoPointItemOf_zPos y z i⟩
        simp only [ZU, Finset.mem_filter, hi.2, twoPointIsZ_zPos, and_self]
    have hfiber_val : ∀ i ∈ I,
        #{u ∈ U | twoPointItemOf y z u = i} = 1 + if twoPointZPos y z i ∈ U then 1 else 0 := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨u₀, hu₀, rfl⟩
      have hy_in : twoPointYPos y z (twoPointItemOf y z u₀) ∈ U := by
        by_cases hy : twoPointIsY y z u₀ = true
        · rwa [twoPointYPos_eq_of_isY hy]
        · have hz : twoPointIsZ y z u₀ = true := by
            rw [twoPointIsZ_eq_not_isY]
            cases h' : twoPointIsY y z u₀ <;> simp_all
          have hlt := twoPointYPos_lt_zPos hyz hinj (twoPointItemOf y z u₀)
          rw [twoPointZPos_eq_of_isZ hz] at hlt
          simp only [U, twoPointPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hu₀ ⊢
          exact lt_trans hlt hu₀
      by_cases hz_in : twoPointZPos y z (twoPointItemOf y z u₀) ∈ U
      · have hset : U.filter (fun u ↦ twoPointItemOf y z u = twoPointItemOf y z u₀) =
            {twoPointYPos y z (twoPointItemOf y z u₀),
              twoPointZPos y z (twoPointItemOf y z u₀)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨huU, hitem⟩
            by_cases hy : twoPointIsY y z u = true
            · left; rw [← hitem, twoPointYPos_eq_of_isY hy]
            · have hz : twoPointIsZ y z u = true := by
                rw [twoPointIsZ_eq_not_isY]
                cases h' : twoPointIsY y z u <;> simp_all
              right; rw [← hitem, twoPointZPos_eq_of_isZ hz]
          · rintro (rfl | rfl)
            · exact ⟨hy_in, twoPointItemOf_yPos _ _ _⟩
            · exact ⟨hz_in, twoPointItemOf_zPos _ _ _⟩
        have hne : twoPointYPos y z (twoPointItemOf y z u₀) ≠
            twoPointZPos y z (twoPointItemOf y z u₀) :=
          (twoPointYPos_lt_zPos hyz hinj _).ne
        simp [hset, Finset.card_pair hne, hz_in]
      · have hset : U.filter (fun u ↦ twoPointItemOf y z u = twoPointItemOf y z u₀) =
            {twoPointYPos y z (twoPointItemOf y z u₀)} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨huU, hitem⟩
            by_cases hy : twoPointIsY y z u = true
            · rw [← hitem, twoPointYPos_eq_of_isY hy]
            · have hz : twoPointIsZ y z u = true := by
                rw [twoPointIsZ_eq_not_isY]
                cases h' : twoPointIsY y z u <;> simp_all
              have heq : u = twoPointZPos y z (twoPointItemOf y z u₀) := by
                rw [← hitem, twoPointZPos_eq_of_isZ hz]
              exact absurd (heq ▸ huU) hz_in
          · rintro rfl
            exact ⟨hy_in, twoPointItemOf_yPos _ _ _⟩
        simp [hset, hz_in]
    change I.card + ZU.card = L
    rw [← twoPointPrefix_card hL]
    change I.card + ZU.card = U.card
    rw [hfiber, Finset.sum_congr rfl hfiber_val, Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← hZ_bij]
  · right
    omega

private lemma card_fiber_prefix_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    {L : ℕ} (hL : L ≤ 2 * n) {C : Finset (Fin (2 * n))}
    (hCsub : C ⊆ twoPointPrefix n L) (hCcons : twoPointConsistent y z L C) :
    #{b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n L = C} =
      2 ^ (n - (L - twoPointZPrefixCard y z L)) := by
  let U := twoPointPrefix n L
  let I := U.image (twoPointItemOf y z)
  let b₀ : Fin n → Bool := fun i ↦ decide (twoPointYPos y z i ∈ C)
  have hb₀ : twoPointSSet y z b₀ ∩ U = C := by
    ext u
    simp only [Finset.mem_inter, mem_twoPointSSet_iff]
    constructor
    · rintro ⟨hs, huU⟩
      by_cases hy : twoPointIsY y z u = true
      · have hb : b₀ (twoPointItemOf y z u) = true := by
          simpa [twoPointIsS_def, hy] using hs
        have hyC : twoPointYPos y z (twoPointItemOf y z u) ∈ C := by
          simpa [b₀] using hb
        rwa [twoPointYPos_eq_of_isY hy] at hyC
      · have hz : twoPointIsZ y z u = true := by
          rw [twoPointIsZ_eq_not_isY]
          cases h' : twoPointIsY y z u <;> simp_all
        have hyf : twoPointIsY y z u = false := Bool.eq_false_iff.mpr hy
        have hb : b₀ (twoPointItemOf y z u) = false := by
          simpa [twoPointIsS_def, hyf] using hs
        have hyC : twoPointYPos y z (twoPointItemOf y z u) ∉ C := by
          simpa [b₀] using hb
        exact (hCcons u huU hz).mpr hyC
    · intro huC
      have huU : u ∈ U := hCsub huC
      refine ⟨?_, huU⟩
      by_cases hy : twoPointIsY y z u = true
      · have hyC : twoPointYPos y z (twoPointItemOf y z u) ∈ C := by
          rwa [twoPointYPos_eq_of_isY hy]
        simp [twoPointIsS_def, hy, b₀, hyC]
      · have hz : twoPointIsZ y z u = true := by
          rw [twoPointIsZ_eq_not_isY]
          cases h' : twoPointIsY y z u <;> simp_all
        have hyf : twoPointIsY y z u = false := Bool.eq_false_iff.mpr hy
        have hyC : twoPointYPos y z (twoPointItemOf y z u) ∉ C :=
          (hCcons u huU hz).mp huC
        simp [twoPointIsS_def, hyf, b₀, hyC]
  have hchar : ∀ b : Fin n → Bool,
      twoPointSSet y z b ∩ U = C ↔ ∀ i ∈ I, b i = b₀ i := by
    intro b
    constructor
    · intro hb i hi
      rcases Finset.mem_image.mp hi with ⟨u, huU, rfl⟩
      have hmem : u ∈ twoPointSSet y z b ↔ u ∈ twoPointSSet y z b₀ := by
        have := Finset.ext_iff.mp (hb.trans hb₀.symm) u
        simpa [huU] using this
      rw [mem_twoPointSSet_iff, mem_twoPointSSet_iff, twoPointIsS_def, twoPointIsS_def] at hmem
      by_cases hy : twoPointIsY y z u = true
      · simp only [hy, ite_true] at hmem
        exact Bool.eq_iff_iff.mpr hmem
      · have hyf : twoPointIsY y z u = false := Bool.eq_false_iff.mpr hy
        simp only [hyf, Bool.false_eq_true, ite_false, Bool.not_eq_true'] at hmem
        cases hb1 : b (twoPointItemOf y z u) <;>
          cases hb2 : b₀ (twoPointItemOf y z u) <;> simp_all
    · intro hagree
      rw [← hb₀]
      ext u
      simp only [Finset.mem_inter, mem_twoPointSSet_iff]
      refine and_congr_left fun huU ↦ ?_
      have hi : twoPointItemOf y z u ∈ I := Finset.mem_image_of_mem _ huU
      simp [twoPointIsS_def, hagree _ hi]
  let free : Finset (Fin n) := Finset.univ \ I
  have hbij : #{b : Fin n → Bool | twoPointSSet y z b ∩ U = C} =
      (Finset.univ : Finset (free → Bool)).card := by
    refine Finset.card_bij (fun b _ x ↦ b x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro b₁ hb₁ b₂ hb₂ h
      have h1 := (hchar b₁).mp (Finset.mem_filter.mp hb₁).2
      have h2 := (hchar b₂).mp (Finset.mem_filter.mp hb₂).2
      funext i
      by_cases hi : i ∈ I
      · exact (h1 i hi).trans (h2 i hi).symm
      · have hfree : i ∈ free := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
        exact congrFun h ⟨i, hfree⟩
    · intro g _
      refine ⟨fun i ↦ if hi : i ∈ free then g ⟨i, hi⟩ else b₀ i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hchar]
        intro i hi
        have hnotfree : i ∉ free := fun hf ↦ (Finset.mem_sdiff.mp hf).2 hi
        simp [hnotfree]
      · funext ⟨i, hi⟩
        simp [hi]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hfree_card : free.card = n - I.card := by
    rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
    have hsub : I ⊆ Finset.univ := Finset.subset_univ I
    rw [Finset.inter_eq_left.mpr hsub]
  have hI_card : I.card = L - twoPointZPrefixCard y z L := by
    rcases card_itemOf_prefix_add_zPrefix hyz hinj L with hsum | hgt
    · dsimp only [I, U]; omega
    · omega
  rw [hfree_card, hI_card]

/-- Master cylinder-counting probability lemma in the two-point model: for any `L ≤ 2 * n` and
any family `ℱ` of consistent subsets `C ⊆ twoPointPrefix n L`, the probability that the prefix
`S`-elements belong to `ℱ` equals `(ℱ.card : ℝ) / (2 : ℝ) ^ (L - twoPointZPrefixCard y z L)`. -/
theorem uniformOn_twoPoint_prefix_family {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    {L : ℕ} (hL : L ≤ 2 * n) (ℱ : Finset (Finset (Fin (2 * n))))
    (hℱ : ∀ C ∈ ℱ, C ⊆ twoPointPrefix n L ∧ twoPointConsistent y z L C) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real
        {b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n L ∈ ℱ} =
      (ℱ.card : ℝ) / (2 : ℝ) ^ (L - twoPointZPrefixCard y z L) := by
  classical
  rw [uniformOn_bool_real]
  let E : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun b ↦ twoPointSSet y z b ∩ twoPointPrefix n L ∈ ℱ)
  have hE : (Finset.univ.filter (fun b : Fin n → Bool ↦
      b ∈ {b : Fin n → Bool | twoPointSSet y z b ∩ twoPointPrefix n L ∈ ℱ})) = E := by
    ext b; simp [E]
  rw [hE]
  have hfiber : E.card = ∑ C ∈ ℱ, #{b ∈ E | twoPointSSet y z b ∩ twoPointPrefix n L = C} :=
    Finset.card_eq_sum_card_fiberwise (fun b hb ↦ (Finset.mem_filter.mp hb).2)
  have hterm : ∀ C ∈ ℱ,
      #{b ∈ E | twoPointSSet y z b ∩ twoPointPrefix n L = C} =
        2 ^ (n - (L - twoPointZPrefixCard y z L)) := by
    intro C hC
    have hfilt : E.filter (fun b ↦ twoPointSSet y z b ∩ twoPointPrefix n L = C) =
        Finset.univ.filter (fun b ↦ twoPointSSet y z b ∩ twoPointPrefix n L = C) := by
      ext b
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hC, h⟩⟩
    rw [hfilt]
    exact card_fiber_prefix_eq hyz hinj hL (hℱ C hC).1 (hℱ C hC).2
  have hle_n : L - twoPointZPrefixCard y z L ≤ n := by
    rcases card_itemOf_prefix_add_zPrefix hyz hinj L with hsum | hgt
    · have hI : ((twoPointPrefix n L).image (twoPointItemOf y z)).card ≤ n := by
        simpa using Finset.card_le_univ ((twoPointPrefix n L).image (twoPointItemOf y z))
      omega
    · omega
  rw [hfiber, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (L - twoPointZPrefixCard y z L) *
      (2 : ℝ) ^ (n - (L - twoPointZPrefixCard y z L)) := by
    rw [← pow_add, Nat.add_sub_cancel' hle_n]
  rw [hpow, mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num))]

/-! ### 5. Prefix `Z`-count and consistency specializations for `t ≤ k^*` -/

theorem twoPointZPrefixCard_lt_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) {t : Fin (2 * n)} (ht : t < twoPointFirstZ y z hn) :
    twoPointZPrefixCard y z (t.1 + 1) = 0 := by
  rw [twoPointZPrefixCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu hz
  have hut : u ≤ t := by
    simp only [twoPointPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Fin.le_iff_val_le_val.mpr (by omega)
  have hy := twoPointIsY_of_lt_firstZ (lt_of_le_of_lt hut ht)
  rw [twoPointIsZ_eq_not_isY, hy] at hz
  cases hz

theorem twoPointZPrefixCard_between {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) {t : Fin (2 * n)}
    (ht1 : twoPointFirstZ y z hn ≤ t) (ht2 : t < twoPointSecondZ y z hn) :
    twoPointZPrefixCard y z (t.1 + 1) = 1 := by
  have heq : (twoPointPrefix n (t.1 + 1)).filter (fun u ↦ twoPointIsZ y z u = true) =
      {twoPointFirstZ y z hn} := by
    ext u
    simp only [twoPointPrefix, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hz⟩
      by_contra hne
      have hut : u ≤ t := Fin.le_iff_val_le_val.mpr (by omega)
      have hy := twoPointIsY_of_lt_secondZ_ne (lt_of_le_of_lt hut ht2) hne
      rw [twoPointIsZ_eq_not_isY, hy] at hz
      cases hz
    · rintro rfl
      exact ⟨Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp ht1),
        twoPointIsZ_firstZ y z hn⟩
  rw [twoPointZPrefixCard, heq, Finset.card_singleton]

theorem twoPointZPrefixCard_eq_secondZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) :
    twoPointZPrefixCard y z ((twoPointSecondZ y z hn).1 + 1) = 2 := by
  let j₀ := twoPointFirstZ y z hn
  let k₀ := twoPointSecondZ y z hn
  have hjk : j₀ < k₀ := twoPointFirstZ_lt_secondZ y z hn
  have heq : (twoPointPrefix n (k₀.1 + 1)).filter (fun u ↦ twoPointIsZ y z u = true) =
      {j₀, k₀} := by
    ext u
    simp only [twoPointPrefix, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hz⟩
      by_cases h1 : u = j₀
      · exact Or.inl h1
      · by_cases h2 : u = k₀
        · exact Or.inr h2
        · have huk : u < k₀ := Fin.lt_def.mpr (by omega)
          have hy := twoPointIsY_of_lt_secondZ_ne huk h1
          rw [twoPointIsZ_eq_not_isY, hy] at hz
          cases hz
    · rintro (rfl | rfl)
      · exact ⟨Nat.lt_succ_of_lt hjk, twoPointIsZ_firstZ y z hn⟩
      · exact ⟨Nat.lt_succ_self _, twoPointIsZ_secondZ y z hn⟩
  rw [twoPointZPrefixCard, heq, Finset.card_pair hjk.ne]

theorem twoPointConsistent_pair_lt_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) {s₁ t : Fin (2 * n)}
    (ht : t < twoPointFirstZ y z hn) :
    twoPointConsistent y z (t.1 + 1) ({s₁, t} : Finset (Fin (2 * n))) := by
  intro u hu hz
  have hut : u ≤ t := by
    simp only [twoPointPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Fin.le_iff_val_le_val.mpr (by omega)
  have hy := twoPointIsY_of_lt_firstZ (lt_of_le_of_lt hut ht)
  rw [twoPointIsZ_eq_not_isY, hy] at hz
  cases hz

theorem twoPointConsistent_pair_eq_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    (y z : Fin n → α) (hn : 2 ≤ n) {s₁ : Fin (2 * n)}
    (hs₁_ne : s₁ ≠ twoPointFirstZY y z hn) :
    twoPointConsistent y z ((twoPointFirstZ y z hn).1 + 1)
      ({s₁, twoPointFirstZ y z hn} : Finset (Fin (2 * n))) := by
  intro u hu hz
  have hu_eq : u = twoPointFirstZ y z hn := by
    by_contra hne
    have huj : u < twoPointFirstZ y z hn := by
      simp only [twoPointPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact lt_of_le_of_ne (Fin.le_iff_val_le_val.mpr (by omega)) hne
    have hy := twoPointIsY_of_lt_firstZ huj
    rw [twoPointIsZ_eq_not_isY, hy] at hz
    cases hz
  subst hu_eq
  rw [← twoPointFirstZY_def]
  constructor
  · intro _
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ hs₁_ne h.symm, fun h ↦ ?_⟩
    have hz' := twoPointIsZ_firstZ y z hn
    rw [← h, twoPointFirstZY_def, twoPointIsZ_yPos] at hz'
    cases hz'
  · intro _
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem twoPointConsistent_pair_gt_firstZ {α : Type*} [LinearOrder α] {n : ℕ}
    {y z : Fin n → α} (hyz : ∀ i, z i < y i) (hinj : Function.Injective (Sum.elim y z))
    (hn : 2 ≤ n) {s₁ t : Fin (2 * n)}
    (ht1 : twoPointFirstZ y z hn < t) (ht2 : t ≤ twoPointSecondZ y z hn)
    (hs₁_mem : s₁ ∈ ({twoPointFirstZ y z hn, twoPointFirstZY y z hn} : Finset (Fin (2 * n)))) :
    twoPointConsistent y z (t.1 + 1) ({s₁, t} : Finset (Fin (2 * n))) := by
  have hjy_lt : twoPointFirstZY y z hn < twoPointFirstZ y z hn :=
    twoPointFirstZY_lt_firstZ hyz hinj hn
  have hky_lt : twoPointSecondZY y z hn < twoPointSecondZ y z hn :=
    twoPointSecondZY_lt_secondZ hyz hinj hn
  intro u hu hz
  have hu_le : u ≤ t := by
    simp only [twoPointPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact Fin.le_iff_val_le_val.mpr (by omega)
  have hu_cases : u = twoPointFirstZ y z hn ∨ u = twoPointSecondZ y z hn := by
    by_cases h1 : u = twoPointFirstZ y z hn
    · exact Or.inl h1
    · by_cases h2 : u = twoPointSecondZ y z hn
      · exact Or.inr h2
      · have huk : u < twoPointSecondZ y z hn := lt_of_le_of_ne (le_trans hu_le ht2) h2
        have hy := twoPointIsY_of_lt_secondZ_ne huk h1
        rw [twoPointIsZ_eq_not_isY, hy] at hz
        cases hz
  rcases hu_cases with hu_eq | hu_eq
  · rw [hu_eq, ← twoPointFirstZY_def]
    rw [Finset.mem_insert, Finset.mem_singleton] at hs₁_mem
    rcases hs₁_mem with hs | hs
    · constructor
      · intro _
        rw [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hjy_lt.ne (h.trans hs), (lt_trans hjy_lt ht1).ne⟩
      · intro _
        exact Finset.mem_insert.mpr (Or.inl hs.symm)
    · constructor
      · intro hmem
        exfalso
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hjy_lt.ne' (h1.trans hs)
        · exact ht1.ne h2
      · intro hnot
        exfalso
        exact hnot (Finset.mem_insert.mpr (Or.inl hs.symm))
  · rw [hu_eq, ← twoPointSecondZY_def]
    have hut : twoPointSecondZ y z hn = t := le_antisymm (hu_eq ▸ hu_le) ht2
    constructor
    · intro _
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ hky_lt.ne (h.trans hut.symm)⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hs₁_mem
      rcases hs₁_mem with hs | hs
      · exact twoPointFirstZ_ne_secondZY y z hn (hs.symm.trans h.symm)
      · exact twoPointFirstZY_ne_secondZY y z hn (hs.symm.trans h.symm)
    · intro _
      exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hut)

end Papers.arxiv_2306_17716
