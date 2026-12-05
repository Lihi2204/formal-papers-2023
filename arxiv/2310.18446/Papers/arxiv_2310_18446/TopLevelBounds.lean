module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Expected Top-Level Size Bounds for Skip Orthogonal Lists

Formalization of Appendix B.4 (`arXiv:2310.18446v1`) under standard Lean axioms:

1. **Number of Maximum Geometric Elements (`\label{thm:maxelems}`, Lemma 3)**: cardinality
   `maxCount h` of keys attaining `skipTopLevel h`, exact `maxCount ^ 2` top-layer size,
   three-case inductive recurrence on `Fin (n + 1) → ℕ` under `canonicalSkipMeasure`, first-moment
   bound `< 1 / p`, and second-moment bound `< 2 / p ^ 2 - 1 / p` transferred to arbitrary finite
   nonempty index types `S`.
2. **Off-Diagonal Rectangular Piece Top Layer (`\label{thm:piecetop}`, Lemma 4)**: deterministic
   union bound `rectTopLayerSize hr hc ≤ |K| * maxCount hr + |R| * maxCount hc` and expected
   top-layer size `< (|K| + |R|) / p` (`< n / p` when `|R| + |K| + 2 = n`).
3. **Whole Skip Orthogonal List Top Layer (`\label{thm:top}`, Lemma 5)**: expected top-level size
   `< 2 / p ^ 2 - 1 / p`, independent of `|S|`.

## Main declarations

- `Papers.arxiv_2310_18446.maxCount`
- `Papers.arxiv_2310_18446.card_skipOrthogonalLayer_skipTopLevel`
- `Papers.arxiv_2310_18446.expected_maxCount_succ_eq`
- `Papers.arxiv_2310_18446.expected_maxCount_sq_succ_eq`
- `Papers.arxiv_2310_18446.expected_maxCount_lt`
- `Papers.arxiv_2310_18446.expected_maxCount_sq_lt`
- `Papers.arxiv_2310_18446.rectTopLayerSize`
- `Papers.arxiv_2310_18446.rectTopLayerSize_le`
- `Papers.arxiv_2310_18446.expected_rectTopLayerSize_lt`
- `Papers.arxiv_2310_18446.expected_rectTopLayerSize_lt_of_add_two_eq`
- `Papers.arxiv_2310_18446.expected_topLayerSize_lt`

## Source correspondence

- `appendix.tex` (`arXiv:2310.18446v1`, Appendix B.4):
  - `\label{thm:maxelems}` (Lemma 3): `maxCount`, `expected_maxCount_succ_eq`,
    `expected_maxCount_sq_succ_eq`, `expected_maxCount_lt`, `expected_maxCount_sq_lt`.
  - `\label{thm:piecetop}` (Lemma 4): `rectTopLayerSize`, `rectTopLayerSize_le`,
    `expected_rectTopLayerSize_lt`, `expected_rectTopLayerSize_lt_of_add_two_eq`.
  - `\label{thm:top}` (Lemma 5): `card_skipOrthogonalLayer_skipTopLevel`,
    `expected_topLayerSize_lt`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Number of Maximum Elements (`\label{thm:maxelems}`, Lemma 3) -/

section MaxCountDefs

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Number of keys in `S` attaining the maximum height `skipTopLevel h`. -/
def maxCount (h : S → ℕ) : ℕ := by
  classical
  exact #(Finset.univ.filter fun s : S ↦ h s = skipTopLevel h)

/-- Definitional equation for `maxCount`. -/
lemma maxCount_def (h : S → ℕ) :
    maxCount h = by
      classical
      exact #(Finset.univ.filter fun s : S ↦ h s = skipTopLevel h) := by rfl

/-- At least one key attains `skipTopLevel h`, so `1 ≤ maxCount h`. -/
theorem maxCount_pos (h : S → ℕ) : 1 ≤ maxCount h := by
  classical
  rw [maxCount_def, Finset.one_le_card]
  obtain ⟨s, hs⟩ := exists_eq_skipTopLevel h
  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩

/-- Every height configuration has at most `Fintype.card S` maximum elements. -/
theorem maxCount_le_card (h : S → ℕ) : maxCount h ≤ Fintype.card S := by
  classical
  rw [maxCount_def]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

/-- On `Fin 1 → ℕ`, there is a unique key, so `maxCount` is identically `1`. -/
@[simp]
theorem maxCount_fin_one (ω : Fin 1 → ℕ) : maxCount ω = 1 :=
  le_antisymm (maxCount_le_card ω) (maxCount_pos ω)

/-- A key attains `skipTopLevel h` if and only if its height dominates every key's height. -/
theorem eq_skipTopLevel_iff_forall_le (h : S → ℕ) (s : S) :
    h s = skipTopLevel h ↔ ∀ t : S, h t ≤ h s := by
  constructor
  · intro hs t
    rw [hs]
    exact le_skipTopLevel h t
  · intro hmax
    refine le_antisymm (le_skipTopLevel h s) ?_
    rw [skipTopLevel_def]
    exact Finset.sup'_le Finset.univ_nonempty h fun t _ ↦ hmax t

/-- Indicator-sum expansion of `maxCount h`. -/
theorem maxCount_eq_sum_ite (h : S → ℕ) :
    maxCount h = ∑ s : S, if h s = skipTopLevel h then 1 else 0 := by
  classical
  rw [maxCount_def, Finset.card_filter]

/-- The top layer `skipOrthogonalLayer h (skipTopLevel h)` has cardinality `(maxCount h) ^ 2`. -/
theorem card_skipOrthogonalLayer_skipTopLevel (h : S → ℕ) :
    Set.ncard (skipOrthogonalLayer h (skipTopLevel h)) = (maxCount h) ^ 2 := by
  classical
  have heq : (skipOrthogonalLayer h (skipTopLevel h)).toFinset =
      (Finset.univ.filter fun s : S ↦ h s = skipTopLevel h) ×ˢ
        (Finset.univ.filter fun s : S ↦ h s = skipTopLevel h) := by
    ext ⟨u, v⟩
    simp only [Set.mem_toFinset, mem_skipOrthogonalLayer_iff, Finset.mem_product,
      Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hu, hv⟩ ↦ ⟨le_antisymm (le_skipTopLevel h u) hu,
      le_antisymm (le_skipTopLevel h v) hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu.ge, hv.ge⟩⟩
  rw [Set.ncard_eq_toFinset_card', heq, Finset.card_product, maxCount_def, sq]

end MaxCountDefs

/-- `skipTopLevel` is invariant under precomposition with an equivalence. -/
theorem skipTopLevel_comp_equiv {S T : Type*} [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (e : S ≃ T) (h : T → ℕ) : skipTopLevel (h ∘ e) = skipTopLevel h := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := exists_eq_skipTopLevel (h ∘ e)
    rw [← hs]
    exact le_skipTopLevel h (e s)
  · obtain ⟨t, ht⟩ := exists_eq_skipTopLevel h
    rw [← ht, ← e.apply_symm_apply t]
    exact le_skipTopLevel (h ∘ e) (e.symm t)

/-- `maxCount` is invariant under precomposition with an equivalence. -/
theorem maxCount_comp_equiv {S T : Type*} [Fintype S] [Nonempty S] [Fintype T] [Nonempty T]
    (e : S ≃ T) (h : T → ℕ) : maxCount (h ∘ e) = maxCount h := by
  classical
  rw [maxCount_def, maxCount_def]
  refine Finset.card_bij (fun s _ ↦ e s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hs ⊢
    rw [← skipTopLevel_comp_equiv e h, hs]
  · intro s₁ _ s₂ _ h12
    exact e.injective h12
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      e.apply_symm_apply, skipTopLevel_comp_equiv]
    exact ht

section InductiveRecurrence

private noncomputable def snocMeasEquiv (n : ℕ) :
    (Fin (n + 1 + 1) → ℕ) ≃ᵐ ℕ × (Fin (n + 1) → ℕ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1 + 1) ↦ ℕ) (Fin.last (n + 1))

private lemma snocMeasEquiv_symm_last (n x : ℕ) (ω : Fin (n + 1) → ℕ) :
    (snocMeasEquiv n).symm (x, ω) (Fin.last (n + 1)) = x := by
  simp [snocMeasEquiv]

private lemma snocMeasEquiv_symm_castSucc (n x : ℕ) (ω : Fin (n + 1) → ℕ) (j : Fin (n + 1)) :
    (snocMeasEquiv n).symm (x, ω) j.castSucc = ω j := by
  have h : (snocMeasEquiv n).symm (x, ω) ((Fin.last (n + 1)).succAbove j) = ω j := by
    rw [snocMeasEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1 + 1) ↦ ℕ)
      (Fin.last (n + 1)) x ω j
  simpa [Fin.succAbove_last] using h

private lemma measurePreserving_snocMeasEquiv (n : ℕ) (p : ℝ) :
    MeasurePreserving (snocMeasEquiv n) (canonicalSkipMeasure (Fin (n + 1 + 1)) p)
      ((skipGeomMeasure p).prod (canonicalSkipMeasure (Fin (n + 1)) p)) := by
  rw [canonicalSkipMeasure_def, canonicalSkipMeasure_def]
  exact MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1 + 1) ↦ skipGeomMeasure p) (Fin.last (n + 1))

private lemma skipTopLevel_snocMeasEquiv_symm (n x : ℕ) (ω : Fin (n + 1) → ℕ) :
    skipTopLevel ((snocMeasEquiv n).symm (x, ω)) = max (skipTopLevel ω) x := by
  refine le_antisymm ?_ ?_
  · rw [skipTopLevel_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [snocMeasEquiv_symm_last]
      exact le_max_right _ _
    · rw [snocMeasEquiv_symm_castSucc]
      exact (le_skipTopLevel ω j).trans (le_max_left _ _)
  · refine max_le ?_ ?_
    · obtain ⟨j, hj⟩ := exists_eq_skipTopLevel ω
      rw [← hj, ← snocMeasEquiv_symm_castSucc n x ω j]
      exact le_skipTopLevel _ j.castSucc
    · calc
        x = (snocMeasEquiv n).symm (x, ω) (Fin.last (n + 1)) :=
          (snocMeasEquiv_symm_last n x ω).symm
        _ ≤ skipTopLevel ((snocMeasEquiv n).symm (x, ω)) := le_skipTopLevel _ _

private lemma maxCount_snocMeasEquiv_symm_of_gt {n x : ℕ} {ω : Fin (n + 1) → ℕ}
    (hx : skipTopLevel ω < x) :
    maxCount ((snocMeasEquiv n).symm (x, ω)) = 1 := by
  classical
  rw [maxCount_def, skipTopLevel_snocMeasEquiv_symm, max_eq_right hx.le]
  have hfilter : (Finset.univ.filter fun i : Fin (n + 1 + 1) ↦
      (snocMeasEquiv n).symm (x, ω) i = x) = {Fin.last (n + 1)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [snocMeasEquiv_symm_last]
    · simp only [snocMeasEquiv_symm_castSucc, Fin.castSucc_ne_last, iff_false]
      exact Nat.ne_of_lt ((le_skipTopLevel ω j).trans_lt hx)
  rw [hfilter, Finset.card_singleton]

private lemma maxCount_snocMeasEquiv_symm_of_eq {n x : ℕ} {ω : Fin (n + 1) → ℕ}
    (hx : x = skipTopLevel ω) :
    maxCount ((snocMeasEquiv n).symm (x, ω)) = maxCount ω + 1 := by
  classical
  subst hx
  rw [maxCount_def, maxCount_def, skipTopLevel_snocMeasEquiv_symm, max_self]
  let S₀ : Finset (Fin (n + 1 + 1)) :=
    (Finset.univ.filter fun j : Fin (n + 1) ↦ ω j = skipTopLevel ω).image Fin.castSucc
  have hnotmem : Fin.last (n + 1) ∉ S₀ := by
    simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and]
    intro j _
    exact Fin.castSucc_ne_last j
  have hfilter : (Finset.univ.filter fun i : Fin (n + 1 + 1) ↦
      (snocMeasEquiv n).symm (skipTopLevel ω, ω) i = skipTopLevel ω) =
      insert (Fin.last (n + 1)) S₀ := by
    ext i
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [snocMeasEquiv_symm_last]
    · simp only [snocMeasEquiv_symm_castSucc, Fin.castSucc_ne_last, false_or]
      constructor
      · intro hj
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j', hj', hjj⟩
        cases Fin.castSucc_injective (n + 1) hjj
        exact hj'
  rw [hfilter, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1)), add_comm]

private lemma maxCount_snocMeasEquiv_symm_of_lt {n x : ℕ} {ω : Fin (n + 1) → ℕ}
    (hx : x < skipTopLevel ω) :
    maxCount ((snocMeasEquiv n).symm (x, ω)) = maxCount ω := by
  classical
  rw [maxCount_def, maxCount_def, skipTopLevel_snocMeasEquiv_symm, max_eq_left hx.le]
  let S₀ : Finset (Fin (n + 1 + 1)) :=
    (Finset.univ.filter fun j : Fin (n + 1) ↦ ω j = skipTopLevel ω).image Fin.castSucc
  have hfilter : (Finset.univ.filter fun i : Fin (n + 1 + 1) ↦
      (snocMeasEquiv n).symm (x, ω) i = skipTopLevel ω) = S₀ := by
    ext i
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [snocMeasEquiv_symm_last, hx.ne]
    · simp only [snocMeasEquiv_symm_castSucc]
      constructor
      · intro hj
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j', hj', hjj⟩
        cases Fin.castSucc_injective (n + 1) hjj
        exact hj'
  rw [hfilter, Finset.card_image_of_injective _ (Fin.castSucc_injective (n + 1))]

/-- Tail-weighted maximum-level probability
`t = ∑' ℓ : ℕ, (canonicalSkipMeasure (Fin (n + 1)) p).real {ω | skipTopLevel ω = ℓ} * p ^ ℓ`
from Lemma 3. -/
def maxLevelTailProb (n : ℕ) (p : ℝ) : ℝ :=
  ∑' ℓ : ℕ, (canonicalSkipMeasure (Fin (n + 1)) p).real {ω | skipTopLevel ω = ℓ} * p ^ ℓ

/-- Definitional equation for `maxLevelTailProb`. -/
lemma maxLevelTailProb_def (n : ℕ) (p : ℝ) :
    maxLevelTailProb n p =
      ∑' ℓ : ℕ, (canonicalSkipMeasure (Fin (n + 1)) p).real {ω | skipTopLevel ω = ℓ} * p ^ ℓ := by
  rfl

private lemma integrable_pow_skipTopLevel (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    Integrable (fun ω : Fin (n + 1) → ℕ ↦ p ^ (skipTopLevel ω))
      (canonicalSkipMeasure (Fin (n + 1)) p) := by
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable (measurable_of_countable _)) 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg hp₀.le _)]
  exact pow_le_one₀ hp₀.le hp₁.le

/-- Integral representation `maxLevelTailProb n p = ∫ ω, p ^ (skipTopLevel ω) ∂μ`. -/
theorem maxLevelTailProb_eq_integral (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    maxLevelTailProb n p =
      ∫ ω, p ^ (skipTopLevel ω) ∂canonicalSkipMeasure (Fin (n + 1)) p := by
  let μ := canonicalSkipMeasure (Fin (n + 1)) p
  have hint := integrable_pow_skipTopLevel n hp₀ hp₁
  have hunion : (⋃ ℓ : ℕ, {ω : Fin (n + 1) → ℕ | skipTopLevel ω = ℓ}) = Set.univ := by
    ext ω; simp
  have hsum := MeasureTheory.hasSum_integral_iUnion (μ := μ)
    (s := fun ℓ : ℕ ↦ {ω : Fin (n + 1) → ℕ | skipTopLevel ω = ℓ})
    (fun _ ↦ MeasurableSet.of_discrete)
    (fun i j hij ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hij (h₁.symm.trans h₂))
    (by rw [hunion]; exact hint.integrableOn)
  rw [hunion, MeasureTheory.setIntegral_univ] at hsum
  rw [maxLevelTailProb_def, ← hsum.tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  have hcongr : Set.EqOn (fun ω : Fin (n + 1) → ℕ ↦ p ^ (skipTopLevel ω))
      (fun _ ↦ p ^ ℓ) {ω | skipTopLevel ω = ℓ} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    dsimp only
    rw [hω]
  rw [MeasureTheory.setIntegral_congr_fun MeasurableSet.of_discrete hcongr,
    MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]

/-- `maxLevelTailProb n p ∈ [0, 1]` whenever `0 < p < 1`. -/
theorem maxLevelTailProb_mem_Icc (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    maxLevelTailProb n p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [maxLevelTailProb_eq_integral n hp₀ hp₁]
  refine ⟨MeasureTheory.integral_nonneg fun ω ↦ pow_nonneg hp₀.le _, ?_⟩
  have hle : ∫ ω, p ^ (skipTopLevel ω) ∂canonicalSkipMeasure (Fin (n + 1)) p ≤
      ∫ _ : Fin (n + 1) → ℕ, (1 : ℝ) ∂canonicalSkipMeasure (Fin (n + 1)) p :=
    MeasureTheory.integral_mono (integrable_pow_skipTopLevel n hp₀ hp₁) (integrable_const 1)
      fun ω ↦ pow_le_one₀ hp₀.le hp₁.le
  simpa using hle

private lemma skipGeomMeasure_real_Iio {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) :
    (skipGeomMeasure p).real (Set.Iio ℓ) = 1 - p ^ ℓ := by
  have hunion : Set.Iio ℓ ∪ Set.Ici ℓ = Set.univ := Set.Iio_union_Ici
  have hdisj : Disjoint (Set.Iio ℓ) (Set.Ici ℓ) := Set.Iio_disjoint_Ici le_rfl
  have hsum := MeasureTheory.measureReal_union (μ := skipGeomMeasure p) hdisj
    MeasurableSet.of_discrete
  rw [hunion, probReal_univ, skipGeomMeasure_real_Ici hp₀ hp₁ ℓ] at hsum
  linarith

private lemma integral_step_three_cases (a b c : ℝ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) :
    ∫ x : ℕ, (if ℓ < x then a else if x = ℓ then b else c) ∂skipGeomMeasure p =
      a * (p * p ^ ℓ) + b * ((1 - p) * p ^ ℓ) + c * (1 - p ^ ℓ) := by
  let f : ℕ → ℝ := fun x ↦ if ℓ < x then a else if x = ℓ then b else c
  have hf_int : Integrable f (skipGeomMeasure p) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
      (max |a| (max |b| |c|)) (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]
    split_ifs
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hpart : (Set.Ici (ℓ + 1)) ∪ ({ℓ} ∪ Set.Iio ℓ) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Iio, Set.mem_univ,
      iff_true]
    omega
  have hdisj1 : Disjoint (Set.Ici (ℓ + 1)) ({ℓ} ∪ Set.Iio ℓ) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Iio] at hx₁ hx₂
    omega
  have hdisj2 : Disjoint ({ℓ} : Set ℕ) (Set.Iio ℓ) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.mem_singleton_iff, Set.mem_Iio] at hx₁ hx₂
    omega
  rw [← MeasureTheory.setIntegral_univ, ← hpart,
    MeasureTheory.setIntegral_union hdisj1 MeasurableSet.of_discrete
      hf_int.integrableOn hf_int.integrableOn,
    MeasureTheory.setIntegral_union hdisj2 MeasurableSet.of_discrete
      hf_int.integrableOn hf_int.integrableOn]
  have h1 : ∫ x in Set.Ici (ℓ + 1), f x ∂skipGeomMeasure p = a * (p * p ^ ℓ) := by
    have hcongr : Set.EqOn f (fun _ ↦ a) (Set.Ici (ℓ + 1)) := by
      intro x hx
      rw [Set.mem_Ici] at hx
      dsimp only [f]
      split_ifs <;> first | rfl | omega
    rw [MeasureTheory.setIntegral_congr_fun MeasurableSet.of_discrete hcongr,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm,
      skipGeomMeasure_real_Ici hp₀ hp₁ (ℓ + 1), pow_succ']
  have h2 : ∫ x in ({ℓ} : Set ℕ), f x ∂skipGeomMeasure p = b * ((1 - p) * p ^ ℓ) := by
    have hcongr : Set.EqOn f (fun _ ↦ b) ({ℓ} : Set ℕ) := by
      intro x hx
      simp only [f, Set.mem_singleton_iff] at hx ⊢
      subst hx
      simp
    rw [MeasureTheory.setIntegral_congr_fun MeasurableSet.of_discrete hcongr,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm,
      skipGeomMeasure_real_singleton hp₀ hp₁ ℓ]
  have h3 : ∫ x in Set.Iio ℓ, f x ∂skipGeomMeasure p = c * (1 - p ^ ℓ) := by
    have hcongr : Set.EqOn f (fun _ ↦ c) (Set.Iio ℓ) := by
      intro x hx
      rw [Set.mem_Iio] at hx
      dsimp only [f]
      split_ifs <;> first | rfl | omega
    rw [MeasureTheory.setIntegral_congr_fun MeasurableSet.of_discrete hcongr,
      MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm,
      skipGeomMeasure_real_Iio hp₀ hp₁ ℓ]
  rw [h1, h2, h3, add_assoc]

/-- Three-case inductive recurrence identity for `E[Y_{n+2}]` (`\label{thm:maxelems}`,
`appendix.tex:454`). -/
theorem expected_maxCount_succ_eq (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω', (maxCount ω' : ℝ) ∂canonicalSkipMeasure (Fin (n + 1 + 1)) p =
      ∫ ω, ((1 - (maxCount ω : ℝ) * p) * p ^ (skipTopLevel ω) + (maxCount ω : ℝ))
        ∂canonicalSkipMeasure (Fin (n + 1)) p := by
  have hmp := measurePreserving_snocMeasEquiv n p
  let g : ℕ × (Fin (n + 1) → ℕ) → ℝ := fun z ↦ (maxCount ((snocMeasEquiv n).symm z) : ℝ)
  have hcomp : (fun ω' : Fin (n + 1 + 1) → ℕ ↦ (maxCount ω' : ℝ)) = g ∘ snocMeasEquiv n := by
    ext ω'; simp [g]
  rw [hcomp]
  change ∫ ω', g (snocMeasEquiv n ω') ∂canonicalSkipMeasure (Fin (n + 1 + 1)) p = _
  rw [hmp.integral_comp' g]
  have hint_prod : Integrable g
      ((skipGeomMeasure p).prod (canonicalSkipMeasure (Fin (n + 1)) p)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
      (Fintype.card (Fin (n + 1 + 1)) : ℝ) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_natCast]
    exact Nat.cast_le.mpr (maxCount_le_card _)
  rw [MeasureTheory.integral_prod_symm g hint_prod]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hinner : (fun x : ℕ ↦ g (x, ω)) =
      fun x : ℕ ↦ if skipTopLevel ω < x then (1 : ℝ)
        else if x = skipTopLevel ω then (maxCount ω : ℝ) + 1
        else (maxCount ω : ℝ) := by
    ext x
    dsimp only [g]
    split_ifs with hgt heq
    · simp [maxCount_snocMeasEquiv_symm_of_gt hgt]
    · simp [maxCount_snocMeasEquiv_symm_of_eq heq]
    · have hlt : x < skipTopLevel ω := lt_of_le_of_ne (not_lt.mp hgt) heq
      simp [maxCount_snocMeasEquiv_symm_of_lt hlt]
  rw [hinner, integral_step_three_cases _ _ _ hp₀ hp₁ (skipTopLevel ω)]
  ring

/-- Three-case inductive recurrence identity for `E[Y_{n+2}^2]` (`\label{thm:maxelems}`,
`appendix.tex:472`). -/
theorem expected_maxCount_sq_succ_eq (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω', ((maxCount ω' : ℝ) ^ 2) ∂canonicalSkipMeasure (Fin (n + 1 + 1)) p =
      ∫ ω, ((-(maxCount ω : ℝ) ^ 2 * p - 1 + 2 * (maxCount ω : ℝ)) * p ^ (skipTopLevel ω) +
          2 * ((1 - (maxCount ω : ℝ) * p) * p ^ (skipTopLevel ω) + (maxCount ω : ℝ)) +
          (maxCount ω : ℝ) ^ 2 - 2 * (maxCount ω : ℝ))
        ∂canonicalSkipMeasure (Fin (n + 1)) p := by
  have hmp := measurePreserving_snocMeasEquiv n p
  let g : ℕ × (Fin (n + 1) → ℕ) → ℝ := fun z ↦ (maxCount ((snocMeasEquiv n).symm z) : ℝ) ^ 2
  have hcomp : (fun ω' : Fin (n + 1 + 1) → ℕ ↦ (maxCount ω' : ℝ) ^ 2) =
      g ∘ snocMeasEquiv n := by
    ext ω'; simp [g]
  rw [hcomp]
  change ∫ ω', g (snocMeasEquiv n ω') ∂canonicalSkipMeasure (Fin (n + 1 + 1)) p = _
  rw [hmp.integral_comp' g]
  have hint_prod : Integrable g
      ((skipGeomMeasure p).prod (canonicalSkipMeasure (Fin (n + 1)) p)) := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
      ((Fintype.card (Fin (n + 1 + 1)) : ℝ) ^ 2) (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : (maxCount ((snocMeasEquiv n).symm z) : ℝ) ≤ Fintype.card (Fin (n + 1 + 1)) :=
      Nat.cast_le.mpr (maxCount_le_card _)
    nlinarith [Nat.cast_nonneg (α := ℝ) (maxCount ((snocMeasEquiv n).symm z))]
  rw [MeasureTheory.integral_prod_symm g hint_prod]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hinner : (fun x : ℕ ↦ g (x, ω)) =
      fun x : ℕ ↦ if skipTopLevel ω < x then (1 : ℝ) ^ 2
        else if x = skipTopLevel ω then ((maxCount ω : ℝ) + 1) ^ 2
        else (maxCount ω : ℝ) ^ 2 := by
    ext x
    dsimp only [g]
    split_ifs with hgt heq
    · simp [maxCount_snocMeasEquiv_symm_of_gt hgt]
    · simp [maxCount_snocMeasEquiv_symm_of_eq heq]
    · have hlt : x < skipTopLevel ω := lt_of_le_of_ne (not_lt.mp hgt) heq
      simp [maxCount_snocMeasEquiv_symm_of_lt hlt]
  rw [hinner, integral_step_three_cases _ _ _ hp₀ hp₁ (skipTopLevel ω)]
  ring

end InductiveRecurrence

section MomentBounds

private lemma canonicalSkipMeasure_real_pi_univ {S : Type*} [Fintype S] (p : ℝ)
    (E : S → Set ℕ) :
    (canonicalSkipMeasure S p).real (Set.pi Set.univ E) =
      ∏ s : S, (skipGeomMeasure p).real (E s) := by
  rw [canonicalSkipMeasure_def, MeasureTheory.measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  rfl

private lemma skipGeomMeasure_real_Iic {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (ℓ : ℕ) :
    (skipGeomMeasure p).real (Set.Iic ℓ) = 1 - p ^ (ℓ + 1) := by
  have heq : Set.Iic ℓ = Set.Iio (ℓ + 1) := by
    ext x; simp
  rw [heq, skipGeomMeasure_real_Iio hp₀ hp₁ (ℓ + 1)]

private lemma prob_eq_skipTopLevel_single (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (i : Fin (n + 1)) :
    (canonicalSkipMeasure (Fin (n + 1)) p).real
      {ω : Fin (n + 1) → ℕ | ω i = skipTopLevel ω} =
      ∑' ℓ : ℕ, (1 - p) * p ^ ℓ * (1 - p ^ (ℓ + 1)) ^ n := by
  let μ := canonicalSkipMeasure (Fin (n + 1)) p
  let E : ℕ → Set (Fin (n + 1) → ℕ) :=
    fun ℓ ↦ Set.pi Set.univ (fun j ↦ if j = i then {ℓ} else Set.Iic ℓ)
  have hunion : {ω : Fin (n + 1) → ℕ | ω i = skipTopLevel ω} = ⋃ ℓ : ℕ, E ℓ := by
    ext ω
    simp only [Set.mem_ofPred_eq, eq_skipTopLevel_iff_forall_le, Set.mem_iUnion, E,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hmax
      refine ⟨ω i, fun j ↦ ?_⟩
      split_ifs with hji
      · simp [hji]
      · exact hmax j
    · rintro ⟨ℓ, hℓ⟩ j
      have hi : ω i = ℓ := by simpa using hℓ i
      rw [hi]
      by_cases hji : j = i
      · simp [hji, hi]
      · simpa [hji] using hℓ j
  have hdisj : Pairwise (Disjoint on E) := by
    intro ℓ₁ ℓ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    simp only [E, Set.mem_pi, Set.mem_univ, forall_true_left] at h₁ h₂
    have hi₁ : ω i = ℓ₁ := by simpa using h₁ i
    have hi₂ : ω i = ℓ₂ := by simpa using h₂ i
    exact hne (hi₁.symm.trans hi₂)
  have hsum := MeasureTheory.hasSum_integral_iUnion (μ := μ) (f := fun _ ↦ (1 : ℝ))
    (fun _ ↦ MeasurableSet.of_discrete) hdisj ((integrable_const (1 : ℝ)).integrableOn)
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at hsum
  rw [hunion, ← hsum.tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  change (canonicalSkipMeasure (Fin (n + 1)) p).real (E ℓ) = _
  rw [canonicalSkipMeasure_real_pi_univ]
  have hprod : ∏ j : Fin (n + 1), (skipGeomMeasure p).real (if j = i then {ℓ} else Set.Iic ℓ) =
      (skipGeomMeasure p).real {ℓ} *
        ∏ j ∈ Finset.univ.erase i, (skipGeomMeasure p).real (Set.Iic ℓ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)]
  rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel,
    skipGeomMeasure_real_singleton hp₀ hp₁ ℓ, skipGeomMeasure_real_Iic hp₀ hp₁ ℓ]

private lemma prob_eq_skipTopLevel_pair (k : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {i j : Fin (k + 2)} (hij : i ≠ j) :
    (canonicalSkipMeasure (Fin (k + 2)) p).real
      {ω : Fin (k + 2) → ℕ | ω i = skipTopLevel ω ∧ ω j = skipTopLevel ω} =
      ∑' ℓ : ℕ, ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ k := by
  let μ := canonicalSkipMeasure (Fin (k + 2)) p
  let E : ℕ → Set (Fin (k + 2) → ℕ) :=
    fun ℓ ↦ Set.pi Set.univ (fun r ↦ if r = i ∨ r = j then {ℓ} else Set.Iic ℓ)
  have hunion : {ω : Fin (k + 2) → ℕ | ω i = skipTopLevel ω ∧ ω j = skipTopLevel ω} =
      ⋃ ℓ : ℕ, E ℓ := by
    ext ω
    simp only [Set.mem_ofPred_eq, eq_skipTopLevel_iff_forall_le, Set.mem_iUnion, E,
      Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨hi, hj⟩
      refine ⟨ω i, fun r ↦ ?_⟩
      split_ifs with hr
      · rcases hr with rfl | rfl
        · simp
        · simp only [Set.mem_singleton_iff]
          exact le_antisymm (hi r) (hj i)
      · exact hi r
    · rintro ⟨ℓ, hℓ⟩
      have hi : ω i = ℓ := by simpa using hℓ i
      have hj : ω j = ℓ := by simpa using hℓ j
      refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · rw [hi]
        by_cases hr : r = i ∨ r = j
        · rcases hr with rfl | rfl <;> simp [hi, hj]
        · simpa [hr] using hℓ r
      · rw [hj]
        by_cases hr : r = i ∨ r = j
        · rcases hr with rfl | rfl <;> simp [hi, hj]
        · simpa [hr] using hℓ r
  have hdisj : Pairwise (Disjoint on E) := by
    intro ℓ₁ ℓ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    simp only [E, Set.mem_pi, Set.mem_univ, forall_true_left] at h₁ h₂
    have hi₁ : ω i = ℓ₁ := by simpa using h₁ i
    have hi₂ : ω i = ℓ₂ := by simpa using h₂ i
    exact hne (hi₁.symm.trans hi₂)
  have hsum := MeasureTheory.hasSum_integral_iUnion (μ := μ) (f := fun _ ↦ (1 : ℝ))
    (fun _ ↦ MeasurableSet.of_discrete) hdisj ((integrable_const (1 : ℝ)).integrableOn)
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one] at hsum
  rw [hunion, ← hsum.tsum_eq]
  refine tsum_congr fun ℓ ↦ ?_
  change (canonicalSkipMeasure (Fin (k + 2)) p).real (E ℓ) = _
  rw [canonicalSkipMeasure_real_pi_univ]
  have hprod : ∏ r : Fin (k + 2),
      (skipGeomMeasure p).real (if r = i ∨ r = j then {ℓ} else Set.Iic ℓ) =
      (skipGeomMeasure p).real {ℓ} ^ 2 * (skipGeomMeasure p).real (Set.Iic ℓ) ^ k := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [true_or, or_true, ↓reduceIte]
    have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
        (skipGeomMeasure p).real (if r = i ∨ r = j then {ℓ} else Set.Iic ℓ) =
        (skipGeomMeasure p).real (Set.Iic ℓ) ^ k := by
      have hcongr : ∀ r ∈ (Finset.univ.erase i).erase j,
          (skipGeomMeasure p).real (if r = i ∨ r = j then {ℓ} else Set.Iic ℓ) =
            (skipGeomMeasure p).real (Set.Iic ℓ) := by
        intro r hr
        rw [Finset.mem_erase, Finset.mem_erase] at hr
        split_ifs with h
        · tauto
        · rfl
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      congr 1
    rw [hrest, sq, mul_assoc]
  rw [hprod, skipGeomMeasure_real_singleton hp₀ hp₁ ℓ, skipGeomMeasure_real_Iic hp₀ hp₁ ℓ]

private lemma integrable_maxCount_fin (n : ℕ) (p : ℝ) :
    Integrable (fun ω : Fin (n + 1) → ℕ ↦ (maxCount ω : ℝ))
      (canonicalSkipMeasure (Fin (n + 1)) p) := by
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable (measurable_of_countable _))
    (Fintype.card (Fin (n + 1)) : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_natCast]
  exact Nat.cast_le.mpr (maxCount_le_card ω)

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcongr : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hcongr, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- Exact closed-form expectation of `maxCount` on `Fin (n + 1) → ℕ` under
`canonicalSkipMeasure (Fin (n + 1)) p`. -/
theorem expected_maxCount_fin_eq (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, (maxCount ω : ℝ) ∂canonicalSkipMeasure (Fin (n + 1)) p =
      ((n + 1 : ℕ) : ℝ) * ∑' ℓ : ℕ, (1 - p) * p ^ ℓ * (1 - p ^ (ℓ + 1)) ^ n := by
  have hcongr : (fun ω : Fin (n + 1) → ℕ ↦ (maxCount ω : ℝ)) =
      fun ω ↦ ∑ i : Fin (n + 1),
        ({ω' : Fin (n + 1) → ℕ | ω' i = skipTopLevel ω'}.indicator
          (1 : (Fin (n + 1) → ℕ) → ℝ) ω) := by
    ext ω
    rw [maxCount_eq_sum_ite, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : ω i = skipTopLevel ω <;> simp [hi]
  rw [hcongr, integral_finset_sum_real Finset.univ]
  · simp only [MeasureTheory.integral_indicator_one MeasurableSet.of_discrete,
      prob_eq_skipTopLevel_single n hp₀ hp₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  · intro i _
    exact (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete

private lemma expected_maxCount_sq_fin_eq (k : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, ((maxCount ω : ℝ) ^ 2) ∂canonicalSkipMeasure (Fin (k + 2)) p =
      ∫ ω, (maxCount ω : ℝ) ∂canonicalSkipMeasure (Fin (k + 2)) p +
        (((k + 2) * (k + 1) : ℕ) : ℝ) *
          ∑' ℓ : ℕ, ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ k := by
  let μ := canonicalSkipMeasure (Fin (k + 2)) p
  have hcongr : (fun ω : Fin (k + 2) → ℕ ↦ (maxCount ω : ℝ) ^ 2) =
      fun ω ↦ (maxCount ω : ℝ) + ∑ i : Fin (k + 2), ∑ j ∈ Finset.univ.erase i,
        ({ω' : Fin (k + 2) → ℕ | ω' i = skipTopLevel ω' ∧
          ω' j = skipTopLevel ω'}.indicator (1 : (Fin (k + 2) → ℕ) → ℝ) ω) := by
    ext ω
    rw [maxCount_eq_sum_ite, Nat.cast_sum, sq, Finset.sum_mul]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hsplit : ∀ i : Fin (k + 2),
        ((if ω i = skipTopLevel ω then (1 : ℝ) else 0) *
          ∑ j : Fin (k + 2), if ω j = skipTopLevel ω then (1 : ℝ) else 0) =
        (if ω i = skipTopLevel ω then (1 : ℝ) else 0) +
          ∑ j ∈ Finset.univ.erase i,
            ({ω' : Fin (k + 2) → ℕ | ω' i = skipTopLevel ω' ∧
              ω' j = skipTopLevel ω'}.indicator (1 : (Fin (k + 2) → ℕ) → ℝ) ω) := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), mul_add]
      congr 1
      · split_ifs <;> ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : ω i = skipTopLevel ω <;> by_cases hj : ω j = skipTopLevel ω <;>
          simp [hi, hj]
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib]
  rw [hcongr, MeasureTheory.integral_add (integrable_maxCount_fin (k + 1) p)]
  · congr 1
    rw [integral_finset_sum_real Finset.univ]
    · have hinner : ∀ i ∈ (Finset.univ : Finset (Fin (k + 2))),
          (∫ ω, ∑ j ∈ Finset.univ.erase i,
            ({ω' : Fin (k + 2) → ℕ | ω' i = skipTopLevel ω' ∧
              ω' j = skipTopLevel ω'}.indicator (1 : (Fin (k + 2) → ℕ) → ℝ) ω) ∂μ) =
            ((k + 1 : ℕ) : ℝ) * ∑' ℓ : ℕ, ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ k := by
        intro i _
        rw [integral_finset_sum_real (Finset.univ.erase i)]
        · have hterm : ∀ j ∈ Finset.univ.erase i,
              (∫ ω, ({ω' : Fin (k + 2) → ℕ | ω' i = skipTopLevel ω' ∧
                ω' j = skipTopLevel ω'}.indicator (1 : (Fin (k + 2) → ℕ) → ℝ) ω) ∂μ) =
                ∑' ℓ : ℕ, ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ k := by
            intro j hj
            rw [MeasureTheory.integral_indicator_one MeasurableSet.of_discrete,
              prob_eq_skipTopLevel_pair k hp₀ hp₁ (Finset.ne_of_mem_erase hj).symm]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          have hsub : k + 2 - 1 = k + 1 := by omega
          rw [hsub, nsmul_eq_mul]
        · intro j _
          exact (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
    · intro i _
      exact integrable_finset_sum_real (Finset.univ.erase i) fun j _ ↦
        (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  · exact integrable_finset_sum_real Finset.univ fun i _ ↦
      integrable_finset_sum_real (Finset.univ.erase i) fun j _ ↦
        (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete

private lemma expected_maxCount_fin_lt (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, (maxCount ω : ℝ) ∂canonicalSkipMeasure (Fin (n + 1)) p < 1 / p := by
  rw [expected_maxCount_fin_eq n hp₀ hp₁]
  have hsumm : Summable fun ℓ : ℕ ↦ (1 - p) * p ^ ℓ * (1 - p ^ (ℓ + 1)) ^ n := by
    refine Summable.of_nonneg_of_le (fun ℓ ↦ ?_) (fun ℓ ↦ ?_)
      ((hasSum_geometric_of_lt_one hp₀.le hp₁).summable.mul_left (1 - p))
    · have h1 : 0 ≤ 1 - p ^ (ℓ + 1) := sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)
      positivity
    · have h1 : (1 - p ^ (ℓ + 1)) ^ n ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)) (sub_le_self 1 (by positivity))
      exact mul_le_of_le_one_right (by positivity) h1
  have hterm : ∀ ℓ : ℕ,
      p * (((n + 1 : ℕ) : ℝ) * ((1 - p) * p ^ ℓ * (1 - p ^ (ℓ + 1)) ^ n)) ≤
        (1 - p ^ (ℓ + 2)) ^ (n + 1) - (1 - p ^ (ℓ + 1)) ^ (n + 1) := by
    intro ℓ
    let a := 1 - p ^ (ℓ + 2)
    let b := 1 - p ^ (ℓ + 1)
    have hb₀ : 0 ≤ b := sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)
    have hba : b ≤ a := by
      dsimp only [a, b]
      have : p ^ (ℓ + 2) ≤ p ^ (ℓ + 1) := pow_le_pow_of_le_one hp₀.le hp₁.le (by omega)
      linarith
    have hdiff : a - b = p * (1 - p) * p ^ ℓ := by
      dsimp only [a, b]
      rw [pow_succ', pow_succ']
      ring
    have hgeom : a ^ (n + 1) - b ^ (n + 1) =
        (a - b) * ∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) := by
      simpa [Nat.add_sub_cancel] using (geom_sum₂_mul a b (n + 1)).symm.trans (mul_comm _ _)
    have hsum_ge : ((n + 1 : ℕ) : ℝ) * b ^ n ≤ ∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) := by
      calc
        ((n + 1 : ℕ) : ℝ) * b ^ n = ∑ _j ∈ Finset.range (n + 1), b ^ n := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hpow : b ^ j * b ^ (n - j) = b ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hj_le]
          rw [← hpow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb₀ hba j) (pow_nonneg hb₀ _)
    rw [hgeom, hdiff]
    calc
      p * (((n + 1 : ℕ) : ℝ) * ((1 - p) * p ^ ℓ * b ^ n)) =
          (p * (1 - p) * p ^ ℓ) * (((n + 1 : ℕ) : ℝ) * b ^ n) := by ring
      _ ≤ (p * (1 - p) * p ^ ℓ) * ∑ j ∈ Finset.range (n + 1), a ^ j * b ^ (n - j) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hpartial : ∀ N : ℕ,
      ∑ ℓ ∈ Finset.range N,
        p * (((n + 1 : ℕ) : ℝ) * ((1 - p) * p ^ ℓ * (1 - p ^ (ℓ + 1)) ^ n)) ≤
        1 - (1 - p) ^ (n + 1) := by
    intro N
    calc
      ∑ ℓ ∈ Finset.range N,
          p * (((n + 1 : ℕ) : ℝ) * ((1 - p) * p ^ ℓ * (1 - p ^ (ℓ + 1)) ^ n)) ≤
          ∑ ℓ ∈ Finset.range N,
            ((1 - p ^ (ℓ + 2)) ^ (n + 1) - (1 - p ^ (ℓ + 1)) ^ (n + 1)) :=
        Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
      _ = (1 - p ^ (N + 1)) ^ (n + 1) - (1 - p) ^ (n + 1) := by
        simpa using Finset.sum_range_sub (fun ℓ ↦ (1 - p ^ (ℓ + 1)) ^ (n + 1)) N
      _ ≤ 1 - (1 - p) ^ (n + 1) := by
        have h1 : (1 - p ^ (N + 1)) ^ (n + 1) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)) (sub_le_self 1 (by positivity))
        linarith
  have htsum_le :
      p * (((n + 1 : ℕ) : ℝ) * ∑' ℓ : ℕ, (1 - p) * p ^ ℓ * (1 - p ^ (ℓ + 1)) ^ n) ≤
        1 - (1 - p) ^ (n + 1) := by
    have hsumm' := (hsumm.mul_left ((n + 1 : ℕ) : ℝ)).mul_left p
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact le_of_tendsto' hsumm'.tendsto_sum_tsum_nat hpartial
  have hpos : 0 < (1 - p) ^ (n + 1) := pow_pos (sub_pos.mpr hp₁) _
  rw [lt_div_iff₀' hp₀]
  linarith

private lemma hasDerivAt_one_sub_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ n) (-(n : ℝ) * (1 - x) ^ (n - 1)) x := by
  induction n with
  | zero => simpa using hasDerivAt_const x (1 : ℝ)
  | succ k ih =>
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hmul := HasDerivAt.mul h1 ih
    have hcongr : ((fun t : ℝ ↦ 1 - t) * fun t : ℝ ↦ (1 - t) ^ k) =
        fun t : ℝ ↦ (1 - t) ^ (k + 1) := by
      ext t; dsimp; rw [pow_succ']
    rw [hcongr] at hmul
    convert hmul using 1
    cases k with
    | zero => simp
    | succ r =>
      push_cast
      rw [pow_succ']
      ring

private lemma antideriv_pair_identity (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + (m + 2 : ℝ) * t) * (1 - t) ^ (m + 2))
      (-((m + 3 : ℝ) * (m + 2 : ℝ) * x * (1 - x) ^ (m + 1))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + (m + 2 : ℝ) * t) (m + 2 : ℝ) x := by
    simpa using (HasDerivAt.const_mul (m + 2 : ℝ) (hasDerivAt_id x)).const_add 1
  have h3 := hasDerivAt_one_sub_pow (m + 2) x
  convert HasDerivAt.mul h1 h3 using 1
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  push_cast
  ring

private lemma pair_kernel_antitoneOn (m : ℕ) :
    AntitoneOn (fun x : ℝ ↦ (m + 3 : ℝ) * (m + 2 : ℝ) * x * (1 - x) ^ (m + 1))
      (Set.Icc (1 / (m + 2 : ℝ)) 1) := by
  have hderiv_all : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (m + 3 : ℝ) * (m + 2 : ℝ) * t * (1 - t) ^ (m + 1))
        ((m + 3 : ℝ) * (m + 2 : ℝ) * (1 - x) ^ m * (1 - (m + 2 : ℝ) * x)) x := by
    intro x
    have ha : HasDerivAt (fun t : ℝ ↦ (m + 3 : ℝ) * (m + 2 : ℝ) * t)
        ((m + 3 : ℝ) * (m + 2 : ℝ)) x := by
      simpa using HasDerivAt.const_mul ((m + 3 : ℝ) * (m + 2 : ℝ)) (hasDerivAt_id x)
    have hb := hasDerivAt_one_sub_pow (m + 1) x
    convert HasDerivAt.mul ha hb using 1
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    push_cast
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
  · exact Continuous.continuousOn (by fun_prop)
  · intro x _
    exact (hderiv_all x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv_all x).deriv]
    have hm_pos : (0 : ℝ) < m + 2 := by positivity
    have hx₁ : 1 ≤ (m + 2 : ℝ) * x := by
      have := (div_lt_iff₀' hm_pos).mp hx.1
      linarith
    have hx₂ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have hnonpos : 1 - (m + 2 : ℝ) * x ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos

private lemma pair_kernel_telescoping_bound (m : ℕ) {a b : ℝ}
    (ha : 1 / (m + 2 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b - a) * ((m + 3 : ℝ) * (m + 2 : ℝ) * b * (1 - b) ^ (m + 1)) ≤
      (1 + (m + 2 : ℝ) * a) * (1 - a) ^ (m + 2) -
        (1 + (m + 2 : ℝ) * b) * (1 - b) ^ (m + 2) := by
  let g : ℝ → ℝ := fun x ↦ (m + 3 : ℝ) * (m + 2 : ℝ) * x * (1 - x) ^ (m + 1)
  let H : ℝ → ℝ := fun x ↦ (1 + (m + 2 : ℝ) * x) * (1 - x) ^ (m + 2)
  have hint_g : IntervalIntegrable g volume a b :=
    (by fun_prop : Continuous g).intervalIntegrable a b
  have hftc : ∫ x in a..b, g x = H a - H b := by
    have hneg : ∫ x in a..b, (-g x) = H b - H a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ antideriv_pair_identity m x) hint_g.neg
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  have hmono : ∫ _ in a..b, g b ≤ ∫ x in a..b, g x := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const hint_g fun x hx ↦ ?_
    dsimp only [g]
    exact pair_kernel_antitoneOn m ⟨ha.trans hx.1, hx.2.trans hb⟩ ⟨ha.trans hab, hb⟩ hx.2
  rw [intervalIntegral.integral_const, smul_eq_mul, hftc] at hmono
  exact hmono

private lemma pair_sum_comb_bound (m : ℕ) {p u : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hpc : 1 / (m + 2 : ℝ) < p) (hu₀ : 0 < u) (hu₁ : u < 1) :
    2 * (1 - 1 / (m + 2 : ℝ)) ^ (m + 2) +
      (1 - u) * ((m + 3 : ℝ) / (m + 2 : ℝ)) * (1 - 1 / (m + 2 : ℝ)) ^ (m + 1) +
      ((m + 3 : ℝ) / (m + 2 : ℝ)) * u ^ 2 / (1 + p) ≤ 2 := by
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu₁.le
  rcases m with _ | _ | _ | _ | k
  · have hdiv_p : u ^ 2 / (1 + p) ≤ (2 / 3 : ℝ) * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; norm_num at hpc; nlinarith [sq_nonneg u]
    have hquad : (1 - u) * (1 / 2 : ℝ) + (2 / 3 : ℝ) * u ^ 2 ≤ 2 / 3 := by nlinarith [sq_nonneg u]
    norm_num; rw [mul_div_assoc]; linarith
  · have hdiv_p : u ^ 2 / (1 + p) ≤ (3 / 4 : ℝ) * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; norm_num at hpc; nlinarith [sq_nonneg u]
    have hquad : (1 - u) * (4 / 9 : ℝ) + (3 / 4 : ℝ) * u ^ 2 ≤ 3 / 4 := by nlinarith [sq_nonneg u]
    norm_num; rw [mul_div_assoc]; linarith
  · have hdiv_p : u ^ 2 / (1 + p) ≤ u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg u]
    have hquad : (1 - u) * (27 / 64 : ℝ) + u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    norm_num; rw [mul_div_assoc]; linarith
  · have hdiv_p : u ^ 2 / (1 + p) ≤ u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg u]
    have hquad : (1 - u) * (256 / 625 : ℝ) + u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    norm_num; rw [mul_div_assoc]; linarith
  · let N : ℕ := k + 6
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let c : ℝ := 1 / (N : ℝ)
    have hc_pos : 0 < c := by positivity
    have hc_lt1 : c < 1 := by
      dsimp only [c]; rw [div_lt_one hN_pos]; exact_mod_cast (by omega : 1 < N)
    have hdiv_p : u ^ 2 / (1 + p) ≤ u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg u]
    have h1c_le1 : (1 - c) ^ (k + 5) ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr hc_lt1.le) (sub_le_self 1 hc_pos.le)
    have hquad : (1 - u) * (1 - c) ^ (k + 5) + u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    have hbern4 : (12 / 5 : ℝ) ≤ (1 + c) ^ N := by
      have hmod : 4 * (N / 4) + N % 4 = N := Nat.div_add_mod N 4
      have hbx : 1 + ((N / 4 : ℕ) : ℝ) * c ≤ (1 + c) ^ (N / 4) :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c) (N / 4)
      have hby : 1 + ((N % 4 : ℕ) : ℝ) * c ≤ (1 + c) ^ (N % 4) :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c) (N % 4)
      let x : ℝ := ((N / 4 : ℕ) : ℝ) * c
      let y : ℝ := ((N % 4 : ℕ) : ℝ) * c
      have hx_nn : 0 ≤ x := by positivity
      have hy_nn : 0 ≤ y := by positivity
      have hxy : 4 * x + y = 1 := by
        have hlin : 4 * x + y = (4 * ((N / 4 : ℕ) : ℝ) + (N % 4 : ℕ)) * c := by
          dsimp only [x, y]; ring
        have hcast : (4 : ℝ) * (N / 4 : ℕ) + (N % 4 : ℕ) = (N : ℝ) := by exact_mod_cast hmod
        rw [hlin, hcast]; dsimp only [c]; exact mul_one_div_cancel hN_pos.ne'
      have hy_le : y ≤ 1 / 2 := by
        dsimp only [y, c]; rw [mul_one_div, div_le_div_iff₀ hN_pos (by norm_num)]
        have hr3 : ((N % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : N % 4 ≤ 3)
        have hN6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 6 ≤ N)
        linarith
      let t : ℝ := 8 * x - 1
      have ht_def : t = 8 * x - 1 := rfl
      have ht0 : 0 ≤ t := by linarith
      have ht1 : t ≤ 1 := by linarith
      have ht2 : t ^ 2 ≤ t := by nlinarith
      have ht3 : t ^ 3 ≤ t := by nlinarith
      have ht4 : t ^ 4 ≤ t := by nlinarith
      have ht5 : t ^ 5 ≤ t := by nlinarith
      have hrat : (1 + x) ^ 4 * (1 + y) = ((9 + t) ^ 4 * (3 - t)) / 8192 := by
        have hx_eq : x = (1 + t) / 8 := by linarith
        have hy_eq : y = (1 - t) / 2 := by linarith
        rw [hx_eq, hy_eq]; ring
      have hpoly : (12 / 5 : ℝ) ≤ ((9 + t) ^ 4 * (3 - t)) / 8192 := by
        linarith [show 5 * ((9 + t) ^ 4 * (3 - t)) - 12 * 8192 =
          111 + 10935 * t - 7290 * t ^ 2 - 1890 * t ^ 3 - 165 * t ^ 4 - 5 * t ^ 5 by ring]
      have hpow4 : (1 + x) ^ 4 * (1 + y) ≤ ((1 + c) ^ (N / 4)) ^ 4 * (1 + c) ^ (N % 4) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hbx 4) hby (by positivity) (by positivity)
      rw [← pow_mul, mul_comm (N / 4) 4, ← pow_add, hmod] at hpow4
      linarith
    have hprod1 : (1 - c) ^ N * (1 + c) ^ N ≤ 1 := by
      rw [← mul_pow, show (1 - c) * (1 + c) = 1 - c ^ 2 by ring]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have hH : 2 * (1 - c) ^ N ≤ 5 / 6 := by
      have h2 := mul_le_mul_of_nonneg_left hbern4 (pow_nonneg (sub_nonneg.mpr hc_lt1.le) N)
      linarith
    let r : ℝ := ((k + 1 + 1 + 1 + 1 : ℕ) + 3 : ℝ) / ((k + 1 + 1 + 1 + 1 : ℕ) + 2 : ℝ)
    have hr_pos : 0 ≤ r := by positivity
    have hr_le : r ≤ 7 / 6 := by
      dsimp only [r]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcast_c : 1 / ((k + 1 + 1 + 1 + 1 : ℕ) + 2 : ℝ) = c := by
      dsimp only [c, N]; push_cast; ring
    have hcast_N : k + 1 + 1 + 1 + 1 + 2 = N := by omega
    have hcast_5 : k + 1 + 1 + 1 + 1 + 1 = k + 5 := by omega
    rw [hcast_c, hcast_N, hcast_5, mul_div_assoc]
    change 2 * (1 - c) ^ N + (1 - u) * r * (1 - c) ^ (k + 5) + r * (u ^ 2 / (1 + p)) ≤ 2
    have hstep1 : r * (u ^ 2 / (1 + p)) ≤ r * u ^ 2 := mul_le_mul_of_nonneg_left hdiv_p hr_pos
    have hstep2 : r * ((1 - u) * (1 - c) ^ (k + 5) + u ^ 2) ≤ 7 / 6 :=
      (mul_le_mul_of_nonneg_left hquad hr_pos).trans (by nlinarith)
    have hfac : (1 - u) * r * (1 - c) ^ (k + 5) + r * u ^ 2 =
        r * ((1 - u) * (1 - c) ^ (k + 5) + u ^ 2) := by ring
    linarith

private lemma pair_sum_bound (m : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    (((m + 3) * (m + 2) : ℕ) : ℝ) *
      ∑' ℓ : ℕ, ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ (m + 1) ≤
      2 * (1 - p) / p ^ 2 := by
  have hm_pos : (0 : ℝ) < m + 2 := by positivity
  let c : ℝ := 1 / (m + 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_lt_one : c < 1 := by
    rw [div_lt_one hm_pos]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let g : ℝ → ℝ := fun x ↦ (m + 3 : ℝ) * (m + 2 : ℝ) * x * (1 - x) ^ (m + 1)
  let H : ℝ → ℝ := fun x ↦ (1 + (m + 2 : ℝ) * x) * (1 - x) ^ (m + 2)
  have hsumm : Summable fun ℓ : ℕ ↦ ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ (m + 1) := by
    have hgeo_sq :=
      (hasSum_geometric_of_lt_one (sq_nonneg p) (pow_lt_one₀ hp₀.le hp₁ two_ne_zero)).summable
    refine Summable.of_nonneg_of_le (fun ℓ ↦ ?_) (fun ℓ ↦ ?_) (hgeo_sq.mul_left ((1 - p) ^ 2))
    · have h1 : 0 ≤ 1 - p ^ (ℓ + 1) := sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)
      positivity
    · have h1 : (1 - p ^ (ℓ + 1)) ^ (m + 1) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)) (sub_le_self 1 (by positivity))
      calc
        ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ (m + 1) ≤ ((1 - p) * p ^ ℓ) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (1 - p) ^ 2 * (p ^ 2) ^ ℓ := by
          rw [mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm ℓ 2]
  suffices hscaled :
      ∑' ℓ : ℕ, (p ^ (ℓ + 1) - p ^ (ℓ + 2)) * g (p ^ (ℓ + 1)) ≤ 2 by
    have hrew : ∀ ℓ : ℕ,
        p ^ 2 * ((((m + 3) * (m + 2) : ℕ) : ℝ) *
          (((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ (m + 1))) =
        (1 - p) * ((p ^ (ℓ + 1) - p ^ (ℓ + 2)) * g (p ^ (ℓ + 1))) := by
      intro ℓ
      dsimp only [g]
      push_cast
      rw [pow_succ', pow_succ']
      ring
    have htsum_eq :
        p ^ 2 * ((((m + 3) * (m + 2) : ℕ) : ℝ) *
          ∑' ℓ : ℕ, ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ (m + 1)) =
        (1 - p) * ∑' ℓ : ℕ, (p ^ (ℓ + 1) - p ^ (ℓ + 2)) * g (p ^ (ℓ + 1)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
      exact tsum_congr hrew
    rw [le_div_iff₀' (sq_pos_of_pos hp₀), htsum_eq]
    have hmul := mul_le_mul_of_nonneg_left hscaled (sub_nonneg.mpr hp₁.le)
    linarith
  have hsumm_g : Summable fun ℓ : ℕ ↦ (p ^ (ℓ + 1) - p ^ (ℓ + 2)) * g (p ^ (ℓ + 1)) := by
    have hrew : (fun ℓ : ℕ ↦ (p ^ (ℓ + 1) - p ^ (ℓ + 2)) * g (p ^ (ℓ + 1))) =
        fun ℓ : ℕ ↦ (p ^ 2 / (1 - p)) * (((m + 3) * (m + 2) : ℕ) : ℝ) *
          (((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ (m + 1)) := by
      ext ℓ
      dsimp only [g]
      push_cast
      rw [pow_succ', pow_succ']
      field_simp [hp₀.ne', (sub_pos.mpr hp₁).ne']
      ring
    rw [hrew]
    exact hsumm.mul_left _
  have hgeom_tail : ∀ L : ℕ,
      ∑' r : ℕ, (p ^ (L + r + 1) - p ^ (L + r + 2)) * g (p ^ (L + r + 1)) ≤
        ((m + 3 : ℝ) / (m + 2 : ℝ)) * ((m + 2 : ℝ) * p ^ (L + 1)) ^ 2 / (1 + p) := by
    intro L
    have hp2_lt : p ^ 2 < 1 := pow_lt_one₀ hp₀.le hp₁ two_ne_zero
    have hgeo : HasSum (fun r : ℕ ↦
        (1 - p) * ((m + 3 : ℝ) * (m + 2 : ℝ) * (p ^ (L + 1)) ^ 2) * (p ^ 2) ^ r)
        (((m + 3 : ℝ) / (m + 2 : ℝ)) * ((m + 2 : ℝ) * p ^ (L + 1)) ^ 2 / (1 + p)) := by
      convert (hasSum_geometric_of_lt_one (sq_nonneg p) hp2_lt).mul_left
        ((1 - p) * ((m + 3 : ℝ) * (m + 2 : ℝ) * (p ^ (L + 1)) ^ 2)) using 1
      have h1p : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
      rw [h1p]
      field_simp [(sub_pos.mpr hp₁).ne', hm_pos.ne', (by positivity : (1 + p) ≠ 0)]
    have hsumm_lhs : Summable fun r : ℕ ↦
        (p ^ (L + r + 1) - p ^ (L + r + 2)) * g (p ^ (L + r + 1)) := by
      have hrew : (fun r : ℕ ↦ (p ^ (L + r + 1) - p ^ (L + r + 2)) * g (p ^ (L + r + 1))) =
          fun r : ℕ ↦ (p ^ (r + L + 1) - p ^ (r + L + 2)) * g (p ^ (r + L + 1)) := by
        ext r
        have h1 : L + r + 1 = r + L + 1 := by omega
        have h2 : L + r + 2 = r + L + 2 := by omega
        rw [h1, h2]
      rw [hrew]
      exact (summable_nat_add_iff L).mpr hsumm_g
    refine le_of_tendsto' hsumm_lhs.tendsto_sum_tsum_nat fun N ↦ ?_
    calc
      ∑ r ∈ Finset.range N, (p ^ (L + r + 1) - p ^ (L + r + 2)) * g (p ^ (L + r + 1)) ≤
          ∑ r ∈ Finset.range N,
            (1 - p) * ((m + 3 : ℝ) * (m + 2 : ℝ) * (p ^ (L + 1)) ^ 2) * (p ^ 2) ^ r := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have h1 : (1 - p ^ (L + r + 1)) ^ (m + 1) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ hp₀.le hp₁.le)) (sub_le_self 1 (by positivity))
        have hpow : p ^ (L + r + 1) = p ^ (L + 1) * p ^ r := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : p ^ (L + r + 2) = p * p ^ (L + r + 1) := by
          rw [pow_succ']
        dsimp only [g]
        rw [hpow2, hpow]
        have hbase_nn : 0 ≤ (1 - p) * ((m + 3 : ℝ) * (m + 2 : ℝ) * (p ^ (L + 1) * p ^ r) ^ 2) := by
          have : 0 ≤ 1 - p := sub_nonneg.mpr hp₁.le
          positivity
        calc
          (p ^ (L + 1) * p ^ r - p * (p ^ (L + 1) * p ^ r)) *
              ((m + 3 : ℝ) * (m + 2 : ℝ) * (p ^ (L + 1) * p ^ r) *
                (1 - p ^ (L + 1) * p ^ r) ^ (m + 1)) =
              ((1 - p) * ((m + 3 : ℝ) * (m + 2 : ℝ) * (p ^ (L + 1) * p ^ r) ^ 2)) *
                (1 - p ^ (L + 1) * p ^ r) ^ (m + 1) := by ring
          _ ≤ ((1 - p) * ((m + 3 : ℝ) * (m + 2 : ℝ) * (p ^ (L + 1) * p ^ r) ^ 2)) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ hbase_nn
              rw [← hpow]
              exact h1
          _ = (1 - p) * ((m + 3 : ℝ) * (m + 2 : ℝ) * (p ^ (L + 1)) ^ 2) * (p ^ 2) ^ r := by
              rw [mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2]
              ring
      _ ≤ ((m + 3 : ℝ) / (m + 2 : ℝ)) * ((m + 2 : ℝ) * p ^ (L + 1)) ^ 2 / (1 + p) :=
        sum_le_hasSum (Finset.range N)
          (fun r _ ↦ by have : 0 ≤ 1 - p := sub_nonneg.mpr hp₁.le; positivity) hgeo
  by_cases hpc : p ≤ c
  · have h0 := hgeom_tail 0
    have hrew0 : (fun r : ℕ ↦ (p ^ (0 + r + 1) - p ^ (0 + r + 2)) * g (p ^ (0 + r + 1))) =
        fun r : ℕ ↦ (p ^ (r + 1) - p ^ (r + 2)) * g (p ^ (r + 1)) := by
      ext r; simp
    rw [hrew0] at h0
    have hu_le : (m + 2 : ℝ) * p ^ (0 + 1) ≤ 1 := by
      simpa [c] using (le_div_iff₀' hm_pos).mp hpc
    have hu_nn : 0 ≤ (m + 2 : ℝ) * p ^ (0 + 1) := by positivity
    have hsq_le : ((m + 2 : ℝ) * p ^ (0 + 1)) ^ 2 ≤ 1 := by nlinarith
    have hratio : (m + 3 : ℝ) / (m + 2 : ℝ) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv :
        ((m + 3 : ℝ) / (m + 2 : ℝ)) * ((m + 2 : ℝ) * p ^ (0 + 1)) ^ 2 / (1 + p) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + p)]
      have hnum : ((m + 3 : ℝ) / (m + 2 : ℝ)) * ((m + 2 : ℝ) * p ^ (0 + 1)) ^ 2 ≤ 3 / 2 :=
        (mul_le_of_le_one_right (by positivity) hsq_le).trans hratio
      nlinarith
    linarith
  · push Not at hpc
    have hex : ∃ ℓ : ℕ, p ^ (ℓ + 2) < c := by
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hp₀.le hp₁
      obtain ⟨N, hN⟩ := Filter.Eventually.exists (htend.eventually (gt_mem_nhds hc_pos))
      exact ⟨N, (pow_le_pow_of_le_one hp₀.le hp₁.le (by omega)).trans_lt hN⟩
    classical
    let ℓ₀ : ℕ := Nat.find hex
    have hℓ₀_lt : p ^ (ℓ₀ + 2) < c := Nat.find_spec hex
    have hℓ₀_ge : c ≤ p ^ (ℓ₀ + 1) := by
      cases hℓ : ℓ₀ with
      | zero => simpa using hpc.le
      | succ k =>
        have hk : ¬ p ^ (k + 2) < c := Nat.find_min hex (by omega)
        simpa [hℓ] using not_lt.mp hk
    rw [← hsumm_g.sum_add_tsum_nat_add (ℓ₀ + 1), Finset.sum_range_succ]
    have hhead : ∑ ℓ ∈ Finset.range ℓ₀, (p ^ (ℓ + 1) - p ^ (ℓ + 2)) * g (p ^ (ℓ + 1)) ≤
        H (p ^ (ℓ₀ + 1)) := by
      have hterm_le : ∀ ℓ ∈ Finset.range ℓ₀,
          (p ^ (ℓ + 1) - p ^ (ℓ + 2)) * g (p ^ (ℓ + 1)) ≤
            H (p ^ (ℓ + 2)) - H (p ^ (ℓ + 1)) := by
        intro ℓ hℓ
        have hℓ_lt : ℓ < ℓ₀ := Finset.mem_range.mp hℓ
        have ha : c ≤ p ^ (ℓ + 2) :=
          hℓ₀_ge.trans (pow_le_pow_of_le_one hp₀.le hp₁.le (by omega))
        have hab : p ^ (ℓ + 2) ≤ p ^ (ℓ + 1) :=
          pow_le_pow_of_le_one hp₀.le hp₁.le (by omega)
        have hb : p ^ (ℓ + 1) ≤ 1 := pow_le_one₀ hp₀.le hp₁.le
        exact pair_kernel_telescoping_bound m ha hab hb
      calc
        ∑ ℓ ∈ Finset.range ℓ₀, (p ^ (ℓ + 1) - p ^ (ℓ + 2)) * g (p ^ (ℓ + 1)) ≤
            ∑ ℓ ∈ Finset.range ℓ₀, (H (p ^ (ℓ + 2)) - H (p ^ (ℓ + 1))) :=
          Finset.sum_le_sum hterm_le
        _ = H (p ^ (ℓ₀ + 1)) - H p := by
          simpa using Finset.sum_range_sub (fun ℓ ↦ H (p ^ (ℓ + 1))) ℓ₀
        _ ≤ H (p ^ (ℓ₀ + 1)) := by
          have hHp : 0 ≤ H p := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp₁.le) _)
          linarith
    have hmid1 : (p ^ (ℓ₀ + 1) - c) * g (p ^ (ℓ₀ + 1)) ≤ H c - H (p ^ (ℓ₀ + 1)) :=
      pair_kernel_telescoping_bound m le_rfl hℓ₀_ge (pow_le_one₀ hp₀.le hp₁.le)
    let u : ℝ := (m + 2 : ℝ) * p ^ (ℓ₀ + 2)
    have hu_pos : 0 < u := by positivity
    have hu_lt_one : u < 1 := by
      have := (lt_div_iff₀' hm_pos).mp hℓ₀_lt
      simpa [u, c] using this
    have hmid2 : (c - p ^ (ℓ₀ + 2)) * g (p ^ (ℓ₀ + 1)) ≤
        (1 - u) * ((m + 3 : ℝ) / (m + 2 : ℝ)) * (1 - c) ^ (m + 1) := by
      have hg_le : g (p ^ (ℓ₀ + 1)) ≤ g c :=
        pair_kernel_antitoneOn m ⟨le_rfl, hc_lt_one.le⟩
          ⟨hℓ₀_ge, pow_le_one₀ hp₀.le hp₁.le⟩ hℓ₀_ge
      have hdiff_c : c - p ^ (ℓ₀ + 2) = (1 - u) * c := by
        dsimp only [u, c]
        field_simp [hm_pos.ne']
      have hgc : c * g c = ((m + 3 : ℝ) / (m + 2 : ℝ)) * (1 - c) ^ (m + 1) := by
        dsimp only [g, c]
        field_simp [hm_pos.ne']
      calc
        (c - p ^ (ℓ₀ + 2)) * g (p ^ (ℓ₀ + 1)) ≤ (c - p ^ (ℓ₀ + 2)) * g c :=
          mul_le_mul_of_nonneg_left hg_le (sub_nonneg.mpr hℓ₀_lt.le)
        _ = (1 - u) * (c * g c) := by rw [hdiff_c]; ring
        _ = (1 - u) * ((m + 3 : ℝ) / (m + 2 : ℝ)) * (1 - c) ^ (m + 1) := by rw [hgc]; ring
    have hmid : (p ^ (ℓ₀ + 1) - p ^ (ℓ₀ + 2)) * g (p ^ (ℓ₀ + 1)) ≤
        H c - H (p ^ (ℓ₀ + 1)) +
          (1 - u) * ((m + 3 : ℝ) / (m + 2 : ℝ)) * (1 - c) ^ (m + 1) := by
      have hsplit : (p ^ (ℓ₀ + 1) - p ^ (ℓ₀ + 2)) * g (p ^ (ℓ₀ + 1)) =
          (p ^ (ℓ₀ + 1) - c) * g (p ^ (ℓ₀ + 1)) + (c - p ^ (ℓ₀ + 2)) * g (p ^ (ℓ₀ + 1)) := by ring
      linarith
    have htail :
        ∑' r : ℕ, (p ^ (r + (ℓ₀ + 1) + 1) - p ^ (r + (ℓ₀ + 1) + 2)) *
          g (p ^ (r + (ℓ₀ + 1) + 1)) ≤
          ((m + 3 : ℝ) / (m + 2 : ℝ)) * u ^ 2 / (1 + p) := by
      have h0 := hgeom_tail (ℓ₀ + 1)
      have hrew_idx :
          (fun r : ℕ ↦ (p ^ (r + (ℓ₀ + 1) + 1) - p ^ (r + (ℓ₀ + 1) + 2)) *
            g (p ^ (r + (ℓ₀ + 1) + 1))) =
          fun r : ℕ ↦ (p ^ (ℓ₀ + 1 + r + 1) - p ^ (ℓ₀ + 1 + r + 2)) *
            g (p ^ (ℓ₀ + 1 + r + 1)) := by
        ext r
        have h1 : r + (ℓ₀ + 1) + 1 = ℓ₀ + 1 + r + 1 := by omega
        have h2 : r + (ℓ₀ + 1) + 2 = ℓ₀ + 1 + r + 2 := by omega
        rw [h1, h2]
      rw [hrew_idx]
      exact h0
    have hHc : H c = 2 * (1 - c) ^ (m + 2) := by
      dsimp only [H, c]
      have hmul : (m + 2 : ℝ) * (1 / (m + 2 : ℝ)) = 1 := mul_one_div_cancel hm_pos.ne'
      rw [hmul]; ring
    have hcomb := pair_sum_comb_bound m hp₀ hp₁ hpc hu_pos hu_lt_one
    rw [← hHc] at hcomb
    linarith

private lemma expected_maxCount_sq_fin_lt (n : ℕ) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, ((maxCount ω : ℝ) ^ 2) ∂canonicalSkipMeasure (Fin (n + 1)) p <
      2 / p ^ 2 - 1 / p := by
  have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp₀
  cases n with
  | zero =>
    have h1 : ∫ ω, ((maxCount ω : ℝ) ^ 2) ∂canonicalSkipMeasure (Fin 1) p = 1 := by simp
    rw [h1, lt_sub_iff_add_lt, lt_div_iff₀' hp2_pos]
    have hp1' : 0 < 1 - p := sub_pos.mpr hp₁
    field_simp [hp₀.ne']
    nlinarith [sq_nonneg p]
  | succ k =>
    rw [expected_maxCount_sq_fin_eq k hp₀ hp₁]
    have hfirst := expected_maxCount_fin_lt (k + 1) hp₀ hp₁
    have hsplit : 2 / p ^ 2 - 1 / p = 1 / p + 2 * (1 - p) / p ^ 2 := by
      field_simp [hp₀.ne']; ring
    rw [hsplit]
    cases k with
    | zero =>
      have hgeom : ∑' ℓ : ℕ, ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ 0 =
          (1 - p) / (1 + p) := by
        have hrew : (fun ℓ : ℕ ↦ ((1 - p) * p ^ ℓ) ^ 2 * (1 - p ^ (ℓ + 1)) ^ 0) =
            fun ℓ : ℕ ↦ (1 - p) ^ 2 * (p ^ 2) ^ ℓ := by
          ext ℓ; rw [pow_zero, mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm ℓ 2]
        rw [hrew, tsum_mul_left,
          (hasSum_geometric_of_lt_one (sq_nonneg p) (pow_lt_one₀ hp₀.le hp₁ two_ne_zero)).tsum_eq]
        have h1p : 1 - p ^ 2 = (1 - p) * (1 + p) := by ring
        rw [h1p]
        field_simp [(sub_pos.mpr hp₁).ne', (by positivity : (1 + p) ≠ 0)]
      rw [hgeom]
      have h2lt : (((0 + 2) * (0 + 1) : ℕ) : ℝ) * ((1 - p) / (1 + p)) <
          2 * (1 - p) / p ^ 2 := by
        push_cast
        have h1p_pos : 0 < 1 + p := by linarith
        have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp₁
        rw [mul_div_assoc', div_lt_div_iff₀ h1p_pos hp2_pos]
        nlinarith [sq_nonneg p, sq_nonneg (1 - p)]
      linarith
    | succ m =>
      have hpair := pair_sum_bound m hp₀ hp₁
      linarith

private lemma integral_maxCount_pow_eq_fin (S : Type*) [Fintype S] [Nonempty S] (p : ℝ) (d : ℕ) :
    ∃ m : ℕ, ∫ ω, ((maxCount ω : ℝ) ^ d) ∂canonicalSkipMeasure S p =
      ∫ ω', ((maxCount ω' : ℝ) ^ d) ∂canonicalSkipMeasure (Fin (m + 1)) p := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := S))
  refine ⟨m, ?_⟩
  have e : Fin (m + 1) ≃ S := (finCongr hm.symm).trans (Fintype.equivFin S).symm
  let me : (Fin (m + 1) → ℕ) ≃ᵐ (S → ℕ) := MeasurableEquiv.piCongrLeft (fun _ : S ↦ ℕ) e
  have hmp : MeasurePreserving me (canonicalSkipMeasure (Fin (m + 1)) p)
      (canonicalSkipMeasure S p) := by
    rw [canonicalSkipMeasure_def, canonicalSkipMeasure_def]
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ : S ↦ skipGeomMeasure p) e
  let g : (S → ℕ) → ℝ := fun ω ↦ (maxCount ω : ℝ) ^ d
  have hcomp : g ∘ me = fun ω' : Fin (m + 1) → ℕ ↦ (maxCount ω' : ℝ) ^ d := by
    ext ω'; dsimp only [g, Function.comp_apply]
    have hme_apply : me ω' = ω' ∘ e.symm := by
      ext s; simp [me, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rw [hme_apply, maxCount_comp_equiv]
  have hint := hmp.integral_comp' g
  change ∫ ω, g ω ∂canonicalSkipMeasure S p = _
  rw [← hint]
  change ∫ ω', (g ∘ me) ω' ∂canonicalSkipMeasure (Fin (m + 1)) p = _
  rw [hcomp]

/-- First-moment bound of Lemma 3: for any finite nonempty index type `S`
and `p ∈ (0, 1)`, the expected number of maximum-height elements is strictly less than `1 / p`. -/
theorem expected_maxCount_lt (S : Type*) [Fintype S] [Nonempty S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, (maxCount ω : ℝ) ∂canonicalSkipMeasure S p < 1 / p := by
  obtain ⟨m, hm⟩ := integral_maxCount_pow_eq_fin S p 1
  simp only [pow_one] at hm
  rw [hm]
  exact expected_maxCount_fin_lt m hp₀ hp₁

/-- Second-moment bound of Lemma 3: for any finite nonempty index type
`S` and `p ∈ (0, 1)`, the expected square of the number of maximum-height elements is strictly
less than `2 / p ^ 2 - 1 / p`. -/
theorem expected_maxCount_sq_lt (S : Type*) [Fintype S] [Nonempty S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, ((maxCount ω : ℝ) ^ 2) ∂canonicalSkipMeasure S p < 2 / p ^ 2 - 1 / p := by
  obtain ⟨m, hm⟩ := integral_maxCount_pow_eq_fin S p 2
  rw [hm]
  exact expected_maxCount_sq_fin_lt m hp₀ hp₁

end MomentBounds

/-! ### 2. Off-Diagonal Rectangular Piece Top Layer (`\label{thm:piecetop}`, Lemma 4) -/

section OffDiagonalPiece

section

variable {R K : Type*} [Fintype R] [Nonempty R] [Fintype K] [Nonempty K]

/-- Number of nodes on the top level `min (skipTopLevel hr) (skipTopLevel hc)` of an
off-diagonal rectangular Skip Orthogonal List piece with row heights `hr` and column heights
`hc`. -/
def rectTopLayerSize (hr : R → ℕ) (hc : K → ℕ) : ℕ :=
  Set.ncard (skipRectLayer hr hc (min (skipTopLevel hr) (skipTopLevel hc)))

/-- Definitional equation for `rectTopLayerSize`. -/
lemma rectTopLayerSize_def (hr : R → ℕ) (hc : K → ℕ) :
    rectTopLayerSize hr hc =
      Set.ncard (skipRectLayer hr hc (min (skipTopLevel hr) (skipTopLevel hc))) := by rfl

/-- Deterministic union bound (`appendix.tex:511-525`): every node on the top level of a
rectangular piece lies in a maximum-height row or a maximum-height column. -/
theorem rectTopLayerSize_le (hr : R → ℕ) (hc : K → ℕ) :
    rectTopLayerSize hr hc ≤ Fintype.card K * maxCount hr + Fintype.card R * maxCount hc := by
  classical
  rw [rectTopLayerSize_def, Set.ncard_eq_toFinset_card']
  let A : Finset (R × K) :=
    (Finset.univ.filter fun i : R ↦ hr i = skipTopLevel hr) ×ˢ Finset.univ
  let B : Finset (R × K) :=
    Finset.univ ×ˢ (Finset.univ.filter fun j : K ↦ hc j = skipTopLevel hc)
  have hsub : (skipRectLayer hr hc (min (skipTopLevel hr) (skipTopLevel hc))).toFinset ⊆ A ∪ B := by
    rintro ⟨i, j⟩ hij
    simp only [Set.mem_toFinset, mem_skipRectLayer_iff] at hij
    simp only [A, B, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true]
    rcases le_total (skipTopLevel hr) (skipTopLevel hc) with hrc | hcr
    · left
      rw [min_eq_left hrc] at hij
      exact le_antisymm (le_skipTopLevel hr i) hij.1
    · right
      rw [min_eq_right hcr] at hij
      exact le_antisymm (le_skipTopLevel hc j) hij.2
  calc
    #(skipRectLayer hr hc (min (skipTopLevel hr) (skipTopLevel hc))).toFinset ≤ #(A ∪ B) :=
      Finset.card_le_card hsub
    _ ≤ #A + #B := Finset.card_union_le A B
    _ = Fintype.card K * maxCount hr + Fintype.card R * maxCount hc := by
      simp [A, B, Finset.card_product, maxCount_def, mul_comm]

end

/-- Expected top-level size of an off-diagonal rectangular piece under independent row and column
geometric heights (`\label{thm:piecetop}`, Lemma 4). -/
theorem expected_rectTopLayerSize_lt (R K : Type*) [Fintype R] [Nonempty R] [Fintype K]
    [Nonempty K] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, (rectTopLayerSize (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ)
      ∂canonicalSkipMeasure (R ⊕ K) p <
      ((Fintype.card K : ℝ) + Fintype.card R) / p := by
  let μ := canonicalSkipMeasure (R ⊕ K) p
  let me : (R ⊕ K → ℕ) ≃ᵐ (R → ℕ) × (K → ℕ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : R ⊕ K ↦ ℕ)
  have hmp : MeasurePreserving me μ
      ((canonicalSkipMeasure R p).prod (canonicalSkipMeasure K p)) := by
    dsimp only [μ]
    rw [canonicalSkipMeasure_def, canonicalSkipMeasure_def, canonicalSkipMeasure_def]
    exact MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : R ⊕ K ↦ skipGeomMeasure p)
  have hint_lhs : Integrable
      (fun ω : R ⊕ K → ℕ ↦ (rectTopLayerSize (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ)) μ := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
      ((Fintype.card R * Fintype.card K : ℕ) : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_natCast]
    refine Nat.cast_le.mpr ?_
    classical
    rw [rectTopLayerSize_def, Set.ncard_eq_toFinset_card']
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_prod R K)
  have hint_inl : Integrable (fun ω : R ⊕ K → ℕ ↦ (maxCount (ω ∘ Sum.inl) : ℝ)) μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
      (Fintype.card R : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_natCast]; exact Nat.cast_le.mpr (maxCount_le_card _))
  have hint_inr : Integrable (fun ω : R ⊕ K → ℕ ↦ (maxCount (ω ∘ Sum.inr) : ℝ)) μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
      (Fintype.card K : ℝ) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_natCast]; exact Nat.cast_le.mpr (maxCount_le_card _))
  have hmono :
      ∫ ω, (rectTopLayerSize (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ) ∂μ ≤
        ∫ ω, ((Fintype.card K : ℝ) * (maxCount (ω ∘ Sum.inl) : ℝ) +
          (Fintype.card R : ℝ) * (maxCount (ω ∘ Sum.inr) : ℝ)) ∂μ := by
    refine MeasureTheory.integral_mono hint_lhs ((hint_inl.const_mul _).add (hint_inr.const_mul _))
      fun ω ↦ ?_
    exact_mod_cast rectTopLayerSize_le (ω ∘ Sum.inl) (ω ∘ Sum.inr)
  rw [MeasureTheory.integral_add (hint_inl.const_mul _) (hint_inr.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
  have hinl_eq :
      ∫ ω, (maxCount (ω ∘ Sum.inl) : ℝ) ∂μ =
        ∫ hr, (maxCount hr : ℝ) ∂canonicalSkipMeasure R p := by
    let g : (R → ℕ) × (K → ℕ) → ℝ := fun z ↦ (maxCount z.1 : ℝ)
    have hint_g : Integrable g ((canonicalSkipMeasure R p).prod (canonicalSkipMeasure K p)) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
        (Fintype.card R : ℝ) (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_natCast]; exact Nat.cast_le.mpr (maxCount_le_card _))
    change ∫ ω, g (me ω) ∂μ = _
    rw [hmp.integral_comp' g, MeasureTheory.integral_prod g hint_g]
    simp [g]
  have hinr_eq :
      ∫ ω, (maxCount (ω ∘ Sum.inr) : ℝ) ∂μ =
        ∫ hc, (maxCount hc : ℝ) ∂canonicalSkipMeasure K p := by
    let g : (R → ℕ) × (K → ℕ) → ℝ := fun z ↦ (maxCount z.2 : ℝ)
    have hint_g : Integrable g ((canonicalSkipMeasure R p).prod (canonicalSkipMeasure K p)) :=
      Integrable.of_bound (Measurable.aestronglyMeasurable (measurable_of_countable _))
        (Fintype.card K : ℝ) (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_natCast]; exact Nat.cast_le.mpr (maxCount_le_card _))
    change ∫ ω, g (me ω) ∂μ = _
    rw [hmp.integral_comp' g, MeasureTheory.integral_prod g hint_g]
    simp [g]
  rw [hinl_eq, hinr_eq] at hmono
  have h1 : (Fintype.card K : ℝ) * (∫ hr, (maxCount hr : ℝ) ∂canonicalSkipMeasure R p) <
      (Fintype.card K : ℝ) / p := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_lt_mul_of_pos_left (expected_maxCount_lt R hp₀ hp₁)
      (Nat.cast_pos.mpr Fintype.card_pos)
  have h2 : (Fintype.card R : ℝ) * (∫ hc, (maxCount hc : ℝ) ∂canonicalSkipMeasure K p) <
      (Fintype.card R : ℝ) / p := by
    rw [div_eq_mul_inv, ← one_div]
    exact mul_lt_mul_of_pos_left (expected_maxCount_lt K hp₀ hp₁)
      (Nat.cast_pos.mpr Fintype.card_pos)
  rw [add_div]
  linarith

/-- Corollary for a Skip Orthogonal List cut of an `n × n` grid into pieces with `|R| + |K| = n - 2`
(`appendix.tex:504, 530`): the expected off-diagonal top-level size is `< n / p`. -/
theorem expected_rectTopLayerSize_lt_of_add_two_eq (R K : Type*) [Fintype R] [Nonempty R]
    [Fintype K] [Nonempty K] {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) {n : ℕ}
    (hn : Fintype.card R + Fintype.card K + 2 = n) :
    ∫ ω, (rectTopLayerSize (ω ∘ Sum.inl) (ω ∘ Sum.inr) : ℝ)
      ∂canonicalSkipMeasure (R ⊕ K) p < (n : ℝ) / p := by
  have hcard : (Fintype.card K : ℝ) + Fintype.card R < (n : ℝ) := by
    have : (Fintype.card R : ℝ) + Fintype.card K + 2 = (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (expected_rectTopLayerSize_lt R K hp₀ hp₁).trans (div_lt_div_of_pos_right hcard hp₀)

end OffDiagonalPiece

/-! ### 3. Whole Skip Orthogonal List Top Layer (`\label{thm:top}`, Lemma 5) -/

section WholeTopLayer

/-- Expected top-level size of a whole 2D Skip Orthogonal List (`\label{thm:top}`, Lemma 5,
`appendix.tex:562-565`): for any finite nonempty key set `S` and `p ∈ (0, 1)`, the expected
cardinality of `skipOrthogonalLayer ω (skipTopLevel ω)` is `< 2 / p ^ 2 - 1 / p`, which is `O(1)`
independent of `|S|`. -/
theorem expected_topLayerSize_lt (S : Type*) [Fintype S] [Nonempty S] {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) :
    ∫ ω, (Set.ncard (skipOrthogonalLayer ω (skipTopLevel ω)) : ℝ)
      ∂canonicalSkipMeasure S p < 2 / p ^ 2 - 1 / p := by
  have hcongr : (fun ω : S → ℕ ↦ (Set.ncard (skipOrthogonalLayer ω (skipTopLevel ω)) : ℝ)) =
      fun ω : S → ℕ ↦ (maxCount ω : ℝ) ^ 2 := by
    ext ω; rw [card_skipOrthogonalLayer_skipTopLevel, Nat.cast_pow]
  rw [hcongr]
  exact expected_maxCount_sq_lt S hp₀ hp₁

end WholeTopLayer

end Papers.arxiv_2310_18446
