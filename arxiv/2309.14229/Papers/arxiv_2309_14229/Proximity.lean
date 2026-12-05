module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "On the expressive power of
   mod-$p$ linear forms on the Boolean cube", arXiv:2309.14229 (v1),
   https://arxiv.org/abs/2309.14229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.BooleanCube
public import PaperLib.InformationTheory.Entropy.Negentropy
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Proximity Measures on Probability Distributions and Boolean Cube Subsets

Formalization of distributional proximity notions (total variation distance, total variation
diameter, correlation, and overlap) and subset pushforward probabilities on the Boolean cube from
Section 1.2 of Thomas Karam's preprint `arXiv:2309.14229v1`.

## Main declarations

- `pmfTV`, `pmfTV_eq_tvDist`, `pmfTV_uniformFintype_sq_le_two_mul_pmfNegentropyReal`,
  `pmfTV_uniformFintype_le_sqrt`, `pmfTVNNReal`, `pmfFamilyDiam`, `pmfDiam`,
  `pmfDiam_eq_sup'_lt`, `pmfCor`, `pmfOverlap`.
- `subsetProb`, `subsetPushPMF`, `subsetTV`, `subsetTVUniform`, `subsetFamilyDiam`, `subsetDiam`,
  `subsetCor`, `subsetOverlap`.

## Source correspondence

- `arXiv:2309.14229v1` (`main.tex`, Section 1.2):
  - `\label{Ways to measure proximity between two probability distributions}` and subset
    pushforward proximity definitions: `pmfTV`, `pmfDiam`, `pmfDiam_eq_sup'_lt`, `pmfCor`,
    `pmfOverlap`, `subsetProb`, `subsetPushPMF`, `subsetTV`, `subsetTVUniform`,
    `subsetFamilyDiam`, `subsetDiam`, `subsetCor`, `subsetOverlap`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal Finset NNReal
open MeasureTheory

namespace Papers.arxiv_2309_14229

open BooleanCube
/-! ### 1. Total Variation, Diameter, Correlation, and Overlap on `PMF` -/

section PMFProximity

variable {D D' κ : Type*}

/-- Total variation distance $\sum_{d \in D} |p(d) - q(d)|$ (with `[0, 2]` $\ell^1$ normalization)
between two `PMF`s on a finite type `D`. -/
noncomputable def pmfTV [Fintype D] (p q : PMF D) : ℝ := ∑ d : D, |(p d).toReal - (q d).toReal|

/-- Definitional unfolding of `pmfTV`. -/
lemma pmfTV_def [Fintype D] (p q : PMF D) :
    pmfTV p q = ∑ d : D, |(p d).toReal - (q d).toReal| := rfl

/-- Total variation distance from a `PMF` to itself is zero. -/
@[simp, grind =]
lemma pmfTV_self [Fintype D] (p : PMF D) : pmfTV p p = 0 := by simp [pmfTV_def]

/-- Symmetry of `pmfTV`. -/
lemma pmfTV_comm [Fintype D] (p q : PMF D) : pmfTV p q = pmfTV q p := by
  simp only [pmfTV_def, abs_sub_comm]

/-- Nonnegativity of `pmfTV`. -/
lemma pmfTV_nonneg [Fintype D] (p q : PMF D) : 0 ≤ pmfTV p q :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Upper bound `pmfTV p q ≤ 2` for probability mass functions on a finite type `D`. -/
lemma pmfTV_le_two [Fintype D] (p q : PMF D) : pmfTV p q ≤ 2 := by
  rw [pmfTV_def]
  calc
    ∑ d : D, |(p d).toReal - (q d).toReal|
        ≤ ∑ d : D, ((p d).toReal + (q d).toReal) := Finset.sum_le_sum fun d _ ↦ by
          simpa [abs_of_nonneg ENNReal.toReal_nonneg] using abs_sub (p d).toReal (q d).toReal
    _ = 2 := by rw [Finset.sum_add_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one]; norm_num

/-- Triangle inequality for `pmfTV`. -/
lemma pmfTV_triangle [Fintype D] (p q r : PMF D) : pmfTV p r ≤ pmfTV p q + pmfTV q r := by
  simp only [pmfTV_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ ↦ abs_sub_le (p d).toReal (q d).toReal (r d).toReal

/-- Pointwise mass difference is bounded by `pmfTV`. -/
lemma abs_toReal_sub_le_pmfTV [Fintype D] (p q : PMF D) (d : D) :
    |(p d).toReal - (q d).toReal| ≤ pmfTV p q :=
  Finset.single_le_sum (f := fun u : D ↦ |(p u).toReal - (q u).toReal|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d)

/-- Pointwise mass difference is bounded by half of `pmfTV`. -/
lemma toReal_sub_le_half_pmfTV [Fintype D] (p q : PMF D) (d : D) :
    |(p d).toReal - (q d).toReal| ≤ pmfTV p q / 2 := by
  classical
  have hsum0 : ∑ u : D, ((p u).toReal - (q u).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u : D ↦ (p u).toReal - (q u).toReal) (Finset.mem_univ d)
  rw [hsum0] at hsplit
  have hle_erase : |(p d).toReal - (q d).toReal| ≤
      ∑ u ∈ Finset.univ.erase d, |(p u).toReal - (q u).toReal| := by
    rw [show (p d).toReal - (q d).toReal =
      -∑ u ∈ Finset.univ.erase d, ((p u).toReal - (q u).toReal) by linarith, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hsum_abs := Finset.add_sum_erase Finset.univ
    (fun u : D ↦ |(p u).toReal - (q u).toReal|) (Finset.mem_univ d)
  rw [← pmfTV_def] at hsum_abs
  linarith

/-- Data-processing inequality for `pmfTV` under deterministic maps `f : D → D'`. -/
lemma pmfTV_map_le [Fintype D] [Fintype D'] (p q : PMF D) (f : D → D') :
    pmfTV (p.map f) (q.map f) ≤ pmfTV p q := by
  classical
  rw [pmfTV_def, pmfTV_def]
  have hmap : ∀ (r : PMF D) (y : D'), ((r.map f) y).toReal =
      ∑ x : D, if y = f x then (r x).toReal else 0 := fun r y ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
      by_cases hy : y = f x <;> simp [hy, r.apply_ne_top x]]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  calc
    ∑ y : D', |((p.map f) y).toReal - ((q.map f) y).toReal|
        = ∑ y : D', |∑ x : D, if y = f x then (p x).toReal - (q x).toReal else 0| := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hmap p y, hmap q y, ← Finset.sum_sub_distrib]
          congr 1; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    _ ≤ ∑ y : D', ∑ x : D, |if y = f x then (p x).toReal - (q x).toReal else 0| :=
          Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : D, |(p x).toReal - (q x).toReal| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ ↦ by
            simp [show ∀ y : D', |if y = f x then (p x).toReal - (q x).toReal else 0| =
              if y = f x then |(p x).toReal - (q x).toReal| else 0 from
              fun y ↦ by split_ifs <;> simp]

/-- Bridge between `pmfTV` and `MeasureTheory.tvDist` on a finite measurable
singleton space. -/
theorem pmfTV_eq_tvDist [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (p q : PMF D) : pmfTV p q = MeasureTheory.tvDist p.toMeasure q.toMeasure := by
  classical
  have hreal_set : ∀ (r : PMF D) (A : Set D),
      r.toMeasure.real A = ∑ d : D, if d ∈ A then (r d).toReal else 0 := fun r A ↦ by
    rw [Measure.real, PMF.toMeasure_apply_eq_tsum, tsum_fintype,
      ENNReal.toReal_sum fun d _ ↦ by by_cases hd : d ∈ A <;> simp [hd, r.apply_ne_top d]]
    exact Finset.sum_congr rfl fun d _ ↦ by by_cases hd : d ∈ A <;> simp [hd]
  have h2_eq : ∀ A : Set D, 2 * (p.toMeasure.real A - q.toMeasure.real A) =
      ∑ d : D, if d ∈ A then (p d).toReal - (q d).toReal else -((p d).toReal - (q d).toReal) :=
    fun A ↦ by
      have hsum0 : ∑ d : D, ((p d).toReal - (q d).toReal) = 0 := by
        rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, sub_self]
      have hdiff : p.toMeasure.real A - q.toMeasure.real A =
          ∑ d : D, if d ∈ A then (p d).toReal - (q d).toReal else 0 := by
        rw [hreal_set p A, hreal_set q A, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> ring
      have hsum_split : (∑ d : D, if d ∈ A then (p d).toReal - (q d).toReal else 0) +
          (∑ d : D, if d ∉ A then (p d).toReal - (q d).toReal else 0) = 0 := by
        rw [← Finset.sum_add_distrib, ← hsum0]
        exact Finset.sum_congr rfl fun d _ ↦ by by_cases hd : d ∈ A <;> simp [hd]
      calc
        2 * (p.toMeasure.real A - q.toMeasure.real A)
            = 2 * (∑ d : D, if d ∈ A then (p d).toReal - (q d).toReal else 0) -
                ((∑ d : D, if d ∈ A then (p d).toReal - (q d).toReal else 0) +
                  ∑ d : D, if d ∉ A then (p d).toReal - (q d).toReal else 0) := by
                rw [hdiff, hsum_split, sub_zero]
        _ = ∑ d : D, if d ∈ A then (p d).toReal - (q d).toReal
              else -((p d).toReal - (q d).toReal) := by
                rw [Finset.mul_sum, sub_eq_add_neg, neg_add, ← Finset.sum_neg_distrib,
                  ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                by_cases hd : d ∈ A
                · simp [hd]; ring
                · simp [hd]
  let S : Set D := {d : D | (q d).toReal ≤ (p d).toReal}
  have hS_eq : p.toMeasure.real S - q.toMeasure.real S = pmfTV p q / 2 := by
    have h := h2_eq S
    have hsum : (∑ d : D, if d ∈ S then (p d).toReal - (q d).toReal
        else -((p d).toReal - (q d).toReal)) = pmfTV p q := by
      rw [pmfTV_def]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hd : (q d).toReal ≤ (p d).toReal
      · have hdS : d ∈ S := hd; simp [hdS, abs_of_nonneg (sub_nonneg.mpr hd)]
      · have hdS : d ∉ S := hd; simp [hdS, abs_of_neg (sub_neg.mpr (lt_of_not_ge hd))]
    linarith
  have h2_enn : (2 : ℝ≥0∞) * ENNReal.ofReal (pmfTV p q / 2) = ENNReal.ofReal (pmfTV p q) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  have hetv : MeasureTheory.etvDist p.toMeasure q.toMeasure = ENNReal.ofReal (pmfTV p q) := by
    rw [MeasureTheory.etvDist_eq_two_mul_iSup_sub (by simp)]
    apply le_antisymm
    · refine (mul_le_mul_right (iSup₂_le fun A _ ↦ ?_) 2).trans_eq h2_enn
      have hev_le : p.toMeasure.real A - q.toMeasure.real A ≤ pmfTV p q / 2 := by
        have hle : 2 * (p.toMeasure.real A - q.toMeasure.real A) ≤
            ∑ d : D, |(p d).toReal - (q d).toReal| := by
          rw [h2_eq A]
          refine Finset.sum_le_sum fun d _ ↦ ?_
          by_cases hd : d ∈ A
          · simp only [hd, ↓reduceIte]; exact le_abs_self _
          · simp only [hd, ↓reduceIte]; exact neg_le_abs _
        rw [← pmfTV_def] at hle; linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top p.toMeasure A),
        ← ENNReal.ofReal_toReal (measure_ne_top q.toMeasure A),
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal hev_le
    · have hS_enn : p.toMeasure S - q.toMeasure S = ENNReal.ofReal (pmfTV p q / 2) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top p.toMeasure S),
          ← ENNReal.ofReal_toReal (measure_ne_top q.toMeasure S),
          ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]; congr 1
      rw [← h2_enn, ← hS_enn]
      exact mul_le_mul_right (le_iSup₂ (f := fun (A : Set D) (_ : MeasurableSet A) ↦
        p.toMeasure A - q.toMeasure A) S (Set.toFinite S).measurableSet) 2
  rw [MeasureTheory.tvDist, hetv, ENNReal.toReal_ofReal (pmfTV_nonneg p q)]

/-- Pinsker's inequality for `pmfTV` against the uniform distribution:
`(pmfTV p (PMF.uniformFintype D)) ^ 2 ≤ 2 * pmfNegentropyReal p`. -/
theorem pmfTV_uniformFintype_sq_le_two_mul_pmfNegentropyReal [Fintype D] [Nonempty D]
    (p : PMF D) :
    (pmfTV p (PMF.uniformFintype D)) ^ 2 ≤ 2 * InformationTheory.pmfNegentropyReal p := by
  let _ : MeasurableSpace D := ⊤
  have _ : MeasurableSingletonClass D := ⟨fun _ ↦ trivial⟩
  rw [pmfTV_eq_tvDist, ← InformationTheory.negentropyReal_toMeasure p]
  exact InformationTheory.tvDist_uniform_sq_le_two_mul_negentropyReal p.toMeasure

/-- Square-root Pinsker bound for `pmfTV` against the uniform distribution. -/
theorem pmfTV_uniformFintype_le_sqrt [Fintype D] [Nonempty D] (p : PMF D) :
    pmfTV p (PMF.uniformFintype D) ≤ Real.sqrt (2 * InformationTheory.pmfNegentropyReal p) :=
  Real.le_sqrt_of_sq_le (pmfTV_uniformFintype_sq_le_two_mul_pmfNegentropyReal p)

/-- Nonnegative real-valued total variation distance between two `PMF`s on a finite type. -/
noncomputable def pmfTVNNReal [Fintype D] (p q : PMF D) : ℝ≥0 := ⟨pmfTV p q, pmfTV_nonneg p q⟩

/-- Coercion of `pmfTVNNReal` to `ℝ` equals `pmfTV`. -/
@[simp]
lemma coe_pmfTVNNReal [Fintype D] (p q : PMF D) : (pmfTVNNReal p q : ℝ) = pmfTV p q := rfl

/-- Total variation diameter $\max_{i, j \in S} \mathrm{TV}(X_i, X_j)$ of a finite family of
`PMF`s indexed by `S : Finset κ`. -/
noncomputable def pmfFamilyDiam [Fintype D] (S : Finset κ) (X : κ → PMF D) : ℝ :=
  (((S ×ˢ S).sup fun ij : κ × κ ↦ pmfTVNNReal (X ij.1) (X ij.2) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `pmfFamilyDiam`. -/
lemma pmfFamilyDiam_def [Fintype D] (S : Finset κ) (X : κ → PMF D) :
    pmfFamilyDiam S X =
      (((S ×ˢ S).sup fun ij : κ × κ ↦ pmfTVNNReal (X ij.1) (X ij.2) : ℝ≥0) : ℝ) := rfl

/-- Nonnegativity of `pmfFamilyDiam`. -/
lemma pmfFamilyDiam_nonneg [Fintype D] (S : Finset κ) (X : κ → PMF D) :
    0 ≤ pmfFamilyDiam S X := NNReal.coe_nonneg _

/-- Diameter of the empty family is zero. -/
@[simp]
lemma pmfFamilyDiam_empty [Fintype D] (X : κ → PMF D) :
    pmfFamilyDiam (∅ : Finset κ) X = 0 := by simp [pmfFamilyDiam_def]

/-- Diameter of a singleton family is zero. -/
@[simp]
lemma pmfFamilyDiam_singleton [Fintype D] (i : κ) (X : κ → PMF D) :
    pmfFamilyDiam ({i} : Finset κ) X = 0 := by simp [pmfFamilyDiam_def]

/-- Upper bound `pmfFamilyDiam S X ≤ 2`. -/
lemma pmfFamilyDiam_le_two [Fintype D] (S : Finset κ) (X : κ → PMF D) :
    pmfFamilyDiam S X ≤ 2 := by
  rw [pmfFamilyDiam_def]
  exact_mod_cast Finset.sup_le fun ij _ ↦ by
    rw [← NNReal.coe_le_coe]; simpa using pmfTV_le_two (X ij.1) (X ij.2)

/-- Characterization of `pmfFamilyDiam S X ≤ η` for `0 ≤ η`. -/
@[simp]
lemma pmfFamilyDiam_le_iff [Fintype D] {S : Finset κ} {X : κ → PMF D} {η : ℝ} (hη : 0 ≤ η) :
    pmfFamilyDiam S X ≤ η ↔ ∀ i ∈ S, ∀ j ∈ S, pmfTV (X i) (X j) ≤ η := by
  let η' : ℝ≥0 := ⟨η, hη⟩
  rw [pmfFamilyDiam_def, ← show (η' : ℝ) = η from rfl, NNReal.coe_le_coe, Finset.sup_le_iff]
  constructor
  · intro h i hi j hj
    have hij := h (i, j) (Finset.mem_product.mpr ⟨hi, hj⟩)
    rwa [← NNReal.coe_le_coe] at hij
  · intro h ij hij
    rw [Finset.mem_product] at hij; rw [← NNReal.coe_le_coe]; exact h ij.1 hij.1 ij.2 hij.2

/-- Each pairwise total variation distance in `S` is bounded by `pmfFamilyDiam`. -/
lemma pmfTV_le_pmfFamilyDiam [Fintype D] {S : Finset κ} {X : κ → PMF D} {i j : κ}
    (hi : i ∈ S) (hj : j ∈ S) : pmfTV (X i) (X j) ≤ pmfFamilyDiam S X :=
  (pmfFamilyDiam_le_iff (pmfFamilyDiam_nonneg S X)).mp le_rfl i hi j hj

/-- Monotonicity of `pmfFamilyDiam` under subset inclusion. -/
lemma pmfFamilyDiam_mono [Fintype D] {S₁ S₂ : Finset κ} (h : S₁ ⊆ S₂) (X : κ → PMF D) :
    pmfFamilyDiam S₁ X ≤ pmfFamilyDiam S₂ X :=
  (pmfFamilyDiam_le_iff (pmfFamilyDiam_nonneg S₂ X)).mpr
    fun _ hi _ hj ↦ pmfTV_le_pmfFamilyDiam (h hi) (h hj)

/-- Data-processing inequality for `pmfFamilyDiam`. -/
lemma pmfFamilyDiam_map_le [Fintype D] [Fintype D'] (S : Finset κ) (X : κ → PMF D)
    (f : D → D') : pmfFamilyDiam S (fun i ↦ (X i).map f) ≤ pmfFamilyDiam S X :=
  (pmfFamilyDiam_le_iff (pmfFamilyDiam_nonneg S X)).mpr fun _ hi _ hj ↦
    (pmfTV_map_le _ _ f).trans (pmfTV_le_pmfFamilyDiam hi hj)

/-- Total variation diameter $\max_{i, j \in \mathrm{Fin}\,m} \mathrm{TV}(X_i, X_j)$ of an
$m$-tuple of `PMF`s on a finite type `D`. -/
noncomputable def pmfDiam {m : ℕ} [Fintype D] (X : Fin m → PMF D) : ℝ :=
  pmfFamilyDiam Finset.univ X

/-- Definitional unfolding of `pmfDiam`. -/
lemma pmfDiam_def {m : ℕ} [Fintype D] (X : Fin m → PMF D) :
    pmfDiam X = pmfFamilyDiam Finset.univ X := rfl

/-- Nonnegativity of `pmfDiam`. -/
lemma pmfDiam_nonneg {m : ℕ} [Fintype D] (X : Fin m → PMF D) : 0 ≤ pmfDiam X :=
  pmfFamilyDiam_nonneg Finset.univ X

/-- Upper bound `pmfDiam X ≤ 2`. -/
lemma pmfDiam_le_two {m : ℕ} [Fintype D] (X : Fin m → PMF D) : pmfDiam X ≤ 2 :=
  pmfFamilyDiam_le_two Finset.univ X

/-- Characterization of `pmfDiam X ≤ η` for `0 ≤ η`. -/
@[simp]
lemma pmfDiam_le_iff {m : ℕ} [Fintype D] {X : Fin m → PMF D} {η : ℝ} (hη : 0 ≤ η) :
    pmfDiam X ≤ η ↔ ∀ i j : Fin m, pmfTV (X i) (X j) ≤ η := by simp [pmfDiam_def, hη]

/-- Pairwise total variation distance is bounded by `pmfDiam`. -/
lemma pmfTV_le_pmfDiam {m : ℕ} [Fintype D] (X : Fin m → PMF D) (i j : Fin m) :
    pmfTV (X i) (X j) ≤ pmfDiam X := by
  rw [pmfDiam_def]; exact pmfTV_le_pmfFamilyDiam (Finset.mem_univ i) (Finset.mem_univ j)

/-- Data-processing inequality for `pmfDiam`. -/
lemma pmfDiam_map_le {m : ℕ} [Fintype D] [Fintype D'] (X : Fin m → PMF D) (f : D → D') :
    pmfDiam (fun i ↦ (X i).map f) ≤ pmfDiam X := by
  rw [pmfDiam_def, pmfDiam_def]; exact pmfFamilyDiam_map_le Finset.univ X f

/-- For `2 ≤ m`, `pmfDiam X` equals the maximum of `pmfTV (X i) (X j)` over pairs
`i < j` in `Fin m`. -/
lemma pmfDiam_eq_sup'_lt {m : ℕ} (hm : 2 ≤ m) [Fintype D] (X : Fin m → PMF D) :
    pmfDiam X =
      (Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1 < ij.2).sup'
        ⟨(⟨0, by omega⟩, ⟨1, hm⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩⟩
        (fun ij ↦ pmfTV (X ij.1) (X ij.2)) := by
  have hsup_nn : 0 ≤ (Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1 < ij.2).sup'
      ⟨(⟨0, by omega⟩, ⟨1, hm⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩⟩
      (fun ij ↦ pmfTV (X ij.1) (X ij.2)) :=
    Finset.sup'_induction _ _ (fun _ h1 _ _ ↦ le_max_of_le_left h1) fun _ _ ↦ pmfTV_nonneg _ _
  refine le_antisymm ((pmfDiam_le_iff hsup_nn).mpr fun i j ↦ ?_)
    (Finset.sup'_le _ _ fun ij _ ↦ pmfTV_le_pmfDiam X ij.1 ij.2)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Finset.le_sup' (s := Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1 < ij.2)
      (fun ij : Fin m × Fin m ↦ pmfTV (X ij.1) (X ij.2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  · rw [pmfTV_self]; exact hsup_nn
  · rw [pmfTV_comm]
    exact Finset.le_sup' (s := Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1 < ij.2)
      (fun ij : Fin m × Fin m ↦ pmfTV (X ij.1) (X ij.2))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hji⟩)

/-- Correlation $\sum_{d \in D} \prod_{i} X_i(d) - |D|^{-(m - 1)}$ of an $m$-tuple of `PMF`s on
a finite type `D`. -/
noncomputable def pmfCor {m : ℕ} [Fintype D] (X : Fin m → PMF D) : ℝ :=
  (∑ d : D, ∏ i : Fin m, (X i d).toReal) - 1 / (Fintype.card D : ℝ) ^ (m - 1)

/-- Definitional unfolding of `pmfCor`. -/
lemma pmfCor_def {m : ℕ} [Fintype D] (X : Fin m → PMF D) :
    pmfCor X = (∑ d : D, ∏ i : Fin m, (X i d).toReal) - 1 / (Fintype.card D : ℝ) ^ (m - 1) :=
  rfl

/-- For `1 ≤ m` and a constant tuple `fun _ ↦ p`, `0 ≤ pmfCor (fun _ : Fin m ↦ p)` by Jensen's
power-mean inequality. -/
@[simp]
lemma pmfCor_const_ge_zero {m : ℕ} (hm : 1 ≤ m) [Fintype D] [Nonempty D] (p : PMF D) :
    0 ≤ pmfCor (fun _ : Fin m ↦ p) := by
  rw [pmfCor_def, sub_nonneg]
  set M : ℝ := (Fintype.card D : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM_ne : M ≠ 0 := hM_pos.ne'
  have hw_sum : ∑ _d : D, M⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hM_ne]
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ : D ↦ M⁻¹)
    (fun d ↦ (p d).toReal) (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ ENNReal.toReal_nonneg) m
  rw [show (∑ d : D, M⁻¹ * (p d).toReal) ^ m = (M⁻¹) ^ m by
      rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one],
    show ∑ d : D, M⁻¹ * (p d).toReal ^ m = M⁻¹ * ∑ d : D, (p d).toReal ^ m by
      rw [← Finset.mul_sum]] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hM_pos.le
  have hleft : M * (M⁻¹) ^ m = 1 / M ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, pow_succ', inv_pow]; field_simp [hM_ne]
  rw [hleft, ← mul_assoc, mul_inv_cancel₀ hM_ne, one_mul] at hmul
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hmul

/-- Overlap $\sum_{d \in D} \min_{i \in \mathrm{Fin}\,m} X_i(d)$ of an $m$-tuple of `PMF`s on
a finite type `D` (returning `0` when `m = 0`). -/
noncomputable def pmfOverlap {m : ℕ} [Fintype D] (X : Fin m → PMF D) : ℝ :=
  if hm : 0 < m then
    ∑ d : D, Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦ (X i d).toReal)
  else 0

/-- Definitional unfolding of `pmfOverlap`. -/
lemma pmfOverlap_def {m : ℕ} [Fintype D] (X : Fin m → PMF D) :
    pmfOverlap X = if hm : 0 < m then
      ∑ d : D, Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i : Fin m ↦ (X i d).toReal)
    else 0 := rfl

/-- Nonnegativity of `pmfOverlap`. -/
lemma pmfOverlap_nonneg {m : ℕ} [Fintype D] (X : Fin m → PMF D) : 0 ≤ pmfOverlap X := by
  rw [pmfOverlap_def]; split_ifs
  · exact Finset.sum_nonneg fun d _ ↦ Finset.le_inf' _ _ fun i _ ↦ ENNReal.toReal_nonneg
  · exact le_rfl

/-- Upper bound `pmfOverlap X ≤ 1`. -/
lemma pmfOverlap_le_one {m : ℕ} [Fintype D] (X : Fin m → PMF D) : pmfOverlap X ≤ 1 := by
  rw [pmfOverlap_def]; split_ifs with hm
  · refine (Finset.sum_le_sum fun d _ ↦ Finset.inf'_le (fun i : Fin m ↦ (X i d).toReal)
      (Finset.mem_univ ⟨0, hm⟩)).trans_eq (PMF.sum_toReal_eq_one _)
  · exact zero_le_one

/-- For `1 ≤ m`, the overlap of a constant tuple `fun _ ↦ p` equals `1`. -/
@[simp]
lemma pmfOverlap_const {m : ℕ} (hm : 1 ≤ m) [Fintype D] (p : PMF D) :
    pmfOverlap (fun _ : Fin m ↦ p) = 1 := by
  rw [pmfOverlap_def]; split_ifs
  · exact (Finset.sum_congr rfl fun d _ ↦ Finset.inf'_const _ _).trans (PMF.sum_toReal_eq_one p)
  · omega

/-- A uniform lower bound `(X i d).toReal ≥ c` at some `d : D` across all `i : Fin m`
(`0 < m`) implies `c ≤ pmfOverlap X`. -/
lemma le_pmfOverlap_of_forall_le {m : ℕ} (hm : 0 < m) [Fintype D] {X : Fin m → PMF D}
    (d : D) {c : ℝ} (hc : ∀ i : Fin m, c ≤ (X i d).toReal) : c ≤ pmfOverlap X := by
  rw [pmfOverlap_def]; split_ifs
  exact (Finset.le_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ _ fun i _ ↦ hc i).trans
    (Finset.single_le_sum (f := fun d' : D ↦ Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun i : Fin m ↦ (X i d').toReal))
      (fun d' _ ↦ Finset.le_inf' _ _ fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ d))

end PMFProximity

/-! ### 2. Subset Probabilities, Pushforward Distributions, and Subset Proximity -/

section SubsetProximity

variable {ι D D' κ : Type*}

/-- Uniform probability $\mathbb{P}_{\mathcal{A}}[E]$ of an event `E` on a nonempty subset
`A : Finset (ι → Bool)`. -/
noncomputable def subsetProb (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (E : (ι → Bool) → Prop) : ℝ := (subsetUniformMeasure A hA).real {x | E x}

/-- Definitional unfolding of `subsetProb`. -/
lemma subsetProb_def (A : Finset (ι → Bool)) (hA : A.Nonempty) (E : (ι → Bool) → Prop) :
    subsetProb A hA E = (subsetUniformMeasure A hA).real {x | E x} := rfl

/-- Counting-ratio formula `subsetProb A hA E = #(A.filter E) / #A` on a countable index type. -/
lemma subsetProb_eq_card_filter_div [Countable ι] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (E : (ι → Bool) → Prop) [DecidablePred E] :
    subsetProb A hA E = (#(A.filter E) : ℝ) / (#A : ℝ) := by
  classical
  rw [subsetProb_def, Measure.real, subsetUniformMeasure_def, PMF.toMeasure_apply_eq_tsum]
  have htsum : (∑' x : ι → Bool, ({x | E x} : Set (ι → Bool)).indicator (subsetUniformPMF A hA) x) =
      ∑ x ∈ A, ({x | E x} : Set (ι → Bool)).indicator (subsetUniformPMF A hA) x :=
    tsum_eq_sum fun x hx ↦ by simp [Set.indicator_apply, subsetUniformPMF_apply, hx]
  have hsum : (∑ x ∈ A, ({x | E x} : Set (ι → Bool)).indicator (subsetUniformPMF A hA) x) =
      (#(A.filter E) : ℝ≥0∞) * (#A : ℝ≥0∞)⁻¹ := by
    have hcongr : (∑ x ∈ A, ({x | E x} : Set (ι → Bool)).indicator (subsetUniformPMF A hA) x) =
        ∑ x ∈ A.filter E, (#A : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x hx ↦ by
        by_cases hxE : E x <;> simp [subsetUniformPMF_apply, hx, hxE]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [htsum, hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← div_eq_mul_inv]

/-- Ratio formula `subsetProb A hA E = cubeProb (x ∈ A ∧ E x) / subsetDensity A`. -/
lemma subsetProb_eq_cubeProb_div_subsetDensity [Fintype ι] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (E : (ι → Bool) → Prop) :
    subsetProb A hA E = cubeProb (fun x ↦ x ∈ A ∧ E x) / subsetDensity A :=
  subsetUniformMeasure_real_set_eq_cubeProb_div A hA {x | E x}

/-- Nonnegativity of `subsetProb`. -/
lemma subsetProb_nonneg (A : Finset (ι → Bool)) (hA : A.Nonempty) (E : (ι → Bool) → Prop) :
    0 ≤ subsetProb A hA E := measureReal_nonneg

/-- Upper bound `subsetProb A hA E ≤ 1`. -/
lemma subsetProb_le_one (A : Finset (ι → Bool)) (hA : A.Nonempty) (E : (ι → Bool) → Prop) :
    subsetProb A hA E ≤ 1 := by
  rw [subsetProb_def]; exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Probability of the constant true event under `subsetProb` is `1`. -/
@[simp]
lemma subsetProb_true (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    subsetProb A hA (fun _ ↦ True) = 1 := by simp [subsetProb_def]

/-- Probability of the constant false event under `subsetProb` is `0`. -/
@[simp]
lemma subsetProb_false (A : Finset (ι → Bool)) (hA : A.Nonempty) :
    subsetProb A hA (fun _ ↦ False) = 0 := by simp [subsetProb_def]

/-- Complement rule for `subsetProb`. -/
lemma subsetProb_not [Countable ι] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (E : (ι → Bool) → Prop) : subsetProb A hA (fun x ↦ ¬ E x) = 1 - subsetProb A hA E := by
  classical
  rw [subsetProb_eq_card_filter_div, subsetProb_eq_card_filter_div]
  have hsum : (#(A.filter E) : ℝ) + (#(A.filter fun x ↦ ¬ E x) : ℝ) = (#A : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not E (s := A)
  have hAne : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [eq_sub_iff_add_eq, add_comm, ← add_div, hsum, div_self hAne]

/-- Pushforward `PMF` of `F : (ι → Bool) → D` under the uniform distribution on a nonempty subset
`A : Finset (ι → Bool)`. -/
noncomputable def subsetPushPMF (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) : PMF D := (subsetUniformPMF A hA).map F

/-- Definitional unfolding of `subsetPushPMF`. -/
lemma subsetPushPMF_def (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) :
    subsetPushPMF A hA F = (subsetUniformPMF A hA).map F := rfl

/-- Evaluation of `(subsetPushPMF A hA F d).toReal` as `subsetProb A hA (fun x ↦ F x = d)`. -/
@[simp]
lemma subsetPushPMF_toReal_apply [Countable ι] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) (d : D) :
    ((subsetPushPMF A hA F) d).toReal = subsetProb A hA (fun x ↦ F x = d) := by
  classical
  rw [subsetPushPMF_def, PMF.map_apply]
  have htsum : (∑' x : ι → Bool, if d = F x then subsetUniformPMF A hA x else 0) =
      ∑ x ∈ A, if d = F x then subsetUniformPMF A hA x else 0 :=
    tsum_eq_sum fun x hx ↦ by simp [subsetUniformPMF_apply, hx]
  have hcongr : (∑ x ∈ A, if d = F x then subsetUniformPMF A hA x else 0) =
      (#(A.filter fun x ↦ F x = d) : ℝ≥0∞) * (#A : ℝ≥0∞)⁻¹ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x hx ↦ by
      by_cases hFx : d = F x
      · simp [hFx, subsetUniformPMF_apply, hx]
      · simp [hFx, Ne.symm hFx]
  rw [htsum, hcongr, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← div_eq_mul_inv, subsetProb_eq_card_filter_div]

/-- Measure pushforward bridge for `subsetPushPMF`. -/
lemma subsetPushPMF_toMeasure_eq_map [Countable ι] [MeasurableSpace D]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) :
    (subsetPushPMF A hA F).toMeasure = (subsetUniformMeasure A hA).map F := by
  classical
  let x₀ : ι → Bool := Classical.choose hA
  let F' : (ι → Bool) → D := fun x ↦ if x ∈ A then F x else F x₀
  have hF'_meas : Measurable F' := fun s _ ↦ by
    have hpre : F' ⁻¹' s = if F x₀ ∈ s then (Aᶜ : Set (ι → Bool)) ∪
        ((A.filter fun x ↦ F x ∈ s) : Set (ι → Bool)) else
        ((A.filter fun x ↦ F x ∈ s) : Set (ι → Bool)) := by
      ext x; by_cases hxA : x ∈ A <;> by_cases hx₀ : F x₀ ∈ s <;> simp [F', hxA, hx₀]
    rw [hpre]; split_ifs
    · exact (A.finite_toSet.measurableSet.compl).union (A.filter _).finite_toSet.measurableSet
    · exact (A.filter _).finite_toSet.measurableSet
  have hae : F =ᵐ[subsetUniformMeasure A hA] F' := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (by
      rw [subsetUniformMeasure_def, (subsetUniformPMF A hA).toMeasure_apply_eq_zero_iff
        A.finite_toSet.measurableSet.compl, support_subsetUniformPMF]
      exact disjoint_compl_right)
    by_contra hxA
    have hxA' : x ∈ A := by simpa using hxA
    simp [F', hxA'] at hx
  have hmap_pmf : (subsetUniformPMF A hA).map F = (subsetUniformPMF A hA).map F' := by
    ext d; rw [PMF.map_apply, PMF.map_apply]
    exact tsum_congr fun x ↦ by by_cases hxA : x ∈ A <;> simp [F', subsetUniformPMF_apply, hxA]
  rw [subsetPushPMF_def, hmap_pmf, ← PMF.toMeasure_map F' (subsetUniformPMF A hA) hF'_meas,
    ← subsetUniformMeasure_def, Measure.map_congr hae.symm]

/-- Functoriality of `subsetPushPMF` under post-composition. -/
lemma subsetPushPMF_comp (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D)
    (g : D → D') : subsetPushPMF A hA (g ∘ F) = (subsetPushPMF A hA F).map g := by
  simp [subsetPushPMF_def, PMF.map_comp]

/-- Total variation distance $\mathrm{TV}_{\mathcal{A}, \mathcal{B}}(F)$ between the
distributions of `F` on two nonempty subsets `A, B : Finset (ι → Bool)`. -/
noncomputable def subsetTV [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) (F : (ι → Bool) → D) : ℝ :=
  pmfTV (subsetPushPMF A hA F) (subsetPushPMF B hB F)

/-- Definitional unfolding of `subsetTV`. -/
lemma subsetTV_def [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) (F : (ι → Bool) → D) :
    subsetTV A hA B hB F = pmfTV (subsetPushPMF A hA F) (subsetPushPMF B hB F) := rfl

/-- Sum-of-differences formula for `subsetTV`. -/
lemma subsetTV_eq_sum_abs [Countable ι] [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) (F : (ι → Bool) → D) :
    subsetTV A hA B hB F =
      ∑ d : D, |subsetProb A hA (fun x ↦ F x = d) - subsetProb B hB (fun x ↦ F x = d)| := by
  simp [subsetTV_def, pmfTV_def]

/-- Total variation distance from a subset to itself vanishes. -/
@[simp, grind =]
lemma subsetTV_self [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) :
    subsetTV A hA A hA F = 0 := by rw [subsetTV_def, pmfTV_self]

/-- Symmetry of `subsetTV`. -/
lemma subsetTV_comm [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) (F : (ι → Bool) → D) :
    subsetTV A hA B hB F = subsetTV B hB A hA F := by
  rw [subsetTV_def, subsetTV_def, pmfTV_comm]

/-- Triangle inequality for `subsetTV`. -/
lemma subsetTV_triangle [Fintype D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) (C : Finset (ι → Bool)) (hC : C.Nonempty)
    (F : (ι → Bool) → D) :
    subsetTV A hA C hC F ≤ subsetTV A hA B hB F + subsetTV B hB C hC F := by
  rw [subsetTV_def, subsetTV_def, subsetTV_def]; exact pmfTV_triangle _ _ _

/-- Data-processing inequality for `subsetTV` under post-composition. -/
lemma subsetTV_comp_le [Fintype D] [Fintype D'] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (B : Finset (ι → Bool)) (hB : B.Nonempty) (F : (ι → Bool) → D) (g : D → D') :
    subsetTV A hA B hB (g ∘ F) ≤ subsetTV A hA B hB F := by
  rw [subsetTV_def, subsetTV_def, subsetPushPMF_comp, subsetPushPMF_comp]; exact pmfTV_map_le _ _ g

/-- Pointwise probability difference is bounded by `subsetTV`. -/
lemma abs_subsetProb_sub_le_subsetTV [Countable ι] [Fintype D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (B : Finset (ι → Bool)) (hB : B.Nonempty) (F : (ι → Bool) → D) (d : D) :
    |subsetProb A hA (fun x ↦ F x = d) - subsetProb B hB (fun x ↦ F x = d)| ≤
      subsetTV A hA B hB F := by
  rw [← subsetPushPMF_toReal_apply A hA F d, ← subsetPushPMF_toReal_apply B hB F d, subsetTV_def]
  exact abs_toReal_sub_le_pmfTV _ _ d

/-- Twice the pointwise probability difference is bounded by `subsetTV`. -/
lemma two_mul_abs_subsetProb_sub_le_subsetTV [Countable ι] [Fintype D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (B : Finset (ι → Bool)) (hB : B.Nonempty) (F : (ι → Bool) → D) (d : D) :
    2 * |subsetProb A hA (fun x ↦ F x = d) - subsetProb B hB (fun x ↦ F x = d)| ≤
      subsetTV A hA B hB F := by
  rw [← subsetPushPMF_toReal_apply A hA F d, ← subsetPushPMF_toReal_apply B hB F d, subsetTV_def]
  linarith [toReal_sub_le_half_pmfTV (subsetPushPMF A hA F) (subsetPushPMF B hB F) d]

/-- Total variation distance $\mathrm{TV}_{\mathcal{A}}(F, U_D)$ between the distribution of `F` on
`A` and the uniform distribution on `D`. -/
noncomputable def subsetTVUniform [Fintype D] [Nonempty D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) : ℝ :=
  pmfTV (subsetPushPMF A hA F) (PMF.uniformFintype D)

/-- Definitional unfolding of `subsetTVUniform`. -/
lemma subsetTVUniform_def [Fintype D] [Nonempty D] (A : Finset (ι → Bool)) (hA : A.Nonempty)
    (F : (ι → Bool) → D) :
    subsetTVUniform A hA F = pmfTV (subsetPushPMF A hA F) (PMF.uniformFintype D) := rfl

/-- Sum-of-differences formula for `subsetTVUniform`. -/
lemma subsetTVUniform_eq_sum_abs [Countable ι] [Fintype D] [Nonempty D]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) :
    subsetTVUniform A hA F =
      ∑ d : D, |subsetProb A hA (fun x ↦ F x = d) - (Fintype.card D : ℝ)⁻¹| := by
  simp [subsetTVUniform_def, pmfTV_def]

/-- Triangle bound `subsetTV A hA B hB F ≤ subsetTVUniform A hA F + subsetTVUniform B hB F`. -/
lemma subsetTV_le_add_subsetTVUniform [Fintype D] [Nonempty D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (B : Finset (ι → Bool)) (hB : B.Nonempty) (F : (ι → Bool) → D) :
    subsetTV A hA B hB F ≤ subsetTVUniform A hA F + subsetTVUniform B hB F := by
  rw [subsetTV_def, subsetTVUniform_def, subsetTVUniform_def,
    pmfTV_comm (subsetPushPMF B hB F) (PMF.uniformFintype D)]
  exact pmfTV_triangle _ _ _

/-- Total variation diameter $\mathrm{Diam}_{\mathcal{A}_i : i \in S}(F)$ of the distributions
of `F` across a finite family of nonempty subsets indexed by `S : Finset κ`. -/
noncomputable def subsetFamilyDiam [Fintype D] (S : Finset κ) (A : κ → Finset (ι → Bool))
    (hA : ∀ i ∈ S, (A i).Nonempty) (F : (ι → Bool) → D) : ℝ :=
  (((S.attach ×ˢ S.attach).sup fun ij : S × S ↦
    pmfTVNNReal (subsetPushPMF (A ij.1.1) (hA ij.1.1 ij.1.2) F)
      (subsetPushPMF (A ij.2.1) (hA ij.2.1 ij.2.2) F) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `subsetFamilyDiam`. -/
lemma subsetFamilyDiam_def [Fintype D] (S : Finset κ) (A : κ → Finset (ι → Bool))
    (hA : ∀ i ∈ S, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetFamilyDiam S A hA F =
      (((S.attach ×ˢ S.attach).sup fun ij : S × S ↦
        pmfTVNNReal (subsetPushPMF (A ij.1.1) (hA ij.1.1 ij.1.2) F)
          (subsetPushPMF (A ij.2.1) (hA ij.2.1 ij.2.2) F) : ℝ≥0) : ℝ) := rfl

/-- Bridge expressing `subsetFamilyDiam` via `pmfFamilyDiam`. -/
lemma subsetFamilyDiam_eq_pmfFamilyDiam [Fintype D] (S : Finset κ) (A : κ → Finset (ι → Bool))
    (hA : ∀ i ∈ S, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetFamilyDiam S A hA F =
      pmfFamilyDiam S.attach (fun i ↦ subsetPushPMF (A i.1) (hA i.1 i.2) F) := by
  simp [subsetFamilyDiam_def, pmfFamilyDiam_def]

/-- Nonnegativity of `subsetFamilyDiam`. -/
lemma subsetFamilyDiam_nonneg [Fintype D] (S : Finset κ) (A : κ → Finset (ι → Bool))
    (hA : ∀ i ∈ S, (A i).Nonempty) (F : (ι → Bool) → D) :
    0 ≤ subsetFamilyDiam S A hA F := NNReal.coe_nonneg _

/-- Characterization of `subsetFamilyDiam S A hA F ≤ η` for `0 ≤ η`. -/
@[simp]
lemma subsetFamilyDiam_le_iff [Fintype D] {S : Finset κ} {A : κ → Finset (ι → Bool)}
    {hA : ∀ i ∈ S, (A i).Nonempty} {F : (ι → Bool) → D} {η : ℝ} (hη : 0 ≤ η) :
    subsetFamilyDiam S A hA F ≤ η ↔
      ∀ i (hi : i ∈ S) j (hj : j ∈ S), subsetTV (A i) (hA i hi) (A j) (hA j hj) F ≤ η := by
  rw [subsetFamilyDiam_eq_pmfFamilyDiam, pmfFamilyDiam_le_iff hη]
  exact ⟨fun h i hi j hj ↦ h ⟨i, hi⟩ (Finset.mem_attach _ _) ⟨j, hj⟩ (Finset.mem_attach _ _),
    fun h i _ j _ ↦ h i.1 i.2 j.1 j.2⟩

/-- Pairwise subset total variation distance is bounded by `subsetFamilyDiam`. -/
lemma subsetTV_le_subsetFamilyDiam [Fintype D] {S : Finset κ} {A : κ → Finset (ι → Bool)}
    {hA : ∀ i ∈ S, (A i).Nonempty} {F : (ι → Bool) → D} {i j : κ} (hi : i ∈ S) (hj : j ∈ S) :
    subsetTV (A i) (hA i hi) (A j) (hA j hj) F ≤ subsetFamilyDiam S A hA F :=
  (subsetFamilyDiam_le_iff (subsetFamilyDiam_nonneg S A hA F)).mp le_rfl i hi j hj

/-- Monotonicity of `subsetFamilyDiam` under subset inclusion. -/
lemma subsetFamilyDiam_mono [Fintype D] {S₁ S₂ : Finset κ} (h : S₁ ⊆ S₂)
    (A : κ → Finset (ι → Bool)) (hA : ∀ i ∈ S₂, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetFamilyDiam S₁ A (fun i hi ↦ hA i (h hi)) F ≤ subsetFamilyDiam S₂ A hA F :=
  (subsetFamilyDiam_le_iff (subsetFamilyDiam_nonneg S₂ A hA F)).mpr
    fun _ hi _ hj ↦ subsetTV_le_subsetFamilyDiam (h hi) (h hj)

/-- Data-processing inequality for `subsetFamilyDiam` under post-composition. -/
lemma subsetFamilyDiam_comp_le [Fintype D] [Fintype D'] (S : Finset κ)
    (A : κ → Finset (ι → Bool)) (hA : ∀ i ∈ S, (A i).Nonempty)
    (F : (ι → Bool) → D) (g : D → D') :
    subsetFamilyDiam S A hA (g ∘ F) ≤ subsetFamilyDiam S A hA F := by
  rw [subsetFamilyDiam_eq_pmfFamilyDiam, subsetFamilyDiam_eq_pmfFamilyDiam]
  simp_rw [subsetPushPMF_comp]; exact pmfFamilyDiam_map_le _ _ g

/-- Diameter of a singleton subset family is zero. -/
@[simp]
lemma subsetFamilyDiam_singleton [Fintype D] (i : κ) (A : κ → Finset (ι → Bool))
    (hA : ∀ j ∈ ({i} : Finset κ), (A j).Nonempty) (F : (ι → Bool) → D) :
    subsetFamilyDiam ({i} : Finset κ) A hA F = 0 := by
  refine le_antisymm ?_ (subsetFamilyDiam_nonneg _ _ _ _)
  rw [subsetFamilyDiam_le_iff le_rfl]
  intro j hj k hk; rw [Finset.mem_singleton] at hj hk; subst hj hk; simp

/-- Subset diameter $\mathrm{Diam}_{\mathcal{A}_1, \dots, \mathcal{A}_m}(F)$ of an $m$-tuple of
nonempty subsets of `ι → Bool`. -/
noncomputable def subsetDiam {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) : ℝ :=
  pmfDiam (fun i ↦ subsetPushPMF (A i) (hA i) F)

/-- Definitional unfolding of `subsetDiam`. -/
lemma subsetDiam_def {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetDiam A hA F = pmfDiam (fun i ↦ subsetPushPMF (A i) (hA i) F) := rfl

/-- Nonnegativity of `subsetDiam`. -/
lemma subsetDiam_nonneg {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    0 ≤ subsetDiam A hA F := by rw [subsetDiam_def]; exact pmfDiam_nonneg _

/-- Bridge between `subsetDiam` and `subsetFamilyDiam`. -/
lemma subsetDiam_eq_subsetFamilyDiam {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetDiam A hA F = subsetFamilyDiam Finset.univ A (fun i _ ↦ hA i) F := by
  refine le_antisymm ?_ ?_
  · rw [subsetDiam_def, pmfDiam_le_iff (subsetFamilyDiam_nonneg _ _ _ _)]
    intro i j; rw [← subsetTV_def]
    exact subsetTV_le_subsetFamilyDiam (Finset.mem_univ i) (Finset.mem_univ j)
  · rw [subsetFamilyDiam_le_iff (subsetDiam_nonneg A hA F)]
    intro i _ j _; rw [subsetTV_def, subsetDiam_def]
    exact pmfTV_le_pmfDiam (fun k ↦ subsetPushPMF (A k) (hA k) F) i j

/-- Characterization of `subsetDiam A hA F ≤ η` for `0 ≤ η`. -/
@[simp]
lemma subsetDiam_le_iff {m : ℕ} [Fintype D] {A : Fin m → Finset (ι → Bool)}
    {hA : ∀ i : Fin m, (A i).Nonempty} {F : (ι → Bool) → D} {η : ℝ} (hη : 0 ≤ η) :
    subsetDiam A hA F ≤ η ↔ ∀ i j : Fin m, subsetTV (A i) (hA i) (A j) (hA j) F ≤ η := by
  rw [subsetDiam_def]; simp_rw [subsetTV_def]; exact pmfDiam_le_iff hη

/-- Pairwise total variation distance is bounded by `subsetDiam`. -/
lemma subsetTV_le_subsetDiam {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) (i j : Fin m) :
    subsetTV (A i) (hA i) (A j) (hA j) F ≤ subsetDiam A hA F := by
  rw [subsetTV_def, subsetDiam_def]
  exact pmfTV_le_pmfDiam (fun k ↦ subsetPushPMF (A k) (hA k) F) i j

/-- Upper bound `subsetDiam A hA F ≤ 2`. -/
lemma subsetDiam_le_two {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetDiam A hA F ≤ 2 := by rw [subsetDiam_def]; exact pmfDiam_le_two _

/-- For `2 ≤ m`, `subsetDiam A hA F` equals the maximum of `subsetTV` over pairs
`i < j` in `Fin m`. -/
lemma subsetDiam_eq_sup'_lt {m : ℕ} (hm : 2 ≤ m) [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetDiam A hA F =
      (Finset.univ.filter fun ij : Fin m × Fin m ↦ ij.1 < ij.2).sup'
        ⟨(⟨0, by omega⟩, ⟨1, hm⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr Nat.zero_lt_one⟩⟩
        (fun ij ↦ subsetTV (A ij.1) (hA ij.1) (A ij.2) (hA ij.2) F) := by
  rw [subsetDiam_def]; simp_rw [subsetTV_def]; exact pmfDiam_eq_sup'_lt hm _

/-- Data-processing inequality for `subsetDiam`. -/
lemma subsetDiam_comp_le {m : ℕ} [Fintype D] [Fintype D'] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) (g : D → D') :
    subsetDiam A hA (g ∘ F) ≤ subsetDiam A hA F := by
  rw [subsetDiam_def, subsetDiam_def]; simp_rw [subsetPushPMF_comp]
  exact pmfDiam_map_le (fun i ↦ subsetPushPMF (A i) (hA i) F) g

/-- Subset correlation $\mathrm{cor}_{\mathcal{A}_1, \dots, \mathcal{A}_m}(F)$ of an $m$-tuple
of nonempty subsets of `ι → Bool`. -/
noncomputable def subsetCor {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) : ℝ :=
  pmfCor (fun i ↦ subsetPushPMF (A i) (hA i) F)

/-- Definitional unfolding of `subsetCor`. -/
lemma subsetCor_def {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetCor A hA F = pmfCor (fun i ↦ subsetPushPMF (A i) (hA i) F) := rfl

/-- Explicit probability-product formula for `subsetCor`. -/
lemma subsetCor_eq {m : ℕ} [Countable ι] [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetCor A hA F =
      (∑ d : D, ∏ i : Fin m, subsetProb (A i) (hA i) (fun x ↦ F x = d)) -
        1 / (Fintype.card D : ℝ) ^ (m - 1) := by
  simp [subsetCor_def, pmfCor_def]

/-- Subset overlap $\omega_{\mathcal{A}_1, \dots, \mathcal{A}_m}(F)$ of an $m$-tuple of
nonempty subsets of `ι → Bool`. -/
noncomputable def subsetOverlap {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) : ℝ :=
  pmfOverlap (fun i ↦ subsetPushPMF (A i) (hA i) F)

/-- Definitional unfolding of `subsetOverlap`. -/
lemma subsetOverlap_def {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetOverlap A hA F = pmfOverlap (fun i ↦ subsetPushPMF (A i) (hA i) F) := rfl

/-- Nonnegativity of `subsetOverlap`. -/
lemma subsetOverlap_nonneg {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    0 ≤ subsetOverlap A hA F := by rw [subsetOverlap_def]; exact pmfOverlap_nonneg _

/-- Upper bound `subsetOverlap A hA F ≤ 1`. -/
lemma subsetOverlap_le_one {m : ℕ} [Fintype D] (A : Fin m → Finset (ι → Bool))
    (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetOverlap A hA F ≤ 1 := by rw [subsetOverlap_def]; exact pmfOverlap_le_one _

/-- For `1 ≤ m`, a constant tuple of subsets has nonnegative `subsetCor`. -/
@[simp]
lemma subsetCor_const_ge_zero {m : ℕ} (hm : 1 ≤ m) [Fintype D] [Nonempty D]
    (A : Finset (ι → Bool)) (hA : A.Nonempty) (F : (ι → Bool) → D) :
    0 ≤ subsetCor (fun _ : Fin m ↦ A) (fun _ ↦ hA) F := by
  rw [subsetCor_def]; exact pmfCor_const_ge_zero hm _

/-- For `1 ≤ m`, a constant tuple of subsets has `subsetOverlap` equal to `1`. -/
@[simp]
lemma subsetOverlap_const {m : ℕ} (hm : 1 ≤ m) [Fintype D] (A : Finset (ι → Bool))
    (hA : A.Nonempty) (F : (ι → Bool) → D) :
    subsetOverlap (fun _ : Fin m ↦ A) (fun _ ↦ hA) F = 1 := by
  rw [subsetOverlap_def]; exact pmfOverlap_const hm _

/-- Explicit minimum-probability formula for `subsetOverlap` when `0 < m`. -/
lemma subsetOverlap_eq {m : ℕ} (hm : 0 < m) [Countable ι] [Fintype D]
    (A : Fin m → Finset (ι → Bool)) (hA : ∀ i : Fin m, (A i).Nonempty) (F : (ι → Bool) → D) :
    subsetOverlap A hA F =
      ∑ d : D, Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun i : Fin m ↦ subsetProb (A i) (hA i) (fun x ↦ F x = d)) := by
  rw [subsetOverlap_def, pmfOverlap_def]; split_ifs; simp_rw [subsetPushPMF_toReal_apply]

/-- Uniform lower bound on atom probabilities across all subsets implies a lower bound on
`subsetOverlap`. -/
lemma le_subsetOverlap_of_forall_le {m : ℕ} (hm : 0 < m) [Countable ι] [Fintype D]
    {A : Fin m → Finset (ι → Bool)} {hA : ∀ i : Fin m, (A i).Nonempty}
    {F : (ι → Bool) → D} (d : D) {c : ℝ}
    (hc : ∀ i : Fin m, c ≤ subsetProb (A i) (hA i) (fun x ↦ F x = d)) :
    c ≤ subsetOverlap A hA F := by
  rw [subsetOverlap_def]
  exact le_pmfOverlap_of_forall_le hm d fun i ↦ by rw [subsetPushPMF_toReal_apply]; exact hc i

end SubsetProximity

end Papers.arxiv_2309_14229
