module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carol Xuan Long, Hsiang Hsu, Wael Alghamdi,
   Flavio P. Calmon, "Arbitrariness Lies Beyond the Fairness-Accuracy Frontier",
   arXiv:2306.09425 (v1), https://arxiv.org/abs/2306.09425. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Formulation: Predictive Multiplicity, Group Fairness, and Ensembles

This module formalizes the core definitions of predictive multiplicity, group fairness, and
probability-simplex classifier ensembling from Section 2 (`Section2-Problem-Formulation.tex`) and
Section 4 (`Section4-Disparity-Reduction.tex`) of Long, Hsu, Alghamdi, and Calmon,
*Arbitrariness Lies Beyond the Fairness-Accuracy Frontier* (`arXiv:2306.09425v1`).

## Main declarations

- `thresholdPredict`: binary label prediction obtained by thresholding a score at `1 / 2`.
- `zeroOneLoss`, `empiricalLoss`, `empiricalZeroOneError`: 0-1 loss and empirical risk on a finite
  indexed dataset, using `ProbabilityTheory.classificationErrorRate`.
- `InEmpiricalRashomonSet`: predicate that an `m`-tuple of `[0, 1]`-valued classifiers in a
  hypothesis class `ℋ` has empirical loss at most `ε` on the dataset.
- `ambiguity`: proportion of dataset points receiving conflicting thresholded predictions across an
  `m`-tuple of classifiers (Definition 1, `\label{def:: ambiguity}`).
- `scoreMean`, `scoreStd`, `scoreStdEmpCDF`, `IsScoreStdQuantile`: per-sample empirical score mean
  (`ProbabilityTheory.sampleMean`), Bessel-corrected standard deviation (`centeredL2Norm`), and
  empirical CDF/quantile (`ProbabilityTheory.empiricalCdfOfFintype`, Definition 2,
  `\label{def:: score SD}`).
- `exists_thresholdPredict_ne_of_scoreStd_gt`, `exists_thresholdPredict_ne_of_half_le_scoreStd`,
  `exists_nonvacuous_scoreStd_conflict`: sharp Popoviciu-tight threshold `(1 / 4) * √(m / (m - 1))`
  and the `s_x ≥ 1 / 2` conflicting-prediction corollary.
- `SatisfiesOAE`, `SatisfiesEmpiricalOAE`, `SatisfiesSP`, `SatisfiesEO`, `meanEO`: Overall
  Accuracy Equality (Definition 3, `\label{def::OAE}`), Statistical Parity, Equalized Odds, and
  Mean Equalized Odds (`\label{eq::EO}`).
- `ensembleClassifier`: convex combination of `m` classifiers with weights in
  `Convexity.StdSimplex ℝ (Fin m)` (Definition 4, `\label{def:ensemble}`).
- `IsConfidentClassifier`: `(P_X, δ, θ)`-confidence predicate bounding the probability mass of the
  `δ`-band around `1 / 2` (Definition 5, `\label{def:strong}`).

## Source correspondence

- `Sections/Section2-Problem-Formulation.tex:24-26`: `InEmpiricalRashomonSet`
- `Sections/Section2-Problem-Formulation.tex:35-42` (`\label{def:: ambiguity}`): `ambiguity`
- `Sections/Section2-Problem-Formulation.tex:44-58` (`\label{def:: score SD}`): `scoreStd`,
  `scoreStdEmpCDF`, `IsScoreStdQuantile`, `exists_thresholdPredict_ne_of_half_le_scoreStd`
- `Sections/Section2-Problem-Formulation.tex:64-69` (`\label{def::OAE}`): `SatisfiesOAE`,
  `SatisfiesEmpiricalOAE`
- `Sections/Section2-Problem-Formulation.tex:72-76` (`\label{eq::EO}`): `meanEO`
- `Sections/Section4-Disparity-Reduction.tex:16-21` (`\label{def:ensemble}`): `ensembleClassifier`
- `Sections/Section4-Disparity-Reduction.tex:52-57` (`\label{def:strong}`): `IsConfidentClassifier`

## Formalization notes

See `README.md#formalization-notes` for boundary conditions and refinements on
Proposition 3.1, Theorem 4.1, and Theorem 4.2.
-/

public section

namespace Papers.arxiv_2306_09425

open MeasureTheory ProbabilityTheory Convexity

section ThresholdAndLoss

/-- Thresholded binary prediction `𝟙{h(x) ≥ 0.5}` for a probabilistic score `h : X → ℝ`. -/
@[expose] noncomputable def thresholdPredict {X : Type*} (h : X → ℝ) (x : X) : Bool :=
  decide (1 / 2 ≤ h x)

theorem thresholdPredict_def {X : Type*} (h : X → ℝ) (x : X) :
    thresholdPredict h x = decide (1 / 2 ≤ h x) := rfl

@[simp]
theorem thresholdPredict_eq_true {X : Type*} {h : X → ℝ} {x : X} :
    thresholdPredict h x = true ↔ 1 / 2 ≤ h x := by
  simp [thresholdPredict]

@[simp]
theorem thresholdPredict_eq_false {X : Type*} {h : X → ℝ} {x : X} :
    thresholdPredict h x = false ↔ h x < 1 / 2 := by
  simp [thresholdPredict]

/-- Binary 0-1 classification loss `𝟙[yhat ≠ y]`. -/
@[expose] def zeroOneLoss (yhat y : Bool) : ℝ :=
  if yhat = y then 0 else 1

theorem zeroOneLoss_def (yhat y : Bool) :
    zeroOneLoss yhat y = if yhat = y then 0 else 1 := rfl

@[simp]
theorem zeroOneLoss_self (y : Bool) : zeroOneLoss y y = 0 := by
  simp [zeroOneLoss]

@[simp]
theorem zeroOneLoss_ne {yhat y : Bool} (h : yhat ≠ y) : zeroOneLoss yhat y = 1 := by
  simp [zeroOneLoss, h]

theorem zeroOneLoss_nonneg (yhat y : Bool) : 0 ≤ zeroOneLoss yhat y := by
  unfold zeroOneLoss
  split_ifs <;> norm_num

theorem zeroOneLoss_le_one (yhat y : Bool) : zeroOneLoss yhat y ≤ 1 := by
  unfold zeroOneLoss
  split_ifs <;> norm_num

/-- Empirical loss `(1 / n) ∑_{i=1}^n ℓ(h(x_i), y_i)` on an indexed sample of size `n`. -/
@[expose] noncomputable def empiricalLoss {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → Bool)
    (loss : ℝ → Bool → ℝ) (h : X → ℝ) : ℝ :=
  (∑ i : Fin n, loss (h (x i)) (y i)) / n

theorem empiricalLoss_def {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → Bool)
    (loss : ℝ → Bool → ℝ) (h : X → ℝ) :
    empiricalLoss x y loss h = (∑ i : Fin n, loss (h (x i)) (y i)) / n := rfl

/-- Empirical 0-1 error rate `ProbabilityTheory.classificationErrorRate` of thresholded
predictions on `(x, y)`. -/
@[expose] noncomputable def empiricalZeroOneError {X : Type*} {n : ℕ} (x : Fin n → X)
    (y : Fin n → Bool) (h : X → ℝ) : ℝ :=
  ProbabilityTheory.classificationErrorRate Finset.univ (fun i ↦ thresholdPredict h (x i)) y

theorem empiricalZeroOneError_def {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → Bool)
    (h : X → ℝ) :
    empiricalZeroOneError x y h =
      ProbabilityTheory.classificationErrorRate Finset.univ
        (fun i ↦ thresholdPredict h (x i)) y := rfl

theorem empiricalZeroOneError_eq_card_div {X : Type*} {n : ℕ} (x : Fin n → X) (y : Fin n → Bool)
    (h : X → ℝ) :
    empiricalZeroOneError x y h =
      ((Finset.univ.filter fun i : Fin n ↦ thresholdPredict h (x i) ≠ y i).card : ℝ) / n := by
  rw [empiricalZeroOneError_def, ProbabilityTheory.classificationErrorRate_def, Finset.card_fin]

theorem empiricalZeroOneError_eq_empiricalLoss {X : Type*} {n : ℕ} (x : Fin n → X)
    (y : Fin n → Bool) (h : X → ℝ) :
    empiricalZeroOneError x y h =
      empiricalLoss x y (fun score label ↦ zeroOneLoss (decide (1 / 2 ≤ score)) label) h := by
  rw [empiricalZeroOneError_eq_card_div, empiricalLoss_def]
  congr 1
  have hsum : ∑ i : Fin n, zeroOneLoss (decide (1 / 2 ≤ h (x i))) (y i) =
      ∑ i : Fin n, if thresholdPredict h (x i) ≠ y i then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← thresholdPredict_def]
    by_cases hne : thresholdPredict h (x i) = y i
    · simp [hne]
    · simp [hne]
  rw [hsum, Finset.sum_boole]

/-- Membership of an `m`-tuple of probabilistic classifiers in the empirical Rashomon set
`𝓡̂_m(ℋ, 𝒟, ε)`: each model lies in `ℋ`, outputs scores in `[0, 1]` on `𝒟`, and attains
empirical loss at most `ε`. -/
def InEmpiricalRashomonSet {X : Type*} {n m : ℕ} (ℋ : Set (X → ℝ)) (x : Fin n → X)
    (y : Fin n → Bool) (loss : ℝ → Bool → ℝ) (ε : ℝ) (h : Fin m → X → ℝ) : Prop :=
  (∀ j : Fin m, h j ∈ ℋ) ∧
    (∀ (j : Fin m) (i : Fin n), h j (x i) ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j : Fin m, empiricalLoss x y loss (h j) ≤ ε)

theorem inEmpiricalRashomonSet_def {X : Type*} {n m : ℕ} (ℋ : Set (X → ℝ)) (x : Fin n → X)
    (y : Fin n → Bool) (loss : ℝ → Bool → ℝ) (ε : ℝ) (h : Fin m → X → ℝ) :
    InEmpiricalRashomonSet ℋ x y loss ε h ↔
      (∀ j : Fin m, h j ∈ ℋ) ∧
        (∀ (j : Fin m) (i : Fin n), h j (x i) ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : Fin m, empiricalLoss x y loss (h j) ≤ ε) := Iff.rfl

end ThresholdAndLoss

section MultiplicityMetrics

/-- Ambiguity `α_{𝓡̂_m}` (Definition 1, `\label{def:: ambiguity}`): the proportion of dataset
points `x_i` (`i ∈ Fin n`) that receive conflicting thresholded predictions across the `m`
models `h_0, ..., h_{m-1}`. -/
@[expose] noncomputable def ambiguity {X : Type*} {n m : ℕ} (x : Fin n → X)
    (h : Fin m → X → ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦
    ∃ j j' : Fin m, thresholdPredict (h j) (x i) ≠ thresholdPredict (h j') (x i)).card : ℝ) / n

theorem ambiguity_def {X : Type*} {n m : ℕ} (x : Fin n → X) (h : Fin m → X → ℝ) :
    ambiguity x h =
      ((Finset.univ.filter fun i : Fin n ↦
        ∃ j j' : Fin m, thresholdPredict (h j) (x i) ≠ thresholdPredict (h j') (x i)).card : ℝ) /
        n := rfl

theorem ambiguity_nonneg {X : Type*} {n m : ℕ} (x : Fin n → X) (h : Fin m → X → ℝ) :
    0 ≤ ambiguity x h := by
  rw [ambiguity_def]
  positivity

theorem ambiguity_le_one {X : Type*} {n m : ℕ} (x : Fin n → X) (h : Fin m → X → ℝ) :
    ambiguity x h ≤ 1 := by
  rw [ambiguity_def]
  by_cases hn : n = 0
  · subst hn
    simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_one hn_pos]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

theorem ambiguity_eq_zero_of_le_one {X : Type*} {n m : ℕ} (hm : m ≤ 1) (x : Fin n → X)
    (h : Fin m → X → ℝ) :
    ambiguity x h = 0 := by
  rw [ambiguity_def]
  have hempty : (Finset.univ.filter fun i : Fin n ↦
      ∃ j j' : Fin m, thresholdPredict (h j) (x i) ≠ thresholdPredict (h j') (x i)) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_exists]
    intro j j' hne
    exact hne (congrArg (fun k : Fin m ↦ thresholdPredict (h k) (x i))
      (Fin.ext (by omega)))
  simp [hempty]

/-- Universal upper bound on ambiguity: if each of `m` models has empirical 0-1 error rate at most
`ε ≥ 0` on a dataset of size `n`, then `ambiguity x h ≤ min 1 (m * ε)`. -/
theorem ambiguity_le_min_one_mul_eps {X : Type*} {n m : ℕ} (x : Fin n → X) (y : Fin n → Bool)
    (h : Fin m → X → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ j : Fin m, empiricalZeroOneError x y (h j) ≤ ε) :
    ambiguity x h ≤ min 1 (m * ε) := by
  refine le_min (ambiguity_le_one x h) ?_
  by_cases hn : n = 0
  · subst hn
    rw [ambiguity_def]
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      div_zero]
    positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [ambiguity_def, div_le_iff₀ hn_pos]
  let ambSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    ∃ j j' : Fin m, thresholdPredict (h j) (x i) ≠ thresholdPredict (h j') (x i)
  let errSet (j : Fin m) : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ thresholdPredict (h j) (x i) ≠ y i
  have hsub : ambSet ⊆ Finset.univ.biUnion errSet := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨j, j', hne⟩
    rw [Finset.mem_biUnion]
    by_cases hj : thresholdPredict (h j) (x i) = y i
    · refine ⟨j', Finset.mem_univ j', Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩⟩
      intro hj'
      exact hne (hj.trans hj'.symm)
    · exact ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩⟩
  have hcard_le : (ambSet.card : ℝ) ≤ ∑ j : Fin m, ((errSet j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hj_bound : ∀ j : Fin m, ((errSet j).card : ℝ) ≤ ε * n := by
    intro j
    have h1 := herr j
    rw [empiricalZeroOneError_eq_card_div, div_le_iff₀ hn_pos] at h1
    exact h1
  calc
    (ambSet.card : ℝ) ≤ ∑ j : Fin m, ((errSet j).card : ℝ) := hcard_le
    _ ≤ ∑ _j : Fin m, ε * n := Finset.sum_le_sum fun j _ ↦ hj_bound j
    _ = m * ε * n := by simp [mul_assoc, mul_left_comm, mul_comm]

/-- Empirical mean score `μ̄(x) = ProbabilityTheory.sampleMean (fun j ↦ h j x)` across `m`
models at `x`. -/
@[expose] noncomputable def scoreMean {X : Type*} {m : ℕ} (h : Fin m → X → ℝ) (x : X) : ℝ :=
  ProbabilityTheory.sampleMean (fun j : Fin m ↦ h j x)

theorem scoreMean_def {X : Type*} {m : ℕ} (h : Fin m → X → ℝ) (x : X) :
    scoreMean h x = (∑ j : Fin m, h j x) / m := by
  rw [scoreMean, ProbabilityTheory.sampleMean_apply, Fintype.card_fin]

/-- Sample standard deviation `s_x = √((1 / (m - 1)) ∑_{j=1}^m (h_j(x) - μ̄(x))²)` expressed via
`ProbabilityTheory.centeredL2Norm` (Definition 2, `\label{def:: score SD}`). -/
@[expose] noncomputable def scoreStd {X : Type*} {m : ℕ} (h : Fin m → X → ℝ) (x : X) : ℝ :=
  Real.sqrt (ProbabilityTheory.centeredL2Norm (fun j : Fin m ↦ h j x) ^ 2 / (m - 1 : ℕ))

theorem scoreStd_def {X : Type*} {m : ℕ} (h : Fin m → X → ℝ) (x : X) :
    scoreStd h x = Real.sqrt ((∑ j : Fin m, (h j x - scoreMean h x) ^ 2) / (m - 1 : ℕ)) := by
  rw [scoreStd, ← ProbabilityTheory.sum_sq_centerVec]
  congr 2

theorem scoreStd_nonneg {X : Type*} {m : ℕ} (h : Fin m → X → ℝ) (x : X) :
    0 ≤ scoreStd h x :=
  Real.sqrt_nonneg _

/-- Empirical cumulative distribution function `F̂(t) = ProbabilityTheory.empiricalCdfOfFintype`
of per-sample score standard deviations on a dataset of size `n` (Definition 2,
`\label{def:: score SD}`). -/
@[expose] noncomputable def scoreStdEmpCDF {X : Type*} {n m : ℕ} (x : Fin n → X)
    (h : Fin m → X → ℝ) (t : ℝ) : ℝ :=
  if hn : n = 0 then 0 else
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    ProbabilityTheory.empiricalCdfOfFintype (fun i : Fin n ↦ scoreStd h (x i)) t

theorem scoreStdEmpCDF_def {X : Type*} {n m : ℕ} (x : Fin n → X)
    (h : Fin m → X → ℝ) (t : ℝ) :
    scoreStdEmpCDF x h t =
      ((Finset.univ.filter fun i : Fin n ↦ scoreStd h (x i) ≤ t).card : ℝ) / n := by
  by_cases hn : n = 0
  · subst hn
    simp [scoreStdEmpCDF]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    rw [scoreStdEmpCDF, dite_eq_right hn, ProbabilityTheory.empiricalCdfOfFintype_apply,
      Fintype.card_fin, inv_mul_eq_div]
    congr 1
    have hsum : ∑ i : Fin n, (Set.Iic t).indicator (1 : ℝ → ℝ) (scoreStd h (x i)) =
        ∑ i : Fin n, if scoreStd h (x i) ≤ t then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_apply]
      simp [Set.mem_Iic]
    rw [hsum, Finset.sum_boole]

/-- Predicate that `t` is a `q`-th empirical quantile (`q ∈ [0, 1]`) of the per-sample score
standard deviations, i.e., `F̂(t) = q` (Definition 2, `\label{def:: score SD}`). -/
def IsScoreStdQuantile {X : Type*} {n m : ℕ} (x : Fin n → X) (h : Fin m → X → ℝ)
    (q t : ℝ) : Prop :=
  q ∈ Set.Icc (0 : ℝ) 1 ∧ scoreStdEmpCDF x h t = q

theorem isScoreStdQuantile_def {X : Type*} {n m : ℕ} (x : Fin n → X) (h : Fin m → X → ℝ)
    (q t : ℝ) :
    IsScoreStdQuantile x h q t ↔ q ∈ Set.Icc (0 : ℝ) 1 ∧ scoreStdEmpCDF x h t = q := Iff.rfl

/-- Popoviciu upper bound: for any `m ≥ 2` and scores in `[0, 1]`,
`scoreStd h x ≤ (1 / 2) * √(m / (m - 1))`. -/
theorem scoreStd_le_half_sqrt_of_mem_Icc {X : Type*} {m : ℕ} (hm : 2 ≤ m)
    (h : Fin m → X → ℝ) (x : X) (hIcc : ∀ j : Fin m, h j x ∈ Set.Icc (0 : ℝ) 1) :
    scoreStd h x ≤ (1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (m - 1 : ℕ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := by
    have : 1 ≤ m - 1 := Nat.le_sub_one_of_lt hm
    exact Nat.cast_pos.mpr this
  have hmean_mem : scoreMean h x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [scoreMean_def]
    refine ⟨div_nonneg (Finset.sum_nonneg fun k _ ↦ (hIcc k).1) (le_of_lt hm_pos), ?_⟩
    rw [div_le_one hm_pos]
    calc
      ∑ k : Fin m, h k x ≤ ∑ _k : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ (hIcc k).2
      _ = m := by simp
  have hsum_eq : ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 =
      (∑ j : Fin m, (h j x - 1 / 2) ^ 2) - (m : ℝ) * (scoreMean h x - 1 / 2) ^ 2 := by
    have hmean_sum : ∑ j : Fin m, h j x = (m : ℝ) * scoreMean h x := by
      rw [scoreMean_def]
      field_simp [ne_of_gt hm_pos]
    calc
      ∑ j : Fin m, (h j x - scoreMean h x) ^ 2
        = ∑ j : Fin m, ((h j x - 1 / 2) - (scoreMean h x - 1 / 2)) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin m, ((h j x - 1 / 2) ^ 2 - 2 * (scoreMean h x - 1 / 2) * (h j x - 1 / 2) +
            (scoreMean h x - 1 / 2) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin m, (h j x - 1 / 2) ^ 2) -
            2 * (scoreMean h x - 1 / 2) * ∑ j : Fin m, (h j x - 1 / 2) +
            (m : ℝ) * (scoreMean h x - 1 / 2) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = (∑ j : Fin m, (h j x - 1 / 2) ^ 2) - (m : ℝ) * (scoreMean h x - 1 / 2) ^ 2 := by
            have hlin : ∑ j : Fin m, (h j x - 1 / 2) = (m : ℝ) * (scoreMean h x - 1 / 2) := by
              rw [Finset.sum_sub_distrib, hmean_sum, Finset.sum_const, Finset.card_fin,
                nsmul_eq_mul]
              ring
            rw [hlin]
            ring
  have hsum_le : ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 ≤ (m : ℝ) * (1 / 2 : ℝ) ^ 2 := by
    have hsq : ∀ j : Fin m, (h j x - 1 / 2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := fun j ↦ by
      have : |h j x - 1 / 2| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith [(hIcc j).1, (hIcc j).2]
      nlinarith [sq_abs (h j x - 1 / 2), abs_nonneg (h j x - 1 / 2)]
    have h1 : ∑ j : Fin m, (h j x - 1 / 2) ^ 2 ≤ (m : ℝ) * (1 / 2 : ℝ) ^ 2 := by
      calc
        ∑ j : Fin m, (h j x - 1 / 2) ^ 2 ≤ ∑ _j : Fin m, (1 / 2 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hsq j
        _ = (m : ℝ) * (1 / 2 : ℝ) ^ 2 := by simp
    have h2 : 0 ≤ (m : ℝ) * (scoreMean h x - 1 / 2) ^ 2 := by positivity
    linarith
  have hvar_le : (∑ j : Fin m, (h j x - scoreMean h x) ^ 2) / (m - 1 : ℕ) ≤
      ((1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / (m - 1 : ℕ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      (∑ j : Fin m, (h j x - scoreMean h x) ^ 2) / (m - 1 : ℕ)
        ≤ ((m : ℝ) * (1 / 2 : ℝ) ^ 2) / (m - 1 : ℕ) :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hm1_pos)
      _ = (1 / 2 : ℝ) ^ 2 * ((m : ℝ) / (m - 1 : ℕ)) := by ring
  rw [scoreStd_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hvar_le⟩

/-- Sharp straddling-threshold bound: if `m ≥ 2`, all scores `h_j(x)` lie in `[0, 1]`, and
`(1 / 4) * √(m / (m - 1)) < scoreStd h x`, then the models cannot all agree on the `1 / 2`
threshold at `x` (some model predicts `true` and another predicts `false`). -/
theorem exists_thresholdPredict_ne_of_scoreStd_gt {X : Type*} {m : ℕ} (hm : 2 ≤ m)
    (h : Fin m → X → ℝ) (x : X) (hIcc : ∀ j : Fin m, h j x ∈ Set.Icc (0 : ℝ) 1)
    (hstd : (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / (m - 1 : ℕ)) < scoreStd h x) :
    ∃ j j' : Fin m, thresholdPredict (h j) x ≠ thresholdPredict (h j') x := by
  by_contra hall
  push Not at hall
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := by
    have : 1 ≤ m - 1 := Nat.le_sub_one_of_lt hm
    exact Nat.cast_pos.mpr this
  have hsum_shift : ∀ c : ℝ,
      ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 ≤ ∑ j : Fin m, (h j x - c) ^ 2 := by
    intro c
    have hmean_sum : ∑ j : Fin m, h j x = (m : ℝ) * scoreMean h x := by
      rw [scoreMean_def]
      field_simp [ne_of_gt hm_pos]
    have hcalc : ∑ j : Fin m, (h j x - c) ^ 2 =
        ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 + (m : ℝ) * (scoreMean h x - c) ^ 2 := by
      calc
        ∑ j : Fin m, (h j x - c) ^ 2
          = ∑ j : Fin m, ((h j x - scoreMean h x) + (scoreMean h x - c)) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin m, ((h j x - scoreMean h x) ^ 2 +
              2 * (scoreMean h x - c) * (h j x - scoreMean h x) +
              (scoreMean h x - c) ^ 2) := by
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 +
              2 * (scoreMean h x - c) * ∑ j : Fin m, (h j x - scoreMean h x) +
              (m : ℝ) * (scoreMean h x - c) ^ 2 := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_fin, nsmul_eq_mul]
        _ = ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 + (m : ℝ) * (scoreMean h x - c) ^ 2 := by
              have hzero : ∑ j : Fin m, (h j x - scoreMean h x) = 0 := by
                rw [Finset.sum_sub_distrib, hmean_sum, Finset.sum_const, Finset.card_fin,
                  nsmul_eq_mul]
                ring
              rw [hzero, mul_zero, add_zero]
    linarith [show 0 ≤ (m : ℝ) * (scoreMean h x - c) ^ 2 by positivity]
  have hsum_le : ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 ≤ (m : ℝ) * (1 / 4 : ℝ) ^ 2 := by
    let j₀ : Fin m := ⟨0, by omega⟩
    by_cases hbase : thresholdPredict (h j₀) x = true
    · have hpt : ∀ j : Fin m, (h j x - 3 / 4) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := fun j ↦ by
        have hj_ge : 1 / 2 ≤ h j x := thresholdPredict_eq_true.mp ((hall j j₀).trans hbase)
        have hdiff : |h j x - 3 / 4| ≤ 1 / 4 := by
          rw [abs_le]
          constructor <;> linarith [(hIcc j).2]
        nlinarith [sq_abs (h j x - 3 / 4), abs_nonneg (h j x - 3 / 4)]
      calc
        ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 ≤ ∑ j : Fin m, (h j x - 3 / 4) ^ 2 :=
          hsum_shift (3 / 4)
        _ ≤ ∑ _j : Fin m, (1 / 4 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ hpt j
        _ = (m : ℝ) * (1 / 4 : ℝ) ^ 2 := by simp
    · have hbase' : thresholdPredict (h j₀) x = false := Bool.eq_false_iff.mpr hbase
      have hpt : ∀ j : Fin m, (h j x - 1 / 4) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := fun j ↦ by
        have hj_lt : h j x < 1 / 2 := thresholdPredict_eq_false.mp ((hall j j₀).trans hbase')
        have hdiff : |h j x - 1 / 4| ≤ 1 / 4 := by
          rw [abs_le]
          constructor <;> linarith [(hIcc j).1]
        nlinarith [sq_abs (h j x - 1 / 4), abs_nonneg (h j x - 1 / 4)]
      calc
        ∑ j : Fin m, (h j x - scoreMean h x) ^ 2 ≤ ∑ j : Fin m, (h j x - 1 / 4) ^ 2 :=
          hsum_shift (1 / 4)
        _ ≤ ∑ _j : Fin m, (1 / 4 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ hpt j
        _ = (m : ℝ) * (1 / 4 : ℝ) ^ 2 := by simp
  have hvar_le : (∑ j : Fin m, (h j x - scoreMean h x) ^ 2) / (m - 1 : ℕ) ≤
      ((1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / (m - 1 : ℕ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc
      (∑ j : Fin m, (h j x - scoreMean h x) ^ 2) / (m - 1 : ℕ)
        ≤ ((m : ℝ) * (1 / 4 : ℝ) ^ 2) / (m - 1 : ℕ) :=
          div_le_div_of_nonneg_right hsum_le (le_of_lt hm1_pos)
      _ = (1 / 4 : ℝ) ^ 2 * ((m : ℝ) / (m - 1 : ℕ)) := by ring
  have hstd_le : scoreStd h x ≤ (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / (m - 1 : ℕ)) := by
    rw [scoreStd_def]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hvar_le⟩
  linarith

/-- Corollary (`Sections/Section2-Problem-Formulation.tex:58`): when `m ≥ 2`, all scores lie in
`[0, 1]`, and the empirical standard deviation satisfies `1 / 2 ≤ scoreStd h x`, the models
necessarily disagree on the `1 / 2` threshold at `x`. -/
theorem exists_thresholdPredict_ne_of_half_le_scoreStd {X : Type*} {m : ℕ} (hm : 2 ≤ m)
    (h : Fin m → X → ℝ) (x : X) (hIcc : ∀ j : Fin m, h j x ∈ Set.Icc (0 : ℝ) 1)
    (hstd : 1 / 2 ≤ scoreStd h x) :
    ∃ j j' : Fin m, thresholdPredict (h j) x ≠ thresholdPredict (h j') x := by
  have hm1_pos : (0 : ℝ) < (m - 1 : ℕ) := by
    have : 1 ≤ m - 1 := Nat.le_sub_one_of_lt hm
    exact Nat.cast_pos.mpr this
  have hratio : (m : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 2 := by
    have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hm1_cast, div_le_iff₀ (by linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm])]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsqrt : Real.sqrt ((m : ℝ) / (m - 1 : ℕ)) < 2 := by
    calc
      Real.sqrt ((m : ℝ) / (m - 1 : ℕ)) ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hratio
      _ < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
  have hthresh : (1 / 4 : ℝ) * Real.sqrt ((m : ℝ) / (m - 1 : ℕ)) < scoreStd h x := by linarith
  exact exists_thresholdPredict_ne_of_scoreStd_gt hm h x hIcc hthresh

/-- Non-vacuity witness for `exists_thresholdPredict_ne_of_half_le_scoreStd` and
`exists_thresholdPredict_ne_of_scoreStd_gt`: `m = 2`, scores `0` and `1` have `scoreStd = √(1 / 2) ≥
1 / 2` and conflicting threshold predictions. -/
theorem exists_nonvacuous_scoreStd_conflict :
    ∃ (h : Fin 2 → ℝ → ℝ) (x : ℝ),
      (∀ j : Fin 2, h j x ∈ Set.Icc (0 : ℝ) 1) ∧
      (1 / 2 : ℝ) ≤ scoreStd h x ∧
      (1 / 4 : ℝ) * Real.sqrt ((2 : ℝ) / ((2 - 1 : ℕ) : ℝ)) < scoreStd h x ∧
      ∃ j j' : Fin 2, thresholdPredict (h j) x ≠ thresholdPredict (h j') x := by
  let h : Fin 2 → ℝ → ℝ := fun j _ ↦ if j = 0 then 0 else 1
  refine ⟨h, 0, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [h]
  · have hmean : scoreMean h 0 = 1 / 2 := by
      rw [scoreMean_def]
      simp [h, Fin.sum_univ_two]
    have hstd : scoreStd h 0 = Real.sqrt (1 / 2) := by
      rw [scoreStd_def, hmean]
      simp [h, Fin.sum_univ_two]
      norm_num
    rw [hstd, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · have hmean : scoreMean h 0 = 1 / 2 := by
      rw [scoreMean_def]
      simp [h, Fin.sum_univ_two]
    have hstd : scoreStd h 0 = Real.sqrt (1 / 2) := by
      rw [scoreStd_def, hmean]
      simp [h, Fin.sum_univ_two]
      norm_num
    rw [hstd]
    have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hrt2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    simp only [Nat.reduceSub, Nat.cast_one, div_one]
    linarith
  · refine ⟨0, 1, ?_⟩
    simp [h, thresholdPredict_def]
    norm_num

end MultiplicityMetrics

section GroupFairness

/-- Overall Accuracy Equality (OAE, Definition 3, `\label{def::OAE}`): the conditional accuracy
`ℙ(Ŷ = Y | S = s)` is equal across all groups `s` with nonzero probability mass. -/
def SatisfiesOAE {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → α) (Y Yhat : Ω → Bool) : Prop :=
  ∀ s s' : α, P {ω | S ω = s} ≠ 0 → P {ω | S ω = s'} ≠ 0 →
    (P[| {ω | S ω = s}]).real {ω | Yhat ω = Y ω} =
      (P[| {ω | S ω = s'}]).real {ω | Yhat ω = Y ω}

theorem satisfiesOAE_def {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → α) (Y Yhat : Ω → Bool) :
    SatisfiesOAE P S Y Yhat ↔
      ∀ s s' : α, P {ω | S ω = s} ≠ 0 → P {ω | S ω = s'} ≠ 0 →
        (P[| {ω | S ω = s}]).real {ω | Yhat ω = Y ω} =
          (P[| {ω | S ω = s'}]).real {ω | Yhat ω = Y ω} := Iff.rfl

/-- Empirical group accuracy `ProbabilityTheory.classificationAccuracy` of thresholded predictions
of `h` on group `g` in dataset `𝒟`. -/
@[expose] noncomputable def groupAccuracy {X α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → X)
    (s : Fin n → α) (y : Fin n → Bool) (h : X → ℝ) (g : α) : ℝ :=
  ProbabilityTheory.classificationAccuracy
    (Finset.univ.filter fun i : Fin n ↦ s i = g) (fun i ↦ thresholdPredict h (x i)) y

theorem groupAccuracy_def {X α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → X)
    (s : Fin n → α) (y : Fin n → Bool) (h : X → ℝ) (g : α) :
    groupAccuracy x s y h g =
      ((Finset.univ.filter fun i : Fin n ↦ s i = g ∧ thresholdPredict h (x i) = y i).card : ℝ) /
        ((Finset.univ.filter fun i : Fin n ↦ s i = g).card : ℝ) := by
  rw [groupAccuracy, ProbabilityTheory.classificationAccuracy_def, Finset.filter_filter]

/-- Empirical Overall Accuracy Equality on a finite dataset: every nonempty group has the exact
same empirical classification accuracy. -/
def SatisfiesEmpiricalOAE {X α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → X)
    (s : Fin n → α) (y : Fin n → Bool) (h : X → ℝ) : Prop :=
  ∀ g g' : α, (∃ i : Fin n, s i = g) → (∃ i : Fin n, s i = g') →
    groupAccuracy x s y h g = groupAccuracy x s y h g'

theorem satisfiesEmpiricalOAE_def {X α : Type*} [DecidableEq α] {n : ℕ} (x : Fin n → X)
    (s : Fin n → α) (y : Fin n → Bool) (h : X → ℝ) :
    SatisfiesEmpiricalOAE x s y h ↔
      ∀ g g' : α, (∃ i : Fin n, s i = g) → (∃ i : Fin n, s i = g') →
        groupAccuracy x s y h g = groupAccuracy x s y h g' := Iff.rfl

/-- Statistical Parity (SP): the positive prediction rate `ℙ(Ŷ = true | S = s)` is equal across
all groups `s` with nonzero probability mass. -/
def SatisfiesSP {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → α) (Yhat : Ω → Bool) : Prop :=
  ∀ s s' : α, P {ω | S ω = s} ≠ 0 → P {ω | S ω = s'} ≠ 0 →
    (P[| {ω | S ω = s}]).real {ω | Yhat ω = true} =
      (P[| {ω | S ω = s'}]).real {ω | Yhat ω = true}

/-- Equalized Odds (EO): `ℙ(Ŷ = true | S = s, Y = y)` is equal across all groups `s` and binary
labels `y ∈ Bool`. -/
def SatisfiesEO {Ω α : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → α) (Y Yhat : Ω → Bool) : Prop :=
  ∀ (s s' : α) (y : Bool),
    P {ω | S ω = s ∧ Y ω = y} ≠ 0 → P {ω | S ω = s' ∧ Y ω = y} ≠ 0 →
      (P[| {ω | S ω = s ∧ Y ω = y}]).real {ω | Yhat ω = true} =
        (P[| {ω | S ω = s' ∧ Y ω = y}]).real {ω | Yhat ω = true}

/-- True positive rate `TPR_{S=s} = ℙ(Ŷ = true | S = s, Y = true)` for binary group `s`. -/
@[expose] noncomputable def tprGroup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Y Yhat : Ω → Bool) (s : Bool) : ℝ :=
  (P[| {ω | S ω = s ∧ Y ω = true}]).real {ω | Yhat ω = true}

theorem tprGroup_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Y Yhat : Ω → Bool) (s : Bool) :
    tprGroup P S Y Yhat s = (P[| {ω | S ω = s ∧ Y ω = true}]).real {ω | Yhat ω = true} := rfl

/-- False positive rate `FPR_{S=s} = ℙ(Ŷ = true | S = s, Y = false)` for binary group `s`. -/
@[expose] noncomputable def fprGroup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Y Yhat : Ω → Bool) (s : Bool) : ℝ :=
  (P[| {ω | S ω = s ∧ Y ω = false}]).real {ω | Yhat ω = true}

theorem fprGroup_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Y Yhat : Ω → Bool) (s : Bool) :
    fprGroup P S Y Yhat s = (P[| {ω | S ω = s ∧ Y ω = false}]).real {ω | Yhat ω = true} := rfl

/-- Mean Equalized Odds (`\label{eq::EO}`):
`(1 / 2) (|TPR_{S=false} - TPR_{S=true}| + |FPR_{S=false} - FPR_{S=true}|)`. -/
@[expose] noncomputable def meanEO {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Y Yhat : Ω → Bool) : ℝ :=
  (1 / 2 : ℝ) *
    (|tprGroup P S Y Yhat false - tprGroup P S Y Yhat true| +
      |fprGroup P S Y Yhat false - fprGroup P S Y Yhat true|)

theorem meanEO_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Y Yhat : Ω → Bool) :
    meanEO P S Y Yhat =
      (1 / 2 : ℝ) *
        (|tprGroup P S Y Yhat false - tprGroup P S Y Yhat true| +
          |fprGroup P S Y Yhat false - fprGroup P S Y Yhat true|) := rfl

theorem meanEO_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S Y Yhat : Ω → Bool) :
    0 ≤ meanEO P S Y Yhat := by
  rw [meanEO_def]
  positivity

end GroupFairness

section EnsembleAndConfidence

/-- The `λ`-ensemble classifier `h^{ens, λ}(x) = ∑_{i=1}^m λ_i h_i(x)` for
`λ ∈ Convexity.StdSimplex ℝ (Fin m)` (Definition 4, `\label{def:ensemble}`). -/
@[expose] def ensembleClassifier {X : Type*} {m : ℕ} (w : StdSimplex ℝ (Fin m))
    (h : Fin m → X → ℝ) (x : X) : ℝ :=
  ∑ j : Fin m, w.weights j * h j x

theorem ensembleClassifier_def {X : Type*} {m : ℕ} (w : StdSimplex ℝ (Fin m))
    (h : Fin m → X → ℝ) (x : X) :
    ensembleClassifier w h x = ∑ j : Fin m, w.weights j * h j x := rfl

/-- A probability-simplex ensemble of `[0, 1]`-valued classifiers outputs scores in `[0, 1]`. -/
theorem ensembleClassifier_mem_Icc {X : Type*} {m : ℕ} (w : StdSimplex ℝ (Fin m))
    (h : Fin m → X → ℝ) (x : X) (hIcc : ∀ j : Fin m, h j x ∈ Set.Icc (0 : ℝ) 1) :
    ensembleClassifier w h x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ensembleClassifier_def]
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (w.weights_nonneg j) (hIcc j).1, ?_⟩
  calc
    ∑ j : Fin m, w.weights j * h j x ≤ ∑ j : Fin m, w.weights j * 1 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hIcc j).2 (w.weights_nonneg j)
    _ = ∑ j : Fin m, w.weights j := by simp
    _ = 1 := w.total_of_fintype

/-- `(P_X, δ, θ)`-confident classifier (Definition 5, `\label{def:strong}`):
`P_X.real {x | |h(x) - 1 / 2| < δ} < θ` for a probability measure `PX`. -/
noncomputable def IsConfidentClassifier {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (δ θ : ℝ) (h : X → ℝ) : Prop :=
  PX.real {x | |h x - 1 / 2| < δ} < θ

theorem isConfidentClassifier_def {X : Type*} [MeasurableSpace X] (PX : Measure X)
    (δ θ : ℝ) (h : X → ℝ) :
    IsConfidentClassifier PX δ θ h ↔ PX.real {x | |h x - 1 / 2| < δ} < θ := Iff.rfl

end EnsembleAndConfidence

end Papers.arxiv_2306_09425
