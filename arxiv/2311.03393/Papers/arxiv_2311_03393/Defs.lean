module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Chia Michael Yeh, Yan Zheng, Menghai
   Pan, Huiyuan Chen, Zhongfang Zhuang, Junpeng Wang, Liang Wang, Wei Zhang, Jeff M. Phillips,
   Eamonn Keogh, "Sketching Multidimensional Time Series for Fast Discord Mining",
   arXiv:2311.03393v3, https://arxiv.org/abs/2311.03393. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Sketched Multidimensional Time Series Discord Mining

This module formalizes Definitions 1–6 (Section 2.2, `main.tex:188-261`), the Count-Sketch
projection of multidimensional time series (Section 3.1, `main.tex:279-291`), the two-phase
sketched discord detection specification (Section 3.2, `main.tex:330-346`), and the dynamic
linearity identities for dimension addition, deletion, and point updates (Section 3.3,
`main.tex:397-402`) of Yeh et al. (`arXiv:2311.03393v3`).

## Main definitions

* `Papers.arxiv_2311_03393.TimeSeries`, `MultiTimeSeries`: single- and multi-dimensional
  real-valued time series (Definition 1, `main.tex:188-191`).
* `Papers.arxiv_2311_03393.subsequence`, `multiSubsequence`: length-`m` contiguous
  subsequences (Definition 2, `main.tex:195-199`).
* `Papers.arxiv_2311_03393.euclideanDist`, `zNormalize`, `zNormDist`, `IsZNormalized`:
  Euclidean and `z`-normalized Euclidean distances on subsequences (`main.tex:134-135, 207-213`).
* `Papers.arxiv_2311_03393.oneNNDistWith`, `oneNNDist`, `oneNNDistEuclid`: nearest-neighbor
  subsequence distance `1NN_dist` (Definition 3, `main.tex:205-208`).
* `Papers.arxiv_2311_03393.IsTimeSeriesDiscord`, `IsMultiDiscord`, `IsBasicMultiDiscord`:
  single-dimensional and multidimensional time series discords (Definitions 4–5,
  `main.tex:223-242`).
* `Papers.arxiv_2311_03393.abJoinMatrixProfile`, `selfJoinMatrixProfile`: ab-join and
  self-join matrix profiles (Definition 6, `main.tex:257-261`).
* `Papers.arxiv_2311_03393.sketchGroup`, `sketchSeries`, `sketchEstimate`: Count-Sketch
  projection of a multidimensional time series (Section 3.1, `main.tex:279-291`).
* `Papers.arxiv_2311_03393.IsSketchedDiscordTime`, `IsSketchedDiscordDim`: two-phase
  sketched discord detection (Section 3.2, `main.tex:330-346`).

## Main results

* `Papers.arxiv_2311_03393.exists_timeSeriesDiscordWith`,
  `Papers.arxiv_2311_03393.exists_multiDiscordWith`: existence of discords on valid lengths.
* `Papers.arxiv_2311_03393.isTimeSeriesDiscordWith_iff_isMax_abJoinMatrixProfileWith`,
  `Papers.arxiv_2311_03393.isMultiDiscordWith_iff_isMax_abJoinMatrixProfiles`: exact
  correspondence between matrix profile maxima and discords (`main.tex:262-269`).
* `Papers.arxiv_2311_03393.sketchSeries_add`, `sketchSeries_smul`,
  `sketchSeries_deleteDim`, `sketchSeries_updatePoint`, `sketchSeries_addDim`: dynamic
  linearity and update formulas for the Count-Sketch (Section 3.3, `main.tex:397-402`).
-/

public section

namespace Papers.arxiv_2311_03393

open Finset
open scoped BigOperators

/-! ### Section 2.2: Time Series, Subsequences, and Distances -/

/-- A single-dimensional real-valued time series of length `n` (Definition 1, `main.tex:188-191`).
Uses 0-based indexing `Fin n` matching `[d] = {0, ..., d - 1}` in Section 3.1 (`main.tex:282`). -/
abbrev TimeSeries (n : ℕ) : Type := Fin n → ℝ

/-- A `d`-dimensional time series of length `n`, i.e., a collection of `d` single-dimensional time
series (Definition 1, `main.tex:190`). -/
abbrev MultiTimeSeries (d n : ℕ) : Type := Fin d → TimeSeries n

/-- A length-`m` contiguous subsequence `T_{i, m}` starting at position `i` of a time series `T` of
length `n` with `m ≤ n` (Definition 2, `main.tex:195-199`). -/
def subsequence {n m : ℕ} (hm : m ≤ n) (T : TimeSeries n) (i : Fin (n + 1 - m)) : TimeSeries m :=
  fun t ↦ T ⟨i.1 + t.1, by omega⟩

/-- Pointwise evaluation of `subsequence`. -/
theorem subsequence_apply {n m : ℕ} (hm : m ≤ n) (T : TimeSeries n) (i : Fin (n + 1 - m))
    (t : Fin m) : subsequence hm T i t = T ⟨i.1 + t.1, by omega⟩ := by
  rfl

/-- The `i`-th length-`m` subsequence `T^{(j)}_{i, m}` in dimension `j` of a multidimensional time
series `T` (Definition 2, `main.tex:198`). -/
def multiSubsequence {d n m : ℕ} (hm : m ≤ n) (T : MultiTimeSeries d n) (j : Fin d)
    (i : Fin (n + 1 - m)) : TimeSeries m :=
  subsequence hm (T j) i

/-- Pointwise evaluation of `multiSubsequence`. -/
theorem multiSubsequence_apply {d n m : ℕ} (hm : m ≤ n) (T : MultiTimeSeries d n) (j : Fin d)
    (i : Fin (n + 1 - m)) (t : Fin m) :
    multiSubsequence hm T j i t = T j ⟨i.1 + t.1, by omega⟩ := by
  rfl

/-- Subsequence extraction commutes with pointwise addition. -/
theorem subsequence_add {n m : ℕ} (hm : m ≤ n) (T₁ T₂ : TimeSeries n) (i : Fin (n + 1 - m)) :
    subsequence hm (T₁ + T₂) i = subsequence hm T₁ i + subsequence hm T₂ i := by
  rfl

/-- Subsequence extraction commutes with pointwise subtraction. -/
theorem subsequence_sub {n m : ℕ} (hm : m ≤ n) (T₁ T₂ : TimeSeries n) (i : Fin (n + 1 - m)) :
    subsequence hm (T₁ - T₂) i = subsequence hm T₁ i - subsequence hm T₂ i := by
  rfl

/-- Subsequence extraction commutes with scalar multiplication. -/
theorem subsequence_smul {n m : ℕ} (hm : m ≤ n) (c : ℝ) (T : TimeSeries n) (i : Fin (n + 1 - m)) :
    subsequence hm (c • T) i = c • subsequence hm T i := by
  rfl

/-- Canonical embedding of a length-`m` time series into `EuclideanSpace ℝ (Fin m)`. -/
noncomputable abbrev toEuclidean {m : ℕ} (x : TimeSeries m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 x

/-- The Euclidean `L²` distance between two length-`m` subsequences via
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def euclideanDist {m : ℕ} (x y : TimeSeries m) : ℝ :=
  dist (toEuclidean x) (toEuclidean y)

/-- Explicit formula for `euclideanDist` as the square root of the sum of squared coordinate
differences. -/
theorem euclideanDist_eq_sqrt_sum_sq {m : ℕ} (x y : TimeSeries m) :
    euclideanDist x y = √(∑ t : Fin m, (x t - y t) ^ 2) := by
  simp only [euclideanDist, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

/-- Squared Euclidean distance equals the sum of squared coordinate differences. -/
theorem euclideanDist_sq_eq_sum {m : ℕ} (x y : TimeSeries m) :
    euclideanDist x y ^ 2 = ∑ t : Fin m, (x t - y t) ^ 2 := by
  rw [euclideanDist_eq_sqrt_sum_sq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Euclidean distance is nonnegative. -/
theorem euclideanDist_nonneg {m : ℕ} (x y : TimeSeries m) : 0 ≤ euclideanDist x y :=
  dist_nonneg

/-- Euclidean distance from a subsequence to itself is zero. -/
@[simp]
theorem euclideanDist_self {m : ℕ} (x : TimeSeries m) : euclideanDist x x = 0 :=
  dist_self _

/-- Euclidean distance is symmetric. -/
theorem euclideanDist_comm {m : ℕ} (x y : TimeSeries m) :
    euclideanDist x y = euclideanDist y x :=
  dist_comm _ _

/-- Triangle inequality for Euclidean distance on subsequences. -/
theorem euclideanDist_triangle {m : ℕ} (x y z : TimeSeries m) :
    euclideanDist x z ≤ euclideanDist x y + euclideanDist y z :=
  dist_triangle _ _ _

/-- Reverse triangle inequality for Euclidean distance on subsequences. -/
theorem abs_euclideanDist_sub_le {m : ℕ} (x y z : TimeSeries m) :
    |euclideanDist x z - euclideanDist y z| ≤ euclideanDist x y :=
  abs_dist_sub_le _ _ _

/-- Euclidean distance is translation invariant. -/
theorem euclideanDist_add_right {m : ℕ} (x y z : TimeSeries m) :
    euclideanDist (x + z) (y + z) = euclideanDist x y := by
  simp only [euclideanDist_eq_sqrt_sum_sq, Pi.add_apply, add_sub_add_right_eq_sub]

/-- Scaling both subsequences by `c` scales their Euclidean distance by `|c|`. -/
theorem euclideanDist_smul {m : ℕ} (c : ℝ) (x y : TimeSeries m) :
    euclideanDist (c • x) (c • y) = |c| * euclideanDist x y := by
  rw [euclideanDist_eq_sqrt_sum_sq, euclideanDist_eq_sqrt_sum_sq, ← Real.sqrt_sq_eq_abs c,
    ← Real.sqrt_mul (sq_nonneg c), mul_sum]
  congr 1
  refine sum_congr rfl fun t _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Multiplying both subsequences by a unit sign `s` (`s ^ 2 = 1`) preserves Euclidean distance. -/
theorem euclideanDist_smul_sign {m : ℕ} {s : ℝ} (hs : s ^ 2 = 1) (x y : TimeSeries m) :
    euclideanDist (s • x) (s • y) = euclideanDist x y := by
  rw [euclideanDist_smul]
  have habs : |s| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
  rw [habs, one_mul]

/-- Each coordinate difference is bounded above by the Euclidean distance. -/
theorem abs_sub_le_euclideanDist {m : ℕ} (x y : TimeSeries m) (t : Fin m) :
    |x t - y t| ≤ euclideanDist x y := by
  rw [euclideanDist_eq_sqrt_sum_sq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (fun i _ ↦ sq_nonneg (x i - y i)) (mem_univ t))

/-- Arithmetic mean of a length-`n` time series. -/
noncomputable def seriesMean {n : ℕ} (T : TimeSeries n) : ℝ :=
  (∑ i : Fin n, T i) / n

/-- Explicit formula for `seriesMean`. -/
theorem seriesMean_eq_sum_div {n : ℕ} (T : TimeSeries n) :
    seriesMean T = (∑ i : Fin n, T i) / n := by
  rfl

/-- Population variance of a length-`n` time series. -/
noncomputable def seriesVar {n : ℕ} (T : TimeSeries n) : ℝ :=
  (∑ i : Fin n, (T i - seriesMean T) ^ 2) / n

/-- Explicit formula for `seriesVar`. -/
theorem seriesVar_eq_sum_div {n : ℕ} (T : TimeSeries n) :
    seriesVar T = (∑ i : Fin n, (T i - seriesMean T) ^ 2) / n := by
  rfl

/-- Population standard deviation of a length-`n` time series. -/
noncomputable def seriesStd {n : ℕ} (T : TimeSeries n) : ℝ :=
  √(seriesVar T)

/-- Explicit formula for `seriesStd`. -/
theorem seriesStd_eq_sqrt_seriesVar {n : ℕ} (T : TimeSeries n) :
    seriesStd T = √(seriesVar T) := by
  rfl

/-- Population variance is nonnegative. -/
theorem seriesVar_nonneg {n : ℕ} (T : TimeSeries n) : 0 ≤ seriesVar T :=
  div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

/-- Population standard deviation is nonnegative. -/
theorem seriesStd_nonneg {n : ℕ} (T : TimeSeries n) : 0 ≤ seriesStd T :=
  Real.sqrt_nonneg _

/-- `z`-normalization of a time series `T`, standardizing it to mean `0` and standard deviation `1`
whenever `0 < seriesVar T` (`main.tex:134-135, 290, 365-369`). -/
noncomputable def zNormalize {n : ℕ} (T : TimeSeries n) : TimeSeries n :=
  fun i ↦ (T i - seriesMean T) / seriesStd T

/-- Pointwise evaluation of `zNormalize`. -/
theorem zNormalize_apply {n : ℕ} (T : TimeSeries n) (i : Fin n) :
    zNormalize T i = (T i - seriesMean T) / seriesStd T := by
  rfl

/-- Predicate asserting that a time series `T` is `z`-normalized: zero mean and unit population
variance (`main.tex:290, 692`). -/
def IsZNormalized {n : ℕ} (T : TimeSeries n) : Prop :=
  seriesMean T = 0 ∧ seriesVar T = 1

/-- Characterization of `IsZNormalized` in terms of mean and variance. -/
theorem isZNormalized_iff {n : ℕ} (T : TimeSeries n) :
    IsZNormalized T ↔ seriesMean T = 0 ∧ seriesVar T = 1 := by
  rfl

/-- The `z`-normalized Euclidean distance between two length-`m` subsequences
(Definition 3, `main.tex:207-213`). -/
noncomputable def zNormDist {m : ℕ} (x y : TimeSeries m) : ℝ :=
  euclideanDist (zNormalize x) (zNormalize y)

/-- Explicit formula for `zNormDist` via `euclideanDist`. -/
theorem zNormDist_eq_euclideanDist {m : ℕ} (x y : TimeSeries m) :
    zNormDist x y = euclideanDist (zNormalize x) (zNormalize y) := by
  rfl

/-- A `z`-normalized time series of length `n` has sum of squares equal to `n`. -/
theorem isZNormalized_sum_sq {n : ℕ} (hn : 0 < n) {T : TimeSeries n} (hT : IsZNormalized T) :
    ∑ i : Fin n, T i ^ 2 = n := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hvar := hT.2
  rw [seriesVar, hT.1] at hvar
  simp only [sub_zero] at hvar
  exact (div_eq_iff hne).mp hvar |>.trans (one_mul _)

/-- If `T` has positive length and positive variance, its `z`-normalization has mean `0` and
variance `1`. -/
theorem isZNormalized_zNormalize {n : ℕ} (hn : 0 < n) {T : TimeSeries n}
    (hvar : 0 < seriesVar T) : IsZNormalized (zNormalize T) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hstd_pos : 0 < seriesStd T := Real.sqrt_pos.mpr hvar
  have hsum_zero : ∑ i : Fin n, (T i - seriesMean T) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, seriesMean]
    field_simp
    ring
  have hmean : seriesMean (zNormalize T) = 0 := by
    rw [seriesMean]
    simp only [zNormalize, ← sum_div, hsum_zero, zero_div]
  refine ⟨hmean, ?_⟩
  rw [seriesVar, hmean]
  simp only [sub_zero, zNormalize, div_pow, ← sum_div, seriesStd, Real.sq_sqrt hvar.le]
  rw [div_right_comm, ← seriesVar, div_self hvar.ne']

/-- `z`-normalized Euclidean distance is nonnegative. -/
theorem zNormDist_nonneg {m : ℕ} (x y : TimeSeries m) : 0 ≤ zNormDist x y :=
  euclideanDist_nonneg _ _

/-- `z`-normalized Euclidean distance from a subsequence to itself is zero. -/
@[simp]
theorem zNormDist_self {m : ℕ} (x : TimeSeries m) : zNormDist x x = 0 :=
  euclideanDist_self _

/-- `z`-normalized Euclidean distance is symmetric. -/
theorem zNormDist_comm {m : ℕ} (x y : TimeSeries m) : zNormDist x y = zNormDist y x :=
  euclideanDist_comm _ _

/-- Triangle inequality for `z`-normalized Euclidean distance. -/
theorem zNormDist_triangle {m : ℕ} (x y z : TimeSeries m) :
    zNormDist x z ≤ zNormDist x y + zNormDist y z :=
  euclideanDist_triangle _ _ _

/-- Positive scaling leaves `z`-normalization unchanged. -/
theorem zNormalize_smul_pos {n : ℕ} {c : ℝ} (hc : 0 < c) (T : TimeSeries n) :
    zNormalize (c • T) = zNormalize T := by
  have hmean : seriesMean (c • T) = c * seriesMean T := by
    simp only [seriesMean, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_div_assoc]
  have hvar : seriesVar (c • T) = c ^ 2 * seriesVar T := by
    simp only [seriesVar, hmean, Pi.smul_apply, smul_eq_mul]
    have hterm : ∀ i : Fin n, (c * T i - c * seriesMean T) ^ 2 =
        c ^ 2 * (T i - seriesMean T) ^ 2 := fun i ↦ by ring
    simp only [hterm, ← mul_sum, mul_div_assoc]
  have hstd : seriesStd (c • T) = c * seriesStd T := by
    rw [seriesStd, hvar, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, seriesStd]
  ext i
  simp only [zNormalize, hmean, hstd, Pi.smul_apply, smul_eq_mul, ← mul_sub]
  exact mul_div_mul_left _ _ hc.ne'

/-- Negation commutes with `z`-normalization. -/
theorem zNormalize_neg {n : ℕ} (T : TimeSeries n) : zNormalize (-T) = -zNormalize T := by
  have hmean : seriesMean (-T) = -seriesMean T := by
    simp only [seriesMean, Pi.neg_apply, sum_neg_distrib, neg_div]
  have hvar : seriesVar (-T) = seriesVar T := by
    simp only [seriesVar, hmean, Pi.neg_apply]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  have hstd : seriesStd (-T) = seriesStd T := by
    rw [seriesStd, hvar, seriesStd]
  ext i
  simp only [zNormalize, hmean, hstd, Pi.neg_apply]
  ring

/-- Multiplying both subsequences by a unit sign `s` (`s ^ 2 = 1`) preserves `zNormDist`. -/
theorem zNormDist_smul_sign {m : ℕ} {s : ℝ} (hs : s ^ 2 = 1) (x y : TimeSeries m) :
    zNormDist (s • x) (s • y) = zNormDist x y := by
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · simp only [one_smul]
  · simp only [zNormDist, neg_one_smul, zNormalize_neg]
    simpa only [neg_one_smul] using
      euclideanDist_smul_sign (s := -1) (by norm_num) (zNormalize x) (zNormalize y)

/-! ### Definitions 3–6: 1NN Distance, Discords, and Matrix Profiles -/

/-- Auxiliary nonemptiness witness for the index set `Fin (n + 1 - m)` whenever `m ≤ n`. -/
private theorem univ_fin_sub_nonempty {n m : ℕ} (hm : m ≤ n) :
    (univ : Finset (Fin (n + 1 - m))).Nonempty :=
  ⟨⟨0, by omega⟩, mem_univ _⟩

/-- The one-nearest-neighbor distance function `1NN_dist(q, T)` with respect to an arbitrary
subsequence distance `distFn` (Definition 3, `main.tex:205-208`). -/
noncomputable def oneNNDistWith {n m : ℕ} (distFn : TimeSeries m → TimeSeries m → ℝ)
    (hm : m ≤ n) (q : TimeSeries m) (T : TimeSeries n) : ℝ :=
  univ.inf' (univ_fin_sub_nonempty hm) fun i ↦ distFn q (subsequence hm T i)

/-- The `z`-normalized `1NN_dist(q, T)` (Definition 3, `main.tex:205-208`). -/
noncomputable def oneNNDist {n m : ℕ} (hm : m ≤ n) (q : TimeSeries m) (T : TimeSeries n) : ℝ :=
  oneNNDistWith zNormDist hm q T

/-- Evaluation of `oneNNDist` via `oneNNDistWith`. -/
theorem oneNNDist_eq {n m : ℕ} (hm : m ≤ n) (q : TimeSeries m) (T : TimeSeries n) :
    oneNNDist hm q T = oneNNDistWith zNormDist hm q T := by
  rfl

/-- The raw Euclidean `1NN_dist(q, T)` used in the Appendix analysis of pre-standardized time
series (`main.tex:692-813`). -/
noncomputable def oneNNDistEuclid {n m : ℕ} (hm : m ≤ n) (q : TimeSeries m)
    (T : TimeSeries n) : ℝ :=
  oneNNDistWith euclideanDist hm q T

/-- Evaluation of `oneNNDistEuclid` via `oneNNDistWith`. -/
theorem oneNNDistEuclid_eq {n m : ℕ} (hm : m ≤ n) (q : TimeSeries m) (T : TimeSeries n) :
    oneNNDistEuclid hm q T = oneNNDistWith euclideanDist hm q T := by
  rfl

/-- `oneNNDistWith` is at most the distance to every subsequence of `T`. -/
theorem oneNNDistWith_le {n m : ℕ} (distFn : TimeSeries m → TimeSeries m → ℝ) (hm : m ≤ n)
    (q : TimeSeries m) (T : TimeSeries n) (i : Fin (n + 1 - m)) :
    oneNNDistWith distFn hm q T ≤ distFn q (subsequence hm T i) :=
  inf'_le _ (mem_univ i)

/-- Lower bound characterization of `oneNNDistWith`. -/
theorem le_oneNNDistWith_iff {n m : ℕ} (distFn : TimeSeries m → TimeSeries m → ℝ) (hm : m ≤ n)
    (q : TimeSeries m) (T : TimeSeries n) {c : ℝ} :
    c ≤ oneNNDistWith distFn hm q T ↔ ∀ i : Fin (n + 1 - m), c ≤ distFn q (subsequence hm T i) := by
  simp only [oneNNDistWith, le_inf'_iff, mem_univ, forall_const]

/-- Strict lower bound characterization of `oneNNDistWith`. -/
theorem lt_oneNNDistWith_iff {n m : ℕ} (distFn : TimeSeries m → TimeSeries m → ℝ) (hm : m ≤ n)
    (q : TimeSeries m) (T : TimeSeries n) {c : ℝ} :
    c < oneNNDistWith distFn hm q T ↔ ∀ i : Fin (n + 1 - m), c < distFn q (subsequence hm T i) := by
  simp only [oneNNDistWith, lt_inf'_iff, mem_univ, forall_const]

/-- The 1NN distance is attained by some subsequence `T_{i', m}` in `T`. -/
theorem exists_eq_oneNNDistWith {n m : ℕ} (distFn : TimeSeries m → TimeSeries m → ℝ) (hm : m ≤ n)
    (q : TimeSeries m) (T : TimeSeries n) :
    ∃ i : Fin (n + 1 - m), oneNNDistWith distFn hm q T = distFn q (subsequence hm T i) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_fin_sub_nonempty hm)
    (fun i ↦ distFn q (subsequence hm T i))
  exact ⟨i, hi⟩

/-- `oneNNDistWith` is nonnegative whenever `distFn` is nonnegative. -/
theorem oneNNDistWith_nonneg {n m : ℕ} {distFn : TimeSeries m → TimeSeries m → ℝ}
    (hnn : ∀ x y, 0 ≤ distFn x y) (hm : m ≤ n) (q : TimeSeries m) (T : TimeSeries n) :
    0 ≤ oneNNDistWith distFn hm q T :=
  (le_oneNNDistWith_iff distFn hm q T).mpr fun _ ↦ hnn _ _

/-- `oneNNDist` is nonnegative. -/
theorem oneNNDist_nonneg {n m : ℕ} (hm : m ≤ n) (q : TimeSeries m) (T : TimeSeries n) :
    0 ≤ oneNNDist hm q T :=
  oneNNDistWith_nonneg zNormDist_nonneg hm q T

/-- `oneNNDistEuclid` is nonnegative. -/
theorem oneNNDistEuclid_nonneg {n m : ℕ} (hm : m ≤ n) (q : TimeSeries m) (T : TimeSeries n) :
    0 ≤ oneNNDistEuclid hm q T :=
  oneNNDistWith_nonneg euclideanDist_nonneg hm q T

/-- Multiplying both query and reference series by a unit sign preserves `oneNNDistEuclid`. -/
theorem oneNNDistEuclid_smul_sign {n m : ℕ} {s : ℝ} (hs : s ^ 2 = 1) (hm : m ≤ n)
    (q : TimeSeries m) (T : TimeSeries n) :
    oneNNDistEuclid hm (s • q) (s • T) = oneNNDistEuclid hm q T := by
  simp only [oneNNDistEuclid, oneNNDistWith, subsequence_smul, euclideanDist_smul_sign hs]

/-- Multiplying both query and reference series by a unit sign preserves `oneNNDist`. -/
theorem oneNNDist_smul_sign {n m : ℕ} {s : ℝ} (hs : s ^ 2 = 1) (hm : m ≤ n)
    (q : TimeSeries m) (T : TimeSeries n) :
    oneNNDist hm (s • q) (s • T) = oneNNDist hm q T := by
  simp only [oneNNDist, oneNNDistWith, subsequence_smul, zNormDist_smul_sign hs]

/-- Single-dimensional time series discord predicate with respect to `distFn`
(Definition 4, `def:discord_2ts`, `main.tex:223-226`). -/
def IsTimeSeriesDiscordWith {nTrain nTest m : ℕ} (distFn : TimeSeries m → TimeSeries m → ℝ)
    (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest) (Ttrain : TimeSeries nTrain)
    (Ttest : TimeSeries nTest) (iStar : Fin (nTest + 1 - m)) : Prop :=
  ∀ i : Fin (nTest + 1 - m),
    oneNNDistWith distFn hmTrain (subsequence hmTest Ttest i) Ttrain ≤
      oneNNDistWith distFn hmTrain (subsequence hmTest Ttest iStar) Ttrain

/-- Single-dimensional time series discord using `z`-normalized Euclidean distance
(Definition 4, `def:discord_2ts`, `main.tex:223-226`). -/
def IsTimeSeriesDiscord {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) (iStar : Fin (nTest + 1 - m)) : Prop :=
  IsTimeSeriesDiscordWith zNormDist hmTrain hmTest Ttrain Ttest iStar

/-- Characterization of `IsTimeSeriesDiscord` via `IsTimeSeriesDiscordWith`. -/
theorem isTimeSeriesDiscord_iff {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest)
    (iStar : Fin (nTest + 1 - m)) :
    IsTimeSeriesDiscord hmTrain hmTest Ttrain Ttest iStar ↔
      IsTimeSeriesDiscordWith zNormDist hmTrain hmTest Ttrain Ttest iStar := by
  rfl

/-- Single-dimensional time series discord using Euclidean distance on pre-standardized series. -/
def IsTimeSeriesDiscordEuclid {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) (iStar : Fin (nTest + 1 - m)) : Prop :=
  IsTimeSeriesDiscordWith euclideanDist hmTrain hmTest Ttrain Ttest iStar

/-- Characterization of `IsTimeSeriesDiscordEuclid`. -/
theorem isTimeSeriesDiscordEuclid_iff {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest)
    (iStar : Fin (nTest + 1 - m)) :
    IsTimeSeriesDiscordEuclid hmTrain hmTest Ttrain Ttest iStar ↔
      ∀ i : Fin (nTest + 1 - m),
        oneNNDistEuclid hmTrain (subsequence hmTest Ttest i) Ttrain ≤
          oneNNDistEuclid hmTrain (subsequence hmTest Ttest iStar) Ttrain := by
  rfl

/-- Every pair of valid-length time series admits a time series discord. -/
theorem exists_timeSeriesDiscordWith {nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) :
    ∃ iStar : Fin (nTest + 1 - m),
      IsTimeSeriesDiscordWith distFn hmTrain hmTest Ttrain Ttest iStar := by
  obtain ⟨iStar, -, hiStar⟩ := exists_max_image univ
    (fun i ↦ oneNNDistWith distFn hmTrain (subsequence hmTest Ttest i) Ttrain)
    (univ_fin_sub_nonempty hmTest)
  exact ⟨iStar, fun i ↦ hiStar i (mem_univ i)⟩

/-- Dimensional multidimensional time series discord `(jStar, iStar)` with respect to `distFn`
(Definition 5, `def:multi_discord`, `main.tex:230-242`). -/
def IsMultiDiscordWith {d nTrain nTest m : ℕ} (distFn : TimeSeries m → TimeSeries m → ℝ)
    (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest) (Ttrain : MultiTimeSeries d nTrain)
    (Ttest : MultiTimeSeries d nTest) (jStar : Fin d) (iStar : Fin (nTest + 1 - m)) : Prop :=
  ∀ (j : Fin d) (i : Fin (nTest + 1 - m)),
    oneNNDistWith distFn hmTrain (multiSubsequence hmTest Ttest j i) (Ttrain j) ≤
      oneNNDistWith distFn hmTrain (multiSubsequence hmTest Ttest jStar iStar) (Ttrain jStar)

/-- Dimensional multidimensional time series discord using `z`-normalized Euclidean distance
(Definition 5, `def:multi_discord`, `main.tex:230-242`). -/
def IsMultiDiscord {d nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (jStar : Fin d) (iStar : Fin (nTest + 1 - m)) : Prop :=
  IsMultiDiscordWith zNormDist hmTrain hmTest Ttrain Ttest jStar iStar

/-- Characterization of `IsMultiDiscord` via `IsMultiDiscordWith`. -/
theorem isMultiDiscord_iff {d nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (jStar : Fin d) (iStar : Fin (nTest + 1 - m)) :
    IsMultiDiscord hmTrain hmTest Ttrain Ttest jStar iStar ↔
      IsMultiDiscordWith zNormDist hmTrain hmTest Ttrain Ttest jStar iStar := by
  rfl

/-- Dimensional multidimensional time series discord using Euclidean distance. -/
def IsMultiDiscordEuclid {d nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (jStar : Fin d) (iStar : Fin (nTest + 1 - m)) : Prop :=
  IsMultiDiscordWith euclideanDist hmTrain hmTest Ttrain Ttest jStar iStar

/-- Characterization of `IsMultiDiscordEuclid` via `IsMultiDiscordWith`. -/
theorem isMultiDiscordEuclid_iff {d nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (jStar : Fin d) (iStar : Fin (nTest + 1 - m)) :
    IsMultiDiscordEuclid hmTrain hmTest Ttrain Ttest jStar iStar ↔
      IsMultiDiscordWith euclideanDist hmTrain hmTest Ttrain Ttest jStar iStar := by
  rfl

/-- Basic multidimensional time series discord identifying the temporal index `iStar`
(Definition 5, `main.tex:241`). -/
def IsBasicMultiDiscordWith {d nTrain nTest m : ℕ} (distFn : TimeSeries m → TimeSeries m → ℝ)
    (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest) (Ttrain : MultiTimeSeries d nTrain)
    (Ttest : MultiTimeSeries d nTest) (iStar : Fin (nTest + 1 - m)) : Prop :=
  ∃ jStar : Fin d, IsMultiDiscordWith distFn hmTrain hmTest Ttrain Ttest jStar iStar

/-- Characterization of `IsBasicMultiDiscordWith`. -/
theorem isBasicMultiDiscordWith_iff {d nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (iStar : Fin (nTest + 1 - m)) :
    IsBasicMultiDiscordWith distFn hmTrain hmTest Ttrain Ttest iStar ↔
      ∃ jStar : Fin d, IsMultiDiscordWith distFn hmTrain hmTest Ttrain Ttest jStar iStar := by
  rfl

/-- Basic multidimensional time series discord using `z`-normalized Euclidean distance
(Definition 5, `main.tex:241`). -/
def IsBasicMultiDiscord {d nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (iStar : Fin (nTest + 1 - m)) : Prop :=
  IsBasicMultiDiscordWith zNormDist hmTrain hmTest Ttrain Ttest iStar

/-- Characterization of `IsBasicMultiDiscord` via `IsBasicMultiDiscordWith`. -/
theorem isBasicMultiDiscord_iff {d nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (iStar : Fin (nTest + 1 - m)) :
    IsBasicMultiDiscord hmTrain hmTest Ttrain Ttest iStar ↔
      IsBasicMultiDiscordWith zNormDist hmTrain hmTest Ttrain Ttest iStar := by
  rfl

/-- Every nonempty multidimensional time series pair of valid lengths admits a multidimensional
time series discord. -/
theorem exists_multiDiscordWith {d nTrain nTest m : ℕ} (hd : 0 < d)
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest) :
    ∃ (jStar : Fin d) (iStar : Fin (nTest + 1 - m)),
      IsMultiDiscordWith distFn hmTrain hmTest Ttrain Ttest jStar iStar := by
  have hne : (univ : Finset (Fin d × Fin (nTest + 1 - m))).Nonempty :=
    ⟨(⟨0, hd⟩, ⟨0, by omega⟩), mem_univ _⟩
  obtain ⟨⟨jStar, iStar⟩, -, hmax⟩ := exists_max_image univ
    (fun p : Fin d × Fin (nTest + 1 - m) ↦
      oneNNDistWith distFn hmTrain (multiSubsequence hmTest Ttest p.1 p.2) (Ttrain p.1)) hne
  exact ⟨jStar, iStar, fun j i ↦ hmax (j, i) (mem_univ _)⟩

/-- The ab-join matrix profile `P ∈ ℝ^{n_test - m + 1}` with respect to `distFn`
(Definition 6, `def:mp_2ts`, `main.tex:257-261`). -/
noncomputable def abJoinMatrixProfileWith {nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) : TimeSeries (nTest + 1 - m) :=
  fun i ↦ oneNNDistWith distFn hmTrain (subsequence hmTest Ttest i) Ttrain

/-- The `z`-normalized ab-join matrix profile (Definition 6, `def:mp_2ts`, `main.tex:257-261`). -/
noncomputable def abJoinMatrixProfile {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) :
    TimeSeries (nTest + 1 - m) :=
  abJoinMatrixProfileWith zNormDist hmTrain hmTest Ttrain Ttest

/-- Explicit formula for `abJoinMatrixProfile`. -/
theorem abJoinMatrixProfile_eq {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) :
    abJoinMatrixProfile hmTrain hmTest Ttrain Ttest =
      abJoinMatrixProfileWith zNormDist hmTrain hmTest Ttrain Ttest := by
  rfl

/-- The Euclidean ab-join matrix profile. -/
noncomputable def abJoinMatrixProfileEuclid {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) :
    TimeSeries (nTest + 1 - m) :=
  abJoinMatrixProfileWith euclideanDist hmTrain hmTest Ttrain Ttest

/-- Explicit formula for `abJoinMatrixProfileEuclid`. -/
theorem abJoinMatrixProfileEuclid_eq {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) :
    abJoinMatrixProfileEuclid hmTrain hmTest Ttrain Ttest =
      abJoinMatrixProfileWith euclideanDist hmTrain hmTest Ttrain Ttest := by
  rfl

/-- The self-join matrix profile (`T_test = T_train`, Definition 6, `main.tex:259`). -/
noncomputable def selfJoinMatrixProfile {n m : ℕ} (hm : m ≤ n) (T : TimeSeries n) :
    TimeSeries (n + 1 - m) :=
  abJoinMatrixProfile hm hm T T

/-- Explicit formula for `selfJoinMatrixProfile`. -/
theorem selfJoinMatrixProfile_eq {n m : ℕ} (hm : m ≤ n) (T : TimeSeries n) :
    selfJoinMatrixProfile hm T = abJoinMatrixProfile hm hm T T := by
  rfl

/-- The entries of the ab-join matrix profile are the 1NN distances of each test subsequence. -/
theorem abJoinMatrixProfileWith_apply {nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) (i : Fin (nTest + 1 - m)) :
    abJoinMatrixProfileWith distFn hmTrain hmTest Ttrain Ttest i =
      oneNNDistWith distFn hmTrain (subsequence hmTest Ttest i) Ttrain := by
  rfl

/-- Exact equivalence between single-dimensional discords and maxima of the ab-join matrix profile
(`main.tex:262-264`). -/
theorem isTimeSeriesDiscordWith_iff_isMax_abJoinMatrixProfileWith {nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : TimeSeries nTrain) (Ttest : TimeSeries nTest) (iStar : Fin (nTest + 1 - m)) :
    IsTimeSeriesDiscordWith distFn hmTrain hmTest Ttrain Ttest iStar ↔
      ∀ i : Fin (nTest + 1 - m),
        abJoinMatrixProfileWith distFn hmTrain hmTest Ttrain Ttest i ≤
          abJoinMatrixProfileWith distFn hmTrain hmTest Ttrain Ttest iStar := by
  rfl

/-- Exact equivalence between multidimensional discords and maxima across the `d` per-dimension
ab-join matrix profiles (`main.tex:269-270`). -/
theorem isMultiDiscordWith_iff_isMax_abJoinMatrixProfiles {d nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (jStar : Fin d) (iStar : Fin (nTest + 1 - m)) :
    IsMultiDiscordWith distFn hmTrain hmTest Ttrain Ttest jStar iStar ↔
      ∀ (j : Fin d) (i : Fin (nTest + 1 - m)),
        abJoinMatrixProfileWith distFn hmTrain hmTest (Ttrain j) (Ttest j) i ≤
          abJoinMatrixProfileWith distFn hmTrain hmTest (Ttrain jStar) (Ttest jStar) iStar := by
  rfl

/-! ### Section 3.1–3.3: Count-Sketch Projection, Detection, and Dynamic Linearity -/

/-- The set `J_g = {j ∈ [d] | h(j) = g}` of dimensions mapped to group `g` (Section 3.1,
`main.tex:287`). -/
def sketchGroup {d k : ℕ} (h : Fin d → Fin k) (g : Fin k) : Finset (Fin d) :=
  univ.filter fun j ↦ h j = g

/-- Membership characterization for `sketchGroup`. -/
@[simp]
theorem mem_sketchGroup {d k : ℕ} (h : Fin d → Fin k) (g : Fin k) (j : Fin d) :
    j ∈ sketchGroup h g ↔ h j = g := by
  simp only [sketchGroup, mem_filter, mem_univ, true_and]

/-- The Count-Sketch projection `R^{(g)} = ∑_{j ∈ J_g} s(j) T^{(j)}` mapping a `d`-dimensional
time series to a `k`-dimensional sketched time series (Section 3.1, `main.tex:287`). -/
def sketchSeries {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T : MultiTimeSeries d n) : MultiTimeSeries k n :=
  fun g i ↦ ∑ j ∈ sketchGroup h g, s j * T j i

/-- Indicator-sum expansion of `sketchSeries`, aligning with `Cslib.Probability.CountSketch`. -/
theorem sketchSeries_eq_sum_ite {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T : MultiTimeSeries d n) (g : Fin k) (i : Fin n) :
    sketchSeries h s T g i = ∑ j : Fin d, if h j = g then T j i * s j else 0 := by
  rw [sketchSeries, sketchGroup, sum_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- The Count-Sketch point estimate `s(j) R^{(h(j))}_i` for `T^{(j)}_i`
(Section 3.4 & Appendix, `main.tex:415, 641-648`). -/
def sketchEstimate {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n) : ℝ :=
  s j * sketchSeries h s T (h j) i

/-- Evaluation formula for `sketchEstimate`. -/
theorem sketchEstimate_eq_mul_sketchSeries {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n) :
    sketchEstimate h s T j i = s j * sketchSeries h s T (h j) i := by
  rfl

/-- Difference of two `sketchSubsequenceEstimate`s equals `sketchEstimate` applied to the
pointwise subsequence-difference time series. -/
theorem sketchEstimate_subsequence_diff {d k nTrain nTest m : ℕ}
    (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest) (h : Fin d → Fin k) (s : Fin d → ℝ)
    (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (j : Fin d) (i : Fin (nTest + 1 - m)) (i' : Fin (nTrain + 1 - m)) (t : Fin m) :
    sketchEstimate h s
        (fun j' u ↦ multiSubsequence hmTest Ttest j' i u - multiSubsequence hmTrain Ttrain j' i' u)
        j t =
      sketchEstimate h s Ttest j ⟨i.1 + t.1, by omega⟩ -
        sketchEstimate h s Ttrain j ⟨i'.1 + t.1, by omega⟩ := by
  simp only [sketchEstimate, sketchSeries, multiSubsequence_apply, mul_sub, sum_sub_distrib]

/-- Decomposition of `sketchEstimate` into the signal term `T^{(j)}_i` plus collision noise
(Appendix, `main.tex:653`). -/
theorem sketchEstimate_eq_add_noise {d k n : ℕ} (h : Fin d → Fin k) {s : Fin d → ℝ}
    (hs : ∀ j', s j' ^ 2 = 1) (T : MultiTimeSeries d n) (j : Fin d) (i : Fin n) :
    sketchEstimate h s T j i =
      T j i + ∑ j' ∈ univ.erase j, if h j' = h j then s j * s j' * T j' i else 0 := by
  rw [sketchEstimate, sketchSeries_eq_sum_ite, mul_sum, ← add_sum_erase _ _ (mem_univ j)]
  simp only [↓reduceIte]
  have hdiag : s j * (T j i * s j) = T j i := by
    calc s j * (T j i * s j) = s j ^ 2 * T j i := by ring
      _ = T j i := by rw [hs j, one_mul]
  rw [hdiag]
  congr 1
  refine sum_congr rfl fun j' _ ↦ ?_
  split_ifs <;> ring

/-- Subsequence of the Count-Sketch estimate `s(j) R^{(h(j))}_{i, m}` (`main.tex:700-705`). -/
def sketchSubsequenceEstimate {d k n m : ℕ} (hm : m ≤ n) (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T : MultiTimeSeries d n) (j : Fin d) (i : Fin (n + 1 - m)) : TimeSeries m :=
  fun t ↦ sketchEstimate h s T j ⟨i.1 + t.1, by omega⟩

/-- Pointwise evaluation of `sketchSubsequenceEstimate`. -/
theorem sketchSubsequenceEstimate_apply {d k n m : ℕ} (hm : m ≤ n) (h : Fin d → Fin k)
    (s : Fin d → ℝ) (T : MultiTimeSeries d n) (j : Fin d) (i : Fin (n + 1 - m)) (t : Fin m) :
    sketchSubsequenceEstimate hm h s T j i t = sketchEstimate h s T j ⟨i.1 + t.1, by omega⟩ := by
  rfl

/-- `sketchSubsequenceEstimate` equals `s(j)` times the subsequence of `R^{(h(j))}`. -/
theorem sketchSubsequenceEstimate_eq_smul {d k n m : ℕ} (hm : m ≤ n) (h : Fin d → Fin k)
    (s : Fin d → ℝ) (T : MultiTimeSeries d n) (j : Fin d) (i : Fin (n + 1 - m)) :
    sketchSubsequenceEstimate hm h s T j i =
      s j • multiSubsequence hm (sketchSeries h s T) (h j) i := by
  rfl

/-- Linearity of `sketchSeries` with respect to addition (Section 3.3, `main.tex:398`). -/
theorem sketchSeries_add {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T₁ T₂ : MultiTimeSeries d n) :
    sketchSeries h s (T₁ + T₂) = sketchSeries h s T₁ + sketchSeries h s T₂ := by
  ext g i
  simp only [sketchSeries, Pi.add_apply, mul_add, sum_add_distrib]

/-- Linearity of `sketchSeries` with respect to subtraction (Section 3.3, `main.tex:398`). -/
theorem sketchSeries_sub {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T₁ T₂ : MultiTimeSeries d n) :
    sketchSeries h s (T₁ - T₂) = sketchSeries h s T₁ - sketchSeries h s T₂ := by
  ext g i
  simp only [sketchSeries, Pi.sub_apply, mul_sub, sum_sub_distrib]

/-- Linearity of `sketchSeries` with respect to scalar multiplication (Section 3.3,
`main.tex:398`). -/
theorem sketchSeries_smul {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ) (c : ℝ)
    (T : MultiTimeSeries d n) :
    sketchSeries h s (c • T) = c • sketchSeries h s T := by
  ext g i
  simp only [sketchSeries, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ by ring

/-- Dynamic dimension deletion identity: zeroing dimension `j₀` subtracts `s(j₀) T^{(j₀)}` from
group `h(j₀)` and leaves every other group unchanged (Section 3.3, `main.tex:400-401`). -/
theorem sketchSeries_deleteDim {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T : MultiTimeSeries d n) (j₀ : Fin d) (g : Fin k) (i : Fin n) :
    sketchSeries h s (Function.update T j₀ (0 : TimeSeries n)) g i =
      sketchSeries h s T g i - if h j₀ = g then s j₀ * T j₀ i else 0 := by
  simp only [sketchSeries_eq_sum_ite]
  rw [← add_sum_erase _ _ (mem_univ j₀), ← add_sum_erase (s := univ) (a := j₀) _ (mem_univ j₀)]
  have hrest :
      ∑ j ∈ univ.erase j₀,
        (if h j = g then Function.update T j₀ (0 : TimeSeries n) j i * s j else 0) =
      ∑ j ∈ univ.erase j₀, (if h j = g then T j i * s j else 0) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  simp only [Pi.zero_apply, zero_mul, ite_self, zero_add]
  split_ifs <;> ring

/-- Dynamic point update identity: increasing `T^{(j₀)}_{i₀}` by `δ` adds `s(j₀) δ` to
`R^{(h(j₀))}_{i₀}` and leaves all other entries unchanged (Section 3.3, `main.tex:401-402`). -/
theorem sketchSeries_updatePoint {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T : MultiTimeSeries d n) (j₀ : Fin d) (i₀ : Fin n) (δ : ℝ) (g : Fin k) (i : Fin n) :
    sketchSeries h s
      (fun j t ↦ T j t + if j = j₀ ∧ t = i₀ then δ else 0) g i =
      sketchSeries h s T g i + if h j₀ = g ∧ i = i₀ then s j₀ * δ else 0 := by
  simp only [sketchSeries_eq_sum_ite]
  rw [← add_sum_erase _ _ (mem_univ j₀), ← add_sum_erase (s := univ) (a := j₀) _ (mem_univ j₀)]
  have hrest :
      ∑ j ∈ univ.erase j₀,
        (if h j = g then (T j i + if j = j₀ ∧ i = i₀ then δ else 0) * s j else 0) =
      ∑ j ∈ univ.erase j₀, (if h j = g then T j i * s j else 0) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ j₀ := ne_of_mem_erase hj
    simp only [hne, false_and, ↓reduceIte, add_zero]
  rw [hrest]
  by_cases hg : h j₀ = g <;> by_cases hi : i = i₀
  · simp only [hg, hi, and_self, ↓reduceIte]; ring
  · simp [hg, hi]
  · simp [hg, hi]
  · simp [hg, hi]

/-- Dynamic dimension addition identity: appending a new dimension `T_new` with bucket `g_new` and
sign `s_new` adds `s_new * T_new` to group `g_new` and leaves all other groups unchanged
(Section 3.3, `main.tex:398-402`). -/
theorem sketchSeries_addDim {d k n : ℕ} (h : Fin d → Fin k) (s : Fin d → ℝ)
    (T : MultiTimeSeries d n) (gNew : Fin k) (sNew : ℝ) (Tnew : TimeSeries n)
    (g : Fin k) (i : Fin n) :
    sketchSeries (Fin.snoc h gNew) (Fin.snoc s sNew) (Fin.snoc T Tnew) g i =
      sketchSeries h s T g i + if gNew = g then sNew * Tnew i else 0 := by
  simp only [sketchSeries_eq_sum_ite, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  split_ifs <;> ring

/-- When `d = 1` and `k = 1`, the unique sketched group `0` is simply `s(0)` times dimension `0`. -/
theorem sketchSeries_one_one {n : ℕ} (h : Fin 1 → Fin 1) (s : Fin 1 → ℝ)
    (T : MultiTimeSeries 1 n) :
    sketchSeries h s T 0 = s 0 • T 0 := by
  ext i
  rw [sketchSeries_eq_sum_ite, Fin.sum_univ_one]
  have h0 : h 0 = 0 := Subsingleton.elim _ _
  simp only [h0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Phase 1 of sketched discord detection (Section 3.2, `main.tex:336-339`): identifies a sketched
group `gStar` and test window `iStar` maximizing the matrix profile on the `k`-dimensional
sketched time series `(R_train, R_test)`. -/
def IsSketchedDiscordTime {d k nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (h : Fin d → Fin k) (s : Fin d → ℝ) (Ttrain : MultiTimeSeries d nTrain)
    (Ttest : MultiTimeSeries d nTest) (gStar : Fin k) (iStar : Fin (nTest + 1 - m)) : Prop :=
  IsMultiDiscordWith distFn hmTrain hmTest (sketchSeries h s Ttrain) (sketchSeries h s Ttest)
    gStar iStar

/-- Characterization of `IsSketchedDiscordTime`. -/
theorem isSketchedDiscordTime_iff {d k nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (h : Fin d → Fin k) (s : Fin d → ℝ) (Ttrain : MultiTimeSeries d nTrain)
    (Ttest : MultiTimeSeries d nTest) (gStar : Fin k) (iStar : Fin (nTest + 1 - m)) :
    IsSketchedDiscordTime distFn hmTrain hmTest h s Ttrain Ttest gStar iStar ↔
      ∀ (g : Fin k) (i : Fin (nTest + 1 - m)),
        oneNNDistWith distFn hmTrain
            (multiSubsequence hmTest (sketchSeries h s Ttest) g i) (sketchSeries h s Ttrain g) ≤
          oneNNDistWith distFn hmTrain
            (multiSubsequence hmTest (sketchSeries h s Ttest) gStar iStar)
            (sketchSeries h s Ttrain gStar) := by
  rfl

/-- Phase 2 of sketched discord detection (Section 3.2, `main.tex:341-345`): given the candidate
group `gStar` and time index `iStar` from Phase 1, selects the dimension `jStar ∈ J_{gStar}`
maximizing `1NN_dist(T^{(j)}_{test, iStar, m}, T^{(j)}_{train})`. -/
def IsSketchedDiscordDim {d k nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (h : Fin d → Fin k) (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (gStar : Fin k) (iStar : Fin (nTest + 1 - m)) (jStar : Fin d) : Prop :=
  jStar ∈ sketchGroup h gStar ∧
    ∀ j ∈ sketchGroup h gStar,
      oneNNDistWith distFn hmTrain (multiSubsequence hmTest Ttest j iStar) (Ttrain j) ≤
        oneNNDistWith distFn hmTrain (multiSubsequence hmTest Ttest jStar iStar) (Ttrain jStar)

/-- Characterization of `IsSketchedDiscordDim`. -/
theorem isSketchedDiscordDim_iff {d k nTrain nTest m : ℕ}
    (distFn : TimeSeries m → TimeSeries m → ℝ) (hmTrain : m ≤ nTrain) (hmTest : m ≤ nTest)
    (h : Fin d → Fin k) (Ttrain : MultiTimeSeries d nTrain) (Ttest : MultiTimeSeries d nTest)
    (gStar : Fin k) (iStar : Fin (nTest + 1 - m)) (jStar : Fin d) :
    IsSketchedDiscordDim distFn hmTrain hmTest h Ttrain Ttest gStar iStar jStar ↔
      jStar ∈ sketchGroup h gStar ∧
        ∀ j ∈ sketchGroup h gStar,
          oneNNDistWith distFn hmTrain (multiSubsequence hmTest Ttest j iStar) (Ttrain j) ≤
            oneNNDistWith distFn hmTrain (multiSubsequence hmTest Ttest jStar iStar)
              (Ttrain jStar) := by
  rfl

/-- When `d = 1`, `k = 1`, and `s(0) ∈ {-1, +1}`, Phase-1 sketched Euclidean discord detection is
identical to exact single-dimensional Euclidean discord detection. -/
theorem isSketchedDiscordTime_one_one_iff_euclid {nTrain nTest m : ℕ} (hmTrain : m ≤ nTrain)
    (hmTest : m ≤ nTest) (h : Fin 1 → Fin 1) {s : Fin 1 → ℝ} (hs : s 0 ^ 2 = 1)
    (Ttrain : MultiTimeSeries 1 nTrain) (Ttest : MultiTimeSeries 1 nTest)
    (iStar : Fin (nTest + 1 - m)) :
    IsSketchedDiscordTime euclideanDist hmTrain hmTest h s Ttrain Ttest 0 iStar ↔
      IsTimeSeriesDiscordEuclid hmTrain hmTest (Ttrain 0) (Ttest 0) iStar := by
  simp only [IsSketchedDiscordTime, IsMultiDiscordWith, IsTimeSeriesDiscordEuclid,
    IsTimeSeriesDiscordWith, multiSubsequence, sketchSeries_one_one, Fin.forall_fin_one]
  refine forall_congr' fun i ↦ ?_
  have h1 : oneNNDistWith euclideanDist hmTrain (subsequence hmTest (s 0 • Ttest 0) i)
      (s 0 • Ttrain 0) =
      oneNNDistWith euclideanDist hmTrain (subsequence hmTest (Ttest 0) i) (Ttrain 0) := by
    rw [subsequence_smul]
    exact oneNNDistEuclid_smul_sign hs hmTrain _ _
  have h2 : oneNNDistWith euclideanDist hmTrain (subsequence hmTest (s 0 • Ttest 0) iStar)
      (s 0 • Ttrain 0) =
      oneNNDistWith euclideanDist hmTrain (subsequence hmTest (Ttest 0) iStar) (Ttrain 0) := by
    rw [subsequence_smul]
    exact oneNNDistEuclid_smul_sign hs hmTrain _ _
  rw [h1, h2]

end Papers.arxiv_2311_03393
