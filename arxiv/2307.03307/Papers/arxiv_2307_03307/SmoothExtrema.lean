module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ju, Serif Yesil, Mengyuan Sun,
   Chandra Chekuri, Edgar Solomonik, "Efficient parallel implementation of the multiplicative
   weight update method for graph-based linear programs", arXiv:2307.03307 (v3),
   https://arxiv.org/abs/2307.03307. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Function

/-!
# Smooth Maximum and Smooth Minimum Primitives for MWU

This module formalizes the smooth maximum (`smaxOn`, `smax`), smooth minimum (`sminOn`, `smin`),
and softmax/softmin gradient functionals (`gradSmaxOn`, `gradSmax`, `gradSminOn`, `gradSmin`) of
`arXiv:2307.03307v3` directly atop `Finset.logSumExp`, `Finset.softmax`, and `Finset.softmin` from
`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`:

1. **Additive sandwich bounds and subset monotonicity**:
   - `max_le_smaxOn`, `smaxOn_le_max_add`, `sminOn_le_min`, `min_sub_le_sminOn`, and
     `sminOn_subset_ge` (showing dropping satisfied covering rows increases `sminOn`).
2. **Convexity, concavity, and calculus gradients**:
   - `convexOn_univ_smaxOn`, `concaveOn_univ_sminOn`, Fréchet derivatives `hasFDerivAt_smaxOn` and
     `hasFDerivAt_sminOn`, and directional scalar derivatives `hasDerivAt_smaxOn_line` and
     `hasDerivAt_sminOn_line`.

## Main declarations

- `Papers.arxiv_2307_03307.smaxOn`, `Papers.arxiv_2307_03307.smax`,
  `Papers.arxiv_2307_03307.sminOn`, `Papers.arxiv_2307_03307.smin`
- `Papers.arxiv_2307_03307.gradSmaxOn`, `Papers.arxiv_2307_03307.gradSmax`,
  `Papers.arxiv_2307_03307.gradSminOn`, `Papers.arxiv_2307_03307.gradSmin`
- `Papers.arxiv_2307_03307.max_le_smaxOn`, `Papers.arxiv_2307_03307.smaxOn_le_max_add`,
  `Papers.arxiv_2307_03307.sminOn_le_min`, `Papers.arxiv_2307_03307.min_sub_le_sminOn`,
  `Papers.arxiv_2307_03307.sminOn_subset_ge`
- `Papers.arxiv_2307_03307.convexOn_univ_smaxOn`,
  `Papers.arxiv_2307_03307.concaveOn_univ_sminOn`,
  `Papers.arxiv_2307_03307.hasFDerivAt_smaxOn`, `Papers.arxiv_2307_03307.hasFDerivAt_sminOn`,
  `Papers.arxiv_2307_03307.hasDerivAt_smaxOn_line`,
  `Papers.arxiv_2307_03307.hasDerivAt_sminOn_line`

## Source correspondence

- `sample-authordraft.tex:625-652`: `smaxOn`, `smax`, `sminOn`, `smin`, `gradSmaxOn`, `gradSmax`,
  `gradSminOn`, `gradSmin`, `hasFDerivAt_smaxOn`, `hasFDerivAt_sminOn`.
- `sample-authordraft.tex:720`, `733`, `771`, `1378`: `sminOn_singleton`, `max_le_smaxOn`,
  `smaxOn_le_max_add`, `sminOn_le_min`, `min_sub_le_sminOn`, `sminOn_subset_ge`,
  `convexOn_univ_smaxOn`, `concaveOn_univ_sminOn`, `hasDerivAt_smaxOn_line`,
  `hasDerivAt_sminOn_line`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03307

open scoped BigOperators

/-- Smooth maximum `(1 / η) log (∑_{j ∈ s} exp (η y_j))` over `s : Finset ι`. -/
noncomputable def smaxOn {ι : Type*} (s : Finset ι) (η : ℝ) (y : ι → ℝ) : ℝ :=
  s.logSumExp (fun j ↦ η * y j) / η

lemma smaxOn_def {ι : Type*} (s : Finset ι) (η : ℝ) (y : ι → ℝ) :
    smaxOn s η y = s.logSumExp (fun j ↦ η * y j) / η := by rfl

/-- Smooth maximum over `Finset.univ`. -/
noncomputable def smax {ι : Type*} [Fintype ι] (η : ℝ) (y : ι → ℝ) : ℝ :=
  smaxOn Finset.univ η y

lemma smax_def {ι : Type*} [Fintype ι] (η : ℝ) (y : ι → ℝ) :
    smax η y = smaxOn Finset.univ η y := by rfl

/-- Smooth minimum `-(1 / η) log (∑_{k ∈ s} exp (-η z_k))` over `s : Finset ι`, defined as
`Finset.softmin s η z`. -/
noncomputable def sminOn {ι : Type*} (s : Finset ι) (η : ℝ) (z : ι → ℝ) : ℝ :=
  s.softmin η z

lemma sminOn_def {ι : Type*} (s : Finset ι) (η : ℝ) (z : ι → ℝ) :
    sminOn s η z = s.softmin η z := by rfl

lemma sminOn_eq_neg_logSumExp_div {ι : Type*} (s : Finset ι) (η : ℝ) (z : ι → ℝ) :
    sminOn s η z = -s.logSumExp (fun k ↦ -(η * z k)) / η := by rfl

/-- Smooth minimum over `Finset.univ`. -/
noncomputable def smin {ι : Type*} [Fintype ι] (η : ℝ) (z : ι → ℝ) : ℝ :=
  sminOn Finset.univ η z

lemma smin_def {ι : Type*} [Fintype ι] (η : ℝ) (z : ι → ℝ) :
    smin η z = sminOn Finset.univ η z := by rfl

/-- Gradient of `smaxOn s η`, equal to `s.softmax (fun r ↦ η * y r)` on `s` and `0` outside `s`. -/
noncomputable def gradSmaxOn {ι : Type*} [DecidableEq ι] (s : Finset ι) (η : ℝ) (y : ι → ℝ)
    (j : ι) : ℝ :=
  if j ∈ s then s.softmax (fun r ↦ η * y r) j else 0

lemma gradSmaxOn_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (η : ℝ) (y : ι → ℝ) :
    gradSmaxOn s η y = fun j ↦ if j ∈ s then s.softmax (fun r ↦ η * y r) j else 0 := by rfl

@[simp]
lemma gradSmaxOn_of_mem {ι : Type*} [DecidableEq ι] {s : Finset ι} (η : ℝ) (y : ι → ℝ)
    {j : ι} (hj : j ∈ s) :
    gradSmaxOn s η y j = s.softmax (fun r ↦ η * y r) j := by simp [gradSmaxOn, hj]

@[simp]
lemma gradSmaxOn_of_notMem {ι : Type*} [DecidableEq ι] {s : Finset ι} (η : ℝ) (y : ι → ℝ)
    {j : ι} (hj : j ∉ s) :
    gradSmaxOn s η y j = 0 := by simp [gradSmaxOn, hj]

/-- Gradient of `smax η` over `Finset.univ`. -/
noncomputable def gradSmax {ι : Type*} [Fintype ι] (η : ℝ) (y : ι → ℝ) (j : ι) : ℝ :=
  Finset.univ.softmax (fun r ↦ η * y r) j

lemma gradSmax_def {ι : Type*} [Fintype ι] (η : ℝ) (y : ι → ℝ) :
    gradSmax η y = Finset.univ.softmax (fun r ↦ η * y r) := by rfl

@[simp]
lemma gradSmax_apply {ι : Type*} [Fintype ι] (η : ℝ) (y : ι → ℝ) (j : ι) :
    gradSmax η y j = Finset.univ.softmax (fun r ↦ η * y r) j := by rfl

/-- Gradient of `sminOn s η`, equal to `s.softmax (fun r ↦ -(η * z r))` on `s` and `0` outside
`s`. -/
noncomputable def gradSminOn {ι : Type*} [DecidableEq ι] (s : Finset ι) (η : ℝ) (z : ι → ℝ)
    (k : ι) : ℝ :=
  if k ∈ s then s.softmax (fun r ↦ -(η * z r)) k else 0

lemma gradSminOn_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (η : ℝ) (z : ι → ℝ) :
    gradSminOn s η z = fun k ↦ if k ∈ s then s.softmax (fun r ↦ -(η * z r)) k else 0 := by rfl

@[simp]
lemma gradSminOn_of_mem {ι : Type*} [DecidableEq ι] {s : Finset ι} (η : ℝ) (z : ι → ℝ)
    {k : ι} (hk : k ∈ s) :
    gradSminOn s η z k = s.softmax (fun r ↦ -(η * z r)) k := by simp [gradSminOn, hk]

@[simp]
lemma gradSminOn_of_notMem {ι : Type*} [DecidableEq ι] {s : Finset ι} (η : ℝ) (z : ι → ℝ)
    {k : ι} (hk : k ∉ s) :
    gradSminOn s η z k = 0 := by simp [gradSminOn, hk]

/-- Gradient of `smin η` over `Finset.univ`. -/
noncomputable def gradSmin {ι : Type*} [Fintype ι] (η : ℝ) (z : ι → ℝ) (k : ι) : ℝ :=
  Finset.univ.softmax (fun r ↦ -(η * z r)) k

lemma gradSmin_def {ι : Type*} [Fintype ι] (η : ℝ) (z : ι → ℝ) :
    gradSmin η z = Finset.univ.softmax (fun r ↦ -(η * z r)) := by rfl

@[simp]
lemma gradSmin_apply {ι : Type*} [Fintype ι] (η : ℝ) (z : ι → ℝ) (k : ι) :
    gradSmin η z k = Finset.univ.softmax (fun r ↦ -(η * z r)) k := by rfl

/-- Coordinates of `gradSmax` are nonnegative. -/
theorem gradSmax_nonneg {ι : Type*} [Fintype ι] (η : ℝ) (y : ι → ℝ) (j : ι) :
    0 ≤ gradSmax η y j := Finset.softmax_nonneg _ _ _

/-- Coordinates of `gradSmax` sum to `1` on any nonempty finite index type. -/
theorem sum_gradSmax {ι : Type*} [Fintype ι] [Nonempty ι] (η : ℝ) (y : ι → ℝ) :
    ∑ j : ι, gradSmax η y j = 1 := Finset.sum_softmax Finset.univ_nonempty _

/-- Coordinates of `gradSminOn` are nonnegative. -/
theorem gradSminOn_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (η : ℝ) (z : ι → ℝ) (k : ι) :
    0 ≤ gradSminOn s η z k := by
  by_cases hk : k ∈ s <;> simp [hk, Finset.softmax_nonneg]

/-- Coordinates of `gradSminOn` on `s` are strictly positive. -/
theorem gradSminOn_pos {ι : Type*} [DecidableEq ι] {s : Finset ι} (η : ℝ) (z : ι → ℝ)
    {k : ι} (hk : k ∈ s) : 0 < gradSminOn s η z k := by
  rw [gradSminOn_of_mem η z hk]
  exact Finset.softmax_pos ⟨k, hk⟩ _ k

/-- Coordinates of `gradSminOn` sum to `1` over any nonempty `s : Finset ι`. -/
theorem sum_gradSminOn {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    (η : ℝ) (z : ι → ℝ) : ∑ k ∈ s, gradSminOn s η z k = 1 := by
  rw [Finset.sum_congr rfl fun k hk ↦ gradSminOn_of_mem η z hk]
  exact Finset.sum_softmax hs _

@[simp]
theorem smaxOn_singleton {ι : Type*} (a : ι) {η : ℝ} (hη : η ≠ 0) (y : ι → ℝ) :
    smaxOn {a} η y = y a := by
  simp [smaxOn_def, mul_div_cancel_left₀ _ hη]

/-- On a singleton constraint set `{a}`, `sminOn {a} η z = z a` (`η ≠ 0`). -/
@[simp]
theorem sminOn_singleton {ι : Type*} (a : ι) {η : ℝ} (hη : η ≠ 0) (z : ι → ℝ) :
    sminOn {a} η z = z a := by
  simp [sminOn_eq_neg_logSumExp_div, mul_div_cancel_left₀ _ hη]

/-- Lower bound `max_{j ∈ s} y_j ≤ smaxOn s η y` for `0 < η`. -/
theorem max_le_smaxOn {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : ι → ℝ) : s.sup' hs y ≤ smaxOn s η y := by
  refine s.sup'_le hs y fun j hj ↦ ?_
  rw [smaxOn_def, le_div_iff₀ hη, mul_comm]
  exact Finset.le_logSumExp (fun r ↦ η * y r) hj

/-- Upper bound `smaxOn s η y ≤ max_{j ∈ s} y_j + log(|s|) / η` for `0 < η`. -/
theorem smaxOn_le_max_add {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {η : ℝ} (hη : 0 < η)
    (y : ι → ℝ) : smaxOn s η y ≤ s.sup' hs y + Real.log s.card / η := by
  rw [smaxOn_def, div_le_iff₀ hη, add_mul, div_mul_cancel₀ _ hη.ne', mul_comm _ η]
  refine (Finset.logSumExp_le_sup'_add_log_card hs (fun j ↦ η * y j)).trans ?_
  gcongr
  exact s.sup'_le hs _ fun j hj ↦ mul_le_mul_of_nonneg_left (s.le_sup' y hj) hη.le

/-- Upper bound `sminOn s η z ≤ min_{k ∈ s} z_k` for `0 < η`. -/
theorem sminOn_le_min {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {η : ℝ} (hη : 0 < η)
    (z : ι → ℝ) : sminOn s η z ≤ s.inf' hs z :=
  Finset.softmin_le_inf' hs hη z

/-- Lower bound `min_{k ∈ s} z_k - log(|s|) / η ≤ sminOn s η z` for `0 < η`. -/
theorem min_sub_le_sminOn {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {η : ℝ} (hη : 0 < η)
    (z : ι → ℝ) : s.inf' hs z - Real.log s.card / η ≤ sminOn s η z :=
  Finset.inf'_sub_log_card_div_le_softmin hs hη z

/-- Pointwise monotonicity of `smaxOn s η` for `0 < η`. -/
theorem smaxOn_mono {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {η : ℝ} (hη : 0 < η)
    {y₁ y₂ : ι → ℝ} (h : ∀ j ∈ s, y₁ j ≤ y₂ j) : smaxOn s η y₁ ≤ smaxOn s η y₂ := by
  rw [smaxOn_def, smaxOn_def]
  exact div_le_div_of_nonneg_right
    (Finset.logSumExp_mono hs fun j hj ↦ mul_le_mul_of_nonneg_left (h j hj) hη.le) hη.le

/-- Strict increase of `smaxOn s η` when all coordinates on `s` are non-decreasing and at least
one coordinate strictly increases (`0 < η`). -/
theorem smaxOn_strictMono_of_exists_lt {ι : Type*} {s : Finset ι} {η : ℝ} (hη : 0 < η)
    {y₁ y₂ : ι → ℝ} (hle : ∀ j ∈ s, y₁ j ≤ y₂ j) (hlt : ∃ j ∈ s, y₁ j < y₂ j) :
    smaxOn s η y₁ < smaxOn s η y₂ := by
  rcases hlt with ⟨j₀, hj₀, hj₀lt⟩
  have hs : s.Nonempty := ⟨j₀, hj₀⟩
  rw [smaxOn_def, smaxOn_def, Finset.logSumExp_def, Finset.logSumExp_def]
  refine div_lt_div_of_pos_right (Real.log_lt_log (Finset.sum_exp_pos hs _) ?_) hη
  refine Finset.sum_lt_sum
    (fun j hj ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle j hj) hη.le)) ?_
  exact ⟨j₀, hj₀, Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hj₀lt hη)⟩

/-- Pointwise monotonicity of `sminOn s η` for `0 < η`. -/
theorem sminOn_mono {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {η : ℝ} (hη : 0 < η)
    {z₁ z₂ : ι → ℝ} (h : ∀ k ∈ s, z₁ k ≤ z₂ k) : sminOn s η z₁ ≤ sminOn s η z₂ := by
  rw [sminOn_eq_neg_logSumExp_div, sminOn_eq_neg_logSumExp_div]
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) hη.le
  exact Finset.logSumExp_mono hs fun k hk ↦
    neg_le_neg (mul_le_mul_of_nonneg_left (h k hk) hη.le)

/-- Dropping satisfied covering constraints (`t ⊆ s`, `t.Nonempty`) can only increase `sminOn`:
`sminOn s η z ≤ sminOn t η z` (`0 < η`). -/
theorem sminOn_subset_ge {ι : Type*} {t s : Finset ι} (ht : t.Nonempty) (hts : t ⊆ s)
    {η : ℝ} (hη : 0 < η) (z : ι → ℝ) : sminOn s η z ≤ sminOn t η z := by
  rw [sminOn_eq_neg_logSumExp_div, sminOn_eq_neg_logSumExp_div]
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) hη.le
  rw [Finset.logSumExp_def, Finset.logSumExp_def]
  exact Real.log_le_log (Finset.sum_exp_pos ht _)
    (Finset.sum_le_sum_of_subset_of_nonneg hts fun _ _ _ ↦ Real.exp_nonneg _)

/-- Global convexity of `smaxOn s η` on `Set.univ` for `s.Nonempty` and `0 < η`. -/
theorem convexOn_univ_smaxOn {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {η : ℝ} (hη : 0 < η) :
    ConvexOn ℝ Set.univ (smaxOn s η) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlse := (Finset.convexOn_univ_logSumExp hs).2 (Set.mem_univ (fun j ↦ η * x j))
    (Set.mem_univ (fun j ↦ η * y j)) ha hb hab
  have heq : (fun j ↦ η * (a • x + b • y) j) =
      a • (fun j ↦ η * x j) + b • (fun j ↦ η * y j) := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [smaxOn_def, smaxOn_def, smaxOn_def, heq]
  calc
    s.logSumExp (a • (fun j ↦ η * x j) + b • (fun j ↦ η * y j)) / η
        ≤ (a * s.logSumExp (fun j ↦ η * x j) + b * s.logSumExp (fun j ↦ η * y j)) / η :=
          div_le_div_of_nonneg_right hlse hη.le
    _ = a • (s.logSumExp (fun j ↦ η * x j) / η) + b • (s.logSumExp (fun j ↦ η * y j) / η) := by
          simp only [smul_eq_mul]; ring

/-- Global concavity of `sminOn s η` on `Set.univ` for `s.Nonempty` and `0 < η`. -/
theorem concaveOn_univ_sminOn {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {η : ℝ} (hη : 0 < η) :
    ConcaveOn ℝ Set.univ (sminOn s η) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlse := (Finset.convexOn_univ_logSumExp hs).2 (Set.mem_univ (fun k ↦ -(η * x k)))
    (Set.mem_univ (fun k ↦ -(η * y k))) ha hb hab
  have heq : (fun k ↦ -(η * (a • x + b • y) k)) =
      a • (fun k ↦ -(η * x k)) + b • (fun k ↦ -(η * y k)) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [sminOn_eq_neg_logSumExp_div, sminOn_eq_neg_logSumExp_div, sminOn_eq_neg_logSumExp_div, heq]
  have hdiv := div_le_div_of_nonneg_right (neg_le_neg hlse) hη.le
  calc
    a • (-s.logSumExp (fun k ↦ -(η * x k)) / η) + b • (-s.logSumExp (fun k ↦ -(η * y k)) / η)
        = -(a * s.logSumExp (fun k ↦ -(η * x k)) +
            b * s.logSumExp (fun k ↦ -(η * y k))) / η := by
          simp only [smul_eq_mul]; ring
    _ ≤ -s.logSumExp (a • (fun k ↦ -(η * x k)) + b • (fun k ↦ -(η * y k))) / η := hdiv

/-- Exact Fréchet derivative of `smaxOn s η` on `ι → ℝ`, proving `gradSmaxOn` is the calculus
gradient of `smaxOn`. -/
theorem hasFDerivAt_smaxOn {ι : Type*} [Finite ι] {s : Finset ι}
    (hs : s.Nonempty) {η : ℝ} (hη : η ≠ 0) (y : ι → ℝ) :
    HasFDerivAt (smaxOn s η)
      (∑ j ∈ s, (s.softmax (fun r ↦ η * y r) j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hterm : ∀ j ∈ s, HasFDerivAt (fun x : ι → ℝ ↦ Real.exp (η * x j))
      ((Real.exp (η * y j) * η) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := fun j _ ↦ by
    have hproj : HasFDerivAt (fun x : ι → ℝ ↦ η * x j)
        (η • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := by
      simpa using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt.const_mul η
    have hexp := (Real.hasDerivAt_exp (η * y j)).comp_hasFDerivAt y hproj
    simpa [Function.comp_def, smul_smul, mul_assoc] using hexp
  have hsum : HasFDerivAt (fun x : ι → ℝ ↦ ∑ j ∈ s, Real.exp (η * x j))
      (∑ j ∈ s, (Real.exp (η * y j) * η) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) y := by
    convert HasFDerivAt.sum hterm using 1
    ext x; simp
  have hlog := (Real.hasDerivAt_log (Finset.sum_exp_pos hs _).ne').comp_hasFDerivAt y hsum
  have hdiv := hlog.mul_const η⁻¹
  convert hdiv using 1
  · ext x; simp [smaxOn_def, Finset.logSumExp_def, div_eq_mul_inv]
  · ext v
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.softmax_apply]
    set Z := ∑ r ∈ s, Real.exp (η * y r)
    have hZ : Z ≠ 0 := (Finset.sum_exp_pos hs _).ne'
    calc
      ∑ j ∈ s, Real.exp (η * y j) / Z * v j
          = (∑ j ∈ s, Real.exp (η * y j) * η * v j) / (Z * η) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [hη, hZ]
      _ = η⁻¹ * (Z⁻¹ * ∑ j ∈ s, Real.exp (η * y j) * η * v j) := by field_simp [hη, hZ]

/-- Exact Fréchet derivative of `sminOn s η` on `ι → ℝ`, proving `gradSminOn` is the calculus
gradient of `sminOn`. -/
theorem hasFDerivAt_sminOn {ι : Type*} [Finite ι] {s : Finset ι}
    (hs : s.Nonempty) {η : ℝ} (hη : η ≠ 0) (z : ι → ℝ) :
    HasFDerivAt (sminOn s η)
      (∑ k ∈ s, (s.softmax (fun r ↦ -(η * z r)) k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k) z := by
  convert hasFDerivAt_smaxOn (ι := ι) hs (neg_ne_zero.mpr hη) z using 1
  · ext x
    simp [sminOn_eq_neg_logSumExp_div, smaxOn_def, neg_mul, div_neg, neg_div]
  · ext v
    simp [neg_mul]

/-- Directional scalar derivative of `t ↦ smaxOn s η (y + t • dy)`. -/
theorem hasDerivAt_smaxOn_line {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} (hη : η ≠ 0) (y dy : ι → ℝ) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ smaxOn s η (y + t • dy))
      (∑ j ∈ s, gradSmaxOn s η (y + α • dy) j * dy j) α := by
  have hterm : ∀ j ∈ s, HasDerivAt (fun t : ℝ ↦ Real.exp (η * (y j + t * dy j)))
      (Real.exp (η * (y j + α * dy j)) * (η * dy j)) α := fun j _ ↦ by
    have ht : HasDerivAt (fun t : ℝ ↦ y j + t * dy j) (0 + 1 * dy j) α :=
      (hasDerivAt_const α (y j)).add ((hasDerivAt_id α).mul_const (dy j))
    have hlin : HasDerivAt (fun t : ℝ ↦ η * (y j + t * dy j)) (η * dy j) α := by
      simpa using ht.const_mul η
    simpa [Function.comp_def] using (Real.hasDerivAt_exp _).comp α hlin
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j ∈ s, Real.exp (η * (y j + t * dy j)))
      (∑ j ∈ s, Real.exp (η * (y j + α * dy j)) * (η * dy j)) α := by
    convert HasDerivAt.sum hterm using 1
    ext t; simp
  have hpos : (∑ j ∈ s, Real.exp (η * (y j + α * dy j))) ≠ 0 :=
    (Finset.sum_exp_pos hs (fun j ↦ η * (y j + α * dy j))).ne'
  have hlog := (Real.hasDerivAt_log hpos).comp α hsum
  have hdiv := hlog.div_const η
  convert hdiv using 1
  · ext t; simp [smaxOn_def, Finset.logSumExp_def]
  · set Z := ∑ r ∈ s, Real.exp (η * (y r + α * dy r))
    calc
      ∑ j ∈ s, gradSmaxOn s η (y + α • dy) j * dy j
          = ∑ j ∈ s, Real.exp (η * (y j + α * dy j)) / Z * dy j :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [gradSmaxOn_of_mem _ _ hj, Finset.softmax_apply]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl
      _ = ((Z⁻¹ * ∑ j ∈ s, Real.exp (η * (y j + α * dy j)) * (η * dy j)) / η) := by
            rw [inv_mul_eq_div, Finset.sum_div, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [hη, hpos]

/-- Directional scalar derivative of `t ↦ sminOn s η (z + t • dz)`. -/
theorem hasDerivAt_sminOn_line {ι : Type*} [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty)
    {η : ℝ} (hη : η ≠ 0) (z dz : ι → ℝ) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ sminOn s η (z + t • dz))
      (∑ k ∈ s, gradSminOn s η (z + α • dz) k * dz k) α := by
  convert hasDerivAt_smaxOn_line hs (neg_ne_zero.mpr hη) z dz α using 1
  · ext t
    simp [sminOn_eq_neg_logSumExp_div, smaxOn_def, neg_mul, div_neg, neg_div]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [gradSminOn_of_mem _ _ hk, gradSmaxOn_of_mem _ _ hk]
    simp [Finset.softmax_apply, neg_mul]

end Papers.arxiv_2307_03307
