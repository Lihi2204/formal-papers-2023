
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Michael Persiianov,
   Pavel Dvurechensky, Alexander Gasnikov, "Algorithms for Euclidean-regularised Optimal
   Transport", arXiv:2307.00321 (v1), https://arxiv.org/abs/2307.00321. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00321.Common

/-!
# Feasibility Rounding onto the Transport Polytope (Altschuler et al. Algorithm 2 / Lemma 7)

Formalizes the matrix rounding procedure of Altschuler, Niles-Weed, and Rigollet (2017, Algorithm 2
and Lemma 7), used in Algorithms 2 and 4 (`main.tex:309-323` and `main.tex:407-421`) of
Pasechnyuk–Persiianov–Dvurechensky–Gasnikov (`arXiv:2307.00321v1`) to project any nonnegative
matrix onto `Matrix.transportPolytope a b` while controlling the $\ell_1$ perturbation and
transportation cost error.

## Main declarations

* `Papers.arxiv_2307_00321.roundPlan`: Altschuler–Niles-Weed–Rigollet rounding map sending a
  nonnegative matrix `F` and simplex marginals `(a, b)` into `Matrix.transportPolytope a b`.
* `Papers.arxiv_2307_00321.roundPlan_mem_transportPolytope`: feasibility of `roundPlan F a b`.
* `Papers.arxiv_2307_00321.l1_sub_roundPlan_le_asymm`,
  `Papers.arxiv_2307_00321.l1_sub_roundPlan_le`: entrywise $\ell_1$ bound
  `‖roundPlan F a b - F‖₁ ≤ ‖F 1_m - a‖₁ + 2 ‖F^T 1_n - b‖₁ ≤ 2 (‖F 1_m - a‖₁ + ‖F^T 1_n - b‖₁)`.
* `Papers.arxiv_2307_00321.abs_otCost_roundPlan_sub_le`,
  `Papers.arxiv_2307_00321.otCost_roundPlan_sub_le`: transportation cost error bound via
  `infNorm C`.
* `Papers.arxiv_2307_00321.l1_marginal_err_le_sqrt_mul_norm`: Cauchy–Schwarz bound from
  $\ell_1$ marginal residual to `‖margOp F - pairToVec a b‖`.

## Source correspondence

* Section 3.2 (`main.tex:296-300`) and Section 3.3 (`main.tex:384` and Algorithm 4):
  `roundPlan`, `roundPlan_mem_transportPolytope`, `l1_sub_roundPlan_le`,
  `otCost_roundPlan_sub_le`, `l1_marginal_err_le_sqrt_mul_norm`.

## Formalization Notes

See `README.md#formalization-notes` regarding the second inequality at `main.tex:385` (missing
`√(n + m)` factor in passing from `‖A[X_k] - B‖₁` to `‖X_k - X^*_reg‖₂`; corrected here via
`norm_margOp_le`).
-/

public section

noncomputable section

open scoped BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2307_00321

section ScaleDefs

variable {ι κ : Type*}

/-- Row rescaling factor `x_i = min(1, a_i / ∑ j, F i j)` (defined as `1` when the row sum is at
most `a_i`). -/
def rowScaleFactor [Fintype κ] (F : Matrix ι κ ℝ) (a : ι → ℝ) (i : ι) : ℝ :=
  if ∑ j, F i j ≤ a i then 1 else a i / ∑ j, F i j

theorem rowScaleFactor_def [Fintype κ] (F : Matrix ι κ ℝ) (a : ι → ℝ) (i : ι) :
    rowScaleFactor F a i = if ∑ j, F i j ≤ a i then 1 else a i / ∑ j, F i j := (rfl)

/-- Step 1 of Altschuler–Niles-Weed–Rigollet rounding: scale rows so row sums do not exceed `a`. -/
def roundRowScale [Fintype κ] (F : Matrix ι κ ℝ) (a : ι → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ rowScaleFactor F a i * F i j

theorem roundRowScale_def [Fintype κ] (F : Matrix ι κ ℝ) (a : ι → ℝ) :
    roundRowScale F a = Matrix.of fun i j ↦ rowScaleFactor F a i * F i j := (rfl)

/-- Column rescaling factor `y_j = min(1, b_j / ∑ i, F' i j)` (defined as `1` when the column sum
is at most `b_j`). -/
def colScaleFactor [Fintype ι] (F' : Matrix ι κ ℝ) (b : κ → ℝ) (j : κ) : ℝ :=
  if ∑ i, F' i j ≤ b j then 1 else b j / ∑ i, F' i j

theorem colScaleFactor_def [Fintype ι] (F' : Matrix ι κ ℝ) (b : κ → ℝ) (j : κ) :
    colScaleFactor F' b j = if ∑ i, F' i j ≤ b j then 1 else b j / ∑ i, F' i j := (rfl)

/-- Step 2 of Altschuler–Niles-Weed–Rigollet rounding: scale columns so column sums do not exceed
`b`. -/
def roundColScale [Fintype ι] (F' : Matrix ι κ ℝ) (b : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ F' i j * colScaleFactor F' b j

theorem roundColScale_def [Fintype ι] (F' : Matrix ι κ ℝ) (b : κ → ℝ) :
    roundColScale F' b = Matrix.of fun i j ↦ F' i j * colScaleFactor F' b j := (rfl)

/-- **Altschuler–Niles-Weed–Rigollet (2017) Algorithm 2 rounding**: rescales rows of `F` below `a`,
then columns below `b`, and adds a nonnegative rank-1 residual to hit marginals `(a, b)`. -/
def roundPlan [Fintype ι] [Fintype κ] (F : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    Matrix ι κ ℝ :=
  let F' := roundRowScale F a
  let F'' := roundColScale F' b
  let errA := fun i ↦ a i - ∑ j, F'' i j
  let errB := fun j ↦ b j - ∑ i, F'' i j
  let m := ∑ i, errA i
  Matrix.of fun i j ↦ F'' i j + if m = 0 then 0 else errA i * errB j / m

theorem roundPlan_def [Fintype ι] [Fintype κ] (F : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    roundPlan F a b =
      let F'' := roundColScale (roundRowScale F a) b
      let errA := fun i ↦ a i - ∑ j, F'' i j
      let errB := fun j ↦ b j - ∑ i, F'' i j
      let m := ∑ i, errA i
      Matrix.of fun i j ↦ F'' i j + if m = 0 then 0 else errA i * errB j / m := (rfl)

end ScaleDefs

section RowHelpers

variable {ι κ : Type*} [Fintype κ]

private lemma rowScaleFactor_nonneg {F : Matrix ι κ ℝ} {a : ι → ℝ} {i : ι}
    (hF : ∀ j, 0 ≤ F i j) (ha : 0 ≤ a i) : 0 ≤ rowScaleFactor F a i := by
  rw [rowScaleFactor_def]
  split_ifs with h
  · exact zero_le_one
  · exact div_nonneg ha (Finset.sum_nonneg fun j _ ↦ hF j)

private lemma rowScaleFactor_le_one {F : Matrix ι κ ℝ} {a : ι → ℝ} {i : ι}
    (ha : 0 ≤ a i) : rowScaleFactor F a i ≤ 1 := by
  rw [rowScaleFactor_def]
  split_ifs with h
  · exact le_rfl
  · have hlt : a i < ∑ j, F i j := lt_of_not_ge h
    have hpos : 0 < ∑ j, F i j := lt_of_le_of_lt ha hlt
    exact (div_le_one hpos).2 hlt.le

private lemma roundRowScale_nonneg {F : Matrix ι κ ℝ} {a : ι → ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (ha : ∀ i, 0 ≤ a i) (i : ι) (j : κ) :
    0 ≤ roundRowScale F a i j :=
  mul_nonneg (rowScaleFactor_nonneg (hF i) (ha i)) (hF i j)

private lemma roundRowScale_le {F : Matrix ι κ ℝ} {a : ι → ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (ha : ∀ i, 0 ≤ a i) (i : ι) (j : κ) :
    roundRowScale F a i j ≤ F i j :=
  mul_le_of_le_one_left (hF i j) (rowScaleFactor_le_one (ha i))

private lemma sum_roundRowScale_eq_min {F : Matrix ι κ ℝ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : ι) :
    ∑ j, roundRowScale F a i j = min (a i) (∑ j, F i j) := by
  simp only [roundRowScale_def, Matrix.of_apply, ← Finset.mul_sum, rowScaleFactor_def]
  split_ifs with h
  · rw [one_mul, min_eq_right h]
  · have hlt : a i < ∑ j, F i j := lt_of_not_ge h
    have hpos : 0 < ∑ j, F i j := lt_of_le_of_lt (ha i) hlt
    rw [div_mul_cancel₀ _ hpos.ne', min_eq_left hlt.le]

private lemma sum_roundRowScale_le {F : Matrix ι κ ℝ} {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (i : ι) :
    ∑ j, roundRowScale F a i j ≤ a i :=
  (sum_roundRowScale_eq_min ha i).le.trans (min_le_left _ _)

end RowHelpers

section ColHelpers

variable {ι κ : Type*} [Fintype ι]

private lemma colScaleFactor_nonneg {F' : Matrix ι κ ℝ} {b : κ → ℝ} {j : κ}
    (hF : ∀ i, 0 ≤ F' i j) (hb : 0 ≤ b j) : 0 ≤ colScaleFactor F' b j := by
  rw [colScaleFactor_def]
  split_ifs with h
  · exact zero_le_one
  · exact div_nonneg hb (Finset.sum_nonneg fun i _ ↦ hF i)

private lemma colScaleFactor_le_one {F' : Matrix ι κ ℝ} {b : κ → ℝ} {j : κ}
    (hb : 0 ≤ b j) : colScaleFactor F' b j ≤ 1 := by
  rw [colScaleFactor_def]
  split_ifs with h
  · exact le_rfl
  · have hlt : b j < ∑ i, F' i j := lt_of_not_ge h
    have hpos : 0 < ∑ i, F' i j := lt_of_le_of_lt hb hlt
    exact (div_le_one hpos).2 hlt.le

private lemma roundColScale_nonneg {F' : Matrix ι κ ℝ} {b : κ → ℝ}
    (hF : ∀ i j, 0 ≤ F' i j) (hb : ∀ j, 0 ≤ b j) (i : ι) (j : κ) :
    0 ≤ roundColScale F' b i j :=
  mul_nonneg (hF i j) (colScaleFactor_nonneg (fun i' ↦ hF i' j) (hb j))

private lemma roundColScale_le {F' : Matrix ι κ ℝ} {b : κ → ℝ}
    (hF : ∀ i j, 0 ≤ F' i j) (hb : ∀ j, 0 ≤ b j) (i : ι) (j : κ) :
    roundColScale F' b i j ≤ F' i j :=
  mul_le_of_le_one_right (hF i j) (colScaleFactor_le_one (hb j))

private lemma sum_roundColScale_col_eq_min {F' : Matrix ι κ ℝ} {b : κ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (j : κ) :
    ∑ i, roundColScale F' b i j = min (b j) (∑ i, F' i j) := by
  simp only [roundColScale_def, Matrix.of_apply, ← Finset.sum_mul, colScaleFactor_def]
  split_ifs with h
  · rw [mul_one, min_eq_right h]
  · have hlt : b j < ∑ i, F' i j := lt_of_not_ge h
    have hpos : 0 < ∑ i, F' i j := lt_of_le_of_lt (hb j) hlt
    rw [mul_div_cancel₀ _ hpos.ne', min_eq_left hlt.le]

private lemma sum_roundColScale_col_le {F' : Matrix ι κ ℝ} {b : κ → ℝ}
    (hb : ∀ j, 0 ≤ b j) (j : κ) :
    ∑ i, roundColScale F' b i j ≤ b j :=
  (sum_roundColScale_col_eq_min hb j).le.trans (min_le_left _ _)

end ColHelpers

section RoundingTheorems

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma sum_roundColScale_row_le {F : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (i : ι) :
    ∑ j, roundColScale (roundRowScale F a) b i j ≤ a i := by
  calc ∑ j, roundColScale (roundRowScale F a) b i j
      ≤ ∑ j, roundRowScale F a i j :=
        Finset.sum_le_sum fun j _ ↦
          roundColScale_le (roundRowScale_nonneg hF ha) hb i j
    _ ≤ a i := sum_roundRowScale_le ha i

/-- Entrywise nonnegativity of `roundPlan F a b`. -/
theorem roundPlan_nonneg {F : Matrix ι κ ℝ} (hF : ∀ i j, 0 ≤ F i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (i : ι) (j : κ) :
    0 ≤ roundPlan F a b i j := by
  set F' := roundRowScale F a
  set F'' := roundColScale F' b
  have hF''nn : ∀ i' j', 0 ≤ F'' i' j' := roundColScale_nonneg (roundRowScale_nonneg hF ha) hb
  have herrA : ∀ i', 0 ≤ a i' - ∑ j', F'' i' j' := fun i' ↦
    sub_nonneg.2 (sum_roundColScale_row_le hF ha hb i')
  have herrB : ∀ j', 0 ≤ b j' - ∑ i', F'' i' j' := fun j' ↦
    sub_nonneg.2 (sum_roundColScale_col_le hb j')
  have hm : 0 ≤ ∑ i', (a i' - ∑ j', F'' i' j') := Finset.sum_nonneg fun i' _ ↦ herrA i'
  rw [roundPlan_def]
  dsimp only [Matrix.of_apply]
  refine add_nonneg (hF''nn i j) ?_
  split_ifs with h0
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (herrA i) (herrB j)) hm

/-- `roundPlan F a b` satisfies exact marginals `Matrix.HasMarginals _ a b`. -/
theorem roundPlan_hasMarginals {F : Matrix ι κ ℝ} (hF : ∀ i j, 0 ≤ F i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    Matrix.HasMarginals (roundPlan F a b) a b := by
  set F' := roundRowScale F a
  set F'' := roundColScale F' b
  set errA : ι → ℝ := fun i ↦ a i - ∑ j, F'' i j
  set errB : κ → ℝ := fun j ↦ b j - ∑ i, F'' i j
  set m : ℝ := ∑ i, errA i
  have herrA : ∀ i, 0 ≤ errA i := fun i ↦
    sub_nonneg.2 (sum_roundColScale_row_le hF ha.nonneg hb.nonneg i)
  have herrB : ∀ j, 0 ≤ errB j := fun j ↦
    sub_nonneg.2 (sum_roundColScale_col_le hb.nonneg j)
  have hm_eq : m = ∑ j, errB j := by
    calc m = (∑ i, a i) - ∑ i, ∑ j, F'' i j := by
          simp only [m, errA, Finset.sum_sub_distrib]
      _ = 1 - ∑ j, ∑ i, F'' i j := by rw [ha.sum_eq_one, Finset.sum_comm]
      _ = (∑ j, b j) - ∑ j, ∑ i, F'' i j := by rw [hb.sum_eq_one]
      _ = ∑ j, errB j := by simp only [errB, Finset.sum_sub_distrib]
  rw [Matrix.hasMarginals_def]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [roundPlan_def, Matrix.of_apply]
    rw [Finset.sum_add_distrib]
    change (∑ j, F'' i j) + ∑ j, (if m = 0 then 0 else errA i * errB j / m) = a i
    split_ifs with h0
    · have hi0 : errA i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ herrA i').1 h0 i (Finset.mem_univ i)
      simp only [Finset.sum_const_zero, add_zero]
      linarith [show a i - ∑ j, F'' i j = 0 from hi0]
    · rw [← Finset.sum_div, ← Finset.mul_sum, ← hm_eq, mul_div_cancel_right₀ _ h0]
      dsimp [errA]
      ring
  · simp only [roundPlan_def, Matrix.of_apply]
    rw [Finset.sum_add_distrib]
    change (∑ i, F'' i j) + ∑ i, (if m = 0 then 0 else errA i * errB j / m) = b j
    split_ifs with h0
    · have hm0' : ∑ j', errB j' = 0 := hm_eq.symm.trans h0
      have hj0 : errB j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ herrB j').1 hm0' j (Finset.mem_univ j)
      simp only [Finset.sum_const_zero, add_zero]
      linarith [show b j - ∑ i, F'' i j = 0 from hj0]
    · rw [← Finset.sum_div, ← Finset.sum_mul, show ∑ i, errA i = m from rfl,
        mul_div_cancel_left₀ _ h0]
      dsimp [errB]
      ring

/-- Feasibility of `roundPlan F a b` in `Matrix.transportPolytope a b` whenever `F` is entrywise
nonnegative and `(a, b)` lie in the probability simplex. -/
theorem roundPlan_mem_transportPolytope {F : Matrix ι κ ℝ} (hF : ∀ i j, 0 ≤ F i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    roundPlan F a b ∈ Matrix.transportPolytope a b :=
  Matrix.mem_transportPolytope.2
    ⟨roundPlan_nonneg hF ha.nonneg hb.nonneg, roundPlan_hasMarginals hF ha hb⟩

private lemma sub_min_eq_max_zero_sub (x y : ℝ) : x - min y x = max 0 (x - y) := by
  rcases le_total x y with h | h
  · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.2 h)]
  · rw [min_eq_left h, max_eq_right (sub_nonneg.2 h)]

private lemma sub_add_two_mul_max_sub_eq_abs (x y : ℝ) :
    (y - x) + 2 * max 0 (x - y) = |x - y| := by
  rcases le_total x y with h | h
  · rw [max_eq_left (sub_nonpos.2 h), abs_of_nonpos (sub_nonpos.2 h)]
    ring
  · rw [max_eq_right (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 h)]
    ring

/-- Asymmetric $\ell_1$ bound for Altschuler–Niles-Weed–Rigollet rounding (Lemma 7):
`‖roundPlan F a b - F‖₁ ≤ ‖F 1_m - a‖₁ + 2 ‖F^T 1_n - b‖₁`. -/
theorem l1_sub_roundPlan_le_asymm {F : Matrix ι κ ℝ} (hF : ∀ i j, 0 ≤ F i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    ∑ i, ∑ j, |roundPlan F a b i j - F i j| ≤
      (∑ i, |∑ j, F i j - a i|) + 2 * ∑ j, |∑ i, F i j - b j| := by
  set F' := roundRowScale F a
  set F'' := roundColScale F' b
  have hF'le : ∀ i j, F' i j ≤ F i j := roundRowScale_le hF ha.nonneg
  have hF''leF' : ∀ i j, F'' i j ≤ F' i j :=
    roundColScale_le (roundRowScale_nonneg hF ha.nonneg) hb.nonneg
  have hF''leF : ∀ i j, F'' i j ≤ F i j := fun i j ↦ (hF''leF' i j).trans (hF'le i j)
  have hF''leG : ∀ i j, F'' i j ≤ roundPlan F a b i j := fun i j ↦ by
    have herrA : 0 ≤ a i - ∑ j', F'' i j' :=
      sub_nonneg.2 (sum_roundColScale_row_le hF ha.nonneg hb.nonneg i)
    have herrB : 0 ≤ b j - ∑ i', F'' i' j :=
      sub_nonneg.2 (sum_roundColScale_col_le hb.nonneg j)
    have hm : 0 ≤ ∑ i', (a i' - ∑ j', F'' i' j') :=
      Finset.sum_nonneg fun i' _ ↦
        sub_nonneg.2 (sum_roundColScale_row_le hF ha.nonneg hb.nonneg i')
    rw [roundPlan_def]
    dsimp only [Matrix.of_apply]
    refine le_add_of_nonneg_right ?_
    split_ifs with h0
    · exact le_rfl
    · exact div_nonneg (mul_nonneg herrA herrB) hm
  have hpt : ∀ i j, |roundPlan F a b i j - F i j| ≤
      (roundPlan F a b i j - F'' i j) + (F i j - F'' i j) := fun i j ↦ by
    have h1 : 0 ≤ roundPlan F a b i j - F'' i j := sub_nonneg.2 (hF''leG i j)
    have h2 : 0 ≤ F i j - F'' i j := sub_nonneg.2 (hF''leF i j)
    calc |roundPlan F a b i j - F i j|
        = |(roundPlan F a b i j - F'' i j) - (F i j - F'' i j)| := by ring_nf
      _ ≤ |roundPlan F a b i j - F'' i j| + |F i j - F'' i j| := abs_sub _ _
      _ = (roundPlan F a b i j - F'' i j) + (F i j - F'' i j) := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
  set S : ℝ := ∑ i, ∑ j, F i j
  set S' : ℝ := ∑ i, ∑ j, F' i j
  set S'' : ℝ := ∑ i, ∑ j, F'' i j
  have hsumG : ∑ i, ∑ j, roundPlan F a b i j = 1 :=
    sum_sum_of_mem_transportPolytope ha (roundPlan_mem_transportPolytope hF ha hb)
  have hstep1 : S - S' = ∑ i, max 0 ((∑ j, F i j) - a i) := by
    dsimp only [S, S']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ∑ j, F' i j = min (a i) (∑ j, F i j) from sum_roundRowScale_eq_min ha.nonneg i,
      sub_min_eq_max_zero_sub]
  have hstep2 : S' - S'' ≤ ∑ j, max 0 ((∑ i, F i j) - b j) := by
    calc S' - S'' = (∑ j, ∑ i, F' i j) - ∑ j, ∑ i, F'' i j := by
          simp only [S', S'']; rw [Finset.sum_comm, Finset.sum_comm (f := fun i j ↦ F'' i j)]
      _ = ∑ j, ((∑ i, F' i j) - ∑ i, F'' i j) := by rw [← Finset.sum_sub_distrib]
      _ = ∑ j, max 0 ((∑ i, F' i j) - b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ∑ i, F'' i j = min (b j) (∑ i, F' i j) from
            sum_roundColScale_col_eq_min hb.nonneg j, sub_min_eq_max_zero_sub]
      _ ≤ ∑ j, max 0 ((∑ i, F i j) - b j) := by
          refine Finset.sum_le_sum fun j _ ↦ max_le_max_left 0 ?_
          exact sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ hF'le i j) (b j)
  have hrow_term : (1 - S) + 2 * (S - S') = ∑ i, |∑ j, F i j - a i| := by
    have h1S : 1 - S = ∑ i, (a i - ∑ j, F i j) := by
      simp only [S, Finset.sum_sub_distrib, ha.sum_eq_one]
    rw [h1S, hstep1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ sub_add_two_mul_max_sub_eq_abs _ _
  have hcol_term : 2 * (S' - S'') ≤ 2 * ∑ j, |∑ i, F i j - b j| := by
    refine mul_le_mul_of_nonneg_left (hstep2.trans ?_) (by norm_num)
    exact Finset.sum_le_sum fun j _ ↦ max_le (abs_nonneg _) (le_abs_self _)
  calc ∑ i, ∑ j, |roundPlan F a b i j - F i j|
      ≤ ∑ i, ∑ j, ((roundPlan F a b i j - F'' i j) + (F i j - F'' i j)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
    _ = (1 - S'') + (S - S'') := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumG]
        dsimp [S, S'']
    _ = ((1 - S) + 2 * (S - S')) + 2 * (S' - S'') := by ring
    _ ≤ (∑ i, |∑ j, F i j - a i|) + 2 * ∑ j, |∑ i, F i j - b j| := by
        linarith [hrow_term, hcol_term]

/-- **Lemma 7 of Altschuler–Niles-Weed–Rigollet (2017)**: entrywise $\ell_1$ distance bound
`‖roundPlan F a b - F‖₁ ≤ 2 (‖F 1_m - a‖₁ + ‖F^T 1_n - b‖₁)`. -/
theorem l1_sub_roundPlan_le {F : Matrix ι κ ℝ} (hF : ∀ i j, 0 ≤ F i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    ∑ i, ∑ j, |roundPlan F a b i j - F i j| ≤
      2 * ((∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j|) := by
  have h1 := l1_sub_roundPlan_le_asymm hF ha hb
  have hnn : 0 ≤ ∑ i, |∑ j, F i j - a i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  linarith

/-- Symmetric transportation cost difference bound under `roundPlan`:
`|⟨C, roundPlan F a b⟩ - ⟨C, F⟩| ≤ 2 ‖C‖_∞ (‖F 1_m - a‖₁ + ‖F^T 1_n - b‖₁)`. -/
theorem abs_otCost_roundPlan_sub_le (C : Matrix ι κ ℝ) {F : Matrix ι κ ℝ} (hF : ∀ i j, 0 ≤ F i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    |otCost C (roundPlan F a b) - otCost C F| ≤
      2 * infNorm C * ((∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j|) := by
  have hsub : otCost C (roundPlan F a b) - otCost C F =
      ∑ i, ∑ j, C i j * (roundPlan F a b i j - F i j) := by
    simp only [otCost_def, ← Finset.sum_sub_distrib, mul_sub]
  calc |otCost C (roundPlan F a b) - otCost C F|
      = |∑ i, ∑ j, C i j * (roundPlan F a b i j - F i j)| := by rw [hsub]
    _ ≤ ∑ i, |∑ j, C i j * (roundPlan F a b i j - F i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |C i j * (roundPlan F a b i j - F i j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, infNorm C * |roundPlan F a b i j - F i j| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_apply_le_infNorm C i j) (abs_nonneg _)
    _ = infNorm C * ∑ i, ∑ j, |roundPlan F a b i j - F i j| := by
        simp_rw [← Finset.mul_sum]
    _ ≤ infNorm C * (2 * ((∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j|)) :=
        mul_le_mul_of_nonneg_left (l1_sub_roundPlan_le hF ha hb) (infNorm_nonneg C)
    _ = 2 * infNorm C * ((∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j|) := by ring

/-- One-sided transportation cost error bound under `roundPlan` (as used in `main.tex`). -/
theorem otCost_roundPlan_sub_le (C : Matrix ι κ ℝ) {F : Matrix ι κ ℝ} (hF : ∀ i j, 0 ≤ F i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : isSimplexVec a) (hb : isSimplexVec b) :
    otCost C (roundPlan F a b) - otCost C F ≤
      2 * infNorm C * ((∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j|) :=
  (le_abs_self _).trans (abs_otCost_roundPlan_sub_le C hF ha hb)

/-- Cauchy–Schwarz bridge from $\ell_1$ marginal violation to the Euclidean marginal residual
`‖margOp F - pairToVec a b‖` (`main.tex:384` in Section 3.3). -/
theorem l1_marginal_err_le_sqrt_mul_norm (F : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j| ≤
      Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
        ‖margOp F - pairToVec a b‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hcs : ((∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j|) ^ 2 ≤
      ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
        ((∑ i, (∑ j, F i j - a i) ^ 2) + ∑ j, (∑ i, F i j - b j) ^ 2) := by
    have hsum : (∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j| =
        ∑ x : ι ⊕ κ, (1 : ℝ) * |margOp F x - pairToVec a b x| := by
      rw [Fintype.sum_sum_type]
      simp only [one_mul, margOp_apply_inl, margOp_apply_inr, pairToVec_apply_inl,
        pairToVec_apply_inr]
    have hsq : (∑ i, (∑ j, F i j - a i) ^ 2) + ∑ j, (∑ i, F i j - b j) ^ 2 =
        ∑ x : ι ⊕ κ, |margOp F x - pairToVec a b x| ^ 2 := by
      rw [Fintype.sum_sum_type]
      simp only [sq_abs, margOp_apply_inl, margOp_apply_inr, pairToVec_apply_inl,
        pairToVec_apply_inr]
    rw [hsum, hsq]
    have hle := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι ⊕ κ))
      (fun _ ↦ (1 : ℝ)) (fun x ↦ |margOp F x - pairToVec a b x|)
    simpa only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul,
      mul_one] using hle
  have hnorm : ‖margOp F - pairToVec a b‖ ^ 2 =
      (∑ i, (∑ j, F i j - a i) ^ 2) + ∑ j, (∑ i, F i j - b j) ^ 2 := by
    have heq : margOp F - pairToVec a b =
        pairToVec (fun i ↦ ∑ j, F i j - a i) (fun j ↦ ∑ i, F i j - b j) := by
      rw [margOp_eq_pairToVec, pairToVec_sub]
    rw [heq, norm_sq_pairToVec]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hnorm]
  exact hcs

/-- Corrected $\ell_1$-marginal-to-Frobenius bound: for any feasible
`X ∈ Matrix.transportPolytope a b`,
`‖F 1_m - a‖₁ + ‖F^T 1_n - b‖₁ ≤ (card ι + card κ) * ‖F - X‖` (fixing the missing `√(n+m)`
factor in the second step of `main.tex:385`). -/
theorem l1_marginal_err_le_add_mul_norm_sub {a : ι → ℝ} {b : κ → ℝ}
    {X : Matrix ι κ ℝ} (hX : X ∈ Matrix.transportPolytope a b) (F : Matrix ι κ ℝ) :
    (∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j| ≤
      ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖F - X‖ := by
  have hmX := (Matrix.hasMarginals_def X a b).1 (Matrix.mem_transportPolytope.1 hX).2
  have heq : margOp F - pairToVec a b = margOp (F - X) := by
    rw [margOp_eq_pairToVec, margOp_eq_pairToVec, pairToVec_sub]
    congr 1
    · funext i
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hmX.1 i]
    · funext j
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hmX.2 j]
  calc (∑ i, |∑ j, F i j - a i|) + ∑ j, |∑ i, F i j - b j|
      ≤ Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
          ‖margOp F - pairToVec a b‖ := l1_marginal_err_le_sqrt_mul_norm F a b
    _ = Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖margOp (F - X)‖ := by rw [heq]
    _ ≤ Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
          (Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖F - X‖) :=
        mul_le_mul_of_nonneg_left (norm_margOp_le (F - X)) (Real.sqrt_nonneg _)
    _ = ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * ‖F - X‖ := by
        rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end RoundingTheorems

end Papers.arxiv_2307_00321
