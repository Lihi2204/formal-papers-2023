module

/- Source paper attribution (adapted work):
   Adapted from: Gabriela Ileana Sebe, Dan Lascu, and Bilel Selmi,
   "On the Extreme Value Behavior of vartheta-Expansions" (preprint TeX:
   "Some extreme value theory for theta-expansions", G. I. Sebe and D. Lascu),
   arXiv:2309.12654, https://arxiv.org/abs/2309.12654.
   Copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2309_12654.Convergents

/-!
# Fundamental $\theta$-Cylinders, Measure Bounds, and Borel--Cantelli

Formalization of Section 2 of Sebe, Lascu, and Selmi (`arXiv:2309.12654`) on top of
`Papers.«arxiv-2309.12654».Convergents`:

1. **Cylinder families**: endpoints `thetaCylinderLeft`, `thetaCylinderRight`, half-open
   cylinders `thetaCylinder` (`Icc 0 (thetaParam m)` at `0`, `(2.1)` for `n ≥ 1`), open cylinders
   `thetaOpenCylinder`, closed cylinders `thetaClosedCylinder`, and irrational digit cylinders
   `thetaDigitCylinder`.
2. **Coincidence, nesting, disjointness, and partitions**: image formulas under
   `thetaFinEvalWithTail`, rank-1 interval `(2.01)`, `thetaDigitCylinder_eq_thetaCylinder_inter`,
   a.e. equivalence with `thetaCylinder`, pairwise disjointness, extension `thetaWord`, and
   partition sums under `thetaLebesgueMeasure m` and `thetaGaussMeasure m`.
3. **Measure formulas and Lemmas 2.1--2.2**: ratio `thetaDenRatio`, exact `thetaLebesgueMeasure`
   formula `(2.2)`, two-sided bounds `(2.3)`, child-to-parent ratio bounds `(2.4)` (holding
   uniformly for `m = 1` and `m ≥ 2`), union and digit-event bounds (Lemma 2.1), and the
   Borel--Cantelli lemma (`theta_borelCantelli`).

## Main declarations (in `Papers.«arxiv-2309.12654».ThetaExpansion`)

- `thetaCylinderLeft`,
  `thetaCylinderRight`,
  `thetaCylinder`,
  `thetaOpenCylinder`,
  `thetaClosedCylinder`,
  `thetaDigitCylinder`,
  `thetaWord`,
  `thetaDenRatio`.
- `thetaOpenCylinder_one`,
  `thetaCylinder_of_even_pos`,
  `thetaCylinder_of_odd`,
  `thetaDigitCylinder_one`,
  `thetaDigitCylinder_eq_thetaCylinder_inter`,
  `thetaDigitCylinder_ae_eq_thetaCylinder`,
  `disjoint_thetaCylinder_of_exists_ne`,
  `disjoint_thetaDigitCylinder_of_exists_ne`,
  `tsum_thetaLebesgueMeasure_thetaCylinder`,
  `tsum_thetaLebesgueMeasure_real_thetaCylinder`,
  `tsum_thetaGaussMeasure_thetaCylinder`,
  `thetaLebesgueMeasure_thetaCylinder`,
  `thetaLebesgueMeasure_real_thetaCylinder`,
  `thetaLebesgueMeasure_real_thetaCylinder_eq_ratio`,
  `thetaLebesgueMeasure_real_thetaCylinder_bounds`,
  `thetaLebesgueMeasure_real_thetaCylinder_succ`,
  `thetaLebesgueMeasure_real_thetaCylinder_succ_div_bounds`,
  `thetaLebesgueMeasure_real_iUnion_thetaCylinder_succ_bounds`,
  `thetaLebesgueMeasure_real_iUnion_seq_thetaCylinder_succ_bounds`,
  `thetaLebesgueMeasure_real_thetaDigit_eq_bounds`,
  `theta_borelCantelli`,
  `theta_borelCantelli_frequently`.

## Source correspondence

- `main.tex` (Section 2, lines 191--298):
  - Equations `(2.01)`--`(2.1)`: `thetaOpenCylinder_one`,
    `thetaDigitCylinder_one`,
    `thetaCylinder_of_even_pos`,
    `thetaCylinder_of_odd`.
  - Equations `(2.2)`--`(2.4)`:
    `thetaLebesgueMeasure_real_thetaCylinder`,
    `thetaLebesgueMeasure_real_thetaCylinder_eq_ratio`,
    `thetaLebesgueMeasure_real_thetaCylinder_bounds`,
    `thetaLebesgueMeasure_real_thetaCylinder_succ_div_bounds`.
  - Lemma `lema2.1`:
    `thetaLebesgueMeasure_real_iUnion_thetaCylinder_succ_bounds`,
    `thetaLebesgueMeasure_real_iUnion_seq_thetaCylinder_succ_bounds`,
    `thetaLebesgueMeasure_real_thetaDigit_eq_bounds`.
  - Lemma `lema2.2`: `theta_borelCantelli`,
    `theta_borelCantelli_frequently`.

-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2309_12654.ThetaExpansion

/-! ### Fundamental Cylinders, Disjointness, Measures, and Lemmas 2.1--2.2 -/

section Cylinders
/-- Left endpoint of the `n`-th $\theta$-cylinder. -/
noncomputable def thetaCylinderLeft (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  if Even n then thetaNum m a n / thetaDen m a n
  else (thetaNum m a n + thetaParam m * thetaNumPrev m a n) /
    (thetaDen m a n + thetaParam m * thetaDenPrev m a n)
/-- Right endpoint of the `n`-th $\theta$-cylinder. -/
noncomputable def thetaCylinderRight (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  if Even n then (thetaNum m a n + thetaParam m * thetaNumPrev m a n) /
      (thetaDen m a n + thetaParam m * thetaDenPrev m a n)
  else thetaNum m a n / thetaDen m a n
/-- Half-open fundamental $\theta$-cylinder of rank `n` (`[0, θ_m]` at `n = 0`, half-open
convergent interval at `n ≥ 1`). -/
noncomputable def thetaCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  if n = 0 then Icc 0 (thetaParam m)
  else if Even n then Ico (thetaCylinderLeft m a n) (thetaCylinderRight m a n)
  else Ioc (thetaCylinderLeft m a n) (thetaCylinderRight m a n)
/-- Open fundamental $\theta$-cylinder `Ioo (thetaCylinderLeft m a n) (thetaCylinderRight m a n)`.
-/
noncomputable def thetaOpenCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  Ioo (thetaCylinderLeft m a n) (thetaCylinderRight m a n)
/-- Closed fundamental $\theta$-cylinder
`Icc (thetaCylinderLeft m a n) (thetaCylinderRight m a n)`. -/
noncomputable def thetaClosedCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  Icc (thetaCylinderLeft m a n) (thetaCylinderRight m a n)
/-- Irrational digit cylinder `{x ∈ thetaIrrationalSet m | ∀ k, 1 ≤ k → k ≤ n → a_k(x) = a k}`.
-/
noncomputable def thetaDigitCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : Set ℝ :=
  {x ∈ thetaIrrationalSet m | ∀ k, 1 ≤ k → k ≤ n → thetaDigit m x k = a k}

theorem thetaCylinderLeft_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaCylinderLeft m a n = if Even n then thetaNum m a n / thetaDen m a n
      else (thetaNum m a n + thetaParam m * thetaNumPrev m a n) /
        (thetaDen m a n + thetaParam m * thetaDenPrev m a n) := rfl
theorem thetaCylinderRight_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaCylinderRight m a n = if Even n then (thetaNum m a n + thetaParam m * thetaNumPrev m a n) /
        (thetaDen m a n + thetaParam m * thetaDenPrev m a n)
      else thetaNum m a n / thetaDen m a n := rfl
theorem thetaCylinder_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaCylinder m a n = if n = 0 then Icc 0 (thetaParam m)
      else if Even n then Ico (thetaCylinderLeft m a n) (thetaCylinderRight m a n)
      else Ioc (thetaCylinderLeft m a n) (thetaCylinderRight m a n) := rfl
theorem thetaOpenCylinder_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaOpenCylinder m a n = Ioo (thetaCylinderLeft m a n) (thetaCylinderRight m a n) := rfl
theorem thetaClosedCylinder_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaClosedCylinder m a n = Icc (thetaCylinderLeft m a n) (thetaCylinderRight m a n) := rfl
theorem thetaDigitCylinder_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaDigitCylinder m a n =
      {x ∈ thetaIrrationalSet m | ∀ k, 1 ≤ k → k ≤ n → thetaDigit m x k = a k} := rfl

@[simp, grind =] theorem thetaCylinderLeft_zero (m : ℕ) (a : ℕ → ℕ) :
    thetaCylinderLeft m a 0 = 0 := by simp [thetaCylinderLeft_def]
@[simp, grind =] theorem thetaCylinderRight_zero (m : ℕ) (a : ℕ → ℕ) :
    thetaCylinderRight m a 0 = thetaParam m := by simp [thetaCylinderRight_def]
@[simp, grind =] theorem thetaCylinder_zero (m : ℕ) (a : ℕ → ℕ) :
    thetaCylinder m a 0 = Icc 0 (thetaParam m) := by simp [thetaCylinder_def]
@[simp, grind =] theorem thetaOpenCylinder_zero (m : ℕ) (a : ℕ → ℕ) :
    thetaOpenCylinder m a 0 = Ioo 0 (thetaParam m) := by simp [thetaOpenCylinder_def]
@[simp, grind =] theorem thetaClosedCylinder_zero (m : ℕ) (a : ℕ → ℕ) :
    thetaClosedCylinder m a 0 = Icc 0 (thetaParam m) := by simp [thetaClosedCylinder_def]
@[simp, grind =] theorem thetaDigitCylinder_zero (m : ℕ) (a : ℕ → ℕ) :
    thetaDigitCylinder m a 0 = thetaIrrationalSet m := by
  ext x; simp only [thetaDigitCylinder_def, mem_ofPred_eq, and_iff_left_iff_imp]
  intro _ k h1 h0; omega

/-- Explicit even-rank formula for `thetaCylinder m a n` (`1 ≤ n`, `Even n`). -/
theorem thetaCylinder_of_even_pos (m : ℕ) (a : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (he : Even n) :
    thetaCylinder m a n = Ico (thetaNum m a n / thetaDen m a n)
      ((thetaNum m a n + thetaParam m * thetaNumPrev m a n) /
        (thetaDen m a n + thetaParam m * thetaDenPrev m a n)) := by
  simp only [thetaCylinder_def, show n ≠ 0 by omega, ↓reduceIte, he, thetaCylinderLeft_def,
    thetaCylinderRight_def]
/-- Explicit odd-rank formula for `thetaCylinder m a n` (`Odd n`). -/
theorem thetaCylinder_of_odd (m : ℕ) (a : ℕ → ℕ) {n : ℕ} (ho : Odd n) :
    thetaCylinder m a n = Ioc ((thetaNum m a n + thetaParam m * thetaNumPrev m a n) /
        (thetaDen m a n + thetaParam m * thetaDenPrev m a n))
      (thetaNum m a n / thetaDen m a n) := by
  simp only [thetaCylinder_def, show n ≠ 0 by rintro rfl; exact absurd ho (by decide), ↓reduceIte,
    Nat.not_even_iff_odd.mpr ho, thetaCylinderLeft_def, thetaCylinderRight_def]
/-- Rank-1 open cylinder `Ioo (1 / ((a 1 + 1) * θ_m)) (1 / (a 1 * θ_m))`. -/
theorem thetaOpenCylinder_one (m : ℕ) (a : ℕ → ℕ) : thetaOpenCylinder m a 1 =
    Ioo (1 / (((a 1 : ℝ) + 1) * thetaParam m)) (1 / ((a 1 : ℝ) * thetaParam m)) := by
  rw [thetaOpenCylinder_def, thetaCylinderLeft_def, thetaCylinderRight_def]
  simp only [Nat.not_even_one, ↓reduceIte, thetaNum_one, thetaDen_one]
  change Ioo ((1 + thetaParam m * 0) / ((a 1 : ℝ) * thetaParam m + thetaParam m * 1))
    (1 / ((a 1 : ℝ) * thetaParam m)) = _; congr 2 <;> ring
theorem thetaCylinder_one (m : ℕ) (a : ℕ → ℕ) : thetaCylinder m a 1 =
    Ioc (1 / (((a 1 : ℝ) + 1) * thetaParam m)) (1 / ((a 1 : ℝ) * thetaParam m)) := by
  rw [thetaCylinder_of_odd m a odd_one]; simp only [thetaNum_one, thetaDen_one]
  change Ioc ((1 + thetaParam m * 0) / ((a 1 : ℝ) * thetaParam m + thetaParam m * 1))
    (1 / ((a 1 : ℝ) * thetaParam m)) = _; congr 2 <;> ring

theorem thetaCylinder_congr {m : ℕ} {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) : thetaCylinder m a n = thetaCylinder m b n := by
  obtain ⟨hp, hpp⟩ := thetaNum_congr (m := m) h; obtain ⟨hq, hqp⟩ := thetaDen_congr (m := m) h
  simp only [thetaCylinder_def, thetaCylinderLeft_def, thetaCylinderRight_def, hp, hpp, hq, hqp]
theorem thetaDigitCylinder_congr {m : ℕ} {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ n → a j = b j) :
    thetaDigitCylinder m a n = thetaDigitCylinder m b n := by
  ext x; simp only [thetaDigitCylinder_def, mem_ofPred_eq]
  exact and_congr_right fun _ ↦ forall₃_congr fun k hk1 hkn ↦ by rw [h k hk1 hkn]

theorem measurableSet_thetaCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    MeasurableSet (thetaCylinder m a n) := by
  rw [thetaCylinder_def]
  split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico; exact measurableSet_Ioc]
theorem measurableSet_thetaOpenCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    MeasurableSet (thetaOpenCylinder m a n) := measurableSet_Ioo
theorem measurableSet_thetaClosedCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    MeasurableSet (thetaClosedCylinder m a n) := measurableSet_Icc
theorem measurableSet_thetaDigitCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    MeasurableSet (thetaDigitCylinder m a n) := by
  have heq : thetaDigitCylinder m a n =
      thetaIrrationalSet m ∩ ⋂ k ∈ Finset.Icc 1 n, {x : ℝ | thetaDigit m x k = a k} := by
    ext x; simp [thetaDigitCylinder_def]
  rw [heq]; exact (measurableSet_thetaIrrationalSet m).inter <|
    MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc 1 n)) fun k _ ↦
      (measurable_thetaDigit m k) (measurableSet_singleton _)

theorem thetaOpenCylinder_subset_thetaCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaOpenCylinder m a n ⊆ thetaCylinder m a n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Ioo_subset_Icc_self]
  · rw [thetaOpenCylinder_def, thetaCylinder_def]; simp only [hn0, ↓reduceIte]
    split_ifs <;> [exact Ioo_subset_Ico_self; exact Ioo_subset_Ioc_self]
theorem thetaCylinder_subset_thetaClosedCylinder (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaCylinder m a n ⊆ thetaClosedCylinder m a n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [thetaCylinder_def, thetaClosedCylinder_def]; simp only [hn0, ↓reduceIte]
    split_ifs <;> [exact Ico_subset_Icc_self; exact Ioc_subset_Icc_self]

private lemma thetaCylinderLeft_eq_eval {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    thetaCylinderLeft m a n = if Even n then thetaFinEvalWithTail m a n 0
      else thetaFinEvalWithTail m a n (thetaParam m) := by
  rw [thetaCylinderLeft_def, thetaFinEvalWithTail_eq_div hm ha le_rfl,
    thetaFinEvalWithTail_eq_div hm ha (thetaParam_nonneg m)]; simp only [zero_mul, add_zero]
private lemma thetaCylinderRight_eq_eval {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    thetaCylinderRight m a n = if Even n then thetaFinEvalWithTail m a n (thetaParam m)
      else thetaFinEvalWithTail m a n 0 := by
  rw [thetaCylinderRight_def, thetaFinEvalWithTail_eq_div hm ha le_rfl,
    thetaFinEvalWithTail_eq_div hm ha (thetaParam_nonneg m)]; simp only [zero_mul, add_zero]

theorem thetaCylinderRight_sub_thetaCylinderLeft {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    thetaCylinderRight m a n - thetaCylinderLeft m a n =
      thetaParam m / (thetaDen m a n * (thetaDen m a n + thetaParam m * thetaDenPrev m a n)) := by
  have hsub := thetaFinEvalWithTail_sub hm ha le_rfl (thetaParam_nonneg m)
  rw [sub_zero, zero_mul, add_zero] at hsub
  rw [thetaCylinderRight_eq_eval hm ha, thetaCylinderLeft_eq_eval hm ha]
  rcases Nat.even_or_odd n with he | ho
  · simp only [he, ↓reduceIte]; rw [he.neg_one_pow, one_mul] at hsub; rw [hsub, mul_comm]
  · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]; rw [ho.neg_one_pow, neg_one_mul] at hsub
    have hflip : thetaFinEvalWithTail m a n 0 - thetaFinEvalWithTail m a n (thetaParam m) =
        -(thetaFinEvalWithTail m a n (thetaParam m) - thetaFinEvalWithTail m a n 0) := by ring
    rw [hflip, hsub, neg_div, neg_neg, mul_comm]

theorem thetaCylinderLeft_lt_thetaCylinderRight {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) : thetaCylinderLeft m a n < thetaCylinderRight m a n := by
  have hθ := thetaParam_pos hm; have hq := thetaDen_pos hm ha; have hqp := (thetaDen_nonneg m a n).2
  have hpos : 0 < thetaCylinderRight m a n - thetaCylinderLeft m a n := by
    rw [thetaCylinderRight_sub_thetaCylinderLeft hm ha]; positivity
  linarith

private lemma exists_thetaParam_of_between {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) {x : ℝ}
    (h : (Even n ∧ thetaFinEvalWithTail m a n 0 ≤ x ∧
        x ≤ thetaFinEvalWithTail m a n (thetaParam m)) ∨
      (Odd n ∧ thetaFinEvalWithTail m a n (thetaParam m) ≤ x ∧
        x ≤ thetaFinEvalWithTail m a n 0)) :
    ∃ t ∈ Icc 0 (thetaParam m), thetaFinEvalWithTail m a n t = x := by
  let p := thetaNum m a n; let p' := thetaNumPrev m a n
  let q := thetaDen m a n; let q' := thetaDenPrev m a n
  have hθ := thetaParam_pos hm; have hq := thetaDen_pos hm ha
  have hqsum : 0 < q + thetaParam m * q' :=
    add_pos_of_pos_of_nonneg hq (mul_nonneg hθ.le (thetaDen_nonneg m a n).2)
  have hcas : p' * q - p * q' = (-1 : ℝ) ^ n := thetaNumPrev_mul_thetaDen_sub m a n
  let t : ℝ := (x * q - p) / (p' - x * q')
  have hden_ne : p' - x * q' ≠ 0 ∧ 0 ≤ t ∧ t ≤ thetaParam m := by
    rcases h with ⟨he, hlo, hhi⟩ | ⟨ho, hlo, hhi⟩
    · rw [thetaFinEvalWithTail_eq_div hm ha le_rfl] at hlo; simp only [zero_mul, add_zero] at hlo
      rw [thetaFinEvalWithTail_eq_div hm ha hθ.le] at hhi
      have hnum : 0 ≤ x * q - p := by linarith [(div_le_iff₀ hq).mp hlo]
      have hsum : x * (q + thetaParam m * q') ≤ p + thetaParam m * p' := (le_div_iff₀ hqsum).mp hhi
      have hnn : 0 ≤ p' - x * q' := (mul_nonneg_iff_of_pos_left hθ).mp (by linarith)
      have hne0 : p' - x * q' ≠ 0 := fun h0 ↦ by
        have hxq : x * q = p := by
          linarith [show thetaParam m * (p' - x * q') = 0 by rw [h0, mul_zero]]
        have he1 : p' * q - p * q' = 1 := by rw [hcas, he.neg_one_pow]
        linarith [show p' * q - p * q' = 0 by rw [sub_eq_zero.mp h0, ← hxq]; ring]
      have hdp := lt_of_le_of_ne hnn hne0.symm
      exact ⟨hne0, div_nonneg hnum hdp.le, (div_le_iff₀ hdp).mpr (by linarith)⟩
    · rw [thetaFinEvalWithTail_eq_div hm ha hθ.le] at hlo
      rw [thetaFinEvalWithTail_eq_div hm ha le_rfl] at hhi; simp only [zero_mul, add_zero] at hhi
      have hnum : x * q - p ≤ 0 := by linarith [(le_div_iff₀ hq).mp hhi]
      have hsum : p + thetaParam m * p' ≤ x * (q + thetaParam m * q') := (div_le_iff₀ hqsum).mp hlo
      have hθmul : thetaParam m * (p' - x * q') ≤ 0 := by linarith
      have hnp : p' - x * q' ≤ 0 := by by_contra hgt; linarith [mul_pos hθ (lt_of_not_ge hgt)]
      have hne0 : p' - x * q' ≠ 0 := fun h0 ↦ by
        have hxq : x * q = p := by
          linarith [show thetaParam m * (p' - x * q') = 0 by rw [h0, mul_zero]]
        have ho1 : p' * q - p * q' = -1 := by rw [hcas, ho.neg_one_pow]
        linarith [show p' * q - p * q' = 0 by rw [sub_eq_zero.mp h0, ← hxq]; ring]
      have hdn := lt_of_le_of_ne hnp hne0
      exact ⟨hne0, div_nonneg_of_nonpos hnum hdn.le, (div_le_iff_of_neg hdn).mpr (by linarith)⟩
  refine ⟨t, ⟨hden_ne.2.1, hden_ne.2.2⟩, ?_⟩
  rw [thetaFinEvalWithTail_eq_div hm ha hden_ne.2.1,
    div_eq_iff (thetaFinEvalWithTail_den_pos hm ha hden_ne.2.1).ne']
  linarith [div_mul_cancel₀ (x * q - p) hden_ne.1]

theorem thetaClosedCylinder_eq_image {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    thetaClosedCylinder m a n = thetaFinEvalWithTail m a n '' Icc 0 (thetaParam m) := by
  have hθ := thetaParam_nonneg m; ext x; constructor
  · intro hx; rw [thetaClosedCylinder_def, thetaCylinderLeft_eq_eval hm ha,
      thetaCylinderRight_eq_eval hm ha, mem_Icc] at hx
    rcases Nat.even_or_odd n with he | ho
    · simp only [he, ↓reduceIte] at hx; exact exists_thetaParam_of_between hm ha (Or.inl ⟨he, hx⟩)
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at hx
      exact exists_thetaParam_of_between hm ha (Or.inr ⟨ho, hx⟩)
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩; rw [thetaClosedCylinder_def, thetaCylinderLeft_eq_eval hm ha,
      thetaCylinderRight_eq_eval hm ha, mem_Icc]
    rcases Nat.even_or_odd n with he | ho
    · simp only [he, ↓reduceIte]
      have hmo := (strictMonoOn_thetaFinEvalWithTail_of_even hm ha he).monotoneOn
      exact ⟨hmo le_rfl ht0 ht0, hmo ht0 hθ ht1⟩
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]
      have han := (strictAntiOn_thetaFinEvalWithTail_of_odd hm ha ho).antitoneOn
      exact ⟨han ht0 hθ ht1, han le_rfl ht0 ht0⟩

theorem thetaCylinder_eq_image {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    thetaCylinder m a n = thetaFinEvalWithTail m a n '' Ico 0 (thetaParam m) := by
  have hθ := thetaParam_pos hm
  have hinj : InjOn (thetaFinEvalWithTail m a n) (Icc 0 (thetaParam m)) :=
    (injOn_thetaFinEvalWithTail hm ha).mono fun _ h ↦ h.1
  have hinter : Icc 0 (thetaParam m) ∩ {thetaParam m} = {thetaParam m} :=
    inter_eq_right.mpr (singleton_subset_iff.mpr ⟨hθ.le, le_rfl⟩)
  rw [Icc_sdiff_right.symm, hinj.image_sdiff, hinter, image_singleton,
    ← thetaClosedCylinder_eq_image hm ha]
  have hn0 : n ≠ 0 := by omega
  rcases Nat.even_or_odd n with he | ho
  · simp only [thetaCylinder_def, hn0, ↓reduceIte, he, thetaClosedCylinder_def,
      thetaCylinderRight_eq_eval hm ha]; exact Icc_sdiff_right.symm
  · simp only [thetaCylinder_def, hn0, ↓reduceIte, Nat.not_even_iff_odd.mpr ho,
      thetaClosedCylinder_def, thetaCylinderLeft_eq_eval hm ha]; exact Icc_sdiff_left.symm

theorem thetaOpenCylinder_eq_image {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    thetaOpenCylinder m a n = thetaFinEvalWithTail m a n '' Ioo 0 (thetaParam m) := by
  have hθ := thetaParam_pos hm
  have hinj : InjOn (thetaFinEvalWithTail m a n) (Icc 0 (thetaParam m)) :=
    (injOn_thetaFinEvalWithTail hm ha).mono fun _ h ↦ h.1
  have hdiff : Ioo 0 (thetaParam m) = Icc 0 (thetaParam m) \ {0, thetaParam m} := by
    ext t; simp only [mem_Ioo, Set.mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff,
      lt_iff_le_and_ne]; tauto
  have hinter : Icc 0 (thetaParam m) ∩ {0, thetaParam m} = {0, thetaParam m} :=
    inter_eq_right.mpr (by rintro t (rfl | rfl) <;> exact ⟨by linarith, by linarith⟩)
  rw [hdiff, hinj.image_sdiff, hinter, image_pair, ← thetaClosedCylinder_eq_image hm ha]
  rcases Nat.even_or_odd n with he | ho <;>
    [simp only [thetaOpenCylinder_def, thetaClosedCylinder_def, thetaCylinderLeft_eq_eval hm ha,
      thetaCylinderRight_eq_eval hm ha, he, ↓reduceIte];
     simp only [thetaOpenCylinder_def, thetaClosedCylinder_def, thetaCylinderLeft_eq_eval hm ha,
      thetaCylinderRight_eq_eval hm ha, Nat.not_even_iff_odd.mpr ho, ↓reduceIte]] <;>
    · ext x; simp only [mem_Ioo, Set.mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff,
        lt_iff_le_and_ne]; tauto

theorem thetaClosedCylinder_succ_subset {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → m ≤ a j) :
    thetaClosedCylinder m a (n + 1) ⊆ thetaClosedCylinder m a n := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ n + 1 → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  rw [thetaClosedCylinder_eq_image hm ha1,
    thetaClosedCylinder_eq_image hm fun j h1 h2 ↦ ha1 j h1 (by omega)]
  rintro _ ⟨t, ⟨ht0, _⟩, rfl⟩
  exact ⟨thetaBranch m (a (n + 1)) t, thetaBranch_mem_Icc hm (ha (n + 1) (by omega) le_rfl) ht0,
    (thetaFinEvalWithTail_succ m a n t).symm⟩

private lemma thetaClosedCylinder_mono_subset {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {r n : ℕ}
    (hrn : r ≤ n) (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    thetaClosedCylinder m a n ⊆ thetaClosedCylinder m a r := by
  induction n with
  | zero => rw [Nat.le_zero.mp hrn]
  | succ s ih => rcases hrn.eq_or_lt with rfl | hlt
                 · exact Subset.rfl
                 · exact (thetaClosedCylinder_succ_subset hm ha).trans
                     (ih (Nat.lt_succ_iff.mp hlt) fun j h1 h2 ↦ ha j h1 (by omega))

theorem thetaClosedCylinder_subset_Icc {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) : thetaClosedCylinder m a n ⊆ Icc 0 (thetaParam m) := by
  simpa using thetaClosedCylinder_mono_subset hm (Nat.zero_le n) ha

theorem thetaCylinder_subset_Icc {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) : thetaCylinder m a n ⊆ Icc 0 (thetaParam m) :=
  (thetaCylinder_subset_thetaClosedCylinder m a n).trans (thetaClosedCylinder_subset_Icc hm ha)

/-- Coincidence `thetaDigitCylinder m a n = thetaCylinder m a n ∩ thetaIrrationalSet m`. -/
theorem thetaDigitCylinder_eq_thetaCylinder_inter {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    thetaDigitCylinder m a n = thetaCylinder m a n ∩ thetaIrrationalSet m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext x; simp only [thetaDigitCylinder_zero, thetaCylinder_zero, mem_inter_iff]
    exact ⟨fun hx ↦ ⟨Ioo_subset_Icc_self hx.1, hx⟩, fun hx ↦ hx.2⟩
  · have ha1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
    ext x; constructor
    · intro ⟨hx, hd⟩; refine ⟨?_, hx⟩; rw [thetaCylinder_eq_image hm hn ha1]
      refine ⟨(thetaMap m)^[n] x, iterate_thetaMap_mem_Ico hm (Ioo_subset_Ico_self hx.1) n, ?_⟩
      have heq := (thetaFinEvalWithTail_thetaDigit_iterate hm (Ioo_subset_Ico_self hx.1) n
        fun k _ ↦ (thetaIrrationalSet_iff_forall_ne_zero hm hx.1).mp hx k).2
      rw [thetaFinEvalWithTail_congr hd _] at heq; exact heq.symm
    · rintro ⟨hxc, hx⟩; rw [thetaCylinder_eq_image hm hn ha1] at hxc
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hxc
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ by
        subst h0; exact thetaFinEval_notMem_thetaIrrationalSet hm a n hx
      exact ⟨hx, (thetaFinEvalWithTail_admissible hm n a t ht_pos.le ht1 ha
        (Or.inr (Or.inl ht_pos))).2.2.2⟩

theorem thetaDigitCylinder_eq_thetaOpenCylinder_inter {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    thetaDigitCylinder m a n = thetaOpenCylinder m a n ∩ thetaIrrationalSet m := by
  rw [thetaDigitCylinder_eq_thetaCylinder_inter hm ha]; ext x; constructor
  · rintro ⟨hxc, hx⟩; refine ⟨?_, hx⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [thetaOpenCylinder_zero] using hx.1
    · have ha1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
      rw [thetaCylinder_eq_image hm hn ha1] at hxc; rw [thetaOpenCylinder_eq_image hm ha1]
      obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hxc
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦ by
        subst h0; exact thetaFinEval_notMem_thetaIrrationalSet hm a n hx
      exact ⟨t, ⟨ht_pos, ht1⟩, rfl⟩
  · rintro ⟨hxo, hx⟩; exact ⟨thetaOpenCylinder_subset_thetaCylinder m a n hxo, hx⟩

/-- Rank-1 irrational digit cylinder as an open interval intersected with `thetaIrrationalSet m`.
-/
theorem thetaDigitCylinder_one {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} (ha1 : m ≤ a 1) :
    thetaDigitCylinder m a 1 =
      Ioo (1 / (((a 1 : ℝ) + 1) * thetaParam m)) (1 / ((a 1 : ℝ) * thetaParam m)) ∩
        thetaIrrationalSet m := by
  have ha : ∀ j, 1 ≤ j → j ≤ 1 → m ≤ a j := fun j hj1 hj2 ↦ by
    have : j = 1 := by omega
    subst this; exact ha1
  rw [thetaDigitCylinder_eq_thetaOpenCylinder_inter hm ha, thetaOpenCylinder_one]

private lemma ae_eq_inter_thetaIrrationalSet {m : ℕ} {μ : Measure ℝ}
    (hfull_one : μ (thetaIrrationalSet m) = 1) [IsProbabilityMeasure μ] (S : Set ℝ) :
    S ∩ thetaIrrationalSet m =ᵐ[μ] S := by
  have hae : ∀ᵐ x ∂μ, x ∈ thetaIrrationalSet m := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_thetaIrrationalSet m)).mpr hfull_one
  filter_upwards [hae] with x hx
  simp only [mem_inter_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

/-- Almost-everywhere coincidence of `thetaDigitCylinder m a n` and `thetaCylinder m a n` under
`thetaLebesgueMeasure m`. -/
theorem thetaDigitCylinder_ae_eq_thetaCylinder {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    thetaDigitCylinder m a n =ᵐ[thetaLebesgueMeasure m] thetaCylinder m a n := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
  rw [thetaDigitCylinder_eq_thetaCylinder_inter hm ha]
  exact ae_eq_inter_thetaIrrationalSet (thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm) _

theorem thetaDigitCylinder_ae_eq_thetaCylinder_thetaGaussMeasure {m : ℕ} (hm : 1 ≤ m)
    {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    thetaDigitCylinder m a n =ᵐ[thetaGaussMeasure m] thetaCylinder m a n := by
  have hP := isProbabilityMeasure_thetaGaussMeasure hm
  rw [thetaDigitCylinder_eq_thetaCylinder_inter hm ha]
  exact ae_eq_inter_thetaIrrationalSet (thetaGaussMeasure_thetaIrrationalSet_eq_one hm) _

private lemma exists_least_diff {a b : ℕ → ℕ} {n : ℕ}
    (hne : ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j ≠ b j) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ a k ≠ b k ∧ ∀ j, 1 ≤ j → j < k → a j = b j := by
  classical
  have hk := Nat.find_spec hne
  exact ⟨Nat.find hne, hk.1, hk.2.1, hk.2.2, fun j hj1 hjk ↦ by
    by_contra hjb; exact Nat.find_min hne hjk ⟨hj1, by omega, hjb⟩⟩

private lemma thetaFinEvalWithTail_image_Ioc_child {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {k : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ k + 1 → 1 ≤ a j) :
    thetaCylinder m a (k + 1) = thetaFinEvalWithTail m a k ''
      Ioc (1 / (((a (k + 1) : ℝ) + 1) * thetaParam m)) (1 / ((a (k + 1) : ℝ) * thetaParam m)) := by
  have hθ := thetaParam_pos hm; have ha1 : (1 : ℝ) ≤ a (k + 1) := by
    exact_mod_cast ha (k + 1) (by omega) le_rfl
  rw [thetaCylinder_eq_image hm (by omega) ha]; ext x; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hpos : 0 < (a (k + 1) : ℝ) * thetaParam m + t := by positivity
    refine ⟨thetaBranch m (a (k + 1)) t, ?_, (thetaFinEvalWithTail_succ m a k t).symm⟩
    rw [thetaBranch_def]
    exact ⟨one_div_lt_one_div_of_lt hpos (by linarith),
      one_div_le_one_div_of_le (by positivity) (by linarith)⟩
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; have hu_pos : 0 < u := lt_trans (by positivity) hu1
    let t : ℝ := u⁻¹ - (a (k + 1) : ℝ) * thetaParam m
    have hge : (a (k + 1) : ℝ) * thetaParam m ≤ u⁻¹ := by
      rwa [le_inv_comm₀ (by positivity) hu_pos, ← one_div]
    have hlt : u⁻¹ < ((a (k + 1) : ℝ) + 1) * thetaParam m := by
      rwa [inv_lt_comm₀ hu_pos (by positivity), ← one_div]
    refine ⟨t, ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩, ?_⟩
    rw [thetaFinEvalWithTail_succ, thetaBranch_def]
    dsimp only [t]; rw [add_sub_cancel, one_div, inv_inv]

theorem disjoint_thetaDigitCylinder_of_exists_ne {m : ℕ} {a b : ℕ → ℕ} {n : ℕ}
    (hne : ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j ≠ b j) :
    Disjoint (thetaDigitCylinder m a n) (thetaDigitCylinder m b n) := by
  rw [disjoint_left]; rintro x ⟨_, hxa⟩ ⟨_, hxb⟩; obtain ⟨j, hj1, hjn, hab⟩ := hne
  exact hab ((hxa j hj1 hjn).symm.trans (hxb j hj1 hjn))

theorem disjoint_thetaClosedCylinder_of_exists_lt_ne {m : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → m ≤ b j)
    (hne : ∃ j, 1 ≤ j ∧ j < n ∧ a j ≠ b j) :
    Disjoint (thetaClosedCylinder m a n) (thetaClosedCylinder m b n) := by
  obtain ⟨k, hk1, hkn, hab, hpre⟩ := exists_least_diff (by
    rcases hne with ⟨j, h1, h2, h3⟩; exact ⟨j, h1, h2.le, h3⟩)
  have hklt : k < n := by
    rcases hne with ⟨j, h1, h2, h3⟩; by_contra hge; exact h3 (hpre j h1 (by omega))
  have hsym : ∀ (c d : ℕ → ℕ),
      (∀ j, 1 ≤ j → j ≤ n → m ≤ c j) → (∀ j, 1 ≤ j → j ≤ n → m ≤ d j) →
      (∀ j, 1 ≤ j → j < k → c j = d j) → c k < d k →
      Disjoint (thetaClosedCylinder m c n) (thetaClosedCylinder m d n) := by
    intro c d hc hd hcd hlt
    have hc1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ c j := fun j h1 h2 ↦ hm.trans (hc j h1 h2)
    have hd1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ d j := fun j h1 h2 ↦ hm.trans (hd j h1 h2)
    rw [disjoint_left]; intro x hxc hxd
    have hxc' := thetaClosedCylinder_mono_subset hm hkn hc hxc
    have hxd' := thetaClosedCylinder_mono_subset hm (Nat.succ_le_of_lt hklt) hd hxd
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    rw [thetaClosedCylinder_eq_image hm fun j h1 h2 ↦ hc1 j h1 (by omega)] at hxc'
    rw [thetaClosedCylinder_eq_image hm fun j h1 h2 ↦ hd1 j h1 (by omega)] at hxd'
    obtain ⟨tc, ⟨htc0, _⟩, rfl⟩ := hxc'; obtain ⟨td, ⟨htd0, _⟩, heq⟩ := hxd'
    have hθ := thetaParam_pos hm
    have hud_mem := thetaBranch_mem_Icc hm (hd (s + 2) (by omega) (by omega)) htd0
    have hud_pos : 0 < thetaBranch m (d (s + 2)) td := by
      rw [thetaBranch_def]
      have : (1 : ℝ) ≤ d (s + 2) := by exact_mod_cast hd1 (s + 2) (by omega) (by omega)
      positivity
    have hcongr : thetaFinEvalWithTail m d s
        (thetaBranch m (d (s + 1)) (thetaBranch m (d (s + 2)) td)) =
        thetaFinEvalWithTail m c s
          (thetaBranch m (d (s + 1)) (thetaBranch m (d (s + 2)) td)) :=
      thetaFinEvalWithTail_congr (fun j h1 h2 ↦ (hcd j h1 (by omega)).symm) _
    rw [thetaFinEvalWithTail_succ m c s, thetaFinEvalWithTail_succ m d (s + 1),
      thetaFinEvalWithTail_succ m d s, hcongr] at heq
    have hc_pos : 0 ≤ thetaBranch m (c (s + 1)) tc := by
      rw [thetaBranch_def]
      have : (1 : ℝ) ≤ c (s + 1) := by exact_mod_cast hc1 (s + 1) (by omega) (by omega)
      positivity
    have hd_pos : 0 ≤ thetaBranch m (d (s + 1)) (thetaBranch m (d (s + 2)) td) := by
      rw [thetaBranch_def]
      have : (1 : ℝ) ≤ d (s + 1) := by exact_mod_cast hd1 (s + 1) (by omega) (by omega)
      positivity
    have harg := injOn_thetaFinEvalWithTail hm (fun j h1 h2 ↦ hc1 j h1 (by omega)) hd_pos hc_pos heq
    have hden_eq : (d (s + 1) : ℝ) * thetaParam m + thetaBranch m (d (s + 2)) td =
        (c (s + 1) : ℝ) * thetaParam m + tc := by
      simpa [thetaBranch_def] using congrArg (· ⁻¹) harg
    have hmul : ((c (s + 1) : ℝ) + 1) * thetaParam m ≤ (d (s + 1) : ℝ) * thetaParam m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hθ.le
    linarith [hud_mem.2]
  exact (Nat.lt_or_gt_of_ne hab).elim (hsym a b ha hb hpre)
    fun h ↦ (hsym b a hb ha (fun j h1 h2 ↦ (hpre j h1 h2).symm) h).symm

/-- Pairwise disjointness of half-open $\theta$-cylinders for distinct admissible rank-`n` words. -/
theorem disjoint_thetaCylinder_of_exists_ne {m : ℕ} (hm : 1 ≤ m) {a b : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) (hb : ∀ j, 1 ≤ j → j ≤ n → m ≤ b j)
    (hne : ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j ≠ b j) :
    Disjoint (thetaCylinder m a n) (thetaCylinder m b n) := by
  obtain ⟨k, hk1, hkn, hab, hpre⟩ := exists_least_diff hne
  rcases hkn.lt_or_eq with hklt | rfl
  · exact (disjoint_thetaClosedCylinder_of_exists_lt_ne hm ha hb ⟨k, hk1, hklt, hab⟩).mono
      (thetaCylinder_subset_thetaClosedCylinder m a n)
      (thetaCylinder_subset_thetaClosedCylinder m b n)
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk1
    have ha1 : ∀ j, 1 ≤ j → j ≤ s + 1 → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
    have hb1 : ∀ j, 1 ≤ j → j ≤ s + 1 → 1 ≤ b j := fun j h1 h2 ↦ hm.trans (hb j h1 h2)
    rw [thetaFinEvalWithTail_image_Ioc_child hm ha1, thetaFinEvalWithTail_image_Ioc_child hm hb1,
      show thetaFinEvalWithTail m b s = thetaFinEvalWithTail m a s from
        funext fun t ↦ thetaFinEvalWithTail_congr (fun j h1 h2 ↦ (hpre j h1 (by omega)).symm) t,
      disjoint_left]
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ ⟨v, ⟨hv1, hv2⟩, heq⟩; have hθ := thetaParam_pos hm
    have ha_pos : (0 : ℝ) < a (s + 1) := Nat.cast_pos.mpr (ha1 (s + 1) (by omega) le_rfl)
    have hb_pos : (0 : ℝ) < b (s + 1) := Nat.cast_pos.mpr (hb1 (s + 1) (by omega) le_rfl)
    have huv := injOn_thetaFinEvalWithTail hm (fun j h1 h2 ↦ ha1 j h1 (by omega))
      (lt_trans (by positivity) hv1).le (lt_trans (by positivity) hu1).le heq
    subst huv
    rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have hcast : (a (s + 1) : ℝ) + 1 ≤ (b (s + 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hcast hθ.le)
      linarith
    · have hcast : (b (s + 1) : ℝ) + 1 ≤ (a (s + 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hgt
      have := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hcast hθ.le)
      linarith

/-- Canonical extension of `w : Fin n → {j : ℕ // m ≤ j}` to `ℕ → ℕ`, padded with `m`. -/
def thetaWord (m : ℕ) {n : ℕ} (w : Fin n → {j : ℕ // m ≤ j}) (k : ℕ) : ℕ :=
  if hk : 1 ≤ k ∧ k ≤ n then (w ⟨k - 1, by omega⟩).1 else m
theorem thetaWord_def (m : ℕ) {n : ℕ} (w : Fin n → {j : ℕ // m ≤ j}) (k : ℕ) :
    thetaWord m w k = if hk : 1 ≤ k ∧ k ≤ n then (w ⟨k - 1, by omega⟩).1 else m := rfl
theorem le_thetaWord (m : ℕ) {n : ℕ} (w : Fin n → {j : ℕ // m ≤ j}) (k : ℕ) :
    m ≤ thetaWord m w k := by
  rw [thetaWord_def]; split_ifs with h <;> [exact (w ⟨k - 1, by omega⟩).2; exact le_rfl]
theorem thetaWord_apply (m : ℕ) {n : ℕ} (w : Fin n → {j : ℕ // m ≤ j}) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) : thetaWord m w k = (w ⟨k - 1, by omega⟩).1 := by
  rw [thetaWord_def]; exact dite_eq_left_of_eq_true (eq_true ⟨hk1, hkn⟩)

private lemma pairwise_disjoint_thetaDigitCylinder_thetaWord (m n : ℕ) :
    Pairwise (Disjoint on fun w : Fin n → {j : ℕ // m ≤ j} ↦
      thetaDigitCylinder m (thetaWord m w) n) := fun w₁ w₂ hne ↦ by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  refine disjoint_thetaDigitCylinder_of_exists_ne ⟨i.1 + 1, by omega, by omega, ?_⟩
  rw [thetaWord_apply m w₁ (by omega) (by omega), thetaWord_apply m w₂ (by omega) (by omega)]
  exact fun heq ↦ hi (Subtype.ext (by simpa using heq))

private lemma iUnion_thetaDigitCylinder_thetaWord_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (⋃ w : Fin n → {j : ℕ // m ≤ j}, thetaDigitCylinder m (thetaWord m w) n) =
      thetaIrrationalSet m := by
  ext x; simp only [mem_iUnion, thetaDigitCylinder_def, mem_ofPred_eq]
  refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
  have hdig := (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx
  let w : Fin n → {j : ℕ // m ≤ j} := fun i ↦ ⟨thetaDigit m x (i.1 + 1), hdig (i.1 + 1) (by omega)⟩
  refine ⟨w, hx, fun k hk1 hkn ↦ ?_⟩
  rw [thetaWord_apply m w hk1 hkn]; dsimp only [w]; congr 1; omega

/-- Countable partition sum for `thetaLebesgueMeasure m` across all rank-`n` cylinders (`1 ≤ m`).
-/
theorem tsum_thetaLebesgueMeasure_thetaCylinder {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑' w : Fin n → {j : ℕ // m ≤ j}, thetaLebesgueMeasure m (thetaCylinder m (thetaWord m w) n)) =
      1 := by
  have hmeas : ∀ w : Fin n → {j : ℕ // m ≤ j},
      thetaLebesgueMeasure m (thetaCylinder m (thetaWord m w) n) =
        thetaLebesgueMeasure m (thetaDigitCylinder m (thetaWord m w) n) := fun w ↦
    (measure_congr (thetaDigitCylinder_ae_eq_thetaCylinder hm fun j _ _ ↦ le_thetaWord m w j)).symm
  simp_rw [hmeas]
  rw [← measure_iUnion (pairwise_disjoint_thetaDigitCylinder_thetaWord m n)
      (fun w ↦ measurableSet_thetaDigitCylinder m (thetaWord m w) n),
    iUnion_thetaDigitCylinder_thetaWord_eq hm n, thetaLebesgueMeasure_thetaIrrationalSet_eq_one hm]

theorem tsum_thetaLebesgueMeasure_real_thetaCylinder {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑' w : Fin n → {j : ℕ // m ≤ j},
        (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) n)) = 1 := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm; simp_rw [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _),
    tsum_thetaLebesgueMeasure_thetaCylinder hm n, ENNReal.toReal_one]

/-- Countable partition sum for `thetaGaussMeasure m` across all rank-`n` cylinders (`1 ≤ m`). -/
theorem tsum_thetaGaussMeasure_thetaCylinder {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (∑' w : Fin n → {j : ℕ // m ≤ j}, thetaGaussMeasure m (thetaCylinder m (thetaWord m w) n)) =
      1 := by
  have hmeas : ∀ w : Fin n → {j : ℕ // m ≤ j},
      thetaGaussMeasure m (thetaCylinder m (thetaWord m w) n) =
        thetaGaussMeasure m (thetaDigitCylinder m (thetaWord m w) n) := fun w ↦
    (measure_congr (thetaDigitCylinder_ae_eq_thetaCylinder_thetaGaussMeasure hm
      fun j _ _ ↦ le_thetaWord m w j)).symm
  simp_rw [hmeas]
  rw [← measure_iUnion (pairwise_disjoint_thetaDigitCylinder_thetaWord m n)
      (fun w ↦ measurableSet_thetaDigitCylinder m (thetaWord m w) n),
    iUnion_thetaDigitCylinder_thetaWord_eq hm n, thetaGaussMeasure_thetaIrrationalSet_eq_one hm]

/-- The ratio $s_n = q_{n-1} / q_n$ (`0` at `n = 0`). -/
noncomputable def thetaDenRatio (m : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  thetaDenPrev m a n / thetaDen m a n
theorem thetaDenRatio_def (m : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    thetaDenRatio m a n = thetaDenPrev m a n / thetaDen m a n := rfl
@[simp, grind =] theorem thetaDenRatio_zero (m : ℕ) (a : ℕ → ℕ) :
    thetaDenRatio m a 0 = 0 := by simp [thetaDenRatio_def]

theorem thetaDenRatio_mem_Icc {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) : thetaDenRatio m a n ∈ Icc 0 (thetaParam m) := by
  have hq := thetaDen_pos hm fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  rw [thetaDenRatio_def, mem_Icc]
  exact ⟨div_nonneg (thetaDen_nonneg m a n).2 hq.le,
    (div_le_iff₀ hq).mpr (by linarith [(one_le_thetaDen_and_prev_le_mul hm ha).2])⟩

private lemma thetaLebesgueMeasure_interval_of_subset {m : ℕ} (hm : 1 ≤ m) {u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ thetaParam m) :
    thetaLebesgueMeasure m (Ico u v) = ENNReal.ofReal ((v - u) / thetaParam m) ∧
      thetaLebesgueMeasure m (Ioc u v) = ENNReal.ofReal ((v - u) / thetaParam m) := by
  have hθ := thetaParam_pos hm; have hsub := Icc_subset_Icc hu hv
  refine ⟨?_, ?_⟩
  · rw [thetaLebesgueMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Icc_self.trans hsub), Real.volume_Ico,
      ← ENNReal.ofReal_mul (inv_pos.mpr hθ).le, inv_mul_eq_div]
  · rw [thetaLebesgueMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Icc_self.trans hsub), Real.volume_Ioc,
      ← ENNReal.ofReal_mul (inv_pos.mpr hθ).le, inv_mul_eq_div]

/-- Exact $\lambda_\theta$-measure of a rank-`n` cylinder in `ENNReal` form (`1 ≤ m`). -/
theorem thetaLebesgueMeasure_thetaCylinder {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    thetaLebesgueMeasure m (thetaCylinder m a n) = ENNReal.ofReal
      (1 / (thetaDen m a n * (thetaDen m a n + thetaParam m * thetaDenPrev m a n))) := by
  have ha1 : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j := fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hLR := (thetaCylinderLeft_lt_thetaCylinderRight hm ha1).le
  have hsub := thetaClosedCylinder_subset_Icc hm ha
  have hint := thetaLebesgueMeasure_interval_of_subset hm (hsub (left_mem_Icc.mpr hLR)).1
    (hsub (right_mem_Icc.mpr hLR)).2
  have hlen : (thetaCylinderRight m a n - thetaCylinderLeft m a n) / thetaParam m =
      1 / (thetaDen m a n * (thetaDen m a n + thetaParam m * thetaDenPrev m a n)) := by
    rw [thetaCylinderRight_sub_thetaCylinderLeft hm ha1]; field_simp [hθ.ne']
  rw [thetaCylinder_def]
  split_ifs with h0 he
  · subst h0; simp only [thetaDen_zero, thetaDenPrev_zero, mul_zero, add_zero, mul_one, div_one]
    have hP := isProbabilityMeasure_thetaLebesgueMeasure hm
    rw [ENNReal.ofReal_one, (prob_compl_eq_zero_iff measurableSet_Icc).mp
      (by rw [thetaLebesgueMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty, mul_zero])]
  · rw [hint.1, hlen]
  · rw [hint.2, hlen]
/-- Exact $\lambda_\theta$-measure of a rank-`n` cylinder in `ℝ` form (`1 ≤ m`). -/
theorem thetaLebesgueMeasure_real_thetaCylinder {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    (thetaLebesgueMeasure m).real (thetaCylinder m a n) =
      1 / (thetaDen m a n * (thetaDen m a n + thetaParam m * thetaDenPrev m a n)) := by
  have hq := thetaDen_pos hm fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hqp := (thetaDen_nonneg m a n).2; have hθ := thetaParam_pos hm
  rw [measureReal_def, thetaLebesgueMeasure_thetaCylinder hm ha,
    ENNReal.toReal_ofReal (by positivity)]
/-- Ratio form `λ_θ(C(a_1, ..., a_n)) = 1 / (q_n ^ 2 * (1 + θ_m * s_n))`. -/
theorem thetaLebesgueMeasure_real_thetaCylinder_eq_ratio {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    (thetaLebesgueMeasure m).real (thetaCylinder m a n) =
      1 / (thetaDen m a n ^ 2 * (1 + thetaParam m * thetaDenRatio m a n)) := by
  have hq := thetaDen_pos hm fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  rw [thetaLebesgueMeasure_real_thetaCylinder hm ha, thetaDenRatio_def]
  congr 1; field_simp [hq.ne']
/-- Two-sided cylinder measure bounds `1 / (2 q_n^2) ≤ 1 / ((1 + θ_m^2) q_n^2) ≤ λ_θ ≤ 1 / q_n^2`.
-/
theorem thetaLebesgueMeasure_real_thetaCylinder_bounds {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) :
    1 / (2 * thetaDen m a n ^ 2) ≤ 1 / ((1 + (thetaParam m) ^ 2) * thetaDen m a n ^ 2) ∧
      1 / ((1 + (thetaParam m) ^ 2) * thetaDen m a n ^ 2) ≤
        (thetaLebesgueMeasure m).real (thetaCylinder m a n) ∧
      (thetaLebesgueMeasure m).real (thetaCylinder m a n) ≤ 1 / thetaDen m a n ^ 2 := by
  have hq := thetaDen_pos hm fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hθ1 := thetaParam_le_one hm
  have hs := thetaDenRatio_mem_Icc hm ha; have hs0 : 0 ≤ thetaDenRatio m a n := hs.1
  rw [thetaLebesgueMeasure_real_thetaCylinder_eq_ratio hm ha]
  have hq2_nn : 0 ≤ thetaDen m a n ^ 2 := sq_nonneg _
  have hθ2_le : (thetaParam m) ^ 2 ≤ 1 := by
    rw [sq]; simpa using mul_le_mul hθ1 hθ1 hθ.le zero_le_one
  have hθs_le : thetaParam m * thetaDenRatio m a n ≤ (thetaParam m) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hs.2 hθ.le
  refine ⟨one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) hq2_nn),
    one_div_le_one_div_of_le (by positivity) ?_,
    one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right hq2_nn (by linarith [mul_nonneg hθ.le hs0]))⟩
  rw [mul_comm (thetaDen m a n ^ 2)]
  exact mul_le_mul_of_nonneg_right (by linarith) hq2_nn
/-- Exact child-level measure formula for `C(a_1, ..., a_n, k)`. -/
theorem thetaLebesgueMeasure_real_thetaCylinder_succ {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ} {n : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) {k : ℕ} (hk : m ≤ k) :
    (thetaLebesgueMeasure m).real (thetaCylinder m (Function.update a (n + 1) k) (n + 1)) =
      1 / (((k : ℝ) * thetaParam m * thetaDen m a n + thetaDenPrev m a n) *
        (((k : ℝ) + 1) * thetaParam m * thetaDen m a n + thetaDenPrev m a n)) := by
  let a' : ℕ → ℕ := Function.update a (n + 1) k
  have ha' : ∀ j, 1 ≤ j → j ≤ n + 1 → m ≤ a' j := fun j hj1 _ ↦ by
    by_cases hj : j = n + 1
    · subst hj; simpa [a'] using hk
    · simpa [a', hj] using ha j hj1 (by omega)
  have hcongr := thetaDen_congr (m := m) (a := a') (b := a) (n := n) fun j hj1 hjn ↦ by
    simp [a', show j ≠ n + 1 by omega]
  rw [thetaLebesgueMeasure_real_thetaCylinder hm ha', thetaDen_succ, thetaDenPrev_succ,
    hcongr.1, hcongr.2]
  simp only [a', Function.update_self]; congr 1; ring

private lemma child_ratio_real_bounds {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) {s : ℝ}
    (hs0 : 0 ≤ s) (hsθ : s ≤ thetaParam m) :
    1 / (6 * (k : ℝ) ^ 2) < (1 + thetaParam m * s) /
        (((k : ℝ) * thetaParam m + s) * (((k : ℝ) + 1) * thetaParam m + s)) ∧
      (1 + thetaParam m * s) /
        (((k : ℝ) * thetaParam m + s) * (((k : ℝ) + 1) * thetaParam m + s)) <
          ((m : ℝ) + 1) / (k : ℝ) ^ 2 := by
  have hθ := thetaParam_pos hm; have hθ1 := thetaParam_le_one hm
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hm.trans hk
  have hden_pos : 0 < ((k : ℝ) * thetaParam m + s) * (((k : ℝ) + 1) * thetaParam m + s) := by
    positivity
  refine ⟨(div_lt_div_iff₀ (by positivity) hden_pos).mpr ?_,
    (div_lt_div_iff₀ hden_pos (by positivity)).mpr ?_⟩
  · have hs2 : s ^ 2 ≤ thetaParam m * s := by rw [sq]; exact mul_le_mul_of_nonneg_right hsθ hs0
    have hθ2 : (thetaParam m) ^ 2 ≤ 1 := by
      rw [sq]; simpa using mul_le_mul hθ1 hθ1 hθ.le zero_le_one
    have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by positivity) hk1
    have hk2 : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by
      have hid : (k : ℝ) * ((k : ℝ) + 1) = (k : ℝ) ^ 2 + (k : ℝ) := by ring
      linarith
    have h1 : (k : ℝ) * ((k : ℝ) + 1) * (thetaParam m) ^ 2 ≤ 2 * (k : ℝ) ^ 2 := by
      simpa using mul_le_mul hk2 hθ2 (sq_nonneg _) (by positivity)
    have h2 : (2 * (k : ℝ) + 2) * (thetaParam m * s) ≤ 4 * (k : ℝ) ^ 2 * (thetaParam m * s) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hθ.le hs0)
    have hθs : 0 ≤ thetaParam m * s := mul_nonneg hθ.le hs0
    have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    calc 1 * (((k : ℝ) * thetaParam m + s) * (((k : ℝ) + 1) * thetaParam m + s))
        = (k : ℝ) * ((k : ℝ) + 1) * (thetaParam m) ^ 2 +
            (2 * (k : ℝ) + 1) * (thetaParam m * s) + s ^ 2 := by ring
      _ ≤ 2 * (k : ℝ) ^ 2 + (2 * (k : ℝ) + 2) * (thetaParam m * s) := by linarith
      _ ≤ 2 * (k : ℝ) ^ 2 + 4 * (k : ℝ) ^ 2 * (thetaParam m * s) := by linarith
      _ < 6 * (k : ℝ) ^ 2 * (1 + thetaParam m * s) := by nlinarith
      _ = (1 + thetaParam m * s) * (6 * (k : ℝ) ^ 2) := by ring
  · have hm1 : ((m : ℝ) + 1) * (thetaParam m) ^ 2 = 1 + (thetaParam m) ^ 2 := by
      rw [add_mul, one_mul, natCast_mul_thetaParam_sq hm]
    have hnum_le : 1 + thetaParam m * s ≤ 1 + (thetaParam m) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hsθ hθ.le, sq (thetaParam m)]
    have hbase : (k : ℝ) * ((k : ℝ) + 1) * (thetaParam m) ^ 2 ≤
        ((k : ℝ) * thetaParam m + s) * (((k : ℝ) + 1) * thetaParam m + s) := by
      calc (k : ℝ) * ((k : ℝ) + 1) * (thetaParam m) ^ 2
          = ((k : ℝ) * thetaParam m) * (((k : ℝ) + 1) * thetaParam m) := by ring
        _ ≤ ((k : ℝ) * thetaParam m + s) * (((k : ℝ) + 1) * thetaParam m + s) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have hstrict : (k : ℝ) ^ 2 * (thetaParam m) ^ 2 <
        (k : ℝ) * ((k : ℝ) + 1) * (thetaParam m) ^ 2 := by
      have hid : (k : ℝ) * ((k : ℝ) + 1) * (thetaParam m) ^ 2 - (k : ℝ) ^ 2 * (thetaParam m) ^ 2 =
          (k : ℝ) * (thetaParam m) ^ 2 := by ring
      have : 0 < (k : ℝ) * (thetaParam m) ^ 2 := by positivity
      linarith
    calc (1 + thetaParam m * s) * (k : ℝ) ^ 2
        ≤ (1 + (thetaParam m) ^ 2) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hnum_le (sq_nonneg _)
      _ = ((m : ℝ) + 1) * ((k : ℝ) ^ 2 * (thetaParam m) ^ 2) := by rw [← hm1]; ring
      _ < ((m : ℝ) + 1) * (((k : ℝ) * thetaParam m + s) * (((k : ℝ) + 1) * thetaParam m + s)) :=
          mul_lt_mul_of_pos_left (hstrict.trans_le hbase) (by positivity)

/-- Parent-to-child cylinder measure ratio bounds, holding uniformly for `m = 1` and `m ≥ 2`. -/
theorem thetaLebesgueMeasure_real_thetaCylinder_succ_div_bounds {m : ℕ} (hm : 1 ≤ m)
    {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) {k : ℕ} (hk : m ≤ k) :
    1 / (6 * (k : ℝ) ^ 2) <
        (thetaLebesgueMeasure m).real (thetaCylinder m (Function.update a (n + 1) k) (n + 1)) /
          (thetaLebesgueMeasure m).real (thetaCylinder m a n) ∧
      (thetaLebesgueMeasure m).real (thetaCylinder m (Function.update a (n + 1) k) (n + 1)) /
          (thetaLebesgueMeasure m).real (thetaCylinder m a n) <
        ((m : ℝ) + 1) / (k : ℝ) ^ 2 := by
  have hq := thetaDen_pos hm fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hθ := thetaParam_pos hm; have hs := thetaDenRatio_mem_Icc hm ha
  have hratio :
      (thetaLebesgueMeasure m).real (thetaCylinder m (Function.update a (n + 1) k) (n + 1)) /
          (thetaLebesgueMeasure m).real (thetaCylinder m a n) =
        (1 + thetaParam m * thetaDenRatio m a n) /
          (((k : ℝ) * thetaParam m + thetaDenRatio m a n) *
            (((k : ℝ) + 1) * thetaParam m + thetaDenRatio m a n)) := by
    rw [thetaLebesgueMeasure_real_thetaCylinder_succ hm ha hk,
      thetaLebesgueMeasure_real_thetaCylinder_eq_ratio hm ha, thetaDenRatio_def]
    have hqp := (thetaDen_nonneg m a n).2; have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hm.trans hk
    have h1 : (k : ℝ) * thetaParam m * thetaDen m a n + thetaDenPrev m a n ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 1) * thetaParam m * thetaDen m a n + thetaDenPrev m a n ≠ 0 := by
      positivity
    have h3 : (k : ℝ) * thetaParam m + thetaDenPrev m a n / thetaDen m a n ≠ 0 := by
      have : 0 ≤ thetaDenPrev m a n / thetaDen m a n := div_nonneg hqp hq.le; positivity
    have h4 : ((k : ℝ) + 1) * thetaParam m + thetaDenPrev m a n / thetaDen m a n ≠ 0 := by
      have : 0 ≤ thetaDenPrev m a n / thetaDen m a n := div_nonneg hqp hq.le; positivity
    field_simp [hq.ne', h1, h2, h3, h4]
  rw [hratio]; exact child_ratio_real_bounds hm hk hs.1 hs.2

private lemma thetaLebesgueMeasure_real_thetaCylinder_succ_bounds {m : ℕ} (hm : 1 ≤ m)
    {a : ℕ → ℕ} {n : ℕ} (ha : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j) {k : ℕ} (hk : m ≤ k) :
    (1 / (6 * (k : ℝ) ^ 2)) * (thetaLebesgueMeasure m).real (thetaCylinder m a n) <
        (thetaLebesgueMeasure m).real (thetaCylinder m (Function.update a (n + 1) k) (n + 1)) ∧
      (thetaLebesgueMeasure m).real (thetaCylinder m (Function.update a (n + 1) k) (n + 1)) <
        (((m : ℝ) + 1) / (k : ℝ) ^ 2) * (thetaLebesgueMeasure m).real (thetaCylinder m a n) := by
  have hq := thetaDen_pos hm fun j h1 h2 ↦ hm.trans (ha j h1 h2)
  have hqp := (thetaDen_nonneg m a n).2; have hθ := thetaParam_pos hm
  have hpos : 0 < (thetaLebesgueMeasure m).real (thetaCylinder m a n) := by
    rw [thetaLebesgueMeasure_real_thetaCylinder hm ha]; positivity
  obtain ⟨hlo, hhi⟩ := thetaLebesgueMeasure_real_thetaCylinder_succ_div_bounds hm ha hk
  exact ⟨(lt_div_iff₀ hpos).mp hlo, (div_lt_iff₀ hpos).mp hhi⟩

private lemma pairwise_disjoint_thetaCylinder_update_thetaWord {m : ℕ} (hm : 1 ≤ m)
    (n k : ℕ) (hk : m ≤ k) :
    Pairwise (Disjoint on fun w : Fin n → {j : ℕ // m ≤ j} ↦
      thetaCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1)) :=
  fun w₁ w₂ hne ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hadm : ∀ w : Fin n → {j : ℕ // m ≤ j}, ∀ j, 1 ≤ j → j ≤ n + 1 →
        m ≤ Function.update (thetaWord m w) (n + 1) k j := fun w j _ _ ↦ by
      by_cases hj : j = n + 1
      · subst hj; simpa using hk
      · simp only [Function.update_of_ne hj]; exact le_thetaWord m w j
    refine disjoint_thetaCylinder_of_exists_ne hm (hadm w₁) (hadm w₂)
      ⟨i.1 + 1, by omega, by omega, ?_⟩
    simp only [Function.update_of_ne (by omega : i.1 + 1 ≠ n + 1)]
    rw [thetaWord_apply m w₁ (by omega) (by omega), thetaWord_apply m w₂ (by omega) (by omega)]
    exact fun heq ↦ hi (Subtype.ext (by simpa using heq))

/-- Union bound over `Fin n → {j : ℕ // m ≤ j}` for rank-`(n + 1)` cylinders ending in `k ≥ m`.
-/
theorem thetaLebesgueMeasure_real_iUnion_thetaCylinder_succ_bounds {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) {k : ℕ} (hk : m ≤ k) :
    1 / (6 * (k : ℝ) ^ 2) <
        (thetaLebesgueMeasure m).real (⋃ w : Fin n → {j : ℕ // m ≤ j},
          thetaCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1)) ∧
      (thetaLebesgueMeasure m).real (⋃ w : Fin n → {j : ℕ // m ≤ j},
          thetaCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1)) <
        ((m : ℝ) + 1) / (k : ℝ) ^ 2 := by
  have hP := isProbabilityMeasure_thetaLebesgueMeasure hm; let W := Fin n → {j : ℕ // m ≤ j}
  let f : W → ℝ := fun w ↦ (thetaLebesgueMeasure m).real (thetaCylinder m (thetaWord m w) n)
  let g : W → ℝ := fun w ↦ (thetaLebesgueMeasure m).real
    (thetaCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1))
  have hf_tsum : ∑' w : W, f w = 1 := tsum_thetaLebesgueMeasure_real_thetaCylinder hm n
  have hf_sum : Summable f := ENNReal.summable_toReal <| by
    rw [tsum_thetaLebesgueMeasure_thetaCylinder hm n]; exact ENNReal.one_ne_top
  have hdisj := pairwise_disjoint_thetaCylinder_update_thetaWord hm n k hk
  have hmeas : ∀ w : W, MeasurableSet
      (thetaCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1)) :=
    fun _ ↦ measurableSet_thetaCylinder _ _ _
  have hg_eq : (thetaLebesgueMeasure m).real (⋃ w : W,
      thetaCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1)) = ∑' w : W, g w := by
    simp_rw [g, measureReal_def]
    rw [measure_iUnion hdisj hmeas, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  have hg_sum : Summable g := ENNReal.summable_toReal <| by
    rw [← measure_iUnion hdisj hmeas]; exact measure_ne_top _ _
  have hpt := fun w : W ↦ thetaLebesgueMeasure_real_thetaCylinder_succ_bounds hm (n := n)
    (fun j _ _ ↦ le_thetaWord m w j) hk
  let w₀ : W := fun _ ↦ ⟨m, le_rfl⟩
  have hlo := (hf_sum.mul_left _).tsum_lt_tsum (fun w ↦ (hpt w).1.le) (hpt w₀).1 hg_sum
  have hhi := hg_sum.tsum_lt_tsum (fun w ↦ (hpt w).2.le) (hpt w₀).2 (hf_sum.mul_left _)
  rw [tsum_mul_left, hf_tsum, mul_one] at hlo hhi; rw [hg_eq]; exact ⟨hlo, hhi⟩
theorem iUnion_thetaCylinder_succ_eq_thetaWord {m : ℕ} (n k : ℕ) :
    (⋃ (a : ℕ → ℕ) (_ : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j),
        thetaCylinder m (Function.update a (n + 1) k) (n + 1)) =
      ⋃ w : Fin n → {j : ℕ // m ≤ j},
        thetaCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1) := by
  ext x; simp only [mem_iUnion, exists_prop]; constructor
  · rintro ⟨a, ha, hx⟩
    let w : Fin n → {j : ℕ // m ≤ j} := fun i ↦ ⟨a (i.1 + 1), ha (i.1 + 1) (by omega) (by omega)⟩
    refine ⟨w, ?_⟩
    rw [thetaCylinder_congr (a := Function.update (thetaWord m w) (n + 1) k)
      (b := Function.update a (n + 1) k) fun j hj1 _ ↦ by
        by_cases hj : j = n + 1
        · subst hj; simp
        · simp only [Function.update_of_ne hj]; rw [thetaWord_apply m w hj1 (by omega)]
          dsimp only [w]; congr 1; omega]
    exact hx
  · rintro ⟨w, hx⟩; exact ⟨thetaWord m w, fun j _ _ ↦ le_thetaWord m w j, hx⟩
/-- Union measure bounds over sequences `a : ℕ → ℕ` with `∀ j, 1 ≤ j → j ≤ n → m ≤ a j`. -/
theorem thetaLebesgueMeasure_real_iUnion_seq_thetaCylinder_succ_bounds {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) {k : ℕ} (hk : m ≤ k) :
    1 / (6 * (k : ℝ) ^ 2) <
        (thetaLebesgueMeasure m).real
          (⋃ (a : ℕ → ℕ) (_ : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j),
            thetaCylinder m (Function.update a (n + 1) k) (n + 1)) ∧
      (thetaLebesgueMeasure m).real
          (⋃ (a : ℕ → ℕ) (_ : ∀ j, 1 ≤ j → j ≤ n → m ≤ a j),
            thetaCylinder m (Function.update a (n + 1) k) (n + 1)) <
        ((m : ℝ) + 1) / (k : ℝ) ^ 2 := by
  rw [iUnion_thetaCylinder_succ_eq_thetaWord]
  exact thetaLebesgueMeasure_real_iUnion_thetaCylinder_succ_bounds hm n hk
/-- Digit-event measure bounds for `{x ∈ thetaIrrationalSet m | thetaDigit m x (n + 1) = k}`. -/
theorem thetaLebesgueMeasure_real_thetaDigit_eq_bounds {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {k : ℕ}
    (hk : m ≤ k) :
    1 / (6 * (k : ℝ) ^ 2) <
        (thetaLebesgueMeasure m).real {x ∈ thetaIrrationalSet m | thetaDigit m x (n + 1) = k} ∧
      (thetaLebesgueMeasure m).real {x ∈ thetaIrrationalSet m | thetaDigit m x (n + 1) = k} <
        ((m : ℝ) + 1) / (k : ℝ) ^ 2 := by
  have heq_set : {x ∈ thetaIrrationalSet m | thetaDigit m x (n + 1) = k} =
      ⋃ w : Fin n → {j : ℕ // m ≤ j},
        thetaDigitCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1) := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, thetaDigitCylinder_def]; constructor
    · rintro ⟨hx, hdig_last⟩
      have hdig := (thetaIrrationalSet_iff_forall_le_thetaDigit hm hx.1).mp hx
      let w : Fin n → {j : ℕ // m ≤ j} :=
        fun i ↦ ⟨thetaDigit m x (i.1 + 1), hdig (i.1 + 1) (by omega)⟩
      refine ⟨w, hx, fun j hj1 _ ↦ ?_⟩
      by_cases hj : j = n + 1
      · subst hj; simpa using hdig_last
      · simp only [Function.update_of_ne hj]; rw [thetaWord_apply m w hj1 (by omega)]
        dsimp only [w]; congr 1; omega
    · rintro ⟨w, hx, hall⟩; exact ⟨hx, by simpa using hall (n + 1) (by omega) le_rfl⟩
  have hae : (⋃ w : Fin n → {j : ℕ // m ≤ j},
        thetaDigitCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1)) =ᵐ[
          thetaLebesgueMeasure m]
      ⋃ w : Fin n → {j : ℕ // m ≤ j},
        thetaCylinder m (Function.update (thetaWord m w) (n + 1) k) (n + 1) :=
    EventuallyEqSet.countable_iUnion fun w ↦ thetaDigitCylinder_ae_eq_thetaCylinder hm
      fun j _ _ ↦ by
        by_cases hj : j = n + 1
        · subst hj; simpa using hk
        · simp only [Function.update_of_ne hj]; exact le_thetaWord m w j
  rw [heq_set, measureReal_def, measure_congr hae, ← measureReal_def]
  exact thetaLebesgueMeasure_real_iUnion_thetaCylinder_succ_bounds hm n hk
/-- First Borel--Cantelli lemma in `⋂ n ≥ 1, ⋃ k ≥ n, C k` form. -/
theorem theta_borelCantelli {X : Type*} [MeasurableSpace X] (μ : Measure X) (C : ℕ → Set X)
    (hfin : ∑' n : ℕ, μ (C (n + 1)) ≠ ∞) :
    μ (⋂ (n : ℕ) (_ : 1 ≤ n), ⋃ (k : ℕ) (_ : n ≤ k), C k) = 0 := by
  have heq : (⋂ (n : ℕ) (_ : 1 ≤ n), ⋃ (k : ℕ) (_ : n ≤ k), C k) =
      limsup (fun n ↦ C (n + 1)) atTop := by
    ext x
    simp only [mem_iInter, mem_iUnion, exists_prop, limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter,
      iSup_eq_iUnion]
    exact ⟨fun hx n ↦ by
        obtain ⟨k, hk, hxk⟩ := hx (n + 1) (by omega)
        exact ⟨k - 1, by omega, by rwa [show k - 1 + 1 = k by omega]⟩,
      fun hx n hn ↦ by obtain ⟨k, hk, hxk⟩ := hx (n - 1); exact ⟨k + 1, by omega, hxk⟩⟩
  rw [heq]; exact measure_limsup_atTop_eq_zero hfin
/-- First Borel--Cantelli lemma in `frequently` form. -/
theorem theta_borelCantelli_frequently {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (C : ℕ → Set X) (hfin : ∑' n : ℕ, μ (C (n + 1)) ≠ ∞) :
    μ {x : X | ∃ᶠ n in atTop, x ∈ C n} = 0 := by
  have heq : {x : X | ∃ᶠ n in atTop, x ∈ C n} =
      ⋂ (n : ℕ) (_ : 1 ≤ n), ⋃ (k : ℕ) (_ : n ≤ k), C k := by
    ext x; simp only [mem_ofPred_eq, frequently_atTop, mem_iInter, mem_iUnion, exists_prop]
    exact ⟨fun h n _ ↦ h n, fun h N ↦ by
      obtain ⟨k, hk, hxk⟩ := h (max N 1) (le_max_right _ _)
      exact ⟨k, (le_max_left _ _).trans hk, hxk⟩⟩
  rw [heq]; exact theta_borelCantelli μ C hfin
end Cylinders

end Papers.arxiv_2309_12654.ThetaExpansion
