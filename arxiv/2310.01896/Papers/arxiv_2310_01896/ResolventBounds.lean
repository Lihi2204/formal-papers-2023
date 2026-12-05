module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João R. Cardoso, "Computing the
   Mittag-Leffler Function of a Matrix Argument", arXiv:2310.01896,
   https://arxiv.org/abs/2310.01896. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2310_01896.ContourBounds

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Resolvent Power Bounds and Second-Derivative Frobenius Estimates

Formalizes Proposition 4.1 (`\label{bound-g3}`, eq. `(4.11)`) and the second-derivative
Frobenius-norm estimate (`\label{bound-der-2}`, eq. `(4.10)`) from Section 4 of João R. Cardoso,
*Computing the Mittag-Leffler Function of a Matrix Argument*, `arXiv:2310.01896`.

## Main declarations

- `Papers.«arxiv-2310.01896».resolventPowBoundConst`: Proposition 4.1 binomial-radius constant
  $c = \max_{0 \le j \le n - 1} \binom{k + j - 1}{j} (r - \delta)^{-(k + j)}$.
- `Papers.«arxiv-2310.01896».resolventPowBoundConst_nonneg`,
  `Papers.«arxiv-2310.01896».le_resolventPowBoundConst`: nonnegativity and term bounds.
- `Papers.«arxiv-2310.01896».frobenius_norm_resolvent_pow_le`: Proposition 4.1 (`\label{bound-g3}`,
  eq. `(4.11)`), bounding $\|((z_0 + r e^{it}) I - T)^{-k}\|_F \le c \|(I - |N|)^{-1}\|_F$.
- `Papers.«arxiv-2310.01896».frobenius_norm_cauchyIntegrandDeriv2_le`: second-derivative Frobenius
  bound (`\label{bound-der-2}`, repaired eq. `(4.10)`).

## Source correspondence

- `Cardoso_ML_function.tex` (`arXiv:2310.01896`, Section 4):
  - Proposition 4.1 (`\label{bound-g3}`, eq. `(4.11)`): `resolventPowBoundConst`,
    `frobenius_norm_resolvent_pow_le`.
  - Equation `(4.10)` (`\label{bound-der-2}`): `frobenius_norm_cauchyIntegrandDeriv2_le`.

## Formalization notes

In equation `(4.10)` of `arXiv:2310.01896`, the first bracketed factor prints
$g_1(t) g''_2(t) + 2 g'_1(t) g'_2(t) + g_1(t) g''_2(t)$ instead of
$g''_1(t) g_2(t) + 2 g'_1(t) g'_2(t) + g_1(t) g''_2(t)$. `frobenius_norm_cauchyIntegrandDeriv2_le`
uses the true Leibniz term $g''_1(t) g_2(t)$; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal Real

namespace Papers.arxiv_2310_01896

section Proposition41AndDerivativeBound

private def IsStrictlyUpper {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, j ≤ i → M i j = 0

private lemma isStrictlyUpper_strictlyUpperPart {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) :
    IsStrictlyUpper (strictlyUpperPart T) := by
  intro i j hij
  simp [not_lt.mpr hij]

private lemma isStrictlyUpper_entrywiseModulus {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : IsStrictlyUpper M) : IsStrictlyUpper (entrywiseModulus M) := by
  intro i j hij
  simp [hM i j hij]

private lemma isStrictlyUpper_diagonal_mul {n : ℕ} {R : Type*} [Semiring R]
    (d : Fin n → R) {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) :
    IsStrictlyUpper (Matrix.diagonal d * M) := by
  intro i j hij
  simp [Matrix.mul_apply, Matrix.diagonal_apply, hM i j hij]

private lemma isStrictlyUpper_pow_apply_eq_zero {n : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) :
    ∀ (k : ℕ) (i j : Fin n), (j : ℕ) < (i : ℕ) + k → (M ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := fun h ↦ by subst h; omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlj : j ≤ l
    · rw [hM l j hlj, mul_zero]
    · have hjl : (l : ℕ) < (j : ℕ) := not_le.mp hlj
      rw [ih i l (by omega), zero_mul]

private lemma isStrictlyUpper_pow_eq_zero {n : ℕ} {R : Type*} [Semiring R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) : M ^ n = 0 := by
  ext i j
  exact isStrictlyUpper_pow_apply_eq_zero hM n i j (by omega)

private lemma one_sub_mul_sum_range_eq_one {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) :
    (1 - M) * ∑ k ∈ Finset.range n, M ^ k = 1 := by
  calc (1 - M) * ∑ k ∈ Finset.range n, M ^ k
      = (∑ k ∈ Finset.range n, M ^ k) - M * ∑ k ∈ Finset.range n, M ^ k := by
        rw [sub_mul, one_mul]
    _ = 1 - M ^ n := by
        rw [Finset.mul_sum]
        simp_rw [← pow_succ']
        have htele : ∀ N : ℕ, ∑ k ∈ Finset.range N, (M ^ k - M ^ (k + 1)) = 1 - M ^ N := by
          intro N
          induction N with
          | zero => simp
          | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ']; abel
        rw [← Finset.sum_sub_distrib, htele n]
    _ = 1 := by rw [isStrictlyUpper_pow_eq_zero hM, sub_zero]

private lemma one_sub_inv_eq_sum_of_isStrictlyUpper {n : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin n) (Fin n) R} (hM : IsStrictlyUpper M) :
    (1 - M)⁻¹ = ∑ k ∈ Finset.range n, M ^ k := by
  have hmul := one_sub_mul_sum_range_eq_one hM
  have hdet_mul : (1 - M).det * (∑ k ∈ Finset.range n, M ^ k).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hu : IsUnit (1 - M) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (IsUnit.of_mul_eq_one (∑ k ∈ Finset.range n, M ^ k).det hdet_mul)
  calc (1 - M)⁻¹ = (1 - M)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (1 - M)⁻¹ * ((1 - M) * ∑ k ∈ Finset.range n, M ^ k) := by rw [hmul]
    _ = ((1 - M)⁻¹ * (1 - M)) * ∑ k ∈ Finset.range n, M ^ k := (Matrix.mul_assoc _ _ _).symm
    _ = ∑ k ∈ Finset.range n, M ^ k := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]

private lemma isUpperTriangular_eq_diagonal_add_strictlyUpper {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) :
    T = Matrix.diagonal (Matrix.diag T) + strictlyUpperPart T := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · simp [Matrix.diagonal_apply_ne _ hij.ne, hij]
  · simp
  · have hzero : T i j = 0 := hT hij
    simp [Matrix.diagonal_apply_ne _ hij.ne', not_lt.mpr hij.le, hzero]

private lemma resolvent_eq_sum_diagonal_strictlyUpper {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) {z : ℂ}
    (hz : ∀ i : Fin n, T i i ≠ z) :
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ =
      (∑ k ∈ Finset.range n,
        (Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) * strictlyUpperPart T) ^ k) *
      Matrix.diagonal (fun i : Fin n ↦ (z - T i i)⁻¹) := by
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ (z - T i i)⁻¹
  let Δ : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ z - T i i
  let M : Matrix (Fin n) (Fin n) ℂ := Dinv * strictlyUpperPart T
  have hΔ_mul : Δ * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Δ, Dinv, sub_ne_zero.mpr (hz i).symm]
    · simp [Δ, Dinv, hij]
  have hdecomp : z • (1 : Matrix (Fin n) (Fin n) ℂ) - T = Δ * (1 - M) := by
    calc z • (1 : Matrix (Fin n) (Fin n) ℂ) - T
        = Δ - strictlyUpperPart T := by
          conv_lhs => rw [isUpperTriangular_eq_diagonal_add_strictlyUpper hT]
          ext i j
          by_cases hij : i = j <;> simp [Δ, hij]
      _ = Δ * (1 - M) := by
          rw [mul_sub, mul_one, ← Matrix.mul_assoc, hΔ_mul, one_mul]
  have hM : IsStrictlyUpper M :=
    isStrictlyUpper_diagonal_mul _ (isStrictlyUpper_strictlyUpperPart T)
  have hdet_mul : Δ.det * Dinv.det = 1 := by
    rw [← Matrix.det_mul, hΔ_mul, Matrix.det_one]
  have hΔ : IsUnit Δ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one Dinv.det hdet_mul)
  rw [hdecomp, Matrix.mul_inv_rev, one_sub_inv_eq_sum_of_isStrictlyUpper hM]
  have hΔinv : Δ⁻¹ = Dinv := by
    rw [← mul_one Δ⁻¹, ← hΔ_mul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hΔ), one_mul]
  rw [hΔinv]

/-- Proposition 4.1 constant
$c = \max_{0 \le j \le n - 1} \binom{k + j - 1}{j} (r - \delta)^{-(k + j)}$ (eq. `(4.11)`). -/
@[expose] def resolventPowBoundConst (n k : ℕ) (r δ : ℝ) : ℝ :=
  (((Finset.range n).sup fun j : ℕ ↦
    Real.toNNReal (((k + j - 1).choose j : ℝ) * (r - δ) ^ (-(k + j : ℤ)))) : ℝ≥0)

/-- Definitional unfolding of `resolventPowBoundConst`. -/
lemma resolventPowBoundConst_def (n k : ℕ) (r δ : ℝ) :
    resolventPowBoundConst n k r δ =
      (((Finset.range n).sup fun j : ℕ ↦
        Real.toNNReal (((k + j - 1).choose j : ℝ) * (r - δ) ^ (-(k + j : ℤ)))) : ℝ≥0) :=
  rfl

/-- `resolventPowBoundConst` is always nonnegative. -/
theorem resolventPowBoundConst_nonneg (n k : ℕ) (r δ : ℝ) :
    0 ≤ resolventPowBoundConst n k r δ := by
  rw [resolventPowBoundConst_def]
  exact NNReal.coe_nonneg _

/-- Each summand $\binom{k + j - 1}{j} (r - \delta)^{-(k + j)}$ for $j < n$ is bounded by
`resolventPowBoundConst n k r δ` when $\delta < r$. -/
theorem le_resolventPowBoundConst {n k j : ℕ} (hj : j ∈ Finset.range n) {r δ : ℝ} (hr : δ < r) :
    ((k + j - 1).choose j : ℝ) * (r - δ) ^ (-(k + j : ℤ)) ≤
      resolventPowBoundConst n k r δ := by
  have hnonneg : 0 ≤ ((k + j - 1).choose j : ℝ) * (r - δ) ^ (-(k + j : ℤ)) := by
    have : 0 < r - δ := sub_pos.mpr hr
    positivity
  have hle : Real.toNNReal (((k + j - 1).choose j : ℝ) * (r - δ) ^ (-(k + j : ℤ))) ≤
      (Finset.range n).sup fun m : ℕ ↦
        Real.toNNReal (((k + m - 1).choose m : ℝ) * (r - δ) ^ (-(k + m : ℤ))) :=
    Finset.le_sup
      (f := fun m : ℕ ↦ Real.toNNReal (((k + m - 1).choose m : ℝ) * (r - δ) ^ (-(k + m : ℤ))))
      hj
  calc ((k + j - 1).choose j : ℝ) * (r - δ) ^ (-(k + j : ℤ))
      = (Real.toNNReal (((k + j - 1).choose j : ℝ) * (r - δ) ^ (-(k + j : ℤ))) : ℝ) :=
        (Real.coe_toNNReal _ hnonneg).symm
    _ ≤ resolventPowBoundConst n k r δ := NNReal.coe_le_coe.mpr hle

private lemma sum_range_choose_add (m j : ℕ) :
    ∑ x ∈ Finset.range (j + 1), (m + x).choose x = (m + 1 + j).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, show m + (j + 1) = m + 1 + j by omega,
      show m + 1 + (j + 1) = (m + 1 + j) + 1 by omega, Nat.choose_succ_succ, add_comm]

private def numCompositions : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, j => ∑ i ∈ Finset.range (j + 1), numCompositions m (j - i)

private lemma numCompositions_eq_choose : ∀ (m j : ℕ),
    numCompositions m j = (m + j).choose j := by
  intro m
  induction m with
  | zero =>
    intro j
    simp [numCompositions]
  | succ m ih =>
    intro j
    simp only [numCompositions, ih]
    have href : ∑ x ∈ Finset.range (j + 1), (m + (j - x)).choose (j - x) =
        ∑ x ∈ Finset.range (j + 1), (m + x).choose x := by
      simpa only [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun x ↦ (m + x).choose x) (j + 1)
    rw [href, sum_range_choose_add]

private def wordLists (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range n).flatMap fun j ↦ (wordLists n k).map (j :: ·)

private def wordTerm {n : ℕ} (Dinv N : Matrix (Fin n) (Fin n) ℂ) :
    List ℕ → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | j :: js => ((Dinv * N) ^ j * Dinv) * wordTerm Dinv N js

private lemma sum_range_eq_list_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range n, f j = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

private lemma list_sum_flatMap {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ihas => simp [List.flatMap_cons, List.sum_append, ihas]

private lemma sum_wordLists_map_wordTerm {n : ℕ} (Dinv N : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k : ℕ,
      (∑ j ∈ Finset.range n, (Dinv * N) ^ j * Dinv) ^ k =
        ((wordLists n k).map (wordTerm Dinv N)).sum := by
  intro k
  induction k with
  | zero => simp [wordLists, wordTerm]
  | succ k ih =>
    rw [pow_succ', ih, sum_range_eq_list_range]
    simp only [wordLists, List.map_flatMap, list_sum_flatMap]
    induction List.range n with
    | nil => simp
    | cons j js ihjs =>
      simp only [List.map_cons, List.sum_cons, List.map_map, add_mul, ihjs]
      congr 1
      have hmul_sum : ∀ xs : List (List ℕ),
          ((Dinv * N) ^ j * Dinv) * (xs.map (wordTerm Dinv N)).sum =
            (xs.map (wordTerm Dinv N ∘ (j :: ·))).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ihxs => simp [wordTerm, mul_add, ihxs]
      exact hmul_sum (wordLists n k)

private lemma wordLists_length {n : ℕ} :
    ∀ (k : ℕ) (L : List ℕ), L ∈ wordLists n k → L.length = k := by
  intro k
  induction k with
  | zero =>
    intro L hL
    simp only [wordLists, List.mem_singleton] at hL
    subst hL
    rfl
  | succ k ih =>
    intro L hL
    simp only [wordLists, List.mem_flatMap, List.mem_map] at hL
    obtain ⟨j, _, L', hL', rfl⟩ := hL
    simp [ih L' hL']

private lemma wordLists_filter_sum_length_le (n : ℕ) :
    ∀ (m s : ℕ), ((wordLists n (m + 1)).filter fun L ↦ L.sum = s).length ≤
      numCompositions m s := by
  intro m
  induction m with
  | zero =>
    intro s
    simp only [wordLists, numCompositions]
    have hnodup : (List.range n).Nodup := List.nodup_range
    revert hnodup
    induction List.range n with
    | nil =>
      intro _
      simp
    | cons j js ihjs =>
      intro hnodup
      obtain ⟨hnot_mem, hnodup'⟩ := List.nodup_cons.mp hnodup
      simp only [List.flatMap_cons, List.map_singleton]
      by_cases hjs : j = s
      · subst hjs
        have hnil : (js.flatMap fun x ↦ [[x]]).filter (fun L ↦ decide (L.sum = j)) = [] := by
          refine List.filter_eq_nil_iff.mpr fun L hL ↦ ?_
          simp only [List.mem_flatMap, List.mem_singleton] at hL
          obtain ⟨x, hx, rfl⟩ := hL
          simp only [List.sum_cons, List.sum_nil, add_zero, decide_eq_true_eq]
          rintro rfl
          exact hnot_mem hx
        simp [hnil]
      · simp [hjs]
        simpa only [List.map_cons, List.map_nil] using ihjs hnodup'
  | succ m ih =>
    intro s
    conv_lhs => rw [wordLists]
    simp only [List.filter_flatMap, List.length_flatMap, List.filter_map,
      Function.comp_def, List.length_map, List.sum_cons, numCompositions]
    have hterm : ∀ j : ℕ,
        ((wordLists n (m + 1)).filter fun L ↦ decide (j + L.sum = s)).length ≤
          if j ≤ s then numCompositions m (s - j) else 0 := by
      intro j
      by_cases hjs : j ≤ s
      · simp only [hjs, ↓reduceIte]
        have heq : ((wordLists n (m + 1)).filter fun L ↦ decide (j + L.sum = s)) =
            ((wordLists n (m + 1)).filter fun L ↦ decide (L.sum = s - j)) := by
          refine List.filter_congr fun L _ ↦ ?_
          simp only [decide_eq_decide]
          omega
        rw [heq]
        exact ih (s - j)
      · simp only [hjs, ↓reduceIte]
        have hempty : ((wordLists n (m + 1)).filter fun L ↦ decide (j + L.sum = s)) = [] := by
          refine List.filter_eq_nil_iff.mpr fun L _ ↦ ?_
          simp only [decide_eq_true_eq]
          omega
        rw [hempty, List.length_nil]
    calc ((List.range n).map fun j ↦
            ((wordLists n (m + 1)).filter fun L ↦ decide (j + L.sum = s)).length).sum
        ≤ ((List.range n).map fun j ↦
            if j ≤ s then numCompositions m (s - j) else 0).sum :=
          List.sum_le_sum fun j _ ↦ hterm j
      _ ≤ ((List.range (max n (s + 1))).map fun j ↦
            if j ≤ s then numCompositions m (s - j) else 0).sum := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left n (s + 1))
          rw [hd, List.range_add, List.map_append, List.sum_append]
          exact Nat.le_add_right _ _
      _ = ∑ j ∈ Finset.range (s + 1), numCompositions m (s - j) := by
          rw [sum_range_eq_list_range]
          have hsplit : max n (s + 1) = (s + 1) + (max n (s + 1) - (s + 1)) := by omega
          rw [hsplit, List.range_add, List.map_append, List.sum_append]
          have hhead : ((List.range (s + 1)).map fun j ↦
              if j ≤ s then numCompositions m (s - j) else 0) =
              (List.range (s + 1)).map fun j ↦ numCompositions m (s - j) := by
            refine List.map_congr_left fun j hj ↦ ?_
            have hjs : j ≤ s := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
            simp [hjs]
          have htail : ((List.range (max n (s + 1) - (s + 1))).map fun x ↦
              if s + 1 + x ≤ s then numCompositions m (s - (s + 1 + x)) else 0).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro y hy
            rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
            have hnot : ¬ (s + 1 + j ≤ s) := by omega
            simp [hnot]
          rw [hhead, List.map_map]
          have hcomp : ((fun j ↦ if j ≤ s then numCompositions m (s - j) else 0) ∘
              fun x ↦ s + 1 + x) =
              fun x ↦ if s + 1 + x ≤ s then numCompositions m (s - (s + 1 + x)) else 0 := rfl
          rw [hcomp, htail, add_zero]

private lemma entrywiseModulus_pow_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∀ (k : ℕ) (a b : Fin n), 0 ≤ ((entrywiseModulus M) ^ k) a b := by
  intro k
  induction k with
  | zero =>
    intro a b
    by_cases hab : a = b <;> simp [hab]
  | succ k ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun l _ ↦ mul_nonneg (ih a l) ?_
    rw [entrywiseModulus_apply]
    exact norm_nonneg _

private lemma norm_wordTerm_apply_le {n : ℕ} {Dinv N : Matrix (Fin n) (Fin n) ℂ}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hDinv : ∀ i : Fin n, ‖Dinv i i‖ ≤ ρ)
    (hDinv_off : ∀ i j : Fin n, i ≠ j → Dinv i j = 0) :
    ∀ (L : List ℕ) (a b : Fin n),
      ‖wordTerm Dinv N L a b‖ ≤ ρ ^ (L.sum + L.length) * ((entrywiseModulus N) ^ L.sum) a b := by
  have hstep : ∀ (j : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin n) ℝ),
      (∀ a b, 0 ≤ Y a b) → (∀ a b, ‖X a b‖ ≤ Y a b) →
      ∀ a b, ‖(((Dinv * N) ^ j * Dinv) * X) a b‖ ≤
        ρ ^ (j + 1) * ((entrywiseModulus N) ^ j * Y) a b := by
    intro j
    induction j with
    | zero =>
      intro X Y _ hXY a b
      simp only [pow_zero, one_mul, zero_add, pow_one]
      rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · exact (norm_mul _ _).trans_le (mul_le_mul (hDinv a) (hXY a b) (norm_nonneg _) hρ)
      · intro l _ hla
        simp [hDinv_off a l (Ne.symm hla)]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
    | succ j ih =>
      intro X Y hY0 hXY a b
      let W : Matrix (Fin n) (Fin n) ℂ := ((Dinv * N) ^ j * Dinv) * X
      let Z : Matrix (Fin n) (Fin n) ℝ := ρ ^ (j + 1) • ((entrywiseModulus N) ^ j * Y)
      have hZ0 : ∀ u v, 0 ≤ Z u v := fun u v ↦ by
        simp only [Z, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
        exact mul_nonneg (pow_nonneg hρ _)
          (Finset.sum_nonneg fun l _ ↦ mul_nonneg (entrywiseModulus_pow_nonneg N j u l) (hY0 l v))
      have hWZ : ∀ u v, ‖W u v‖ ≤ Z u v := fun u v ↦ ih X Y hY0 hXY u v
      have hNW0 : ∀ u v, 0 ≤ (entrywiseModulus N * Z) u v := fun u v ↦ by
        rw [Matrix.mul_apply]
        refine Finset.sum_nonneg fun l _ ↦ mul_nonneg ?_ (hZ0 l v)
        rw [entrywiseModulus_apply]
        exact norm_nonneg _
      have hNW : ∀ u v, ‖(N * W) u v‖ ≤ (entrywiseModulus N * Z) u v := by
        intro u v
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [norm_mul, entrywiseModulus_apply]
        exact mul_le_mul_of_nonneg_left (hWZ l v) (norm_nonneg _)
      have hassoc : ((Dinv * N) ^ (j + 1) * Dinv) * X = Dinv * (N * W) := by
        simp only [W, pow_succ', Matrix.mul_assoc]
      have hrp : ρ * (ρ * ρ ^ j) = ρ ^ (j + 1 + 1) := by ring
      rw [hassoc, Matrix.mul_apply, Finset.sum_eq_single a]
      · calc ‖Dinv a a * (N * W) a b‖
            ≤ ρ * (entrywiseModulus N * Z) a b :=
              (norm_mul _ _).trans_le (mul_le_mul (hDinv a) (hNW a b) (norm_nonneg _) hρ)
          _ = (ρ * (ρ * ρ ^ j)) * ((entrywiseModulus N) ^ (j + 1) * Y) a b := by
              simp only [Z, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
              rw [← Matrix.mul_assoc, ← pow_succ', pow_succ', mul_assoc, mul_assoc, mul_assoc]
          _ = ρ ^ (j + 1 + 1) * ((entrywiseModulus N) ^ (j + 1) * Y) a b := by
              rw [hrp]
      · intro l _ hla
        simp [hDinv_off a l (Ne.symm hla)]
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))
  intro L
  induction L with
  | nil =>
    intro a b
    by_cases hab : a = b <;> simp [wordTerm, Matrix.one_apply, hab]
  | cons j js ih =>
    intro a b
    simp only [wordTerm, List.sum_cons, List.length_cons]
    have hY0 : ∀ u v, 0 ≤ (ρ ^ (js.sum + js.length) • (entrywiseModulus N) ^ js.sum) u v :=
      fun u v ↦ mul_nonneg (pow_nonneg hρ _) (entrywiseModulus_pow_nonneg N js.sum u v)
    have hexp : j + 1 + (js.sum + js.length) = j + js.sum + (js.length + 1) := by omega
    have hpow_r : ρ ^ (j + 1) * ρ ^ (js.sum + js.length) =
        ρ ^ (j + js.sum + (js.length + 1)) := by
      rw [← pow_add, hexp]
    calc ‖(((Dinv * N) ^ j * Dinv) * wordTerm Dinv N js) a b‖
        ≤ ρ ^ (j + 1) *
            ((entrywiseModulus N) ^ j *
              (ρ ^ (js.sum + js.length) • (entrywiseModulus N) ^ js.sum)) a b :=
          hstep j _ _ hY0 (ih) a b
      _ = (ρ ^ (j + 1) * ρ ^ (js.sum + js.length)) *
            ((entrywiseModulus N) ^ (j + js.sum)) a b := by
          rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← pow_add]
          ring
      _ = ρ ^ (j + js.sum + (js.length + 1)) *
            ((entrywiseModulus N) ^ (j + js.sum)) a b := by
          rw [hpow_r]

/-- **Proposition 4.1** (`\label{bound-g3}`, eq. `(4.11)`): for an $n \times n$ upper-triangular
complex matrix $T$ with strictly upper triangular part $N$, $d < \delta < r$, $t \in \mathbb{R}$,
and $k \ge 1$,
$$\|((z_0 + r e^{i t}) I - T)^{-k}\|_F \le c \, \|(I - |N|)^{-1}\|_F.$$ -/
theorem frobenius_norm_resolvent_pow_le {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) {r δ : ℝ} (hδ : spectralSpread T < δ) (hr : δ < r)
    (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    open scoped Matrix.Norms.Frobenius in
    ‖((contourCenter T + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) •
        (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ ^ k‖ ≤
      resolventPowBoundConst n k r δ *
        ‖(1 - entrywiseModulus (strictlyUpperPart T))⁻¹‖ := by
  open scoped Matrix.Norms.Frobenius in
  let z₀ := contourCenter T
  let z := z₀ + (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let N := strictlyUpperPart T
  let absN := entrywiseModulus N
  have hd_nonneg : 0 ≤ spectralSpread T := spectralSpread_nonneg T
  have hr_pos : 0 < r := hd_nonneg.trans_lt (hδ.trans hr)
  have hrd_pos : 0 < r - δ := sub_pos.mpr hr
  let ρ : ℝ := (r - δ)⁻¹
  have hρ_nonneg : 0 ≤ ρ := inv_nonneg.mpr hrd_pos.le
  have hz_diag_lb : ∀ i : Fin n, r - δ ≤ ‖z - T i i‖ := by
    intro i
    have hzr : ‖z - z₀‖ = r := by
      simp [z, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr_pos]
    have htri : ‖z - z₀‖ ≤ ‖z - T i i‖ + ‖T i i - z₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - T i i) (T i i - z₀)
    have hdiag : ‖T i i - z₀‖ ≤ δ :=
      (norm_diag_sub_contourCenter_le_spectralSpread T i).trans hδ.le
    linarith
  have hz_ne : ∀ i : Fin n, T i i ≠ z := by
    intro i h
    have := hz_diag_lb i
    rw [h] at this
    simp at this
    linarith
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ (z - T i i)⁻¹
  have hDinv_bound : ∀ i : Fin n, ‖Dinv i i‖ ≤ ρ := by
    intro i
    simp only [Dinv, Matrix.diagonal_apply_eq, norm_inv]
    exact inv_anti₀ hrd_pos (hz_diag_lb i)
  have hDinv_off : ∀ i j : Fin n, i ≠ j → Dinv i j = 0 := fun i j hij ↦
    Matrix.diagonal_apply_ne _ hij
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  have habsN_su : IsStrictlyUpper absN :=
    isStrictlyUpper_entrywiseModulus (isStrictlyUpper_strictlyUpperPart T)
  have hinv_absN : (1 - absN)⁻¹ = ∑ s ∈ Finset.range n, absN ^ s :=
    one_sub_inv_eq_sum_of_isStrictlyUpper habsN_su
  have hentry_le : ∀ a b : Fin n,
      ‖((z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ ^ (m + 1)) a b‖ ≤
        resolventPowBoundConst n (m + 1) r δ * ((1 - absN)⁻¹) a b := by
    intro a b
    rw [resolvent_eq_sum_diagonal_strictlyUpper hT hz_ne, Finset.sum_mul,
      sum_wordLists_map_wordTerm Dinv N (m + 1), hinv_absN, Matrix.sum_apply, Finset.mul_sum]
    have hlist_entry : ∀ ws : List (Matrix (Fin n) (Fin n) ℂ),
        ws.sum a b = (ws.map fun W ↦ W a b).sum := by
      intro ws
      induction ws with
      | nil => simp
      | cons W ws ihws => simp [ihws]
    rw [hlist_entry, List.map_map]
    have hnorm_sum : ‖((wordLists n (m + 1)).map fun L ↦ wordTerm Dinv N L a b).sum‖ ≤
        ((wordLists n (m + 1)).map fun L ↦ ‖wordTerm Dinv N L a b‖).sum := by
      induction wordLists n (m + 1) with
      | nil => simp
      | cons L Ls ihLs =>
        simp only [List.map_cons, List.sum_cons]
        exact (norm_add_le _ _).trans (add_le_add_right ihLs ‖wordTerm Dinv N L a b‖)
    have hword_le : ((wordLists n (m + 1)).map fun L ↦ ‖wordTerm Dinv N L a b‖).sum ≤
        ((wordLists n (m + 1)).map fun L ↦
          ρ ^ (L.sum + (m + 1)) * (absN ^ L.sum) a b).sum := by
      refine List.sum_le_sum fun L hL ↦ ?_
      have hlen := wordLists_length (m + 1) L hL
      simpa [hlen] using norm_wordTerm_apply_le hρ_nonneg hDinv_bound hDinv_off L a b
    have hgroup : ((wordLists n (m + 1)).map fun L ↦
          ρ ^ (L.sum + (m + 1)) * (absN ^ L.sum) a b).sum =
        ∑ s ∈ Finset.range n,
          (((wordLists n (m + 1)).filter fun L ↦ decide (L.sum = s)).length : ℝ) *
            (ρ ^ (s + (m + 1)) * (absN ^ s) a b) := by
      have hzero_ge : ∀ L ∈ wordLists n (m + 1), n ≤ L.sum →
          ρ ^ (L.sum + (m + 1)) * (absN ^ L.sum) a b = 0 := by
        intro L _ hLn
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hLn
        have hzero_mat : absN ^ (n + d) = 0 := by
          rw [pow_add, isStrictlyUpper_pow_eq_zero habsN_su, zero_mul]
        rw [hd, hzero_mat]
        simp
      have hpart : ∀ (Ls : List (List ℕ)),
          (∀ L ∈ Ls, n ≤ L.sum → ρ ^ (L.sum + (m + 1)) * (absN ^ L.sum) a b = 0) →
          (Ls.map fun L ↦ ρ ^ (L.sum + (m + 1)) * (absN ^ L.sum) a b).sum =
            ∑ s ∈ Finset.range n,
              ((Ls.filter fun L ↦ decide (L.sum = s)).length : ℝ) *
                (ρ ^ (s + (m + 1)) * (absN ^ s) a b) := by
        intro Ls
        induction Ls with
        | nil => simp
        | cons L Ls ihLs =>
          intro hzero
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          rw [ihLs fun L' hL' ↦ hzero L' (List.mem_cons_of_mem _ hL')]
          by_cases hLn : L.sum < n
          · have hmem : L.sum ∈ Finset.range n := Finset.mem_range.mpr hLn
            conv_lhs => rw [← Finset.add_sum_erase _ _ hmem]
            conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
            simp only [decide_true, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]
            rw [← add_assoc]
            congr 1
            · ring
            · refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hne : L.sum ≠ s := (Finset.ne_of_mem_erase hs).symm
              simp [hne]
          · have hge : n ≤ L.sum := not_lt.mp hLn
            rw [hzero L (List.mem_cons_self ..) hge, zero_add]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hsn : s < n := Finset.mem_range.mp hs
            have hne : L.sum ≠ s := by omega
            simp [hne]
      exact hpart (wordLists n (m + 1)) hzero_ge
    refine (hnorm_sum.trans (hword_le.trans (le_of_eq hgroup))).trans ?_
    refine Finset.sum_le_sum fun s hs ↦ ?_
    have hcount : (((wordLists n (m + 1)).filter fun L ↦ decide (L.sum = s)).length : ℝ) ≤
        ((m + 1 + s - 1).choose s : ℝ) := by
      have h1 := wordLists_filter_sum_length_le n m s
      rw [numCompositions_eq_choose] at h1
      have hidx : m + s = m + 1 + s - 1 := by omega
      rw [hidx] at h1
      exact_mod_cast h1
    have hpow_eq : ρ ^ (s + (m + 1)) = (r - δ) ^ (-((m + 1 + s : ℕ) : ℤ)) := by
      simp only [ρ, zpow_neg, zpow_natCast, inv_pow]
      ring_nf
    have hcoeff_le : (((wordLists n (m + 1)).filter fun L ↦ decide (L.sum = s)).length : ℝ) *
        ρ ^ (s + (m + 1)) ≤ resolventPowBoundConst n (m + 1) r δ := by
      calc (((wordLists n (m + 1)).filter fun L ↦ decide (L.sum = s)).length : ℝ) *
              ρ ^ (s + (m + 1))
          ≤ ((m + 1 + s - 1).choose s : ℝ) * (r - δ) ^ (-((m + 1 + s : ℕ) : ℤ)) := by
            rw [hpow_eq]
            exact mul_le_mul_of_nonneg_right hcount (by positivity)
        _ ≤ resolventPowBoundConst n (m + 1) r δ := le_resolventPowBoundConst hs hr
    calc (((wordLists n (m + 1)).filter fun L ↦ decide (L.sum = s)).length : ℝ) *
          (ρ ^ (s + (m + 1)) * (absN ^ s) a b)
        = ((((wordLists n (m + 1)).filter fun L ↦ decide (L.sum = s)).length : ℝ) *
            ρ ^ (s + (m + 1))) * (absN ^ s) a b := by ring
      _ ≤ resolventPowBoundConst n (m + 1) r δ * (absN ^ s) a b :=
          mul_le_mul_of_nonneg_right hcoeff_le (entrywiseModulus_pow_nonneg N s a b)
  let c : ℝ := resolventPowBoundConst n (m + 1) r δ
  have hc_nonneg : 0 ≤ c := resolventPowBoundConst_nonneg n (m + 1) r δ
  let Rpow : Matrix (Fin n) (Fin n) ℂ := (z • (1 : Matrix (Fin n) (Fin n) ℂ) - T)⁻¹ ^ (m + 1)
  let Iabs : Matrix (Fin n) (Fin n) ℝ := ((1 : Matrix (Fin n) (Fin n) ℝ) - absN)⁻¹
  have hIabs_sq : ‖Iabs‖ ^ 2 = ∑ a, ∑ b, (Iabs a b) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsq : ‖Rpow‖ ^ 2 ≤ (c * ‖Iabs‖) ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq Rpow, mul_pow, hIabs_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hentry_le a b) 2
  have hnonneg_rhs : 0 ≤ c * ‖Iabs‖ := mul_nonneg hc_nonneg (norm_nonneg _)
  have hRpow : ‖Rpow‖ ≤ c * ‖Iabs‖ := (sq_le_sq₀ (norm_nonneg Rpow) hnonneg_rhs).mp hsq
  dsimp only [Rpow, c, Iabs, z, z₀, N, absN] at hRpow
  rwa [Nat.add_comm 1 m, add_comm _ (contourCenter T)]

private lemma norm_second_deriv_decomp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c₁ c₂ c₃ : ℂ) (g₃ g₃' g₃'' : E) {r γ γ₁ γ₂ γ₃ : ℝ}
    (hγ₁ : ‖g₃‖ ≤ γ₁ * γ) (hγ₂ : ‖g₃'‖ ≤ r * γ₂ * γ)
    (hγ₃ : ‖g₃''‖ ≤ r * (γ₂ + 2 * r * γ₃) * γ) :
    ‖c₁ • g₃ + ((2 : ℂ) * c₂) • g₃' + c₃ • g₃''‖ ≤
      (‖c₁‖ * γ₁ + 2 * r * ‖c₂‖ * γ₂ + r * ‖c₃‖ * (γ₂ + 2 * r * γ₃)) * γ := by
  have h2 : ‖(2 : ℂ) * c₂‖ = 2 * ‖c₂‖ := by
    rw [Complex.norm_mul]
    norm_num
  calc ‖c₁ • g₃ + ((2 : ℂ) * c₂) • g₃' + c₃ • g₃''‖
      ≤ ‖c₁ • g₃ + ((2 : ℂ) * c₂) • g₃'‖ + ‖c₃ • g₃''‖ := norm_add_le _ _
    _ ≤ (‖c₁ • g₃‖ + ‖((2 : ℂ) * c₂) • g₃'‖) + ‖c₃ • g₃''‖ :=
        add_le_add_left (norm_add_le _ _) ‖c₃ • g₃''‖
    _ = ‖c₁‖ * ‖g₃‖ + ‖(2 : ℂ) * c₂‖ * ‖g₃'‖ + ‖c₃‖ * ‖g₃''‖ := by
        rw [norm_smul, norm_smul, norm_smul]
    _ ≤ ‖c₁‖ * (γ₁ * γ) + (2 * ‖c₂‖) * (r * γ₂ * γ) +
        ‖c₃‖ * (r * (γ₂ + 2 * r * γ₃) * γ) := by
        rw [h2]
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left hγ₁ (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_left hγ₂ (by positivity)
        · exact mul_le_mul_of_nonneg_left hγ₃ (norm_nonneg _)
    _ = (‖c₁‖ * γ₁ + 2 * r * ‖c₂‖ * γ₂ + r * ‖c₃‖ * (γ₂ + 2 * r * γ₃)) * γ := by ring

/-- Second-derivative Frobenius-norm bound (`\label{bound-der-2}`, repaired eq. `(4.10)`):
$$\|g''(r, t)\|_F \le \Big(|g''_1(t) g_2(t) + 2 g'_1(t) g'_2(t) + g_1(t) g''_2(t)| \gamma_1 +
2 r |g'_1(t) g_2(t) + g_1(t) g'_2(t)| \gamma_2 +
r |g_1(t) g_2(t)| (\gamma_2 + 2 r \gamma_3)\Big) \gamma.$$ -/
theorem frobenius_norm_cauchyIntegrandDeriv2_le {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : T.IsUpperTriangular) (α β : ℝ) {r δ : ℝ} (hδ : spectralSpread T < δ) (hr : δ < r)
    (t : ℝ) :
    open scoped Matrix.Norms.Frobenius in
    let z₀ := contourCenter T
    let γ := ‖(1 - entrywiseModulus (strictlyUpperPart T))⁻¹‖
    let γ₁ := resolventPowBoundConst n 1 r δ
    let γ₂ := resolventPowBoundConst n 2 r δ
    let γ₃ := resolventPowBoundConst n 3 r δ
    ‖cauchyIntegrandDeriv2 α β z₀ r T t‖ ≤
      (‖cauchyFactor1Deriv2 r t * cauchyFactor2 α β z₀ r t +
          2 * cauchyFactor1Deriv r t * cauchyFactor2Deriv α β z₀ r t +
          cauchyFactor1 r t * cauchyFactor2Deriv2 α β z₀ r t‖ * γ₁ +
        2 * r * ‖cauchyFactor1Deriv r t * cauchyFactor2 α β z₀ r t +
          cauchyFactor1 r t * cauchyFactor2Deriv α β z₀ r t‖ * γ₂ +
        r * ‖cauchyFactor1 r t * cauchyFactor2 α β z₀ r t‖ * (γ₂ + 2 * r * γ₃)) * γ := by
  open scoped Matrix.Norms.Frobenius in
  intro z₀ γ γ₁ γ₂ γ₃
  have hr_pos : 0 < r := (spectralSpread_nonneg T).trans_lt (hδ.trans hr)
  have h1_norm : ‖cauchyFactor1 r t‖ = r := by
    simp [cauchyFactor1_def, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr_pos]
  have h1'_norm : ‖cauchyFactor1Deriv r t‖ = r := by
    simp [cauchyFactor1Deriv_def, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr_pos]
  have hg3_1 : ‖cauchyFactor3 z₀ r T t‖ ≤ γ₁ * γ := by
    rw [cauchyFactor3_def, cauchyFactor1_def]
    simpa only [pow_one] using frobenius_norm_resolvent_pow_le hT hδ hr t (k := 1) le_rfl
  have hg3_2 : ‖cauchyFactor3 z₀ r T t ^ 2‖ ≤ γ₂ * γ := by
    rw [cauchyFactor3_def, cauchyFactor1_def]
    exact frobenius_norm_resolvent_pow_le hT hδ hr t (k := 2) (by omega)
  have hg3_3 : ‖cauchyFactor3 z₀ r T t ^ 3‖ ≤ γ₃ * γ := by
    rw [cauchyFactor3_def, cauchyFactor1_def]
    exact frobenius_norm_resolvent_pow_le hT hδ hr t (k := 3) (by omega)
  clear_value z₀ γ γ₁ γ₂ γ₃
  have hg3'_norm : ‖cauchyFactor3Deriv z₀ r T t‖ ≤ r * γ₂ * γ := by
    rw [cauchyFactor3Deriv_def, norm_smul, norm_neg, h1'_norm]
    calc r * ‖cauchyFactor3 z₀ r T t ^ 2‖
        ≤ r * (γ₂ * γ) := mul_le_mul_of_nonneg_left hg3_2 hr_pos.le
      _ = r * γ₂ * γ := by ring
  have h2_norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h1'_sq : ‖(2 : ℂ) * cauchyFactor1Deriv r t ^ 2‖ = 2 * r ^ 2 := by
    rw [Complex.norm_mul, h2_norm, Complex.norm_pow, h1'_norm]
  have hg3''_norm : ‖cauchyFactor3Deriv2 z₀ r T t‖ ≤ r * (γ₂ + 2 * r * γ₃) * γ := by
    rw [cauchyFactor3Deriv2_def]
    calc ‖cauchyFactor1 r t • cauchyFactor3 z₀ r T t ^ 2 +
          ((2 : ℂ) * cauchyFactor1Deriv r t ^ 2) • cauchyFactor3 z₀ r T t ^ 3‖
        ≤ ‖cauchyFactor1 r t • cauchyFactor3 z₀ r T t ^ 2‖ +
          ‖((2 : ℂ) * cauchyFactor1Deriv r t ^ 2) • cauchyFactor3 z₀ r T t ^ 3‖ := norm_add_le _ _
      _ = ‖cauchyFactor1 r t‖ * ‖cauchyFactor3 z₀ r T t ^ 2‖ +
          ‖(2 : ℂ) * cauchyFactor1Deriv r t ^ 2‖ * ‖cauchyFactor3 z₀ r T t ^ 3‖ := by
          rw [norm_smul, norm_smul]
      _ = r * ‖cauchyFactor3 z₀ r T t ^ 2‖ +
          (2 * r ^ 2) * ‖cauchyFactor3 z₀ r T t ^ 3‖ := by
          rw [h1_norm, h1'_sq]
      _ ≤ r * (γ₂ * γ) + (2 * r ^ 2) * (γ₃ * γ) :=
          add_le_add (mul_le_mul_of_nonneg_left hg3_2 hr_pos.le)
            (mul_le_mul_of_nonneg_left hg3_3 (by positivity))
      _ = r * (γ₂ + 2 * r * γ₃) * γ := by ring
  rw [cauchyIntegrandDeriv2_def]
  exact norm_second_deriv_decomp_le _ _ _ _ _ _ hg3_1 hg3'_norm hg3''_norm

end Proposition41AndDerivativeBound

end Papers.arxiv_2310_01896
