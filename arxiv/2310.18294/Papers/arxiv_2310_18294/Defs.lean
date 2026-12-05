module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan EF Díaz, Ana
   Foulquié Moreno, Manuel Mañas, "Hypergeometric Expressions for Type I Jacobi-Pi\~neiro
   Orthogonal Polynomials with Arbitrary Number of Weights", arXiv:2310.18294,
   https://arxiv.org/abs/2310.18294, DOI: https://doi.org/10.1090/bproc/225. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multiple Orthogonal Polynomial Definitions and AT-System Parameters

Foundational definitions for continuous multiple orthogonal polynomials of types I and II,
multi-index norm and coordinate-omission operations, AT-system parameter conditions, and the
polynomial carrier for terminating generalized hypergeometric series, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2310_18294.multiIndexNorm`: total degree `|n| = ∑ i, n i` of a multi-index
  `n : Fin p → ℕ`, with monotonicity and positivity lemmas (`le_multiIndexNorm`,
  `multiIndexNorm_pos_of_forall_pos`, `two_le_multiIndexNorm_of_two_le`).
* `Papers.arxiv_2310_18294.removeIndex`, `Papers.arxiv_2310_18294.removeEntry`,
  `Papers.arxiv_2310_18294.onesVec`: order-preserving coordinate-omission embedding
  `Fin (p - 1) ↪ Fin p`, entry removal `v^{(i)}`, product/sum reindexing over
  `Finset.univ.erase i`, and the all-ones vector `e_p`.
* `Papers.arxiv_2310_18294.IsTypeIIOrthogonal`, `Papers.arxiv_2310_18294.IsTypeIOrthogonal`:
  continuous multiple orthogonality predicates for type II monic polynomials and type I polynomial
  tuples.
* `Papers.arxiv_2310_18294.IsATParams`: AT-system parameter condition `α_i > -1` and
  `α_i - α_j ∉ ℤ` for `i ≠ j`, with Pochhammer non-vanishing lemmas and concrete positive and
  negative witnesses.
* `Papers.arxiv_2310_18294.terminatingGeneralizedPoly`: polynomial in `K[X]` whose `l`-th
  coefficient (`l ≤ m`) is `Hypergeometric.generalizedCoeff (Fin.cons (-m) a) b 1 l`, evaluating at
  every `x : K` to both `Hypergeometric.terminatingGeneralized` and `Hypergeometric.generalized`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.18294`):

* `\label{ortogonalidadTipoIIContinua}`: `Papers.arxiv_2310_18294.IsTypeIIOrthogonal`.
* `\label{ortogonalidadTipoIContinua}`: `Papers.arxiv_2310_18294.IsTypeIOrthogonal`.
* Multi-index norm and coordinate-removal notation (Section 1, including Remark at lines 439–452):
  `Papers.arxiv_2310_18294.multiIndexNorm`, `Papers.arxiv_2310_18294.removeIndex`,
  `Papers.arxiv_2310_18294.removeEntry`, `Papers.arxiv_2310_18294.onesVec`.
* `\label{GeneralizedHypergeometricFuntions}`:
  `Papers.arxiv_2310_18294.terminatingGeneralizedPoly` (on top of `Hypergeometric.generalized`).
* AT-system parameter conditions:
  `Papers.arxiv_2310_18294.IsATParams`.

## Formalization Notes

None. For type I multiple orthogonal polynomials, the degree bound `deg A_n^{(i)} ≤ n_i - 1` is
formalized via `(A i).degree < (n i : WithBot ℕ)`, which avoids truncated-subtraction artifacts at
`n i = 0` by enforcing `A i = 0` when `n i = 0` and `(A i).natDegree ≤ n i - 1` when `1 ≤ n i`.
-/

public section

namespace Papers.arxiv_2310_18294

open Finset MeasureTheory Polynomial

/-! ### Multi-index norm and coordinate-removal notation -/

/-- The norm (coordinate sum) `∑ i, n i` of a multi-index `n : Fin p → ℕ`. -/
def multiIndexNorm {p : ℕ} (n : Fin p → ℕ) : ℕ :=
  ∑ i : Fin p, n i

/-- Definitional expansion of `multiIndexNorm`. -/
theorem multiIndexNorm_def {p : ℕ} (n : Fin p → ℕ) :
    multiIndexNorm n = ∑ i : Fin p, n i := by
  rfl

/-- Every coordinate `n i` is bounded above by the multi-index norm `multiIndexNorm n`. -/
theorem le_multiIndexNorm {p : ℕ} (n : Fin p → ℕ) (i : Fin p) :
    n i ≤ multiIndexNorm n := by
  rw [multiIndexNorm_def]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- If every entry of `n : Fin p → ℕ` is positive, then `p ≤ multiIndexNorm n`. -/
theorem card_le_multiIndexNorm_of_forall_pos {p : ℕ} {n : Fin p → ℕ}
    (hn : ∀ i : Fin p, 0 < n i) :
    p ≤ multiIndexNorm n := by
  rw [multiIndexNorm_def]
  calc
    p = ∑ _i : Fin p, 1 := by simp
    _ ≤ ∑ i : Fin p, n i := Finset.sum_le_sum fun i _ ↦ hn i

/-- For `0 < p`, a multi-index with all positive entries has positive norm. -/
theorem multiIndexNorm_pos_of_forall_pos {p : ℕ} (hp : 0 < p) {n : Fin p → ℕ}
    (hn : ∀ i : Fin p, 0 < n i) :
    0 < multiIndexNorm n :=
  lt_of_lt_of_le hp (card_le_multiIndexNorm_of_forall_pos hn)

/-- For `2 ≤ p`, a multi-index with all positive entries has norm at least `2`. -/
theorem two_le_multiIndexNorm_of_two_le {p : ℕ} (hp : 2 ≤ p) {n : Fin p → ℕ}
    (hn : ∀ i : Fin p, 0 < n i) :
    2 ≤ multiIndexNorm n :=
  le_trans hp (card_le_multiIndexNorm_of_forall_pos hn)

/-- The order-preserving embedding `Fin (p - 1) ↪ Fin p` that skips the index `i`. -/
def removeIndex {p : ℕ} (i : Fin p) : Fin (p - 1) ↪ Fin p where
  toFun j := if h : (j : ℕ) < (i : ℕ) then ⟨j, Nat.lt_trans h i.isLt⟩ else ⟨j + 1, by omega⟩
  inj' j₁ j₂ h := by
    simp only at h
    split_ifs at h with h₁ h₂
    · exact Fin.ext (by simpa using congrArg Fin.val h)
    · exfalso
      have hv : (j₁ : ℕ) = (j₂ : ℕ) + 1 := by simpa using congrArg Fin.val h
      omega
    · exfalso
      have hv : (j₁ : ℕ) + 1 = (j₂ : ℕ) := by simpa using congrArg Fin.val h
      omega
    · have hv : (j₁ : ℕ) + 1 = (j₂ : ℕ) + 1 := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)

/-- Explicit value of `(removeIndex i j : ℕ)`. -/
theorem removeIndex_val {p : ℕ} (i : Fin p) (j : Fin (p - 1)) :
    (removeIndex i j : ℕ) = if (j : ℕ) < (i : ℕ) then (j : ℕ) else (j : ℕ) + 1 := by
  change (Fin.val (if h : (j : ℕ) < (i : ℕ) then (⟨j, Nat.lt_trans h i.isLt⟩ : Fin p)
    else ⟨j + 1, by omega⟩)) = _
  split_ifs <;> rfl

/-- The embedding `removeIndex i` never takes the skipped value `i`. -/
theorem removeIndex_ne {p : ℕ} (i : Fin p) (j : Fin (p - 1)) :
    removeIndex i j ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [removeIndex_val] at hv
  split_ifs at hv <;> omega

/-- An index `k : Fin p` lies in the range of `removeIndex i` if and only if `k ≠ i`. -/
theorem mem_range_removeIndex_iff {p : ℕ} (i k : Fin p) :
    (∃ j, removeIndex i j = k) ↔ k ≠ i := by
  constructor
  · rintro ⟨j, rfl⟩
    exact removeIndex_ne i j
  · intro hki
    by_cases hlt : (k : ℕ) < (i : ℕ)
    · refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
      rw [removeIndex_val]
      simp [hlt]
    · have hgt : (i : ℕ) < (k : ℕ) := by
        have hne : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hki (Fin.ext h)
        omega
      refine ⟨⟨(k : ℕ) - 1, by omega⟩, Fin.ext ?_⟩
      rw [removeIndex_val]
      have hnot : ¬ ((k : ℕ) - 1 < (i : ℕ)) := by omega
      simp [hnot]
      omega

/-- The image of `Finset.univ` under `removeIndex i` is `Finset.univ.erase i`. -/
theorem map_univ_removeIndex {p : ℕ} (i : Fin p) :
    Finset.univ.map (removeIndex i) = Finset.univ.erase i := by
  ext k
  simp [mem_range_removeIndex_iff]

/-- Reindexing a finite product along `removeIndex i` removes the `i`-th factor. -/
@[simp]
theorem prod_removeIndex {M : Type*} [CommMonoid M] {p : ℕ} (i : Fin p) (g : Fin p → M) :
    ∏ j : Fin (p - 1), g (removeIndex i j) = ∏ k ∈ Finset.univ.erase i, g k := by
  rw [← map_univ_removeIndex, Finset.prod_map]

/-- Reindexing a finite sum along `removeIndex i` removes the `i`-th summand. -/
@[simp]
theorem sum_removeIndex {M : Type*} [AddCommMonoid M] {p : ℕ} (i : Fin p) (g : Fin p → M) :
    ∑ j : Fin (p - 1), g (removeIndex i j) = ∑ k ∈ Finset.univ.erase i, g k := by
  rw [← map_univ_removeIndex, Finset.sum_map]

/-- Remove the `i`-th coordinate from a vector `v : Fin p → α`. -/
def removeEntry {α : Type*} {p : ℕ} (v : Fin p → α) (i : Fin p) : Fin (p - 1) → α :=
  v ∘ removeIndex i

/-- Definitional expansion of `removeEntry`. -/
theorem removeEntry_def {α : Type*} {p : ℕ} (v : Fin p → α) (i : Fin p) :
    removeEntry v i = v ∘ removeIndex i := by
  rfl

/-- Pointwise evaluation of `removeEntry`. -/
@[simp, grind =]
theorem removeEntry_apply {α : Type*} {p : ℕ} (v : Fin p → α) (i : Fin p) (j : Fin (p - 1)) :
    removeEntry v i j = v (removeIndex i j) := by
  rfl

/-- Product of the entries of `removeEntry v i`. -/
theorem prod_removeEntry {M : Type*} [CommMonoid M] {p : ℕ} (v : Fin p → M) (i : Fin p) :
    ∏ j : Fin (p - 1), removeEntry v i j = ∏ k ∈ Finset.univ.erase i, v k := by
  simp

/-- Sum of the entries of `removeEntry v i`. -/
theorem sum_removeEntry {M : Type*} [AddCommMonoid M] {p : ℕ} (v : Fin p → M) (i : Fin p) :
    ∑ j : Fin (p - 1), removeEntry v i j = ∑ k ∈ Finset.univ.erase i, v k := by
  simp

/-- Removing entry `i` reduces `multiIndexNorm n` by `n i`. -/
theorem multiIndexNorm_removeEntry_add {p : ℕ} (n : Fin p → ℕ) (i : Fin p) :
    multiIndexNorm (removeEntry n i) + n i = multiIndexNorm n := by
  rw [multiIndexNorm_def, multiIndexNorm_def, sum_removeEntry]
  exact Finset.sum_erase_add Finset.univ n (Finset.mem_univ i)

/-- The constant all-ones vector `Fin p → R`. -/
def onesVec (p : ℕ) {R : Type*} [One R] : Fin p → R :=
  fun _ ↦ 1

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (p : ℕ) {R : Type*} [One R] :
    (onesVec p : Fin p → R) = fun _ ↦ 1 := by
  rfl

/-- Every coordinate of `onesVec p` equals `1`. -/
@[simp, grind =]
theorem onesVec_apply (p : ℕ) {R : Type*} [One R] (i : Fin p) :
    (onesVec p : Fin p → R) i = 1 := by
  rfl

/-! ### Continuous Type II and Type I Multiple Orthogonal Polynomials -/

/-- A polynomial `B : Polynomial ℝ` is a continuous type II multiple orthogonal polynomial for
weight functions `w : Fin p → ℝ → ℝ`, measure `μ`, domain `Δ`, and multi-index `n` when `B` is
monic of degree at most `multiIndexNorm n` and satisfies the simultaneous orthogonality relations
`∫ x in Δ, x ^ j * B.eval x * w i x ∂μ = 0` for every `i : Fin p` and `j < n i` (with each
integrand integrable on `Δ` with respect to `μ`). -/
def IsTypeIIOrthogonal {p : ℕ} (w : Fin p → ℝ → ℝ) (μ : Measure ℝ) (Δ : Set ℝ)
    (n : Fin p → ℕ) (B : Polynomial ℝ) : Prop :=
  B.Monic ∧
  B.natDegree ≤ multiIndexNorm n ∧
  (∀ i : Fin p, ∀ j < n i, IntegrableOn (fun x ↦ x ^ j * B.eval x * w i x) Δ μ) ∧
  (∀ i : Fin p, ∀ j < n i, ∫ x in Δ, x ^ j * B.eval x * w i x ∂μ = 0)

/-- Characterization of `IsTypeIIOrthogonal` by its defining clauses. -/
@[simp, grind =]
theorem isTypeIIOrthogonal_iff {p : ℕ} {w : Fin p → ℝ → ℝ} {μ : Measure ℝ} {Δ : Set ℝ}
    {n : Fin p → ℕ} {B : Polynomial ℝ} :
    IsTypeIIOrthogonal w μ Δ n B ↔
      B.Monic ∧
      B.natDegree ≤ multiIndexNorm n ∧
      (∀ i : Fin p, ∀ j < n i, IntegrableOn (fun x ↦ x ^ j * B.eval x * w i x) Δ μ) ∧
      (∀ i : Fin p, ∀ j < n i, ∫ x in Δ, x ^ j * B.eval x * w i x ∂μ = 0) :=
  Iff.rfl

/-- A tuple `A : Fin p → Polynomial ℝ` is a continuous type I multiple orthogonal polynomial
vector for weight functions `w : Fin p → ℝ → ℝ`, measure `μ`, domain `Δ`, and multi-index `n`
when `(A i).degree < (n i : WithBot ℕ)` for each `i`, every integrand
`x ^ j * (A i).eval x * w i x` (`j < multiIndexNorm n`) is integrable on `Δ` with respect to `μ`,
and `∑ i, ∫ x in Δ, x ^ j * (A i).eval x * w i x ∂μ` equals `0` for `j + 1 < multiIndexNorm n`
and `1` for `j + 1 = multiIndexNorm n`. -/
def IsTypeIOrthogonal {p : ℕ} (w : Fin p → ℝ → ℝ) (μ : Measure ℝ) (Δ : Set ℝ)
    (n : Fin p → ℕ) (A : Fin p → Polynomial ℝ) : Prop :=
  (∀ i : Fin p, (A i).degree < (n i : WithBot ℕ)) ∧
  (∀ i : Fin p, ∀ j < multiIndexNorm n,
    IntegrableOn (fun x ↦ x ^ j * (A i).eval x * w i x) Δ μ) ∧
  (∀ j < multiIndexNorm n,
    ∑ i : Fin p, ∫ x in Δ, x ^ j * (A i).eval x * w i x ∂μ =
      if j + 1 = multiIndexNorm n then 1 else 0)

/-- Characterization of `IsTypeIOrthogonal` by its defining clauses. -/
@[simp, grind =]
theorem isTypeIOrthogonal_iff {p : ℕ} {w : Fin p → ℝ → ℝ} {μ : Measure ℝ} {Δ : Set ℝ}
    {n : Fin p → ℕ} {A : Fin p → Polynomial ℝ} :
    IsTypeIOrthogonal w μ Δ n A ↔
      (∀ i : Fin p, (A i).degree < (n i : WithBot ℕ)) ∧
      (∀ i : Fin p, ∀ j < multiIndexNorm n,
        IntegrableOn (fun x ↦ x ^ j * (A i).eval x * w i x) Δ μ) ∧
      (∀ j < multiIndexNorm n,
        ∑ i : Fin p, ∫ x in Δ, x ^ j * (A i).eval x * w i x ∂μ =
          if j + 1 = multiIndexNorm n then 1 else 0) :=
  Iff.rfl

/-- If `A` is type I multiple orthogonal for multi-index `n` and `n i = 0`, then `A i = 0`. -/
theorem IsTypeIOrthogonal.eq_zero_of_index_eq_zero {p : ℕ} {w : Fin p → ℝ → ℝ} {μ : Measure ℝ}
    {Δ : Set ℝ} {n : Fin p → ℕ} {A : Fin p → Polynomial ℝ}
    (h : IsTypeIOrthogonal w μ Δ n A) {i : Fin p} (hi : n i = 0) :
    A i = 0 := by
  have hdeg := h.1 i
  rw [hi, Nat.cast_zero] at hdeg
  by_contra hne
  rw [Polynomial.degree_eq_natDegree hne] at hdeg
  exact not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le _)) hdeg

/-- If `A` is type I multiple orthogonal for multi-index `n` and `1 ≤ n i`, then
`(A i).natDegree ≤ n i - 1`. -/
theorem IsTypeIOrthogonal.natDegree_le_sub_one {p : ℕ} {w : Fin p → ℝ → ℝ} {μ : Measure ℝ}
    {Δ : Set ℝ} {n : Fin p → ℕ} {A : Fin p → Polynomial ℝ}
    (h : IsTypeIOrthogonal w μ Δ n A) {i : Fin p} (hi : 1 ≤ n i) :
    (A i).natDegree ≤ n i - 1 := by
  by_cases hzero : A i = 0
  · simp [hzero]
  · have hdeg := h.1 i
    rw [Polynomial.degree_eq_natDegree hzero] at hdeg
    have hlt : (A i).natDegree < n i := Nat.cast_lt.mp hdeg
    omega

/-- For a multi-index with all positive entries, the `WithBot ℕ` degree bound in
`IsTypeIOrthogonal` is equivalent to `(A i).natDegree ≤ n i - 1`. -/
theorem isTypeIOrthogonal_iff_of_forall_pos {p : ℕ} {w : Fin p → ℝ → ℝ} {μ : Measure ℝ}
    {Δ : Set ℝ} {n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i) {A : Fin p → Polynomial ℝ} :
    IsTypeIOrthogonal w μ Δ n A ↔
      (∀ i : Fin p, (A i).natDegree ≤ n i - 1) ∧
      (∀ i : Fin p, ∀ j < multiIndexNorm n,
        IntegrableOn (fun x ↦ x ^ j * (A i).eval x * w i x) Δ μ) ∧
      (∀ j < multiIndexNorm n,
        ∑ i : Fin p, ∫ x in Δ, x ^ j * (A i).eval x * w i x ∂μ =
          if j + 1 = multiIndexNorm n then 1 else 0) := by
  rw [isTypeIOrthogonal_iff]
  refine and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  have hi : 1 ≤ n i := hn i
  constructor
  · intro hdeg
    by_cases hzero : A i = 0
    · simp [hzero]
    · rw [Polynomial.degree_eq_natDegree hzero] at hdeg
      have hlt : (A i).natDegree < n i := Nat.cast_lt.mp hdeg
      omega
  · intro hle
    by_cases hzero : A i = 0
    · rw [hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe (n i)
    · rw [Polynomial.degree_eq_natDegree hzero]
      exact Nat.cast_lt.mpr (by omega)

/-- Orthogonality vanishing clause extracted from `IsTypeIOrthogonal` for
`j + 1 < multiIndexNorm n`. -/
theorem IsTypeIOrthogonal.sum_integral_eq_zero {p : ℕ} {w : Fin p → ℝ → ℝ} {μ : Measure ℝ}
    {Δ : Set ℝ} {n : Fin p → ℕ} {A : Fin p → Polynomial ℝ}
    (h : IsTypeIOrthogonal w μ Δ n A) {j : ℕ} (hj : j + 1 < multiIndexNorm n) :
    ∑ i : Fin p, ∫ x in Δ, x ^ j * (A i).eval x * w i x ∂μ = 0 := by
  have hval := h.2.2 j (Nat.lt_of_succ_lt hj)
  rwa [ite_eq_right_iff.mpr fun heq ↦ absurd heq (Nat.ne_of_lt hj)] at hval

/-- Normalization clause extracted from `IsTypeIOrthogonal` at `j + 1 = multiIndexNorm n`. -/
theorem IsTypeIOrthogonal.sum_integral_eq_one {p : ℕ} {w : Fin p → ℝ → ℝ} {μ : Measure ℝ}
    {Δ : Set ℝ} {n : Fin p → ℕ} {A : Fin p → Polynomial ℝ}
    (h : IsTypeIOrthogonal w μ Δ n A) {j : ℕ} (hj : j + 1 = multiIndexNorm n) :
    ∑ i : Fin p, ∫ x in Δ, x ^ j * (A i).eval x * w i x ∂μ = 1 := by
  have hval := h.2.2 j (by omega)
  rwa [ite_eq_left_iff.mpr fun hne ↦ absurd hj hne] at hval

/-! ### AT-system parameter condition -/

/-- Parameter condition ensuring an AT system for Jacobi--Piñeiro and Laguerre of the first kind
weights: every `α i > -1` and pairwise differences `α i - α j` (`i ≠ j`) are non-integers. -/
def IsATParams {p : ℕ} (α : Fin p → ℝ) : Prop :=
  (∀ i : Fin p, -1 < α i) ∧
  (∀ i j : Fin p, i ≠ j → ∀ k : ℤ, α i - α j ≠ (k : ℝ))

/-- Characterization of `IsATParams` by its defining clauses. -/
@[simp, grind =]
theorem isATParams_iff {p : ℕ} {α : Fin p → ℝ} :
    IsATParams α ↔
      (∀ i : Fin p, -1 < α i) ∧
      (∀ i j : Fin p, i ≠ j → ∀ k : ℤ, α i - α j ≠ (k : ℝ)) :=
  Iff.rfl

/-- Every coordinate of an AT-system parameter vector satisfies `-1 < α i`. -/
theorem IsATParams.neg_one_lt {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α) (i : Fin p) :
    -1 < α i :=
  hα.1 i

/-- Distinct coordinates of an AT-system parameter vector have non-integer difference. -/
theorem IsATParams.sub_ne_intCast {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α)
    {i j : Fin p} (hij : i ≠ j) (k : ℤ) :
    α i - α j ≠ (k : ℝ) :=
  hα.2 i j hij k

/-- Every coordinate of an AT-system parameter vector satisfies `0 < α i + 1`. -/
theorem IsATParams.add_one_pos {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α) (i : Fin p) :
    0 < α i + 1 := by
  linarith [hα.neg_one_lt i]

/-- For distinct indices `i ≠ j` and any integer `k`, `α i - α j + k ≠ 0`. -/
theorem IsATParams.sub_add_int_ne_zero {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α)
    {i j : Fin p} (hij : i ≠ j) (k : ℤ) :
    α i - α j + (k : ℝ) ≠ 0 := by
  intro h
  apply hα.sub_ne_intCast hij (-k)
  push_cast
  linarith

/-- For distinct indices `i ≠ j` and any natural number `m`, `α i - α j + m ≠ 0`. -/
theorem IsATParams.sub_add_nat_ne_zero {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α)
    {i j : Fin p} (hij : i ≠ j) (m : ℕ) :
    α i - α j + (m : ℝ) ≠ 0 := by
  simpa using hα.sub_add_int_ne_zero hij (m : ℤ)

/-- For distinct indices `i ≠ j`, any integer shift `z`, and any `m : ℕ`, the ascending
Pochhammer symbol `(α i - α j + z)_m` is nonzero. -/
theorem IsATParams.ascPochhammer_sub_add_int_ne_zero {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α)
    {i j : Fin p} (hij : i ≠ j) (z : ℤ) (m : ℕ) :
    (ascPochhammer ℝ m).eval (α i - α j + (z : ℝ)) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, -, hk⟩
  apply hα.sub_ne_intCast hij (-(k : ℤ) - z)
  push_cast
  linarith

/-- For distinct indices `i ≠ j` and any `m : ℕ`, the ascending Pochhammer symbol
`(α i - α j)_m` is nonzero. -/
theorem IsATParams.ascPochhammer_sub_ne_zero {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α)
    {i j : Fin p} (hij : i ≠ j) (m : ℕ) :
    (ascPochhammer ℝ m).eval (α i - α j) ≠ 0 := by
  simpa using hα.ascPochhammer_sub_add_int_ne_zero hij 0 m

/-- For distinct indices `i ≠ j` and any `m : ℕ`, the ascending Pochhammer symbol
`(α i - α j + 1)_m` is nonzero. -/
theorem IsATParams.ascPochhammer_sub_add_one_ne_zero {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α)
    {i j : Fin p} (hij : i ≠ j) (m : ℕ) :
    (ascPochhammer ℝ m).eval (α i - α j + 1) ≠ 0 := by
  simpa using hα.ascPochhammer_sub_add_int_ne_zero hij 1 m

/-- Removing any coordinate preserves `IsATParams`. -/
theorem IsATParams.removeEntry {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α) (i : Fin p) :
    IsATParams (removeEntry α i) := by
  refine ⟨fun j ↦ hα.neg_one_lt (removeIndex i j), fun j₁ j₂ hj k ↦ ?_⟩
  exact hα.sub_ne_intCast ((removeIndex i).injective.ne hj) k

private lemma not_intCast_of_mul_three_eq {x : ℝ} {n : ℤ} (hx : 3 * x = (n : ℝ))
    (hndiv : ¬ (3 : ℤ) ∣ n) (k : ℤ) :
    x ≠ (k : ℝ) := by
  intro h
  apply hndiv
  refine ⟨k, ?_⟩
  have hcast : ((n : ℤ) : ℝ) = ((3 * k : ℤ) : ℝ) := by
    push_cast
    linarith
  exact Int.cast_injective hcast

/-- Concrete non-vacuity witness: `(0, 1/3, 2/3)` satisfies `IsATParams` for `p = 3`. -/
theorem isATParams_witness_fin_three :
    IsATParams ![0, (1 : ℝ) / 3, 2 / 3] := by
  refine ⟨fun i ↦ ?_, fun i j hij k ↦ ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact not_intCast_of_mul_three_eq (n := -1) (by norm_num) (by omega) k
    · exact not_intCast_of_mul_three_eq (n := -2) (by norm_num) (by omega) k
    · exact not_intCast_of_mul_three_eq (n := 1) (by norm_num) (by omega) k
    · exact absurd rfl hij
    · exact not_intCast_of_mul_three_eq (n := -1) (by norm_num) (by omega) k
    · exact not_intCast_of_mul_three_eq (n := 2) (by norm_num) (by omega) k
    · exact not_intCast_of_mul_three_eq (n := 1) (by norm_num) (by omega) k
    · exact absurd rfl hij

/-- Concrete negative witness: `(0, 1)` violates `IsATParams` because `1 - 0 ∈ ℤ`. -/
theorem not_isATParams_witness_fin_two :
    ¬ IsATParams ![(0 : ℝ), 1] := by
  intro h
  have hne := h.sub_ne_intCast (show (1 : Fin 2) ≠ 0 by decide) 1
  norm_num at hne

/-! ### Terminating Generalized Hypergeometric Polynomials -/

/-- The polynomial in `K[X]` of degree at most `m` representing the terminating generalized
hypergeometric series `∑ l ≤ m, generalizedCoeff a b 1 l * X ^ l`. -/
noncomputable def terminatingGeneralizedPoly {K : Type*} [Field K] {u v : ℕ}
    (m : ℕ) (a : Fin u → K) (b : Fin v → K) : Polynomial K :=
  ∑ l ∈ range (m + 1), Polynomial.C (Hypergeometric.generalizedCoeff a b 1 l) * Polynomial.X ^ l

/-- Definitional expansion of `terminatingGeneralizedPoly`. -/
theorem terminatingGeneralizedPoly_def {K : Type*} [Field K] {u v : ℕ}
    (m : ℕ) (a : Fin u → K) (b : Fin v → K) :
    terminatingGeneralizedPoly m a b =
      ∑ l ∈ range (m + 1),
        Polynomial.C (Hypergeometric.generalizedCoeff a b 1 l) * Polynomial.X ^ l := by
  rfl

private lemma sum_range_eval {K : Type*} [Semiring K] (n : ℕ) (f : ℕ → Polynomial K) (x : K) :
    (∑ k ∈ range n, f k).eval x = ∑ k ∈ range n, (f k).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, eval_add, ih]

/-- Evaluating `terminatingGeneralizedPoly m a b` at `x : K` yields
`Hypergeometric.terminatingGeneralized m a b x`. -/
@[simp, grind =]
theorem terminatingGeneralizedPoly_eval {K : Type*} [Field K] {u v : ℕ}
    (m : ℕ) (a : Fin u → K) (b : Fin v → K) (x : K) :
    (terminatingGeneralizedPoly m a b).eval x =
      Hypergeometric.terminatingGeneralized m a b x := by
  rw [terminatingGeneralizedPoly_def, Hypergeometric.terminatingGeneralized_def, sum_range_eval]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, Hypergeometric.generalizedCoeff_def,
    Hypergeometric.generalizedCoeff_def, one_pow, mul_one, div_mul_eq_mul_div]

/-- When some upper parameter `a i₀` equals `-(m : K)`, evaluating
`terminatingGeneralizedPoly m a b` at `x` agrees with `Hypergeometric.generalized a b x`. -/
theorem terminatingGeneralizedPoly_eval_eq_generalized {K : Type*} [Field K] [TopologicalSpace K]
    {u v : ℕ} {m : ℕ} {a : Fin u → K} (b : Fin v → K) {i₀ : Fin u} (ha : a i₀ = -(m : K))
    (x : K) :
    (terminatingGeneralizedPoly m a b).eval x = Hypergeometric.generalized a b x := by
  rw [terminatingGeneralizedPoly_eval, Hypergeometric.terminatingGeneralized_eq_generalized b x ha]

/-- The `natDegree` of `terminatingGeneralizedPoly m a b` is at most `m`. -/
theorem terminatingGeneralizedPoly_natDegree_le {K : Type*} [Field K] {u v : ℕ}
    (m : ℕ) (a : Fin u → K) (b : Fin v → K) :
    (terminatingGeneralizedPoly m a b).natDegree ≤ m := by
  rw [terminatingGeneralizedPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le _ _) hlm

/-- The `WithBot ℕ` degree of `terminatingGeneralizedPoly m a b` is strictly below `m + 1`. -/
theorem terminatingGeneralizedPoly_degree_lt {K : Type*} [Field K] {u v : ℕ}
    (m : ℕ) (a : Fin u → K) (b : Fin v → K) :
    (terminatingGeneralizedPoly m a b).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
  by_cases hzero : terminatingGeneralizedPoly m a b = 0
  · rw [hzero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe (m + 1)
  · rw [Polynomial.degree_eq_natDegree hzero]
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le (terminatingGeneralizedPoly_natDegree_le m a b))

private lemma sum_range_coeff {K : Type*} [Semiring K] (n : ℕ) (f : ℕ → Polynomial K) (l : ℕ) :
    (∑ k ∈ range n, f k).coeff l = ∑ k ∈ range n, (f k).coeff l := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, Polynomial.coeff_add, ih]

/-- Coefficient of `terminatingGeneralizedPoly m a b` at `l ≤ m`. -/
theorem terminatingGeneralizedPoly_coeff_of_le {K : Type*} [Field K] {u v : ℕ}
    (m : ℕ) (a : Fin u → K) (b : Fin v → K) {l : ℕ} (hl : l ≤ m) :
    (terminatingGeneralizedPoly m a b).coeff l = Hypergeometric.generalizedCoeff a b 1 l := by
  rw [terminatingGeneralizedPoly_def, sum_range_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single l]
  · simp
  · intro k _ hkl
    simp [Ne.symm hkl]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)) hnot

end Papers.arxiv_2310_18294
