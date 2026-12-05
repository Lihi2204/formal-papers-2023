module

/- Source paper attribution (adapted work):
   Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
   "Representations of integers as quotients of sums of distinct powers of three",
   arXiv:2308.07252v1 (2023-08-14), https://arxiv.org/abs/2308.07252v1.
   Copyright © 2023 Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode) without warranties (Section 5).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
   The authors and licensors do not endorse this formalization (no endorsement is implied). -/

public import Papers.arxiv_2308_07252.TransducerDecomposition
public import Papers.arxiv_2308_07252.UniversalFamilies

/-!
# Representations of $3^n - 2$ and $100$

Formalization of Sections 2.3 and 2.4 of Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and
Simone Sisneros-Thiry, *Representations of integers as quotients of sums of distinct powers of
three* (`arXiv:2308.07252v1`, https://arxiv.org/abs/2308.07252v1).

For $n \ge 2$, every ternary quotient representation $(p, q)$ of $3^n - 2$ is universal with
polynomial quotient $p / q = X^n - X + 1$. The indecomposable representations of $3^n - 2$ are
classified completely by the one-parameter family $(p_{n, k}, q_{n, k})$ ($k \ge 0$), where
$p_{n, k}(X) = 1 + \sum_{i = n}^{n + k - 1} X^i + \sum_{i = n + k + 1}^{2 n + k - 1} X^i$ and
$q_{n, k}(X) = \sum_{i = 0}^{n + k - 1} X^i$, corresponding to traversing the loop at carry
$(3^n - 3)/2$ in the multiplication transducer digraph $k$ times before descending via the
distinct-power carry $(3^n - 3)/6 = \sum_{j=0}^{n-2} 3^j$ to $0$.

For $m = 100$, the upper branch from carry $33$ to $44$ in $D_{100}$ is trapped in the
$10$-vertex forward-closed set $\{44, 48, 16, 49, 5, 35, 45, 15, 38, 46\}$ avoiding $0$.
Consequently, all indecomposable representations of $100$ lie in the family $(p_j, q_j)$
($j \ge 0$) formed by traversing the $2$-step loop $12 \to 37 \to 12$ exactly $j$ times. Every
indecomposable representation satisfies $p_j = (X^4 + X^3 - X^2 + 1) q_j$, and decomposing an
arbitrary representation of $100$ into shifted indecomposable blocks shows that every
representation of $100$ is universal with quotient $X^4 + X^3 - X^2 + 1$.

## Main declarations

- **Family $3^n - 2$**:
  - `Papers.arxiv_2308_07252.threePowSubTwoNum`, `Papers.arxiv_2308_07252.threePowSubTwoDen`:
    explicit numerator and
    denominator polynomials for the indecomposable representations of $3^n - 2$.
  - `Papers.arxiv_2308_07252.isNewmanPoly_threePowSubTwoNum`,
    `Papers.arxiv_2308_07252.isNewmanPoly_threePowSubTwoDen`,
    `Papers.arxiv_2308_07252.threePowSubTwoNum_eq_mul_den`,
    `Papers.arxiv_2308_07252.errata_threePowSubTwo_quotient_ne`,
    `Papers.arxiv_2308_07252.isUniversalRep_threePowSubTwo`.
  - `Papers.arxiv_2308_07252.three_pow_sub_three_div_six_eq`,
    `Papers.arxiv_2308_07252.three_pow_sub_three_div_six_mem_ternaryDistinctPowSet`: base-$3$ sum
    of distinct
    powers identity for $(3^n - 3)/6$.
  - `Papers.arxiv_2308_07252.hasOnlyUniversalReps_threePowSubTwo`: full universality and
    polynomial quotient
    uniqueness for $3^n - 2$.
  - `Papers.arxiv_2308_07252.isIndecomposableRep_threePowSubTwo`,
    `Papers.arxiv_2308_07252.isIndecomposableRep_threePowSubTwo_iff`: complete classification of
    indecomposable representations of $3^n - 2$.
- **Representations of $100$**:
  - `Papers.arxiv_2308_07252.hundredNum`, `Papers.arxiv_2308_07252.hundredDen`: explicit
    numerator and denominator
    polynomials for the indecomposable representations of $100$.
  - `Papers.arxiv_2308_07252.isNewmanPoly_hundredNum`,
    `Papers.arxiv_2308_07252.isNewmanPoly_hundredDen`,
    `Papers.arxiv_2308_07252.hundredNum_eq_mul_hundredDen`.
  - `Papers.arxiv_2308_07252.hundred_branch_44_closed`: forward-closed trap set from carry $44$ in
    $D_{100}$.
  - `Papers.arxiv_2308_07252.isIndecomposableRep_hundred_iff`: complete classification of
    indecomposable
    representations of $100$.
  - `Papers.arxiv_2308_07252.hundred_indecomposable_universal`,
    `Papers.arxiv_2308_07252.hundred_onlyUniversal`: every
    indecomposable (and hence every) representation of $100$ is universal with quotient
    $X^4 + X^3 - X^2 + 1$.

## Source correspondence

- `arXiv:2308.07252v1`:
  - Section 2.3 (`\label{3n-2Section}`, Figure `\label{subgraphof3n_2}`):
    `Papers.arxiv_2308_07252.threePowSubTwoNum`, `Papers.arxiv_2308_07252.threePowSubTwoDen`,
    `Papers.arxiv_2308_07252.threePowSubTwoNum_eq_mul_den`,
    `Papers.arxiv_2308_07252.isUniversalRep_threePowSubTwo`,
    `Papers.arxiv_2308_07252.three_pow_sub_three_div_six_eq`,
    `Papers.arxiv_2308_07252.three_pow_sub_three_div_six_mem_ternaryDistinctPowSet`,
    `Papers.arxiv_2308_07252.hasOnlyUniversalReps_threePowSubTwo`,
    `Papers.arxiv_2308_07252.isIndecomposableRep_threePowSubTwo`,
    `Papers.arxiv_2308_07252.isIndecomposableRep_threePowSubTwo_iff`.
  - Section 2.4 (`\label{RepsOf100Section}`, Figure `\label{digraph for 100}`):
    `Papers.arxiv_2308_07252.hundredNum`, `Papers.arxiv_2308_07252.hundredDen`,
    `Papers.arxiv_2308_07252.hundredNum_eq_mul_hundredDen`,
    `Papers.arxiv_2308_07252.hundred_branch_44_closed`,
    `Papers.arxiv_2308_07252.isIndecomposableRep_hundred_iff`.
  - Theorem `\label{100 indecomposable}` ↔
    `Papers.arxiv_2308_07252.hundred_indecomposable_universal`.
  - Theorem `\label{EveryRepOf100Universal}` ↔ `Papers.arxiv_2308_07252.hundred_onlyUniversal`.

## Formalization Notes

- In Section 2.3 of `arXiv:2308.07252v1`, after Figure 3,
  the polynomial quotient $p_k(x)/q_k(x)$ is printed as $x^n - 2$ rather
  than $x^n - x + 1$ (which was derived earlier in the same section);
  `Papers.arxiv_2308_07252.errata_threePowSubTwo_quotient_ne` proves $p_k(X) \ne (X^n - 2) q_k(X)$
  for all
  $n \ge 2$ and $k \in \mathbb{N}$ (and explicitly at $n = 3, k = 0$), while
  `Papers.arxiv_2308_07252.threePowSubTwoNum_eq_mul_den` formalizes the exact identity
  $p_k(X) = (X^n - X + 1) q_k(X)$.
- Section 2.4: None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07252

open Polynomial

section Helpers

private lemma coeff_sum_Ico_X_pow (a b i : ℕ) :
    (∑ j ∈ Finset.Ico a b, (X : ℤ[X]) ^ j).coeff i = if a ≤ i ∧ i < b then 1 else 0 := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_X_pow]
  by_cases hi : i ∈ Finset.Ico a b
  · have hsingle :
        ∑ x ∈ Finset.Ico a b, (if i = x then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        rw [ite_eq_right hji.symm]
      · intro hnot
        exact absurd hi hnot
    rw [Finset.mem_Ico] at hi
    rw [hsingle, ite_eq_left hi]
  · have hzero :
        ∑ x ∈ Finset.Ico a b, (if i = x then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
      rw [ite_eq_right hne]
    rw [Finset.mem_Ico] at hi
    rw [hzero, ite_eq_right hi]

private lemma coeff_sum_range_X_pow (m i : ℕ) :
    (∑ j ∈ Finset.range m, (X : ℤ[X]) ^ j).coeff i = if i < m then 1 else 0 := by
  rw [← Nat.Ico_zero_eq_range, coeff_sum_Ico_X_pow]
  simp

private lemma X_sub_one_mul_sum_Ico {a b : ℕ} (hab : a ≤ b) :
    (X - 1 : ℤ[X]) * ∑ j ∈ Finset.Ico a b, (X : ℤ[X]) ^ j = X ^ b - X ^ a := by
  have hsplit :
      ∑ j ∈ Finset.range b, (X : ℤ[X]) ^ j =
        ∑ j ∈ Finset.range a, (X : ℤ[X]) ^ j + ∑ j ∈ Finset.Ico a b, (X : ℤ[X]) ^ j :=
    (Finset.sum_range_add_sum_Ico (fun j ↦ (X : ℤ[X]) ^ j) hab).symm
  have hsub :
      (X - 1 : ℤ[X]) * ∑ j ∈ Finset.Ico a b, (X : ℤ[X]) ^ j =
        (X - 1 : ℤ[X]) * ∑ j ∈ Finset.range b, (X : ℤ[X]) ^ j -
          (X - 1 : ℤ[X]) * ∑ j ∈ Finset.range a, (X : ℤ[X]) ^ j := by
    rw [← mul_sub]
    congr 1
    rw [hsplit, add_sub_cancel_left]
  rw [hsub, mul_geom_sum, mul_geom_sum]
  ring

private lemma X_sub_one_ne_zero : (X - 1 : ℤ[X]) ≠ 0 := by
  intro h0
  have hc : (X - 1 : ℤ[X]).coeff 0 = 0 := by rw [h0, coeff_zero]
  simp at hc

private lemma bitsToPoly_take_eq {bs : List Bool} {p q : ℤ[X]} {L : ℕ}
    (hp : p = bitsToPoly bs) (hL : L ≤ bs.length)
    (hagree : ∀ i < L, p.coeff i = q.coeff i)
    (hq_zero : ∀ i ≥ L, q.coeff i = 0) :
    bitsToPoly (bs.take L) = q := by
  ext i
  by_cases hi : i < L
  · have hi_take : i < (bs.take L).length := by
      rw [List.length_take, Nat.min_eq_left hL]
      exact hi
    have hi_bs : i < bs.length := lt_of_lt_of_le hi hL
    have hpi : p.coeff i = if bs[i] = true then 1 else 0 := by
      rw [hp, coeff_bitsToPoly, List.getElem?_eq_getElem hi_bs]
      cases bs[i] <;> simp
    rw [coeff_bitsToPoly, List.getElem?_eq_getElem hi_take, List.getElem_take, ← hagree i hi, hpi]
    cases bs[i] <;> simp
  · have hi_take : (bs.take L).length ≤ i := by
      rw [List.length_take, Nat.min_eq_left hL]
      omega
    rw [coeff_bitsToPoly, List.getElem?_eq_none hi_take, hq_zero i (by omega)]
    simp

private lemma not_zero_mem_traceCarries_cons {m v w : ℕ} {pb qb : Bool}
    {r : List (Bool × Bool)} (hstep : transducerStep m v w pb qb)
    (hno0 : 0 ∉ traceCarries m v ((pb, qb) :: r)) : 0 ∉ traceCarries m w r := by
  intro hmem
  cases r with
  | nil => simp at hmem
  | cons s rest =>
    apply hno0
    rw [traceCarries_cons_cons, ← transducerNextCarry_eq_of_transducerStep hstep]
    exact List.mem_cons_of_mem _ hmem

end Helpers

/-! ### Section 2.3: Integers of the Form $3^n - 2$ -/

section ThreePowSubTwo

/-- Numerator polynomial $1 + \sum_{i = n}^{n + k - 1} X^i + \sum_{i = n + k + 1}^{2 n + k - 1}
X^i$ for the $k$-th indecomposable representation of $3^n - 2$. -/
noncomputable def threePowSubTwoNum (n k : ℕ) : ℤ[X] :=
  1 + (∑ i ∈ Finset.Ico n (n + k), (X : ℤ[X]) ^ i) +
    ∑ i ∈ Finset.Ico (n + k + 1) (2 * n + k), (X : ℤ[X]) ^ i

/-- Unfolding equation for `Papers.arxiv_2308_07252.threePowSubTwoNum`. -/
theorem threePowSubTwoNum_def (n k : ℕ) :
    threePowSubTwoNum n k =
      1 + (∑ i ∈ Finset.Ico n (n + k), (X : ℤ[X]) ^ i) +
        ∑ i ∈ Finset.Ico (n + k + 1) (2 * n + k), (X : ℤ[X]) ^ i := rfl

/-- Coefficient formula for `Papers.arxiv_2308_07252.threePowSubTwoNum`. -/
@[simp, grind =]
theorem coeff_threePowSubTwoNum (n k i : ℕ) :
    (threePowSubTwoNum n k).coeff i =
      (if i = 0 then (1 : ℤ) else 0) +
        (if n ≤ i ∧ i < n + k then 1 else 0) +
        (if n + k + 1 ≤ i ∧ i < 2 * n + k then 1 else 0) := by
  rw [threePowSubTwoNum_def, coeff_add, coeff_add, coeff_one,
    coeff_sum_Ico_X_pow, coeff_sum_Ico_X_pow]

/-- Denominator polynomial $\sum_{i = 0}^{n + k - 1} X^i$ for the $k$-th indecomposable
representation of $3^n - 2$. -/
noncomputable def threePowSubTwoDen (n k : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n + k), (X : ℤ[X]) ^ i

/-- Unfolding equation for `Papers.arxiv_2308_07252.threePowSubTwoDen`. -/
theorem threePowSubTwoDen_def (n k : ℕ) :
    threePowSubTwoDen n k = ∑ i ∈ Finset.range (n + k), (X : ℤ[X]) ^ i := rfl

/-- Coefficient formula for `Papers.arxiv_2308_07252.threePowSubTwoDen`. -/
@[simp, grind =]
theorem coeff_threePowSubTwoDen (n k i : ℕ) :
    (threePowSubTwoDen n k).coeff i = if i < n + k then (1 : ℤ) else 0 := by
  rw [threePowSubTwoDen_def, coeff_sum_range_X_pow]

/-- For every $n \ge 2$ and $k \in \mathbb{N}$, `Papers.arxiv_2308_07252.threePowSubTwoNum n k` is
a Newman
polynomial. -/
theorem isNewmanPoly_threePowSubTwoNum {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (threePowSubTwoNum n k).IsNewmanPoly := by
  rw [isNewmanPoly_iff]
  constructor
  · intro i
    rw [coeff_threePowSubTwoNum]
    split_ifs <;> omega
  · rw [coeff_threePowSubTwoNum]
    split_ifs <;> omega

/-- For every $n \ge 2$ and $k \in \mathbb{N}$, `Papers.arxiv_2308_07252.threePowSubTwoDen n k` is
a Newman
polynomial. -/
theorem isNewmanPoly_threePowSubTwoDen {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (threePowSubTwoDen n k).IsNewmanPoly := by
  rw [isNewmanPoly_iff]
  constructor
  · intro i
    rw [coeff_threePowSubTwoDen]
    split_ifs <;> simp
  · rw [coeff_threePowSubTwoDen]
    have hpos : 0 < n + k := by omega
    simp [hpos]

/-- Natural degree of `Papers.arxiv_2308_07252.threePowSubTwoNum n k` for $n \ge 2$. -/
theorem natDegree_threePowSubTwoNum {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (threePowSubTwoNum n k).natDegree = 2 * n + k - 1 := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [coeff_threePowSubTwoNum]
    split_ifs <;> omega
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_threePowSubTwoNum]
    split_ifs <;> omega

/-- Natural degree of `Papers.arxiv_2308_07252.threePowSubTwoDen n k` for $n \ge 2$. -/
theorem natDegree_threePowSubTwoDen {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (threePowSubTwoDen n k).natDegree = n + k - 1 := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
    rw [coeff_threePowSubTwoDen]
    have hlt : ¬ i < n + k := by omega
    simp [hlt]
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_threePowSubTwoDen]
    have hlt : n + k - 1 < n + k := by omega
    simp [hlt]

/-- Exact polynomial factorization $p_{n, k} = (X^n - X + 1) q_{n, k}$ for $n \ge 2$ and
$k \in \mathbb{N}$. -/
theorem threePowSubTwoNum_eq_mul_den {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    threePowSubTwoNum n k = (X ^ n - X + 1) * threePowSubTwoDen n k := by
  apply mul_left_cancel₀ X_sub_one_ne_zero
  have hnum :
      (X - 1 : ℤ[X]) * threePowSubTwoNum n k =
        (X - 1) + (X ^ (n + k) - X ^ n) + (X ^ (2 * n + k) - X ^ (n + k + 1)) := by
    rw [threePowSubTwoNum_def, mul_add, mul_add, mul_one,
      X_sub_one_mul_sum_Ico (by omega : n ≤ n + k),
      X_sub_one_mul_sum_Ico (by omega : n + k + 1 ≤ 2 * n + k)]
  have hden : (X - 1 : ℤ[X]) * threePowSubTwoDen n k = X ^ (n + k) - 1 :=
    mul_geom_sum X (n + k)
  calc
    (X - 1 : ℤ[X]) * threePowSubTwoNum n k
        = (X - 1) + (X ^ (n + k) - X ^ n) + (X ^ (2 * n + k) - X ^ (n + k + 1)) := hnum
    _ = (X ^ n - X + 1) * (X ^ (n + k) - 1) := by
          have hexp1 : (X : ℤ[X]) ^ (2 * n + k) = X ^ n * X ^ (n + k) := by
            rw [← pow_add]; congr 1; omega
          have hexp2 : (X : ℤ[X]) ^ (n + k + 1) = X * X ^ (n + k) := by
            rw [pow_succ']
          rw [hexp1, hexp2]
          ring
    _ = (X ^ n - X + 1) * ((X - 1 : ℤ[X]) * threePowSubTwoDen n k) := by rw [hden]
    _ = (X - 1 : ℤ[X]) * ((X ^ n - X + 1) * threePowSubTwoDen n k) := by ring

/-- Inequivalence to the alternative quotient $X^n - 2$:
$p_{n, k} \ne (X^n - 2) q_{n, k}$ for all $n \ge 2$ and $k \in \mathbb{N}$ (and explicitly at
$n = 3, k = 0$), since the constant term of $(X^n - 2) q_{n, k}$ is $-2 \ne 1$. -/
theorem errata_threePowSubTwo_quotient_ne {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    threePowSubTwoNum n k ≠ (X ^ n - 2) * threePowSubTwoDen n k ∧
      threePowSubTwoNum 3 0 ≠ (X ^ 3 - 2) * threePowSubTwoDen 3 0 := by
  have hne : ∀ m ≥ 2, ∀ j : ℕ, threePowSubTwoNum m j ≠ (X ^ m - 2) * threePowSubTwoDen m j := by
    intro m hm j heq
    have hc := congrArg (fun u : ℤ[X] ↦ u.coeff 0) heq
    have hm0 : m ≠ 0 := by omega
    have hnum0 : (threePowSubTwoNum m j).coeff 0 = 1 :=
      (isNewmanPoly_threePowSubTwoNum hm j).coeff_zero_eq_one
    have hden0 : (threePowSubTwoDen m j).coeff 0 = 1 :=
      (isNewmanPoly_threePowSubTwoDen hm j).coeff_zero_eq_one
    rw [mul_coeff_zero, coeff_sub, coeff_X_pow, ite_eq_right (Ne.symm hm0), coeff_ofNat_zero,
      zero_sub, hnum0, hden0, mul_one] at hc
    omega
  exact ⟨hne n hn k, hne 3 (by decide) 0⟩

/-- For every $n \ge 2$ and $k \in \mathbb{N}$, `(threePowSubTwoNum n k, threePowSubTwoDen n k)`
is a universal representation of $3^n - 2$. -/
theorem isUniversalRep_threePowSubTwo {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    IsUniversalRep ((3 : ℤ) ^ n - 2) (threePowSubTwoNum n k) (threePowSubTwoDen n k) := by
  have hfac := threePowSubTwoNum_eq_mul_den hn k
  refine ⟨⟨isNewmanPoly_threePowSubTwoNum hn k, isNewmanPoly_threePowSubTwoDen hn k, ?_⟩,
    ⟨X ^ n - X + 1, by rw [hfac, mul_comm]⟩⟩
  have heval := congrArg (eval 3) hfac
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_one] at heval
  linarith

/-- Base-$3$ geometric sum identity $(3^n - 3)/6 = \sum_{j=0}^{n-2} 3^j$ for $n \ge 2$. -/
theorem three_pow_sub_three_div_six_eq {n : ℕ} (hn : 2 ≤ n) :
    (3 ^ n - 3) / 6 = ∑ j ∈ Finset.range (n - 1), 3 ^ j := by
  have hmul : ∀ m : ℕ, 6 * ∑ j ∈ Finset.range m, 3 ^ j = 3 ^ (m + 1) - 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show 3 ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) by ring]
      have hge : 3 ≤ 3 ^ (m + 1) := by
        calc
          3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hn1 : n - 1 + 1 = n := by omega
  have heq := hmul (n - 1)
  rw [hn1] at heq
  rw [← heq, Nat.mul_div_right _ (by decide)]

/-- For every $n \ge 2$, the carry $(3^n - 3)/6$ belongs to $\mathcal{A}$ (it is a sum of distinct
powers of $3$ containing $3^0$). -/
theorem three_pow_sub_three_div_six_mem_ternaryDistinctPowSet {n : ℕ} (hn : 2 ≤ n) :
    (3 ^ n - 3) / 6 ∈ ternaryDistinctPowSet := by
  rw [three_pow_sub_three_div_six_eq hn, mem_ternaryDistinctPowSet_iff_finset]
  exact ⟨Finset.range (n - 1), Finset.mem_range.mpr (by omega), rfl⟩

/-- For every $n \ge 2$, the integer $3^n - 2$ has only universal representations, and every
ternary quotient representation $(p, q)$ of $3^n - 2$ satisfies $p = (X^n - X + 1) q$. -/
theorem hasOnlyUniversalReps_threePowSubTwo {n : ℕ} (hn : 2 ≤ n) :
    HasOnlyUniversalReps ((3 : ℤ) ^ n - 2) ∧
      ∀ p q : ℤ[X], IsTernaryQuotientRep ((3 : ℤ) ^ n - 2) p q → p = (X ^ n - X + 1) * q := by
  have hcast : (3 : ℤ) ^ n - 2 = (3 : ℤ) ^ n - (3 : ℤ) ^ 1 + 1 := by ring
  rw [hcast]
  refine ⟨hasOnlyUniversalReps_three_pow_sub_add_one (r := n) (s := 1) (by decide) (by omega),
    fun p q hrep ↦ ?_⟩
  simpa using eq_X_pow_sub_X_pow_add_one_mul_of_isTernaryQuotientRep n 1 hrep

private lemma threePowSubTwo_cast {n : ℕ} (hn : 2 ≤ n) :
    let m : ℕ := 3 ^ n - 2
    1 ≤ m ∧ m % 3 = 1 ∧ (m : ℤ) = (3 : ℤ) ^ n - 2 := by
  have h3pow : 9 ≤ 3 ^ n := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  have hm3 : (3 ^ n - 2) % 3 = 1 := by
    have hdiv : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
    omega
  refine ⟨by omega, hm3, ?_⟩
  have hle : 2 ≤ 3 ^ n := by omega
  rw [Int.ofNat_sub hle]
  push_cast
  rfl

private lemma natDegree_X_pow_sub_X_add_one {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n - X + 1 : ℤ[X]).natDegree = n := by
  have hlt_deg : (-X + 1 : ℤ[X]).natDegree < (X ^ n : ℤ[X]).natDegree := by
    have h1 : (-X + 1 : ℤ[X]).natDegree ≤ 1 := by compute_degree!
    rw [natDegree_X_pow]
    omega
  have hrearr : (X ^ n - X + 1 : ℤ[X]) = X ^ n + (-X + 1) := by ring
  rw [hrearr, natDegree_add_eq_left_of_natDegree_lt hlt_deg, natDegree_X_pow]

/-- For every $n \ge 2$ and $k \in \mathbb{N}$, `(threePowSubTwoNum n k, threePowSubTwoDen n k)`
is an indecomposable representation of $3^n - 2$. -/
theorem isIndecomposableRep_threePowSubTwo {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    IsIndecomposableRep ((3 : ℤ) ^ n - 2) (threePowSubTwoNum n k) (threePowSubTwoDen n k) := by
  obtain ⟨hm1, hm3, hm_cast⟩ := threePowSubTwo_cast hn
  set m : ℕ := 3 ^ n - 2
  have hrep_nat : IsTernaryQuotientRep (m : ℤ)
      (threePowSubTwoNum n k) (threePowSubTwoDen n k) := by
    rw [hm_cast]
    exact (isUniversalRep_threePowSubTwo hn k).toRep
  obtain ⟨tr, hhead, htrace, hlen, hp_tr, hq_tr⟩ := hrep_nat.exists_minimal_validTrace hm1 hm3
  have hm_pos : (0 : ℤ) < (3 : ℤ) ^ n - 2 := by rw [← hm_cast]; omega
  have hm_mod : ((3 : ℤ) ^ n - 2) ≡ 1 [ZMOD 3] := by
    rw [← hm_cast]
    change ((m : ℤ) % 3) = 1 % 3
    omega
  have htoNat : ((3 : ℤ) ^ n - 2).toNat = m := by rw [← hm_cast, Int.toNat_natCast]
  refine ⟨hm_pos, hm_mod, tr, ?_, hp_tr, hq_tr⟩
  rw [htoNat]
  refine ⟨hhead, htrace, ?_⟩
  intro h0
  obtain ⟨tr₁, tr₂, htr₁_ne, htr₂_ne, hsplit, htr₁_v, -⟩ :=
    (mem_traceCarries_iff_split htrace).mp h0
  let L : ℕ := tr₁.length
  have hL_pos : 1 ≤ L := List.length_pos_of_ne_nil htr₁_ne
  have hL_lt : L < (threePowSubTwoNum n k).natDegree + 1 := by
    have h2pos : 0 < tr₂.length := List.length_pos_of_ne_nil htr₂_ne
    have hlen_sum : tr.length = tr₁.length + tr₂.length := by rw [hsplit, List.length_append]
    omega
  have hhead₁ : tr₁.head? = some (true, true) := by
    cases tr₁ with
    | nil => exact absurd rfl htr₁_ne
    | cons s rs =>
      have hh : (s :: (rs ++ tr₂)).head? = some (true, true) := by simpa [hsplit] using hhead
      simpa using hh
  let p₁ : ℤ[X] := bitsToPoly (tr₁.map Prod.fst)
  let q₁ : ℤ[X] := bitsToPoly (tr₁.map Prod.snd)
  have hrep₁ : IsTernaryQuotientRep ((3 : ℤ) ^ n - 2) p₁ q₁ := by
    rw [← hm_cast]
    exact (isTernaryQuotientRep_iff_exists_validTrace hm1 hm3 p₁ q₁).mpr
      ⟨tr₁, hhead₁, htr₁_v, rfl, rfl⟩
  have hp₁_mul : p₁ = (X ^ n - X + 1) * q₁ :=
    (hasOnlyUniversalReps_threePowSubTwo hn).2 p₁ q₁ hrep₁
  have hp₁_deg_lt : p₁.natDegree < L := by
    have hne : tr₁.map Prod.fst ≠ [] := by simpa using htr₁_ne
    simpa [p₁, L] using natDegree_bitsToPoly_lt hne
  have hq₁_ne : q₁ ≠ 0 := hrep₁.2.1.ne_zero
  have hfac_deg : (X ^ n - X + 1 : ℤ[X]).natDegree = n := natDegree_X_pow_sub_X_add_one hn
  have hfac_ne : (X ^ n - X + 1 : ℤ[X]) ≠ 0 := by
    intro h0_fac
    rw [h0_fac, natDegree_zero] at hfac_deg
    omega
  have hp₁_deg : p₁.natDegree = n + q₁.natDegree := by
    rw [hp₁_mul, natDegree_mul hfac_ne hq₁_ne, hfac_deg]
  have hq₁_coeff : ∀ i, q₁.coeff i = if i < L then (threePowSubTwoDen n k).coeff i else 0 := by
    intro i
    rw [hq_tr, hsplit, List.map_append]
    simp only [q₁, coeff_bitsToPoly, List.getElem?_append]
    by_cases hi : i < L
    · have hi' : i < (tr₁.map Prod.snd).length := by simpa [L] using hi
      rw [ite_eq_left hi', ite_eq_left hi]
    · have hi' : (tr₁.map Prod.snd).length ≤ i := by
        rw [List.length_map]
        exact Nat.le_of_not_lt hi
      rw [List.getElem?_eq_none hi', ite_eq_right hi]
      simp
  by_cases hL_le : L ≤ n + k
  · have hcoeff_L1 : q₁.coeff (L - 1) = 1 := by
      rw [hq₁_coeff (L - 1), ite_eq_left (by omega), coeff_threePowSubTwoDen,
        ite_eq_left (by omega)]
    have hdeg_ge : L - 1 ≤ q₁.natDegree := le_natDegree_of_ne_zero (by rw [hcoeff_L1]; simp)
    omega
  · have hq₁_eq : q₁ = threePowSubTwoDen n k := by
      ext i
      rw [hq₁_coeff i]
      by_cases hi : i < n + k
      · rw [ite_eq_left (by omega)]
      · rw [coeff_threePowSubTwoDen, ite_eq_right hi]
        split_ifs <;> rfl
    have hp₁_eq : p₁ = threePowSubTwoNum n k := by
      rw [hp₁_mul, hq₁_eq, ← threePowSubTwoNum_eq_mul_den hn k]
    rw [hp₁_eq] at hp₁_deg_lt
    omega

private lemma coeff_X_pow_sub_X_add_one_mul (n : ℕ) (q : ℤ[X]) (i : ℕ) :
    ((X ^ n - X + 1) * q).coeff i =
      (if n ≤ i then q.coeff (i - n) else 0) -
        (if 1 ≤ i then q.coeff (i - 1) else 0) + q.coeff i := by
  have hsplit : ((X ^ n - X + 1) * q).coeff i =
      (X ^ n * q).coeff i - (X ^ 1 * q).coeff i + q.coeff i := by
    rw [add_mul, sub_mul, one_mul, pow_one, coeff_add, coeff_sub]
  rw [hsplit, coeff_X_pow_mul', coeff_X_pow_mul']

private lemma exists_threePowSubTwo_coeff_agree {n : ℕ} (hn : 2 ≤ n) {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep ((3 : ℤ) ^ n - 2) p q)
    (hp_eq : p = (X ^ n - X + 1) * q) :
    ∃ k : ℕ, (∀ i < 2 * n + k, p.coeff i = (threePowSubTwoNum n k).coeff i) ∧
      (∀ i < 2 * n + k, q.coeff i = (threePowSubTwoDen n k).coeff i) := by
  have hcoeff_eq : ∀ i, p.coeff i =
      (if n ≤ i then q.coeff (i - n) else 0) -
        (if 1 ≤ i then q.coeff (i - 1) else 0) + q.coeff i := by
    intro i
    rw [hp_eq, coeff_X_pow_sub_X_add_one_mul]
  have hlow : ∀ i < n, q.coeff i = 1 ∧ (1 ≤ i → p.coeff i = 0) := by
    intro i hi
    induction i with
    | zero => exact ⟨hrep.2.1.coeff_zero_eq_one, fun h1 ↦ by omega⟩
    | succ i ih =>
      obtain ⟨hq_prev, -⟩ := ih (by omega)
      have hci := hcoeff_eq (i + 1)
      have hni : ¬ n ≤ i + 1 := by omega
      have h1i : 1 ≤ i + 1 := by omega
      rw [ite_eq_right hni, ite_eq_left h1i, Nat.add_sub_cancel, hq_prev, zero_sub] at hci
      rcases hrep.1.coeff_eq_zero_or_one (i + 1) with hp0 | hp1 <;>
        rcases hrep.2.1.coeff_eq_zero_or_one (i + 1) with hq0 | hq1 <;>
        omega
  have hex_zero : ∃ i, q.coeff i = 0 :=
    ⟨q.natDegree + 1, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)⟩
  classical
  let M : ℕ := Nat.find hex_zero
  have hM_zero : q.coeff M = 0 := Nat.find_spec hex_zero
  have hM_min : ∀ i < M, q.coeff i = 1 := by
    intro i hi
    have hne : q.coeff i ≠ 0 := Nat.find_min hex_zero hi
    rcases hrep.2.1.coeff_eq_zero_or_one i with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hn_le_M : n ≤ M := by
    by_contra hlt
    have hM_lt : M < n := Nat.lt_of_not_ge hlt
    have h1 := (hlow M hM_lt).1
    omega
  let k : ℕ := M - n
  have hM_eq : n + k = M := Nat.add_sub_of_le hn_le_M
  have hq_mid : ∀ i, n ≤ i → i < n + k → p.coeff i = 1 := by
    intro i hni hik
    have hci := hcoeff_eq i
    have h1i : 1 ≤ i := by omega
    have hq1 : q.coeff (i - n) = 1 := hM_min (i - n) (by omega)
    have hq2 : q.coeff (i - 1) = 1 := hM_min (i - 1) (by omega)
    have hq3 : q.coeff i = 1 := hM_min i (by omega)
    rw [ite_eq_left hni, ite_eq_left h1i, hq1, hq2, hq3] at hci
    omega
  have hp_M : p.coeff (n + k) = 0 := by
    have hci := hcoeff_eq (n + k)
    have hq1 : q.coeff (n + k - n) = 1 := hM_min (n + k - n) (by omega)
    have hq2 : q.coeff (n + k - 1) = 1 := hM_min (n + k - 1) (by omega)
    rw [ite_eq_left (by omega : n ≤ n + k), ite_eq_left (by omega : 1 ≤ n + k),
      hq1, hq2, hM_eq, hM_zero] at hci
    rw [hM_eq]
    linarith
  have htail : ∀ j, 1 ≤ j → j < n →
      q.coeff (n + k + j) = 0 ∧ p.coeff (n + k + j) = 1 := by
    intro j hj1 hjn
    induction j with
    | zero => omega
    | succ j ih =>
      have hprev : q.coeff (n + k + j) = 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simpa [hM_eq] using hM_zero
        · exact (ih hj_pos (by omega)).1
      have hci := hcoeff_eq (n + k + (j + 1))
      have hq_sub : q.coeff (n + k + (j + 1) - n) = 1 :=
        hM_min (n + k + (j + 1) - n) (by omega)
      have hq_prev' : q.coeff (n + k + (j + 1) - 1) = 0 := by
        simpa [Nat.add_sub_cancel] using hprev
      rw [ite_eq_left (by omega : n ≤ n + k + (j + 1)),
        ite_eq_left (by omega : 1 ≤ n + k + (j + 1)), hq_sub, hq_prev'] at hci
      rcases hrep.1.coeff_eq_zero_or_one (n + k + (j + 1)) with hp0 | hp1 <;>
        rcases hrep.2.1.coeff_eq_zero_or_one (n + k + (j + 1)) with hq0 | hq1 <;>
        omega
  refine ⟨k, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [coeff_threePowSubTwoNum]
    rcases eq_or_ne i 0 with rfl | hi_ne0
    · rw [hrep.1.coeff_zero_eq_one]
      split_ifs <;> omega
    · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi_ne0
      by_cases hin : i < n
      · have hp0 := (hlow i hin).2 hi_pos
        rw [hp0]
        split_ifs <;> omega
      · by_cases hik : i < n + k
        · have hp1 := hq_mid i (by omega) hik
          rw [hp1]
          split_ifs <;> omega
        · by_cases hiM : i = n + k
          · subst hiM
            rw [hp_M]
            split_ifs <;> omega
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n + k ≤ i)
            have hp1 := (htail j (by omega) (by omega)).2
            rw [hp1]
            split_ifs <;> omega
  · rw [coeff_threePowSubTwoDen]
    by_cases hik : i < n + k
    · rw [ite_eq_left hik, hM_min i (by omega)]
    · rw [ite_eq_right hik]
      by_cases hiM : i = n + k
      · subst hiM; rwa [hM_eq]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n + k ≤ i)
        exact (htail j (by omega) (by omega)).1

/-- **Complete classification of indecomposable representations of $3^n - 2$ ($n \ge 2$)**:
$(p, q)$ is an indecomposable representation of $3^n - 2$ if and only if
$p = p_{n, k}$ and $q = q_{n, k}$ for some $k \in \mathbb{N}$. -/
theorem isIndecomposableRep_threePowSubTwo_iff {n : ℕ} (hn : 2 ≤ n) (p q : ℤ[X]) :
    IsIndecomposableRep ((3 : ℤ) ^ n - 2) p q ↔
      ∃ k : ℕ, p = threePowSubTwoNum n k ∧ q = threePowSubTwoDen n k := by
  constructor
  · intro hind
    have hrep : IsTernaryQuotientRep ((3 : ℤ) ^ n - 2) p q := hind.toRep
    have hp_eq : p = (X ^ n - X + 1) * q :=
      (hasOnlyUniversalReps_threePowSubTwo hn).2 p q hrep
    obtain ⟨k, hp_agree, hq_agree⟩ := exists_threePowSubTwo_coeff_agree hn hrep hp_eq
    by_cases hdeg : p.natDegree < 2 * n + k
    · have hp_final : p = threePowSubTwoNum n k := by
        ext i
        by_cases hi : i < 2 * n + k
        · exact hp_agree i hi
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_threePowSubTwoNum]
          split_ifs <;> omega
      have hq_final : q = threePowSubTwoDen n k := by
        have hq_deg : q.natDegree < n + k := by
          have hmul_deg : ((X ^ n - X + 1) * q).natDegree = p.natDegree := by rw [hp_eq]
          have hfac_deg : (X ^ n - X + 1 : ℤ[X]).natDegree = n := natDegree_X_pow_sub_X_add_one hn
          have hfac_ne : (X ^ n - X + 1 : ℤ[X]) ≠ 0 := by
            intro h0_fac
            rw [h0_fac, natDegree_zero] at hfac_deg
            omega
          rw [natDegree_mul hfac_ne hrep.2.1.ne_zero, hfac_deg] at hmul_deg
          omega
        ext i
        by_cases hi : i < 2 * n + k
        · exact hq_agree i hi
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_threePowSubTwoDen,
            ite_eq_right (by omega : ¬ i < n + k)]
      exact ⟨k, hp_final, hq_final⟩
    · exfalso
      obtain ⟨tr, ⟨htr_ind, htr_len, hp_tr, hq_tr⟩, -⟩ := hind.exists_unique_trace
      obtain ⟨hm1, hm3, hm_cast⟩ := threePowSubTwo_cast hn
      have htoNat : ((3 : ℤ) ^ n - 2).toNat = 3 ^ n - 2 := by
        rw [← hm_cast, Int.toNat_natCast]
      rw [htoNat] at htr_ind
      let L : ℕ := 2 * n + k
      have hL_lt : L < tr.length := by omega
      let tr₁ : List (Bool × Bool) := tr.take L
      let tr₂ : List (Bool × Bool) := tr.drop L
      have htr_split : tr = tr₁ ++ tr₂ := (List.take_append_drop L tr).symm
      have htr₁_ne : tr₁ ≠ [] := by
        intro h0
        have hl : tr₁.length = 0 := by simp [h0]
        rw [List.length_take, Nat.min_eq_left hL_lt.le] at hl
        omega
      have htr₂_ne : tr₂ ≠ [] := by
        intro h0
        have hl : tr₂.length = 0 := by simp [h0]
        rw [List.length_drop] at hl
        omega
      have hvalid_split := (isValidTransducerTrace_append (3 ^ n - 2) 0 0 tr₁ tr₂).mp
        (htr_split ▸ htr_ind.2.1)
      obtain ⟨v₁, htr₁_v, htr₂_v⟩ := hvalid_split
      have heval₁ := htr₁_v.eval_eq hm3
      have hp₁_eq : bitsToPoly (tr₁.map Prod.fst) = threePowSubTwoNum n k := by
        dsimp only [tr₁]
        rw [List.map_take]
        refine bitsToPoly_take_eq hp_tr (by rw [List.length_map]; exact hL_lt.le) hp_agree ?_
        intro i hi
        rw [coeff_threePowSubTwoNum]
        split_ifs <;> omega
      have hq₁_eq : bitsToPoly (tr₁.map Prod.snd) = threePowSubTwoDen n k := by
        dsimp only [tr₁]
        rw [List.map_take]
        refine bitsToPoly_take_eq hq_tr (by rw [List.length_map]; exact hL_lt.le) hq_agree ?_
        intro i hi
        rw [coeff_threePowSubTwoDen, ite_eq_right (by omega : ¬ i < n + k)]
      rw [hp₁_eq, hq₁_eq, hm_cast, Nat.cast_zero, add_zero] at heval₁
      have hrep_eval := (isUniversalRep_threePowSubTwo hn k).toRep.2.2
      have hpow_zero : (3 : ℤ) ^ tr₁.length * (v₁ : ℤ) = 0 := by linarith
      have h3ne : (3 : ℤ) ^ tr₁.length ≠ 0 := pow_ne_zero _ (by decide)
      have hv₁_zero : v₁ = 0 := by
        have hcast0 : (v₁ : ℤ) = 0 := (mul_eq_zero.mp hpow_zero).resolve_left h3ne
        exact Int.ofNat.inj hcast0
      subst hv₁_zero
      have h0_mem : 0 ∈ traceCarries (3 ^ n - 2) 0 tr := by
        rw [htr_split]
        exact (mem_traceCarries_iff_split (htr_split ▸ htr_ind.2.1)).mpr
          ⟨tr₁, tr₂, htr₁_ne, htr₂_ne, rfl, htr₁_v, htr₂_v⟩
      exact htr_ind.2.2 h0_mem
  · rintro ⟨k, rfl, rfl⟩
    exact isIndecomposableRep_threePowSubTwo hn k

end ThreePowSubTwo

/-! ### Section 2.4: Representations of $100$ -/

section RepresentationsOf100

/-- Numerator polynomial
$X^{4 + 2 j + 2} + X^{4 + 2 j + 1} + \sum_{k=4}^{4 + 2 j - 1} X^k + X^3 + 1$
for the $j$-th indecomposable representation of $100$. -/
noncomputable def hundredNum (j : ℕ) : ℤ[X] :=
  X ^ (4 + 2 * j + 2) + X ^ (4 + 2 * j + 1) +
    (∑ k ∈ Finset.Ico 4 (4 + 2 * j), (X : ℤ[X]) ^ k) + X ^ 3 + 1

/-- Unfolding equation for `Papers.arxiv_2308_07252.hundredNum`. -/
theorem hundredNum_def (j : ℕ) :
    hundredNum j =
      X ^ (4 + 2 * j + 2) + X ^ (4 + 2 * j + 1) +
        (∑ k ∈ Finset.Ico 4 (4 + 2 * j), (X : ℤ[X]) ^ k) + X ^ 3 + 1 := rfl

/-- Coefficient formula for `Papers.arxiv_2308_07252.hundredNum`. -/
@[simp, grind =]
theorem coeff_hundredNum (j i : ℕ) :
    (hundredNum j).coeff i =
      if i = 4 + 2 * j + 2 ∨ i = 4 + 2 * j + 1 ∨ (4 ≤ i ∧ i < 4 + 2 * j) ∨ i = 3 ∨ i = 0
      then 1 else 0 := by
  rw [hundredNum_def, coeff_add, coeff_add, coeff_add, coeff_add,
    coeff_X_pow, coeff_X_pow, coeff_sum_Ico_X_pow, coeff_X_pow, coeff_one]
  split_ifs <;> omega

/-- Base case $j = 0$ of `Papers.arxiv_2308_07252.hundredNum`. -/
@[simp]
theorem hundredNum_zero : hundredNum 0 = X ^ 6 + X ^ 5 + X ^ 3 + 1 := by
  simp [hundredNum_def]

/-- Denominator polynomial $\sum_{i=1}^{j} X^{2 + 2 i} + X^2 + 1$ for the $j$-th indecomposable
representation of $100$. -/
noncomputable def hundredDen (j : ℕ) : ℤ[X] :=
  (∑ i ∈ Finset.Ico 1 (j + 1), (X : ℤ[X]) ^ (2 + 2 * i)) + X ^ 2 + 1

/-- Unfolding equation for `Papers.arxiv_2308_07252.hundredDen`. -/
theorem hundredDen_def (j : ℕ) :
    hundredDen j = (∑ i ∈ Finset.Ico 1 (j + 1), (X : ℤ[X]) ^ (2 + 2 * i)) + X ^ 2 + 1 := rfl

/-- Coefficient formula for `Papers.arxiv_2308_07252.hundredDen`. -/
@[simp, grind =]
theorem coeff_hundredDen (j k : ℕ) :
    (hundredDen j).coeff k =
      if (4 ≤ k ∧ k ≤ 2 + 2 * j ∧ k % 2 = 0) ∨ k = 2 ∨ k = 0 then 1 else 0 := by
  classical
  rw [hundredDen_def, coeff_add, coeff_add, finsetSum_coeff, coeff_X_pow, coeff_one]
  simp_rw [coeff_X_pow]
  have hsum_eq :
      ∑ x ∈ Finset.Ico 1 (j + 1), (if k = 2 + 2 * x then (1 : ℤ) else 0) =
        if 4 ≤ k ∧ k ≤ 2 + 2 * j ∧ k % 2 = 0 then 1 else 0 := by
    by_cases hk : 4 ≤ k ∧ k ≤ 2 + 2 * j ∧ k % 2 = 0
    · let i₀ : ℕ := (k - 2) / 2
      have hi₀_mem : i₀ ∈ Finset.Ico 1 (j + 1) := by
        rw [Finset.mem_Ico]
        omega
      have hi₀_eq : 2 + 2 * i₀ = k := by omega
      have hsingle :
          ∑ x ∈ Finset.Ico 1 (j + 1), (if k = 2 + 2 * x then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single i₀]
        · simp [hi₀_eq]
        · intro i _ hii₀
          have hne : k ≠ 2 + 2 * i := by omega
          rw [ite_eq_right hne]
        · intro hnot
          exact absurd hi₀_mem hnot
      rw [hsingle, ite_eq_left hk]
    · have hzero :
          ∑ x ∈ Finset.Ico 1 (j + 1), (if k = 2 + 2 * x then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        have hne : k ≠ 2 + 2 * i := by omega
        rw [ite_eq_right hne]
      rw [hzero, ite_eq_right hk]
  rw [hsum_eq]
  split_ifs <;> omega

/-- Base case $j = 0$ of `Papers.arxiv_2308_07252.hundredDen`. -/
@[simp]
theorem hundredDen_zero : hundredDen 0 = X ^ 2 + 1 := by
  simp [hundredDen_def]

/-- For every $j \in \mathbb{N}$, `Papers.arxiv_2308_07252.hundredNum j` is a Newman polynomial.
-/
theorem isNewmanPoly_hundredNum (j : ℕ) : (hundredNum j).IsNewmanPoly := by
  rw [isNewmanPoly_iff]
  refine ⟨fun i ↦ ?_, by simp⟩
  rw [coeff_hundredNum]
  split_ifs <;> simp

/-- For every $j \in \mathbb{N}$, `Papers.arxiv_2308_07252.hundredDen j` is a Newman polynomial.
-/
theorem isNewmanPoly_hundredDen (j : ℕ) : (hundredDen j).IsNewmanPoly := by
  rw [isNewmanPoly_iff]
  refine ⟨fun k ↦ ?_, by simp⟩
  rw [coeff_hundredDen]
  split_ifs <;> simp

/-- Exact polynomial factorization $p_j = (X^4 + X^3 - X^2 + 1) q_j$ for every
$j \in \mathbb{N}$. -/
theorem hundredNum_eq_mul_hundredDen (j : ℕ) :
    hundredNum j = (X ^ 4 + X ^ 3 - X ^ 2 + 1) * hundredDen j := by
  induction j with
  | zero =>
    rw [hundredNum_zero, hundredDen_zero]
    ring
  | succ j ih =>
    have hden_succ : hundredDen (j + 1) = X ^ (4 + 2 * j) + hundredDen j := by
      rw [hundredDen_def, hundredDen_def, Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
      have hexp : 2 + 2 * (j + 1) = 4 + 2 * j := by omega
      rw [hexp]
      ring
    have hnum_succ :
        hundredNum (j + 1) = X ^ (4 + 2 * j) * (X ^ 4 + X ^ 3 - X ^ 2 + 1) + hundredNum j := by
      rw [hundredNum_def, hundredNum_def,
        show 4 + 2 * (j + 1) = 4 + 2 * j + 1 + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : 4 ≤ 4 + 2 * j + 1),
        Finset.sum_Ico_succ_top (by omega : 4 ≤ 4 + 2 * j)]
      have hpow1 : (X : ℤ[X]) ^ (4 + 2 * j + 4) = X ^ (4 + 2 * j) * X ^ 4 := by
        rw [← pow_add]
      have hpow2 : (X : ℤ[X]) ^ (4 + 2 * j + 3) = X ^ (4 + 2 * j) * X ^ 3 := by
        rw [← pow_add]
      have hpow3 : (X : ℤ[X]) ^ (4 + 2 * j + 2) = X ^ (4 + 2 * j) * X ^ 2 := by
        rw [← pow_add]
      have hpow4 : (X : ℤ[X]) ^ (4 + 2 * j + 1) = X ^ (4 + 2 * j) * X := by
        rw [pow_succ]
      rw [show 4 + 2 * j + 1 + 1 + 2 = 4 + 2 * j + 4 by omega,
        show 4 + 2 * j + 1 + 1 + 1 = 4 + 2 * j + 3 by omega,
        hpow1, hpow2, hpow3, hpow4]
      ring
    rw [hnum_succ, ih, hden_succ]
    ring

/-- Forward-closed trap in $D_{100}$: $\{44, 48, 16, 49, 5, 35, 45, 15, 38, 46\}$ contains $44$,
excludes $0$, and is closed under every transition of `transducerStep 100`. -/
theorem hundred_branch_44_closed :
    (44 : ℕ) ∈ ({44, 48, 16, 49, 5, 35, 45, 15, 38, 46} : Finset ℕ) ∧
      (0 : ℕ) ∉ ({44, 48, 16, 49, 5, 35, 45, 15, 38, 46} : Finset ℕ) ∧
      ∀ v ∈ ({44, 48, 16, 49, 5, 35, 45, 15, 38, 46} : Finset ℕ),
        ∀ pb qb w, transducerStep 100 v w pb qb →
          w ∈ ({44, 48, 16, 49, 5, 35, 45, 15, 38, 46} : Finset ℕ) := by
  have hnext :
      ∀ v ∈ ({44, 48, 16, 49, 5, 35, 45, 15, 38, 46} : Finset ℕ), ∀ qb : Bool,
        transducerNextCarry 100 v qb ∈
          ({44, 48, 16, 49, 5, 35, 45, 15, 38, 46} : Finset ℕ) := by
    decide
  refine ⟨by decide, by decide, fun v hv pb qb w hstep ↦ ?_⟩
  rw [transducerNextCarry_eq_of_transducerStep hstep]
  exact hnext v hv qb

private lemma not_isValidTransducerTrace_100_44_0 (tr : List (Bool × Bool)) :
    ¬ IsValidTransducerTrace 100 44 0 tr := by
  have hreach : ∀ (r : List (Bool × Bool)) (v : ℕ),
      v ∈ ({44, 48, 16, 49, 5, 35, 45, 15, 38, 46} : Finset ℕ) →
      IsValidTransducerTrace 100 v 0 r →
      0 ∈ ({44, 48, 16, 49, 5, 35, 45, 15, 38, 46} : Finset ℕ) := by
    intro r
    induction r with
    | nil =>
      intro v hv hr
      rw [isValidTransducerTrace_nil] at hr
      exact hr ▸ hv
    | cons st rs ih =>
      intro v hv hr
      rcases st with ⟨pb, qb⟩
      obtain ⟨w, hstep, hrs⟩ := hr
      exact ih w (hundred_branch_44_closed.2.2 v hv pb qb w hstep) hrs
  intro htr
  exact hundred_branch_44_closed.2.1 (hreach tr 44 hundred_branch_44_closed.1 htr)

private def hundredLoopTrace : ℕ → List (Bool × Bool)
  | 0 => []
  | j + 1 => (true, true) :: (true, false) :: hundredLoopTrace j

private def hundredTrace (j : ℕ) : List (Bool × Bool) :=
  [(true, true), (false, false), (false, true), (true, false)] ++
    hundredLoopTrace j ++ [(false, false), (true, false), (true, false)]

private lemma length_hundredLoopTrace (j : ℕ) : (hundredLoopTrace j).length = 2 * j := by
  induction j with
  | zero => simp [hundredLoopTrace]
  | succ j ih => simp [hundredLoopTrace, ih]; omega

private lemma isValidTransducerTrace_hundredLoopTrace (j : ℕ) :
    IsValidTransducerTrace 100 12 12 (hundredLoopTrace j) := by
  induction j with
  | zero => simp [hundredLoopTrace]
  | succ j ih =>
    have htwo : IsValidTransducerTrace 100 12 12 [(true, true), (true, false)] := by decide
    simpa [hundredLoopTrace] using
      (isValidTransducerTrace_append 100 12 12 [(true, true), (true, false)]
        (hundredLoopTrace j)).mpr ⟨12, htwo, ih⟩

private lemma traceCarries_hundredLoopTrace_suf (j : ℕ) :
    ∀ u ∈ traceCarries 100 12
        (hundredLoopTrace j ++ [(false, false), (true, false), (true, false)]),
      u ≠ 0 := by
  induction j with
  | zero =>
    intro u hu
    have hlist :
        traceCarries 100 12
          (hundredLoopTrace 0 ++ [(false, false), (true, false), (true, false)]) = [4, 1] := by
      decide
    rw [hlist] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    omega
  | succ j ih =>
    intro u hu
    have hsplit :
        hundredLoopTrace (j + 1) ++ [(false, false), (true, false), (true, false)] =
          [(true, true), (true, false)] ++
            (hundredLoopTrace j ++ [(false, false), (true, false), (true, false)]) := rfl
    have htwo : IsValidTransducerTrace 100 12 12 [(true, true), (true, false)] := by decide
    have hne :
        hundredLoopTrace j ++ [(false, false), (true, false), (true, false)] ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [hsplit, traceCarries_append (List.cons_ne_nil _ _) hne htwo] at hu
    have hcar_two : traceCarries 100 12 [(true, true), (true, false)] = [37] := by decide
    rw [hcar_two] at hu
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with (rfl | rfl) | hu'
    · decide
    · decide
    · exact ih u hu'

private lemma bitsToPoly_hundredLoopTrace_fst (j : ℕ) :
    bitsToPoly ((hundredLoopTrace j).map Prod.fst) =
      ∑ k ∈ Finset.range (2 * j), (X : ℤ[X]) ^ k := by
  induction j with
  | zero => simp [hundredLoopTrace]
  | succ j ih =>
    rw [hundredLoopTrace, List.map_cons, List.map_cons, bitsToPoly_cons, bitsToPoly_cons, ih]
    simp only [↓reduceIte, map_one]
    have hmul :
        1 + X * (1 + X * ∑ k ∈ Finset.range (2 * j), (X : ℤ[X]) ^ k) =
          1 + X + ∑ k ∈ Finset.range (2 * j), (X : ℤ[X]) ^ (k + 2) := by
      rw [mul_add, mul_one, ← add_assoc, ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_two, ← pow_add, add_comm]
    have hsum :
        ∑ k ∈ Finset.range (2 * (j + 1)), (X : ℤ[X]) ^ k =
          1 + X + ∑ k ∈ Finset.range (2 * j), (X : ℤ[X]) ^ (k + 2) := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
        Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [pow_zero, add_assoc]
      ring
    rw [hmul, hsum]

private lemma bitsToPoly_hundredLoopTrace_snd (j : ℕ) :
    bitsToPoly ((hundredLoopTrace j).map Prod.snd) =
      ∑ i ∈ Finset.range j, (X : ℤ[X]) ^ (2 * i) := by
  induction j with
  | zero => simp [hundredLoopTrace]
  | succ j ih =>
    rw [hundredLoopTrace, List.map_cons, List.map_cons, bitsToPoly_cons, bitsToPoly_cons, ih]
    simp only [↓reduceIte, Bool.false_eq_true, map_one, map_zero, zero_add]
    have hmul :
        1 + X * (X * ∑ i ∈ Finset.range j, (X : ℤ[X]) ^ (2 * i)) =
          1 + ∑ i ∈ Finset.range j, (X : ℤ[X]) ^ (2 * (i + 1)) := by
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_two, ← pow_add]
      congr 1
      omega
    have hsum :
        ∑ i ∈ Finset.range (j + 1), (X : ℤ[X]) ^ (2 * i) =
          1 + ∑ i ∈ Finset.range j, (X : ℤ[X]) ^ (2 * (i + 1)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hmul, hsum]

private lemma sum_Ico_X_pow_eq (a m : ℕ) :
    ∑ k ∈ Finset.Ico a (a + m), (X : ℤ[X]) ^ k =
      X ^ a * ∑ k ∈ Finset.range m, (X : ℤ[X]) ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega : a ≤ a + m),
      Finset.sum_range_succ, ih, mul_add, ← pow_add]

private lemma bitsToPoly_hundredTrace_fst (j : ℕ) :
    bitsToPoly ((hundredTrace j).map Prod.fst) = hundredNum j := by
  let pre : List (Bool × Bool) := [(true, true), (false, false), (false, true), (true, false)]
  let suf : List (Bool × Bool) := [(false, false), (true, false), (true, false)]
  have htr : hundredTrace j = pre ++ (hundredLoopTrace j ++ suf) := by
    simp [hundredTrace, pre, suf]
  rw [htr, List.map_append, List.map_append, bitsToPoly_append, bitsToPoly_append,
    bitsToPoly_hundredLoopTrace_fst]
  have hpre : bitsToPoly (pre.map Prod.fst) = 1 + X ^ 3 := by
    simp [pre, bitsToPoly_cons, bitsToPoly_nil]; ring
  have hsuf : bitsToPoly (suf.map Prod.fst) = X + X ^ 2 := by
    simp [suf, bitsToPoly_cons, bitsToPoly_nil]; ring
  have hlen1 : (pre.map Prod.fst).length = 4 := by simp [pre]
  have hlen2 : ((hundredLoopTrace j).map Prod.fst).length = 2 * j := by
    rw [List.length_map, length_hundredLoopTrace]
  rw [hpre, hsuf, hlen1, hlen2, mul_add, ← mul_assoc, ← pow_add]
  have hsum_Ico :
      X ^ 4 * ∑ k ∈ Finset.range (2 * j), (X : ℤ[X]) ^ k =
        ∑ k ∈ Finset.Ico 4 (4 + 2 * j), (X : ℤ[X]) ^ k :=
    (sum_Ico_X_pow_eq 4 (2 * j)).symm
  have hpow1 : (X : ℤ[X]) ^ (4 + 2 * j) * X = X ^ (4 + 2 * j + 1) := by rw [pow_succ]
  have hpow2 : (X : ℤ[X]) ^ (4 + 2 * j) * X ^ 2 = X ^ (4 + 2 * j + 2) := by rw [← pow_add]
  rw [hsum_Ico, mul_add, hpow1, hpow2, hundredNum_def]
  ring

private lemma sum_Ico_hundredDen_eq (j : ℕ) :
    X ^ 4 * ∑ i ∈ Finset.range j, (X : ℤ[X]) ^ (2 * i) =
      ∑ i ∈ Finset.Ico 1 (j + 1), (X : ℤ[X]) ^ (2 + 2 * i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1),
      ← pow_add]
    congr 2
    omega

private lemma bitsToPoly_hundredTrace_snd (j : ℕ) :
    bitsToPoly ((hundredTrace j).map Prod.snd) = hundredDen j := by
  let pre : List (Bool × Bool) := [(true, true), (false, false), (false, true), (true, false)]
  let suf : List (Bool × Bool) := [(false, false), (true, false), (true, false)]
  have htr : hundredTrace j = pre ++ (hundredLoopTrace j ++ suf) := by
    simp [hundredTrace, pre, suf]
  rw [htr, List.map_append, List.map_append, bitsToPoly_append, bitsToPoly_append,
    bitsToPoly_hundredLoopTrace_snd]
  have hpre : bitsToPoly (pre.map Prod.snd) = 1 + X ^ 2 := by
    simp [pre, bitsToPoly_cons, bitsToPoly_nil]; ring
  have hsuf : bitsToPoly (suf.map Prod.snd) = 0 := by
    simp [suf, bitsToPoly_cons, bitsToPoly_nil]
  have hlen1 : (pre.map Prod.snd).length = 4 := by simp [pre]
  rw [hpre, hsuf, hlen1, mul_zero, add_zero, sum_Ico_hundredDen_eq, hundredDen_def]
  ring

private lemma transducerStep_100_eq {v w : ℕ} {pb qb : Bool}
    (h : transducerStep 100 v w pb qb) :
    100 * qb.toNat + v = pb.toNat + 3 * w :=
  (transducerStep_iff_eq (by decide)).mp h

private lemma transducerStep_100_12 {w : ℕ} {pb qb : Bool} (h : transducerStep 100 12 w pb qb) :
    (pb = false ∧ qb = false ∧ w = 4) ∨ (pb = true ∧ qb = true ∧ w = 37) := by
  have heq := transducerStep_100_eq h
  cases pb <;> cases qb <;> simp at heq <;>
    first | exact Or.inl ⟨rfl, rfl, by omega⟩ | exact Or.inr ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_100_33 {w : ℕ} {pb qb : Bool} (h : transducerStep 100 33 w pb qb) :
    (pb = false ∧ qb = false ∧ w = 11) ∨ (pb = true ∧ qb = true ∧ w = 44) := by
  have heq := transducerStep_100_eq h
  cases pb <;> cases qb <;> simp at heq <;>
    first | exact Or.inl ⟨rfl, rfl, by omega⟩ | exact Or.inr ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_100_11 {w : ℕ} {pb qb : Bool} (h : transducerStep 100 11 w pb qb) :
    pb = false ∧ qb = true ∧ w = 37 := by
  have heq := transducerStep_100_eq h
  cases pb <;> cases qb <;> simp at heq <;> first | exact ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_100_37 {w : ℕ} {pb qb : Bool} (h : transducerStep 100 37 w pb qb) :
    pb = true ∧ qb = false ∧ w = 12 := by
  have heq := transducerStep_100_eq h
  cases pb <;> cases qb <;> simp at heq <;> first | exact ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_100_4 {w : ℕ} {pb qb : Bool} (h : transducerStep 100 4 w pb qb) :
    pb = true ∧ qb = false ∧ w = 1 := by
  have heq := transducerStep_100_eq h
  cases pb <;> cases qb <;> simp at heq <;> first | exact ⟨rfl, rfl, by omega⟩ | omega

private lemma transducerStep_100_1 {w : ℕ} {pb qb : Bool} (h : transducerStep 100 1 w pb qb) :
    pb = true ∧ qb = false ∧ w = 0 := by
  have heq := transducerStep_100_eq h
  cases pb <;> cases qb <;> simp at heq <;> first | exact ⟨rfl, rfl, by omega⟩ | omega

private lemma hundred_tail_classification :
    ∀ (tr : List (Bool × Bool)),
      IsValidTransducerTrace 100 12 0 tr →
      0 ∉ traceCarries 100 12 tr →
      ∃ j : ℕ, tr = hundredLoopTrace j ++ [(false, false), (true, false), (true, false)] := by
  intro tr
  induction hlen : tr.length using Nat.strong_induction_on generalizing tr with
  | ind n ih =>
    intro hvalid hno0
    cases tr with
    | nil =>
      rw [isValidTransducerTrace_nil] at hvalid
      omega
    | cons s₁ r₁ =>
      rcases s₁ with ⟨pb₁, qb₁⟩
      obtain ⟨w₁, hstep₁, hr₁⟩ := hvalid
      rcases transducerStep_100_12 hstep₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · cases r₁ with
        | nil => rw [isValidTransducerTrace_nil] at hr₁; omega
        | cons s₂ r₂ =>
          rcases s₂ with ⟨pb₂, qb₂⟩
          obtain ⟨w₂, hstep₂, hr₂⟩ := hr₁
          rcases transducerStep_100_4 hstep₂ with ⟨rfl, rfl, rfl⟩
          cases r₂ with
          | nil => rw [isValidTransducerTrace_nil] at hr₂; omega
          | cons s₃ r₃ =>
            rcases s₃ with ⟨pb₃, qb₃⟩
            obtain ⟨w₃, hstep₃, hr₃⟩ := hr₂
            rcases transducerStep_100_1 hstep₃ with ⟨rfl, rfl, rfl⟩
            cases r₃ with
            | nil => exact ⟨0, rfl⟩
            | cons s₄ r₄ =>
              exfalso
              have hpre3 :
                  IsValidTransducerTrace 100 12 0 [(false, false), (true, false), (true, false)] :=
                by decide
              have hvalid_full :
                  IsValidTransducerTrace 100 12 0
                    ([(false, false), (true, false), (true, false)] ++ s₄ :: r₄) :=
                (isValidTransducerTrace_append 100 12 0 _ _).mpr ⟨0, hpre3, hr₃⟩
              have h0_mem :
                  0 ∈ traceCarries 100 12
                    ([(false, false), (true, false), (true, false)] ++ s₄ :: r₄) :=
                (mem_traceCarries_iff_split hvalid_full).mpr
                  ⟨[(false, false), (true, false), (true, false)], s₄ :: r₄,
                    List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl, hpre3, hr₃⟩
              exact hno0 h0_mem
      · cases r₁ with
        | nil => rw [isValidTransducerTrace_nil] at hr₁; omega
        | cons s₂ r₂ =>
          rcases s₂ with ⟨pb₂, qb₂⟩
          obtain ⟨w₂, hstep₂, hr₂⟩ := hr₁
          rcases transducerStep_100_37 hstep₂ with ⟨rfl, rfl, rfl⟩
          have hr₂_ne : r₂ ≠ [] := by
            intro h0
            subst h0
            rw [isValidTransducerTrace_nil] at hr₂
            omega
          have hno0₂ : 0 ∉ traceCarries 100 12 r₂ := by
            intro h0_mem
            apply hno0
            have htwo : IsValidTransducerTrace 100 12 12 [(true, true), (true, false)] := by
              decide
            rw [show (true, true) :: (true, false) :: r₂ =
                [(true, true), (true, false)] ++ r₂ from rfl,
              traceCarries_append (List.cons_ne_nil _ _) hr₂_ne htwo]
            simp [h0_mem]
          have hlt : r₂.length < n := by
            rw [← hlen]
            simp
          obtain ⟨j, hj⟩ := ih r₂.length hlt r₂ rfl hr₂ hno0₂
          exact ⟨j + 1, by rw [hundredLoopTrace, hj]; rfl⟩

/-- **Classification of indecomposable representations of $100$**: $(p, q)$ is an indecomposable
representation of $100$ if and only if $p = p_j$ and $q = q_j$ for some $j \in \mathbb{N}$. -/
theorem isIndecomposableRep_hundred_iff (p q : ℤ[X]) :
    IsIndecomposableRep 100 p q ↔ ∃ j : ℕ, p = hundredNum j ∧ q = hundredDen j := by
  constructor
  · rintro ⟨_, _, tr, ⟨hhead, htrace, hno0⟩, hp_tr, hq_tr⟩
    change IsValidTransducerTrace 100 0 0 tr at htrace
    change 0 ∉ traceCarries 100 0 tr at hno0
    cases tr with
    | nil => simp at hhead
    | cons s₀ r₀ =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨w₀, hstep₀, hr₀⟩ := htrace
      have hstep₀_copy := hstep₀
      rw [transducerStep_zero_left_iff] at hstep₀
      rcases hstep₀ with ⟨_, hfalse, _⟩ | ⟨rfl, _, _⟩
      · simp at hfalse
      · have hno0₀ : 0 ∉ traceCarries 100 33 r₀ :=
          not_zero_mem_traceCarries_cons hstep₀_copy hno0
        cases r₀ with
        | nil => rw [isValidTransducerTrace_nil] at hr₀; omega
        | cons s₁ r₁ =>
          rcases s₁ with ⟨pb₁, qb₁⟩
          obtain ⟨w₁, hstep₁, hr₁⟩ := hr₀
          rcases transducerStep_100_33 hstep₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · have hno0₁ : 0 ∉ traceCarries 100 11 r₁ :=
              not_zero_mem_traceCarries_cons hstep₁ hno0₀
            cases r₁ with
            | nil => rw [isValidTransducerTrace_nil] at hr₁; omega
            | cons s₂ r₂ =>
              rcases s₂ with ⟨pb₂, qb₂⟩
              obtain ⟨w₂, hstep₂, hr₂⟩ := hr₁
              have hstep₂_copy := hstep₂
              rcases transducerStep_100_11 hstep₂ with ⟨rfl, rfl, rfl⟩
              have hno0₂ : 0 ∉ traceCarries 100 37 r₂ :=
                not_zero_mem_traceCarries_cons hstep₂_copy hno0₁
              cases r₂ with
              | nil => rw [isValidTransducerTrace_nil] at hr₂; omega
              | cons s₃ r₃ =>
                rcases s₃ with ⟨pb₃, qb₃⟩
                obtain ⟨w₃, hstep₃, hr₃⟩ := hr₂
                have hstep₃_copy := hstep₃
                rcases transducerStep_100_37 hstep₃ with ⟨rfl, rfl, rfl⟩
                have hno0₃ : 0 ∉ traceCarries 100 12 r₃ :=
                  not_zero_mem_traceCarries_cons hstep₃_copy hno0₂
                obtain ⟨j, hj⟩ := hundred_tail_classification r₃ hr₃ hno0₃
                have htr_eq :
                    (true, true) :: (false, false) :: (false, true) :: (true, false) :: r₃ =
                      hundredTrace j := by
                  rw [hundredTrace, hj]
                  rfl
                refine ⟨j, ?_, ?_⟩
                · rw [hp_tr, htr_eq, bitsToPoly_hundredTrace_fst]
                · rw [hq_tr, htr_eq, bitsToPoly_hundredTrace_snd]
          · exact absurd hr₁ (not_isValidTransducerTrace_100_44_0 r₁)
  · rintro ⟨j, rfl, rfl⟩
    refine ⟨by decide, by decide, hundredTrace j, ⟨rfl, ?_, ?_⟩,
      (bitsToPoly_hundredTrace_fst j).symm, (bitsToPoly_hundredTrace_snd j).symm⟩
    · change IsValidTransducerTrace 100 0 0 (hundredTrace j)
      have hpre :
          IsValidTransducerTrace 100 0 12
            [(true, true), (false, false), (false, true), (true, false)] := by decide
      have hsuf :
          IsValidTransducerTrace 100 12 0
            [(false, false), (true, false), (true, false)] := by decide
      rw [hundredTrace, List.append_assoc]
      exact (isValidTransducerTrace_append 100 0 0 _ _).mpr
        ⟨12, hpre, (isValidTransducerTrace_append 100 12 0 _ _).mpr
          ⟨12, isValidTransducerTrace_hundredLoopTrace j, hsuf⟩⟩
    · change 0 ∉ traceCarries 100 0 (hundredTrace j)
      have hpre :
          IsValidTransducerTrace 100 0 12
            [(true, true), (false, false), (false, true), (true, false)] := by decide
      have hne :
          hundredLoopTrace j ++ [(false, false), (true, false), (true, false)] ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      rw [hundredTrace, List.append_assoc,
        traceCarries_append (List.cons_ne_nil _ _) hne hpre]
      have hcar_pre :
          traceCarries 100 0 [(true, true), (false, false), (false, true), (true, false)] =
            [33, 11, 37] := by decide
      rw [hcar_pre]
      intro hmem
      rcases List.mem_append.mp hmem with h1 | h2
      · simp at h1
      · exact traceCarries_hundredLoopTrace_suf j 0 h2 rfl

/-- Every indecomposable representation $(p, q)$ of $100$ is universal and satisfies
$p = (X^4 + X^3 - X^2 + 1) q$. -/
theorem hundred_indecomposable_universal {p q : ℤ[X]}
    (h : IsIndecomposableRep 100 p q) :
    IsUniversalRep 100 p q ∧ p = (X ^ 4 + X ^ 3 - X ^ 2 + 1) * q := by
  obtain ⟨j, rfl, rfl⟩ := (isIndecomposableRep_hundred_iff p q).mp h
  have hfac := hundredNum_eq_mul_hundredDen j
  refine ⟨⟨h.toRep, ⟨X ^ 4 + X ^ 3 - X ^ 2 + 1, by rw [hfac, mul_comm]⟩⟩, hfac⟩

/-- Every ternary quotient representation $(p, q)$ of $100$ is universal with polynomial quotient
$X^4 + X^3 - X^2 + 1$; in particular, $100$ has only universal representations. -/
theorem hundred_onlyUniversal :
    HasOnlyUniversalReps 100 ∧
      ∀ p q : ℤ[X], IsTernaryQuotientRep 100 p q → p = (X ^ 4 + X ^ 3 - X ^ 2 + 1) * q := by
  have hall : ∀ p q : ℤ[X], IsTernaryQuotientRep 100 p q →
      IsUniversalRep 100 p q ∧ p = (X ^ 4 + X ^ 3 - X ^ 2 + 1) * q := by
    intro p q hrep
    obtain ⟨w, n, ps, qs, -, -, hind, -, -, rfl, rfl, -⟩ :=
      exists_sum_indecomposable_of_isTernaryQuotientRep hrep
    have hpq : ∀ j < w, ps j = (X ^ 4 + X ^ 3 - X ^ 2 + 1) * qs j :=
      fun j hj ↦ (hundred_indecomposable_universal (hind j hj)).2
    have hshift := isUniversalRep_sum_shift hpq hrep.1 hrep.2.1
    have heval : (X ^ 4 + X ^ 3 - X ^ 2 + 1 : ℤ[X]).eval 3 = 100 := by
      norm_num [eval_add, eval_sub, eval_pow, eval_X, eval_one]
    rwa [heval] at hshift
  have hex : ∃ p q : ℤ[X], IsTernaryQuotientRep 100 p q :=
    ⟨hundredNum 0, hundredDen 0,
      ((isIndecomposableRep_hundred_iff _ _).mpr ⟨0, rfl, rfl⟩).toRep⟩
  rw [hasOnlyUniversalReps_iff]
  exact ⟨⟨hex, fun p q hrep ↦ (hall p q hrep).1.2⟩, fun p q hrep ↦ (hall p q hrep).2⟩

end RepresentationsOf100

end Papers.arxiv_2308_07252
