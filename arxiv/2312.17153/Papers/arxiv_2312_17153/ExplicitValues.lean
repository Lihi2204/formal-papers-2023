module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, "The $m$th-order Eulerian
   Numbers", arXiv:2312.17153 (v1), https://arxiv.org/abs/2312.17153v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Papers.arxiv_2312_17153.EulerianNumbers

/-!
# Explicit Weak-Composition Values and Boundary Identities for $m$th-Order Eulerian Numbers

This module formalizes Section 4 of Tian-Xiao He, *The $m$th-order Eulerian Numbers*
(`arXiv:2312.17153v1`) under standard Lean axioms, building on the combinatorial definition and
recurrences of `higherEulerian` in `Papers.arxiv_2312_17153.EulerianNumbers`:

1. **Exact weak-composition formula**: Defines `faaDiBrunoTerm` and proves
   `higherEulerian_eq_sum_antidiagonalTuple`, expressing $T^{(m)}_{n, k}$ for $1 \le m$ and
   $0 \le k < n$ as a sum over `Finset.Nat.antidiagonalTuple (k + 1) (n - 1 - k)` of
   $\bigl(\prod_{j = 0}^k (j + 1)^{t_{j + 1}}\bigr) \prod_{r = 1}^k \bigl(m (t_1 + \cdots + t_r)
   + r (m - 1) + 1\bigr)$, together with the classical specialization at $m = 1$
   (`higherEulerian_one_eq_sum_antidiagonalTuple`, `eulerianNumber_eq_sum_antidiagonalTuple`).
2. **Worked compositions**: Expands `Finset.Nat.antidiagonalTuple 3 2` into its $6$ compositions and
   evaluates $T^{(3)}_{5, 2} = 786$ and $T^{(4)}_{5, 2} = 1440$ directly from the formula.
3. **Boundary and second-column closed forms**: Derives $T^{(m)}_{n, n - 1} =
   \prod_{r = 0}^{n - 2} ((r + 1)(m - 1) + 1)$ (`higherEulerian_pred`,
   `higherEulerian_pred_eq_prod_Icc`, `higherEulerian_pred_eq_mul_prod_Icc`) and
   $T^{(m)}_{n, 1} = m (2^n - n - 1)$ over both $\mathbb{N}$ and $\mathbb{Z}$ for all
   $m, n \in \mathbb{N}$ (`higherEulerian_one_right_col`, `higherEulerian_one_right_col_int`).
4. **Order-shift row-sum identity and combinatorial insertion**: Proves
   $\sum_{k = 0}^{n - 1} T^{(m - 1)}_{n, k} = T^{(m)}_{n, n - 1}$ for all $1 \le m$ and $1 \le n$
   (`sum_higherEulerian_pred_order_eq_pred`, with sharpness witnesses at $m = 0$ and $n = 0$), and
   formalizes `insertTwoOne` giving a bijection from `stirlingPermFinset (m - 1) 2` onto the
   single-descent subset of `stirlingPermFinset m 2` (and in particular the explicit $m = 3, n = 2$
   example from `[1, 1, 2, 2]`, `[2, 2, 1, 1]`, `[2, 1, 1, 2]` to `[2, 1, 1, 1, 2, 2]`,
   `[2, 2, 2, 1, 1, 1]`, `[2, 2, 1, 1, 1, 2]`).

## Main declarations

* `Papers.arxiv_2312_17153.faaDiBrunoTerm`,
  `Papers.arxiv_2312_17153.higherEulerian_eq_sum_antidiagonalTuple`,
  `Papers.arxiv_2312_17153.higherEulerian_one_eq_sum_antidiagonalTuple`,
  `Papers.arxiv_2312_17153.eulerianNumber_eq_sum_antidiagonalTuple`: Faà di Bruno summand and
  exact weak-composition formula for $T^{(m)}_{n, k}$ and $T^{(1)}_{n, k}$.
* `Papers.arxiv_2312_17153.sum_antidiagonalTuple_three_two`,
  `Papers.arxiv_2312_17153.higherEulerian_three_five_two`,
  `Papers.arxiv_2312_17153.higherEulerian_four_five_two`: explicit $6$-composition verification
  for $T^{(3)}_{5, 2} = 786$ and $T^{(4)}_{5, 2} = 1440$.
* `Papers.arxiv_2312_17153.higherEulerian_pred`,
  `Papers.arxiv_2312_17153.higherEulerian_pred_eq_prod_Icc`,
  `Papers.arxiv_2312_17153.higherEulerian_pred_eq_mul_prod_Icc`,
  `Papers.arxiv_2312_17153.higherEulerian_one_right_col`,
  `Papers.arxiv_2312_17153.higherEulerian_one_right_col_int`: closed forms for $T^{(m)}_{n, n-1}$
  and $T^{(m)}_{n, 1}$.
* `Papers.arxiv_2312_17153.sum_higherEulerian_pred_order_eq_pred`,
  `Papers.arxiv_2312_17153.insertTwoOne`,
  `Papers.arxiv_2312_17153.bijOn_insertTwoOne_stirlingPermFinset_two`,
  `Papers.arxiv_2312_17153.image_insertTwoOne_stirlingPermFinset_two_two`: row-sum to diagonal
  identity and explicit $[2, 1]$-insertion bijection at $n = 2$.

## Source correspondence

- `main.tex` (`arXiv:2312.17153v1`, Section 4):
  - `\label{thm:2.5}`, `\label{2.13-2}` (`main.tex:743-788`): `faaDiBrunoTerm`,
    `higherEulerian_eq_sum_antidiagonalTuple`, `higherEulerian_one_eq_sum_antidiagonalTuple`,
    `eulerianNumber_eq_sum_antidiagonalTuple`.
  - Example 4.2 (`main.tex:790-810`): `sum_antidiagonalTuple_three_two`,
    `higherEulerian_three_five_two`, `higherEulerian_four_five_two` (note that `main.tex:803` has a
    display typo `3t_1+4` and `3(t_1+t_2)+7` in the intermediate summation line, while lines
    804–806 evaluate the true $m = 4$ summand `(4t_1+4)(4(t_1+t_2)+7)` to `1440`).
  - `\label{cor:2.5}`, `\label{2.15}` (`main.tex:813-821`): `higherEulerian_pred`,
    `higherEulerian_pred_eq_prod_Icc`, `higherEulerian_pred_eq_mul_prod_Icc`,
    `higherEulerian_one_right_col`, `higherEulerian_one_right_col_int`.
  - `\label{thm:2.6}`, `\label{2.16}` (`main.tex:823-833`):
    `sum_higherEulerian_pred_order_eq_pred` (note that `main.tex:832` refers to `\eqref{2.16}` as
    `\eqref{2.11}`).
  - Remark 4.1 (`main.tex:835-842`): `mem_stirlingPermFinset_two_iff`,
    `stirlingPermFinset_two_two_eq`, `filter_stirlingPermFinset_two_two_zero`,
    `filter_stirlingPermFinset_two_two_one`, `filter_stirlingPermFinset_three_two_one`,
    `insertTwoOne`, `bijOn_insertTwoOne_stirlingPermFinset_two`,
    `image_insertTwoOne_stirlingPermFinset_two_two`.
-/

@[expose] public section

namespace Papers.arxiv_2312_17153

/-! ### The Faà di Bruno summand and weak-composition helpers -/

/-- The Faà di Bruno summand corresponding to a weak composition `t : Fin (k + 1) → ℕ` in the
exact expansion of `higherEulerian m n k`. -/
def faaDiBrunoTerm (m k : ℕ) (t : Fin (k + 1) → ℕ) : ℕ :=
  (∏ j : Fin (k + 1), (j.val + 1) ^ t j) *
    (∏ r ∈ Finset.range k,
      (m * (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ≤ r), t i) +
        (r + 1) * (m - 1) + 1))

/-- Definitional expansion of `faaDiBrunoTerm`. -/
theorem faaDiBrunoTerm_def (m k : ℕ) (t : Fin (k + 1) → ℕ) :
    faaDiBrunoTerm m k t =
      (∏ j : Fin (k + 1), (j.val + 1) ^ t j) *
        (∏ r ∈ Finset.range k,
          (m * (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ≤ r), t i) +
            (r + 1) * (m - 1) + 1)) := rfl

/-- At `k = 0`, `faaDiBrunoTerm m 0 t` evaluates to `1` for every composition `t : Fin 1 → ℕ`. -/
@[simp, grind =] theorem faaDiBrunoTerm_zero (m : ℕ) (t : Fin 1 → ℕ) :
    faaDiBrunoTerm m 0 t = 1 := by
  simp [faaDiBrunoTerm]

/-- Evaluation of `faaDiBrunoTerm m k` at the zero composition `0`. -/
@[simp, grind =] theorem faaDiBrunoTerm_zero_fun (m k : ℕ) :
    faaDiBrunoTerm m k 0 = ∏ r ∈ Finset.range k, ((r + 1) * (m - 1) + 1) := by
  simp [faaDiBrunoTerm]

/-- Explicit expansion of `faaDiBrunoTerm` at `k = 1` for `1 ≤ m`. -/
theorem faaDiBrunoTerm_one {m : ℕ} (hm : 1 ≤ m) (t : Fin 2 → ℕ) :
    faaDiBrunoTerm m 1 t = 2 ^ t 1 * (m * (t 0 + 1)) := by
  rw [faaDiBrunoTerm_def, Fin.prod_univ_two, Finset.prod_range_one]
  have hfilter : Finset.univ.filter (fun i : Fin 2 ↦ i.val ≤ 0) = {0} := by
    ext i; fin_cases i <;> simp
  rw [hfilter, Finset.sum_singleton]
  simp only [Fin.val_zero, Fin.val_one, zero_add, one_pow, one_mul, one_add_one_eq_two]
  congr 1; rw [mul_add, mul_one]; omega

/-- Explicit expansion of `faaDiBrunoTerm` at `k = 2` for `1 ≤ m`. -/
theorem faaDiBrunoTerm_two {m : ℕ} (hm : 1 ≤ m) (t : Fin 3 → ℕ) :
    faaDiBrunoTerm m 2 t =
      2 ^ t 1 * 3 ^ t 2 * (m * (t 0 + 1) * (m * (t 0 + t 1) + 2 * (m - 1) + 1)) := by
  rw [faaDiBrunoTerm_def, Fin.prod_univ_three, Finset.prod_range_succ, Finset.prod_range_one]
  have hf0 : Finset.univ.filter (fun i : Fin 3 ↦ i.val ≤ 0) = {0} := by
    ext i; fin_cases i <;> simp
  have hf1 : Finset.univ.filter (fun i : Fin 3 ↦ i.val ≤ 1) = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [hf0, hf1, Finset.sum_singleton, Finset.sum_pair (by decide)]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, one_pow, one_mul,
    one_add_one_eq_two]
  have h0 : m * t 0 + (m - 1) + 1 = m * (t 0 + 1) := by rw [mul_add, mul_one]; omega
  rw [h0]

private def incLastTuple {k : ℕ} (t : Fin (k + 2) → ℕ) : Fin (k + 2) → ℕ :=
  fun i ↦ if i = Fin.last (k + 1) then t i + 1 else t i

private lemma incLastTuple_castSucc {k : ℕ} (t : Fin (k + 2) → ℕ) (i : Fin (k + 1)) :
    incLastTuple t i.castSucc = t i.castSucc := by
  simp [incLastTuple, Fin.castSucc_ne_last]

private lemma incLastTuple_last {k : ℕ} (t : Fin (k + 2) → ℕ) :
    incLastTuple t (Fin.last (k + 1)) = t (Fin.last (k + 1)) + 1 := by
  simp [incLastTuple]

private lemma sum_incLastTuple {k : ℕ} (t : Fin (k + 2) → ℕ) :
    ∑ i : Fin (k + 2), incLastTuple t i = (∑ i : Fin (k + 2), t i) + 1 := by
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  rw [incLastTuple_last, Finset.sum_congr rfl fun i _ ↦ incLastTuple_castSucc t i]
  omega

private lemma faaDiBrunoTerm_incLastTuple (m k : ℕ) (t : Fin (k + 2) → ℕ) :
    faaDiBrunoTerm m (k + 1) (incLastTuple t) = (k + 2) * faaDiBrunoTerm m (k + 1) t := by
  rw [faaDiBrunoTerm_def, faaDiBrunoTerm_def, Fin.prod_univ_castSucc,
    Fin.prod_univ_castSucc (f := fun j : Fin (k + 2) ↦ (j.val + 1) ^ t j)]
  have hpow : (∏ j : Fin (k + 1), (j.castSucc.val + 1) ^ incLastTuple t j.castSucc) =
      ∏ j : Fin (k + 1), (j.castSucc.val + 1) ^ t j.castSucc :=
    Finset.prod_congr rfl fun j _ ↦ by rw [incLastTuple_castSucc]
  have hlast : ((Fin.last (k + 1)).val + 1) ^ incLastTuple t (Fin.last (k + 1)) =
      (k + 2) * ((Fin.last (k + 1)).val + 1) ^ t (Fin.last (k + 1)) := by
    rw [incLastTuple_last, Fin.val_last, pow_succ']
  have hsec :
      (∏ r ∈ Finset.range (k + 1),
        (m * (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ i.val ≤ r),
          incLastTuple t i) + (r + 1) * (m - 1) + 1)) =
      ∏ r ∈ Finset.range (k + 1),
        (m * (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ i.val ≤ r), t i) +
          (r + 1) * (m - 1) + 1) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrlt : r < k + 1 := Finset.mem_range.mp hr
    have hsum :
        (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ i.val ≤ r), incLastTuple t i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ i.val ≤ r), t i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i.val ≤ r := (Finset.mem_filter.mp hi).2
      have hne : i ≠ Fin.last (k + 1) := fun h ↦ by
        have hv := congr_arg Fin.val h; rw [Fin.val_last] at hv; omega
      simp [incLastTuple, hne]
    rw [hsum]
  rw [hpow, hlast, hsec]; ring

private lemma filter_le_castSucc_eq {k r : ℕ} (hr : r < k) :
    Finset.univ.filter (fun i : Fin (k + 2) ↦ i.val ≤ r) =
      (Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ≤ r)).map Fin.castSuccEmb := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
  constructor
  · intro hi
    refine ⟨⟨i.val, by omega⟩, by simpa using hi, Fin.ext (by simp)⟩
  · rintro ⟨j, hj, rfl⟩; simpa using hj

private lemma filter_le_last_eq (k : ℕ) :
    Finset.univ.filter (fun i : Fin (k + 2) ↦ i.val ≤ k) =
      (Finset.univ : Finset (Fin (k + 1))).map Fin.castSuccEmb := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
  constructor
  · intro hi
    refine ⟨⟨i.val, by omega⟩, Fin.ext (by simp)⟩
  · rintro ⟨j, rfl⟩; simp [Nat.le_of_lt_succ j.isLt]

private lemma faaDiBrunoTerm_snoc_zero {m n k : ℕ} (hm : 1 ≤ m) (hk : k + 1 ≤ n)
    {s : Fin (k + 1) → ℕ} (hs : ∑ i : Fin (k + 1), s i = n - (k + 1)) :
    faaDiBrunoTerm m (k + 1) (Fin.snoc s 0) = (m * n - k) * faaDiBrunoTerm m k s := by
  rw [faaDiBrunoTerm_def, faaDiBrunoTerm_def, Fin.prod_univ_castSucc, Finset.prod_range_succ]
  have hpow : (∏ j : Fin (k + 1),
      (j.castSucc.val + 1) ^ (Fin.snoc (α := fun _ ↦ ℕ) s 0 j.castSucc)) *
      ((Fin.last (k + 1)).val + 1) ^ (Fin.snoc (α := fun _ ↦ ℕ) s 0 (Fin.last (k + 1))) =
      ∏ j : Fin (k + 1), (j.val + 1) ^ s j := by
    rw [Fin.snoc_last (α := fun _ ↦ ℕ), pow_zero, mul_one]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.val_castSucc]
  have hprod :
      (∏ r ∈ Finset.range k,
        (m * (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ i.val ≤ r),
          Fin.snoc (α := fun _ ↦ ℕ) s 0 i) + (r + 1) * (m - 1) + 1)) =
      ∏ r ∈ Finset.range k,
        (m * (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ≤ r), s i) +
          (r + 1) * (m - 1) + 1) := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [filter_le_castSucc_eq (Finset.mem_range.mp hr), Finset.sum_map]
    simp_rw [Fin.castSuccEmb_apply, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
  have hlast_sum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 2) ↦ i.val ≤ k),
          Fin.snoc (α := fun _ ↦ ℕ) s 0 i) = n - (k + 1) := by
    rw [filter_le_last_eq, Finset.sum_map]
    simp_rw [Fin.castSuccEmb_apply, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
    exact hs
  have hcoeff : m * (n - (k + 1)) + (k + 1) * (m - 1) + 1 = m * n - k := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one]
    have h1 : m * (k + 1) ≤ m * n := Nat.mul_le_mul_left m hk
    have h2 : k + 1 ≤ (k + 1) * m := Nat.le_mul_of_pos_right (k + 1) hm
    rw [mul_comm (k + 1) m] at h2 ⊢
    omega
  rw [hpow, hprod, hlast_sum, hcoeff]; ring

private lemma sum_antidiagonalTuple_filter_last_eq_zero (k d : ℕ)
    (f : (Fin (k + 2) → ℕ) → ℕ) :
    ∑ t ∈ (Finset.Nat.antidiagonalTuple (k + 2) d).filter
        (fun t ↦ t (Fin.last (k + 1)) = 0), f t =
      ∑ s ∈ Finset.Nat.antidiagonalTuple (k + 1) d,
        f (Fin.snoc (α := fun _ ↦ ℕ) s 0) := by
  symm
  refine Finset.sum_nbij' (fun s ↦ Fin.snoc (α := fun _ ↦ ℕ) s 0) Fin.init ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, Fin.snoc_last (α := fun _ ↦ ℕ) 0 s⟩
    rw [Fin.sum_univ_castSucc, Fin.snoc_last (α := fun _ ↦ ℕ), add_zero]
    simp only [Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
    exact Finset.Nat.mem_antidiagonalTuple.mp hs
  · intro t ht
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at ht
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hsum := ht.1
    rw [Fin.sum_univ_castSucc, ht.2, add_zero] at hsum
    simpa [Fin.init] using hsum
  · intro s _; exact Fin.init_snoc (α := fun _ ↦ ℕ) 0 s
  · intro t ht
    rw [Finset.mem_filter] at ht
    simpa [ht.2] using Fin.snoc_init_self (α := fun _ ↦ ℕ) t
  · intro _ _; rfl

private lemma sum_antidiagonalTuple_filter_last_ne_zero (k d : ℕ)
    (f : (Fin (k + 2) → ℕ) → ℕ) :
    ∑ t ∈ (Finset.Nat.antidiagonalTuple (k + 2) (d + 1)).filter
        (fun t ↦ t (Fin.last (k + 1)) ≠ 0), f t =
      ∑ t ∈ Finset.Nat.antidiagonalTuple (k + 2) d, f (incLastTuple t) := by
  symm
  refine Finset.sum_nbij' incLastTuple
      (fun t i ↦ if i = Fin.last (k + 1) then t i - 1 else t i) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, ?_⟩
    · rw [sum_incLastTuple, Finset.Nat.mem_antidiagonalTuple.mp ht]
    · rw [incLastTuple_last]; omega
  · intro t ht
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at ht
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hsum := ht.1
    rw [Fin.sum_univ_castSucc] at hsum ⊢
    have hs : (∑ i : Fin (k + 1),
        (if i.castSucc = Fin.last (k + 1) then t i.castSucc - 1 else t i.castSucc)) =
        ∑ i : Fin (k + 1), t i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Fin.castSucc_ne_last]
    rw [hs]; simp only [↓reduceIte]; have hne := ht.2; omega
  · intro t _
    funext i
    simp only [incLastTuple]
    split_ifs <;> omega
  · intro t ht
    have hne : t (Fin.last (k + 1)) ≠ 0 := (Finset.mem_filter.mp ht).2
    funext i
    simp only [incLastTuple]
    split_ifs with h
    · subst h; omega
    · rfl
  · intro _ _; rfl

/-! ### Exact weak-composition formula for $m$th-order Eulerian numbers -/

/-- Exact weak-composition formula for $m$th-order Eulerian numbers: for $1 \le m$ and $k < n$,
`higherEulerian m n k` equals the sum of `faaDiBrunoTerm m k t` over all `(k + 1)`-tuples `t` of
nonnegative integers summing to `n - 1 - k`. -/
theorem higherEulerian_eq_sum_antidiagonalTuple {m n k : ℕ} (hm : 1 ≤ m) (hk : k < n) :
    higherEulerian m n k =
      ∑ t ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - 1 - k), faaDiBrunoTerm m k t := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl : k = 0 := by omega
      simp [Finset.Nat.antidiagonalTuple_zero_right]
    | succ n' =>
      set n := n' + 1
      have hn : 1 ≤ n := Nat.succ_pos n'
      cases k with
      | zero =>
        simp [Finset.Nat.antidiagonalTuple_one]
      | succ k' =>
        have hk'lt : k' < n := by omega
        have hk'le : k' + 1 ≤ n := by omega
        rw [higherEulerian_succ_succ hm hn k']
        have hsplit :
            (∑ t ∈ Finset.Nat.antidiagonalTuple (k' + 2) (n - (k' + 1)),
              faaDiBrunoTerm m (k' + 1) t) =
            (∑ t ∈ (Finset.Nat.antidiagonalTuple (k' + 2) (n - (k' + 1))).filter
              (fun t ↦ t (Fin.last (k' + 1)) ≠ 0), faaDiBrunoTerm m (k' + 1) t) +
            (∑ t ∈ (Finset.Nat.antidiagonalTuple (k' + 2) (n - (k' + 1))).filter
              (fun t ↦ t (Fin.last (k' + 1)) = 0), faaDiBrunoTerm m (k' + 1) t) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm.trans (add_comm _ _)
        have hzero_part :
            (∑ t ∈ (Finset.Nat.antidiagonalTuple (k' + 2) (n - (k' + 1))).filter
              (fun t ↦ t (Fin.last (k' + 1)) = 0), faaDiBrunoTerm m (k' + 1) t) =
            (m * n - k') * higherEulerian m n k' := by
          rw [sum_antidiagonalTuple_filter_last_eq_zero, ih hk'lt,
            show n - 1 - k' = n - (k' + 1) by omega, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsum_s : ∑ i : Fin (k' + 1), s i = n - (k' + 1) :=
            Finset.Nat.mem_antidiagonalTuple.mp hs
          exact faaDiBrunoTerm_snoc_zero hm hk'le hsum_s
        have hne_part :
            (∑ t ∈ (Finset.Nat.antidiagonalTuple (k' + 2) (n - (k' + 1))).filter
              (fun t ↦ t (Fin.last (k' + 1)) ≠ 0), faaDiBrunoTerm m (k' + 1) t) =
            (k' + 2) * higherEulerian m n (k' + 1) := by
          by_cases htop : k' + 1 = n
          · have hzero_len : n - (k' + 1) = 0 := by omega
            rw [hzero_len, higherEulerian_eq_zero_of_le m hn (by omega : n ≤ k' + 1), mul_zero,
              Finset.sum_eq_zero]
            intro t ht
            rw [Finset.mem_filter, Finset.Nat.antidiagonalTuple_zero_right,
              Finset.mem_singleton] at ht
            exfalso; apply ht.2; simp [ht.1]
          · have hk1lt : k' + 1 < n := by omega
            have hd : n - (k' + 1) = (n - 1 - (k' + 1)) + 1 := by omega
            rw [hd, sum_antidiagonalTuple_filter_last_ne_zero, ih hk1lt, Finset.mul_sum]
            exact Finset.sum_congr rfl fun t _ ↦ faaDiBrunoTerm_incLastTuple m k' t
        rw [Nat.add_sub_cancel, hsplit, hzero_part, hne_part]

/-- Specialization of `higherEulerian_eq_sum_antidiagonalTuple` to first-order Eulerian numbers
(`m = 1`). -/
theorem higherEulerian_one_eq_sum_antidiagonalTuple {n k : ℕ} (hk : k < n) :
    higherEulerian 1 n k =
      ∑ t ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - 1 - k),
        (∏ j : Fin (k + 1), (j.val + 1) ^ t j) *
          (∏ r ∈ Finset.range k,
            ((∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ≤ r), t i) + 1)) := by
  rw [higherEulerian_eq_sum_antidiagonalTuple le_rfl hk]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [faaDiBrunoTerm]

/-- Exact weak-composition formula for `Nat.eulerianNumber n k` for `k < n`. -/
theorem eulerianNumber_eq_sum_antidiagonalTuple {n k : ℕ} (hk : k < n) :
    n.eulerianNumber k =
      ∑ t ∈ Finset.Nat.antidiagonalTuple (k + 1) (n - 1 - k),
        (∏ j : Fin (k + 1), (j.val + 1) ^ t j) *
          (∏ r ∈ Finset.range k,
            ((∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val ≤ r), t i) + 1)) := by
  rw [← higherEulerian_one_eq_eulerianNumber]
  exact higherEulerian_one_eq_sum_antidiagonalTuple hk

/-- Sharpness witness showing that the standing assumption `1 ≤ m` cannot be dropped in
`higherEulerian_eq_sum_antidiagonalTuple`: at `m = 0`, `n = 2`, `k = 1`, `higherEulerian 0 2 1 = 0`
whereas the `faaDiBrunoTerm` sum equals `1`. -/
theorem higherEulerian_zero_two_one_ne_sum :
    higherEulerian 0 2 1 ≠
      ∑ t ∈ Finset.Nat.antidiagonalTuple 2 0, faaDiBrunoTerm 0 1 t := by
  have hlhs : higherEulerian 0 2 1 = 0 := by
    rw [higherEulerian_def, stirlingPermFinset_zero_left, Finset.filter_singleton]
    simp
  have hrhs : (∑ t ∈ Finset.Nat.antidiagonalTuple 2 0, faaDiBrunoTerm 0 1 t) = 1 := by
    rw [Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton, faaDiBrunoTerm_zero_fun]
    simp
  omega

/-! ### Worked examples: $T^{(3)}_{5, 2} = 786$ and $T^{(4)}_{5, 2} = 1440$ -/

/-- Explicit list of the six weak compositions of `2` into `3` parts in
`Finset.Nat.antidiagonalTuple 3 2`. -/
theorem antidiagonalTuple_three_two_eq :
    Finset.Nat.antidiagonalTuple 3 2 =
      {![0, 0, 2], ![0, 1, 1], ![0, 2, 0], ![1, 0, 1], ![1, 1, 0], ![2, 0, 0]} := by
  ext t
  rw [Finset.Nat.mem_antidiagonalTuple]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_three]
  constructor
  · intro ht
    have hvec : t = ![t 0, t 1, t 2] := by ext i; fin_cases i <;> rfl
    rw [hvec]
    have ht0 : t 0 = 0 ∨ t 0 = 1 ∨ t 0 = 2 := by omega
    have ht1 : t 1 = 0 ∨ t 1 = 1 ∨ t 1 = 2 := by omega
    have ht2 : t 2 = 0 ∨ t 2 = 1 ∨ t 2 = 2 := by omega
    rcases ht0 with h0 | h0 | h0 <;> rcases ht1 with h1 | h1 | h1 <;>
      rcases ht2 with h2 | h2 | h2
    all_goals
      rw [h0, h1, h2]
      rw [h0, h1, h2] at ht
      first | omega | decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

/-- Six-term expansion of any sum over `Finset.Nat.antidiagonalTuple 3 2`. -/
theorem sum_antidiagonalTuple_three_two (f : (Fin 3 → ℕ) → ℕ) :
    ∑ t ∈ Finset.Nat.antidiagonalTuple 3 2, f t =
      f ![2, 0, 0] + f ![0, 2, 0] + f ![0, 0, 2] +
        f ![1, 1, 0] + f ![1, 0, 1] + f ![0, 1, 1] := by
  rw [antidiagonalTuple_three_two_eq]
  have h1 : ![0, 0, 2] ∉ ({![0, 1, 1], ![0, 2, 0], ![1, 0, 1], ![1, 1, 0], ![2, 0, 0]} :
      Finset (Fin 3 → ℕ)) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h <;> have hc := congr_fun h 1 <;> simp at hc
    · have hc2 := congr_fun h 0; simp at hc2
    · have hc2 := congr_fun h 0; simp at hc2
  have h2 : ![0, 1, 1] ∉ ({![0, 2, 0], ![1, 0, 1], ![1, 1, 0], ![2, 0, 0]} :
      Finset (Fin 3 → ℕ)) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h <;> have hc := congr_fun h 1 <;> simp at hc
    · have hc2 := congr_fun h 0; simp at hc2
  have h3 : ![0, 2, 0] ∉ ({![1, 0, 1], ![1, 1, 0], ![2, 0, 0]} : Finset (Fin 3 → ℕ)) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> have hc := congr_fun h 0 <;> simp at hc
  have h4 : ![1, 0, 1] ∉ ({![1, 1, 0], ![2, 0, 0]} : Finset (Fin 3 → ℕ)) := by
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> have hc := congr_fun h 1 <;> simp at hc
    · have hc2 := congr_fun h 0; simp at hc2
  have h5 : ![1, 1, 0] ≠ ![2, 0, 0] := fun h ↦ by have hc := congr_fun h 0; simp at hc
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_pair h5]
  ring

/-- Individual Faà di Bruno summands for `m = 3`, `k = 2`, `n = 5` across the six weak compositions
of `2` into `3` parts. -/
theorem faaDiBrunoTerm_three_two_values :
    faaDiBrunoTerm 3 2 ![2, 0, 0] = 99 ∧ faaDiBrunoTerm 3 2 ![0, 2, 0] = 132 ∧
      faaDiBrunoTerm 3 2 ![0, 0, 2] = 135 ∧ faaDiBrunoTerm 3 2 ![1, 1, 0] = 132 ∧
      faaDiBrunoTerm 3 2 ![1, 0, 1] = 144 ∧ faaDiBrunoTerm 3 2 ![0, 1, 1] = 144 := by
  simp [faaDiBrunoTerm_two (by decide : 1 ≤ 3)]

/-- Worked example `T^{(3)}_{5, 2} = 786`, evaluated directly from the weak-composition formula. -/
theorem higherEulerian_three_five_two : higherEulerian 3 5 2 = 786 := by
  rw [higherEulerian_eq_sum_antidiagonalTuple (by decide : 1 ≤ 3) (by decide : 2 < 5)]
  change ∑ t ∈ Finset.Nat.antidiagonalTuple 3 2, faaDiBrunoTerm 3 2 t = 786
  rw [sum_antidiagonalTuple_three_two]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := faaDiBrunoTerm_three_two_values
  rw [h1, h2, h3, h4, h5, h6]

/-- Individual Faà di Bruno summands for `m = 4`, `k = 2`, `n = 5` across the six weak compositions
of `2` into `3` parts. -/
theorem faaDiBrunoTerm_four_two_values :
    faaDiBrunoTerm 4 2 ![2, 0, 0] = 180 ∧ faaDiBrunoTerm 4 2 ![0, 2, 0] = 240 ∧
      faaDiBrunoTerm 4 2 ![0, 0, 2] = 252 ∧ faaDiBrunoTerm 4 2 ![1, 1, 0] = 240 ∧
      faaDiBrunoTerm 4 2 ![1, 0, 1] = 264 ∧ faaDiBrunoTerm 4 2 ![0, 1, 1] = 264 := by
  simp [faaDiBrunoTerm_two (by decide : 1 ≤ 4)]

/-- Worked example `T^{(4)}_{5, 2} = 1440`, evaluated directly from the weak-composition formula. -/
theorem higherEulerian_four_five_two : higherEulerian 4 5 2 = 1440 := by
  rw [higherEulerian_eq_sum_antidiagonalTuple (by decide : 1 ≤ 4) (by decide : 2 < 5)]
  change ∑ t ∈ Finset.Nat.antidiagonalTuple 3 2, faaDiBrunoTerm 4 2 t = 1440
  rw [sum_antidiagonalTuple_three_two]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := faaDiBrunoTerm_four_two_values
  rw [h1, h2, h3, h4, h5, h6]

/-! ### Diagonal and second-column closed forms -/

/-- Main-diagonal closed form: for `1 ≤ m` and `1 ≤ n`,
`T^{(m)}_{n, n - 1} = ∏ r ∈ Finset.range (n - 1), ((r + 1) * (m - 1) + 1)`. -/
theorem higherEulerian_pred {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    higherEulerian m n (n - 1) = ∏ r ∈ Finset.range (n - 1), ((r + 1) * (m - 1) + 1) := by
  rw [higherEulerian_eq_sum_antidiagonalTuple hm (by omega : n - 1 < n),
    show n - 1 - (n - 1) = 0 by omega, Finset.Nat.antidiagonalTuple_zero_right,
    Finset.sum_singleton, faaDiBrunoTerm_zero_fun]

/-- Equivalent `Finset.Icc 1 (n - 1)` product form of `higherEulerian_pred`. -/
theorem higherEulerian_pred_eq_prod_Icc {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    higherEulerian m n (n - 1) = ∏ r ∈ Finset.Icc 1 (n - 1), (r * (m - 1) + 1) := by
  rw [higherEulerian_pred hm hn]
  have hinj : ∀ a ∈ Finset.range (n - 1), ∀ b ∈ Finset.range (n - 1),
      a + 1 = b + 1 → a = b := fun _ _ _ _ h ↦ Nat.succ.inj h
  refine Finset.prod_bij (fun r _ ↦ r + 1) ?_ hinj ?_ (fun _ _ ↦ rfl)
  · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
  · intro r hr; rw [Finset.mem_Icc] at hr
    exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Peeled first-factor product form for `higherEulerian m n (n - 1)` when `1 ≤ m` and `2 ≤ n`:
`higherEulerian m n (n - 1) = m * ∏ r ∈ Finset.Icc 2 (n - 1), (r * (m - 1) + 1)`. -/
theorem higherEulerian_pred_eq_mul_prod_Icc {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    higherEulerian m n (n - 1) = m * ∏ r ∈ Finset.Icc 2 (n - 1), (r * (m - 1) + 1) := by
  rw [higherEulerian_pred_eq_prod_Icc hm (by omega : 1 ≤ n)]
  have hIcc : Finset.Icc 1 (n - 1) = insert 1 (Finset.Icc 2 (n - 1)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp), one_mul, Nat.sub_add_cancel hm]

private lemma add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [pow_succ']; omega

private lemma sum_range_succ_mul_two_pow (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (j + 1) * 2 ^ (N - j) = 2 ^ (N + 2) - (N + 2) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hcongr :
        (∑ j ∈ Finset.range (N + 1), (j + 1) * 2 ^ (N + 1 - j)) =
        2 * ∑ j ∈ Finset.range (N + 1), (j + 1) * 2 ^ (N - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show N + 1 - j = (N - j) + 1 by omega, pow_succ']; ring
    rw [hcongr, ih, show N + 1 + 2 = N + 3 by omega, show N + 1 + 1 = N + 2 by omega]
    have hsub : 2 * (2 ^ (N + 2) - (N + 2) - 1) = 2 * 2 ^ (N + 2) - 2 * (N + 2) - 2 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one]
    have hpow : 2 ^ (N + 3) = 2 * 2 ^ (N + 2) := by
      rw [show N + 3 = (N + 2) + 1 by omega, pow_succ']
    have hbound1 : N + 2 + 1 ≤ 2 ^ (N + 2) := add_one_le_two_pow (N + 2)
    have hbound2 : N + 3 + 1 ≤ 2 ^ (N + 3) := add_one_le_two_pow (N + 3)
    rw [hsub, ← hpow]
    omega

/-- At order `m = 0`, every positive-descent Eulerian number vanishes. -/
@[simp, grind =] theorem higherEulerian_zero_left_eq_zero_of_pos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    higherEulerian 0 n k = 0 := by
  rw [higherEulerian_def, stirlingPermFinset_zero_left, Finset.filter_singleton,
    wordDescentCount_nil]
  simp [show ¬ (0 = k) by omega]

/-- Second-column closed form over `ℕ`: for all `m, n : ℕ`,
`higherEulerian m n 1 = m * (2 ^ n - n - 1)`. -/
theorem higherEulerian_one_right_col (m n : ℕ) :
    higherEulerian m n 1 = m * (2 ^ n - n - 1) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [higherEulerian_zero_left_eq_zero_of_pos n le_rfl, zero_mul]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [higherEulerian_def, stirlingPermFinset_zero_right, Finset.filter_singleton,
        wordDescentCount_nil]
      simp
    · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rcases eq_or_lt_of_le hn with rfl | hn2
      · rw [higherEulerian_eq_zero_of_le m le_rfl le_rfl]; simp
      · rw [higherEulerian_eq_sum_antidiagonalTuple hm (by omega : 1 < n),
          Finset.Nat.antidiagonalTuple_two, Finset.sum_map]
        have hcongr :
            (∑ p ∈ Finset.antidiagonal (n - 1 - 1),
              faaDiBrunoTerm m 1 ((piFinTwoEquiv fun _ ↦ ℕ).symm.toEmbedding p)) =
            ∑ p ∈ Finset.antidiagonal (n - 2), m * ((p.1 + 1) * 2 ^ p.2) := by
          rw [show n - 1 - 1 = n - 2 by omega]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          change faaDiBrunoTerm m 1 ![p.1, p.2] = m * ((p.1 + 1) * 2 ^ p.2)
          rw [faaDiBrunoTerm_one hm]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          ring
        rw [hcongr, ← Finset.mul_sum, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
        change m * ∑ j ∈ Finset.range (n - 2 + 1), (j + 1) * 2 ^ (n - 2 - j) =
          m * (2 ^ n - n - 1)
        rw [sum_range_succ_mul_two_pow, show n - 2 + 2 = n by omega]

/-- Second-column closed form over `ℤ`: for all `m, n : ℕ`,
`(higherEulerian m n 1 : ℤ) = (m : ℤ) * ((2 : ℤ) ^ n - (n : ℤ) - 1)`. -/
theorem higherEulerian_one_right_col_int (m n : ℕ) :
    (higherEulerian m n 1 : ℤ) = (m : ℤ) * ((2 : ℤ) ^ n - (n : ℤ) - 1) := by
  rw [higherEulerian_one_right_col m n]
  have hbound : n + 1 ≤ 2 ^ n := add_one_le_two_pow n
  have hz : ((2 ^ n - n - 1 : ℕ) : ℤ) = (2 : ℤ) ^ n - (n : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_pow]
    norm_num
  push_cast
  rw [hz]

/-! ### Diagonal-to-row-sum identity and alternating-pair insertion -/

/-- At order `m = 0` and `1 ≤ n`, the row sum of `higherEulerian 0 n k` equals `1`. -/
theorem sum_higherEulerian_zero_left {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, higherEulerian 0 n k = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ', higherEulerian_zero_right]
  have hzero : (∑ k ∈ Finset.range d, higherEulerian 0 (d + 1) (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ higherEulerian_zero_left_eq_zero_of_pos (d + 1) (by omega)
  rw [hzero, zero_add]

/-- Order-shift row-sum identity: for all `1 ≤ m` and `1 ≤ n`,
`∑ k ∈ Finset.range n, higherEulerian (m - 1) n k = higherEulerian m n (n - 1)`. -/
theorem sum_higherEulerian_pred_order_eq_pred {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, higherEulerian (m - 1) n k = higherEulerian m n (n - 1) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [Nat.sub_self, sum_higherEulerian_zero_left hn, higherEulerian_pred le_rfl hn]
    simp
  · rw [sum_higherEulerian (by omega : 1 ≤ m - 1) hn, higherEulerian_pred hm hn]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.prod_range_succ', zero_mul, zero_add, mul_one]

/-- Sharpness witness at `m = 0`: `sum_higherEulerian_pred_order_eq_pred` fails at `m = 0`,
`n = 2`, where the row sum is `1` and `higherEulerian 0 2 1 = 0`. -/
theorem sum_higherEulerian_pred_order_zero_left_ne :
    ∑ k ∈ Finset.range 2, higherEulerian (0 - 1) 2 k ≠ higherEulerian 0 2 1 := by
  rw [Nat.zero_sub, sum_higherEulerian_zero_left (by decide : 1 ≤ 2),
    higherEulerian_zero_left_eq_zero_of_pos 2 le_rfl]
  decide

/-- Sharpness witness at `n = 0`: `sum_higherEulerian_pred_order_eq_pred` fails at `n = 0`, where
the empty row sum is `0` and `higherEulerian m 0 0 = 1`. -/
theorem sum_higherEulerian_pred_order_zero_right_ne (m : ℕ) :
    ∑ k ∈ Finset.range 0, higherEulerian (m - 1) 0 k ≠ higherEulerian m 0 (0 - 1) := by
  simp

private lemma wordDescentCount_replicate_one_append_two (m n : ℕ) :
    wordDescentCount (List.replicate m 1 ++ List.replicate n 2) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      cases n with
      | zero => simp
      | succ n =>
        rw [List.replicate_one, List.singleton_append, List.replicate_succ,
          wordDescentCount_cons_cons, ite_eq_right (by decide), zero_add, ← List.replicate_succ,
          wordDescentCount_replicate]
    | succ m =>
      rw [List.replicate_succ, List.cons_append, List.replicate_succ, List.cons_append,
        wordDescentCount_cons_cons, ite_eq_right (by decide), zero_add]
      simpa [List.replicate_succ] using ih

private lemma wordDescentCount_replicate_two_append_one_two {a m b : ℕ} (ha : 1 ≤ a)
    (hm : 1 ≤ m) :
    wordDescentCount (List.replicate a 2 ++ List.replicate m 1 ++ List.replicate b 2) = 1 := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  induction a' with
  | zero =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [List.replicate_one, List.singleton_append, List.replicate_succ, List.cons_append,
      List.cons_append, wordDescentCount_cons_cons, ite_eq_left (by decide : 1 < 2)]
    simpa [List.replicate_succ] using wordDescentCount_replicate_one_append_two (m' + 1) b
  | succ a' ih =>
    rw [List.replicate_succ (n := a' + 1), List.cons_append, List.cons_append,
      List.replicate_succ (n := a'), List.cons_append, List.cons_append,
      wordDescentCount_cons_cons, ite_eq_right (by decide : ¬ 2 < 2), zero_add]
    simpa [List.replicate_succ, List.cons_append] using ih

/-- Descent count of the canonical block word `2^a 1^m 2^(m - a)` for `1 ≤ m` and `a ≤ m`: `0` when
`a = 0` and `1` when `1 ≤ a`. -/
theorem wordDescentCount_replicate_two_one_two {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m) :
    wordDescentCount (List.replicate a 2 ++ List.replicate m 1 ++ List.replicate (m - a) 2) =
      if a = 0 then 0 else 1 := by
  split_ifs with ha0
  · subst ha0; simp [wordDescentCount_replicate_one_append_two]
  · exact wordDescentCount_replicate_two_append_one_two (Nat.pos_of_ne_zero ha0) hm

private lemma count_replicate_two_one_two (m a x : ℕ) (ha : a ≤ m) :
    (List.replicate a 2 ++ List.replicate m 1 ++ List.replicate (m - a) 2).count x =
      (if x = 1 then m else 0) + (if x = 2 then m else 0) := by
  rw [List.count_append, List.count_append, List.count_replicate, List.count_replicate,
    List.count_replicate]
  by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;> simp [h1, h2] <;> omega

private lemma getElem_replicate_two_one_two (a m b i : ℕ)
    (hi : i < (List.replicate a 2 ++ List.replicate m 1 ++ List.replicate b 2).length) :
    (List.replicate a 2 ++ List.replicate m 1 ++ List.replicate b 2)[i] =
      if i < a then 2 else if i < a + m then 1 else 2 := by
  simp only [List.getElem_append, List.length_append, List.length_replicate,
    List.getElem_replicate]
  split_ifs <;> rfl

private lemma isStirlingBetween_replicate_two_one_two (m a : ℕ) :
    IsStirlingBetween (List.replicate a 2 ++ List.replicate m 1 ++ List.replicate (m - a) 2) := by
  rw [isStirlingBetween_iff]
  intro u v r hu hv hr huv hvr heq
  rw [getElem_replicate_two_one_two a m (m - a) u hu,
    getElem_replicate_two_one_two a m (m - a) r hr] at heq
  rw [getElem_replicate_two_one_two a m (m - a) u hu,
    getElem_replicate_two_one_two a m (m - a) v hv]
  split_ifs at heq ⊢ <;> omega

/-- Complete classification of `stirlingPermFinset m 2` for every `m : ℕ`: its elements are
precisely `List.replicate a 2 ++ List.replicate m 1 ++ List.replicate (m - a) 2` for `0 ≤ a ≤ m`. -/
theorem mem_stirlingPermFinset_two_iff {m : ℕ} {w : List ℕ} :
    w ∈ stirlingPermFinset m 2 ↔
      ∃ a ≤ m, w = List.replicate a 2 ++ List.replicate m 1 ++ List.replicate (m - a) 2 := by
  constructor
  · intro hw
    rw [mem_stirlingPermFinset_iff] at hw
    obtain ⟨hms, hst⟩ := hw
    have hwlen : w.length = 2 * m := by
      simpa [mul_comm] using congr_arg Multiset.card hms
    have hcount1 : w.count 1 = m := by
      have hc := congr_arg (fun s : Multiset ℕ ↦ s.count 1) hms
      simpa [Multiset.coe_count, count_stirlMultiset] using hc
    have hcount2 : w.count 2 = m := by
      have hc := congr_arg (fun s : Multiset ℕ ↦ s.count 2) hms
      simpa [Multiset.coe_count, count_stirlMultiset] using hc
    have hw12 : ∀ (i : ℕ) (hi : i < w.length), w[i] = 1 ∨ w[i] = 2 := fun i hi ↦ by
      have hmem : w[i] ∈ stirlMultiset m 2 := hms ▸ Multiset.mem_coe.mpr (List.getElem_mem hi)
      have hbd := (mem_stirlMultiset_iff.mp hmem).2
      omega
    rcases eq_or_ne m 0 with rfl | hm0
    · have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨0, le_rfl, by simp [hnil]⟩
    · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
      let S : Finset ℕ := (Finset.range w.length).filter fun i ↦ w[i]! = 1
      have hmemS : ∀ i, i ∈ S ↔ ∃ hi : i < w.length, w[i] = 1 := fun i ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hi, heq⟩; exact ⟨hi, by simpa [hi] using heq⟩
        · rintro ⟨hi, heq⟩; exact ⟨hi, by simpa [hi] using heq⟩
      have hSne : S.Nonempty := by
        have hc1 : 0 < w.count 1 := by omega
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.count_pos_iff.mp hc1)
        exact ⟨i, (hmemS i).mpr ⟨hi, heq⟩⟩
      let a : ℕ := S.min' hSne
      let b : ℕ := S.max' hSne
      have haS := (hmemS a).mp (S.min'_mem hSne)
      have hbS := (hmemS b).mp (S.max'_mem hSne)
      have hab : a ≤ b := S.min'_le b (S.max'_mem hSne)
      have hS_iff : ∀ i, i ∈ S ↔ a ≤ i ∧ i ≤ b := fun i ↦ by
        refine ⟨fun hi ↦ ⟨S.min'_le i hi, S.le_max' i hi⟩, fun ⟨hai, hib⟩ ↦ ?_⟩
        have hiw : i < w.length := lt_of_le_of_lt hib hbS.1
        rw [hmemS]; refine ⟨hiw, ?_⟩
        rcases eq_or_lt_of_le hai with rfl | hlt1
        · exact haS.2
        · rcases eq_or_lt_of_le hib with rfl | hlt2
          · exact hbS.2
          · have hle := (isStirlingBetween_iff.mp hst) a i b haS.1 hiw hbS.1 hlt1 hlt2
              (haS.2.trans hbS.2.symm)
            rcases hw12 i hiw with h1 | h2 <;> omega
      have hS_eq : S = Finset.Icc a b := by ext i; rw [hS_iff, Finset.mem_Icc]
      have hScard : S.card = m := by
        have hcard1 : S.card = ((Finset.univ : Finset (Fin w.length)).filter
            fun i ↦ w[i.val] = 1).card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i, ((hmemS i).mp hi).1⟩) ?_ ?_ ?_
          · intro i hi; simp [((hmemS i).mp hi).2]
          · intro i _ j _ h; exact congr_arg Fin.val h
          · intro i hi
            rw [Finset.mem_filter] at hi
            exact ⟨i.val, (hmemS i.val).mpr ⟨i.isLt, hi.2⟩, Fin.ext rfl⟩
        have hlist : ∀ l : List ℕ,
            ((Finset.univ : Finset (Fin l.length)).filter fun j ↦ l[j.val] = 1).card =
              l.count 1 := fun l ↦ by
          induction l with
          | nil => simp
          | cons c u ih =>
            rw [Finset.card_filter] at ih ⊢
            change (∑ j : Fin (u.length + 1), if (c :: u)[j.val]'j.isLt = 1 then 1 else 0) =
              (c :: u).count 1
            rw [Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
            change (if c = 1 then 1 else 0) +
                (∑ j : Fin u.length, if u[j.val] = 1 then 1 else 0) = (c :: u).count 1
            rw [ih, List.count_cons, add_comm]; simp only [beq_iff_eq]
        rw [hcard1, hlist w, hcount1]
      have hb_eq : b + 1 = a + m := by
        have h := congr_arg Finset.card hS_eq
        rw [hScard, Nat.card_Icc] at h; omega
      have ha_le : a ≤ m := by have hb_lt := hbS.1; omega
      refine ⟨a, ha_le, ?_⟩
      apply List.ext_getElem (by simp [List.length_append, List.length_replicate]; omega)
      intro i hi hi2
      rw [getElem_replicate_two_one_two a m (m - a) i hi2]
      by_cases hia : i < a
      · have hnotS : i ∉ S := fun h ↦ by have := (hS_iff i).mp h; omega
        have hne1 : w[i] ≠ 1 := fun h1 ↦ hnotS ((hmemS i).mpr ⟨hi, h1⟩)
        have h2 : w[i] = 2 := (hw12 i hi).resolve_left hne1
        rw [h2, ite_eq_left hia]
      · by_cases him : i < a + m
        · have hiS : i ∈ S := (hS_iff i).mpr (by omega)
          have h1 : w[i] = 1 := ((hmemS i).mp hiS).2
          rw [h1, ite_eq_right hia, ite_eq_left him]
        · have hnotS : i ∉ S := fun h ↦ by have := (hS_iff i).mp h; omega
          have hne1 : w[i] ≠ 1 := fun h1 ↦ hnotS ((hmemS i).mpr ⟨hi, h1⟩)
          have h2 : w[i] = 2 := (hw12 i hi).resolve_left hne1
          rw [h2, ite_eq_right hia, ite_eq_right him]
  · rintro ⟨a, ha, rfl⟩
    rw [mem_stirlingPermFinset_iff]
    refine ⟨?_, isStirlingBetween_replicate_two_one_two m a⟩
    ext x
    rw [Multiset.coe_count, count_stirlMultiset, count_replicate_two_one_two m a x ha]
    by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;> simp [h1, h2]; omega

/-- Explicit enumeration of `stirlingPermFinset 2 2`: `[1, 1, 2, 2]`, `[2, 2, 1, 1]`, and
`[2, 1, 1, 2]`. -/
theorem stirlingPermFinset_two_two_eq :
    stirlingPermFinset 2 2 = {[1, 1, 2, 2], [2, 2, 1, 1], [2, 1, 1, 2]} := by
  ext w
  rw [mem_stirlingPermFinset_two_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩

/-- The unique zero-descent permutation in `stirlingPermFinset 2 2` is `[1, 1, 2, 2]`. -/
theorem filter_stirlingPermFinset_two_two_zero :
    (stirlingPermFinset 2 2).filter (fun w ↦ wordDescentCount w = 0) = {[1, 1, 2, 2]} := by
  rw [stirlingPermFinset_two_two_eq]
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl | rfl), hd⟩
    · rfl
    · have : wordDescentCount [2, 2, 1, 1] = 1 :=
        wordDescentCount_replicate_two_one_two (m := 2) (a := 2) (by decide) (by decide)
      omega
    · have : wordDescentCount [2, 1, 1, 2] = 1 :=
        wordDescentCount_replicate_two_one_two (m := 2) (a := 1) (by decide) (by decide)
      omega
  · rintro rfl
    refine ⟨Or.inl rfl, ?_⟩
    exact wordDescentCount_replicate_two_one_two (m := 2) (a := 0) (by decide) (by decide)

/-- The two single-descent permutations in `stirlingPermFinset 2 2` are `[2, 2, 1, 1]` and
`[2, 1, 1, 2]`. -/
theorem filter_stirlingPermFinset_two_two_one :
    (stirlingPermFinset 2 2).filter (fun w ↦ wordDescentCount w = 1) =
      {[2, 2, 1, 1], [2, 1, 1, 2]} := by
  rw [stirlingPermFinset_two_two_eq]
  ext w
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨(rfl | rfl | rfl), hd⟩
    · have : wordDescentCount [1, 1, 2, 2] = 0 :=
        wordDescentCount_replicate_two_one_two (m := 2) (a := 0) (by decide) (by decide)
      omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      exact wordDescentCount_replicate_two_one_two (m := 2) (a := 2) (by decide) (by decide)
    · refine ⟨Or.inr (Or.inr rfl), ?_⟩
      exact wordDescentCount_replicate_two_one_two (m := 2) (a := 1) (by decide) (by decide)

/-- The three single-descent permutations in `stirlingPermFinset 3 2` are `[2, 1, 1, 1, 2, 2]`,
`[2, 2, 2, 1, 1, 1]`, and `[2, 2, 1, 1, 1, 2]`. -/
theorem filter_stirlingPermFinset_three_two_one :
    (stirlingPermFinset 3 2).filter (fun w ↦ wordDescentCount w = 1) =
      {[2, 1, 1, 1, 2, 2], [2, 2, 2, 1, 1, 1], [2, 2, 1, 1, 1, 2]} := by
  ext w
  rw [Finset.mem_filter, mem_stirlingPermFinset_two_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hd⟩
    rw [wordDescentCount_replicate_two_one_two (by decide) ha] at hd
    have ha' : a = 1 ∨ a = 2 ∨ a = 3 := by
      by_cases ha0 : a = 0
      · simp [ha0] at hd
      · omega
    rcases ha' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨1, by decide, rfl⟩,
        wordDescentCount_replicate_two_one_two (m := 3) (a := 1) (by decide) (by decide)⟩
    · exact ⟨⟨3, by decide, rfl⟩,
        wordDescentCount_replicate_two_one_two (m := 3) (a := 3) (by decide) (by decide)⟩
    · exact ⟨⟨2, by decide, rfl⟩,
        wordDescentCount_replicate_two_one_two (m := 3) (a := 2) (by decide) (by decide)⟩

/-- Alternating-pair insertion map: inserts `[2, 1]` at the beginning of a word with no descents,
or immediately inside the first descent position `w[j] > w[j + 1]`. -/
def insertTwoOne (w : List ℕ) : List ℕ :=
  match (List.finRange (w.length - 1)).find? (fun j ↦ decide (w[j.val + 1] < w[j.val])) with
  | none => [2, 1] ++ w
  | some j => w.take (j.val + 1) ++ [2, 1] ++ w.drop (j.val + 1)

/-- Definitional expansion of `insertTwoOne`. -/
theorem insertTwoOne_def (w : List ℕ) :
    insertTwoOne w =
      match (List.finRange (w.length - 1)).find? (fun j ↦ decide (w[j.val + 1] < w[j.val])) with
      | none => [2, 1] ++ w
      | some j => w.take (j.val + 1) ++ [2, 1] ++ w.drop (j.val + 1) := rfl

/-- Evaluation of `insertTwoOne` on `[1, 1, 2, 2]`. -/
@[simp] theorem insertTwoOne_one_one_two_two :
    insertTwoOne [1, 1, 2, 2] = [2, 1, 1, 1, 2, 2] := by
  decide

/-- Evaluation of `insertTwoOne` on `[2, 2, 1, 1]`. -/
@[simp] theorem insertTwoOne_two_two_one_one :
    insertTwoOne [2, 2, 1, 1] = [2, 2, 2, 1, 1, 1] := by
  decide

/-- Evaluation of `insertTwoOne` on `[2, 1, 1, 2]`. -/
@[simp] theorem insertTwoOne_two_one_one_two :
    insertTwoOne [2, 1, 1, 2] = [2, 2, 1, 1, 1, 2] := by
  decide

private lemma finRange_split {n a : ℕ} (ha : a < n) :
    List.finRange n =
      (List.finRange a).map (fun x ↦ ⟨x.val, by omega⟩) ++
        ⟨a, ha⟩ :: (List.finRange n).drop (a + 1) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  simp only [List.length_finRange] at hi
  rw [List.getElem_append]
  split_ifs with hlt
  · simp only [List.length_map, List.length_finRange] at hlt
    simp [List.getElem_map, List.getElem_finRange]
  · simp only [List.length_map, List.length_finRange] at hlt
    rw [List.getElem_cons]
    split_ifs with heq
    · simp only [List.length_map, List.length_finRange] at heq
      ext; simp; omega
    · simp only [List.length_map, List.length_finRange] at heq
      simp only [List.length_map, List.length_finRange, List.getElem_drop,
        List.getElem_finRange]
      ext; simp; omega

private lemma insertTwoOne_replicate_two_one_two {m a : ℕ} (hm : 1 ≤ m) (ha : a ≤ m - 1) :
    insertTwoOne (List.replicate a 2 ++ List.replicate (m - 1) 1 ++
        List.replicate (m - 1 - a) 2) =
      List.replicate (a + 1) 2 ++ List.replicate m 1 ++ List.replicate (m - (a + 1)) 2 := by
  set w := List.replicate a 2 ++ List.replicate (m - 1) 1 ++ List.replicate (m - 1 - a) 2
  have hwlen : w.length = 2 * (m - 1) := by
    simp only [w, List.length_append, List.length_replicate]; omega
  rcases eq_or_ne a 0 with rfl | ha0
  · have hnone : (List.finRange (w.length - 1)).find?
        (fun j ↦ decide (w[j.val + 1] < w[j.val])) = none := by
      rw [List.find?_eq_none]
      intro j _
      have hj0 : j.val < (List.replicate 0 2 ++ List.replicate (m - 1) 1 ++
          List.replicate (m - 1 - 0) 2).length := by
        simpa [w] using Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)
      have hj1 : j.val + 1 < (List.replicate 0 2 ++ List.replicate (m - 1) 1 ++
          List.replicate (m - 1 - 0) 2).length := by
        have := j.isLt
        simpa [w] using (by omega : j.val + 1 < w.length)
      simp only [decide_eq_true_eq, not_lt]
      dsimp only [w]
      rw [getElem_replicate_two_one_two 0 (m - 1) (m - 1 - 0) j.val hj0,
        getElem_replicate_two_one_two 0 (m - 1) (m - 1 - 0) (j.val + 1) hj1]
      split_ifs <;> omega
    rw [insertTwoOne_def, hnone]
    change [2, 1] ++ (List.replicate 0 2 ++ List.replicate (m - 1) 1 ++
      List.replicate (m - 1 - 0) 2) = _
    have hcons1 : 1 :: List.replicate (m - 1) 1 = List.replicate m 1 := by
      rw [← List.replicate_succ, show m - 1 + 1 = m by omega]
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.cons_append]
    rw [← List.cons_append, hcons1]
    simp
  · have hm2 : 2 ≤ m := by omega
    have hj_lt : a - 1 < w.length - 1 := by omega
    let j₀ : Fin (w.length - 1) := ⟨a - 1, hj_lt⟩
    have hj₀_eq : j₀.val + 1 = a := by dsimp [j₀]; omega
    have hj₀_len0 : j₀.val < (List.replicate a 2 ++ List.replicate (m - 1) 1 ++
        List.replicate (m - 1 - a) 2).length := by
      simpa [w] using (by have := j₀.isLt; omega : j₀.val < w.length)
    have hj₀_len1 : j₀.val + 1 < (List.replicate a 2 ++ List.replicate (m - 1) 1 ++
        List.replicate (m - 1 - a) 2).length := by
      simpa [w] using (by have := j₀.isLt; omega : j₀.val + 1 < w.length)
    have hget_a1 : w[j₀.val] = 2 := by
      dsimp only [w]
      rw [getElem_replicate_two_one_two a (m - 1) (m - 1 - a) j₀.val hj₀_len0]
      split_ifs <;> omega
    have hget_a : w[j₀.val + 1] = 1 := by
      dsimp only [w]
      rw [getElem_replicate_two_one_two a (m - 1) (m - 1 - a) (j₀.val + 1) hj₀_len1]
      split_ifs <;> omega
    have hsome : (List.finRange (w.length - 1)).find?
        (fun j ↦ decide (w[j.val + 1] < w[j.val])) = some j₀ := by
      rw [List.find?_eq_some_iff_append]
      refine ⟨by rw [hget_a1, hget_a]; decide,
        (List.finRange (a - 1)).map (fun x ↦ ⟨x.val, by omega⟩),
        (List.finRange (w.length - 1)).drop a, ?_, ?_⟩
      · simpa [j₀, show a - 1 + 1 = a by omega] using finRange_split hj_lt
      · intro j hj
        rw [List.mem_map] at hj
        obtain ⟨x, _, rfl⟩ := hj
        have hx1 : x.val + 1 < a := by omega
        have hxlen0 : x.val < (List.replicate a 2 ++ List.replicate (m - 1) 1 ++
            List.replicate (m - 1 - a) 2).length := by
          simpa [w] using (by omega : x.val < w.length)
        have hxlen1 : x.val + 1 < (List.replicate a 2 ++ List.replicate (m - 1) 1 ++
            List.replicate (m - 1 - a) 2).length := by
          simpa [w] using (by omega : x.val + 1 < w.length)
        dsimp only [w]
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
        rw [getElem_replicate_two_one_two a (m - 1) (m - 1 - a) x.val hxlen0,
          getElem_replicate_two_one_two a (m - 1) (m - 1 - a) (x.val + 1) hxlen1]
        split_ifs <;> omega
    rw [insertTwoOne_def, hsome]
    change w.take (j₀.val + 1) ++ [2, 1] ++ w.drop (j₀.val + 1) = _
    rw [hj₀_eq]
    have hlen1 : (List.replicate a 2).length = a := List.length_replicate
    have htake : w.take a = List.replicate a 2 := by
      dsimp [w]
      rw [List.append_assoc, List.take_append_of_le_length (by rw [hlen1]),
        List.take_of_length_le (by rw [hlen1])]
    have hdrop : w.drop a = List.replicate (m - 1) 1 ++ List.replicate (m - 1 - a) 2 := by
      dsimp [w]
      rw [List.append_assoc, List.drop_append_of_le_length (by rw [hlen1]),
        List.drop_of_length_le (by rw [hlen1]), List.nil_append]
    rw [htake, hdrop]
    have hrep2 : List.replicate a 2 ++ [2] = List.replicate (a + 1) 2 := by
      rw [← List.replicate_succ']
    have hrep1 : [1] ++ List.replicate (m - 1) 1 = List.replicate m 1 := by
      rw [List.singleton_append, ← List.replicate_succ, show m - 1 + 1 = m by omega]
    have hsub : m - 1 - a = m - (a + 1) := by omega
    rw [show List.replicate a 2 ++ [2, 1] ++
        (List.replicate (m - 1) 1 ++ List.replicate (m - 1 - a) 2) =
        (List.replicate a 2 ++ [2]) ++ ([1] ++ List.replicate (m - 1) 1) ++
          List.replicate (m - 1 - a) 2 by
      simp [List.append_assoc]]
    rw [hrep2, hrep1, hsub]

/-- Order-shift bijection at `n = 2`: for every `1 ≤ m`, `insertTwoOne` is a bijection from
`stirlingPermFinset (m - 1) 2` onto the single-descent subset of `stirlingPermFinset m 2`. -/
theorem bijOn_insertTwoOne_stirlingPermFinset_two {m : ℕ} (hm : 1 ≤ m) :
    Set.BijOn insertTwoOne
      (stirlingPermFinset (m - 1) 2 : Set (List ℕ))
      {w ∈ stirlingPermFinset m 2 | wordDescentCount w = 1} := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [Finset.mem_coe, mem_stirlingPermFinset_two_iff] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    rw [insertTwoOne_replicate_two_one_two hm ha]
    refine ⟨mem_stirlingPermFinset_two_iff.mpr ⟨a + 1, by omega, rfl⟩, ?_⟩
    exact wordDescentCount_replicate_two_one_two hm (by omega)
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, mem_stirlingPermFinset_two_iff] at hw₁ hw₂
    obtain ⟨a₁, ha₁, rfl⟩ := hw₁
    obtain ⟨a₂, ha₂, rfl⟩ := hw₂
    rw [insertTwoOne_replicate_two_one_two hm ha₁,
      insertTwoOne_replicate_two_one_two hm ha₂] at heq
    have haeq : a₁ = a₂ := by
      have hcount := congr_arg (fun l : List ℕ ↦ l.takeWhile (· = 2) |>.length) heq
      have htw : ∀ b : ℕ, (List.replicate (b + 1) 2 ++ List.replicate m 1 ++
          List.replicate (m - (b + 1)) 2).takeWhile (· = 2) = List.replicate (b + 1) 2 := by
        intro b
        rw [List.append_assoc, List.takeWhile_append]
        have hlen : (List.takeWhile (fun x ↦ decide (x = 2))
            (List.replicate (b + 1) 2)).length = (List.replicate (b + 1) 2).length := by
          simp
        rw [ite_eq_left hlen]
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp [List.replicate_succ]
      rw [htw a₁, htw a₂, List.length_replicate, List.length_replicate] at hcount
      omega
    subst haeq; rfl
  · intro w hw
    obtain ⟨hwmem, hwdesc⟩ := hw
    rw [mem_stirlingPermFinset_two_iff] at hwmem
    obtain ⟨b, hb, rfl⟩ := hwmem
    rw [wordDescentCount_replicate_two_one_two hm hb] at hwdesc
    have hbpos : 1 ≤ b := by
      by_cases hb0 : b = 0
      · simp [hb0] at hwdesc
      · omega
    refine ⟨List.replicate (b - 1) 2 ++ List.replicate (m - 1) 1 ++
        List.replicate (m - 1 - (b - 1)) 2, ?_, ?_⟩
    · rw [Finset.mem_coe, mem_stirlingPermFinset_two_iff]
      exact ⟨b - 1, by omega, rfl⟩
    · rw [insertTwoOne_replicate_two_one_two hm (by omega), show b - 1 + 1 = b by omega]

/-- Explicit `[2, 1]`-insertion image identity at `(m, n) = (3, 2)`: mapping `insertTwoOne` over
`stirlingPermFinset 2 2` yields `(stirlingPermFinset 3 2).filter (fun w ↦ wordDescentCount w = 1)`.
-/
theorem image_insertTwoOne_stirlingPermFinset_two_two :
    (stirlingPermFinset 2 2).image insertTwoOne =
      (stirlingPermFinset 3 2).filter (fun w ↦ wordDescentCount w = 1) := by
  rw [stirlingPermFinset_two_two_eq, filter_stirlingPermFinset_three_two_one]
  simp

end Papers.arxiv_2312_17153
