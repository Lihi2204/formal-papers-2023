module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03011.FjordDiagonals

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Fjord Chains and Diagonal Sum Identities

Constructs the top-right, right-fjord, and bottom-fjord polygonal chains (`fjordTopRight`,
`fjordRight`, `fjordBottom`, `topRightChain`, `rightChain`, `bottomChain`) of the general
two-fjord polygon, proves their vertex counts, `Nodup`, `gridFinset` membership, edge
primitivity, linear monotonicity, and exact squared edge-length sums, and provides `Finset.Ico`
sum-shift identities together with the total `diagPts` cardinality sum.

## Main declarations

* `Papers.arxiv_2311_03011.sum_Ico_diagPts_length`: exact total length of `diagPts n p q c`
  over `5 ≤ c ≤ 2 * n - 2`.
* `Papers.arxiv_2311_03011.fjordTopRight`, `Papers.arxiv_2311_03011.topRightChain`:
  top-right corner and outer right boundary chain.
* `Papers.arxiv_2311_03011.fjordRight`, `Papers.arxiv_2311_03011.rightChain`:
  alternating right-fjord boundary chain.
* `Papers.arxiv_2311_03011.fjordBottom`, `Papers.arxiv_2311_03011.bottomChain`:
  alternating bottom-fjord and lower boundary chain.
* `Papers.arxiv_2311_03011.topRightChain_props`, `Papers.arxiv_2311_03011.rightChain_props`,
  `Papers.arxiv_2311_03011.bottomChain_props`: structural, orientation, and squared-sum
  invariants for the three boundary chains.

## Source correspondence

* `full-grid.tex` Section 3.1 (`lines 288-319`) and Section 3.2
  Proposition 2 (`\label{antras}`, `lines 320-333`).

## Formalization Notes

* None in the boundary chain constructions and invariants for `5 ≤ n`, `1 ≤ p, q ≤ n - 3`.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Sum-shift identities and diagonal vertex count -/

/-- Sum over `List.range' s k` mapped by `f` equals the `Finset.Ico s (s + k)` sum. -/
lemma sum_map_range'_eq_sum_Ico (f : ℕ → ℕ) (s k : ℕ) :
    ((List.range' s k).map f).sum = ∑ c ∈ Finset.Ico s (s + k), f c := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (s + 1),
      show s + (k + 1) = (s + 1) + k by omega, ← Finset.sum_eq_sum_Ico_succ_bot (by omega)]

/-- Shift a sum over `Finset.Ico a b` by subtracting a constant offset `d ≤ a`. -/
lemma sum_Ico_sub_shift (f : ℕ → ℤ) (a b d : ℕ) (hd : d ≤ a) (hab : a ≤ b) :
    ∑ c ∈ Finset.Ico a b, f (c - d) = ∑ k ∈ Finset.Ico (a - d) (b - d), f k :=
  Finset.sum_bij (fun c _ ↦ c - d) (fun _ hc ↦ by rw [Finset.mem_Ico] at hc ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Ico] at h₁ h₂; omega)
    (fun k hk ↦ by rw [Finset.mem_Ico] at hk; exact ⟨k + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by omega⟩) (fun _ _ ↦ rfl)

/-- Reverse-shift a sum over `Finset.Ico a b` via `c ↦ N - c`. -/
lemma sum_Ico_rev_shift (f : ℕ → ℤ) (a b N : ℕ) (hN : b ≤ N + 1) (hab : a ≤ b) :
    ∑ c ∈ Finset.Ico a b, f (N - c) = ∑ k ∈ Finset.Ico (N + 1 - b) (N + 1 - a), f k :=
  Finset.sum_bij (fun c _ ↦ N - c) (fun _ hc ↦ by rw [Finset.mem_Ico] at hc ⊢; omega)
    (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Ico] at h₁ h₂; omega)
    (fun k hk ↦ by rw [Finset.mem_Ico] at hk; exact ⟨N - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by omega⟩) (fun _ _ ↦ rfl)

private lemma two_mul_sum_Ico_linear {n : ℕ} (hn : 5 ≤ n) :
    2 * ∑ c ∈ Finset.Ico 5 (n + 1), ((c : ℤ) - 2) = (n : ℤ) ^ 2 - 3 * n - 4 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]; push_cast; ring

private lemma two_mul_sum_Ico_two_to_n {n : ℕ} (hn : 5 ≤ n) :
    2 * ∑ k ∈ Finset.Ico 2 n, (k : ℤ) = (n : ℤ) ^ 2 - n - 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [Finset.sum_Ico_succ_top (by omega), mul_add, ih]; push_cast; ring

/-- Total number of vertices across all anti-diagonals `5 ≤ c ≤ 2 * n - 2`. -/
lemma sum_Ico_diagPts_length {n p q : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    ∑ c ∈ Finset.Ico 5 (2 * n - 1), ((diagPts n p q c).length : ℤ) =
      (n : ℤ) ^ 2 - 2 * n - 2 - p - q := by
  have hlo : ∑ c ∈ Finset.Ico 5 (n + 1), ((diagPts n p q c).length : ℤ) =
      (∑ c ∈ Finset.Ico 5 (n + 1), ((c : ℤ) - 2)) - ((p : ℤ) - 1) := by
    have heq : ∑ c ∈ Finset.Ico 5 (n + 1), ((diagPts n p q c).length : ℤ) =
        ∑ c ∈ Finset.Ico 5 (n + 1), (((c : ℤ) - 2) - if c ≤ p + 3 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun c hc ↦ by
        rw [Finset.mem_Ico] at hc; rw [diagPts_length hn hp1 hpn hq1 hqn hc.1 (by omega)]
        rw [diagXLo_def, diagXHi_def]; split_ifs <;> omega
    have hind : ∑ c ∈ Finset.Ico 5 (n + 1), (if c ≤ p + 3 then (1 : ℤ) else 0) = (p : ℤ) - 1 := by
      rw [← Finset.sum_filter, Finset.sum_const,
        show (Finset.Ico 5 (n + 1)).filter (· ≤ p + 3) = Finset.Ico 5 (p + 4) by
          ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
        Nat.card_Ico]; simp only [nsmul_eq_mul, mul_one]; omega
    rw [heq, Finset.sum_sub_distrib, hind]
  have hhi : ∑ c ∈ Finset.Ico (n + 1) (2 * n - 1), ((diagPts n p q c).length : ℤ) =
      (∑ k ∈ Finset.Ico 2 n, (k : ℤ)) - q := by
    have heq : ∑ c ∈ Finset.Ico (n + 1) (2 * n - 1), ((diagPts n p q c).length : ℤ) =
        ∑ c ∈ Finset.Ico (n + 1) (2 * n - 1),
          (((2 * n - c : ℕ) : ℤ) - if 2 * n - q - 1 ≤ c then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun c hc ↦ by
        rw [Finset.mem_Ico] at hc; rw [diagPts_length hn hp1 hpn hq1 hqn (by omega) (by omega)]
        rw [diagXLo_def, diagXHi_def]; split_ifs <;> omega
    have hbij : ∑ c ∈ Finset.Ico (n + 1) (2 * n - 1), ((2 * n - c : ℕ) : ℤ) =
        ∑ k ∈ Finset.Ico 2 n, (k : ℤ) := by
      simpa [show 2 * n + 1 - (2 * n - 1) = 2 by omega, show 2 * n + 1 - (n + 1) = n by omega] using
        sum_Ico_rev_shift (fun k ↦ (k : ℤ)) (n + 1) (2 * n - 1) (2 * n) (by omega) (by omega)
    have hind : ∑ c ∈ Finset.Ico (n + 1) (2 * n - 1),
        (if 2 * n - q - 1 ≤ c then (1 : ℤ) else 0) = q := by
      rw [← Finset.sum_filter, Finset.sum_const,
        show (Finset.Ico (n + 1) (2 * n - 1)).filter (2 * n - q - 1 ≤ ·) =
          Finset.Ico (2 * n - q - 1) (2 * n - 1) by
          ext x; simp only [Finset.mem_filter, Finset.mem_Ico]; omega,
        Nat.card_Ico]; simp only [nsmul_eq_mul, mul_one]; omega
    rw [heq, Finset.sum_sub_distrib, hbij, hind]
  rw [← Finset.Ico_union_Ico_eq_Ico (by omega : 5 ≤ n + 1) (by omega : n + 1 ≤ 2 * n - 1),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), hlo, hhi]
  linarith [two_mul_sum_Ico_linear hn, two_mul_sum_Ico_two_to_n hn]

/-! ### Top-right, right-fjord, and bottom-fjord chain definitions -/

/-- Top-right boundary segment `[(n - 1, n), (n, n), ..., (n, q + 1)]`. -/
def fjordTopRight (n q : ℕ) : List (ℤ × ℤ) :=
  [((n : ℤ) - 1, (n : ℤ)), ((n : ℤ), (n : ℤ))] ++
    (List.range' (q + 1) (n - 1 - q)).reverse.map (fun y : ℕ ↦ ((n : ℤ), (y : ℤ)))

/-- Definitional equation for `fjordTopRight`. -/
lemma fjordTopRight_def (n q : ℕ) :
    fjordTopRight n q =
      [((n : ℤ) - 1, (n : ℤ)), ((n : ℤ), (n : ℤ))] ++
        (List.range' (q + 1) (n - 1 - q)).reverse.map (fun y : ℕ ↦ ((n : ℤ), (y : ℤ))) := by rfl

/-- Alternating right-fjord vertex list visiting `(n - 1, n - 1..n - q)` and `(n, q..1)`. -/
def fjordRight (n q : ℕ) : List (ℤ × ℤ) :=
  ((List.range q).reverse.flatMap fun i : ℕ ↦
    [((n : ℤ) - 1, (n : ℤ) - q + i)] ++
      if 0 < i then [((n : ℤ), 1 + (i : ℤ))] else []) ++ [((n : ℤ), 1)]

/-- Definitional equation for `fjordRight`. -/
lemma fjordRight_def (n q : ℕ) :
    fjordRight n q =
      ((List.range q).reverse.flatMap fun i : ℕ ↦
        [((n : ℤ) - 1, (n : ℤ) - q + i)] ++
          if 0 < i then [((n : ℤ), 1 + (i : ℤ))] else []) ++ [((n : ℤ), 1)] := by rfl

/-- Alternating bottom-fjord vertex list visiting `(p + 1..2, 2)` and `(n - 1..2, 1)`. -/
def fjordBottom (n p : ℕ) : List (ℤ × ℤ) :=
  ((List.range p).reverse.flatMap fun i : ℕ ↦ [(2 + (i : ℤ), 2), ((n : ℤ) - p + i, 1)]) ++
    (List.range' 2 (n - p - 2)).reverse.map (fun x : ℕ ↦ ((x : ℤ), 1))

/-- Definitional equation for `fjordBottom`. -/
lemma fjordBottom_def (n p : ℕ) :
    fjordBottom n p =
      ((List.range p).reverse.flatMap fun i : ℕ ↦ [(2 + (i : ℤ), 2), ((n : ℤ) - p + i, 1)]) ++
        (List.range' 2 (n - p - 2)).reverse.map (fun x : ℕ ↦ ((x : ℤ), 1)) := by rfl

/-- Exact length of `fjordRight n q` for `1 ≤ q`. -/
lemma fjordRight_length (n q : ℕ) (hq1 : 1 ≤ q) : (fjordRight n q).length = 2 * q := by
  have haux : ∀ m : ℕ, ((List.range m).flatMap fun i : ℕ ↦
      [((n : ℤ) - 1, (n : ℤ) - q + i)] ++
        if 0 < i then [((n : ℤ), 1 + (i : ℤ))] else []).length =
      if m = 0 then 0 else 2 * m - 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton,
        List.length_append, List.length_singleton]
      rcases m with _ | m
      · simp
      · simp; omega
  rw [fjordRight, List.length_append,
    (List.Perm.flatMap_right _ (List.reverse_perm (List.range q))).length_eq, haux]
  simp only [List.length_singleton]; split_ifs <;> omega

/-- Exact length of `fjordBottom n p` for `p ≤ n - 3`. -/
lemma fjordBottom_length (n p : ℕ) (hpn : p ≤ n - 3) :
    (fjordBottom n p).length = n + p - 2 := by
  rw [fjordBottom, List.length_append, List.length_flatMap, List.length_map, List.length_reverse,
    List.length_range']
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_reverse,
    List.length_range, List.sum_replicate, smul_eq_mul]; omega

/-- Open chain from `(n - 2, n)` through `fjordTopRight n q`. -/
def topRightChain (n q : ℕ) : List (ℤ × ℤ) := [((n : ℤ) - 2, (n : ℤ))] ++ fjordTopRight n q

/-- Definitional equation for `topRightChain`. -/
lemma topRightChain_def (n q : ℕ) :
    topRightChain n q = [((n : ℤ) - 2, (n : ℤ))] ++ fjordTopRight n q := by rfl

/-- `topRightChain n q` is always nonempty. -/
lemma topRightChain_ne_nil (n q : ℕ) : topRightChain n q ≠ [] := by
  rw [topRightChain_def]; exact List.cons_ne_nil _ _

/-- Open chain from `(n, q + 1)` through `fjordRight n q`. -/
def rightChain (n q : ℕ) : List (ℤ × ℤ) := [((n : ℤ), (q : ℤ) + 1)] ++ fjordRight n q

/-- Definitional equation for `rightChain`. -/
lemma rightChain_def (n q : ℕ) :
    rightChain n q = [((n : ℤ), (q : ℤ) + 1)] ++ fjordRight n q := by rfl

/-- `rightChain n q` is always nonempty. -/
lemma rightChain_ne_nil (n q : ℕ) : rightChain n q ≠ [] := by
  rw [rightChain_def]; exact List.cons_ne_nil _ _

/-- Open chain from `(n, 1)` through `fjordBottom n p`. -/
def bottomChain (n p : ℕ) : List (ℤ × ℤ) := [((n : ℤ), 1)] ++ fjordBottom n p

/-- Definitional equation for `bottomChain`. -/
lemma bottomChain_def (n p : ℕ) :
    bottomChain n p = [((n : ℤ), 1)] ++ fjordBottom n p := by rfl

/-- `bottomChain n p` is always nonempty. -/
lemma bottomChain_ne_nil (n p : ℕ) : bottomChain n p ≠ [] := by
  rw [bottomChain_def]; exact List.cons_ne_nil _ _

/-! ### Top-right, right-fjord, and bottom-fjord chain invariants -/

private lemma list_getLast_congr {α : Type*} {xs ys : List α} (h : xs = ys)
    (hx : xs ≠ []) (hy : ys ≠ []) : xs.getLast hx = ys.getLast hy := by subst h; rfl

private lemma list_head_congr {α : Type*} {xs ys : List α} (h : xs = ys)
    (hx : xs ≠ []) (hy : ys ≠ []) : xs.head hx = ys.head hy := by subst h; rfl

private def revConst (a m : ℕ) (c : ℤ) (isX : Bool) : List (ℤ × ℤ) :=
  (List.range' a m).reverse.map fun (t : ℕ) ↦
    if isX = true then ((t : ℤ), c) else (c, (t : ℤ))

private lemma revConst_succ (a m : ℕ) (c : ℤ) (isX : Bool) :
    revConst a (m + 1) c isX =
      (if isX = true then (((a + m : ℕ) : ℤ), c) else (c, ((a + m : ℕ) : ℤ))) ::
        revConst a m c isX := by
  simp [revConst, List.range'_concat]

private lemma revConst_props (a m : ℕ) (hm : 1 ≤ m) (c : ℤ) (isX : Bool) :
    revConst a m c isX ≠ [] ∧ (revConst a m c isX).Nodup ∧
      (∀ hne : revConst a m c isX ≠ [],
        (revConst a m c isX).getLast hne =
          if isX = true then ((a : ℤ), c) else (c, (a : ℤ))) ∧
      (∀ pt ∈ revConst a m c isX,
        if isX = true then pt.2 = c ∧ (a : ℤ) ≤ pt.1 ∧ pt.1 ≤ (a + m - 1 : ℕ)
        else pt.1 = c ∧ (a : ℤ) ≤ pt.2 ∧ pt.2 ≤ (a + m - 1 : ℕ)) ∧
      (∀ ed ∈ chainEdges (revConst a m c isX), IsPrimitiveStep ed.1 ed.2 ∧
        (if isX = true then ed.1.2 = c ∧ ed.2.2 = c ∧ ed.2.1 ≤ ed.1.1
         else ed.1.1 = c ∧ ed.2.1 = c)) ∧
      (chainSqSum (revConst a m c isX) : ℤ) = (m : ℤ) - 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hmpos
    · have h1 : revConst a 1 c isX =
          [if isX = true then ((a : ℤ), c) else (c, (a : ℤ))] := by
        simp [revConst, List.range'_one]
      refine ⟨by simp [h1], by simp [h1], fun _ ↦ by simp [h1], fun pt hpt ↦ ?_,
        by simp [h1], by simp [h1]⟩
      rw [h1, List.mem_singleton] at hpt; subst hpt; cases isX <;> simp
    · obtain ⟨ih_ne, ih_nd, ih_last, ih_mem, ih_ed, ih_sum⟩ := ih (Nat.pos_of_ne_zero hmpos)
      have hcons := revConst_succ a m c isX
      have hht : revConst a m c isX =
          (if isX = true then (((a + m - 1 : ℕ) : ℤ), c) else (c, ((a + m - 1 : ℕ) : ℤ))) ::
            revConst a (m - 1) c isX := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, revConst_succ]
        congr 2 <;> simp [show a + (m - 1) = a + m - 1 by omega]
      refine ⟨by rw [hcons]; simp, ?_, fun hne ↦ ?_, fun pt hpt ↦ ?_, fun ed hed ↦ ?_, ?_⟩
      · rw [hcons, List.nodup_cons]; refine ⟨fun hm ↦ ?_, ih_nd⟩
        have := ih_mem _ hm; cases isX <;> simp at this <;> omega
      · exact (list_getLast_congr hcons hne (List.cons_ne_nil _ _)).trans
          ((List.getLast_cons ih_ne).trans (ih_last ih_ne))
      · rw [hcons, List.mem_cons] at hpt
        rcases hpt with rfl | hpt
        · cases isX <;> simp
        · have := ih_mem pt hpt; cases isX <;> simp at this ⊢ <;> omega
      · rw [hcons, hht, chainEdges_cons_cons, List.mem_cons] at hed
        rcases hed with rfl | hed
        · cases isX <;> simp only [Bool.false_eq_true, ↓reduceIte, true_and, and_self, and_true]
          · exact isPrimitiveStep_of_abs_dy_eq_one (by push_cast; omega)
          · exact ⟨isPrimitiveStep_of_abs_dx_eq_one (by push_cast; omega), by push_cast; omega⟩
        · rw [← hht] at hed; exact ih_ed ed hed
      · rw [hcons, hht, chainSqSum_cons_cons, Nat.cast_add, ← hht, ih_sum]
        have hed0 : edgeSqLen
            (if isX = true then (((a + m : ℕ) : ℤ), c) else (c, ((a + m : ℕ) : ℤ)),
             if isX = true then (((a + m - 1 : ℕ) : ℤ), c) else (c, ((a + m - 1 : ℕ) : ℤ))) =
            1 := by
          cases isX <;> simp only [Bool.false_eq_true, ↓reduceIte, edgeSqLen_def] <;> push_cast <;>
            rw [show c - c = 0 by ring, show (((a + m - 1 : ℕ) : ℤ) - (a + m)) = -1 by omega] <;>
            norm_num
        rw [hed0]; push_cast; ring

private def rightBody (n q m : ℕ) : List (ℤ × ℤ) :=
  ((List.range m).reverse.flatMap fun i : ℕ ↦
    [((n : ℤ) - 1, (n : ℤ) - q + i)] ++ if 0 < i then [((n : ℤ), 1 + (i : ℤ))] else []) ++
    [((n : ℤ), 1)]

private def rightChainAux (n q m : ℕ) : List (ℤ × ℤ) :=
  [((n : ℤ), (m : ℤ) + 1)] ++ rightBody n q m

private def bottomBody (n p m : ℕ) : List (ℤ × ℤ) :=
  (List.range m).reverse.flatMap fun i : ℕ ↦ [(2 + (i : ℤ), 2), ((n : ℤ) - p + i, 1)]

private def bottomChainAux (n p m : ℕ) : List (ℤ × ℤ) :=
  [((n : ℤ) - p + m, 1)] ++ bottomBody n p m

/-- `Nodup`, `gridFinset` membership, endpoint, primitivity, boundary-edge, and squared-sum
properties of `fjordTopRight n q` and `topRightChain n q`. -/
lemma topRightChain_props {n q : ℕ} (hn : 5 ≤ n) (hqn : q ≤ n - 3) :
    (fjordTopRight n q).Nodup ∧
      (∀ pt ∈ fjordTopRight n q, pt ∈ gridFinset n ∧
        (pt = ((n : ℤ) - 1, (n : ℤ)) ∨ (pt.1 = n ∧ (q : ℤ) + 1 ≤ pt.2 ∧ pt.2 ≤ n))) ∧
      (topRightChain n q).getLast (topRightChain_ne_nil n q) = ((n : ℤ), (q : ℤ) + 1) ∧
      (∀ ed ∈ chainEdges (topRightChain n q), IsPrimitiveStep ed.1 ed.2 ∧
        ((ed.1.2 = n ∧ ed.2.2 = n) ∨ (ed.1.1 = n ∧ ed.2.1 = n))) ∧
      (chainSqSum (topRightChain n q) : ℤ) = (n : ℤ) - q + 1 := by
  have hv := revConst_props (q + 1) (n - q) (by omega) (n : ℤ) false
  simp only [Bool.false_eq_true, ↓reduceIte] at hv
  have hrv_eq : fjordTopRight n q = ((n : ℤ) - 1, (n : ℤ)) :: revConst (q + 1) (n - q) n false := by
    rw [fjordTopRight, revConst, show n - q = (n - 1 - q) + 1 by omega, List.range'_concat,
      one_mul, show q + 1 + (n - 1 - q) = n by omega, List.reverse_concat, List.map_cons]; simp
  have hv_head : revConst (q + 1) (n - q) n false =
      ((n : ℤ), (n : ℤ)) :: revConst (q + 1) (n - q - 1) n false := by
    conv_lhs => rw [show n - q = (n - q - 1) + 1 by omega, revConst_succ]
    simp [show q + 1 + (n - q - 1) = n by omega]
  have htr_eq : topRightChain n q =
      [((n : ℤ) - 2, (n : ℤ)), ((n : ℤ) - 1, (n : ℤ))] ++ revConst (q + 1) (n - q) n false := by
    rw [topRightChain, hrv_eq]; rfl
  have htr_split : topRightChain n q =
      [((n : ℤ) - 2, (n : ℤ)), ((n : ℤ) - 1, (n : ℤ)), ((n : ℤ), (n : ℤ))] ++
        (revConst (q + 1) (n - q) n false).tail := by
    rw [htr_eq, hv_head, List.tail_cons]; rfl
  have hgl : ([((n : ℤ) - 2, (n : ℤ)), ((n : ℤ) - 1, (n : ℤ)), ((n : ℤ), (n : ℤ))]).getLast
      (by simp) = (revConst (q + 1) (n - q) n false).head hv.1 :=
    (list_head_congr hv_head hv.1 (List.cons_ne_nil _ _)).symm
  refine ⟨?_, fun pt hpt ↦ ?_, ?_, fun ed hed ↦ ?_, ?_⟩
  · rw [hrv_eq, List.nodup_cons]
    exact ⟨fun hm ↦ by have := (hv.2.2.2.1 _ hm).1; omega, hv.2.1⟩
  · rw [hrv_eq, List.mem_cons] at hpt
    rcases hpt with rfl | hpt
    · exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, by omega, le_rfl⟩, Or.inl rfl⟩
    · have hm := hv.2.2.2.1 pt hpt; rw [show q + 1 + (n - q) - 1 = n by omega] at hm
      exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, by omega, by omega⟩,
        Or.inr ⟨hm.1, by omega, hm.2.2⟩⟩
  · refine (list_getLast_congr htr_eq (List.cons_ne_nil _ _)
      (List.append_ne_nil_of_right_ne_nil _ hv.1)).trans ?_
    rw [List.getLast_append_of_ne_nil _ hv.1, hv.2.2.1 hv.1]; push_cast; ring
  · rw [htr_split, chainEdges_append_tail (by simp) hv.1 hgl, List.mem_append] at hed
    rcases hed with hed | hed
    · simp only [chainEdges_cons_cons, chainEdges_singleton, List.mem_cons,
        List.not_mem_nil, or_false] at hed
      rcases hed with rfl | rfl <;>
        exact ⟨isPrimitiveStep_of_abs_dx_eq_one (by norm_num), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(hv.2.2.2.2.1 ed hed).1, Or.inr (hv.2.2.2.2.1 ed hed).2⟩
  · rw [htr_split, chainSqSum_append_tail (by simp) hv.1 hgl, Nat.cast_add, hv.2.2.2.2.2]
    have hps : chainSqSum [((n : ℤ) - 2, (n : ℤ)), ((n : ℤ) - 1, (n : ℤ)), ((n : ℤ), (n : ℤ))] =
        2 := by simp [chainSqSum_cons_cons, edgeSqLen_def]
    rw [hps]; zify [show q ≤ n by omega]; ring

/-- `Nodup`, `gridFinset` membership, endpoint, primitivity, linear monotonicity, and squared-sum
properties of `fjordRight n q` and `rightChain n q`. -/
lemma rightChain_props {n q : ℕ} (hn : 5 ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    (fjordRight n q).Nodup ∧
      (∀ pt ∈ fjordRight n q, pt ∈ gridFinset n ∧
        ((pt.1 = n - 1 ∧ (n : ℤ) - q ≤ pt.2 ∧ pt.2 ≤ n - 1) ∨
          (pt.1 = n ∧ 1 ≤ pt.2 ∧ pt.2 ≤ q))) ∧
      (rightChain n q).getLast (rightChain_ne_nil n q) = ((n : ℤ), 1) ∧
      (∀ ed ∈ chainEdges (rightChain n q), IsPrimitiveStep ed.1 ed.2 ∧
        (-((n : ℤ) - q - 1)) * ed.1.1 + (-1) * ed.1.2 ≤
          (-((n : ℤ) - q - 1)) * ed.2.1 + (-1) * ed.2.2) ∧
      (chainSqSum (rightChain n q) : ℤ) =
        (q : ℤ) * ((n : ℤ) - q - 2) ^ 2 + (q : ℤ) * ((n : ℤ) - q - 1) ^ 2 + 2 * q := by
  have haux : ∀ m : ℕ, 1 ≤ m → m ≤ q →
      (rightChainAux n q m).Nodup ∧
      (∀ pt ∈ rightChainAux n q m, pt ∈ gridFinset n ∧
        ((pt.1 = n - 1 ∧ (n : ℤ) - q ≤ pt.2 ∧ pt.2 < (n : ℤ) - q + m) ∨
          (pt.1 = n ∧ 1 ≤ pt.2 ∧ pt.2 ≤ m + 1))) ∧
      (rightChainAux n q m).getLast (List.cons_ne_nil _ _) = ((n : ℤ), 1) ∧
      (∀ ed ∈ chainEdges (rightChainAux n q m), IsPrimitiveStep ed.1 ed.2 ∧
        (-((n : ℤ) - q - 1)) * ed.1.1 + (-1) * ed.1.2 ≤
          (-((n : ℤ) - q - 1)) * ed.2.1 + (-1) * ed.2.2) ∧
      (chainSqSum (rightChainAux n q m) : ℤ) =
        (m : ℤ) * ((n : ℤ) - q - 2) ^ 2 + (m : ℤ) * ((n : ℤ) - q - 1) ^ 2 + 2 * m := by
    intro m hm1 hmq
    induction m, hm1 using Nat.le_induction with
    | base =>
      have h1 : rightChainAux n q 1 = [((n : ℤ), 2), ((n : ℤ) - 1, (n : ℤ) - q), ((n : ℤ), 1)] := by
        simp [rightChainAux, rightBody, List.range_one]
      refine ⟨by rw [h1]; simp [show (n : ℤ) ≠ n - 1 by omega], fun pt hpt ↦ ?_,
        (list_getLast_congr h1 (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).trans (by simp),
        fun ed hed ↦ ?_, ?_⟩
      · rw [h1, List.mem_cons, List.mem_cons, List.mem_singleton] at hpt
        rcases hpt with rfl | rfl | rfl
        · exact ⟨mem_gridFinset_iff.mpr ⟨by omega, le_rfl, by omega, by omega⟩,
            Or.inr ⟨rfl, by omega, by omega⟩⟩
        · exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, by omega, by omega⟩,
            Or.inl ⟨rfl, by omega, by omega⟩⟩
        · exact ⟨mem_gridFinset_iff.mpr ⟨by omega, le_rfl, by omega, by omega⟩,
            Or.inr ⟨rfl, by omega, by omega⟩⟩
      · rw [h1, chainEdges_cons_cons, chainEdges_cons_cons, chainEdges_singleton, List.mem_cons,
          List.mem_singleton] at hed
        rcases hed with rfl | rfl <;>
          exact ⟨isPrimitiveStep_of_abs_dx_eq_one (by norm_num), by dsimp; ring_nf; omega⟩
      · rw [h1, chainSqSum_cons_cons, chainSqSum_cons_cons, chainSqSum_singleton]
        simp only [Nat.cast_add, add_zero, edgeSqLen_def, Nat.cast_one]
        push_cast; rw [sq_abs, sq_abs, sq_abs, sq_abs]; ring
    | succ m hm ih =>
      obtain ⟨ih_nd, ih_mem, ih_last, ih_ed, ih_sum⟩ := ih (by omega)
      have hm0 : 0 < m := by omega
      have hrec : rightChainAux n q (m + 1) =
          ((n : ℤ), (m : ℤ) + 2) :: ((n : ℤ) - 1, (n : ℤ) - q + m) :: rightChainAux n q m := by
        simp [rightChainAux, rightBody, List.range_succ, List.flatMap_cons, hm0]
        ring_nf; simp only [and_self]
      have hrc_cons : rightChainAux n q m = ((n : ℤ), (m : ℤ) + 1) :: rightBody n q m := rfl
      refine ⟨?_, fun pt hpt ↦ ?_,
        (list_getLast_congr hrec (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).trans
          ((List.getLast_cons (List.cons_ne_nil _ _)).trans
            ((List.getLast_cons (List.cons_ne_nil _ _)).trans ih_last)),
        fun ed hed ↦ ?_, ?_⟩
      · rw [hrec, List.nodup_cons, List.nodup_cons]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, ih_nd⟩
        · rw [List.mem_cons] at h; rcases h with h | h
          · simp only [Prod.mk.injEq] at h; omega
          · rcases (ih_mem _ h).2 with ⟨h1, _⟩ | ⟨_, _, h2⟩ <;> omega
        · rcases (ih_mem _ h).2 with ⟨_, _, h2⟩ | ⟨h1, _⟩ <;> omega
      · rw [hrec, List.mem_cons, List.mem_cons] at hpt
        rcases hpt with rfl | rfl | hpt
        · exact ⟨mem_gridFinset_iff.mpr ⟨by omega, le_rfl, by omega, by omega⟩,
            Or.inr ⟨rfl, by omega, by push_cast; omega⟩⟩
        · exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, by omega, by omega⟩,
            Or.inl ⟨rfl, by omega, by push_cast; omega⟩⟩
        · rcases ih_mem pt hpt with ⟨hg, h1 | h2⟩
          · exact ⟨hg, Or.inl ⟨h1.1, h1.2.1, by push_cast; omega⟩⟩
          · exact ⟨hg, Or.inr ⟨h2.1, h2.2.1, by push_cast; omega⟩⟩
      · rw [hrec, chainEdges_cons_cons, hrc_cons, chainEdges_cons_cons, ← hrc_cons,
          List.mem_cons, List.mem_cons] at hed
        rcases hed with rfl | rfl | hed
        · exact ⟨isPrimitiveStep_of_abs_dx_eq_one (by norm_num), by dsimp; ring_nf; omega⟩
        · exact ⟨isPrimitiveStep_of_abs_dx_eq_one (by norm_num), by dsimp; ring_nf; omega⟩
        · exact ih_ed ed hed
      · rw [hrec, chainSqSum_cons_cons, hrc_cons, chainSqSum_cons_cons, ← hrc_cons]
        push_cast; rw [ih_sum]
        simp only [edgeSqLen_def]; push_cast; rw [sq_abs, sq_abs, sq_abs, sq_abs]; ring
  have heq : rightChain n q = rightChainAux n q q := by
    simp [rightChain, rightChainAux, rightBody, fjordRight]
  have hq := haux q hq1 le_rfl
  have hrc_nd : (rightChain n q).Nodup := by rw [heq]; exact hq.1
  refine ⟨(List.nodup_cons.mp hrc_nd).2, fun pt hpt ↦ ?_,
    (list_getLast_congr heq (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).trans hq.2.2.1,
    fun ed hed ↦ by rw [heq] at hed; exact hq.2.2.2.1 ed hed, by rw [heq]; exact hq.2.2.2.2⟩
  rcases hq.2.1 pt (heq ▸ List.mem_cons_of_mem _ hpt) with ⟨hg, h1 | h2⟩
  · exact ⟨hg, Or.inl ⟨h1.1, h1.2.1, by omega⟩⟩
  · have hne : pt ≠ ((n : ℤ), (q : ℤ) + 1) := fun heqp ↦
      (List.nodup_cons.mp hrc_nd).1 (heqp ▸ hpt)
    exact ⟨hg, Or.inr ⟨h2.1, h2.2.1, by
      rcases eq_or_ne pt.2 (q + 1) with heqy | _
      · exact absurd (Prod.ext h2.1 heqy) hne
      · omega⟩⟩

/-- `Nodup`, `gridFinset` membership, endpoint, primitivity, linear monotonicity, and squared-sum
properties of `fjordBottom n p` and `bottomChain n p`. -/
lemma bottomChain_props {n p : ℕ} (hn : 5 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n - 3) :
    (fjordBottom n p).Nodup ∧
      (∀ pt ∈ fjordBottom n p, pt ∈ gridFinset n ∧
        ((pt.2 = 2 ∧ 2 ≤ pt.1 ∧ pt.1 ≤ p + 1) ∨ (pt.2 = 1 ∧ 2 ≤ pt.1 ∧ pt.1 ≤ n - 1))) ∧
      (bottomChain n p).getLast (bottomChain_ne_nil n p) = (2, 1) ∧
      (∀ ed ∈ chainEdges (bottomChain n p), IsPrimitiveStep ed.1 ed.2 ∧
        (-1 : ℤ) * ed.1.1 + (-((n : ℤ) - p - 1)) * ed.1.2 ≤
          (-1 : ℤ) * ed.2.1 + (-((n : ℤ) - p - 1)) * ed.2.2) ∧
      (chainSqSum (bottomChain n p) : ℤ) =
        (p : ℤ) * ((n : ℤ) - p - 2) ^ 2 + (p : ℤ) * ((n : ℤ) - p - 1) ^ 2 + (n : ℤ) + p - 2 := by
  have haux : ∀ m : ℕ, m ≤ p →
      (bottomChainAux n p m).Nodup ∧
      (∀ pt ∈ bottomChainAux n p m, pt ∈ gridFinset n ∧
        ((pt.2 = 2 ∧ 2 ≤ pt.1 ∧ pt.1 < 2 + m) ∨
          (pt.2 = 1 ∧ (n : ℤ) - p ≤ pt.1 ∧ pt.1 ≤ (n : ℤ) - p + m))) ∧
      (bottomChainAux n p m).getLast (List.cons_ne_nil _ _) = ((n : ℤ) - p, 1) ∧
      (∀ ed ∈ chainEdges (bottomChainAux n p m), IsPrimitiveStep ed.1 ed.2 ∧
        (-1 : ℤ) * ed.1.1 + (-((n : ℤ) - p - 1)) * ed.1.2 ≤
          (-1 : ℤ) * ed.2.1 + (-((n : ℤ) - p - 1)) * ed.2.2) ∧
      (chainSqSum (bottomChainAux n p m) : ℤ) =
        (m : ℤ) * ((n : ℤ) - p - 2) ^ 2 + (m : ℤ) * ((n : ℤ) - p - 1) ^ 2 + 2 * m := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp [bottomChainAux, bottomBody], fun pt hpt ↦ ?_,
        by simp [bottomChainAux, bottomBody], by simp [bottomChainAux, bottomBody],
        by simp [bottomChainAux, bottomBody]⟩
      simp only [bottomChainAux, bottomBody, List.range_zero, List.reverse_nil, List.flatMap_nil,
        List.append_nil, List.mem_singleton] at hpt
      subst hpt; exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, le_rfl, by omega⟩,
        Or.inr ⟨rfl, by simp, by simp⟩⟩
    | succ m ih =>
      obtain ⟨ih_nd, ih_mem, ih_last, ih_ed, ih_sum⟩ := ih (by omega)
      have hrec : bottomChainAux n p (m + 1) =
          ((n : ℤ) - p + (m + 1 : ℕ), 1) :: (2 + (m : ℤ), 2) :: bottomChainAux n p m := by
        simp [bottomChainAux, bottomBody, List.range_succ, List.flatMap_cons]
      have hbc_cons : bottomChainAux n p m = ((n : ℤ) - p + m, 1) :: bottomBody n p m := rfl
      refine ⟨?_, fun pt hpt ↦ ?_,
        (list_getLast_congr hrec (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)).trans
          ((List.getLast_cons (List.cons_ne_nil _ _)).trans
            ((List.getLast_cons (List.cons_ne_nil _ _)).trans ih_last)),
        fun ed hed ↦ ?_, ?_⟩
      · rw [hrec, List.nodup_cons, List.nodup_cons]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_, ih_nd⟩
        · rw [List.mem_cons] at h; rcases h with h | h
          · simp only [Prod.mk.injEq] at h; omega
          · rcases (ih_mem _ h).2 with ⟨h2, _⟩ | ⟨_, _, h1⟩ <;> omega
        · rcases (ih_mem _ h).2 with ⟨_, _, h1⟩ | ⟨h2, _⟩ <;> omega
      · rw [hrec, List.mem_cons, List.mem_cons] at hpt
        rcases hpt with rfl | rfl | hpt
        · exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, le_rfl, by omega⟩,
            Or.inr ⟨rfl, by omega, by push_cast; omega⟩⟩
        · exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, by omega, by omega⟩,
            Or.inl ⟨rfl, by omega, by push_cast; omega⟩⟩
        · rcases ih_mem pt hpt with ⟨hg, h2 | h1⟩
          · exact ⟨hg, Or.inl ⟨h2.1, h2.2.1, by push_cast; omega⟩⟩
          · exact ⟨hg, Or.inr ⟨h1.1, h1.2.1, by push_cast; omega⟩⟩
      · rw [hrec, chainEdges_cons_cons, hbc_cons, chainEdges_cons_cons, ← hbc_cons,
          List.mem_cons, List.mem_cons] at hed
        rcases hed with rfl | rfl | hed
        · exact ⟨isPrimitiveStep_of_abs_dy_eq_one (by norm_num), by dsimp; ring_nf; omega⟩
        · exact ⟨isPrimitiveStep_of_abs_dy_eq_one (by norm_num), by dsimp; ring_nf; omega⟩
        · exact ih_ed ed hed
      · rw [hrec, chainSqSum_cons_cons, hbc_cons, chainSqSum_cons_cons, ← hbc_cons]
        push_cast; rw [ih_sum]
        simp only [edgeSqLen_def, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]; push_cast; ring
  have ha := haux p le_rfl
  have hh := revConst_props 2 (n - p - 1) (by omega) (1 : ℤ) true
  simp only [↓reduceIte] at hh
  have hh_head : revConst 2 (n - p - 1) 1 true =
      ((n : ℤ) - p, 1) :: revConst 2 (n - p - 2) 1 true := by
    conv_lhs => rw [show n - p - 1 = (n - p - 2) + 1 by omega, revConst_succ]
    simp [show 2 + (n - p - 2) = n - p by omega]; omega
  have hbot_eq : bottomChain n p =
      bottomChainAux n p p ++ (revConst 2 (n - p - 1) 1 true).tail := by
    rw [bottomChain, fjordBottom, bottomChainAux, bottomBody, hh_head, List.tail_cons, revConst]
    simp only [List.append_assoc, ↓reduceIte]; congr 2; ring_nf
  have hba_ne : bottomChainAux n p p ≠ [] := List.cons_ne_nil _ _
  have hgl : (bottomChainAux n p p).getLast hba_ne =
      (revConst 2 (n - p - 1) 1 true).head hh.1 :=
    ha.2.2.1.trans (list_head_congr hh_head hh.1 (List.cons_ne_nil _ _)).symm
  have htail_ne : (revConst 2 (n - p - 1) 1 true).tail ≠ [] := by
    rw [hh_head, List.tail_cons]; exact (revConst_props 2 (n - p - 2) (by omega) 1 true).1
  have htail_nd : (revConst 2 (n - p - 1) 1 true).tail.Nodup := by
    rw [hh_head, List.tail_cons]
    exact (List.nodup_cons.mp (by rw [← hh_head]; exact hh.2.1)).2
  have hfb_nd : (bottomChain n p).Nodup := by
    rw [hbot_eq, List.nodup_append]
    refine ⟨ha.1, htail_nd, fun a ha_mem b hb_mem heq ↦ ?_⟩
    subst heq; rw [hh_head, List.tail_cons] at hb_mem
    have hb_p := (revConst_props 2 (n - p - 2) (by omega) 1 true).2.2.2.1 a hb_mem
    simp only [↓reduceIte] at hb_p
    rcases (ha.2.1 a ha_mem).2 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
  have hbot_ne : bottomChain n p ≠ [] := List.cons_ne_nil _ _
  refine ⟨(List.nodup_cons.mp hfb_nd).2, fun pt hpt ↦ ?_, ?_, fun ed hed ↦ ?_, ?_⟩
  · have hmem : pt ∈ bottomChain n p := List.mem_cons_of_mem ((n : ℤ), 1) hpt
    rw [hbot_eq, List.mem_append] at hmem
    rcases hmem with h | h
    · rcases ha.2.1 pt h with ⟨hg, h2 | h1⟩
      · exact ⟨hg, Or.inl ⟨h2.1, h2.2.1, by omega⟩⟩
      · have hne : pt ≠ ((n : ℤ), 1) := fun heqp ↦ (List.nodup_cons.mp hfb_nd).1 (heqp ▸ hpt)
        exact ⟨hg, Or.inr ⟨h1.1, by omega, by
          rcases eq_or_ne pt.1 n with hx | _
          · exact absurd (Prod.ext hx h1.1) hne
          · omega⟩⟩
    · have hm := hh.2.2.2.1 pt (List.mem_of_mem_tail h)
      rw [show 2 + (n - p - 1) - 1 = n - p by omega] at hm
      exact ⟨mem_gridFinset_iff.mpr ⟨by omega, by omega, by omega, by omega⟩,
        Or.inr ⟨hm.1, hm.2.1, by omega⟩⟩
  · refine (list_getLast_congr hbot_eq hbot_ne
      (List.append_ne_nil_of_right_ne_nil _ htail_ne)).trans ?_
    rw [List.getLast_append_of_ne_nil _ htail_ne, List.getLast_tail htail_ne, hh.2.2.1 hh.1]
    norm_num
  · rw [hbot_eq, chainEdges_append_tail hba_ne hh.1 hgl, List.mem_append] at hed
    rcases hed with hed | hed
    · exact ha.2.2.2.1 ed hed
    · obtain ⟨hpr, hy1, hy2, hle⟩ := hh.2.2.2.2.1 ed hed
      exact ⟨hpr, by rw [hy1, hy2]; linarith⟩
  · rw [hbot_eq, chainSqSum_append_tail hba_ne hh.1 hgl, Nat.cast_add,
      ha.2.2.2.2, hh.2.2.2.2.2]
    zify [show 1 ≤ n - p by omega, show p ≤ n by omega]; ring

end Papers.arxiv_2311_03011
