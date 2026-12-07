module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danai Deligeorgaki, Daniel McGinnis, Andrés
   R. Vindas-Meléndez, "Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration of
   Chain Forests", arXiv:2311.01640, https://arxiv.org/abs/2311.01640, DOI:
   https://doi.org/10.1137/25m1738103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2311_01640.ValuedForests

import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Elementary Symmetric Sums over Integer Intervals

Formalization of the elementary symmetric range quantities $\Pi^n_{a,b}$, their Vieta and
falling-factorial polynomial expansions, their interval-splitting identity, and the boundary
convention discrepancy witness from Section 2 of Danai Deligeorgaki, Daniel McGinnis, and
Andrés R. Vindas-Meléndez, *"Ehrhart Bounds for Panhandle and Paving Matroids through Enumeration
of Chain Forests"* (`arXiv:2311.01640v3`), proved under standard Lean axioms.

## Main declarations

- `elemSymRange`, `elemSymRange_def`, `elemSymRange_apply`, `elemSymRange_zero`,
  `elemSymRange_neg`, `elemSymRange_of_lt`, `elemSymRange_of_gt`.
- `coeff_prod_X_add_intCast`, `coeff_prod_X_add_C`, `prod_X_add_C_eq_sum_elemSymRange`,
  `prod_Icc_add_eq_sum_elemSymRange`.
- `factorial_mul_choose_eq_prod_Icc`, `factorial_mul_choose_eq_sum_elemSymRange`,
  `elemSymRange_split`.
- `elemSymRange_convention_erratum`.

## Source correspondence

Anchored to `SecondArxivSubmission.tex` (`arXiv:2311.01640v3`):

- Lines 645–653 ($\Pi^n_{a,b}$ definition): `elemSymRange`, `elemSymRange_zero`,
  `elemSymRange_neg`, `elemSymRange_of_lt`, `elemSymRange_of_gt`.
- Lines 1291–1295 (splitting identity summing over $m$): `elemSymRange_split`.

## Formalization Notes

In `SecondArxivSubmission.tex` (line 652), the paper states the unqualified convention
$\Pi^n_{a+1,a} = 1$ without restricting to $n = 0$. For $n \ne 0$, setting $\Pi^n_{a+1,a} = 1$
contradicts both Conjecture 1.2 (`\label{conj:main}`, line 679) at
$(q, s, k, \ell, m) = (0, 2, 2, 0, 1)$ (where $n = -1$, producing $\Pi^{-1}_{2,1}$) and
Theorem 5.11 (`\label{thm:Uppermain}`, line 1476) at $(q, s, k, \ell, m) = (0, 2, 2, 1, 2)$
(where $n = -1$, producing $\Pi^{-1}_{0,-1}$); see `elemSymRange_convention_erratum`. Under the
standard elementary-symmetric definition $\Pi^0_{a+1,a} = 1$ and $\Pi^n_{a+1,a} = 0$ for
$n \ne 0$, all enumerative formulas hold unconditionally.
-/

public section

namespace Papers.arxiv_2311_01640

/-- `elemSymRange n a b` ($\Pi^n_{a,b}$) is the `n`-th elementary symmetric sum of the integers in
`[a, b]`, equal to `1` when `n = 0` and `0` when `n < 0` or `n > |[a, b]|`. -/
def elemSymRange (n a b : ℤ) : ℤ :=
  if 0 ≤ n then ∑ S ∈ (Finset.Icc a b).powersetCard n.toNat, ∏ x ∈ S, x else 0

/-- Definitional unfolding of `elemSymRange`. -/
theorem elemSymRange_def (n a b : ℤ) :
    elemSymRange n a b =
      if 0 ≤ n then ∑ S ∈ (Finset.Icc a b).powersetCard n.toNat, ∏ x ∈ S, x else 0 := by
  rfl

/-- At degree `0`, `elemSymRange 0 a b = 1` for all `a, b : ℤ`. -/
@[simp]
theorem elemSymRange_zero (a b : ℤ) : elemSymRange 0 a b = 1 := by
  simp [elemSymRange_def]

/-- For negative degree `n < 0`, `elemSymRange n a b = 0`. -/
theorem elemSymRange_neg {n : ℤ} (hn : n < 0) (a b : ℤ) : elemSymRange n a b = 0 := by
  simp [elemSymRange_def, not_le_of_gt hn]

/-- When `n` exceeds the interval size `(Finset.Icc a b).card`, `elemSymRange n a b = 0`. -/
theorem elemSymRange_of_card_lt {n a b : ℤ} (h : ((Finset.Icc a b).card : ℤ) < n) :
    elemSymRange n a b = 0 := by
  have hpos : 0 < n := lt_of_le_of_lt (Int.natCast_nonneg _) h
  have hlt : (Finset.Icc a b).card < n.toNat := by omega
  simp [elemSymRange_def, hpos.le, Finset.powersetCard_eq_empty.mpr hlt]

/-- For an empty interval `b < a` and nonzero degree `n ≠ 0`, `elemSymRange n a b = 0`. -/
theorem elemSymRange_of_lt {n a b : ℤ} (hab : b < a) (hn : n ≠ 0) :
    elemSymRange n a b = 0 := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · exact elemSymRange_neg hneg a b
  · apply elemSymRange_of_card_lt
    simpa [Finset.Icc_eq_empty (not_le_of_gt hab)] using hpos

/-- When `n ≠ 0` and `b - a + 1 < n`, `elemSymRange n a b = 0`. -/
theorem elemSymRange_of_gt {n a b : ℤ} (h : b - a + 1 < n) (hn : n ≠ 0) :
    elemSymRange n a b = 0 := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · exact elemSymRange_neg hneg a b
  · rcases lt_or_ge b a with hab | hab
    · exact elemSymRange_of_lt hab hn
    · apply elemSymRange_of_card_lt
      rw [Int.card_Icc]
      omega

/-- Coefficient of `X ^ d` in `∏ j ∈ Finset.Icc a b, (X + C (j : R))`. -/
theorem coeff_prod_X_add_intCast {R : Type*} [CommRing R] (a b : ℤ) (d : ℕ) :
    (∏ j ∈ Finset.Icc a b, (Polynomial.X + Polynomial.C (j : R))).coeff d =
      (elemSymRange ((Finset.Icc a b).card - d) a b : R) := by
  by_cases hd : d ≤ (Finset.Icc a b).card
  · rw [Finset.prod_X_add_C_coeff _ _ hd]
    have hnonneg : 0 ≤ ((Finset.Icc a b).card : ℤ) - d := by omega
    have htoNat : (((Finset.Icc a b).card : ℤ) - d).toNat = (Finset.Icc a b).card - d := by omega
    rw [elemSymRange_def]
    split_ifs
    rw [htoNat]
    simp only [Int.cast_sum, Int.cast_prod]
  · have hlt : (Finset.Icc a b).card < d := Nat.lt_of_not_ge hd
    have hdeg : (∏ j ∈ Finset.Icc a b, (Polynomial.X + Polynomial.C (j : R))).natDegree < d := by
      refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
      have hle : ∑ j ∈ Finset.Icc a b, (Polynomial.X + Polynomial.C (j : R)).natDegree ≤
          ∑ _j ∈ Finset.Icc a b, 1 := Finset.sum_le_sum fun _ _ ↦
        (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      have hcard : (∑ _j ∈ Finset.Icc a b, 1) = (Finset.Icc a b).card := by simp
      exact lt_of_le_of_lt (hle.trans_eq hcard) hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg,
      elemSymRange_neg (by omega), Int.cast_zero]

/-- Coefficient of `X ^ d` in `∏ j ∈ Finset.Icc a b, (X + C j)` over `ℤ`. -/
theorem coeff_prod_X_add_C (a b : ℤ) (d : ℕ) :
    (∏ j ∈ Finset.Icc a b, (Polynomial.X + Polynomial.C j)).coeff d =
      elemSymRange ((Finset.Icc a b).card - d) a b := by
  simpa using coeff_prod_X_add_intCast (R := ℤ) a b d

/-- Expansion of `∏ j ∈ Finset.Icc a b, (X + C (j : R))` in terms of `elemSymRange`. -/
theorem prod_X_add_C_eq_sum_elemSymRange {R : Type*} [CommRing R] (a b : ℤ) :
    (∏ j ∈ Finset.Icc a b, (Polynomial.X + Polynomial.C (j : R))) =
      ∑ d ∈ Finset.range ((Finset.Icc a b).card + 1),
        Polynomial.C (elemSymRange d a b : R) *
          Polynomial.X ^ ((Finset.Icc a b).card - d) := by
  ext k
  rw [coeff_prod_X_add_intCast, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  let N : ℕ := (Finset.Icc a b).card
  change (elemSymRange (N - k) a b : R) =
    ∑ d ∈ Finset.range (N + 1), if k = N - d then (elemSymRange d a b : R) else 0
  by_cases hk : k ≤ N
  · rw [Finset.sum_eq_single (N - k)]
    · split_ifs
      · rw [Int.ofNat_sub hk]
      · omega
    · intro d hd _
      rw [Finset.mem_range] at hd
      split_ifs
      · omega
      · rfl
    · intro hnot
      rw [Finset.mem_range] at hnot
      omega
  · have hlt : N < k := Nat.lt_of_not_ge hk
    rw [elemSymRange_neg (by omega), Int.cast_zero, Finset.sum_eq_zero]
    intro d hd
    rw [Finset.mem_range] at hd
    split_ifs
    · omega
    · rfl

/-- Evaluation of `∏ j ∈ Finset.Icc a b, (t + (j : R))` in terms of `elemSymRange`. -/
theorem prod_Icc_add_eq_sum_elemSymRange {R : Type*} [CommRing R] (a b : ℤ) (t : R) :
    (∏ j ∈ Finset.Icc a b, (t + (j : R))) =
      ∑ d ∈ Finset.range ((Finset.Icc a b).card + 1),
        (elemSymRange d a b : R) * t ^ ((Finset.Icc a b).card - d) := by
  have h := congrArg (Polynomial.eval t) (prod_X_add_C_eq_sum_elemSymRange (R := R) a b)
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using h

/-- Connection between `Ring.choose (t + (b : R)) m` and the interval product
`∏ j ∈ Finset.Icc a b, (t + (j : R))` when `b - a + 1 = m`. -/
theorem factorial_mul_choose_eq_prod_Icc {R : Type*} [CommRing R] [BinomialRing R]
    {m : ℕ} {a b : ℤ} (hm : b - a + 1 = m) (t : R) :
    (m.factorial : R) * Ring.choose (t + (b : R)) m =
      ∏ j ∈ Finset.Icc a b, (t + (j : R)) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  have hsmeval : ∀ (n : ℕ) (x : R),
      (_root_.descPochhammer ℤ n).smeval x = ∏ k ∈ Finset.range n, (x - (k : R)) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      rw [_root_.descPochhammer_succ_right, Polynomial.smeval_mul, ih,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
        pow_one, pow_zero, nsmul_one, Finset.prod_range_succ]
  rw [hsmeval]
  refine Finset.prod_bij (fun k _ ↦ b - (k : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ heq
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    refine ⟨(b - j).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  · intro k _
    rw [Int.cast_sub, Int.cast_natCast]
    ring

/-- Expansion of `(m.factorial : R) * Ring.choose (t + (b : R)) m` in terms of `elemSymRange`
when `b - a + 1 = m`. -/
theorem factorial_mul_choose_eq_sum_elemSymRange {R : Type*} [CommRing R] [BinomialRing R]
    {m : ℕ} {a b : ℤ} (hm : b - a + 1 = m) (t : R) :
    (m.factorial : R) * Ring.choose (t + (b : R)) m =
      ∑ d ∈ Finset.range (m + 1), (elemSymRange d a b : R) * t ^ (m - d) := by
  have hcard : (Finset.Icc a b).card = m := by
    rw [Int.card_Icc]
    omega
  rw [factorial_mul_choose_eq_prod_Icc hm t, prod_Icc_add_eq_sum_elemSymRange, hcard]

/-- Splitting identity for `elemSymRange` over adjacent intervals: for `l ≤ s - 1`, `1 ≤ k ≤ s`,
and any `i : ℤ`, summing the products over `m ∈ Finset.Icc 1 k` recovers
`elemSymRange (s - k) (-i + 1) (s - 1 - i)`. -/
theorem elemSymRange_split {l s k : ℕ} (hl : l ≤ s - 1) (hk : 1 ≤ k) (hks : k ≤ s) (i : ℤ) :
    ∑ m ∈ Finset.Icc 1 k,
      elemSymRange (s - l - m) (-i + 1) (s - 1 - l - i) *
        elemSymRange (l - (k - m)) (s - l - i) (s - 1 - i) =
      elemSymRange (s - k) (-i + 1) (s - 1 - i) := by
  let I₁ : Finset ℤ := Finset.Icc (-i + 1) (s - 1 - l - i)
  let I₂ : Finset ℤ := Finset.Icc (s - l - i) (s - 1 - i)
  let I : Finset ℤ := Finset.Icc (-i + 1) (s - 1 - i)
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : I₁ ∪ I₂ = I := by
    ext x
    simp only [I₁, I₂, I, Finset.mem_union, Finset.mem_Icc]
    omega
  have hc1 : (I₁.card : ℤ) = (s : ℤ) - 1 - l := by
    rw [Int.card_Icc]
    omega
  have hc2 : (I₂.card : ℤ) = l := by
    rw [Int.card_Icc]
    omega
  have hc : (I.card : ℤ) = (s : ℤ) - 1 := by
    rw [Int.card_Icc]
    omega
  have hpoly :
      (∏ j ∈ I₁, (Polynomial.X + Polynomial.C j)) *
          (∏ j ∈ I₂, (Polynomial.X + Polynomial.C j)) =
        ∏ j ∈ I, (Polynomial.X + Polynomial.C j) := by
    rw [← Finset.prod_union hdisj, hunion]
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff (k - 1)) hpoly
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  dsimp only at hcoeff
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  dsimp only [I] at hcoeff
  rw [Nat.succ_eq_add_one, hk1, coeff_prod_X_add_C] at hcoeff
  dsimp only [I] at hc
  rw [hc] at hcoeff
  have hrhs : ((s : ℤ) - 1 - ((k - 1 : ℕ) : ℤ)) = (s : ℤ) - k := by omega
  rw [hrhs] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_Icc] at hm₁ hm₂
    omega
  · intro u hu
    rw [Finset.mem_range] at hu
    refine ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro m hm
    rw [Finset.mem_Icc] at hm
    dsimp only [I₁, I₂] at hc1 hc2 ⊢
    rw [coeff_prod_X_add_C, coeff_prod_X_add_C, hc1, hc2]
    have h1 : (s : ℤ) - 1 - l - ((m - 1 : ℕ) : ℤ) = (s : ℤ) - l - m := by omega
    have h2 : (l : ℤ) - ((k - 1 - (m - 1) : ℕ) : ℤ) = (l : ℤ) - (k - m) := by omega
    rw [h1, h2]

/-- Discrepancy witness for the unqualified convention `\Pi_{a+1,a}^n = 1` (`line 652`):
1. At `(q, s, k, l, m) = (0, 2, 2, 0, 1)`, `cfRefinedSet 0 2 2 0 1` is empty, while replacing
   `\Pi^{-1}_{2,1} = elemSymRange (-1) 2 1 = 0` with `1` yields `1 ≠ 0`.
2. At `(q, s, k, l, m) = (0, 2, 2, 1, 2)` in `\CF^1(1, 3, 3, 1, 3)`, `cfOneSet 1 3 3 1 3` is
   empty, while replacing `\Pi^{-1}_{0,-1} = elemSymRange (-1) 0 (-1) = 0` with `1` yields
   `1 ≠ 0`. -/
theorem elemSymRange_convention_erratum :
    (cfRefinedSet 0 2 2 0 1).card = 0 ∧
      elemSymRange (-1) 2 1 = 0 ∧
      (cfOneSet 1 3 3 1 3).card = 0 ∧
      elemSymRange (-1) 0 (-1) = 0 ∧
      ((-1 : ℤ) ^ 0 * (Nat.choose 2 0 : ℤ) *
          elemSymRange ((2 : ℤ) - 0 - 1) (-(0 : ℤ) + 1) (2 - 1 - 0 - 0) *
          (1 : ℤ) *
          (Nat.choose (2 - 1 + 0 - 0) (2 - 1) : ℤ) ≠
        ((cfRefinedSet 0 2 2 0 1).card : ℤ)) ∧
      ((-1 : ℤ) ^ 0 * (Nat.choose 2 0 : ℤ) *
          (1 : ℤ) *
          elemSymRange ((1 : ℤ) - ((2 : ℤ) - 2)) ((2 : ℤ) - 1 - 0) ((2 : ℤ) - 1 - 0) *
          (Nat.choose (2 - 1 + 0 - 0) (2 - 1) : ℤ) ≠
        ((cfOneSet 1 3 3 1 3).card : ℤ)) := by
  have hempty : cfRefinedSet 0 2 2 0 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro F hF
    rw [mem_cfRefinedSet_iff] at hF
    have hgamma : gamma F 0 = 2 := by
      rw [gamma_zero_eq_length ((isOrderedChainForest_iff 2 F).mp hF.1).1, hF.2.1]
    omega
  have hcard : (cfRefinedSet 0 2 2 0 1).card = 0 := by simp [hempty]
  have hcard1 : (cfOneSet 1 3 3 1 3).card = 0 := by
    have h0 : cfOneSet 1 3 3 1 3 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro F hF
      rw [mem_cfOneSet_iff, isCFOneForest_iff, hasLeaderAtPos_iff] at hF
      rcases hF with ⟨hOCF, hlen, -, ⟨-, -, hpos⟩, -⟩
      cases F with
      | nil => simp at hlen
      | cons B₁ rest =>
        cases rest with
        | nil => simp at hlen
        | cons B₂ rest' =>
          cases rest' with
          | nil => simp at hlen
          | cons B₃ rest'' =>
            cases rest'' with
            | cons _ _ => simp at hlen
            | nil =>
              have hne := ((isOrderedChainForest_iff 3 [B₁, B₂, B₃]).mp hOCF).1
              have h2pos := List.length_pos_of_ne_nil (hne B₂ (by simp))
              have h3pos := List.length_pos_of_ne_nil (hne B₃ (by simp))
              have htot := hOCF.length_flatten
              simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
                List.length_append] at htot
              change B₁.length = 2 at hpos
              omega
    simp [h0]
  have hpiNeg : elemSymRange (-1) 2 1 = 0 := elemSymRange_neg (by omega) 2 1
  have hpiNeg1 : elemSymRange (-1) 0 (-1) = 0 := elemSymRange_neg (by omega) 0 (-1)
  have hpiOne : elemSymRange 1 1 1 = 1 := by
    simp [elemSymRange_def, Finset.Icc_self, Finset.powersetCard_one]
  refine ⟨hcard, hpiNeg, hcard1, hpiNeg1, ?_, ?_⟩
  · simp [hcard, hpiOne]
  · simp [hcard1, hpiOne]

end Papers.arxiv_2311_01640
