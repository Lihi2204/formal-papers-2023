module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laureano González-Vega, J. Rafael Sendra,
   Juana Sendra, "Eigenvalues of Real Matrices with Prescribed Principal Minors Sign and
   Descartes Law of Signs", arXiv:2305.08861 (v1), https://arxiv.org/abs/2305.08861v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Basic.Real.Basic

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Descartes' Law of Signs and Sign-Variation Pattern Lemmas

This module formalizes Section 1.1 of González-Vega, Sendra, and
Sendra (`arXiv:2305.08861v1`), establishing the sign function, sequence and polynomial sign
variations, Descartes' law of signs (parity bound, exact equality for split real polynomials, and
consequences for variation `0`, `1`, `≤ 1`, and `2`), together with sign-variation lemmas for the
coefficient sign patterns arising from matrix principal minors.

## Main declarations

- `Papers.arxiv_2305_08861.realSign`, `Papers.arxiv_2305_08861.seqSignVariations`,
  `Papers.arxiv_2305_08861.polySignVariations`.
- `Papers.arxiv_2305_08861.descartes_law_of_signs`,
  `Papers.arxiv_2305_08861.descartes_law_of_signs_neg`: Proposition `\label{descartes}`.
- `Papers.arxiv_2305_08861.descartes_splits_pos_roots`,
  `Papers.arxiv_2305_08861.descartes_splits_neg_roots`: Proposition `\label{realr}`.
- `Papers.arxiv_2305_08861.descartes_pos_eq_one_of_var_eq_one`,
  `Papers.arxiv_2305_08861.descartes_pos_eq_zero_of_var_eq_zero`,
  `Papers.arxiv_2305_08861.descartes_neg_eq_one_of_var_neg_eq_one`,
  `Papers.arxiv_2305_08861.descartes_neg_eq_zero_of_var_neg_eq_zero`:
  Corollary `\label{descartesconseq}`.

## Source correspondence

- `main.tex`, Section 1.1:
  - Display equation for `\mathrm{sign}(a)` (lines 78–84): `realSign`, `realSign_of_pos`,
    `realSign_zero`, `realSign_of_neg`.
  - Display equation `\mathrm{Var}(C(x)) \eqdef \mathrm{Var}(a_0, a_1, \ldots, a_n)` (line 85):
    `seqSignVariations`, `polySignVariations`, `polySignVariations_eq_seqSignVariations_desc`.
  - Proposition `\label{descartes}` (lines 88–93): `descartes_law_of_signs`,
    `descartes_law_of_signs_neg`.
  - Proposition `\label{realr}` (lines 95–99): `descartes_splits_pos_roots`,
    `descartes_splits_neg_roots`.
  - Corollary `\label{descartesconseq}` (lines 103–114):
    `descartes_pos_eq_one_of_var_eq_one`, `descartes_pos_eq_zero_of_var_eq_zero`,
    `descartes_neg_eq_one_of_var_neg_eq_one`, `descartes_neg_eq_zero_of_var_neg_eq_zero`.

## Source notes

None.
-/

namespace Papers.arxiv_2305_08861

open Polynomial SignType

public section

/-! ### 1. Sign function and sign variations -/

/-- The integer-valued sign function `\mathrm{sign}(a) \in \{+1, 0, -1\}` on `ℝ`. -/
@[expose] noncomputable def realSign (a : ℝ) : ℤ :=
  (SignType.sign a : ℤ)

/-- Definitional expansion of `realSign`. -/
theorem realSign_def (a : ℝ) : realSign a = (SignType.sign a : ℤ) :=
  rfl

/-- `realSign a = 1` when `0 < a`. -/
@[simp]
theorem realSign_of_pos {a : ℝ} (ha : 0 < a) : realSign a = 1 := by
  simp [realSign, sign_pos ha]

/-- `realSign 0 = 0`. -/
@[simp]
theorem realSign_zero : realSign 0 = 0 := by
  simp [realSign]

/-- `realSign a = -1` when `a < 0`. -/
@[simp]
theorem realSign_of_neg {a : ℝ} (ha : a < 0) : realSign a = -1 := by
  simp [realSign, sign_neg ha]

/-- Number of sign variations `\mathrm{Var}(b_0, b_1, \ldots, b_n)` of a real sequence after
dropping zeros. -/
@[expose] noncomputable def seqSignVariations (l : List ℝ) : ℕ :=
  l.signVariations

/-- Definitional expansion of `seqSignVariations`. -/
theorem seqSignVariations_def (l : List ℝ) : seqSignVariations l = l.signVariations :=
  rfl

/-- Number of sign variations `\mathrm{Var}(C(x))` of a real polynomial `C`. -/
@[expose] noncomputable def polySignVariations (C : ℝ[X]) : ℕ :=
  C.signVariations

/-- Definitional expansion of `polySignVariations`. -/
theorem polySignVariations_def (C : ℝ[X]) : polySignVariations C = C.signVariations :=
  rfl

/-- For any nonzero polynomial `C` of degree `n`, `polySignVariations C` equals the sign
variations of its descending coefficient sequence `[C.coeff n, C.coeff (n - 1), ..., C.coeff 0]`.
-/
theorem polySignVariations_eq_seqSignVariations_desc {C : ℝ[X]} (hC : C ≠ 0) :
    polySignVariations C =
      seqSignVariations ((List.range (C.natDegree + 1)).reverse.map C.coeff) := by
  rw [polySignVariations_def, seqSignVariations_def, Polynomial.signVariations,
    Polynomial.coeffList_of_ne_zero hC, List.map_reverse]

/-! ### 2. Sign-variation lemmas for structured `SignType` lists -/

private lemma signType_neg_ne_zero {s : SignType} (hs : s ≠ 0) : -s ≠ 0 := by
  cases s <;> simp at hs ⊢

/-- A list starting with a nonzero sign `s` followed only by entries equal to `s` or `0` has `0`
sign variations. -/
theorem signVariations_cons_suffix_same_or_zero {s : SignType} (hs : s ≠ 0) {l : List SignType}
    (hl : ∀ x ∈ l, x = s ∨ x = 0) :
    List.signVariations (s :: l) = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases hl x List.mem_cons_self with rfl | rfl
    · rw [List.signVariations_cons_cons_of_ne_zero xs hs hs]
      simp [ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)]
    · rw [List.signVariations_cons_zero_cons]
      exact ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)

/-- A list starting with a nonzero sign `s` followed only by entries equal to `-s` or `0` has at
most `1` sign variation. -/
theorem signVariations_cons_suffix_opp_or_zero_le_one {s : SignType} (hs : s ≠ 0)
    {l : List SignType} (hl : ∀ x ∈ l, x = -s ∨ x = 0) :
    List.signVariations (s :: l) ≤ 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases hl x List.mem_cons_self with rfl | rfl
    · have hns : -s ≠ 0 := signType_neg_ne_zero hs
      rw [List.signVariations_cons_cons_of_ne_zero xs hs hns]
      have h0 : List.signVariations (-s :: xs) = 0 := by
        refine signVariations_cons_suffix_same_or_zero hns fun y hy ↦ ?_
        exact hl y (List.mem_cons_of_mem _ hy)
      rw [h0]
      split_ifs <;> omega
    · rw [List.signVariations_cons_zero_cons]
      exact ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)

/-- A list starting with a nonzero sign `s`, followed by entries in `{-s, 0}`, and ending with
`-s` has `1` sign variation. -/
theorem signVariations_cons_append_singleton_opp {s : SignType} (hs : s ≠ 0) {l : List SignType}
    (hl : ∀ x ∈ l, x = -s ∨ x = 0) :
    List.signVariations (s :: (l ++ [-s])) = 1 := by
  have hns : -s ≠ 0 := signType_neg_ne_zero hs
  have hneq : sign s ≠ sign (-s) := by
    cases s <;> simp at hs ⊢
  induction l with
  | nil =>
    simp [List.signVariations_cons_cons_of_ne_zero [] hs hns, hneq]
  | cons x xs ih =>
    rcases hl x List.mem_cons_self with rfl | rfl
    · rw [List.cons_append, List.signVariations_cons_cons_of_ne_zero (xs ++ [-s]) hs hns,
        ite_eq_right hneq]
      have h0 : List.signVariations (-s :: (xs ++ [-s])) = 0 := by
        refine signVariations_cons_suffix_same_or_zero hns fun y hy ↦ ?_
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hl y (List.mem_cons_of_mem _ hy1)
        · rw [List.mem_singleton] at hy2
          exact Or.inl hy2
      omega
    · rw [List.cons_append, List.signVariations_cons_zero_cons]
      exact ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)

/-- A list `[t, t, ..., t, -t]` with `k` repeated `t` entries (`t ≠ 0`) has `1` sign variation. -/
theorem signVariations_cons_replicate_same_append_opp {t : SignType} (ht : t ≠ 0) (k : ℕ) :
    List.signVariations (t :: (List.replicate k t ++ [-t])) = 1 := by
  induction k with
  | zero =>
    have hneq : sign t ≠ sign (-t) := by cases t <;> simp at ht ⊢
    simp [List.signVariations_cons_cons_of_ne_zero [] ht (signType_neg_ne_zero ht), hneq]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append,
      List.signVariations_cons_cons_of_ne_zero _ ht ht, ite_eq_left rfl, add_zero]
    exact ih

/-- A list `[s, -s, ..., -s, s]` with `m ≥ 1` middle entries equal to `-s` and `s ≠ 0` has `2`
sign variations. -/
theorem signVariations_cons_replicate_opp_append_singleton {s : SignType} (hs : s ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) :
    List.signVariations (s :: (List.replicate m (-s) ++ [s])) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hns : -s ≠ 0 := signType_neg_ne_zero hs
  have hneq1 : sign s ≠ sign (-s) := by cases s <;> simp at hs ⊢
  have hnn : -(-s) = s := by cases s <;> decide
  rw [List.replicate_succ, List.cons_append,
    List.signVariations_cons_cons_of_ne_zero _ hs hns, ite_eq_right hneq1]
  have htail := signVariations_cons_replicate_same_append_opp hns k
  rw [hnn] at htail
  omega

/-! ### 3. Descartes' law of signs (parity, real-rooted equality, and consequences) -/

private lemma signVariations_X_pow_mul (m : ℕ) (Q : ℝ[X]) :
    (X ^ m * Q).signVariations = Q.signVariations := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : X ^ (m + 1) * Q = X * (X ^ m * Q) := by ring
    rw [hmul, ← ih]
    rcases eq_or_ne (X ^ m * Q) 0 with h0 | hne
    · simp [h0]
    · rw [Polynomial.signVariations_eq_signVariations_map_coeff hne]
      have hXne : X * (X ^ m * Q) ≠ 0 := mul_ne_zero X_ne_zero hne
      rw [Polynomial.signVariations_eq_signVariations_map_coeff hXne,
        Polynomial.natDegree_X_mul hne]
      have hrange :
          (List.range ((X ^ m * Q).natDegree + 1 + 1)).map (X * (X ^ m * Q)).coeff =
            0 :: (List.range ((X ^ m * Q).natDegree + 1)).map (X ^ m * Q).coeff := by
        rw [List.range_succ_eq_map, List.map_cons, Polynomial.coeff_X_mul_zero, List.map_map]
        congr 1
        refine List.map_congr_left fun k _ ↦ ?_
        simp
      rw [hrange, List.signVariations_zero_cons]

private lemma even_signVariations_cons_append_singleton (s b : SignType) (hs : s ≠ 0) (hb : b ≠ 0)
    (l : List SignType) :
    Even (List.signVariations (s :: (l ++ [b]))) ↔ s = b := by
  induction l generalizing s with
  | nil =>
    rw [List.nil_append, List.signVariations_cons_cons_of_ne_zero [] hs hb,
      List.signVariations_singleton, zero_add]
    have hss : sign s = s := by cases s <;> rfl
    have hbb : sign b = b := by cases b <;> rfl
    rw [hss, hbb]
    split_ifs with hsb
    · simp [hsb]
    · simp [hsb]
  | cons x xs ih =>
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [List.cons_append, List.signVariations_cons_zero_cons]
      exact ih s hs
    · rw [List.cons_append, List.signVariations_cons_cons_of_ne_zero (xs ++ [b]) hs hx0]
      have hss : sign s = s := by cases s <;> rfl
      have hxx : sign x = x := by cases x <;> rfl
      rw [hss, hxx]
      by_cases hsx : s = x
      · rw [ite_eq_left hsx, add_zero, ih x hx0, hsx]
      · rw [ite_eq_right hsx, Nat.even_add_one, ih x hx0]
        cases s <;> cases x <;> cases b <;> simp at hs hx0 hb hsx ⊢

private lemma even_signVariations_iff_sign_eq {Q : ℝ[X]} (hQ : Q ≠ 0) (hQ0 : Q.coeff 0 ≠ 0) :
    Even Q.signVariations ↔
      SignType.sign (Q.coeff 0) = SignType.sign Q.leadingCoeff := by
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  set a : SignType := SignType.sign (Q.coeff 0)
  set b : SignType := SignType.sign Q.leadingCoeff
  have ha : a ≠ 0 := by simp [a, sign_eq_zero_iff, hQ0]
  have hb : b ≠ 0 := by simp [b, sign_eq_zero_iff, hlc]
  have hvar : Q.signVariations =
      (((List.range (Q.natDegree + 1)).map Q.coeff).map SignType.sign).signVariations := by
    rw [Polynomial.signVariations_eq_signVariations_map_coeff hQ, ← List.signVariations_map_sign]
  cases hd : Q.natDegree with
  | zero =>
    have hlc0 : Q.leadingCoeff = Q.coeff 0 := by rw [Polynomial.leadingCoeff, hd]
    have hvar0 : Q.signVariations = 0 := by
      rw [hvar, hd]
      simp
    simp [hvar0, a, b, hlc0]
  | succ d =>
    have hdecomp :
        ((List.range (Q.natDegree + 1)).map Q.coeff).map SignType.sign =
          a :: ((List.range d).map (fun k ↦ SignType.sign (Q.coeff (k + 1))) ++ [b]) := by
      rw [hd, List.range_succ, List.range_succ_eq_map, List.cons_append, List.map_cons,
        List.map_cons, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
      have h0 : SignType.sign (Q.coeff 0) = a := rfl
      have hlast : SignType.sign (Q.coeff (d + 1)) = b := by
        simp [b, Polynomial.leadingCoeff, hd]
      rw [h0, hlast]
      simp [List.map_map, Function.comp_def]
    rw [hvar, hdecomp]
    exact even_signVariations_cons_append_singleton a b ha hb _

private lemma sign_coeff_zero_eq_sign_leadingCoeff_of_no_pos_roots {Q : ℝ[X]} (hQ : Q ≠ 0)
    (hQ0 : Q.coeff 0 ≠ 0) (hnopos : Q.roots.countP (0 < ·) = 0) :
    SignType.sign (Q.coeff 0) = SignType.sign Q.leadingCoeff := by
  have hlc : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  have hnoroot : ∀ x : ℝ, 0 < x → Q.eval x ≠ 0 := by
    intro x hx hxz
    have hmem : x ∈ Q.roots := (Polynomial.mem_roots hQ).mpr hxz
    have hpos : 0 < Q.roots.countP (0 < ·) :=
      Multiset.countP_pos.mpr ⟨x, hmem, hx⟩
    omega
  let B : ℝ := ∑ k ∈ Finset.range Q.natDegree, |Q.coeff k|
  let M : ℝ := 1 + B / |Q.leadingCoeff|
  have hM_pos : 0 < M := by
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hdiv : 0 ≤ B / |Q.leadingCoeff| := div_nonneg hB (abs_nonneg _)
    linarith
  have hM_ge_one : 1 ≤ M := by
    have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hdiv : 0 ≤ B / |Q.leadingCoeff| := div_nonneg hB (abs_nonneg _)
    linarith
  have hM_sign : 0 < Q.leadingCoeff * Q.eval M := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    have habs_lt : |∑ k ∈ Finset.range Q.natDegree, Q.coeff k * M ^ k| <
        |Q.leadingCoeff| * M ^ Q.natDegree := by
      cases hd : Q.natDegree with
      | zero =>
        simp [abs_pos.mpr hlc]
      | succ d =>
        have htail_bound :
            |∑ k ∈ Finset.range (d + 1), Q.coeff k * M ^ k| ≤ B * M ^ d := by
          calc
            |∑ k ∈ Finset.range (d + 1), Q.coeff k * M ^ k|
                ≤ ∑ k ∈ Finset.range (d + 1), |Q.coeff k * M ^ k| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range (d + 1), |Q.coeff k| * M ^ d := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                rw [abs_mul, abs_pow, abs_of_pos hM_pos]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hM_ge_one (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
                  (abs_nonneg _)
            _ = B * M ^ d := by simp [B, hd, Finset.sum_mul]
        have hdom : B * M ^ d < |Q.leadingCoeff| * M ^ (d + 1) := by
          have hpow_pos : 0 < M ^ d := pow_pos hM_pos d
          have hlt : B / |Q.leadingCoeff| < M := by dsimp [M]; linarith
          have hmul : B < |Q.leadingCoeff| * M := by
            have := (div_lt_iff₀ (abs_pos.mpr hlc)).mp hlt
            linarith
          calc
            B * M ^ d < (|Q.leadingCoeff| * M) * M ^ d :=
              mul_lt_mul_of_pos_right hmul hpow_pos
            _ = |Q.leadingCoeff| * M ^ (d + 1) := by ring
        exact lt_of_le_of_lt htail_bound hdom
    have hneg_lt := (abs_lt.mp habs_lt).1
    have hpos_lt := (abs_lt.mp habs_lt).2
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · have habs : |Q.leadingCoeff| = -Q.leadingCoeff := abs_of_neg hneg
      rw [habs] at hpos_lt
      have heval_neg : ∑ k ∈ Finset.range Q.natDegree, Q.coeff k * M ^ k +
          Q.coeff Q.natDegree * M ^ Q.natDegree < 0 := by
        change ∑ k ∈ Finset.range Q.natDegree, Q.coeff k * M ^ k +
          Q.leadingCoeff * M ^ Q.natDegree < 0
        linarith
      exact mul_pos_of_neg_of_neg hneg heval_neg
    · have habs : |Q.leadingCoeff| = Q.leadingCoeff := abs_of_pos hpos
      rw [habs] at hneg_lt
      have heval_pos : 0 < ∑ k ∈ Finset.range Q.natDegree, Q.coeff k * M ^ k +
          Q.coeff Q.natDegree * M ^ Q.natDegree := by
        change 0 < ∑ k ∈ Finset.range Q.natDegree, Q.coeff k * M ^ k +
          Q.leadingCoeff * M ^ Q.natDegree
        linarith
      exact mul_pos hpos heval_pos
  have h0M_sign : 0 < Q.coeff 0 * Q.eval M := by
    by_contra hle
    push Not at hle
    have h0_eq : Q.eval 0 = Q.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero Q).symm
    have h0_ne : Q.eval 0 ≠ 0 := by rw [h0_eq]; exact hQ0
    have hM_ne : Q.eval M ≠ 0 := right_ne_zero_of_mul (ne_of_gt hM_sign)
    have hprod_neg : Q.eval 0 * Q.eval M < 0 := by
      rw [h0_eq]
      exact lt_of_le_of_ne hle (mul_ne_zero hQ0 hM_ne)
    rcases lt_or_gt_of_ne h0_ne with h0neg | h0pos
    · have hMpos : 0 < Q.eval M := pos_of_mul_neg_right hprod_neg (le_of_lt h0neg)
      have h0mem : (0 : ℝ) ∈ Set.Icc (Q.eval 0) (Q.eval M) := ⟨le_of_lt h0neg, le_of_lt hMpos⟩
      obtain ⟨r, hrIcc, hr0⟩ :=
        intermediate_value_Icc (le_of_lt hM_pos) Q.continuous.continuousOn h0mem
      have hr_ne0 : r ≠ 0 := fun h ↦ h0_ne (h ▸ hr0)
      have hr_pos : 0 < r := lt_of_le_of_ne hrIcc.1 hr_ne0.symm
      exact hnoroot r hr_pos hr0
    · have hMneg : Q.eval M < 0 := neg_of_mul_neg_right hprod_neg (le_of_lt h0pos)
      have h0mem : (0 : ℝ) ∈ Set.Icc (Q.eval M) (Q.eval 0) := ⟨le_of_lt hMneg, le_of_lt h0pos⟩
      obtain ⟨r, hrIcc, hr0⟩ :=
        intermediate_value_Icc' (le_of_lt hM_pos) Q.continuous.continuousOn h0mem
      have hr_ne0 : r ≠ 0 := fun h ↦ h0_ne (h ▸ hr0)
      have hr_pos : 0 < r := lt_of_le_of_ne hrIcc.1 hr_ne0.symm
      exact hnoroot r hr_pos hr0
  have hprod_0_lc : 0 < Q.coeff 0 * Q.leadingCoeff := by
    have h1 := mul_pos h0M_sign hM_sign
    have hsq : 0 < (Q.eval M) ^ 2 := sq_pos_of_ne_zero (right_ne_zero_of_mul (ne_of_gt hM_sign))
    have h2 : (Q.coeff 0 * Q.leadingCoeff) * (Q.eval M) ^ 2 =
        (Q.coeff 0 * Q.eval M) * (Q.leadingCoeff * Q.eval M) := by ring
    rw [← h2] at h1
    exact pos_of_mul_pos_left h1 (le_of_lt hsq)
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · have h0neg : Q.coeff 0 < 0 := neg_of_mul_pos_left hprod_0_lc (le_of_lt hneg)
    rw [sign_neg h0neg, sign_neg hneg]
  · have h0pos : 0 < Q.coeff 0 := pos_of_mul_pos_left hprod_0_lc (le_of_lt hpos)
    rw [sign_pos h0pos, sign_pos hpos]

private lemma parity_roots_countP_pos_of_coeff_zero_ne_zero :
    ∀ (d : ℕ) {Q : ℝ[X]}, Q.natDegree = d → Q ≠ 0 → Q.coeff 0 ≠ 0 →
      (Even (Q.roots.countP (0 < ·)) ↔
        SignType.sign (Q.coeff 0) = SignType.sign Q.leadingCoeff) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hdeg hQ hQ0
    by_cases hpos : ∃ r ∈ Q.roots, 0 < r
    · obtain ⟨r, hr_mem, hr_pos⟩ := hpos
      have hr_root : Q.IsRoot r := (Polynomial.mem_roots hQ).mp hr_mem
      rcases dvd_iff_isRoot.mpr hr_root with ⟨Q₁, rfl⟩
      have hQ₁_ne : Q₁ ≠ 0 := right_ne_zero_of_mul hQ
      have hXr_ne : (X - C r : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hdeg₁ : Q₁.natDegree < d := by
        rw [← hdeg, Polynomial.natDegree_mul hXr_ne hQ₁_ne, Polynomial.natDegree_X_sub_C]
        omega
      have hQ₁_0 : Q₁.coeff 0 ≠ 0 := by
        intro h0
        apply hQ0
        simp [h0]
      have hroots : ((X - C r) * Q₁).roots.countP (0 < ·) = Q₁.roots.countP (0 < ·) + 1 := by
        rw [Polynomial.roots_mul hQ, Polynomial.roots_X_sub_C, Multiset.countP_add]
        have hsing : ({r} : Multiset ℝ).countP (0 < ·) = 1 := by
          rw [← Multiset.cons_zero, Multiset.countP_cons_of_pos _ hr_pos, Multiset.countP_zero]
        rw [hsing, add_comm]
      have hlc_eq : ((X - C r) * Q₁).leadingCoeff = Q₁.leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_sub_C, one_mul]
      have hc0_eq : ((X - C r) * Q₁).coeff 0 = -r * Q₁.coeff 0 := by
        simp [sub_eq_add_neg]
      have hnr : -r < 0 := neg_lt_zero.mpr hr_pos
      have hsign_c0 : SignType.sign (((X - C r) * Q₁).coeff 0) = -SignType.sign (Q₁.coeff 0) := by
        rw [hc0_eq, sign_mul, sign_neg hnr]
        cases SignType.sign (Q₁.coeff 0) <;> rfl
      rw [hroots, Nat.even_add_one, ih Q₁.natDegree hdeg₁ rfl hQ₁_ne hQ₁_0, hlc_eq, hsign_c0]
      have h1 : SignType.sign (Q₁.coeff 0) ≠ 0 := by simp [sign_eq_zero_iff, hQ₁_0]
      have h2 : SignType.sign Q₁.leadingCoeff ≠ 0 := by
        simp [sign_eq_zero_iff, leadingCoeff_ne_zero.mpr hQ₁_ne]
      generalize SignType.sign (Q₁.coeff 0) = s1 at h1 ⊢
      generalize SignType.sign Q₁.leadingCoeff = s2 at h2 ⊢
      cases s1 <;> cases s2 <;> simp at h1 h2 ⊢
    · push Not at hpos
      have hnopos : Q.roots.countP (0 < ·) = 0 :=
        Multiset.countP_eq_zero.mpr fun r hr ↦ not_lt.mpr (hpos r hr)
      rw [hnopos]
      simp [sign_coeff_zero_eq_sign_leadingCoeff_of_no_pos_roots hQ hQ0 hnopos]

private lemma exists_X_pow_mul_coeff_zero_ne_zero :
    ∀ (d : ℕ) {C : ℝ[X]}, C.natDegree = d → C ≠ 0 →
      ∃ (m : ℕ) (Q : ℝ[X]), Q ≠ 0 ∧ Q.coeff 0 ≠ 0 ∧ C = X ^ m * Q := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro C hdeg hC
    by_cases h0 : C.coeff 0 = 0
    · have hXmul : X * C.divX = C := by
        have h := Polynomial.X_mul_divX_add C
        simpa [h0] using h
      have hdiv_ne : C.divX ≠ 0 := by
        intro hd0
        apply hC
        rw [← hXmul, hd0, mul_zero]
      have hdeg_div : C.divX.natDegree < d := by
        have hdeg_eq : (X * C.divX).natDegree = C.divX.natDegree + 1 :=
          Polynomial.natDegree_X_mul hdiv_ne
        rw [hXmul, hdeg] at hdeg_eq
        omega
      obtain ⟨m, Q, hQne, hQ0, hCdiv⟩ := ih C.divX.natDegree hdeg_div rfl hdiv_ne
      refine ⟨m + 1, Q, hQne, hQ0, ?_⟩
      rw [← hXmul, hCdiv]
      ring
    · exact ⟨0, C, hC, h0, by simp⟩

/-- **Descartes' Law of Signs** (Proposition `\label{descartes}`): for any nonzero real
polynomial `C`, the number of positive real roots of `C` (counted with multiplicities) equals
`\mathrm{Var}(C(x)) - 2k` for some nonnegative integer `k`. -/
theorem descartes_law_of_signs {C : ℝ[X]} (hC : C ≠ 0) :
    ∃ k : ℕ, C.roots.countP (0 < ·) + 2 * k = polySignVariations C := by
  have hle : C.roots.countP (0 < ·) ≤ C.signVariations :=
    Polynomial.roots_countP_pos_le_signVariations C
  obtain ⟨m, Q, hQ_ne, hQ_coeff0, hCeq⟩ :=
    exists_X_pow_mul_coeff_zero_ne_zero C.natDegree rfl hC
  have hroots_eq : C.roots.countP (0 < ·) = Q.roots.countP (0 < ·) := by
    have hpow_ne : (X : ℝ[X]) ^ m ≠ 0 := pow_ne_zero _ X_ne_zero
    have hmul_ne : (X : ℝ[X]) ^ m * Q ≠ 0 := mul_ne_zero hpow_ne hQ_ne
    conv_lhs => rw [hCeq]
    rw [Polynomial.roots_mul hmul_ne, Polynomial.roots_X_pow, Multiset.countP_add]
    have hrep0 : (m • ({0} : Multiset ℝ)).countP (0 < ·) = 0 :=
      Multiset.countP_eq_zero.mpr (by simp)
    rw [hrep0, zero_add]
  have hvar_eq : C.signVariations = Q.signVariations := by
    conv_lhs => rw [hCeq]
    exact signVariations_X_pow_mul m Q
  have heven : Even (Q.roots.countP (0 < ·)) ↔ Even Q.signVariations := by
    rw [parity_roots_countP_pos_of_coeff_zero_ne_zero Q.natDegree rfl hQ_ne hQ_coeff0,
      even_signVariations_iff_sign_eq hQ_ne hQ_coeff0]
  rw [hroots_eq, hvar_eq] at hle
  rw [polySignVariations_def, hroots_eq, hvar_eq]
  refine ⟨(Q.signVariations - Q.roots.countP (0 < ·)) / 2, ?_⟩
  have hdiff_even : Even (Q.signVariations - Q.roots.countP (0 < ·)) := by
    rw [Nat.even_sub hle]
    exact heven.symm
  obtain ⟨k, hk⟩ := hdiff_even
  omega

/-- Descartes' law of signs applied to `C(-X)` for negative real roots of `C`. -/
theorem descartes_law_of_signs_neg {C : ℝ[X]} (hC : C ≠ 0) :
    ∃ k : ℕ, C.roots.countP (· < 0) + 2 * k = polySignVariations (C.comp (-X)) := by
  have hneg_ne : C.comp (-X) ≠ 0 := mt Polynomial.comp_neg_X_eq_zero_iff.mp hC
  rw [Polynomial.roots_countP_neg_eq_pos_comp_neg_X]
  exact descartes_law_of_signs hneg_ne

/-- **Real-rooted equality** (Proposition `\label{realr}`): if all roots of `C` are real
(`C.Splits`), then the number of positive real roots of `C` (counted with multiplicities) equals
`\mathrm{Var}(C(x))`. -/
theorem descartes_splits_pos_roots {C : ℝ[X]} (hC : C.Splits) :
    C.roots.countP (0 < ·) = polySignVariations C := by
  rw [polySignVariations]
  exact Polynomial.roots_countP_pos_eq_signVariations_of_splits hC

/-- If all roots of `C` are real (`C.Splits`), then the number of negative real roots of `C`
(counted with multiplicities) equals `\mathrm{Var}(C(-x))`. -/
theorem descartes_splits_neg_roots {C : ℝ[X]} (hC : C.Splits) :
    C.roots.countP (· < 0) = polySignVariations (C.comp (-X)) := by
  rw [polySignVariations]
  exact Polynomial.roots_countP_neg_eq_signVariations_comp_neg_X_of_splits hC

/-- **Corollary `\label{descartesconseq}` (1)**: if `\mathrm{Var}(C(x)) = 1`, then `C` has
exactly one positive real root (counted with multiplicities). -/
theorem descartes_pos_eq_one_of_var_eq_one {C : ℝ[X]} (hvar : polySignVariations C = 1) :
    C.roots.countP (0 < ·) = 1 := by
  have hC : C ≠ 0 := by
    intro h0
    simp [polySignVariations, h0] at hvar
  obtain ⟨k, hk⟩ := descartes_law_of_signs hC
  omega

/-- **Corollary `\label{descartesconseq}` (2)**: if `\mathrm{Var}(C(x)) = 0`, then `C` has no
positive real roots. -/
theorem descartes_pos_eq_zero_of_var_eq_zero {C : ℝ[X]} (hvar : polySignVariations C = 0) :
    C.roots.countP (0 < ·) = 0 := by
  have hle : C.roots.countP (0 < ·) ≤ polySignVariations C :=
    Polynomial.roots_countP_pos_le_signVariations C
  omega

/-- **Corollary `\label{descartesconseq}` (3)**: if `\mathrm{Var}(C(-x)) = 1`, then `C` has
exactly one negative real root (counted with multiplicities). -/
theorem descartes_neg_eq_one_of_var_neg_eq_one {C : ℝ[X]}
    (hvar : polySignVariations (C.comp (-X)) = 1) :
    C.roots.countP (· < 0) = 1 := by
  rw [Polynomial.roots_countP_neg_eq_pos_comp_neg_X]
  exact descartes_pos_eq_one_of_var_eq_one hvar

/-- **Corollary `\label{descartesconseq}` (4)**: if `\mathrm{Var}(C(-x)) = 0`, then `C` has no
negative real roots. -/
theorem descartes_neg_eq_zero_of_var_neg_eq_zero {C : ℝ[X]}
    (hvar : polySignVariations (C.comp (-X)) = 0) :
    C.roots.countP (· < 0) = 0 := by
  rw [Polynomial.roots_countP_neg_eq_pos_comp_neg_X]
  exact descartes_pos_eq_zero_of_var_eq_zero hvar

/-- If `\mathrm{Var}(C(x)) ≤ 1`, then `C` has at most one positive real root. -/
theorem descartes_pos_le_one_of_var_le_one {C : ℝ[X]} (hvar : polySignVariations C ≤ 1) :
    C.roots.countP (0 < ·) ≤ 1 := by
  have hle : C.roots.countP (0 < ·) ≤ polySignVariations C :=
    Polynomial.roots_countP_pos_le_signVariations C
  omega

/-- If `\mathrm{Var}(C(-x)) ≤ 1`, then `C` has at most one negative real root. -/
theorem descartes_neg_le_one_of_var_neg_le_one {C : ℝ[X]}
    (hvar : polySignVariations (C.comp (-X)) ≤ 1) :
    C.roots.countP (· < 0) ≤ 1 := by
  rw [Polynomial.roots_countP_neg_eq_pos_comp_neg_X]
  exact descartes_pos_le_one_of_var_le_one hvar

/-- If `\mathrm{Var}(C(x)) = 2`, then `C` has either `0` or `2` positive real roots. -/
theorem descartes_pos_eq_zero_or_two_of_var_eq_two {C : ℝ[X]} (hC : C ≠ 0)
    (hvar : polySignVariations C = 2) :
    C.roots.countP (0 < ·) = 0 ∨ C.roots.countP (0 < ·) = 2 := by
  obtain ⟨k, hk⟩ := descartes_law_of_signs hC
  omega

/-- If `\mathrm{Var}(C(-x)) = 2`, then `C` has either `0` or `2` negative real roots. -/
theorem descartes_neg_eq_zero_or_two_of_var_neg_eq_two {C : ℝ[X]} (hC : C ≠ 0)
    (hvar : polySignVariations (C.comp (-X)) = 2) :
    C.roots.countP (· < 0) = 0 ∨ C.roots.countP (· < 0) = 2 := by
  have hneg_ne : C.comp (-X) ≠ 0 := mt Polynomial.comp_neg_X_eq_zero_iff.mp hC
  rw [Polynomial.roots_countP_neg_eq_pos_comp_neg_X]
  exact descartes_pos_eq_zero_or_two_of_var_eq_two hneg_ne hvar

end

end Papers.arxiv_2305_08861
