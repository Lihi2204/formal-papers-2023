module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Bourn, William Q. Erickson,
   "Palindromicity of the numerator of a statistical generating function", arXiv:2307.02652v3,
   https://arxiv.org/abs/2307.02652v3, DOI: https://doi.org/10.1016/j.disc.2024.114336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import Papers.arxiv_2307_02652.GeneratingSeries

/-!
# Combinatorial Interpretation and Palindromicity of `N_{pq}(t)` and `N_n(t)`

This module formalizes Section 3 (together with explicit Section 2.2 recalls) of Bourn and Erickson
(*"Palindromicity of the numerator of a statistical generating function"*,
`main.tex`, `arXiv:2307.02652v3`), interpreting the numerator
polynomials `N_{pq}(t)` via Young-diagram symmetric difference sums `YoungDiagram.symmDiffSum` and
deducing the palindromicity part of Theorem 1.1:

1. **Section 2.2 recalls (`card_boxDiagram`, `symmDiffCard_example`, `symmDiffSum_conjugate`,
   `symmDiffSum_construction`)**:
   Recalls `|\Par(a \times b)| = \binom{a + b}{a}`, the concrete `|(6,5,2,2,1) △ (4,4,4,3)| = 7`
   example, Lemma 2.2, and Lemma 2.3.
2. **Combinatorial interpretation of `N_{pq}(t)` and `N_n(t)`**:
   Using the inclusion–exclusion recurrence `YoungDiagram.symmDiffSum_add_rec` together with the
   `l = 0` / `m = 0` boundary recurrence derived from complementary duality
   `YoungDiagram.BoxDiagram.card_add_card_dual`, we prove
   `NpqPoly_eq_sum_symmDiffSum` and its coefficient form `coeff_NpqPoly_eq_symmDiffSum`, then
   specialize to the diagonal `NPoly_eq_sum_symmDiffSumDiag` and `coeff_NPoly_eq_symmDiffSumDiag`
   (noting `YoungDiagram.symmDiffSumDiag n 0 = 0`), yielding coefficient nonnegativity, exact
   positivity support `1 ≤ k ∧ k ≤ n - 1`, `natDegree`, `natTrailingDegree = 1`, and nonvanishing
   for `2 ≤ n`.
3. **Palindromicity of `N_n(t)`**:
   Applying conjugate symmetry `YoungDiagram.symmDiffSum_transpose`, we prove coefficient reflection
   `coeff_NPoly_sub`, degree-`n` palindromicity `isPalindromicAt_NPoly`, total-degree palindromicity
   `NPoly_palindromic_totalDegree` (matching `d := a + b` with `a = natTrailingDegree = 1` and
   `b = natDegree = n - 1`), and self-reciprocity of the shifted quotient
   `((NPoly n) /ₘ Polynomial.X).reverse = (NPoly n) /ₘ Polynomial.X` together with
   `(NPoly n).reverse = (NPoly n) /ₘ Polynomial.X`.
4. **Concrete `n = 4` witness**:
   `NPoly_four_symmDiffSumDiag_witness` verifies the coefficients `20, 56, 20` of `N_4(t)` against
   `symmDiffSumDiag 1 3`, `symmDiffSumDiag 2 2`, `symmDiffSumDiag 3 1`, together with
   `(NPoly 4).IsPalindromicAt 4`, `natTrailingDegree = 1`, `natDegree = 3`, and self-reciprocity of
   `(NPoly 4) /ₘ Polynomial.X`.

## Main declarations

- `card_boxDiagram`, `symmDiffCard_example`, `symmDiffSum_conjugate`, `symmDiffSum_construction`.
- `NpqPoly_eq_sum_symmDiffSum`, `coeff_NpqPoly_eq_symmDiffSum`, `NPoly_eq_sum_symmDiffSumDiag`,
  `coeff_NPoly_eq_symmDiffSumDiag`, `coeff_NPoly_nonneg`, `coeff_NPoly_pos_iff`,
  `natDegree_NPoly_eq`, `natTrailingDegree_NPoly_eq`, `NPoly_ne_zero`.
- `coeff_NPoly_sub`, `isPalindromicAt_NPoly`, `NPoly_palindromic_totalDegree`,
  `reverse_NPoly_divByMonic_X`, `reverse_NPoly_eq_divByMonic_X`,
  `NPoly_four_symmDiffSumDiag_witness` (all in `namespace Papers.arxiv_2307_02652`).

## Source correspondence

Anchored to `main.tex` (Sections 1.2, 2.2, and 3):

- `\eqref{size Par ab}` (lines 211–214): `card_boxDiagram`.
- Inline symmetric-difference example (`|(6, 5, 2, 2, 1) △ (4, 4, 4, 3)| = 7`, lines 224–229):
  `symmDiffCard_example`.
-  (Lemma 2.2, lines 236–239): `symmDiffSum_conjugate`.
-  (Lemma 2.3, lines 246–257) and Remark 2.4 (lines 293–306,
  diagrammatic strip visualization of Lemma 2.3): `symmDiffSum_construction` (established in
  `PaperLib.Combinatorics.Young.BoxSymmetricDiff` via `YoungDiagram.symmDiffCard`,
  `YoungDiagram.symmDiffCard_eq_sum_range_rowLen_abs`, `YoungDiagram.symmDiffSum_transpose`,
  `YoungDiagram.symmDiffSum_rec`, `YoungDiagram.symmDiffSum_add_rec`).
-  (lines 311–320, `\eqref{Npq in theorem}`):
  `NpqPoly_eq_sum_symmDiffSum`, `coeff_NpqPoly_eq_symmDiffSum`, `NPoly_eq_sum_symmDiffSumDiag`,
  `coeff_NPoly_eq_symmDiffSumDiag`, `coeff_NPoly_nonneg`, `coeff_NPoly_pos_iff`,
  `natDegree_NPoly_eq`, `natTrailingDegree_NPoly_eq`, `NPoly_ne_zero`.
-  (lines 368–380, plus lines 113–114):
  `coeff_NPoly_sub`, `isPalindromicAt_NPoly`, `NPoly_palindromic_totalDegree`,
  `reverse_NPoly_divByMonic_X`, `reverse_NPoly_eq_divByMonic_X`.
- Example 3.3 (`n = 4`, lines 382–425): `NPoly_four_symmDiffSumDiag_witness`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2307_02652

open Combinatorics

/-! ### Section 2.2 recalls for rectangular Young diagrams and symmetric differences -/

/-- Cardinality of the set of Young diagrams fitting inside an `a × b` rectangle
(`\eqref{size Par ab}`): `|\Par(a \times b)| = \binom{a + b}{a}`. -/
theorem card_boxDiagram (a b : ℕ) :
    Fintype.card (YoungDiagram.BoxDiagram a b) = (a + b).choose a :=
  YoungDiagram.BoxDiagram.card_boxDiagram a b

/-- Concrete symmetric-difference example (`main.tex` lines 224–229):
`|(6, 5, 2, 2, 1) \triangle (4, 4, 4, 3)| = 7`. -/
theorem symmDiffCard_example :
    (YoungDiagram.ofRowLensFin ![6, 5, 2, 2, 1]
        (Fin.antitone_iff_succ_le.mpr (by decide))).symmDiffCard
      (YoungDiagram.ofRowLensFin ![4, 4, 4, 3]
        (Fin.antitone_iff_succ_le.mpr (by decide))) = 7 :=
  YoungDiagram.symmDiffCard_sixFiveTwoTwoOne_fourFourFourThree

/-- Lemma 2.2: conjugate symmetry
`\Stri(a, b \mid c, d) = \Stri(b, a \mid d, c)`. -/
theorem symmDiffSum_conjugate (a b c d : ℕ) :
    YoungDiagram.symmDiffSum a b c d = YoungDiagram.symmDiffSum b a d c :=
  YoungDiagram.symmDiffSum_transpose a b c d

/-- Lemma 2.3: inclusion–exclusion recurrence for
`\Stri(k, \ell \mid k, m)` for positive integers `k, \ell, m`. -/
theorem symmDiffSum_construction {k l m : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hm : 1 ≤ m) :
    YoungDiagram.symmDiffSum k l k m =
      YoungDiagram.symmDiffSum k (l - 1) k m + YoungDiagram.symmDiffSum k l k (m - 1) -
        YoungDiagram.symmDiffSum k (l - 1) k (m - 1) +
        YoungDiagram.symmDiffSum (k - 1) l (k - 1) m +
        Int.natAbs ((l : ℤ) - m) *
          Fintype.card (YoungDiagram.BoxDiagram (k - 1) l) *
          Fintype.card (YoungDiagram.BoxDiagram (k - 1) m) :=
  YoungDiagram.symmDiffSum_rec k l m hk hl hm

/-! ### Boundary recurrences for `YoungDiagram.symmDiffSum` and combinatorial form of `N_{pq}(t)` -/

private lemma symmDiffSum_zero_height (a b : ℕ) :
    YoungDiagram.symmDiffSum 0 a 0 b = 0 := by
  rw [YoungDiagram.symmDiffSum_zero_fst, ← YoungDiagram.symmDiffSum_zero_fst b 0 b,
    ← YoungDiagram.symmDiffSumDiag_def, YoungDiagram.symmDiffSumDiag_zero_left]

private lemma two_mul_symmDiffSum_zero_snd (k m : ℕ) :
    2 * YoungDiagram.symmDiffSum k 0 k m = k * m * (k + m).choose k := by
  rw [YoungDiagram.symmDiffSum_zero_snd]
  have hdual :
      ∑ lam : YoungDiagram.BoxDiagram k m, lam.dual.1.card =
        ∑ lam : YoungDiagram.BoxDiagram k m, lam.1.card :=
    Fintype.sum_bijective YoungDiagram.BoxDiagram.dual
      (Function.Involutive.bijective YoungDiagram.BoxDiagram.dual_dual) _ _ fun _ ↦ rfl
  have hsum :
      2 * ∑ lam : YoungDiagram.BoxDiagram k m, lam.1.card =
        ∑ lam : YoungDiagram.BoxDiagram k m, (lam.1.card + lam.dual.1.card) := by
    rw [Finset.sum_add_distrib, hdual, two_mul]
  rw [hsum]
  simp_rw [YoungDiagram.BoxDiagram.card_add_card_dual, Finset.sum_const, Finset.card_univ,
    YoungDiagram.BoxDiagram.card_boxDiagram, smul_eq_mul]
  ring

private lemma symmDiffSum_zero_snd_rec {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    YoungDiagram.symmDiffSum k 0 k m =
      YoungDiagram.symmDiffSum k 0 k (m - 1) +
        YoungDiagram.symmDiffSum (k - 1) 0 (k - 1) m +
        m * Fintype.card (YoungDiagram.BoxDiagram (k - 1) m) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have hmul :
      2 * YoungDiagram.symmDiffSum (k' + 1) 0 (k' + 1) (m' + 1) =
        2 * (YoungDiagram.symmDiffSum (k' + 1) 0 (k' + 1) m' +
          YoungDiagram.symmDiffSum k' 0 k' (m' + 1) +
          (m' + 1) * Fintype.card (YoungDiagram.BoxDiagram k' (m' + 1))) := by
    rw [mul_add, mul_add, two_mul_symmDiffSum_zero_snd, two_mul_symmDiffSum_zero_snd,
      two_mul_symmDiffSum_zero_snd, YoungDiagram.BoxDiagram.card_boxDiagram]
    have h1 : (k' + m' + 2).choose (k' + 1) * (k' + 1) =
        (k' + m' + 2) * (k' + m' + 1).choose k' := by
      simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq (k' + m' + 1) k').symm
    have h2 : (k' + 1 + m').choose (k' + 1) * (k' + 1) =
        (k' + 1 + m').choose k' * (m' + 1) := by
      have h := Nat.choose_succ_right_eq (k' + 1 + m') k'
      rwa [show k' + 1 + m' - k' = m' + 1 by omega] at h
    have hsum1 : (k' + 1) + (m' + 1) = k' + m' + 2 := by omega
    have hsum2 : k' + 1 + m' = k' + m' + 1 := by omega
    rw [hsum1]
    calc
      (k' + 1) * (m' + 1) * (k' + m' + 2).choose (k' + 1)
          = (m' + 1) * ((k' + m' + 2).choose (k' + 1) * (k' + 1)) := by ring
      _ = (m' + 1) * ((k' + m' + 2) * (k' + m' + 1).choose k') := by rw [h1]
      _ = m' * ((k' + 1 + m').choose k' * (m' + 1)) +
            k' * (m' + 1) * (k' + (m' + 1)).choose k' +
            2 * ((m' + 1) * (k' + (m' + 1)).choose k') := by
          rw [hsum2, show k' + (m' + 1) = k' + m' + 1 by omega]
          ring
      _ = (k' + 1) * m' * (k' + 1 + m').choose (k' + 1) +
            k' * (m' + 1) * (k' + (m' + 1)).choose k' +
            2 * ((m' + 1) * (k' + (m' + 1)).choose k') := by
          rw [← h2]
          ring
  omega

private lemma symmDiffSum_rec_of_le {p q k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p) (hkq : k ≤ q) :
    (YoungDiagram.symmDiffSum k (p - k) k (q - k) : ℤ) =
      (if k ≤ min (p - 1) q then (YoungDiagram.symmDiffSum k (p - 1 - k) k (q - k) : ℤ) else 0) +
      (if k ≤ min p (q - 1) then (YoungDiagram.symmDiffSum k (p - k) k (q - 1 - k) : ℤ) else 0) -
      (if k ≤ min (p - 1) (q - 1) then
        (YoungDiagram.symmDiffSum k (p - 1 - k) k (q - 1 - k) : ℤ) else 0) +
      (if 1 ≤ k - 1 ∧ k - 1 ≤ min (p - 1) (q - 1) then
        (YoungDiagram.symmDiffSum (k - 1) (p - 1 - (k - 1)) (k - 1) (q - 1 - (k - 1)) : ℤ)
      else 0) +
      (Int.natAbs ((p : ℤ) - q) : ℤ) *
        (((p - 1).choose (k - 1) : ℤ) * ((q - 1).choose (k - 1) : ℤ)) := by
  set l := p - k
  set m := q - k
  have habs : Int.natAbs ((p : ℤ) - q) = Int.natAbs ((l : ℤ) - m) := by omega
  have hcard1 : Fintype.card (YoungDiagram.BoxDiagram (k - 1) l) = (p - 1).choose (k - 1) := by
    rw [YoungDiagram.BoxDiagram.card_boxDiagram, show k - 1 + l = p - 1 by omega]
  have hcard2 : Fintype.card (YoungDiagram.BoxDiagram (k - 1) m) = (q - 1).choose (k - 1) := by
    rw [YoungDiagram.BoxDiagram.card_boxDiagram, show k - 1 + m = q - 1 by omega]
  have hD :
      (if 1 ≤ k - 1 ∧ k - 1 ≤ min (p - 1) (q - 1) then
        (YoungDiagram.symmDiffSum (k - 1) (p - 1 - (k - 1)) (k - 1) (q - 1 - (k - 1)) : ℤ)
      else 0) = (YoungDiagram.symmDiffSum (k - 1) l (k - 1) m : ℤ) := by
    by_cases hk2 : 2 ≤ k
    · have hcond : 1 ≤ k - 1 ∧ k - 1 ≤ min (p - 1) (q - 1) := by omega
      rw [ite_eq_left hcond, show p - 1 - (k - 1) = l by omega,
        show q - 1 - (k - 1) = m by omega]
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [ite_eq_right (by omega), Nat.sub_self, symmDiffSum_zero_height, Nat.cast_zero]
  rw [hD, habs, ← hcard1, ← hcard2]
  by_cases hl : 0 < l <;> by_cases hm : 0 < m
  · have hA : k ≤ min (p - 1) q := by omega
    have hB : k ≤ min p (q - 1) := by omega
    have hC : k ≤ min (p - 1) (q - 1) := by omega
    rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hC, show p - 1 - k = l - 1 by omega,
      show q - 1 - k = m - 1 by omega]
    have haddZ := congrArg (Nat.cast (R := ℤ)) (YoungDiagram.symmDiffSum_add_rec k l m hk1 hl hm)
    simp only [Nat.cast_add, Nat.cast_mul, mul_assoc] at haddZ
    linarith
  · have hm0 : m = 0 := by omega
    have hA : k ≤ min (p - 1) q := by omega
    have hB : ¬ k ≤ min p (q - 1) := by omega
    have hC : ¬ k ≤ min (p - 1) (q - 1) := by omega
    rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hC, hm0, show p - 1 - k = l - 1 by omega,
      YoungDiagram.BoxDiagram.card_boxDiagram (k - 1) 0, Nat.add_zero, Nat.choose_self,
      YoungDiagram.symmDiffSum_comm k l k 0, YoungDiagram.symmDiffSum_comm k (l - 1) k 0,
      YoungDiagram.symmDiffSum_comm (k - 1) l (k - 1) 0]
    have hrecZ := congrArg (Nat.cast (R := ℤ)) (symmDiffSum_zero_snd_rec hk1 hl)
    have habs_l : Int.natAbs ((l : ℤ) - (0 : ℕ)) = l := by omega
    rw [habs_l, Nat.cast_one, mul_one]
    simp only [Nat.cast_add, Nat.cast_mul] at hrecZ
    linarith
  · have hl0 : l = 0 := by omega
    have hA : ¬ k ≤ min (p - 1) q := by omega
    have hB : k ≤ min p (q - 1) := by omega
    have hC : ¬ k ≤ min (p - 1) (q - 1) := by omega
    rw [ite_eq_right hA, ite_eq_left hB, ite_eq_right hC, hl0, show q - 1 - k = m - 1 by omega,
      YoungDiagram.BoxDiagram.card_boxDiagram (k - 1) 0, Nat.add_zero, Nat.choose_self]
    have hrecZ := congrArg (Nat.cast (R := ℤ)) (symmDiffSum_zero_snd_rec hk1 hm)
    have habs_m : Int.natAbs ((0 : ℕ) - (m : ℤ)) = m := by omega
    rw [habs_m, Nat.cast_one, one_mul]
    simp only [Nat.cast_add, Nat.cast_mul] at hrecZ
    linarith
  · have hl0 : l = 0 := by omega
    have hm0 : m = 0 := by omega
    have hA : ¬ k ≤ min (p - 1) q := by omega
    have hB : ¬ k ≤ min p (q - 1) := by omega
    have hC : ¬ k ≤ min (p - 1) (q - 1) := by omega
    rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC, hl0, hm0,
      ← YoungDiagram.symmDiffSumDiag_def, ← YoungDiagram.symmDiffSumDiag_def,
      YoungDiagram.symmDiffSumDiag_zero_right, YoungDiagram.symmDiffSumDiag_zero_right]
    simp

/-- Coefficient formula for `NpqPoly p q` expressing `[t^k] N_{pq}(t)` as the rectangular
symmetric-difference sum `YoungDiagram.symmDiffSum k (p - k) k (q - k)` for `1 ≤ k ≤ min p q`
(and `0` otherwise). -/
theorem coeff_NpqPoly_eq_symmDiffSum (p q k : ℕ) :
    (NpqPoly p q).coeff k =
      if 1 ≤ k ∧ k ≤ min p q then (YoungDiagram.symmDiffSum k (p - k) k (q - k) : ℤ) else 0 := by
  induction p generalizing q k with
  | zero =>
    rw [NpqPoly_zero_left, Polynomial.coeff_zero, Nat.zero_min, ite_eq_right (by omega)]
  | succ p' ihp =>
    induction q generalizing k with
    | zero =>
      rw [NpqPoly_zero_right, Polynomial.coeff_zero, Nat.min_zero, ite_eq_right (by omega)]
    | succ q' ihq =>
      rw [NpqPoly_rec (Nat.succ_pos p') (Nat.succ_pos q')]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, sub_mul, one_mul, zsmul_eq_mul,
        ← Polynomial.C_eq_intCast]
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul]
      cases k with
      | zero =>
        rw [ihp (q' + 1) 0, ihq 0, ihp q' 0, Polynomial.coeff_X_mul_zero,
          Polynomial.coeff_X_mul_zero]
        simp
      | succ k' =>
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, coeff_WpqPoly,
          ite_eq_left ⟨Nat.le_add_left 1 p', Nat.le_add_left 1 q'⟩,
          Nat.add_sub_cancel, Nat.add_sub_cancel]
        rw [ihp (q' + 1) (k' + 1), ihq (k' + 1), ihp q' (k' + 1), ihp q' k']
        by_cases hbound : k' + 1 ≤ min (p' + 1) (q' + 1)
        · have hcond : 1 ≤ k' + 1 ∧ k' + 1 ≤ min (p' + 1) (q' + 1) :=
            ⟨Nat.le_add_left 1 k', hbound⟩
          rw [ite_eq_left hcond]
          simp only [Nat.le_add_left 1 k', true_and]
          have hrec := symmDiffSum_rec_of_le (p := p' + 1) (q := q' + 1) (k := k' + 1)
            (Nat.le_add_left 1 k') (hbound.trans (min_le_left _ _))
            (hbound.trans (min_le_right _ _))
          simp only [Nat.add_sub_cancel] at hrec
          rw [hrec]
          simp only [Int.cast_natCast]
          ring
        · have hcond : ¬ (1 ≤ k' + 1 ∧ k' + 1 ≤ min (p' + 1) (q' + 1)) := fun h ↦ hbound h.2
          have hA : ¬ (1 ≤ k' + 1 ∧ k' + 1 ≤ min p' (q' + 1)) := by omega
          have hB : ¬ (1 ≤ k' + 1 ∧ k' + 1 ≤ min (p' + 1) q') := by omega
          have hC : ¬ (1 ≤ k' + 1 ∧ k' + 1 ≤ min p' q') := by omega
          have hD : ¬ (1 ≤ k' ∧ k' ≤ min p' q') := by omega
          rw [ite_eq_right hcond, ite_eq_right hA, ite_eq_right hB, ite_eq_right hC,
            ite_eq_right hD]
          have hchoose : (p'.choose k' : ℤ) * (q'.choose k' : ℤ) = 0 := by
            have hlt : p' < k' ∨ q' < k' := by omega
            rcases hlt with hp | hq
            · simp [Nat.choose_eq_zero_of_lt hp]
            · simp [Nat.choose_eq_zero_of_lt hq]
          rw [hchoose, mul_zero]
          norm_num

/-- Combinatorial polynomial formula expressing `N_{pq}(t)` as the sum over `1 ≤ k ≤ min p q` of
`YoungDiagram.symmDiffSum k (p - k) k (q - k) * X ^ k`. -/
theorem NpqPoly_eq_sum_symmDiffSum (p q : ℕ) :
    NpqPoly p q =
      ∑ k ∈ Finset.Icc 1 (min p q),
        Polynomial.C (YoungDiagram.symmDiffSum k (p - k) k (q - k) : ℤ) * Polynomial.X ^ k := by
  ext k
  rw [coeff_NpqPoly_eq_symmDiffSum, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : 1 ≤ k ∧ k ≤ min p q
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr hk) hnot
  · rw [ite_eq_right hk]
    refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
    rw [Finset.mem_Icc] at hb
    have hne : k ≠ b := fun heq ↦ hk (heq ▸ hb)
    simp [hne]

/-- Diagonal combinatorial polynomial formula expressing `N_n(t)` as the sum over `1 ≤ k ≤ n - 1`
of `YoungDiagram.symmDiffSumDiag k (n - k) * X ^ k`. -/
theorem NPoly_eq_sum_symmDiffSumDiag (n : ℕ) :
    NPoly n =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        Polynomial.C (YoungDiagram.symmDiffSumDiag k (n - k) : ℤ) * Polynomial.X ^ k := by
  rw [NPoly_def, NpqPoly_eq_sum_symmDiffSum, min_self]
  cases n with
  | zero => simp
  | succ n' =>
    have hIcc : Finset.Icc 1 (n' + 1) = insert (n' + 1) (Finset.Icc 1 n') := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n' + 1 ∉ Finset.Icc 1 n' := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, ← YoungDiagram.symmDiffSumDiag_def,
      YoungDiagram.symmDiffSumDiag_zero_right, Nat.cast_zero, map_zero, zero_mul, zero_add,
      Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← YoungDiagram.symmDiffSumDiag_def]

/-- Diagonal coefficient formula expressing `[t^k] N_n(t)` as
`YoungDiagram.symmDiffSumDiag k (n - k)` for `1 ≤ k ≤ n - 1` (and `0` otherwise). -/
theorem coeff_NPoly_eq_symmDiffSumDiag (n k : ℕ) :
    (NPoly n).coeff k =
      if 1 ≤ k ∧ k ≤ n - 1 then (YoungDiagram.symmDiffSumDiag k (n - k) : ℤ) else 0 := by
  rw [NPoly_def, coeff_NpqPoly_eq_symmDiffSum, min_self, ← YoungDiagram.symmDiffSumDiag_def]
  by_cases hk : 1 ≤ k ∧ k ≤ n - 1
  · have hkn : 1 ≤ k ∧ k ≤ n := ⟨hk.1, hk.2.trans (Nat.sub_le n 1)⟩
    rw [ite_eq_left hk, ite_eq_left hkn]
  · rw [ite_eq_right hk]
    by_cases hkn : 1 ≤ k ∧ k ≤ n
    · have hkeq : k = n := by omega
      subst hkeq
      rw [ite_eq_left hkn, Nat.sub_self, YoungDiagram.symmDiffSumDiag_zero_right, Nat.cast_zero]
    · rw [ite_eq_right hkn]

private lemma symmDiffSumDiag_pos {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    0 < YoungDiagram.symmDiffSumDiag k m := by
  rw [YoungDiagram.symmDiffSumDiag_def, YoungDiagram.symmDiffSum_def]
  have hinner :
      (YoungDiagram.BoxDiagram.boxBot k m).1.symmDiffCard
          (YoungDiagram.BoxDiagram.boxTop k m).1 ≤
        ∑ mu : YoungDiagram.BoxDiagram k m,
          (YoungDiagram.BoxDiagram.boxBot k m).1.symmDiffCard mu.1 :=
    Finset.single_le_sum
      (f := fun mu : YoungDiagram.BoxDiagram k m ↦
        (YoungDiagram.BoxDiagram.boxBot k m).1.symmDiffCard mu.1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (YoungDiagram.BoxDiagram.boxTop k m))
  have houter :
      (∑ mu : YoungDiagram.BoxDiagram k m,
          (YoungDiagram.BoxDiagram.boxBot k m).1.symmDiffCard mu.1) ≤
        ∑ lam : YoungDiagram.BoxDiagram k m, ∑ mu : YoungDiagram.BoxDiagram k m,
          lam.1.symmDiffCard mu.1 :=
    Finset.single_le_sum
      (f := fun lam : YoungDiagram.BoxDiagram k m ↦
        ∑ mu : YoungDiagram.BoxDiagram k m, lam.1.symmDiffCard mu.1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (YoungDiagram.BoxDiagram.boxBot k m))
  have hpos :
      0 < (YoungDiagram.BoxDiagram.boxBot k m).1.symmDiffCard
        (YoungDiagram.BoxDiagram.boxTop k m).1 := by
    rw [YoungDiagram.BoxDiagram.coe_boxBot, YoungDiagram.symmDiffCard_bot_left,
      YoungDiagram.BoxDiagram.card_boxTop]
    exact Nat.mul_pos hk hm
  exact hpos.trans_le (hinner.trans houter)

/-- Every coefficient of `N_n(t)` is nonnegative. -/
theorem coeff_NPoly_nonneg (n k : ℕ) : 0 ≤ (NPoly n).coeff k := by
  rw [coeff_NPoly_eq_symmDiffSumDiag]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- The coefficient `[t^k] N_n(t)` is strictly positive if and only if `1 ≤ k` and `k ≤ n - 1`. -/
theorem coeff_NPoly_pos_iff (n k : ℕ) : 0 < (NPoly n).coeff k ↔ 1 ≤ k ∧ k ≤ n - 1 := by
  rw [coeff_NPoly_eq_symmDiffSumDiag]
  constructor
  · intro hpos
    by_contra hnot
    rw [ite_eq_right hnot] at hpos
    exact lt_irrefl 0 hpos
  · intro hk
    rw [ite_eq_left hk]
    exact_mod_cast symmDiffSumDiag_pos hk.1 (by omega : 1 ≤ n - k)

/-- For every `1 ≤ n`, `(NPoly n).natDegree = n - 1`. -/
theorem natDegree_NPoly_eq {n : ℕ} (hn : 1 ≤ n) : (NPoly n).natDegree = n - 1 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · simp
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_NPoly_eq_symmDiffSumDiag, ite_eq_right (by omega)]
    · refine Polynomial.le_natDegree_of_ne_zero (ne_of_gt ?_)
      rw [coeff_NPoly_pos_iff]
      omega

/-- For every `2 ≤ n`, `NPoly n` is nonzero. -/
theorem NPoly_ne_zero {n : ℕ} (hn : 2 ≤ n) : NPoly n ≠ 0 := by
  intro hzero
  have hpos : 0 < (NPoly n).coeff 1 := (coeff_NPoly_pos_iff n 1).mpr ⟨le_rfl, by omega⟩
  rw [hzero, Polynomial.coeff_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For every `2 ≤ n`, `(NPoly n).natTrailingDegree = 1`. -/
theorem natTrailingDegree_NPoly_eq {n : ℕ} (hn : 2 ≤ n) : (NPoly n).natTrailingDegree = 1 := by
  apply le_antisymm
  · refine Polynomial.natTrailingDegree_le_of_ne_zero (ne_of_gt ?_)
    exact (coeff_NPoly_pos_iff n 1).mpr ⟨le_rfl, by omega⟩
  · refine Polynomial.le_natTrailingDegree (NPoly_ne_zero hn) fun m hm ↦ ?_
    have hm0 : m = 0 := by omega
    subst hm0
    rw [coeff_NPoly_eq_symmDiffSumDiag]
    simp

/-! ### Palindromicity of `N_n(t)` and self-reciprocity of `N_n(t) /ₘ X` -/

/-- Coefficient reflection symmetry `(NPoly n).coeff (n - k) = (NPoly n).coeff k` for `k ≤ n`. -/
theorem coeff_NPoly_sub (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    (NPoly n).coeff (n - k) = (NPoly n).coeff k := by
  rw [coeff_NPoly_eq_symmDiffSumDiag, coeff_NPoly_eq_symmDiffSumDiag]
  have hiff : (1 ≤ n - k ∧ n - k ≤ n - 1) ↔ (1 ≤ k ∧ k ≤ n - 1) := by omega
  by_cases h : 1 ≤ k ∧ k ≤ n - 1
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, show n - (n - k) = k by omega,
      YoungDiagram.symmDiffSumDiag_def, YoungDiagram.symmDiffSumDiag_def,
      YoungDiagram.symmDiffSum_transpose]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- For every `n : ℕ`, `N_n(t)` is palindromic at formal degree `n`. -/
theorem isPalindromicAt_NPoly (n : ℕ) : PaperLib.Polynomial.IsPalindromicAt n (NPoly n) := by
  rw [PaperLib.Polynomial.isPalindromicAt_iff_coeff]
  refine ⟨?_, fun _ hk ↦ coeff_NPoly_sub n hk⟩
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_NPoly_eq_symmDiffSumDiag, ite_eq_right (by omega)]

/-- For `2 ≤ n`, the total degree `natTrailingDegree + natDegree` of `N_n(t)` equals `n` and
`N_n(t)` is fixed by reflection at `natTrailingDegree + natDegree`. -/
theorem NPoly_palindromic_totalDegree {n : ℕ} (hn : 2 ≤ n) :
    (NPoly n).natTrailingDegree + (NPoly n).natDegree = n ∧
      (NPoly n).reflect ((NPoly n).natTrailingDegree + (NPoly n).natDegree) = NPoly n := by
  have hdeg : (NPoly n).natTrailingDegree + (NPoly n).natDegree = n := by
    rw [natTrailingDegree_NPoly_eq hn, natDegree_NPoly_eq (by omega)]
    omega
  refine ⟨hdeg, ?_⟩
  rw [hdeg]
  exact (isPalindromicAt_NPoly n).reflect_eq

private lemma X_mul_NPoly_divByMonic_X (n : ℕ) :
    Polynomial.X * ((NPoly n) /ₘ Polynomial.X) = NPoly n := by
  have hroot : (NPoly n).IsRoot 0 := by
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero,
      coeff_NPoly_eq_symmDiffSumDiag]
    simp
  simpa only [map_zero, sub_zero] using
    (Polynomial.mul_divByMonic_eq_iff_isRoot (p := NPoly n) (a := 0)).mpr hroot

/-- For every `n : ℕ`, the shifted polynomial `(NPoly n) /ₘ Polynomial.X` is fixed by polynomial
reversal (`((NPoly n) /ₘ Polynomial.X).reverse = (NPoly n) /ₘ Polynomial.X`). -/
theorem reverse_NPoly_divByMonic_X (n : ℕ) :
    ((NPoly n) /ₘ Polynomial.X).reverse = (NPoly n) /ₘ Polynomial.X := by
  rcases lt_or_ge n 2 with hn | hn
  · have hzero : NPoly n = 0 := by
      rcases Nat.lt_succ_iff.mp hn with hn1
      rcases Nat.eq_or_lt_of_le hn1 with rfl | hn0
      · exact NPoly_one
      · have hn_zero : n = 0 := by omega
        subst hn_zero
        exact NPoly_zero
    rw [hzero, Polynomial.zero_divByMonic, Polynomial.reverse_zero]
  · have hdegQ : ((NPoly n) /ₘ Polynomial.X).natDegree = n - 2 := by
      rw [Polynomial.natDegree_divByMonic _ Polynomial.monic_X,
        natDegree_NPoly_eq (by omega), Polynomial.natDegree_X]
      omega
    have hcoeff : ∀ j : ℕ, ((NPoly n) /ₘ Polynomial.X).coeff j = (NPoly n).coeff (j + 1) := by
      intro j
      have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff (j + 1)) (X_mul_NPoly_divByMonic_X n)
      rwa [Polynomial.coeff_X_mul] at h
    have hpal : PaperLib.Polynomial.IsPalindromicAt (n - 2) ((NPoly n) /ₘ Polynomial.X) := by
      rw [PaperLib.Polynomial.isPalindromicAt_iff_coeff]
      refine ⟨hdegQ.le, fun k hk ↦ ?_⟩
      rw [hcoeff k, hcoeff (n - 2 - k), show n - 2 - k + 1 = n - (k + 1) by omega,
        coeff_NPoly_sub n (by omega)]
    rw [Polynomial.reverse, hdegQ]
    exact hpal.reflect_eq

/-- For every `n : ℕ`, `(NPoly n).reverse = (NPoly n) /ₘ Polynomial.X`. -/
theorem reverse_NPoly_eq_divByMonic_X (n : ℕ) :
    (NPoly n).reverse = (NPoly n) /ₘ Polynomial.X := by
  calc
    (NPoly n).reverse = (Polynomial.X * ((NPoly n) /ₘ Polynomial.X)).reverse := by
      rw [X_mul_NPoly_divByMonic_X]
    _ = ((NPoly n) /ₘ Polynomial.X).reverse := Polynomial.reverse_X_mul _
    _ = (NPoly n) /ₘ Polynomial.X := reverse_NPoly_divByMonic_X n

/-! ### Concrete `n = 4` witness -/

/-- Explicit `n = 4` witness verifying the coefficients `[t^1] N_4 = 20`, `[t^2] N_4 = 56`,
`[t^3] N_4 = 20` against `YoungDiagram.symmDiffSumDiag`, degree-`4` palindromicity,
`natTrailingDegree = 1`, `natDegree = 3`, and self-reciprocity of `(NPoly 4) /ₘ Polynomial.X`. -/
theorem NPoly_four_symmDiffSumDiag_witness :
    (NPoly 4).coeff 1 = (YoungDiagram.symmDiffSumDiag 1 3 : ℤ) ∧
      (YoungDiagram.symmDiffSumDiag 1 3 : ℤ) = 20 ∧
      (NPoly 4).coeff 2 = (YoungDiagram.symmDiffSumDiag 2 2 : ℤ) ∧
      (YoungDiagram.symmDiffSumDiag 2 2 : ℤ) = 56 ∧
      (NPoly 4).coeff 3 = (YoungDiagram.symmDiffSumDiag 3 1 : ℤ) ∧
      (YoungDiagram.symmDiffSumDiag 3 1 : ℤ) = 20 ∧
      PaperLib.Polynomial.IsPalindromicAt 4 (NPoly 4) ∧
      (NPoly 4).natTrailingDegree = 1 ∧
      (NPoly 4).natDegree = 3 ∧
      ((NPoly 4) /ₘ Polynomial.X).reverse = (NPoly 4) /ₘ Polynomial.X := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, isPalindromicAt_NPoly 4,
    natTrailingDegree_NPoly_eq (by decide), natDegree_NPoly_eq (by decide),
    reverse_NPoly_divByMonic_X 4⟩
  · rw [coeff_NPoly_eq_symmDiffSumDiag, ite_eq_left (by decide)]
  · exact_mod_cast YoungDiagram.symmDiffSumDiag_one_three
  · rw [coeff_NPoly_eq_symmDiffSumDiag, ite_eq_left (by decide)]
  · exact_mod_cast YoungDiagram.symmDiffSumDiag_two_two
  · rw [coeff_NPoly_eq_symmDiffSumDiag, ite_eq_left (by decide)]
  · exact_mod_cast YoungDiagram.symmDiffSumDiag_three_one

end Papers.arxiv_2307_02652
