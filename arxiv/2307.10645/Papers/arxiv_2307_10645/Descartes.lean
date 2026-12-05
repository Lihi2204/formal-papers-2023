module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Cantor's List of Real
   Algebraic Numbers of Heights 1 to 7", arXiv:2307.10645 (v1), https://arxiv.org/abs/2307.10645.
   Original paper copyright (c) 2023 Wolfdieter Lang, licensed under Creative Commons Attribution
   4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import TauCeti.Analysis.Polynomial.L1Norm

import Mathlib.Analysis.Polynomial.Order
import TauCeti.Data.List.SignVariations
import TauCeti.NumberTheory.Height.Naive

/-!
# Descartes' Rule of Signs and Complex Conjugate Pairing

Lean 4 formalization of Section 1, Remark (b) (Descartes' rule of signs for positive and negative
real roots, complex conjugate root pairing, and the cubic example $P(3, x) = x^3 + x^2 - x - 1$)
and Section 2, Example 2(iii) (existence of a positive real root after negating the constant term
of a polynomial with nonnegative upper coefficients) of Wolfdieter Lang, *Cantor's List of Real
Algebraic Numbers of Heights 1 to 7* (`arXiv:2307.10645v1`, `https://arxiv.org/abs/2307.10645`,
`CantorAlgNr.tex`).

## Main declarations

* **Descartes' rule of signs and conjugate pairing** (Section 1, Remark (b)):
  * `Papers.arxiv_2307_10645.descartes_pos_le`,
    `Papers.arxiv_2307_10645.descartes_pos_even_sub`,
    `Papers.arxiv_2307_10645.descartes_pos_exists_two_mul`,
    `Papers.arxiv_2307_10645.roots_countP_neg_eq`,
    `Papers.arxiv_2307_10645.descartes_neg_le`,
    `Papers.arxiv_2307_10645.descartes_neg_even_sub`.
  * `Papers.arxiv_2307_10645.complex_conj_isRoot_iff`,
    `Papers.arxiv_2307_10645.even_natDegree_sub_roots_card`.
* **Constant-term sign-flip theorem** (Section 2, Example 2(iii)):
  * `Papers.arxiv_2307_10645.signVariations_eq_one_of_leading_pos_eval_zero_neg`,
    `Papers.arxiv_2307_10645.roots_pos_countP_eq_one_of_leading_pos_eval_zero_neg`.
* **Remark (b) cubic example (`P₃ = X^3 + X^2 - X - 1`)**:
  * `Papers.arxiv_2307_10645.remarkBPoly`,
    `Papers.arxiv_2307_10645.remarkBPoly_eq_factor`,
    `Papers.arxiv_2307_10645.remarkBPoly_ne_printed_factor`,
    `Papers.arxiv_2307_10645.remarkBPoly_signVariations`,
    `Papers.arxiv_2307_10645.remarkBPoly_neg_comp_neg_X_signVariations`,
    `Papers.arxiv_2307_10645.remarkBPoly_roots_pos_countP`,
    `Papers.arxiv_2307_10645.remarkBPoly_roots_neg_countP`.

## Source correspondence

From `CantorAlgNr.tex` (`arXiv:2307.10645v1`):

* Section 1, Remark (b) (lines 134--138):
  `Papers.arxiv_2307_10645.descartes_pos_le`,
  `Papers.arxiv_2307_10645.descartes_pos_even_sub`,
  `Papers.arxiv_2307_10645.descartes_neg_le`,
  `Papers.arxiv_2307_10645.descartes_neg_even_sub`,
  `Papers.arxiv_2307_10645.complex_conj_isRoot_iff`,
  `Papers.arxiv_2307_10645.even_natDegree_sub_roots_card`,
  `Papers.arxiv_2307_10645.remarkBPoly_eq_factor`.
* Section 2, Example 2(iii) (line 218, impossibility of all-complex-root compositions via
  Descartes' rule of signs):
  `Papers.arxiv_2307_10645.signVariations_eq_one_of_leading_pos_eval_zero_neg`,
  `Papers.arxiv_2307_10645.roots_pos_countP_eq_one_of_leading_pos_eval_zero_neg`.

## Formalization notes

* In `CantorAlgNr.tex` (`arXiv:2307.10645v1`), Section 1, Remark (b)
  (line 138), the factorization of $P(3, x) = x^3 + x^2 - x - 1$ is printed as
  $(x - 1)(x - 1)^2$ instead of $(x - 1)(x + 1)^2$ (while the listed roots $1, -1, -1$ immediately
  following it are accurate). Disproved as printed in
  `Papers.arxiv_2307_10645.remarkBPoly_ne_printed_factor` and formalized in corrected form in
  `Papers.arxiv_2307_10645.remarkBPoly_eq_factor`.
-/

public section

namespace Papers.arxiv_2307_10645

open Polynomial

section Descartes

/-- **Descartes' Rule of Signs (upper bound for positive roots)**: the number of positive real
roots of `P` (counted with multiplicity) is at most `P.signVariations`. -/
theorem descartes_pos_le (P : ℝ[X]) : P.roots.countP (0 < ·) ≤ P.signVariations :=
  Polynomial.roots_countP_pos_le_signVariations P

private lemma signType_parity_step {s1 s2 s3 : SignType} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0)
    (h3 : s3 ≠ 0) {k : ℕ} (hk : Even k ↔ s2 = s3) :
    Even (k + if s1 = s2 then 0 else 1) ↔ s1 = s3 := by
  cases s1 with
  | zero => exact absurd rfl h1
  | _ =>
    cases s2 with
    | zero => exact absurd rfl h2
    | _ =>
      cases s3 with
      | zero => exact absurd rfl h3
      | _ => simp [Nat.even_add_one, hk]

private lemma signType_parity_neg {s1 s2 : SignType} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0)
    {k : ℕ} (hk : Even k ↔ s1 = s2) :
    Even (k + 1) ↔ s1 = -s2 := by
  cases s1 with
  | zero => exact absurd rfl h1
  | _ =>
    cases s2 with
    | zero => exact absurd rfl h2
    | _ => simp [Nat.even_add_one, hk]

private lemma even_list_signVariations_iff_firstSign_eq_lastSign :
    ∀ n : ℕ, ∀ l : List ℝ, l.length = n → List.firstSign l ≠ 0 →
      (Even l.signVariations ↔ List.firstSign l = List.lastSign l) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hl0
    cases l with
    | nil => simp at hl0
    | cons a l =>
      by_cases ha : a = 0
      · subst a
        rw [List.signVariations_zero_cons, List.firstSign_zero_cons]
        have hl0' : List.firstSign l ≠ 0 := by simpa using hl0
        have hlast : List.lastSign (0 :: l) = List.lastSign l := by
          have hlz := List.lastSign_eq_zero_iff_firstSign_eq_zero.not.mpr hl0'
          rw [List.lastSign_cons, ite_eq_right (fun h ↦ absurd h hlz)]
        rw [hlast]
        exact ih l.length (by simp [← hn]) l rfl hl0'
      · cases l with
        | nil =>
          simp [List.firstSign_singleton, List.lastSign_singleton]
        | cons b l =>
          by_cases hb : b = 0
          · subst b
            rw [List.signVariations_cons_zero_cons]
            have hfirst : List.firstSign (a :: 0 :: l) = List.firstSign (a :: l) := by
              simp [List.firstSign_cons_of_ne_zero _ ha]
            have hlast : List.lastSign (a :: 0 :: l) = List.lastSign (a :: l) := by
              by_cases hlz : List.lastSign l = 0 <;> simp [List.lastSign_cons, hlz]
            rw [hfirst, hlast]
            exact ih (a :: l).length (by simp [← hn]) (a :: l) rfl
              (by simp [List.firstSign_cons_of_ne_zero _ ha, ha])
          · rw [List.signVariations_cons_cons_of_ne_zero l ha hb,
              List.firstSign_cons_of_ne_zero _ ha]
            have hfirst_bl : List.firstSign (b :: l) = SignType.sign b :=
              List.firstSign_cons_of_ne_zero l hb
            have hbl0 : List.firstSign (b :: l) ≠ 0 := by simp [hfirst_bl, hb]
            have hlast_bl0 : List.lastSign (b :: l) ≠ 0 :=
              List.lastSign_eq_zero_iff_firstSign_eq_zero.not.mpr hbl0
            have hlast : List.lastSign (a :: b :: l) = List.lastSign (b :: l) := by
              rw [List.lastSign_cons, ite_eq_right (fun h ↦ absurd h hlast_bl0)]
            have hih := ih (b :: l).length (by simp [← hn]) (b :: l) rfl hbl0
            rw [hfirst_bl] at hih
            rw [hlast]
            exact signType_parity_step (by simpa using ha) (by simpa using hb) hlast_bl0 hih

private lemma even_signVariations_iff_sign_leadingCoeff_eq_sign_eval_zero
    {Q : ℝ[X]} (hQ : Q ≠ 0) (hQ0 : Q.eval 0 ≠ 0) :
    Even Q.signVariations ↔ SignType.sign Q.leadingCoeff = SignType.sign (Q.eval 0) := by
  rw [Polynomial.signVariations]
  have hfirst : List.firstSign Q.coeffList = SignType.sign Q.leadingCoeff := by
    obtain ⟨ls, hls⟩ := Polynomial.coeffList_eq_cons_leadingCoeff hQ
    rw [hls, List.firstSign_cons_of_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hQ)]
  have hlast : List.lastSign Q.coeffList = SignType.sign (Q.eval 0) := by
    rw [← List.firstSign_reverse, Polynomial.coeffList_of_ne_zero hQ, List.map_reverse,
      List.reverse_reverse, List.range_succ_eq_map, List.map_cons,
      List.firstSign_cons_of_ne_zero _ (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hQ0),
      Polynomial.coeff_zero_eq_eval_zero]
  have hl0 : List.firstSign Q.coeffList ≠ 0 := by
    rw [hfirst]
    simp [hQ]
  rw [even_list_signVariations_iff_firstSign_eq_lastSign _ _ rfl hl0, hfirst, hlast]

private lemma even_roots_countP_pos_iff_sign_leadingCoeff_eq_sign_eval_zero :
    ∀ n : ℕ, ∀ Q : ℝ[X], Q.roots.card = n → Q ≠ 0 → Q.eval 0 ≠ 0 →
      (Even (Q.roots.countP (0 < ·)) ↔
        SignType.sign Q.leadingCoeff = SignType.sign (Q.eval 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q hn hQ hQ0
    rcases eq_or_ne Q.roots 0 with hroots | hroots
    · rw [hroots, Multiset.countP_zero]
      simp only [Even.zero, true_iff]
      have hno : ∀ y : ℝ, ¬Q.IsRoot y := fun y hy ↦ by
        have := (Polynomial.mem_roots hQ).mpr hy
        simp [hroots] at this
      rcases lt_trichotomy Q.leadingCoeff 0 with hlc | hlc | hlc
      · have hev : Q.eval 0 < 0 :=
          Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos
            (fun y hy ↦ False.elim (hno y hy)) hlc.le
        rw [sign_neg hlc, sign_neg hev]
      · exact absurd hlc (Polynomial.leadingCoeff_ne_zero.mpr hQ)
      · have hev : 0 < Q.eval 0 :=
          Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
            (fun y hy ↦ False.elim (hno y hy)) hlc.le
        rw [sign_pos hlc, sign_pos hev]
    · obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hroots
      have hr0 : r ≠ 0 := fun h ↦ by
        rw [h] at hr
        exact hQ0 (Polynomial.isRoot_of_mem_roots hr)
      obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr (Polynomial.isRoot_of_mem_roots hr)
      have hR : R ≠ 0 := fun h ↦ hQ (by simp [hQR, h])
      have hR0 : R.eval 0 ≠ 0 := by
        have := congrArg (Polynomial.eval 0) hQR
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, zero_sub] at this
        intro h
        apply hQ0
        rw [this, h, mul_zero]
      have hroots_eq : Q.roots = r ::ₘ R.roots := by
        rw [hQR, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero r) hR),
          Polynomial.roots_X_sub_C, Multiset.singleton_add]
      have hcard_R : R.roots.card < n := by
        rw [← hn, hroots_eq, Multiset.card_cons]
        omega
      have hih := ih R.roots.card hcard_R R rfl hR hR0
      have hlc_eq : Q.leadingCoeff = R.leadingCoeff := by
        rw [hQR, Polynomial.leadingCoeff_monic_mul (Polynomial.monic_X_sub_C r)]
      have hev0_eq : Q.eval 0 = -r * R.eval 0 := by
        rw [hQR, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          zero_sub]
      rw [hlc_eq, hev0_eq, sign_mul, hroots_eq, Multiset.countP_cons]
      have hsR : SignType.sign R.leadingCoeff ≠ 0 := by simp [hR]
      have hsR0 : SignType.sign (R.eval 0) ≠ 0 := by simp [hR0]
      rcases hr0.lt_or_gt with hr_neg | hr_pos
      · have hnr : 0 < -r := neg_pos.mpr hr_neg
        simp [hr_neg.not_gt, sign_pos hnr, hih]
      · have hnr : -r < 0 := neg_lt_zero.mpr hr_pos
        rw [ite_eq_left hr_pos, sign_neg hnr, neg_one_mul]
        exact signType_parity_neg hsR hsR0 hih

private lemma signVariations_mul_X_pow (Q : ℝ[X]) (k : ℕ) :
    (Q * X ^ k).signVariations = Q.signVariations := by
  by_cases hQ : Q = 0
  · simp [hQ]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ← ih]
    set R := Q * X ^ k
    have hR : R ≠ 0 := mul_ne_zero hQ (pow_ne_zero k X_ne_zero)
    have hRX : R * X ≠ 0 := mul_ne_zero hR X_ne_zero
    have hdeg : (R * X).natDegree = R.natDegree + 1 := by
      rw [Polynomial.natDegree_mul hR X_ne_zero, Polynomial.natDegree_X]
    have hcl : (R * X).coeffList = R.coeffList ++ [0] := by
      rw [Polynomial.coeffList_of_ne_zero hRX, Polynomial.coeffList_of_ne_zero hR, hdeg,
        List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse,
        List.map_map]
      simp [Function.comp_def, Polynomial.coeff_mul_X]
    rw [Polynomial.signVariations, Polynomial.signVariations, hcl,
      ← List.signVariations_filter_ne_zero (R.coeffList ++ [0]),
      ← List.signVariations_filter_ne_zero R.coeffList, List.filter_append]
    simp

/-- **Descartes' Rule of Signs (parity)**: for any nonzero real polynomial `P`, the difference
`P.signVariations - P.roots.countP (0 < ·)` is even. -/
theorem descartes_pos_even_sub {P : ℝ[X]} (hP : P ≠ 0) :
    Even (P.signVariations - P.roots.countP (0 < ·)) := by
  obtain ⟨k, Q, hPQ, hQ0⟩ : ∃ k : ℕ, ∃ Q : ℝ[X], P = Q * X ^ k ∧ Q.eval 0 ≠ 0 := by
    have hdvd : X ^ P.natTrailingDegree ∣ P :=
      Polynomial.X_pow_dvd_iff.2 fun _ hd ↦
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
    obtain ⟨Q, hPQ⟩ := hdvd
    refine ⟨P.natTrailingDegree, Q, by conv_lhs => rw [hPQ, mul_comm], fun h ↦ ?_⟩
    obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr h
    have hX : (X - C (0 : ℝ)) = X := by simp
    rw [hX] at hQR
    have hdvd1 : X ^ (P.natTrailingDegree + 1) ∣ P := by
      refine ⟨R, ?_⟩
      calc P = X ^ P.natTrailingDegree * Q := hPQ
        _ = X ^ P.natTrailingDegree * (X * R) := by rw [hQR]
        _ = X ^ (P.natTrailingDegree + 1) * R := by rw [pow_succ]; ring
    have hzero : P.coeff P.natTrailingDegree = 0 :=
      Polynomial.X_pow_dvd_iff.1 hdvd1 P.natTrailingDegree (Nat.lt_succ_self _)
    exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP) hzero
  have hQ : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
  have hsv : P.signVariations = Q.signVariations := by
    rw [hPQ, signVariations_mul_X_pow]
  have hrc : P.roots.countP (0 < ·) = Q.roots.countP (0 < ·) := by
    have h0 : ({0} : Multiset ℝ).countP (0 < ·) = 0 :=
      Multiset.countP_eq_zero.2 (by simp)
    rw [hPQ, Polynomial.roots_mul (mul_ne_zero hQ (pow_ne_zero k X_ne_zero)),
      Polynomial.roots_X_pow, Multiset.countP_add, Multiset.countP_nsmul, h0, mul_zero,
      add_zero]
  have hev_sv := even_signVariations_iff_sign_leadingCoeff_eq_sign_eval_zero hQ hQ0
  have hev_rc :=
    even_roots_countP_pos_iff_sign_leadingCoeff_eq_sign_eval_zero Q.roots.card Q rfl hQ hQ0
  have hiff : Even Q.signVariations ↔ Even (Q.roots.countP (0 < ·)) := hev_sv.trans hev_rc.symm
  have hle : Q.roots.countP (0 < ·) ≤ Q.signVariations := descartes_pos_le Q
  rw [hsv, hrc, Nat.even_sub hle]
  exact hiff

/-- For any nonzero real polynomial `P`, `P.signVariations` exceeds `P.roots.countP (0 < ·)` by an
even nonnegative integer `2 * t`. -/
theorem descartes_pos_exists_two_mul {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ t : ℕ, P.roots.countP (0 < ·) + 2 * t = P.signVariations := by
  have hle := descartes_pos_le P
  obtain ⟨t, ht⟩ := descartes_pos_even_sub hP
  exact ⟨t, by omega⟩

/-- The number of negative roots of `P` (counted with multiplicity) equals the number of positive
roots of `P(-X)`. -/
theorem roots_countP_neg_eq (P : ℝ[X]) :
    P.roots.countP (· < 0) = (P.comp (-X)).roots.countP (0 < ·) := by
  rw [Polynomial.roots_comp_neg_X, Multiset.countP_eq_card_filter,
    Multiset.countP_eq_card_filter, Multiset.filter_map, Multiset.card_map]
  congr 1
  exact Multiset.filter_congr fun x _ ↦ by simp

/-- **Descartes' Rule of Signs for negative roots (upper bound)**: the number of negative real
roots of `P` (counted with multiplicity) is at most `(-P(-X)).signVariations`. -/
theorem descartes_neg_le (P : ℝ[X]) :
    P.roots.countP (· < 0) ≤ (-P.comp (-X)).signVariations := by
  rw [roots_countP_neg_eq, Polynomial.signVariations_neg]
  exact descartes_pos_le (P.comp (-X))

/-- **Descartes' Rule of Signs for negative roots (parity)**: for any nonzero real polynomial `P`,
`(-P(-X)).signVariations - P.roots.countP (· < 0)` is even. -/
theorem descartes_neg_even_sub {P : ℝ[X]} (hP : P ≠ 0) :
    Even ((-P.comp (-X)).signVariations - P.roots.countP (· < 0)) := by
  have hPc : P.comp (-X) ≠ 0 := by simpa [Polynomial.comp_neg_X_eq_zero_iff] using hP
  rw [roots_countP_neg_eq, Polynomial.signVariations_neg]
  exact descartes_pos_even_sub hPc

/-- Complex conjugation preserves complex roots of real polynomials. -/
theorem complex_conj_isRoot_iff (P : ℝ[X]) (z : ℂ) :
    (P.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ z) ↔ (P.map (algebraMap ℝ ℂ)).IsRoot z := by
  simp only [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, Polynomial.aeval_conj,
    map_eq_zero]

/-- For a nonzero real polynomial `P`, the difference `P.natDegree - P.roots.card` (the number of
non-real complex roots counted with multiplicity) is even because non-real roots come in conjugate
pairs. -/
theorem even_natDegree_sub_roots_card {P : ℝ[X]} (hP : P ≠ 0) :
    Even (P.natDegree - P.roots.card) := by
  generalize hn : P.natDegree = n
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hrc : P.roots.card = 0 :=
        Nat.eq_zero_of_le_zero ((Polynomial.card_roots' P).trans_eq hn)
      simp [hrc]
    · have hdeg_pos : 0 < (P.map (algebraMap ℝ ℂ)).degree := by
        rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hP, hn]
        exact_mod_cast hn_pos
      obtain ⟨z, hz⟩ := Complex.exists_root hdeg_pos
      have haev : Polynomial.aeval z P = 0 := by
        simpa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] using hz
      rcases eq_or_ne z.im 0 with hzim | hzim
      · have hz_re : (z.re : ℂ) = z := Complex.ext rfl hzim.symm
        have hP_root : P.IsRoot z.re := by
          rw [← hz_re, ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply,
            map_eq_zero] at haev
          exact haev
        obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr hP_root
        have hQ : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP)
        have hdeg_PQ : P.natDegree = Q.natDegree + 1 := by
          rw [hPQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z.re) hQ,
            Polynomial.natDegree_X_sub_C, add_comm]
        have hroots_PQ : P.roots.card = Q.roots.card + 1 := by
          rw [hPQ, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero z.re) hQ),
            Polynomial.roots_X_sub_C, Multiset.card_add, Multiset.card_singleton, add_comm]
        have hsub : n - P.roots.card = Q.natDegree - Q.roots.card := by
          have hleQ : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
          omega
        rw [hsub]
        exact ih Q.natDegree (by omega) hQ rfl
      · set D : ℝ[X] := X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2)
        have hD_dvd : D ∣ P := Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero P haev hzim
        obtain ⟨Q, hPQ⟩ := hD_dvd
        have hQ : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP)
        have hD_monic : D.Monic := by
          dsimp [D]
          monicity!
        have hD_deg : D.natDegree = 2 := by
          dsimp [D]
          compute_degree!
        have hD_no_roots : D.roots = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro r hr
          have hrev := Polynomial.isRoot_of_mem_roots hr
          dsimp [D] at hrev
          simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hrev
          have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
          have hpos : 0 < (r - z.re) ^ 2 + z.im ^ 2 := by positivity
          linarith
        have hdeg_PQ : P.natDegree = Q.natDegree + 2 := by
          rw [hPQ, hD_monic.natDegree_mul' hQ, hD_deg, add_comm]
        have hroots_PQ : P.roots.card = Q.roots.card := by
          rw [hPQ, Polynomial.roots_mul (mul_ne_zero hD_monic.ne_zero hQ), hD_no_roots, zero_add]
        have hleQ : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
        have hsub : n - P.roots.card = (Q.natDegree - Q.roots.card) + 2 := by omega
        rw [hsub]
        exact (ih Q.natDegree (by omega) hQ rfl).add even_two

private lemma list_signVariations_nonneg_append_neg :
    ∀ {u : List ℝ}, (∀ x ∈ u, 0 ≤ x) → (∃ x ∈ u, 0 < x) → ∀ {c : ℝ}, c < 0 →
      (u ++ [c]).signVariations = 1
  | [], _, ⟨x, hx, _⟩, _, _ => by simp at hx
  | [a], _, ⟨x, hx, hxpos⟩, c, hc => by
    simp only [List.mem_singleton] at hx
    subst hx
    rw [List.singleton_append, List.signVariations_cons_cons_of_ne_zero [] hxpos.ne' hc.ne,
      List.signVariations_singleton, sign_pos hxpos, sign_neg hc]
    simp
  | a :: b :: t, hnn, hex, c, hc => by
    by_cases ha : a = 0
    · subst a
      rw [List.cons_append, List.signVariations_zero_cons]
      refine list_signVariations_nonneg_append_neg (fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx))
        ?_ hc
      rcases hex with ⟨x, hx, hxpos⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact absurd rfl hxpos.ne'
      · exact ⟨x, hxt, hxpos⟩
    · have hapos : 0 < a := lt_of_le_of_ne (hnn a (by simp)) (Ne.symm ha)
      by_cases hbt : ∀ x ∈ b :: t, x = 0
      · have hfilt : ((a :: b :: t) ++ [c]).filter (fun x ↦ !decide (x = 0)) = [a, c] := by
          rw [List.filter_append, List.filter_cons_of_pos (by simp [ha]),
            List.filter_eq_nil_iff.mpr (by intro x hx; simp [hbt x hx]),
            List.filter_cons_of_pos (by simp [hc.ne]), List.filter_nil]
          rfl
        rw [← List.signVariations_filter_ne_zero ((a :: b :: t) ++ [c]), hfilt,
          List.signVariations_cons_cons_of_ne_zero [] hapos.ne' hc.ne,
          List.signVariations_singleton, sign_pos hapos, sign_neg hc]
        simp
      · push Not at hbt
        rcases hbt with ⟨y, hy, hy0⟩
        have hypos : 0 < y := lt_of_le_of_ne (hnn y (List.mem_cons_of_mem _ hy)) (Ne.symm hy0)
        by_cases hb : b = 0
        · subst b
          rw [List.cons_append, List.cons_append, List.signVariations_cons_zero_cons]
          have hih := list_signVariations_nonneg_append_neg (u := a :: t)
            (fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hxt
              · exact hapos.le
              · exact hnn x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxt)))
            ⟨a, by simp, hapos⟩ hc
          simpa using hih
        · have hbpos : 0 < b := lt_of_le_of_ne (hnn b (by simp)) (Ne.symm hb)
          rw [List.cons_append, List.cons_append,
            List.signVariations_cons_cons_of_ne_zero (t ++ [c]) ha hb,
            sign_pos hapos, sign_pos hbpos, ite_eq_left rfl, add_zero]
          exact list_signVariations_nonneg_append_neg
            (fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx)) ⟨b, by simp, hbpos⟩ hc

/-- If `P : ℝ[X]` has positive leading coefficient, nonnegative intermediate coefficients
`0 ≤ P.coeff j` for `1 ≤ j`, and negative constant term `P.coeff 0 < 0`, then `P` has exactly `1`
sign variation in its coefficient list (Section 2, Example 2(iii)). -/
theorem signVariations_eq_one_of_leading_pos_eval_zero_neg {P : ℝ[X]}
    (hlc : 0 < P.leadingCoeff) (hnonneg : ∀ j, 1 ≤ j → 0 ≤ P.coeff j) (hc0 : P.coeff 0 < 0) :
    P.signVariations = 1 := by
  have hP : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
  have hdeg : 1 ≤ P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    have hpeq : P.leadingCoeff = P.coeff 0 := by rw [Polynomial.leadingCoeff, hd0]
    linarith
  set u : List ℝ := ((List.range P.natDegree).reverse.map fun i ↦ P.coeff (i + 1))
  have hcl : P.coeffList = u ++ [P.coeff 0] := by
    rw [Polynomial.coeffList_of_ne_zero hP, List.range_succ_eq_map, List.reverse_cons,
      List.map_append]
    simp [u, Function.comp_def]
  have hunn : ∀ x ∈ u, 0 ≤ x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact hnonneg (i + 1) (by omega)
  have huex : ∃ x ∈ u, 0 < x := by
    refine ⟨P.leadingCoeff, ?_, hlc⟩
    rw [Polynomial.leadingCoeff]
    refine List.mem_map.mpr ⟨P.natDegree - 1, ?_, by congr 1; omega⟩
    rw [List.mem_reverse, List.mem_range]
    omega
  rw [Polynomial.signVariations, hcl]
  exact list_signVariations_nonneg_append_neg hunn huex hc0

/-- **Lang's Example 2(iii) Descartes positive-root theorem**: any real polynomial `P` with
`0 < P.leadingCoeff`, `0 ≤ P.coeff j` for all `j ≥ 1`, and `P.coeff 0 < 0` has a unique positive
real root (counted with multiplicity), so its real root multiset is nonempty (Section 2,
Example 2(iii), line 218). -/
theorem roots_pos_countP_eq_one_of_leading_pos_eval_zero_neg {P : ℝ[X]}
    (hlc : 0 < P.leadingCoeff) (hnonneg : ∀ j, 1 ≤ j → 0 ≤ P.coeff j) (hc0 : P.coeff 0 < 0) :
    P.roots.countP (0 < ·) = 1 := by
  have hP : P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlc.ne'
  have hsv := signVariations_eq_one_of_leading_pos_eval_zero_neg hlc hnonneg hc0
  obtain ⟨t, ht⟩ := descartes_pos_exists_two_mul hP
  omega

/-- The cubic example polynomial `P₃(x) = x^3 + x^2 - x - 1` from Section 1, Remark (b). -/
noncomputable def remarkBPoly : ℝ[X] :=
  X ^ 3 + X ^ 2 - X - 1

/-- Unfolding lemma for `remarkBPoly`. -/
theorem remarkBPoly_def : remarkBPoly = X ^ 3 + X ^ 2 - X - 1 := by rfl

/-- Factorization of `remarkBPoly` over `ℝ[X]`: `(X - 1) * (X + 1) ^ 2` (correcting the source
print typo `(x - 1)(x - 1)^2` in Remark (b)). -/
theorem remarkBPoly_eq_factor : remarkBPoly = (X - 1) * (X + 1) ^ 2 := by
  rw [remarkBPoly_def]
  ring

/-- Counterexample refuting the printed factorization `(x - 1)(x - 1)^2` in Section 1, Remark (b)
(line 138): evaluating at `-1` gives `0` on `remarkBPoly` and `-8` on `(X - 1) * (X - 1) ^ 2`. -/
theorem remarkBPoly_ne_printed_factor :
    remarkBPoly.eval (-1) = 0 ∧ ((X - 1) * (X - 1) ^ 2 : ℝ[X]).eval (-1) = -8 ∧
      remarkBPoly ≠ (X - 1) * (X - 1) ^ 2 := by
  have h1 : remarkBPoly.eval (-1) = 0 := by rw [remarkBPoly_def]; norm_num
  have h2 : ((X - 1) * (X - 1) ^ 2 : ℝ[X]).eval (-1) = -8 := by norm_num
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have := congrArg (Polynomial.eval (-1)) heq
  linarith

private lemma remarkBPoly_ne_zero : remarkBPoly ≠ 0 := by
  have h1 : (X - 1 : ℝ[X]) ≠ 0 := by simpa using Polynomial.X_sub_C_ne_zero (1 : ℝ)
  have h2 : (X + 1 : ℝ[X]) ≠ 0 := by
    simpa [sub_eq_add_neg] using Polynomial.X_sub_C_ne_zero (-1 : ℝ)
  rw [remarkBPoly_eq_factor]
  exact mul_ne_zero h1 (pow_ne_zero 2 h2)

/-- The cubic `remarkBPoly` has `1` sign variation in its coefficients. -/
theorem remarkBPoly_signVariations : remarkBPoly.signVariations = 1 := by
  have hdeg : remarkBPoly.natDegree = 3 := by
    rw [remarkBPoly_def]
    compute_degree!
  have hcl : remarkBPoly.coeffList = [1, 1, -1, -1] := by
    rw [Polynomial.coeffList_of_ne_zero remarkBPoly_ne_zero, hdeg]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
      List.reverse_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    simp [remarkBPoly_def, Polynomial.coeff_X, Polynomial.coeff_one]
  rw [Polynomial.signVariations, hcl,
    List.signVariations_cons_cons_of_ne_zero _ one_ne_zero one_ne_zero,
    List.signVariations_cons_cons_of_ne_zero _ one_ne_zero (by norm_num),
    List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
    List.signVariations_singleton]
  simp [sign_pos, sign_neg]

/-- The negated reflected polynomial `-remarkBPoly(-X)` has `2` sign variations. -/
theorem remarkBPoly_neg_comp_neg_X_signVariations :
    (-remarkBPoly.comp (-X)).signVariations = 2 := by
  have heq : -remarkBPoly.comp (-X) = X ^ 3 - X ^ 2 - X + 1 := by
    rw [remarkBPoly_def, Polynomial.sub_comp, Polynomial.sub_comp, Polynomial.add_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hne : -remarkBPoly.comp (-X) ≠ 0 := by
    rw [neg_ne_zero, ne_eq, Polynomial.comp_neg_X_eq_zero_iff]
    exact remarkBPoly_ne_zero
  have hdeg : (-remarkBPoly.comp (-X)).natDegree = 3 := by
    rw [Polynomial.natDegree_neg, natDegree_eq_of_degree_eq degree_comp_neg_X, remarkBPoly_def]
    compute_degree!
  have hcl : (-remarkBPoly.comp (-X)).coeffList = [1, -1, -1, 1] := by
    rw [Polynomial.coeffList_of_ne_zero hne, hdeg]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
      List.reverse_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
    rw [heq]
    simp [Polynomial.coeff_X, Polynomial.coeff_one]
  rw [Polynomial.signVariations, hcl,
    List.signVariations_cons_cons_of_ne_zero _ one_ne_zero (by norm_num),
    List.signVariations_cons_cons_of_ne_zero _ (by norm_num) (by norm_num),
    List.signVariations_cons_cons_of_ne_zero _ (by norm_num) one_ne_zero,
    List.signVariations_singleton]
  simp [sign_pos, sign_neg]

private lemma remarkBPoly_roots_eq :
    remarkBPoly.roots = (([1, -1, -1] : List ℝ) : Multiset ℝ) := by
  have h1 : (X - 1 : ℝ[X]) = X - C 1 := by simp
  have h2 : (X + 1 : ℝ[X]) = X - C (-1) := by simp [sub_eq_add_neg]
  rw [remarkBPoly_eq_factor, h1, h2,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (-1)))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  rfl

/-- The cubic `remarkBPoly` has `1` positive real root (counting multiplicity). -/
theorem remarkBPoly_roots_pos_countP : remarkBPoly.roots.countP (0 < ·) = 1 := by
  rw [remarkBPoly_roots_eq, Multiset.coe_countP]
  norm_num

/-- The cubic `remarkBPoly` has `2` negative real roots (counting multiplicity). -/
theorem remarkBPoly_roots_neg_countP : remarkBPoly.roots.countP (· < 0) = 2 := by
  rw [remarkBPoly_roots_eq, Multiset.coe_countP]
  norm_num

end Descartes

end Papers.arxiv_2307_10645
