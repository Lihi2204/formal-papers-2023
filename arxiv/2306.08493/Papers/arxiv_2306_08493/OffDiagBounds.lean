module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_08493.PreliminaryLemmas

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Off-Diagonal Congruence Bounds and Lemma 3.1 Counterexamples over $\mathbb{F}_q[T]$

Unit-twisted, two-twist, and one-twist off-diagonal shifted polynomial congruence bounds
(Lemmas 3.3 and 3.4 of Andrade–MacMillan) together with an explicit counterexample family over
$\mathbb{F}_3[T]$ (as $\deg R \to \infty$) disproving the un-repaired individual-character remainder
$O(|R|^{-1/2 + \varepsilon})$ in Lemma 3.1, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_08493.not_exists_afe_single_sum_o_inv_sqrt`: explicit disproof over fixed
  $\mathbb{F}_3[T]$ ($\deg R \to \infty$) of the un-repaired single-sum individual-character bound
  with remainder $O(|R|^{-1/4})$.
* `Papers.arxiv_2306_08493.offDiagPairsTwisted`,
  `Papers.arxiv_2306_08493.mem_offDiagPairsTwisted`,
  `Papers.arxiv_2306_08493.offDiagSumTwisted`,
  `Papers.arxiv_2306_08493.offDiagSumTwisted_le`,
  `Papers.arxiv_2306_08493.sum_range_offDiagSumTwisted_le`: unit-twisted off-diagonal congruence
  set and bound $\le 3 (z + 1) q^{z / 2} |H K| / |F|$.
* `Papers.arxiv_2306_08493.offDiagPairsTwo`, `Papers.arxiv_2306_08493.mem_offDiagPairsTwo`,
  `Papers.arxiv_2306_08493.offDiagSumTwo`, `Papers.arxiv_2306_08493.offDiagSumTwo_le`,
  `Papers.arxiv_2306_08493.sum_range_offDiagSumTwo_le`: Lemma 3.4 two-twist off-diagonal bound.
* `Papers.arxiv_2306_08493.offDiagPairsOne`, `Papers.arxiv_2306_08493.mem_offDiagPairsOne`,
  `Papers.arxiv_2306_08493.offDiagSumOne`, `Papers.arxiv_2306_08493.offDiagSumOne_le`,
  `Papers.arxiv_2306_08493.sum_range_offDiagSumOne_le`: Lemma 3.3 one-twist off-diagonal bound.

## Source correspondence

* `main.tex`, Section 3:
  * Lemma 3.1 `\thlabel{AFE}` counterexample: `not_exists_afe_single_sum_o_inv_sqrt`.
  * Lemma 3.3 `\thlabel{errorterm1}` (lines 368–395): `offDiagPairsOne`, `offDiagSumOne`,
    `offDiagSumOne_le`, `sum_range_offDiagSumOne_le`.
  * Lemma 3.4 `\thlabel{errorterm2}` (lines 397–406): `offDiagPairsTwo`, `offDiagSumTwo`,
    `offDiagSumTwo_le`, `sum_range_offDiagSumTwo_le`, `offDiagPairsTwisted`, `offDiagSumTwisted`,
    `offDiagSumTwisted_le`, `sum_range_offDiagSumTwisted_le`.

## Formalization Notes

* Lemma 3.1 `\thlabel{AFE}` (`arXiv:2306.08493v1`, lines 303–308):
  `not_exists_afe_single_sum_o_inv_sqrt` proves over fixed $\mathbb{F}_3[T]$ that no constant $C$
  can bound $| |L(1/2, \chi)|^2 - 2\,\mathrm{afeDoubleSum}(\chi, \deg R) | \le C |R|^{-1/4}$ across
  all primitive characters $\chi$ modulo monic $R$ as $\deg R \to \infty$.
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Explicit $\mathbb{F}_3[T]$ Counterexample to the Un-repaired Lemma 3.1 Statement -/

section AFECounterexample

private theorem divByMonic_mul_self_of_dvd {Fq : Type*} [Field Fq] {R E : Fq[X]} (hEm : E.Monic)
    (hdvd : E ∣ R) : E * (R /ₘ E) = R := by
  have hm := Polynomial.modByMonic_add_div R E
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hEm).mpr hdvd, zero_add] at hm

private theorem isCoprime_X_pow_iff_coeff_zero {Fq : Type*} [Field Fq] {d : ℕ} (hd : 1 ≤ d)
    (f : Fq[X]) : IsCoprime (X ^ d : Fq[X]) f ↔ f.coeff 0 ≠ 0 := by
  refine ⟨fun hcop hc0 ↦ ?_, fun hf0 ↦ ?_⟩
  · have hXd : (X : Fq[X]) ∣ X ^ d := dvd_pow_self X (by omega : d ≠ 0)
    have hXf : (X : Fq[X]) ∣ f := Polynomial.X_dvd_iff.mpr hc0
    exact Polynomial.not_isUnit_X (hcop.isUnit_of_dvd' hXd hXf)
  · have hc : IsCoprime (X : Fq[X]) (C (f.coeff 0)) := by
      refine ⟨0, C (f.coeff 0)⁻¹, ?_⟩
      rw [zero_mul, zero_add, ← C.map_mul, inv_mul_cancel₀ hf0, C_1]
    have hf_eq : f = C (f.coeff 0) + X * (f /ₘ X) := by
      have hm := Polynomial.modByMonic_add_div f X
      rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero] at hm
      exact hm.symm
    obtain ⟨u, v, huv⟩ := hc
    exact (show IsCoprime X f from ⟨u - v * (f /ₘ X), v, by linear_combination huv + v * hf_eq⟩)
      |>.pow_left

private theorem card_monic_coprime_X_pow_zmod3 {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    [DecidablePred fun A : (ZMod 3)[X] ↦ IsCoprime (X ^ d) A] :
    ((Polynomial.monicPolysOfNatDegree (ZMod 3) m).filter (fun A ↦ IsCoprime (X ^ d) A)).card =
      2 * 3 ^ (m - 1) := by
  have hpart : (Polynomial.monicPolysOfNatDegree (ZMod 3) m).card =
      ((Polynomial.monicPolysOfNatDegree (ZMod 3) m).filter (fun A ↦ IsCoprime (X ^ d) A)).card +
      ((Polynomial.monicPolysOfNatDegree (ZMod 3) m).filter
        (fun A ↦ ¬ IsCoprime (X ^ d) A)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have htot : (Polynomial.monicPolysOfNatDegree (ZMod 3) m).card = 3 ^ m := by
    rw [Polynomial.card_monicPolysOfNatDegree, Nat.card_zmod]
  have hnot_card : ((Polynomial.monicPolysOfNatDegree (ZMod 3) m).filter
      (fun A ↦ ¬ IsCoprime (X ^ d) A)).card = 3 ^ (m - 1) := by
    have hbij : (Polynomial.monicPolysOfNatDegree (ZMod 3) m).filter
        (fun A ↦ ¬ IsCoprime (X ^ d) A) =
        (Polynomial.monicPolysOfNatDegree (ZMod 3) (m - 1)).map
          ⟨fun B ↦ X * B, mul_right_injective₀ X_ne_zero⟩ := by
      ext A
      rw [Finset.mem_filter, mem_monicPolysOfNatDegree, isCoprime_X_pow_iff_coeff_zero hd,
        Classical.not_not, Finset.mem_map]
      refine ⟨fun ⟨⟨hAm, hAd⟩, hc0⟩ ↦ ?_, ?_⟩
      · obtain ⟨B, rfl⟩ := Polynomial.X_dvd_iff.mpr hc0
        have hBm : B.Monic := monic_of_mul_monic_left monic_X hAm
        have hBd : B.natDegree = m - 1 := by
          rw [monic_X.natDegree_mul hBm, natDegree_X] at hAd; omega
        exact ⟨B, (mem_monicPolysOfNatDegree _).mpr ⟨hBm, hBd⟩, rfl⟩
      · rintro ⟨B, hB, rfl⟩
        dsimp only [Function.Embedding.coeFn_mk]
        obtain ⟨hBm, hBd⟩ := (mem_monicPolysOfNatDegree _).mp hB
        refine ⟨⟨monic_X.mul hBm, ?_⟩, by simp⟩
        rw [monic_X.natDegree_mul hBm, natDegree_X, hBd]; omega
    rw [hbij, Finset.card_map, Polynomial.card_monicPolysOfNatDegree, Nat.card_zmod]
  have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

private theorem zmod3_eq_one_or_neg_one {c : ZMod 3} (hc : c ≠ 0) : c = 1 ∨ c = -1 := by
  fin_cases c
  · exact absurd rfl hc
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem odd_indicator_zmod3 {R : (ZMod 3)[X]} (χ : DirichletCharMod R)
    [Decidable (IsOddChar χ)] :
    1 - evalChar χ (-1) = if IsOddChar χ then 2 else 0 := by
  have hsq : evalChar χ (-1) ^ 2 = 1 := by
    rw [sq, ← evalChar_mul, neg_mul_neg, one_mul, evalChar_one_right]
  by_cases hodd : IsOddChar χ
  · rw [ite_eq_left hodd]
    rw [isOddChar_def, isEvenChar_def] at hodd
    push Not at hodd
    obtain ⟨c, hc0, hχc⟩ := hodd
    rcases zmod3_eq_one_or_neg_one hc0 with rfl | rfl
    · rw [C_1, evalChar_one_right] at hχc; exact absurd rfl hχc
    · rw [Polynomial.C_neg, C_1] at hχc
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · exact absurd h1 hχc
      · rw [hm1]; ring
  · rw [ite_eq_right hodd]
    rw [isOddChar_def, Classical.not_not] at hodd
    have h1 := hodd (-1) (by decide)
    rw [Polynomial.C_neg, C_1] at h1
    rw [h1, sub_self]

/-- Over fixed $\mathbb{F}_3[T]$, no constant $C$ bounds the individual-character discrepancy
`‖(‖dirichletL χ (1/2)‖^2 : ℂ) - 2 * afeDoubleSum χ R.natDegree‖` by `C * |R|^(-1/4)` across all
primitive characters modulo monic polynomials $R$ of arbitrarily high degree. -/
theorem not_exists_afe_single_sum_o_inv_sqrt :
    ¬ ∃ C : ℝ, ∀ d : ℕ, 2 ≤ d → ∀ (R : (ZMod 3)[X]), R.Monic → R.natDegree = d →
      ∀ χ : DirichletCharMod R, IsPrimitiveChar χ →
        ‖((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) - 2 * afeDoubleSum χ R.natDegree‖ ≤
          C * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 4) := by
  classical
  rintro ⟨C, hC⟩
  have hpow_lim : ∃ m : ℕ, 1 ≤ m ∧ C < (1 / 6 : ℝ) * ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * m + 1) := by
    have hr : (1 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (6 * max C 0) hr
    refine ⟨max n 1, le_max_right _ _, ?_⟩
    have hle : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ n ≤
        ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (2 * max n 1 + 1) :=
      pow_le_pow_right₀ hr.le (by omega)
    have hCmax : C ≤ max C 0 := le_max_left _ _
    linarith
  obtain ⟨m, hm1, hCm⟩ := hpow_lim
  let d : ℕ := 2 * m + 1
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  let R : (ZMod 3)[X] := X ^ d
  have hR : R.Monic := monic_X_pow d
  have hRdeg : R.natDegree = d := natDegree_X_pow d
  have hcard3 : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have hpX : Irreducible (X : (ZMod 3)[X]) := Polynomial.irreducible_X
  have hNX : Polynomial.polyNorm (X : (ZMod 3)[X]) = 3 := by
    rw [monic_X.polyNorm, natDegree_X, hcard3, pow_one]
  have hprim_card : (primitiveChars R).card = 4 * 3 ^ (d - 2) := by
    rw [← polyPrimitiveTotient_def]
    dsimp only [R]
    rw [polyPrimitiveTotient_prime_pow monic_X hpX hd1, ite_eq_right (by omega : d ≠ 1), hNX]
    ring
  have htot_R : Polynomial.polyTotient R = 2 * 3 ^ (d - 1) := by
    dsimp only [R]
    rw [Polynomial.polyTotient_prime_pow hpX hd1, hNX]
    have h3d : 3 ^ d = 3 * 3 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    omega
  have htot_R1 : Polynomial.polyTotient (R /ₘ X) = 2 * 3 ^ (d - 2) := by
    have hR_split : R = X * X ^ (d - 1) := by
      dsimp only [R]; rw [← pow_succ']; congr 1
    have hdivX : R /ₘ X = X ^ (d - 1) := by
      have hm_div := divByMonic_mul_self_of_dvd (monic_X (R := ZMod 3)) ⟨X ^ (d - 1), hR_split⟩
      exact mul_left_cancel₀ X_ne_zero (hm_div.trans hR_split)
    rw [hdivX, Polynomial.polyTotient_prime_pow hpX (by omega), hNX,
      show d - 1 - 1 = d - 2 by omega]
    have h3d1 : 3 ^ (d - 1) = 3 * 3 ^ (d - 2) := by
      conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ']
    omega
  -- Helper: evaluate `∑ E ∈ monicDivisors R, if R ∣ E * D then μ(E) * φ(R / E) else 0`
  have hdiv_eval : ∀ D : (ZMod 3)[X],
      (∑ E ∈ Polynomial.monicDivisors R,
        if R ∣ E * D then
          (polyMoebius E : ℂ) * (Polynomial.polyTotient (R /ₘ E) : ℂ)
        else 0) =
      (if R ∣ D then (2 * (3 : ℂ) ^ (d - 1)) else 0) -
        (if R ∣ X * D then (2 * (3 : ℂ) ^ (d - 2)) else 0) := fun D ↦ by
    have hsub2 : ({1, X} : Finset (ZMod 3)[X]) ⊆ Polynomial.monicDivisors R := by
      intro E hE
      rw [Finset.mem_insert, Finset.mem_singleton] at hE
      rw [mem_monicDivisors_of_ne_zero hR.ne_zero]
      rcases hE with rfl | rfl
      · exact ⟨monic_one, one_dvd R⟩
      · exact ⟨monic_X, dvd_pow_self X (by omega : d ≠ 0)⟩
    rw [← Finset.sum_subset hsub2]
    · have h1neX : (1 : (ZMod 3)[X]) ≠ X := fun h ↦ by
        have := congrArg natDegree h; simp at this
      rw [Finset.sum_pair h1neX, polyMoebius_one, polyMoebius_of_irreducible hpX,
        Polynomial.divByMonic_one, one_mul, htot_R, htot_R1]
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_pow]
      split_ifs <;> ring
    · intro E hE hn2
      rw [Finset.mem_insert, Finset.mem_singleton] at hn2
      push Not at hn2
      obtain ⟨hEm, hER⟩ := (mem_monicDivisors_of_ne_zero hR.ne_zero).mp hE
      obtain ⟨j, _, hj_assoc⟩ := (dvd_prime_pow hpX.prime d).mp hER
      have hEj : E = X ^ j := Polynomial.eq_of_monic_of_associated hEm (monic_X_pow j) hj_assoc
      have hj2 : 2 ≤ j := by
        by_contra hlt2; interval_cases j
        · exact hn2.1 (hEj.trans (pow_zero X))
        · exact hn2.2 (hEj.trans (pow_one X))
      rw [hEj, polyMoebius_pow_of_irreducible hpX j, ite_eq_right (by omega : j ≠ 0),
        ite_eq_right (by omega : j ≠ 1), Int.cast_zero, zero_mul, ite_self]
  -- Evaluate `2 * ∑ χ ∈ (primitiveChars R).filter IsOddChar, (afeSliceSum χ (d - 1)).re`:
  let S_odd := (primitiveChars R).filter IsOddChar
  have hodd_sum_ge : ((4 : ℝ) / 3) * (3 : ℝ) ^ (d - 2) ≤
      2 * ∑ χ ∈ S_odd, (afeSliceSum χ (d - 1)).re := by
    have hind_sum : (2 : ℂ) * (∑ χ ∈ S_odd, afeSliceSum χ (d - 1)) =
        ∑ χ ∈ primitiveChars R, (1 - evalChar χ (-1)) * afeSliceSum χ (d - 1) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_filter_add_sum_filter_not (primitiveChars R) IsOddChar
        (fun χ ↦ (1 - evalChar χ (-1)) * afeSliceSum χ (d - 1))]
      have h1 : ∀ χ ∈ S_odd,
          (1 - evalChar χ (-1)) * afeSliceSum χ (d - 1) = 2 * afeSliceSum χ (d - 1) :=
        fun χ hχ ↦ by rw [odd_indicator_zmod3 χ, ite_eq_left (Finset.mem_filter.mp hχ).2]
      have h2 : ∀ χ ∈ (primitiveChars R).filter (fun χ ↦ ¬ IsOddChar χ),
          (1 - evalChar χ (-1)) * afeSliceSum χ (d - 1) = 0 :=
        fun χ hχ ↦ by
          rw [odd_indicator_zmod3 χ, ite_eq_right (Finset.mem_filter.mp hχ).2, zero_mul]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]
    have hre_lhs : 2 * (∑ χ ∈ S_odd, (afeSliceSum χ (d - 1)).re) =
        ((2 : ℂ) * ∑ χ ∈ S_odd, afeSliceSum χ (d - 1)).re := by
      rw [Complex.mul_re, Complex.re_sum]
      have h2r : (2 : ℂ).re = 2 := rfl
      have h2i : (2 : ℂ).im = 0 := rfl
      rw [h2r, h2i, zero_mul, sub_zero]
    rw [hre_lhs, hind_sum]
    simp_rw [afeSliceSum_def, Finset.mul_sum]
    rw [Finset.sum_comm, Complex.re_sum]
    let P := (monicPolysLt (ZMod 3) R.natDegree ×ˢ monicPolysLt (ZMod 3) R.natDegree).filter
      (fun p ↦ p.1.natDegree + p.2.natDegree = d - 1)
    have hnorm_pair : ∀ p ∈ P,
        ((Polynomial.polyNorm (p.1 * p.2) : ℂ) ^ (1 / 2 : ℂ)) = (3 : ℂ) ^ m := by
      rintro ⟨A, B⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, mem_monicPolysLt] at hp
      obtain ⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hABd⟩ := hp
      have hABm : (A * B).Monic := hAm.mul hBm
      have hABdeg : (A * B).natDegree = 2 * m := by rw [hAm.natDegree_mul hBm]; omega
      rw [hABm.polyNorm, hABdeg, hcard3, ← Complex.ofReal_natCast, Nat.cast_pow]
      have hhalf : (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      have hexp : ((2 * m : ℕ) : ℝ) * ((1 : ℝ) / 2) = (m : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
      push_cast; rfl
    -- Show that for EVERY `p = (A, B) ∈ P`, the `- evalChar χ (-1)` part has NONNEGATIVE real part!
    have hterm_ge : ∀ p ∈ P,
        (if p.1 = p.2 ∧ IsCoprime R p.1 then (4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m
         else if (p.1 = X ^ (2 * m) + 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = X ^ (2 * m) + 1) then
           -(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m
         else 0) ≤
        (∑ χ ∈ primitiveChars R,
          (1 - evalChar χ (-1)) *
            (evalChar χ p.1 * star (evalChar χ p.2) /
              ((Polynomial.polyNorm (p.1 * p.2) : ℂ) ^ (1 / 2 : ℂ)))).re := by
      rintro ⟨A, B⟩ hp
      dsimp only
      have hsplit_χ : ∀ χ ∈ primitiveChars R,
          (1 - evalChar χ (-1)) *
            (evalChar χ A * star (evalChar χ B) /
              ((Polynomial.polyNorm (A * B) : ℂ) ^ (1 / 2 : ℂ))) =
          (evalChar χ A * star (evalChar χ B) - evalChar χ (-A) * star (evalChar χ B)) /
            (3 : ℂ) ^ m := fun χ _ ↦ by
        rw [hnorm_pair (A, B) hp]
        have hmA : evalChar χ (-1) * evalChar χ A = evalChar χ (-A) := by
          rw [← evalChar_mul, neg_one_mul]
        rw [sub_mul, one_mul, mul_div_assoc, ← mul_assoc, hmA]
        ring
      rw [Finset.sum_congr rfl hsplit_χ, ← Finset.sum_div, Finset.sum_sub_distrib, sub_div,
        Complex.sub_re]
      simp only [P, Finset.mem_filter, Finset.mem_product, mem_monicPolysLt, hRdeg] at hp
      obtain ⟨⟨⟨hAm, hAd⟩, ⟨hBm, hBd⟩⟩, hABd⟩ := hp
      by_cases hcopAB : IsCoprime R (A * B)
      · have hcopA : IsCoprime R A := hcopAB.of_mul_right_left
        have hcop_negAB : IsCoprime R ((-A) * B) := by
          rw [neg_mul]
          exact hcopAB.neg_right
        rw [sum_primitiveChars_evalChar_mul_conj_divisors hR hcopAB,
          sum_primitiveChars_evalChar_mul_conj_divisors hR hcop_negAB,
          hdiv_eval (A - B), hdiv_eval (-A - B)]
        -- First show `(second part).re ≤ 0`: in fact `R ∣ -A - B` is FALSE!
        have hndvd_plus : ¬ (R ∣ -A - B) := by
          intro hdvd
          have hAB0 : A + B ≠ 0 := by
            intro h0
            have heq_deg : A.natDegree = B.natDegree := by
              have hA_negB : A = -B := eq_neg_of_add_eq_zero_left h0
              rw [hA_negB, Polynomial.natDegree_neg]
            have hlc : (A + B).coeff A.natDegree = 2 := by
              rw [coeff_add, Polynomial.coeff_natDegree, hAm.leadingCoeff, heq_deg,
                Polynomial.coeff_natDegree, hBm.leadingCoeff]
              decide
            rw [h0, coeff_zero] at hlc
            exact absurd hlc.symm (by decide)
          have hsub_ne : -A - B ≠ 0 := fun h ↦ hAB0 (by linear_combination -h)
          have hle := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
          have hlt : (-A - B).natDegree < d := by
            have h1 : -A - B = -(A + B) := by ring
            rw [h1, Polynomial.natDegree_neg]
            have := Polynomial.natDegree_add_le A B; omega
          rw [hRdeg] at hle; omega
        rw [ite_eq_right hndvd_plus, zero_sub]
        have hsec_nonpos :
            ((-(if R ∣ X * (-A - B) then 2 * (3 : ℂ) ^ (d - 2) else 0)) / (3 : ℂ) ^ m).re ≤ 0 := by
          split_ifs
          · have hc : (-(2 * (3 : ℂ) ^ (d - 2))) / (3 : ℂ) ^ m =
                ((-(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; ring
            rw [hc, Complex.ofReal_re]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
          · simp
        -- Now evaluate the first part `(if R ∣ A - B ... - if R ∣ X * (A - B) ...) / 3^m`:
        have hdvdR_iff : R ∣ A - B ↔ A = B := by
          refine ⟨fun hdvd ↦ ?_, fun heq ↦ by rw [heq, sub_self]; exact dvd_zero R⟩
          by_contra hne
          have hle := Polynomial.natDegree_le_of_dvd hdvd (sub_ne_zero.mpr hne)
          have hlt : (A - B).natDegree < d := by have := Polynomial.natDegree_sub_le A B; omega
          rw [hRdeg] at hle; omega
        by_cases hAB_eq : A = B
        · subst hAB_eq
          have hdvdX : R ∣ X * (A - A) := by rw [sub_self, mul_zero]; exact dvd_zero R
          rw [ite_eq_left (hdvdR_iff.mpr rfl), ite_eq_left hdvdX, ite_eq_left ⟨rfl, hcopA⟩]
          have h3d : (2 * (3 : ℂ) ^ (d - 1) - 2 * (3 : ℂ) ^ (d - 2)) / (3 : ℂ) ^ m =
              (((4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m : ℝ) : ℂ) := by
            have hd12 : d - 1 = (d - 2) + 1 := by omega
            rw [hd12, pow_succ']; push_cast; ring
          rw [h3d, Complex.ofReal_re]
          linarith
        · rw [ite_eq_right (mt hdvdR_iff.mp hAB_eq), zero_sub,
            ite_eq_right (fun h ↦ hAB_eq h.1)]
          have hdvdX_only_if : R ∣ X * (A - B) →
              (A = X ^ (2 * m) + 1 ∧ B = 1) ∨ (A = 1 ∧ B = X ^ (2 * m) + 1) := by
            have hR_split : R = X * X ^ (2 * m) := by
              dsimp only [R]; rw [← pow_succ']
            rw [hR_split, mul_dvd_mul_iff_left (X_ne_zero (R := ZMod 3))]
            intro hdvd1
            by_cases hA_top : A.natDegree = 2 * m
            · have hB0 : B.natDegree = 0 := by omega
              have hB1 : B = 1 := by
                have hBc := Polynomial.eq_C_of_natDegree_eq_zero hB0
                rw [hBc] at hBm ⊢; rw [Monic.def, leadingCoeff_C] at hBm; rw [hBm, C_1]
              obtain ⟨Q, hQ⟩ := hdvd1
              have hQ0 : Q ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hAB_eq (by rw [hQ, h0, mul_zero])
              have hAB_deg : (A - B).natDegree ≤ 2 * m := by
                have := Polynomial.natDegree_sub_le A B; omega
              have hQdeg : Q.natDegree = 0 := by
                rw [hQ, Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hQ0,
                  natDegree_X_pow] at hAB_deg
                omega
              have hQc := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
              have hA_eq : A = Polynomial.C (Q.coeff 0) * X ^ (2 * m) + 1 := by
                rw [hB1, hQc, mul_comm] at hQ; linear_combination hQ
              have hlc : A.coeff (2 * m) = 1 := by
                rw [← hA_top, Polynomial.coeff_natDegree, hAm.leadingCoeff]
              rw [hA_eq, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
                coeff_one, ite_eq_right (by omega : 2 * m ≠ 0), add_zero] at hlc
              rw [hlc, C_1, one_mul] at hA_eq
              exact Or.inl ⟨hA_eq, hB1⟩
            · by_cases hB_top : B.natDegree = 2 * m
              · have hA0 : A.natDegree = 0 := by omega
                have hA1 : A = 1 := by
                  have hAc := Polynomial.eq_C_of_natDegree_eq_zero hA0
                  rw [hAc] at hAm ⊢; rw [Monic.def, leadingCoeff_C] at hAm; rw [hAm, C_1]
                have hdvd_rev : X ^ (2 * m) ∣ B - A := by
                  obtain ⟨Q, hQ⟩ := hdvd1; exact ⟨-Q, by linear_combination -hQ⟩
                obtain ⟨Q, hQ⟩ := hdvd_rev
                have hQ0 : Q ≠ 0 := fun h0 ↦
                  sub_ne_zero.mpr (Ne.symm hAB_eq) (by rw [hQ, h0, mul_zero])
                have hBA_deg : (B - A).natDegree ≤ 2 * m := by
                  have := Polynomial.natDegree_sub_le B A; omega
                have hQdeg : Q.natDegree = 0 := by
                  rw [hQ, Polynomial.natDegree_mul (pow_ne_zero _ X_ne_zero) hQ0,
                    natDegree_X_pow] at hBA_deg
                  omega
                have hQc := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
                have hB_eq : B = Polynomial.C (Q.coeff 0) * X ^ (2 * m) + 1 := by
                  rw [hA1, hQc, mul_comm] at hQ; linear_combination hQ
                have hlc : B.coeff (2 * m) = 1 := by
                  rw [← hB_top, Polynomial.coeff_natDegree, hBm.leadingCoeff]
                rw [hB_eq, coeff_add, coeff_C_mul, coeff_X_pow_self, mul_one,
                  coeff_one, ite_eq_right (by omega : 2 * m ≠ 0), add_zero] at hlc
                rw [hlc, C_1, one_mul] at hB_eq
                exact Or.inr ⟨hA1, hB_eq⟩
              · exfalso
                have hle := Polynomial.natDegree_le_of_dvd hdvd1 (sub_ne_zero.mpr hAB_eq)
                have hlt : (A - B).natDegree < 2 * m := by
                  have := Polynomial.natDegree_sub_le A B; omega
                rw [natDegree_X_pow] at hle; omega
          by_cases hdvdX : R ∣ X * (A - B)
          · rw [ite_eq_left hdvdX, ite_eq_left (hdvdX_only_if hdvdX)]
            have hc_eq : (-(2 * (3 : ℂ) ^ (d - 2))) / (3 : ℂ) ^ m =
                ((-(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m : ℝ) : ℂ) := by push_cast; ring
            rw [hc_eq, Complex.ofReal_re]
            linarith
          · rw [ite_eq_right hdvdX, neg_zero, zero_div, Complex.zero_re]
            by_cases hspec :
                (A = X ^ (2 * m) + 1 ∧ B = 1) ∨ (A = 1 ∧ B = X ^ (2 * m) + 1)
            · rw [ite_eq_left hspec]
              have hle0 : -(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
              linarith
            · rw [ite_eq_right hspec]
              linarith
      · -- Not coprime: both character sums vanish!
        have hsum1 : (∑ χ ∈ primitiveChars R, evalChar χ A * star (evalChar χ B)) = 0 := by
          refine Finset.sum_eq_zero fun χ _ ↦ ?_
          rw [IsCoprime.mul_right_iff] at hcopAB
          rcases not_and_or.mp hcopAB with hnA | hnB
          · rw [(evalChar_eq_zero_iff χ A).mpr hnA, zero_mul]
          · rw [(evalChar_eq_zero_iff χ B).mpr hnB, star_zero, mul_zero]
        have hsum2 : (∑ χ ∈ primitiveChars R, evalChar χ (-A) * star (evalChar χ B)) = 0 := by
          refine Finset.sum_eq_zero fun χ _ ↦ ?_
          rw [IsCoprime.mul_right_iff] at hcopAB
          rcases not_and_or.mp hcopAB with hnA | hnB
          · have hn_negA : ¬ IsCoprime R (-A) := fun hc ↦ hnA (by simpa using hc.neg_right)
            rw [(evalChar_eq_zero_iff χ (-A)).mpr hn_negA, zero_mul]
          · rw [(evalChar_eq_zero_iff χ B).mpr hnB, star_zero, mul_zero]
        have hnot1 : ¬ (A = B ∧ IsCoprime R A) := fun ⟨rfl, hcA⟩ ↦
          hcopAB (IsCoprime.mul_right hcA hcA)
        rw [hsum1, hsum2, zero_div, Complex.zero_re, sub_zero, ite_eq_right hnot1]
        split_ifs
        · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
        · exact le_rfl
    have hsum_le := Finset.sum_le_sum hterm_ge
    let P_diag := P.filter (fun p ↦ p.1 = p.2 ∧ IsCoprime R p.1)
    let P_spec := P.filter (fun p ↦
      (p.1 = X ^ (2 * m) + 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = X ^ (2 * m) + 1))
    have hdisj : Disjoint P_diag P_spec := by
      rw [Finset.disjoint_left]
      rintro ⟨A, B⟩ h1 h2
      simp only [P_diag, P_spec, Finset.mem_filter] at h1 h2
      have hd_lhs : ((X : (ZMod 3)[X]) ^ (2 * m) + 1).natDegree = 2 * m := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
        rw [natDegree_one, natDegree_X_pow]; omega
      rcases h2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := congrArg natDegree h1.2.1; rw [hd_lhs, natDegree_one] at this; omega
      · have := congrArg natDegree h1.2.1.symm; rw [hd_lhs, natDegree_one] at this; omega
    have hsub_union : P_diag ∪ P_spec ⊆ P :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_P : (∑ p ∈ P,
        if p.1 = p.2 ∧ IsCoprime R p.1 then (4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m
        else if (p.1 = X ^ (2 * m) + 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = X ^ (2 * m) + 1) then
          -(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m
        else 0) =
        (P_diag.card : ℝ) * ((4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m) +
          (P_spec.card : ℝ) * (-(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m) := by
      rw [← Finset.sum_subset hsub_union]
      · rw [Finset.sum_union hdisj]
        have hs1 : ∀ p ∈ P_diag,
            (if p.1 = p.2 ∧ IsCoprime R p.1 then (4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m
             else if (p.1 = X ^ (2 * m) + 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = X ^ (2 * m) + 1) then
               -(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m
             else 0) = (4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m :=
          fun p hp ↦ ite_eq_left (Finset.mem_filter.mp hp).2
        have hs2 : ∀ p ∈ P_spec,
            (if p.1 = p.2 ∧ IsCoprime R p.1 then (4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m
             else if (p.1 = X ^ (2 * m) + 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = X ^ (2 * m) + 1) then
               -(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m
             else 0) = -(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m := fun p hp ↦ by
          have hn1 : ¬ (p.1 = p.2 ∧ IsCoprime R p.1) := fun h1 ↦
            Finset.disjoint_left.mp hdisj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h1⟩)
              hp
          rw [ite_eq_right hn1, ite_eq_left (Finset.mem_filter.mp hp).2]
        rw [Finset.sum_congr rfl hs1, Finset.sum_congr rfl hs2, Finset.sum_const,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      · intro p hp hnu
        have hn1 : ¬ (p.1 = p.2 ∧ IsCoprime R p.1) := fun h1 ↦
          hnu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
        have hn2 :
            ¬ ((p.1 = X ^ (2 * m) + 1 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = X ^ (2 * m) + 1)) :=
          fun h2 ↦ hnu (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩))
        rw [ite_eq_right hn1, ite_eq_right hn2]
    have hP_diag_card : P_diag.card = 2 * 3 ^ (m - 1) := by
      have hbij : P_diag =
          ((Polynomial.monicPolysOfNatDegree (ZMod 3) m).filter
            (fun A ↦ IsCoprime (X ^ d) A)).map
            ⟨fun A ↦ (A, A), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
        ext ⟨A, B⟩
        simp only [P_diag, P, Finset.mem_filter, Finset.mem_product, mem_monicPolysLt, hRdeg,
          Finset.mem_map, mem_monicPolysOfNatDegree]
        refine ⟨fun ⟨⟨⟨⟨hAm, _⟩, _⟩, hABd⟩, ⟨rfl, hcA⟩⟩ ↦
          ⟨A, ⟨⟨hAm, by omega⟩, hcA⟩, rfl⟩, ?_⟩
        rintro ⟨A', ⟨⟨hAm, hAd⟩, hcA⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨⟨hAm, by omega⟩, ⟨hAm, by omega⟩⟩, by omega⟩, ⟨rfl, hcA⟩⟩
      rw [hbij, Finset.card_map]
      exact card_monic_coprime_X_pow_zmod3 hd1 hm1
    have hP_spec_le : P_spec.card ≤ 2 := by
      have hsub : P_spec ⊆ {(X ^ (2 * m) + 1, 1), (1, X ^ (2 * m) + 1)} := by
        rintro ⟨A, B⟩ hp
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases (Finset.mem_filter.mp hp).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hspec_cast : (P_spec.card : ℝ) ≤ 2 := by exact_mod_cast hP_spec_le
    have h3m_eq : (3 : ℝ) ^ m = 3 * (3 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hterm_diag : ((2 * 3 ^ (m - 1) : ℕ) : ℝ) * ((4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m) =
        (8 / 3 : ℝ) * (3 : ℝ) ^ (d - 2) := by
      push_cast; rw [h3m_eq]
      have h3ne : (3 : ℝ) ^ (m - 1) ≠ 0 := by positivity
      field_simp; ring
    have hneg_ge : (P_spec.card : ℝ) * (-(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m) ≥
        2 * (-(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m) := by
      have hnonpos : -(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
      exact mul_le_mul_of_nonpos_right hspec_cast hnonpos
    have h2_bound : 2 * (-(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m) ≥
        -(4 / 3 : ℝ) * (3 : ℝ) ^ (d - 2) := by
      have h3m_ge3 : (3 : ℝ) ≤ (3 : ℝ) ^ m := by
        have h1 : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm1
        simpa using h1
      have hdiv_le : (4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m ≤ (4 * (3 : ℝ) ^ (d - 2)) / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h3m_ge3
      have hlhs : 2 * (-(2 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m) =
          -((4 * (3 : ℝ) ^ (d - 2)) / (3 : ℝ) ^ m) := by ring
      have hrhs : -(4 / 3 : ℝ) * (3 : ℝ) ^ (d - 2) =
          -((4 * (3 : ℝ) ^ (d - 2)) / 3) := by ring
      linarith
    rw [hsum_P, hP_diag_card, hterm_diag] at hsum_le
    linarith
  -- Now compare `hodd_sum_ge` against the assumed upper bound `hC`:
  have hodd_sum_le : ∑ χ ∈ S_odd, (afeSliceSum χ (d - 1)).re ≤
      (4 * (3 : ℝ) ^ (d - 2)) * (C * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 4)) := by
    have hpt : ∀ χ ∈ S_odd,
        (afeSliceSum χ (d - 1)).re ≤ C * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 4) := by
      intro χ hχ
      obtain ⟨hχ_mem, hodd⟩ := Finset.mem_filter.mp hχ
      have hprim := (mem_primitiveChars hR.ne_zero).mp hχ_mem
      have hdiff := norm_sq_dirichletL_half_sub_two_mul_afeDoubleSum_of_isOddChar hR
        (by rw [hRdeg]; exact hd1) hprim hodd
      have hnorm_eq : ‖afeSliceSum χ (d - 1)‖ =
          ‖((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) - 2 * afeDoubleSum χ R.natDegree‖ := by
        rw [hdiff, norm_neg, hRdeg]
      calc (afeSliceSum χ (d - 1)).re
        _ ≤ ‖afeSliceSum χ (d - 1)‖ := Complex.re_le_norm _
        _ = ‖((‖dirichletL χ (1 / 2 : ℂ)‖ ^ 2 : ℝ) : ℂ) - 2 * afeDoubleSum χ R.natDegree‖ :=
              hnorm_eq
        _ ≤ C * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 4) := hC d hd2 R hR hRdeg χ hprim
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hS_ne : S_odd.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, mul_zero] at hodd_sum_ge
      have hpos : (0 : ℝ) < ((4 : ℝ) / 3) * (3 : ℝ) ^ (d - 2) := by positivity
      linarith
    obtain ⟨χ₀, hχ₀⟩ := hS_ne
    obtain ⟨hχ₀_mem, _⟩ := Finset.mem_filter.mp hχ₀
    have hCrhs_nn : 0 ≤ C * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 4) :=
      (norm_nonneg _).trans
        (hC d hd2 R hR hRdeg χ₀ ((mem_primitiveChars hR.ne_zero).mp hχ₀_mem))
    have hcard_le : (S_odd.card : ℝ) ≤ 4 * (3 : ℝ) ^ (d - 2) := by
      have hc : S_odd.card ≤ (primitiveChars R).card := Finset.card_filter_le _ _
      rw [hprim_card] at hc
      exact_mod_cast hc
    exact hsum1.trans (mul_le_mul_of_nonneg_right hcard_le hCrhs_nn)
  -- Combine `hodd_sum_ge` and `hodd_sum_le`:
  have h16 : (1 / 6 : ℝ) ≤ C * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (d - 2) := by positivity
    nlinarith
  have hNR_rpow : (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 4) =
      (((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ d)⁻¹ := by
    rw [hR.polyNorm, hRdeg, hcard3, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),
      show (d : ℝ) * (-(1 : ℝ) / 4) = -(((1 : ℝ) / 4) * (d : ℝ)) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hNR_rpow] at h16
  have hpos_pow : (0 : ℝ) < ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ d := by positivity
  have hC_ge : (1 / 6 : ℝ) * ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ d ≤ C := by
    have := mul_le_mul_of_nonneg_right h16 hpos_pow.le
    rwa [mul_assoc, inv_mul_cancel₀ hpos_pow.ne', mul_one] at this
  dsimp only [d] at hC_ge
  linarith

end AFECounterexample

/-! ### 2. Off-Diagonal Shifted Polynomial Congruence Bounds (Lemmas 3.3 and 3.4) -/

section OffDiagonalBounds

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- Off-diagonal pairs `(A, B)` of monic polynomials with `deg(AB) = z`, unit-twisted congruence
`F ∣ A * H - C c * B * K`, `A * H ≠ C c * B * K`, and coprimality `IsCoprime R (A * B * H * K)`. -/
noncomputable def offDiagPairsTwisted (F H K R : Fq[X]) (c : Fq) (z : ℕ) :
    Finset (Fq[X] × Fq[X]) := by
  classical
  exact (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter fun p ↦
    p.1.natDegree + p.2.natDegree = z ∧ F ∣ p.1 * H - C c * p.2 * K ∧
      p.1 * H ≠ C c * p.2 * K ∧ IsCoprime R (p.1 * p.2 * H * K)

@[simp, grind =] theorem mem_offDiagPairsTwisted {F H K R : Fq[X]} {c : Fq} {z : ℕ}
    {p : Fq[X] × Fq[X]} :
    p ∈ offDiagPairsTwisted F H K R c z ↔
      p.1.Monic ∧ p.2.Monic ∧ p.1.natDegree + p.2.natDegree = z ∧
        F ∣ p.1 * H - C c * p.2 * K ∧ p.1 * H ≠ C c * p.2 * K ∧
          IsCoprime R (p.1 * p.2 * H * K) := by
  classical
  simp only [offDiagPairsTwisted, Finset.mem_filter, Finset.mem_product, mem_monicPolysLe]
  refine ⟨fun ⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hdeg, hdvd, hne, hcop⟩ ↦ ⟨hAm, hBm, hdeg, hdvd, hne, hcop⟩,
    fun ⟨hAm, hBm, hdeg, hdvd, hne, hcop⟩ ↦
      ⟨⟨⟨hAm, by omega⟩, ⟨hBm, by omega⟩⟩, hdeg, hdvd, hne, hcop⟩⟩

/-- Weighted off-diagonal sum `∑_{(A, B) ∈ offDiagPairsTwisted F H K R c z} |AB|^(-1/2)`. -/
noncomputable def offDiagSumTwisted (F H K R : Fq[X]) (c : Fq) (z : ℕ) : ℝ :=
  ∑ p ∈ offDiagPairsTwisted F H K R c z,
    ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹

/-- Definitional unfolding of `offDiagSumTwisted`. -/
theorem offDiagSumTwisted_def (F H K R : Fq[X]) (c : Fq) (z : ℕ) :
    offDiagSumTwisted F H K R c z =
      ∑ p ∈ offDiagPairsTwisted F H K R c z,
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := rfl

/-- Two-twist off-diagonal pairs `(A, B)` of monic polynomials with `deg(AB) = z`,
`F ∣ A * H - B * K`, `A * H ≠ B * K`, and `IsCoprime R (A * B * H * K)`. -/
noncomputable def offDiagPairsTwo (F H K R : Fq[X]) (z : ℕ) : Finset (Fq[X] × Fq[X]) := by
  classical
  exact (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter fun p ↦
    p.1.natDegree + p.2.natDegree = z ∧ F ∣ p.1 * H - p.2 * K ∧
      p.1 * H ≠ p.2 * K ∧ IsCoprime R (p.1 * p.2 * H * K)

@[simp, grind =] theorem mem_offDiagPairsTwo {F H K R : Fq[X]} {z : ℕ} {p : Fq[X] × Fq[X]} :
    p ∈ offDiagPairsTwo F H K R z ↔
      p.1.Monic ∧ p.2.Monic ∧ p.1.natDegree + p.2.natDegree = z ∧
        F ∣ p.1 * H - p.2 * K ∧ p.1 * H ≠ p.2 * K ∧ IsCoprime R (p.1 * p.2 * H * K) := by
  classical
  simp only [offDiagPairsTwo, Finset.mem_filter, Finset.mem_product, mem_monicPolysLe]
  refine ⟨fun ⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hdeg, hdvd, hne, hcop⟩ ↦ ⟨hAm, hBm, hdeg, hdvd, hne, hcop⟩,
    fun ⟨hAm, hBm, hdeg, hdvd, hne, hcop⟩ ↦
      ⟨⟨⟨hAm, by omega⟩, ⟨hBm, by omega⟩⟩, hdeg, hdvd, hne, hcop⟩⟩

/-- Weighted two-twist off-diagonal sum `∑_{(A, B) ∈ offDiagPairsTwo F H K R z} |AB|^(-1/2)`. -/
noncomputable def offDiagSumTwo (F H K R : Fq[X]) (z : ℕ) : ℝ :=
  ∑ p ∈ offDiagPairsTwo F H K R z,
    ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹

/-- Definitional unfolding of `offDiagSumTwo`. -/
theorem offDiagSumTwo_def (F H K R : Fq[X]) (z : ℕ) :
    offDiagSumTwo F H K R z =
      ∑ p ∈ offDiagPairsTwo F H K R z,
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := rfl

/-- One-twist off-diagonal pairs `(A, B)` of monic polynomials with `deg(AB) = z`,
`F ∣ A * H - B`, `A * H ≠ B`, and `IsCoprime R (A * B * H)`. -/
noncomputable def offDiagPairsOne (F H R : Fq[X]) (z : ℕ) : Finset (Fq[X] × Fq[X]) := by
  classical
  exact (monicPolysLe Fq z ×ˢ monicPolysLe Fq z).filter fun p ↦
    p.1.natDegree + p.2.natDegree = z ∧ F ∣ p.1 * H - p.2 ∧
      p.1 * H ≠ p.2 ∧ IsCoprime R (p.1 * p.2 * H)

@[simp, grind =] theorem mem_offDiagPairsOne {F H R : Fq[X]} {z : ℕ} {p : Fq[X] × Fq[X]} :
    p ∈ offDiagPairsOne F H R z ↔
      p.1.Monic ∧ p.2.Monic ∧ p.1.natDegree + p.2.natDegree = z ∧
        F ∣ p.1 * H - p.2 ∧ p.1 * H ≠ p.2 ∧ IsCoprime R (p.1 * p.2 * H) := by
  classical
  simp only [offDiagPairsOne, Finset.mem_filter, Finset.mem_product, mem_monicPolysLe]
  refine ⟨fun ⟨⟨⟨hAm, _⟩, ⟨hBm, _⟩⟩, hdeg, hdvd, hne, hcop⟩ ↦ ⟨hAm, hBm, hdeg, hdvd, hne, hcop⟩,
    fun ⟨hAm, hBm, hdeg, hdvd, hne, hcop⟩ ↦
      ⟨⟨⟨hAm, by omega⟩, ⟨hBm, by omega⟩⟩, hdeg, hdvd, hne, hcop⟩⟩

/-- Weighted one-twist off-diagonal sum `∑_{(A, B) ∈ offDiagPairsOne F H R z} |AB|^(-1/2)`. -/
noncomputable def offDiagSumOne (F H R : Fq[X]) (z : ℕ) : ℝ :=
  ∑ p ∈ offDiagPairsOne F H R z,
    ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹

/-- Definitional unfolding of `offDiagSumOne`. -/
theorem offDiagSumOne_def (F H R : Fq[X]) (z : ℕ) :
    offDiagSumOne F H R z =
      ∑ p ∈ offDiagPairsOne F H R z,
        ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := rfl

/-- **Unit-twisted off-diagonal congruence bound**: for monic `F, H, K : Fq[X]`, any `R : Fq[X]`,
any nonzero scalar `c ≠ 0`, and any `z : ℕ`,
`offDiagSumTwisted F H K R c z ≤ 3 * (z + 1) * q^(z / 2) * |H * K| / |F|`. -/
theorem offDiagSumTwisted_le {F H K R : Fq[X]} (hF : F.Monic) (hH : H.Monic) (hK : K.Monic)
    {c : Fq} (hc : c ≠ 0) (z : ℕ) :
    offDiagSumTwisted F H K R c z ≤
      3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
        (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) := by
  classical
  let q : ℝ := Nat.card Fq
  have hq_pos : 0 < q := Nat.cast_pos.mpr Nat.card_pos
  have hq_ge1 : 1 ≤ q := Nat.one_le_cast.mpr Nat.card_pos
  let sqz : ℝ := q ^ ((z : ℝ) / 2)
  have hsqz_pos : 0 < sqz := Real.rpow_pos_of_pos hq_pos _
  have hterm_eq : ∀ p ∈ offDiagPairsTwisted F H K R c z,
      ((Polynomial.polyNorm (p.1 * p.2) : ℝ) ^ ((1 : ℝ) / 2))⁻¹ = sqz⁻¹ := by
    rintro ⟨A, B⟩ hp
    obtain ⟨hAm, hBm, hABd, _⟩ := mem_offDiagPairsTwisted.mp hp
    have hABm : (A * B).Monic := hAm.mul hBm
    rw [hABm.polyNorm, hAm.natDegree_mul hBm, hABd, Nat.cast_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
    congr 2; ring
  rw [offDiagSumTwisted_def, Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
  -- Partition `S := offDiagPairsTwisted F H K R c z` into 3 subsets by `deg(AH)` vs `deg(BK)`:
  let S := offDiagPairsTwisted F H K R c z
  let S1 := S.filter (fun p ↦ p.2.natDegree + K.natDegree < p.1.natDegree + H.natDegree)
  let S2 := S.filter (fun p ↦ p.1.natDegree + H.natDegree < p.2.natDegree + K.natDegree)
  let S3 := S.filter (fun p ↦ p.1.natDegree + H.natDegree = p.2.natDegree + K.natDegree)
  have hS_cov : S ⊆ S1 ∪ (S2 ∪ S3) := fun p hp ↦ by
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    rcases lt_trichotomy (p.1.natDegree + H.natDegree) (p.2.natDegree + K.natDegree) with
      hlt | heq | hgt
    · exact Or.inr (Or.inl ⟨hp, hlt⟩)
    · exact Or.inr (Or.inr ⟨hp, heq⟩)
    · exact Or.inl ⟨hp, hgt⟩
  have hcard_split : S.card ≤ S1.card + S2.card + S3.card := by
    calc S.card ≤ (S1 ∪ (S2 ∪ S3)).card := Finset.card_le_card hS_cov
      _ ≤ S1.card + (S2 ∪ S3).card := Finset.card_union_le _ _
      _ ≤ S1.card + (S2.card + S3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S1.card + S2.card + S3.card := by omega
  -- Case 1: `deg(BK) < deg(AH)` (`S1`), where `A * H - C c * B * K` is monic of degree
  -- `deg A + deg H`.
  have hS1_le : (S1.card : ℝ) * sqz⁻¹ ≤
      ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
    let I1 := (Finset.range (z + 1)).filter (fun i ↦ F.natDegree ≤ i + H.natDegree)
    let T1 := I1.sigma fun i ↦
      Polynomial.monicPolysOfNatDegree Fq (z - i) ×ˢ
        Polynomial.monicPolysOfNatDegree Fq (i + H.natDegree - F.natDegree)
    have hinj1 : ∃ φ : Fq[X] × Fq[X] → (i : ℕ) × (Fq[X] × Fq[X]),
        (∀ p ∈ S1, φ p ∈ T1) ∧ Set.InjOn φ ↑S1 := by
      refine ⟨fun p ↦ ⟨p.1.natDegree, (p.2, (p.1 * H - C c * p.2 * K) /ₘ F)⟩, ?_, ?_⟩
      · rintro ⟨A, B⟩ hp
        simp only [S1, S, Finset.mem_filter, mem_offDiagPairsTwisted] at hp
        obtain ⟨⟨hAm, hBm, hABd, hFdvd, _, _⟩, hgt⟩ := hp
        let D := A * H - C c * B * K
        have hAHm : (A * H).Monic := hAm.mul hH
        have hCBK_lt : (C c * B * K).degree < (A * H).degree := by
          have hcBK0 : C c * B * K ≠ 0 :=
            mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc) hBm.ne_zero) hK.ne_zero
          rw [Polynomial.degree_eq_natDegree hcBK0, Polynomial.degree_eq_natDegree hAHm.ne_zero,
            Nat.cast_lt, Polynomial.natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hBm.ne_zero)
              hK.ne_zero, Polynomial.natDegree_C_mul hc, hAm.natDegree_mul hH]
          exact hgt
        have hDm : D.Monic := by
          dsimp only [D]; rw [sub_eq_add_neg]
          exact hAHm.add_of_left (by rwa [Polynomial.degree_neg])
        have hDdeg : D.natDegree = A.natDegree + H.natDegree := by
          dsimp only [D]
          rw [sub_eq_add_neg, Polynomial.natDegree_eq_of_degree_eq
            (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])),
            hAm.natDegree_mul hH]
        have hFL : F * (D /ₘ F) = D := divByMonic_mul_self_of_dvd hF hFdvd
        have hLm : (D /ₘ F).Monic := monic_of_mul_monic_left hF (hFL.symm ▸ hDm)
        have hF_le : F.natDegree ≤ A.natDegree + H.natDegree := by
          have h := hF.natDegree_mul hLm; rw [hFL, hDdeg] at h; omega
        have hLdeg : (D /ₘ F).natDegree = A.natDegree + H.natDegree - F.natDegree := by
          have h := hF.natDegree_mul hLm; rw [hFL, hDdeg] at h; omega
        simp only [T1, I1, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
          Finset.mem_product, mem_monicPolysOfNatDegree]
        exact ⟨⟨by omega, hF_le⟩, ⟨hBm, by omega⟩, ⟨hLm, hLdeg⟩⟩
      · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
        have hB : B₁ = B₂ := congrArg (fun x ↦ x.2.1) heq
        have hL : (A₁ * H - C c * B₁ * K) /ₘ F = (A₂ * H - C c * B₂ * K) /ₘ F :=
          congrArg (fun x ↦ x.2.2) heq
        subst hB
        simp only [Finset.mem_coe, S1, S, Finset.mem_filter, mem_offDiagPairsTwisted] at hp₁ hp₂
        have h1 := divByMonic_mul_self_of_dvd hF hp₁.1.2.2.2.1
        have h2 := divByMonic_mul_self_of_dvd hF hp₂.1.2.2.2.1
        have hAH_eq : A₁ * H = A₂ * H := by
          have hd_eq : A₁ * H - C c * B₁ * K = A₂ * H - C c * B₁ * K := by
            rw [← h1, hL, h2]
          linear_combination hd_eq
        exact Prod.ext (mul_right_cancel₀ hH.ne_zero hAH_eq) rfl
    obtain ⟨φ, hφ_maps, hφ_inj⟩ := hinj1
    have hcard_le : S1.card ≤ T1.card :=
      Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
    have hT1_le : (T1.card : ℝ) ≤
        ((z : ℝ) + 1) * q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
      dsimp only [T1]
      rw [Finset.card_sigma, Nat.cast_sum]
      have hterm_i : ∀ i ∈ I1,
          ((Polynomial.monicPolysOfNatDegree Fq (z - i) ×ˢ
            Polynomial.monicPolysOfNatDegree Fq (i + H.natDegree - F.natDegree)).card : ℝ) ≤
          q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
        intro i hi
        obtain ⟨hi_r, hF_le⟩ := Finset.mem_filter.mp hi
        have hi_le : i ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_r)
        rw [Finset.card_product, Polynomial.card_monicPolysOfNatDegree,
          Polynomial.card_monicPolysOfNatDegree, hH.polyNorm, hF.polyNorm]
        push_cast
        change q ^ (z - i) * q ^ (i + H.natDegree - F.natDegree) ≤
          q ^ z * q ^ H.natDegree / q ^ F.natDegree
        rw [le_div_iff₀ (pow_pos hq_pos _), mul_assoc, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hq_ge1 (by omega)
      have hI1_le : (I1.card : ℝ) ≤ (z : ℝ) + 1 := by
        have hc : I1.card ≤ (Finset.range (z + 1)).card := Finset.card_filter_le _ _
        rw [Finset.card_range] at hc
        exact_mod_cast hc
      calc (∑ i ∈ I1, _)
        _ ≤ ∑ _i ∈ I1,
              q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) :=
              Finset.sum_le_sum hterm_i
        _ = (I1.card : ℝ) *
              (q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((z : ℝ) + 1) * (q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ)) :=
              mul_le_mul_of_nonneg_right hI1_le (by positivity)
        _ = ((z : ℝ) + 1) * q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
              ring
    have hqz_sqz : q ^ z * sqz⁻¹ = sqz := by
      dsimp only [sqz]
      rw [← Real.rpow_natCast, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
      congr 1; ring
    have hcard_r : (S1.card : ℝ) * sqz⁻¹ ≤
        (((z : ℝ) + 1) * q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ)) *
          sqz⁻¹ :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard_le).trans hT1_le)
        (inv_nonneg.mpr hsqz_pos.le)
    refine hcard_r.trans_eq ?_
    calc (((z : ℝ) + 1) * q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ)) * sqz⁻¹
      _ = ((z : ℝ) + 1) * (q ^ z * sqz⁻¹) * (Polynomial.polyNorm H : ℝ) /
            (Polynomial.polyNorm F : ℝ) := by ring
      _ = ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
            rw [hqz_sqz]
  -- Case 2: `deg(AH) < deg(BK)` (`S2`). Symmetric to `S1` using `B * K - C c⁻¹ * A * H`.
  have hS2_le : (S2.card : ℝ) * sqz⁻¹ ≤
      ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ) := by
    let I2 := (Finset.range (z + 1)).filter (fun j ↦ F.natDegree ≤ j + K.natDegree)
    let T2 := I2.sigma fun j ↦
      Polynomial.monicPolysOfNatDegree Fq (z - j) ×ˢ
        Polynomial.monicPolysOfNatDegree Fq (j + K.natDegree - F.natDegree)
    have hinj2 : ∃ φ : Fq[X] × Fq[X] → (j : ℕ) × (Fq[X] × Fq[X]),
        (∀ p ∈ S2, φ p ∈ T2) ∧ Set.InjOn φ ↑S2 := by
      refine ⟨fun p ↦ ⟨p.2.natDegree, (p.1, (p.2 * K - C c⁻¹ * p.1 * H) /ₘ F)⟩, ?_, ?_⟩
      · rintro ⟨A, B⟩ hp
        simp only [S2, S, Finset.mem_filter, mem_offDiagPairsTwisted] at hp
        obtain ⟨⟨hAm, hBm, hABd, hFdvd, _, _⟩, hgt⟩ := hp
        let D := B * K - C c⁻¹ * A * H
        have hFdvd' : F ∣ D := by
          obtain ⟨Q, hQ⟩ := hFdvd
          refine ⟨-(C c⁻¹ * Q), ?_⟩
          dsimp only [D]
          have h1 : C c⁻¹ * (A * H - C c * B * K) = C c⁻¹ * A * H - B * K := by
            calc C c⁻¹ * (A * H - C c * B * K)
              _ = C c⁻¹ * A * H - (C c⁻¹ * C c) * B * K := by ring
              _ = C c⁻¹ * A * H - B * K := by
                    rw [← C.map_mul, inv_mul_cancel₀ hc, C_1, one_mul]
          linear_combination h1 - C c⁻¹ * hQ
        have hBKm : (B * K).Monic := hBm.mul hK
        have hCAH_lt : (C c⁻¹ * A * H).degree < (B * K).degree := by
          have hcAH0 : C c⁻¹ * A * H ≠ 0 :=
            mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hc)) hAm.ne_zero) hH.ne_zero
          rw [Polynomial.degree_eq_natDegree hcAH0, Polynomial.degree_eq_natDegree hBKm.ne_zero,
            Nat.cast_lt,
            Polynomial.natDegree_mul (mul_ne_zero (C_ne_zero.mpr (inv_ne_zero hc)) hAm.ne_zero)
              hH.ne_zero,
            Polynomial.natDegree_C_mul (inv_ne_zero hc), hBm.natDegree_mul hK]
          exact hgt
        have hDm : D.Monic := by
          dsimp only [D]; rw [sub_eq_add_neg]
          exact hBKm.add_of_left (by rwa [Polynomial.degree_neg])
        have hDdeg : D.natDegree = B.natDegree + K.natDegree := by
          dsimp only [D]
          rw [sub_eq_add_neg, Polynomial.natDegree_eq_of_degree_eq
            (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])),
            hBm.natDegree_mul hK]
        have hFL : F * (D /ₘ F) = D := divByMonic_mul_self_of_dvd hF hFdvd'
        have hLm : (D /ₘ F).Monic := monic_of_mul_monic_left hF (hFL.symm ▸ hDm)
        have hF_le : F.natDegree ≤ B.natDegree + K.natDegree := by
          have h := hF.natDegree_mul hLm; rw [hFL, hDdeg] at h; omega
        have hLdeg : (D /ₘ F).natDegree = B.natDegree + K.natDegree - F.natDegree := by
          have h := hF.natDegree_mul hLm; rw [hFL, hDdeg] at h; omega
        simp only [T2, I2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
          Finset.mem_product, mem_monicPolysOfNatDegree]
        exact ⟨⟨by omega, hF_le⟩, ⟨hAm, by omega⟩, ⟨hLm, hLdeg⟩⟩
      · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
        have hA : A₁ = A₂ := congrArg (fun x ↦ x.2.1) heq
        have hL : (B₁ * K - C c⁻¹ * A₁ * H) /ₘ F = (B₂ * K - C c⁻¹ * A₂ * H) /ₘ F :=
          congrArg (fun x ↦ x.2.2) heq
        subst hA
        simp only [Finset.mem_coe, S2, S, Finset.mem_filter, mem_offDiagPairsTwisted] at hp₁ hp₂
        have hdvd_conv : ∀ {B : Fq[X]}, F ∣ A₁ * H - C c * B * K → F ∣ B * K - C c⁻¹ * A₁ * H :=
          fun {B} ⟨Q, hQ⟩ ↦ ⟨-(C c⁻¹ * Q), by
            have h1 : C c⁻¹ * (A₁ * H - C c * B * K) = C c⁻¹ * A₁ * H - B * K := by
              calc C c⁻¹ * (A₁ * H - C c * B * K)
                _ = C c⁻¹ * A₁ * H - (C c⁻¹ * C c) * B * K := by ring
                _ = C c⁻¹ * A₁ * H - B * K := by
                      rw [← C.map_mul, inv_mul_cancel₀ hc, C_1, one_mul]
            linear_combination h1 - C c⁻¹ * hQ⟩
        have h1 := divByMonic_mul_self_of_dvd hF (hdvd_conv hp₁.1.2.2.2.1)
        have h2 := divByMonic_mul_self_of_dvd hF (hdvd_conv hp₂.1.2.2.2.1)
        have hBK_eq : B₁ * K = B₂ * K := by
          have hd_eq : B₁ * K - C c⁻¹ * A₁ * H = B₂ * K - C c⁻¹ * A₁ * H := by
            rw [← h1, hL, h2]
          linear_combination hd_eq
        exact Prod.ext rfl (mul_right_cancel₀ hK.ne_zero hBK_eq)
    obtain ⟨φ, hφ_maps, hφ_inj⟩ := hinj2
    have hcard_le : S2.card ≤ T2.card :=
      Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
    have hT2_le : (T2.card : ℝ) ≤
        ((z : ℝ) + 1) * q ^ z * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ) := by
      dsimp only [T2]
      rw [Finset.card_sigma, Nat.cast_sum]
      have hterm_j : ∀ j ∈ I2,
          ((Polynomial.monicPolysOfNatDegree Fq (z - j) ×ˢ
            Polynomial.monicPolysOfNatDegree Fq (j + K.natDegree - F.natDegree)).card : ℝ) ≤
          q ^ z * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ) := by
        intro j hj
        obtain ⟨hj_r, hF_le⟩ := Finset.mem_filter.mp hj
        have hj_le : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_r)
        rw [Finset.card_product, Polynomial.card_monicPolysOfNatDegree,
          Polynomial.card_monicPolysOfNatDegree, hK.polyNorm, hF.polyNorm]
        push_cast
        change q ^ (z - j) * q ^ (j + K.natDegree - F.natDegree) ≤
          q ^ z * q ^ K.natDegree / q ^ F.natDegree
        rw [le_div_iff₀ (pow_pos hq_pos _), mul_assoc, ← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hq_ge1 (by omega)
      have hI2_le : (I2.card : ℝ) ≤ (z : ℝ) + 1 := by
        have hc : I2.card ≤ (Finset.range (z + 1)).card := Finset.card_filter_le _ _
        rw [Finset.card_range] at hc
        exact_mod_cast hc
      calc (∑ j ∈ I2, _)
        _ ≤ ∑ _j ∈ I2,
              q ^ z * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ) :=
              Finset.sum_le_sum hterm_j
        _ = (I2.card : ℝ) *
              (q ^ z * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((z : ℝ) + 1) * (q ^ z * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ)) :=
              mul_le_mul_of_nonneg_right hI2_le (by positivity)
        _ = ((z : ℝ) + 1) * q ^ z * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ) := by
              ring
    have hqz_sqz : q ^ z * sqz⁻¹ = sqz := by
      dsimp only [sqz]
      rw [← Real.rpow_natCast, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
      congr 1; ring
    have hcard_r : (S2.card : ℝ) * sqz⁻¹ ≤
        (((z : ℝ) + 1) * q ^ z * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ)) *
          sqz⁻¹ :=
      mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard_le).trans hT2_le)
        (inv_nonneg.mpr hsqz_pos.le)
    refine hcard_r.trans_eq ?_
    calc (((z : ℝ) + 1) * q ^ z * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ)) * sqz⁻¹
      _ = ((z : ℝ) + 1) * (q ^ z * sqz⁻¹) * (Polynomial.polyNorm K : ℝ) /
            (Polynomial.polyNorm F : ℝ) := by ring
      _ = ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm K : ℝ) / (Polynomial.polyNorm F : ℝ) := by
            rw [hqz_sqz]
  -- Case 3: `deg(AH) = deg(BK) = m₀` (`S3`). Here `D = A * H - C c * B * K` has degree `≤ m₀` and
  -- coefficient `1 - c` at `m₀`, so `(D /ₘ F) - C (1 - c) * X^(m₀ - deg F)` has degree
  -- `< m₀ - deg F`.
  have hS3_le : (S3.card : ℝ) * sqz⁻¹ ≤
      sqz * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
    by_cases hS3_emp : S3 = ∅
    · rw [hS3_emp, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact div_nonneg (mul_nonneg hsqz_pos.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · obtain ⟨⟨A₀, B₀⟩, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS3_emp
      let j₀ := B₀.natDegree
      let m₀ := A₀.natDegree + H.natDegree
      simp only [S3, S, Finset.mem_filter, mem_offDiagPairsTwisted] at hp₀
      obtain ⟨⟨hA₀m, hB₀m, hAB₀d, hFdvd₀, hne₀, _⟩, heq₀⟩ := hp₀
      have hD₀_le : (A₀ * H - C c * B₀ * K).natDegree ≤ m₀ := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · rw [hA₀m.natDegree_mul hH]
        · rw [Polynomial.natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hB₀m.ne_zero) hK.ne_zero,
            Polynomial.natDegree_C_mul hc, ← heq₀]
      have hF_le_m₀ : F.natDegree ≤ m₀ :=
        (Polynomial.natDegree_le_of_dvd hFdvd₀ (sub_ne_zero.mpr hne₀)).trans hD₀_le
      let T3 := Polynomial.monicPolysOfNatDegree Fq j₀ ×ˢ degLtFinset Fq (m₀ - F.natDegree)
      have hinj3 : ∃ φ : Fq[X] × Fq[X] → Fq[X] × Fq[X],
          (∀ p ∈ S3, φ p ∈ T3) ∧ Set.InjOn φ ↑S3 := by
        refine ⟨fun p ↦ (p.2,
          (p.1 * H - C c * p.2 * K) /ₘ F - C (1 - c) * X ^ (m₀ - F.natDegree)), ?_, ?_⟩
        · rintro ⟨A, B⟩ hp
          simp only [S3, S, Finset.mem_filter, mem_offDiagPairsTwisted] at hp
          obtain ⟨⟨hAm, hBm, hABd, hFdvd, hne, _⟩, heq⟩ := hp
          have hj_eq : B.natDegree = j₀ := by dsimp only [j₀]; omega
          have hm_eq : A.natDegree + H.natDegree = m₀ := by dsimp only [m₀]; omega
          let D := A * H - C c * B * K
          let L := D /ₘ F
          have hFL : F * L = D := divByMonic_mul_self_of_dvd hF hFdvd
          have hL0 : L ≠ 0 := fun h0 ↦
            sub_ne_zero.mpr hne (by change D = 0; rw [← hFL, h0, mul_zero])
          have hD_le : D.natDegree ≤ m₀ := by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
            · rw [hAm.natDegree_mul hH, hm_eq]
            · rw [Polynomial.natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) hBm.ne_zero) hK.ne_zero,
                Polynomial.natDegree_C_mul hc, ← heq, hm_eq]
          have hL_le : L.natDegree ≤ m₀ - F.natDegree := by
            have h := Polynomial.natDegree_mul hF.ne_zero hL0
            rw [hFL] at h; omega
          have hAH_deg : (A * H).natDegree = m₀ := by rw [hAm.natDegree_mul hH, hm_eq]
          have hBK_deg : (B * K).natDegree = m₀ := by rw [hBm.natDegree_mul hK, ← heq, hm_eq]
          have hD_coeff : D.coeff m₀ = 1 - c := by
            dsimp only [D]
            rw [coeff_sub, mul_assoc (C c), coeff_C_mul]
            have h1 : (A * H).coeff m₀ = 1 := by
              rw [← hAH_deg, Polynomial.coeff_natDegree, (hAm.mul hH).leadingCoeff]
            have h2 : (B * K).coeff m₀ = 1 := by
              rw [← hBK_deg, Polynomial.coeff_natDegree, (hBm.mul hK).leadingCoeff]
            rw [h1, h2, mul_one]
          have hFL_coeff : (F * L).coeff m₀ = L.coeff (m₀ - F.natDegree) := by
            have hsplit_mul : F * L = L * X ^ F.natDegree + (F - X ^ F.natDegree) * L := by ring
            rw [hsplit_mul, coeff_add,
              show m₀ = (m₀ - F.natDegree) + F.natDegree by omega, Polynomial.coeff_mul_X_pow]
            have hlow_zero : ((F - X ^ F.natDegree) * L).coeff
                ((m₀ - F.natDegree) + F.natDegree) = 0 := by
              by_cases hFlow0 : F - X ^ F.natDegree = 0
              · rw [hFlow0, zero_mul, coeff_zero]
              · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
                have hFlow_lt : (F - X ^ F.natDegree).degree < (F.natDegree : WithBot ℕ) := by
                  rw [Polynomial.degree_lt_iff_coeff_zero]; intro r hr
                  rw [coeff_sub, coeff_X_pow]
                  rcases eq_or_lt_of_le hr with rfl | hgt
                  · simp [Polynomial.coeff_natDegree, hF.leadingCoeff]
                  · simp [hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                rw [Polynomial.degree_eq_natDegree hFlow0, Nat.cast_lt] at hFlow_lt
                rw [Polynomial.natDegree_mul hFlow0 hL0]
                omega
            rw [hlow_zero, add_zero]
            congr 1; omega
          have hL_coeff : L.coeff (m₀ - F.natDegree) = 1 - c := by
            rw [← hFL_coeff, hFL, hD_coeff]
          have hdiff_lt : (L - C (1 - c) * X ^ (m₀ - F.natDegree)).degree <
              ((m₀ - F.natDegree : ℕ) : WithBot ℕ) := by
            rw [Polynomial.degree_lt_iff_coeff_zero]
            intro r hr
            rw [coeff_sub, coeff_C_mul, coeff_X_pow]
            rcases eq_or_lt_of_le hr with rfl | hgt
            · rw [ite_eq_left rfl, mul_one, hL_coeff, sub_self]
            · rw [ite_eq_right hgt.ne', mul_zero, sub_zero]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (hL_le.trans_lt hgt)
          dsimp only [T3]
          rw [Finset.mem_product, mem_monicPolysOfNatDegree, mem_degLtFinset]
          exact ⟨⟨hBm, hj_eq⟩, hdiff_lt⟩
        · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
          have hB : B₁ = B₂ := congrArg Prod.fst heq
          have hLdiff := congrArg Prod.snd heq
          dsimp only at hLdiff
          have hL : (A₁ * H - C c * B₁ * K) /ₘ F = (A₂ * H - C c * B₂ * K) /ₘ F :=
            sub_left_injective hLdiff
          subst hB
          simp only [Finset.mem_coe, S3, S, Finset.mem_filter, mem_offDiagPairsTwisted] at hp₁ hp₂
          have h1 := divByMonic_mul_self_of_dvd hF hp₁.1.2.2.2.1
          have h2 := divByMonic_mul_self_of_dvd hF hp₂.1.2.2.2.1
          have hAH_eq : A₁ * H = A₂ * H := by
            have hd_eq : A₁ * H - C c * B₁ * K = A₂ * H - C c * B₁ * K := by
              rw [← h1, hL, h2]
            linear_combination hd_eq
          exact Prod.ext (mul_right_cancel₀ hH.ne_zero hAH_eq) rfl
      obtain ⟨φ, hφ_maps, hφ_inj⟩ := hinj3
      have hcard_le : S3.card ≤ T3.card :=
        Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
      have hT3_eq : (T3.card : ℝ) =
          q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
        dsimp only [T3]
        rw [Finset.card_product, Polynomial.card_monicPolysOfNatDegree, card_degLtFinset,
          hH.polyNorm, hF.polyNorm]
        push_cast
        change q ^ j₀ * q ^ (m₀ - F.natDegree) = q ^ z * q ^ H.natDegree / q ^ F.natDegree
        rw [eq_div_iff (pow_ne_zero _ hq_pos.ne'), mul_assoc, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        dsimp only [j₀, m₀] at hF_le_m₀ ⊢
        omega
      have hqz_sqz : q ^ z * sqz⁻¹ = sqz := by
        dsimp only [sqz]
        rw [← Real.rpow_natCast, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]
        congr 1; ring
      calc (S3.card : ℝ) * sqz⁻¹
        _ ≤ (T3.card : ℝ) * sqz⁻¹ :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (inv_nonneg.mpr hsqz_pos.le)
        _ = (q ^ z * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ)) * sqz⁻¹ := by
              rw [hT3_eq]
        _ = (q ^ z * sqz⁻¹) * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by ring
        _ = sqz * (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by rw [hqz_sqz]
  -- Combine the three degree-comparison bounds:
  have hHK_norm : (Polynomial.polyNorm (H * K) : ℝ) =
      (Polynomial.polyNorm H : ℝ) * (Polynomial.polyNorm K : ℝ) := by
    rw [Polynomial.polyNorm_mul, Nat.cast_mul]
  have hH_ge1 : 1 ≤ (Polynomial.polyNorm H : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hH.ne_zero
  have hK_ge1 : 1 ≤ (Polynomial.polyNorm K : ℝ) := by
    exact_mod_cast Polynomial.polyNorm_pos_iff.mpr hK.ne_zero
  have hH_le_HK : (Polynomial.polyNorm H : ℝ) ≤ (Polynomial.polyNorm (H * K) : ℝ) := by
    rw [hHK_norm]; nlinarith
  have hK_le_HK : (Polynomial.polyNorm K : ℝ) ≤ (Polynomial.polyNorm (H * K) : ℝ) := by
    rw [hHK_norm]; nlinarith
  have hF_pos : 0 < (Polynomial.polyNorm F : ℝ) :=
    Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hF.ne_zero)
  have hb1 : (S1.card : ℝ) * sqz⁻¹ ≤
      ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) :=
    hS1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hH_le_HK (by positivity)) hF_pos.le)
  have hb2 : (S2.card : ℝ) * sqz⁻¹ ≤
      ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) :=
    hS2_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK_le_HK (by positivity)) hF_pos.le)
  have hb3 : (S3.card : ℝ) * sqz⁻¹ ≤
      ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) := by
    have h1 : sqz * (Polynomial.polyNorm H : ℝ) ≤
        ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) := by
      have hz1 : (1 : ℝ) ≤ (z : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) z]
      calc sqz * (Polynomial.polyNorm H : ℝ)
        _ = 1 * sqz * (Polynomial.polyNorm H : ℝ) := by ring
        _ ≤ ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm H : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz1 hsqz_pos.le)
                (Nat.cast_nonneg _)
        _ ≤ ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) :=
              mul_le_mul_of_nonneg_left hH_le_HK (by positivity)
    exact hS3_le.trans (div_le_div_of_nonneg_right h1 hF_pos.le)
  have hcard_cast : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by
    exact_mod_cast hcard_split
  calc (S.card : ℝ) * sqz⁻¹
    _ ≤ ((S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ)) * sqz⁻¹ :=
          mul_le_mul_of_nonneg_right hcard_cast (inv_nonneg.mpr hsqz_pos.le)
    _ = (S1.card : ℝ) * sqz⁻¹ + (S2.card : ℝ) * sqz⁻¹ + (S3.card : ℝ) * sqz⁻¹ := by ring
    _ ≤ ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) +
          ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) +
          ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) :=
          add_le_add (add_le_add hb1 hb2) hb3
    _ = 3 * ((z : ℝ) + 1) * sqz * (Polynomial.polyNorm (H * K) : ℝ) /
          (Polynomial.polyNorm F : ℝ) := by ring

/-- Cumulative range-sum bound on `offDiagSumTwisted`: for monic `F, H, K : Fq[X]`, any `R : Fq[X]`,
any nonzero scalar `c ≠ 0`, and any `M : ℕ`,
`∑ z ∈ Finset.range M, offDiagSumTwisted F H K R c z ≤ 11 * M * q^(M / 2) * |H * K| / |F|`. -/
theorem sum_range_offDiagSumTwisted_le {F H K R : Fq[X]} (hF : F.Monic) (hH : H.Monic)
    (hK : K.Monic) {c : Fq} (hc : c ≠ 0) (M : ℕ) :
    ∑ z ∈ Finset.range M, offDiagSumTwisted F H K R c z ≤
      11 * (M : ℝ) * (Nat.card Fq : ℝ) ^ ((M : ℝ) / 2) *
        (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · let q : ℝ := Nat.card Fq
    have hq2 : 2 ≤ q := by
      dsimp only [q]; exact_mod_cast (show 2 ≤ Nat.card Fq from Finite.one_lt_card)
    have hq_pos : 0 < q := by linarith
    let sqq : ℝ := q ^ ((1 : ℝ) / 2)
    have hsqq_sq : sqq ^ 2 = q := by
      dsimp only [sqq]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
    have hsqq_pos : 0 < sqq := Real.rpow_pos_of_pos hq_pos _
    have hsqq_75 : (7 / 5 : ℝ) ≤ sqq := by nlinarith
    have hgeom : ∑ z ∈ Finset.range M, sqq ^ z ≤ (5 / 2 : ℝ) * sqq ^ M := by
      have htel : (sqq - 1) * ∑ z ∈ Finset.range M, sqq ^ z = sqq ^ M - 1 :=
        mul_geom_sum sqq M
      have hsum_nn : 0 ≤ ∑ z ∈ Finset.range M, sqq ^ z :=
        Finset.sum_nonneg fun z _ ↦ pow_nonneg hsqq_pos.le z
      have hmul : (2 / 5 : ℝ) * ∑ z ∈ Finset.range M, sqq ^ z ≤
          (sqq - 1) * ∑ z ∈ Finset.range M, sqq ^ z :=
        mul_le_mul_of_nonneg_right (by linarith) hsum_nn
      linarith
    have hF_pos : 0 < (Polynomial.polyNorm F : ℝ) :=
      Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hF.ne_zero)
    have hHK_nn : 0 ≤ (Polynomial.polyNorm (H * K) : ℝ) := Nat.cast_nonneg _
    have hterm_z : ∀ z ∈ Finset.range M,
        offDiagSumTwisted F H K R c z ≤
          (3 * (M : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ)) *
            sqq ^ z := by
      intro z hz
      have hz_lt : z < M := Finset.mem_range.mp hz
      have hz1_le : (z : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (show z + 1 ≤ M by omega)
      have hsqz_eq : q ^ ((z : ℝ) / 2) = sqq ^ z := by
        dsimp only [sqq]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        congr 1; ring
      calc offDiagSumTwisted F H K R c z
        _ ≤ 3 * ((z : ℝ) + 1) * q ^ ((z : ℝ) / 2) *
              (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) :=
              offDiagSumTwisted_le hF hH hK hc z
        _ = 3 * ((z : ℝ) + 1) * sqq ^ z *
              (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) := by rw [hsqz_eq]
        _ ≤ 3 * (M : ℝ) * sqq ^ z *
              (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hF_pos.le
              refine mul_le_mul_of_nonneg_right ?_ hHK_nn
              refine mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hsqq_pos.le z)
        _ = (3 * (M : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ)) *
              sqq ^ z := by ring
    have hsqM_eq : sqq ^ M = q ^ ((M : ℝ) / 2) := by
      dsimp only [sqq]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      congr 1; ring
    calc ∑ z ∈ Finset.range M, offDiagSumTwisted F H K R c z
      _ ≤ ∑ z ∈ Finset.range M,
            (3 * (M : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ)) *
              sqq ^ z := Finset.sum_le_sum hterm_z
      _ = (3 * (M : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ)) *
            ∑ z ∈ Finset.range M, sqq ^ z := (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * (M : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ)) *
            ((5 / 2 : ℝ) * sqq ^ M) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 11 * (M : ℝ) * sqq ^ M * (Polynomial.polyNorm (H * K) : ℝ) /
            (Polynomial.polyNorm F : ℝ) := by
            have hK_fac : 0 ≤ (M : ℝ) * sqq ^ M * (Polynomial.polyNorm (H * K) : ℝ) /
                (Polynomial.polyNorm F : ℝ) := by positivity
            have heq_r : (3 * (M : ℝ) * (Polynomial.polyNorm (H * K) : ℝ) /
                  (Polynomial.polyNorm F : ℝ)) * ((5 / 2 : ℝ) * sqq ^ M) =
                (15 / 2 : ℝ) * ((M : ℝ) * sqq ^ M * (Polynomial.polyNorm (H * K) : ℝ) /
                  (Polynomial.polyNorm F : ℝ)) := by ring
            have heq_r2 : 11 * (M : ℝ) * sqq ^ M * (Polynomial.polyNorm (H * K) : ℝ) /
                  (Polynomial.polyNorm F : ℝ) =
                11 * ((M : ℝ) * sqq ^ M * (Polynomial.polyNorm (H * K) : ℝ) /
                  (Polynomial.polyNorm F : ℝ)) := by ring
            rw [heq_r, heq_r2]
            linarith
      _ = 11 * (M : ℝ) * q ^ ((M : ℝ) / 2) * (Polynomial.polyNorm (H * K) : ℝ) /
            (Polynomial.polyNorm F : ℝ) := by rw [hsqM_eq]

/-- Identification `offDiagPairsTwo F H K R z = offDiagPairsTwisted F H K R 1 z`. -/
theorem offDiagPairsTwo_eq_twisted (F H K R : Fq[X]) (z : ℕ) :
    offDiagPairsTwo F H K R z = offDiagPairsTwisted F H K R 1 z := by
  ext ⟨A, B⟩
  simp

/-- Identification `offDiagSumTwo F H K R z = offDiagSumTwisted F H K R 1 z`. -/
theorem offDiagSumTwo_eq_twisted (F H K R : Fq[X]) (z : ℕ) :
    offDiagSumTwo F H K R z = offDiagSumTwisted F H K R 1 z := by
  rw [offDiagSumTwo_def, offDiagSumTwisted_def, offDiagPairsTwo_eq_twisted]

/-- Two-twist off-diagonal polynomial congruence bound: for monic `F, H, K : Fq[X]`, any
`R : Fq[X]`, and any `z : ℕ`,
`offDiagSumTwo F H K R z ≤ 3 * (z + 1) * q^(z / 2) * |H * K| / |F|`. -/
theorem offDiagSumTwo_le {F H K R : Fq[X]} (hF : F.Monic) (hH : H.Monic) (hK : K.Monic) (z : ℕ) :
    offDiagSumTwo F H K R z ≤
      3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
        (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) := by
  rw [offDiagSumTwo_eq_twisted]
  exact offDiagSumTwisted_le hF hH hK one_ne_zero z

/-- Cumulative range-sum bound on `offDiagSumTwo` up to `M`. -/
theorem sum_range_offDiagSumTwo_le {F H K R : Fq[X]} (hF : F.Monic) (hH : H.Monic) (hK : K.Monic)
    (M : ℕ) :
    ∑ z ∈ Finset.range M, offDiagSumTwo F H K R z ≤
      11 * (M : ℝ) * (Nat.card Fq : ℝ) ^ ((M : ℝ) / 2) *
        (Polynomial.polyNorm (H * K) : ℝ) / (Polynomial.polyNorm F : ℝ) := by
  simp_rw [offDiagSumTwo_eq_twisted]
  exact sum_range_offDiagSumTwisted_le hF hH hK one_ne_zero M

/-- Identification `offDiagPairsOne F H R z = offDiagPairsTwo F H 1 R z`. -/
theorem offDiagPairsOne_eq_two (F H R : Fq[X]) (z : ℕ) :
    offDiagPairsOne F H R z = offDiagPairsTwo F H 1 R z := by
  ext ⟨A, B⟩
  simp

/-- Identification `offDiagSumOne F H R z = offDiagSumTwo F H 1 R z`. -/
theorem offDiagSumOne_eq_two (F H R : Fq[X]) (z : ℕ) :
    offDiagSumOne F H R z = offDiagSumTwo F H 1 R z := by
  rw [offDiagSumOne_def, offDiagSumTwo_def, offDiagPairsOne_eq_two]

/-- One-twist off-diagonal polynomial congruence bound: for monic `F, H : Fq[X]`, any `R : Fq[X]`,
and any `z : ℕ`, `offDiagSumOne F H R z ≤ 3 * (z + 1) * q^(z / 2) * |H| / |F|`. -/
theorem offDiagSumOne_le {F H R : Fq[X]} (hF : F.Monic) (hH : H.Monic) (z : ℕ) :
    offDiagSumOne F H R z ≤
      3 * ((z : ℝ) + 1) * (Nat.card Fq : ℝ) ^ ((z : ℝ) / 2) *
        (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
  rw [offDiagSumOne_eq_two]
  simpa only [mul_one] using offDiagSumTwo_le hF hH monic_one z

/-- Cumulative range-sum bound on `offDiagSumOne` up to `M`. -/
theorem sum_range_offDiagSumOne_le {F H R : Fq[X]} (hF : F.Monic) (hH : H.Monic) (M : ℕ) :
    ∑ z ∈ Finset.range M, offDiagSumOne F H R z ≤
      11 * (M : ℝ) * (Nat.card Fq : ℝ) ^ ((M : ℝ) / 2) *
        (Polynomial.polyNorm H : ℝ) / (Polynomial.polyNorm F : ℝ) := by
  simp_rw [offDiagSumOne_eq_two]
  simpa only [mul_one] using sum_range_offDiagSumTwo_le hF hH monic_one M

end OffDiagonalBounds

end Papers.arxiv_2306_08493
