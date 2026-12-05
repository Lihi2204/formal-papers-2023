module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihong He, Xiaoxia Wang, "Two curious
   q-supercongruences and their extensions", arXiv:2304.00960, https://arxiv.org/abs/2304.00960,
   DOI: https://doi.org/10.1515/forum-2023-0164. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00960.Theorem3Param

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Theorem 4.2, Parametric Extensions, Theorem 1.2, and Companion `(1.5)`

Formalization of Sections 3--4 (, `(4.2)`--`(4.6)`, `(3.2)`--`(3.3)`) and Section 1
(Theorem 1.2  / `(1.7)` and  / `(1.5)`) of He and Wang
(`arXiv:2304.00960`), *Two curious $q$-supercongruences and their extensions*.

## Main declarations

* `Papers.arxiv_2304_00960.symmLHS_one`, `symmRHS_one`, `symmRHS_odd_odd`: $a = 1$
  specializations and the closed form $C_q(d, n, r)$ for `Odd d ∧ Odd r`.
* `Papers.arxiv_2304_00960.paramQModEq_of_symmSet`, `qModEq_of_symmSet`: symmetric-set
  `RatFunc.QModEq` specializations.
* `Papers.arxiv_2304_00960.param_two_a`, `param_two_b`, `param_C_q_ge_four`,
  `param_C_q_sub_two`, `param_thm1_gt3`, `param_thm1_three`: parametric congruences modulo
  $(1 - a q^n)(a - q^n)$.
* `Papers.arxiv_2304_00960.theorem_three`, `theorem_one`, `eq_similar_to`: Theorem 4.2,
  Theorem 1.2, and the even-$d$ companion congruence `(1.5)`.

## Source correspondence

* `main.tex`:
  - `(1.5)` (`\eqref{similar to}`, `main.tex:130-135`): `eq_similar_to`.
  - Theorem 1.2 (, `(1.7)`/`\eqref{eq:conjecture 5.3}`, `main.tex:150-157`):
    `theorem_one`.
  - Parametric forms `(3.2)` (`\eqref{eq:d>3 parametric conjecture 5.3}`, `main.tex:346-352`)
    and `(3.3)` (`\eqref{eq:parametric d=3}`, `main.tex:369-371`): `param_thm1_gt3`,
    `param_thm1_three`.
  - Theorem 4.2 (, `(4.2)`, `main.tex:396-403`): `theorem_three`.
  - Parametric extensions `(4.3)`--`(4.6)` and $C_q(d, n, r)$ (`main.tex:412-438`):
    `param_two_a`, `param_two_b`, `param_C_q_ge_four`, `param_C_q_sub_two`, `symmRHS_odd_odd`.

## Formalization notes

* Proof of Theorem 1.2 (`main.tex:355`, `375`): `main.tex:355` writes $(n + r)/d$ with a stray
  symbol $r$ in place of $1$ (`r = 1`), and `main.tex:375` takes $N = (2n - 1)/3$ rather than
  $n - 1 - (n + 1)/3$ in Karlsson--Minton `(3.1)`; `param_thm1_gt3` uses $r = 1$ and
  `param_thm1_three` cancels the extra termination factor cleanly (see `README.md`
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_00960

open PaperLib

/-! ### Specializations at $a = 1$ and $C_q(d, n, r)$ Closed Form -/

section Specializations

/-- Specialization of `symmLHS` at $a = 1$. -/
theorem symmLHS_one {K : Type*} [Field K] (q : K) (d r n : ℕ) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range d) (hS_card : S.card = r + 1) (hdr : r < d) :
    symmLHS q 1 d r n S =
      ∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer (q ^ (d + r)) (q ^ d) k ^ (d - r - 1) *
          TauCeti.qPochhammer (q ^ r) (q ^ d) k ^ (r + 1) * (q ^ d) ^ k) /
          TauCeti.qPochhammer (q ^ d) (q ^ d) k ^ d := by
  simp only [symmLHS_def, symmTerm_def, one_zpow, one_mul, zpow_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hf : (Finset.range d).filter (· ∈ S) = S := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_range.mp (hS_sub h), h⟩⟩
  have hcard : ((Finset.range d).filter (· ∉ S)).card = d - r - 1 := by
    rw [Finset.filter_not, hf, Finset.card_sdiff_of_subset hS_sub, Finset.card_range, hS_card]
    omega
  have heq1 : (∏ j ∈ Finset.range d with j ∈ S,
        TauCeti.qPochhammer (q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ))) (q ^ d) k) =
      TauCeti.qPochhammer (q ^ r) (q ^ d) k ^ (r + 1) := by
    rw [hf, ← hS_card, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ by simp only [hj, ↓reduceIte, zpow_natCast]
  have heq2 : (∏ j ∈ Finset.range d with j ∉ S,
        TauCeti.qPochhammer (q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ))) (q ^ d) k) =
      TauCeti.qPochhammer (q ^ (d + r)) (q ^ d) k ^ (d - r - 1) := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ by
      simp only [(Finset.mem_filter.mp hj).2, ↓reduceIte]; norm_cast
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range d) (· ∈ S), heq1, heq2,
    Finset.prod_const, Nat.card_Icc, show d - 1 + 1 - 1 = d - 1 by omega, ← pow_succ',
    Nat.sub_add_cancel (by omega), mul_comm (TauCeti.qPochhammer (q ^ r) (q ^ d) k ^ (r + 1))]

/-- Specialization of `symmRHS` at $a = 1$. -/
theorem symmRHS_one {K : Type*} [Field K] (q : K) (d r n : ℕ) {S : Finset ℕ}
    (hS_card : S.card = r + 1) :
    symmRHS q 1 d r n S =
      (1 - q ^ r) ^ (r + 1) *
        TauCeti.qPochhammer (q ^ d) (q ^ d) (n - 1 - (n + r) / d) *
        q ^ (expA d n r - r) /
        ((-1 : K) ^ (n - 1 - (n + r) / d) *
          TauCeti.qPochhammer (q ^ d) (q ^ d) ((n + r) / d) ^ (d - 1)) := by
  simp only [symmRHS_def, one_zpow, one_mul, zpow_natCast, Finset.prod_const, hS_card,
    Nat.card_Icc, show d - 1 + 1 - 1 = d - 1 by omega]

private lemma odd_odd_S_props {d r : ℕ} (hr : 1 ≤ r) (hdr : r < d)
    (hd_odd : Odd d) (hr_odd : Odd r) :
    let S := (Finset.Icc ((d - r - 2) / 2) ((d + r) / 2)).erase ((d - 1) / 2)
    S ⊆ Finset.range d ∧ S.card = r + 1 ∧
      (∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) := by
  obtain ⟨u, hu⟩ := hd_odd; obtain ⟨v, hv⟩ := hr_odd; intro S
  have hmem : (d - 1) / 2 ∈ Finset.Icc ((d - r - 2) / 2) ((d + r) / 2) :=
    Finset.mem_Icc.mpr (by omega)
  exact ⟨fun j hj ↦ Finset.mem_range.mpr (by
      have := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hj); omega),
    by dsimp only [S]; have hc := Finset.card_erase_add_one hmem; rw [Nat.card_Icc] at hc; omega,
    fun j hj ↦ by
      simp only [S, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc] at hj ⊢; omega⟩

private lemma even_sub_sub_div {d r n : ℕ} (hd : Odd d) (hr : Odd r)
    (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) : Even (n - 1 - (n + r) / d) := by
  have hdvd : d ∣ n + r := Int.natCast_dvd_natCast.mp
    (by simpa [sub_neg_eq_add] using hmod.symm.dvd)
  have hmul := Nat.mul_div_cancel' hdvd
  obtain ⟨u, rfl⟩ := hd; obtain ⟨v, rfl⟩ := hr
  set m := (n + (2 * v + 1)) / (2 * u + 1)
  have hm_par : (n + (2 * v + 1)) % 2 = m % 2 := by
    rw [← hmul, Nat.mul_mod, show (2 * u + 1) % 2 = 1 by omega, one_mul, Nat.mod_mod]
  rw [Nat.even_iff]; omega

/-- Closed form $C_q(d, n, r)$ for `symmRHS` when `Odd d ∧ Odd r`. -/
theorem symmRHS_odd_odd {K : Type*} [Field K] (q a : K) {d r n : ℕ} (hr : 1 ≤ r)
    (hdr : r < d) (hd : Odd d) (hr_odd : Odd r) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    let S := (Finset.Icc ((d - r - 2) / 2) ((d + r) / 2)).erase ((d - 1) / 2)
    symmRHS q a d r n S =
      ((∏ k ∈ Finset.Icc 1 ((r + 1) / 2),
          (1 - a ^ (2 * (k : ℤ)) * q ^ (r : ℤ)) * (1 - a ^ (-2 * (k : ℤ)) * q ^ (r : ℤ))) *
        TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) (n - 1 - (n + r) / d) *
        q ^ (expA d n r - r)) /
        ∏ j ∈ Finset.Icc 1 (d - 1),
          TauCeti.qPochhammer (a ^ ((d : ℤ) - 2 * (j : ℤ)) * q ^ (d : ℤ))
            (q ^ (d : ℤ)) ((n + r) / d) := by
  obtain ⟨u, rfl⟩ := hd; obtain ⟨v, rfl⟩ := hr_odd; intro S
  have hS_eq : S = Finset.Icc (u - (v + 1)) (u - 1) ∪ Finset.Icc (u + 1) (u + (v + 1)) := by
    ext j; simp only [S, Finset.mem_erase, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc (u - (v + 1)) (u - 1)) (Finset.Icc (u + 1) (u + (v + 1))) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hL : (∏ j ∈ Finset.Icc (u - (v + 1)) (u - 1),
        (1 - a ^ (((2 * u + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) * q ^ ((2 * v + 1 : ℕ) : ℤ))) =
      ∏ k ∈ Finset.Icc 1 (v + 1), (1 - a ^ (2 * (k : ℤ)) * q ^ ((2 * v + 1 : ℕ) : ℤ)) :=
    Finset.prod_bij (fun j _ ↦ u - j) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨u - k, by rw [Finset.mem_Icc] at hk ⊢; omega, by
        rw [Finset.mem_Icc] at hk; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; congr 3
        rw [show ((u - j : ℕ) : ℤ) = (u : ℤ) - (j : ℤ) by omega]; push_cast; ring)
  have hR : (∏ j ∈ Finset.Icc (u + 1) (u + (v + 1)),
        (1 - a ^ (((2 * u + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) * q ^ ((2 * v + 1 : ℕ) : ℤ))) =
      ∏ k ∈ Finset.Icc 1 (v + 1), (1 - a ^ (-2 * (k : ℤ)) * q ^ ((2 * v + 1 : ℕ) : ℤ)) :=
    Finset.prod_bij (fun j _ ↦ j - u) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨u + k, by rw [Finset.mem_Icc] at hk ⊢; omega, by
        rw [Finset.mem_Icc] at hk; omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; congr 3
        rw [show ((j - u : ℕ) : ℤ) = (j : ℤ) - (u : ℤ) by omega]; push_cast; ring)
  have hev : (-1 : K) ^ (n - 1 - (n + (2 * v + 1)) / (2 * u + 1)) = 1 :=
    (even_sub_sub_div ⟨u, rfl⟩ ⟨v, rfl⟩ hmod).neg_one_pow
  rw [symmRHS_def, hev, one_mul, hS_eq, Finset.prod_union hdisj, hL, hR,
    ← Finset.prod_mul_distrib, show (2 * v + 1 + 1) / 2 = v + 1 by omega]

end Specializations

/-! ### Symmetric-Set Parametric and Specialization Bridge -/

section ParametricBridge

private lemma eval₂_prod {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (s : Finset ι) (g : ι → Polynomial R) :
    (∏ i ∈ s, g i).eval₂ f x = ∏ i ∈ s, (g i).eval₂ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Polynomial.eval₂_mul, ih]

private noncomputable def qPochPolyPair (c : RatFunc ℚ) (s : ℤ) (Q : RatFunc ℚ) (k : ℕ) :
    Polynomial (RatFunc ℚ) × Polynomial (RatFunc ℚ) :=
  if 0 ≤ s then
    (∏ j ∈ Finset.range k, (1 - Polynomial.C (c * Q ^ j) * Polynomial.X ^ s.natAbs), 1)
  else
    (∏ j ∈ Finset.range k, (Polynomial.X ^ s.natAbs - Polynomial.C (c * Q ^ j)),
      Polynomial.X ^ (s.natAbs * k))

private lemma qPochPolyPair_eval₂_div {L : Type*} [Field L] (f : RatFunc ℚ →+* L)
    (c : RatFunc ℚ) (s : ℤ) (Q : RatFunc ℚ) (k : ℕ) {x : L} (hx : x ≠ 0) :
    (qPochPolyPair c s Q k).1.eval₂ f x / (qPochPolyPair c s Q k).2.eval₂ f x =
      TauCeti.qPochhammer (x ^ s * f c) (f Q) k := by
  rw [TauCeti.qPochhammer_def]
  by_cases hs : 0 ≤ s <;> simp only [qPochPolyPair, hs, ↓reduceIte, Polynomial.eval₂_one,
    div_one, eval₂_prod, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X, map_mul, map_pow]
  · have hxs : x ^ s = x ^ s.natAbs := by rw [← zpow_natCast, Int.natAbs_of_nonneg hs]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hxs]; ring
  · have hxs : x ^ s = (x ^ s.natAbs)⁻¹ := by
      rw [← zpow_natCast x s.natAbs, ← zpow_neg, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hs),
        neg_neg]
    rw [show x ^ (s.natAbs * k) = ∏ _j ∈ Finset.range k, x ^ s.natAbs by
      rw [Finset.prod_const, Finset.card_range, ← pow_mul], ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [hxs]; field_simp [pow_ne_zero s.natAbs hx]

private lemma eval₂_C_X_eq_algebraMap (p : Polynomial (RatFunc ℚ)) :
    p.eval₂ RatFunc.C (RatFunc.X : RatFunc (RatFunc ℚ)) =
      algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]

private lemma qPochPolyPair_coeffDenomCoprime {P : Polynomial ℚ} {c Q : RatFunc ℚ}
    (hc : IsCoprime P c.denom) (hQ : IsCoprime P Q.denom) (s : ℤ) (k : ℕ) :
    CoeffDenomCoprime P (qPochPolyPair c s Q k).1 ∧
      CoeffDenomCoprime P (qPochPolyPair c s Q k).2 := by
  have hmul : ∀ j : ℕ, IsCoprime P (c * Q ^ j).denom := fun j ↦
    (RatFunc.isQLocalAt_iff_isCoprime_denom.mp
      ((RatFunc.isQLocalAt_iff_isCoprime_denom.mpr hc.symm).mul
        ((RatFunc.isQLocalAt_iff_isCoprime_denom.mpr hQ.symm).pow j))).symm
  by_cases hs : 0 ≤ s <;> simp only [qPochPolyPair, hs, ↓reduceIte]
  · exact ⟨coeffDenomCoprime_prod _ _ fun j _ ↦ (coeffDenomCoprime_one P).sub
      ((coeffDenomCoprime_C (hmul j)).mul (coeffDenomCoprime_X_pow P _)),
      coeffDenomCoprime_one P⟩
  · exact ⟨coeffDenomCoprime_prod _ _ fun j _ ↦ (coeffDenomCoprime_X_pow P _).sub
      (coeffDenomCoprime_C (hmul j)), coeffDenomCoprime_X_pow P _⟩

private lemma qPochPolyPair_snd_eval_one (c : RatFunc ℚ) (s : ℤ) (Q : RatFunc ℚ) (k : ℕ) :
    (qPochPolyPair c s Q k).2.eval 1 = 1 := by by_cases hs : 0 ≤ s <;> simp [qPochPolyPair, hs]

private lemma neg_one_pow_num_denom_coprime (P : Polynomial ℚ) (k : ℕ) :
    IsCoprime P ((-1 : RatFunc ℚ) ^ k).num ∧ IsCoprime P ((-1 : RatFunc ℚ) ^ k).denom := by
  rcases Nat.even_or_odd k with hev | hodd
  · rw [hev.neg_one_pow, RatFunc.num_one, RatFunc.denom_one]
    exact ⟨isCoprime_one_right, isCoprime_one_right⟩
  · rw [hodd.neg_one_pow]
    exact isCoprime_num_denom_div one_ne_zero isCoprime_one_right.neg_right
      isCoprime_one_right (by simp)

private noncomputable def symmFracNum (d r n : ℕ) (S : Finset ℕ) :
    Option (Fin n) → Polynomial (RatFunc ℚ)
  | some i => let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (d : ℤ)
    (∏ j ∈ Finset.range d, (qPochPolyPair (q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ)))
        ((d : ℤ) - 1 - 2 * (j : ℤ)) Q i.1).1) *
      (∏ j ∈ Finset.Icc 1 (d - 1), (qPochPolyPair Q ((d : ℤ) - 2 * (j : ℤ)) Q i.1).2) *
      Polynomial.C (Q ^ i.1)
  | none => let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (d : ℤ)
    (-(∏ j ∈ S, (qPochPolyPair (q ^ (r : ℤ)) ((d : ℤ) - 1 - 2 * (j : ℤ)) Q 1).1)) *
      (∏ j ∈ Finset.Icc 1 (d - 1),
        (qPochPolyPair Q ((d : ℤ) - 2 * (j : ℤ)) Q ((n + r) / d)).2) *
      Polynomial.C (TauCeti.qPochhammer Q Q (n - 1 - (n + r) / d) * q ^ (expA d n r - r))

private noncomputable def symmFracDen (d r n : ℕ) (S : Finset ℕ) :
    Option (Fin n) → Polynomial (RatFunc ℚ)
  | some i => let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (d : ℤ)
    (∏ j ∈ Finset.range d, (qPochPolyPair (q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ)))
        ((d : ℤ) - 1 - 2 * (j : ℤ)) Q i.1).2) *
      (∏ j ∈ Finset.Icc 1 (d - 1), (qPochPolyPair Q ((d : ℤ) - 2 * (j : ℤ)) Q i.1).1) *
      Polynomial.C (TauCeti.qPochhammer Q Q i.1)
  | none => let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (d : ℤ)
    (∏ j ∈ S, (qPochPolyPair (q ^ (r : ℤ)) ((d : ℤ) - 1 - 2 * (j : ℤ)) Q 1).2) *
      (∏ j ∈ Finset.Icc 1 (d - 1),
        (qPochPolyPair Q ((d : ℤ) - 2 * (j : ℤ)) Q ((n + r) / d)).1) *
      Polynomial.C ((-1 : RatFunc ℚ) ^ (n - 1 - (n + r) / d))

private lemma symmFrac_eval₂_div {L : Type*} [Field L] (f : RatFunc ℚ →+* L)
    (d r n : ℕ) (S : Finset ℕ) {a : L} (ha : a ≠ 0) :
    (∑ x : Option (Fin n),
        (symmFracNum d r n S x).eval₂ f a / (symmFracDen d r n S x).eval₂ f a) =
      symmLHS (f (RatFunc.X : RatFunc ℚ)) a d r n S -
        symmRHS (f (RatFunc.X : RatFunc ℚ)) a d r n S := by
  have hmap : ∀ c Q k, f (TauCeti.qPochhammer c Q k) = TauCeti.qPochhammer (f c) (f Q) k :=
    fun _ _ _ ↦ by
      simp only [TauCeti.qPochhammer_def, map_prod, map_sub, map_one, map_mul, map_pow]
  have hdiv : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : L,
      (a₁ * a₂ * a₃) / (b₁ * b₂ * b₃) = (a₁ / b₁) * (b₂ / a₂)⁻¹ * (a₃ / b₃) :=
    fun _ _ _ _ _ _ ↦ by rw [inv_div]; ring
  have hsome : ∀ i : Fin n, (symmFracNum d r n S (some i)).eval₂ f a /
      (symmFracDen d r n S (some i)).eval₂ f a = symmTerm (f RatFunc.X) a d r S i.1 := fun i ↦ by
    simp only [symmFracNum, symmFracDen, symmTerm_def, Polynomial.eval₂_mul, eval₂_prod,
      Polynomial.eval₂_C]
    rw [hdiv, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    simp_rw [qPochPolyPair_eval₂_div f _ _ _ _ ha, hmap, map_pow, map_zpow₀]; ring
  have hnone : (symmFracNum d r n S none).eval₂ f a / (symmFracDen d r n S none).eval₂ f a =
      -symmRHS (f RatFunc.X) a d r n S := by
    simp only [symmFracNum, symmFracDen, symmRHS_def, Polynomial.eval₂_mul, Polynomial.eval₂_neg,
      eval₂_prod, Polynomial.eval₂_C]
    rw [neg_mul, neg_mul, neg_div, hdiv, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
    simp_rw [qPochPolyPair_eval₂_div f _ _ _ _ ha, TauCeti.qPochhammer_one,
      map_mul, hmap, map_pow, map_neg, map_one, map_zpow₀]; ring
  rw [Fintype.sum_option, hnone, Finset.sum_congr rfl fun i _ ↦ hsome i, symmLHS_def,
    ← Fin.sum_univ_eq_sum_range (symmTerm (f RatFunc.X) a d r S) n]; ring

private lemma symmFrac_coeffDenomCoprime {d r n : ℕ} (hr : 1 ≤ r) (hdr : r < d)
    (hcop : d.Coprime r) (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (S : Finset ℕ)
    (x : Option (Fin n)) :
    CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) (symmFracNum d r n S x) ∧
      CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) (symmFracDen d r n S x) := by
  set P := Polynomial.cyclotomic n ℚ; set q : RatFunc ℚ := RatFunc.X
  obtain ⟨hmul, _, _, hm_lt⟩ := modeq_nat_mul hr hdr hn hmod
  have hcop_n : d.Coprime n := coprime_add_eq_mul_right hcop hmul
  have hQ := (isCoprime_cyclotomic_X_zpow n d).2
  have hQr := (isCoprime_cyclotomic_X_zpow n (r : ℤ)).2
  have hq_if : ∀ j : ℕ, IsCoprime P (q ^ (if j ∈ S then (r : ℤ) else (d + r : ℤ))).denom :=
    fun j ↦ by split_ifs <;> exact (isCoprime_cyclotomic_X_zpow n _).2
  have hp : ∀ {t : Finset ℕ} {c : ℕ → RatFunc ℚ} {e : ℕ → ℤ} {k : ℕ},
      (∀ j ∈ t, IsCoprime P (c j).denom) →
      CoeffDenomCoprime P (∏ j ∈ t, (qPochPolyPair (c j) (e j) (q ^ (d : ℤ)) k).1) ∧
      CoeffDenomCoprime P (∏ j ∈ t, (qPochPolyPair (c j) (e j) (q ^ (d : ℤ)) k).2) := fun hc ↦
    ⟨coeffDenomCoprime_prod _ _ fun j hj ↦ (qPochPolyPair_coeffDenomCoprime (hc j hj) hQ _ _).1,
     coeffDenomCoprime_prod _ _ fun j hj ↦ (qPochPolyPair_coeffDenomCoprime (hc j hj) hQ _ _).2⟩
  cases x with
  | some i =>
    have hQi : IsCoprime P ((q ^ (d : ℤ)) ^ i.1).denom := by
      rw [← zpow_natCast (q ^ (d : ℤ)) i.1, ← zpow_mul q]
      exact (isCoprime_cyclotomic_X_zpow n _).2
    exact ⟨((hp fun j _ ↦ hq_if j).1.mul (hp fun _ _ ↦ hQ).2).mul (coeffDenomCoprime_C hQi),
      ((hp fun j _ ↦ hq_if j).2.mul (hp fun _ _ ↦ hQ).1).mul
        (coeffDenomCoprime_C (isCoprime_cyclotomic_qPochhammer_base hcop_n i.2).2)⟩
  | none =>
    have hCnum : IsCoprime P (TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ))
        (n - 1 - (n + r) / d) * q ^ (expA d n r - r)).denom :=
      ((isCoprime_cyclotomic_qPochhammer_base hcop_n (by omega)).2.mul_right
        (isCoprime_cyclotomic_X_zpow n _).2).of_isCoprime_of_dvd_right
        (RatFunc.denom_mul_dvd _ _)
    exact ⟨(((hp fun _ _ ↦ hQr).1.neg).mul (hp fun _ _ ↦ hQ).2).mul (coeffDenomCoprime_C hCnum),
      ((hp fun _ _ ↦ hQr).2.mul (hp fun _ _ ↦ hQ).1).mul
        (coeffDenomCoprime_C (neg_one_pow_num_denom_coprime P _).2)⟩

private lemma symmFracDen_eval_zpow_nz {d r n : ℕ} (hr : 1 ≤ r) (hdr : r < d)
    (hcop : d.Coprime r) (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (S : Finset ℕ)
    {z : ℤ} (hz : z = n ∨ z = -(n : ℤ)) (x : Option (Fin n)) :
    (symmFracDen d r n S x).eval ((RatFunc.X : RatFunc ℚ) ^ z) ≠ 0 := by
  set q : RatFunc ℚ := RatFunc.X; set Q : RatFunc ℚ := q ^ (d : ℤ); set a := q ^ z
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero; have ha : a ≠ 0 := zpow_ne_zero z hq0
  obtain ⟨hmul, _, hmn1, _⟩ := modeq_nat_mul hr hdr hn hmod
  have hcop_n : d.Coprime n := coprime_add_eq_mul_right hcop hmul
  have hsnd : ∀ c s k, (qPochPolyPair c s Q k).2.eval a ≠ 0 := fun _ s _ ↦ by
    by_cases hs : 0 ≤ s <;> simp [qPochPolyPair, hs, pow_ne_zero _ ha]
  have hQ_nz : ∀ k ≤ n - 1, ∀ j : ℕ,
      (qPochPolyPair Q ((d : ℤ) - 2 * (j : ℤ)) Q k).1.eval a ≠ 0 := fun k hk j h0 ↦ by
    have hev := qPochPolyPair_eval₂_div (RingHom.id (RatFunc ℚ)) Q ((d : ℤ) - 2 * (j : ℤ)) Q k ha
    simp only [Polynomial.eval₂_id, RingHom.id_apply, h0, zero_div] at hev
    obtain ⟨s, hs⟩ : ∃ s : ℤ, a ^ ((d : ℤ) - 2 * (j : ℤ)) * Q = q ^ ((d : ℤ) - s * (n : ℤ)) := by
      rcases hz with rfl | rfl <;>
        [refine ⟨-((d : ℤ) - 2 * (j : ℤ)), ?_⟩; refine ⟨(d : ℤ) - 2 * (j : ℤ), ?_⟩] <;>
        · dsimp only [Q]; rw [← zpow_mul, ← zpow_add₀ hq0]; congr 1; ring
    exact km_denom_ne_zero hcop_n hk s (hs ▸ hev.symm)
  cases x with
  | some i =>
    simp only [symmFracDen, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hsnd _ _ _)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ_nz i.1 (by omega) j))
      (km_q_denom_ne_zero (by omega) i.1)
  | none =>
    simp only [symmFracDen, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hsnd _ _ _)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ_nz ((n + r) / d) hmn1 j))
      (pow_ne_zero _ (by norm_num))

private lemma symmFracDen_eval_one_cop_nz {d r n : ℕ} (hr : 1 ≤ r) (hdr : r < d)
    (hcop : d.Coprime r) (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (S : Finset ℕ)
    (x : Option (Fin n)) :
    (IsCoprime (Polynomial.cyclotomic n ℚ) ((symmFracDen d r n S x).eval 1).num ∧
        IsCoprime (Polynomial.cyclotomic n ℚ) ((symmFracDen d r n S x).eval 1).denom) ∧
      (symmFracDen d r n S x).eval 1 ≠ 0 := by
  set P := Polynomial.cyclotomic n ℚ; set Q : RatFunc ℚ := RatFunc.X ^ (d : ℤ)
  obtain ⟨hmul, _, _, hm_lt⟩ := modeq_nat_mul hr hdr hn hmod
  have hcop_n : d.Coprime n := coprime_add_eq_mul_right hcop hmul
  have hpair_one : ∀ k j : ℕ, (qPochPolyPair (RatFunc.X ^ (d : ℤ)) ((d : ℤ) - 2 * (j : ℤ))
      (RatFunc.X ^ (d : ℤ)) k).1.eval 1 = TauCeti.qPochhammer Q Q k := fun k j ↦ by
    have hev := qPochPolyPair_eval₂_div (RingHom.id (RatFunc ℚ)) (RatFunc.X ^ (d : ℤ))
      ((d : ℤ) - 2 * (j : ℤ)) (RatFunc.X ^ (d : ℤ)) k one_ne_zero
    simpa only [Polynomial.eval₂_id, RingHom.id_apply, qPochPolyPair_snd_eval_one, div_one,
      one_zpow, one_mul] using hev
  have hbase : ∀ k < n,
      (IsCoprime P (∏ _j ∈ Finset.Icc 1 (d - 1), TauCeti.qPochhammer Q Q k).num ∧
        IsCoprime P (∏ _j ∈ Finset.Icc 1 (d - 1), TauCeti.qPochhammer Q Q k).denom) ∧
      (∏ _j ∈ Finset.Icc 1 (d - 1), TauCeti.qPochhammer Q Q k) ≠ 0 := fun k hk ↦
    ⟨isCoprime_num_denom_prod _ _ fun _ _ ↦ isCoprime_cyclotomic_qPochhammer_base hcop_n hk,
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ km_q_denom_ne_zero (by omega : 0 < d) k⟩
  cases x <;> simp only [symmFracDen, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_C, qPochPolyPair_snd_eval_one, Finset.prod_const_one, one_mul, hpair_one]
  · have hb := hbase ((n + r) / d) hm_lt
    have hs := neg_one_pow_num_denom_coprime P (n - 1 - (n + r) / d)
    exact ⟨isCoprime_num_denom_mul hb.1.1 hb.1.2 hs.1 hs.2,
      mul_ne_zero hb.2 (pow_ne_zero _ (by norm_num))⟩
  · rename_i i
    have hb := hbase i.1 i.2; have hcb := isCoprime_cyclotomic_qPochhammer_base hcop_n i.2
    exact ⟨isCoprime_num_denom_mul hb.1.1 hb.1.2 hcb.1 hcb.2,
      mul_ne_zero hb.2 (km_q_denom_ne_zero (by omega : 0 < d) i.1)⟩

private lemma symmFrac_eval_zpow (d r n : ℕ) (S : Finset ℕ) (z : ℤ) :
    (∑ x : Option (Fin n),
        (symmFracNum d r n S x).eval ((RatFunc.X : RatFunc ℚ) ^ z) /
          (symmFracDen d r n S x).eval ((RatFunc.X : RatFunc ℚ) ^ z)) =
      symmLHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ z) d r n S -
        symmRHS (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ z) d r n S := by
  simpa only [Polynomial.eval₂_id, RingHom.id_apply] using
    symmFrac_eval₂_div (RingHom.id (RatFunc ℚ)) d r n S (zpow_ne_zero z RatFunc.X_ne_zero)

/-- Parametric congruence modulo `(1 - a q^n)(a - q^n)` for any symmetric set `S ⊆ range d` of
size `r + 1`. -/
theorem paramQModEq_of_symmSet {d r n : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r)
    (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range d) (hS_card : S.card = r + 1)
    (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (symmLHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ)) d r n S)
      (symmRHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ))
        d r n S) := by
  have hev := eval_qPow_of_symmSet hr hdr hcop hn hmod hS_sub hS_card hS_symm
  have hmod_res := paramQModEq_of_sum_frac_roots (by omega : 1 ≤ n) Finset.univ
    (symmFracNum d r n S) (symmFracDen d r n S)
    (fun x _ ↦ symmFracDen_eval_zpow_nz hr hdr hcop hn hmod S (Or.inl rfl) x)
    (fun x _ ↦ symmFracDen_eval_zpow_nz hr hdr hcop hn hmod S (Or.inr rfl) x)
    (by rw [symmFrac_eval_zpow, hev.1, sub_self]) (by rw [symmFrac_eval_zpow, hev.2, sub_self])
  have halg := symmFrac_eval₂_div RatFunc.C d r n S
    (RatFunc.X_ne_zero : (RatFunc.X : RatFunc (RatFunc ℚ)) ≠ 0)
  simp_rw [eval₂_C_X_eq_algebraMap] at halg
  rw [RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num]
  rwa [halg, RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num, sub_zero] at hmod_res

/-- Congruence modulo `Φ_n(q)^2` at $a = 1$ for any symmetric set `S ⊆ range d` of size
`r + 1`. -/
theorem qModEq_of_symmSet {d r n : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r)
    (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) {S : Finset ℕ}
    (hS_sub : S ⊆ Finset.range d) (hS_card : S.card = r + 1)
    (hS_symm : ∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (symmLHS (RatFunc.X : RatFunc ℚ) 1 d r n S)
      (symmRHS (RatFunc.X : RatFunc ℚ) 1 d r n S) := by
  have hev := eval_qPow_of_symmSet hr hdr hcop hn hmod hS_sub hS_card hS_symm
  have hq := qModEq_cyclotomic_sq_of_sum_frac_roots (by omega : 1 ≤ n) Finset.univ
    (symmFracNum d r n S) (symmFracDen d r n S)
    (fun x _ ↦ (symmFrac_coeffDenomCoprime hr hdr hcop hn hmod S x).1)
    (fun x _ ↦ (symmFrac_coeffDenomCoprime hr hdr hcop hn hmod S x).2)
    (fun x _ ↦ symmFracDen_eval_zpow_nz hr hdr hcop hn hmod S (Or.inl rfl) x)
    (fun x _ ↦ symmFracDen_eval_zpow_nz hr hdr hcop hn hmod S (Or.inr rfl) x)
    (fun x _ ↦ (symmFracDen_eval_one_cop_nz hr hdr hcop hn hmod S x).1)
    (fun x _ ↦ (symmFracDen_eval_one_cop_nz hr hdr hcop hn hmod S x).2)
    (by rw [symmFrac_eval_zpow, hev.1, sub_self]) (by rw [symmFrac_eval_zpow, hev.2, sub_self])
  rw [RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num]
  rwa [show (∑ x : Option (Fin n), (symmFracNum d r n S x).eval 1 /
      (symmFracDen d r n S x).eval 1) = symmLHS (RatFunc.X : RatFunc ℚ) 1 d r n S -
      symmRHS (RatFunc.X : RatFunc ℚ) 1 d r n S by
    simpa only [zpow_zero] using symmFrac_eval_zpow d r n S 0,
    RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num, sub_zero] at hq

end ParametricBridge

/-! ### Four Parametric Extensions `(4.3)`--`(4.6)` and `(3.2)`--`(3.3)` -/

section ParametricCongruences

private lemma two_a_S_props {d r : ℕ} (hr : 1 ≤ r) (hdr3 : 3 ≤ d - r) (hodd : Odd (d + r)) :
    let S := Finset.Icc ((d - r - 1) / 2) ((d + r - 1) / 2)
    S ⊆ Finset.range d ∧ S.card = r + 1 ∧
      (∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) := by
  obtain ⟨t, ht⟩ := hodd; intro S
  exact ⟨fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega,
    by dsimp only [S]; rw [Nat.card_Icc]; omega,
    fun j hj ↦ by simp only [S, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega⟩

private lemma gt_one_of_modeq_neg_one {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) : 1 < n := by
  refine lt_of_le_of_ne hn fun h1 ↦ ?_; subst h1
  have hdvd : d ∣ 2 := Int.natCast_dvd_natCast.mp (by simpa [sub_neg_eq_add] using hmod.symm.dvd)
  have := Nat.le_of_dvd (by decide) hdvd; omega

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ for
`Odd (d + r)` and `3 ≤ d - r`, where `S = Finset.Icc ((d - r - 1) / 2) ((d + r - 1) / 2)`. -/
theorem param_two_a {d r n : ℕ} (hr : 1 ≤ r) (hdr3 : 3 ≤ d - r) (hcop : d.Coprime r)
    (hodd : Odd (d + r)) (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    let S := Finset.Icc ((d - r - 1) / 2) ((d + r - 1) / 2)
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (symmLHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ)) d r n S)
      (symmRHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ))
        d r n S) := by
  obtain ⟨hsub, hcard, hsym⟩ := two_a_S_props hr hdr3 hodd
  exact paramQModEq_of_symmSet hr (by omega) hcop hn hmod hsub hcard hsym

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ for the
boundary case `r = d - 1` (`2 ≤ d`), where `S = Finset.range d`. -/
theorem param_two_b {d n : ℕ} (hd : 2 ≤ d) (hn : 1 < n)
    (hmod : (n : ℤ) ≡ -((d - 1 : ℕ) : ℤ) [ZMOD d]) :
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (symmLHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ))
        d (d - 1) n (Finset.range d))
      (symmRHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ))
        d (d - 1) n (Finset.range d)) :=
  paramQModEq_of_symmSet (by omega) (by omega)
    (Nat.coprime_of_dvd fun _ hp h1 h2 ↦ hp.not_dvd_one
      (by rw [show 1 = d - (d - 1) by omega]; exact Nat.dvd_sub h1 h2))
    hn hmod Finset.Subset.rfl (by simp only [Finset.card_range]; omega)
    (fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega)

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ for
`Odd d ∧ Odd r` with `4 ≤ d - r`, where
`S = (Finset.Icc ((d - r - 2) / 2) ((d + r) / 2)).erase ((d - 1) / 2)`. -/
theorem param_C_q_ge_four {d r n : ℕ} (hr : 1 ≤ r) (hdr4 : 4 ≤ d - r) (hcop : d.Coprime r)
    (hd_odd : Odd d) (hr_odd : Odd r) (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    let S := (Finset.Icc ((d - r - 2) / 2) ((d + r) / 2)).erase ((d - 1) / 2)
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (symmLHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ)) d r n S)
      (symmRHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ))
        d r n S) := by
  obtain ⟨hsub, hcard, hsym⟩ := odd_odd_S_props hr (by omega) hd_odd hr_odd
  exact paramQModEq_of_symmSet hr (by omega) hcop hn hmod hsub hcard hsym

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ in the
boundary case `Odd d`, `3 ≤ d`, and `r = d - 2`, where
`S = (Finset.range d).erase ((d - 1) / 2)`. -/
theorem param_C_q_sub_two {d n : ℕ} (hd : 3 ≤ d) (hd_odd : Odd d) (hn : 1 < n)
    (hmod : (n : ℤ) ≡ -((d - 2 : ℕ) : ℤ) [ZMOD d]) :
    let S := (Finset.range d).erase ((d - 1) / 2)
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (symmLHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ))
        d (d - 2) n S)
      (symmRHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ))
        d (d - 2) n S) := by
  obtain ⟨u, rfl⟩ := hd_odd
  have hcop2 : (2 * u + 1).Coprime (2 * u + 1 - 2) := Nat.coprime_of_dvd fun p hp h1 h2 ↦
    hp.ne_one (((Nat.dvd_prime Nat.prime_two).mp (by
        rw [show 2 = 2 * u + 1 - (2 * u + 1 - 2) by omega]
        exact Nat.dvd_sub h1 h2)).resolve_right
      fun h ↦ (Nat.not_even_iff_odd.mpr ⟨u, rfl⟩) (even_iff_two_dvd.mpr (h ▸ h1)))
  have hmem : (2 * u + 1 - 1) / 2 ∈ Finset.range (2 * u + 1) := Finset.mem_range.mpr (by omega)
  exact paramQModEq_of_symmSet (by omega) (by omega) hcop2 hn hmod (Finset.erase_subset _ _)
    (by rw [Finset.card_erase_of_mem hmem, Finset.card_range]; omega)
    fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_erase] at hj ⊢; omega

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ for `Odd d`
with `3 < d` and `r = 1`, where
`S = (Finset.Icc ((d - 3) / 2) ((d + 1) / 2)).erase ((d - 1) / 2)`. -/
theorem param_thm1_gt3 {d n : ℕ} (hd : 3 < d) (hd_odd : Odd d) (hn : 1 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) :
    let S := (Finset.Icc ((d - 3) / 2) ((d + 1) / 2)).erase ((d - 1) / 2)
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (symmLHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ)) d 1 n S)
      (symmRHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ))
        d 1 n S) :=
  param_C_q_ge_four le_rfl (by obtain ⟨u, rfl⟩ := hd_odd; omega) (Nat.coprime_one_right d)
    hd_odd odd_one (gt_one_of_modeq_neg_one (by omega) hn hmod) hmod

/-- Parametric congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$ for `d = 3` and
`r = 1`, where `S = (Finset.range 3).erase 1`. -/
theorem param_thm1_three {n : ℕ} (hn : 1 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) :
    let S := (Finset.range 3).erase 1
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (symmLHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ)) 3 1 n S)
      (symmRHS (RatFunc.C (RatFunc.X : RatFunc ℚ)) (RatFunc.X : RatFunc (RatFunc ℚ)) 3 1 n S) :=
  param_C_q_sub_two le_rfl ⟨1, rfl⟩ (gt_one_of_modeq_neg_one le_rfl hn hmod) hmod

end ParametricCongruences

/-! ### Main Theorems: Theorem 4.2 `(4.2)`, Theorem 1.2 `(1.7)`, and `(1.5)` -/

section MainTheorems

private lemma exists_symm_S_for_thm3 {d r : ℕ} (hr : 1 ≤ r) (hdr : r < d)
    (hcop : d.Coprime r) :
    ∃ S : Finset ℕ, S ⊆ Finset.range d ∧ S.card = r + 1 ∧
      (∀ j ∈ Finset.range d, j ∈ S ↔ d - 1 - j ∈ S) := by
  rcases Nat.even_or_odd (d + r) with hev | hodd
  · have hd_odd : Odd d := by_contra fun h ↦ by
      rw [Nat.not_odd_iff_even] at h
      have h2 : 2 ∣ d.gcd r := Nat.dvd_gcd (even_iff_two_dvd.mp h)
        (even_iff_two_dvd.mp ((Nat.even_add.mp hev).mp h))
      rw [hcop] at h2; exact absurd h2 (by decide)
    have hr_odd : Odd r := by_contra fun h ↦ by
      rw [Nat.not_odd_iff_even] at h
      exact absurd ((Nat.even_add.mp hev).mpr h) (Nat.not_even_iff_odd.mpr hd_odd)
    exact ⟨_, odd_odd_S_props hr hdr hd_odd hr_odd⟩
  · by_cases h1 : d - r = 1
    · exact ⟨Finset.range d, Finset.Subset.rfl, by rw [Finset.card_range]; omega,
        fun j hj ↦ by simp only [Finset.mem_range] at hj ⊢; omega⟩
    · exact ⟨_, two_a_S_props hr (by obtain ⟨t, ht⟩ := hodd; omega) hodd⟩

/-- For positive integers $d > r$ with $\gcd(d, r) = 1$ and $n > 1$ satisfying
$n \equiv -r \pmod d$,
$\sum_{k=0}^{n-1} \frac{(q^{d+r}; q^d)_k^{d-r-1} (q^r; q^d)_k^{r+1} q^{dk}}{(q^d; q^d)_k^d}
\equiv \frac{(1-q^r)^{r+1} (q^d; q^d)_{n-1-(n+r)/d}}
{(-1)^{n-1-(n+r)/d} (q^d; q^d)_{(n+r)/d}^{d-1}} q^{A(d,n,r)-r} \pmod{\Phi_n(q)^2}$. -/
theorem theorem_three {d r n : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r)
    (hn : 1 < n) (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - r - 1) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (r : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (r + 1) *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ^ (r + 1) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1 - (n + r) / d) *
        (RatFunc.X : RatFunc ℚ) ^ (expA d n r - r) /
        ((-1 : RatFunc ℚ) ^ (n - 1 - (n + r) / d) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + r) / d) ^ (d - 1))) := by
  obtain ⟨S, hS_sub, hS_card, hS_sym⟩ := exists_symm_S_for_thm3 hr hdr hcop
  have hq := qModEq_of_symmSet hr hdr hcop hn hmod hS_sub hS_card hS_sym
  rw [symmLHS_one _ _ _ _ hS_sub hS_card hdr, symmRHS_one _ _ _ _ hS_card] at hq
  simpa only [zpow_natCast] using hq

/-- For an odd integer $d \ge 3$ and a positive integer $n \equiv -1 \pmod d$,
$\sum_{k=0}^{n-1} \frac{(q^{d+1}; q^d)_k^{d-2} (q; q^d)_k^2 q^{dk}}{(q^d; q^d)_k^d}
\equiv \frac{(1-q)^2 (q^d; q^d)_{n-1-(n+1)/d}}{(q^d; q^d)_{(n+1)/d}^{d-1}}
q^{(d(d+n)(n+1)-(n+1)^2)/(2d)-2} \pmod{\Phi_n(q)^2}$. -/
theorem theorem_one {d n : ℕ} (hd : 3 ≤ d) (hd_odd : Odd d) (hn : 1 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + 1 : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - 2) *
          TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ 2 *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ)) ^ 2 *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1 - (n + 1) / d) *
        (RatFunc.X : RatFunc ℚ) ^
          (((d : ℤ) * (d + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / (2 * (d : ℤ)) - 2) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + 1) / d) ^ (d - 1)) := by
  have h3 := theorem_three le_rfl (by omega : 1 < d) (Nat.coprime_one_right d)
    (gt_one_of_modeq_neg_one hd hn hmod) hmod
  have hev : (-1 : RatFunc ℚ) ^ (n - 1 - (n + 1) / d) = 1 :=
    (even_sub_sub_div hd_odd odd_one hmod).neg_one_pow
  simpa only [Nat.cast_one, zpow_one, show d - 1 - 1 = d - 2 by omega, hev, one_mul,
    expA_one_sub_one] using h3

/-- For an even integer $d \ge 4$ and a positive integer $n \equiv -1 \pmod d$,
$\sum_{k=0}^{n-1} \frac{(q^{d+1}; q^d)_k^{d-2} (q; q^d)_k^2 q^{dk}}{(q^d; q^d)_k^d}
\equiv \frac{(1-q)^2 (q^d; q^d)_{n-1-(n+1)/d}}{(-1)^{(n+1)/d}(q^d; q^d)_{(n+1)/d}^{d-1}}
q^{(d(d+n)(n+1)-(n+1)^2)/(2d)-2} \pmod{\Phi_n(q)^2}$. -/
theorem eq_similar_to {d n : ℕ} (hd : 4 ≤ d) (hd_even : Even d) (hn : 1 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + 1 : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - 2) *
          TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ 2 *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ)) ^ 2 *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1 - (n + 1) / d) *
        (RatFunc.X : RatFunc ℚ) ^
          (((d : ℤ) * (d + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / (2 * (d : ℤ)) - 2) /
        ((-1 : RatFunc ℚ) ^ ((n + 1) / d) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + 1) / d) ^ (d - 1))) := by
  have hn_gt := gt_one_of_modeq_neg_one (by omega) hn hmod
  have h3 := theorem_three le_rfl (by omega : 1 < d) (Nat.coprime_one_right d) hn_gt hmod
  obtain ⟨hmul, _, hmn1, _⟩ := modeq_nat_mul le_rfl (by omega : 1 < d) hn_gt hmod
  obtain ⟨u, rfl⟩ := hd_even
  have h2 : (n + 1) % 2 = 0 := by
    rw [hmul, show u + u = 2 * u by ring, mul_comm _ (2 * u), mul_assoc, Nat.mul_mod_right]
  have hpar : (n - 1 - (n + 1) / (u + u)) % 2 = ((n + 1) / (u + u)) % 2 := by omega
  have hpow : ∀ a b : ℕ, a % 2 = b % 2 →
      (-1 : RatFunc ℚ) ^ a = (-1 : RatFunc ℚ) ^ b := fun a b h ↦ by
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul, h]
    norm_num
  simpa only [Nat.cast_one, zpow_one, show u + u - 1 - 1 = u + u - 2 by omega,
    hpow _ _ hpar, expA_one_sub_one] using h3

end MainTheorems

end Papers.arxiv_2304_00960
