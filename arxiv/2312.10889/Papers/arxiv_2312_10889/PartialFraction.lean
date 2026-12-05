module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "Generating functions for the
   quotients of numerical semigroups", arXiv:2312.10889, https://arxiv.org/abs/2312.10889, DOI:
   https://doi.org/10.1017/S0004972724000054. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10889.ConstantTerm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elliott Rational Functions and Partial Fraction Constant Terms

This module formalizes the second half of Section 2.1 of Feihu Liu, *Generating functions for the
quotients of numerical semigroups* (`arXiv:2312.10889`, lines 265–336), establishing partial
fraction extraction rules for Elliott rational functions in `ℚ((x))(λ)`:

- Canonical ring homomorphisms `polyToDoubleLaurent : ℚ((x))[λ] →+* ℚ((λ))((x))` and
  `toDoubleLaurent : RatFunc (LaurentSeries ℚ) →+* ℚ((λ))((x))`.
- Proposition 2.3 (`constTermLambda_partialFraction`, ): extracting `CT_λ E`
  from a partial fraction decomposition `P(λ) + p(λ)/λ^k + ∑ A_i(λ)/(1 - x^{r_i} λ^{a_i})`.
- Theorem 2.4 (`partialFraction_num_unique`, ): uniqueness of partial fraction
  numerators modulo pairwise coprime polynomial denominators.
- Theorem 2.5 (`elliott_proper_constant_term`, , Equations 6–7): expressing `CT_λ E`
  for a proper Elliott rational function `E` both as the sum over small denominator monomials and
  as `E|_{λ=0}` minus the sum over large denominator monomials.
- Lemma 2.6 (`sum_elliottCoeff_eq_zero`, ): when a proper Elliott rational function
  vanishes at `λ = 0`, the sum of all its partial-fraction constant terms is zero.

## Main declarations

- `Papers.arxiv_2312_10889.toDoubleLaurent`: embedding
  `RatFunc (LaurentSeries ℚ) →+* ℚ((λ))((x))`.
- `Papers.arxiv_2312_10889.constTermLambda_partialFraction`: Proposition 2.3.
- `Papers.arxiv_2312_10889.partialFraction_num_unique`: Theorem 2.4.
- `Papers.arxiv_2312_10889.exists_partialFraction_proper`: partial fraction decomposition
  over `F[λ]`.
- `Papers.arxiv_2312_10889.elliott_proper_constant_term`: Theorem 2.5.
- `Papers.arxiv_2312_10889.sum_elliottCoeff_eq_zero`: Lemma 2.6.

## Source correspondence

Compiled source `main.tex` (`arXiv:2312.10889`):
- Section 2.1 (`Proposition 2.3`, , `lines 272–288`):
  `constTermLambda_partialFraction`.
- Section 2.1 (`Theorem 2.4`, , `lines 290–298`): `partialFraction_num_unique`.
- Section 2.1 (`Theorem 2.5`, , `Equations (6)–(7)`, `lines 300–325`):
  `elliott_proper_constant_term`.
- Section 2.1 (`Lemma 2.6`, , `lines 327–335`): `sum_elliottCoeff_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10889

open scoped PowerSeries LaurentSeries

/-! ### Canonical Rational-Function Embedding and Partial Fraction Constant Terms -/

/-- The polynomial evaluation ring homomorphism `ℚ((x))[λ] →+* ℚ((λ))((x))` sending `c : ℚ((x))`
to `embedX c` and `λ` to `monomialKL 0 1`. -/
noncomputable def polyToDoubleLaurent :
    Polynomial (LaurentSeries ℚ) →+* DoubleLaurentSeries :=
  Polynomial.eval₂RingHom embedX (monomialKL 0 1)

@[simp]
theorem polyToDoubleLaurent_C (c : LaurentSeries ℚ) :
    polyToDoubleLaurent (Polynomial.C c) = embedX c :=
  Polynomial.eval₂_C _ _

@[simp]
theorem polyToDoubleLaurent_X :
    polyToDoubleLaurent Polynomial.X = monomialKL 0 1 :=
  Polynomial.eval₂_X _ _

@[simp]
theorem polyToDoubleLaurent_monomial (n : ℕ) (c : LaurentSeries ℚ) :
    polyToDoubleLaurent (Polynomial.monomial n c) = embedX c * monomialKL 0 (n : ℤ) := by
  rw [polyToDoubleLaurent, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    monomialKL_pow, mul_zero, mul_one]

/-- `polyToDoubleLaurent` is injective. -/
theorem polyToDoubleLaurent_injective :
    Function.Injective polyToDoubleLaurent := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro P hP
  ext j m
  have hcoeff := congrArg (fun s : DoubleLaurentSeries ↦ (s.coeff m).coeff (j : ℤ)) hP
  simp only [HahnSeries.coeff_zero] at hcoeff
  rw [polyToDoubleLaurent, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range] at hcoeff
  have hsum_coeff :
      ∀ s : Finset ℕ,
        ((∑ i ∈ s, embedX (P.coeff i) * monomialKL 0 1 ^ i).coeff m).coeff (j : ℤ) =
          ∑ i ∈ s, ((embedX (P.coeff i) * monomialKL 0 1 ^ i).coeff m).coeff (j : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add,
        HahnSeries.coeff_add, ih]
  rw [hsum_coeff] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simp only [monomialKL_pow, mul_zero, mul_one] at hcoeff
    rw [mul_comm, monomialKL_def, HahnSeries.coeff_single_mul, sub_zero, coeff_embedX,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_self, one_mul,
      HahnSeries.coeff_single_same] at hcoeff
    exact hcoeff
  · intro i _ hij
    simp only [monomialKL_pow, mul_zero, mul_one]
    rw [mul_comm, monomialKL_def, HahnSeries.coeff_single_mul, sub_zero, coeff_embedX,
      HahnSeries.C_apply, HahnSeries.coeff_single_mul, one_mul,
      HahnSeries.coeff_single_of_ne (sub_ne_zero.mpr (Int.ofNat_inj.ne.mpr hij.symm))]
  · intro hj_not
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.not_lt.mp (Finset.mem_range.not.mp hj_not))]
    simp

/-- Canonical ring homomorphism embedding rational functions `RatFunc (LaurentSeries ℚ)`
into the double Laurent series field `K = ℚ((λ))((x))`. -/
noncomputable def toDoubleLaurent :
    RatFunc (LaurentSeries ℚ) →+* DoubleLaurentSeries :=
  RatFunc.liftRingHom polyToDoubleLaurent
    (fun _ hp ↦ mem_nonZeroDivisors_iff_ne_zero.mpr
      (map_ne_zero_of_mem_nonZeroDivisors polyToDoubleLaurent polyToDoubleLaurent_injective hp))

@[simp]
theorem toDoubleLaurent_algebraMap (P : Polynomial (LaurentSeries ℚ)) :
    toDoubleLaurent (algebraMap _ (RatFunc (LaurentSeries ℚ)) P) = polyToDoubleLaurent P :=
  RatFunc.liftRingHom_algebraMap _ _ P

@[simp]
theorem toDoubleLaurent_C (c : LaurentSeries ℚ) :
    toDoubleLaurent (RatFunc.C c) = embedX c := by
  rw [← RatFunc.algebraMap_C, toDoubleLaurent_algebraMap, polyToDoubleLaurent_C]

@[simp]
theorem toDoubleLaurent_X :
    toDoubleLaurent (RatFunc.X : RatFunc (LaurentSeries ℚ)) = monomialKL 0 1 := by
  rw [← RatFunc.algebraMap_X, toDoubleLaurent_algebraMap, polyToDoubleLaurent_X]

/-- Constant term of a polynomial `P(λ) ∈ ℚ((x))[λ]` embedded in `K`: `CT_λ P(λ) = P(0)`. -/
theorem constTermLambda_toDoubleLaurent_poly (P : Polynomial (LaurentSeries ℚ)) :
    constTermLambda (toDoubleLaurent (algebraMap _ (RatFunc (LaurentSeries ℚ)) P)) =
      P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, constTermLambda_add, Polynomial.eval_add, ihp, ihq]
  | monomial n c =>
    simp only [toDoubleLaurent_algebraMap, polyToDoubleLaurent_monomial,
      constTermLambda_embedX_mul, constTermLambda_monomialKL, Int.ofNat_eq_zero,
      Polynomial.eval_monomial]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]

/-- Constant term of a negative-power principal part `p(λ) / λ^k` with `deg p < k` vanishes. -/
theorem constTermLambda_toDoubleLaurent_div_X_pow (p : Polynomial (LaurentSeries ℚ)) {k : ℕ}
    (hdeg : p.natDegree < k) :
    constTermLambda
      (toDoubleLaurent (algebraMap _ (RatFunc (LaurentSeries ℚ)) p / RatFunc.X ^ k)) = 0 := by
  rw [map_div₀, map_pow, toDoubleLaurent_X, monomialKL_pow, mul_zero, mul_one,
    div_eq_mul_inv, inv_monomialKL]
  by_cases hp0 : p = 0
  · subst hp0; simp
  · rw [p.as_sum_range, map_sum, map_sum, Finset.sum_mul]
    have hsum :
        constTermLambda
          (∑ i ∈ Finset.range (p.natDegree + 1),
            toDoubleLaurent
              (algebraMap _ (RatFunc (LaurentSeries ℚ)) (Polynomial.monomial i (p.coeff i))) *
              monomialKL (-0) (-(k : ℤ))) =
          ∑ i ∈ Finset.range (p.natDegree + 1),
            constTermLambda
              (toDoubleLaurent
                (algebraMap _ (RatFunc (LaurentSeries ℚ)) (Polynomial.monomial i (p.coeff i))) *
                monomialKL (-0) (-(k : ℤ))) := by
      induction (Finset.range (p.natDegree + 1)) using Finset.induction_on with
      | empty => simp
      | @insert x s' hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, constTermLambda_add, ih]
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [toDoubleLaurent_algebraMap, polyToDoubleLaurent_monomial, mul_assoc, monomialKL_mul,
      constTermLambda_embedX_mul, constTermLambda_monomialKL]
    have hne0 : (i : ℤ) + -(k : ℤ) ≠ 0 := by omega
    simp [hne0]

/-- Constant term of `A(λ) / (1 - x^r λ^a)` with `deg A < a` (`a > 0`): equals `A(0)` when
`x^r λ^a` is small (`0 < r` or `r = 0`), and `0` when `x^r λ^a` is large (`r < 0`). -/
theorem constTermLambda_toDoubleLaurent_binomial (A : Polynomial (LaurentSeries ℚ))
    {r : ℤ} {a : ℕ} (ha : 0 < a) (hdeg : A.natDegree < a) :
    constTermLambda
      (toDoubleLaurent
        (algebraMap _ (RatFunc (LaurentSeries ℚ)) A /
          (1 - RatFunc.C (HahnSeries.single r 1) * RatFunc.X ^ a))) =
      if IsSmallMonomial r (a : ℤ) then A.eval 0 else 0 := by
  have hdenom :
      toDoubleLaurent (1 - RatFunc.C (HahnSeries.single r 1) * RatFunc.X ^ a) =
        1 - monomialKL r (a : ℤ) := by
    rw [map_sub, map_one, map_mul, map_pow, toDoubleLaurent_C, toDoubleLaurent_X,
      monomialKL_pow, mul_zero, mul_one, ← monomialKL_zero_right, monomialKL_mul, add_zero,
      zero_add]
  rw [map_div₀, hdenom, div_eq_mul_inv]
  by_cases hsmall : IsSmallMonomial r (a : ℤ)
  · simp only [hsmall, ↓reduceIte]
    rw [inv_one_sub_monomialKL_of_small hsmall]
    by_cases hA0 : A = 0
    · subst hA0; simp
    · rw [A.as_sum_range, map_sum, map_sum, Finset.sum_mul]
      change constTermLambda _ =
        Polynomial.evalRingHom (0 : LaurentSeries ℚ)
          (∑ x ∈ Finset.range (A.natDegree + 1), Polynomial.monomial x (A.coeff x))
      rw [map_sum]
      have hsum :
          constTermLambda
            (∑ i ∈ Finset.range (A.natDegree + 1),
              toDoubleLaurent
                (algebraMap _ (RatFunc (LaurentSeries ℚ)) (Polynomial.monomial i (A.coeff i))) *
                geomSeriesSmall r (a : ℤ)) =
            ∑ i ∈ Finset.range (A.natDegree + 1),
              constTermLambda
                (toDoubleLaurent
                  (algebraMap _ (RatFunc (LaurentSeries ℚ)) (Polynomial.monomial i (A.coeff i))) *
                  geomSeriesSmall r (a : ℤ)) := by
        induction (Finset.range (A.natDegree + 1)) using Finset.induction_on with
        | empty => simp
        | @insert x s' hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, constTermLambda_add, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      change constTermLambda
        (toDoubleLaurent
          (algebraMap _ (RatFunc (LaurentSeries ℚ)) (Polynomial.monomial n (A.coeff n))) *
          geomSeriesSmall r (a : ℤ)) =
        (Polynomial.monomial n (A.coeff n)).eval 0
      simp only [toDoubleLaurent_algebraMap, polyToDoubleLaurent_monomial, mul_assoc,
        constTermLambda_embedX_mul, Polynomial.eval_monomial]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [pow_zero, Nat.cast_zero, monomialKL_zero_zero, one_mul]
        have hct1 : constTermLambda (geomSeriesSmall r (a : ℤ)) = 1 := by
          ext m
          simp only [coeff_constTermLambda, HahnSeries.coeff_one]
          by_cases hr : 0 < r
          · rw [coeff_geomSeriesSmall_of_pos hr]
            by_cases hm0 : m = 0
            · subst hm0; simp
            · simp only [hm0, ↓reduceIte]
              split_ifs with hmr
              · rw [HahnSeries.coeff_single_of_ne]
                obtain ⟨q, hq⟩ := hmr.2
                have hq0 : q ≠ 0 := fun h ↦ hm0 (by simp [hq, h])
                have hd : m / r = q := by rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
                rw [hd]
                exact (mul_ne_zero hq0 (Int.natCast_ne_zero.mpr ha.ne')).symm
              · rfl
          · have hr0 : r = 0 ∧ 0 < (a : ℤ) := by
              rcases hsmall with hr' | h'
              · exact absurd hr' hr
              · exact h'
            obtain ⟨rfl, ha'⟩ := hr0
            rw [coeff_geomSeriesSmall_of_zero ha']
            by_cases hm0 : m = 0
            · subst hm0; simp
            · simp [hm0]
        rw [hct1, mul_one]
      · simp only [zero_pow hn0, mul_zero]
        have hct0 : constTermLambda (monomialKL 0 (n : ℤ) * geomSeriesSmall r (a : ℤ)) = 0 := by
          ext m
          rw [coeff_constTermLambda, HahnSeries.coeff_zero, monomialKL_def,
            HahnSeries.coeff_single_mul, sub_zero, HahnSeries.coeff_single_mul, zero_sub]
          by_cases hr : 0 < r
          · rw [coeff_geomSeriesSmall_of_pos hr]
            split_ifs with hmr
            · rw [HahnSeries.coeff_single_of_ne]
              · simp
              · have hnonneg : 0 ≤ (m / r) * (a : ℤ) :=
                  mul_nonneg (Int.ediv_nonneg hmr.1 (by omega)) (Int.natCast_nonneg a)
                have hpos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn0)
                intro heq
                have hlt : (0 : ℤ) < 0 := calc
                  (0 : ℤ) < (n : ℤ) := hpos
                  _ ≤ (n : ℤ) + (m / r) * (a : ℤ) := le_add_of_nonneg_right hnonneg
                  _ = 0 := by linarith
                exact lt_irrefl 0 hlt
            · simp
          · have hr0 : r = 0 ∧ 0 < (a : ℤ) := by
              rcases hsmall with hr' | h'
              · exact absurd hr' hr
              · exact h'
            obtain ⟨rfl, ha'⟩ := hr0
            rw [coeff_geomSeriesSmall_of_zero ha']
            by_cases hm0 : m = 0
            · simp [hm0, hn0]
            · simp [hm0]
        rw [hct0, mul_zero]
  · simp only [hsmall, ↓reduceIte]
    have hlarge : IsLargeMonomial r (a : ℤ) := by
      rcases isSmallMonomial_or_isLargeMonomial_of_ne_zero
        (show (r, (a : ℤ)) ≠ (0, 0) by intro h; exact absurd (congrArg Prod.snd h) (by omega)) with
        hs | hl
      · exact absurd hs hsmall
      · exact hl
    rw [inv_one_sub_monomialKL_of_large hlarge]
    by_cases hA0 : A = 0
    · subst hA0; simp
    · rw [A.as_sum_range, map_sum, map_sum, Finset.sum_mul]
      have hsum :
          constTermLambda
            (∑ i ∈ Finset.range (A.natDegree + 1),
              toDoubleLaurent
                (algebraMap _ (RatFunc (LaurentSeries ℚ)) (Polynomial.monomial i (A.coeff i))) *
                (-monomialKL (-r) (-(a : ℤ)) * geomSeriesSmall (-r) (-(a : ℤ)))) =
            ∑ i ∈ Finset.range (A.natDegree + 1),
              constTermLambda
                (toDoubleLaurent
                  (algebraMap _ (RatFunc (LaurentSeries ℚ)) (Polynomial.monomial i (A.coeff i))) *
                  (-monomialKL (-r) (-(a : ℤ)) * geomSeriesSmall (-r) (-(a : ℤ)))) := by
        induction (Finset.range (A.natDegree + 1)) using Finset.induction_on with
        | empty => simp
        | @insert x s' hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, constTermLambda_add, ih]
      rw [hsum]
      apply Finset.sum_eq_zero
      intro n hn
      rw [Finset.mem_range] at hn
      simp only [toDoubleLaurent_algebraMap, polyToDoubleLaurent_monomial, mul_assoc,
        constTermLambda_embedX_mul]
      have hct0 :
          constTermLambda
            (monomialKL 0 (n : ℤ) *
              (-monomialKL (-r) (-(a : ℤ)) * geomSeriesSmall (-r) (-(a : ℤ)))) = 0 := by
        ext m
        rw [coeff_constTermLambda, HahnSeries.coeff_zero, neg_mul, mul_neg, HahnSeries.coeff_neg,
          HahnSeries.coeff_neg, monomialKL_def, HahnSeries.coeff_single_mul, sub_zero,
          HahnSeries.coeff_single_mul, zero_sub, monomialKL_def, HahnSeries.coeff_single_mul,
          sub_neg_eq_add, HahnSeries.coeff_single_mul, sub_neg_eq_add, neg_eq_zero]
        by_cases hr : 0 < -r
        · rw [coeff_geomSeriesSmall_of_pos hr]
          split_ifs with hmr
          · rw [HahnSeries.coeff_single_of_ne]
            · simp
            · have hnonpos : ((m + r) / -r) * -(a : ℤ) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (Int.ediv_nonneg hmr.1 (by omega)) (by omega)
              have hpos : (0 : ℤ) < -(n : ℤ) + (a : ℤ) := by omega
              intro heq
              have hlt : (0 : ℤ) < 0 := calc
                (0 : ℤ) < -(n : ℤ) + (a : ℤ) := hpos
                _ = ((m + r) / -r) * -(a : ℤ) := heq
                _ ≤ 0 := hnonpos
              exact lt_irrefl 0 hlt
          · simp
        · have hneg_small : IsSmallMonomial (-r) (-(a : ℤ)) := by
            rw [isSmallMonomial_iff_isLargeMonomial_neg, neg_neg, neg_neg]
            exact hlarge
          have hr0 : -r = 0 ∧ 0 < -(a : ℤ) := by
            rcases hneg_small with hr' | h'
            · exact absurd hr' hr
            · exact h'
          omega
      rw [hct0, mul_zero]

/-! ### Proposition 2.3, Theorem 2.4, Theorem 2.5, and Lemma 2.6 -/

/-- Proposition 2.3: if an Elliott rational function `E` admits the partial
fraction decomposition
`E = P(λ) + p(λ) / λ^k + ∑_{i ∈ s} A_i(λ) / (1 - x^{r_i} λ^{a_i})`
with `deg p < k` and `deg A_i < a_i` (`a_i > 0`), then
`CT_λ E = P(0) + ∑_{i ∈ s, x^{r_i} λ^{a_i} < 1} A_i(0)`. -/
theorem constTermLambda_partialFraction {ι : Type*} (s : Finset ι)
    (P p : Polynomial (LaurentSeries ℚ)) {k : ℕ} (hdeg_p : p.natDegree < k)
    (A : ι → Polynomial (LaurentSeries ℚ)) (r : ι → ℤ) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i) (hdeg_A : ∀ i ∈ s, (A i).natDegree < a i) :
    constTermLambda
      (toDoubleLaurent
        (algebraMap _ (RatFunc (LaurentSeries ℚ)) P +
          algebraMap _ (RatFunc (LaurentSeries ℚ)) p / RatFunc.X ^ k +
          ∑ i ∈ s,
            algebraMap _ (RatFunc (LaurentSeries ℚ)) (A i) /
              (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i))) =
      P.eval 0 +
        ∑ i ∈ s with IsSmallMonomial (r i) (a i : ℤ), (A i).eval 0 := by
  classical
  rw [map_add, map_add, map_sum, constTermLambda_add, constTermLambda_add]
  have hsum_ct :
      constTermLambda
        (∑ i ∈ s,
          toDoubleLaurent
            (algebraMap _ (RatFunc (LaurentSeries ℚ)) (A i) /
              (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i))) =
        ∑ i ∈ s,
          constTermLambda
            (toDoubleLaurent
              (algebraMap _ (RatFunc (LaurentSeries ℚ)) (A i) /
                (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s' hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, constTermLambda_add,
        ih (fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))
           (fun i hi ↦ hdeg_A i (Finset.mem_insert_of_mem hi))]
  rw [constTermLambda_toDoubleLaurent_poly, constTermLambda_toDoubleLaurent_div_X_pow p hdeg_p,
    add_zero, hsum_ct, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact constTermLambda_toDoubleLaurent_binomial (A i) (ha i hi) (hdeg_A i hi)

/-- Theorem 2.4: uniqueness of the partial fraction numerator `A_s(λ)`
satisfying `deg A_s < deg D_s` and `D_other * A_s ≡ L (mod D_s)` in `F[λ]` when
`IsCoprime D_s D_other`. -/
theorem partialFraction_num_unique {F : Type*} [Field F]
    {L D_s D_other A₁ A₂ : Polynomial F}
    (hcop : IsCoprime D_s D_other)
    (hdeg₁ : A₁.natDegree < D_s.natDegree) (hdeg₂ : A₂.natDegree < D_s.natDegree)
    (hcong₁ : D_s ∣ (L - D_other * A₁)) (hcong₂ : D_s ∣ (L - D_other * A₂)) :
    A₁ = A₂ := by
  have hdvd_mul : D_s ∣ D_other * (A₁ - A₂) := by
    have heq : D_other * (A₁ - A₂) = (L - D_other * A₂) - (L - D_other * A₁) := by ring
    rw [heq]
    exact dvd_sub hcong₂ hcong₁
  have hdvd : D_s ∣ (A₁ - A₂) := hcop.dvd_of_dvd_mul_left hdvd_mul
  by_contra hne
  have hsub_ne : A₁ - A₂ ≠ 0 := sub_ne_zero.mpr hne
  have hle : D_s.natDegree ≤ (A₁ - A₂).natDegree := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
  have hlt : (A₁ - A₂).natDegree < D_s.natDegree := by
    by_cases hA₁ : A₁ = 0
    · subst hA₁
      simpa using hdeg₂
    · by_cases hA₂ : A₂ = 0
      · subst hA₂
        simpa using hdeg₁
      · exact lt_of_le_of_lt (Polynomial.natDegree_sub_le A₁ A₂) (max_lt hdeg₁ hdeg₂)
  omega

/-- Partial fraction decomposition of a proper rational function `L / ∏_{i ∈ s} D_i` over any
field `F`, where the factors `D_i` are pairwise coprime of positive degree, and
`deg L < ∑_{i ∈ s} deg D_i`. -/
theorem exists_partialFraction_proper {F : Type*} [Field F] {ι : Type*}
    (s : Finset ι) (D : ι → Polynomial F) (hD_ne : ∀ i ∈ s, D i ≠ 0)
    (hD_deg : ∀ i ∈ s, 0 < (D i).natDegree)
    (hcop : (s : Set ι).Pairwise fun i j ↦ IsCoprime (D i) (D j))
    (L : Polynomial F) (hdeg : L.natDegree < ∑ i ∈ s, (D i).natDegree) :
    ∃ A : ι → Polynomial F,
      (∀ i ∈ s, (A i).natDegree < (D i).natDegree) ∧
      (algebraMap _ (RatFunc F) L / ∏ i ∈ s, algebraMap _ (RatFunc F) (D i)) =
        ∑ i ∈ s, algebraMap _ (RatFunc F) (A i) / algebraMap _ (RatFunc F) (D i) := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty =>
    simp only [Finset.sum_empty, Nat.not_lt_zero] at hdeg
  | @insert x s' hx ih =>
    by_cases hs' : s' = ∅
    · subst hs'
      simp only [insert_empty_eq, Finset.sum_singleton] at hdeg
      exact ⟨fun _ ↦ L, fun i hi ↦ by
        simp only [insert_empty_eq, Finset.mem_singleton] at hi
        subst hi
        exact hdeg, by simp⟩
    · have hcop_x : IsCoprime (D x) (∏ i ∈ s', D i) :=
        IsCoprime.prod_right fun i hi ↦ hcop (Finset.mem_insert_self x s')
          (Finset.mem_insert_of_mem hi) (fun h ↦ hx (h ▸ hi))
      obtain ⟨U, V, hUV⟩ := hcop_x
      let P_rest := ∏ i ∈ s', D i
      have hDx_ne : D x ≠ 0 := hD_ne x (Finset.mem_insert_self x s')
      have hPrest_ne : P_rest ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
        hD_ne i (Finset.mem_insert_of_mem hi)
      let A_x := (L * V) % D x
      let Q := (L * V) / D x
      let L' := L * U + Q * P_rest
      have hDx_deg_pos : 0 < (D x).natDegree := hD_deg x (Finset.mem_insert_self x s')
      have hAx_deg : A_x.natDegree < (D x).natDegree :=
        Polynomial.natDegree_mod_lt _ hDx_deg_pos.ne'
      have hdiv_mod : A_x + D x * Q = L * V := EuclideanDomain.mod_add_div (L * V) (D x)
      have hid_poly : A_x * P_rest + D x * L' = L := by
        calc
          A_x * P_rest + D x * L'
              = (A_x + D x * Q) * P_rest + L * (D x * U) := by
                dsimp only [L']; ring
          _ = L * (U * D x + V * P_rest) := by
                rw [hdiv_mod]; ring
          _ = L := by rw [hUV, mul_one]
      have hdeg_prod :
          (D x * P_rest).natDegree = (D x).natDegree + ∑ i ∈ s', (D i).natDegree := by
        rw [Polynomial.natDegree_mul hDx_ne hPrest_ne,
          Polynomial.natDegree_prod s' D fun i hi ↦ hD_ne i (Finset.mem_insert_of_mem hi)]
      have hdeg_sum : (D x).natDegree + ∑ i ∈ s', (D i).natDegree =
          ∑ i ∈ insert x s', (D i).natDegree := by
        rw [Finset.sum_insert hx]
      have hL_deg : L.natDegree < (D x * P_rest).natDegree := by
        rw [hdeg_prod, hdeg_sum]; exact hdeg
      have hL'_deg : L'.natDegree < ∑ i ∈ s', (D i).natDegree := by
        by_cases hL'0 : L' = 0
        · rw [hL'0, Polynomial.natDegree_zero]
          obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hs'
          have hdeg_y : 0 < (D y).natDegree := hD_deg y (Finset.mem_insert_of_mem hy)
          exact lt_of_lt_of_le hdeg_y
            (Finset.single_le_sum (f := fun j ↦ (D j).natDegree) (fun j _ ↦ Nat.zero_le _) hy)
        · have h1 : (A_x * P_rest).natDegree < (D x * P_rest).natDegree := by
            by_cases hAx0 : A_x = 0
            · rw [hAx0, zero_mul, Polynomial.natDegree_zero, hdeg_prod]
              omega
            · rw [Polynomial.natDegree_mul hAx0 hPrest_ne,
                Polynomial.natDegree_mul hDx_ne hPrest_ne]
              omega
          have h2 : (D x * L').natDegree < (D x * P_rest).natDegree := by
            have heq : D x * L' = L - A_x * P_rest := by linear_combination hid_poly
            rw [heq]
            exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hL_deg h1)
          rw [Polynomial.natDegree_mul hDx_ne hL'0, Polynomial.natDegree_mul hDx_ne hPrest_ne,
            Polynomial.natDegree_prod s' D fun i hi ↦ hD_ne i (Finset.mem_insert_of_mem hi)] at h2
          omega
      obtain ⟨A', hA'_deg, hA'_eq⟩ :=
        ih (fun i hi ↦ hD_ne i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hD_deg i (Finset.mem_insert_of_mem hi))
          (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert x s'))) L' hL'_deg
      refine ⟨fun i ↦ if i = x then A_x else A' i, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | hi'
        · simp [hAx_deg]
        · have hne : i ≠ x := fun h ↦ hx (h ▸ hi')
          simp [hne, hA'_deg i hi']
      · rw [Finset.prod_insert hx, Finset.sum_insert hx]
        simp only [↓reduceIte]
        have hsum_rest :
            (∑ i ∈ s',
              algebraMap _ (RatFunc F) (if i = x then A_x else A' i) /
                algebraMap _ (RatFunc F) (D i)) =
              ∑ i ∈ s', algebraMap _ (RatFunc F) (A' i) / algebraMap _ (RatFunc F) (D i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ x := fun h ↦ hx (h ▸ hi)
          simp [hne]
        rw [hsum_rest, ← hA'_eq]
        have hDx_rat : algebraMap _ (RatFunc F) (D x) ≠ 0 :=
          RatFunc.algebraMap_ne_zero hDx_ne
        have hPr_rat : (∏ i ∈ s', algebraMap _ (RatFunc F) (D i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi ↦
            RatFunc.algebraMap_ne_zero (hD_ne i (Finset.mem_insert_of_mem hi))
        have hmap_Pr :
            (∏ i ∈ s', algebraMap _ (RatFunc F) (D i)) = algebraMap _ (RatFunc F) P_rest := by
          simp [P_rest, map_prod]
        rw [hmap_Pr] at hPr_rat ⊢
        rw [div_add_div _ _ hDx_rat hPr_rat, div_eq_div_iff (mul_ne_zero hDx_rat hPr_rat)
          (mul_ne_zero hDx_rat hPr_rat)]
        have hid_rat := congrArg (algebraMap (Polynomial F) (RatFunc F)) hid_poly
        simp only [map_add, map_mul] at hid_rat
        rw [← hid_rat]

private lemma binomial_natDegree_and_ne_zero (r : ℤ) {a : ℕ} (ha : 0 < a) :
    ((1 : Polynomial (LaurentSeries ℚ)) -
        Polynomial.C (HahnSeries.single r (1 : ℚ)) * Polynomial.X ^ a).natDegree = a ∧
      ((1 : Polynomial (LaurentSeries ℚ)) -
        Polynomial.C (HahnSeries.single r (1 : ℚ)) * Polynomial.X ^ a) ≠ 0 := by
  have h1 : (1 : Polynomial (LaurentSeries ℚ)).natDegree = 0 := Polynomial.natDegree_one
  have hterm :
      (Polynomial.C (HahnSeries.single r (1 : ℚ)) * Polynomial.X ^ a).natDegree = a := by
    rw [Polynomial.natDegree_C_mul (HahnSeries.single_ne_zero one_ne_zero),
      Polynomial.natDegree_X_pow]
  have hdeg :
      ((1 : Polynomial (LaurentSeries ℚ)) -
        Polynomial.C (HahnSeries.single r (1 : ℚ)) * Polynomial.X ^ a).natDegree = a := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · rw [Polynomial.natDegree_neg, hterm]
    · rw [h1, Polynomial.natDegree_neg, hterm]
      exact ha
  refine ⟨hdeg, fun h0 ↦ ?_⟩
  rw [h0, Polynomial.natDegree_zero] at hdeg
  omega

/-- Theorem 2.5 (, Equations 6 and 7):
for a proper Elliott rational function `E = L(λ) / ∏_{i ∈ s} (1 - x^{r_i} λ^{a_i})` with
`a_i > 0` and pairwise coprime binomial factors:
1. `CT_λ E = ∑_{i ∈ s, x^{r_i} λ^{a_i} < 1} A_i(0)` (Equation 6, ),
2. `E|_{λ=0} = ∑_{i ∈ s} A_i(0)` and
   `CT_λ E = E|_{λ=0} - ∑_{i ∈ s, x^{r_i} λ^{a_i} > 1} A_i(0)` (Equation 7, ). -/
theorem elliott_proper_constant_term {ι : Type*} (s : Finset ι)
    (L : Polynomial (LaurentSeries ℚ)) (r : ι → ℤ) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i)
    (hcop : (s : Set ι).Pairwise fun i j ↦
      IsCoprime
        ((1 : Polynomial (LaurentSeries ℚ)) -
          Polynomial.C (HahnSeries.single (r i) 1) * Polynomial.X ^ a i)
        ((1 : Polynomial (LaurentSeries ℚ)) -
          Polynomial.C (HahnSeries.single (r j) 1) * Polynomial.X ^ a j))
    (hdeg : L.natDegree < ∑ i ∈ s, a i) :
    ∃ A : ι → Polynomial (LaurentSeries ℚ),
      (∀ i ∈ s, (A i).natDegree < a i) ∧
      L.eval 0 = ∑ i ∈ s, (A i).eval 0 ∧
      constTermLambda
        (toDoubleLaurent
          (algebraMap _ (RatFunc (LaurentSeries ℚ)) L /
            ∏ i ∈ s, (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i))) =
        ∑ i ∈ s with IsSmallMonomial (r i) (a i : ℤ), (A i).eval 0 ∧
      constTermLambda
        (toDoubleLaurent
          (algebraMap _ (RatFunc (LaurentSeries ℚ)) L /
            ∏ i ∈ s, (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i))) =
        L.eval 0 - ∑ i ∈ s with IsLargeMonomial (r i) (a i : ℤ), (A i).eval 0 := by
  classical
  let D : ι → Polynomial (LaurentSeries ℚ) :=
    fun i ↦ (1 : Polynomial (LaurentSeries ℚ)) -
      Polynomial.C (HahnSeries.single (r i) 1) * Polynomial.X ^ a i
  have hD_eval0 : ∀ i ∈ s, (D i).eval 0 = 1 := by
    intro i hi
    have hai : a i ≠ 0 := (ha i hi).ne'
    simp [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hai]
  have hD_ne : ∀ i ∈ s, D i ≠ 0 := fun i hi ↦ (binomial_natDegree_and_ne_zero (r i) (ha i hi)).2
  have hD_deg : ∀ i ∈ s, (D i).natDegree = a i :=
    fun i hi ↦ (binomial_natDegree_and_ne_zero (r i) (ha i hi)).1
  have hD_deg_pos : ∀ i ∈ s, 0 < (D i).natDegree := fun i hi ↦ by
    rw [hD_deg i hi]; exact ha i hi
  have hdeg' : L.natDegree < ∑ i ∈ s, (D i).natDegree := by
    simpa [Finset.sum_congr rfl hD_deg] using hdeg
  obtain ⟨A, hA_deg, hA_eq⟩ := exists_partialFraction_proper s D hD_ne hD_deg_pos hcop L hdeg'
  have hA_deg' : ∀ i ∈ s, (A i).natDegree < a i := fun i hi ↦ by
    rw [← hD_deg i hi]
    exact hA_deg i hi
  have hE_eq :
      (algebraMap _ (RatFunc (LaurentSeries ℚ)) L /
        ∏ i ∈ s, (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i)) =
        ∑ i ∈ s,
          algebraMap _ (RatFunc (LaurentSeries ℚ)) (A i) /
            (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i) := by
    have hD_rat : ∀ i, algebraMap _ (RatFunc (LaurentSeries ℚ)) (D i) =
        1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i := by
      intro i
      dsimp only [D]
      rw [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simpa [hD_rat] using hA_eq
  have heval0 : L.eval 0 = ∑ i ∈ s, (A i).eval 0 := by
    have hclear :
        algebraMap _ (RatFunc (LaurentSeries ℚ)) L =
          (∑ i ∈ s,
            algebraMap _ (RatFunc (LaurentSeries ℚ)) (A i) /
              algebraMap _ (RatFunc (LaurentSeries ℚ)) (D i)) *
            ∏ i ∈ s, algebraMap _ (RatFunc (LaurentSeries ℚ)) (D i) := by
      rw [← hA_eq, div_mul_cancel₀]
      exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ RatFunc.algebraMap_ne_zero (hD_ne i hi)
    have hpoly_eq :
        L = ∑ i ∈ s, A i * ∏ j ∈ s.erase i, D j := by
      apply RatFunc.algebraMap_injective (LaurentSeries ℚ)
      rw [hclear, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.mul_prod_erase s _ hi, ← mul_assoc,
        div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (hD_ne i hi)), map_mul, map_prod]
    have hev := congrArg (Polynomial.eval (0 : LaurentSeries ℚ)) hpoly_eq
    change Polynomial.eval 0 L =
      Polynomial.evalRingHom (0 : LaurentSeries ℚ) (∑ i ∈ s, A i * ∏ j ∈ s.erase i, D j) at hev
    rw [map_sum] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change Polynomial.eval 0 (A i * ∏ j ∈ s.erase i, D j) = (A i).eval 0
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hprod1 : (∏ j ∈ s.erase i, (D j).eval 0) = 1 :=
      Finset.prod_eq_one fun j hj ↦ hD_eval0 j (Finset.mem_of_mem_erase hj)
    rw [hprod1, mul_one]
  refine ⟨A, hA_deg', heval0, ?_, ?_⟩
  · have hpf := constTermLambda_partialFraction s 0 0 (k := 1) (by simp) A r a ha hA_deg'
    simp only [map_zero, zero_div, add_zero, zero_add, Polynomial.eval_zero] at hpf
    rw [hE_eq]
    exact hpf
  · have hpf := constTermLambda_partialFraction s 0 0 (k := 1) (by simp) A r a ha hA_deg'
    simp only [map_zero, zero_div, add_zero, zero_add, Polynomial.eval_zero] at hpf
    rw [hE_eq, hpf, heval0, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : (a i : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (ha i hi).ne'
    have htrich : IsSmallMonomial (r i) (a i : ℤ) ↔ ¬ IsLargeMonomial (r i) (a i : ℤ) := by
      constructor
      · intro hs hl
        exact not_isSmallMonomial_and_isLargeMonomial _ _ ⟨hs, hl⟩
      · intro hnl
        rcases isSmallMonomial_or_isLargeMonomial_of_ne_zero
          (show (r i, (a i : ℤ)) ≠ (0, 0) by intro h; exact hai (congrArg Prod.snd h)) with
          hs | hl
        · exact hs
        · exact absurd hl hnl
    by_cases hs : IsSmallMonomial (r i) (a i : ℤ)
    · have hnl : ¬ IsLargeMonomial (r i) (a i : ℤ) := htrich.mp hs
      simp [hs, hnl]
    · have hl : IsLargeMonomial (r i) (a i : ℤ) := by
        by_contra hnl
        exact hs (htrich.mpr hnl)
      simp [hs, hl]

/-- Lemma 2.6: if a proper Elliott rational function `E` satisfies `E|_{λ=0} = 0`
(i.e. `L(0) = 0`), then the sum of all its partial-fraction constant terms vanishes:
`∑_{i ∈ s} A_i(0) = 0`. -/
theorem sum_elliottCoeff_eq_zero {ι : Type*} (s : Finset ι)
    (L : Polynomial (LaurentSeries ℚ)) (r : ι → ℤ) (a : ι → ℕ)
    (ha : ∀ i ∈ s, 0 < a i)
    (hcop : (s : Set ι).Pairwise fun i j ↦
      IsCoprime
        ((1 : Polynomial (LaurentSeries ℚ)) -
          Polynomial.C (HahnSeries.single (r i) 1) * Polynomial.X ^ a i)
        ((1 : Polynomial (LaurentSeries ℚ)) -
          Polynomial.C (HahnSeries.single (r j) 1) * Polynomial.X ^ a j))
    (hdeg : L.natDegree < ∑ i ∈ s, a i) (hL0 : L.eval 0 = 0) :
    ∃ A : ι → Polynomial (LaurentSeries ℚ),
      (∀ i ∈ s, (A i).natDegree < a i) ∧
      (algebraMap _ (RatFunc (LaurentSeries ℚ)) L /
        ∏ i ∈ s, (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i)) =
        ∑ i ∈ s,
          algebraMap _ (RatFunc (LaurentSeries ℚ)) (A i) /
            (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i) ∧
      ∑ i ∈ s, (A i).eval 0 = 0 := by
  classical
  let D : ι → Polynomial (LaurentSeries ℚ) :=
    fun i ↦ (1 : Polynomial (LaurentSeries ℚ)) -
      Polynomial.C (HahnSeries.single (r i) 1) * Polynomial.X ^ a i
  have hD_eval0 : ∀ i ∈ s, (D i).eval 0 = 1 := by
    intro i hi
    have hai : a i ≠ 0 := (ha i hi).ne'
    simp [D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, hai]
  have hD_ne : ∀ i ∈ s, D i ≠ 0 := fun i hi ↦ (binomial_natDegree_and_ne_zero (r i) (ha i hi)).2
  have hD_deg : ∀ i ∈ s, (D i).natDegree = a i :=
    fun i hi ↦ (binomial_natDegree_and_ne_zero (r i) (ha i hi)).1
  have hD_deg_pos : ∀ i ∈ s, 0 < (D i).natDegree := fun i hi ↦ by
    rw [hD_deg i hi]; exact ha i hi
  have hdeg' : L.natDegree < ∑ i ∈ s, (D i).natDegree := by
    simpa [Finset.sum_congr rfl hD_deg] using hdeg
  obtain ⟨A', hA'_deg, hA'_eq⟩ := exists_partialFraction_proper s D hD_ne hD_deg_pos hcop L hdeg'
  have hA'_deg' : ∀ i ∈ s, (A' i).natDegree < a i := fun i hi ↦ by
    rw [← hD_deg i hi]
    exact hA'_deg i hi
  have hE'_eq :
      (algebraMap _ (RatFunc (LaurentSeries ℚ)) L /
        ∏ i ∈ s, (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i)) =
        ∑ i ∈ s,
          algebraMap _ (RatFunc (LaurentSeries ℚ)) (A' i) /
            (1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i) := by
    have hD_rat : ∀ i, algebraMap _ (RatFunc (LaurentSeries ℚ)) (D i) =
        1 - RatFunc.C (HahnSeries.single (r i) 1) * RatFunc.X ^ a i := by
      intro i
      dsimp only [D]
      rw [map_sub, map_one, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simpa [hD_rat] using hA'_eq
  have heval0' : L.eval 0 = ∑ i ∈ s, (A' i).eval 0 := by
    have hclear :
        algebraMap _ (RatFunc (LaurentSeries ℚ)) L =
          (∑ i ∈ s,
            algebraMap _ (RatFunc (LaurentSeries ℚ)) (A' i) /
              algebraMap _ (RatFunc (LaurentSeries ℚ)) (D i)) *
            ∏ i ∈ s, algebraMap _ (RatFunc (LaurentSeries ℚ)) (D i) := by
      rw [← hA'_eq, div_mul_cancel₀]
      exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ RatFunc.algebraMap_ne_zero (hD_ne i hi)
    have hpoly_eq :
        L = ∑ i ∈ s, A' i * ∏ j ∈ s.erase i, D j := by
      apply RatFunc.algebraMap_injective (LaurentSeries ℚ)
      rw [hclear, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.mul_prod_erase s _ hi, ← mul_assoc,
        div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (hD_ne i hi)), map_mul, map_prod]
    have hev := congrArg (Polynomial.eval (0 : LaurentSeries ℚ)) hpoly_eq
    change Polynomial.eval 0 L =
      Polynomial.evalRingHom (0 : LaurentSeries ℚ) (∑ i ∈ s, A' i * ∏ j ∈ s.erase i, D j) at hev
    rw [map_sum] at hev
    rw [hev]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change Polynomial.eval 0 (A' i * ∏ j ∈ s.erase i, D j) = (A' i).eval 0
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hprod1 : (∏ j ∈ s.erase i, (D j).eval 0) = 1 :=
      Finset.prod_eq_one fun j hj ↦ hD_eval0 j (Finset.mem_of_mem_erase hj)
    rw [hprod1, mul_one]
  exact ⟨A', hA'_deg', hE'_eq, by rw [← heval0', hL0]⟩

end Papers.arxiv_2312_10889
