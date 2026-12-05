module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinod Sivadasan, K Vishnu Namboothiri, "On
   an identity of Delange and its application to Cohen-Ramanujan expansions", arXiv:2312.05936,
   https://arxiv.org/abs/2312.05936. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05936.DelangeBound

/-!
# Jordan-Totient Identity and Möbius Evaluation for Cohen–Ramanujan Sums

This module formalizes Cohen's Jordan-totient evaluation of Cohen–Ramanujan sums and the
repaired Möbius inversion evaluation of the generalized-GCD divisor sum from Section 2 and
Section 3 of Vinod Sivadasan and K. Vishnu Namboothiri, *On an identity of Delange and its
application to Cohen-Ramanujan expansions* (`arXiv:2312.05936`), together with explicit
counterexamples on positive integers documenting three source discrepancies in `main.tex`.

## Main declarations

- `Papers.arxiv_2312_05936.int_cohenRamanujanSum_mul_jordanTotient_eq` and
  `Papers.arxiv_2312_05936.cohenRamanujanSum_eq_jordanTotient_div`: Cohen's identity
  $c_r^{(s)}(n) = \frac{J_s(r)\,\mu(m)}{J_s(m)}$ where $m = r / (r^s, n)_s^{1/s}$.
- `Papers.arxiv_2312_05936.jordanTotient_dvd_of_dvd`: divisibility $J_s(d) \mid J_s(r)$ for
  $d \mid r$, $r \neq 0$, and $1 \le s$.
- `Papers.arxiv_2312_05936.mobiusWeightedSum` and
  `Papers.arxiv_2312_05936.literalMobiusWeightedSum`: the Möbius-inverted divisor sum
  $\sum_{d \mid k} 2^{\omega(d^s / (d^s, n)_s)} (d^s, n)_s\,\mu(k / d)$ and its literal source
  variant with $k^s$ in place of $d^s$ inside the summand.
- `Papers.arxiv_2312_05936.mobiusWeightedSum_eq_natAbs_cohenRamanujanSum`: identification of
  `mobiusWeightedSum s k n` with $\lvert c_k^{(s)}(n) \rvert$ via Möbius inversion.
- `Papers.arxiv_2312_05936.mobiusWeightedSum_eq_rat` and
  `Papers.arxiv_2312_05936.mobiusWeightedSum_eq_nat`: repaired evaluation of
  `mobiusWeightedSum s k n` as $J_s(k) / J_s(m)$ when $m = k / (k^s, n)_s^{1/s}$ is squarefree and
  $0$ otherwise.
- `Papers.arxiv_2312_05936.counterexample_eq_crs_jordan`,
  `Papers.arxiv_2312_05936.counterexample_intended_theorem_3_6`,
  `Papers.arxiv_2312_05936.counterexample_intended_theorem_3_6_non_squarefree`, and
  `Papers.arxiv_2312_05936.counterexample_literal_theorem_3_6`: explicit positive-integer
  counterexamples (with nonzero denominators) to the unedited source formulas.

## Source correspondence (`main.tex`)

- `\label{eq:crs-jordan}` (repaired):
  `Papers.arxiv_2312_05936.int_cohenRamanujanSum_mul_jordanTotient_eq`,
  `Papers.arxiv_2312_05936.cohenRamanujanSum_eq_jordanTotient_div`.
- Second theorem of Section 3 (repaired):
  `Papers.arxiv_2312_05936.mobiusWeightedSum_eq_natAbs_cohenRamanujanSum`,
  `Papers.arxiv_2312_05936.mobiusWeightedSum_eq_rat`,
  `Papers.arxiv_2312_05936.mobiusWeightedSum_eq_nat`.

## Formalization Notes

Three mathematical discrepancies in `main.tex` (`arXiv:2312.05936`)
are documented and refuted on explicit positive integers with nonzero denominators:

1. In `\label{eq:crs-jordan}`, the formula is written with $J_s(n)$ in the numerator and
   $m = n / (r, n)$, whereas Cohen's identity has $J_s(r)$ in the numerator and
   $m = r / (r^s, n)_s^{1/s}$ (`counterexample_eq_crs_jordan` at $r = 2, n = 1, s = 1$).
2. In the statement of the second theorem of Section 3, the summand in $S(k, n)$ prints
   $2^{\omega(k^s / (k^s, n)_s)} (k^s, n)_s\,\mu(k/d)$ with $k^s$ instead of $d^s$ (the proof
   immediately uses $d^s$), which causes the sum to vanish identically for $k > 1$
   (`counterexample_literal_theorem_3_6` at $k = 2, n = 2, s = 2$).
3. In the right-hand side and case split of the same theorem, the paper writes $k / (k, n)$ in
   place of $m = k / (k^s, n)_s^{1/s}$, which fails both when $k / (k, n)$ and $m$ are squarefree
   (`counterexample_intended_theorem_3_6` at $k = 2, n = 2, s = 2$) and when $k / (k, n)$ is
   squarefree while $m$ is not (`counterexample_intended_theorem_3_6_non_squarefree` at
   $k = 4, n = 2, s = 2$).
-/

@[expose] public section

namespace Papers.arxiv_2312_05936

open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega ArithmeticFunction.zeta
open PaperLib

/-! ### Cohen's Jordan-Totient Identity and Divisibility -/

section JordanIdentity

private def lhsJordanArith (s n : ℕ) : ArithmeticFunction ℤ where
  toFun r :=
    if r = 0 then 0
    else Int.cohenRamanujanSum s r (n : ℤ) *
      (ArithmeticFunction.jordanTotient s (r / genGcdRoot s (r ^ s) n) : ℤ)
  map_zero' := rfl

private def rhsJordanArith (s n : ℕ) : ArithmeticFunction ℤ where
  toFun r :=
    if r = 0 then 0
    else (ArithmeticFunction.jordanTotient s r : ℤ) * μ (r / genGcdRoot s (r ^ s) n)
  map_zero' := rfl

private lemma genGcdRoot_one_middle {s n : ℕ} (hs : 1 ≤ s) :
    genGcdRoot s 1 n = 1 :=
  genGcdRoot_eq_of_pow_eq hs le_rfl (by rw [one_pow, Nat.genGcd_one_middle hs n])

private lemma isMultiplicative_lhsJordanArith {s n : ℕ} (hs : 1 ≤ s) :
    (lhsJordanArith s n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {a b} ha hb hab ↦ ?_⟩
  · simp [lhsJordanArith, Int.cohenRamanujanSum_one_middle hs, genGcdRoot_one_middle hs]
  · have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [lhsJordanArith, ArithmeticFunction.coe_mk, ite_eq_right hab0,
      ite_eq_right ha, ite_eq_right hb]
    have hga : genGcdRoot s (a ^ s) n ∣ a := genGcdRoot_pow_left_dvd hs ha
    have hgb : genGcdRoot s (b ^ s) n ∣ b := genGcdRoot_pow_left_dvd hs hb
    have hcop_m :
        Nat.Coprime (a / genGcdRoot s (a ^ s) n) (b / genGcdRoot s (b ^ s) n) :=
      (hab.coprime_dvd_left (Nat.div_dvd_of_dvd hga)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hgb)
    rw [genGcdRoot_pow_mul_coprime hs hab, ← Nat.div_mul_div_comm hga hgb,
      Int.cohenRamanujanSum_mul_of_coprime hab (n : ℤ),
      (ArithmeticFunction.isMultiplicative_jordanTotient s).map_mul_of_coprime hcop_m,
      Nat.cast_mul]
    ring

private lemma isMultiplicative_rhsJordanArith {s n : ℕ} (hs : 1 ≤ s) :
    (rhsJordanArith s n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {a b} ha hb hab ↦ ?_⟩
  · simp [rhsJordanArith, genGcdRoot_one_middle hs]
  · have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [rhsJordanArith, ArithmeticFunction.coe_mk, ite_eq_right hab0,
      ite_eq_right ha, ite_eq_right hb]
    have hga : genGcdRoot s (a ^ s) n ∣ a := genGcdRoot_pow_left_dvd hs ha
    have hgb : genGcdRoot s (b ^ s) n ∣ b := genGcdRoot_pow_left_dvd hs hb
    have hcop_m :
        Nat.Coprime (a / genGcdRoot s (a ^ s) n) (b / genGcdRoot s (b ^ s) n) :=
      (hab.coprime_dvd_left (Nat.div_dvd_of_dvd hga)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hgb)
    rw [genGcdRoot_pow_mul_coprime hs hab, ← Nat.div_mul_div_comm hga hgb,
      (ArithmeticFunction.isMultiplicative_jordanTotient s).map_mul_of_coprime hab,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_m, Nat.cast_mul]
    ring

private lemma lhsJordanArith_eq_rhsJordanArith_prime_pow {s p k n : ℕ} (hs : 1 ≤ s)
    (hp : p.Prime) (hn : 1 ≤ n) :
    lhsJordanArith s n (p ^ k) = rhsJordanArith s n (p ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero]
    rw [(isMultiplicative_lhsJordanArith hs).map_one,
      (isMultiplicative_rhsJordanArith hs).map_one]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    have hn0 : n ≠ 0 := by omega
    simp only [lhsJordanArith, rhsJordanArith, ArithmeticFunction.coe_mk, ite_eq_right hpk0]
    set a := min k (n.factorization p / s)
    have ha1 : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
    have hg_eq : genGcdRoot s ((p ^ k) ^ s) n = p ^ a := by
      refine genGcdRoot_eq_of_pow_eq hs ha1 ?_
      rw [genGcd_prime_pow_pow hs hp hn0, ← pow_mul]
    have hak : a ≤ k := min_le_left k _
    have hdiv_eq : p ^ k / p ^ a = p ^ (k - a) := Nat.pow_div hak hp.pos
    rw [hg_eq, hdiv_eq]
    by_cases hk_le : k ≤ n.factorization p / s
    · have ha_eq : a = k := min_eq_left hk_le
      have hks_dvd : ((p ^ (k * s) : ℕ) : ℤ) ∣ (n : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        refine (hp.pow_dvd_iff_le_factorization hn0).mpr ?_
        calc
          k * s ≤ (n.factorization p / s) * s := Nat.mul_le_mul_right s hk_le
          _ ≤ n.factorization p := Nat.div_mul_le_self _ s
      rw [ha_eq, Nat.sub_self, pow_zero, ArithmeticFunction.jordanTotient_one,
        ArithmeticFunction.moebius_apply_one, Int.cohenRamanujanSum_prime_pow hp hk (n : ℤ),
        ite_eq_left hks_dvd, ArithmeticFunction.jordanTotient_apply_prime_pow hp hk0]
      have hps1 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
      rw [Nat.cast_one, mul_one, mul_one, Nat.cast_mul, Nat.cast_sub hps1, Nat.cast_one,
        mul_comm (k - 1) s]
    · have hks_ndvd : ¬ ((p ^ (k * s) : ℕ) : ℤ) ∣ (n : ℤ) := by
        rw [Int.natCast_dvd_natCast]
        intro hdvd
        have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
        have hdiv_le : k ≤ n.factorization p / s := (Nat.le_div_iff_mul_le (by omega)).mpr hle
        exact hk_le hdiv_le
      by_cases hk1_le : k - 1 ≤ n.factorization p / s
      · have ha_eq : a = k - 1 := by omega
        have hsub1 : k - a = 1 := by omega
        have hk1s_dvd : ((p ^ ((k - 1) * s) : ℕ) : ℤ) ∣ (n : ℤ) := by
          rw [Int.natCast_dvd_natCast]
          refine (hp.pow_dvd_iff_le_factorization hn0).mpr ?_
          calc
            (k - 1) * s ≤ (n.factorization p / s) * s := Nat.mul_le_mul_right s hk1_le
            _ ≤ n.factorization p := Nat.div_mul_le_self _ s
        rw [hsub1, pow_one, Int.cohenRamanujanSum_prime_pow hp hk (n : ℤ),
          ite_eq_right hks_ndvd, ite_eq_left hk1s_dvd,
          ArithmeticFunction.jordanTotient_apply_prime hp,
          ArithmeticFunction.moebius_apply_prime hp,
          ArithmeticFunction.jordanTotient_apply_prime_pow hp hk0]
        have hps1 : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
        rw [Nat.cast_sub hps1, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hps1, Nat.cast_one,
          mul_comm s (k - 1)]
        simp_rw [Nat.cast_pow]
        ring
      · have ha_eq : a = n.factorization p / s := min_eq_right (by omega)
        have hk1s_ndvd : ¬ ((p ^ ((k - 1) * s) : ℕ) : ℤ) ∣ (n : ℤ) := by
          rw [Int.natCast_dvd_natCast]
          intro hdvd
          have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
          have hdiv_le : k - 1 ≤ n.factorization p / s :=
            (Nat.le_div_iff_mul_le (by omega)).mpr hle
          exact hk1_le hdiv_le
        have hka0 : k - a ≠ 0 := by omega
        have hka1 : k - a ≠ 1 := by omega
        rw [Int.cohenRamanujanSum_prime_pow hp hk (n : ℤ), ite_eq_right hks_ndvd,
          ite_eq_right hk1s_ndvd, zero_mul,
          ArithmeticFunction.moebius_apply_prime_pow hp hka0, ite_eq_right hka1, mul_zero]

/-- **Cohen's Jordan-totient identity (integer cleared-denominator form)**: for all positive
integers $r, n, s$, letting $m = r / (r^s, n)_s^{1/s}$,
$$c_r^{(s)}(n)\,J_s(m) = J_s(r)\,\mu(m).$$ -/
theorem int_cohenRamanujanSum_mul_jordanTotient_eq {r n s : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hs : 1 ≤ s) :
    Int.cohenRamanujanSum s r (n : ℤ) *
        (ArithmeticFunction.jordanTotient s (r / genGcdRoot s (r ^ s) n) : ℤ) =
      (ArithmeticFunction.jordanTotient s r : ℤ) * μ (r / genGcdRoot s (r ^ s) n) := by
  have hr0 : r ≠ 0 := by omega
  have heq : lhsJordanArith s n = rhsJordanArith s n := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      (isMultiplicative_lhsJordanArith hs) _ (isMultiplicative_rhsJordanArith hs)]
    intro p k hp
    exact lhsJordanArith_eq_rhsJordanArith_prime_pow hs hp hn
  have hr_eq := congrFun (congrArg DFunLike.coe heq) r
  simpa only [lhsJordanArith, rhsJordanArith, ArithmeticFunction.coe_mk, ite_eq_right hr0]
    using hr_eq

/-- **Cohen's Jordan-totient identity (rational form)**: for all positive integers $r, n, s$,
letting $m = r / (r^s, n)_s^{1/s}$,
$$c_r^{(s)}(n) = \frac{J_s(r)\,\mu(m)}{J_s(m)}.$$ -/
theorem cohenRamanujanSum_eq_jordanTotient_div {r n s : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hs : 1 ≤ s) :
    (Int.cohenRamanujanSum s r (n : ℤ) : ℚ) =
      (ArithmeticFunction.jordanTotient s r : ℚ) * (μ (r / genGcdRoot s (r ^ s) n) : ℚ) /
        (ArithmeticFunction.jordanTotient s (r / genGcdRoot s (r ^ s) n) : ℚ) := by
  have hr0 : r ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  set g := genGcdRoot s (r ^ s) n
  set m := r / g
  have hg_pos : 1 ≤ g := genGcdRoot_pos hs (Or.inl (pow_ne_zero s hr0))
  have hg_dvd : g ∣ r := genGcdRoot_pow_left_dvd hs hr0
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hr hg_dvd) hg_pos
  have hJm_pos : 0 < ArithmeticFunction.jordanTotient s m :=
    ArithmeticFunction.jordanTotient_pos hs0 hm_pos.ne'
  have hJm_ne : (ArithmeticFunction.jordanTotient s m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hJm_pos.ne'
  rw [eq_div_iff hJm_ne]
  have hint := congrArg (Int.cast (R := ℚ))
    (int_cohenRamanujanSum_mul_jordanTotient_eq hr hn hs)
  push_cast at hint
  exact hint

/-- **Divisibility of Jordan's totient along divisors**: for $1 \le s$, $d \mid r$, and $r \neq 0$,
$J_s(d) \mid J_s(r)$. -/
theorem jordanTotient_dvd_of_dvd {s d r : ℕ} (hs : 1 ≤ s) (hdr : d ∣ r) (hr : r ≠ 0) :
    ArithmeticFunction.jordanTotient s d ∣ ArithmeticFunction.jordanTotient s r := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hr hdr
  rw [(ArithmeticFunction.isMultiplicative_jordanTotient (s' + 1)).multiplicative_factorization
      _ hd0,
    (ArithmeticFunction.isMultiplicative_jordanTotient (s' + 1)).multiplicative_factorization
      _ hr,
    Finsupp.prod, Finsupp.prod, Nat.support_factorization, Nat.support_factorization]
  have hsub : d.primeFactors ⊆ r.primeFactors := Nat.primeFactors_mono hdr hr
  rw [← Finset.union_sdiff_of_subset hsub, Finset.prod_union Finset.disjoint_sdiff]
  refine dvd_mul_of_dvd_left (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_) _
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hd_pos : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hle : d.factorization p ≤ r.factorization p :=
    (Nat.factorization_le_iff_dvd hd0 hr).mpr hdr p
  have hr_pos : r.factorization p ≠ 0 := by omega
  rw [ArithmeticFunction.jordanTotient_apply_prime_pow hp_prime hd_pos,
    ArithmeticFunction.jordanTotient_apply_prime_pow hp_prime hr_pos]
  exact mul_dvd_mul_right (pow_dvd_pow p (Nat.mul_le_mul_left (s' + 1) (by omega))) _

end JordanIdentity

/-! ### Möbius-Weighted Divisor Sums and Repaired Evaluation -/

section MobiusEvaluation

/-- The Möbius-weighted divisor sum
$$\sum_{d \mid k} 2^{\omega(d^s / (d^s, n)_s)} (d^s, n)_s\,\mu(k / d).$$ -/
def mobiusWeightedSum (s k n : ℕ) : ℤ :=
  ∑ d ∈ k.divisors,
    (2 : ℤ) ^ (d ^ s / Nat.genGcd s (d ^ s) n).primeFactors.card *
      (Nat.genGcd s (d ^ s) n : ℤ) * μ (k / d)

/-- Definitional unfolding of `mobiusWeightedSum`. -/
theorem mobiusWeightedSum_def (s k n : ℕ) :
    mobiusWeightedSum s k n =
      ∑ d ∈ k.divisors,
        (2 : ℤ) ^ (d ^ s / Nat.genGcd s (d ^ s) n).primeFactors.card *
          (Nat.genGcd s (d ^ s) n : ℤ) * μ (k / d) :=
  rfl

/-- The literal source variant of the Möbius-weighted divisor sum with $k^s$ in place of $d^s$
inside the summand:
$$\sum_{d \mid k} 2^{\omega(k^s / (k^s, n)_s)} (k^s, n)_s\,\mu(k / d).$$ -/
def literalMobiusWeightedSum (s k n : ℕ) : ℤ :=
  ∑ d ∈ k.divisors,
    (2 : ℤ) ^ (k ^ s / Nat.genGcd s (k ^ s) n).primeFactors.card *
      (Nat.genGcd s (k ^ s) n : ℤ) * μ (k / d)

/-- Definitional unfolding of `literalMobiusWeightedSum`. -/
theorem literalMobiusWeightedSum_def (s k n : ℕ) :
    literalMobiusWeightedSum s k n =
      ∑ d ∈ k.divisors,
        (2 : ℤ) ^ (k ^ s / Nat.genGcd s (k ^ s) n).primeFactors.card *
          (Nat.genGcd s (k ^ s) n : ℤ) * μ (k / d) :=
  rfl

/-- **Möbius inversion of the Grytczuk-type divisor sum**: for all positive integers $k, s, n$,
$$\sum_{d \mid k} 2^{\omega(d^s / (d^s, n)_s)} (d^s, n)_s\,\mu(k / d) =
\lvert c_k^{(s)}(n) \rvert.$$ -/
theorem mobiusWeightedSum_eq_natAbs_cohenRamanujanSum {k s n : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hn : 1 ≤ n) :
    mobiusWeightedSum s k n = ((Int.cohenRamanujanSum s k (n : ℤ)).natAbs : ℤ) := by
  let f : ℕ → ℤ := fun d ↦ ((Int.cohenRamanujanSum s d (n : ℤ)).natAbs : ℤ)
  let g : ℕ → ℤ := fun d ↦
    (2 : ℤ) ^ (d ^ s / Nat.genGcd s (d ^ s) n).primeFactors.card * (Nat.genGcd s (d ^ s) n : ℤ)
  have hsum : ∀ d, 0 < d → ∑ q ∈ d.divisors, f q = g d := by
    intro d hd
    have hnat := congrArg (Nat.cast (R := ℤ))
      (sum_divisors_natAbs_cohenRamanujanSum (k := d) hd hs hn)
    rw [Nat.cast_sum] at hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat
    exact hnat
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum) k hk
  simp only [Int.cast_id] at hinv
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ μ x * g y)] at hinv
  rw [mobiusWeightedSum_def]
  exact (Finset.sum_congr rfl fun d _ ↦ mul_comm _ _).trans hinv

/-- **Repaired Möbius divisor-sum evaluation (integer form)**: for all positive integers
$k, n, s$, letting $m = k / (k^s, n)_s^{1/s}$,
$$\sum_{d \mid k} 2^{\omega(d^s / (d^s, n)_s)} (d^s, n)_s\,\mu(k / d) =
\begin{cases} J_s(k) / J_s(m) & \text{if } m \text{ is squarefree}, \\ 0 & \text{otherwise.}
\end{cases}$$ -/
theorem mobiusWeightedSum_eq_nat {k n s : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    mobiusWeightedSum s k n =
      if Squarefree (k / genGcdRoot s (k ^ s) n) then
        ((ArithmeticFunction.jordanTotient s k /
          ArithmeticFunction.jordanTotient s (k / genGcdRoot s (k ^ s) n) : ℕ) : ℤ)
      else 0 := by
  rw [mobiusWeightedSum_eq_natAbs_cohenRamanujanSum hk hs hn]
  have hk0 : k ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  set g := genGcdRoot s (k ^ s) n
  set m := k / g
  have hg_pos : 1 ≤ g := genGcdRoot_pos hs (Or.inl (pow_ne_zero s hk0))
  have hg_dvd : g ∣ k := genGcdRoot_pow_left_dvd hs hk0
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hk hg_dvd) hg_pos
  have hJm_pos : 0 < ArithmeticFunction.jordanTotient s m :=
    ArithmeticFunction.jordanTotient_pos hs0 hm_pos.ne'
  have habs := congrArg Int.natAbs (int_cohenRamanujanSum_mul_jordanTotient_eq hk hn hs)
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
  by_cases hsq : Squarefree m
  · rw [ite_eq_left hsq]
    have hmu_sq : (μ m) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_sq, ite_eq_left hsq]
    have hmu_abs : (μ m).natAbs = 1 := by
      have h := congrArg Int.natAbs hmu_sq
      rw [Int.natAbs_pow] at h
      simpa [sq] using h
    rw [hmu_abs, mul_one] at habs
    rw [← habs, Nat.mul_div_cancel _ hJm_pos]
  · rw [ite_eq_right hsq]
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.natAbs_zero, mul_zero,
      mul_eq_zero] at habs
    have hzero : (Int.cohenRamanujanSum s k (n : ℤ)).natAbs = 0 :=
      habs.resolve_right hJm_pos.ne'
    rw [hzero, Nat.cast_zero]

/-- **Repaired Möbius divisor-sum evaluation (rational form)**: for all positive integers
$k, n, s$, letting $m = k / (k^s, n)_s^{1/s}$,
$$\sum_{d \mid k} 2^{\omega(d^s / (d^s, n)_s)} (d^s, n)_s\,\mu(k / d) =
\begin{cases} \frac{J_s(k)}{J_s(m)} & \text{if } m \text{ is squarefree}, \\ 0 & \text{otherwise.}
\end{cases}$$ -/
theorem mobiusWeightedSum_eq_rat {k n s : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (mobiusWeightedSum s k n : ℚ) =
      if Squarefree (k / genGcdRoot s (k ^ s) n) then
        (ArithmeticFunction.jordanTotient s k : ℚ) /
          (ArithmeticFunction.jordanTotient s (k / genGcdRoot s (k ^ s) n) : ℚ)
      else 0 := by
  have hnat := congrArg (Int.cast (R := ℚ)) (mobiusWeightedSum_eq_nat hk hn hs)
  rw [hnat]
  have hk0 : k ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  set g := genGcdRoot s (k ^ s) n
  set m := k / g
  have hg_pos : 1 ≤ g := genGcdRoot_pos hs (Or.inl (pow_ne_zero s hk0))
  have hg_dvd : g ∣ k := genGcdRoot_pow_left_dvd hs hk0
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hk hg_dvd) hg_pos
  have hm_dvd : m ∣ k := Nat.div_dvd_of_dvd hg_dvd
  by_cases hsq : Squarefree m
  · rw [ite_eq_left hsq, ite_eq_left hsq, Int.cast_natCast]
    have hdvd : ArithmeticFunction.jordanTotient s m ∣ ArithmeticFunction.jordanTotient s k :=
      jordanTotient_dvd_of_dvd hs hm_dvd hk0
    have hJm_ne : (ArithmeticFunction.jordanTotient s m : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ArithmeticFunction.jordanTotient_pos hs0 hm_pos.ne').ne'
    exact Nat.cast_div hdvd hJm_ne
  · rw [ite_eq_right hsq, ite_eq_right hsq, Int.cast_zero]

end MobiusEvaluation

/-! ### Explicit Counterexamples to Unedited Source Formulas -/

section Counterexamples

private lemma literalMobiusWeightedSum_eq_zero_of_one_lt {s k n : ℕ} (hk : 1 < k) :
    literalMobiusWeightedSum s k n = 0 := by
  have hzeta := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) k
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply,
    ite_eq_right hk.ne'] at hzeta
  rw [literalMobiusWeightedSum_def, ← Finset.mul_sum,
    Nat.sum_div_divisors k (fun d ↦ μ d), hzeta, mul_zero]

private lemma genGcd_two_pow_two_eq_one (m : ℕ) : Nat.genGcd 2 m 2 = 1 := by
  rw [Nat.genGcd_eq_one_iff_prime (by decide)]
  intro p hp ⟨_, hp2⟩
  have h4 : 4 ≤ p ^ 2 := by
    have hp2_le : 2 ≤ p := hp.two_le
    nlinarith
  have hle : p ^ 2 ≤ 2 := Nat.le_of_dvd (by decide) hp2
  omega

/-- Counterexample on positive integers $(r, n, s) = (2, 1, 1)$ with nonzero denominator to the
unedited Jordan-totient formula $c_r^{(s)}(n) = J_s(n)\,\mu(m) / J_s(m)$ with
$m = n / \gcd(r, n)$: the denominator is $J_1(1) = 1 \neq 0$, while $c_2^{(1)}(1) = -1 \neq 1$.
-/
theorem counterexample_eq_crs_jordan :
    let r := 2
    let n := 1
    let s := 1
    let m := n / Nat.gcd r n
    1 ≤ r ∧ 1 ≤ n ∧ 1 ≤ s ∧
      (ArithmeticFunction.jordanTotient s m : ℚ) ≠ 0 ∧
      (Int.cohenRamanujanSum s r (n : ℤ) : ℚ) ≠
        (ArithmeticFunction.jordanTotient s n : ℚ) * (μ m : ℚ) /
          (ArithmeticFunction.jordanTotient s m : ℚ) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · have hm : 1 / Nat.gcd 2 1 = 1 := by decide
    rw [hm, ArithmeticFunction.jordanTotient_one, Nat.cast_one]
    exact one_ne_zero
  · have hm : 1 / Nat.gcd 2 1 = 1 := by decide
    have hcrs : Int.cohenRamanujanSum 1 2 ((1 : ℕ) : ℤ) = -1 := by
      rw [Int.cohenRamanujanSum_prime Nat.prime_two]
      norm_num
    rw [hm, hcrs, ArithmeticFunction.jordanTotient_one, ArithmeticFunction.moebius_apply_one]
    norm_num

/-- Counterexample on positive integers $(k, n, s) = (2, 2, 2)$ with nonzero denominator to the
intended Möbius evaluation formula with $m = k / \gcd(k, n)$: here $m = 1$ is squarefree and
$J_2(1) = 1 \neq 0$, while the Möbius-weighted sum equals $1$ whereas $J_2(2) / J_2(1) = 3$. -/
theorem counterexample_intended_theorem_3_6 :
    let k := 2
    let n := 2
    let s := 2
    let m := k / Nat.gcd k n
    1 ≤ k ∧ 1 ≤ n ∧ 1 ≤ s ∧
      Squarefree m ∧
      (ArithmeticFunction.jordanTotient s m : ℚ) ≠ 0 ∧
      (mobiusWeightedSum s k n : ℚ) ≠
        if Squarefree m then
          (ArithmeticFunction.jordanTotient s k : ℚ) /
            (ArithmeticFunction.jordanTotient s m : ℚ)
        else 0 := by
  have hm : 2 / Nat.gcd 2 2 = 1 := by decide
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [hm]
    exact squarefree_one
  · rw [hm, ArithmeticFunction.jordanTotient_one, Nat.cast_one]
    exact one_ne_zero
  · have hcrs : Int.cohenRamanujanSum 2 2 ((2 : ℕ) : ℤ) = -1 :=
      Int.cohenRamanujanSum_two_two_two
    have hsum : mobiusWeightedSum 2 2 2 = 1 := by
      rw [mobiusWeightedSum_eq_natAbs_cohenRamanujanSum (by decide) (by decide) (by decide),
        hcrs]
      rfl
    rw [hm, hsum, ite_eq_left squarefree_one, ArithmeticFunction.jordanTotient_one,
      ArithmeticFunction.jordanTotient_apply_prime Nat.prime_two]
    norm_num

/-- Counterexample on positive integers $(k, n, s) = (4, 2, 2)$ with nonzero denominator showing
that $k / \gcd(k, n) = 2$ can be squarefree while the true parameter $k / (k^s, n)_s^{1/s} = 4$
is not squarefree: here $J_2(2) = 3 \neq 0$, the Möbius-weighted sum equals $0$, and
$J_2(4) / J_2(2) = 4$. -/
theorem counterexample_intended_theorem_3_6_non_squarefree :
    let k := 4
    let n := 2
    let s := 2
    let m := k / Nat.gcd k n
    1 ≤ k ∧ 1 ≤ n ∧ 1 ≤ s ∧
      Squarefree m ∧
      ¬ Squarefree (k / genGcdRoot s (k ^ s) n) ∧
      (ArithmeticFunction.jordanTotient s m : ℚ) ≠ 0 ∧
      (mobiusWeightedSum s k n : ℚ) ≠
        if Squarefree m then
          (ArithmeticFunction.jordanTotient s k : ℚ) /
            (ArithmeticFunction.jordanTotient s m : ℚ)
        else 0 := by
  have hm : 4 / Nat.gcd 4 2 = 2 := by decide
  have hg : genGcdRoot 2 (4 ^ 2) 2 = 1 :=
    genGcdRoot_eq_of_pow_eq (by decide) le_rfl (by rw [one_pow, genGcd_two_pow_two_eq_one])
  have hm' : 4 / genGcdRoot 2 (4 ^ 2) 2 = 4 := by
    rw [hg, Nat.div_one]
  have hnsf4 : ¬ Squarefree 4 :=
    fun h ↦ Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two dvd_rfl
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    exact Nat.prime_two.squarefree
  · rw [hm']
    exact hnsf4
  · rw [hm, ArithmeticFunction.jordanTotient_apply_prime Nat.prime_two]
    norm_num
  · have hsum : mobiusWeightedSum 2 4 2 = 0 := by
      rw [mobiusWeightedSum_eq_nat (by decide) (by decide) (by decide), hm', ite_eq_right hnsf4]
    have hJ4 : ArithmeticFunction.jordanTotient 2 4 = 12 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl,
        ArithmeticFunction.jordanTotient_apply_prime_pow Nat.prime_two (by decide)]
      norm_num
    rw [hm, hsum, ite_eq_left Nat.prime_two.squarefree, hJ4,
      ArithmeticFunction.jordanTotient_apply_prime Nat.prime_two]
    norm_num

/-- Counterexample on positive integers $(k, n, s) = (2, 2, 2)$ with nonzero denominators to the
literal source sum with $k^s$ in place of $d^s$: the literal sum vanishes ($0$), whereas both
the stated ratio $J_2(2) / J_2(1) = 3$ and the repaired ratio $J_2(2) / J_2(2) = 1$ are nonzero.
-/
theorem counterexample_literal_theorem_3_6 :
    let k := 2
    let n := 2
    let s := 2
    let m := k / Nat.gcd k n
    let m' := k / genGcdRoot s (k ^ s) n
    1 ≤ k ∧ 1 ≤ n ∧ 1 ≤ s ∧
      (ArithmeticFunction.jordanTotient s m : ℚ) ≠ 0 ∧
      (ArithmeticFunction.jordanTotient s m' : ℚ) ≠ 0 ∧
      (literalMobiusWeightedSum s k n : ℚ) ≠
        (if Squarefree m then
          (ArithmeticFunction.jordanTotient s k : ℚ) /
            (ArithmeticFunction.jordanTotient s m : ℚ)
        else 0) ∧
      (literalMobiusWeightedSum s k n : ℚ) ≠
        (if Squarefree m' then
          (ArithmeticFunction.jordanTotient s k : ℚ) /
            (ArithmeticFunction.jordanTotient s m' : ℚ)
        else 0) := by
  have hm : 2 / Nat.gcd 2 2 = 1 := by decide
  have hg : genGcdRoot 2 (2 ^ 2) 2 = 1 :=
    genGcdRoot_eq_of_pow_eq (by decide) le_rfl (by rw [one_pow, genGcd_two_pow_two_eq_one])
  have hm' : 2 / genGcdRoot 2 (2 ^ 2) 2 = 2 := by
    rw [hg, Nat.div_one]
  have hlit : literalMobiusWeightedSum 2 2 2 = 0 :=
    literalMobiusWeightedSum_eq_zero_of_one_lt (by decide)
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hm, ArithmeticFunction.jordanTotient_one, Nat.cast_one]
    exact one_ne_zero
  · rw [hm', ArithmeticFunction.jordanTotient_apply_prime Nat.prime_two]
    norm_num
  · rw [hm, hlit, ite_eq_left squarefree_one, ArithmeticFunction.jordanTotient_one,
      ArithmeticFunction.jordanTotient_apply_prime Nat.prime_two]
    norm_num
  · rw [hm', hlit, ite_eq_left Nat.prime_two.squarefree,
      ArithmeticFunction.jordanTotient_apply_prime Nat.prime_two]
    norm_num

end Counterexamples

end Papers.arxiv_2312_05936
