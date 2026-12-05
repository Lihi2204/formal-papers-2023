module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "Some new primality
   criteria based on Lucas sequences", arXiv:2306.13638 (v1), https://arxiv.org/abs/2306.13638.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LehmerSequence.RealPrimitiveDivisor
public import PaperLib.NumberTheory.LucasLehmer.ModPrime
public import Papers.arxiv_2306_13638.Basic

/-!
# Carmichael's Primitive Divisor Theorem and Legendre-Index Divisibility

Formalizes Theorems 4.4 and 4.5 of Konstantinos Gaitanas, *Some new primality criteria based on
Lucas sequences* (`arXiv:2306.13638v1`) under standard Lean axioms:

- **Sequence bridges**: exact identifications between `LinearRecurrence.lucasU`, `lucasSeqInt`,
  and `LucasSequence.lucasU`.
- **Theorem 4.4** (`\label{theore}`, Carmichael's 1913 primitive prime divisor theorem,
  `exists_prime_dvd_lucasU_and_forall_lt_not_dvd_of_real`): for any real Lucas pair
  `(γ, δ, P, Q)` with `P ^ 2 - 4 * Q > 0` and any index `n ≥ 3` with `n ≠ 6` (excluding
  `(P, Q) = (1, -1)` and `(-1, -1)` at `n = 12`), `U_n(P, Q)` admits a prime divisor `p` such that
  `p ∤ U_m(P, Q)` for every `1 ≤ m < n`, together with the Fibonacci
  (`exists_prime_dvd_fib_of_ne_six_twelve`, `n ≠ 6, 12`) and Mersenne
  (`exists_prime_dvd_mersenne_of_ne_six`, `2 ^ n - 1`, `n ≠ 6`) specializations.
- **Theorem 4.5** (`\label{theorem}`, `prime_dvd_fib_sub_legendreSym`): for any odd prime `p`,
  `p ∣ F_{p - (5 / p)}`, whence any primitive prime divisor `p` of `F_n` (`n ≥ 3`) satisfies
  `n - 1 ≤ p` (`sub_one_le_prime_of_fib_primitive`).
-/

public section

namespace Papers.arxiv_2306_13638

open LinearRecurrence

/-! ### Lucas Sequence Bridges -/

/-- Exact identification between `LinearRecurrence.lucasU` and `lucasSeqInt`. -/
theorem lucasU_eq_lucasSeqInt (P Q : ℤ) (n : ℕ) : lucasU P Q n = lucasSeqInt P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    rw [lucasU_add_two, lucasSeqInt_add_two, ih0, ih1]

namespace LucasSequence

@[expose]
def lucasU {R : Type*} [CommRing R] (p q : R) : ℕ → R :=
  LinearRecurrence.lucasU p q

theorem lucasU_add_two {R : Type*} [CommRing R] (p q : R) (n : ℕ) :
    lucasU p q (n + 2) = p * lucasU p q (n + 1) - q * lucasU p q n :=
  LinearRecurrence.lucasU_add_two p q n

end LucasSequence

/-- Exact identification between `LinearRecurrence.lucasU` and `LucasSequence.lucasU`. -/
theorem lucasU_eq_lucasSequence_lucasU (P Q : ℤ) (n : ℕ) :
    lucasU P Q n = LucasSequence.lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    rw [lucasU_add_two, LucasSequence.lucasU_add_two, ih0, ih1]

/-! ### Small-Index Extrinsic and Cyclotomic Bounds (`3 ≤ n ≤ 12`, `n ≠ 6`) -/

private def extBound : ℕ → ℕ
  | 8 => 2
  | 9 => 3
  | 10 => 2
  | 12 => 6
  | _ => 1

private lemma not_dvd_Q_of_dvd_P {p : ℕ} {P Q : ℤ} (hp : p.Prime) (hPQ : IsCoprime P Q)
    (hpP : (p : ℤ) ∣ P) : ¬ (p : ℤ) ∣ Q := fun hpQ ↦
  hp.not_dvd_one
    ((Int.isCoprime_iff_nat_coprime.mp hPQ).gcd_eq_one ▸
      Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpP))
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpQ)))

private lemma not_dvd_disc_of_dvd_P {p : ℕ} {P Q : ℤ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hcop : Nat.Coprime p Q.natAbs) (hpP : (p : ℤ) ∣ P) :
    ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q := by
  intro hd
  have h4Q : (p : ℤ) ∣ 4 * Q := by
    have := dvd_sub (dvd_pow hpP two_ne_zero) hd
    rwa [sub_sub_cancel] at this
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h4Q with hp4 | hpQ
  · exact hp_odd (((Nat.dvd_prime Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (n := 2)
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp4)))).resolve_left hp.ne_one)
  · exact hp.not_dvd_one (hcop.gcd_eq_one ▸
      Nat.dvd_gcd dvd_rfl (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hpQ)))

private lemma exists_prime_dvd_ne_of_factorization_le_one {m q : ℕ} (hm_ne : m ≠ 0)
    (hq : q.Prime) (hfac : m.factorization q ≤ 1) (hgt : q < m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ≠ q := by
  by_contra! hall
  have hpow : m = q ^ m.factorization q := by
    refine Nat.eq_of_factorization_eq hm_ne (pow_ne_zero _ hq.ne_zero) fun r ↦ ?_
    by_cases hr : r.Prime
    · rcases eq_or_ne r q with rfl | hrq
      · rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization_self, mul_one]
      · have hndvd : ¬ r ∣ m := fun hd ↦ hrq (hall r hr hd)
        have hndvdq : ¬ r ∣ q := fun hd ↦
          hrq (((Nat.dvd_prime hq).mp hd).resolve_left hr.ne_one)
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hndvdq, mul_zero]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  have hle : q ^ m.factorization q ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos hfac
  rw [pow_one] at hle
  omega

private lemma lehmerSeqInt_eval_small (c₁ c₂ : ℤ) :
    lehmerSeqInt c₁ c₂ 3 = c₁ - c₂ ∧
    lehmerSeqInt c₁ c₂ 4 = c₁ - 2 * c₂ ∧
    lehmerSeqInt c₁ c₂ 5 = c₁ ^ 2 - 3 * c₁ * c₂ + c₂ ^ 2 ∧
    lehmerSeqInt c₁ c₂ 6 = (c₁ - c₂) * (c₁ - 3 * c₂) ∧
    lehmerSeqInt c₁ c₂ 7 = c₁ ^ 3 - 5 * c₁ ^ 2 * c₂ + 6 * c₁ * c₂ ^ 2 - c₂ ^ 3 ∧
    lehmerSeqInt c₁ c₂ 8 = (c₁ - 2 * c₂) * ((c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2) ∧
    lehmerSeqInt c₁ c₂ 9 = (c₁ - c₂) * (c₁ ^ 3 - 6 * c₁ ^ 2 * c₂ + 9 * c₁ * c₂ ^ 2 - c₂ ^ 3) ∧
    lehmerSeqInt c₁ c₂ 10 = lehmerSeqInt c₁ c₂ 5 * (c₁ ^ 2 - 5 * c₁ * c₂ + 5 * c₂ ^ 2) ∧
    lehmerSeqInt c₁ c₂ 11 =
      c₁ ^ 5 - 9 * c₁ ^ 4 * c₂ + 28 * c₁ ^ 3 * c₂ ^ 2 - 35 * c₁ ^ 2 * c₂ ^ 3 +
        15 * c₁ * c₂ ^ 4 - c₂ ^ 5 := by
  have u3 : lehmerSeqInt c₁ c₂ 3 = c₁ - c₂ := lehmerSeqInt_three c₁ c₂
  have u4 : lehmerSeqInt c₁ c₂ 4 = c₁ - 2 * c₂ := lehmerSeqInt_four c₁ c₂
  have u5 : lehmerSeqInt c₁ c₂ 5 = c₁ ^ 2 - 3 * c₁ * c₂ + c₂ ^ 2 := by
    rw [lehmerSeqInt_add_two_of_odd _ _ (n := 3) (by decide), u4, u3]; ring
  have u6 : lehmerSeqInt c₁ c₂ 6 = (c₁ - c₂) * (c₁ - 3 * c₂) := by
    rw [lehmerSeqInt_add_two_of_even _ _ (n := 4) (by decide), u5, u4]; ring
  have u7 : lehmerSeqInt c₁ c₂ 7 = c₁ ^ 3 - 5 * c₁ ^ 2 * c₂ + 6 * c₁ * c₂ ^ 2 - c₂ ^ 3 := by
    rw [lehmerSeqInt_add_two_of_odd _ _ (n := 5) (by decide), u6, u5]; ring
  have u8 : lehmerSeqInt c₁ c₂ 8 = (c₁ - 2 * c₂) * ((c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2) := by
    rw [lehmerSeqInt_add_two_of_even _ _ (n := 6) (by decide), u7, u6]; ring
  have u9 : lehmerSeqInt c₁ c₂ 9 =
      (c₁ - c₂) * (c₁ ^ 3 - 6 * c₁ ^ 2 * c₂ + 9 * c₁ * c₂ ^ 2 - c₂ ^ 3) := by
    rw [lehmerSeqInt_add_two_of_odd _ _ (n := 7) (by decide), u8, u7]; ring
  have u10 : lehmerSeqInt c₁ c₂ 10 =
      lehmerSeqInt c₁ c₂ 5 * (c₁ ^ 2 - 5 * c₁ * c₂ + 5 * c₂ ^ 2) := by
    rw [lehmerSeqInt_add_two_of_even _ _ (n := 8) (by decide), u9, u8, u5]; ring
  have u11 : lehmerSeqInt c₁ c₂ 11 =
      c₁ ^ 5 - 9 * c₁ ^ 4 * c₂ + 28 * c₁ ^ 3 * c₂ ^ 2 - 35 * c₁ ^ 2 * c₂ ^ 3 +
        15 * c₁ * c₂ ^ 4 - c₂ ^ 5 := by
    rw [lehmerSeqInt_add_two_of_odd _ _ (n := 9) (by decide), u10, u9, u5]; ring
  exact ⟨u3, u4, u5, u6, u7, u8, u9, u10, u11⟩

private lemma lehmerCyclotomicInt_three_eq {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 3 = c₁ - c₂ := by
  have hprod := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
    (c₁ := c₁) (c₂ := c₂) ζ η (n := 3) (by decide)
  have hd : (3 : ℕ).divisors = {1, 3} := by decide
  rw [hd, Finset.prod_pair (by decide), lehmerCyclotomicInt_one, one_mul,
    lehmerSeqInt_three] at hprod
  exact hprod

private lemma lehmerCyclotomicInt_four_eq {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 4 = c₁ - 2 * c₂ := by
  have hprod := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
    (c₁ := c₁) (c₂ := c₂) ζ η (n := 4) (by decide)
  have hd : (4 : ℕ).divisors = {1, 2, 4} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    lehmerCyclotomicInt_one, lehmerCyclotomicInt_two, one_mul, one_mul,
    lehmerSeqInt_four] at hprod
  exact hprod

private lemma lehmerCyclotomicInt_eight_eq {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 8 = (c₁ - 2 * c₂) ^ 2 - 2 * c₂ ^ 2 := by
  have hprod := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
    (c₁ := c₁) (c₂ := c₂) ζ η (n := 8) (by decide)
  have hd : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
  rw [hd, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
    one_mul, one_mul, lehmerCyclotomicInt_four_eq (ζ := ζ) (η := η),
    (lehmerSeqInt_eval_small c₁ c₂).2.2.2.2.2.1] at hprod
  have hne : c₁ - 2 * c₂ ≠ 0 :=
    lehmerCyclotomicInt_four_eq (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) ▸
      IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 4
  exact mul_left_cancel₀ hne hprod

private lemma lehmerCyclotomicInt_twelve_eq {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂] :
    lehmerCyclotomicInt c₁ c₂ 12 = c₁ ^ 2 - 4 * c₁ * c₂ + c₂ ^ 2 := by
  obtain ⟨_, _, _, u6, _, _, _, u10, u11⟩ := lehmerSeqInt_eval_small c₁ c₂
  have h6 : lehmerCyclotomicInt c₁ c₂ 6 = c₁ - 3 * c₂ := by
    have hprod6 := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := c₁) (c₂ := c₂) ζ η (n := 6) (by decide)
    have hd6 : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
    rw [hd6, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide), lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
      one_mul, one_mul,
      lehmerCyclotomicInt_three_eq (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂), u6] at hprod6
    have hne3 : c₁ - c₂ ≠ 0 :=
      lehmerCyclotomicInt_three_eq (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) ▸
        IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 3
    exact mul_left_cancel₀ hne3 hprod6
  have hprod12 := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
    (c₁ := c₁) (c₂ := c₂) ζ η (n := 12) (by decide)
  have hd12 : (12 : ℕ).divisors = {1, 2, 3, 4, 6, 12} := by decide
  rw [hd12, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide), lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
    one_mul, one_mul,
    lehmerCyclotomicInt_three_eq (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂),
    lehmerCyclotomicInt_four_eq (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂), h6,
    lehmerSeqInt_add_two_of_even _ _ (n := 10) (by decide), u11, u10] at hprod12
  have hfac12 : (c₁ ^ 5 - 9 * c₁ ^ 4 * c₂ + 28 * c₁ ^ 3 * c₂ ^ 2 -
      35 * c₁ ^ 2 * c₂ ^ 3 + 15 * c₁ * c₂ ^ 4 - c₂ ^ 5) -
      c₂ * (lehmerSeqInt c₁ c₂ 5 * (c₁ ^ 2 - 5 * c₁ * c₂ + 5 * c₂ ^ 2)) =
      (c₁ - c₂) * ((c₁ - 2 * c₂) * ((c₁ - 3 * c₂) * (c₁ ^ 2 - 4 * c₁ * c₂ + c₂ ^ 2))) := by
    rw [(lehmerSeqInt_eval_small c₁ c₂).2.2.1]; ring
  rw [hfac12] at hprod12
  have hne3 : c₁ - c₂ ≠ 0 :=
    lehmerCyclotomicInt_three_eq (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) ▸
      IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 3
  have hne4 : c₁ - 2 * c₂ ≠ 0 :=
    lehmerCyclotomicInt_four_eq (ζ := ζ) (η := η) (c₁ := c₁) (c₂ := c₂) ▸
      IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 4
  have hne6 : c₁ - 3 * c₂ ≠ 0 := h6 ▸ IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 6
  exact mul_left_cancel₀ hne6 (mul_left_cancel₀ hne4 (mul_left_cancel₀ hne3 hprod12))

private lemma not_four_dvd_lehmerCyclotomicInt_sq_eight {γ δ : ℂ} {P Q : ℤ}
    [h : IsLucasPair γ δ P Q] : ¬ (4 : ℤ) ∣ lehmerCyclotomicInt (P ^ 2) Q 8 := by
  obtain ⟨ζ, η, _, hL⟩ := h.exists_isLehmerPair
  have : IsLehmerPair ζ η (P ^ 2) Q := hL
  rw [lehmerCyclotomicInt_eight_eq (ζ := ζ) (η := η)]
  rintro ⟨k, hk⟩
  have h2_sq : (2 : ℤ) ∣ (P ^ 2 - 2 * Q) ^ 2 := ⟨2 * k + Q ^ 2, by linear_combination hk⟩
  have h2_sub : (2 : ℤ) ∣ P ^ 2 - 2 * Q :=
    (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_sq
  have h2_P2 : (2 : ℤ) ∣ P ^ 2 := by
    obtain ⟨m, hm⟩ := h2_sub
    exact ⟨m + Q, by linarith⟩
  have h2P : (2 : ℤ) ∣ P := (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2_P2
  have h2Q := not_dvd_Q_of_dvd_P Nat.prime_two h.coprime h2P
  obtain ⟨a, rfl⟩ := h2P
  obtain ⟨b, rfl⟩ := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2Q)
  have hmod : ((2 * a) ^ 2 - 2 * (2 * b + 1)) ^ 2 - 2 * (2 * b + 1) ^ 2 =
      4 * ((2 * a ^ 2 - 2 * b - 1) ^ 2 - 2 * b ^ 2 - 2 * b) - 2 := by ring
  omega

private lemma lehmerExtrinsicFactor_dvd_extBound {ζ η : ℂ} {c₁ c₂ : ℤ}
    [IsLehmerPair ζ η c₁ c₂] {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n ≤ 12) (hn6 : n ≠ 6)
    (h8 : n = 8 → ¬ (4 : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ 8) :
    lehmerExtrinsicFactor c₁ c₂ n ∣ extBound n := by
  have hlam_ne : lehmerExtrinsicFactor c₁ c₂ n ≠ 0 :=
    Nat.ne_of_gt (IsLehmerPair.lehmerExtrinsicFactor_pos ζ η n)
  have hext_ne : extBound n ≠ 0 := by interval_cases n <;> simp_all [extBound]
  rw [← Nat.factorization_prime_le_iff_dvd hlam_ne hext_ne]
  intro p hp
  rw [IsLehmerPair.factorization_lehmerExtrinsicFactor ζ η (by omega) hp]
  by_cases hr_eq : lehmerRank c₁ c₂ p = n
  · simp [hr_eq]
  · simp only [hr_eq, ↓reduceIte]
    by_cases hdvd : (p : ℤ) ∣ lehmerCyclotomicInt c₁ c₂ n
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨hpc2, hr_dvd⟩ :=
        IsLehmerPair.coprime_and_lehmerRank_dvd_of_prime_dvd_lehmerCyclotomicInt ζ η hp hdvd
      have hr3 : 3 ≤ lehmerRank c₁ c₂ p := three_le_lehmerRank_of_prime c₁ hp hpc2
      have hr_le : lehmerRank c₁ c₂ p ≤ n := Nat.le_of_dvd (by omega) hr_dvd
      obtain ⟨t, ht_eq⟩ := hr_dvd
      have ht2 : 2 ≤ t := by
        by_contra! hlt
        interval_cases t <;> omega
      have hrt : 6 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hr3 ht2
      interval_cases n
      · omega
      · omega
      · omega
      · exact absurd rfl hn6
      · have ht_le2 : t ≤ 2 := by
          by_contra! hgt
          have : 9 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hr3 hgt
          omega
        interval_cases t; omega
      · have ht_le2 : t ≤ 2 := by
          by_contra! hgt
          have : 9 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hr3 hgt
          omega
        have hr4 : lehmerRank c₁ c₂ p = 4 := by
          interval_cases t; omega
        rcases eq_or_ne p 2 with rfl | hp_odd
        · have hndvd4 : ¬ (2 : ℤ) ^ 2 ∣ lehmerCyclotomicInt c₁ c₂ 8 := by simpa using h8 rfl
          have hlt2 : ¬ 2 ≤ padicValInt 2 (lehmerCyclotomicInt c₁ c₂ 8) := fun hge ↦
            hndvd4 ((padicValInt_dvd_iff 2 _).mpr (Or.inr hge))
          have hfac2 : (extBound 8).factorization 2 = 1 := by
            simp only [extBound]; exact Nat.Prime.factorization_self Nat.prime_two
          rw [hfac2]; omega
        · have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
            (c₁ := c₁) ζ η hp hp_odd hpc2 (t := 2) (by decide)
          rw [hr4, show 4 * 2 = 8 by decide] at hv
          have hnotpow : ¬ ∃ e : ℕ, 1 ≤ e ∧ 2 = p ^ e := by
            rintro ⟨e, he1, heq⟩
            have hp2 : p ∣ 2 := heq ▸ dvd_pow_self p (by omega)
            exact hp_odd (((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one)
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hnotpow] at hv
          rw [hv]; exact Nat.zero_le _
      · have ht_le3 : t ≤ 3 := by
          by_contra! hgt
          have : 12 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hr3 hgt
          omega
        have hr_le4 : lehmerRank c₁ c₂ p ≤ 4 := by
          by_contra! hgt
          have : 10 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hgt ht2
          omega
        have hrt3 : lehmerRank c₁ c₂ p = 3 ∧ t = 3 := by
          interval_cases lehmerRank c₁ c₂ p <;> interval_cases t <;> omega
        rcases eq_or_ne p 2 with rfl | hp_odd
        · rcases IsLehmerPair.lehmerRank_four_eq_or_eq_two_mul (c₁ := c₁) ζ η hpc2 with hr4 | hr4
          · have hv := IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq
              (c₁ := c₁) (c₂ := c₂) ζ η hpc2 hr4 (t := 3) (by decide)
            rw [hrt3.1, show 3 * 3 = 9 by decide] at hv
            have hnotpow : ¬ ∃ e : ℕ, 1 ≤ e ∧ 3 = 2 ^ e := by
              rintro ⟨e, he1, heq⟩
              exact absurd (heq ▸ dvd_pow_self 2 (by omega) : 2 ∣ 3) (by decide)
            simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, hnotpow] at hv
            rw [hv]; exact Nat.zero_le _
          · have hv :=
              IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
                (c₁ := c₁) (c₂ := c₂) ζ η hpc2 hr4 (t := 3) (by decide)
            rw [hrt3.1, show 3 * 3 = 9 by decide] at hv
            have hnotpow : ¬ ∃ e : ℕ, 2 ≤ e ∧ 3 = 2 ^ e := by
              rintro ⟨e, he2, heq⟩
              exact absurd (heq ▸ dvd_pow_self 2 (by omega) : 2 ∣ 3) (by decide)
            simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
              ↓reduceIte, hnotpow] at hv
            rw [hv]; exact Nat.zero_le _
        · have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
            (c₁ := c₁) ζ η hp hp_odd hpc2 (t := 3) (by decide)
          rw [hrt3.1, show 3 * 3 = 9 by decide] at hv
          simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte] at hv
          by_cases hpow : ∃ e : ℕ, 1 ≤ e ∧ 3 = p ^ e
          · obtain ⟨e, he1, heq⟩ := hpow
            have hp3 : p = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
              (heq ▸ dvd_pow_self p (by omega))).resolve_left hp.ne_one
            subst hp3
            have hfac3 : (extBound 9).factorization 3 = 1 := by
              simp only [extBound]; exact Nat.Prime.factorization_self (by decide)
            have hpow3 : ∃ e : ℕ, 1 ≤ e ∧ 3 = 3 ^ e := ⟨1, by decide, rfl⟩
            simp only [hpow3, ↓reduceIte] at hv
            rw [hv, hfac3]
          · simp only [hpow, ↓reduceIte] at hv
            rw [hv]; exact Nat.zero_le _
      · have ht_le3 : t ≤ 3 := by
          by_contra! hgt
          have : 12 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hr3 hgt
          omega
        have hr_le5 : lehmerRank c₁ c₂ p ≤ 5 := by
          by_contra! hgt
          have : 12 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hgt ht2
          omega
        have hr5 : lehmerRank c₁ c₂ p = 5 := by
          interval_cases lehmerRank c₁ c₂ p <;> interval_cases t <;> omega
        rcases eq_or_ne p 2 with rfl | hp_odd
        · have h2le4 := IsLehmerPair.lehmerRank_two_le_four (c₁ := c₁) ζ η hpc2
          omega
        · have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
            (c₁ := c₁) ζ η hp hp_odd hpc2 (t := 2) (by decide)
          rw [hr5, show 5 * 2 = 10 by decide] at hv
          have hnotpow : ¬ ∃ e : ℕ, 1 ≤ e ∧ 2 = p ^ e := by
            rintro ⟨e, he1, heq⟩
            have hp2 : p ∣ 2 := heq ▸ dvd_pow_self p (by omega)
            exact hp_odd (((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one)
          simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hnotpow] at hv
          rw [hv]; exact Nat.zero_le _
      · have hle : lehmerRank c₁ c₂ p * t ≤ 11 := ht_eq ▸ le_rfl
        have ht_le3 : t ≤ 3 := by
          by_contra! hgt
          have : 12 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hr3 hgt
          omega
        have hr_le5 : lehmerRank c₁ c₂ p ≤ 5 := by
          by_contra! hgt
          have : 12 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hgt ht2
          omega
        interval_cases lehmerRank c₁ c₂ p <;> interval_cases t <;> omega
      · have ht_le4 : t ≤ 4 := by
          by_contra! hgt
          have : 15 ≤ lehmerRank c₁ c₂ p * t := Nat.mul_le_mul hr3 hgt
          omega
        rcases eq_or_ne p 2 with rfl | hp_odd
        · have hfac2 : (extBound 12).factorization 2 = 1 := by
            simp only [extBound]
            rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
              Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
          rw [hfac2]
          rcases IsLehmerPair.lehmerRank_two_eq_three_or_four (c₁ := c₁) ζ η hpc2 with hr3' | hr4'
          · have ht4 : t = 4 := by
              by_contra hne4
              have ht_le3 : t ≤ 3 := by omega
              have : lehmerRank c₁ c₂ 2 * t ≤ 9 :=
                Nat.mul_le_mul (by omega : lehmerRank c₁ c₂ 2 ≤ 3) ht_le3
              omega
            rcases IsLehmerPair.lehmerRank_four_eq_or_eq_two_mul (c₁ := c₁) ζ η hpc2 with
                hr44 | hr46
            · have hv :=
                IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq
                  (c₁ := c₁) (c₂ := c₂) ζ η hpc2 hr44 (t := 4) (by decide)
              rw [hr3', show 3 * 4 = 12 by decide] at hv
              have hpow4 : ∃ e : ℕ, 1 ≤ e ∧ 4 = 2 ^ e := ⟨2, by decide, rfl⟩
              simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte, hpow4] at hv
              omega
            · have hv :=
                IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
                  (c₁ := c₁) (c₂ := c₂) ζ η hpc2 hr46 (t := 4) (by decide)
              rw [hr3', show 3 * 4 = 12 by decide] at hv
              have hpow4 : ∃ e : ℕ, 2 ≤ e ∧ 4 = 2 ^ e := ⟨2, by decide, rfl⟩
              simp only [show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 2 by decide,
                ↓reduceIte, hpow4] at hv
              omega
          · have ht3 : t = 3 := by
              interval_cases t <;> omega
            rcases IsLehmerPair.lehmerRank_four_eq_or_eq_two_mul (c₁ := c₁) ζ η hpc2 with
                hr44 | hr48
            · have hv :=
                IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq
                  (c₁ := c₁) (c₂ := c₂) ζ η hpc2 hr44 (t := 3) (by decide)
              rw [hr4', show 4 * 3 = 12 by decide] at hv
              have hnotpow : ¬ ∃ e : ℕ, 1 ≤ e ∧ 3 = 2 ^ e := by
                rintro ⟨e, he1, heq⟩
                exact absurd (heq ▸ dvd_pow_self 2 (by omega) : 2 ∣ 3) (by decide)
              simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, hnotpow] at hv
              omega
            · have hv :=
                IsLehmerPair.padicValInt_two_lehmerCyclotomicInt_lehmerRank_two_mul_of_eq_two_mul
                  (c₁ := c₁) (c₂ := c₂) ζ η hpc2 hr48 (t := 3) (by decide)
              rw [hr4', show 4 * 3 = 12 by decide] at hv
              have hnotpow : ¬ ∃ e : ℕ, 2 ≤ e ∧ 3 = 2 ^ e := by
                rintro ⟨e, he2, heq⟩
                exact absurd (heq ▸ dvd_pow_self 2 (by omega) : 2 ∣ 3) (by decide)
              simp only [show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
                ↓reduceIte, hnotpow] at hv
              omega
        · by_cases hp3 : p = 3
          · subst hp3
            have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
              (c₁ := c₁) ζ η (by decide) (by decide) hpc2 (t := t) (by omega)
            rw [← ht_eq] at hv
            have hfac3 : (extBound 12).factorization 3 = 1 := by
              simp only [extBound]
              rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
                Finsupp.add_apply,
                Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
                Nat.Prime.factorization_self (by decide)]
            rw [hv, hfac3]
            split_ifs <;> omega
          · have hv := IsLehmerPair.padicValInt_lehmerCyclotomicInt_lehmerRank_mul
              (c₁ := c₁) ζ η hp hp_odd hpc2 (t := t) (by omega)
            rw [← ht_eq] at hv
            have hnotpow : ¬ ∃ e : ℕ, 1 ≤ e ∧ t = p ^ e := by
              rintro ⟨e, he1, heq⟩
              have hpdvd_t : p ∣ t := heq ▸ dvd_pow_self p (by omega)
              have hp_le_t := Nat.le_of_dvd (by omega) hpdvd_t
              rw [heq] at ht_le4 hp_le_t
              have := hp.two_le
              have : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
              omega
            simp only [show t ≠ 1 by omega, ↓reduceIte, hnotpow] at hv
            rw [hv]; exact Nat.zero_le _
    · rw [padicValInt.eq_zero_of_not_dvd hdvd]; exact Nat.zero_le _

private lemma cyclotomic_rel_of_pair {ζ η : ℂ} {c₁ c₂ : ℤ} [IsLehmerPair ζ η c₁ c₂]
    {n : ℕ} (hn3 : 3 ≤ n) (hn11 : n ≤ 11) (hn6 : n ≠ 6) :
    match n with
    | 3 => lehmerCyclotomicInt c₁ c₂ 3 = lehmerSeqInt c₁ c₂ 3
    | 4 => lehmerCyclotomicInt c₁ c₂ 4 = lehmerSeqInt c₁ c₂ 4
    | 5 => lehmerCyclotomicInt c₁ c₂ 5 = lehmerSeqInt c₁ c₂ 5
    | 7 => lehmerCyclotomicInt c₁ c₂ 7 = lehmerSeqInt c₁ c₂ 7
    | 8 => lehmerSeqInt c₁ c₂ 4 * lehmerCyclotomicInt c₁ c₂ 8 = lehmerSeqInt c₁ c₂ 8
    | 9 => lehmerSeqInt c₁ c₂ 3 * lehmerCyclotomicInt c₁ c₂ 9 = lehmerSeqInt c₁ c₂ 9
    | 10 => lehmerSeqInt c₁ c₂ 5 * lehmerCyclotomicInt c₁ c₂ 10 = lehmerSeqInt c₁ c₂ 10
    | 11 => lehmerCyclotomicInt c₁ c₂ 11 = lehmerSeqInt c₁ c₂ 11
    | _ => True := by
  interval_cases n
  · exact (lehmerCyclotomicInt_three_eq (ζ := ζ) (η := η)).trans (lehmerSeqInt_three c₁ c₂).symm
  · exact (lehmerCyclotomicInt_four_eq (ζ := ζ) (η := η)).trans (lehmerSeqInt_four c₁ c₂).symm
  · have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := c₁) (c₂ := c₂) ζ η (n := 5) (by decide)
    have hd : (5 : ℕ).divisors = {1, 5} := by decide
    rwa [hd, Finset.prod_pair (by decide), lehmerCyclotomicInt_one, one_mul] at h
  · exact absurd rfl hn6
  · have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := c₁) (c₂ := c₂) ζ η (n := 7) (by decide)
    have hd : (7 : ℕ).divisors = {1, 7} := by decide
    rwa [hd, Finset.prod_pair (by decide), lehmerCyclotomicInt_one, one_mul] at h
  · have h8 := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := c₁) (c₂ := c₂) ζ η (n := 8) (by decide)
    have hd8 : (8 : ℕ).divisors = {1, 2, 4, 8} := by decide
    rw [hd8, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide), lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
      one_mul, one_mul, lehmerCyclotomicInt_four_eq (ζ := ζ) (η := η),
      ← lehmerSeqInt_four] at h8
    exact h8
  · have h9 := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := c₁) (c₂ := c₂) ζ η (n := 9) (by decide)
    have hd9 : (9 : ℕ).divisors = {1, 3, 9} := by decide
    rw [hd9, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      lehmerCyclotomicInt_one, one_mul, lehmerCyclotomicInt_three_eq (ζ := ζ) (η := η),
      ← lehmerSeqInt_three] at h9
    exact h9
  · have h5 := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := c₁) (c₂ := c₂) ζ η (n := 5) (by decide)
    have h10 := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := c₁) (c₂ := c₂) ζ η (n := 10) (by decide)
    have hd5 : (5 : ℕ).divisors = {1, 5} := by decide
    have hd10 : (10 : ℕ).divisors = {1, 2, 5, 10} := by decide
    rw [hd5, Finset.prod_pair (by decide), lehmerCyclotomicInt_one, one_mul] at h5
    rw [hd10, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide), lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
      one_mul, one_mul, h5] at h10
    exact h10
  · have h := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := c₁) (c₂ := c₂) ζ η (n := 11) (by decide)
    have hd : (11 : ℕ).divisors = {1, 11} := by decide
    rwa [hd, Finset.prod_pair (by decide), lehmerCyclotomicInt_one, one_mul] at h

private lemma extBound_lt_natAbs_lehmerCyclotomicInt_of_real {ζ η : ℂ} {c₁ c₂ : ℤ}
    [IsLehmerPair ζ η c₁ c₂] (hc₁ : 0 < c₁) (hdisc : 0 < c₁ - 4 * c₂)
    {n : ℕ} (hn3 : 3 ≤ n) (hn11 : n ≤ 11) (hn6 : n ≠ 6) :
    extBound n < (lehmerCyclotomicInt c₁ c₂ n).natAbs := by
  have hpw := IsLehmerPair.norm_lehmerCyclotomicComplex_piecewise_le_of_real
    (ζ := ζ) (η := η) hc₁ hdisc n
  have hcast_eq : ‖lehmerCyclotomicComplex ζ η n‖ =
      ((lehmerCyclotomicInt c₁ c₂ n).natAbs : ℝ) := by
    rw [← IsLehmerPair.cast_lehmerCyclotomicInt ζ η c₁ c₂ (by omega), Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast_eq] at hpw
  by_cases hc₂ : c₂ < 0
  · simp only [hc₂, ↓reduceIte,
      ← IsLehmerPair.cast_lehmerCyclotomicInt fibLehmerZeta fibLehmerEta 1 (-1) (by omega),
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hpw
    have hnat : (lehmerCyclotomicInt 1 (-1) n).natAbs ≤ (lehmerCyclotomicInt c₁ c₂ n).natAbs := by
      exact_mod_cast hpw
    have hrel := cyclotomic_rel_of_pair
      (c₁ := 1) (c₂ := -1) (ζ := fibLehmerZeta) (η := fibLehmerEta) hn3 hn11 hn6
    obtain ⟨u3, u4, u5, _, u7, u8, u9, u10, u11⟩ := lehmerSeqInt_eval_small 1 (-1)
    norm_num at u3 u4 u5 u7 u8 u9 u10 u11
    interval_cases n <;> simp_all [extBound] <;> omega
  · simp only [hc₂, ↓reduceIte,
      ← IsLehmerPair.cast_lehmerCyclotomicInt fibLehmerZeta dualFibLehmerEta 5 1 (by omega),
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hpw
    have hnat : (lehmerCyclotomicInt 5 1 n).natAbs ≤ (lehmerCyclotomicInt c₁ c₂ n).natAbs := by
      exact_mod_cast hpw
    have hrel := cyclotomic_rel_of_pair
      (c₁ := 5) (c₂ := 1) (ζ := fibLehmerZeta) (η := dualFibLehmerEta) hn3 hn11 hn6
    obtain ⟨u3, u4, u5, _, u7, u8, u9, u10, u11⟩ := lehmerSeqInt_eval_small 5 1
    norm_num at u3 u4 u5 u7 u8 u9 u10 u11
    interval_cases n <;> simp_all [extBound] <;> omega

private lemma extBound_twelve_lt_natAbs_lehmerCyclotomicInt {γ δ : ℂ} {P Q : ℤ}
    [h : IsLucasPair γ δ P Q] (hdisc : 0 < P ^ 2 - 4 * Q)
    (hn12 : ¬ ((P = 1 ∧ Q = -1) ∨ (P = -1 ∧ Q = -1))) :
    extBound 12 < (lehmerCyclotomicInt (P ^ 2) Q 12).natAbs := by
  obtain ⟨ζ, η, _, hL⟩ := h.exists_isLehmerPair
  have : IsLehmerPair ζ η (P ^ 2) Q := hL
  rw [lehmerCyclotomicInt_twelve_eq (ζ := ζ) (η := η)]
  change 6 < ((P ^ 2) ^ 2 - 4 * P ^ 2 * Q + Q ^ 2).natAbs
  have hP0 : P ≠ 0 := h.P_ne_zero
  have hQ0 : Q ≠ 0 := h.Q_ne_zero
  have hid : (P ^ 2) ^ 2 - 4 * P ^ 2 * Q + Q ^ 2 = P ^ 2 * (P ^ 2 - 4 * Q) + Q ^ 2 := by ring
  rw [hid]
  suffices h7 : 7 ≤ P ^ 2 * (P ^ 2 - 4 * Q) + Q ^ 2 by omega
  by_contra! hlt6
  have hP2_pos : 1 ≤ P ^ 2 := sq_pos_of_ne_zero hP0
  have hQ2_pos : 1 ≤ Q ^ 2 := sq_pos_of_ne_zero hQ0
  have hP2_le : P ^ 2 ≤ 5 := by nlinarith
  have hQ2_le : Q ^ 2 ≤ 5 := by nlinarith
  have hP_lo : -2 ≤ P := by nlinarith
  have hP_hi : P ≤ 2 := by nlinarith
  have hQ_lo : -2 ≤ Q := by nlinarith
  have hQ_hi : Q ≤ 2 := by nlinarith
  interval_cases P <;> interval_cases Q <;> simp_all

private lemma not_four_dvd_lehmerCyclotomicInt_sq_four_of_two_dvd_P {γ δ : ℂ} {P Q : ℤ}
    [h : IsLucasPair γ δ P Q] (h2P : (2 : ℤ) ∣ P) :
    ¬ (4 : ℤ) ∣ lehmerCyclotomicInt (P ^ 2) Q 4 := by
  obtain ⟨ζ, η, _, hL⟩ := h.exists_isLehmerPair
  have : IsLehmerPair ζ η (P ^ 2) Q := hL
  rw [lehmerCyclotomicInt_four_eq (ζ := ζ) (η := η)]
  have h2Q := not_dvd_Q_of_dvd_P Nat.prime_two h.coprime h2P
  obtain ⟨a, rfl⟩ := h2P
  obtain ⟨b, rfl⟩ := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2Q)
  have hmod : (2 * a) ^ 2 - 2 * (2 * b + 1) = 4 * (a ^ 2 - b) - 2 := by ring
  omega

private lemma not_twentyfive_dvd_lehmerSeqInt_sq_ten_of_five_dvd_P {P Q : ℤ}
    (hPQ : IsCoprime P Q) (h5P : (5 : ℤ) ∣ P) :
    ¬ (25 : ℤ) ∣ lehmerSeqInt (P ^ 2) Q 10 := by
  have h5Q := not_dvd_Q_of_dvd_P (by decide : Nat.Prime 5) hPQ h5P
  obtain ⟨a, rfl⟩ := h5P
  have hmod : lehmerSeqInt ((5 * a) ^ 2) Q 10 =
      25 * (a ^ 2 * (15625 * a ^ 6 - 5000 * a ^ 4 * Q +
        525 * a ^ 2 * Q ^ 2 - 20 * Q ^ 3)) + 5 * Q ^ 4 := by
    obtain ⟨_, _, u5, _, _, _, _, u10, _⟩ := lehmerSeqInt_eval_small ((5 * a) ^ 2) Q
    rw [u10, u5]; ring
  intro hdvd25
  rw [hmod] at hdvd25
  have h5Q4 : (5 : ℤ) ∣ Q ^ 4 := by
    obtain ⟨k, hk⟩ := hdvd25
    exact ⟨k - a ^ 2 * (15625 * a ^ 6 - 5000 * a ^ 4 * Q +
      525 * a ^ 2 * Q ^ 2 - 20 * Q ^ 3), by linarith⟩
  exact h5Q ((Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)).dvd_of_dvd_pow h5Q4)

private lemma exists_prime_dvd_intrinsic_four_not_dvd_P {γ δ : ℂ} {P Q : ℤ}
    [h : IsLucasPair γ δ P Q] (hdisc : 0 < P ^ 2 - 4 * Q) (h2P : (2 : ℤ) ∣ P)
    (hext_dvd : lehmerExtrinsicFactor (P ^ 2) Q 4 ∣ extBound 4) :
    ∃ p : ℕ, p.Prime ∧ p ∣ lehmerIntrinsicPart (P ^ 2) Q 4 ∧ ¬ (p : ℤ) ∣ P := by
  obtain ⟨ζ, η, _, hL⟩ := h.exists_isLehmerPair
  have : IsLehmerPair ζ η (P ^ 2) Q := hL
  have hpi_ne : lehmerIntrinsicPart (P ^ 2) Q 4 ≠ 0 :=
    Nat.ne_of_gt (lehmerIntrinsicPart_pos (P ^ 2) Q 4)
  have hndvd4 : ¬ (2 : ℤ) ^ 2 ∣ lehmerCyclotomicInt (P ^ 2) Q 4 := by
    simpa using not_four_dvd_lehmerCyclotomicInt_sq_four_of_two_dvd_P (γ := γ) (δ := δ) h2P
  have hval2_le1 : padicValInt 2 (lehmerCyclotomicInt (P ^ 2) Q 4) ≤ 1 := by
    by_contra! hge2
    exact hndvd4 ((padicValInt_dvd_iff 2 _).mpr (Or.inr hge2))
  have hfac2_pi : (lehmerIntrinsicPart (P ^ 2) Q 4).factorization 2 ≤ 1 := by
    rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η (by decide) Nat.prime_two]
    by_cases hr2 : lehmerRank (P ^ 2) Q 2 = 4
    · simp only [hr2, ↓reduceIte, lehmerEntryVal_def]
      have hrel4 := cyclotomic_rel_of_pair (ζ := ζ) (η := η) (c₁ := P ^ 2) (c₂ := Q)
        (n := 4) (by decide) (by decide) (by decide)
      rw [← hrel4]
      exact hval2_le1
    · simp only [hr2, ↓reduceIte]
      exact Nat.zero_le _
  have hpi_ge6 : 6 ≤ lehmerIntrinsicPart (P ^ 2) Q 4 := by
    have hmul := IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
      (c₁ := P ^ 2) (c₂ := Q) ζ η 4
    have hext4 : lehmerExtrinsicFactor (P ^ 2) Q 4 = 1 :=
      Nat.eq_one_of_dvd_one (by simpa [extBound] using hext_dvd)
    rw [hext4, one_mul, lehmerCyclotomicInt_four_eq (ζ := ζ) (η := η)] at hmul
    have h2Q := not_dvd_Q_of_dvd_P Nat.prime_two h.coprime h2P
    obtain ⟨a, ha⟩ := h2P
    obtain ⟨b, _⟩ := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp h2Q)
    have ha0 : a ≠ 0 := fun ha0 ↦ h.P_ne_zero (by simp [ha, ha0])
    have hP2_ge4 : 4 ≤ P ^ 2 := by
      rw [ha]
      nlinarith [sq_pos_of_ne_zero ha0, show ((2 : ℕ) : ℤ) ^ 2 = 4 by decide]
    have hge6_int : (6 : ℤ) ≤ P ^ 2 - 2 * Q := by
      by_cases hQ_neg : Q < 0
      · have hb_le : b ≤ -1 := by omega
        omega
      · have hQ_pos : 0 < Q := lt_of_le_of_ne (Int.not_lt.mp hQ_neg) h.Q_ne_zero.symm
        rcases eq_or_ne Q 1 with rfl | hQ_ne1
        · have hP2_gt4 : 4 < P ^ 2 := by omega
          rw [ha] at hP2_gt4 ⊢
          have ha_ge2 : 2 ≤ a.natAbs := by
            by_contra! hlt
            have ha_le1 : a ^ 2 ≤ 1 := by
              have hsq := Int.natAbs_sq a
              have hpow1 : (a.natAbs : ℤ) ^ 2 ≤ 1 := by
                exact_mod_cast Nat.pow_le_pow_left (by omega : a.natAbs ≤ 1) 2
              linarith
            nlinarith [show ((2 : ℕ) : ℤ) ^ 2 = 4 by decide]
          have ha2_ge4 : 4 ≤ a ^ 2 := by
            have hsq := Int.natAbs_sq a
            have hpow4 : (4 : ℤ) ≤ (a.natAbs : ℤ) ^ 2 := by
              exact_mod_cast Nat.pow_le_pow_left ha_ge2 2
            linarith
          nlinarith [show ((2 : ℕ) : ℤ) ^ 2 = 4 by decide]
        · have hQ_ge3 : 3 ≤ Q := by omega
          omega
    have hcast_eq : ((lehmerIntrinsicPart (P ^ 2) Q 4 : ℕ) : ℤ) = P ^ 2 - 2 * Q := by
      rw [← hmul, Int.natAbs_of_nonneg (by omega)]
    exact_mod_cast hcast_eq ▸ hge6_int
  obtain ⟨p, hp, hpdvd, hp_odd⟩ :=
    exists_prime_dvd_ne_of_factorization_le_one hpi_ne Nat.prime_two hfac2_pi (by omega)
  refine ⟨p, hp, hpdvd, fun hpP ↦ ?_⟩
  have hfac_p : 0 < (lehmerIntrinsicPart (P ^ 2) Q 4).factorization p :=
    hp.factorization_pos_of_dvd hpi_ne hpdvd
  rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η (by decide) hp] at hfac_p
  have hrp : lehmerRank (P ^ 2) Q p = 4 := by
    by_contra hne
    simp [hne] at hfac_p
  have hcop_p : Nat.Coprime p Q.natAbs :=
    (pos_and_coprime_of_lehmerRank_pos (hrp ▸ (by decide : 1 ≤ 4))).2
  have hrp_2p := IsLehmerPair.lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1
    ζ η hp hp_odd hcop_p (not_dvd_disc_of_dvd_P hp hp_odd hcop_p hpP)
    (dvd_pow hpP two_ne_zero)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  omega

private lemma exists_prime_dvd_intrinsic_ten_not_dvd_P {γ δ : ℂ} {P Q : ℤ}
    [h : IsLucasPair γ δ P Q] (hdisc : 0 < P ^ 2 - 4 * Q) (h5P : (5 : ℤ) ∣ P)
    (hr5 : lehmerRank (P ^ 2) Q 5 = 10)
    (hext_le : lehmerExtrinsicFactor (P ^ 2) Q 10 ≤ extBound 10) :
    ∃ p : ℕ, p.Prime ∧ p ∣ lehmerIntrinsicPart (P ^ 2) Q 10 ∧ ¬ (p : ℤ) ∣ P := by
  obtain ⟨ζ, η, _, hL⟩ := h.exists_isLehmerPair
  have : IsLehmerPair ζ η (P ^ 2) Q := hL
  have hpi_ne : lehmerIntrinsicPart (P ^ 2) Q 10 ≠ 0 :=
    Nat.ne_of_gt (lehmerIntrinsicPart_pos (P ^ 2) Q 10)
  have hndvd25 := not_twentyfive_dvd_lehmerSeqInt_sq_ten_of_five_dvd_P h.coprime h5P
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hκ5_le1 : lehmerEntryVal (P ^ 2) Q 5 ≤ 1 := by
    rw [lehmerEntryVal_def, hr5]
    by_contra! hge2
    exact hndvd25 ((padicValInt_dvd_iff 2 _).mpr (Or.inr hge2))
  have hfac5_pi : (lehmerIntrinsicPart (P ^ 2) Q 10).factorization 5 ≤ 1 := by
    rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η (by decide) (by decide)]
    simp only [hr5, ↓reduceIte]
    exact hκ5_le1
  have hpi_ge6 : 6 ≤ lehmerIntrinsicPart (P ^ 2) Q 10 := by
    have hprod5 := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := P ^ 2) (c₂ := Q) ζ η (n := 5) (by decide)
    have hprod10 := IsLehmerPair.prod_divisors_lehmerCyclotomicInt
      (c₁ := P ^ 2) (c₂ := Q) ζ η (n := 10) (by decide)
    have hd5 : (5 : ℕ).divisors = {1, 5} := by decide
    have hd10 : (10 : ℕ).divisors = {1, 2, 5, 10} := by decide
    rw [hd5, Finset.prod_pair (by decide), lehmerCyclotomicInt_one, one_mul] at hprod5
    rw [hd10, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide), lehmerCyclotomicInt_one, lehmerCyclotomicInt_two,
      one_mul, one_mul, hprod5] at hprod10
    rw [(lehmerSeqInt_eval_small (P ^ 2) Q).2.2.2.2.2.2.2.1] at hprod10
    have hne5 : lehmerSeqInt (P ^ 2) Q 5 ≠ 0 :=
      hprod5 ▸ IsLehmerPair.lehmerCyclotomicInt_ne_zero ζ η 5
    have hphi10_eq : lehmerCyclotomicInt (P ^ 2) Q 10 =
        (P ^ 2) ^ 2 - 5 * P ^ 2 * Q + 5 * Q ^ 2 :=
      mul_left_cancel₀ hne5 hprod10
    obtain ⟨a, ha⟩ := h5P
    have ha0 : a ≠ 0 := fun ha0 ↦ h.P_ne_zero (by simp [ha, ha0])
    have hP2_ge25 : 25 ≤ P ^ 2 := by
      rw [ha]
      nlinarith [sq_pos_of_ne_zero ha0, show ((5 : ℕ) : ℤ) ^ 2 = 25 by decide]
    have hQ2_pos : 1 ≤ Q ^ 2 := sq_pos_of_ne_zero h.Q_ne_zero
    have hid10 : (P ^ 2) ^ 2 - 5 * P ^ 2 * Q + 5 * Q ^ 2 =
        (P ^ 2 - 4 * Q) * (P ^ 2 - Q) + Q ^ 2 := by ring
    have hge11_int : (11 : ℤ) ≤ lehmerCyclotomicInt (P ^ 2) Q 10 := by
      rw [hphi10_eq, hid10]
      by_cases hQ5 : Q ≤ 5
      · have hsub : 20 ≤ P ^ 2 - Q := by omega
        nlinarith
      · have hQ6 : 6 ≤ Q := by omega
        have hQ2_36 : 36 ≤ Q ^ 2 := by nlinarith
        have hsub : 19 ≤ P ^ 2 - Q := by omega
        nlinarith
    have h11 : 11 ≤ (lehmerCyclotomicInt (P ^ 2) Q 10).natAbs := by
      have hcast : ((lehmerCyclotomicInt (P ^ 2) Q 10).natAbs : ℤ) =
          lehmerCyclotomicInt (P ^ 2) Q 10 := Int.natAbs_of_nonneg (by omega)
      exact_mod_cast hcast.symm ▸ hge11_int
    have hmul := IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
      (c₁ := P ^ 2) (c₂ := Q) ζ η 10
    have hext2 : lehmerExtrinsicFactor (P ^ 2) Q 10 ≤ 2 := by
      simpa [extBound] using hext_le
    nlinarith [lehmerIntrinsicPart_pos (P ^ 2) Q 10]
  obtain ⟨p, hp, hpdvd, _⟩ := exists_prime_dvd_ne_of_factorization_le_one
    hpi_ne (by decide : Nat.Prime 5) hfac5_pi (by omega)
  refine ⟨p, hp, hpdvd, fun hpP ↦ ?_⟩
  have hfac_p : 0 < (lehmerIntrinsicPart (P ^ 2) Q 10).factorization p :=
    hp.factorization_pos_of_dvd hpi_ne hpdvd
  rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η (by decide) hp] at hfac_p
  have hrp : lehmerRank (P ^ 2) Q p = 10 := by
    by_contra hne
    simp [hne] at hfac_p
  have hcop_p : Nat.Coprime p Q.natAbs :=
    (pos_and_coprime_of_lehmerRank_pos (hrp ▸ (by decide : 1 ≤ 10))).2
  rcases eq_or_ne p 2 with rfl | hp_odd
  · have hr2 := (IsLehmerPair.lehmerRank_two_and_four_of_two_dvd_c1
      (c₁ := P ^ 2) (c₂ := Q) ζ η hcop_p (dvd_pow hpP two_ne_zero)).1
    omega
  · have hrp_2p := IsLehmerPair.lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1
      ζ η hp hp_odd hcop_p (not_dvd_disc_of_dvd_P hp hp_odd hcop_p hpP)
      (dvd_pow hpP two_ne_zero)
    omega

private lemma exists_prime_dvd_intrinsic_and_not_dvd_P {γ δ : ℂ} {P Q : ℤ}
    [h : IsLucasPair γ δ P Q] (hdisc : 0 < P ^ 2 - 4 * Q)
    {n : ℕ} (hn3 : 3 ≤ n) (hn12 : n ≤ 12) (hn6 : n ≠ 6)
    (hn12_exc : n = 12 → ¬ ((P = 1 ∧ Q = -1) ∨ (P = -1 ∧ Q = -1))) :
    ∃ p : ℕ, p.Prime ∧ p ∣ lehmerIntrinsicPart (P ^ 2) Q n ∧ ¬ (p : ℤ) ∣ P := by
  obtain ⟨ζ, η, _, hL⟩ := h.exists_isLehmerPair
  have : IsLehmerPair ζ η (P ^ 2) Q := hL
  have hc₁ : 0 < P ^ 2 := sq_pos_of_ne_zero h.P_ne_zero
  have hext_dvd : lehmerExtrinsicFactor (P ^ 2) Q n ∣ extBound n :=
    lehmerExtrinsicFactor_dvd_extBound (ζ := ζ) (η := η) hn3 hn12 hn6 fun _ ↦
      not_four_dvd_lehmerCyclotomicInt_sq_eight (γ := γ) (δ := δ)
  have hext_pos : 0 < extBound n := by interval_cases n <;> simp_all [extBound]
  have hext_le : lehmerExtrinsicFactor (P ^ 2) Q n ≤ extBound n :=
    Nat.le_of_dvd hext_pos hext_dvd
  have hphi_gt : extBound n < (lehmerCyclotomicInt (P ^ 2) Q n).natAbs := by
    rcases eq_or_ne n 12 with rfl | hn_ne12
    · exact extBound_twelve_lt_natAbs_lehmerCyclotomicInt (γ := γ) (δ := δ) hdisc (hn12_exc rfl)
    · exact extBound_lt_natAbs_lehmerCyclotomicInt_of_real (ζ := ζ) (η := η)
        hc₁ hdisc hn3 (by omega) hn6
  have hmul := IsLehmerPair.natAbs_lehmerCyclotomicInt_eq_mul_lehmerIntrinsicPart
    (c₁ := P ^ 2) (c₂ := Q) ζ η n
  have hpi_gt1 : 1 < lehmerIntrinsicPart (P ^ 2) Q n := by
    nlinarith [lehmerIntrinsicPart_pos (P ^ 2) Q n]
  obtain ⟨p₀, hp₀, hp₀_pi⟩ :=
    Nat.exists_prime_and_dvd (by omega : lehmerIntrinsicPart (P ^ 2) Q n ≠ 1)
  by_cases hp₀P : (p₀ : ℤ) ∣ P
  · have hpi_ne : lehmerIntrinsicPart (P ^ 2) Q n ≠ 0 :=
      Nat.ne_of_gt (lehmerIntrinsicPart_pos (P ^ 2) Q n)
    have hfac₀ : 0 < (lehmerIntrinsicPart (P ^ 2) Q n).factorization p₀ :=
      hp₀.factorization_pos_of_dvd hpi_ne hp₀_pi
    rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η (by omega) hp₀] at hfac₀
    have hr₀ : lehmerRank (P ^ 2) Q p₀ = n := by
      by_contra hne
      simp [hne] at hfac₀
    have hcop₀ : Nat.Coprime p₀ Q.natAbs :=
      (pos_and_coprime_of_lehmerRank_pos (hr₀ ▸ (by omega : 1 ≤ n))).2
    rcases eq_or_ne p₀ 2 with rfl | hp₀_odd
    · have hn4 : n = 4 := by
        have hr2 := (IsLehmerPair.lehmerRank_two_and_four_of_two_dvd_c1
          (c₁ := P ^ 2) (c₂ := Q) ζ η hcop₀ (dvd_pow hp₀P two_ne_zero)).1
        omega
      subst hn4
      exact exists_prime_dvd_intrinsic_four_not_dvd_P (γ := γ) (δ := δ) hdisc hp₀P hext_dvd
    · have hr₀_2p := IsLehmerPair.lehmerRank_eq_two_mul_of_not_dvd_disc_of_dvd_c1
        ζ η hp₀ hp₀_odd hcop₀ (not_dvd_disc_of_dvd_P hp₀ hp₀_odd hcop₀ hp₀P)
        (dvd_pow hp₀P two_ne_zero)
      have hp₀_eq5 : p₀ = 5 := by
        have hp₀_ge3 : 3 ≤ p₀ := by have := hp₀.two_le; omega
        have hp₀_le6 : p₀ ≤ 6 := by omega
        interval_cases p₀ <;> first | exact absurd hp₀ (by decide) | omega
      have hn10 : n = 10 := by omega
      subst hp₀_eq5 hn10
      exact exists_prime_dvd_intrinsic_ten_not_dvd_P
        (γ := γ) (δ := δ) hdisc hp₀P hr₀ hext_le
  · exact ⟨p₀, hp₀, hp₀_pi, hp₀P⟩

/-! ### Theorem 4.4: Carmichael's Primitive Prime Divisor Theorem -/

/-- **Theorem 4.4** (`\label{theore}`, Carmichael 1913) of `arXiv:2306.13638v1`: for any real Lucas
pair `(γ, δ, P, Q)` with `P ^ 2 - 4 * Q > 0` and any index `n ≥ 3` with `n ≠ 6` (excluding
`(P, Q) = (1, -1)` and `(-1, -1)` at `n = 12`), `U_n(P, Q)` has a prime divisor `p` such that
`p ∤ U_m(P, Q)` for every `1 ≤ m < n`. -/
theorem exists_prime_dvd_lucasU_and_forall_lt_not_dvd_of_real
    {γ δ : ℂ} {P Q : ℤ} [h : IsLucasPair γ δ P Q]
    (hdisc : 0 < P ^ 2 - 4 * Q) {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≠ 6)
    (hn12 : n = 12 → ¬ ((P = 1 ∧ Q = -1) ∨ (P = -1 ∧ Q = -1))) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ lucasU P Q n ∧
      ∀ m : ℕ, 1 ≤ m → m < n → ¬ (p : ℤ) ∣ lucasU P Q m := by
  simp_rw [lucasU_eq_lucasSeqInt]
  by_cases hn13 : 13 ≤ n
  · obtain ⟨p, hp, hpdvd, _, hplt⟩ := h.exists_isLucasPrimitiveDivisor_of_real γ δ hdisc hn13
    exact ⟨p, hp, hpdvd, hplt⟩
  · obtain ⟨ζ, η, _, hL⟩ := h.exists_isLehmerPair
    have : IsLehmerPair ζ η (P ^ 2) Q := hL
    obtain ⟨p, hp, hp_pi, hpP⟩ := exists_prime_dvd_intrinsic_and_not_dvd_P
      (γ := γ) (δ := δ) hdisc hn (by omega) hn6 hn12
    have hpi_ne : lehmerIntrinsicPart (P ^ 2) Q n ≠ 0 :=
      Nat.ne_of_gt (lehmerIntrinsicPart_pos (P ^ 2) Q n)
    have hfac : 0 < (lehmerIntrinsicPart (P ^ 2) Q n).factorization p :=
      hp.factorization_pos_of_dvd hpi_ne hp_pi
    rw [IsLehmerPair.factorization_lehmerIntrinsicPart ζ η (by omega) hp] at hfac
    have hr : lehmerRank (P ^ 2) Q p = n := by
      by_contra hne
      simp [hne] at hfac
    have hcop : Nat.Coprime p Q.natAbs :=
      (pos_and_coprime_of_lehmerRank_pos (hr ▸ (by omega : 1 ≤ n))).2
    have hlr : lucasRank P Q p = n := by
      rw [lucasRank_eq_lehmerRank_of_not_dvd_P hp hpP, hr]
    refine ⟨p, hp, hlr ▸ dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop, fun m hm hmn hdvd ↦ ?_⟩
    have hle := lucasRank_le_of_dvd hp.one_lt.le hcop hm hdvd
    omega

/-- Fibonacci specialization of Theorem 4.4 (`arXiv:2306.13638v1`): for every `n ≥ 3` with
`n ≠ 6` and `n ≠ 12`, `Nat.fib n` admits a prime divisor `p` not dividing `Nat.fib m` for any
`1 ≤ m < n`. -/
theorem exists_prime_dvd_fib_of_ne_six_twelve {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≠ 6)
    (hn12 : n ≠ 12) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fib n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m :=
  Nat.exists_prime_dvd_fib_and_forall_lt_not_dvd hn hn6 hn12

/-- Sign-symmetric `n = 12` exception to Theorem 4.4 (`\label{theore}`, `arXiv:2306.13638v1`):
`(P, Q) = (-1, -1)` satisfies all standing assumptions (`IsCoprime (-1) (-1)` and
`(-1)^2 - 4 * (-1) = 5 > 0`), yet `U_{12}(-1, -1) = -144` has no primitive prime divisor because
every prime divisor of `-144` already divides `U_3(-1, -1) = 2` or `U_4(-1, -1) = -3`. -/
theorem lucasU_neg_one_neg_one_twelve_no_primitive_divisor :
    IsCoprime (-1 : ℤ) (-1) ∧ 0 < (-1 : ℤ) ^ 2 - 4 * (-1) ∧
      lucasU (-1 : ℤ) (-1) 12 = -144 ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ lucasU (-1 : ℤ) (-1) 12 →
        ∃ m : ℕ, 1 ≤ m ∧ m < 12 ∧ (p : ℤ) ∣ lucasU (-1 : ℤ) (-1) m := by
  refine ⟨⟨0, -1, by norm_num⟩, by norm_num, by decide, fun p hp hdvd ↦ ?_⟩
  have hdvd144 : p ∣ 144 := by
    have h1 : (p : ℤ) ∣ (-144 : ℤ) := by
      simpa [show lucasU (-1 : ℤ) (-1) 12 = -144 by decide] using hdvd
    exact Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr h1)
  have h144 : 144 = 2 ^ 4 * 3 ^ 2 := by decide
  rw [h144] at hdvd144
  rcases hp.dvd_mul.mp hdvd144 with hp2 | hp3
  · have hp_eq2 : p = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)).resolve_left hp.ne_one
    subst hp_eq2
    exact ⟨3, by decide, by decide, by decide⟩
  · have hp_eq3 : p = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow hp3)).resolve_left hp.ne_one
    subst hp_eq3
    exact ⟨4, by decide, by decide, by decide⟩

/-- Evaluation `U_n(3, 2) = 2 ^ n - 1` for the Mersenne Lucas sequence. -/
theorem lucasU_three_two (n : ℕ) : lucasU 3 2 n = (2 : ℤ) ^ n - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucasU_add_two, ih0, ih1, pow_succ', pow_succ']
    ring

/-- The Mersenne characteristic roots `(2, 1)` and parameters `(3, 2)` form a Lucas pair. -/
theorem isLucasPair_mersenne : IsLucasPair (2 : ℂ) (1 : ℂ) 3 2 :=
  isLucasPair_of_one_lt_natAbs_Q (by norm_num) (by norm_num) (by decide)
    (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide)

/-- Mersenne specialization of Theorem 4.4 (`arXiv:2306.13638v1`): for every `n ≥ 3` with `n ≠ 6`,
`2 ^ n - 1` admits a primitive prime divisor `p` (`p ∣ 2 ^ n - 1` and `p ∤ 2 ^ m - 1` for all
`1 ≤ m < n`). -/
theorem exists_prime_dvd_mersenne_of_ne_six {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≠ 6) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ n - 1 ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 2 ^ m - 1 := by
  have : IsLucasPair (2 : ℂ) (1 : ℂ) 3 2 := isLucasPair_mersenne
  obtain ⟨p, hp, hpn, hpm⟩ := exists_prime_dvd_lucasU_and_forall_lt_not_dvd_of_real
    (γ := 2) (δ := 1) (P := 3) (Q := 2) (by decide) hn hn6 (by intro _; decide)
  have hcast : ∀ k : ℕ, lucasU 3 2 k = ((2 ^ k - 1 : ℕ) : ℤ) := fun k ↦ by
    rw [lucasU_three_two, Int.ofNat_sub (Nat.one_le_two_pow)]
    simp
  rw [hcast] at hpn
  refine ⟨p, hp, Int.natCast_dvd_natCast.mp hpn, fun m hm hmn hdvd ↦ ?_⟩
  exact hpm m hm hmn (hcast m ▸ Int.natCast_dvd_natCast.mpr hdvd)

/-! ### Theorem 4.5: Legendre-Symbol Divisibility and Primitive Divisor Lower Bound -/

/-- **Theorem 4.5** of `arXiv:2306.13638v1`: for every odd prime `p`,
`p ∣ F_{p - (5 / p)}`. -/
theorem prime_dvd_fib_sub_legendreSym {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2) :
    p ∣ Nat.fib ((p : ℤ) - legendreSym p 5).natAbs := by
  have hp : p.Prime := Fact.out
  have hndvd : ¬ (p : ℤ) ∣ -1 := fun h1 ↦
    hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr h1))
  have hdvd :=
    PaperLib.LucasSequence.int_dvd_lucasU_sub_legendreSym (P := 1) (Q := -1) hp_odd hndvd
  have hdisc : (1 : ℤ) ^ 2 - 4 * (-1) = 5 := by decide
  rw [hdisc, lucasU_int_eq_lucasSeqInt, lucasSeqInt_fib_eq_natFib] at hdvd
  exact Int.natCast_dvd_natCast.mp hdvd

/-- Consequence of Theorem 4.5 (`arXiv:2306.13638v1`): if `p` is a prime divisor of `Nat.fib n`
(`n ≥ 3`) that does not divide `Nat.fib m` for any `1 ≤ m < n`, then `n - 1 ≤ p`. -/
theorem sub_one_le_prime_of_fib_primitive {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (hpn : p ∣ Nat.fib n) (hprim : ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ Nat.fib m) :
    n - 1 ≤ p := by
  rcases eq_or_ne p 2 with rfl | hp_odd
  · by_cases hn3 : n = 3
    · omega
    · exact absurd (by decide : 2 ∣ Nat.fib 3) (hprim 3 (by decide) (by omega))
  · have : Fact p.Prime := ⟨hp⟩
    have hndvd : ¬ (p : ℤ) ∣ -1 := fun h1 ↦
      hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using Int.dvd_natAbs.mpr h1))
    have hiff := PaperLib.LucasSequence.int_dvd_lucasU_iff_lucasRank_dvd hp hp_odd
      (P := 1) (Q := -1) hndvd
    simp_rw [lucasU_int_eq_lucasSeqInt, lucasSeqInt_fib_eq_natFib,
      Int.natCast_dvd_natCast] at hiff
    have hr_dvd : lucasRank 1 (-1) p ∣ n := (hiff n).mp hpn
    have hr_pos : 1 ≤ lucasRank 1 (-1) p :=
      lucasRank_pos_of_not_dvd_Q 1 hp (Q := -1) hndvd
    have hr_le : lucasRank 1 (-1) p ≤ n := Nat.le_of_dvd (by omega) hr_dvd
    have hr_eq : lucasRank 1 (-1) p = n := by
      by_contra hlt
      exact hprim (lucasRank 1 (-1) p) hr_pos (by omega)
        ((hiff (lucasRank 1 (-1) p)).mpr dvd_rfl)
    have hr_leg :=
      PaperLib.LucasSequence.lucasRank_dvd_sub_legendreSym (P := 1) (Q := -1) hp_odd hndvd
    have hdisc : (1 : ℤ) ^ 2 - 4 * (-1) = 5 := by decide
    rw [hdisc, hr_eq] at hr_leg
    have hleg_cases : legendreSym p 5 = 0 ∨ legendreSym p 5 = 1 ∨ legendreSym p 5 = -1 := by
      rcases eq_or_ne ((5 : ℤ) : ZMod p) 0 with h0 | hne
      · exact Or.inl ((legendreSym.eq_zero_iff p 5).mpr h0)
      · rcases legendreSym.eq_one_or_neg_one p hne with h1 | hm1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr hm1)
    have htarget_pos : 1 ≤ ((p : ℤ) - legendreSym p 5).natAbs := by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      rcases hleg_cases with h0 | h1 | hm1
      · simp [h0]; omega
      · simp [h1]; omega
      · simp [hm1]; omega
    have hle_target : n ≤ ((p : ℤ) - legendreSym p 5).natAbs := Nat.le_of_dvd htarget_pos hr_leg
    rcases hleg_cases with h0 | h1 | hm1
    · simp [h0] at hle_target; omega
    · simp [h1] at hle_target; omega
    · simp [hm1] at hle_target; omega

end Papers.arxiv_2306_13638
