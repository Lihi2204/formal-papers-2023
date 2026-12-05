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

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums

/-!
# Delange Bound and Grytczuk-Type Exact Identity for Cohen–Ramanujan Sums

This module formalizes the divisor-sum identities and bounds for absolute values of
Cohen–Ramanujan sums $c_q^{(s)}(n)$ from Section 3 of Vinod Sivadasan and K. Vishnu Namboothiri,
*On an identity of Delange and its application to Cohen-Ramanujan expansions*
(`arXiv:2312.05936`).

## Main declarations

- `Papers.arxiv_2312_05936.genGcdRoot`: the positive $s$-th root of the generalized GCD
  $(a, b)_s$.
- `Papers.arxiv_2312_05936.sum_divisors_norm_cohenRamanujanSum`: exact evaluation
  $\sum_{d \mid k} \lVert c_d^{(s)}(n) \rVert = 2^{\omega(k^s / (k^s, n)_s)} (k^s, n)_s$ for all
  positive integers $k, s, n$.
- `Papers.arxiv_2312_05936.sum_divisors_norm_cohenRamanujanSum_le`: Delange-type upper bound
  $\sum_{q \mid k} \lVert c_q^{(s)}(n) \rVert \le n \cdot 2^{\omega(k)}$ for all positive integers
  $k, n, s$.
- `Papers.arxiv_2312_05936.sum_divisors_norm_cohenRamanujanSum_eq_of_pow`: equality case when
  $n = m^s$ and $m \prod_{p \mid m} p \mid k$.
- `Papers.arxiv_2312_05936.pow_mul_two_pow_omega_eq`: equality between $n \cdot 2^{\omega(k)}$ and
  $2^{\omega(k^s / (k^s, n)_s)} (k^s, n)_s$ when $n = m^s$ and $m \prod_{p \mid m} p \mid k$.

## Source correspondence (`main.tex`)

- `\label{th:gen-delange}`: `Papers.arxiv_2312_05936.sum_divisors_norm_cohenRamanujanSum_le`.
- `\label{rem:del-equality}`:
  `Papers.arxiv_2312_05936.sum_divisors_norm_cohenRamanujanSum_eq_of_pow`.
- `\label{th:gen-dono}`: `Papers.arxiv_2312_05936.sum_divisors_norm_cohenRamanujanSum`.
- First unlabelled corollary of Section 3: `Papers.arxiv_2312_05936.pow_mul_two_pow_omega_eq`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_05936

open scoped ArithmeticFunction.Moebius ArithmeticFunction.omega ArithmeticFunction.zeta
open PaperLib

/-! ### Generalized GCD Root and Prime-Power Structure -/

section GenGcdAux

private lemma omega_eq_card_primeFactors (n : ℕ) : ω n = n.primeFactors.card := rfl

private lemma coprime_factorization_split {a b l : ℕ} (hab : Nat.Coprime a b)
    (hl : l ∣ a * b) : l = l.gcd a * l.gcd b := by
  rcases eq_or_ne l 0 with rfl | hl0
  · rcases mul_eq_zero.mp (Nat.zero_dvd.mp hl) with rfl | rfl <;> simp
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp only [Nat.coprime_zero_left] at hab
      subst hab
      rw [Nat.gcd_zero_right, Nat.gcd_one_right, mul_one]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp only [Nat.coprime_zero_right] at hab
      subst hab
      rw [Nat.gcd_one_right, Nat.gcd_zero_right, one_mul]
    have hga0 : l.gcd a ≠ 0 := Nat.gcd_ne_zero_left hl0
    have hgb0 : l.gcd b ≠ 0 := Nat.gcd_ne_zero_left hl0
    refine Nat.eq_of_factorization_eq hl0 (mul_ne_zero hga0 hgb0) fun p ↦ ?_
    rw [Nat.factorization_mul hga0 hgb0, Nat.factorization_gcd hl0 ha0,
      Nat.factorization_gcd hl0 hb0, Finsupp.add_apply, Finsupp.inf_apply, Finsupp.inf_apply]
    by_cases hp : p.Prime
    · have hle := (Nat.factorization_le_iff_dvd hl0 (mul_ne_zero ha0 hb0)).mpr hl p
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at hle
      have hcop_p : ¬ (p ∣ a ∧ p ∣ b) := fun ⟨hpa, hpb⟩ ↦
        hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
      by_cases hpa : p ∣ a
      · have hpb : ¬ p ∣ b := fun hpb ↦ hcop_p ⟨hpa, hpb⟩
        have hfb : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
        rw [hfb, add_zero] at hle
        rw [hfb, Nat.min_zero, add_zero, min_eq_left hle]
      · have hfa : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
        rw [hfa, zero_add] at hle
        rw [hfa, Nat.min_zero, zero_add, min_eq_left hle]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The positive $s$-th root of the generalized GCD $(a, b)_s$ when $1 \le s$ and
$(a, b) \neq (0, 0)$, returning $0$ otherwise. -/
def genGcdRoot (s a b : ℕ) : ℕ :=
  if h : s = 0 ∨ (a = 0 ∧ b = 0) then 0
  else Nat.find (Nat.exists_pow_eq_genGcd
    (Nat.pos_of_ne_zero (not_or.mp h).1) (not_and_or.mp (not_or.mp h).2))

/-- Definitional unfolding of `genGcdRoot`. -/
theorem genGcdRoot_def (s a b : ℕ) :
    genGcdRoot s a b =
      if h : s = 0 ∨ (a = 0 ∧ b = 0) then 0
      else Nat.find (Nat.exists_pow_eq_genGcd
        (Nat.pos_of_ne_zero (not_or.mp h).1) (not_and_or.mp (not_or.mp h).2)) :=
  rfl

/-- At $s = 0$, `genGcdRoot` vanishes identically. -/
@[simp]
theorem genGcdRoot_zero_left (a b : ℕ) : genGcdRoot 0 a b = 0 := by
  rw [genGcdRoot_def, dite_eq_left (Or.inl rfl)]

/-- At $(a, b) = (0, 0)$, `genGcdRoot` vanishes identically. -/
@[simp]
theorem genGcdRoot_zero_zero (s : ℕ) : genGcdRoot s 0 0 = 0 := by
  rw [genGcdRoot_def, dite_eq_left (Or.inr ⟨rfl, rfl⟩)]

/-- For $1 \le s$ and $(a, b) \neq (0, 0)$, `genGcdRoot s a b` is at least $1$. -/
theorem genGcdRoot_pos {s a b : ℕ} (hs : 1 ≤ s) (hab : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ genGcdRoot s a b := by
  have h : ¬ (s = 0 ∨ (a = 0 ∧ b = 0)) := by omega
  rw [genGcdRoot_def, dite_eq_right h]
  exact (Nat.find_spec (Nat.exists_pow_eq_genGcd
    (Nat.pos_of_ne_zero (not_or.mp h).1) (not_and_or.mp (not_or.mp h).2))).1

/-- For $1 \le s$ and $(a, b) \neq (0, 0)$, raising `genGcdRoot s a b` to the $s$-th power
recovers `Nat.genGcd s a b`. -/
theorem genGcdRoot_pow {s a b : ℕ} (hs : 1 ≤ s) (hab : a ≠ 0 ∨ b ≠ 0) :
    genGcdRoot s a b ^ s = Nat.genGcd s a b := by
  have h : ¬ (s = 0 ∨ (a = 0 ∧ b = 0)) := by omega
  rw [genGcdRoot_def, dite_eq_right h]
  exact (Nat.find_spec (Nat.exists_pow_eq_genGcd
    (Nat.pos_of_ne_zero (not_or.mp h).1) (not_and_or.mp (not_or.mp h).2))).2.symm

/-- Uniqueness of the $s$-th root of `Nat.genGcd s a b`: if `Nat.genGcd s a b = l ^ s` with
$1 \le s$ and $1 \le l$, then `genGcdRoot s a b = l`. -/
theorem genGcdRoot_eq_of_pow_eq {s a b l : ℕ} (hs : 1 ≤ s) (hl : 1 ≤ l)
    (heq : Nat.genGcd s a b = l ^ s) :
    genGcdRoot s a b = l := by
  have hpos : 0 < Nat.genGcd s a b := by
    rw [heq]
    exact pow_pos hl s
  have hab : a ≠ 0 ∨ b ≠ 0 := (Nat.genGcd_pos_iff.mp hpos).2
  exact Nat.pow_left_injective (by omega) ((genGcdRoot_pow hs hab).trans heq)

/-- For $1 \le s$ and $k \neq 0$, `genGcdRoot s (k ^ s) n` divides $k$. -/
theorem genGcdRoot_pow_left_dvd {s k n : ℕ} (hs : 1 ≤ s) (hk : k ≠ 0) :
    genGcdRoot s (k ^ s) n ∣ k := by
  have hpow : genGcdRoot s (k ^ s) n ^ s ∣ k ^ s := by
    rw [genGcdRoot_pow hs (Or.inl (pow_ne_zero s hk))]
    exact Nat.genGcd_dvd_left hs
  exact (Nat.pow_dvd_pow_iff (by omega)).mp hpow

/-- For $1 \le s$ and coprime $a, b$, $( (a b)^s, n )_s = (a^s, n)_s \cdot (b^s, n)_s$. -/
theorem genGcd_pow_mul_coprime {s a b n : ℕ} (hs : 1 ≤ s) (hab : Nat.Coprime a b) :
    Nat.genGcd s ((a * b) ^ s) n = Nat.genGcd s (a ^ s) n * Nat.genGcd s (b ^ s) n := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [Nat.coprime_zero_left] at hab
    subst hab
    rw [zero_mul, one_pow, Nat.genGcd_one_middle hs n, mul_one]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [Nat.coprime_zero_right] at hab
    subst hab
    rw [mul_zero, one_pow, Nat.genGcd_one_middle hs n, one_mul]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  obtain ⟨la, _, hla⟩ := Nat.exists_pow_eq_genGcd hs (Or.inl (pow_ne_zero s ha0))
  obtain ⟨lb, _, hlb⟩ := Nat.exists_pow_eq_genGcd hs (Or.inl (pow_ne_zero s hb0))
  obtain ⟨lab, _, hlab⟩ := Nat.exists_pow_eq_genGcd hs (Or.inl (pow_ne_zero s hab0))
  have hla_dvd : la ∣ a := (Nat.pow_dvd_pow_iff (by omega)).mp (hla ▸ Nat.genGcd_dvd_left hs)
  have hlb_dvd : lb ∣ b := (Nat.pow_dvd_pow_iff (by omega)).mp (hlb ▸ Nat.genGcd_dvd_left hs)
  have hlab_dvd : lab ∣ a * b :=
    (Nat.pow_dvd_pow_iff (by omega)).mp (hlab ▸ Nat.genGcd_dvd_left hs)
  have hcop_l : Nat.Coprime la lb := (hab.coprime_dvd_left hla_dvd).coprime_dvd_right hlb_dvd
  have hcop_ls : Nat.Coprime (la ^ s) (lb ^ s) := hcop_l.pow s s
  refine Nat.dvd_antisymm ?_ ?_
  · have hlab_split : lab = lab.gcd a * lab.gcd b := coprime_factorization_split hab hlab_dvd
    set u := lab.gcd a
    set v := lab.gcd b
    have hua : u ∣ a := Nat.gcd_dvd_right lab a
    have hvb : v ∣ b := Nat.gcd_dvd_right lab b
    have hulab : u ∣ lab := Nat.gcd_dvd_left lab a
    have hvlab : v ∣ lab := Nat.gcd_dvd_left lab b
    have hus_n : u ^ s ∣ n :=
      (pow_dvd_pow_of_dvd hulab s).trans (hlab ▸ Nat.genGcd_dvd_right hs)
    have hvs_n : v ^ s ∣ n :=
      (pow_dvd_pow_of_dvd hvlab s).trans (hlab ▸ Nat.genGcd_dvd_right hs)
    have hus_ga : u ^ s ∣ Nat.genGcd s (a ^ s) n :=
      (Nat.pow_dvd_genGcd_iff hs (Or.inl (pow_ne_zero s ha0))).mpr
        ⟨pow_dvd_pow_of_dvd hua s, hus_n⟩
    have hvs_gb : v ^ s ∣ Nat.genGcd s (b ^ s) n :=
      (Nat.pow_dvd_genGcd_iff hs (Or.inl (pow_ne_zero s hb0))).mpr
        ⟨pow_dvd_pow_of_dvd hvb s, hvs_n⟩
    rw [hlab, hlab_split, mul_pow]
    exact mul_dvd_mul hus_ga hvs_gb
  · rw [hla, hlb, ← mul_pow]
    refine (Nat.pow_dvd_genGcd_iff hs (Or.inl (pow_ne_zero s hab0))).mpr ⟨?_, ?_⟩
    · exact pow_dvd_pow_of_dvd (mul_dvd_mul hla_dvd hlb_dvd) s
    · rw [mul_pow]
      exact hcop_ls.mul_dvd_of_dvd_of_dvd
        (hla ▸ Nat.genGcd_dvd_right hs) (hlb ▸ Nat.genGcd_dvd_right hs)

/-- For $1 \le s$ and coprime $a, b$, `genGcdRoot s ((a * b) ^ s) n` factors multiplicatively. -/
theorem genGcdRoot_pow_mul_coprime {s a b n : ℕ} (hs : 1 ≤ s) (hab : Nat.Coprime a b) :
    genGcdRoot s ((a * b) ^ s) n = genGcdRoot s (a ^ s) n * genGcdRoot s (b ^ s) n := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [Nat.coprime_zero_left] at hab
    subst hab
    have h1 : genGcdRoot s (1 ^ s) n = 1 :=
      genGcdRoot_eq_of_pow_eq hs le_rfl (by rw [one_pow, Nat.genGcd_one_middle hs n])
    rw [zero_mul, h1, mul_one]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp only [Nat.coprime_zero_right] at hab
    subst hab
    have h1 : genGcdRoot s (1 ^ s) n = 1 :=
      genGcdRoot_eq_of_pow_eq hs le_rfl (by rw [one_pow, Nat.genGcd_one_middle hs n])
    rw [mul_zero, h1, one_mul]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  refine Nat.pow_left_injective (n := s) (by omega) ?_
  dsimp only
  rw [mul_pow (genGcdRoot s (a ^ s) n), genGcdRoot_pow hs (Or.inl (pow_ne_zero s hab0)),
    genGcdRoot_pow hs (Or.inl (pow_ne_zero s ha0)),
    genGcdRoot_pow hs (Or.inl (pow_ne_zero s hb0)), genGcd_pow_mul_coprime hs hab]

/-- Prime-power evaluation of `Nat.genGcd s ((p ^ r) ^ s) n` for $1 \le s$, prime $p$, and
$n \neq 0$. -/
theorem genGcd_prime_pow_pow {s p r n : ℕ} (hs : 1 ≤ s) (hp : p.Prime) (hn : n ≠ 0) :
    Nat.genGcd s ((p ^ r) ^ s) n = p ^ (min r (n.factorization p / s) * s) := by
  have hprs0 : (p ^ r) ^ s ≠ 0 := pow_ne_zero s (pow_ne_zero r hp.ne_zero)
  set a := min r (n.factorization p / s)
  refine Nat.dvd_antisymm ?_ ?_
  · obtain ⟨l, _, hl_eq⟩ := Nat.exists_pow_eq_genGcd hs (Or.inl hprs0)
    have hl_dvd_pr : l ∣ p ^ r :=
      (Nat.pow_dvd_pow_iff (by omega)).mp (hl_eq ▸ Nat.genGcd_dvd_left hs)
    obtain ⟨j, hjr, rfl⟩ := (Nat.dvd_prime_pow hp).mp hl_dvd_pr
    have hpow_js : p ^ (j * s) = (p ^ j) ^ s := by rw [← pow_mul]
    have hpjs_n : p ^ (j * s) ∣ n := by
      rw [hpow_js]
      exact hl_eq ▸ Nat.genGcd_dvd_right hs
    have hjs_le : j * s ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hpjs_n
    have hj_div : j ≤ n.factorization p / s :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hjs_le
    have hja : j ≤ a := le_min hjr hj_div
    rw [hl_eq, ← pow_mul]
    exact pow_dvd_pow p (Nat.mul_le_mul_right s hja)
  · have hpow_as : p ^ (a * s) = (p ^ a) ^ s := by rw [← pow_mul]
    rw [hpow_as]
    refine (Nat.pow_dvd_genGcd_iff hs (Or.inl hprs0)).mpr ⟨?_, ?_⟩
    · rw [← hpow_as, ← pow_mul]
      exact pow_dvd_pow p (Nat.mul_le_mul_right s (min_le_left r _))
    · rw [← hpow_as]
      refine (hp.pow_dvd_iff_le_factorization hn).mpr ?_
      calc
        a * s ≤ (n.factorization p / s) * s := Nat.mul_le_mul_right s (min_le_right r _)
        _ ≤ n.factorization p := Nat.div_mul_le_self _ s

end GenGcdAux

/-! ### Private Multiplicative Helpers for Divisor Sums of $|c_d^{(s)}(n)|$ -/

section Helpers

private def absCohenArith (s n : ℕ) : ArithmeticFunction ℕ where
  toFun d := (Int.cohenRamanujanSum s d (n : ℤ)).natAbs
  map_zero' := by simp

private lemma isMultiplicative_absCohenArith {s n : ℕ} (hs : 1 ≤ s) :
    (absCohenArith s n).IsMultiplicative := by
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · simp [absCohenArith, Int.cohenRamanujanSum_one_middle hs]
  · simp only [absCohenArith, ArithmeticFunction.coe_mk]
    rw [Int.cohenRamanujanSum_mul_of_coprime hab, Int.natAbs_mul]

private def grytczukRhsArith (s n : ℕ) : ArithmeticFunction ℕ where
  toFun k := if k = 0 then 0 else 2 ^ ω (k ^ s / Nat.genGcd s (k ^ s) n) * Nat.genGcd s (k ^ s) n
  map_zero' := rfl

private lemma isMultiplicative_grytczukRhsArith {s n : ℕ} (hs : 1 ≤ s) :
    (grytczukRhsArith s n).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {a b} ha hb hab ↦ ?_⟩
  · simp [grytczukRhsArith, Nat.genGcd_one_middle hs n]
  · have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [grytczukRhsArith, ArithmeticFunction.coe_mk, ite_eq_right hab0,
      ite_eq_right ha, ite_eq_right hb]
    have hga : Nat.genGcd s (a ^ s) n ∣ a ^ s := Nat.genGcd_dvd_left hs
    have hgb : Nat.genGcd s (b ^ s) n ∣ b ^ s := Nat.genGcd_dvd_left hs
    have hcop_pow : Nat.Coprime (a ^ s) (b ^ s) := hab.pow s s
    have hcop_quot :
        Nat.Coprime (a ^ s / Nat.genGcd s (a ^ s) n) (b ^ s / Nat.genGcd s (b ^ s) n) :=
      (hcop_pow.coprime_dvd_left (Nat.div_dvd_of_dvd hga)).coprime_dvd_right
        (Nat.div_dvd_of_dvd hgb)
    rw [genGcd_pow_mul_coprime hs hab, mul_pow, ← Nat.div_mul_div_comm hga hgb,
      ArithmeticFunction.cardDistinctFactors_mul hcop_quot, pow_add]
    ring

private lemma absCohenArith_prime_pow_eq {s p j n : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) :
    absCohenArith s n (p ^ j) =
      if p ^ (j * s) ∣ n then p ^ (j * s) - p ^ ((j - 1) * s)
      else if p ^ ((j - 1) * s) ∣ n then p ^ ((j - 1) * s)
      else 0 := by
  simp only [absCohenArith, ArithmeticFunction.coe_mk]
  rw [Int.cohenRamanujanSum_prime_pow hp hj (n : ℤ)]
  simp only [Int.natCast_dvd_natCast]
  by_cases h1 : p ^ (j * s) ∣ n
  · rw [ite_eq_left h1, ite_eq_left h1]
    have hle : p ^ ((j - 1) * s) ≤ p ^ (j * s) :=
      Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right s (by omega))
    have hsub : ((p ^ ((j - 1) * s) : ℕ) : ℤ) * (((p ^ s : ℕ) : ℤ) - 1) =
        (((p ^ (j * s) - p ^ ((j - 1) * s) : ℕ) : ℤ)) := by
      rw [Nat.cast_sub hle]
      have hexp_mul : (j - 1) * s + s = j * s := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hj]
      have hexp : p ^ (j * s) = p ^ ((j - 1) * s) * p ^ s := by
        rw [← pow_add, hexp_mul]
      rw [hexp, Nat.cast_mul]
      ring
    rw [hsub, Int.natAbs_natCast]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : p ^ ((j - 1) * s) ∣ n
    · rw [ite_eq_left h2, ite_eq_left h2, Int.natAbs_neg, Int.natAbs_natCast]
    · rw [ite_eq_right h2, ite_eq_right h2, Int.natAbs_zero]

private lemma sum_absCohenArith_prime_pow {s p r n : ℕ} (hs : 1 ≤ s) (hp : p.Prime)
    (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (r + 1), absCohenArith s n (p ^ j) =
      grytczukRhsArith s n (p ^ r) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [absCohenArith, grytczukRhsArith, Int.cohenRamanujanSum_one_middle hs,
      Nat.genGcd_one_middle hs n]
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
    have hn0 : n ≠ 0 := by omega
    simp only [grytczukRhsArith, ArithmeticFunction.coe_mk, ite_eq_right hpr0]
    rw [genGcd_prime_pow_pow hs hp hn0, ← pow_mul]
    generalize ha_eq : min r (n.factorization p / s) = a
    have har : a ≤ r := ha_eq ▸ min_le_left r _
    have hadiv : a ≤ n.factorization p / s := ha_eq ▸ min_le_right r _
    have hdiv_pow : p ^ (r * s) / p ^ (a * s) = p ^ ((r - a) * s) := by
      rw [Nat.pow_div (Nat.mul_le_mul_right s har) hp.pos, ← Nat.sub_mul]
    rw [hdiv_pow]
    have hsplit : ∑ j ∈ Finset.range (r + 1), absCohenArith s n (p ^ j) =
        ∑ j ∈ Finset.range (a + 1), absCohenArith s n (p ^ j) +
          ∑ j ∈ Finset.Ico (a + 1) (r + 1), absCohenArith s n (p ^ j) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : a + 1 ≤ r + 1)]
    have hprefix : ∀ k ≤ n.factorization p / s,
        ∑ j ∈ Finset.range (k + 1), absCohenArith s n (p ^ j) = p ^ (k * s) := by
      intro k hk_div
      induction k with
      | zero =>
        simp [absCohenArith, Int.cohenRamanujanSum_one_middle hs]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hm1 : 1 ≤ m + 1 := by omega
        have hms_le : (m + 1) * s ≤ n.factorization p := by
          calc
            (m + 1) * s ≤ (n.factorization p / s) * s := Nat.mul_le_mul_right s hk_div
            _ ≤ n.factorization p := Nat.div_mul_le_self _ s
        have hpms_dvd : p ^ ((m + 1) * s) ∣ n :=
          (hp.pow_dvd_iff_le_factorization hn0).mpr hms_le
        rw [absCohenArith_prime_pow_eq hp hm1, ite_eq_left hpms_dvd, Nat.add_sub_cancel]
        have hle : p ^ (m * s) ≤ p ^ ((m + 1) * s) :=
          Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right s (by omega))
        omega
    rw [hsplit, hprefix a hadiv]
    rcases eq_or_lt_of_le har with rfl | ha_lt
    · simp
    · have hsub_pos : (r - a) * s ≠ 0 := mul_ne_zero (by omega) (by omega)
      rw [ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hsub_pos, pow_one]
      have hico_split : ∑ j ∈ Finset.Ico (a + 1) (r + 1), absCohenArith s n (p ^ j) =
          absCohenArith s n (p ^ (a + 1)) +
            ∑ j ∈ Finset.Ico (a + 2) (r + 1), absCohenArith s n (p ^ j) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : a + 1 < r + 1)]
      have hnot_dvd : ∀ j, a + 1 ≤ j → ¬ (p ^ (j * s) ∣ n) := by
        intro j hj hdvd
        have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hdvd
        have hj_div : j ≤ n.factorization p / s :=
          (Nat.le_div_iff_mul_le (by omega)).mpr hle
        have ha_eq' : a = n.factorization p / s := ha_eq ▸ min_eq_right (by omega)
        omega
      have ha1_term : absCohenArith s n (p ^ (a + 1)) = p ^ (a * s) := by
        rw [absCohenArith_prime_pow_eq hp (by omega),
          ite_eq_right (hnot_dvd (a + 1) le_rfl), Nat.add_sub_cancel]
        have has_le : a * s ≤ n.factorization p := by
          calc
            a * s ≤ (n.factorization p / s) * s := Nat.mul_le_mul_right s hadiv
            _ ≤ n.factorization p := Nat.div_mul_le_self _ s
        rw [ite_eq_left ((hp.pow_dvd_iff_le_factorization hn0).mpr has_le)]
      have htail_zero : ∑ j ∈ Finset.Ico (a + 2) (r + 1), absCohenArith s n (p ^ j) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        rw [absCohenArith_prime_pow_eq hp (by omega),
          ite_eq_right (hnot_dvd j (by omega)),
          ite_eq_right (hnot_dvd (j - 1) (by omega))]
      rw [hico_split, ha1_term, htail_zero, add_zero]
      ring

end Helpers

/-! ### Main Theorems and Corollaries of Section 3 -/

/-- **Grytczuk-type exact divisor-sum identity (integer norm form)**: for all positive integers
$k, s, n$,
$$\sum_{d \mid k} \lvert c_d^{(s)}(n) \rvert =
2^{\omega\left(\frac{k^s}{(k^s, n)_s}\right)} (k^s, n)_s.$$ -/
theorem sum_divisors_natAbs_cohenRamanujanSum {k s n : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hn : 1 ≤ n) :
    ∑ d ∈ k.divisors, (Int.cohenRamanujanSum s d (n : ℤ)).natAbs =
      2 ^ ω (k ^ s / Nat.genGcd s (k ^ s) n) * Nat.genGcd s (k ^ s) n := by
  have hk0 : k ≠ 0 := by omega
  have hmult_lhs : (absCohenArith s n * ζ).IsMultiplicative :=
    (isMultiplicative_absCohenArith hs).mul ArithmeticFunction.isMultiplicative_zeta
  have hmult_rhs : (grytczukRhsArith s n).IsMultiplicative :=
    isMultiplicative_grytczukRhsArith hs
  have heq : absCohenArith s n * ζ = grytczukRhsArith s n := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmult_lhs _ hmult_rhs]
    intro p r hp
    rw [ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    exact sum_absCohenArith_prime_pow hs hp hn
  have hk_eq := congrFun (congrArg DFunLike.coe heq) k
  rw [ArithmeticFunction.mul_zeta_apply] at hk_eq
  simpa only [absCohenArith, grytczukRhsArith, ArithmeticFunction.coe_mk, ite_eq_right hk0]
    using hk_eq

/-- **Grytczuk-type exact divisor-sum identity**: for all positive integers $k, s, n$,
$$\sum_{d \mid k} \lVert c_d^{(s)}(n) \rVert =
2^{\omega\left(\frac{k^s}{(k^s, n)_s}\right)} (k^s, n)_s.$$ -/
theorem sum_divisors_norm_cohenRamanujanSum {k s n : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hn : 1 ≤ n) :
    ∑ d ∈ k.divisors, ‖Complex.cohenRamanujanSum s d (n : ℤ)‖ =
      (2 : ℝ) ^ ω (k ^ s / Nat.genGcd s (k ^ s) n) * (Nat.genGcd s (k ^ s) n : ℝ) := by
  have hcongr : ∑ d ∈ k.divisors, ‖Complex.cohenRamanujanSum s d (n : ℤ)‖ =
      ((∑ d ∈ k.divisors, (Int.cohenRamanujanSum s d (n : ℤ)).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Complex.cohenRamanujanSum_eq_int, Complex.norm_intCast, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcongr, sum_divisors_natAbs_cohenRamanujanSum hk hs hn]
  push_cast
  rfl

/-- **Delange-type divisor-sum bound (natural-number form)**: for all positive integers
$k, n, s$,
$$\sum_{q \mid k} \lvert c_q^{(s)}(n) \rvert \le n \cdot 2^{\omega(k)}.$$ -/
theorem sum_divisors_natAbs_cohenRamanujanSum_le {k n s : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hs : 1 ≤ s) :
    ∑ q ∈ k.divisors, (Int.cohenRamanujanSum s q (n : ℤ)).natAbs ≤ n * 2 ^ ω k := by
  rw [sum_divisors_natAbs_cohenRamanujanSum hk hs hn]
  have hks0 : k ^ s ≠ 0 := pow_ne_zero s (by omega)
  have hquot_dvd : k ^ s / Nat.genGcd s (k ^ s) n ∣ k ^ s :=
    Nat.div_dvd_of_dvd (Nat.genGcd_dvd_left hs)
  have hpf_sub : (k ^ s / Nat.genGcd s (k ^ s) n).primeFactors ⊆ k.primeFactors := by
    rw [← Nat.primeFactors_pow (k := s) k (by omega)]
    exact Nat.primeFactors_mono hquot_dvd hks0
  have homega_le : ω (k ^ s / Nat.genGcd s (k ^ s) n) ≤ ω k := by
    rw [omega_eq_card_primeFactors, omega_eq_card_primeFactors]
    exact Finset.card_le_card hpf_sub
  have hpow_le : 2 ^ ω (k ^ s / Nat.genGcd s (k ^ s) n) ≤ 2 ^ ω k :=
    Nat.pow_le_pow_right (by omega) homega_le
  have hgcd_le : Nat.genGcd s (k ^ s) n ≤ n :=
    Nat.le_of_dvd hn (Nat.genGcd_dvd_right hs)
  calc
    2 ^ ω (k ^ s / Nat.genGcd s (k ^ s) n) * Nat.genGcd s (k ^ s) n
      ≤ 2 ^ ω k * n := Nat.mul_le_mul hpow_le hgcd_le
    _ = n * 2 ^ ω k := mul_comm _ _

/-- **Delange-type divisor-sum bound**: for all positive integers $k, n, s$,
$$\sum_{q \mid k} \lVert c_q^{(s)}(n) \rVert \le n \cdot 2^{\omega(k)}.$$ -/
theorem sum_divisors_norm_cohenRamanujanSum_le {k n s : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hs : 1 ≤ s) :
    ∑ q ∈ k.divisors, ‖Complex.cohenRamanujanSum s q (n : ℤ)‖ ≤ (n : ℝ) * (2 : ℝ) ^ ω k := by
  have hcongr : ∑ q ∈ k.divisors, ‖Complex.cohenRamanujanSum s q (n : ℤ)‖ =
      ((∑ q ∈ k.divisors, (Int.cohenRamanujanSum s q (n : ℤ)).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Complex.cohenRamanujanSum_eq_int, Complex.norm_intCast, ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcongr]
  have hnat := Nat.cast_le (α := ℝ).mpr (sum_divisors_natAbs_cohenRamanujanSum_le hk hn hs)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hnat

/-- **Equality identity (natural-number form)**: when $n = m^s$ for a positive integer $m$ and $k$
is a positive multiple of $m \prod_{p \mid m} p$,
$$n \cdot 2^{\omega(k)} = 2^{\omega\left(\frac{k^s}{(k^s, n)_s}\right)} (k^s, n)_s.$$ -/
theorem pow_mul_two_pow_omega_eq_nat {m s k n : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hn : n = m ^ s) (hdvd : m * (∏ p ∈ m.primeFactors, p) ∣ k) :
    n * 2 ^ ω k = 2 ^ ω (k ^ s / Nat.genGcd s (k ^ s) n) * Nat.genGcd s (k ^ s) n := by
  subst hn
  have hmk : m ∣ k := (dvd_mul_right m _).trans hdvd
  have hgcd_eq : Nat.genGcd s (k ^ s) (m ^ s) = m ^ s := by
    rw [Nat.genGcd_pow_eq_pow_gcd hs, Nat.gcd_eq_right hmk]
  have hdiv_eq : k ^ s / m ^ s = (k / m) ^ s := by
    obtain ⟨t, rfl⟩ := hmk
    have ht : 0 < t := Nat.pos_of_mul_pos_left hk
    rw [mul_pow, Nat.mul_div_cancel_left _ (pow_pos hm s), Nat.mul_div_right _ (by omega)]
  have hk0 : k ≠ 0 := by omega
  have hkm0 : k / m ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hmk).mpr ⟨hk0, by omega⟩
  have hpf_eq : (k / m).primeFactors = k.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hkm0, not_false_eq_true, and_true, hk0]
    refine ⟨fun hp ↦ ⟨hp.1, hp.2.trans (Nat.div_dvd_of_dvd hmk)⟩, fun ⟨hp, hpk⟩ ↦ ⟨hp, ?_⟩⟩
    by_cases hpm : p ∣ m
    · have hp_prod : p ∣ ∏ q ∈ m.primeFactors, q :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
      have hmp_k : m * p ∣ k := (mul_dvd_mul_left m hp_prod).trans hdvd
      obtain ⟨t, rfl⟩ := hmp_k
      rw [mul_assoc, Nat.mul_div_right _ (by omega)]
      exact dvd_mul_right p t
    · obtain ⟨t, hkt⟩ := hmk
      have hpt : p ∣ t := (hp.coprime_iff_not_dvd.mpr hpm).dvd_of_dvd_mul_left (hkt ▸ hpk)
      rwa [hkt, Nat.mul_div_right _ (by omega)]
  have homega_eq : ω ((k / m) ^ s) = ω k := by
    rw [omega_eq_card_primeFactors, omega_eq_card_primeFactors,
      Nat.primeFactors_pow (k / m) (by omega), hpf_eq]
  rw [hgcd_eq, hdiv_eq, homega_eq, mul_comm]

/-- **Equality identity**: when $n = m^s$ for a positive integer $m$ and $k$ is a positive
multiple of $m \prod_{p \mid m} p$,
$$n \cdot 2^{\omega(k)} = 2^{\omega\left(\frac{k^s}{(k^s, n)_s}\right)} (k^s, n)_s.$$ -/
theorem pow_mul_two_pow_omega_eq {m s k n : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hn : n = m ^ s) (hdvd : m * (∏ p ∈ m.primeFactors, p) ∣ k) :
    (n : ℝ) * (2 : ℝ) ^ ω k =
      (2 : ℝ) ^ ω (k ^ s / Nat.genGcd s (k ^ s) n) * (Nat.genGcd s (k ^ s) n : ℝ) := by
  have hnat := congrArg (Nat.cast (R := ℝ)) (pow_mul_two_pow_omega_eq_nat hm hs hk hn hdvd)
  push_cast at hnat
  exact hnat

/-- **Equality case in Delange's bound**: when $n = m^s$ for a positive integer $m$ and $k$ is a
positive multiple of $m \prod_{p \mid m} p$,
$$\sum_{q \mid k} \lVert c_q^{(s)}(n) \rVert = n \cdot 2^{\omega(k)}.$$ -/
theorem sum_divisors_norm_cohenRamanujanSum_eq_of_pow {m s k n : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hn : n = m ^ s) (hdvd : m * (∏ p ∈ m.primeFactors, p) ∣ k) :
    ∑ q ∈ k.divisors, ‖Complex.cohenRamanujanSum s q (n : ℤ)‖ = (n : ℝ) * (2 : ℝ) ^ ω k := by
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact Nat.one_le_pow s m hm
  rw [sum_divisors_norm_cohenRamanujanSum hk hs hn1, ← pow_mul_two_pow_omega_eq hm hs hk hn hdvd]

end Papers.arxiv_2312_05936
