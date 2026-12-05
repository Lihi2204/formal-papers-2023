module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Carofiglio, Luigi De Filpo,
   Alessandro Gambini, "$p$-adic valuation of harmonic sums and their connections with
   Wolstenholme primes", arXiv:2303.15010, https://arxiv.org/abs/2303.15010, DOI:
   https://doi.org/10.1007/s13226-023-00387-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15010.HarmonicDescent
public import Papers.arxiv_2303_15010.PowerSumFormula

/-!
# Main Valuation Theorems for Non-Wolstenholme and Wolstenholme Primes

Complete $p$-adic valuation classifications for prime-power harmonic sequences $H(p^m n)$ and
their consequences for the Eswarathasan–Levine divisibility set $J_p$ in
Leonardo Carofiglio, Luigi De Filpo, and Alessandro Gambini,
*$p$-adic valuation of harmonic sums and their connections with Wolstenholme primes*
(`arXiv:2303.15010v1`, `main.tex`), formalized in Lean with
standard axioms:

1. **Non-Wolstenholme prime classification (`\label{non-W-primes}`)**:
   for a prime $p \ge 5$ that is not a Wolstenholme prime and $n \in \mathbb{N}$ with $p \nmid n$:
   - if $\nu_p(H(n)) \ge 4$, then $\nu_p(H(p n)) = 2$ and $\nu_p(H(p^m n)) = 3 - m$ for all
     $m \ge 1$;
   - if $\nu_p(H(n)) = 3$ and no $m \in \mathbb{N}$ satisfies $\nu_p(H(p^m n)) \le 2$, then
     $\nu_p(H(p^m n)) = 2m + 3$ for all $m \in \mathbb{N}$;
   - if $\nu_p(H(n)) = 3$ and some $m \in \mathbb{N}$ satisfies $\nu_p(H(p^m n)) \le 2$, then
     there exists a unique $M \in \mathbb{N}$ with $\nu_p(H(p^M n)) = 0$ ($M \ge 3$), satisfying
     $\nu_p(H(p^m n)) = 2m + 3$ for $m < M / 3 - 1$, $\nu_p(H(p^m n)) \ge 2m + 3$ (with equality
     iff $\nu_p(H(p^m n)) \le M - m$) at $m = M / 3 - 1$, and $\nu_p(H(p^m n)) = M - m$ for
     $m > M / 3 - 1$;
   - combined three-way dichotomy for $\nu_p(H(n)) \ge 3$, two-branch specialization when $M = 3$,
     and general disproof of the printed threshold $m \le M / 3 + 1$.
2. **Wolstenholme prime classification (`\label{W-primes}`)**:
   for a Wolstenholme prime $p$:
   - if $\nu_p(H(n)) = 3$, then $\nu_p(H(p n)) = 2$ and $\nu_p(H(p^m n)) = 3 - m$ for all
     $m \in \mathbb{N}$;
   - if $\nu_p(H(n)) \ge 4$ and no $m \in \mathbb{N}$ satisfies $\nu_p(H(p^m n)) \le 3$, then
     $\nu_p(H(p^m n)) \ge 2m + 4$ for all $m \in \mathbb{N}$;
   - if $\nu_p(H(n)) \ge 4$ and some $m \in \mathbb{N}$ satisfies $\nu_p(H(p^m n)) \le 3$, then
     there exists a unique $M \in \mathbb{N}$ with $\nu_p(H(p^M n)) = 0$ ($M \ge 4$), satisfying
     $\nu_p(H(p^m n)) \ge 2m + 4$ for $m \le (M - 1) / 3 - 1$ and $\nu_p(H(p^m n)) = M - m$ for
     $m > (M - 1) / 3 - 1$;
   - combined three-way dichotomy for $\nu_p(H(n)) \ge 3$ and verification that $n = p - 1$
     satisfies all hypotheses for every Wolstenholme prime $p$.
3. **Consequences for Eswarathasan–Levine's conjecture**:
   any pair $(p, n)$ realizing case (2) for either a non-Wolstenholme prime or a Wolstenholme
   prime yields infinitely many elements $p^m n \in J_p$, so $J_p$ is infinite.

## Main declarations

* `Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_prime_eq_two_of_nonWolstenholme`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_ge_four`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_forall`,
  `Papers.«arxiv-2303.15010».exists_padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul_of_cube_eq_zero`,
  `Papers.«arxiv-2303.15010».nonWolstenholme_harmonic_valuation_dichotomy`,
  `Papers.«arxiv-2303.15010».not_nonWolstenholme_printed_threshold_of_hypotheses`
* `Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_prime_eq_two_of_isWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime_eq_three`,
  `Papers.«arxiv-2303.15010».two_mul_add_four_le_padicValRat_harmonic_of_isWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».exists_padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».wolstenholme_harmonic_valuation_dichotomy`,
  `Papers.«arxiv-2303.15010».wolstenholme_pred_satisfies_hypotheses`,
  `Papers.«arxiv-2303.15010».not_wolstenholme_printed_threshold_of_hypotheses`
* `Papers.«arxiv-2303.15010».infinite_harmonicDivisibleSet_of_nonWolstenholme_case_two`,
  `Papers.«arxiv-2303.15010».infinite_harmonicDivisibleSet_of_isWolstenholmePrime_case_two`

## Source correspondence

* `main.tex`, Section 2 (line 200):
  `Papers.«arxiv-2303.15010».wolstenholme_pred_satisfies_hypotheses`.
* `main.tex`, Section 2, Theorem 2.5 (`\label{non-W-primes}`,
  lines 204–221) and Section 4.1 (lines 590–722):
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_prime_eq_two_of_nonWolstenholme`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_ge_four`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_forall`,
  `Papers.«arxiv-2303.15010».exists_padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul_of_cube_eq_zero`,
  `Papers.«arxiv-2303.15010».nonWolstenholme_harmonic_valuation_dichotomy`,
  `Papers.«arxiv-2303.15010».not_nonWolstenholme_printed_threshold_of_hypotheses`.
* `main.tex`, Section 2, Theorem 2.6 (`\label{W-primes}`,
  lines 223–239) and Section 4.2 (lines 724–807):
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_mul_prime_eq_two_of_isWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime_eq_three`,
  `Papers.«arxiv-2303.15010».two_mul_add_four_le_padicValRat_harmonic_of_isWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».exists_padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime`,
  `Papers.«arxiv-2303.15010».wolstenholme_harmonic_valuation_dichotomy`,
  `Papers.«arxiv-2303.15010».not_wolstenholme_printed_threshold_of_hypotheses`.
* `main.tex`, Section 5 (line 810):
  `Papers.«arxiv-2303.15010».infinite_harmonicDivisibleSet_of_nonWolstenholme_case_two`,
  `Papers.«arxiv-2303.15010».infinite_harmonicDivisibleSet_of_isWolstenholmePrime_case_two`.
-/

public section

namespace Papers.arxiv_2303_15010

/-! ### Auxiliary Valuation and Cubic-Descent Lemmas -/

private lemma harmonic_pos_of_one_le {n : ℕ} (hn : 1 ≤ n) : (0 : ℚ) < harmonic n := by
  rcases n with _ | m
  · omega
  · clear hn
    rw [harmonic_succ]
    have hnn : (0 : ℚ) ≤ harmonic m := by
      induction m with
      | zero => rw [harmonic_zero]
      | succ k ih =>
        rw [harmonic_succ]
        exact add_nonneg ih (by positivity)
    have hpos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ)⁻¹ := by positivity
    linarith

private lemma one_le_of_one_le_padicValRat_harmonic (p : ℕ) {n : ℕ}
    (hv : 1 ≤ padicValRat p (harmonic n)) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [harmonic_zero, padicValRat.zero] at hv
    omega
  · exact hn

private lemma one_le_of_not_dvd {p n : ℕ} (hn : ¬ p ∣ n) : 1 ≤ n :=
  Nat.pos_of_ne_zero fun h0 ↦ hn (h0 ▸ dvd_zero p)

private lemma padicValRat_natCast_eq_zero_of_not_dvd {p c : ℕ} (hc0 : c ≠ 0) (hndvd : ¬ p ∣ c) :
    (c : ℚ) ≠ 0 ∧ padicValRat p (c : ℚ) = 0 := by
  refine ⟨Nat.cast_ne_zero.mpr hc0, ?_⟩
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]

private lemma padicValRat_three_eq_zero {p : ℕ} (hp5 : 5 ≤ p) :
    padicValRat p (3 : ℚ) = 0 := by
  have hndvd : ¬ p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa only [Nat.cast_ofNat] using (padicValRat_natCast_eq_zero_of_not_dvd (by decide) hndvd).2

private lemma padicValRat_harmonic_div_pow {p n m : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    harmonic n / (p : ℚ) ^ m ≠ 0 ∧
      padicValRat p (harmonic n / (p : ℚ) ^ m) = padicValRat p (harmonic n) - (m : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hHn : harmonic n ≠ 0 := (harmonic_pos_of_one_le hn).ne'
  have hpm : (p : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨div_ne_zero hHn hpm, ?_⟩
  rw [padicValRat.div hHn hpm, padicValRat.pow, padicValRat.self hp.one_lt, mul_one]

private lemma padicValRat_harmonic_mul_prime_eq_two_of_cube_eq_zero {p N : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hN : 1 ≤ N) (hCube : padicValRat p (harmonic (p ^ 3 * N)) = 0) :
    padicValRat p (harmonic (p * N)) = 2 := by
  have hCubePos : 1 ≤ p ^ 3 * N := Nat.mul_pos (Nat.one_le_pow 3 p hp.pos) hN
  have hCubeNe : harmonic (p ^ 3 * N) ≠ 0 := (harmonic_pos_of_one_le hCubePos).ne'
  have hSq := (padicBigO_harmonic_prime_sq_mul_sub_div hp hp5 (p * N)).symm_sub
  rw [show p ^ 2 * (p * N) = p ^ 3 * N by ring] at hSq
  have hvDiv := (hSq.padicValRat_eq_of_lt hp hCubeNe (by omega)).2.trans hCube
  have hDiv := (padicValRat_harmonic_div_pow hp (Nat.mul_pos hp.pos hN) (m := 2)).2
  omega

private lemma three_le_padicValRat_harmonic_mul_prime_of_cube_padicBigO {p N : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hN : 1 ≤ N) (hCube : PadicBigO p 1 (harmonic (p ^ 3 * N))) :
    3 ≤ padicValRat p (harmonic (p * N)) := by
  have hSq := (padicBigO_harmonic_prime_sq_mul_sub_div hp hp5 (p * N)).symm_sub
  rw [show p ^ 2 * (p * N) = p ^ 3 * N by ring] at hSq
  have hDivO : PadicBigO p 1 (harmonic (p * N) / (p : ℚ) ^ 2) := by
    simpa only [sub_add_cancel] using hSq.add hp hCube
  have hScaled := hDivO.mul_prime_pow hp (m := 2)
  have hp2Ne : (p : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [mul_div_cancel₀ _ hp2Ne, show (1 : ℤ) + ((2 : ℕ) : ℤ) = 3 by decide] at hScaled
  exact hScaled.le_padicValRat (harmonic_pos_of_one_le (Nat.mul_pos hp.pos hN)).ne'

/-! ### Non-Wolstenholme Primes -/

/-- For every non-Wolstenholme prime $p \ge 5$ and $n \in \mathbb{N}$ with $p \nmid n$, if
$\nu_p(H(n)) \ge 4$, then $\nu_p(H(p n)) = 2$. -/
theorem padicValRat_harmonic_mul_prime_eq_two_of_nonWolstenholme {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) (hn : ¬ p ∣ n)
    (hv4 : 4 ≤ padicValRat p (harmonic n)) :
    padicValRat p (harmonic (p * n)) = 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn1 : 1 ≤ n := one_le_of_not_dvd hn
  have hCube := padicBigO_harmonic_prime_cube_mul hp hp5 n
  have hDivO : PadicBigO p 1 (harmonic n / (p : ℚ) ^ 3) := by
    refine PadicBigO.of_le_padicValRat ?_
    have hDiv := (padicValRat_harmonic_div_pow hp hn1 (m := 3)).2
    omega
  have hRed : PadicBigO p 1
      (harmonic (p ^ 3 * n) - (-(bernoulli (p - 3) / 3 * (n : ℚ) ^ 2))) := by
    have hSub :
        (harmonic n / (p : ℚ) ^ 3 - bernoulli (p - 3) / 3 * (n : ℚ) ^ 2) -
          (-(bernoulli (p - 3) / 3 * (n : ℚ) ^ 2)) =
        harmonic n / (p : ℚ) ^ 3 := by
      ring
    exact hCube.trans_sub hp (hSub.symm ▸ hDivO)
  obtain ⟨hBNe, hvB⟩ :=
    padicValRat_bernoulli_sub_three_eq_zero_of_not_isWolstenholmePrime hp hp5 hNW
  have h3Ne : (3 : ℚ) ≠ 0 := by norm_num
  have hn0 : n ≠ 0 := by omega
  have hn2NotDvd : ¬ p ∣ n ^ 2 := fun hd ↦ hn (hp.dvd_of_dvd_pow hd)
  obtain ⟨hn2Ne, hvn2⟩ := padicValRat_natCast_eq_zero_of_not_dvd (pow_ne_zero 2 hn0) hn2NotDvd
  rw [Nat.cast_pow] at hn2Ne hvn2
  set y : ℚ := -(bernoulli (p - 3) / 3 * (n : ℚ) ^ 2)
  have hyNe : y ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hBNe h3Ne) hn2Ne)
  have hvy : padicValRat p y = 0 := by
    dsimp only [y]
    rw [padicValRat.neg, padicValRat.mul (div_ne_zero hBNe h3Ne) hn2Ne,
      padicValRat.div hBNe h3Ne, hvB, padicValRat_three_eq_zero hp5, hvn2]
    norm_num
  have hvCube : padicValRat p (harmonic (p ^ 3 * n)) = 0 :=
    (hRed.padicValRat_eq_of_lt hp hyNe (by omega)).2.trans hvy
  exact padicValRat_harmonic_mul_prime_eq_two_of_cube_eq_zero hp hp5 hn1 hvCube

/-- Full prime-power valuation descent for a non-Wolstenholme prime $p \ge 5$ when $p \nmid n$ and
$\nu_p(H(n)) \ge 4$: for every $m \ge 1$, $\nu_p(H(p^m n)) = 3 - m$. -/
theorem padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_ge_four {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) (hn : ¬ p ∣ n)
    (hv4 : 4 ≤ padicValRat p (harmonic n)) {m : ℕ} (hm : 1 ≤ m) :
    padicValRat p (harmonic (p ^ m * n)) = 3 - (m : ℤ) := by
  have hn1 : 1 ≤ n := one_le_of_not_dvd hn
  have hpn1 : 1 ≤ p * n := Nat.mul_pos hp.pos hn1
  have hvpn : padicValRat p (harmonic (p * n)) = 2 :=
    padicValRat_harmonic_mul_prime_eq_two_of_nonWolstenholme hp hp5 hNW hn hv4
  have hPow : p ^ m * n = p ^ (m - 1) * (p * n) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_assoc]
  rw [hPow, padicValRat_harmonic_prime_pow_mul hp hp5 hpn1 (by omega) (m - 1), hvpn]
  omega

/-- For every non-Wolstenholme prime $p \ge 5$ and $n \in \mathbb{N}$ with $p \nmid n$, if
$\nu_p(H(n)) = 3$ and there does not exist $m \in \mathbb{N}$ with $\nu_p(H(p^m n)) \le 2$, then
$\nu_p(H(p^m n)) = 2m + 3$ for every $m \in \mathbb{N}$. -/
theorem padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_forall {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) (hn : ¬ p ∣ n)
    (hv3 : padicValRat p (harmonic n) = 3)
    (hno : ¬ ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 2) (m : ℕ) :
    padicValRat p (harmonic (p ^ m * n)) = 2 * (m : ℤ) + 3 := by
  rcases m with _ | j
  · simpa using hv3
  · set j' : ℕ := j + 1
    set K : ℕ := 2 * j' + 4
    have hK3 : 3 ≤ K := by dsimp only [K]; omega
    have hn1 : 1 ≤ n := one_le_of_not_dvd hn
    have hpj1 : 1 ≤ p ^ j' * n := Nat.mul_pos (Nat.one_le_pow j' p hp.pos) hn1
    have hExp := padicBigO_harmonic_prime_pow_mul_sub_sum hp hp5 K (p ^ j' * n)
    have hLhsGe3 : 3 ≤ padicValRat p (harmonic (p ^ (K + j') * n)) := by
      by_contra! hlt
      exact hno ⟨K + j', by omega⟩
    have hLhsO : PadicBigO p 1 (harmonic (p ^ K * (p ^ j' * n))) := by
      rw [show p ^ K * (p ^ j' * n) = p ^ (K + j') * n by rw [← mul_assoc, ← pow_add]]
      exact PadicBigO.of_le_padicValRat (by omega)
    have hSumO : PadicBigO p 1
        (harmonic (p ^ j' * n) / (p : ℚ) ^ K - (-harmonicPrimePowSum p K (p ^ j' * n))) := by
      have hAdd : PadicBigO p 1
          (harmonic (p ^ j' * n) / (p : ℚ) ^ K + harmonicPrimePowSum p K (p ^ j' * n)) := by
        simpa only [sub_add_cancel] using hExp.symm_sub.add hp hLhsO
      simpa only [sub_neg_eq_add] using hAdd
    obtain ⟨hSNe, hvS⟩ :=
      padicValRat_harmonicPrimePowSum_nonWolstenholme (j := j') hp hp5 hNW hK3 hn
    have hNegSNe : -harmonicPrimePowSum p K (p ^ j' * n) ≠ 0 := neg_ne_zero.mpr hSNe
    have hKEq : (K : ℤ) = 2 * (j' : ℤ) + 4 := by dsimp only [K]; push_cast; ring
    have hvNegS : padicValRat p (-harmonicPrimePowSum p K (p ^ j' * n)) =
        2 * (j' : ℤ) + 3 - (K : ℤ) := by
      rw [padicValRat.neg, hvS]
    have hvDiv := (hSumO.padicValRat_eq_of_lt hp hNegSNe (by omega)).2.trans hvNegS
    have hDiv := (padicValRat_harmonic_div_pow hp hpj1 (m := K)).2
    have hj'Eq : (j' : ℤ) = ((j + 1 : ℕ) : ℤ) := rfl
    omega

private lemma exists_unique_zero_valuation_of_nonWolstenholme_aux {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hv3 : padicValRat p (harmonic n) = 3)
    (hex : ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 2) :
    ∃ M : ℕ, 3 ≤ M ∧
      (∀ m : ℕ, M - 2 ≤ m → padicValRat p (harmonic (p ^ m * n)) = (M : ℤ) - (m : ℤ)) ∧
      (∀ M' : ℕ, padicValRat p (harmonic (p ^ M' * n)) = 0 → M' = M) := by
  classical
  have hn1 : 1 ≤ n := one_le_of_one_le_padicValRat_harmonic p (by omega)
  set r₀ : ℕ := Nat.find hex
  have hr₀_le : padicValRat p (harmonic (p ^ r₀ * n)) ≤ 2 := Nat.find_spec hex
  have hr₀_pos : 1 ≤ r₀ := by
    rcases Nat.eq_zero_or_pos r₀ with h0 | hpos
    · rw [h0, pow_zero, one_mul, hv3] at hr₀_le; omega
    · exact hpos
  have hPrevGe3 : 3 ≤ padicValRat p (harmonic (p ^ (r₀ - 1) * n)) := by
    have hNotLe := Nat.find_min hex (m := r₀ - 1) (by omega)
    omega
  have hr₀_ge : 2 ≤ padicValRat p (harmonic (p ^ r₀ * n)) := by
    have hPrevPos : 1 ≤ p ^ (r₀ - 1) * n := Nat.mul_pos (Nat.one_le_pow _ p hp.pos) hn1
    have hStep := two_le_padicValRat_harmonic_mul_prime_of_three_le hp hp5 hPrevPos hPrevGe3
    rwa [show p * (p ^ (r₀ - 1) * n) = p ^ r₀ * n by
      rw [← mul_assoc, ← pow_succ', show r₀ - 1 + 1 = r₀ by omega]] at hStep
  have hr₀_eq : padicValRat p (harmonic (p ^ r₀ * n)) = 2 := by omega
  have hAfter : ∀ m : ℕ, r₀ ≤ m →
      padicValRat p (harmonic (p ^ m * n)) = ((r₀ + 2 : ℕ) : ℤ) - (m : ℤ) := by
    intro m hm
    have hr₀Pos : 1 ≤ p ^ r₀ * n := Nat.mul_pos (Nat.one_le_pow r₀ p hp.pos) hn1
    have hPow : p ^ m * n = p ^ (m - r₀) * (p ^ r₀ * n) := by
      rw [← mul_assoc, ← pow_add, show m - r₀ + r₀ = m by omega]
    rw [hPow, padicValRat_harmonic_prime_pow_mul hp hp5 hr₀Pos (by omega) (m - r₀), hr₀_eq]
    omega
  refine ⟨r₀ + 2, by omega, fun m hm ↦ hAfter m (by omega), fun M' hM'0 ↦ ?_⟩
  rcases lt_or_ge M' r₀ with hlt | hge
  · have hNotLe := Nat.find_min hex hlt
    omega
  · have hEq := hAfter M' hge
    omega

/-- For every non-Wolstenholme prime $p \ge 5$ and $n \in \mathbb{N}$ with $p \nmid n$, if
$\nu_p(H(n)) = 3$ and there exists $m \in \mathbb{N}$ such that $\nu_p(H(p^m n)) \le 2$, then
there exists a unique $M \in \mathbb{N}$ satisfying $\nu_p(H(p^M n)) = 0$, $3 \le M$, and for
every $m \in \mathbb{N}$:
- if $m < M / 3 - 1$, then $\nu_p(H(p^m n)) = 2m + 3$;
- if $m = M / 3 - 1$, then $\nu_p(H(p^m n)) \ge 2m + 3$, with equality $\nu_p(H(p^m n)) = 2m + 3$
  if and only if $\nu_p(H(p^m n)) \le M - m$;
- if $m > M / 3 - 1$, then $\nu_p(H(p^m n)) = M - m$. -/
theorem exists_padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) (hn : ¬ p ∣ n)
    (hv3 : padicValRat p (harmonic n) = 3)
    (hex : ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 2) :
    ∃! M : ℕ, padicValRat p (harmonic (p ^ M * n)) = 0 ∧ 3 ≤ M ∧
      ∀ m : ℕ,
        ((m : ℚ) < (M : ℚ) / 3 - 1 →
          padicValRat p (harmonic (p ^ m * n)) = 2 * (m : ℤ) + 3) ∧
        ((m : ℚ) = (M : ℚ) / 3 - 1 →
          2 * (m : ℤ) + 3 ≤ padicValRat p (harmonic (p ^ m * n)) ∧
            (padicValRat p (harmonic (p ^ m * n)) = 2 * (m : ℤ) + 3 ↔
              padicValRat p (harmonic (p ^ m * n)) ≤ (M : ℤ) - (m : ℤ))) ∧
        ((M : ℚ) / 3 - 1 < (m : ℚ) →
          padicValRat p (harmonic (p ^ m * n)) = (M : ℤ) - (m : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, hM3, hAfter, hUniqZero⟩ :=
    exists_unique_zero_valuation_of_nonWolstenholme_aux hp hp5 hv3 hex
  have hM0 : padicValRat p (harmonic (p ^ M * n)) = 0 := by simpa using hAfter M (by omega)
  refine ⟨M, ⟨hM0, hM3, fun m ↦ ?_⟩, fun M' hM' ↦ hUniqZero M' hM'.1⟩
  have hn1 : 1 ≤ n := one_le_of_not_dvd hn
  have hpm1 : 1 ≤ p ^ m * n := Nat.mul_pos (Nat.one_le_pow m p hp.pos) hn1
  have hMm1 : 1 ≤ p ^ (M + m) * n := Nat.mul_pos (Nat.one_le_pow (M + m) p hp.pos) hn1
  let L : ℚ := harmonic (p ^ M * (p ^ m * n))
  let A : ℚ := harmonic (p ^ m * n) / (p : ℚ) ^ M
  let S : ℚ := harmonicPrimePowSum p M (p ^ m * n)
  have hLEq : L = harmonic (p ^ (M + m) * n) := by
    dsimp only [L]
    rw [pow_add, mul_assoc]
  have hLNe : L ≠ 0 := hLEq ▸ (harmonic_pos_of_one_le hMm1).ne'
  have hvL : padicValRat p L = -(m : ℤ) := by
    rw [hLEq, hAfter (M + m) (by omega)]
    push_cast
    ring
  obtain ⟨hANe, hvA⟩ : A ≠ 0 ∧ padicValRat p A = padicValRat p (harmonic (p ^ m * n)) - (M : ℤ) :=
    padicValRat_harmonic_div_pow hp hpm1 (m := M)
  obtain ⟨hSNe, hvS⟩ : S ≠ 0 ∧ padicValRat p S = 2 * (m : ℤ) + 3 - (M : ℤ) :=
    padicValRat_harmonicPrimePowSum_nonWolstenholme (j := m) hp hp5 hNW hM3 hn
  have hExp : PadicBigO p 1 ((A + S) - L) :=
    (padicBigO_harmonic_prime_pow_mul_sub_sum hp hp5 M (p ^ m * n)).symm_sub
  obtain ⟨hASNe, hvAS⟩ := hExp.padicValRat_eq_of_lt hp hLNe (by omega)
  rw [hvL] at hvAS
  refine ⟨fun hLt ↦ ?_, fun hEq ↦ ?_, fun hGt ↦ ?_⟩
  · have hZ : 3 * (m : ℤ) + 3 < (M : ℤ) := by
      have hQ : 3 * (m : ℚ) + 3 < (M : ℚ) := by linarith
      exact_mod_cast hQ
    by_contra hNeVal
    have hvANeS : padicValRat p A ≠ padicValRat p S := by omega
    have hMin := padicValRat.add_eq_min hASNe hANe hSNe hvANeS
    omega
  · have hZ : 3 * (m : ℤ) + 3 = (M : ℤ) := by
      have hQ : 3 * (m : ℚ) + 3 = (M : ℚ) := by linarith
      exact_mod_cast hQ
    have hGe : 2 * (m : ℤ) + 3 ≤ padicValRat p (harmonic (p ^ m * n)) := by
      by_contra! hLtVal
      have hvALtS : padicValRat p A < padicValRat p S := by omega
      have hAddEq := padicValRat.add_eq_of_lt hASNe hANe hSNe hvALtS
      omega
    exact ⟨hGe, by omega⟩
  · have hZ : (M : ℤ) < 3 * (m : ℤ) + 3 := by
      have hQ : (M : ℚ) < 3 * (m : ℚ) + 3 := by linarith
      exact_mod_cast hQ
    have hSubEq : (A + S) + (-S) = A := add_neg_cancel_right A S
    have hNegSNe : -S ≠ 0 := neg_ne_zero.mpr hSNe
    have hvNegS : padicValRat p (-S) = padicValRat p S := padicValRat.neg S
    have hvLt : padicValRat p (A + S) < padicValRat p (-S) := by omega
    have hvAdd := padicValRat.add_eq_of_lt (hSubEq.symm ▸ hANe) hASNe hNegSNe hvLt
    rw [hSubEq] at hvAdd
    omega

/-- Two-branch specialization when $M = 3$: for any prime $p \ge 5$ and $n \in \mathbb{N}$ with
$\nu_p(H(n)) = 3$ and $\nu_p(H(p^3 n)) = 0$, $\nu_p(H(p^m n))$ equals $2m + 3$ at $m = 0$ and
$3 - m$ for all $m \ge 1$. -/
theorem padicValRat_harmonic_prime_pow_mul_of_cube_eq_zero {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hv3 : padicValRat p (harmonic n) = 3)
    (hM3 : padicValRat p (harmonic (p ^ 3 * n)) = 0) (m : ℕ) :
    padicValRat p (harmonic (p ^ m * n)) =
      if m = 0 then 2 * (m : ℤ) + 3 else 3 - (m : ℤ) := by
  rcases m with _ | k
  · simpa using hv3
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hn1 : 1 ≤ n := one_le_of_one_le_padicValRat_harmonic p (by omega)
    have hpn1 : 1 ≤ p * n := Nat.mul_pos hp.pos hn1
    have hvpn : padicValRat p (harmonic (p * n)) = 2 :=
      padicValRat_harmonic_mul_prime_eq_two_of_cube_eq_zero hp hp5 hn1 hM3
    rw [pow_succ, mul_assoc, padicValRat_harmonic_prime_pow_mul hp hp5 hpn1 (by omega) k, hvpn]
    push_cast
    ring

/-- Exhaustive three-way $p$-adic valuation dichotomy for a non-Wolstenholme prime $p \ge 5$ and
$n \in \mathbb{N}$ satisfying $p \nmid n$ and $\nu_p(H(n)) \ge 3$. -/
theorem nonWolstenholme_harmonic_valuation_dichotomy {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) (hn : ¬ p ∣ n)
    (hv : 3 ≤ padicValRat p (harmonic n)) :
    (4 ≤ padicValRat p (harmonic n) ∧
        padicValRat p (harmonic (p * n)) = 2 ∧
        ∀ m : ℕ, 1 ≤ m → padicValRat p (harmonic (p ^ m * n)) = 3 - (m : ℤ)) ∨
      (padicValRat p (harmonic n) = 3 ∧
        (¬ ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 2) ∧
        ∀ m : ℕ, padicValRat p (harmonic (p ^ m * n)) = 2 * (m : ℤ) + 3) ∨
      (padicValRat p (harmonic n) = 3 ∧
        (∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 2) ∧
        ∃! M : ℕ, padicValRat p (harmonic (p ^ M * n)) = 0 ∧ 3 ≤ M ∧
          ∀ m : ℕ,
            ((m : ℚ) < (M : ℚ) / 3 - 1 →
              padicValRat p (harmonic (p ^ m * n)) = 2 * (m : ℤ) + 3) ∧
            ((m : ℚ) = (M : ℚ) / 3 - 1 →
              2 * (m : ℤ) + 3 ≤ padicValRat p (harmonic (p ^ m * n)) ∧
                (padicValRat p (harmonic (p ^ m * n)) = 2 * (m : ℤ) + 3 ↔
                  padicValRat p (harmonic (p ^ m * n)) ≤ (M : ℤ) - (m : ℤ))) ∧
            ((M : ℚ) / 3 - 1 < (m : ℚ) →
              padicValRat p (harmonic (p ^ m * n)) = (M : ℤ) - (m : ℤ))) := by
  rcases eq_or_lt_of_le hv with hvEq | hvGt
  · by_cases hex : ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 2
    · exact Or.inr (Or.inr ⟨hvEq.symm, hex,
        exists_padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme hp hp5 hNW hn hvEq.symm hex⟩)
    · exact Or.inr (Or.inl ⟨hvEq.symm, hex,
        padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_forall hp hp5 hNW hn hvEq.symm hex⟩)
  · have hv4 : 4 ≤ padicValRat p (harmonic n) := by omega
    exact Or.inl ⟨hv4,
      padicValRat_harmonic_mul_prime_eq_two_of_nonWolstenholme hp hp5 hNW hn hv4,
      fun m hm ↦ padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_ge_four
        hp hp5 hNW hn hv4 hm⟩

/-- Disproof of the printed threshold $m \le M / 3 + 1$: for every non-Wolstenholme prime
$p \ge 5$ and $n \in \mathbb{N}$ with $p \nmid n$, $\nu_p(H(n)) = 3$, and
$\exists m, \nu_p(H(p^m n)) \le 2$, there is no $M \in \mathbb{N}$ with $\nu_p(H(p^M n)) = 0$ such
that $\nu_p(H(p^m n)) = 2m + 3$ holds for all $1 \le m \le M / 3 + 1$. -/
theorem not_nonWolstenholme_printed_threshold_of_hypotheses {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) (hn : ¬ p ∣ n)
    (hv3 : padicValRat p (harmonic n) = 3)
    (hex : ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 2) :
    ¬ ∃ M : ℕ, padicValRat p (harmonic (p ^ M * n)) = 0 ∧
      ∀ m : ℕ, 1 ≤ m →
        ((m : ℚ) ≤ (M : ℚ) / 3 + 1 →
          padicValRat p (harmonic (p ^ m * n)) = 2 * (m : ℤ) + 3) := by
  obtain ⟨M, ⟨hM0, hM3, hFormula⟩, _⟩ :=
    exists_padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme hp hp5 hNW hn hv3 hex
  obtain ⟨M₂, _, _, hUniqZero⟩ :=
    exists_unique_zero_valuation_of_nonWolstenholme_aux hp hp5 hv3 hex
  rintro ⟨M', hM'0, hPrinted⟩
  have hM'Eq : M' = M := (hUniqZero M' hM'0).trans (hUniqZero M hM0).symm
  rw [hM'Eq] at hPrinted
  set m : ℕ := M / 3 + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hDivLe : 3 * (M / 3) ≤ M := Nat.mul_div_le M 3
  have hDivGt : M < 3 * (M / 3) + 3 := by omega
  have hmLePrinted : (m : ℚ) ≤ (M : ℚ) / 3 + 1 := by
    have hQ : 3 * ((M / 3 : ℕ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast hDivLe
    dsimp only [m]
    push_cast
    linarith
  have hmGtTrue : (M : ℚ) / 3 - 1 < (m : ℚ) := by
    have hQ : (M : ℚ) < 3 * ((M / 3 : ℕ) : ℚ) + 3 := by exact_mod_cast hDivGt
    dsimp only [m]
    push_cast
    linarith
  have hv1 := hPrinted m hm1 hmLePrinted
  have hv2 := (hFormula m).2.2 hmGtTrue
  have hContr : 3 * (m : ℤ) + 3 = (M : ℤ) := by omega
  have hmEq : (m : ℤ) = ((M / 3 : ℕ) : ℤ) + 1 := by dsimp only [m]; push_cast; ring
  omega

/-! ### Wolstenholme Primes -/

private lemma padicBigO_harmonic_prime_cube_mul_of_isWolstenholmePrime {p : ℕ}
    (hW : IsWolstenholmePrime p) (n : ℕ) :
    PadicBigO p 1 (harmonic (p ^ 3 * n) - harmonic n / (p : ℚ) ^ 3) := by
  obtain ⟨hp, hp5, _⟩ := isWolstenholmePrime_iff.mp hW
  have : Fact p.Prime := ⟨hp⟩
  have hBO : PadicBigO p 1 (bernoulli (p - 3)) :=
    (isWolstenholmePrime_iff_padicBigO hp hp5).mp hW
  have hInv3 : PadicBigO p 0 ((1 : ℚ) / 3) := by
    refine PadicBigO.of_le_padicValRat ?_
    rw [padicValRat.div one_ne_zero (by norm_num), padicValRat.one, padicValRat_three_eq_zero hp5,
      sub_zero]
  have hTermO : PadicBigO p 1 (bernoulli (p - 3) / 3 * (n : ℚ) ^ 2) := by
    have hMul := (hBO.mul_of_nonneg hp hInv3).mul_natCast hp (n ^ 2)
    have hEq : bernoulli (p - 3) * ((1 : ℚ) / 3) * (((n ^ 2 : ℕ) : ℚ)) =
        bernoulli (p - 3) / 3 * (n : ℚ) ^ 2 := by
      push_cast
      ring
    rwa [hEq] at hMul
  have hCube := padicBigO_harmonic_prime_cube_mul hp hp5 n
  have hSub :
      harmonic (p ^ 3 * n) - harmonic n / (p : ℚ) ^ 3 =
        (harmonic (p ^ 3 * n) -
          (harmonic n / (p : ℚ) ^ 3 - bernoulli (p - 3) / 3 * (n : ℚ) ^ 2)) -
        bernoulli (p - 3) / 3 * (n : ℚ) ^ 2 := by
    ring
  rw [hSub]
  exact hCube.sub hp hTermO

private lemma three_le_padicValRat_harmonic_mul_prime_of_isWolstenholmePrime {p N : ℕ}
    (hW : IsWolstenholmePrime p) (hv4 : 4 ≤ padicValRat p (harmonic N)) :
    3 ≤ padicValRat p (harmonic (p * N)) := by
  obtain ⟨hp, hp5, _⟩ := isWolstenholmePrime_iff.mp hW
  have hN1 : 1 ≤ N := one_le_of_one_le_padicValRat_harmonic p (by omega)
  have hCubeDiff := padicBigO_harmonic_prime_cube_mul_of_isWolstenholmePrime hW N
  have hDivO : PadicBigO p 1 (harmonic N / (p : ℚ) ^ 3) := by
    refine PadicBigO.of_le_padicValRat ?_
    have hDiv := (padicValRat_harmonic_div_pow hp hN1 (m := 3)).2
    omega
  have hCubeO : PadicBigO p 1 (harmonic (p ^ 3 * N)) := by
    simpa only [sub_add_cancel] using hCubeDiff.add hp hDivO
  exact three_le_padicValRat_harmonic_mul_prime_of_cube_padicBigO hp hp5 hN1 hCubeO

/-- For every Wolstenholme prime $p$ and $n \in \mathbb{N}$, if $\nu_p(H(n)) = 3$, then
$\nu_p(H(p n)) = 2$. -/
theorem padicValRat_harmonic_mul_prime_eq_two_of_isWolstenholmePrime {p n : ℕ}
    (hW : IsWolstenholmePrime p) (hv3 : padicValRat p (harmonic n) = 3) :
    padicValRat p (harmonic (p * n)) = 2 := by
  obtain ⟨hp, hp5, _⟩ := isWolstenholmePrime_iff.mp hW
  have hn1 : 1 ≤ n := one_le_of_one_le_padicValRat_harmonic p (by omega)
  have hCubeDiff := padicBigO_harmonic_prime_cube_mul_of_isWolstenholmePrime hW n
  obtain ⟨hDivNe, hvDiv⟩ := padicValRat_harmonic_div_pow hp hn1 (m := 3)
  have hvDiv0 : padicValRat p (harmonic n / (p : ℚ) ^ 3) = 0 := by omega
  have hvCube : padicValRat p (harmonic (p ^ 3 * n)) = 0 :=
    (hCubeDiff.padicValRat_eq_of_lt hp hDivNe (by omega)).2.trans hvDiv0
  exact padicValRat_harmonic_mul_prime_eq_two_of_cube_eq_zero hp hp5 hn1 hvCube

/-- Full prime-power valuation descent for a Wolstenholme prime $p$ when $\nu_p(H(n)) = 3$: for
every $m \in \mathbb{N}$, $\nu_p(H(p^m n)) = 3 - m$. -/
theorem padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime_eq_three {p n : ℕ}
    (hW : IsWolstenholmePrime p) (hv3 : padicValRat p (harmonic n) = 3) (m : ℕ) :
    padicValRat p (harmonic (p ^ m * n)) = 3 - (m : ℤ) := by
  rcases m with _ | k
  · simpa using hv3
  · obtain ⟨hp, hp5, _⟩ := isWolstenholmePrime_iff.mp hW
    have hn1 : 1 ≤ n := one_le_of_one_le_padicValRat_harmonic p (by omega)
    have hpn1 : 1 ≤ p * n := Nat.mul_pos hp.pos hn1
    have hvpn : padicValRat p (harmonic (p * n)) = 2 :=
      padicValRat_harmonic_mul_prime_eq_two_of_isWolstenholmePrime hW hv3
    rw [pow_succ, mul_assoc, padicValRat_harmonic_prime_pow_mul hp hp5 hpn1 (by omega) k, hvpn]
    push_cast
    ring

/-- For every Wolstenholme prime $p$ and $n \in \mathbb{N}$, if $\nu_p(H(n)) \ge 4$ and there does
not exist $m \in \mathbb{N}$ such that $\nu_p(H(p^m n)) \le 3$, then
$\nu_p(H(p^m n)) \ge 2m + 4$ for every $m \in \mathbb{N}$. -/
theorem two_mul_add_four_le_padicValRat_harmonic_of_isWolstenholmePrime {p n : ℕ}
    (hW : IsWolstenholmePrime p) (hv4 : 4 ≤ padicValRat p (harmonic n))
    (hno : ¬ ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 3) (m : ℕ) :
    2 * (m : ℤ) + 4 ≤ padicValRat p (harmonic (p ^ m * n)) := by
  rcases m with _ | j
  · simpa using hv4
  · obtain ⟨hp, hp5, _⟩ := isWolstenholmePrime_iff.mp hW
    have h0NotLe : ¬ padicValRat p (harmonic n) ≤ 3 :=
      fun hle ↦ hno ⟨0, by simpa using hle⟩
    have hn1 : 1 ≤ n := one_le_of_one_le_padicValRat_harmonic p (by omega)
    set j' : ℕ := j + 1
    set K : ℕ := 2 * j' + 4
    have hpj1 : 1 ≤ p ^ j' * n := Nat.mul_pos (Nat.one_le_pow j' p hp.pos) hn1
    have hExp := padicBigO_harmonic_prime_pow_mul_sub_sum hp hp5 K (p ^ j' * n)
    have hLhsGe4 : 4 ≤ padicValRat p (harmonic (p ^ (K + j') * n)) := by
      by_contra! hlt
      exact hno ⟨K + j', by omega⟩
    have hLhsO : PadicBigO p 1 (harmonic (p ^ K * (p ^ j' * n))) := by
      rw [show p ^ K * (p ^ j' * n) = p ^ (K + j') * n by rw [← mul_assoc, ← pow_add]]
      exact PadicBigO.of_le_padicValRat (by omega)
    have hAddO : PadicBigO p 0
        (harmonic (p ^ j' * n) / (p : ℚ) ^ K + harmonicPrimePowSum p K (p ^ j' * n)) := by
      have h1 : PadicBigO p 1
          (harmonic (p ^ j' * n) / (p : ℚ) ^ K + harmonicPrimePowSum p K (p ^ j' * n)) := by
        simpa only [sub_add_cancel] using hExp.symm_sub.add hp hLhsO
      exact h1.mono (by decide)
    have hSumO : PadicBigO p 0 (harmonicPrimePowSum p K (p ^ j' * n)) := by
      have hRaw := padicBigO_harmonicPrimePowSum_isWolstenholmePrime hp hp5 hW K j' n
      rwa [show 2 * (j' : ℤ) + 4 - (K : ℤ) = 0 by dsimp only [K]; push_cast; ring] at hRaw
    have hDivO : PadicBigO p 0 (harmonic (p ^ j' * n) / (p : ℚ) ^ K) := by
      simpa only [add_sub_cancel_right] using hAddO.sub hp hSumO
    obtain ⟨hDivNe, hvDiv⟩ := padicValRat_harmonic_div_pow hp hpj1 (m := K)
    have hGe0 := hDivO.le_padicValRat hDivNe
    have hKEq : (K : ℤ) = 2 * ((j + 1 : ℕ) : ℤ) + 4 := by dsimp only [K, j']; push_cast; ring
    omega

private lemma exists_unique_zero_valuation_of_isWolstenholmePrime_aux {p n : ℕ}
    (hW : IsWolstenholmePrime p) (hv4 : 4 ≤ padicValRat p (harmonic n))
    (hex : ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 3) :
    ∃ M : ℕ, 4 ≤ M ∧
      (∀ m : ℕ, M - 3 ≤ m → padicValRat p (harmonic (p ^ m * n)) = (M : ℤ) - (m : ℤ)) ∧
      (∀ M' : ℕ, padicValRat p (harmonic (p ^ M' * n)) = 0 → M' = M) := by
  classical
  set r₀ : ℕ := Nat.find hex
  have hr₀_le : padicValRat p (harmonic (p ^ r₀ * n)) ≤ 3 := Nat.find_spec hex
  have hr₀_pos : 1 ≤ r₀ := by
    rcases Nat.eq_zero_or_pos r₀ with h0 | hpos
    · rw [h0, pow_zero, one_mul] at hr₀_le; omega
    · exact hpos
  have hPrevGe4 : 4 ≤ padicValRat p (harmonic (p ^ (r₀ - 1) * n)) := by
    have hNotLe := Nat.find_min hex (m := r₀ - 1) (by omega)
    omega
  have hr₀_ge : 3 ≤ padicValRat p (harmonic (p ^ r₀ * n)) := by
    have hStep := three_le_padicValRat_harmonic_mul_prime_of_isWolstenholmePrime hW hPrevGe4
    rwa [show p * (p ^ (r₀ - 1) * n) = p ^ r₀ * n by
      rw [← mul_assoc, ← pow_succ', show r₀ - 1 + 1 = r₀ by omega]] at hStep
  have hr₀_eq : padicValRat p (harmonic (p ^ r₀ * n)) = 3 := by omega
  have hAfter : ∀ m : ℕ, r₀ ≤ m →
      padicValRat p (harmonic (p ^ m * n)) = ((r₀ + 3 : ℕ) : ℤ) - (m : ℤ) := by
    intro m hm
    have hPow : p ^ m * n = p ^ (m - r₀) * (p ^ r₀ * n) := by
      rw [← mul_assoc, ← pow_add, show m - r₀ + r₀ = m by omega]
    rw [hPow, padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime_eq_three hW hr₀_eq (m - r₀)]
    omega
  refine ⟨r₀ + 3, by omega, fun m hm ↦ hAfter m (by omega), fun M' hM'0 ↦ ?_⟩
  rcases lt_or_ge M' r₀ with hlt | hge
  · have hNotLe := Nat.find_min hex hlt
    omega
  · have hEq := hAfter M' hge
    omega

/-- For every Wolstenholme prime $p$ and $n \in \mathbb{N}$, if $\nu_p(H(n)) \ge 4$ and there
exists $m \in \mathbb{N}$ such that $\nu_p(H(p^m n)) \le 3$, then there exists a unique
$M \in \mathbb{N}$ satisfying $\nu_p(H(p^M n)) = 0$, $4 \le M$, and for every $m \in \mathbb{N}$:
- if $m \le (M - 1) / 3 - 1$, then $\nu_p(H(p^m n)) \ge 2m + 4$;
- if $m > (M - 1) / 3 - 1$, then $\nu_p(H(p^m n)) = M - m$. -/
theorem exists_padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime {p n : ℕ}
    (hW : IsWolstenholmePrime p) (hv4 : 4 ≤ padicValRat p (harmonic n))
    (hex : ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 3) :
    ∃! M : ℕ, padicValRat p (harmonic (p ^ M * n)) = 0 ∧ 4 ≤ M ∧
      ∀ m : ℕ,
        ((m : ℚ) ≤ ((M : ℚ) - 1) / 3 - 1 →
          2 * (m : ℤ) + 4 ≤ padicValRat p (harmonic (p ^ m * n))) ∧
        (((M : ℚ) - 1) / 3 - 1 < (m : ℚ) →
          padicValRat p (harmonic (p ^ m * n)) = (M : ℤ) - (m : ℤ)) := by
  obtain ⟨hp, hp5, _⟩ := isWolstenholmePrime_iff.mp hW
  obtain ⟨M, hM4, hAfter, hUniqZero⟩ :=
    exists_unique_zero_valuation_of_isWolstenholmePrime_aux hW hv4 hex
  have hM0 : padicValRat p (harmonic (p ^ M * n)) = 0 := by simpa using hAfter M (by omega)
  refine ⟨M, ⟨hM0, hM4, fun m ↦ ?_⟩, fun M' hM' ↦ hUniqZero M' hM'.1⟩
  have hn1 : 1 ≤ n := one_le_of_one_le_padicValRat_harmonic p (by omega)
  have hpm1 : 1 ≤ p ^ m * n := Nat.mul_pos (Nat.one_le_pow m p hp.pos) hn1
  have hMm1 : 1 ≤ p ^ (M + m) * n := Nat.mul_pos (Nat.one_le_pow (M + m) p hp.pos) hn1
  let L : ℚ := harmonic (p ^ M * (p ^ m * n))
  let A : ℚ := harmonic (p ^ m * n) / (p : ℚ) ^ M
  let S : ℚ := harmonicPrimePowSum p M (p ^ m * n)
  have hLEq : L = harmonic (p ^ (M + m) * n) := by
    dsimp only [L]
    rw [pow_add, mul_assoc]
  have hLNe : L ≠ 0 := hLEq ▸ (harmonic_pos_of_one_le hMm1).ne'
  have hvL : padicValRat p L = -(m : ℤ) := by
    rw [hLEq, hAfter (M + m) (by omega)]
    push_cast
    ring
  obtain ⟨hANe, hvA⟩ : A ≠ 0 ∧ padicValRat p A = padicValRat p (harmonic (p ^ m * n)) - (M : ℤ) :=
    padicValRat_harmonic_div_pow hp hpm1 (m := M)
  have hSO : PadicBigO p (2 * (m : ℤ) + 4 - (M : ℤ)) S :=
    padicBigO_harmonicPrimePowSum_isWolstenholmePrime hp hp5 hW M m n
  have hExp : PadicBigO p 1 ((A + S) - L) :=
    (padicBigO_harmonic_prime_pow_mul_sub_sum hp hp5 M (p ^ m * n)).symm_sub
  obtain ⟨hASNe, hvAS⟩ := hExp.padicValRat_eq_of_lt hp hLNe (by omega)
  rw [hvL] at hvAS
  refine ⟨fun hLe ↦ ?_, fun hGt ↦ ?_⟩
  · have hZ : 3 * (m : ℤ) + 4 ≤ (M : ℤ) := by
      have hQ : 3 * (m : ℚ) + 4 ≤ (M : ℚ) := by linarith
      exact_mod_cast hQ
    have hASO : PadicBigO p (2 * (m : ℤ) + 4 - (M : ℤ)) (A + S) :=
      (PadicBigO.of_le_padicValRat hvAS.symm.le).mono (by omega)
    have hAO : PadicBigO p (2 * (m : ℤ) + 4 - (M : ℤ)) A := by
      simpa only [add_sub_cancel_right] using hASO.sub hp hSO
    have hGe := hAO.le_padicValRat hANe
    omega
  · have hZ : (M : ℤ) < 3 * (m : ℤ) + 4 := by
      have hQ : (M : ℚ) < 3 * (m : ℚ) + 4 := by linarith
      exact_mod_cast hQ
    have hDiffO : PadicBigO p (2 * (m : ℤ) + 4 - (M : ℤ)) (A - (A + S)) := by
      simpa only [sub_add_cancel_left] using hSO.neg
    have hvAEq := (hDiffO.padicValRat_eq_of_lt hp hASNe (by omega)).2.trans hvAS
    omega

/-- Exhaustive three-way $p$-adic valuation dichotomy for any Wolstenholme prime $p$ and
$n \in \mathbb{N}$ satisfying $\nu_p(H(n)) \ge 3$. -/
theorem wolstenholme_harmonic_valuation_dichotomy {p n : ℕ}
    (hW : IsWolstenholmePrime p) (hv : 3 ≤ padicValRat p (harmonic n)) :
    (padicValRat p (harmonic n) = 3 ∧
        padicValRat p (harmonic (p * n)) = 2 ∧
        ∀ m : ℕ, padicValRat p (harmonic (p ^ m * n)) = 3 - (m : ℤ)) ∨
      (4 ≤ padicValRat p (harmonic n) ∧
        (¬ ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 3) ∧
        ∀ m : ℕ, 2 * (m : ℤ) + 4 ≤ padicValRat p (harmonic (p ^ m * n))) ∨
      (4 ≤ padicValRat p (harmonic n) ∧
        (∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 3) ∧
        ∃! M : ℕ, padicValRat p (harmonic (p ^ M * n)) = 0 ∧ 4 ≤ M ∧
          ∀ m : ℕ,
            ((m : ℚ) ≤ ((M : ℚ) - 1) / 3 - 1 →
              2 * (m : ℤ) + 4 ≤ padicValRat p (harmonic (p ^ m * n))) ∧
            (((M : ℚ) - 1) / 3 - 1 < (m : ℚ) →
              padicValRat p (harmonic (p ^ m * n)) = (M : ℤ) - (m : ℤ))) := by
  rcases eq_or_lt_of_le hv with hvEq | hvGt
  · exact Or.inl ⟨hvEq.symm,
      padicValRat_harmonic_mul_prime_eq_two_of_isWolstenholmePrime hW hvEq.symm,
      padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime_eq_three hW hvEq.symm⟩
  · have hv4 : 4 ≤ padicValRat p (harmonic n) := by omega
    by_cases hex : ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 3
    · exact Or.inr (Or.inr ⟨hv4, hex,
        exists_padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime hW hv4 hex⟩)
    · exact Or.inr (Or.inl ⟨hv4, hex,
        two_mul_add_four_le_padicValRat_harmonic_of_isWolstenholmePrime hW hv4 hex⟩)

/-- Every Wolstenholme prime $p$ satisfies $p \ge 5$, $p \nmid (p - 1)$, and
$\nu_p(H(p - 1)) \ge 3$, witnessing that $n = p - 1$ inhabits the domain of the Wolstenholme
harmonic valuation dichotomy. -/
theorem wolstenholme_pred_satisfies_hypotheses {p : ℕ} (hW : IsWolstenholmePrime p) :
    p.Prime ∧ 5 ≤ p ∧ ¬ p ∣ (p - 1) ∧ 3 ≤ padicValRat p (harmonic (p - 1)) := by
  obtain ⟨hp, hp5, _⟩ := isWolstenholmePrime_iff.mp hW
  exact ⟨hp, hp5, Nat.not_dvd_of_pos_of_lt (by omega) (by omega),
    (isWolstenholmePrime_iff_three_le_padicValRat_harmonic hp).mp hW⟩

/-- Disproof of the printed threshold $m \le (M + 1) / 3 + 1$: for every Wolstenholme prime $p$ and
$n \in \mathbb{N}$ with $\nu_p(H(n)) \ge 4$ and $\exists m, \nu_p(H(p^m n)) \le 3$, there is no
$M \in \mathbb{N}$ with $\nu_p(H(p^M n)) = 0$ such that $\nu_p(H(p^m n)) \ge 2m + 4$ holds for all
$1 \le m \le (M + 1) / 3 + 1$. -/
theorem not_wolstenholme_printed_threshold_of_hypotheses {p n : ℕ}
    (hW : IsWolstenholmePrime p) (hv4 : 4 ≤ padicValRat p (harmonic n))
    (hex : ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 3) :
    ¬ ∃ M : ℕ, padicValRat p (harmonic (p ^ M * n)) = 0 ∧
      ∀ m : ℕ, 1 ≤ m →
        ((m : ℚ) ≤ ((M : ℚ) + 1) / 3 + 1 →
          2 * (m : ℤ) + 4 ≤ padicValRat p (harmonic (p ^ m * n))) := by
  obtain ⟨M, ⟨hM0, _, hFormula⟩, _⟩ :=
    exists_padicValRat_harmonic_prime_pow_mul_of_isWolstenholmePrime hW hv4 hex
  obtain ⟨M₂, _, _, hUniqZero⟩ :=
    exists_unique_zero_valuation_of_isWolstenholmePrime_aux hW hv4 hex
  rintro ⟨M', hM'0, hPrinted⟩
  have hM'Eq : M' = M := (hUniqZero M' hM'0).trans (hUniqZero M hM0).symm
  rw [hM'Eq] at hPrinted
  set m : ℕ := M / 3 + 1
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hDivLe : 3 * (M / 3) ≤ M := Nat.mul_div_le M 3
  have hDivGt : M < 3 * (M / 3) + 3 := by omega
  have hmLePrinted : (m : ℚ) ≤ ((M : ℚ) + 1) / 3 + 1 := by
    have hQ : 3 * ((M / 3 : ℕ) : ℚ) ≤ (M : ℚ) := by exact_mod_cast hDivLe
    dsimp only [m]
    push_cast
    linarith
  have hmGtTrue : ((M : ℚ) - 1) / 3 - 1 < (m : ℚ) := by
    have hQ : (M : ℚ) < 3 * ((M / 3 : ℕ) : ℚ) + 3 := by exact_mod_cast hDivGt
    dsimp only [m]
    push_cast
    linarith
  have hvGe := hPrinted m hm1 hmLePrinted
  have hvEq := (hFormula m).2 hmGtTrue
  have hContr : 3 * (m : ℤ) + 4 ≤ (M : ℤ) := by omega
  have hmEq : (m : ℤ) = ((M / 3 : ℕ) : ℤ) + 1 := by dsimp only [m]; push_cast; ring
  omega

/-! ### Consequences for Eswarathasan–Levine's Conjecture -/

/-- If a non-Wolstenholme prime $p \ge 5$ and $n \in \mathbb{N}$ with $p \nmid n$ satisfy
$\nu_p(H(n)) = 3$ and admit no $m \in \mathbb{N}$ with $\nu_p(H(p^m n)) \le 2$, then the
Eswarathasan–Levine set $J_p$ is infinite. -/
theorem infinite_harmonicDivisibleSet_of_nonWolstenholme_case_two {p n : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hNW : ¬ IsWolstenholmePrime p) (hn : ¬ p ∣ n)
    (hv3 : padicValRat p (harmonic n) = 3)
    (hno : ¬ ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 2) :
    (harmonicDivisibleSet p).Infinite := by
  have hn1 : 1 ≤ n := one_le_of_not_dvd hn
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ p ^ m * n) ?_ ?_
  · intro a b hab
    exact Nat.pow_right_injective hp.one_lt (Nat.mul_right_cancel hn1 hab)
  · intro m
    rw [mem_harmonicDivisibleSet_iff_one_le_padicValRat hp]
    refine ⟨Nat.mul_pos (Nat.one_le_pow m p hp.pos) hn1, ?_⟩
    rw [padicValRat_harmonic_prime_pow_mul_of_nonWolstenholme_forall hp hp5 hNW hn hv3 hno m]
    omega

/-- If a Wolstenholme prime $p$ and $n \in \mathbb{N}$ satisfy $\nu_p(H(n)) \ge 4$ and admit no
$m \in \mathbb{N}$ with $\nu_p(H(p^m n)) \le 3$, then the Eswarathasan–Levine set $J_p$ is
infinite. -/
theorem infinite_harmonicDivisibleSet_of_isWolstenholmePrime_case_two {p n : ℕ}
    (hW : IsWolstenholmePrime p) (hv4 : 4 ≤ padicValRat p (harmonic n))
    (hno : ¬ ∃ m : ℕ, padicValRat p (harmonic (p ^ m * n)) ≤ 3) :
    (harmonicDivisibleSet p).Infinite := by
  obtain ⟨hp, _, _⟩ := isWolstenholmePrime_iff.mp hW
  have hn1 : 1 ≤ n := one_le_of_one_le_padicValRat_harmonic p (by omega)
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ p ^ m * n) ?_ ?_
  · intro a b hab
    exact Nat.pow_right_injective hp.one_lt (Nat.mul_right_cancel hn1 hab)
  · intro m
    rw [mem_harmonicDivisibleSet_iff_one_le_padicValRat hp]
    refine ⟨Nat.mul_pos (Nat.one_le_pow m p hp.pos) hn1, ?_⟩
    have hv := two_mul_add_four_le_padicValRat_harmonic_of_isWolstenholmePrime hW hv4 hno m
    omega

end Papers.arxiv_2303_15010
