module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, Branislav M. Popovic,
   "Permutation Polynomial Interleaved Zadoff-Chu Sequences", arXiv:2306.15945,
   https://arxiv.org/abs/2306.15945. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15945.QuadraticPermPoly

/-!
# Arithmetic Shift and Coprimality Lemmas for QPP-Interleaved Zadoff-Chu Sequences

This module formalizes the cubic periodic autocorrelation difference coefficients, the critical
shift parameter $t_c$, and Appendices A and B of Fredrik Berggren and Branislav M. Popović,
*Permutation Polynomial Interleaved Zadoff-Chu Sequences* (IEEE Trans. Inf. Theory, 2024;
arXiv:2306.15945):

1. **Cubic PACF difference coefficients and shift parameter (`qppPacfG3`, `qppPacfG2`, `qppPacfG1`,
   `qppShiftTc`)**: the coefficients $g_3 = 2 f_2^2 d$, $g_2 = 3 f_2 d (f_2 d + f_1)$, and
   $g_1 = d (2 f_2 d + f_1)(f_2 d + f_1) + d f_2 (N \bmod 2)$ arising from expanding the periodic
   autocorrelation of a QPP-interleaved Zadoff-Chu sequence, together with the shift step $t_c$.
2. **Appendix A, Lemma 1**: exact evaluation of $\gcd(\alpha f_2 d + f_1, N)$ as either $2$ (in the
   singly-even modulus, odd-$f_2$, even-$d$ regime) or $1$ (whenever every prime factor of $N$
   divides $f_2$), together with the exhaustive dichotomy
   `ZMod.prime_dvd_or_two_not_four_dvd_of_isPermutation_qppPoly`.
3. **Appendix A, Lemma 2 and Lemma 3**: modular vanishing of $g_3 t$ and $g_2 t$ (respectively
   $2 g_2 t$) modulo $N$, paired with non-vanishing of $g_1 t$ (respectively $g_2 t^2 + g_1 t$)
   modulo $N$ for every delay $d \not\equiv 0 \pmod N$.
4. **Combined shift-witness specification (`qppShiftTc_spec`)**: unified bounds $1 \le t_c < N$,
   divisibilities $N \mid g_3 t_c$ and $N \mid 2 g_2 t_c$, non-divisibility
   $N \nmid (g_3 t_c^3 + g_2 t_c^2 + g_1 t_c)$, and the resulting constant-ratio shift congruence
   modulo $N$.
5. **Appendix B, Lemma 4**: non-vanishing $u + 2 k h_2 \not\equiv 0 \pmod N$ whenever $N > 1$,
   $h_2 X^2 + h_1 X + h_0 \pmod N$ is a permutation polynomial, and $\gcd(u, N) = 1$.

## Main declarations

- `ZMod.qppPacfG3`, `ZMod.qppPacfG2`, `ZMod.qppPacfG1`, `ZMod.qppShiftTc`.
- `ZMod.prime_dvd_or_two_not_four_dvd_of_isPermutation_qppPoly`,
  `ZMod.gcd_alpha_mul_add_eq_two`, `ZMod.gcd_alpha_mul_add_eq_one`,
  `ZMod.gcd_alpha_mul_add_eq_one_of_gcd_ne_one`.
- `ZMod.dvd_qppPacfG3_mul_div_gcd`, `ZMod.dvd_qppPacfG2_mul_div_gcd`,
  `ZMod.not_dvd_qppPacfG1_mul_div_gcd`, `ZMod.qppPacf_div_gcd_lemma_two`,
  `ZMod.qppPacf_div_gcd_lemma_two_of_lt`.
- `ZMod.dvd_qppPacfG3_mul_ite_div_gcd`, `ZMod.dvd_two_mul_qppPacfG2_mul_ite_div_gcd`,
  `ZMod.not_dvd_qppPacfG2_sq_add_qppPacfG1_ite_div_gcd`,
  `ZMod.qppPacf_ite_div_gcd_lemma_three`, `ZMod.qppPacf_ite_div_gcd_lemma_three_of_lt`.
- `ZMod.qppShiftTc_spec`, `ZMod.qppShiftTc_lt`, `ZMod.qppShiftTc_spec_of_lt`,
  `ZMod.dvd_six_mul_qppPacfG3_mul_qppShiftTc`, `ZMod.qppPacf_cubic_shift_qppShiftTc_modEq`.
- `ZMod.not_dvd_add_two_mul_of_isPermutation_qppPoly`,
  `ZMod.add_two_mul_ne_zero_of_isPermutation_qppPoly`.

## Source correspondence

- `Permutation_Polynomial_Interleaved_Zadoff-Chu_Sequences.tex`:
  - Section III-A,
    `\label{eq:cond2a}` (lines 117–179): `ZMod.qppPacfG3`, `ZMod.qppPacfG2`, `ZMod.qppPacfG1`,
    `ZMod.qppShiftTc`, `ZMod.qppShiftTc_spec`, `ZMod.qppShiftTc_lt`, `ZMod.qppShiftTc_spec_of_lt`,
    `ZMod.dvd_six_mul_qppPacfG3_mul_qppShiftTc`, `ZMod.qppPacf_cubic_shift_qppShiftTc_modEq`.
  - Appendix A, Lemma 1, `\label{eq:lm1}` (lines 384–398):
    `ZMod.prime_dvd_or_two_not_four_dvd_of_isPermutation_qppPoly`,
    `ZMod.gcd_alpha_mul_add_eq_two`, `ZMod.gcd_alpha_mul_add_eq_one`,
    `ZMod.gcd_alpha_mul_add_eq_one_of_gcd_ne_one`.
  - Appendix A, Lemma 2, `\label{eq:lemma3c}`
    (lines 400–459): `ZMod.dvd_qppPacfG3_mul_div_gcd`, `ZMod.dvd_qppPacfG2_mul_div_gcd`,
    `ZMod.not_dvd_qppPacfG1_mul_div_gcd`, `ZMod.qppPacf_div_gcd_lemma_two`,
    `ZMod.qppPacf_div_gcd_lemma_two_of_lt`.
  - Appendix A, Lemma 3, `\label{eq:lemma4b}`
    (lines 462–554): `ZMod.dvd_qppPacfG3_mul_ite_div_gcd`,
    `ZMod.dvd_two_mul_qppPacfG2_mul_ite_div_gcd`,
    `ZMod.not_dvd_qppPacfG2_sq_add_qppPacfG1_ite_div_gcd`,
    `ZMod.qppPacf_ite_div_gcd_lemma_three`, `ZMod.qppPacf_ite_div_gcd_lemma_three_of_lt`.
  - Appendix B, Lemma 4 (lines 559–580):
    `ZMod.not_dvd_add_two_mul_of_isPermutation_qppPoly`,
    `ZMod.add_two_mul_ne_zero_of_isPermutation_qppPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace ZMod

section PacfCoefficientsAndShift

/-- Cubic PACF difference coefficient $g_3 = 2 f_2^2 d$. -/
def qppPacfG3 (f₂ d : ℤ) : ℤ :=
  2 * f₂ ^ 2 * d

/-- Definitional formula for `ZMod.qppPacfG3`. -/
theorem qppPacfG3_def (f₂ d : ℤ) : qppPacfG3 f₂ d = 2 * f₂ ^ 2 * d :=
  rfl

/-- Quadratic PACF difference coefficient $g_2 = 3 f_2 d (f_2 d + f_1)$. -/
def qppPacfG2 (f₂ f₁ d : ℤ) : ℤ :=
  3 * f₂ * d * (f₂ * d + f₁)

/-- Definitional formula for `ZMod.qppPacfG2`. -/
theorem qppPacfG2_def (f₂ f₁ d : ℤ) : qppPacfG2 f₂ f₁ d = 3 * f₂ * d * (f₂ * d + f₁) :=
  rfl

/-- Linear PACF difference coefficient
$g_1 = d (2 f_2 d + f_1)(f_2 d + f_1) + d f_2 (N \bmod 2)$. -/
def qppPacfG1 (N : ℕ) (f₂ f₁ d : ℤ) : ℤ :=
  d * (2 * f₂ * d + f₁) * (f₂ * d + f₁) + d * f₂ * (N % 2 : ℕ)

/-- Definitional formula for `ZMod.qppPacfG1`. -/
theorem qppPacfG1_def (N : ℕ) (f₂ f₁ d : ℤ) :
    qppPacfG1 N f₂ f₁ d = d * (2 * f₂ * d + f₁) * (f₂ * d + f₁) + d * f₂ * (N % 2 : ℕ) :=
  rfl

/-- Critical shift parameter $t_c$ for cancelling non-zero-delay PACF sums of QPP-interleaved
Zadoff-Chu sequences: $N / \gcd(2 g_2, N)$ when $N \equiv 2 \pmod 4$ and both $f_2$ and $d$ are odd,
and $N / \gcd(g_2, N)$ otherwise. -/
def qppShiftTc (N : ℕ) (f₂ f₁ d : ℤ) : ℤ :=
  if 2 ∣ N ∧ ¬ 4 ∣ N ∧ ¬ (2 : ℤ) ∣ f₂ ∧ ¬ (2 : ℤ) ∣ d then
    (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ)
  else
    (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)

/-- Definitional formula for `ZMod.qppShiftTc`. -/
theorem qppShiftTc_def (N : ℕ) (f₂ f₁ d : ℤ) :
    qppShiftTc N f₂ f₁ d =
      if 2 ∣ N ∧ ¬ 4 ∣ N ∧ ¬ (2 : ℤ) ∣ f₂ ∧ ¬ (2 : ℤ) ∣ d then
        (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ)
      else
        (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ) :=
  rfl

end PacfCoefficientsAndShift

section GcdAndValuationHelpers

private lemma int_gcd_mul_right_eq_gcd_mul_gcd (a b : ℤ) (N : ℕ) :
    Int.gcd (a * b) N = Int.gcd (a * (Int.gcd b N : ℤ)) N := by
  simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast]
  have hN : Nat.gcd (a.natAbs * N) N = N := Nat.gcd_eq_right (dvd_mul_left N a.natAbs)
  calc Nat.gcd (a.natAbs * b.natAbs) N
      = Nat.gcd (a.natAbs * b.natAbs) (Nat.gcd (a.natAbs * N) N) := by rw [hN]
    _ = Nat.gcd (Nat.gcd (a.natAbs * b.natAbs) (a.natAbs * N)) N := (Nat.gcd_assoc _ _ _).symm
    _ = Nat.gcd (a.natAbs * Nat.gcd b.natAbs N) N := by rw [Nat.gcd_mul_left]

private lemma int_gcd_mul_right_of_gcd_eq_one {a b : ℤ} {N : ℕ} (h : Int.gcd b N = 1) :
    Int.gcd (a * b) N = Int.gcd a N := by
  rw [int_gcd_mul_right_eq_gcd_mul_gcd, h, Nat.cast_one, mul_one]

private lemma int_gcd_mul_left_of_gcd_eq_one {a b : ℤ} {N : ℕ} (h : Int.gcd a N = 1) :
    Int.gcd (a * b) N = Int.gcd b N := by
  rw [mul_comm, int_gcd_mul_right_of_gcd_eq_one h]

private lemma int_gcd_mul_right_of_gcd_eq_two {a b : ℤ} {N : ℕ} (h : Int.gcd b N = 2) :
    Int.gcd (a * b) N = Int.gcd (2 * a) N := by
  rw [int_gcd_mul_right_eq_gcd_mul_gcd, h, Nat.cast_ofNat, mul_comm a 2]

private lemma int_prime_dvd_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have hnat : p ∣ a.natAbs * b.natAbs :=
    Int.natCast_dvd_natCast.mp (by simpa only [Int.natAbs_mul] using Int.dvd_natAbs.mpr h)
  rcases hp.dvd_mul.mp hnat with ha | hb
  · exact Or.inl (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ha))
  · exact Or.inr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hb))

private lemma dvd_mul_ediv_gcd_iff {N : ℕ} [NeZero N] (A B : ℤ) :
    (N : ℤ) ∣ B * ((N : ℤ) / (Int.gcd A N : ℤ)) ↔ (Int.gcd A N : ℤ) ∣ B := by
  set G : ℕ := Int.gcd A N
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hGN : (G : ℤ) ∣ (N : ℤ) := Int.gcd_dvd_right A N
  have hmul : (G : ℤ) * ((N : ℤ) / (G : ℤ)) = (N : ℤ) := Int.mul_ediv_cancel' hGN
  have ht0 : (N : ℤ) / (G : ℤ) ≠ 0 := fun h0 ↦ hN0 (by rw [← hmul, h0, mul_zero])
  nth_rw 1 [← hmul]
  exact mul_dvd_mul_iff_right ht0

private lemma dvd_self_mul_ediv_gcd {N : ℕ} [NeZero N] (A : ℤ) :
    (N : ℤ) ∣ A * ((N : ℤ) / (Int.gcd A N : ℤ)) :=
  (dvd_mul_ediv_gcd_iff A A).mpr (Int.gcd_dvd_left A N)

private lemma ediv_gcd_bounds {N : ℕ} [NeZero N] (A : ℤ) :
    1 ≤ (N : ℤ) / (Int.gcd A N : ℤ) ∧ (N : ℤ) / (Int.gcd A N : ℤ) ≤ (N : ℤ) := by
  set G : ℕ := Int.gcd A N
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hG0 : G ≠ 0 := Int.gcd_ne_zero_right (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hGN : G ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right A N)
  have hdiv_eq : (N : ℤ) / (G : ℤ) = ((N / G : ℕ) : ℤ) := (Int.natCast_div N G).symm
  rw [hdiv_eq]
  have h1 : 1 ≤ N / G := Nat.div_pos (Nat.le_of_dvd hNpos hGN) (Nat.pos_of_ne_zero hG0)
  have h2 : N / G ≤ N := Nat.div_le_self N G
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma ediv_gcd_lt {N : ℕ} [NeZero N] {A : ℤ} (hG1 : 1 < Int.gcd A N) :
    (N : ℤ) / (Int.gcd A N : ℤ) < (N : ℤ) := by
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [(Int.natCast_div N (Int.gcd A N)).symm]
  exact Nat.cast_lt.mpr (Nat.div_lt_self hNpos hG1)

private lemma int_gcd_three_mul_dvd_mul {X Z : ℤ} {N : ℕ} (h3 : 3 ∣ N → (3 : ℤ) ∣ X) :
    (Int.gcd (3 * Z) N : ℤ) ∣ X * Z := by
  by_cases h3N : 3 ∣ N
  · obtain ⟨m, rfl⟩ := h3 h3N
    rw [show 3 * m * Z = m * (3 * Z) by ring]
    exact dvd_mul_of_dvd_right (Int.gcd_dvd_left (3 * Z) N) m
  · have hcop : Int.gcd (3 : ℤ) N = 1 := by
      simp only [Int.gcd, show (3 : ℤ).natAbs = 3 by rfl, Int.natAbs_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3N
    rw [int_gcd_mul_left_of_gcd_eq_one hcop]
    exact dvd_mul_of_dvd_right (Int.gcd_dvd_left Z N) X

private lemma not_gcd_mul_dvd_of_factorization_lt {c m d N e p : ℕ} (hp : p.Prime)
    (hc : c ≠ 0) (hm : m ≠ 0) (hd : d ≠ 0) (hN : N ≠ 0)
    (hdN : d.factorization p < N.factorization p) (hpm : p ∣ m) (hpe : ¬ p ∣ e) :
    ¬ Nat.gcd (c * m * d) N ∣ d * e := by
  intro hdvd
  have he : e ≠ 0 := fun h0 ↦ hpe (h0 ▸ dvd_zero p)
  have hcmd : c * m * d ≠ 0 := mul_ne_zero (mul_ne_zero hc hm) hd
  have hgcd0 : Nat.gcd (c * m * d) N ≠ 0 := Nat.gcd_ne_zero_right hN
  have hle := (Nat.factorization_le_iff_dvd hgcd0 (mul_ne_zero hd he)).mpr hdvd p
  rw [Nat.factorization_gcd hcmd hN, Nat.factorization_mul (mul_ne_zero hc hm) hd,
    Nat.factorization_mul hc hm, Nat.factorization_mul hd he] at hle
  simp only [Finsupp.inf_apply, Finsupp.coe_add, Pi.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpe, add_zero] at hle
  have hm_pos : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hpm
  omega

private lemma exists_prime_factorization_lt_of_not_dvd {N : ℕ} [NeZero N] {d : ℤ}
    (hd : ¬ (N : ℤ) ∣ d) :
    d.natAbs ≠ 0 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ d.natAbs.factorization p < N.factorization p := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hd0 : d.natAbs ≠ 0 := fun h0 ↦ hd (Int.natAbs_eq_zero.mp h0 ▸ dvd_zero (N : ℤ))
  refine ⟨hd0, ?_⟩
  have hndvd_nat : ¬ N ∣ d.natAbs := fun h ↦
    hd (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  rw [← Nat.factorization_le_iff_dvd hN0 hd0, Finsupp.le_def] at hndvd_nat
  push Not at hndvd_nat
  obtain ⟨p, hlt⟩ := hndvd_nat
  have hp_ne0 : N.factorization p ≠ 0 := by omega
  have hp_mem : p ∈ N.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  exact ⟨p, Nat.prime_of_mem_primeFactors hp_mem, Nat.dvd_of_mem_primeFactors hp_mem, hlt⟩

end GcdAndValuationHelpers

section AppendixALemma1

/-- Exhaustive structural dichotomy for any QPP/LPP modulo $N \neq 0$: either every prime factor of
$N$ divides $f_2$, or $N \equiv 2 \pmod 4$ and $f_2$ is odd. -/
theorem prime_dvd_or_two_not_four_dvd_of_isPermutation_qppPoly {N : ℕ} [NeZero N]
    {f₂ f₁ f₀ : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation) :
    (∀ p : ℕ, p.Prime → p ∣ N → (p : ℤ) ∣ f₂) ∨
      (2 ∣ N ∧ ¬ 4 ∣ N ∧ ¬ (2 : ℤ) ∣ f₂) := by
  have hcoeff : IsQPPCoeffMod N f₂ f₁ := (isPermutation_qppPoly_intCast_iff f₂ f₁ f₀).mp hf
  by_cases hsing : 2 ∣ N ∧ ¬ 4 ∣ N ∧ ¬ (2 : ℤ) ∣ f₂
  · exact Or.inr hsing
  · refine Or.inl fun p hp hpN ↦ ?_
    rcases eq_or_ne p 2 with rfl | hp2
    · by_cases hf₂ : (2 : ℤ) ∣ f₂
      · exact hf₂
      · have h4N : 4 ∣ N := by
          by_contra hn4
          exact hsing ⟨hpN, hn4, hf₂⟩
        exact hcoeff.two_dvd_right_of_four_dvd h4N
    · exact hcoeff.prime_dvd_right_of_odd hp (lt_of_le_of_ne hp.two_le hp2.symm) hpN

/-- When $2 \mid N$, $4 \nmid N$, $f_2$ is odd, and $d$ is even, any permutation polynomial
$f_2 X^2 + f_1 X + f_0 \pmod N$ satisfies $\gcd(\alpha f_2 d + f_1, N) = 2$ for every integer
$\alpha$. -/
theorem gcd_alpha_mul_add_eq_two {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (h2N : 2 ∣ N) (h4N : ¬ 4 ∣ N) (hf₂ : ¬ (2 : ℤ) ∣ f₂) (hd : (2 : ℤ) ∣ d) (α : ℤ) :
    Int.gcd (α * f₂ * d + f₁) N = 2 := by
  have hcoeff : IsQPPCoeffMod N f₂ f₁ := (isPermutation_qppPoly_intCast_iff f₂ f₁ f₀).mp hf
  have hn2add : ¬ (2 : ℤ) ∣ (f₁ + f₂) := hcoeff.not_two_dvd_add h2N h4N
  have h2f₁ : (2 : ℤ) ∣ f₁ := by omega
  set g : ℕ := Int.gcd (α * f₂ * d + f₁) N
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpkg
    rcases eq_or_ne k 0 with rfl | hk0
    · exact one_dvd 2
    have hpg : p ∣ g := dvd_trans (dvd_pow_self p hk0) hpkg
    have hgN : g ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    have hpN : p ∣ N := dvd_trans hpg hgN
    have hp_lhs : (p : ℤ) ∣ α * f₂ * d + f₁ :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_left _ _)
    rcases eq_or_ne p 2 with rfl | hp2
    · rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · exact dvd_rfl
      · exact absurd (dvd_trans (pow_dvd_pow 2 hk2) (dvd_trans hpkg hgN)) h4N
    · have hlt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
      obtain ⟨hnpf₁, hpf₂⟩ := hcoeff.odd_prime_dvd hp hlt hpN
      have hpad : (p : ℤ) ∣ α * f₂ * d :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpf₂ α) d
      exact absurd ((dvd_add_right hpad).mp hp_lhs) hnpf₁
  · have h2_lhs : (2 : ℤ) ∣ α * f₂ * d + f₁ :=
      dvd_add (dvd_mul_of_dvd_right hd (α * f₂)) h2f₁
    exact Int.natCast_dvd_natCast.mp
      (Int.dvd_coe_gcd h2_lhs (Int.natCast_dvd_natCast.mpr h2N))

/-- When every prime factor of $N$ divides $f_2$, any permutation polynomial
$f_2 X^2 + f_1 X + f_0 \pmod N$ satisfies $\gcd(\alpha f_2 d + f_1, N) = 1$ for every integer
$\alpha$ and every delay $d$. -/
theorem gcd_alpha_mul_add_eq_one {N : ℕ} [NeZero N] {f₂ f₁ f₀ : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hp_dvd : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℤ) ∣ f₂) (α d : ℤ) :
    Int.gcd (α * f₂ * d + f₁) N = 1 := by
  have hcoeff : IsQPPCoeffMod N f₂ f₁ := (isPermutation_qppPoly_intCast_iff f₂ f₁ f₀).mp hf
  set g : ℕ := Int.gcd (α * f₂ * d + f₁) N
  by_contra hg1
  have hp : g.minFac.Prime := Nat.minFac_prime hg1
  have hpg : g.minFac ∣ g := g.minFac_dvd
  have hpN : g.minFac ∣ N :=
    dvd_trans hpg (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
  have hpf₂ : (g.minFac : ℤ) ∣ f₂ := hp_dvd g.minFac hp hpN
  have hpad : (g.minFac : ℤ) ∣ α * f₂ * d :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpf₂ α) d
  have hp_lhs : (g.minFac : ℤ) ∣ α * f₂ * d + f₁ :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_left _ _)
  have hpf₁ : (g.minFac : ℤ) ∣ f₁ := (dvd_add_right hpad).mp hp_lhs
  rcases eq_or_ne g.minFac 2 with hp2 | hp2
  · rw [hp2] at hpN hpf₂ hpf₁
    by_cases h4N : 4 ∣ N
    · exact hcoeff.not_two_dvd_left_of_four_dvd h4N hpf₁
    · exact hcoeff.not_two_dvd_add hpN h4N (dvd_add hpf₁ hpf₂)
  · exact hcoeff.not_prime_dvd_left_of_odd hp (lt_of_le_of_ne hp.two_le hp2.symm) hpN hpf₁

/-- Variant of `ZMod.gcd_alpha_mul_add_eq_one` stated in terms of $\gcd(p, f_2) \neq 1$ for every
prime factor $p \mid N$. -/
theorem gcd_alpha_mul_add_eq_one_of_gcd_ne_one {N : ℕ} [NeZero N] {f₂ f₁ f₀ : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hp_gcd : ∀ p : ℕ, p.Prime → p ∣ N → Int.gcd (p : ℤ) f₂ ≠ 1) (α d : ℤ) :
    Int.gcd (α * f₂ * d + f₁) N = 1 := by
  refine gcd_alpha_mul_add_eq_one hf (fun p hp hpN ↦ ?_) α d
  have hne := hp_gcd p hp hpN
  simp only [Int.gcd, Int.natAbs_natCast] at hne
  have hpdvd : p ∣ f₂.natAbs := by
    by_contra hndvd
    exact hne ((hp.coprime_iff_not_dvd.mpr hndvd).gcd_eq_one)
  exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpdvd)

end AppendixALemma1

section AppendixALemma2

/-- When every prime factor of $N$ divides $f_2$ and $t = N / \gcd(g_2, N)$, we have
$g_3 t \equiv 0 \pmod N$. -/
theorem dvd_qppPacfG3_mul_div_gcd {N : ℕ} [NeZero N] {f₂ f₁ f₀ : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℤ) ∣ f₂) (d : ℤ) :
    (N : ℤ) ∣ qppPacfG3 f₂ d * ((N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)) := by
  rw [dvd_mul_ediv_gcd_iff]
  have h1 : Int.gcd (1 * f₂ * d + f₁) N = 1 := gcd_alpha_mul_add_eq_one hf hp 1 d
  rw [one_mul] at h1
  rw [qppPacfG2_def, int_gcd_mul_right_of_gcd_eq_one h1,
    show 3 * f₂ * d = 3 * (f₂ * d) by ring, qppPacfG3_def,
    show 2 * f₂ ^ 2 * d = 2 * (f₂ * (f₂ * d)) by ring]
  exact dvd_mul_of_dvd_right
    (int_gcd_three_mul_dvd_mul fun h3N ↦ hp 3 Nat.prime_three h3N) 2

/-- For $N \neq 0$ and $t = N / \gcd(g_2, N)$, we have $g_2 t \equiv 0 \pmod N$. -/
theorem dvd_qppPacfG2_mul_div_gcd {N : ℕ} [NeZero N] (f₂ f₁ d : ℤ) :
    (N : ℤ) ∣ qppPacfG2 f₂ f₁ d * ((N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)) :=
  dvd_self_mul_ediv_gcd (qppPacfG2 f₂ f₁ d)

/-- When every prime factor of $N$ divides $f_2$, $N \nmid d$, and $t = N / \gcd(g_2, N)$, we have
$g_1 t \not\equiv 0 \pmod N$. -/
theorem not_dvd_qppPacfG1_mul_div_gcd {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℤ) ∣ f₂) (hd : ¬ (N : ℤ) ∣ d) :
    ¬ (N : ℤ) ∣ qppPacfG1 N f₂ f₁ d * ((N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)) := by
  rw [dvd_mul_ediv_gcd_iff]
  have h1 : Int.gcd (f₂ * d + f₁) N = 1 := by
    simpa only [one_mul] using gcd_alpha_mul_add_eq_one hf hp 1 d
  have h2 : Int.gcd (2 * f₂ * d + f₁) N = 1 := gcd_alpha_mul_add_eq_one hf hp 2 d
  rw [qppPacfG2_def, int_gcd_mul_right_of_gcd_eq_one h1]
  let E : ℤ := (2 * f₂ * d + f₁) * (f₂ * d + f₁) + f₂ * (N % 2 : ℕ)
  have hg1_eq : qppPacfG1 N f₂ f₁ d = d * E := by
    rw [qppPacfG1_def]
    ring
  rw [hg1_eq]
  obtain ⟨hd0, p, hpp, hpN, hdN_lt⟩ := exists_prime_factorization_lt_of_not_dvd hd
  have hnpE : ¬ p ∣ E.natAbs := by
    intro hpE
    have hpE_int : (p : ℤ) ∣ E := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpE)
    have hpf₂_rem : (p : ℤ) ∣ f₂ * (N % 2 : ℕ) := dvd_mul_of_dvd_left (hp p hpp hpN) _
    have hp_prod : (p : ℤ) ∣ (2 * f₂ * d + f₁) * (f₂ * d + f₁) :=
      (dvd_add_left hpf₂_rem).mp hpE_int
    have hcop_prod : Int.gcd ((2 * f₂ * d + f₁) * (f₂ * d + f₁)) N = 1 := by
      rw [int_gcd_mul_right_of_gcd_eq_one h1, h2]
    have hp_gcd : p ∣ Int.gcd ((2 * f₂ * d + f₁) * (f₂ * d + f₁)) N :=
      Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hp_prod (Int.natCast_dvd_natCast.mpr hpN))
    rw [hcop_prod] at hp_gcd
    exact absurd (Nat.le_of_dvd one_pos hp_gcd) (by have := hpp.two_le; omega)
  rcases eq_or_ne f₂ 0 with rfl | hf₂0
  · simp only [mul_zero, zero_mul, Int.gcd_zero_left, Int.natAbs_natCast]
    intro hN_dE
    have hcop_f₁ : IsCoprime f₁ (N : ℤ) := by
      rw [zero_mul, zero_add] at h1
      exact Int.isCoprime_iff_gcd_eq_one.mpr h1
    have hcopE : IsCoprime E (N : ℤ) := by
      dsimp only [E]
      simpa using hcop_f₁.mul_left hcop_f₁
    exact hd (hcopE.symm.dvd_of_dvd_mul_right hN_dE)
  · intro hgcd_dvd
    have hnat_dvd : Nat.gcd (3 * f₂.natAbs * d.natAbs) N ∣ d.natAbs * E.natAbs := by
      have h1_nat := Int.natAbs_dvd_natAbs.mpr hgcd_dvd
      simpa only [Int.gcd, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by rfl,
        Int.natAbs_natCast] using h1_nat
    have hpf₂_nat : p ∣ f₂.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hp p hpp hpN))
    exact not_gcd_mul_dvd_of_factorization_lt hpp (by decide)
      (Int.natAbs_ne_zero.mpr hf₂0) hd0 (NeZero.ne N) hdN_lt hpf₂_nat hnpE hnat_dvd

/-- For $N \neq 0$, a permutation polynomial $f_2 X^2 + f_1 X + f_0 \pmod N$ whose quadratic
coefficient $f_2$ is divisible by every prime factor of $N$, any $d \not\equiv 0 \pmod N$, and
$t = N / \gcd(g_2, N)$, we have $N \mid g_3 t$, $N \mid g_2 t$, and $N \nmid g_1 t$. -/
theorem qppPacf_div_gcd_lemma_two {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℤ) ∣ f₂) (hd : ¬ (N : ℤ) ∣ d) :
    let t := (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
    (N : ℤ) ∣ qppPacfG3 f₂ d * t ∧
      (N : ℤ) ∣ qppPacfG2 f₂ f₁ d * t ∧
      ¬ (N : ℤ) ∣ qppPacfG1 N f₂ f₁ d * t :=
  ⟨dvd_qppPacfG3_mul_div_gcd hf hp d,
   dvd_qppPacfG2_mul_div_gcd f₂ f₁ d,
   not_dvd_qppPacfG1_mul_div_gcd hf hp hd⟩

/-- Specialization of `ZMod.qppPacf_div_gcd_lemma_two` to delays $0 < d < N$. -/
theorem qppPacf_div_gcd_lemma_two_of_lt {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hp : ∀ p : ℕ, p.Prime → p ∣ N → (p : ℤ) ∣ f₂) (hd0 : 0 < d) (hdN : d < (N : ℤ)) :
    let t := (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
    (N : ℤ) ∣ qppPacfG3 f₂ d * t ∧
      (N : ℤ) ∣ qppPacfG2 f₂ f₁ d * t ∧
      ¬ (N : ℤ) ∣ qppPacfG1 N f₂ f₁ d * t :=
  qppPacf_div_gcd_lemma_two hf hp fun hdvd ↦ (Int.le_of_dvd hd0 hdvd).not_gt hdN

end AppendixALemma2

section AppendixALemma3

private lemma gcd_add_eq_one_of_singly_even_odd {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (h2N : 2 ∣ N) (h4N : ¬ 4 ∣ N) (hf₂ : ¬ (2 : ℤ) ∣ f₂) (hd : ¬ (2 : ℤ) ∣ d) :
    Int.gcd (f₂ * d + f₁) N = 1 := by
  have hcoeff : IsQPPCoeffMod N f₂ f₁ := (isPermutation_qppPoly_intCast_iff f₂ f₁ f₀).mp hf
  have hn2add : ¬ (2 : ℤ) ∣ (f₁ + f₂) := hcoeff.not_two_dvd_add h2N h4N
  have h2f₁ : (2 : ℤ) ∣ f₁ := by omega
  set g : ℕ := Int.gcd (f₂ * d + f₁) N
  by_contra hg1
  have hp : g.minFac.Prime := Nat.minFac_prime hg1
  have hpg : g.minFac ∣ g := g.minFac_dvd
  have hpN : g.minFac ∣ N :=
    dvd_trans hpg (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
  have hp_lhs : (g.minFac : ℤ) ∣ f₂ * d + f₁ :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_left _ _)
  rcases eq_or_ne g.minFac 2 with hp2 | hp2
  · rw [hp2] at hp_lhs
    have h2fd : (2 : ℤ) ∣ f₂ * d := (dvd_add_left h2f₁).mp hp_lhs
    rcases int_prime_dvd_mul Nat.prime_two h2fd with h2f₂ | h2d
    · exact hf₂ h2f₂
    · exact hd h2d
  · have hlt : 2 < g.minFac := lt_of_le_of_ne hp.two_le hp2.symm
    obtain ⟨hnpf₁, hpf₂⟩ := hcoeff.odd_prime_dvd hp hlt hpN
    exact hnpf₁ ((dvd_add_right (dvd_mul_of_dvd_left hpf₂ d)).mp hp_lhs)

/-- When $2 \mid N$, $4 \nmid N$, and $f_2$ is odd, the parity-split shift $t$ satisfies
$g_3 t \equiv 0 \pmod N$. -/
theorem dvd_qppPacfG3_mul_ite_div_gcd {N : ℕ} [NeZero N] {f₂ f₁ f₀ : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (h2N : 2 ∣ N) (h4N : ¬ 4 ∣ N) (hf₂ : ¬ (2 : ℤ) ∣ f₂) (d : ℤ) :
    let t := if (2 : ℤ) ∣ d then (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
      else (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ)
    (N : ℤ) ∣ qppPacfG3 f₂ d * t := by
  have hcoeff : IsQPPCoeffMod N f₂ f₁ := (isPermutation_qppPoly_intCast_iff f₂ f₁ f₀).mp hf
  have h3_dvd : 3 ∣ N → (3 : ℤ) ∣ f₂ := fun h3N ↦
    hcoeff.prime_dvd_right_of_odd Nat.prime_three (by decide) h3N
  dsimp only
  split_ifs with hd2
  · rw [dvd_mul_ediv_gcd_iff]
    have hgcd2 : Int.gcd (f₂ * d + f₁) N = 2 := by
      simpa only [one_mul] using gcd_alpha_mul_add_eq_two hf h2N h4N hf₂ hd2 1
    rw [qppPacfG2_def, int_gcd_mul_right_of_gcd_eq_two hgcd2,
      show 2 * (3 * f₂ * d) = 3 * (2 * f₂ * d) by ring, qppPacfG3_def,
      show 2 * f₂ ^ 2 * d = f₂ * (2 * f₂ * d) by ring]
    exact int_gcd_three_mul_dvd_mul h3_dvd
  · rw [dvd_mul_ediv_gcd_iff]
    have hgcd1 : Int.gcd (f₂ * d + f₁) N = 1 :=
      gcd_add_eq_one_of_singly_even_odd hf h2N h4N hf₂ hd2
    rw [qppPacfG2_def, show 2 * (3 * f₂ * d * (f₂ * d + f₁)) = (3 * (2 * f₂ * d)) * (f₂ * d + f₁)
      by ring, int_gcd_mul_right_of_gcd_eq_one hgcd1, qppPacfG3_def,
      show 2 * f₂ ^ 2 * d = f₂ * (2 * f₂ * d) by ring]
    exact int_gcd_three_mul_dvd_mul h3_dvd

/-- For $N \neq 0$ and the parity-split shift $t$, we have $2 g_2 t \equiv 0 \pmod N$. -/
theorem dvd_two_mul_qppPacfG2_mul_ite_div_gcd {N : ℕ} [NeZero N] (f₂ f₁ d : ℤ) :
    let t := if (2 : ℤ) ∣ d then (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
      else (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ)
    (N : ℤ) ∣ 2 * qppPacfG2 f₂ f₁ d * t := by
  dsimp only
  split_ifs with hd2
  · rw [mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_self_mul_ediv_gcd (qppPacfG2 f₂ f₁ d)) 2
  · exact dvd_self_mul_ediv_gcd (2 * qppPacfG2 f₂ f₁ d)

/-- When $2 \mid N$, $4 \nmid N$, $f_2$ is odd, and $N \nmid d$, the parity-split shift $t$
satisfies $g_2 t^2 + g_1 t \not\equiv 0 \pmod N$. -/
theorem not_dvd_qppPacfG2_sq_add_qppPacfG1_ite_div_gcd {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (h2N : 2 ∣ N) (h4N : ¬ 4 ∣ N) (hf₂ : ¬ (2 : ℤ) ∣ f₂) (hd : ¬ (N : ℤ) ∣ d) :
    let t := if (2 : ℤ) ∣ d then (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
      else (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ)
    ¬ (N : ℤ) ∣ (qppPacfG2 f₂ f₁ d * t ^ 2 + qppPacfG1 N f₂ f₁ d * t) := by
  have hcoeff : IsQPPCoeffMod N f₂ f₁ := (isPermutation_qppPoly_intCast_iff f₂ f₁ f₀).mp hf
  have hn2add : ¬ (2 : ℤ) ∣ (f₁ + f₂) := hcoeff.not_two_dvd_add h2N h4N
  have h2f₁ : (2 : ℤ) ∣ f₁ := by omega
  have hNmod2 : N % 2 = 0 := Nat.mod_eq_zero_of_dvd h2N
  dsimp only
  split_ifs with hd2
  · set t := (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
    have hg2t : (N : ℤ) ∣ qppPacfG2 f₂ f₁ d * t ^ 2 := by
      rw [sq, ← mul_assoc]
      exact dvd_mul_of_dvd_left (dvd_self_mul_ediv_gcd (qppPacfG2 f₂ f₁ d)) t
    intro hsum
    have hg1t : (N : ℤ) ∣ qppPacfG1 N f₂ f₁ d * t := (dvd_add_right hg2t).mp hsum
    rw [dvd_mul_ediv_gcd_iff] at hg1t
    have hgcd1 : Int.gcd (f₂ * d + f₁) N = 2 := by
      simpa only [one_mul] using gcd_alpha_mul_add_eq_two hf h2N h4N hf₂ hd2 1
    have hgcd2 : Int.gcd (2 * f₂ * d + f₁) N = 2 :=
      gcd_alpha_mul_add_eq_two hf h2N h4N hf₂ hd2 2
    rw [qppPacfG2_def, int_gcd_mul_right_of_gcd_eq_two hgcd1,
      show 2 * (3 * f₂ * d) = 6 * f₂ * d by ring] at hg1t
    let E : ℤ := (2 * f₂ * d + f₁) * (f₂ * d + f₁)
    have hg1_eq : qppPacfG1 N f₂ f₁ d = d * E := by
      rw [qppPacfG1_def, hNmod2, Nat.cast_zero, mul_zero, add_zero, mul_assoc]
    rw [hg1_eq] at hg1t
    obtain ⟨hd0, p, hpp, hpN, hdN_lt⟩ := exists_prime_factorization_lt_of_not_dvd hd
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h2d_nat : 2 ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd2)
      have hd_pos : 1 ≤ d.natAbs.factorization 2 :=
        Nat.prime_two.factorization_pos_of_dvd hd0 h2d_nat
      have hN_le1 : N.factorization 2 ≤ 1 := by
        by_contra! hk2
        exact h4N ((Nat.prime_two.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr hk2)
      omega
    have hlt2 : 2 < p := lt_of_le_of_ne hpp.two_le hp_ne2.symm
    have hnpE : ¬ p ∣ E.natAbs := by
      intro hpE
      have hpE_int : (p : ℤ) ∣ E := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpE)
      rcases int_prime_dvd_mul hpp hpE_int with hp_left | hp_right
      · have hp_g : p ∣ Int.gcd (2 * f₂ * d + f₁) N :=
          Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hp_left (Int.natCast_dvd_natCast.mpr hpN))
        rw [hgcd2] at hp_g
        exact absurd (Nat.le_of_dvd (by decide) hp_g) (by omega)
      · have hp_g : p ∣ Int.gcd (f₂ * d + f₁) N :=
          Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hp_right (Int.natCast_dvd_natCast.mpr hpN))
        rw [hgcd1] at hp_g
        exact absurd (Nat.le_of_dvd (by decide) hp_g) (by omega)
    have hf₂0 : f₂ ≠ 0 := fun h0 ↦ hf₂ (h0 ▸ dvd_zero 2)
    have hpf₂_nat : p ∣ f₂.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
        (hcoeff.prime_dvd_right_of_odd hpp hlt2 hpN))
    have hnat_dvd : Nat.gcd (6 * f₂.natAbs * d.natAbs) N ∣ d.natAbs * E.natAbs := by
      have h1_nat := Int.natAbs_dvd_natAbs.mpr hg1t
      simpa only [Int.gcd, Int.natAbs_mul, show (6 : ℤ).natAbs = 6 by rfl,
        Int.natAbs_natCast] using h1_nat
    exact not_gcd_mul_dvd_of_factorization_lt hpp (by decide)
      (Int.natAbs_ne_zero.mpr hf₂0) hd0 (NeZero.ne N) hdN_lt hpf₂_nat hnpE hnat_dvd
  · set G : ℕ := Int.gcd (2 * qppPacfG2 f₂ f₁ d) N
    set t : ℤ := (N : ℤ) / (G : ℤ)
    intro hsum
    have h2_sum : (2 : ℤ) ∣ qppPacfG2 f₂ f₁ d * t ^ 2 + qppPacfG1 N f₂ f₁ d * t :=
      dvd_trans (Int.natCast_dvd_natCast.mpr h2N) hsum
    have h2_g1 : (2 : ℤ) ∣ qppPacfG1 N f₂ f₁ d := by
      rw [qppPacfG1_def, hNmod2, Nat.cast_zero, mul_zero, add_zero]
      have h2_2fd : (2 : ℤ) ∣ 2 * f₂ * d + f₁ :=
        dvd_add (by refine ⟨f₂ * d, by ring⟩) h2f₁
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2_2fd d) _
    have h2_g2t2 : (2 : ℤ) ∣ qppPacfG2 f₂ f₁ d * t ^ 2 :=
      (dvd_add_left (dvd_mul_of_dvd_left h2_g1 t)).mp h2_sum
    have hn2_g2 : ¬ (2 : ℤ) ∣ qppPacfG2 f₂ f₁ d := by
      rw [qppPacfG2_def]
      intro h2g2
      rcases int_prime_dvd_mul Nat.prime_two h2g2 with h2_3fd | h2_add
      · rcases int_prime_dvd_mul Nat.prime_two h2_3fd with h2_3f | h2d
        · rcases int_prime_dvd_mul Nat.prime_two h2_3f with h2_3 | h2f₂
          · exact absurd h2_3 (by decide)
          · exact hf₂ h2f₂
        · exact hd2 h2d
      · have h2fd : (2 : ℤ) ∣ f₂ * d := (dvd_add_left h2f₁).mp h2_add
        rcases int_prime_dvd_mul Nat.prime_two h2fd with h2f₂ | h2d
        · exact hf₂ h2f₂
        · exact hd2 h2d
    have hn2_t : ¬ (2 : ℤ) ∣ t := by
      intro h2t
      have h2G : (2 : ℤ) ∣ (G : ℤ) :=
        Int.dvd_coe_gcd (dvd_mul_right 2 _) (Int.natCast_dvd_natCast.mpr h2N)
      have hmul : (G : ℤ) * t = (N : ℤ) := Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)
      have h4N_int : (4 : ℤ) ∣ (N : ℤ) := by
        rw [← hmul, show (4 : ℤ) = 2 * 2 by rfl]
        exact mul_dvd_mul h2G h2t
      exact h4N (Int.natCast_dvd_natCast.mp h4N_int)
    rcases int_prime_dvd_mul Nat.prime_two h2_g2t2 with h2g2 | h2t2
    · exact hn2_g2 h2g2
    · rw [sq] at h2t2
      rcases int_prime_dvd_mul Nat.prime_two h2t2 with h2t | h2t
      · exact hn2_t h2t
      · exact hn2_t h2t

/-- When $2 \mid N$, $4 \nmid N$, $f_2$ is odd, and $d \not\equiv 0 \pmod N$, the parity-split
shift $t$ satisfies $N \mid g_3 t$, $N \mid 2 g_2 t$, and $N \nmid (g_2 t^2 + g_1 t)$. -/
theorem qppPacf_ite_div_gcd_lemma_three {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (h2N : 2 ∣ N) (h4N : ¬ 4 ∣ N) (hf₂ : ¬ (2 : ℤ) ∣ f₂) (hd : ¬ (N : ℤ) ∣ d) :
    let t := if (2 : ℤ) ∣ d then (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
      else (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ)
    (N : ℤ) ∣ qppPacfG3 f₂ d * t ∧
      (N : ℤ) ∣ 2 * qppPacfG2 f₂ f₁ d * t ∧
      ¬ (N : ℤ) ∣ (qppPacfG2 f₂ f₁ d * t ^ 2 + qppPacfG1 N f₂ f₁ d * t) :=
  ⟨dvd_qppPacfG3_mul_ite_div_gcd hf h2N h4N hf₂ d,
   dvd_two_mul_qppPacfG2_mul_ite_div_gcd f₂ f₁ d,
   not_dvd_qppPacfG2_sq_add_qppPacfG1_ite_div_gcd hf h2N h4N hf₂ hd⟩

/-- Specialization of `ZMod.qppPacf_ite_div_gcd_lemma_three` to delays $0 < d < N$. -/
theorem qppPacf_ite_div_gcd_lemma_three_of_lt {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (h2N : 2 ∣ N) (h4N : ¬ 4 ∣ N) (hf₂ : ¬ (2 : ℤ) ∣ f₂) (hd0 : 0 < d) (hdN : d < (N : ℤ)) :
    let t := if (2 : ℤ) ∣ d then (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
      else (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ)
    (N : ℤ) ∣ qppPacfG3 f₂ d * t ∧
      (N : ℤ) ∣ 2 * qppPacfG2 f₂ f₁ d * t ∧
      ¬ (N : ℤ) ∣ (qppPacfG2 f₂ f₁ d * t ^ 2 + qppPacfG1 N f₂ f₁ d * t) :=
  qppPacf_ite_div_gcd_lemma_three hf h2N h4N hf₂ fun hdvd ↦ (Int.le_of_dvd hd0 hdvd).not_gt hdN

end AppendixALemma3

section ShiftWitnessTheorem

/-- **Unified shift-witness specification**: for any $N \neq 0$, any permutation polynomial
$f_2 X^2 + f_1 X + f_0 \pmod N$, and any delay $d \not\equiv 0 \pmod N$, the critical shift
$t_c = \text{`qppShiftTc N f₂ f₁ d`}$ satisfies $1 \le t_c \le N$, $N \mid g_3 t_c$,
$N \mid 2 g_2 t_c$, and $N \nmid (g_3 t_c^3 + g_2 t_c^2 + g_1 t_c)$. -/
theorem qppShiftTc_spec {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hd : ¬ (N : ℤ) ∣ d) :
    (1 ≤ qppShiftTc N f₂ f₁ d ∧ qppShiftTc N f₂ f₁ d ≤ (N : ℤ)) ∧
      (N : ℤ) ∣ qppPacfG3 f₂ d * qppShiftTc N f₂ f₁ d ∧
      (N : ℤ) ∣ 2 * qppPacfG2 f₂ f₁ d * qppShiftTc N f₂ f₁ d ∧
      ¬ (N : ℤ) ∣
        (qppPacfG3 f₂ d * (qppShiftTc N f₂ f₁ d) ^ 3 +
          qppPacfG2 f₂ f₁ d * (qppShiftTc N f₂ f₁ d) ^ 2 +
          qppPacfG1 N f₂ f₁ d * qppShiftTc N f₂ f₁ d) := by
  have hbds : 1 ≤ qppShiftTc N f₂ f₁ d ∧ qppShiftTc N f₂ f₁ d ≤ (N : ℤ) := by
    rw [qppShiftTc_def]
    split_ifs <;> exact ediv_gcd_bounds _
  refine ⟨hbds, ?_⟩
  rcases prime_dvd_or_two_not_four_dvd_of_isPermutation_qppPoly hf with hp | ⟨h2N, h4N, hf₂⟩
  · have htc : qppShiftTc N f₂ f₁ d = (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ) := by
      rw [qppShiftTc_def, ite_eq_right]
      rintro ⟨h2N, _, hf₂, _⟩
      exact hf₂ (hp 2 Nat.prime_two h2N)
    rw [htc]
    obtain ⟨hg3, hg2, hng1⟩ := qppPacf_div_gcd_lemma_two hf hp hd
    refine ⟨hg3, ?_, fun hcubic ↦ hng1 ?_⟩
    · rw [mul_assoc]
      exact dvd_mul_of_dvd_right hg2 2
    · set tc := (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
      have hg3_3 : (N : ℤ) ∣ qppPacfG3 f₂ d * tc ^ 3 := by
        rw [show qppPacfG3 f₂ d * tc ^ 3 = (qppPacfG3 f₂ d * tc) * tc ^ 2 by ring]
        exact dvd_mul_of_dvd_left hg3 _
      have hg2_2 : (N : ℤ) ∣ qppPacfG2 f₂ f₁ d * tc ^ 2 := by
        rw [show qppPacfG2 f₂ f₁ d * tc ^ 2 = (qppPacfG2 f₂ f₁ d * tc) * tc by ring]
        exact dvd_mul_of_dvd_left hg2 _
      exact (dvd_add_right (dvd_add hg3_3 hg2_2)).mp hcubic
  · have htc : qppShiftTc N f₂ f₁ d =
        if (2 : ℤ) ∣ d then (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
        else (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ) := by
      rw [qppShiftTc_def]
      by_cases hd2 : (2 : ℤ) ∣ d <;> simp [h2N, h4N, hf₂, hd2]
    rw [htc]
    obtain ⟨hg3, h2g2, hng21⟩ := qppPacf_ite_div_gcd_lemma_three hf h2N h4N hf₂ hd
    refine ⟨hg3, h2g2, fun hcubic ↦ hng21 ?_⟩
    set tc := if (2 : ℤ) ∣ d then (N : ℤ) / (Int.gcd (qppPacfG2 f₂ f₁ d) N : ℤ)
      else (N : ℤ) / (Int.gcd (2 * qppPacfG2 f₂ f₁ d) N : ℤ)
    have hg3_3 : (N : ℤ) ∣ qppPacfG3 f₂ d * tc ^ 3 := by
      rw [show qppPacfG3 f₂ d * tc ^ 3 = (qppPacfG3 f₂ d * tc) * tc ^ 2 by ring]
      exact dvd_mul_of_dvd_left hg3 _
    rw [add_assoc] at hcubic
    exact (dvd_add_right hg3_3).mp hcubic

/-- Strict upper bound $1 \le t_c < N$ when $d \not\equiv 0 \pmod N$. -/
theorem qppShiftTc_lt {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hd : ¬ (N : ℤ) ∣ d) :
    1 ≤ qppShiftTc N f₂ f₁ d ∧ qppShiftTc N f₂ f₁ d < (N : ℤ) := by
  refine ⟨(qppShiftTc_spec hf hd).1.1, ?_⟩
  have hN1 : N ≠ 1 := fun h1 ↦ hd (by rw [h1, Nat.cast_one]; exact one_dvd d)
  rw [qppShiftTc_def]
  split_ifs with hbranch
  · obtain ⟨h2N, _, _, _⟩ := hbranch
    refine ediv_gcd_lt ?_
    have h2_gcd : 2 ∣ Int.gcd (2 * qppPacfG2 f₂ f₁ d) N :=
      Int.natCast_dvd_natCast.mp
        (Int.dvd_coe_gcd (dvd_mul_right 2 _) (Int.natCast_dvd_natCast.mpr h2N))
    have hpos : 0 < Int.gcd (2 * qppPacfG2 f₂ f₁ d) N :=
      Nat.pos_of_ne_zero (Int.gcd_ne_zero_right (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    have := Nat.le_of_dvd hpos h2_gcd
    omega
  · refine ediv_gcd_lt ?_
    have hpos : 0 < Int.gcd (qppPacfG2 f₂ f₁ d) N :=
      Nat.pos_of_ne_zero (Int.gcd_ne_zero_right (Nat.cast_ne_zero.mpr (NeZero.ne N)))
    rcases prime_dvd_or_two_not_four_dvd_of_isPermutation_qppPoly hf with hp | ⟨h2N, h4N, hf₂⟩
    · have hp_min : N.minFac.Prime := Nat.minFac_prime hN1
      have hpN : N.minFac ∣ N := N.minFac_dvd
      have hpf₂ : (N.minFac : ℤ) ∣ f₂ := hp N.minFac hp_min hpN
      have hpg2 : (N.minFac : ℤ) ∣ qppPacfG2 f₂ f₁ d := by
        rw [qppPacfG2_def]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpf₂ 3) d) _
      have hp_gcd : N.minFac ∣ Int.gcd (qppPacfG2 f₂ f₁ d) N :=
        Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hpg2 (Int.natCast_dvd_natCast.mpr hpN))
      have := hp_min.two_le
      have := Nat.le_of_dvd hpos hp_gcd
      omega
    · have hd2 : (2 : ℤ) ∣ d := by
        by_contra hnd2
        exact hbranch ⟨h2N, h4N, hf₂, hnd2⟩
      have h2g2 : (2 : ℤ) ∣ qppPacfG2 f₂ f₁ d := by
        rw [qppPacfG2_def]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 (3 * f₂)) _
      have h2_gcd : 2 ∣ Int.gcd (qppPacfG2 f₂ f₁ d) N :=
        Int.natCast_dvd_natCast.mp
          (Int.dvd_coe_gcd h2g2 (Int.natCast_dvd_natCast.mpr h2N))
      have := Nat.le_of_dvd hpos h2_gcd
      omega

/-- Specialization of `ZMod.qppShiftTc_spec` to delays $0 < d < N$. -/
theorem qppShiftTc_spec_of_lt {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hd0 : 0 < d) (hdN : d < (N : ℤ)) :
    (1 ≤ qppShiftTc N f₂ f₁ d ∧ qppShiftTc N f₂ f₁ d ≤ (N : ℤ)) ∧
      (N : ℤ) ∣ qppPacfG3 f₂ d * qppShiftTc N f₂ f₁ d ∧
      (N : ℤ) ∣ 2 * qppPacfG2 f₂ f₁ d * qppShiftTc N f₂ f₁ d ∧
      ¬ (N : ℤ) ∣
        (qppPacfG3 f₂ d * (qppShiftTc N f₂ f₁ d) ^ 3 +
          qppPacfG2 f₂ f₁ d * (qppShiftTc N f₂ f₁ d) ^ 2 +
          qppPacfG1 N f₂ f₁ d * qppShiftTc N f₂ f₁ d) :=
  qppShiftTc_spec hf fun hdvd ↦ (Int.le_of_dvd hd0 hdvd).not_gt hdN

/-- Divisibility $g_3 \cdot 6 k t_c \equiv 0 \pmod N$ for every integer $k$. -/
theorem dvd_six_mul_qppPacfG3_mul_qppShiftTc {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hd : ¬ (N : ℤ) ∣ d) (k : ℤ) :
    (N : ℤ) ∣ qppPacfG3 f₂ d * 6 * k * qppShiftTc N f₂ f₁ d := by
  have hg3 := (qppShiftTc_spec hf hd).2.1
  rw [show qppPacfG3 f₂ d * 6 * k * qppShiftTc N f₂ f₁ d =
    (qppPacfG3 f₂ d * qppShiftTc N f₂ f₁ d) * (6 * k) by ring]
  exact dvd_mul_of_dvd_left hg3 _

/-- Shift-additivity modulo $N$ of the cubic PACF phase polynomial $g_3 k^3 + g_2 k^2 + g_1 k$
under translation by $t_c = \text{`qppShiftTc N f₂ f₁ d`}$. -/
theorem qppPacf_cubic_shift_qppShiftTc_modEq {N : ℕ} [NeZero N] {f₂ f₁ f₀ d : ℤ}
    (hf : (qppPoly (f₂ : ZMod N) (f₁ : ZMod N) (f₀ : ZMod N)).IsPermutation)
    (hd : ¬ (N : ℤ) ∣ d) (k : ℤ) :
    let tc := qppShiftTc N f₂ f₁ d
    qppPacfG3 f₂ d * (k + tc) ^ 3 + qppPacfG2 f₂ f₁ d * (k + tc) ^ 2 +
        qppPacfG1 N f₂ f₁ d * (k + tc) ≡
      (qppPacfG3 f₂ d * k ^ 3 + qppPacfG2 f₂ f₁ d * k ^ 2 + qppPacfG1 N f₂ f₁ d * k) +
        (qppPacfG3 f₂ d * tc ^ 3 + qppPacfG2 f₂ f₁ d * tc ^ 2 + qppPacfG1 N f₂ f₁ d * tc)
      [ZMOD N] := by
  obtain ⟨_, hg3, h2g2, _⟩ := qppShiftTc_spec hf hd
  set tc := qppShiftTc N f₂ f₁ d
  rw [Int.modEq_iff_dvd]
  have hdiff : (qppPacfG3 f₂ d * k ^ 3 + qppPacfG2 f₂ f₁ d * k ^ 2 + qppPacfG1 N f₂ f₁ d * k +
      (qppPacfG3 f₂ d * tc ^ 3 + qppPacfG2 f₂ f₁ d * tc ^ 2 + qppPacfG1 N f₂ f₁ d * tc)) -
      (qppPacfG3 f₂ d * (k + tc) ^ 3 + qppPacfG2 f₂ f₁ d * (k + tc) ^ 2 +
        qppPacfG1 N f₂ f₁ d * (k + tc)) =
      -((qppPacfG3 f₂ d * tc) * (3 * k * tc + 3 * k ^ 2) +
        (2 * qppPacfG2 f₂ f₁ d * tc) * k) := by ring
  rw [hdiff, dvd_neg]
  exact dvd_add (dvd_mul_of_dvd_left hg3 _) (dvd_mul_of_dvd_left h2g2 _)

end ShiftWitnessTheorem

section AppendixBLemma4

/-- For $N > 1$, any permutation polynomial $h_2 X^2 + h_1 X + h_0 \pmod N$, any integer $u$ with
$\gcd(u, N) = 1$, and any integer $k$, $u + 2 k h_2 \not\equiv 0 \pmod N$. -/
theorem not_dvd_add_two_mul_of_isPermutation_qppPoly {N : ℕ} (hN : 1 < N)
    {h₂ h₁ h₀ u : ℤ}
    (hh : (qppPoly (h₂ : ZMod N) (h₁ : ZMod N) (h₀ : ZMod N)).IsPermutation)
    (hu : Int.gcd u N = 1) (k : ℤ) :
    ¬ (N : ℤ) ∣ (u + 2 * k * h₂) := by
  have : NeZero N := ⟨by omega⟩
  have hcoeff : IsQPPCoeffMod N h₂ h₁ := (isPermutation_qppPoly_intCast_iff h₂ h₁ h₀).mp hh
  have hp : N.minFac.Prime := Nat.minFac_prime hN.ne'
  have hpN : N.minFac ∣ N := N.minFac_dvd
  have hp2h₂ : (N.minFac : ℤ) ∣ 2 * k * h₂ := by
    rw [show 2 * k * h₂ = k * (2 * h₂) by ring]
    exact dvd_mul_of_dvd_right (hcoeff.prime_dvd_two_mul_right hp hpN) k
  intro hdvd
  have hpsum : (N.minFac : ℤ) ∣ u + 2 * k * h₂ :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpN) hdvd
  have hpu : (N.minFac : ℤ) ∣ u := (dvd_add_left hp2h₂).mp hpsum
  have hp_gcd : N.minFac ∣ Int.gcd u N :=
    Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd hpu (Int.natCast_dvd_natCast.mpr hpN))
  rw [hu] at hp_gcd
  exact absurd (Nat.le_of_dvd one_pos hp_gcd) (by have := hp.two_le; omega)

/-- For $N > 1$, any permutation polynomial `qppPoly h₂ h₁ h₀` on `ZMod N`, any $u \in \mathbb{Z}$
with $\gcd(u, N) = 1$, and any $k \in \mathbb{Z}/N\mathbb{Z}$, we have
$(u : \mathrm{ZMod}\, N) + 2 k h_2 \neq 0$. -/
theorem add_two_mul_ne_zero_of_isPermutation_qppPoly {N : ℕ} (hN : 1 < N)
    {h₂ h₁ h₀ : ZMod N} {u : ℤ}
    (hh : (qppPoly h₂ h₁ h₀).IsPermutation)
    (hu : Int.gcd u N = 1) (k : ZMod N) :
    (u : ZMod N) + 2 * k * h₂ ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
  have hcast : ∀ a : ZMod N, ((a.val : ℤ) : ZMod N) = a := fun a ↦ by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hh_int : (qppPoly ((h₂.val : ℤ) : ZMod N) ((h₁.val : ℤ) : ZMod N)
      ((h₀.val : ℤ) : ZMod N)).IsPermutation := by
    simpa only [hcast] using hh
  have hrew : (u : ZMod N) + 2 * (m : ZMod N) * h₂ =
      ((u + 2 * m * (h₂.val : ℤ) : ℤ) : ZMod N) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hrew, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact not_dvd_add_two_mul_of_isPermutation_qppPoly hN hh_int hu m

end AppendixBLemma4

end ZMod
