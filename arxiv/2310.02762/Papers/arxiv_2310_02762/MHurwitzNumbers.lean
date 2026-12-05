module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Boutiche, Mohamed Mechacha, and
Mourad Rahmani, "Recurrences for values of the Hurwitz type poly-Bernoulli numbers and
polynomials", arXiv:2310.02762 (v1, 2023-10-04), https://arxiv.org/abs/2310.02762v1.
Original paper copyright (c) 2023 Mohamed Amine Boutiche, Mohamed Mechacha, and Mourad Rahmani,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.WeightedStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.PolyBernoulli
public import PaperLib.NumberTheory.LSeries.HurwitzLerchZeta

import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Hurwitz-Type and $m$-Hurwitz-Type Poly-Bernoulli Numbers and Polynomials

This module formalizes Sections 1 and 2 together with the $m$-Hurwitz-type poly-Bernoulli
polynomial carrier (equation `(5.1)`) of Mohamed Amine Boutiche, Mohamed Mechacha, and Mourad
Rahmani, *Recurrences for values of the Hurwitz type poly-Bernoulli numbers and polynomials*
(`arXiv:2310.02762v1`). It develops Hurwitz-type poly-Bernoulli numbers $\mathcal{HB}_n^{(k)}(a)$
and polynomials $\mathcal{HB}_n^{(k)}(X; a)$, their formal and complex analytic exponential
generating series (including polylogarithm specializations at $a = 1$), $m$-Hurwitz-type
poly-Bernoulli numbers $\mathbb{B}_{n,m}^{(k)}(a)$, their signed Stirling-first representation,
formal and complex analytic Rodrigues-type generating functions, three-term recurrence relation
(with Rahmani's $k = 1, a = 1$ Bernoulli algorithm), and the polynomial carrier
$\mathbb{B}_{n,m}^{(k)}(X; a)$.

## Main declarations

- `Papers.arxiv_2310_02762.hurwitzPolyBernoulli`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_eq_sum_sub`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_natCast_one`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_one_one`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_one_one_one`,
  `Papers.arxiv_2310_02762.map_hurwitzPolyBernoulli`
- `Papers.arxiv_2310_02762.hurwitzPolyBernoulliSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_hurwitzPolyBernoulli_div_factorial`,
  `Papers.arxiv_2310_02762.one_sub_exp_neg_ne_zero`,
  `Papers.arxiv_2310_02762.hasSum_hurwitzPolyBernoulli_one_div_factorial`,
  `Papers.arxiv_2310_02762.hasSum_polyBernoulli_div_factorial`
- `Papers.arxiv_2310_02762.hurwitzPolyBernoulliPoly`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEval`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEvalSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_hurwitzPolyBernoulliEval_div_factorial`,
  `Papers.arxiv_2310_02762.map_hurwitzPolyBernoulliEval`
- `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_zero_right`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_zero_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_eq_sum_signedStirlingFirst`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_mHurwitzPolyBernoulli_div_factorial`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_succ_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_one_zero_one`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_one_succ_one`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_one_zero_m_one`,
  `Papers.arxiv_2310_02762.map_mHurwitzPolyBernoulli`
- `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_var`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_index`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_m`,
  `Papers.arxiv_2310_02762.map_mHurwitzPolyBernoulliEval`

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`lines 59–123`): `Papers.arxiv_2310_02762.hurwitzPolyBernoulli`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_def`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_eq_sum_sub`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_zero_index`,
  `Papers.arxiv_2310_02762.map_hurwitzPolyBernoulli`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_natCast_one`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_one_one`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulli_one_one_one`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_hurwitzPolyBernoulli_div_factorial`,
  `Papers.arxiv_2310_02762.one_sub_exp_neg_ne_zero`,
  `Papers.arxiv_2310_02762.hasSum_hurwitzPolyBernoulli_one_div_factorial`,
  `Papers.arxiv_2310_02762.hasSum_polyBernoulli_div_factorial`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliPoly`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEval`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEval_def`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEvalSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_hurwitzPolyBernoulliEval_div_factorial`.
- Section 2 (`lines 186–304`): `\label{Form1}` (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulli`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_def`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_zero_right`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_zero_left`,
  `Papers.arxiv_2310_02762.map_mHurwitzPolyBernoulli`), `\label{Form2}`
  (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_eq_sum_signedStirlingFirst`),
  `\label{Generating1}`
  (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulliSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_mHurwitzPolyBernoulli_div_factorial`), `\label{TTT}` /
  `\label{Mach}`
  (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_succ_left`), and Remark 2.4
  (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_one_zero_one`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_one_succ_one`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli_one_zero_m_one`; resolving the minor
  typographical extra `(1)`
  in `line 79` and residual `(a)` arguments after setting $k = 1, a = 1$ in `lines 297–299`).
- Section 5 carrier (`lines 112–123`, `lines 774–782`):
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_def`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_var`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_index`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_m`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Bernoulli
open scoped Polynomial PowerSeries NNReal

namespace Papers.arxiv_2310_02762

/-! ### Section 1: Hurwitz-type poly-Bernoulli numbers and generating series -/

section HurwitzPolyBernoulliField
variable {K : Type*} [Field K]

private lemma neg_one_pow_add_eq_sub {R : Type*} [Ring R] {n i : ℕ} (hi : i ≤ n) :
    (-1 : R) ^ (n + i) = (-1 : R) ^ (n - i) := by
  rw [show n + i = n - i + 2 * i by omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The Hurwitz-type poly-Bernoulli number
$\mathcal{HB}_n^{(k)}(a) = \sum_{i=0}^{n} \frac{(-1)^{n+i} i!\, S(n, i)}{(i + a)^k} \in K$
of integer weight $k \in \mathbb{Z}$ and order $n \in \mathbb{N}$ at parameter $a \in K$. -/
def hurwitzPolyBernoulli (k : ℤ) (n : ℕ) (a : K) : K :=
  ∑ i ∈ Finset.range (n + 1),
    (-1 : K) ^ (n + i) * (i.factorial : K) * (Nat.stirlingSecond n i : K) / ((i : K) + a) ^ k

/-- Definitional unfolding of `Papers.arxiv_2310_02762.hurwitzPolyBernoulli`. -/
theorem hurwitzPolyBernoulli_def (k : ℤ) (n : ℕ) (a : K) :
    hurwitzPolyBernoulli k n a = ∑ i ∈ Finset.range (n + 1),
      (-1 : K) ^ (n + i) * (i.factorial : K) * (Nat.stirlingSecond n i : K) / ((i : K) + a) ^ k :=
  rfl

/-- Equivalent sum representation of `Papers.arxiv_2310_02762.hurwitzPolyBernoulli` with
alternating sign
$(-1)^{n - i}$ for $0 \le i \le n$. -/
theorem hurwitzPolyBernoulli_eq_sum_sub (k : ℤ) (n : ℕ) (a : K) :
    hurwitzPolyBernoulli k n a = ∑ i ∈ Finset.range (n + 1),
      (-1 : K) ^ (n - i) * (i.factorial : K) * (Nat.stirlingSecond n i : K) / ((i : K) + a) ^ k :=
  Finset.sum_congr rfl fun i hi ↦ by
    rw [neg_one_pow_add_eq_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- At order $n = 0$, $\mathcal{HB}_0^{(k)}(a) = 1 / a^k$. -/
@[simp, grind =]
theorem hurwitzPolyBernoulli_zero_index (k : ℤ) (a : K) :
    hurwitzPolyBernoulli k 0 a = 1 / a ^ k := by simp [hurwitzPolyBernoulli_def]

end HurwitzPolyBernoulliField

/-- Field homomorphisms preserve `Papers.arxiv_2310_02762.hurwitzPolyBernoulli`. -/
theorem map_hurwitzPolyBernoulli {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (k : ℤ) (n : ℕ) (a : K) :
    f (hurwitzPolyBernoulli k n a) = hurwitzPolyBernoulli k n (f a) := by
  simp only [hurwitzPolyBernoulli_def, map_sum, map_div₀, map_mul, map_pow, map_zpow₀,
    map_neg, map_one, map_add, map_natCast]

/-- At $a = 1 \in \mathbb{Q}$ and non-negative integer weight $k \in \mathbb{N}$,
`Papers.arxiv_2310_02762.hurwitzPolyBernoulli` specializes to Kaneko's `Bernoulli.polyBernoulli`.
-/
@[simp, grind =]
theorem hurwitzPolyBernoulli_natCast_one (k n : ℕ) :
    hurwitzPolyBernoulli (k : ℤ) n (1 : ℚ) = polyBernoulli k n := by
  rw [hurwitzPolyBernoulli_eq_sum_sub, polyBernoulli_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [zpow_natCast]

/-- At weight $k = 1$ and parameter $a = 1 \in \mathbb{Q}$,
`Papers.arxiv_2310_02762.hurwitzPolyBernoulli`
equals the positive Bernoulli number `bernoulli'` at $n$. -/
@[simp, grind =]
theorem hurwitzPolyBernoulli_one_one (n : ℕ) :
    hurwitzPolyBernoulli 1 n (1 : ℚ) = bernoulli' n := by
  simpa using (hurwitzPolyBernoulli_natCast_one 1 n).trans (polyBernoulli_one_left n)

/-- Concrete normalization $\mathcal{HB}_1^{(1)}(1) = 1 / 2$. -/
theorem hurwitzPolyBernoulli_one_one_one : hurwitzPolyBernoulli 1 1 (1 : ℚ) = 1 / 2 := by
  rw [hurwitzPolyBernoulli_one_one, bernoulli'_one]

section FormalPowerSeriesHelpers

private lemma constantCoeff_one_sub_exp_neg_field {K : Type*} [Field K] [CharZero K] :
    PowerSeries.constantCoeff (1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) = 0 := by
  rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_exp, sub_self]

private lemma one_sub_exp_neg_pow_eq {K : Type*} [Field K] [CharZero K] (i : ℕ) :
    (1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) ^ i =
      PowerSeries.C ((-1 : K) ^ i) *
        PowerSeries.rescale (-1 : K) ((PowerSeries.exp K - 1) ^ i) := by
  have hsub : 1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K) =
      PowerSeries.C (-1 : K) * PowerSeries.rescale (-1 : K) (PowerSeries.exp K - 1) := by
    rw [map_sub, map_one, map_neg, map_one]; ring
  rw [hsub, mul_pow, ← map_pow (PowerSeries.C (R := K)), ← map_pow]

private lemma coeff_one_sub_exp_neg_pow {K : Type*} [Field K] [CharZero K] (i n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) ^ i) =
      (-1 : K) ^ (n + i) * (i.factorial : K) * (Nat.stirlingSecond n i : K) /
        (n.factorial : K) := by
  rw [one_sub_exp_neg_pow_eq, PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_smul,
    PowerSeries.coeff_stirlingSecondPow, smul_eq_mul, map_div₀, map_natCast, map_natCast,
    show (-1 : K) ^ i * ((-1 : K) ^ n * ((i.factorial : K) *
      ((Nat.stirlingSecond n i : K) / (n.factorial : K)))) =
    ((-1 : K) ^ n * (-1 : K) ^ i) * (i.factorial : K) * (Nat.stirlingSecond n i : K) /
      (n.factorial : K) by ring, ← pow_add]

/-- Formal exponential generating series identity
$\Phi(1 - e^{-X}, k, a) = \sum_{n=0}^{\infty} \mathcal{HB}_n^{(k)}(a) \frac{X^n}{n!}$ in
$K\llbracket X \rrbracket$ over any characteristic-zero field $K$. -/
theorem hurwitzPolyBernoulliSeries_eq {K : Type*} [Field K] [CharZero K] (k : ℤ) (a : K) :
    (PowerSeries.hurwitzLerchSeries K k a).subst
        (1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) =
      PowerSeries.mk fun n ↦ hurwitzPolyBernoulli k n a / (n.factorial : K) := by
  ext n
  rw [PowerSeries.coeff_subst_eq_sum_range _ constantCoeff_one_sub_exp_neg_field n,
    PowerSeries.coeff_mk, hurwitzPolyBernoulli_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_hurwitzLerchSeries, coeff_one_sub_exp_neg_pow, smul_eq_mul]; ring

private lemma mk_div_factorial_mul_rescale_neg_exp {K : Type*} [Field K] [CharZero K]
    (b : ℕ → K) (x : K) :
    (PowerSeries.mk fun n ↦ b n / (n.factorial : K)) *
        PowerSeries.rescale (-x) (PowerSeries.exp K) =
      PowerSeries.mk fun n ↦
        (∑ i ∈ Finset.range (n + 1),
          (-1 : K) ^ (n - i) * (n.choose i : K) * b i * x ^ (n - i)) / (n.factorial : K) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : K) * (i.factorial : K) * ((n - i).factorial : K) =
      (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfi : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hfni : ((n - i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - i).factorial_ne_zero
  have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one,
    map_natCast, show (-x) ^ (n - i) = (-1 : K) ^ (n - i) * x ^ (n - i) by
      rw [neg_eq_neg_one_mul, mul_pow]]
  field_simp [hfi, hfni, hfn]
  rw [← hch]; ring

end FormalPowerSeriesHelpers

section AnalyticHurwitzPolyBernoulli

/-- Complex analytic exponential generating series
$\sum_{n=0}^{\infty} \mathcal{HB}_n^{(k)}(a) \frac{z^n}{n!} = \Phi(1 - e^{-z}, k, a)$ for
$k \in \mathbb{Z}$, $a \notin \{0, -1, -2, \dots\}$, and $\|z\| < \log 2$. -/
theorem hasSum_hurwitzPolyBernoulli_div_factorial (k : ℤ) {a : ℂ}
    (ha : ∀ i : ℕ, (i : ℂ) + a ≠ 0) {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ hurwitzPolyBernoulli k n a * z ^ n / (n.factorial : ℂ))
      (hurwitzLerchZeta (1 - Complex.exp (-z)) (k : ℂ) a) := by
  have h := hasSum_hurwitzLerchZeta_one_sub_exp_neg k ha hz
  rw [hurwitzPolyBernoulliSeries_eq] at h
  exact h.congr_fun fun n ↦ by rw [PowerSeries.coeff_mk, div_mul_eq_mul_div]

/-- On the punctured disk $0 < \|z\| < \log 2$, one has $1 - e^{-z} \ne 0$ (since
$\log 2 < 2\pi$ excludes all nonzero periods of $e^{-z}$). -/
theorem one_sub_exp_neg_ne_zero {z : ℂ} (hz : ‖z‖ < Real.log 2) (hz0 : z ≠ 0) :
    1 - Complex.exp (-z) ≠ 0 := by
  intro hsub
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hsub).symm
  have hm0 : m ≠ 0 := by rintro rfl; exact hz0 (neg_eq_zero.mp (by simpa using hm))
  have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have hnorm : ‖z‖ = |(m : ℝ)| * (2 * Real.pi) := by
    rw [← norm_neg, hm, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)]
  have hge : 2 * Real.pi ≤ ‖z‖ := by rw [hnorm]; nlinarith [Real.pi_pos]
  linarith [Real.two_le_pi]

private lemma forall_natCast_add_one_ne_zero_complex : ∀ i : ℕ, (i : ℂ) + 1 ≠ 0 :=
  fun i ↦ by exact_mod_cast Nat.succ_ne_zero i

private lemma hurwitzPolyBernoulli_natCast_one_complex (k n : ℕ) :
    hurwitzPolyBernoulli (k : ℤ) n (1 : ℂ) = (polyBernoulli k n : ℂ) := by
  simpa using (map_hurwitzPolyBernoulli (Rat.castHom ℂ) (k : ℤ) n (1 : ℚ)).symm.trans
    (congrArg (Rat.cast (K := ℂ)) (hurwitzPolyBernoulli_natCast_one k n))

private lemma mul_hurwitzLerchZeta_intCast_one_eq_polylog (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    z * hurwitzLerchZeta z (k : ℂ) 1 = TauCeti.Polylog.polylog k z := by
  rcases Int.eq_nat_or_neg k with ⟨a, rfl | rfl⟩
  · rw [Int.cast_natCast, ← (hasSum_polylog_hurwitzLerchZeta hz (a : ℂ)).tsum_eq,
      ← MultipleZeta.multiplePolylog_singleton_eq_tauCeti hz,
      MultipleZeta.multiplePolylog_singleton]
    exact tsum_congr fun n ↦ by rw [Complex.cpow_natCast]
  · simpa using mul_hurwitzLerchZeta_neg_nat_one_eq_polylog a hz

/-- Polylogarithm exponential generating function at $a = 1$ for every integer weight
$k \in \mathbb{Z}$: on $0 < \|z\| < \log 2$,
$\sum_{n=0}^{\infty} \mathcal{HB}_n^{(k)}(1) \frac{z^n}{n!} =
\frac{\mathrm{Li}_k(1 - e^{-z})}{1 - e^{-z}}$. -/
theorem hasSum_hurwitzPolyBernoulli_one_div_factorial (k : ℤ) {z : ℂ}
    (hz : ‖z‖ < Real.log 2) (hz0 : z ≠ 0) :
    HasSum (fun n : ℕ ↦ hurwitzPolyBernoulli k n (1 : ℂ) * z ^ n / (n.factorial : ℂ))
      (TauCeti.Polylog.polylog k (1 - Complex.exp (-z)) / (1 - Complex.exp (-z))) := by
  set w : ℂ := 1 - Complex.exp (-z)
  have hval : hurwitzLerchZeta w (k : ℂ) 1 = TauCeti.Polylog.polylog k w / w := by
    rw [← mul_hurwitzLerchZeta_intCast_one_eq_polylog k (norm_one_sub_exp_neg_lt_one hz),
      mul_div_cancel_left₀ _ (one_sub_exp_neg_ne_zero hz hz0)]
  exact hval ▸ hasSum_hurwitzPolyBernoulli_div_factorial k forall_natCast_add_one_ne_zero_complex hz

/-- Polylogarithm exponential generating function for `Bernoulli.polyBernoulli k`
($k \in \mathbb{N}$) on $0 < \|z\| < \log 2$:
$\sum_{n=0}^{\infty} \mathcal{B}_n^{(k)} \frac{z^n}{n!} =
\frac{\mathrm{Li}_k(1 - e^{-z})}{1 - e^{-z}}$. -/
theorem hasSum_polyBernoulli_div_factorial (k : ℕ) {z : ℂ} (hz : ‖z‖ < Real.log 2) (hz0 : z ≠ 0) :
    HasSum (fun n : ℕ ↦ (polyBernoulli k n : ℂ) * z ^ n / (n.factorial : ℂ))
      (TauCeti.Polylog.polylog (k : ℤ) (1 - Complex.exp (-z)) / (1 - Complex.exp (-z))) :=
  (hasSum_hurwitzPolyBernoulli_one_div_factorial (k : ℤ) hz hz0).congr_fun fun n ↦
    congrArg (fun c : ℂ ↦ c * z ^ n / (n.factorial : ℂ))
      (hurwitzPolyBernoulli_natCast_one_complex k n).symm

end AnalyticHurwitzPolyBernoulli

/-! ### Section 1: Hurwitz-type poly-Bernoulli polynomials -/

section HurwitzPolyBernoulliPolynomials

/-- The Hurwitz-type poly-Bernoulli polynomial
$\mathcal{HB}_n^{(k)}(X; a) = \sum_{i=0}^{n} (-1)^{n-i} \binom{n}{i} \mathcal{HB}_i^{(k)}(a)
X^{n-i} \in K[X]$ over a field $K$. -/
noncomputable def hurwitzPolyBernoulliPoly {K : Type*} [Field K] (k : ℤ) (n : ℕ) (a : K) :
    K[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : K) ^ (n - i) * (n.choose i : K) * hurwitzPolyBernoulli k i a) *
      Polynomial.X ^ (n - i)

/-- Definitional unfolding of `Papers.arxiv_2310_02762.hurwitzPolyBernoulliPoly`. -/
theorem hurwitzPolyBernoulliPoly_def {K : Type*} [Field K] (k : ℤ) (n : ℕ) (a : K) :
    hurwitzPolyBernoulliPoly k n a = ∑ i ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : K) ^ (n - i) * (n.choose i : K) * hurwitzPolyBernoulli k i a) *
        Polynomial.X ^ (n - i) := rfl

@[simp] theorem map_hurwitzPolyBernoulliPoly {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (k : ℤ) (n : ℕ) (a : K) :
    (hurwitzPolyBernoulliPoly k n a).map f = hurwitzPolyBernoulliPoly k n (f a) := by
  simp [hurwitzPolyBernoulliPoly_def, Polynomial.map_sum, map_hurwitzPolyBernoulli f]

/-- Evaluation $\mathcal{HB}_n^{(k)}(x; a) \in K$ of
`Papers.arxiv_2310_02762.hurwitzPolyBernoulliPoly` at
$x \in K$. -/
noncomputable def hurwitzPolyBernoulliEval {K : Type*} [Field K] (k : ℤ) (n : ℕ) (x a : K) : K :=
  (hurwitzPolyBernoulliPoly k n a).eval x

@[simp, grind =] theorem eval_hurwitzPolyBernoulliPoly {K : Type*} [Field K] (k : ℤ) (n : ℕ)
    (x a : K) : (hurwitzPolyBernoulliPoly k n a).eval x = hurwitzPolyBernoulliEval k n x a := rfl

/-- Explicit binomial-sum formula $\mathcal{HB}_n^{(k)}(x; a) =
\sum_{i=0}^{n} (-1)^{n-i} \binom{n}{i} \mathcal{HB}_i^{(k)}(a) x^{n-i}$. -/
theorem hurwitzPolyBernoulliEval_def {K : Type*} [Field K] (k : ℤ) (n : ℕ) (x a : K) :
    hurwitzPolyBernoulliEval k n x a = ∑ i ∈ Finset.range (n + 1),
      (-1 : K) ^ (n - i) * (n.choose i : K) * hurwitzPolyBernoulli k i a * x ^ (n - i) := by
  rw [hurwitzPolyBernoulliEval, hurwitzPolyBernoulliPoly_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow]

/-- At $x = 0$, $\mathcal{HB}_n^{(k)}(0; a) = \mathcal{HB}_n^{(k)}(a)$. -/
@[simp, grind =] theorem hurwitzPolyBernoulliEval_zero_var {K : Type*} [Field K] (k : ℤ) (n : ℕ)
    (a : K) : hurwitzPolyBernoulliEval k n 0 a = hurwitzPolyBernoulli k n a := by
  rw [hurwitzPolyBernoulliEval_def, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
    simp [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))]]
  simp

/-- At order $n = 0$, $\mathcal{HB}_0^{(k)}(x; a) = 1 / a^k$. -/
@[simp, grind =] theorem hurwitzPolyBernoulliEval_zero_index {K : Type*} [Field K] (k : ℤ)
    (x a : K) : hurwitzPolyBernoulliEval k 0 x a = 1 / a ^ k := by
  simp [hurwitzPolyBernoulliEval_def]

end HurwitzPolyBernoulliPolynomials

/-- Field homomorphisms preserve `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEval`. -/
theorem map_hurwitzPolyBernoulliEval {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (k : ℤ) (n : ℕ) (x a : K) : f (hurwitzPolyBernoulliEval k n x a) =
      hurwitzPolyBernoulliEval k n (f x) (f a) := by
  rw [← eval_hurwitzPolyBernoulliPoly, ← Polynomial.eval_map_apply,
    map_hurwitzPolyBernoulliPoly, eval_hurwitzPolyBernoulliPoly]
section HurwitzPolyBernoulliPolyGenerating

/-- Formal exponential generating series identity
$\Phi(1 - e^{-X}, k, a)\, e^{-x X} = \sum_{n=0}^{\infty} \mathcal{HB}_n^{(k)}(x; a) \frac{X^n}{n!}$
in $K\llbracket X \rrbracket$ over any characteristic-zero field $K$. -/
theorem hurwitzPolyBernoulliEvalSeries_eq {K : Type*} [Field K] [CharZero K] (k : ℤ) (x a : K) :
    (PowerSeries.hurwitzLerchSeries K k a).subst
        (1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) *
      PowerSeries.rescale (-x) (PowerSeries.exp K) =
      PowerSeries.mk fun n ↦ hurwitzPolyBernoulliEval k n x a / (n.factorial : K) := by
  rw [hurwitzPolyBernoulliSeries_eq, mk_div_factorial_mul_rescale_neg_exp]
  congr 1; ext n; rw [hurwitzPolyBernoulliEval_def]

private lemma hasFPowerSeriesOnBall_exp_mul (c : ℂ) {R : ℝ} (hR : 0 < R) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ Complex.exp (c * w))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ PowerSeries.coeff n (PowerSeries.rescale c (PowerSeries.exp ℂ))))
      0 (ENNReal.ofReal R) where
  r_le := ENNReal.le_of_forall_pos_nnreal_lt fun r _ _ ↦ by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _
      ((Real.summable_pow_div_factorial (‖c‖ * (r : ℝ))).congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      map_div₀, map_one, map_natCast, norm_mul, norm_div, norm_one, norm_pow,
      Complex.norm_natCast, mul_pow]; ring
  r_pos := ENNReal.ofReal_pos.mpr hR
  hasSum := fun {y} _ ↦ by
    rw [zero_add]
    have hexp : HasSum (fun n : ℕ ↦ (c * y) ^ n / (n.factorial : ℂ)) (Complex.exp (c * y)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (c * y)
    refine hexp.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, mul_pow]; ring

private lemma hasFPowerSeriesOnBall_mul_ofScalars {f g : ℂ → ℂ} {P Q : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R))
    (hg : HasFPowerSeriesOnBall g
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n Q)) 0 (ENNReal.ofReal R)) :
    HasFPowerSeriesOnBall (fun w ↦ f w * g w)
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n (P * Q)))
      0 (ENNReal.ofReal R) := by
  obtain ⟨hdf, htf⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR).mp hf
  obtain ⟨hdg, htg⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR).mp hg
  rw [hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR]
  refine ⟨hdf.mul hdg, ?_⟩
  change TauCeti.taylorSeries (f * g) 0 = P * Q
  rw [TauCeti.taylorSeries_mul (hdf.analyticAt (Metric.ball_mem_nhds 0 hR))
    (hdg.analyticAt (Metric.ball_mem_nhds 0 hR)), htf, htg]

private lemma hasFPowerSeriesOnBall_const_mul_ofScalars (c : ℂ) {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ}
    (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R)) :
    HasFPowerSeriesOnBall (fun w ↦ c * f w)
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n (PowerSeries.C c * P)))
      0 (ENNReal.ofReal R) := by
  obtain ⟨hdf, htf⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR).mp hf
  rw [hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR]
  refine ⟨(differentiableOn_const c).mul hdf, ?_⟩
  change TauCeti.taylorSeries ((fun _ : ℂ ↦ c) * f) 0 = PowerSeries.C c * P
  rw [TauCeti.taylorSeries_mul analyticAt_const (hdf.analyticAt (Metric.ball_mem_nhds 0 hR)),
    TauCeti.taylorSeries_const, htf]

private lemma hasSum_of_hasFPowerSeriesOnBall_ofScalars {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ}
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n P * z ^ n) (f z) := by
  have hz_eball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    rwa [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
  have h := hf.hasSum hz_eball; rw [zero_add] at h
  exact h.congr_fun fun _ ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Complex analytic exponential generating series
$\sum_{n=0}^{\infty} \mathcal{HB}_n^{(k)}(x; a) \frac{z^n}{n!} =
\Phi(1 - e^{-z}, k, a)\, e^{-x z}$ for $k \in \mathbb{Z}$, $a \notin \{0, -1, -2, \dots\}$,
$x \in \mathbb{C}$, and $\|z\| < \log 2$. -/
theorem hasSum_hurwitzPolyBernoulliEval_div_factorial (k : ℤ) {a : ℂ}
    (ha : ∀ i : ℕ, (i : ℂ) + a ≠ 0) (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ hurwitzPolyBernoulliEval k n x a * z ^ n / (n.factorial : ℂ))
      (hurwitzLerchZeta (1 - Complex.exp (-z)) (k : ℂ) a * Complex.exp (-x * z)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprod := hasFPowerSeriesOnBall_mul_ofScalars hlog2
    (hasFPowerSeriesOnBall_hurwitzLerchZeta_one_sub_exp_neg k ha)
    (hasFPowerSeriesOnBall_exp_mul (-x) hlog2)
  rw [hurwitzPolyBernoulliEvalSeries_eq] at hprod
  exact (hasSum_of_hasFPowerSeriesOnBall_ofScalars hprod hz).congr_fun fun n ↦ by
    rw [PowerSeries.coeff_mk, div_mul_eq_mul_div]

end HurwitzPolyBernoulliPolyGenerating

/-! ### Section 2: $m$-Hurwitz-type poly-Bernoulli numbers -/

section MHurwitzPolyBernoulliField
variable {K : Type*} [Field K]

/-- The $m$-Hurwitz-type poly-Bernoulli number
$$\mathbb{B}_{n,m}^{(k)}(a) = \frac{(m + a)^k}{m!\, a^k} \sum_{i=0}^{n}
\genfrac{\{}{\}}{0pt}{}{n + m}{i + m}_m \frac{(-1)^{n - i} (i + m)!}{(i + m + a)^k} \in K$$
of integer weight $k \in \mathbb{Z}$ and indices $n, m \in \mathbb{N}$ at parameter $a \in K$. -/
def mHurwitzPolyBernoulli (k : ℤ) (n m : ℕ) (a : K) : K :=
  (((m : K) + a) ^ k / ((m.factorial : K) * a ^ k)) * ∑ i ∈ Finset.range (n + 1),
    (Nat.rStirlingSecond m (n + m) (i + m) : K) *
      ((-1 : K) ^ (n - i) * ((i + m).factorial : K) / ((i + m : K) + a) ^ k)

/-- Definitional unfolding of `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli`. -/
theorem mHurwitzPolyBernoulli_def (k : ℤ) (n m : ℕ) (a : K) :
    mHurwitzPolyBernoulli k n m a =
      (((m : K) + a) ^ k / ((m.factorial : K) * a ^ k)) * ∑ i ∈ Finset.range (n + 1),
        (Nat.rStirlingSecond m (n + m) (i + m) : K) *
          ((-1 : K) ^ (n - i) * ((i + m).factorial : K) / ((i + m : K) + a) ^ k) := rfl

/-- At $m = 0$ and $a \ne 0$, $\mathbb{B}_{n,0}^{(k)}(a) = \mathcal{HB}_n^{(k)}(a)$. -/
theorem mHurwitzPolyBernoulli_zero_right (k : ℤ) (n : ℕ) {a : K} (ha : a ≠ 0) :
    mHurwitzPolyBernoulli k n 0 a = hurwitzPolyBernoulli k n a := by
  rw [mHurwitzPolyBernoulli_def, hurwitzPolyBernoulli_eq_sum_sub]
  simp only [Nat.cast_zero, zero_add, add_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
    div_self (zpow_ne_zero k ha), Nat.rStirlingSecond_zero_left]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma eq_of_sum_zsmul_descPochhammer_eq_local :
    ∀ (N : ℕ) (a b : ℕ → ℤ),
      ∑ j ∈ Finset.range N, a j • descPochhammer ℤ j =
        ∑ j ∈ Finset.range N, b j • descPochhammer ℤ j → ∀ k < N, a k = b k
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | N + 1, a, b, h, k, hk => by
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, coeff_descPochhammer, Nat.signedStirlingFirst_self,
      smul_eq_mul, Int.cast_id, mul_one] at hcoeff
    have hlow (c : ℕ → ℤ) : ∑ j ∈ Finset.range N, c j * Nat.signedStirlingFirst j N = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.1 hj), mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_zsmul_descPochhammer_eq_local N a b (add_right_cancel h) k hlt
    · exact hcoeff

private lemma descPochhammer_int_add_eq_mul_comp_sub_local (m l : ℕ) :
    descPochhammer ℤ (l + m) =
      descPochhammer ℤ m * (descPochhammer ℤ l).comp (Polynomial.X - (m : ℤ[X])) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_add, descPochhammer_succ_right, ih, descPochhammer_succ_right,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.natCast_comp]
    push_cast; ring

private lemma rahmani_pochhammer_expansion_local (m n : ℕ) :
    ∑ j ∈ Finset.range (n + m + 1),
        (∑ i ∈ Finset.range (m + 1),
          Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) j : ℤ)) •
            descPochhammer ℤ j =
      ∑ j ∈ Finset.range (n + m + 1),
        (if j < m then (0 : ℤ) else (Nat.rStirlingSecond m (n + m) j : ℤ)) •
          descPochhammer ℤ j := by
  have hlhs : ∑ j ∈ Finset.range (n + m + 1),
        (∑ i ∈ Finset.range (m + 1),
          Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) j : ℤ)) •
            descPochhammer ℤ j =
      (Polynomial.X : ℤ[X]) ^ n * descPochhammer ℤ m := by
    calc
      ∑ j ∈ Finset.range (n + m + 1),
          (∑ i ∈ Finset.range (m + 1),
            Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) j : ℤ)) •
              descPochhammer ℤ j
          = ∑ i ∈ Finset.range (m + 1), Nat.signedStirlingFirst m i •
              ∑ j ∈ Finset.range (n + m + 1),
                (Nat.stirlingSecond (n + i) j : ℤ) • descPochhammer ℤ j := by
            simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm
      _ = ∑ i ∈ Finset.range (m + 1),
            Nat.signedStirlingFirst m i • (Polynomial.X : ℤ[X]) ^ (n + i) := by
            refine Finset.sum_congr rfl fun i hi ↦ congrArg (Nat.signedStirlingFirst m i • ·) ?_
            rw [X_pow_eq_sum_stirlingSecond_descPochhammer ℤ (n + i)]
            refine (Finset.sum_subset
              (Finset.range_mono (by have := Finset.mem_range.1 hi; omega)) fun j _ hj ↦ ?_).symm
            simp [Nat.stirlingSecond_eq_zero_of_lt
              (by simp only [Finset.mem_range, not_lt] at hj; omega : n + i < j)]
      _ = (Polynomial.X : ℤ[X]) ^ n * descPochhammer ℤ m := by
            rw [descPochhammer_eq_sum_signedStirlingFirst ℤ m, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, mul_smul_comm]
  have hX : (Polynomial.X : ℤ[X]) ^ n = ∑ l ∈ Finset.range (n + 1),
      (Nat.rStirlingSecond m (n + m) (l + m) : ℤ) •
        (descPochhammer ℤ l).comp (Polynomial.X - (m : ℤ[X])) := by
    have hp := add_pow_eq_sum_weightedStirlingSecond n (m : ℤ[X]) (Polynomial.X - (m : ℤ[X]))
    rw [add_sub_cancel] at hp
    refine hp.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    have hw : weightedStirlingSecond n l (m : ℤ[X]) =
        ((Nat.rStirlingSecond m (n + m) (l + m) : ℤ) : ℤ[X]) := by
      simpa using weightedStirlingSecond_natCast_eq_rStirlingSecond (R := ℤ[X]) n l m
    have hcomp : (descPochhammer ℤ[X] l).eval (Polynomial.X - (m : ℤ[X])) =
        (descPochhammer ℤ l).comp (Polynomial.X - (m : ℤ[X])) := by
      rw [← descPochhammer_map (Polynomial.C (R := ℤ)), Polynomial.eval_map]; rfl
    rw [hw, hcomp, zsmul_eq_mul]
  refine hlhs.trans ?_
  rw [hX, Finset.sum_mul, Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_mul_assoc, mul_comm _ (descPochhammer ℤ m),
      ← descPochhammer_int_add_eq_mul_comp_sub_local]]
  symm
  rw [show n + m + 1 = m + (n + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range.1 hj], zero_add]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [ite_eq_right (by omega), add_comm m l]

private lemma sum_signedStirlingFirst_mul_stirlingSecond_of_lt_local {n m j : ℕ} (hj : j < m) :
    ∑ i ∈ Finset.range (m + 1),
      Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) j : ℤ) = 0 := by
  simpa [hj] using eq_of_sum_zsmul_descPochhammer_eq_local (n + m + 1) _ _
    (rahmani_pochhammer_expansion_local m n) j (by omega)

private lemma sum_signedStirlingFirst_mul_stirlingSecond_add_local (m n l : ℕ) :
    ∑ i ∈ Finset.range (m + 1),
        Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) (l + m) : ℤ) =
      (Nat.rStirlingSecond m (n + m) (l + m) : ℤ) := by
  rcases le_or_gt l n with hln | hnl
  · simpa [show ¬ l + m < m by omega] using eq_of_sum_zsmul_descPochhammer_eq_local (n + m + 1) _ _
      (rahmani_pochhammer_expansion_local m n) (l + m) (by omega)
  · rw [Nat.rStirlingSecond_eq_zero_of_lt (by omega : n + m < l + m), Nat.cast_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt
        (by have := Finset.mem_range.1 hi; omega : n + i < l + m)]

/-- Signed Stirling-first representation
$\mathbb{B}_{n,m}^{(k)}(a) = \frac{(m + a)^k}{m!\, a^k} \sum_{i=0}^{m} (-1)^{m - i} s(m, i)\,
\mathcal{HB}_{n + i}^{(k)}(a)$. -/
theorem mHurwitzPolyBernoulli_eq_sum_signedStirlingFirst (k : ℤ) (n m : ℕ) (a : K) :
    mHurwitzPolyBernoulli k n m a =
      (((m : K) + a) ^ k / ((m.factorial : K) * a ^ k)) * ∑ i ∈ Finset.range (m + 1),
        (-1 : K) ^ (m - i) * (Nat.signedStirlingFirst m i : K) *
          hurwitzPolyBernoulli k (n + i) a := by
  rw [mHurwitzPolyBernoulli_def]; congr 1; symm
  have hext : ∀ i ∈ Finset.range (m + 1), hurwitzPolyBernoulli k (n + i) a =
      ∑ j ∈ Finset.range (n + m + 1), (-1 : K) ^ (n + i + j) * (j.factorial : K) *
        (Nat.stirlingSecond (n + i) j : K) / ((j : K) + a) ^ k := fun i hi ↦ by
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hurwitzPolyBernoulli_def]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hni ↦ ?_
    have hlt : n + i < j := by simp only [Finset.mem_range, not_lt] at hni; omega
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
  have hswap : (∑ i ∈ Finset.range (m + 1), (-1 : K) ^ (m - i) * (Nat.signedStirlingFirst m i : K) *
        hurwitzPolyBernoulli k (n + i) a) =
      ∑ j ∈ Finset.range (n + m + 1),
        ((∑ i ∈ Finset.range (m + 1),
            Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) j : ℤ) : ℤ) : K) *
          ((-1 : K) ^ (m + n + j) * (j.factorial : K) / ((j : K) + a) ^ k) := by
    calc
      _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + m + 1),
            (-1 : K) ^ (m - i) * (Nat.signedStirlingFirst m i : K) *
              ((-1 : K) ^ (n + i + j) * (j.factorial : K) *
                (Nat.stirlingSecond (n + i) j : K) / ((j : K) + a) ^ k) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hext i hi, Finset.mul_sum]
      _ = ∑ j ∈ Finset.range (n + m + 1), ∑ i ∈ Finset.range (m + 1),
            ((Nat.signedStirlingFirst m i : K) * (Nat.stirlingSecond (n + i) j : K)) *
              ((-1 : K) ^ (m + n + j) * (j.factorial : K) / ((j : K) + a) ^ k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : (-1 : K) ^ (m - i) * (-1 : K) ^ (n + i + j) = (-1 : K) ^ (m + n + j) := by
          rw [← pow_add, show m - i + (n + i + j) = m + n + j by omega]
        rw [show (-1 : K) ^ (m - i) * (Nat.signedStirlingFirst m i : K) *
            ((-1 : K) ^ (n + i + j) * (j.factorial : K) *
              (Nat.stirlingSecond (n + i) j : K) / ((j : K) + a) ^ k) =
          ((Nat.signedStirlingFirst m i : K) * (Nat.stirlingSecond (n + i) j : K)) *
            (((-1 : K) ^ (m - i) * (-1 : K) ^ (n + i + j)) * (j.factorial : K) /
              ((j : K) + a) ^ k) by ring, hpow]
      _ = _ := Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, Int.cast_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  rw [hswap, show n + m + 1 = m + (n + 1) by omega, Finset.sum_range_add]
  have hlow : (∑ j ∈ Finset.range m, ((∑ i ∈ Finset.range (m + 1),
        Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) j : ℤ) : ℤ) : K) *
      ((-1 : K) ^ (m + n + j) * (j.factorial : K) / ((j : K) + a) ^ k)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [sum_signedStirlingFirst_mul_stirlingSecond_of_lt_local (Finset.mem_range.mp hj),
        Int.cast_zero, zero_mul]
  rw [hlow, zero_add]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hsign : (-1 : K) ^ (m + n + (m + l)) = (-1 : K) ^ (n - l) := by
    rw [show m + n + (m + l) = (n - l) + 2 * (m + l) by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, mul_one]
  rw [Nat.add_comm m l, sum_signedStirlingFirst_mul_stirlingSecond_add_local m n l,
    Int.cast_natCast, show m + n + (l + m) = m + n + (m + l) by omega, hsign, Nat.cast_add]

end MHurwitzPolyBernoulliField

/-- Field homomorphisms preserve `Papers.arxiv_2310_02762.mHurwitzPolyBernoulli`. -/
theorem map_mHurwitzPolyBernoulli {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (k : ℤ) (n m : ℕ) (a : K) :
    f (mHurwitzPolyBernoulli k n m a) =
      mHurwitzPolyBernoulli k n m (f a) := by
  simp only [mHurwitzPolyBernoulli_def, map_sum, map_div₀, map_mul, map_pow, map_zpow₀,
    map_neg, map_one, map_add, map_natCast]

section MHurwitzPolyBernoulliCharZero
variable {K : Type*} [Field K] [CharZero K]

/-- At $n = 0$ with $m + a \ne 0$, $\mathbb{B}_{0,m}^{(k)}(a) = 1 / a^k$. -/
theorem mHurwitzPolyBernoulli_zero_left (k : ℤ) (m : ℕ) {a : K} (hma : (m : K) + a ≠ 0) :
    mHurwitzPolyBernoulli k 0 m a = 1 / a ^ k := by
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hmaz : ((m : K) + a) ^ k ≠ 0 := zpow_ne_zero k hma
  rw [mHurwitzPolyBernoulli_def, Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_add, Nat.rStirlingSecond_self_self m, Nat.cast_one, one_mul,
    Nat.sub_zero, pow_zero]
  field_simp [hmf, hmaz]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R] {g : R⟦X⟧}
    (hg : PowerSeries.constantCoeff g = 0) :
    ∀ (r j : ℕ), j < r → PowerSeries.coeff j (g ^ r) = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | r + 1, j, hj => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpj : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with hp0 | hp0
    · rw [hp0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, zero_mul]
    · rw [coeff_pow_eq_zero_of_constantCoeff_zero hg r p.2 (by omega), mul_zero]

private lemma coeff_mul_eq_zero_of_lt_add {R : Type*} [Semiring R] {f g : R⟦X⟧} {a b : ℕ}
    (hf : ∀ i < a, PowerSeries.coeff i f = 0) (hg : ∀ j < b, PowerSeries.coeff j g = 0) :
    ∀ k < a + b, PowerSeries.coeff k (f * g) = 0 := fun k hk ↦ by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
  rcases lt_or_ge p.1 a with hpa | hpa
  · rw [hf p.1 hpa, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

private lemma coeff_iterate_expMulDerivOp_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R] :
    ∀ (m d : ℕ) {f : R⟦X⟧}, (∀ j < d + m, PowerSeries.coeff j f = 0) →
      ∀ j < d, PowerSeries.coeff j ((PowerSeries.expMulDerivOp R)^[m] f) = 0
  | 0, d, f, hf, j, hj => hf j (by omega)
  | m + 1, d, f, hf, j, hj => by
    rw [Function.iterate_succ_apply]
    refine coeff_iterate_expMulDerivOp_eq_zero m d (fun i hi ↦ ?_) j hj
    rw [PowerSeries.expMulDerivOp_apply]
    exact coeff_mul_eq_zero_of_lt_add (a := 0) (b := d + m) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      (fun l hl ↦ by rw [PowerSeries.coeff_derivative, hf (l + 1) (by omega), zero_mul]) i
      (by omega)

private lemma coeff_rescale_neg_nat_exp_mul_one_sub_exp_neg_pow (m i n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.rescale (-(m : K)) (PowerSeries.exp K) *
          (1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) ^ i) =
      (-1 : K) ^ (n + i) * (i.factorial : K) * (Nat.rStirlingSecond m (n + m) (i + m) : K) /
        (n.factorial : K) := by
  have hres : PowerSeries.rescale (-(m : K)) (PowerSeries.exp K) =
      PowerSeries.rescale (-1 : K) (PowerSeries.rescale (m : K) (PowerSeries.exp K)) := by
    ext l; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
      show (-(m : K)) ^ l = (-1 : K) ^ l * (m : K) ^ l by rw [neg_eq_neg_one_mul, mul_pow],
      mul_assoc]
  have hcoeff_mul :
      PowerSeries.coeff n
          (PowerSeries.rescale (m : K) (PowerSeries.exp K) *
            PowerSeries.stirlingSecondPow K i) =
        (1 / (n.factorial : K)) * weightedStirlingSecond n i (m : K) := by
    rw [mul_comm (PowerSeries.rescale (m : K) (PowerSeries.exp K)), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun l k ↦ PowerSeries.coeff l (PowerSeries.stirlingSecondPow K i) *
          PowerSeries.coeff k (PowerSeries.rescale (m : K) (PowerSeries.exp K))) n,
      weightedStirlingSecond_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
    have hch : (n.choose l : K) * (l.factorial : K) * ((n - l).factorial : K) =
        (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
    have hl0 : (l.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hnl0 : ((n - l).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
    have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [PowerSeries.coeff_stirlingSecondPow, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      map_div₀, map_div₀, map_one, map_natCast, map_natCast, map_natCast]
    field_simp [hl0, hnl0, hn0]
    linear_combination (Nat.stirlingSecond l i : K) * (m : K) ^ (n - l) * hch.symm
  rw [one_sub_exp_neg_pow_eq, hres, mul_left_comm _ (PowerSeries.C ((-1 : K) ^ i)), ← map_mul,
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, mul_smul_comm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_smul, hcoeff_mul,
    smul_eq_mul, weightedStirlingSecond_natCast_eq_rStirlingSecond,
    show (-1 : K) ^ i * ((-1 : K) ^ n *
        ((i.factorial : K) * (1 / (n.factorial : K) * (Nat.rStirlingSecond m (n + m) (i + m) : K))))
      = ((-1 : K) ^ n * (-1 : K) ^ i) * (i.factorial : K) *
          (Nat.rStirlingSecond m (n + m) (i + m) : K) / (n.factorial : K) by ring, ← pow_add]

/-- Formal Rodrigues-type exponential generating series identity
$\frac{1}{m!} e^{-m X} (1 + \frac{m}{a})^k (e^X \frac{\mathrm{d}}{\mathrm{d}X})^m
[(1 - e^{-X})^m \Phi(1 - e^{-X}, k, m + a)] =
\sum_{n=0}^{\infty} \mathbb{B}_{n,m}^{(k)}(a) \frac{X^n}{n!}$ in $K\llbracket X \rrbracket$ over
any characteristic-zero field $K$ with $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulliSeries_eq (k : ℤ) (m : ℕ) {a : K}
    (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    (1 / (m.factorial : K)) •
        (PowerSeries.rescale (-(m : K)) (PowerSeries.exp K) *
          PowerSeries.C ((1 + (m : K) / a) ^ k) *
          ((PowerSeries.expMulDerivOp K)^[m]
            ((1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) ^ m *
              (PowerSeries.hurwitzLerchSeries K k ((m : K) + a)).subst
                (1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K))))) =
      PowerSeries.mk fun n ↦ mHurwitzPolyBernoulli k n m a / (n.factorial : K) := by
  have ha0 : a ≠ 0 := by simpa using ha 0
  set U : K⟦X⟧ := 1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)
  have hU0 : PowerSeries.constantCoeff U = 0 := constantCoeff_one_sub_exp_neg_field
  have hlin : ∀ (r : ℕ) (s : Finset ℕ) (g : ℕ → K⟦X⟧),
      (PowerSeries.expMulDerivOp K)^[r] (∑ i ∈ s, g i) =
        ∑ i ∈ s, (PowerSeries.expMulDerivOp K)^[r] (g i) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ihr => intro s g; rw [Function.iterate_succ_apply, map_sum, ihr]; rfl
  have hsmul_iter : ∀ (r : ℕ) (c : K) (g : K⟦X⟧),
      (PowerSeries.expMulDerivOp K)^[r] (c • g) = c • (PowerSeries.expMulDerivOp K)^[r] g :=
    fun r ↦ by
      induction r with
      | zero => simp
      | succ r ihr => intro c g; rw [Function.iterate_succ_apply, map_smul, ihr,
          Function.iterate_succ_apply]
  ext n
  let S_N : K⟦X⟧ := ∑ i ∈ Finset.range (n + 1), (1 / ((i : K) + ((m : K) + a)) ^ k) • U ^ i
  have hdiff_S : ∀ l < n + 1, PowerSeries.coeff l
      ((PowerSeries.hurwitzLerchSeries K k ((m : K) + a)).subst U - S_N) = 0 := fun l hl ↦ by
    rw [map_sub, PowerSeries.coeff_subst_eq_sum_range _ hU0 l, map_sum, sub_eq_zero]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hl)) fun i _ hil ↦ ?_).trans
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [PowerSeries.coeff_hurwitzLerchSeries, PowerSeries.coeff_smul])
    rw [coeff_pow_eq_zero_of_constantCoeff_zero hU0 i l
      (by simp only [Finset.mem_range, not_lt] at hil; omega), smul_zero]
  have hdiff_G : ∀ j < (n + 1) + m, PowerSeries.coeff j
      (U ^ m * (PowerSeries.hurwitzLerchSeries K k ((m : K) + a)).subst U - U ^ m * S_N) = 0 :=
    fun j hj ↦ by
      rw [← mul_sub]
      exact coeff_mul_eq_zero_of_lt_add (coeff_pow_eq_zero_of_constantCoeff_zero hU0 m) hdiff_S j
        (by omega)
  have hdiff_iter : ∀ j < n + 1, PowerSeries.coeff j
      ((PowerSeries.expMulDerivOp K)^[m]
          (U ^ m * (PowerSeries.hurwitzLerchSeries K k ((m : K) + a)).subst U) -
        (PowerSeries.expMulDerivOp K)^[m] (U ^ m * S_N)) = 0 := by
    have hsub_op : ∀ (r : ℕ) (x y : K⟦X⟧),
        (PowerSeries.expMulDerivOp K)^[r] x - (PowerSeries.expMulDerivOp K)^[r] y =
          (PowerSeries.expMulDerivOp K)^[r] (x - y) := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ihr => intro x y; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          ihr, ← map_sub, Function.iterate_succ_apply]
    rw [hsub_op]; exact coeff_iterate_expMulDerivOp_eq_zero m (n + 1) hdiff_G
  set M_pre : K⟦X⟧ := PowerSeries.rescale (-(m : K)) (PowerSeries.exp K) *
    PowerSeries.C ((1 + (m : K) / a) ^ k)
  have htrunc : PowerSeries.coeff n (M_pre * (PowerSeries.expMulDerivOp K)^[m]
        (U ^ m * (PowerSeries.hurwitzLerchSeries K k ((m : K) + a)).subst U)) =
      PowerSeries.coeff n (M_pre * (PowerSeries.expMulDerivOp K)^[m] (U ^ m * S_N)) := by
    rw [← sub_eq_zero, ← map_sub, ← mul_sub]
    exact coeff_mul_eq_zero_of_lt_add (a := 0) (b := n + 1) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      hdiff_iter n (by omega)
  have hUS : U ^ m * S_N =
      ∑ i ∈ Finset.range (n + 1), (1 / ((i : K) + ((m : K) + a)) ^ k) • U ^ (m + i) := by
    dsimp only [S_N]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, ← pow_add]
  have hbase : (1 + (m : K) / a) ^ k = ((m : K) + a) ^ k / a ^ k := by
    rw [one_add_div ha0, add_comm a (m : K), div_zpow]
  rw [PowerSeries.coeff_smul, smul_eq_mul, htrunc, hUS, hlin, Finset.mul_sum, map_sum,
    PowerSeries.coeff_mk, mHurwitzPolyBernoulli_def, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hch_fac : ((m.factorial : K) * ((m + i).choose i : K)) * (i.factorial : K) =
      ((i + m).factorial : K) := by
    have hnat : (m + i).choose i * i.factorial * m.factorial = (i + m).factorial := by
      simpa [Nat.add_comm m i] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left i m)
    linear_combination (by exact_mod_cast hnat :
      ((m + i).choose i : K) * (i.factorial : K) * (m.factorial : K) = ((i + m).factorial : K))
  rw [hsmul_iter, PowerSeries.iterate_expMulDerivOp_one_sub_exp_neg_pow m i, smul_smul]
  dsimp only [M_pre, U]
  rw [mul_smul_comm, PowerSeries.coeff_smul, smul_eq_mul, mul_right_comm _ (PowerSeries.C _),
    mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul,
    coeff_rescale_neg_nat_exp_mul_one_sub_exp_neg_pow m i n, neg_one_pow_add_eq_sub hin, hbase,
    Nat.cast_mul, ← add_assoc (i : K) (m : K) a, ← Nat.cast_add]
  have hrat : 1 / (m.factorial : K) * (1 / (((i + m : ℕ) : K) + a) ^ k *
        ((m.factorial : K) * ((m + i).choose i : K)) * (((m : K) + a) ^ k / a ^ k *
          ((-1 : K) ^ (n - i) * (i.factorial : K) *
            (Nat.rStirlingSecond m (n + m) (i + m) : K) / (n.factorial : K)))) =
      (((m : K) + a) ^ k / ((m.factorial : K) * a ^ k)) *
        ((Nat.rStirlingSecond m (n + m) (i + m) : K) * ((-1 : K) ^ (n - i) *
          (((m.factorial : K) * ((m + i).choose i : K)) * (i.factorial : K)) /
            (((i + m : ℕ) : K) + a) ^ k)) / (n.factorial : K) := by field_simp [hmf]
  rw [hrat, hch_fac, Nat.cast_add]

/-- Three-term recurrence relation $\mathbb{B}_{n+1,m}^{(k)}(a) =
\frac{(m + 1)(m + a)^k}{(m + a + 1)^k} \mathbb{B}_{n,m+1}^{(k)}(a) - m\, \mathbb{B}_{n,m}^{(k)}(a)$
over any characteristic-zero field $K$ when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulli_succ_left (k : ℤ) (n m : ℕ) {a : K}
    (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulli k (n + 1) m a =
      ((m + 1 : K) * ((m : K) + a) ^ k / ((m : K) + a + 1) ^ k) *
        mHurwitzPolyBernoulli k n (m + 1) a -
      (m : K) * mHurwitzPolyBernoulli k n m a := by
  have hm1 : (m + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hma1 : ((m : K) + a + 1) ^ k ≠ 0 := by
    refine zpow_ne_zero k fun h0 ↦ ?_
    have h := ha (m + 1); push_cast at h; exact h (by linear_combination h0)
  rw [mHurwitzPolyBernoulli_eq_sum_signedStirlingFirst k (n + 1) m a,
    mHurwitzPolyBernoulli_eq_sum_signedStirlingFirst k n (m + 1) a,
    mHurwitzPolyBernoulli_eq_sum_signedStirlingFirst k n m a,
    Finset.sum_range_succ' _ (m + 1), Nat.signedStirlingFirst_succ_zero, Int.cast_zero,
    mul_zero, zero_mul, add_zero]
  have hsplit : (∑ i ∈ Finset.range (m + 1),
        (-1 : K) ^ (m + 1 - (i + 1)) * (Nat.signedStirlingFirst (m + 1) (i + 1) : K) *
          hurwitzPolyBernoulli k (n + (i + 1)) a) =
      (∑ i ∈ Finset.range (m + 1), (-1 : K) ^ (m - i) * (Nat.signedStirlingFirst m i : K) *
          hurwitzPolyBernoulli k (n + 1 + i) a) +
        (m : K) * ∑ j ∈ Finset.range (m + 1), (-1 : K) ^ (m - j) *
          (Nat.signedStirlingFirst m j : K) * hurwitzPolyBernoulli k (n + j) a := by
    have hterm : (∑ i ∈ Finset.range (m + 1),
          (-1 : K) ^ (m + 1 - (i + 1)) * (Nat.signedStirlingFirst (m + 1) (i + 1) : K) *
            hurwitzPolyBernoulli k (n + (i + 1)) a) =
        (∑ i ∈ Finset.range (m + 1), (-1 : K) ^ (m - i) * (Nat.signedStirlingFirst m i : K) *
            hurwitzPolyBernoulli k (n + 1 + i) a) -
          (m : K) * ∑ i ∈ Finset.range (m + 1), (-1 : K) ^ (m - i) *
            (Nat.signedStirlingFirst m (i + 1) : K) * hurwitzPolyBernoulli k (n + (i + 1)) a := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.signedStirlingFirst_succ_succ, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast, show n + (i + 1) = n + 1 + i by omega]; ring
    have hshift : (m : K) * (∑ i ∈ Finset.range (m + 1), (-1 : K) ^ (m - i) *
          (Nat.signedStirlingFirst m (i + 1) : K) * hurwitzPolyBernoulli k (n + (i + 1)) a) =
        -((m : K) * ∑ j ∈ Finset.range (m + 1), (-1 : K) ^ (m - j) *
          (Nat.signedStirlingFirst m j : K) * hurwitzPolyBernoulli k (n + j) a) := by
      rcases m with _ | m'
      · simp [Nat.signedStirlingFirst_zero_succ]
      · rw [Finset.sum_range_succ _ (m' + 1),
          Nat.signedStirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (m' + 1)), Int.cast_zero,
          mul_zero, zero_mul, add_zero, Finset.sum_range_succ' _ (m' + 1),
          Nat.signedStirlingFirst_succ_zero, Int.cast_zero, mul_zero, zero_mul, add_zero,
          ← mul_neg]
        congr 1; rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have him : i < m' + 1 := Finset.mem_range.mp hi
        rw [show m' + 1 - i = (m' + 1 - (i + 1)) + 1 by omega, pow_succ]; ring
    rw [hterm, hshift, sub_neg_eq_add]
  rw [hsplit, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    show (m : K) + 1 + a = (m : K) + a + 1 by ring]
  have hfac : ((m + 1 : K) * ((m : K) + a) ^ k / ((m : K) + a + 1) ^ k) *
      (((m : K) + a + 1) ^ k / (((m : K) + 1) * (m.factorial : K) * a ^ k)) =
      ((m : K) + a) ^ k / ((m.factorial : K) * a ^ k) := by field_simp [hm1, hma1]
  rw [← mul_assoc ((m + 1 : K) * ((m : K) + a) ^ k / ((m : K) + a + 1) ^ k), hfac]; ring

end MHurwitzPolyBernoulliCharZero

section AnalyticMHurwitzPolyBernoulli

private lemma hasFPowerSeriesOnBall_one_sub_exp_neg {R : ℝ} (hR : 0 < R) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ 1 - Complex.exp (-w))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ PowerSeries.coeff n (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))))
      0 (ENNReal.ofReal R) := by
  obtain ⟨hd, ht⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR).mp
      (hasFPowerSeriesOnBall_exp_mul (-1 : ℂ) hR)
  have hneg : (fun w : ℂ ↦ Complex.exp (-1 * w)) = fun w : ℂ ↦ Complex.exp (-w) := by ext w; simp
  rw [hneg] at hd ht
  rw [hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR]
  have hrew : (fun w : ℂ ↦ 1 - Complex.exp (-w)) =
      (fun _ : ℂ ↦ (1 : ℂ)) + (fun _ : ℂ ↦ (-1 : ℂ)) * fun w : ℂ ↦ Complex.exp (-w) := by
    ext w; simp [sub_eq_add_neg]
  refine ⟨(differentiableOn_const 1).sub hd, ?_⟩
  rw [hrew, TauCeti.taylorSeries_add analyticAt_const
    (analyticAt_const.mul (hd.analyticAt (Metric.ball_mem_nhds 0 hR))),
    TauCeti.taylorSeries_mul analyticAt_const (hd.analyticAt (Metric.ball_mem_nhds 0 hR)),
    TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, ht, map_one, map_neg, map_one]; ring

private lemma hasFPowerSeriesOnBall_pow_ofScalars {f : ℂ → ℂ} {P : ℂ⟦X⟧} {R : ℝ} (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n P)) 0 (ENNReal.ofReal R))
    (m : ℕ) :
    HasFPowerSeriesOnBall (fun w ↦ f w ^ m)
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n (P ^ m)))
      0 (ENNReal.ofReal R) := by
  induction m with
  | zero =>
    rw [hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hR]
    exact ⟨differentiableOn_const 1, by simp⟩
  | succ m ih => simpa only [pow_succ] using hasFPowerSeriesOnBall_mul_ofScalars hR ih hf

/-- Complex analytic Rodrigues-type exponential generating series: for $k \in \mathbb{Z}$,
$m \in \mathbb{N}$, $a \notin \{0, -1, -2, \dots\}$, and $\|z\| < \log 2$,
$\sum_{n=0}^{\infty} \mathbb{B}_{n,m}^{(k)}(a) \frac{z^n}{n!} =
\frac{1}{m!} e^{-m z} (1 + \frac{m}{a})^k (e^z \frac{\mathrm{d}}{\mathrm{d}z})^m
[(1 - e^{-z})^m \Phi(1 - e^{-z}, k, m + a)]$. -/
theorem hasSum_mHurwitzPolyBernoulli_div_factorial (k : ℤ) (m : ℕ) {a : ℂ}
    (ha : ∀ j : ℕ, (j : ℂ) + a ≠ 0) {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ mHurwitzPolyBernoulli k n m a * z ^ n / (n.factorial : ℂ))
      ((1 / (m.factorial : ℂ)) * Complex.exp (-(m : ℂ) * z) * (1 + (m : ℂ) / a) ^ k *
        (((fun f w ↦ Complex.exp w * deriv f w)^[m])
          (fun w ↦ (1 - Complex.exp (-w)) ^ m *
            hurwitzLerchZeta (1 - Complex.exp (-w)) (k : ℂ) ((m : ℂ) + a)) z)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hma : ∀ n : ℕ, (n : ℂ) + ((m : ℂ) + a) ≠ 0 := fun n ↦ by
    simpa [Nat.cast_add, add_assoc] using ha (n + m)
  have hf_inner := hasFPowerSeriesOnBall_mul_ofScalars hlog2
    (hasFPowerSeriesOnBall_pow_ofScalars hlog2 (hasFPowerSeriesOnBall_one_sub_exp_neg hlog2) m)
    (hasFPowerSeriesOnBall_hurwitzLerchZeta_one_sub_exp_neg k hma)
  have hf_iter := hasFPowerSeriesOnBall_iterate_exp_mul_deriv hlog2 hf_inner m
  have hf_pre := hasFPowerSeriesOnBall_const_mul_ofScalars (1 / (m.factorial : ℂ)) hlog2
    (hasFPowerSeriesOnBall_mul_ofScalars hlog2 (hasFPowerSeriesOnBall_exp_mul (-(m : ℂ)) hlog2)
      (hasFPowerSeriesOnBall_const_mul_ofScalars ((1 + (m : ℂ) / a) ^ k) hlog2 hf_iter))
  have hseries_eq : PowerSeries.C (1 / (m.factorial : ℂ)) *
        (PowerSeries.rescale (-(m : ℂ)) (PowerSeries.exp ℂ) *
          (PowerSeries.C ((1 + (m : ℂ) / a) ^ k) * ((PowerSeries.expMulDerivOp ℂ)^[m]
            ((1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) ^ m *
              (PowerSeries.hurwitzLerchSeries ℂ k ((m : ℂ) + a)).subst
                (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)))))) =
      PowerSeries.mk fun n ↦ mHurwitzPolyBernoulli k n m a / (n.factorial : ℂ) := by
    rw [← mul_assoc (PowerSeries.rescale (-(m : ℂ)) (PowerSeries.exp ℂ)),
      ← PowerSeries.smul_eq_C_mul, mHurwitzPolyBernoulliSeries_eq k m ha]
  rw [hseries_eq] at hf_pre
  refine (hasSum_of_hasFPowerSeriesOnBall_ofScalars hf_pre hz).congr_fun
    (fun n ↦ by rw [PowerSeries.coeff_mk, div_mul_eq_mul_div]) |>.trans_eq ?_
  rw [← mul_assoc, ← mul_assoc]

end AnalyticMHurwitzPolyBernoulli

/-! ### Rahmani's Bernoulli-number algorithm ($k = 1, a = 1$) -/

/-- At $k = 1, n = 0, a = 1 \in \mathbb{Q}$, $\mathbb{B}_{0,m}^{(1)}(1) = 1$. -/
theorem mHurwitzPolyBernoulli_one_zero_one (m : ℕ) :
    mHurwitzPolyBernoulli 1 0 m (1 : ℚ) = 1 := by
  simpa using mHurwitzPolyBernoulli_zero_left 1 m (a := (1 : ℚ)) (by positivity)

/-- Rahmani's three-term recurrence at $k = 1, a = 1 \in \mathbb{Q}$:
$\mathbb{B}_{n+1,m}^{(1)}(1) = \frac{(m + 1)^2}{m + 2} \mathbb{B}_{n,m+1}^{(1)}(1) -
m\, \mathbb{B}_{n,m}^{(1)}(1)$. -/
theorem mHurwitzPolyBernoulli_one_succ_one (n m : ℕ) :
    mHurwitzPolyBernoulli 1 (n + 1) m (1 : ℚ) =
      ((m + 1 : ℚ) ^ 2 / (m + 2 : ℚ)) * mHurwitzPolyBernoulli 1 n (m + 1) (1 : ℚ) -
        (m : ℚ) * mHurwitzPolyBernoulli 1 n m (1 : ℚ) := by
  rw [mHurwitzPolyBernoulli_succ_left 1 n m (a := (1 : ℚ)) (fun j ↦ by positivity), zpow_one,
    zpow_one]; ring

/-- First column at $k = 1, m = 0, a = 1 \in \mathbb{Q}$: $\mathbb{B}_{n,0}^{(1)}(1) = B_n^+$
(`bernoulli' n`). -/
theorem mHurwitzPolyBernoulli_one_zero_m_one (n : ℕ) :
    mHurwitzPolyBernoulli 1 n 0 (1 : ℚ) = bernoulli' n :=
  (mHurwitzPolyBernoulli_zero_right 1 n one_ne_zero).trans (hurwitzPolyBernoulli_one_one n)

/-! ### $m$-Hurwitz-type poly-Bernoulli polynomial carrier -/

section MHurwitzPolyBernoulliPolynomials

/-- The $m$-Hurwitz-type poly-Bernoulli polynomial
$\mathbb{B}_{n,m}^{(k)}(X; a) = \sum_{i=0}^{n} (-1)^{n - i} \binom{n}{i}
\mathbb{B}_{i,m}^{(k)}(a) X^{n - i} \in K[X]$ over a field $K$. -/
noncomputable def mHurwitzPolyBernoulliPoly {K : Type*} [Field K] (k : ℤ) (n m : ℕ) (a : K) :
    K[X] :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C ((-1 : K) ^ (n - i) * (n.choose i : K) * mHurwitzPolyBernoulli k i m a) *
      Polynomial.X ^ (n - i)

/-- Definitional unfolding of `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly`. -/
theorem mHurwitzPolyBernoulliPoly_def {K : Type*} [Field K] (k : ℤ) (n m : ℕ) (a : K) :
    mHurwitzPolyBernoulliPoly k n m a = ∑ i ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : K) ^ (n - i) * (n.choose i : K) * mHurwitzPolyBernoulli k i m a) *
        Polynomial.X ^ (n - i) := rfl

@[simp] theorem map_mHurwitzPolyBernoulliPoly {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (k : ℤ) (n m : ℕ) (a : K) :
    (mHurwitzPolyBernoulliPoly k n m a).map f = mHurwitzPolyBernoulliPoly k n m (f a) := by
  simp [mHurwitzPolyBernoulliPoly_def, Polynomial.map_sum, map_mHurwitzPolyBernoulli f]

/-- At $m = 0$ and $a \ne 0$, the polynomial $\mathbb{B}_{n,0}^{(k)}(X; a)$ coincides with
$\mathcal{HB}_n^{(k)}(X; a)$. -/
theorem mHurwitzPolyBernoulliPoly_zero_m {K : Type*} [Field K] (k : ℤ) (n : ℕ) {a : K}
    (ha : a ≠ 0) : mHurwitzPolyBernoulliPoly k n 0 a = hurwitzPolyBernoulliPoly k n a := by
  rw [mHurwitzPolyBernoulliPoly_def, hurwitzPolyBernoulliPoly_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mHurwitzPolyBernoulli_zero_right k i ha]

/-- Evaluation $\mathbb{B}_{n,m}^{(k)}(x; a) \in K$ of
`Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly` at
$x \in K$. -/
noncomputable def mHurwitzPolyBernoulliEval {K : Type*} [Field K] (k : ℤ) (n m : ℕ) (x a : K) :
    K := (mHurwitzPolyBernoulliPoly k n m a).eval x

@[simp, grind =] theorem eval_mHurwitzPolyBernoulliPoly {K : Type*} [Field K] (k : ℤ) (n m : ℕ)
    (x a : K) : (mHurwitzPolyBernoulliPoly k n m a).eval x = mHurwitzPolyBernoulliEval k n m x a :=
  rfl

/-- Explicit binomial-sum formula $\mathbb{B}_{n,m}^{(k)}(x; a) =
\sum_{i=0}^{n} (-1)^{n - i} \binom{n}{i} \mathbb{B}_{i,m}^{(k)}(a) x^{n - i}$. -/
theorem mHurwitzPolyBernoulliEval_def {K : Type*} [Field K] (k : ℤ) (n m : ℕ) (x a : K) :
    mHurwitzPolyBernoulliEval k n m x a = ∑ i ∈ Finset.range (n + 1),
      (-1 : K) ^ (n - i) * (n.choose i : K) * mHurwitzPolyBernoulli k i m a * x ^ (n - i) := by
  rw [mHurwitzPolyBernoulliEval, mHurwitzPolyBernoulliPoly_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow]

/-- At $x = 0$, $\mathbb{B}_{n,m}^{(k)}(0; a) = \mathbb{B}_{n,m}^{(k)}(a)$. -/
@[simp, grind =]
theorem mHurwitzPolyBernoulliEval_zero_var {K : Type*} [Field K] (k : ℤ) (n m : ℕ) (a : K) :
    mHurwitzPolyBernoulliEval k n m 0 a = mHurwitzPolyBernoulli k n m a := by
  rw [mHurwitzPolyBernoulliEval_def, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
    simp [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))]]
  simp

/-- At $n = 0$ with $m + a \ne 0$ over a characteristic-zero field $K$,
$\mathbb{B}_{0,m}^{(k)}(x; a) = 1 / a^k$. -/
theorem mHurwitzPolyBernoulliEval_zero_index {K : Type*} [Field K] [CharZero K] (k : ℤ) (m : ℕ)
    (x : K) {a : K} (hma : (m : K) + a ≠ 0) :
    mHurwitzPolyBernoulliEval k 0 m x a = 1 / a ^ k := by
  simp [mHurwitzPolyBernoulliEval_def, mHurwitzPolyBernoulli_zero_left k m hma]

/-- At $m = 0$ and $a \ne 0$, $\mathbb{B}_{n,0}^{(k)}(x; a) = \mathcal{HB}_n^{(k)}(x; a)$. -/
theorem mHurwitzPolyBernoulliEval_zero_m {K : Type*} [Field K] (k : ℤ) (n : ℕ) (x : K) {a : K}
    (ha : a ≠ 0) :
    mHurwitzPolyBernoulliEval k n 0 x a = hurwitzPolyBernoulliEval k n x a := by
  rw [← eval_mHurwitzPolyBernoulliPoly, mHurwitzPolyBernoulliPoly_zero_m k n ha,
    eval_hurwitzPolyBernoulliPoly]

end MHurwitzPolyBernoulliPolynomials

/-- Field homomorphisms preserve `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval`. -/
theorem map_mHurwitzPolyBernoulliEval {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (k : ℤ) (n m : ℕ) (x a : K) :
    f (mHurwitzPolyBernoulliEval k n m x a) =
      mHurwitzPolyBernoulliEval k n m (f x) (f a) := by
  rw [← eval_mHurwitzPolyBernoulliPoly, ← Polynomial.eval_map_apply,
    map_mHurwitzPolyBernoulliPoly, eval_mHurwitzPolyBernoulliPoly]

end Papers.arxiv_2310_02762
