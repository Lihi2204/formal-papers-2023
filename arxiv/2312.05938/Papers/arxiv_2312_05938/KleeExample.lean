module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K Vishnu Namboothiri, Vinod Sivadasan, "A
   reciprocity theorem for the Cohen-Ramanujan sums and its application to Cohen-Ramanujan
   expansions in the second variable", arXiv:2312.05938, https://arxiv.org/abs/2312.05938.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05938.KleeSeries

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Example Disproofs and Repaired Klee–Jordan $CR$ / $CR'$ Expansions (`main.tex:322, 336-351`)

This module formalizes the errata refutations and sharp repairs in the concluding Example of
`arXiv:2312.05938` (`main.tex:315-351`):

1. `not_cohenRamanujanSum_eq_sum_xiPow_mul_moebius_div`: refutes the literal `main.tex:322`
   formula $c_k^{(s)}(n) = \sum_{d \mid k} \xi_d^{(s)}(n)\frac{\mu(d)}{d^s}$ at $k = 2, n = 1$
   for all $s \ge 1$ (repaired by `cohenRamanujanSum_eq_sum_moebius_div_xiPow`).
2. `not_kleeTotient_cr_series_literal`: refutes `\label{eq:klee-series}` (`main.tex:338`), where
   $J_{2s}(k) = \Phi_{2s}(k^{2s})$ was miswritten as $\Phi_{2s}(k^s)$, at $s = 2, n = 1$ where
   the series is genuinely absolutely convergent (`Summable`) with sum $\ge \frac{5}{4} > \zeta(4)$.
3. `not_kleeTotient_jordan_lhs_literal`: refutes the intermediate display at `main.tex:342`, where
   $\Phi_s(n)$ was rewritten as $J_s(n^s)$ instead of noting $\Phi_s(n^s) = J_s(n)$, at $n = 2$
   for every $s \ge 2$.
4. `not_kleeTotient_crPrime_literal`: refutes the literal $CR'$ expansion at `main.tex:346-347`
   (which combines $\Phi_{2s}(k^s)$, $\xi_{n^*}(k)$, and evaluation at $n$ instead of $n^s$) at
   $s = 2, n = 1$ where the series is genuinely absolutely convergent (`Summable`) with sum
   $\ge \frac{5}{4} > \zeta(4)$.
5. `jordanTotient_cr_series_repaired` and `jordanTotient_crPrime_series_repaired`: sharp repaired
   $CR$ and $CR'$ expansions for $f(n) = \frac{J_s(n)\zeta(2s)}{n^s} =
   \frac{\Phi_s(n^s)\zeta(2s)}{n^s}$ for every $s \ge 1$.

## Source correspondence (`main.tex`)

- Example (`main.tex:322`): `not_cohenRamanujanSum_eq_sum_xiPow_mul_moebius_div`.
- Example (`main.tex:338`): `not_kleeTotient_cr_series_literal`.
- Example (`main.tex:342`): `not_kleeTotient_jordan_lhs_literal`.
- Example (`main.tex:346-347`): `not_kleeTotient_crPrime_literal`.
- Example (`main.tex:336-348`, repaired): `jordanTotient_cr_series_repaired`,
  `jordanTotient_crPrime_series_repaired`.
-/

public section

namespace Papers.arxiv_2312_05938

open PaperLib
open scoped ArithmeticFunction.Moebius

/-! ### Disproofs of Literal Errata (`main.tex:322, 338, 342, 346-347`) -/

section LiteralDisproofs

/-- **Disproof of literal `main.tex:322`**: for every $s \ge 1$, the source formula
$\sum_{d \mid k} \xi_d^{(s)}(n) \frac{\mu(d)}{d^s}$ evaluates to $1$ at $(k, n) = (2, 1)$, whereas
$c_2^{(s)}(1) = -1$. -/
theorem not_cohenRamanujanSum_eq_sum_xiPow_mul_moebius_div {s : ℕ} (hs : 1 ≤ s) :
    Complex.cohenRamanujanSum s 2 (1 : ℤ) ≠
      ∑ d ∈ (2 : ℕ).divisors, xiPow s d 1 * ((μ d : ℂ) / ((d ^ s : ℕ) : ℂ)) := by
  have hL : Complex.cohenRamanujanSum s 2 (1 : ℤ) = -1 := by
    rw [Complex.cohenRamanujanSum_prime Nat.prime_two (1 : ℤ)]
    have hndvd : ¬ (((2 ^ s : ℕ) : ℤ) ∣ (1 : ℤ)) := by
      intro hdvd
      have hle : (2 ^ s : ℕ) ≤ 1 := by exact_mod_cast Int.le_of_dvd zero_lt_one hdvd
      have h2le : 2 ≤ 2 ^ s :=
        (by omega : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) hs)
      omega
    rw [ite_eq_right hndvd]
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  have hndvd2 : ¬ (2 ^ s ∣ 1) := by
    intro hdvd
    have hle : 2 ^ s ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
    have h2le : 2 ≤ 2 ^ s :=
      (by omega : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by omega) hs)
    omega
  have hR : ∑ d ∈ (2 : ℕ).divisors, xiPow s d 1 * ((μ d : ℂ) / ((d ^ s : ℕ) : ℂ)) = 1 := by
    rw [hdiv, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [xiPow_apply, hndvd2]
  rw [hL, hR]
  norm_num

private lemma kleeTotient_four_four : ArithmeticFunction.kleeTotient 4 4 = 4 := by
  have h := ArithmeticFunction.kleeTotient_eq_sum_moebius_int (s := 4) (n := 4)
    (by decide) (by decide)
  have hfilt : (4 : ℕ).divisors.filter (fun d ↦ d ^ 4 ∣ 4) = {1} := by decide
  rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one] at h
  simp only [one_pow, Nat.div_one, one_mul, Nat.cast_ofNat] at h
  exact_mod_cast h

private lemma jordanTotient_two_le_kleeTotient_four_sq (r : ℕ) :
    ArithmeticFunction.jordanTotient 2 r ≤ ArithmeticFunction.kleeTotient 4 (r ^ 2) := by
  rw [← ArithmeticFunction.kleeTotient_pow_eq_jordanTotient (by decide : 1 ≤ 2) r]
  simp only [ArithmeticFunction.kleeTotient_apply, OfNat.ofNat_ne_zero, ↓reduceIte]
  refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have hx' := hx.2
  rw [Nat.genGcd_eq_one_iff_prime (by decide : 1 ≤ 2)] at hx'
  rw [Nat.genGcd_eq_one_iff_prime (by decide : 1 ≤ 4)]
  intro p hp ⟨hpx, hpr⟩
  have hp2 : p ^ 2 ∣ p ^ 4 := pow_dvd_pow p (by decide)
  exact hx' p hp ⟨hp2.trans hpx, hp2.trans hpr⟩

private lemma telescoping_inv_sq_prod {N : ℕ} (hN : 2 ≤ N) :
    ∏ k ∈ Finset.Icc 2 N, (1 - 1 / (k : ℝ) ^ 2) = (N + 1 : ℝ) / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ N + 1), ih]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hN0, hN1]
    ring

private lemma jordanTotient_two_eq_mul_prod : ∀ r : ℕ, 1 ≤ r →
    (ArithmeticFunction.jordanTotient 2 r : ℝ) =
      (r : ℝ) ^ 2 * ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
  intro r
  induction r using Nat.strong_induction_on with | ind r ih =>
  intro hr
  rcases eq_or_lt_of_le hr with rfl | hr1
  · simp [ArithmeticFunction.jordanTotient_one]
  · set p := r.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpr : p ∣ r := Nat.minFac_dvd r
    set k := r.factorization p
    have hk : k ≠ 0 := by
      have hk1 := (hp.dvd_iff_one_le_factorization (by omega)).mp hpr
      omega
    set m := r / p ^ k
    have hpk_dvd : p ^ k ∣ r := Nat.ordProj_dvd r p
    have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp (by omega)).pow_left k
    have hr_eq : r = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
    have hpk_ge2 : 2 ≤ p ^ k := (hp.two_le).trans (Nat.le_self_pow hk p)
    have hm_lt : m < r := Nat.div_lt_self (by omega) (by omega)
    have hm_ih := ih m hm_lt hm_pos
    have hmult : ArithmeticFunction.jordanTotient 2 r =
        ArithmeticFunction.jordanTotient 2 (p ^ k) * ArithmeticFunction.jordanTotient 2 m := by
      conv_lhs => rw [hr_eq]
      exact (ArithmeticFunction.isMultiplicative_jordanTotient 2).map_mul_of_coprime hcop
    have hj_pk : (ArithmeticFunction.jordanTotient 2 (p ^ k) : ℝ) =
        (p ^ k : ℝ) ^ 2 * (1 - 1 / (p : ℝ) ^ 2) := by
      rw [ArithmeticFunction.jordanTotient_apply_prime_pow hp hk]
      have h1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hpow_mul : (p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ 2 = ((p ^ k : ℕ) : ℝ) ^ 2 := by
        push_cast
        rw [← pow_add, show 2 * (k - 1) + 2 = 2 * k by omega, ← pow_mul, mul_comm k 2]
      calc
        (p : ℝ) ^ (2 * (k - 1)) * ((p : ℝ) ^ 2 - 1)
          = ((p : ℝ) ^ (2 * (k - 1)) * (p : ℝ) ^ 2) * (1 - 1 / (p : ℝ) ^ 2) := by
            field_simp [hp0]
        _ = (p ^ k : ℝ) ^ 2 * (1 - 1 / (p : ℝ) ^ 2) := by rw [hpow_mul]; norm_cast
    have hpf_mul : r.primeFactors = (p ^ k).primeFactors ∪ m.primeFactors := by
      conv_lhs => rw [hr_eq]
      exact Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) (by omega)
    have hpf_pk : (p ^ k).primeFactors = {p} := Nat.primeFactors_prime_pow hk hp
    have hp_not_mem : p ∉ m.primeFactors := by
      intro hmem
      exact Nat.not_dvd_ordCompl hp (by omega) (Nat.dvd_of_mem_primeFactors hmem)
    have hpf : r.primeFactors = insert p m.primeFactors := by
      rw [hpf_mul, hpf_pk, Finset.singleton_union]
    rw [hmult, Nat.cast_mul, hj_pk, hm_ih, hpf, Finset.prod_insert hp_not_mem]
    conv_rhs => rw [hr_eq, Nat.cast_mul, Nat.cast_pow]
    ring

private lemma half_sq_lt_kleeTotient_four_sq {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ 2 / 2 < (ArithmeticFunction.kleeTotient 4 (r ^ 2) : ℝ) := by
  set N := max 2 r
  have hN2 : 2 ≤ N := le_max_left 2 r
  have hsub : r.primeFactors ⊆ Finset.Icc 2 N := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_Icc.mpr ⟨hp_pr.two_le, (Nat.le_of_dvd hr hp_dvd).trans (le_max_right 2 r)⟩
  have hfactor : ∀ q ∈ Finset.Icc 2 N, 0 < 1 - 1 / (q : ℝ) ^ 2 ∧ 1 - 1 / (q : ℝ) ^ 2 ≤ 1 := by
    intro q hq
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hqinv : 1 / (q : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq4
    have hqpos : 0 ≤ 1 / (q : ℝ) ^ 2 := by positivity
    exact ⟨by linarith, by linarith⟩
  have hsdiff_le : ∏ q ∈ Finset.Icc 2 N \ r.primeFactors, (1 - 1 / (q : ℝ) ^ 2) ≤ 1 :=
    Finset.prod_le_one₀ (fun q hq ↦ (hfactor q (Finset.mem_sdiff.mp hq).1).1.le)
      fun q hq ↦ (hfactor q (Finset.mem_sdiff.mp hq).1).2
  have hprod_pos : 0 < ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ) ^ 2) :=
    Finset.prod_pos fun p hp ↦ (hfactor p (hsub hp)).1
  have hprod_ge : (N + 1 : ℝ) / (2 * (N : ℝ)) ≤ ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    calc
      (N + 1 : ℝ) / (2 * (N : ℝ))
        = ∏ q ∈ Finset.Icc 2 N, (1 - 1 / (q : ℝ) ^ 2) := (telescoping_inv_sq_prod hN2).symm
      _ = (∏ q ∈ Finset.Icc 2 N \ r.primeFactors, (1 - 1 / (q : ℝ) ^ 2)) *
            ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := (Finset.prod_sdiff hsub).symm
      _ ≤ 1 * ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hsdiff_le hprod_pos.le
      _ = ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := one_mul _
  have hhalf_lt : (1 : ℝ) / 2 < (N + 1 : ℝ) / (2 * (N : ℝ)) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hrpos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  have hj_gt : (r : ℝ) ^ 2 / 2 < (ArithmeticFunction.jordanTotient 2 r : ℝ) := by
    rw [jordanTotient_two_eq_mul_prod r hr]
    calc
      (r : ℝ) ^ 2 / 2 = (r : ℝ) ^ 2 * (1 / 2) := by ring
      _ < (r : ℝ) ^ 2 * ((N + 1 : ℝ) / (2 * (N : ℝ))) := mul_lt_mul_of_pos_left hhalf_lt hrpos
      _ ≤ (r : ℝ) ^ 2 * ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_ge hrpos.le
  have hle_klee : (ArithmeticFunction.jordanTotient 2 r : ℝ) ≤
      (ArithmeticFunction.kleeTotient 4 (r ^ 2) : ℝ) := by
    exact_mod_cast jordanTotient_two_le_kleeTotient_four_sq r
  exact hj_gt.trans_le hle_klee

private lemma summable_inv_nat_succ_sq_klee :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : 1 < 2)
  exact (h.comp_injective Nat.succ_injective).congr fun m ↦ by simp

private lemma zeta_four_lt_five_fourths : (riemannZeta 4).re < 5 / 4 := by
  have hz : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := riemannZeta_four
  have hre : (riemannZeta 4).re = Real.pi ^ 4 / 90 := by
    rw [hz]
    norm_cast
  rw [hre]
  have hgt := Real.pi_gt_three
  have hlt := Real.pi_lt_d2
  have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
  have hpi4 : Real.pi ^ 4 < 3.15 ^ 4 := by nlinarith [sq_nonneg Real.pi]
  linarith

/-- **Disproof of literal `\label{eq:klee-series}` (`main.tex:338`)**: replacing $J_{2s}(k) =
\Phi_{2s}(k^{2s})$ by $\Phi_{2s}(k^s)$ is false at $s = 2, n = 1$, where the series converges
absolutely (`Summable`) with nonnegative terms whose first two terms sum to $\frac{5}{4} >
\frac{\pi^4}{90} = \zeta(4)$. -/
theorem not_kleeTotient_cr_series_literal :
    let term : ℕ → ℂ := fun k ↦ (μ (k + 1) : ℂ) /
      (ArithmeticFunction.kleeTotient (2 * 2) ((k + 1) ^ 2) : ℂ) *
      Complex.cohenRamanujanSum 2 (k + 1) (1 : ℤ)
    Summable (fun k : ℕ ↦ ‖term k‖) ∧
      ((ArithmeticFunction.kleeTotient 2 1 : ℂ) * riemannZeta ((2 * 2 : ℕ) : ℂ) / (1 : ℂ)) ≠
        ∑' k : ℕ, term k := by
  intro term
  have hL : ((ArithmeticFunction.kleeTotient 2 1 : ℂ) * riemannZeta ((2 * 2 : ℕ) : ℂ) / (1 : ℂ)) =
      riemannZeta 4 := by
    rw [ArithmeticFunction.kleeTotient_one_right (by decide : 1 ≤ 2)]
    norm_num
  have hterm_re : ∀ k : ℕ,
      term k = (((((μ (k + 1) * μ (k + 1) : ℤ) : ℝ) /
        (ArithmeticFunction.kleeTotient 4 ((k + 1) ^ 2) : ℝ)) : ℝ) : ℂ) := by
    intro k
    dsimp only [term]
    rw [Complex.cohenRamanujanSum_eq_int,
      Int.cohenRamanujanSum_one_right_arg (by decide : 1 ≤ 2) (k + 1)]
    norm_num
    ring
  have hnonneg : ∀ k : ℕ, 0 ≤ (term k).re := fun k ↦ by
    rw [hterm_re k, Complex.ofReal_re]
    have hsq : 0 ≤ ((μ (k + 1) * μ (k + 1) : ℤ) : ℝ) := by
      exact_mod_cast mul_self_nonneg (μ (k + 1))
    exact div_nonneg hsq (Nat.cast_nonneg _)
  have hnorm_summ : Summable (fun k : ℕ ↦ ‖term k‖) := by
    refine (summable_inv_nat_succ_sq_klee.mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [hterm_re k, Complex.norm_real, Real.norm_of_nonneg (by
      have hsq : 0 ≤ ((μ (k + 1) * μ (k + 1) : ℤ) : ℝ) := by
        exact_mod_cast mul_self_nonneg (μ (k + 1))
      exact div_nonneg hsq (Nat.cast_nonneg _))]
    have hmu1 : |(μ (k + 1) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hmusq : ((μ (k + 1) * μ (k + 1) : ℤ) : ℝ) ≤ 1 := by
      have : ((μ (k + 1) * μ (k + 1) : ℤ) : ℝ) = |(μ (k + 1) : ℝ)| ^ 2 := by
        push_cast; rw [sq_abs, sq]
      rw [this]
      nlinarith [abs_nonneg (μ (k + 1) : ℝ)]
    have hklee_gt := half_sq_lt_kleeTotient_four_sq (by omega : 1 ≤ k + 1)
    have hpos_den : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2 / 2) := by positivity
    calc
      ((μ (k + 1) * μ (k + 1) : ℤ) : ℝ) / (ArithmeticFunction.kleeTotient 4 ((k + 1) ^ 2) : ℝ)
        ≤ 1 / (ArithmeticFunction.kleeTotient 4 ((k + 1) ^ 2) : ℝ) :=
          div_le_div_of_nonneg_right hmusq (Nat.cast_nonneg _)
      _ ≤ 1 / (((k + 1 : ℕ) : ℝ) ^ 2 / 2) := one_div_le_one_div_of_le hpos_den hklee_gt.le
      _ = 2 * (1 / ((k + 1 : ℝ) ^ 2)) := by rw [one_div_div]; push_cast; ring
  refine ⟨hnorm_summ, ?_⟩
  have hsum : Summable term := hnorm_summ.of_norm
  have htwo : ∑ k ∈ Finset.range 2, (term k).re = (5 : ℝ) / 4 := by
    have h0 : (term 0).re = 1 := by
      rw [hterm_re 0, Complex.ofReal_re]
      simp [ArithmeticFunction.kleeTotient_one_right (by decide : 1 ≤ 4)]
    have h1 : (term 1).re = 1 / 4 := by
      rw [hterm_re 1, Complex.ofReal_re, show (1 + 1 : ℕ) ^ 2 = 4 by decide, kleeTotient_four_four,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]
      norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    norm_num
  rw [hL]
  intro heq
  have hre_eq : (riemannZeta 4).re = ∑' k : ℕ, (term k).re := by
    rw [heq, Complex.re_tsum hsum]
  have hsum_re : Summable (fun k : ℕ ↦ (term k).re) := Complex.reCLM.summable hsum
  have hle : (5 : ℝ) / 4 ≤ ∑' k : ℕ, (term k).re := by
    rw [← htwo]
    exact hsum_re.sum_le_tsum (Finset.range 2) fun k _ ↦ hnonneg k
  linarith [zeta_four_lt_five_fourths]

/-- **Disproof of literal `main.tex:342`**: for every $s \ge 2$, rewriting $\Phi_s(n)$ as
$J_s(n^s)$ makes the left-hand side strictly exceed the right-hand side at $n = 2$ (where
$J_s(2^s) \ge 12 > 2 \ge \Phi_s(2)$). -/
theorem not_kleeTotient_jordan_lhs_literal {s : ℕ} (hs : 2 ≤ s) :
    ((ArithmeticFunction.jordanTotient s (2 ^ s) : ℂ) *
        riemannZeta ((2 * s : ℕ) : ℂ) / (2 : ℂ)) ≠
      ∑' k : ℕ, (μ (k + 1) : ℂ) /
        (ArithmeticFunction.jordanTotient (2 * s) (k + 1) : ℂ) *
        Complex.cohenRamanujanSum s (k + 1) (2 : ℤ) := by
  intro heq
  have hsound := (kleeTotient_cr_series_sound (by omega : 1 ≤ s) (by decide : 1 ≤ 2)).2
  have hceq := heq.trans hsound.symm
  have hre : 1 < (((2 * s : ℕ) : ℂ)).re := by norm_cast; omega
  have hzeta0 : riemannZeta ((2 * s : ℕ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have h20 : (2 : ℂ) ≠ 0 := by norm_num
  have hcast_eq : (ArithmeticFunction.jordanTotient s (2 ^ s) : ℂ) =
      (ArithmeticFunction.kleeTotient s 2 : ℂ) := by
    have hmul := congrArg (fun z : ℂ ↦ z * (2 : ℂ) / riemannZeta ((2 * s : ℕ) : ℂ)) hceq
    simp only [Nat.cast_ofNat] at hmul
    field_simp [h20, hzeta0] at hmul
    exact hmul
  have hnat_eq : ArithmeticFunction.jordanTotient s (2 ^ s) =
      ArithmeticFunction.kleeTotient s 2 := by
    exact_mod_cast hcast_eq
  have hj_eq : ArithmeticFunction.jordanTotient s (2 ^ s) = 2 ^ (s * (s - 1)) * (2 ^ s - 1) :=
    ArithmeticFunction.jordanTotient_apply_prime_pow Nat.prime_two (by omega)
  have hpow1 : 4 ≤ 2 ^ (s * (s - 1)) := by
    have hexp : 2 ≤ s * (s - 1) := by
      calc
        2 = 2 * 1 := by norm_num
        _ ≤ s * (s - 1) := Nat.mul_le_mul hs (by omega)
    exact (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hexp)
  have hpow2 : 3 ≤ 2 ^ s - 1 := by
    have h4 : 4 ≤ 2 ^ s := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) hs)
    omega
  have hj_ge : 12 ≤ ArithmeticFunction.jordanTotient s (2 ^ s) := by
    rw [hj_eq]
    exact Nat.mul_le_mul hpow1 hpow2
  have hk_le : ArithmeticFunction.kleeTotient s 2 ≤ 2 := ArithmeticFunction.kleeTotient_le s 2
  omega

/-- **Disproof of literal `main.tex:346-347`**: the literal $CR'$-series formula at `main.tex:347`
fails at $s = 2, n = 1$, where the series is genuinely absolutely convergent (`Summable`) with
terms $\frac{1}{\Phi_4(k^2)} \ge 0$ whose first two terms sum to $\frac{5}{4} > \frac{\pi^4}{90} =
\zeta(4)$. -/
theorem not_kleeTotient_crPrime_literal :
    let term : ℕ → ℂ := fun k ↦
      xiIndicator (starPart 1) (k + 1) /
        (ArithmeticFunction.kleeTotient (2 * 2) ((k + 1) ^ 2) : ℂ) *
        Complex.cohenRamanujanSum 2 1 (((k + 1) ^ 2 : ℕ) : ℤ)
    Summable (fun k : ℕ ↦ ‖term k‖) ∧
      ((ArithmeticFunction.kleeTotient 2 1 : ℂ) * riemannZeta ((2 * 2 : ℕ) : ℂ) / (1 : ℂ)) ≠
        (μ (core 1) : ℂ) / ((starPart 1 : ℂ) ^ 2) * ∑' k : ℕ, term k := by
  intro term
  have hL : ((ArithmeticFunction.kleeTotient 2 1 : ℂ) * riemannZeta ((2 * 2 : ℕ) : ℂ) / (1 : ℂ)) =
      riemannZeta 4 := by
    rw [ArithmeticFunction.kleeTotient_one_right (by decide : 1 ≤ 2)]
    norm_num
  have hpre : (μ (core 1) : ℂ) / ((starPart 1 : ℂ) ^ 2) = 1 := by
    simp
  have hterm_re : ∀ k : ℕ,
      term k = (((1 / (ArithmeticFunction.kleeTotient 4 ((k + 1) ^ 2) : ℝ) : ℝ)) : ℂ) := by
    intro k
    dsimp only [term]
    rw [starPart_one, xiIndicator_apply, ite_eq_left (one_dvd _),
      Complex.cohenRamanujanSum_one_middle (by decide : 1 ≤ 2)]
    norm_num
  have hnonneg : ∀ k : ℕ, 0 ≤ (term k).re := fun k ↦ by
    rw [hterm_re k, Complex.ofReal_re]
    positivity
  have hnorm_summ : Summable (fun k : ℕ ↦ ‖term k‖) := by
    refine (summable_inv_nat_succ_sq_klee.mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [hterm_re k, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hklee_gt := half_sq_lt_kleeTotient_four_sq (by omega : 1 ≤ k + 1)
    have hpos_den : (0 : ℝ) < (((k + 1 : ℕ) : ℝ) ^ 2 / 2) := by positivity
    calc
      1 / (ArithmeticFunction.kleeTotient 4 ((k + 1) ^ 2) : ℝ)
        ≤ 1 / (((k + 1 : ℕ) : ℝ) ^ 2 / 2) := one_div_le_one_div_of_le hpos_den hklee_gt.le
      _ = 2 * (1 / ((k + 1 : ℝ) ^ 2)) := by rw [one_div_div]; push_cast; ring
  refine ⟨hnorm_summ, ?_⟩
  have hsum : Summable term := hnorm_summ.of_norm
  have htwo : ∑ k ∈ Finset.range 2, (term k).re = (5 : ℝ) / 4 := by
    have h0 : (term 0).re = 1 := by
      rw [hterm_re 0, Complex.ofReal_re]
      simp [ArithmeticFunction.kleeTotient_one_right (by decide : 1 ≤ 4)]
    have h1 : (term 1).re = 1 / 4 := by
      rw [hterm_re 1, Complex.ofReal_re, show (1 + 1 : ℕ) ^ 2 = 4 by decide, kleeTotient_four_four]
      norm_num
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    norm_num
  rw [hL, hpre, one_mul]
  intro heq
  have hre_eq : (riemannZeta 4).re = ∑' k : ℕ, (term k).re := by
    rw [heq, Complex.re_tsum hsum]
  have hsum_re : Summable (fun k : ℕ ↦ (term k).re) := Complex.reCLM.summable hsum
  have hle : (5 : ℝ) / 4 ≤ ∑' k : ℕ, (term k).re := by
    rw [← htwo]
    exact hsum_re.sum_le_tsum (Finset.range 2) fun k _ ↦ hnonneg k
  linarith [zeta_four_lt_five_fourths]

end LiteralDisproofs

/-! ### Repaired Klee–Jordan $CR$ and $CR'$ Expansions (`main.tex:336-348`) -/

section RepairedExpansions

/-- **Repaired $CR$-series expansion for the Klee–Jordan example** (`main.tex:336-344`):
for every $s \ge 1$, the function $f(n) = \frac{J_s(n)\zeta(2s)}{n^s} =
\frac{\Phi_s(n^s)\zeta(2s)}{n^s}$ satisfies `HasCRSeries s f a` with
$a(k) = \frac{\mu(k)}{\Phi_{2s}(k^{2s})} = \frac{\mu(k)}{J_{2s}(k)}$ for squarefree $k$ and $0$
otherwise. -/
theorem jordanTotient_cr_series_repaired {s : ℕ} (hs : 1 ≤ s) :
    let f : ℕ → ℂ := fun n ↦
      (ArithmeticFunction.jordanTotient s n : ℂ) * riemannZeta ((2 * s : ℕ) : ℂ) /
        ((n ^ s : ℕ) : ℂ)
    let a : ℕ → ℂ := fun k ↦
      if Squarefree k then (μ k : ℂ) / (ArithmeticFunction.kleeTotient (2 * s) (k ^ (2 * s)) : ℂ)
      else 0
    HasCRSeries s f a := by
  intro f a
  refine ⟨fun k _ hk ↦ by simp [a, hk], fun n hn ↦ ?_⟩
  have hsound := kleeTotient_cr_series_sound hs (Nat.one_le_pow s n hn)
  have hterm : ∀ k : ℕ,
      a (k + 1) * Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ) =
        (μ (k + 1) : ℂ) / (ArithmeticFunction.jordanTotient (2 * s) (k + 1) : ℂ) *
          Complex.cohenRamanujanSum s (k + 1) ((n ^ s : ℕ) : ℤ) := by
    intro k
    by_cases hsq : Squarefree (k + 1)
    · dsimp only [a]
      rw [ite_eq_left hsq, ArithmeticFunction.kleeTotient_pow_eq_jordanTotient (by omega) (k + 1)]
    · dsimp only [a]
      rw [ite_eq_right hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,
        Int.cast_zero, zero_div, zero_mul]
  refine ⟨hsound.1.congr (fun k ↦ by rw [hterm k]), ?_⟩
  have hfn : f n = (ArithmeticFunction.kleeTotient s (n ^ s) : ℂ) *
      riemannZeta ((2 * s : ℕ) : ℂ) / ((n ^ s : ℕ) : ℂ) := by
    dsimp only [f]
    rw [ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hs n]
  rw [hfn, hsound.2]
  exact tsum_congr fun k ↦ (hterm k).symm

/-- **Repaired $CR'$-series expansion for the Klee–Jordan example** (`main.tex:344-348`):
for every $s \ge 1$, $f(n) = \frac{J_s(n)\zeta(2s)}{n^s}$ admits an absolutely convergent
`HasCRPrimeSeries` expansion with coefficients
$b(m) = \frac{1}{\Phi_{2s}(m^{2s})} = \frac{1}{J_{2s}(m)}$ for squarefree $m$ and $0$
otherwise. -/
theorem jordanTotient_crPrime_series_repaired {s : ℕ} (hs : 1 ≤ s) :
    let f : ℕ → ℂ := fun n ↦
      (ArithmeticFunction.jordanTotient s n : ℂ) * riemannZeta ((2 * s : ℕ) : ℂ) /
        ((n ^ s : ℕ) : ℂ)
    let b : ℕ → ℂ := fun m ↦
      if Squarefree m then (1 : ℂ) / (ArithmeticFunction.kleeTotient (2 * s) (m ^ (2 * s)) : ℂ)
      else 0
    (∀ m : ℕ, 1 ≤ m → ¬ Squarefree m → b m = 0) ∧ HasCRPrimeSeries s f b := by
  intro f b
  let a : ℕ → ℂ := fun k ↦
    if Squarefree k then (μ k : ℂ) / (ArithmeticFunction.kleeTotient (2 * s) (k ^ (2 * s)) : ℂ)
    else 0
  have hprime := crPrimeSeries_of_crSeries hs (jordanTotient_cr_series_repaired hs)
  have hb_eq : (fun k : ℕ ↦ (μ k : ℂ) * a k) = b := by
    funext m
    by_cases hsq : Squarefree m
    · have hmu_sq : (μ m : ℂ) * (μ m : ℂ) = 1 := by
        have h : μ m * μ m = 1 := by
          simpa only [sq] using ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
        exact_mod_cast h
      dsimp only [a, b]
      rw [ite_eq_left hsq, ite_eq_left hsq]
      calc
        (μ m : ℂ) * ((μ m : ℂ) / (ArithmeticFunction.kleeTotient (2 * s) (m ^ (2 * s)) : ℂ))
          = ((μ m : ℂ) * (μ m : ℂ)) /
              (ArithmeticFunction.kleeTotient (2 * s) (m ^ (2 * s)) : ℂ) := by ring
        _ = 1 / (ArithmeticFunction.kleeTotient (2 * s) (m ^ (2 * s)) : ℂ) := by rw [hmu_sq]
    · simp [a, b, hsq]
  refine ⟨fun m hm hnsq ↦ ?_, ?_⟩
  · exact (congrFun hb_eq m).symm.trans (hprime.1 m hm hnsq)
  · exact (congrArg (HasCRPrimeSeries s f) hb_eq).mp hprime.2

end RepairedExpansions

end Papers.arxiv_2312_05938
