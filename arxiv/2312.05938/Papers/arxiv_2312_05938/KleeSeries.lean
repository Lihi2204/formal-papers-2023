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

public import Papers.arxiv_2312_05938.ReciprocityExpansions
public import PaperLib.NumberTheory.LSeries.AnalyticIdentities

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Klee's Function Identities, Ramanujan's Equation 9.5, and the Sound Klee Series

This module formalizes the constructive identities and convergent Klee-function expansion in the
Example at `main.tex:315-335` of `arXiv:2312.05938` (the literal errata in `main.tex:322, 338,
342, 346-347` are refuted and repaired in `Papers.arxiv-2312.05938.KleeExample`):

1. Finite Möbius expansion `kleeTotient_eq_mul_sum_moebius_div` (`main.tex:317-320`), repaired
   `xiPow` relation `cohenRamanujanSum_eq_sum_moebius_div_xiPow` (`main.tex:322`), Möbius
   inversion `xiPow_eq_sum_divisors_cohenRamanujanSum` (`main.tex:323`), and finite partial
   expansion `kleeTotient_eq_finset_sum_cohenRamanujanSum` (`main.tex:325-330`).
2. Ramanujan's Dirichlet-series identity (`main.tex:332`, Equation 9.5):
   $\sum_{d=1}^\infty \frac{\mu(k d)}{d^{2s}} = \frac{\mu(k) k^{2s}}{J_{2s}(k)\zeta(2s)}$, proved
   from `ArithmeticFunction.LSeries_moebius` by finite induction on `k.primeFactors`.
3. The sound Klee-function Cohen–Ramanujan expansion (`main.tex:334`) with absolute convergence:
   $\frac{\Phi_s(n)\zeta(2s)}{n} = \sum_{k=1}^\infty \frac{\mu(k)}{J_{2s}(k)} c_k^{(s)}(n)$.

## Main declarations

- `kleeTotient_eq_mul_sum_moebius_div`, `cohenRamanujanSum_eq_sum_moebius_div_xiPow`,
  `xiPow_eq_sum_divisors_cohenRamanujanSum`, `kleeTotient_eq_finset_sum_cohenRamanujanSum`.
- `ramanujan_eq_9_5`.
- `kleeTotient_cr_series_sound`.

## Source correspondence (`main.tex`)

- Example (`main.tex:317-320`): `kleeTotient_eq_mul_sum_moebius_div`.
- Example (`main.tex:322`, repaired): `cohenRamanujanSum_eq_sum_moebius_div_xiPow` (literal formula
  refuted in `Papers.arxiv-2312.05938.KleeExample`).
- Example (`main.tex:323`): `xiPow_eq_sum_divisors_cohenRamanujanSum`.
- Example (`main.tex:325-330`): `kleeTotient_eq_finset_sum_cohenRamanujanSum`.
- Example (`main.tex:332`): `ramanujan_eq_9_5` (replacing the bound-index typo $k = 1$ with
  $d = 1$).
- Example (`main.tex:334`): `kleeTotient_cr_series_sound`.
-/

public section

namespace Papers.arxiv_2312_05938

open PaperLib
open scoped ArithmeticFunction.Moebius

/-! ### Finite Klee and $\xi^{(s)}$ Identities (`main.tex:317-330`) -/

section FiniteIdentities

/-- Expansion of Klee's totient $\Phi_s(n) = n \sum_{d^s \mid n} \frac{\mu(d)}{d^s}$
(`main.tex:317-320`). -/
theorem kleeTotient_eq_mul_sum_moebius_div {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    (ArithmeticFunction.kleeTotient s n : ℂ) =
      (n : ℂ) * ∑ d ∈ n.divisors.filter (fun d ↦ d ^ s ∣ n),
        (μ d : ℂ) / ((d ^ s : ℕ) : ℂ) := by
  have hZ := congrArg (Int.cast : ℤ → ℂ) (ArithmeticFunction.kleeTotient_eq_sum_moebius_int hs hn)
  rw [Int.cast_natCast, Int.cast_sum] at hZ
  rw [hZ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ^ s ∣ n := (Finset.mem_filter.mp hd).2
  have hds0 : ((d ^ s : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hn))
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hds0]
  ring

/-- Repaired form of `main.tex:322`: $c_k^{(s)}(n) = \sum_{d \mid k} \mu(k/d)\, \xi_d^{(s)}(n)$
(the source paper writes $\xi_d^{(s)}(n) \mu(d) / d^s$ instead of $\mu(k/d)\xi_d^{(s)}(n)$). -/
theorem cohenRamanujanSum_eq_sum_moebius_div_xiPow {s k n : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    Complex.cohenRamanujanSum s k (n : ℤ) =
      ∑ d ∈ k.divisors, (μ (k / d) : ℂ) * xiPow s d n := by
  rw [Complex.cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_def, ite_eq_right (by omega),
    Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [xiPow_apply]
  simp only [Int.natCast_dvd_natCast]
  split_ifs with h
  · push_cast; rfl
  · simp

/-- Inversion identity (`main.tex:323`): $\xi_k^{(s)}(n) = \sum_{d \mid k} c_d^{(s)}(n)$. -/
theorem xiPow_eq_sum_divisors_cohenRamanujanSum {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (n : ℕ) :
    xiPow s k n = ∑ d ∈ k.divisors, Complex.cohenRamanujanSum s d (n : ℤ) := by
  rw [Complex.sum_divisors_cohenRamanujanSum hs hk (n : ℤ), xiPow_apply]
  simp only [Int.natCast_dvd_natCast]

/-- Finite partial sum expansion (`main.tex:325-330`): for $1 \le s$ and $1 \le n \le t$,
$\Phi_s(n) = \sum_{k=1}^t c_k^{(s)}(n) \sum_{d=1}^{\lfloor t/k \rfloor}
\frac{\mu(kd)\, n}{(kd)^{2s}}$. -/
theorem kleeTotient_eq_finset_sum_cohenRamanujanSum {s n t : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hnt : n ≤ t) :
    (ArithmeticFunction.kleeTotient s n : ℂ) =
      ∑ k ∈ Finset.Icc 1 t, Complex.cohenRamanujanSum s k (n : ℤ) *
        ∑ d ∈ Finset.Icc 1 (t / k),
          (μ (k * d) : ℂ) * (n : ℂ) / (((k * d) ^ (2 * s) : ℕ) : ℂ) := by
  rw [kleeTotient_eq_mul_sum_moebius_div hs hn, Finset.mul_sum]
  have hsub : n.divisors.filter (fun d ↦ d ^ s ∣ n) ⊆ Finset.Icc 1 t := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd1 : 1 ≤ d :=
      Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hd)
    have hdt : d ≤ t :=
      (Nat.le_self_pow (by omega : s ≠ 0) d).trans ((Nat.le_of_dvd hn hd.2).trans hnt)
    exact Finset.mem_Icc.mpr ⟨hd1, hdt⟩
  have hsum_Icc :
      ∑ d ∈ n.divisors.filter (fun d ↦ d ^ s ∣ n), (n : ℂ) * ((μ d : ℂ) / ((d ^ s : ℕ) : ℂ)) =
        ∑ d ∈ Finset.Icc 1 t,
          xiPow s d n * ((μ d : ℂ) * (n : ℂ) / ((d ^ (2 * s) : ℕ) : ℂ)) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hd1 : 1 ≤ d :=
        Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hd)
      have hds0 : ((d ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero s (by omega))
      have h2s : ((d ^ (2 * s) : ℕ) : ℂ) = ((d ^ s : ℕ) : ℂ) * ((d ^ s : ℕ) : ℂ) := by
        rw [← Nat.cast_mul, ← pow_add, two_mul]
      rw [xiPow_apply, ite_eq_left hd.2, h2s]
      field_simp [hds0]
    · intro d hd hnot
      have hndvd : ¬ d ^ s ∣ n := fun hdvd ↦ hnot (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(dvd_pow_self d (by omega : s ≠ 0)).trans hdvd, by omega⟩, hdvd⟩)
      simp [xiPow_apply, hndvd]
  rw [hsum_Icc]
  have hsubst :
      ∑ d ∈ Finset.Icc 1 t, xiPow s d n * ((μ d : ℂ) * (n : ℂ) / ((d ^ (2 * s) : ℕ) : ℂ)) =
        ∑ d ∈ Finset.Icc 1 t, ∑ k ∈ d.divisors,
          Complex.cohenRamanujanSum s k (n : ℤ) *
            ((μ d : ℂ) * (n : ℂ) / ((d ^ (2 * s) : ℕ) : ℂ)) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [xiPow_eq_sum_divisors_cohenRamanujanSum hs (Finset.mem_Icc.mp hd).1 n, Finset.sum_mul]
  rw [hsubst, Finset.sum_sigma']
  symm
  rw [Finset.sum_congr rfl (fun k _ ↦ Finset.mul_sum _ _ _), Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    have hmul_le : p.1 * p.2 ≤ t :=
      (Nat.mul_le_mul_left p.1 hp.2.2).trans (Nat.mul_div_le t p.1)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.1.1 hp.2.1, hmul_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩⟩
  · rintro ⟨k₁, m₁⟩ hp₁ ⟨k₂, m₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp₁ hp₂
    have hk : k₁ = k₂ := congrArg Sigma.snd heq
    have hm_eq : k₁ * m₁ = k₂ * m₂ := congrArg Sigma.fst heq
    rw [hk] at hm_eq
    have hm : m₁ = m₂ := Nat.mul_left_cancel hp₂.1.1 hm_eq
    subst hk; subst hm; rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    have hk1 : 1 ≤ q.2 := Nat.pos_of_ne_zero (fun h0 ↦ hq.1.1.not_gt (by
      have hd0 : q.1 = 0 := zero_dvd_iff.mp (h0 ▸ hq.2.1); omega))
    have hm1 : 1 ≤ q.1 / q.2 := Nat.div_pos (Nat.le_of_dvd hq.1.1 hq.2.1) hk1
    have hmt : q.1 / q.2 ≤ t / q.2 := Nat.div_le_div_right hq.1.2
    refine ⟨⟨q.2, q.1 / q.2⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hk1, (Nat.le_of_dvd hq.1.1 hq.2.1).trans hq.1.2⟩,
        Finset.mem_Icc.mpr ⟨hm1, hmt⟩⟩, ?_⟩
    ext <;> dsimp
    · exact Nat.mul_div_cancel' hq.2.1
    · rfl
  · intro p _; rfl

end FiniteIdentities

/-! ### Ramanujan's Equation 9.5 and Sound Klee Series (`main.tex:332-335`) -/

section RamanujanAndKleeSeries

private lemma summable_inv_nat_succ_sq' :
    Summable (fun d : ℕ ↦ 1 / ((d + 1 : ℝ) ^ 2)) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : 1 < 2)
  exact (h.comp_injective Nat.succ_injective).congr fun m ↦ by simp

private lemma summable_moebius_mul_div_pow {s k : ℕ} (hs : 1 ≤ s) :
    Summable (fun d : ℕ ↦ (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ)) := by
  refine Summable.of_norm ((summable_inv_nat_succ_sq').of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun d ↦ ?_)
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have hmu : |(μ (k * (d + 1)) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hpow : (d + 1 : ℝ) ^ 2 ≤ ((d + 1) ^ (2 * s) : ℕ) := by
    norm_cast
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : (0 : ℝ) < (d + 1 : ℝ) ^ 2 := by positivity
  calc
    |(μ (k * (d + 1)) : ℝ)| / (((d + 1) ^ (2 * s) : ℕ) : ℝ)
      ≤ 1 / (((d + 1) ^ (2 * s) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hmu (by positivity)
    _ ≤ 1 / ((d + 1 : ℝ) ^ 2) := one_div_le_one_div_of_le hpos hpow

private lemma prod_prime_coprime {p : ℕ} {P : Finset ℕ} (hp : p.Prime)
    (hP : ∀ q ∈ P, q.Prime) (hpP : p ∉ P) : Nat.Coprime p (∏ q ∈ P, q) :=
  Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes hp (hP q hq)).mpr (fun h ↦ hpP (h ▸ hq))

private lemma multiplicative_prod_primes {R : Type*} [CommSemiring R]
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) :
    ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → f (∏ p ∈ P, p) = ∏ p ∈ P, f p := by
  intro P
  induction P using Finset.induction_on with
  | empty => intro _; simp [hf.left]
  | @insert p P hpP ih =>
    intro hprimes
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p P)
    have hP : ∀ q ∈ P, q.Prime := fun q hq ↦ hprimes q (Finset.mem_insert_of_mem hq)
    have hcop := prod_prime_coprime hp hP hpP
    rw [Finset.prod_insert hpP, hf.map_mul_of_coprime hcop, ih hP, Finset.prod_insert hpP]

private lemma jordanTotient_prod_primes {s : ℕ} (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (ArithmeticFunction.jordanTotient s (∏ p ∈ P, p) : ℂ) =
      ∏ p ∈ P, (((p ^ s : ℕ) : ℂ) - 1) := by
  rw [multiplicative_prod_primes _ (ArithmeticFunction.isMultiplicative_jordanTotient s) P hP,
    Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpr := hP p hp
  rw [ArithmeticFunction.jordanTotient_apply_prime hpr,
    Nat.cast_sub (Nat.one_le_pow s p hpr.pos), Nat.cast_one]

private lemma moebius_prod_primes_complex (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (μ (∏ p ∈ P, p) : ℂ) = ∏ p ∈ P, (μ p : ℂ) := by
  rw [multiplicative_prod_primes _ ArithmeticFunction.isMultiplicative_moebius P hP, Int.cast_prod]

/-- **Ramanujan's Equation 9.5** (`main.tex:332`): for $1 \le s$ and $1 \le k$,
$\sum_{d=1}^\infty \frac{\mu(kd)}{d^{2s}} = \frac{\mu(k)\, k^{2s}}{J_{2s}(k)\, \zeta(2s)}$. -/
theorem ramanujan_eq_9_5 {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    Summable (fun d : ℕ ↦ (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ)) ∧
      ∑' d : ℕ, (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) =
        (μ k : ℂ) * ((k ^ (2 * s) : ℕ) : ℂ) /
          ((ArithmeticFunction.jordanTotient (2 * s) k : ℂ) *
            riemannZeta ((2 * s : ℕ) : ℂ)) := by
  refine ⟨summable_moebius_mul_div_pow hs, ?_⟩
  by_cases hsq : Squarefree k
  · let F : Finset ℕ → ℂ := fun P ↦
      ∑' d : ℕ, (μ ((∏ p ∈ P, p) * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ)
    have hbase : F ∅ = (riemannZeta ((2 * s : ℕ) : ℂ))⁻¹ := by
      have hre : 1 < (((2 * s : ℕ) : ℂ)).re := by
        norm_cast
        omega
      have hlseries := ArithmeticFunction.LSeries_moebius hre
      rw [← hlseries, LSeries]
      have h0 : LSeries.term (fun n : ℕ ↦ (μ n : ℂ)) ((2 * s : ℕ) : ℂ) 0 = 0 := by simp
      have htsum : ∑' n : ℕ, LSeries.term (fun n : ℕ ↦ (μ n : ℂ)) ((2 * s : ℕ) : ℂ) n =
          ∑' d : ℕ, LSeries.term (fun n : ℕ ↦ (μ n : ℂ)) ((2 * s : ℕ) : ℂ) (d + 1) := by
        have hsumm_l :
            Summable (LSeries.term (fun n : ℕ ↦ (μ n : ℂ)) ((2 * s : ℕ) : ℂ)) :=
          ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre
        rw [hsumm_l.tsum_eq_zero_add, h0, zero_add]
      rw [htsum]
      refine tsum_congr fun d ↦ ?_
      rw [Finset.prod_empty, one_mul, LSeries.term_of_ne_zero (by omega),
        Complex.cpow_natCast, Nat.cast_pow]
    have hstep : ∀ (p : ℕ) (P : Finset ℕ), p.Prime → (∀ q ∈ P, q.Prime) → p ∉ P →
        F P = (μ p : ℂ) * ((((p ^ (2 * s) : ℕ) : ℂ) - 1) / ((p ^ (2 * s) : ℕ) : ℂ)) *
          F (insert p P) := by
      intro p P hp hP hpP
      set M := ∏ q ∈ P, q
      have hcop_pM : p.Coprime M := prod_prime_coprime hp hP hpP
      have hF_summ : Summable (fun d : ℕ ↦
          (μ (M * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ)) :=
        summable_moebius_mul_div_pow hs
      have hnot_summ : Summable (fun d : ℕ ↦
          if ¬ p ∣ d + 1 then (μ (M * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) else 0) :=
        Summable.of_norm ((hF_summ.norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ by
          by_cases h : p ∣ d + 1
          · rw [ite_eq_right (not_not.mpr h), norm_zero]; exact norm_nonneg _
          · rw [ite_eq_left h])
      have hdvd_summ : Summable (fun d : ℕ ↦
          if p ∣ d + 1 then (μ (M * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) else 0) :=
        Summable.of_norm ((hF_summ.norm).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun d ↦ by
          by_cases h : p ∣ d + 1
          · rw [ite_eq_left h]
          · rw [ite_eq_right h, norm_zero]; exact norm_nonneg _)
      have hsplit : F P =
          (∑' d : ℕ, if ¬ p ∣ d + 1 then
              (μ (M * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) else 0) +
          (∑' d : ℕ, if p ∣ d + 1 then
              (μ (M * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) else 0) := by
        rw [← hnot_summ.tsum_add hdvd_summ]
        refine tsum_congr fun d ↦ ?_
        split_ifs <;> ring
      have hpart_not :
          (∑' d : ℕ, if ¬ p ∣ d + 1 then
              (μ (M * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) else 0) =
            -F (insert p P) := by
        dsimp only [F]
        rw [← tsum_neg]
        refine tsum_congr fun d ↦ ?_
        rw [Finset.prod_insert hpP,
          show (p * ∏ x ∈ P, x) * (d + 1) = p * (M * (d + 1)) from by dsimp only [M]; ring]
        by_cases hpd : p ∣ d + 1
        · have hpsq : p * p ∣ p * (M * (d + 1)) := by
            obtain ⟨m, hm⟩ := hpd
            exact ⟨M * m, by rw [hm]; ring⟩
          have hnsq : ¬ Squarefree (p * (M * (d + 1))) := fun h ↦
            hp.not_isUnit (h p hpsq)
          rw [ite_eq_right (not_not.mpr hpd),
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
          simp
        · have hcop_all : p.Coprime (M * (d + 1)) :=
            hcop_pM.mul_right (hp.coprime_iff_not_dvd.mpr hpd)
          rw [ite_eq_left hpd,
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_all,
            ArithmeticFunction.moebius_apply_prime hp]
          push_cast
          ring
      have hpart_dvd :
          (∑' d : ℕ, if p ∣ d + 1 then
              (μ (M * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) else 0) =
            (((p ^ (2 * s) : ℕ) : ℂ)⁻¹) * F (insert p P) := by
        let φ : ℕ → ℕ := fun m ↦ (m + 1) * p - 1
        have hφ_inj : Function.Injective φ := fun m₁ m₂ heq ↦ by
          have h1 : 1 ≤ (m₁ + 1) * p := Nat.mul_pos (by omega) hp.pos
          have h2 : 1 ≤ (m₂ + 1) * p := Nat.mul_pos (by omega) hp.pos
          dsimp only [φ] at heq
          have hm : (m₁ + 1) * p = (m₂ + 1) * p := by omega
          exact Nat.succ_inj.mp (Nat.eq_of_mul_eq_mul_right hp.pos hm)
        have hsupp : Function.support (fun d : ℕ ↦ if p ∣ d + 1 then
              (μ (M * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) else 0) ⊆
            Set.range φ := by
          intro d hd
          simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hd
          obtain ⟨m, hm⟩ := hd.1
          have hm1 : 1 ≤ m := by
            rcases eq_or_ne m 0 with rfl | hm0
            · simp at hm
            · exact Nat.pos_of_ne_zero hm0
          exact ⟨m - 1, by dsimp only [φ]; rw [Nat.sub_add_cancel hm1, mul_comm, ← hm]; omega⟩
        rw [← hφ_inj.tsum_eq hsupp]
        dsimp only [F]
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        dsimp only [φ]
        have hge : 1 ≤ (m + 1) * p := Nat.mul_pos (by omega) hp.pos
        rw [Nat.sub_add_cancel hge, ite_eq_left (dvd_mul_left p (m + 1)), Finset.prod_insert hpP,
          mul_pow, Nat.cast_mul,
          show (p * ∏ x ∈ P, x) * (m + 1) = p * (M * (m + 1)) from by dsimp only [M]; ring,
          show M * ((m + 1) * p) = p * (M * (m + 1)) from by ring]
        ring
      rw [hsplit, hpart_not, hpart_dvd]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      rw [ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      field_simp [hp0]
      ring
    have hind : ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime) →
        F ∅ = (∏ p ∈ P, (μ p : ℂ) *
          ((((p ^ (2 * s) : ℕ) : ℂ) - 1) / ((p ^ (2 * s) : ℕ) : ℂ))) * F P := by
      intro P
      induction P using Finset.induction_on with
      | empty => intro _; simp
      | @insert p P hpP ih =>
        intro hprimes
        have hp : p.Prime := hprimes p (Finset.mem_insert_self p P)
        have hP : ∀ q ∈ P, q.Prime := fun q hq ↦ hprimes q (Finset.mem_insert_of_mem hq)
        rw [ih hP, hstep p P hp hP hpP, Finset.prod_insert hpP]
        ring
    have hP_primes : ∀ q ∈ k.primeFactors, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
    have hprod_id := hind k.primeFactors hP_primes
    have hk_eq : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hsq
    have hprod_split :
        ∏ p ∈ k.primeFactors,
          (μ p : ℂ) * ((((p ^ (2 * s) : ℕ) : ℂ) - 1) / ((p ^ (2 * s) : ℕ) : ℂ)) =
        (μ k : ℂ) * (ArithmeticFunction.jordanTotient (2 * s) k : ℂ) /
          ((k ^ (2 * s) : ℕ) : ℂ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib,
        ← moebius_prod_primes_complex _ hP_primes, hk_eq,
        ← jordanTotient_prod_primes _ hP_primes, hk_eq]
      have hpow_prod : ∏ p ∈ k.primeFactors, ((p ^ (2 * s) : ℕ) : ℂ) = ((k ^ (2 * s) : ℕ) : ℂ) := by
        calc
          ∏ p ∈ k.primeFactors, ((p ^ (2 * s) : ℕ) : ℂ)
            = (((∏ p ∈ k.primeFactors, p ^ (2 * s)) : ℕ) : ℂ) := by push_cast; rfl
          _ = (((∏ p ∈ k.primeFactors, p) ^ (2 * s) : ℕ) : ℂ) := by rw [Finset.prod_pow]
          _ = ((k ^ (2 * s) : ℕ) : ℂ) := by rw [hk_eq]
      rw [hpow_prod]
      ring
    rw [hbase, hprod_split] at hprod_id
    have hFk : F k.primeFactors =
        ∑' d : ℕ, (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) := by
      simp only [F, hk_eq]
    rw [hFk] at hprod_id
    have hre : 1 < (((2 * s : ℕ) : ℂ)).re := by norm_cast; omega
    have hzeta0 : riemannZeta ((2 * s : ℕ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
    have hj0 : (ArithmeticFunction.jordanTotient (2 * s) k : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ArithmeticFunction.jordanTotient_pos (by omega) (by omega)).ne'
    have hks0 : ((k ^ (2 * s) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero (2 * s) (by omega))
    have hmu_sq : (μ k : ℂ) * (μ k : ℂ) = 1 := by
      have h : μ k * μ k = 1 := by
        simpa only [sq] using ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
      exact_mod_cast h
    have hmul := congrArg (fun z : ℂ ↦ (μ k : ℂ) * ((k ^ (2 * s) : ℕ) : ℂ) /
        (ArithmeticFunction.jordanTotient (2 * s) k : ℂ) * z) hprod_id
    have hL : (μ k : ℂ) * ((k ^ (2 * s) : ℕ) : ℂ) /
          (ArithmeticFunction.jordanTotient (2 * s) k : ℂ) *
          (riemannZeta ((2 * s : ℕ) : ℂ))⁻¹ =
        (μ k : ℂ) * ((k ^ (2 * s) : ℕ) : ℂ) /
          ((ArithmeticFunction.jordanTotient (2 * s) k : ℂ) * riemannZeta ((2 * s : ℕ) : ℂ)) := by
      field_simp [hj0, hzeta0]
    have hR : (μ k : ℂ) * ((k ^ (2 * s) : ℕ) : ℂ) /
          (ArithmeticFunction.jordanTotient (2 * s) k : ℂ) *
          ((μ k : ℂ) * (ArithmeticFunction.jordanTotient (2 * s) k : ℂ) /
            ((k ^ (2 * s) : ℕ) : ℂ) *
            ∑' d : ℕ, (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ)) =
        ∑' d : ℕ, (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) := by
      calc
        (μ k : ℂ) * ((k ^ (2 * s) : ℕ) : ℂ) /
              (ArithmeticFunction.jordanTotient (2 * s) k : ℂ) *
              ((μ k : ℂ) * (ArithmeticFunction.jordanTotient (2 * s) k : ℂ) /
                ((k ^ (2 * s) : ℕ) : ℂ) *
                ∑' d : ℕ, (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ))
          = ((μ k : ℂ) * (μ k : ℂ)) * (((k ^ (2 * s) : ℕ) : ℂ) / ((k ^ (2 * s) : ℕ) : ℂ)) *
              ((ArithmeticFunction.jordanTotient (2 * s) k : ℂ) /
                (ArithmeticFunction.jordanTotient (2 * s) k : ℂ)) *
              ∑' d : ℕ, (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) := by ring
        _ = ∑' d : ℕ, (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) := by
            rw [hmu_sq, div_self hks0, div_self hj0, one_mul, one_mul, one_mul]
    exact hR.symm.trans (hmul.symm.trans hL)
  · have hzero : ∀ d : ℕ, (μ (k * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ) = 0 := fun d ↦ by
      have hnsq : ¬ Squarefree (k * (d + 1)) := fun h ↦
        hsq (h.squarefree_of_dvd (dvd_mul_right k (d + 1)))
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, Int.cast_zero, zero_div]
    simp_rw [hzero]
    rw [tsum_zero, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero,
      zero_mul, zero_div]

private lemma sigma_zero_prod_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ArithmeticFunction.sigma 0 (∏ p ∈ P, p) = 2 ^ P.card := by
  rw [multiplicative_prod_primes _ ArithmeticFunction.isMultiplicative_sigma P hP]
  calc
    ∏ p ∈ P, ArithmeticFunction.sigma 0 p
      = ∏ p ∈ P, 2 := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have h1 : ArithmeticFunction.sigma 0 p = ArithmeticFunction.sigma 0 (p ^ 1) := by
          rw [pow_one]
        rw [h1, ArithmeticFunction.sigma_zero_apply_prime_pow (hP p hp)]
    _ = 2 ^ P.card := by rw [Finset.prod_const]

private lemma sigma_zero_sq_le_mul_of_squarefree {r : ℕ} (hr : Squarefree r) :
    (ArithmeticFunction.sigma 0 r) ^ 2 ≤ 16 * r := by
  have hP_primes : ∀ p ∈ r.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hsig : ArithmeticFunction.sigma 0 r = 2 ^ r.primeFactors.card := by
    rw [← sigma_zero_prod_primes _ hP_primes, Nat.prod_primeFactors_of_squarefree hr]
  rw [hsig, ← pow_mul, mul_comm, pow_mul]
  let P₁ := r.primeFactors.filter (· < 5)
  let P₂ := r.primeFactors.filter (fun p ↦ ¬ p < 5)
  have hsub : P₁ ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hp_pr := hP_primes p hmem.1
    have hlt := hmem.2
    interval_cases p
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · simp
    · simp
    · exact absurd hp_pr (by decide)
  have hcard1 : P₁.card ≤ 2 := (Finset.card_le_card hsub).trans (by decide)
  have hpow1 : 4 ^ P₁.card ≤ 16 := (Nat.pow_le_pow_right (by omega) hcard1).trans (by decide)
  have hprod2 : 4 ^ P₂.card ≤ ∏ p ∈ P₂, p := by
    calc
      4 ^ P₂.card = ∏ _ ∈ P₂, 4 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ P₂, p := Finset.prod_le_prod fun p hp ↦ by
          have hmem := Finset.mem_filter.mp hp
          omega
  have hprod1_pos : 1 ≤ ∏ p ∈ P₁, p := Finset.one_le_prod fun p hp ↦
    (hP_primes p (Finset.mem_filter.mp hp).1).pos
  have hcard_split : r.primeFactors.card = P₁.card + P₂.card := by
    simpa only [P₁, P₂] using
      (Finset.card_filter_add_card_filter_not (s := r.primeFactors) (· < 5)).symm
  have hprod_split : (∏ p ∈ P₁, p) * (∏ p ∈ P₂, p) = r := by
    simpa only [P₁, P₂, Nat.prod_primeFactors_of_squarefree hr] using
      Finset.prod_filter_mul_prod_filter_not r.primeFactors (· < 5) (fun p ↦ p)
  have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
  calc
    (2 ^ 2) ^ r.primeFactors.card = 4 ^ P₁.card * 4 ^ P₂.card := by
        rw [h4, hcard_split, pow_add]
    _ ≤ 16 * ∏ p ∈ P₂, p := Nat.mul_le_mul hpow1 hprod2
    _ ≤ 16 * ((∏ p ∈ P₁, p) * ∏ p ∈ P₂, p) := by
        exact Nat.mul_le_mul_left 16 (Nat.le_mul_of_pos_left _ hprod1_pos)
    _ = 16 * r := by rw [hprod_split]

private lemma summable_klee_double_series {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    Summable (fun p : ℕ × ℕ ↦
      ‖Complex.cohenRamanujanSum s (p.1 + 1) (n : ℤ) *
          (μ ((p.1 + 1) * (p.2 + 1)) : ℂ) * (n : ℂ) /
          ((((p.1 + 1) * (p.2 + 1)) ^ (2 * s) : ℕ) : ℂ)‖) := by
  have hrow : Summable (fun k : ℕ ↦ 4 * (n : ℝ) ^ 2 / ((k + 1 : ℝ) ^ (3 / 2 : ℝ))) := by
    have h := ((Real.summable_one_div_nat_rpow (p := (3 / 2 : ℝ))).mpr (by norm_num)).comp_injective
      Nat.succ_injective
    refine (h.mul_left (4 * (n : ℝ) ^ 2)).congr fun k ↦ ?_
    simp [div_eq_mul_inv]
  have hbound : Summable (fun p : ℕ × ℕ ↦
      (4 * (n : ℝ) ^ 2 / ((p.1 + 1 : ℝ) ^ (3 / 2 : ℝ))) * (1 / ((p.2 + 1 : ℝ) ^ 2))) :=
    hrow.mul_of_nonneg summable_inv_nat_succ_sq' (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨k, d⟩ ↦ ?_
  by_cases hsq : Squarefree (k + 1)
  · have hc_le : ‖Complex.cohenRamanujanSum s (k + 1) (n : ℤ)‖ ≤
        (n : ℝ) * (ArithmeticFunction.sigma 0 (k + 1) : ℝ) := by
      have hne : (n : ℤ) ≠ 0 := by omega
      simpa using Complex.norm_cohenRamanujanSum_le_natAbs_mul_sigma_zero s (k + 1) hne
    have hsig_sq : (ArithmeticFunction.sigma 0 (k + 1) : ℝ) ^ 2 ≤ 16 * (k + 1 : ℝ) := by
      exact_mod_cast sigma_zero_sq_le_mul_of_squarefree hsq
    have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hsig_le : (ArithmeticFunction.sigma 0 (k + 1) : ℝ) ≤
        4 * (k + 1 : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq_r : (4 * (k + 1 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 16 * (k + 1 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((k + 1 : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hk_pos.le]
        norm_num
      nlinarith [Real.rpow_nonneg hk_pos.le (1 / 2 : ℝ)]
    have hmu_le : |(μ ((k + 1) * (d + 1)) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hden_ge : ((k + 1 : ℝ) ^ 2) * ((d + 1 : ℝ) ^ 2) ≤
        ((((k + 1) * (d + 1)) ^ (2 * s) : ℕ) : ℝ) := by
      rw [← mul_pow]
      exact_mod_cast Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (by omega)
    have hrpow_split : (k + 1 : ℝ) ^ 2 =
        (k + 1 : ℝ) ^ (1 / 2 : ℝ) * (k + 1 : ℝ) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_two (k + 1 : ℝ), ← Real.rpow_add hk_pos]
      norm_num
    rw [norm_div, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_natCast,
      Complex.norm_natCast]
    have hnum_le : ‖Complex.cohenRamanujanSum s (k + 1) (n : ℤ)‖ *
          |(μ ((k + 1) * (d + 1)) : ℝ)| * (n : ℝ) ≤
        4 * (n : ℝ) ^ 2 * (k + 1 : ℝ) ^ (1 / 2 : ℝ) := by
      have hc1 : ‖Complex.cohenRamanujanSum s (k + 1) (n : ℤ)‖ *
            |(μ ((k + 1) * (d + 1)) : ℝ)| ≤
          ((n : ℝ) * (4 * (k + 1 : ℝ) ^ (1 / 2 : ℝ))) * 1 :=
        mul_le_mul (hc_le.trans (mul_le_mul_of_nonneg_left hsig_le (by positivity))) hmu_le
          (abs_nonneg _) (by positivity)
      nlinarith
    have hden_pos : (0 : ℝ) < (k + 1 : ℝ) ^ 2 * (d + 1 : ℝ) ^ 2 := by positivity
    calc
      ‖Complex.cohenRamanujanSum s (k + 1) (n : ℤ)‖ *
            |(μ ((k + 1) * (d + 1)) : ℝ)| * (n : ℝ) /
            ((((k + 1) * (d + 1)) ^ (2 * s) : ℕ) : ℝ)
        ≤ 4 * (n : ℝ) ^ 2 * (k + 1 : ℝ) ^ (1 / 2 : ℝ) /
            ((((k + 1) * (d + 1)) ^ (2 * s) : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ 4 * (n : ℝ) ^ 2 * (k + 1 : ℝ) ^ (1 / 2 : ℝ) /
            ((k + 1 : ℝ) ^ 2 * (d + 1 : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = (4 * (n : ℝ) ^ 2 / ((k + 1 : ℝ) ^ (3 / 2 : ℝ))) * (1 / ((d + 1 : ℝ) ^ 2)) := by
          rw [hrpow_split]
          have h12 : (k + 1 : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
          field_simp [h12]
  · have hnsq : ¬ Squarefree ((k + 1) * (d + 1)) := fun h ↦
      hsq (h.squarefree_of_dvd (dvd_mul_right (k + 1) (d + 1)))
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, norm_zero]
    positivity

/-- **Sound Klee-function Cohen–Ramanujan expansion** (`main.tex:334`): for $1 \le s$ and
$1 \le n$, $\frac{\Phi_s(n)\zeta(2s)}{n} = \sum_{k=1}^\infty \frac{\mu(k)}{J_{2s}(k)}
c_k^{(s)}(n)$, converging absolutely. -/
theorem kleeTotient_cr_series_sound {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦ ‖(μ (k + 1) : ℂ) /
        (ArithmeticFunction.jordanTotient (2 * s) (k + 1) : ℂ) *
        Complex.cohenRamanujanSum s (k + 1) (n : ℤ)‖) ∧
      (ArithmeticFunction.kleeTotient s n : ℂ) * riemannZeta ((2 * s : ℕ) : ℂ) / (n : ℂ) =
        ∑' k : ℕ, (μ (k + 1) : ℂ) /
          (ArithmeticFunction.jordanTotient (2 * s) (k + 1) : ℂ) *
          Complex.cohenRamanujanSum s (k + 1) (n : ℤ) := by
  let term : ℕ × ℕ → ℂ := fun p ↦
    Complex.cohenRamanujanSum s (p.1 + 1) (n : ℤ) * (μ ((p.1 + 1) * (p.2 + 1)) : ℂ) * (n : ℂ) /
      ((((p.1 + 1) * (p.2 + 1)) ^ (2 * s) : ℕ) : ℂ)
  let trunc : ℕ → ℕ × ℕ → ℂ := fun t p ↦
    if p.1 + 1 ≤ t ∧ p.2 + 1 ≤ t / (p.1 + 1) then term p else 0
  have hdouble_abs : Summable (fun p : ℕ × ℕ ↦ ‖term p‖) :=
    summable_klee_double_series hs hn
  have hdouble_sum : Summable term := hdouble_abs.of_norm
  have htrunc_eq : ∀ t : ℕ, n ≤ t →
      ∑' p : ℕ × ℕ, trunc t p = (ArithmeticFunction.kleeTotient s n : ℂ) := by
    intro t ht
    have hsupp : ∀ p : ℕ × ℕ, p ∉ Finset.range t ×ˢ Finset.range t → trunc t p = 0 := by
      intro ⟨k, d⟩ hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and] at hp
      dsimp only [trunc]
      refine ite_eq_right fun ⟨hk, hd⟩ ↦ ?_
      have hd' : d + 1 ≤ t := hd.trans (Nat.div_le_self t (k + 1))
      exact hp (by omega) (by omega)
    rw [tsum_eq_sum hsupp, Finset.sum_product]
    have hk_eq : ∀ k ∈ Finset.range t,
        (∑ d ∈ Finset.range t, trunc t (k, d)) =
          Complex.cohenRamanujanSum s (k + 1) (n : ℤ) *
            ∑ d ∈ Finset.Icc 1 (t / (k + 1)),
              (μ ((k + 1) * d) : ℂ) * (n : ℂ) / ((((k + 1) * d) ^ (2 * s) : ℕ) : ℂ) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mul_sum]
      have hbij : ∑ d ∈ Finset.range (t / (k + 1)), term (k, d) =
          ∑ d ∈ Finset.Icc 1 (t / (k + 1)),
            Complex.cohenRamanujanSum s (k + 1) (n : ℤ) *
              ((μ ((k + 1) * d) : ℂ) * (n : ℂ) / ((((k + 1) * d) ^ (2 * s) : ℕ) : ℂ)) := by
        refine Finset.sum_bij (fun d _ ↦ d + 1) ?_ ?_ ?_ ?_
        · intro d hd; rw [Finset.mem_range] at hd; exact Finset.mem_Icc.mpr ⟨by omega, hd⟩
        · intro _ _ _ _ h; omega
        · intro d hd
          rw [Finset.mem_Icc] at hd
          exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d _; dsimp only [term]; ring
      have htrunc_sum : ∑ d ∈ Finset.range t, trunc t (k, d) =
          ∑ d ∈ Finset.range (t / (k + 1)), term (k, d) := by
        rw [← Finset.sum_subset (Finset.range_mono (Nat.div_le_self t (k + 1)))]
        · refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [Finset.mem_range] at hd
          dsimp only [trunc]
          exact ite_eq_left ⟨by omega, by omega⟩
        · intro d _ hnot
          rw [Finset.mem_range] at hnot
          dsimp only [trunc]
          exact ite_eq_right fun ⟨_, hd⟩ ↦ hnot (by omega)
      rw [htrunc_sum, hbij]
    rw [Finset.sum_congr rfl hk_eq, kleeTotient_eq_finset_sum_cohenRamanujanSum hs hn ht]
    symm
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hk⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
  have htend_pt : ∀ p : ℕ × ℕ,
      Filter.Tendsto (fun t ↦ trunc t p) Filter.atTop (nhds (term p)) := by
    intro ⟨k, d⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ((k + 1) * (d + 1))] with t ht
    have hk : k + 1 ≤ t := (Nat.le_mul_of_pos_right (k + 1) (by omega)).trans ht
    have hd : d + 1 ≤ t / (k + 1) := by
      have h1 := Nat.div_le_div_right (c := k + 1) ht
      simpa only [Nat.mul_div_cancel_left (d + 1) (by omega : 0 < k + 1)] using h1
    dsimp only [trunc]
    rw [ite_eq_left ⟨hk, hd⟩]
  have htend_sum : Filter.Tendsto (fun t ↦ ∑' p : ℕ × ℕ, trunc t p)
      Filter.atTop (nhds (∑' p : ℕ × ℕ, term p)) :=
    tendsto_tsum_of_dominated_convergence hdouble_abs htend_pt
      (Filter.Eventually.of_forall fun t p ↦ by dsimp only [trunc]; split_ifs <;> simp)
  have htend_const : Filter.Tendsto (fun t ↦ ∑' p : ℕ × ℕ, trunc t p)
      Filter.atTop (nhds (ArithmeticFunction.kleeTotient s n : ℂ)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop n] with t ht
      exact (htrunc_eq t ht).symm)
  have hklee_double : (ArithmeticFunction.kleeTotient s n : ℂ) = ∑' p : ℕ × ℕ, term p :=
    tendsto_nhds_unique htend_const htend_sum
  have hre : 1 < (((2 * s : ℕ) : ℂ)).re := by norm_cast; omega
  have hzeta0 : riemannZeta ((2 * s : ℕ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow_sum : ∀ k : ℕ, ∑' d : ℕ, term (k, d) =
      ((n : ℂ) / riemannZeta ((2 * s : ℕ) : ℂ)) * ((μ (k + 1) : ℂ) /
        (ArithmeticFunction.jordanTotient (2 * s) (k + 1) : ℂ) *
        Complex.cohenRamanujanSum s (k + 1) (n : ℤ)) := by
    intro k
    have hpull : (fun d : ℕ ↦ term (k, d)) = fun d : ℕ ↦
        (Complex.cohenRamanujanSum s (k + 1) (n : ℤ) * (n : ℂ) /
          (((k + 1) ^ (2 * s) : ℕ) : ℂ)) *
        ((μ ((k + 1) * (d + 1)) : ℂ) / (((d + 1) ^ (2 * s) : ℕ) : ℂ)) := by
      ext d
      dsimp only [term]
      rw [mul_pow, Nat.cast_mul]
      ring
    have hram := (ramanujan_eq_9_5 hs (by omega : 1 ≤ k + 1)).2
    have hks0 : (((k + 1) ^ (2 * s) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero (2 * s) (by omega))
    have hj0 : (ArithmeticFunction.jordanTotient (2 * s) (k + 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ArithmeticFunction.jordanTotient_pos (by omega) (by omega)).ne'
    rw [hpull, tsum_mul_left, hram]
    field_simp [hks0, hj0, hzeta0]
  have habs_k : Summable (fun k : ℕ ↦ ‖(μ (k + 1) : ℂ) /
      (ArithmeticFunction.jordanTotient (2 * s) (k + 1) : ℂ) *
      Complex.cohenRamanujanSum s (k + 1) (n : ℤ)‖) := by
    have hrows_norm : Summable (fun k : ℕ ↦ ∑' d : ℕ, ‖term (k, d)‖) := hdouble_abs.prod
    refine (hrows_norm.mul_left ‖riemannZeta ((2 * s : ℕ) : ℂ) / (n : ℂ)‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have heq_k : (μ (k + 1) : ℂ) /
          (ArithmeticFunction.jordanTotient (2 * s) (k + 1) : ℂ) *
          Complex.cohenRamanujanSum s (k + 1) (n : ℤ) =
        (riemannZeta ((2 * s : ℕ) : ℂ) / (n : ℂ)) * ∑' d : ℕ, term (k, d) := by
      rw [hrow_sum k]
      field_simp [hzeta0, hn0]
    have hterm_k_abs : Summable (fun d : ℕ ↦ ‖term (k, d)‖) := hdouble_abs.prod_factor k
    rw [heq_k, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_k_abs) (norm_nonneg _)
  refine ⟨habs_k, ?_⟩
  rw [hklee_double, hdouble_sum.tsum_prod]
  simp_rw [hrow_sum, tsum_mul_left]
  field_simp [hzeta0, hn0]

end RamanujanAndKleeSeries

end Papers.arxiv_2312_05938

