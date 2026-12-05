module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, "Prime Hasse principles via
   Diophantine second moments", arXiv:2304.08674, https://arxiv.org/abs/2304.08674, DOI:
   https://doi.org/10.56994/JAMR.003.001.001. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.SelbergMultiplicative
public import PaperLib.NumberTheory.SmoothNumbers.Basic
public import Papers.arxiv_2304_08674.LocalSingularSeries

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Chebyshev
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Chebyshev Prime Bounds, Reciprocal-Divisor Selberg Sieve, and Prime-Power Local Sums

Auxiliary analytic and arithmetic inputs supporting the prime-moment estimates in Section 3.2 of
Victor Y. Wang, *Prime Hasse principles via Diophantine second moments* (`arXiv:2304.08674v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_08674.exists_pos_card_primes_le`,
  `Papers.arxiv_2304_08674.exists_pos_le_card_primes`.
- `Papers.arxiv_2304_08674.sum_range_prime_normedLocalExpSum`,
  `Papers.arxiv_2304_08674.sum_range_filter_dvd_coprime`.
- `Papers.arxiv_2304_08674.reciprocalDivisorSieve`,
  `Papers.arxiv_2304_08674.reciprocalDivisorSieve_prodPrimes`,
  `Papers.arxiv_2304_08674.reciprocalDivisorSieve_nu_apply`,
  `Papers.arxiv_2304_08674.reciprocalDivisorSieve_selbergTerms_eq_inv_totient`,
  `Papers.arxiv_2304_08674.exists_pos_mul_log_le_reciprocalDivisorSieve_selbergSum`.
- `Papers.arxiv_2304_08674.sum_range_prime_pow_prod_normedLocalExpSum_eq_zero`,
  `Papers.arxiv_2304_08674.abs_avg_prime_pow_prod_normedLocalExpSum_le`,
  `Papers.arxiv_2304_08674.selbergLocalFactor_prime_pow_le`.
- `Papers.arxiv_2304_08674.exists_pos_const_pow_primeFactors_le`,
  `Papers.arxiv_2304_08674.exists_pos_card_radicalSmoothIcc_le`,
  `Papers.arxiv_2304_08674.sum_Icc_inv_le_one_add_log`,
  `Papers.arxiv_2304_08674.sum_abs_sum_pow_le`.

## Source correspondence

* `arXiv:2304.08674v1` (`main.tex`, Section 3.2):
  prime-counting, Selberg-sieve, and local prime-power moment estimates for prime-indexed moments.

## Formalization Notes

None.
-/

public section

open Complex Diophantine Filter Finset Function
open scoped Topology

namespace Papers.arxiv_2304_08674

/-! ### 1. Chebyshev Prime-Counting Bounds -/

private lemma card_filter_prime_Icc_eq_primeCounting (A : ℕ) :
    ((Finset.Icc 1 A).filter Nat.Prime).card = Nat.primeCounting A := by
  have heq : (Finset.Icc 1 A).filter Nat.Prime = (Finset.range (A + 1)).filter Nat.Prime := by
    ext p; simp only [mem_filter, mem_Icc, mem_range]
    exact ⟨fun ⟨⟨_, h⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le h, hp⟩,
      fun ⟨h, hp⟩ ↦ ⟨⟨hp.pos, Nat.lt_succ_iff.mp h⟩, hp⟩⟩
  rw [heq, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- Chebyshev upper bound $\#(\{1, \dots, A\} \cap \mathbb{P}) \le C A / \log A$ for $A \ge 2$. -/
theorem exists_pos_card_primes_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℕ}, 2 ≤ A →
      (((Finset.Icc 1 A).filter Nat.Prime).card : ℝ) ≤ C * (A : ℝ) / Real.log (A : ℝ) := by
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨2 * Real.log 4 + 2, by positivity, fun {A} hA ↦ ?_⟩
  have hA1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hA0 : (0 : ℝ) < (A : ℝ) := by linarith
  have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos hA1
  have hsq : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA0
  have hlsq : Real.log (Real.sqrt (A : ℝ)) = Real.log (A : ℝ) / 2 := Real.log_sqrt hA0.le
  have hpi := Chebyshev.pi_le_log4_mul_div hA1
  rw [Nat.floor_natCast, ← card_filter_prime_Icc_eq_primeCounting A, hlsq] at hpi
  have ht1 : Real.log 4 * (A : ℝ) / (Real.log (A : ℝ) / 2) =
      2 * Real.log 4 * (A : ℝ) / Real.log (A : ℝ) := by have := hlogA.ne'; field_simp
  have ht2 : Real.sqrt (A : ℝ) ≤ 2 * (A : ℝ) / Real.log (A : ℝ) := by
    have hlog_le : Real.log (A : ℝ) ≤ 2 * Real.sqrt (A : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsq; rw [hlsq] at this; linarith
    rw [le_div_iff₀ hlogA]
    exact (mul_le_mul_of_nonneg_left hlog_le hsq.le).trans_eq
      (by rw [← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc, Real.mul_self_sqrt hA0.le])
  rw [ht1] at hpi; rw [add_mul, add_div]; linarith

/-- Chebyshev lower bound $c A / \log A \le \#(\{1, \dots, A\} \cap \mathbb{P})$ for $A \ge 2$. -/
theorem exists_pos_le_card_primes :
    ∃ c : ℝ, 0 < c ∧ ∀ {A : ℕ}, 2 ≤ A →
      c * (A : ℝ) / Real.log (A : ℝ) ≤ (((Finset.Icc 1 A).filter Nat.Prime).card : ℝ) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 2, by positivity, fun {A} hA ↦ ?_⟩
  rw [card_filter_prime_Icc_eq_primeCounting A]
  by_cases hA4 : 4 ≤ A
  · have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
    exact ((div_le_div_iff_of_pos_right hlogA).mpr (by nlinarith)).trans
      (Chebyshev.pi_ge_of_four_le hA4)
  · rcases (by omega : A = 2 ∨ A = 3) with rfl | rfl
    · rw [show Nat.primeCounting 2 = 1 by decide]; push_cast
      have := hlog2.ne'; field_simp; linarith
    · rw [show Nat.primeCounting 3 = 2 by decide]; push_cast
      have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
      have h23 : Real.log (2 : ℝ) ≤ Real.log (3 : ℝ) := Real.log_le_log (by norm_num) (by norm_num)
      rw [div_le_iff₀ hlog3]; linarith

/-! ### 2. Multiplicativity, Prime Cancellation, and CRT Divisibility Averaging -/

private lemma sum_range_modAddExp_mul (m : ℕ) [NeZero m] (b : ℤ) :
    ∑ x ∈ range m, GaussSum.modAddExp (m : ℤ) (b * (x : ℤ)) =
      if (m : ℤ) ∣ b then (m : ℂ) else 0 := by
  rw [(Finset.sum_bij (fun (x : ZMod m) _ ↦ x.val) (fun x _ ↦ mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ h ↦ ZMod.val_injective m h)
      (fun k hk ↦ ⟨(k : ZMod m), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hk)⟩)
      fun _ _ ↦ rfl).symm]
  simp_rw [show ∀ x : ZMod m, GaussSum.modAddExp (m : ℤ) (b * (x.val : ℤ)) =
      ZMod.stdAddChar (x * (b : ZMod m)) from fun x ↦ by
    rw [GaussSum.modAddExp_natCast_eq_stdAddChar]; congr 1; simp [mul_comm]]
  rw [AddChar.sum_mulShift (b : ZMod m) (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  by_cases h0 : (b : ZMod m) = 0
  · simp [h0, (ZMod.intCast_zmod_eq_zero_iff_dvd b m).mp h0]
  · simp [h0, mt (ZMod.intCast_zmod_eq_zero_iff_dvd b m).mpr h0]

/-- Complete cancellation $\sum_{b < p} T^\natural_b(p) = 0$ for every prime $p$. -/
theorem sum_range_prime_normedLocalExpSum {p : ℕ} (hp : p.Prime) :
    ∑ b ∈ Finset.range p, normedLocalExpSum (b : ℤ) p = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hloc : ∑ b ∈ range p, localExpSum (b : ℤ) p = 0 := by
    apply Complex.ofReal_injective; push_cast
    simp_rw [localExpSum_eq_sum_cubicExpSum]; rw [sum_comm]
    refine sum_eq_zero fun u hu ↦ ?_; rw [← sum_mul]
    have hndvd : ¬ ((p : ℤ) ∣ -(u : ℤ)) := fun hdiv ↦
      hp.not_dvd_one ((mem_filter.mp hu).2.gcd_eq_one ▸
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (dvd_neg.mp hdiv)) (dvd_refl p))
    have hinner := sum_range_modAddExp_mul p (-(u : ℤ))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndvd] at hinner
    rw [hinner, zero_mul]
  simp_rw [normedLocalExpSum_def, ← mul_sum, hloc, mul_zero]

private lemma sum_filter_dvd_range {d m : ℕ} (hd : 0 < d) (g : ℕ → ℝ) :
    ∑ b ∈ (Finset.range (d * m)).filter (d ∣ ·), g b = ∑ t ∈ Finset.range m, g (d * t) := by
  refine (sum_bij (fun t _ ↦ d * t)
    (fun t ht ↦ mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hd).mpr (mem_range.mp ht)),
      Nat.dvd_mul_right d t⟩)
    (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left hd heq) ?_ fun _ _ ↦ rfl).symm
  intro b hb; obtain ⟨hblt, t, rfl⟩ := mem_filter.mp hb
  exact ⟨t, mem_range.mpr ((Nat.mul_lt_mul_left hd).mp (mem_range.mp hblt)), rfl⟩

private lemma sum_range_mul_mod (k m : ℕ) (g : ℕ → ℝ) :
    ∑ t ∈ Finset.range (k * m), g (t % m) = (k : ℝ) * ∑ s ∈ Finset.range m, g s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    have h : ∑ s ∈ range m, g ((k * m + s) % m) = ∑ s ∈ range m, g s :=
      sum_congr rfl fun s hs ↦ by rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (mem_range.mp hs)]
    rw [h]; push_cast; ring

/-- Divisibility-filtered averaging reduction for an $M$-periodic function $f : \mathbb{Z} \to
\mathbb{R}$ when $k \mid M$ and $\gcd(l, M) = 1$. -/
theorem sum_range_filter_dvd_coprime {k l M : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hM : 1 ≤ M)
    (hkM : k ∣ M) (hlM : Nat.Coprime l M) (f : ℤ → ℝ)
    (hf : ∀ a₁ a₂ : ℤ, a₁ ≡ a₂ [ZMOD M] → f a₁ = f a₂) :
    ((k * l * M : ℕ) : ℝ)⁻¹ *
        ∑ b ∈ (Finset.range (k * l * M)).filter (k * l ∣ ·), f (b : ℤ) =
      (l : ℝ)⁻¹ * ((M : ℝ)⁻¹ * ∑ x ∈ (Finset.range M).filter (k ∣ ·), f (x : ℤ)) := by
  set M' := M / k
  have hM_eq : k * M' = M := Nat.mul_div_cancel' hkM
  have hM'_pos : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM hkM) hk
  have hlM' : Nat.Coprime l M' := hlM.coprime_dvd_right (Nat.div_dvd_of_dvd hkM)
  rw [sum_filter_dvd_range (mul_pos hk hl) (fun b ↦ f (b : ℤ))]
  have hmod_red : ∑ t ∈ range M, f ((k * l * t : ℕ) : ℤ) =
      (k : ℝ) * ∑ s ∈ range M', f ((k * l * s : ℕ) : ℤ) := by
    rw [← hM_eq, ← sum_range_mul_mod k M' (fun s ↦ f ((k * l * s : ℕ) : ℤ))]
    refine sum_congr rfl fun t _ ↦ hf _ _ ?_
    have hm := Nat.ModEq.mul_left' k ((Nat.mod_modEq t M').symm.mul_left l)
    rw [hM_eq, ← mul_assoc, ← mul_assoc] at hm; exact_mod_cast hm
  have hperm : ∑ s ∈ range M', f ((k * l * s : ℕ) : ℤ) =
      ∑ s ∈ range M', f ((k * s : ℕ) : ℤ) := by
    let g : ℕ → ℕ := fun s ↦ (l * s) % M'
    have hmaps : Set.MapsTo g (range M' : Set ℕ) (range M' : Set ℕ) := fun s _ ↦ by
      simp [g, Nat.mod_lt _ hM'_pos]
    have hinj : Set.InjOn g (range M' : Set ℕ) := fun s₁ hs₁ s₂ hs₂ heq ↦ by
      have hmod' := Nat.ModEq.cancel_left_of_coprime hlM'.symm (heq : l * s₁ ≡ l * s₂ [MOD M'])
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hs₁),
        Nat.mod_eq_of_lt (mem_range.mp hs₂)] at hmod'
    have hsurj := Finset.surjOn_of_injOn_of_card_le g hmaps hinj le_rfl
    refine sum_bij (fun s _ ↦ g s) (fun s hs ↦ hmaps hs) (fun _ hs₁ _ hs₂ h ↦ hinj hs₁ hs₂ h)
      (fun r hr ↦ by obtain ⟨s, hs, hgs⟩ := hsurj hr; exact ⟨s, hs, hgs⟩) fun s _ ↦ hf _ _ ?_
    have hmod := Nat.ModEq.mul_left' k (Nat.mod_modEq (l * s) M').symm
    rw [hM_eq, ← mul_assoc] at hmod; exact_mod_cast hmod
  rw [hmod_red, hperm, ← sum_filter_dvd_range hk (fun x ↦ f (x : ℤ)), hM_eq]
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp

/-! ### 3. Reciprocal-Divisor Selberg `BoundingSieve` API -/

/-- Reciprocal-divisor `BoundingSieve` with local density $\nu(d) = 1/d$ on a squarefree modulus
$P$. -/
noncomputable def reciprocalDivisorSieve (P : ℕ) (hP : Squarefree P) : BoundingSieve where
  support := ∅
  prodPrimes := P
  prodPrimes_squarefree := hP
  weights := fun _ ↦ 0
  weights_nonneg := fun _ ↦ le_rfl
  totalMass := 0
  nu := ArithmeticFunction.prodPrimeFactors (fun n : ℕ ↦ 1 / (n : ℝ))
  nu_mult := by arith_mult
  nu_pos_of_prime p hp _ := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact div_pos one_pos (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime p hp _ := by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact (div_lt_one (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)

/-- The modulus field of `reciprocalDivisorSieve P hP` is `P`. -/
@[simp] theorem reciprocalDivisorSieve_prodPrimes (P : ℕ) (hP : Squarefree P) :
    (reciprocalDivisorSieve P hP).prodPrimes = P := by rfl

/-- Evaluation of the density `(reciprocalDivisorSieve P hP).nu d = (d : ℝ)⁻¹` on divisors
$d \mid P$. -/
theorem reciprocalDivisorSieve_nu_apply {P : ℕ} (hP : Squarefree P) {d : ℕ} (hd : d ∣ P) :
    (reciprocalDivisorSieve P hP).nu d = (d : ℝ)⁻¹ := by
  have hd_sq : Squarefree d := hP.squarefree_of_dvd hd
  change ArithmeticFunction.prodPrimeFactors (fun n : ℕ ↦ 1 / (n : ℝ)) d = (d : ℝ)⁻¹
  rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
  simp_rw [one_div]
  rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]

private lemma reciprocalDivisorSieve_selbergTerms_eq_prod {P : ℕ} (hP : Squarefree P)
    {l : ℕ} (hl : l ∣ P) :
    (reciprocalDivisorSieve P hP).selbergTerms l =
      ∏ p ∈ l.primeFactors, ((1 / (p : ℝ)) / (1 - 1 / (p : ℝ))) := by
  have hl_sq : Squarefree l := hP.squarefree_of_dvd hl
  have hnu : (reciprocalDivisorSieve P hP).nu l = ∏ p ∈ l.primeFactors, (1 / (p : ℝ)) := by
    change ArithmeticFunction.prodPrimeFactors (fun n : ℕ ↦ 1 / (n : ℝ)) l = _
    rw [ArithmeticFunction.prodPrimeFactors_apply hl_sq.ne_zero]
  rw [BoundingSieve.selbergTerms_apply, hnu, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  rw [reciprocalDivisorSieve_nu_apply hP ((Nat.dvd_of_mem_primeFactors hp).trans hl),
    one_div, div_eq_mul_inv]

/-- Evaluation of the Selberg terms `(reciprocalDivisorSieve P hP).selbergTerms l = (φ(l) : ℝ)⁻¹`
on divisors $l \mid P$. -/
theorem reciprocalDivisorSieve_selbergTerms_eq_inv_totient {P : ℕ} (hP : Squarefree P)
    {l : ℕ} (hl : l ∣ P) :
    (reciprocalDivisorSieve P hP).selbergTerms l = (Nat.totient l : ℝ)⁻¹ := by
  have hl_sq : Squarefree l := hP.squarefree_of_dvd hl
  rw [reciprocalDivisorSieve_selbergTerms_eq_prod hP hl,
    Nat.totient_eq_prod_factorization hl_sq.ne_zero, Finsupp.prod, Nat.support_factorization,
    Nat.cast_prod, ← Finset.prod_inv_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hfac1 : l.factorization p = 1 :=
    le_antisymm ((Nat.squarefree_iff_factorization_le_one hl_sq.ne_zero).mp hl_sq p)
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization l ▸ hp)))
  rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hp_pr.pos, Nat.cast_one]
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
  have : (p : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp_pr.two_le]
  field_simp

/-- Logarithmic lower bound $c \log z \le (reciprocalDivisorSieve P hP).selbergSum z$ when $P$ is
odd, squarefree, and divisible by all odd primes below $z$. -/
theorem exists_pos_mul_log_le_reciprocalDivisorSieve_selbergSum :
    ∃ c : ℝ, 0 < c ∧ ∀ {P : ℕ} (hP : Squarefree P), ¬ 2 ∣ P →
      ∀ {z : ℕ}, 2 ≤ z → (∀ p : ℕ, p.Prime → p < z → p ≠ 2 → p ∣ P) →
        c * Real.log (z : ℝ) ≤ (reciprocalDivisorSieve P hP).selbergSum z := by
  obtain ⟨c, hc_pos, hc⟩ := Nat.hasSelbergPrimeDensity_inv_nat.exists_pos_mul_log_le_sum_selberg
    (S := {2}) (by simp [Nat.prime_two])
  refine ⟨c, hc_pos, fun {P} hP h2P {z} hz hPz ↦ ?_⟩
  refine (hc hP (by simpa using h2P) (fun _ hd ↦ reciprocalDivisorSieve_selbergTerms_eq_prod hP hd)
    (z := (z : ℝ)) (by exact_mod_cast (by omega : 1 ≤ z))
    fun p hp hpz hp2 ↦ hPz p hp (by exact_mod_cast hpz) (by simpa using hp2)).trans ?_
  rw [BoundingSieve.selbergSum_def, reciprocalDivisorSieve_prodPrimes]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_) fun d hd _ ↦
    ((reciprocalDivisorSieve P hP).selbergTerms_pos
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)).le
  rcases mem_filter.mp hd with ⟨hdP, hdz⟩
  exact mem_filter.mpr ⟨hdP, le_of_lt (by exact_mod_cast hdz)⟩

/-! ### 4. Local Prime-Power Selberg Factor Bounds -/

private lemma exists_unique_of_sum_add_eq_one {r : ℕ} (a b : Fin r → ℕ)
    (he : ∑ i : Fin r, (a i + b i) = 1) :
    ∃ i₀ : Fin r, ((a i₀ = 1 ∧ b i₀ = 0) ∨ (a i₀ = 0 ∧ b i₀ = 1)) ∧
      ∀ j ≠ i₀, a j = 0 ∧ b j = 0 := by
  obtain ⟨i₀, _, hi₀⟩ := exists_ne_zero_of_sum_ne_zero (s := (univ : Finset (Fin r)))
    (f := fun i ↦ a i + b i) (by omega)
  have hi₀_le := single_le_sum (fun i _ ↦ Nat.zero_le (a i + b i)) (mem_univ i₀)
  refine ⟨i₀, by omega, fun j hj ↦ ?_⟩
  have hsplit := Finset.add_sum_erase univ (fun i ↦ a i + b i) (mem_univ i₀)
  have hj_le := single_le_sum (fun i _ ↦ Nat.zero_le (a i + b i)) (mem_erase.mpr ⟨hj, mem_univ j⟩)
  omega

private lemma prod_normedLocalExpSum_eq_single_of_sum_eq_one {r p : ℕ} (a b : Fin r → ℕ)
    (he : ∑ i : Fin r, (a i + b i) = 1) (x : ℤ) :
    (∏ i : Fin r, normedLocalExpSum x (p ^ a i) * normedLocalExpSum x (p ^ b i)) =
      normedLocalExpSum x p := by
  obtain ⟨i₀, hi₀, hj_zero⟩ := exists_unique_of_sum_add_eq_one a b he
  rw [← Finset.mul_prod_erase univ _ (mem_univ i₀),
    prod_eq_one fun j hj ↦ by obtain ⟨h1, h2⟩ := hj_zero j (ne_of_mem_erase hj); simp [h1, h2],
    mul_one]
  rcases hi₀ with ⟨h1, h0⟩ | ⟨h0, h1⟩ <;> simp [h1, h0]

/-- Complete prime cancellation for a product of prime-power normalized exponential sums whose
total exponent is $1$. -/
theorem sum_range_prime_pow_prod_normedLocalExpSum_eq_zero {r p : ℕ} (hp : p.Prime)
    (a b : Fin r → ℕ) (he : ∑ i : Fin r, (a i + b i) = 1) :
    ∑ x ∈ Finset.range p,
      (∏ i : Fin r, normedLocalExpSum (x : ℤ) (p ^ a i) * normedLocalExpSum (x : ℤ) (p ^ b i)) =
        0 := by
  simp_rw [prod_normedLocalExpSum_eq_single_of_sum_eq_one a b he]
  exact sum_range_prime_normedLocalExpSum hp

private lemma abs_prod_normedLocalExpSum_prime_pow_le {r p : ℕ} (hp : p.Prime)
    (a b : Fin r → ℕ) (x : ℤ) :
    |∏ i : Fin r, normedLocalExpSum x (p ^ a i) * normedLocalExpSum x (p ^ b i)| ≤
      27 ^ (2 * r) * ∏ i : Fin r,
        ((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
  have hpt (k : ℕ) : |normedLocalExpSum x (p ^ k)| ≤
      27 * ((cubefullPart (p ^ k) * (p ^ k) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
    have h27 : (27 : ℝ) ^ (p ^ k).primeFactors.card ≤ 27 := by
      rcases eq_or_ne k 0 with rfl | hk; · simp
      rw [Nat.primeFactors_prime_pow hk hp, card_singleton, pow_one]
    exact (abs_normedLocalExpSum_le_mul_cubefullPart x (Nat.one_le_pow k p hp.pos)).trans
      (mul_le_mul_of_nonneg_right h27 (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [Finset.abs_prod]
  calc ∏ i : Fin r, |normedLocalExpSum x (p ^ a i) * normedLocalExpSum x (p ^ b i)|
      ≤ ∏ i : Fin r, (27 * ((cubefullPart (p ^ a i) * (p ^ a i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) *
          (27 * ((cubefullPart (p ^ b i) * (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hpt (a i)) (hpt (b i)) (abs_nonneg _) (by positivity)
    _ = ∏ i : Fin r, ((27 : ℝ) ^ 2 *
          (((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2))) := prod_congr rfl fun i _ ↦ by
        simp_rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
    _ = 27 ^ (2 * r) * ∏ i : Fin r,
          ((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]

private lemma card_filter_dvd_range_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    ((Finset.range (p ^ e)).filter (p ∣ ·)).card = p ^ (e - 1) := by
  rw [show p ^ e = p * p ^ (e - 1) by conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']]
  exact (card_bij (fun v _ ↦ p * v)
    (fun v hv ↦ mem_filter.mpr
      ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp.pos).mpr (mem_range.mp hv)), dvd_mul_right p v⟩)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hp.pos h) fun x hx ↦ by
      obtain ⟨hx_lt, k, rfl⟩ := mem_filter.mp hx
      exact ⟨k, mem_range.mpr ((Nat.mul_lt_mul_left hp.pos).mp (mem_range.mp hx_lt)), rfl⟩)
    |>.symm.trans (card_range _)

/-- Prime-power average bound for products of normalized local exponential sums when the total
exponent is at least $2$. -/
theorem abs_avg_prime_pow_prod_normedLocalExpSum_le {r p : ℕ} (hp : p.Prime)
    (a b : Fin r → ℕ) (he : 2 ≤ ∑ i : Fin r, (a i + b i)) :
    |((p ^ (∑ i : Fin r, (a i + b i)) : ℕ) : ℝ)⁻¹ *
        ∑ x ∈ Finset.range (p ^ (∑ i : Fin r, (a i + b i))),
          (∏ i : Fin r,
            normedLocalExpSum (x : ℤ) (p ^ a i) * normedLocalExpSum (x : ℤ) (p ^ b i))| ≤
      (3 * 27 ^ (2 * r) + 8 ^ (2 * r)) *
        (∏ i : Fin r,
          ((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) / (p : ℝ) := by
  set e := ∑ i : Fin r, (a i + b i)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpe_pos : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.mpr (pow_pos hp.pos e)
  have he1 : 1 ≤ e := by omega
  set ProdTerm : ℝ := ∏ i : Fin r,
    ((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
      ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
  set T : ℤ → ℝ := fun x ↦
    ∏ i : Fin r, normedLocalExpSum x (p ^ a i) * normedLocalExpSum x (p ^ b i)
  refine (by rw [abs_mul, abs_of_pos (inv_pos.mpr hpe_pos)]
             exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity) :
    |((p ^ e : ℕ) : ℝ)⁻¹ * ∑ x ∈ range (p ^ e), T (x : ℤ)| ≤
      ((p ^ e : ℕ) : ℝ)⁻¹ * ∑ x ∈ range (p ^ e), |T (x : ℤ)|).trans ?_
  let S₁ := (range (p ^ e)).filter (fun x : ℕ ↦ (p : ℤ) ∣ 3 * (x : ℤ))
  let S₂ := (range (p ^ e)).filter (fun x : ℕ ↦ ¬ ((p : ℤ) ∣ 3 * (x : ℤ)))
  have hpe_split : p ^ e = p * p ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
  have hcard_dvd : S₁.card ≤ 3 * p ^ (e - 1) := by
    by_cases hp3 : p = 3
    · exact (card_filter_le _ _).trans_eq (by rw [card_range, hpe_split, hp3])
    · refine (card_le_card (t := (range (p ^ e)).filter (p ∣ ·)) fun x hx ↦ ?_).trans
        (by rw [card_filter_dvd_range_prime_pow hp he1]; omega)
      rw [mem_filter] at hx ⊢; refine ⟨hx.1, ?_⟩
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hx.2 with h3 | hpx
      · exact absurd (((Nat.dvd_prime Nat.prime_three).mp
          (by exact_mod_cast h3)).resolve_left hp.ne_one) hp3
      · exact Int.natCast_dvd_natCast.mp hpx
  have hterm1 : ((p ^ e : ℕ) : ℝ)⁻¹ * ∑ x ∈ S₁, |T (x : ℤ)| ≤
      (3 * 27 ^ (2 * r)) * ProdTerm / (p : ℝ) := by
    have hsum : ∑ x ∈ S₁, |T (x : ℤ)| ≤ ((3 * p ^ (e - 1) : ℕ) : ℝ) * (27 ^ (2 * r) * ProdTerm) :=
      ((sum_le_sum (s := S₁) fun x _ ↦
          abs_prod_normedLocalExpSum_prime_pow_le hp a b (x : ℤ)).trans_eq
        (by rw [sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hcard_dvd) (by positivity))
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    have : ((p ^ (e - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
    have : (p : ℝ) ≠ 0 := hp_pos.ne'
    rw [hpe_split]; push_cast; field_simp
  have hterm2_pt : ∀ x ∈ S₂, |T (x : ℤ)| ≤ (8 : ℝ) ^ (2 * r) := fun x hx ↦ by
    have hndvd := (mem_filter.mp hx).2; rw [Finset.abs_prod]
    by_cases hbig : ∃ i : Fin r, 2 ≤ a i ∨ 2 ≤ b i
    · obtain ⟨i₀, hi₀⟩ := hbig
      rw [prod_eq_zero (mem_univ i₀) (by
        rw [abs_mul]; rcases hi₀ with ha2 | hb2
        · rw [normedLocalExpSum_prime_pow_eq_zero hp ha2 fun h ↦
            hndvd ((dvd_pow_self (p : ℤ) (by omega)).trans h), abs_zero, zero_mul]
        · rw [normedLocalExpSum_prime_pow_eq_zero hp hb2 fun h ↦
            hndvd ((dvd_pow_self (p : ℤ) (by omega)).trans h), abs_zero, mul_zero])]; positivity
    · push Not at hbig
      have hsmall (k : ℕ) (hk : k < 2) : |normedLocalExpSum (x : ℤ) (p ^ k)| ≤ 8 := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl; · simp
        rw [pow_one]
        linarith [abs_normedLocalExpSum_prime_le_of_not_dvd hp hndvd,
          Real.rpow_le_one_of_one_le_of_nonpos
            (by exact_mod_cast hp.pos : (1 : ℝ) ≤ p) (by norm_num : (-1 / 2 : ℝ) ≤ 0)]
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (8 : ℝ) * 8) (fun _ _ ↦ abs_nonneg _)
        fun i _ ↦ ?_).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin, ← sq, ← pow_mul])
      rw [abs_mul]; exact mul_le_mul (hsmall (a i) (hbig i).1)
        (hsmall (b i) (hbig i).2) (abs_nonneg _) (by positivity)
  have hprod_ge_p : (p : ℝ) ≤ ProdTerm := calc
    (p : ℝ) = ((p ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
      _ ≤ ((p ^ e : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.pow_le_pow_right hp.pos he) (by norm_num)
      _ = ∏ i : Fin r, ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), ← Nat.cast_prod]
          congr 2; simp_rw [← pow_add, prod_pow_eq_pow_sum]; rfl
      _ ≤ ProdTerm := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
          le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.one_le_rpow
            (by exact_mod_cast mul_pos (cubefullPart_pos _) (cubefullPart_pos _)) (by norm_num))
  have hterm2 : ((p ^ e : ℕ) : ℝ)⁻¹ * ∑ x ∈ S₂, |T (x : ℤ)| ≤
      (8 : ℝ) ^ (2 * r) * ProdTerm / (p : ℝ) := by
    have hsum : ∑ x ∈ S₂, |T (x : ℤ)| ≤ ((p ^ e : ℕ) : ℝ) * (8 : ℝ) ^ (2 * r) :=
      (sum_le_sum hterm2_pt).trans (by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)) (by positivity))
    exact ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hpe_pos.ne', one_mul])).trans
      ((le_div_iff₀ hp_pos).mpr (mul_le_mul_of_nonneg_left hprod_ge_p (by positivity)))
  rw [← sum_filter_add_sum_filter_not (range (p ^ e)) (fun x : ℕ ↦ (p : ℤ) ∣ 3 * (x : ℤ)), mul_add]
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

/-- Combined local prime-power Selberg factor bound for an odd prime $p \ge 3$ and total exponent
$e = \sum_i (a_i + b_i) \ge 1$. -/
theorem selbergLocalFactor_prime_pow_le {r p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (a b : Fin r → ℕ) (he : 1 ≤ ∑ i : Fin r, (a i + b i)) :
    let e := ∑ i : Fin r, (a i + b i)
    let T : ℤ → ℝ := fun x ↦
      ∏ i : Fin r, normedLocalExpSum x (p ^ a i) * normedLocalExpSum x (p ^ b i)
    let β : ℝ := ((p ^ e : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (p ^ e), T (x : ℤ)
    let α : ℝ := (p : ℝ) * ((p ^ e : ℕ) : ℝ)⁻¹ *
      ∑ x ∈ (Finset.range (p ^ e)).filter (p ∣ ·), T (x : ℤ)
    |β| + 2 * |α - β| / ((p : ℝ) - 1) + |((p : ℝ) - 2) * α + β| / ((p : ℝ) - 1) ^ 2 ≤
      (24 + 13 * 27 ^ (2 * r) + 3 * 8 ^ (2 * r)) *
        (∏ i : Fin r,
          ((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) / (p : ℝ) := by
  intro e T β α
  set ProdTerm : ℝ := ∏ i : Fin r,
    ((cubefullPart (p ^ a i) * cubefullPart (p ^ b i) : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
      ((p ^ a i * p ^ b i : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
  have hProd_nn : 0 ≤ ProdTerm := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hlin : |β| + 2 * |α - β| / ((p : ℝ) - 1) +
      |((p : ℝ) - 2) * α + β| / ((p : ℝ) - 1) ^ 2 ≤ 3 * |β| + (4 / (p : ℝ)) * |α| := by
    have h1 : 2 * |α - β| / ((p : ℝ) - 1) ≤ 2 * (|α| + |β|) / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_sub α β) (by norm_num)) hp1_pos.le
    have h2 : |((p : ℝ) - 2) * α + β| / ((p : ℝ) - 1) ^ 2 ≤
        (((p : ℝ) - 2) * |α| + |β|) / ((p : ℝ) - 1) ^ 2 :=
      div_le_div_of_nonneg_right ((abs_add_le _ _).trans_eq
        (by rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ p - 2)])) (sq_nonneg _)
    have hcβ : 1 + 2 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) ^ 2 ≤ 3 := by
      have := (div_le_one hp1_pos).mpr (by linarith : (2 : ℝ) ≤ p - 1)
      have := (div_le_one (sq_pos_of_pos hp1_pos)).mpr (by nlinarith : (1 : ℝ) ≤ (p - 1) ^ 2)
      linarith
    have hcα : 2 / ((p : ℝ) - 1) + ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 ≤ 4 / (p : ℝ) := by
      rw [show 2 / ((p : ℝ) - 1) + ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 =
          (3 * (p : ℝ) - 4) / ((p : ℝ) - 1) ^ 2 by have := hp1_pos.ne'; field_simp; ring,
        div_le_div_iff₀ (sq_pos_of_pos hp1_pos) hp_pos]; nlinarith
    calc |β| + 2 * |α - β| / ((p : ℝ) - 1) + |((p : ℝ) - 2) * α + β| / ((p : ℝ) - 1) ^ 2
        ≤ |β| + 2 * (|α| + |β|) / ((p : ℝ) - 1) +
            (((p : ℝ) - 2) * |α| + |β|) / ((p : ℝ) - 1) ^ 2 := by linarith
      _ = (1 + 2 / ((p : ℝ) - 1) + 1 / ((p : ℝ) - 1) ^ 2) * |β| +
            (2 / ((p : ℝ) - 1) + ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) * |α| := by ring
      _ ≤ 3 * |β| + (4 / (p : ℝ)) * |α| :=
          add_le_add (mul_le_mul_of_nonneg_right hcβ (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hcα (abs_nonneg _))
  refine hlin.trans ?_
  rcases eq_or_lt_of_le he with he1 | he_gt1
  · have he1' : e = 1 := he1.symm
    have hβ0 : β = 0 := by
      dsimp only [β]; rw [he1', pow_one,
        sum_range_prime_pow_prod_normedLocalExpSum_eq_zero hp a b he1', mul_zero]
    have hfilt : (range p).filter (p ∣ ·) = {0} := by
      ext x; simp only [mem_filter, mem_range, mem_singleton]
      refine ⟨fun ⟨hxp, k, hk⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨hp.pos, dvd_zero p⟩⟩
      rcases eq_or_ne k 0 with rfl | hk0; · simpa using hk
      exact absurd hxp (not_lt_of_ge (hk ▸ Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hk0)))
    have hProd_eq : ProdTerm = (p : ℝ) ^ ((1 : ℝ) / 2) := by
      obtain ⟨i₀, hi₀, hj_zero⟩ := exists_unique_of_sum_add_eq_one a b he1'
      have hc1 : cubefullPart p = 1 := by simpa using cubefullPart_prime_pow hp le_rfl
      dsimp only [ProdTerm]; rw [← Finset.mul_prod_erase univ _ (mem_univ i₀),
        prod_eq_one fun j hj ↦ by obtain ⟨h1, h2⟩ := hj_zero j (ne_of_mem_erase hj); simp [h1, h2],
        mul_one]
      rcases hi₀ with ⟨h1, h0⟩ | ⟨h0, h1⟩ <;> simp [h1, h0, hc1]
    have hα_le : |α| ≤ 6 * ProdTerm := by
      rw [show α = normedLocalExpSum 0 p by
        dsimp only [α, T]; rw [he1', pow_one, hfilt, sum_singleton, Nat.cast_zero,
          prod_normedLocalExpSum_eq_single_of_sum_eq_one a b he1' 0,
          mul_inv_cancel₀ hp_pos.ne', one_mul], hProd_eq]
      exact abs_normedLocalExpSum_prime_le_of_dvd hp (dvd_zero _)
    have h1 : 3 * |β| + (4 / (p : ℝ)) * |α| ≤ 24 * ProdTerm / (p : ℝ) := by
      rw [hβ0, abs_zero, mul_zero, zero_add]
      exact (mul_le_mul_of_nonneg_left hα_le (by positivity)).trans_eq (by ring)
    refine h1.trans (div_le_div_of_nonneg_right ?_ hp_pos.le)
    have : (0 : ℝ) ≤ (13 * 27 ^ (2 * r) + 3 * 8 ^ (2 * r)) * ProdTerm := by positivity
    linarith
  · have hβ_le : |β| ≤ (3 * 27 ^ (2 * r) + 8 ^ (2 * r)) * ProdTerm / (p : ℝ) :=
      abs_avg_prime_pow_prod_normedLocalExpSum_le hp a b (Nat.succ_le_of_lt he_gt1)
    have hα_le : |α| ≤ 27 ^ (2 * r) * ProdTerm := by
      have hpe_pos : (0 : ℝ) < (p ^ e : ℕ) := Nat.cast_pos.mpr (pow_pos hp.pos e)
      have he1' : 1 ≤ e := he
      dsimp only [α]; rw [abs_mul, abs_of_pos (mul_pos hp_pos (inv_pos.mpr hpe_pos))]
      have hsum : |∑ x ∈ (range (p ^ e)).filter (p ∣ ·), T (x : ℤ)| ≤
          ((p ^ (e - 1) : ℕ) : ℝ) * (27 ^ (2 * r) * ProdTerm) :=
        (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := (range (p ^ e)).filter (p ∣ ·))
          fun x _ ↦ abs_prod_normedLocalExpSum_prime_pow_le hp a b (x : ℤ)).trans_eq (by
            rw [sum_const, nsmul_eq_mul, card_filter_dvd_range_prime_pow hp he1']))
      refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
      have : ((p ^ (e - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
      have : (p : ℝ) ≠ 0 := hp_pos.ne'
      rw [show p ^ e = p * p ^ (e - 1) by conv_lhs => rw [← Nat.sub_add_cancel he1', pow_succ']]
      push_cast; field_simp
    have h1 : 3 * |β| + (4 / (p : ℝ)) * |α| ≤
        (13 * 27 ^ (2 * r) + 3 * 8 ^ (2 * r)) * ProdTerm / (p : ℝ) :=
      (add_le_add (mul_le_mul_of_nonneg_left hβ_le (by norm_num))
        (mul_le_mul_of_nonneg_left hα_le (by positivity))).trans_eq (by ring)
    exact h1.trans (div_le_div_of_nonneg_right (by linarith) hp_pos.le)

/-! ### 5. Counting, Harmonic, and Minkowski Helpers -/

/-- Prime-factor exponential bound $B^{\omega(n)} \le C n^\eta$ for any $B > 0$ and $\eta > 0$. -/
theorem exists_pos_const_pow_primeFactors_le {B η : ℝ} (hB : 0 < B) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → B ^ n.primeFactors.card ≤ C * (n : ℝ) ^ η := by
  obtain ⟨k, hk0⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  set m := k + 1
  have hm : B ≤ (2 : ℝ) ^ m := hk0.le.trans (by
    rw [show m = k + 1 from rfl, pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k])
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (div_pos hη (Nat.cast_pos.mpr (Nat.succ_pos k)))
  refine ⟨C₀ ^ m, pow_pos hC₀_pos m, fun n hn ↦ ?_⟩
  have h2_div : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [Nat.card_divisors (by omega), ← prod_const 2]
    exact Finset.prod_le_prod fun p hp ↦ by
      have := Nat.one_le_iff_ne_zero.mpr
        (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
      omega
  calc B ^ n.primeFactors.card
      ≤ ((2 : ℝ) ^ m) ^ n.primeFactors.card := pow_le_pow_left₀ hB.le hm _
    _ = ((2 ^ n.primeFactors.card : ℕ) : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; push_cast; rfl
    _ ≤ (n.divisors.card : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h2_div) m
    _ ≤ (C₀ * (n : ℝ) ^ (η / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) (hC₀ n) m
    _ = C₀ ^ m * (n : ℝ) ^ η := by
        rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_pos k).ne')]

/-- Rankin-type counting bound $\#\mathrm{radicalSmoothIcc}(R, H) \le C R^\varepsilon
H^\varepsilon$ for every $\varepsilon > 0$. -/
theorem exists_pos_card_radicalSmoothIcc_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R H : ℕ, 1 ≤ R → 1 ≤ H →
      ((Nat.radicalSmoothIcc R H).card : ℝ) ≤ C * (R : ℝ) ^ ε * (H : ℝ) ^ ε := by
  set P₀ : ℕ := max 2 ⌈(2 : ℝ) ^ ε⁻¹⌉₊
  have h2_pos : 0 < 1 - (2 : ℝ) ^ (-ε) := by
    linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -ε < 0)]
  have hinv_ge1 : 1 ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
    (one_le_inv₀ h2_pos).mpr (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-ε)])
  refine ⟨((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀, pow_pos (by positivity) P₀, fun R H hR hH ↦ ?_⟩
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hcard_le : ((Nat.radicalSmoothIcc R H).card : ℝ) ≤
      (H : ℝ) ^ ε * ∑ e ∈ Nat.radicalSmoothIcc R H, (e : ℝ) ^ (-ε) := by
    rw [mul_sum, ← nsmul_one, ← sum_const]
    exact sum_le_sum fun e he ↦ by
      obtain ⟨⟨he1, heH⟩, _⟩ := Nat.mem_radicalSmoothIcc.mp he
      calc (1 : ℝ) = (H : ℝ) ^ ε * (H : ℝ) ^ (-ε) := by
            rw [← Real.rpow_add hH_pos, add_neg_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
            (Nat.cast_pos.mpr he1) (by exact_mod_cast heH) (by linarith))
            (Real.rpow_nonneg hH_pos.le _)
  have hinv_nn : ∀ p ∈ R.primeFactors, 0 ≤ (1 - (p : ℝ) ^ (-ε))⁻¹ := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have := Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < p) (by linarith : -ε < 0)
    exact inv_nonneg.mpr (by linarith)
  have hS₁_le : ∏ p ∈ R.primeFactors.filter (· ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹ ≤
      ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀ := calc
    ∏ p ∈ R.primeFactors.filter (· ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹
        ≤ ∏ _p ∈ R.primeFactors.filter (· ≤ P₀), (1 - (2 : ℝ) ^ (-ε))⁻¹ :=
          Finset.prod_le_prod₀ (fun p hp ↦ hinv_nn p (mem_filter.mp hp).1) fun p hp ↦
            inv_anti₀ h2_pos (by
              have hp2 : (2 : ℝ) ≤ p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
              linarith [Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith : -ε ≤ 0)])
    _ = ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ (R.primeFactors.filter (· ≤ P₀)).card := prod_const _
    _ ≤ ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀ := pow_le_pow_right₀ hinv_ge1 <| (card_le_card fun p hp ↦
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos,
          (mem_filter.mp hp).2⟩).trans (by simp)
  have hS₂_le : ∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹ ≤
      (R : ℝ) ^ ε := calc
    ∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), (1 - (p : ℝ) ^ (-ε))⁻¹
        ≤ ∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), (p : ℝ) ^ ε :=
          Finset.prod_le_prod₀ (fun p hp ↦ hinv_nn p (mem_filter.mp hp).1) fun p hp ↦ by
            have hp_gt : (2 : ℝ) ^ ε⁻¹ ≤ (p : ℝ) := (Nat.le_ceil _).trans
              ((Nat.cast_le (α := ℝ)).mpr ((le_max_right 2 ⌈(2 : ℝ) ^ ε⁻¹⌉₊).trans
                (Nat.le_of_not_le (mem_filter.mp hp).2)))
            have h2_le_p : 2 ≤ (p : ℝ) ^ ε :=
              (by rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hε.ne', Real.rpow_one] :
                (2 : ℝ) = ((2 : ℝ) ^ ε⁻¹) ^ ε).trans_le
                (Real.rpow_le_rpow (by positivity) hp_gt hε.le)
            have hp_pos : (0 : ℝ) < p := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
            have hp_neg_le : (p : ℝ) ^ (-ε) ≤ 1 / 2 := by
              rw [Real.rpow_neg hp_pos.le, one_div]; exact inv_anti₀ (by norm_num) h2_le_p
            exact ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)).trans h2_le_p
    _ = ((∏ p ∈ R.primeFactors.filter (fun p ↦ ¬ p ≤ P₀), p : ℕ) : ℝ) ^ ε := by
        rw [Nat.cast_prod, Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _)]
    _ ≤ (R : ℝ) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg _) ((Nat.cast_le (α := ℝ)).mpr
        (Nat.le_of_dvd hR ((Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd R)))) hε.le
  calc ((Nat.radicalSmoothIcc R H).card : ℝ)
      ≤ (H : ℝ) ^ ε * ∏ p ∈ R.primeFactors, (1 - (p : ℝ) ^ (-ε))⁻¹ :=
        hcard_le.trans (mul_le_mul_of_nonneg_left
          (Nat.sum_radicalSmoothIcc_rpow_neg_le_prod_inv_one_sub hR H hε)
          (Real.rpow_nonneg hH_pos.le _))
    _ ≤ (H : ℝ) ^ ε * (((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀ * (R : ℝ) ^ ε) := by
        rw [← Finset.prod_filter_mul_prod_filter_not R.primeFactors (· ≤ P₀)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hS₁_le hS₂_le
          (Finset.prod_nonneg fun p hp ↦ hinv_nn p (mem_filter.mp hp).1) (by positivity))
          (Real.rpow_nonneg hH_pos.le _)
    _ = ((1 - (2 : ℝ) ^ (-ε))⁻¹) ^ P₀ * (R : ℝ) ^ ε * (H : ℝ) ^ ε := by ring

/-- Harmonic-sum upper bound $\sum_{n=1}^{H} n^{-1} \le 1 + \log H$ for $H \ge 1$. -/
theorem sum_Icc_inv_le_one_add_log {H : ℕ} (hH : 1 ≤ H) :
    ∑ n ∈ Finset.Icc 1 H, (n : ℝ)⁻¹ ≤ 1 + Real.log (H : ℝ) := by
  induction H, hH using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext n; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne',
      show (k : ℝ) / ((k : ℝ) + 1) - 1 = -((k : ℝ) + 1)⁻¹ by
        have := hk1_pos.ne'; field_simp; ring] at hlog
    push_cast; linarith

/-- Finite $\ell^p$ Minkowski inequality for real-valued sums over `T` and `S` ($p \ge 1$). -/
theorem sum_abs_sum_pow_le {ι α : Type*} (T : Finset ι) (S : Finset α) (f : ι → α → ℝ)
    {p : ℕ} (hp : 1 ≤ p) {B : ι → ℝ} (hB_nonneg : ∀ t ∈ T, 0 ≤ B t)
    (hB : ∀ t ∈ T, ∑ a ∈ S, |f t a| ^ p ≤ (B t) ^ p) :
    ∑ a ∈ S, |∑ t ∈ T, f t a| ^ p ≤ (∑ t ∈ T, B t) ^ p := by
  have hp_real : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hmink : ∀ (U : Finset ι), (∀ t ∈ U, 0 ≤ B t) →
      (∀ t ∈ U, ∑ a ∈ S, |f t a| ^ p ≤ (B t) ^ p) →
      (∑ a ∈ S, (∑ t ∈ U, |f t a|) ^ (p : ℝ)) ^ (1 / (p : ℝ)) ≤ ∑ t ∈ U, B t := by
    intro U; classical
    induction U using Finset.induction_on with
    | empty => intro _ _; simp [show p ≠ 0 by omega, hp_pos.ne']
    | insert t V htV ih =>
      intro hV_nn hV_bound; simp_rw [sum_insert htV]
      have hadd := Real.Lp_add_le_of_nonneg (s := S) (f := fun a ↦ |f t a|)
        (g := fun a ↦ ∑ u ∈ V, |f u a|) hp_real (fun _ _ ↦ abs_nonneg _)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
      have ht_rpow : (∑ a ∈ S, |f t a| ^ (p : ℝ)) ^ (1 / (p : ℝ)) ≤ B t := by
        have h1 : ∑ a ∈ S, |f t a| ^ (p : ℝ) ≤ (B t) ^ (p : ℝ) := by
          simpa only [Real.rpow_natCast] using hV_bound t (mem_insert_self t V)
        exact (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity) h1 (by positivity)).trans_eq
          (by rw [← Real.rpow_mul (hV_nn t (mem_insert_self t V)),
            mul_one_div_cancel hp_pos.ne', Real.rpow_one])
      exact hadd.trans (add_le_add ht_rpow (ih (fun u hu ↦ hV_nn u (mem_insert_of_mem hu))
        (fun u hu ↦ hV_bound u (mem_insert_of_mem hu))))
  have h2 : ∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ) ≤ (∑ t ∈ T, B t) ^ (p : ℝ) := by
    calc ∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ)
        = ((∑ a ∈ S, (∑ t ∈ T, |f t a|) ^ (p : ℝ)) ^ (1 / (p : ℝ))) ^ (p : ℝ) := by
          rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ by positivity),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (∑ t ∈ T, B t) ^ (p : ℝ) := Real.rpow_le_rpow
          (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ by positivity) _) (hmink T hB_nonneg hB) hp_pos.le
  simp_rw [Real.rpow_natCast] at h2
  exact (sum_le_sum fun a _ ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) p).trans h2

end Papers.arxiv_2304_08674
