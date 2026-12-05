module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Elijah Lippmann, Kevin J. McGown,
   "The counting function for Elkies primes", arXiv:2311.17231,
   https://arxiv.org/abs/2311.17231, DOI: https://doi.org/10.1016/j.jnt.2024.12.009. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2311_17231.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Papers.arxiv_2311_17231.CharSumBound
import Papers.arxiv_2311_17231.TheoremTwo

/-!
# Theorem 1: Explicit GRH Upper Bound on the Least Elkies Prime

Assuming the Generalized Riemann Hypothesis (GRH), this module proves Theorem 1 of Lippmann and
McGown (`arXiv:2311.17231`, Section 3): for every Weierstrass curve `E` over a finite field `F`
of cardinality `q = Nat.card F` with `elkiesDiscr E ≠ 0`, an Elkies prime exists (defining
`leastElkiesPrime`), when `q ≥ 10^9` the least Elkies prime satisfies the explicit upper bound
`(2 * log (4 q) + 4)^2`, and uniformly over all finite fields `F` and curves `E` with
`elkiesDiscr E ≠ 0` the least Elkies prime is `O((log q)^2)`.

## Main declarations

* `exists_elkiesPrime`: existence of an Elkies prime under GRH for every curve `E` over a finite
  field `F` with `elkiesDiscr E ≠ 0`.
* `leastElkiesPrime`, `leastElkiesPrime_isElkiesPrime`, `leastElkiesPrime_le_of_isElkiesPrime`,
  `leastElkiesPrime_spec`: the least Elkies prime of `E` under GRH and its minimality
  specification.
* `exists_elkiesPrime_le`, `leastElkiesPrime_le`: Theorem 1 (explicit bound) — for `q ≥ 10^9`,
  `leastElkiesPrime E hdisc hGRH ≤ (2 * log (4 q) + 4)^2`.
* `leastElkiesPrime_le_nine_mul_log_sq`, `exists_leastElkiesPrime_le_const_mul_log_sq`: explicit
  `9 (log q)^2` corollary for `q ≥ 10^9` and uniform `O((log q)^2)` bound over all finite fields.
* `exists_ellipticCurve_large_field_witness`, `exists_large_finiteField_ellipticCurve_witness`:
  intended-domain non-vacuity witnesses exhibiting an elliptic curve over `GaloisField 3 19`
  with `10^9 ≤ Nat.card F` and `elkiesDiscr E ≠ 0`.

## Source correspondence

* `arXiv:2311.17231`, `elkies_primes_paper_to_submit_AMS.tex`: Section 1 (`\label{T:1}`, lines
  111--116) and Section 3 (lines 410--521).

## Formalization notes

* Section 3 (lines 490--521) uses the discrepant Table 1 constant `C_1 = 0.047` (yielding `6.094`
  on line 514) and omits the possible single prime dividing `q` in the prime sum `S_2(X)` (lines
  472--475). Here we use the verified Equation `(\ref{E:const1})` bound `constC1 X ≤ 0.12`,
  account explicitly for the at most one prime dividing `q` in `S_2(X)`, retain the Riesz weight
  `(1 - p^2 / X)` on prime squares via discrete summation by parts, and apply
  `constC2Odd_mul_log_mono` directly across all `3 ≤ m' ≤ 4 q`, establishing Theorem 1 verbatim
  for every `q ≥ 10^9`.
-/

public section

open Complex Real Filter Finset
open scoped ArithmeticFunction

namespace Papers.arxiv_2311_17231

/-! ### 1. Existence and Minimality of `leastElkiesPrime` -/

/-- Under GRH, every Weierstrass curve `E` over a finite field `F` with `elkiesDiscr E ≠ 0`
admits at least one Elkies prime. -/
theorem exists_elkiesPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) : ∃ ℓ : ℕ, IsElkiesPrime E ℓ := by
  have heq := elkiesCounting_isEquivalent_half_primeCounting E hdisc hGRH
  obtain ⟨X, hbd, hX2⟩ :=
    ((heq.bound (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop (2 : ℝ))).exists
  have hpi_ge : 1 ≤ Nat.primeCounting ⌊X⌋₊ :=
    (by decide : Nat.primeCounting 2 = 1) ▸
      Nat.monotone_primeCounting ((Nat.le_floor_iff (by linarith)).mpr hX2)
  have hpi_r : (1 : ℝ) ≤ (Nat.primeCounting ⌊X⌋₊ : ℝ) := by exact_mod_cast hpi_ge
  have hhalf_pos : 0 < (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2 := by linarith
  change ‖(elkiesCounting E X : ℝ) - (Nat.primeCounting ⌊X⌋₊ : ℝ) / 2‖ ≤
    1 / 2 * ‖(Nat.primeCounting ⌊X⌋₊ : ℝ) / 2‖ at hbd
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hhalf_pos] at hbd
  have hNE_pos : 0 < (elkiesCounting E X : ℝ) := by linarith [(abs_le.mp hbd).1]
  have hNE_ne : elkiesCounting E X ≠ 0 := fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hNE_pos; exact lt_irrefl 0 hNE_pos
  have hne : {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hNE_ne (by rw [elkiesCounting_def, hemp, Set.ncard_empty])
  obtain ⟨ℓ, _, hℓ⟩ := hne
  exact ⟨ℓ, hℓ⟩

/-- The least Elkies prime of a Weierstrass curve `E` over a finite field `F` with
`elkiesDiscr E ≠ 0`, defined under GRH via `Nat.find`. -/
noncomputable def leastElkiesPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) : ℕ := by
  classical exact Nat.find (exists_elkiesPrime E hdisc hGRH)

/-- `leastElkiesPrime E hdisc hGRH` is an Elkies prime for `E`. -/
theorem leastElkiesPrime_isElkiesPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    IsElkiesPrime E (leastElkiesPrime E hdisc hGRH) := by
  classical exact Nat.find_spec (exists_elkiesPrime E hdisc hGRH)

/-- `leastElkiesPrime E hdisc hGRH` is less than or equal to every Elkies prime of `E`. -/
theorem leastElkiesPrime_le_of_isElkiesPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) {ℓ : ℕ} (hℓ : IsElkiesPrime E ℓ) :
    leastElkiesPrime E hdisc hGRH ≤ ℓ := by
  classical exact Nat.find_min' (exists_elkiesPrime E hdisc hGRH) hℓ

/-- Complete specification of `leastElkiesPrime`: it is an Elkies prime and minimizes `ℓ` among all
Elkies primes for `E`. -/
theorem leastElkiesPrime_spec {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    IsElkiesPrime E (leastElkiesPrime E hdisc hGRH) ∧
      ∀ ℓ : ℕ, IsElkiesPrime E ℓ → leastElkiesPrime E hdisc hGRH ≤ ℓ :=
  ⟨leastElkiesPrime_isElkiesPrime E hdisc hGRH,
    fun _ hℓ ↦ leastElkiesPrime_le_of_isElkiesPrime E hdisc hGRH hℓ⟩

/-! ### 2. Primitive Character Reduction and Elementary `ω(m)` Bound -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg fun x (_ : x ∈ t a ∩ s.biUnion t) ↦ hf x]

private lemma nat_log_mul_log_le {p : ℕ} (hp : p.Prime) {X : ℝ} (hX : 1 ≤ X) :
    (p.log ⌊X⌋₊ : ℝ) * Real.log (p : ℝ) ≤ Real.log X := by
  have hfl_pos : 0 < ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr hX
  have hpow_r : (p : ℝ) ^ p.log ⌊X⌋₊ ≤ X :=
    (by exact_mod_cast Nat.pow_log_le_self p hfl_pos.ne' :
      (p : ℝ) ^ p.log ⌊X⌋₊ ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  calc (p.log ⌊X⌋₊ : ℝ) * Real.log (p : ℝ) = Real.log ((p : ℝ) ^ p.log ⌊X⌋₊) := by rw [Real.log_pow]
    _ ≤ Real.log X := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hpow_r

/-- Passing from a Dirichlet character `χ` modulo `m` to its inducing primitive character changes
`DirichletCharacter.weightedPsi X χ` by at most `ω(m) * log X`. -/
private lemma norm_weightedPsi_sub_primitiveCharacter_le {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {X : ℝ} (hX : 1 ≤ X) :
    ‖DirichletCharacter.weightedPsi X χ -
        DirichletCharacter.weightedPsi X χ.primitiveCharacter‖ ≤
      (ArithmeticFunction.cardDistinctFactors m : ℝ) * Real.log X := by
  classical
  have hX_pos : 0 < X := by linarith
  rw [DirichletCharacter.weightedPsi_def, DirichletCharacter.weightedPsi_def,
    ← Finset.sum_sub_distrib, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  set bad : Finset ℕ := (Finset.Iic ⌊X⌋₊).filter fun n ↦ IsPrimePow n ∧ ¬ n.Coprime m
  have hstep1 : ‖∑ n ∈ Finset.Iic ⌊X⌋₊,
      (((1 - (n : ℝ) / X : ℝ) : ℂ) * (Λ n : ℂ) * χ n -
        ((1 - (n : ℝ) / X : ℝ) : ℂ) * (Λ n : ℂ) * χ.primitiveCharacter n)‖ ≤
      ∑ n ∈ bad, Λ n := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_le : (n : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp hn)).trans (Nat.floor_le (by linarith))
    have hw0 : 0 ≤ 1 - (n : ℝ) / X := by linarith [(div_le_one hX_pos).mpr hn_le]
    have hw1 : 1 - (n : ℝ) / X ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg n) hX_pos.le]
    by_cases hpp : IsPrimePow n
    · by_cases hcop : n.Coprime m
      · have hprim := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hcop)
        simp only [Int.cast_natCast] at hprim; simp [hpp, hcop, hprim]
      · simp only [hpp, hcop, not_false_eq_true, and_self, ↓reduceIte]
        have hχn : χ n = 0 :=
          MulChar.map_nonunit χ fun hu ↦ hcop ((ZMod.isUnit_iff_coprime n m).mp hu)
        rw [hχn, mul_zero, zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hw0, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc (1 - (n : ℝ) / X) * Λ n * ‖χ.primitiveCharacter n‖
            ≤ 1 * Λ n * 1 := by gcongr; exact χ.primitiveCharacter.norm_le_one _
          _ = Λ n := by ring
    · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  have hcov : bad ⊆ m.primeFactors.biUnion fun p ↦
      (Finset.Icc 1 (p.log ⌊X⌋₊)).image (fun k ↦ p ^ k) := by
    intro n hn
    obtain ⟨hn_le, hpp, hncop⟩ := Finset.mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hpdvd : p ∣ m := by
      by_contra hndvd; exact hncop ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k)
    exact Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd, NeZero.ne m⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk,
        Nat.le_log_of_pow_le hp.one_lt (Finset.mem_Iic.mp hn_le)⟩, rfl⟩⟩
  calc _ ≤ ∑ n ∈ bad, Λ n := hstep1
    _ ≤ ∑ p ∈ m.primeFactors, ∑ n ∈ (Finset.Icc 1 (p.log ⌊X⌋₊)).image (fun k ↦ p ^ k), Λ n :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦
          ArithmeticFunction.vonMangoldt_nonneg).trans
          (sum_biUnion_le_of_nonneg _ _ fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ (m.primeFactors.card : ℝ) * Real.log X := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective hpr.two_le hab]
        have hcongr : ∑ k ∈ Finset.Icc 1 (p.log ⌊X⌋₊), Λ (p ^ k) =
            ∑ _k ∈ Finset.Icc 1 (p.log ⌊X⌋₊), Real.log (p : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime hpr]
        rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact nat_log_mul_log_le hpr hX

private lemma prime_mem_lt_seventeen {p : ℕ} (hp : p.Prime) (hlt : p < 17) :
    p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
  interval_cases p <;> first | decide | exact absurd hp (by decide)

/-- Self-contained elementary bound on `ω(m)` with prime cutoff `17`:
for every `m ≥ 1`, `ω(m) ≤ log m / (4 * log 2) + 12 / 5`. -/
private lemma cardDistinctFactors_le_log_div_four_log_two_add {m : ℕ} (hm : 1 ≤ m) :
    (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
      Real.log (m : ℝ) / (4 * Real.log 2) + 12 / 5 := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  set S : Finset ℕ := m.primeFactors
  set S_small : Finset ℕ := S.filter (· < 17)
  set S_big : Finset ℕ := S.filter (fun p ↦ ¬ p < 17)
  set P17 : Finset ℕ := {2, 3, 5, 7, 11, 13}
  have hcard : (S.card : ℝ) = (S_small.card : ℝ) + (S_big.card : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not S (· < 17) (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h; exact h.symm
  have hsub : S_small ⊆ P17 := fun p hp ↦
    prime_mem_lt_seventeen (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Finset.mem_filter.mp hp).2
  have hprod_nat : (∏ p ∈ S_small, p) * 17 ^ S_big.card ≤ m := by
    calc (∏ p ∈ S_small, p) * 17 ^ S_big.card
        = (∏ p ∈ S_small, p) * (∏ _p ∈ S_big, 17) := by rw [Finset.prod_const]
      _ ≤ (∏ p ∈ S_small, p) * (∏ p ∈ S_big, p) := Nat.mul_le_mul_left _
          (Finset.prod_le_prod fun p hp ↦ by have := (Finset.mem_filter.mp hp).2; omega)
      _ = ∏ p ∈ S, p := Finset.prod_filter_mul_prod_filter_not S (· < 17) _
      _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
  have hprod_pos : (0 : ℝ) < (∏ p ∈ S_small, (p : ℝ)) := Finset.prod_pos fun p hp ↦ by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hprod_r : (∏ p ∈ S_small, (p : ℝ)) * (17 : ℝ) ^ S_big.card ≤ (m : ℝ) := by
    have h : (((∏ p ∈ S_small, p) * 17 ^ S_big.card : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast hprod_nat
    push_cast at h; exact h
  have hlog17_pos : 0 < Real.log 17 := Real.log_pos (by norm_num)
  have hlog_ineq : (∑ p ∈ S_small, Real.log (p : ℝ)) + (S_big.card : ℝ) * Real.log 17 ≤
      Real.log (m : ℝ) := by
    have h1 := Real.log_le_log (mul_pos hprod_pos (by positivity)) hprod_r
    rw [Real.log_mul hprod_pos.ne' (by positivity), Real.log_pow,
      Real.log_prod fun p hp ↦ by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero] at h1
    exact h1
  have hbig_le : (S_big.card : ℝ) ≤
      Real.log (m : ℝ) / Real.log 17 - (∑ p ∈ S_small, Real.log (p : ℝ)) / Real.log 17 := by
    rw [← sub_div, le_div_iff₀ hlog17_pos]; linarith
  have hsmall_sum : (S_small.card : ℝ) - (∑ p ∈ S_small, Real.log (p : ℝ)) / Real.log 17 =
      ∑ p ∈ S_small, (1 - Real.log (p : ℝ) / Real.log 17) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_div]
  have hsub_le : ∑ p ∈ S_small, (1 - Real.log (p : ℝ) / Real.log 17) ≤
      ∑ p ∈ P17, (1 - Real.log (p : ℝ) / Real.log 17) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
      have hp_b : 0 < p ∧ p ≤ 17 := by
        simp only [P17, Finset.mem_insert, Finset.mem_singleton] at hp; omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_b.1
      have hp_le : (p : ℝ) ≤ 17 := by exact_mod_cast hp_b.2
      linarith [(div_le_one hlog17_pos).mpr (Real.log_le_log hp_pos hp_le)]
  have hP17_sum : ∑ p ∈ P17, (1 - Real.log (p : ℝ) / Real.log 17) =
      6 - Real.log 30030 / Real.log 17 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div,
      show P17.card = 6 by decide, ← Real.log_prod fun p hp ↦ by
        simp only [P17, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num,
      ← Nat.cast_prod, show ∏ p ∈ P17, p = 30030 by decide]
    norm_num
  have hconst_le : 6 - Real.log 30030 / Real.log 17 ≤ 12 / 5 := by
    have hlog_pow : 18 * Real.log 17 ≤ 5 * Real.log 30030 := by
      have h := Real.log_le_log (by positivity)
        (by norm_num : (17 : ℝ) ^ (18 : ℕ) ≤ (30030 : ℝ) ^ (5 : ℕ))
      rwa [Real.log_pow, Real.log_pow] at h
    have hdiv : (18 / 5 : ℝ) ≤ Real.log 30030 / Real.log 17 := by
      rw [div_le_div_iff₀ (by norm_num) hlog17_pos]; linarith
    linarith
  have hlog_ratio : Real.log (m : ℝ) / Real.log 17 ≤ Real.log (m : ℝ) / (4 * Real.log 2) := by
    have h16_le : 4 * Real.log 2 ≤ Real.log 17 := by
      calc 4 * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log 17 := Real.log_le_log (by positivity) (by norm_num)
    exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hm))
      (mul_pos (by norm_num) (Real.log_pos one_lt_two)) h16_le
  linarith

/-! ### 3. Weighted Higher Prime-Power Sum Bound via Summation by Parts -/

private lemma sum_two_mul_add_one_mul_le (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (2 * (j : ℝ) + 1) * (j : ℝ) ≤ (2 / 3 : ℝ) * ((N : ℝ) + 1) ^ 3 := by
  have hexact : ∀ n : ℕ, 6 * ∑ j ∈ Finset.Icc 1 n, (2 * (j : ℝ) + 1) * (j : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) * (4 * (n : ℝ) + 5) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]; push_cast; ring
  have hdiff : 0 ≤ ((N : ℝ) + 1) * (3 * (N : ℝ) + 4) := by positivity
  nlinarith [hexact N]

private lemma sq_sub_sq_eq_sum_odd {p k : ℕ} (hpk : p ≤ k) :
    ((k : ℝ) + 1) ^ 2 - (p : ℝ) ^ 2 = ∑ j ∈ Finset.Icc p k, (2 * (j : ℝ) + 1) := by
  induction k, hpk using Nat.le_induction with
  | base => simp; ring
  | succ n hn ih => rw [Finset.sum_Icc_succ_top (by omega : p ≤ n + 1), ← ih]; push_cast; ring

private lemma sum_primes_weighted_sq_le {X : ℝ} (hX : 1 ≤ X) :
    ∑ p ∈ (Finset.Ioc 0 ⌊Real.sqrt X⌋₊).filter Nat.Prime,
        Real.log (p : ℝ) * (1 - (p : ℝ) ^ 2 / X) ≤
      (2 / 3 : ℝ) * Real.log 4 * (Real.sqrt X + 1) := by
  set N : ℕ := ⌊Real.sqrt X⌋₊
  have hX_pos : 0 < X := by linarith
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hX_le : X ≤ ((N : ℝ) + 1) ^ 2 := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt X)
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ X), Real.sqrt_nonneg X]
  have h1 : ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, Real.log (p : ℝ) * (1 - (p : ℝ) ^ 2 / X) ≤
      (∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime,
        Real.log (p : ℝ) * (((N : ℝ) + 1) ^ 2 - (p : ℝ) ^ 2)) / ((N : ℝ) + 1) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
    have hdiv_le : (p : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2 ≤ (p : ℝ) ^ 2 / X :=
      div_le_div_of_nonneg_left (sq_nonneg _) hX_pos hX_le
    rw [show Real.log (p : ℝ) * (((N : ℝ) + 1) ^ 2 - (p : ℝ) ^ 2) / ((N : ℝ) + 1) ^ 2 =
        Real.log (p : ℝ) * (1 - (p : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2) by field_simp [hNp1_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith) hlog_nn
  have hnum : ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime,
        Real.log (p : ℝ) * (((N : ℝ) + 1) ^ 2 - (p : ℝ) ^ 2) ≤
      Real.log 4 * ((2 / 3 : ℝ) * ((N : ℝ) + 1) ^ 3) := by
    calc _ = ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime,
            ∑ j ∈ Finset.Icc 1 N, if p ≤ j then Real.log (p : ℝ) * (2 * (j : ℝ) + 1) else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp_Ioc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          rw [sq_sub_sq_eq_sum_odd hp_Ioc.2, Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      _ = ∑ j ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime,
            if p ≤ j then Real.log (p : ℝ) * (2 * (j : ℝ) + 1) else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 N, (2 * (j : ℝ) + 1) * Chebyshev.theta (j : ℝ) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ N := (Finset.mem_Icc.mp hj).2
          rw [← Finset.sum_filter, Chebyshev.theta, Nat.floor_natCast, Finset.mul_sum]
          refine Finset.sum_congr ?_ fun _ _ ↦ by ring
          ext p; simp only [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨fun ⟨⟨⟨h0, _⟩, hp⟩, hle⟩ ↦ ⟨⟨h0, hle⟩, hp⟩,
            fun ⟨⟨h0, hle⟩, hp⟩ ↦ ⟨⟨⟨h0, hle.trans hj_le⟩, hp⟩, hle⟩⟩
      _ ≤ ∑ j ∈ Finset.Icc 1 N, (2 * (j : ℝ) + 1) * (Real.log 4 * (j : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg j)) (by positivity)
      _ = Real.log 4 * ∑ j ∈ Finset.Icc 1 N, (2 * (j : ℝ) + 1) * (j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Real.log 4 * ((2 / 3 : ℝ) * ((N : ℝ) + 1) ^ 3) :=
          mul_le_mul_of_nonneg_left (sum_two_mul_add_one_mul_le N) (Real.log_nonneg (by norm_num))
  have hN_le : (N : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg X)
  calc _ ≤ (Real.log 4 * ((2 / 3 : ℝ) * ((N : ℝ) + 1) ^ 3)) / ((N : ℝ) + 1) ^ 2 :=
        h1.trans (div_le_div_of_nonneg_right hnum (sq_nonneg _))
    _ = (2 / 3 : ℝ) * Real.log 4 * ((N : ℝ) + 1) := by field_simp [hNp1_pos.ne']
    _ ≤ (2 / 3 : ℝ) * Real.log 4 * (Real.sqrt X + 1) := by gcongr

private lemma card_primes_Ioc_le (M : ℕ) :
    (((Finset.Ioc 0 M).filter Nat.Prime).card : ℝ) ≤ (M : ℝ) / 2 + 1 := by
  have hsub : (Finset.Ioc 0 M).filter Nat.Prime ⊆
      insert 2 ((Finset.Icc 1 (M / 2)).image (fun j ↦ 2 * j + 1)) := fun p hp ↦ by
    obtain ⟨hpIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hpM : p ≤ M := (Finset.mem_Ioc.mp hpIoc).2
    rcases hpr.eq_two_or_odd with rfl | hodd
    · exact Finset.mem_insert.mpr (Or.inl rfl)
    · have := hpr.two_le
      exact Finset.mem_insert.mpr (Or.inr
        (Finset.mem_image.mpr ⟨p / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩))
  have hcard_nat : ((Finset.Ioc 0 M).filter Nat.Prime).card ≤ M / 2 + 1 :=
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans_eq
        (by rw [Nat.card_Icc, Nat.add_sub_cancel])) 1))
  have h2 : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.mul_div_le M 2
  have hcard_r : (((Finset.Ioc 0 M).filter Nat.Prime).card : ℝ) ≤ ((M / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hcard_nat
  linarith

/-- Elementary upper bound on the Riesz-weighted sum of `Λ(n) (1 - n / X)` over non-prime
integers `n ≤ X` for `X ≥ 16`, using `Chebyshev.theta_le_log4_mul_x` and summation by parts
on prime squares. -/
private lemma weightedPsiNotPrime_le {X : ℝ} (hX : 16 ≤ X) :
    ∑ n ∈ (Finset.Iic ⌊X⌋₊).filter (fun n ↦ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / X) ≤
      (2 / 3 : ℝ) * Real.log 4 * (Real.sqrt X + 1) +
        Real.log 4 * X ^ ((1 : ℝ) / 3) +
        Real.log 4 * X ^ ((1 : ℝ) / 4) +
        (X ^ ((1 : ℝ) / 5) / 2 + 1) * Real.log X := by
  have hX_pos : 0 < X := by linarith
  have hX_ge1 : 1 ≤ X := by linarith
  set f : ℕ → ℝ := fun n ↦ Λ n * (1 - (n : ℝ) / X)
  set K : ℕ := ⌊Real.log X / Real.log 2⌋₊
  have hK4 : 4 ≤ K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine (Nat.le_floor_iff (div_nonneg (Real.log_nonneg hX_ge1) hlog2.le)).mpr
      ((le_div_iff₀ hlog2).mpr ?_)
    calc ((4 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]
      _ ≤ Real.log X := Real.log_le_log (by positivity) (by norm_num; linarith)
  have hnotprime_eq : ∑ n ∈ (Finset.Iic ⌊X⌋₊).filter (fun n ↦ ¬ n.Prime), f n =
      ∑ k ∈ Finset.Icc 2 K,
        ∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime, f (p ^ k) := by
    have hIic : ∑ n ∈ (Finset.Iic ⌊X⌋₊).filter (fun n ↦ ¬ n.Prime), f n =
        ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime), f n := by
      rw [show Finset.Iic ⌊X⌋₊ = insert 0 (Finset.Ioc 0 ⌊X⌋₊) by
        ext n; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Ioc]; omega,
        Finset.filter_insert, ite_eq_left Nat.not_prime_zero, Finset.sum_insert (by simp),
        show f 0 = 0 by simp [f], zero_add, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hpp : IsPrimePow n
      · simp [hpp]
      · simp [f, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    have hsplit_pp : ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter IsPrimePow, f n =
        ∑ p ∈ (Finset.Ioc 0 ⌊X⌋₊).filter Nat.Prime, f p +
          ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime), f n := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.Ioc 0 ⌊X⌋₊).filter IsPrimePow)
        (p := Nat.Prime)]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext n; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hI, _⟩, hp⟩ ↦ ⟨hI, hp⟩, fun ⟨hI, hp⟩ ↦ ⟨⟨hI, hp.isPrimePow⟩, hp⟩⟩
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext n; simp only [Finset.mem_filter]; tauto
    have hsum := Chebyshev.sum_PrimePow_eq_sum_sum f (by linarith : 0 ≤ X)
    rw [show Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      at hsum
    simp only [Nat.cast_one, div_one, Real.rpow_one, pow_one] at hsum; linarith
  rw [hnotprime_eq, show Finset.Icc 2 K = insert 2 (insert 3 (insert 4 (Finset.Icc 5 K))) by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hf_pow : ∀ {p k : ℕ}, p.Prime → 1 ≤ k →
      f (p ^ k) = Real.log (p : ℝ) * (1 - (p : ℝ) ^ k / X) := fun {p k} hp hk ↦ by
    dsimp only [f]
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow]
  have hf_le_log : ∀ {p k : ℕ}, p.Prime → 1 ≤ k → f (p ^ k) ≤ Real.log (p : ℝ) :=
    fun {p k} hp hk ↦ by
      rw [hf_pow hp hk]
      have hw1 : 1 - (p : ℝ) ^ k / X ≤ 1 := by
        linarith [div_nonneg (pow_nonneg (Nat.cast_nonneg p) k) hX_pos.le]
      exact (mul_le_mul_of_nonneg_left hw1 (Real.log_nonneg (by exact_mod_cast hp.one_le))).trans_eq
        (mul_one _)
  have hterm_k : ∀ k : ℕ, 1 ≤ k →
      ∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime, f (p ^ k) ≤
        Real.log 4 * X ^ ((1 : ℝ) / (k : ℝ)) := fun k hk ↦
    (Finset.sum_le_sum fun p hp ↦ hf_le_log (Finset.mem_filter.mp hp).2 hk).trans
      (Chebyshev.theta_le_log4_mul_x (by positivity))
  have hterm2 : ∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))⌋₊).filter Nat.Prime,
        f (p ^ 2) ≤ (2 / 3 : ℝ) * Real.log 4 * (Real.sqrt X + 1) := by
    rw [show X ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt X by
      rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]]
    exact (Finset.sum_congr rfl fun p hp ↦ hf_pow (Finset.mem_filter.mp hp).2 (by omega)).trans_le
      (sum_primes_weighted_sq_le hX_ge1)
  have hterm3 : ∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / ((3 : ℕ) : ℝ))⌋₊).filter Nat.Prime,
        f (p ^ 3) ≤ Real.log 4 * X ^ ((1 : ℝ) / 3) := by
    simpa only [Nat.cast_ofNat] using hterm_k 3 (by omega)
  have hterm4 : ∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / ((4 : ℕ) : ℝ))⌋₊).filter Nat.Prime,
        f (p ^ 4) ≤ Real.log 4 * X ^ ((1 : ℝ) / 4) := by
    simpa only [Nat.cast_ofNat] using hterm_k 4 (by omega)
  have hterm5 : ∑ k ∈ Finset.Icc 5 K,
        ∑ p ∈ (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime, f (p ^ k) ≤
      (X ^ ((1 : ℝ) / 5) / 2 + 1) * Real.log X := by
    set P5 : Finset ℕ := (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / 5)⌋₊).filter Nat.Prime
    calc _ ≤ ∑ k ∈ Finset.Icc 5 K,
            ∑ p ∈ P5, if k ≤ p.log ⌊X⌋₊ then Real.log (p : ℝ) else 0 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hsub : (Finset.Ioc 0 ⌊X ^ ((1 : ℝ) / (k : ℝ))⌋₊).filter Nat.Prime ⊆
              P5.filter (fun p ↦ k ≤ p.log ⌊X⌋₊) := fun p hp ↦ by
            obtain ⟨hpIoc, hpr⟩ := Finset.mem_filter.mp hp
            have hp_r : (p : ℝ) ≤ X ^ ((1 : ℝ) / (k : ℝ)) :=
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpIoc).2).trans (Nat.floor_le (by positivity))
            have hpk_le : p ^ k ≤ ⌊X⌋₊ := Nat.le_floor <| by
              rw [Nat.cast_pow]
              calc (p : ℝ) ^ k ≤ (X ^ ((1 : ℝ) / (k : ℝ))) ^ k :=
                    pow_le_pow_left₀ (Nat.cast_nonneg p) hp_r k
                _ = X ^ ((1 : ℝ) / (k : ℝ) * (k : ℝ)) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
                _ = X := by rw [one_div_mul_cancel hk_pos.ne', Real.rpow_one]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
              ⟨(Finset.mem_Ioc.mp hpIoc).1, Nat.le_floor (hp_r.trans
                (Real.rpow_le_rpow_of_exponent_le hX_ge1
                  (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk5))))⟩, hpr⟩,
              Nat.le_log_of_pow_le hpr.one_lt hpk_le⟩
          rw [← Finset.sum_filter]
          exact (Finset.sum_le_sum fun p hp ↦
            hf_le_log (Finset.mem_filter.mp hp).2 (by omega)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ Real.log_nonneg
              (by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.one_le))
      _ ≤ (P5.card : ℝ) * Real.log X := by
          rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hpr : p.Prime := (Finset.mem_filter.mp hp).2
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard_le : ((Finset.Icc 5 K).filter (· ≤ p.log ⌊X⌋₊)).card ≤ p.log ⌊X⌋₊ := by
            have h1 : ((Finset.Icc 5 K).filter (· ≤ p.log ⌊X⌋₊)).card ≤
                (Finset.Icc 5 (p.log ⌊X⌋₊)).card := Finset.card_le_card fun k hk ↦
              Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,
                (Finset.mem_filter.mp hk).2⟩
            rw [Nat.card_Icc] at h1; omega
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le)
            (Real.log_nonneg (by exact_mod_cast hpr.one_le))).trans (nat_log_mul_log_le hpr hX_ge1)
      _ ≤ (X ^ ((1 : ℝ) / 5) / 2 + 1) * Real.log X := by
          have hfl : (⌊X ^ ((1 : ℝ) / 5)⌋₊ : ℝ) ≤ X ^ ((1 : ℝ) / 5) :=
            Nat.floor_le (by positivity)
          have hP5_card : (P5.card : ℝ) ≤ X ^ ((1 : ℝ) / 5) / 2 + 1 := by
            linarith [card_primes_Ioc_le ⌊X ^ ((1 : ℝ) / 5)⌋₊]
          exact mul_le_mul_of_nonneg_right hP5_card (Real.log_nonneg hX_ge1)
  linarith

/-! ### 4. Numerical Bounds for `q ≥ 10^9` (`L ≥ 22`, `s ≥ 48`) -/

private lemma twenty_two_le_log_four_mul {q : ℕ} (hq : 10 ^ 9 ≤ q) :
    (22 : ℝ) ≤ Real.log (4 * (q : ℝ)) := by
  have hq_r : (10 : ℝ) ^ 9 ≤ (q : ℝ) := by exact_mod_cast hq
  rw [Real.le_log_iff_exp_le (by positivity)]
  calc Real.exp 22 = Real.exp 1 ^ (22 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (27183 / 10000 : ℝ) ^ (22 : ℕ) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 22
    _ ≤ 4 * (q : ℝ) := by linarith [show (27183 / 10000 : ℝ) ^ (22 : ℕ) ≤ 4 * 10 ^ 9 by norm_num]

private lemma constC1_le_of_le {X : ℝ} (hX : 2304 ≤ X) : constC1 X ≤ 12 / 100 := by
  have h16 := constC1_sixteen_le
  rw [constC1_def, show Real.sqrt 16 = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h16
  rw [constC1_def]
  have hsqrt48 : (48 : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 184 / 100) (by norm_num) hsqrt48]

private lemma constC2Odd_le_three_fourths {m₀ X : ℝ} (hm₀ : 22 ≤ Real.log m₀) (hX : 2304 ≤ X) :
    constC2Odd m₀ X ≤ 3 / 4 := by
  rw [constC2Odd_def]
  have hsqrt48 : (48 : ℝ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hf1 : 1 + 2 / Real.sqrt X + 3 / (X * Real.sqrt X) ≤ 1 + 2 / 48 + 3 / (2304 * 48) := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hsqrt48,
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)
        (mul_le_mul hX hsqrt48 (by norm_num) (by linarith))]
  have hf2 : 1 + 5 / (3 * Real.log m₀) ≤ 1 + 5 / (3 * 22) := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5) (by norm_num)
      (show (3 : ℝ) * 22 ≤ 3 * Real.log m₀ by linarith)]
  have hf3 : 2 / (Real.sqrt X * Real.log m₀) ≤ 2 / (48 * 22) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul hsqrt48 hm₀ (by norm_num) (by positivity))
  linarith [mul_le_mul hf1 hf2 (by positivity) (by positivity)]

private lemma log_div_rpow_le_of_le {α s₀ s : ℝ} (hα : 0 < α) (hs₀ : 0 < s₀) (hs : s₀ ≤ s)
    (hlog : 1 / α ≤ Real.log s₀) :
    Real.log s / s ^ α ≤ Real.log s₀ / s₀ ^ α := by
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀ hs
  set t : ℝ := (s / s₀) ^ α
  have ht_ge1 : 1 ≤ t := Real.one_le_rpow ((one_le_div hs₀).mpr hs) hα.le
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlogt_eq : Real.log t = α * (Real.log s - Real.log s₀) := by
    rw [show t = (s / s₀) ^ α from rfl, Real.log_rpow (div_pos hs_pos hs₀),
      Real.log_div hs_pos.ne' hs₀.ne']
  have hsub : Real.log s - Real.log s₀ ≤ (t - 1) / α := by rw [le_div_iff₀ hα]; linarith
  have hdiv_le : (t - 1) / α ≤ (t - 1) * Real.log s₀ := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlog (by linarith)
  have hlogs : Real.log s ≤ t * Real.log s₀ := by linarith
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hs_pos α)]
  calc Real.log s ≤ (s ^ α / s₀ ^ α) * Real.log s₀ := by
        rwa [← Real.div_rpow hs_pos.le hs₀.le α]
    _ = Real.log s₀ / s₀ ^ α * s ^ α := by ring

private lemma le_rpow_of_pow_le {a x α : ℝ} {n : ℕ} (hx : 0 ≤ x) (hn : n ≠ 0)
    (h : a ^ n ≤ x ^ (α * (n : ℝ))) : a ≤ x ^ α := by
  by_contra hlt
  push Not at hlt
  have hpow : (x ^ α) ^ n < a ^ n := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx α) hn
  rw [← Real.rpow_natCast (x ^ α) n, ← Real.rpow_mul hx] at hpow; linarith

private lemma rpow_lower_bounds_of_ge_48 {s : ℝ} (hs : 48 ≤ s) :
    (36 / 10 : ℝ) ≤ s ^ ((1 : ℝ) / 3) ∧
      (69 / 10 : ℝ) ≤ s ^ ((1 : ℝ) / 2) ∧
      Real.log s / s ≤ (39 / 10 : ℝ) / 48 ∧
      Real.log s / s ^ ((3 : ℝ) / 5) ≤ (39 / 10 : ℝ) / 10 := by
  have hs_nn : 0 ≤ s := by linarith
  have hlog48_eq : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
    rw [show (48 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 3 by norm_num,
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]; norm_num
  have hlog48_lo : (38 / 10 : ℝ) ≤ Real.log 48 := by
    rw [hlog48_eq]; linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlog48_hi : Real.log 48 ≤ 39 / 10 := by
    rw [hlog48_eq]; linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have h5_48 : (10 : ℝ) ≤ (48 : ℝ) ^ ((3 : ℝ) / 5) :=
    le_rpow_of_pow_le (n := 5) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨le_rpow_of_pow_le (n := 3) hs_nn (by norm_num) (by norm_num; linarith),
    le_rpow_of_pow_le (n := 2) hs_nn (by norm_num) (by norm_num; linarith), ?_,
    (log_div_rpow_le_of_le (α := 3 / 5) (s₀ := 48) (s := s) (by norm_num) (by norm_num) hs
      (by linarith)).trans (div_le_div₀ (by norm_num) hlog48_hi (by norm_num) h5_48)⟩
  have h := log_div_rpow_le_of_le (α := 1) (s₀ := 48) (s := s)
    (by norm_num) (by norm_num) hs (by linarith)
  rw [Real.rpow_one, Real.rpow_one] at h
  exact h.trans (div_le_div_of_nonneg_right hlog48_hi (by norm_num))

/-- Pure real-analytic contradiction closing the explicit upper-bound inequality for `L ≥ 22` and
`s = 2 L + 4`. -/
private lemma not_explicit_bound_ineq {L s c1 c2 : ℝ} (hL : 22 ≤ L) (hs : s = 2 * L + 4)
    (hc1 : c1 ≤ 12 / 100) (hc2 : c2 ≤ 3 / 4)
    (hineq : s ^ 2 / 2 ≤ c1 * s + (L + 2 * Real.log (s ^ 2)) +
      2 * ((2 / 3 : ℝ) * Real.log 4 * (s + 1) + Real.log 4 * (s ^ 2) ^ ((1 : ℝ) / 3) +
        Real.log 4 * (s ^ 2) ^ ((1 : ℝ) / 4) +
        ((s ^ 2) ^ ((1 : ℝ) / 5) / 2 + 1) * Real.log (s ^ 2)) +
      c2 * s * L + (L / (4 * Real.log 2) + 12 / 5) * Real.log (s ^ 2)) : False := by
  have hs48 : 48 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hlog_sq : Real.log (s ^ 2) = 2 * Real.log s := by rw [Real.log_pow]; norm_num
  have hpow_div : ∀ α β : ℝ, 2 * α + β = 1 → (s ^ 2) ^ α / s = 1 / s ^ β := fun α β hαβ ↦ by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
      div_eq_div_iff hs_pos.ne' (Real.rpow_pos_of_pos hs_pos β).ne', one_mul,
      ← Real.rpow_add hs_pos]
    norm_cast; rw [hαβ, Real.rpow_one]
  obtain ⟨hs3, hs2, hlogs_div, hlogs_div5⟩ := rpow_lower_bounds_of_ge_48 hs48
  have hlog2_lo : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog4_hi : Real.log 4 ≤ 1388 / 1000 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hineq (by positivity : 0 ≤ 2 / s)
  have hlhs_eq : (2 / s) * (s ^ 2 / 2) = s := by field_simp [hs_pos.ne']
  have hrhs_eq : (2 / s) * (c1 * s + (L + 2 * Real.log (s ^ 2)) +
      2 * ((2 / 3 : ℝ) * Real.log 4 * (s + 1) +
        Real.log 4 * (s ^ 2) ^ ((1 : ℝ) / 3) + Real.log 4 * (s ^ 2) ^ ((1 : ℝ) / 4) +
        ((s ^ 2) ^ ((1 : ℝ) / 5) / 2 + 1) * Real.log (s ^ 2)) +
      c2 * s * L + (L / (4 * Real.log 2) + 12 / 5) * Real.log (s ^ 2)) =
      2 * c1 + (2 * c2 + Real.log s / s / Real.log 2 + 2 / s) * L +
        (48 / 5 + 16 : ℝ) * (Real.log s / s) +
        (8 / 3 : ℝ) * Real.log 4 + (8 / 3 : ℝ) * Real.log 4 / s +
        4 * Real.log 4 * ((s ^ 2) ^ ((1 : ℝ) / 3) / s) +
        4 * Real.log 4 * ((s ^ 2) ^ ((1 : ℝ) / 4) / s) +
        4 * (Real.log s * ((s ^ 2) ^ ((1 : ℝ) / 5) / s)) := by
    rw [hlog_sq]; field_simp [hs_pos.ne', (Real.log_pos one_lt_two).ne']; ring
  rw [hlhs_eq, hrhs_eq, hpow_div (1 / 3) (1 / 3) (by norm_num),
    hpow_div (1 / 4) (1 / 2) (by norm_num), hpow_div (1 / 5) (3 / 5) (by norm_num)] at hmul
  have hL_coeff : 2 * c2 + Real.log s / s / Real.log 2 + 2 / s ≤ 17 / 10 := by
    linarith [div_le_div₀ (by norm_num) hlogs_div (by norm_num) hlog2_lo,
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hs48]
  have hL_term : (2 * c2 + Real.log s / s / Real.log 2 + 2 / s) * L ≤ (17 / 10 : ℝ) * L :=
    mul_le_mul_of_nonneg_right hL_coeff (by linarith)
  have ht_s : (8 / 3 : ℝ) * Real.log 4 / s ≤ (8 / 3 : ℝ) * (1388 / 1000) / 48 :=
    div_le_div₀ (by positivity) (by linarith) (by norm_num) hs48
  have ht_3 : 4 * Real.log 4 * (1 / s ^ ((1 : ℝ) / 3)) ≤ 4 * (1388 / 1000 : ℝ) * (1 / (36 / 10)) :=
    mul_le_mul (by linarith) (one_div_le_one_div_of_le (by norm_num) hs3)
      (by positivity) (by norm_num)
  have ht_2 : 4 * Real.log 4 * (1 / s ^ ((1 : ℝ) / 2)) ≤ 4 * (1388 / 1000 : ℝ) * (1 / (69 / 10)) :=
    mul_le_mul (by linarith) (one_div_le_one_div_of_le (by norm_num) hs2)
      (by positivity) (by norm_num)
  have ht_5 : 4 * (Real.log s * (1 / s ^ ((3 : ℝ) / 5))) ≤ 4 * ((39 / 10 : ℝ) / 10) := by
    rw [mul_one_div]; linarith
  linarith

/-! ### 5. Decomposition `S(X) = S₁(X) + S₂(X) + S₃(X)` and Theorem 1 -/

private lemma card_primes_not_coprime_card_le_one {F : Type*} [Field F] [Finite F]
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (P.filter (fun p ↦ ¬ p.Coprime (Nat.card F))).card ≤ 1 := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p₀, k, hp₀, _, hcard⟩ := (isPrimePow_nat_iff _).mp
    (Nat.card_eq_fintype_card (α := F) ▸ FiniteField.isPrimePow_card F)
  have hsub : P.filter (fun p ↦ ¬ p.Coprime (Nat.card F)) ⊆ {p₀} := fun p hp ↦ by
    obtain ⟨hpP, hncop⟩ := Finset.mem_filter.mp hp
    have hpr : p.Prime := hP p hpP
    have hdvd : p ∣ p₀ ^ k := by
      rw [hcard]; by_contra hndvd; exact hncop (hpr.coprime_iff_not_dvd.mpr hndvd)
    simp [(Nat.prime_dvd_prime_iff_eq hpr hp₀).mp (hpr.dvd_of_dvd_pow hdvd)]
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma norm_primeSum_S2_le {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) {X : ℝ} (hX : 1 ≤ X)
    (hno : ∀ ℓ : ℕ, IsElkiesPrime E ℓ → X < (ℓ : ℝ)) :
    ‖∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
        ((1 - (p : ℝ) / X : ℝ) : ℂ) * (Λ p : ℂ) * (elkiesChar E hdisc p + 1)‖ ≤
      Real.log (4 * (Nat.card F : ℝ)) + 2 * Real.log X := by
  classical
  set m : ℕ := (elkiesDiscr E).natAbs
  have hm_ne : m ≠ 0 := elkiesDiscr_natAbs_ne_zero E hdisc
  have : NeZero m := ⟨hm_ne⟩
  set χE : DirichletCharacter ℂ m := elkiesChar E hdisc
  set P : Finset ℕ := (Finset.Iic ⌊X⌋₊).filter Nat.Prime
  have hX_pos : 0 < X := by linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hpt : ∀ p ∈ P, ‖((1 - (p : ℝ) / X : ℝ) : ℂ) * (Λ p : ℂ) * (χE p + 1)‖ ≤
      (if ¬ p.Coprime (Nat.card F) then 2 * Real.log X else 0) +
        (if p ∣ m then Real.log (p : ℝ) else 0) := fun p hp ↦ by
    obtain ⟨hp_le, hpr⟩ := Finset.mem_filter.mp hp
    have hp_r : (p : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp hp_le)).trans (Nat.floor_le (by linarith))
    have hw0 : 0 ≤ 1 - (p : ℝ) / X := by linarith [(div_le_one hX_pos).mpr hp_r]
    have hw1 : 1 - (p : ℝ) / X ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg p) hX_pos.le]
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log X :=
      Real.log_le_log (by exact_mod_cast hpr.pos) hp_r
    rw [ArithmeticFunction.vonMangoldt_apply_prime hpr, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogp_nn]
    by_cases hcop : p.Coprime (Nat.card F)
    · rw [ite_eq_right (not_not.mpr hcop), zero_add]
      by_cases hdvd : p ∣ m
      · have hχ0 : χE p = 0 := MulChar.map_nonunit χE fun hu ↦
          hpr.not_dvd_one (((ZMod.isUnit_iff_coprime p m).mp hu).eq_one_of_dvd hdvd ▸ dvd_rfl)
        rw [ite_eq_left hdvd, hχ0, zero_add, norm_one, mul_one]
        exact (mul_le_mul_of_nonneg_right hw1 hlogp_nn).trans_eq (one_mul _)
      · obtain ⟨y, hy⟩ := ((ZMod.isUnit_iff_coprime p m).mpr
          (hpr.coprime_iff_not_dvd.mpr hdvd)).exists_right_inv
        have hχ_ne0 : χE p ≠ 0 := fun h0 ↦ by
          have h1 : χE ((p : ZMod m) * y) = 1 := by rw [hy, map_one]
          rw [map_mul, h0, zero_mul] at h1; exact zero_ne_one h1
        have hχ_ne1 : χE p ≠ 1 := fun h1 ↦
          not_lt_of_ge hp_r (hno p ((isElkiesPrime_iff_elkiesChar E hdisc p).mpr ⟨hpr, hcop, h1⟩))
        have hχ_m1 : χE p = -1 := by
          have hcast : χE p = (TauCeti.kroneckerSym (elkiesDiscr E) (p : ℤ) : ℂ) :=
            elkiesChar_natCast E hdisc p
          rcases TauCeti.kroneckerSym_trichotomy (elkiesDiscr E) (p : ℤ) with h0 | h1 | hm1
          · exact absurd (by simp [hcast, h0]) hχ_ne0
          · exact absurd (by simp [hcast, h1]) hχ_ne1
          · simp [hcast, hm1]
        simp [hdvd, hχ_m1]
    · rw [ite_eq_left hcop]
      have hnorm2 : ‖χE p + 1‖ ≤ 2 := by
        linarith [norm_add_le (χE p) 1, norm_one (α := ℂ), χE.norm_le_one (p : ZMod m)]
      have hterm : (1 - (p : ℝ) / X) * Real.log (p : ℝ) * ‖χE p + 1‖ ≤ 2 * Real.log X :=
        (mul_le_mul ((mul_le_mul hw1 hlogp_le hlogp_nn (by norm_num)).trans_eq (one_mul _))
          hnorm2 (norm_nonneg _) hlogX_nn).trans_eq (mul_comm _ _)
      have h2nn : 0 ≤ (if p ∣ m then Real.log (p : ℝ) else 0) := by split_ifs <;> linarith
      linarith
  have hsum_m : ∑ p ∈ P.filter (· ∣ m), Real.log (p : ℝ) ≤ Real.log (4 * (Nat.card F : ℝ)) := by
    calc _ ≤ ∑ p ∈ m.primeFactors, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ Nat.mem_primeFactors.mpr
            ⟨hP_prime p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hm_ne⟩)
            fun p hp _ ↦
              Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
      _ = Real.log ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          exact fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      _ ≤ Real.log (4 * (Nat.card F : ℝ)) := Real.log_le_log
          (by exact_mod_cast Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
          (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne)
            (Nat.prod_primeFactors_dvd m)).trans (elkiesDiscr_natAbs_le_four_mul_card E))
  have hcard1 : ((P.filter (fun p ↦ ¬ p.Coprime (Nat.card F))).card : ℝ) ≤ 1 := by
    exact_mod_cast card_primes_not_coprime_card_le_one P hP_prime
  calc ‖∑ p ∈ P, ((1 - (p : ℝ) / X : ℝ) : ℂ) * (Λ p : ℂ) * (χE p + 1)‖
      ≤ ∑ p ∈ P, ((if ¬ p.Coprime (Nat.card F) then 2 * Real.log X else 0) +
          (if p ∣ m then Real.log (p : ℝ) else 0)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
    _ = ((P.filter (fun p ↦ ¬ p.Coprime (Nat.card F))).card : ℝ) * (2 * Real.log X) +
          ∑ p ∈ P.filter (· ∣ m), Real.log (p : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_filter]
    _ ≤ Real.log (4 * (Nat.card F : ℝ)) + 2 * Real.log X := by
        linarith [mul_le_mul_of_nonneg_right hcard1
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlogX_nn)]

/-- Assuming GRH, for every Weierstrass curve `E` over a finite field `F` of cardinality
`q ≥ 10^9` with `elkiesDiscr E ≠ 0`, there exists an Elkies prime
`ℓ ≤ (2 * log (4 q) + 4)^2`. -/
theorem exists_elkiesPrime_le {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    ∃ ℓ : ℕ, IsElkiesPrime E ℓ ∧ (ℓ : ℝ) ≤ (2 * Real.log (4 * (Nat.card F : ℝ)) + 4) ^ 2 := by
  by_contra hnone
  push Not at hnone
  set q : ℕ := Nat.card F
  set L : ℝ := Real.log (4 * (q : ℝ))
  set s : ℝ := 2 * L + 4
  set X : ℝ := s ^ 2
  have hL22 : 22 ≤ L := twenty_two_le_log_four_mul hq
  have hs_pos : 0 < s := by linarith
  have hX2304 : 2304 ≤ X := by nlinarith
  have hX_pos : 0 < X := by linarith
  have hsqrtX : Real.sqrt X = s := Real.sqrt_sq hs_pos.le
  set m : ℕ := (elkiesDiscr E).natAbs
  have hm_ne : m ≠ 0 := elkiesDiscr_natAbs_ne_zero E hdisc
  have : NeZero m := ⟨hm_ne⟩
  set χE : DirichletCharacter ℂ m := elkiesChar E hdisc
  have : NeZero χE.conductor := ⟨DirichletCharacter.conductor_ne_zero χE⟩
  obtain ⟨hcond3, hcond_le, hm_le⟩ := elkiesChar_conductor_bounds E hdisc
  have hprim_bd : ‖DirichletCharacter.weightedPsi X χE.primitiveCharacter‖ ≤
      constC2Odd (4 * (q : ℝ)) X * s * L := by
    have hself := norm_weightedPsi_le_constC2Odd_self
      (DirichletCharacter.primitiveCharacter_isPrimitive χE)
      (elkiesChar_primitive_ne_one E hdisc) (elkiesChar_primitive_odd E hdisc)
      (hGRH.dirichlet χE.primitiveCharacter) (X := X) (by linarith)
    have hcond_gt1 : (1 : ℝ) < (χE.conductor : ℝ) := by
      have h3 : (3 : ℝ) ≤ (χE.conductor : ℝ) := by exact_mod_cast hcond3
      linarith
    have hmono := constC2Odd_mul_log_mono hcond_gt1
      (by exact_mod_cast hcond_le.trans hm_le : (χE.conductor : ℝ) ≤ 4 * (q : ℝ)) hX_pos
    rw [hsqrtX] at hself
    calc _ ≤ (constC2Odd (χE.conductor : ℝ) X * Real.log (χE.conductor : ℝ)) * s := by linarith
      _ ≤ (constC2Odd (4 * (q : ℝ)) X * L) * s := mul_le_mul_of_nonneg_right hmono hs_pos.le
      _ = constC2Odd (4 * (q : ℝ)) X * s * L := by ring
  have hdiff_bd : ‖DirichletCharacter.weightedPsi X χE -
        DirichletCharacter.weightedPsi X χE.primitiveCharacter‖ ≤
      (L / (4 * Real.log 2) + 12 / 5) * Real.log X := by
    have hlogm_le : Real.log (m : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm_ne) (by exact_mod_cast hm_le)
    have h4log2_pos : 0 < 4 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos one_lt_two)
    have h3 : (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤ L / (4 * Real.log 2) + 12 / 5 := by
      linarith [cardDistinctFactors_le_log_div_four_log_two_add (Nat.pos_of_ne_zero hm_ne),
        div_le_div_of_nonneg_right hlogm_le h4log2_pos.le]
    exact (norm_weightedPsi_sub_primitiveCharacter_le χE (by linarith)).trans
      (mul_le_mul_of_nonneg_right h3 (Real.log_nonneg (by linarith)))
  have hS_upper : ‖DirichletCharacter.weightedPsi X χE‖ ≤
      constC2Odd (4 * (q : ℝ)) X * s * L + (L / (4 * Real.log 2) + 12 / 5) * Real.log X := by
    have htri := norm_add_le (DirichletCharacter.weightedPsi X χE.primitiveCharacter)
      (DirichletCharacter.weightedPsi X χE -
        DirichletCharacter.weightedPsi X χE.primitiveCharacter)
    simp only [add_sub_cancel] at htri; linarith
  set S2 : ℂ := ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
    ((1 - (p : ℝ) / X : ℝ) : ℂ) * (Λ p : ℂ) * (χE p + 1)
  set S3 : ℂ := ∑ n ∈ (Finset.Iic ⌊X⌋₊).filter (fun n ↦ ¬ n.Prime),
    ((1 - (n : ℝ) / X : ℝ) : ℂ) * (Λ n : ℂ) * (χE n + 1)
  have hdecomp : (weightedPsiZeta X : ℂ) = S2 + S3 - DirichletCharacter.weightedPsi X χE := by
    refine eq_sub_of_add_eq' ?_
    rw [DirichletCharacter.weightedPsi_def, weightedPsiZeta_def, Complex.ofReal_sum,
      ← Finset.sum_add_distrib]
    have hcomb : ∑ n ∈ Finset.Iic ⌊X⌋₊,
          (((1 - (n : ℝ) / X : ℝ) : ℂ) * (Λ n : ℂ) * χE n +
            ((Λ n * (1 - (n : ℝ) / X) : ℝ) : ℂ)) =
        ∑ n ∈ Finset.Iic ⌊X⌋₊, ((1 - (n : ℝ) / X : ℝ) : ℂ) * (Λ n : ℂ) * (χE n + 1) :=
      Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    rw [hcomb, ← Finset.sum_filter_add_sum_filter_not (s := Finset.Iic ⌊X⌋₊) (p := Nat.Prime)]
  have hS2_bd : ‖S2‖ ≤ L + 2 * Real.log X := norm_primeSum_S2_le E hdisc (by linarith) hnone
  set W : ℝ := ∑ n ∈ (Finset.Iic ⌊X⌋₊).filter (fun n ↦ ¬ n.Prime), Λ n * (1 - (n : ℝ) / X)
  have hS3_bd : ‖S3‖ ≤ 2 * W := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    have hn_le : (n : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hn).1)).trans
        (Nat.floor_le (by linarith))
    have hw0 : 0 ≤ 1 - (n : ℝ) / X := by linarith [(div_le_one hX_pos).mpr hn_le]
    have hnorm2 : ‖χE n + 1‖ ≤ 2 := by
      linarith [norm_add_le (χE n) 1, norm_one (α := ℂ), χE.norm_le_one (n : ZMod m)]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    calc (1 - (n : ℝ) / X) * Λ n * ‖χE n + 1‖ ≤ (1 - (n : ℝ) / X) * Λ n * 2 := by gcongr
      _ = 2 * (Λ n * (1 - (n : ℝ) / X)) := by ring
  have hW_bd : W ≤ (2 / 3 : ℝ) * Real.log 4 * (s + 1) + Real.log 4 * X ^ ((1 : ℝ) / 3) +
      Real.log 4 * X ^ ((1 : ℝ) / 4) + (X ^ ((1 : ℝ) / 5) / 2 + 1) * Real.log X := by
    simpa only [hsqrtX] using weightedPsiNotPrime_le (X := X) (by linarith)
  have hzeta_lo : X / 2 - constC1 X * s ≤ weightedPsiZeta X := by
    have h := abs_weightedPsiZeta_sub_half_le_of_grh hGRH (X₀ := X) (by linarith) le_rfl
    rw [hsqrtX] at h; linarith [(abs_le.mp h).1]
  have hzeta_le : weightedPsiZeta X ≤ ‖S2‖ + ‖S3‖ + ‖DirichletCharacter.weightedPsi X χE‖ := by
    have h1 : weightedPsiZeta X ≤ ‖(weightedPsiZeta X : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    rw [hdecomp] at h1
    exact h1.trans ((norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _))
  exact not_explicit_bound_ineq hL22 rfl (constC1_le_of_le hX2304)
    (constC2Odd_le_three_fourths hL22 hX2304) (by linarith)

/-- Assuming GRH, for every Weierstrass curve `E` over a finite field `F` of cardinality
`q ≥ 10^9` with `elkiesDiscr E ≠ 0`, `leastElkiesPrime E hdisc hGRH ≤ (2 * log (4 q) + 4)^2`. -/
theorem leastElkiesPrime_le {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    (leastElkiesPrime E hdisc hGRH : ℝ) ≤ (2 * Real.log (4 * (Nat.card F : ℝ)) + 4) ^ 2 := by
  obtain ⟨ℓ, hℓE, hℓ_le⟩ := exists_elkiesPrime_le E hdisc hq hGRH
  exact (by exact_mod_cast leastElkiesPrime_le_of_isElkiesPrime E hdisc hGRH hℓE :
    (leastElkiesPrime E hdisc hGRH : ℝ) ≤ (ℓ : ℝ)).trans hℓ_le

/-- Assuming GRH, for every finite field `F` with `10^9 ≤ Nat.card F` and curve `E` with
`elkiesDiscr E ≠ 0`, `leastElkiesPrime E hdisc hGRH ≤ 9 * (log (Nat.card F))^2`. -/
theorem leastElkiesPrime_le_nine_mul_log_sq {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    (leastElkiesPrime E hdisc hGRH : ℝ) ≤ 9 * (Real.log (Nat.card F : ℝ)) ^ 2 := by
  have hq_pos : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (by omega : 0 < Nat.card F)
  have hL22 : (22 : ℝ) ≤ Real.log (4 * (Nat.card F : ℝ)) := twenty_two_le_log_four_mul hq
  have hsplit : Real.log (4 * (Nat.card F : ℝ)) = 2 * Real.log 2 + Real.log (Nat.card F : ℝ) := by
    rw [Real.log_mul (by norm_num) hq_pos.ne',
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  exact (leastElkiesPrime_le E hdisc hq hGRH).trans (by nlinarith [Real.log_two_lt_d9])

universe u in
/-- Assuming GRH, there exists an absolute constant `C > 0` such that for every finite field `F`
and every Weierstrass curve `E` over `F` with `elkiesDiscr E ≠ 0`,
`leastElkiesPrime E hdisc hGRH ≤ C * (log (Nat.card F))^2`. -/
theorem exists_leastElkiesPrime_le_const_mul_log_sq (hGRH : GeneralizedRiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Finite F] (E : WeierstrassCurve F)
      (hdisc : elkiesDiscr E ≠ 0),
        (leastElkiesPrime E hdisc hGRH : ℝ) ≤ C * (Real.log (Nat.card F : ℝ)) ^ 2 := by
  classical
  let hasPair : ℕ × ℤ → Prop :=
    fun p ↦ ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ.Coprime p.1 ∧ TauCeti.kroneckerSym p.2 (ℓ : ℤ) = 1
  let pairBound : ℕ × ℤ → ℕ := fun p ↦ if h : hasPair p then Nat.find h else 0
  let S : Set (ℕ × ℤ) := Set.Icc (2 : ℕ) (10 ^ 9) ×ˢ Set.Icc (-(4 * (10 ^ 9 : ℤ))) (-3)
  obtain ⟨M, hM⟩ := (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image pairBound).bddAbove
  set C : ℝ := max 9 ((M : ℝ) / (Real.log 2) ^ 2 + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C, by positivity, fun {F} _ _ E hdisc ↦ ?_⟩
  by_cases hq : 10 ^ 9 ≤ Nat.card F
  · exact (leastElkiesPrime_le_nine_mul_log_sq E hdisc hq hGRH).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hq2 : 2 ≤ Nat.card F := by have : 1 < Nat.card F := Finite.one_lt_card; omega
    have hmem : (Nat.card F, elkiesDiscr E) ∈ S :=
      ⟨⟨hq2, by omega⟩, ⟨by rw [elkiesDiscr_def]; have := sq_nonneg E.frobeniusTrace; omega,
        elkiesDiscr_le_neg_three E hdisc⟩⟩
    have hex : hasPair (Nat.card F, elkiesDiscr E) := by
      obtain ⟨ℓ, hℓ⟩ := exists_elkiesPrime E hdisc hGRH; exact ⟨ℓ, (isElkiesPrime_iff E ℓ).mp hℓ⟩
    have hfind_spec : IsElkiesPrime E (pairBound (Nat.card F, elkiesDiscr E)) := by
      simp only [pairBound, dite_eq_left hex]; exact (isElkiesPrime_iff E _).mpr (Nat.find_spec hex)
    have hle_M : leastElkiesPrime E hdisc hGRH ≤ M :=
      (leastElkiesPrime_le_of_isElkiesPrime E hdisc hGRH hfind_spec).trans
        (hM ⟨(Nat.card F, elkiesDiscr E), hmem, rfl⟩)
    have hlog_ge : Real.log 2 ≤ Real.log (Nat.card F : ℝ) :=
      Real.log_le_log zero_lt_two (by exact_mod_cast hq2)
    have hsq_ge : (Real.log 2) ^ 2 ≤ (Real.log (Nat.card F : ℝ)) ^ 2 := by nlinarith
    calc (leastElkiesPrime E hdisc hGRH : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle_M
      _ = ((M : ℝ) / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by field_simp [hlog2_pos.ne']
      _ ≤ ((M : ℝ) / (Real.log 2) ^ 2) * (Real.log (Nat.card F : ℝ)) ^ 2 := by gcongr
      _ ≤ ((M : ℝ) / (Real.log 2) ^ 2 + 1) * (Real.log (Nat.card F : ℝ)) ^ 2 := by
          nlinarith [sq_nonneg (Real.log (Nat.card F : ℝ))]
      _ ≤ C * (Real.log (Nat.card F : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-! ### 6. Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness over `GaloisField 3 19`: the curve `y^2 = x^3 + x` is elliptic, satisfies
`10^9 ≤ Nat.card (GaloisField 3 19) = 3^19`, and has `elkiesDiscr E ≠ 0` because `4 * 3^19` is
not a perfect square in `ℤ`. -/
theorem exists_ellipticCurve_large_field_witness :
    ∃ E : WeierstrassCurve (GaloisField 3 19),
      E.IsElliptic ∧ 10 ^ 9 ≤ Nat.card (GaloisField 3 19) ∧ elkiesDiscr E ≠ 0 := by
  let E : WeierstrassCurve (GaloisField 3 19) := ⟨0, 0, 0, 1, 0⟩
  have hcard : Nat.card (GaloisField 3 19) = 3 ^ 19 := GaloisField.card 3 (n := 19) (by norm_num)
  have hΔ_ne : E.Δ ≠ 0 := by
    have hΔ_eq : E.Δ = -((64 : ℕ) : GaloisField 3 19) := by
      simp only [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; norm_num
    rw [hΔ_eq, neg_ne_zero]
    exact fun h64 ↦ absurd ((CharP.cast_eq_zero_iff (GaloisField 3 19) 3 64).mp h64) (by decide)
  have hdisc : elkiesDiscr E ≠ 0 := by
    rw [elkiesDiscr_def, hcard]; intro h0
    have hsq : E.frobeniusTrace ^ 2 = 4 * (3 ^ 19 : ℤ) := by omega
    have hnat : E.frobeniusTrace.natAbs ^ 2 = 4 * 3 ^ 19 := by
      exact_mod_cast (show (E.frobeniusTrace.natAbs : ℤ) ^ 2 = 4 * (3 ^ 19 : ℤ) by
        rw [← hsq, Int.natCast_natAbs, sq_abs])
    rcases le_or_gt E.frobeniusTrace.natAbs 68183 with hle | hgt
    · have := Nat.pow_le_pow_left hle 2; omega
    · have hgt' : 68184 ≤ E.frobeniusTrace.natAbs := hgt
      have := Nat.pow_le_pow_left hgt' 2; omega
  exact ⟨E, ⟨isUnit_iff_ne_zero.mpr hΔ_ne⟩, by rw [hcard]; norm_num, hdisc⟩

/-- Existential non-vacuity witness showing that `E.IsElliptic`, `10^9 ≤ Nat.card F`, and
`elkiesDiscr E ≠ 0` are jointly satisfied by a concrete finite field and elliptic curve. -/
theorem exists_large_finiteField_ellipticCurve_witness :
    ∃ (F : Type) (_ : Field F) (_ : Finite F) (E : WeierstrassCurve F),
      E.IsElliptic ∧ 10 ^ 9 ≤ Nat.card F ∧ elkiesDiscr E ≠ 0 := by
  obtain ⟨E, hE, hq, hdisc⟩ := exists_ellipticCurve_large_field_witness
  exact ⟨GaloisField 3 19, inferInstance, inferInstance, E, hE, hq, hdisc⟩

/-! ### 7. Explicit `_of_grh` Companion Aliases -/

/-- Companion `_of_grh` alias for `exists_elkiesPrime`: under GRH, every Weierstrass curve `E`
over a finite field `F` with `elkiesDiscr E ≠ 0` admits at least one Elkies prime. -/
theorem exists_elkiesPrime_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) : ∃ ℓ : ℕ, IsElkiesPrime E ℓ :=
  exists_elkiesPrime E hdisc hGRH

/-- Companion `_of_grh` alias for `leastElkiesPrime`: the least Elkies prime of a Weierstrass
curve `E` over a finite field `F` with `elkiesDiscr E ≠ 0` under GRH. -/
noncomputable abbrev leastElkiesPrime_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) : ℕ :=
  leastElkiesPrime E hdisc hGRH

/-- Companion `_of_grh` alias for `leastElkiesPrime_isElkiesPrime`:
`leastElkiesPrime_of_grh E hdisc hGRH` is an Elkies prime for `E`. -/
theorem leastElkiesPrime_isElkiesPrime_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    IsElkiesPrime E (leastElkiesPrime_of_grh E hdisc hGRH) :=
  leastElkiesPrime_isElkiesPrime E hdisc hGRH

/-- Companion `_of_grh` alias for `leastElkiesPrime_le_of_isElkiesPrime`:
`leastElkiesPrime_of_grh E hdisc hGRH` is less than or equal to every Elkies prime of `E`. -/
theorem leastElkiesPrime_le_of_isElkiesPrime_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) {ℓ : ℕ} (hℓ : IsElkiesPrime E ℓ) :
    leastElkiesPrime_of_grh E hdisc hGRH ≤ ℓ :=
  leastElkiesPrime_le_of_isElkiesPrime E hdisc hGRH hℓ

/-- Companion `_of_grh` alias for `leastElkiesPrime_spec`: complete specification of
`leastElkiesPrime_of_grh`. -/
theorem leastElkiesPrime_spec_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0)
    (hGRH : GeneralizedRiemannHypothesis) :
    IsElkiesPrime E (leastElkiesPrime_of_grh E hdisc hGRH) ∧
      ∀ ℓ : ℕ, IsElkiesPrime E ℓ → leastElkiesPrime_of_grh E hdisc hGRH ≤ ℓ :=
  leastElkiesPrime_spec E hdisc hGRH

/-- Companion `_of_grh` alias for `exists_elkiesPrime_le`: assuming GRH, for `q ≥ 10^9` and
`elkiesDiscr E ≠ 0`, there exists an Elkies prime `ℓ ≤ (2 * log (4 q) + 4)^2`. -/
theorem exists_elkiesPrime_le_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    ∃ ℓ : ℕ, IsElkiesPrime E ℓ ∧ (ℓ : ℝ) ≤ (2 * Real.log (4 * (Nat.card F : ℝ)) + 4) ^ 2 :=
  exists_elkiesPrime_le E hdisc hq hGRH

/-- Companion `_of_grh` alias for `leastElkiesPrime_le`: assuming GRH, for `q ≥ 10^9` and
`elkiesDiscr E ≠ 0`, `leastElkiesPrime_of_grh E hdisc hGRH ≤ (2 * log (4 q) + 4)^2`. -/
theorem leastElkiesPrime_le_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    (leastElkiesPrime_of_grh E hdisc hGRH : ℝ) ≤ (2 * Real.log (4 * (Nat.card F : ℝ)) + 4) ^ 2 :=
  leastElkiesPrime_le E hdisc hq hGRH

/-- Companion `_of_grh` alias for `leastElkiesPrime_le_nine_mul_log_sq`: assuming GRH, for
`q ≥ 10^9` and `elkiesDiscr E ≠ 0`, `leastElkiesPrime_of_grh E hdisc hGRH ≤ 9 * (log q)^2`. -/
theorem leastElkiesPrime_le_nine_mul_log_sq_of_grh {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (hq : 10 ^ 9 ≤ Nat.card F)
    (hGRH : GeneralizedRiemannHypothesis) :
    (leastElkiesPrime_of_grh E hdisc hGRH : ℝ) ≤ 9 * (Real.log (Nat.card F : ℝ)) ^ 2 :=
  leastElkiesPrime_le_nine_mul_log_sq E hdisc hq hGRH

universe u in
/-- Companion `_of_grh` alias for `exists_leastElkiesPrime_le_const_mul_log_sq`: assuming GRH,
there exists `C > 0` such that `leastElkiesPrime_of_grh E hdisc hGRH ≤ C * (log q)^2` uniformly
over all finite fields `F` and curves `E` with `elkiesDiscr E ≠ 0`. -/
theorem exists_leastElkiesPrime_le_const_mul_log_sq_of_grh (hGRH : GeneralizedRiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type u} [Field F] [Finite F] (E : WeierstrassCurve F)
      (hdisc : elkiesDiscr E ≠ 0),
        (leastElkiesPrime_of_grh E hdisc hGRH : ℝ) ≤ C * (Real.log (Nat.card F : ℝ)) ^ 2 :=
  exists_leastElkiesPrime_le_const_mul_log_sq hGRH

end Papers.arxiv_2311_17231
