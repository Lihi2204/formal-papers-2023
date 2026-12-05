module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Sumandeep Kaur, Surender
   Kumar, "On common index divisor of the number fields defined by $x^7+ax+b$",
   arXiv:2301.00365, https://arxiv.org/abs/2301.00365. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.HenselCriterion
public import Papers.arxiv_2301_00365.Defs
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor
public import TauCeti.NumberTheory.NumberField.Index.Discriminant
public import TauCeti.NumberTheory.NumberField.Monogenic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.NumberField.Index.DedekindCriterion
import TauCeti.NumberTheory.NumberField.Minpoly
import PaperLib.NumberTheory.NumberField.IndexForm.FieldIndex

/-!
# Large Primes, Index-One Families, and Example 1 for $x^7 + ax + b$

This module formalizes Hensel's criterion wrapper (Lemma 2.1), Theorem 1.3 (no prime $p \ge 5$ is
a common index divisor of a septic trinomial field $K = \mathbb{Q}(\theta)$ defined by
$x^7 + ax + b$), the remark on $a = 0$ with odd $b$, Corollary 5 ($a \equiv 15 \pmod{72}$,
$b \equiv 12 \pmod{72}$), and Example 1 ($x^7 + 17x + 51$), all proved under standard Lean axioms.

## Main results

* `lemma_2_1` — Hensel's criterion for common index divisors.
* `theorem_1_3` — no prime $p \ge 5$ divides the field index $i(K)$.
* `remark_index_eq_one_of_a_eq_zero_odd_b` — $i(K) = 1$ whenever $a = 0$ and $b$ is odd.
* `corollary_5` — $i(K) = 1$ whenever $a \equiv 15 \pmod{72}$ and $b \equiv 12 \pmod{72}$.
* `irreducible_trinomial_17_51`, `example_1_not_hyp_corollary_4`, `example_1_fieldIndex_eq_one`,
  `example_1_index_eq_one`, `example_1_isMonogenic`, `disproof_example_1` — complete analysis and
  monogenicity proof for $x^7 + 17x + 51$.
-/

public section

namespace Papers.arxiv_2301_00365

open Polynomial PaperLib
open scoped NumberField

/-! ### Section 1: Hensel's Criterion Wrapper (Lemma 2.1) -/

/-- Hensel's criterion for common index divisors: a prime $p$ is a common index divisor of a
number field $K$ if and only if for some $d > 0$ the number of prime ideals of $\mathcal{O}_K$
above $p$ of inertia degree $d$ strictly exceeds the number of monic irreducible polynomials of
degree $d$ over $\mathbb{F}_p$. -/
theorem lemma_2_1 {K : Type*} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] :
    TauCeti.NumberField.IsCommonIndexDivisor p K ↔
      ∃ d : ℕ, 0 < d ∧
        (Polynomial.monicIrreduciblesOfDegree (ZMod p) d).ncard <
          (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard :=
  NumberField.isCommonIndexDivisor_iff_exists_ncard_lt p

/-! ### Section 2: Prime-Counting Bounds in Degree-7 Number Fields -/

section DegreeSevenHelpers

variable {K : Type*} [Field K] [NumberField K]

private theorem sum_ramification_inertia_eq_seven_of_finrank (p : ℕ) [Fact p.Prime]
    (hK : Module.finrank ℚ K = 7) :
    ∑ Q ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
      Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 7 := by
  classical
  have hp : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_iff_natAbs_prime.mpr
      (by simpa using (Fact.out : p.Prime))).irreducible
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (R := ℤ) (S := 𝓞 K)
    (p := Ideal.span {(p : ℤ)})
  have hfin : Module.finrank ℤ (𝓞 K) = 7 := by
    rw [NumberField.RingOfIntegers.rank, hK]
  rw [hfin] at hsum
  rw [← hsum]
  simpa using Finset.sum_subtype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset
    (fun Q ↦ Set.mem_toFinset) (fun Q ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ)

private theorem primeOver_ne_bot {p : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : Q ≠ ⊥ := by
  intro hbot
  have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
  rw [hQ.2.over, hbot] at hp_mem
  have h0 : algebraMap ℤ (𝓞 K) p = 0 := Ideal.mem_bot.mp hp_mem
  exact (Fact.out : p.Prime).ne_zero (by simpa using h0)

private theorem ramificationIdx_pos_of_mem_primesOver {p : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    0 < Q.ramificationIdx ℤ := by
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  rw [← primeVal_prime_eq_ramificationIdx (p := p) (Q := Q)]
  have hp_mem : (p : 𝓞 K) ∈ Q := by
    have h1 : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
    rw [hQ.2.over] at h1
    simpa [Ideal.mem_comap] using h1
  exact (primeVal_pos_iff (primeOver_ne_bot hQ)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr hp_mem

private theorem inertiaDeg_pos_of_mem_primesOver {p : ℕ} {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) :
    0 < Q.inertiaDeg ℤ := by
  have : Q.IsPrime := hQ.1
  exact Ideal.inertiaDeg_pos Q ℤ

private theorem ncard_primesOverOfInertiaDeg_eq_card_filter (p : ℕ) [Fact p.Prime] (d : ℕ) :
    (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard =
      (((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset.filter
        fun Q ↦ Q.inertiaDeg ℤ = d).card := by
  classical
  set S := (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)
  have hS_fin : S.Finite := IsDedekindDomain.primesOver_finite (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hfin : (TauCeti.NumberField.primesOverOfInertiaDeg K p d).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin]
  refine Finset.card_bij (fun (Q : S) _ ↦ (Q : Ideal (𝓞 K))) ?_ ?_ ?_
  · intro Q hQ
    rw [Set.Finite.mem_toFinset, TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff] at hQ
    exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr Q.2, hQ⟩
  · intro Q₁ _ Q₂ _ heq
    exact Subtype.ext heq
  · intro Q hQ
    rw [Finset.mem_filter, Set.mem_toFinset] at hQ
    refine ⟨⟨Q, hQ.1⟩, ?_, rfl⟩
    rw [Set.Finite.mem_toFinset, TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff]
    exact hQ.2

private theorem ncard_primesOverOfInertiaDeg_le_seven_div (p : ℕ) [Fact p.Prime]
    (hK : Module.finrank ℚ K = 7) (d : ℕ) :
    (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard * d ≤ 7 := by
  classical
  rw [ncard_primesOverOfInertiaDeg_eq_card_filter]
  set F := ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset.filter
    fun Q ↦ Q.inertiaDeg ℤ = d
  calc F.card * d
      = ∑ _Q ∈ F, d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ Q ∈ F, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
        refine Finset.sum_le_sum fun Q hQ ↦ ?_
        have hQmem : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
          Set.mem_toFinset.mp (Finset.mem_filter.mp hQ).1
        have hQd : Q.inertiaDeg ℤ = d := (Finset.mem_filter.mp hQ).2
        have he : 1 ≤ Q.ramificationIdx ℤ := ramificationIdx_pos_of_mem_primesOver hQmem
        rw [hQd]
        exact Nat.le_mul_of_pos_left d he
    _ ≤ ∑ Q ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
          Q.ramificationIdx ℤ * Q.inertiaDeg ℤ :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 7 := sum_ramification_inertia_eq_seven_of_finrank p hK

private theorem not_isCommonIndexDivisor_of_ncard_one_le (hK : Module.finrank ℚ K = 7)
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (h1 : (TauCeti.NumberField.primesOverOfInertiaDeg K p 1).ncard ≤ p) :
    ¬ TauCeti.NumberField.IsCommonIndexDivisor p K := by
  apply NumberField.not_isCommonIndexDivisor_of_forall_ncard_le p
  intro d hd
  have hmul := ncard_primesOverOfInertiaDeg_le_seven_div (K := K) p hK d
  by_cases hd1 : d = 1
  · subst hd1
    rw [Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_zmod]
    exact h1
  · by_cases hd2 : d = 2
    · subst hd2
      rw [Polynomial.ncard_monicIrreduciblesOfDegree_two_zmod]
      have hnum : 6 ≤ p * (p - 1) := by
        have hp2 : 2 ≤ p - 1 := by omega
        nlinarith
      omega
    · by_cases hd3 : d = 3
      · subst hd3
        have h2 := Polynomial.two_le_ncard_monicIrreduciblesOfDegree_three_zmod p
        omega
      · have hd4 : 4 ≤ d := by omega
        have h1' := Polynomial.one_le_ncard_monicIrreduciblesOfDegree p hd
        have hle1 : (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard := by omega
          have : 8 ≤ (TauCeti.NumberField.primesOverOfInertiaDeg K p d).ncard * d := by nlinarith
          omega
        omega

private theorem ncard_primesOverOfInertiaDeg_one_le_card (p : ℕ) [Fact p.Prime] :
    (TauCeti.NumberField.primesOverOfInertiaDeg K p 1).ncard ≤
      ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset.card := by
  classical
  rw [ncard_primesOverOfInertiaDeg_eq_card_filter]
  exact Finset.card_filter_le _ _

/-! ### Section 3: Valuation Bounds for $x^7 + ax + b$ -/

private theorem primeVal_neg {Q : Ideal (𝓞 K)} (x : 𝓞 K) :
    primeVal Q (-x) = primeVal Q x := by
  rw [primeVal_def, primeVal_def, Ideal.span_singleton_neg]

private theorem theta_ne_zero_of_b_ne_zero {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (hb : b ≠ 0) : θ.1 ≠ 0 := by
  intro h0
  have heq := theta_eq_zero hmin
  rw [h0] at heq
  simp only [zero_pow (by decide : 7 ≠ 0), mul_zero, zero_add] at heq
  exact hb (Int.cast_eq_zero.mp heq)

private theorem b_ne_zero_of_minpoly_trinomial {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) : b ≠ 0 := by
  intro hb0
  have hirr : Irreducible (trinomial a 0) := by
    rw [← hb0, ← hmin]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral θ.1)
  have hfac : trinomial a 0 = X * (X ^ 6 + C a) := by
    simp [trinomial_def]; ring
  rw [hfac] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hX | h6
  · have := Polynomial.natDegree_eq_zero_of_isUnit hX
    simp at this
  · have hdeg6 : (X ^ 6 + C a : ℤ[X]).natDegree = 6 := by compute_degree!
    have := Polynomial.natDegree_eq_zero_of_isUnit h6
    omega

private theorem not_strict_min_of_sum_three_eq_zero {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    {x y z : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hsum : x + y + z = 0)
    (hxy : primeVal Q x < primeVal Q y) (hxz : primeVal Q x < primeVal Q z) : False := by
  by_cases hyz : y + z = 0
  · have : x = 0 := by linear_combination hsum - hyz
    exact hx this
  · have hmin : primeVal Q x < primeVal Q (y + z) :=
      lt_of_lt_of_le (lt_min hxy hxz) (primeVal_add_ge_min hQ hy hz hyz)
    have hne := (primeVal_add_eq_left hQ hx hyz hmin).1
    exact hne (by linear_combination hsum)

/-- Single-slope valuation bound: if $1 \le v_p(b) \le 6$ and either $a = 0$ or
$6 v_p(b) < 7 v_p(a)$, then every prime above $p$ has ramification index at least $7$, hence
there is at most one prime ideal of $\mathcal{O}_K$ above $p$. -/
private theorem card_primesOver_le_one_of_single_slope {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (p : ℕ) [Fact p.Prime]
    (hvb1 : 1 ≤ padicValInt p b) (hvb6 : padicValInt p b ≤ 6)
    (hslope : a = 0 ∨ 6 * padicValInt p b < 7 * padicValInt p a) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset.card ≤ 1 := by
  classical
  have hb : b ≠ 0 := b_ne_zero_of_minpoly_trinomial hmin
  have hθ : θ.1 ≠ 0 := theta_ne_zero_of_b_ne_zero hmin hb
  have h7_le : ∀ Q ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
      7 ≤ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
    intro Q hQfin
    have hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := Set.mem_toFinset.mp hQfin
    have : Q.IsPrime := hQ.1
    have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
    have hQne : Q ≠ ⊥ := primeOver_ne_bot hQ
    have he_pos : 0 < Q.ramificationIdx ℤ := ramificationIdx_pos_of_mem_primesOver hQ
    have hf_pos : 0 < Q.inertiaDeg ℤ := inertiaDeg_pos_of_mem_primesOver hQ
    have hval_eq : 7 * primeVal Q θ.1 = padicValInt p b * Q.ramificationIdx ℤ := by
      have hroot := theta_eq_zero hmin
      rcases hslope with rfl | hlt
      · have h7 : θ.1 ^ 7 = -(b : 𝓞 K) := by
          simp only [Int.cast_zero, zero_mul, add_zero] at hroot
          exact eq_neg_of_add_eq_zero_left hroot
        have hv := congrArg (primeVal Q) h7
        rw [primeVal_pow hθ 7, primeVal_neg, primeVal_intCast (p := p) hb] at hv
        exact hv
      · have ha : a ≠ 0 := by
          intro ha0
          rw [ha0, padicValInt.zero] at hlt
          omega
        have hx : θ.1 ^ 7 ≠ 0 := pow_ne_zero 7 hθ
        have hy : (a : 𝓞 K) * θ.1 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr ha) hθ
        have hz : (b : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hb
        have hvx : primeVal Q (θ.1 ^ 7) = 7 * primeVal Q θ.1 := primeVal_pow hθ 7
        have hvy : primeVal Q ((a : 𝓞 K) * θ.1) =
            padicValInt p a * Q.ramificationIdx ℤ + primeVal Q θ.1 := by
          rw [primeVal_mul (Int.cast_ne_zero.mpr ha) hθ, primeVal_intCast (p := p) ha]
        have hvz : primeVal Q (b : 𝓞 K) = padicValInt p b * Q.ramificationIdx ℤ :=
          primeVal_intCast (p := p) hb
        rcases lt_trichotomy (7 * primeVal Q θ.1) (padicValInt p b * Q.ramificationIdx ℤ) with
          h1 | h2 | h3
        · exfalso
          have hxy : primeVal Q (θ.1 ^ 7) < primeVal Q ((a : 𝓞 K) * θ.1) := by
            rw [hvx, hvy]; nlinarith
          have hxz : primeVal Q (θ.1 ^ 7) < primeVal Q (b : 𝓞 K) := by
            rw [hvx, hvz]; exact h1
          exact not_strict_min_of_sum_three_eq_zero hQne hx hy hz hroot hxy hxz
        · exact h2
        · exfalso
          have hzx : primeVal Q (b : 𝓞 K) < primeVal Q (θ.1 ^ 7) := by
            rw [hvz, hvx]; exact h3
          have hzy : primeVal Q (b : 𝓞 K) < primeVal Q ((a : 𝓞 K) * θ.1) := by
            rw [hvz, hvy]; nlinarith
          exact not_strict_min_of_sum_three_eq_zero hQne hz hx hy
            (by linear_combination hroot) hzx hzy
    have hcop : Nat.Coprime 7 (padicValInt p b) := by
      have : padicValInt p b = 1 ∨ padicValInt p b = 2 ∨ padicValInt p b = 3 ∨
          padicValInt p b = 4 ∨ padicValInt p b = 5 ∨ padicValInt p b = 6 := by omega
      rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
    have h7dvd : 7 ∣ Q.ramificationIdx ℤ :=
      hcop.dvd_of_dvd_mul_left ⟨primeVal Q θ.1, hval_eq.symm⟩
    have h7e : 7 ≤ Q.ramificationIdx ℤ := Nat.le_of_dvd he_pos h7dvd
    exact le_trans h7e (Nat.le_mul_of_pos_right _ hf_pos)
  set S := ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset
  have hsum := sum_ramification_inertia_eq_seven p hmin
  have hbound : S.card * 7 ≤ 7 := by
    calc S.card * 7 = ∑ _Q ∈ S, 7 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ Q ∈ S, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := Finset.sum_le_sum h7_le
      _ = 7 := hsum
  omega

/-- Two-slope valuation bound: if $1 \le v_p(a) \le 5$ and $7 v_p(a) < 6 v_p(b)$, then
$\mathcal{O}_K$ has at most $4$ prime ideals above $p$. -/
private theorem card_primesOver_le_four_of_two_slope {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (p : ℕ) [Fact p.Prime]
    (hva1 : 1 ≤ padicValInt p a) (hva5 : padicValInt p a ≤ 5)
    (hslope : 7 * padicValInt p a < 6 * padicValInt p b) :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset.card ≤ 4 := by
  classical
  have hb : b ≠ 0 := b_ne_zero_of_minpoly_trinomial hmin
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, padicValInt.zero] at hva1
    omega
  have hθ : θ.1 ≠ 0 := theta_ne_zero_of_b_ne_zero hmin hb
  set va := padicValInt p a
  set vb := padicValInt p b
  have hva_lt_vb : va < vb := by omega
  set S := ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset
  set S₁ := S.filter fun Q ↦ 6 * primeVal Q θ.1 = va * Q.ramificationIdx ℤ
  set S₂ := S.filter fun Q ↦ ¬ (6 * primeVal Q θ.1 = va * Q.ramificationIdx ℤ)
  have htype2 : ∀ Q ∈ S₂, primeVal Q θ.1 = (vb - va) * Q.ramificationIdx ℤ := by
    intro Q hQ2
    have hQfin : Q ∈ S := (Finset.mem_filter.mp hQ2).1
    have hnot1 : 6 * primeVal Q θ.1 ≠ va * Q.ramificationIdx ℤ := (Finset.mem_filter.mp hQ2).2
    have hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := Set.mem_toFinset.mp hQfin
    have : Q.IsPrime := hQ.1
    have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
    have hQne : Q ≠ ⊥ := primeOver_ne_bot hQ
    have he_pos : 0 < Q.ramificationIdx ℤ := ramificationIdx_pos_of_mem_primesOver hQ
    have hroot := theta_eq_zero hmin
    have hx : θ.1 ^ 7 ≠ 0 := pow_ne_zero 7 hθ
    have hy : (a : 𝓞 K) * θ.1 ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr ha) hθ
    have hz : (b : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hb
    have hvx : primeVal Q (θ.1 ^ 7) = 7 * primeVal Q θ.1 := primeVal_pow hθ 7
    have hvy : primeVal Q ((a : 𝓞 K) * θ.1) = va * Q.ramificationIdx ℤ + primeVal Q θ.1 := by
      rw [primeVal_mul (Int.cast_ne_zero.mpr ha) hθ, primeVal_intCast (p := p) ha]
    have hvz : primeVal Q (b : 𝓞 K) = vb * Q.ramificationIdx ℤ := primeVal_intCast (p := p) hb
    by_contra hne
    have hv_ne : va * Q.ramificationIdx ℤ + primeVal Q θ.1 ≠ vb * Q.ramificationIdx ℤ := by
      intro heq
      apply hne
      have hmul : (vb - va) * Q.ramificationIdx ℤ + va * Q.ramificationIdx ℤ =
          vb * Q.ramificationIdx ℤ := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hva_lt_vb)]
      omega
    rcases lt_or_gt_of_ne hnot1 with hlt1 | hgt1
    · have hxy : primeVal Q (θ.1 ^ 7) < primeVal Q ((a : 𝓞 K) * θ.1) := by
        rw [hvx, hvy]; omega
      have hxz : primeVal Q (θ.1 ^ 7) < primeVal Q (b : 𝓞 K) := by
        rw [hvx, hvz]; nlinarith
      exact not_strict_min_of_sum_three_eq_zero hQne hx hy hz hroot hxy hxz
    · rcases lt_or_gt_of_ne hv_ne with hlt2 | hgt2
      · have hyx : primeVal Q ((a : 𝓞 K) * θ.1) < primeVal Q (θ.1 ^ 7) := by
          rw [hvy, hvx]; omega
        have hyz : primeVal Q ((a : 𝓞 K) * θ.1) < primeVal Q (b : 𝓞 K) := by
          rw [hvy, hvz]; exact hlt2
        exact not_strict_min_of_sum_three_eq_zero hQne hy hx hz
          (by linear_combination hroot) hyx hyz
      · have hzx : primeVal Q (b : 𝓞 K) < primeVal Q (θ.1 ^ 7) := by
          rw [hvz, hvx]; nlinarith
        have hzy : primeVal Q (b : 𝓞 K) < primeVal Q ((a : 𝓞 K) * θ.1) := by
          rw [hvz, hvy]; exact hgt2
        exact not_strict_min_of_sum_three_eq_zero hQne hz hx hy
          (by linear_combination hroot) hzx hzy
  set E₁ := ∑ Q ∈ S₁, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  set E₂ := ∑ Q ∈ S₂, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  have hE_sum : E₁ + E₂ = 7 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact sum_ramification_inertia_eq_seven p hmin
  have hnorm_sum : vb = ∑ Q ∈ S, Q.inertiaDeg ℤ * primeVal Q θ.1 := by
    have h := padicValInt_norm_eq_sum (p := p) hθ
    rw [norm_theta hmin] at h
    have hneg : padicValInt p (-b) = padicValInt p b := by simp [padicValInt]
    rwa [hneg] at h
  have h6vb : 6 * vb = va * E₁ + 6 * (vb - va) * E₂ := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not S
      (fun Q ↦ 6 * primeVal Q θ.1 = va * Q.ramificationIdx ℤ)
      (fun Q ↦ Q.inertiaDeg ℤ * primeVal Q θ.1)).symm
    conv_lhs => rw [hnorm_sum, hsplit]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ1 ↦ ?_
      have h1 : 6 * primeVal Q θ.1 = va * Q.ramificationIdx ℤ := (Finset.mem_filter.mp hQ1).2
      calc 6 * (Q.inertiaDeg ℤ * primeVal Q θ.1)
          = Q.inertiaDeg ℤ * (6 * primeVal Q θ.1) := by ring
        _ = Q.inertiaDeg ℤ * (va * Q.ramificationIdx ℤ) := by rw [h1]
        _ = va * (Q.ramificationIdx ℤ * Q.inertiaDeg ℤ) := by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q hQ2 ↦ ?_
      rw [htype2 Q hQ2]
      ring
  have hE₂ : E₂ = 1 := by
    have h6vbZ : (6 : ℤ) * vb = va * E₁ + 6 * ((vb : ℤ) - va) * E₂ := by
      have hle : va ≤ vb := le_of_lt hva_lt_vb
      have := congrArg (Nat.cast (R := ℤ)) h6vb
      push_cast [hle] at this
      exact this
    have hE_sumZ : (E₁ : ℤ) + E₂ = 7 := by exact_mod_cast hE_sum
    have hfac : ((6 : ℤ) * vb - 7 * va) * ((E₂ : ℤ) - 1) = 0 := by
      nlinarith
    have hpos : (6 : ℤ) * vb - 7 * va ≠ 0 := by omega
    have hE₂Z : (E₂ : ℤ) = 1 := by
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exact absurd h0 hpos
      · omega
    exact_mod_cast hE₂Z
  have hE₁ : E₁ = 6 := by omega
  have hS₂_card : S₂.card ≤ 1 := by
    have hle : S₂.card ≤ E₂ := by
      calc S₂.card = ∑ _Q ∈ S₂, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ Q ∈ S₂, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
            refine Finset.sum_le_sum fun Q hQ2 ↦ ?_
            have hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
              Set.mem_toFinset.mp (Finset.mem_filter.mp hQ2).1
            exact Nat.mul_pos (ramificationIdx_pos_of_mem_primesOver hQ)
              (inertiaDeg_pos_of_mem_primesOver hQ)
    omega
  have hS₁_card : S₁.card ≤ 3 := by
    have hle : S₁.card * 2 ≤ E₁ := by
      calc S₁.card * 2 = ∑ _Q ∈ S₁, 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ Q ∈ S₁, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
            refine Finset.sum_le_sum fun Q hQ1 ↦ ?_
            have hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) :=
              Set.mem_toFinset.mp (Finset.mem_filter.mp hQ1).1
            have h1 : 6 * primeVal Q θ.1 = va * Q.ramificationIdx ℤ :=
              (Finset.mem_filter.mp hQ1).2
            have he_pos : 0 < Q.ramificationIdx ℤ := ramificationIdx_pos_of_mem_primesOver hQ
            have hf_pos : 0 < Q.inertiaDeg ℤ := inertiaDeg_pos_of_mem_primesOver hQ
            have he2 : 2 ≤ Q.ramificationIdx ℤ := by
              by_contra hlt
              have he1 : Q.ramificationIdx ℤ = 1 := by omega
              rw [he1, mul_one] at h1
              omega
            exact le_trans he2 (Nat.le_mul_of_pos_right _ hf_pos)
    omega
  have hcard_eq : S₁.card + S₂.card = S.card := by
    simpa [S₁, S₂, Finset.sum_const, smul_eq_mul] using
      Finset.sum_filter_add_sum_filter_not S
        (fun Q ↦ 6 * primeVal Q θ.1 = va * Q.ramificationIdx ℤ) (fun _ ↦ (1 : ℕ))
  omega

/-! ### Section 4: Quartic Factor Modulo $5$ and Theorem 1.3 -/

private theorem zmod5_discr_cases (a' b' : ZMod 5)
    (hD : -7 ^ 7 * b' ^ 6 - 6 ^ 6 * a' ^ 7 = 0) (hne : ¬ (a' = 0 ∧ b' = 0)) :
    (a' = 2 ∧ b' = 2) ∨ (a' = 2 ∧ b' = 3) ∨ (a' = 3 ∧ b' = 1) ∨ (a' = 3 ∧ b' = 4) := by
  revert a' b' hD hne
  decide

private theorem irreducible_quartic_zmod5 (a3 a2 a1 a0 : ZMod 5)
    (hroot : ∀ m : ZMod 5, m ^ 4 + a3 * m ^ 3 + a2 * m ^ 2 + a1 * m + a0 ≠ 0)
    (hquad : ∀ c d : ZMod 5,
      let e := a3 - c
      let f := a2 - c * e - d
      ¬ (c * f + d * e = a1 ∧ d * f = a0)) :
    Irreducible (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : (ZMod 5)[X]) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  set g : (ZMod 5)[X] := X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0
  have hg_deg : g.natDegree = 4 := by
    dsimp [g]
    compute_degree!
  have hg_mon : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg]
    simp [g]
  have hmap := hg_mon.irreducible_map_of_natDegree_eq_four (K := ZMod 5) hg_deg
    (fun m ↦ by simpa [g] using hroot m) ?_
  · rwa [Algebra.algebraMap_self, Polynomial.map_id] at hmap
  · intro c d hdvd
    obtain ⟨q, hq⟩ := hdvd
    set p2 : (ZMod 5)[X] := X ^ 2 + C c * X + C d
    have hp2_deg : p2.natDegree = 2 := by
      dsimp [p2]
      compute_degree!
    have hp2_mon : p2.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hp2_deg]
      simp [p2]
    have hq_ne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact hg_mon.ne_zero hq
    have hq_deg : q.natDegree = 2 := by
      have hmul := Polynomial.natDegree_mul hp2_mon.ne_zero hq_ne
      rw [← hq, hg_deg, hp2_deg] at hmul
      omega
    have hq_mon : q.Monic := by
      have hlc : (p2 * q).leadingCoeff = 1 := by rw [← hq]; exact hg_mon.leadingCoeff
      rw [Polynomial.leadingCoeff_mul, hp2_mon.leadingCoeff, one_mul] at hlc
      exact hlc
    have hq_eq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      ext n
      by_cases h0 : n = 0
      · subst h0; simp
      · by_cases h1 : n = 1
        · subst h1; simp
        · by_cases h2 : n = 2
          · subst h2
            have hlc : q.coeff 2 = 1 := by
              rw [← hq_deg]; exact hq_mon.leadingCoeff
            simp [hlc]
          · have hgt : 2 < n := by omega
            have hq0 : q.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            have hr0 : (X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) : (ZMod 5)[X]).coeff n = 0 := by
              apply Polynomial.coeff_eq_zero_of_natDegree_lt
              have hdeg_le :
                  (X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) : (ZMod 5)[X]).natDegree ≤ 2 := by
                compute_degree!
              omega
            rw [hq0, hr0]
    set e := q.coeff 1
    set f := q.coeff 0
    have hmul_eq : g = X ^ 4 + C (c + e) * X ^ 3 + C (f + c * e + d) * X ^ 2 +
        C (c * f + d * e) * X + C (d * f) := by
      rw [hq, hq_eq]
      simp only [map_add, map_mul]
      ring
    have hc3 : a3 = c + e := by
      have h := congrArg (fun P : (ZMod 5)[X] ↦ P.coeff 3) hmul_eq
      simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc2 : a2 = f + c * e + d := by
      have h := congrArg (fun P : (ZMod 5)[X] ↦ P.coeff 2) hmul_eq
      simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc1 : a1 = c * f + d * e := by
      have h := congrArg (fun P : (ZMod 5)[X] ↦ P.coeff 1) hmul_eq
      simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have hc0 : a0 = d * f := by
      have h := congrArg (fun P : (ZMod 5)[X] ↦ P.coeff 0) hmul_eq
      simp only [g, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C] at h
      simpa using h
    have he_eq : e = a3 - c := by linear_combination -hc3
    have hf_eq : f = a2 - c * e - d := by linear_combination -hc2
    exact hquad c d ⟨by rw [← he_eq, ← hf_eq]; exact hc1.symm,
      by rw [← he_eq, ← hf_eq]; exact hc0.symm⟩

private theorem irr_quartic_22 :
    Irreducible (X ^ 4 + C 2 * X ^ 3 + C 4 * X ^ 2 + C 2 * X + C 2 : (ZMod 5)[X]) :=
  irreducible_quartic_zmod5 2 4 2 2 (by decide) (by decide)

private theorem irr_quartic_23 :
    Irreducible (X ^ 4 + C 3 * X ^ 3 + C 4 * X ^ 2 + C 3 * X + C 2 : (ZMod 5)[X]) :=
  irreducible_quartic_zmod5 3 4 3 2 (by decide) (by decide)

private theorem irr_quartic_31 :
    Irreducible (X ^ 4 + C 4 * X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 2 : (ZMod 5)[X]) :=
  irreducible_quartic_zmod5 4 1 1 2 (by decide) (by decide)

private theorem irr_quartic_34 :
    Irreducible (X ^ 4 + C 1 * X ^ 3 + C 1 * X ^ 2 + C 4 * X + C 2 : (ZMod 5)[X]) :=
  irreducible_quartic_zmod5 1 1 4 2 (by decide) (by decide)

private theorem exists_primeOver_inertiaDeg_ge_four
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    {g : (ZMod 5)[X]} (hg_irr : Irreducible g) (hg_deg : g.natDegree = 4)
    (hdvd : g ∣ (minpoly ℤ θ.1).map (Int.castRingHom (ZMod 5))) :
    ∃ Q₀ ∈ (Ideal.span {((5 : ℕ) : ℤ)}).primesOver (𝓞 K), 4 ≤ Q₀.inertiaDeg ℤ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let φ : ℤ[X] →+* AdjoinRoot g :=
    (AdjoinRoot.mk g).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod 5)))
  have hφ_surj : Function.Surjective φ :=
    (AdjoinRoot.mk_surjective).comp
      (Polynomial.map_surjective (Int.castRingHom (ZMod 5)) ZMod.intCast_surjective)
  let θ_sub : θ.adjoin := ⟨θ.1, by rw [θ.adjoin_def]; exact Algebra.subset_adjoin rfl⟩
  let ev : ℤ[X] →+* θ.adjoin := (Polynomial.aeval θ_sub).toRingHom
  have hval : ∀ P : ℤ[X], ((ev P : θ.adjoin) : 𝓞 K) = Polynomial.aeval θ.1 P := by
    intro P
    have h := (Polynomial.aeval_algHom_apply θ.adjoin.val θ_sub P).symm
    exact h
  have hev_surj : Function.Surjective ev := by
    intro y
    obtain ⟨P, hP⟩ := (θ.mem_adjoin_iff y.1).mp y.2
    refine ⟨P, Subtype.ext ?_⟩
    rw [hval P, hP]
  have hker_le : RingHom.ker ev ≤ RingHom.ker φ := by
    intro P hP
    rw [RingHom.mem_ker] at hP ⊢
    have hP_val : Polynomial.aeval θ.1 P = 0 := by
      rw [← hval P, hP]
      rfl
    have hP_K : Polynomial.aeval (θ.1 : K) P = 0 := by
      have := congrArg (algebraMap (𝓞 K) K) hP_val
      simpa [Polynomial.aeval_algebraMap_apply] using this
    have hdvd_P : minpoly ℤ θ.1 ∣ P := by
      have hmin_eq : minpoly ℤ θ.1 = minpoly ℤ (θ.1 : K) := by
        exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
          (NumberField.RingOfIntegers.coe_injective (K := K)) θ.1).symm
      rw [hmin_eq]
      exact minpoly.isIntegrallyClosed_dvd θ.1.2 hP_K
    have hdvd_g : g ∣ P.map (Int.castRingHom (ZMod 5)) :=
      hdvd.trans (Polynomial.map_dvd (Int.castRingHom (ZMod 5)) hdvd_P)
    exact AdjoinRoot.mk_eq_zero.mpr hdvd_g
  let e_quot : ℤ[X] ⧸ RingHom.ker ev ≃+* θ.adjoin :=
    RingHom.quotientKerEquivOfSurjective hev_surj
  let ψ_quot : ℤ[X] ⧸ RingHom.ker ev →+* AdjoinRoot g :=
    Ideal.Quotient.lift (RingHom.ker ev) φ (fun P hP ↦ hker_le hP)
  let ψ : θ.adjoin →+* AdjoinRoot g := ψ_quot.comp e_quot.symm.toRingHom
  have hψ_surj : Function.Surjective ψ := by
    intro z
    obtain ⟨P, rfl⟩ := hφ_surj z
    refine ⟨ev P, ?_⟩
    have hsymm : e_quot.symm (ev P) = Ideal.Quotient.mk (RingHom.ker ev) P := by
      apply e_quot.injective
      rw [e_quot.apply_symm_apply]
      rfl
    change ψ_quot (e_quot.symm (ev P)) = φ P
    rw [hsymm]
    rfl
  let M : Ideal θ.adjoin := RingHom.ker ψ
  have hM_max : M.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ_surj
  have h5_mem : algebraMap ℤ θ.adjoin 5 ∈ M := by
    rw [RingHom.mem_ker]
    have h5ev : algebraMap ℤ θ.adjoin 5 = ev (C 5) :=
      (Polynomial.aeval_C θ_sub (5 : ℤ)).symm
    rw [h5ev]
    have hsymm : e_quot.symm (ev (C 5)) = Ideal.Quotient.mk (RingHom.ker ev) (C 5) := by
      apply e_quot.injective
      rw [e_quot.apply_symm_apply]
      rfl
    change ψ_quot (e_quot.symm (ev (C 5))) = 0
    rw [hsymm]
    change AdjoinRoot.mk g ((C (5 : ℤ)).map (Int.castRingHom (ZMod 5))) = 0
    rw [Polynomial.map_C, map_ofNat]
    have h5z : (5 : ZMod 5) = 0 := CharP.cast_eq_zero (ZMod 5) 5
    rw [h5z, map_zero, map_zero]
  have hM_under : M.under ℤ = Ideal.span {((5 : ℕ) : ℤ)} := by
    have h5p : Prime (5 : ℤ) :=
      Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)
    have h5_max : (Ideal.span {(5 : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible h5p.irreducible
    have hle : Ideal.span {(5 : ℤ)} ≤ M.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
      exact h5_mem
    have hne : M.under ℤ ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
    simpa using (h5_max.eq_of_le hne hle).symm
  have hint_alg : Algebra.IsIntegral θ.adjoin (𝓞 K) := by
    constructor
    intro x
    exact IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := ℤ) x)
  have hbot_le : (⊥ : Ideal (𝓞 K)).comap (algebraMap θ.adjoin (𝓞 K)) ≤ M := by
    intro x hx
    have hx0 : (x : 𝓞 K) = 0 := Ideal.mem_bot.mp hx
    have : x = 0 := Subtype.ext hx0
    rw [this]
    exact M.zero_mem
  obtain ⟨Q₀, _, hQ₀_prime, hQ₀_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (R := θ.adjoin) (S := 𝓞 K) M ⊥ hbot_le
  have hQ₀_under5 : Q₀.under ℤ = Ideal.span {((5 : ℕ) : ℤ)} := by
    have h1 : Q₀.under ℤ = (Q₀.under θ.adjoin).under ℤ := by
      ext n
      rfl
    rw [h1, hQ₀_over, hM_under]
  have hQ₀_mem : Q₀ ∈ (Ideal.span {((5 : ℕ) : ℤ)}).primesOver (𝓞 K) :=
    ⟨hQ₀_prime, ⟨hQ₀_under5.symm⟩⟩
  refine ⟨Q₀, hQ₀_mem, ?_⟩
  let e_M : θ.adjoin ⧸ M ≃+* AdjoinRoot g :=
    RingHom.quotientKerEquivOfSurjective hψ_surj
  let ι : θ.adjoin ⧸ M →+* 𝓞 K ⧸ Q₀ :=
    Ideal.Quotient.lift M ((Ideal.Quotient.mk Q₀).comp (algebraMap θ.adjoin (𝓞 K)))
      (fun x hx ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        rw [← hQ₀_over] at hx
        exact hx)
  have hι_inj : Function.Injective ι := by
    let : Field (θ.adjoin ⧸ M) := Ideal.Quotient.field M
    have : Q₀.IsPrime := hQ₀_prime
    exact RingHom.injective ι
  let emb : AdjoinRoot g →+* 𝓞 K ⧸ Q₀ := ι.comp e_M.symm.toRingHom
  have hemb_inj : Function.Injective emb := hι_inj.comp e_M.symm.injective
  have : Q₀.IsPrime := hQ₀_mem.1
  have : Q₀.LiesOver (Ideal.span {((5 : ℕ) : ℤ)}) := hQ₀_mem.2
  have hcard_Q₀ : Nat.card (𝓞 K ⧸ Q₀) = 5 ^ Q₀.inertiaDeg ℤ := by
    rw [← Ideal.absNorm_eq_natCard, Ideal.pow_inertiaDeg 5 Q₀]
  have hfin_Q₀ : Finite (𝓞 K ⧸ Q₀) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_Q₀]; positivity)
  have hcard_g : Nat.card (AdjoinRoot g) = 5 ^ 4 := by
    have hfin_g : Module.Finite (ZMod 5) (AdjoinRoot g) :=
      (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
    have hdim_g : Module.finrank (ZMod 5) (AdjoinRoot g) = 4 := by
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis hg_irr.ne_zero),
        AdjoinRoot.powerBasis_dim, hg_deg]
    rw [Module.natCard_eq_pow_finrank (K := ZMod 5) (V := AdjoinRoot g), Nat.card_zmod, hdim_g]
  have hle_card : Nat.card (AdjoinRoot g) ≤ Nat.card (𝓞 K ⧸ Q₀) :=
    Nat.card_le_card_of_injective emb hemb_inj
  rw [hcard_g, hcard_Q₀] at hle_card
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 5)).mp hle_card

private theorem not_isCommonIndexDivisor_five_of_not_both_dvd {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b)
    (hD : (5 : ℤ) ∣ trinomialDiscr a b)
    (hnot : ¬ ((5 : ℤ) ∣ a ∧ (5 : ℤ) ∣ b)) :
    ¬ TauCeti.NumberField.IsCommonIndexDivisor 5 K := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  let φ : ℤ →+* ZMod 5 := Int.castRingHom (ZMod 5)
  have hD5 : -7 ^ 7 * (φ b) ^ 6 - 6 ^ 6 * (φ a) ^ 7 = 0 := by
    have h0 : φ (trinomialDiscr a b) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hD
    rw [trinomialDiscr_def] at h0
    simpa only [map_sub, map_mul, map_neg, map_pow, map_ofNat] using h0
  have hne5 : ¬ (φ a = 0 ∧ φ b = 0) := by
    rintro ⟨ha0, hb0⟩
    exact hnot ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b 5).mp hb0⟩
  have htr_map : (minpoly ℤ θ.1).map φ = X ^ 7 + C (φ a) * X + C (φ b) := by
    rw [hmin, trinomial_def]
    simp [φ]
  have h5p : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero _ 5
  have hex_quartic : ∃ g : (ZMod 5)[X], Irreducible g ∧ g.natDegree = 4 ∧
      g ∣ (minpoly ℤ θ.1).map φ := by
    rcases zmod5_discr_cases (φ a) (φ b) hD5 hne5 with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨X ^ 4 + C 2 * X ^ 3 + C 4 * X ^ 2 + C 2 * X + C 2,
        irr_quartic_22, by compute_degree!, ?_⟩
      refine ⟨X ^ 3 + C 3 * X ^ 2 + 1, ?_⟩
      rw [htr_map, ha, hb]
      simp only [map_ofNat]
      linear_combination -(X ^ 6 + 2 * X ^ 5 + 3 * X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2) * h5p
    · refine ⟨X ^ 4 + C 3 * X ^ 3 + C 4 * X ^ 2 + C 3 * X + C 2,
        irr_quartic_23, by compute_degree!, ?_⟩
      refine ⟨X ^ 3 + C 2 * X ^ 2 + C 4, ?_⟩
      rw [htr_map, ha, hb]
      simp only [map_ofNat]
      linear_combination -(X ^ 6 + 2 * X ^ 5 + 3 * X ^ 4 + 4 * X ^ 3 + 4 * X ^ 2 +
        2 * X + 1) * h5p
    · refine ⟨X ^ 4 + C 4 * X ^ 3 + C 1 * X ^ 2 + C 1 * X + C 2,
        irr_quartic_31, by compute_degree!, ?_⟩
      refine ⟨X ^ 3 + C 1 * X ^ 2 + C 3, ?_⟩
      rw [htr_map, ha, hb]
      simp only [map_ofNat, map_one]
      linear_combination -(X ^ 6 + X ^ 5 + X ^ 4 + 3 * X ^ 3 + X ^ 2 + 1) * h5p
    · refine ⟨X ^ 4 + C 1 * X ^ 3 + C 1 * X ^ 2 + C 4 * X + C 2,
        irr_quartic_34, by compute_degree!, ?_⟩
      refine ⟨X ^ 3 + C 4 * X ^ 2 + C 2, ?_⟩
      rw [htr_map, ha, hb]
      simp only [map_ofNat, map_one]
      linear_combination -(X ^ 6 + X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + X) * h5p
  obtain ⟨g, hg_irr, hg_deg, hg_dvd⟩ := hex_quartic
  obtain ⟨Q₀, hQ₀_mem, hQ₀_deg⟩ :=
    exists_primeOver_inertiaDeg_ge_four (θ := θ) hg_irr hg_deg hg_dvd
  apply not_isCommonIndexDivisor_of_ncard_one_le hK 5 (by decide)
  rw [ncard_primesOverOfInertiaDeg_eq_card_filter]
  set S := ((Ideal.span {((5 : ℕ) : ℤ)}).primesOver (𝓞 K)).toFinset
  set F := S.filter fun Q ↦ Q.inertiaDeg ℤ = 1
  have hQ₀_S : Q₀ ∈ S := Set.mem_toFinset.mpr hQ₀_mem
  have hQ₀_notF : Q₀ ∉ F := by
    intro hmem
    have h1 : Q₀.inertiaDeg ℤ = 1 := (Finset.mem_filter.mp hmem).2
    omega
  have hF_sub : F ⊆ S.erase Q₀ := by
    intro Q hQ
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_filter.mp hQ).1⟩
    rintro rfl
    exact hQ₀_notF hQ
  have hQ₀_term : 4 ≤ Q₀.ramificationIdx ℤ * Q₀.inertiaDeg ℤ :=
    le_trans hQ₀_deg (Nat.le_mul_of_pos_left _ (ramificationIdx_pos_of_mem_primesOver hQ₀_mem))
  have hsum := sum_ramification_inertia_eq_seven 5 hmin
  have hsplit : Q₀.ramificationIdx ℤ * Q₀.inertiaDeg ℤ +
      ∑ Q ∈ S.erase Q₀, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 7 := by
    rw [Finset.add_sum_erase S (fun Q ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ) hQ₀_S]
    exact hsum
  have hF_le : F.card ≤ ∑ Q ∈ S.erase Q₀, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
    calc F.card = ∑ _Q ∈ F, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ Q ∈ F, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
          refine Finset.sum_le_sum fun Q hQ ↦ ?_
          have hQmem : Q ∈ (Ideal.span {((5 : ℕ) : ℤ)}).primesOver (𝓞 K) :=
            Set.mem_toFinset.mp (Finset.mem_filter.mp hQ).1
          exact Nat.mul_pos (ramificationIdx_pos_of_mem_primesOver hQmem)
            (inertiaDeg_pos_of_mem_primesOver hQmem)
      _ ≤ ∑ Q ∈ S.erase Q₀, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ :=
          Finset.sum_le_sum_of_subset hF_sub
  omega

/-- No prime $p \ge 5$ is a common index divisor of a degree-$7$ number field
$K = \mathbb{Q}(\theta)$ defined by an irreducible trinomial $x^7 + ax + b$. -/
theorem theorem_1_3 {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ¬ TauCeti.NumberField.IsCommonIndexDivisor p K := by
  have : Fact p.Prime := ⟨hp⟩
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  by_cases hp7 : 7 ≤ p
  · apply not_isCommonIndexDivisor_of_ncard_one_le hK p (by omega)
    have hmul := ncard_primesOverOfInertiaDeg_le_seven_div (K := K) p hK 1
    omega
  · have hp_eq : p = 5 := by
      interval_cases p
      · rfl
      · exact absurd hp (by decide)
    subst hp_eq
    obtain ⟨a', b', θ', hass, hmin'⟩ := exists_reduced_trinomial hmin
    by_cases hD : (5 : ℤ) ∣ trinomialDiscr a' b'
    · by_cases hboth : (5 : ℤ) ∣ a' ∧ (5 : ℤ) ∣ b'
      · obtain ⟨ha5, hb5⟩ := hboth
        have hb_ne : b' ≠ 0 := b_ne_zero_of_minpoly_trinomial hmin'
        have hvb1 : 1 ≤ padicValInt 5 b' := by
          have h := (padicValInt_dvd_iff (p := 5) 1 b').mp (by exact_mod_cast hb5)
          exact h.resolve_left hb_ne
        have hass5 : ¬ ((5 : ℤ) ^ 6 ∣ a' ∧ (5 : ℤ) ^ 7 ∣ b') :=
          (satisfiesAssumption1_iff a' b').mp hass 5 (by decide)
        by_cases ha0 : a' = 0
        · have hvb6 : padicValInt 5 b' ≤ 6 := by
            by_contra hgt
            have h7 : (5 : ℤ) ^ 7 ∣ b' :=
              (padicValInt_dvd_iff (p := 5) 7 b').mpr (Or.inr (by omega))
            exact hass5 ⟨by rw [ha0]; exact dvd_zero _, h7⟩
          apply not_isCommonIndexDivisor_of_ncard_one_le hK 5 (by decide)
          have hcard := card_primesOver_le_one_of_single_slope hmin' 5 hvb1 hvb6 (Or.inl ha0)
          exact le_trans (ncard_primesOverOfInertiaDeg_one_le_card 5) (by omega)
        · have hva1 : 1 ≤ padicValInt 5 a' := by
            have h := (padicValInt_dvd_iff (p := 5) 1 a').mp (by exact_mod_cast ha5)
            exact h.resolve_left ha0
          have hva_or_vb : padicValInt 5 a' ≤ 5 ∨ padicValInt 5 b' ≤ 6 := by
            by_contra hnor
            push Not at hnor
            exact hass5 ⟨(padicValInt_dvd_iff (p := 5) 6 a').mpr (Or.inr (by omega)),
              (padicValInt_dvd_iff (p := 5) 7 b').mpr (Or.inr (by omega))⟩
          rcases lt_trichotomy (6 * padicValInt 5 b') (7 * padicValInt 5 a') with
            hlt | heq | hgt
          · have hvb6 : padicValInt 5 b' ≤ 6 := by omega
            apply not_isCommonIndexDivisor_of_ncard_one_le hK 5 (by decide)
            have hcard := card_primesOver_le_one_of_single_slope hmin' 5 hvb1 hvb6 (Or.inr hlt)
            exact le_trans (ncard_primesOverOfInertiaDeg_one_le_card 5) (by omega)
          · exfalso
            have h6dvd : 6 ∣ padicValInt 5 a' :=
              (by decide : Nat.Coprime 6 7).dvd_of_dvd_mul_left ⟨padicValInt 5 b', heq.symm⟩
            have h7dvd : 7 ∣ padicValInt 5 b' :=
              (by decide : Nat.Coprime 7 6).dvd_of_dvd_mul_left ⟨padicValInt 5 a', heq⟩
            have h6le : 6 ≤ padicValInt 5 a' := Nat.le_of_dvd (by omega) h6dvd
            have h7le : 7 ≤ padicValInt 5 b' := Nat.le_of_dvd (by omega) h7dvd
            omega
          · have hva5 : padicValInt 5 a' ≤ 5 := by omega
            apply not_isCommonIndexDivisor_of_ncard_one_le hK 5 (by decide)
            have hcard := card_primesOver_le_four_of_two_slope hmin' 5 hva1 hva5 hgt
            exact le_trans (ncard_primesOverOfInertiaDeg_one_le_card 5) (by omega)
      · exact not_isCommonIndexDivisor_five_of_not_both_dvd hmin' hD hboth
    · intro hcid
      have hndvd_discr : ¬ (5 : ℤ) ∣ (minpoly ℤ θ'.1).discr := by
        rw [hmin', discr_trinomial, ← trinomialDiscr_def]
        exact hD
      exact θ'.not_dvd_index_of_not_dvd_discr_minpoly hndvd_discr (hcid.dvd_index θ')

/-! ### Section 5: Index-One Reduction and Pure Septic Fields ($a = 0$, Odd $b$) -/

private theorem fieldIndex_eq_one_of_not_cid_two_three {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b)
    (h2 : ¬ TauCeti.NumberField.IsCommonIndexDivisor 2 K)
    (h3 : ¬ TauCeti.NumberField.IsCommonIndexDivisor 3 K) :
    NumberField.fieldIndex K = 1 := by
  rw [NumberField.fieldIndex_eq_one_iff]
  intro p hp
  by_cases hp5 : 5 ≤ p
  · exact theorem_1_3 hmin hp hp5
  · have hp2 := hp.two_le
    interval_cases p
    · exact h2
    · exact h3
    · exact absurd hp (by decide)

private theorem padicValInt_eq_one_of_dvd_not_sq_dvd {p : ℕ} [Fact p.Prime] {n : ℤ}
    (hn : n ≠ 0) (hd1 : (p : ℤ) ∣ n) (hd2 : ¬ (p : ℤ) ^ 2 ∣ n) :
    padicValInt p n = 1 := by
  have hge : 1 ≤ padicValInt p n :=
    ((padicValInt_dvd_iff (p := p) 1 n).mp (by simpa using hd1)).resolve_left hn
  have hlt : padicValInt p n < 2 := by
    by_contra h2
    exact hd2 ((padicValInt_dvd_iff (p := p) 2 n).mpr (Or.inr (by omega)))
  omega

/-- If $K = \mathbb{Q}(\theta)$ is defined by $x^7 + b$ with $b$ odd, then the field index of $K$
equals $1$. -/
theorem remark_index_eq_one_of_a_eq_zero_odd_b {b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial 0 b) (hb : Odd b) :
    NumberField.fieldIndex K = 1 := by
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  refine fieldIndex_eq_one_of_not_cid_two_three hmin ?_ ?_
  · intro hcid
    have hndvd : ¬ (2 : ℤ) ∣ (minpoly ℤ θ.1).discr := by
      rw [hmin, discr_trinomial]
      have hodd7 : Odd (-7 ^ 7 : ℤ) := by decide
      have hodd : Odd (-7 ^ 7 * b ^ 6 - 6 ^ 6 * 0 ^ 7 : ℤ) := by
        simpa using hodd7.mul (hb.pow (n := 6))
      intro hdvd
      exact Int.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)
    exact θ.not_dvd_index_of_not_dvd_discr_minpoly hndvd (hcid.dvd_index θ)
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    suffices ∀ (n : ℕ) (b₀ : ℤ) (θ₀ : TauCeti.NumberField.IntegralPrimitiveElement K),
        b₀.natAbs = n → minpoly ℤ θ₀.1 = trinomial 0 b₀ →
        ¬ TauCeti.NumberField.IsCommonIndexDivisor 3 K by
      exact this b.natAbs b θ rfl hmin
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro b₀ θ₀ hbn hmin₀
      by_cases h37 : (3 : ℤ) ^ 7 ∣ b₀
      · have hb₀_ne : b₀ ≠ 0 := b_ne_zero_of_minpoly_trinomial hmin₀
        let b₁ : ℤ := b₀ / (3 : ℤ) ^ 7
        have hrootK : (θ₀.1 : K) ^ 7 + ((0 : ℤ) : K) * (θ₀.1 : K) + (b₀ : K) = 0 := by
          have h0 := congrArg (algebraMap (𝓞 K) K) (theta_eq_zero hmin₀)
          simpa using h0
        let α : K := (θ₀.1 : K) / ((3 : ℤ) : K)
        have hα_root : α ^ 7 + ((0 : ℤ) : K) * α + (b₁ : K) = 0 := by
          simpa [α, b₁] using
            scaling_reduction (by decide : (3 : ℤ) ≠ 0) (dvd_zero _) h37 hrootK
        have hα_int : IsIntegral ℤ α := by
          refine ⟨trinomial 0 b₁, trinomial_monic 0 b₁, ?_⟩
          rw [← Polynomial.aeval_def, trinomial_aeval]
          exact hα_root
        let β : 𝓞 K := ⟨α, hα_int⟩
        have hβ_prim : Algebra.adjoin ℚ {(β : K)} = ⊤ := by
          have hθ_eq : (θ₀.1 : K) = algebraMap ℚ K 3 * (β : K) := by
            have h3ne : ((3 : ℤ) : K) ≠ 0 := by norm_num
            change (θ₀.1 : K) = algebraMap ℚ K 3 * ((θ₀.1 : K) / ((3 : ℤ) : K))
            rw [map_ofNat]
            have h3eq : (3 : K) = ((3 : ℤ) : K) := by norm_num
            rw [h3eq, mul_div_cancel₀ _ h3ne]
          have hmem : (θ₀.1 : K) ∈ Algebra.adjoin ℚ {(β : K)} := by
            rw [hθ_eq]
            exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
              (Algebra.subset_adjoin rfl)
          rw [eq_top_iff, ← θ₀.2]
          exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hmem)
        let θ₁ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨β, hβ_prim⟩
        have hβ_not_int : β ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
          rintro ⟨k, hk⟩
          have htop : Algebra.adjoin ℚ {(β : K)} = ⊥ := by
            rw [eq_bot_iff]
            apply Algebra.adjoin_le
            rw [Set.singleton_subset_iff, ← hk]
            change algebraMap ℤ K k ∈ (⊥ : Subalgebra ℚ K)
            rw [IsScalarTower.algebraMap_apply ℤ ℚ K]
            exact Subalgebra.algebraMap_mem (⊥ : Subalgebra ℚ K) (k : ℚ)
          rw [hβ_prim] at htop
          have hfin := congrArg (fun S : Subalgebra ℚ K ↦ Module.finrank ℚ S) htop
          rw [Subalgebra.finrank_bot] at hfin
          have hfin_top : Module.finrank ℚ (⊤ : Subalgebra ℚ K) = Module.finrank ℚ K :=
            finrank_top ℚ K
          omega
        have hβ_aeval : Polynomial.aeval β (trinomial 0 b₁) = 0 := by
          rw [trinomial_aeval]
          apply Subtype.ext
          change (algebraMap (𝓞 K) K) (β ^ 7 + ((0 : ℤ) : 𝓞 K) * β + (b₁ : 𝓞 K)) = 0
          simp only [map_add, map_mul, map_pow, map_intCast]
          exact hα_root
        have hmin₁ : minpoly ℤ θ₁.1 = trinomial 0 b₁ :=
          minpoly_eq_of_aeval_eq_zero hK (trinomial_monic 0 b₁) (trinomial_natDegree 0 b₁)
            hβ_aeval hβ_not_int
        have hlt : b₁.natAbs < n := by
          rw [← hbn]
          have hmul : b₁ * (3 : ℤ) ^ 7 = b₀ := Int.ediv_mul_cancel h37
          have habs : b₁.natAbs * 3 ^ 7 = b₀.natAbs := by
            have := congrArg Int.natAbs hmul
            simpa [Int.natAbs_mul, Int.natAbs_pow] using this
          have hb1_pos : 0 < b₁.natAbs := by
            apply Nat.pos_of_ne_zero
            intro h0
            rw [h0, zero_mul] at habs
            exact hb₀_ne (Int.natAbs_eq_zero.mp habs.symm)
          omega
        exact ih b₁.natAbs hlt b₁ θ₁ rfl hmin₁
      · by_cases h3 : (3 : ℤ) ∣ b₀
        · have hb₀_ne : b₀ ≠ 0 := b_ne_zero_of_minpoly_trinomial hmin₀
          have hvb1 : 1 ≤ padicValInt 3 b₀ :=
            ((padicValInt_dvd_iff (p := 3) 1 b₀).mp (by exact_mod_cast h3)).resolve_left hb₀_ne
          have hvb6 : padicValInt 3 b₀ ≤ 6 := by
            by_contra hgt
            exact h37 ((padicValInt_dvd_iff (p := 3) 7 b₀).mpr (Or.inr (by omega)))
          apply not_isCommonIndexDivisor_of_ncard_one_le hK 3 (by decide)
          have hcard := card_primesOver_le_one_of_single_slope hmin₀ 3 hvb1 hvb6 (Or.inl rfl)
          exact le_trans (ncard_primesOverOfInertiaDeg_one_le_card 3) (by omega)
        · intro hcid
          have hndvd : ¬ (3 : ℤ) ∣ (minpoly ℤ θ₀.1).discr := by
            rw [hmin₀, discr_trinomial]
            intro hdvd
            have h3_dvd : (3 : ℤ) ∣ -7 ^ 7 * b₀ ^ 6 := by
              simpa using hdvd
            have h3_dvd_b6 : (3 : ℤ) ∣ b₀ ^ 6 := by
              have hcop : IsCoprime (3 : ℤ) (-7 ^ 7 : ℤ) := by decide
              exact hcop.dvd_of_dvd_mul_left h3_dvd
            have h3p : Prime (3 : ℤ) :=
              Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (3 : ℤ).natAbs)
            exact h3 (h3p.dvd_of_dvd_pow h3_dvd_b6)
          exact θ₀.not_dvd_index_of_not_dvd_discr_minpoly hndvd (hcid.dvd_index θ₀)

/-! ### Section 6: Corollary 5 ($a \equiv 15 \pmod{72}$, $b \equiv 12 \pmod{72}$) -/

private theorem separable_zmod2_cor5 :
    Separable (X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X : (ZMod 2)[X]) := by
  rw [Polynomial.separable_def]
  refine ⟨X ^ 2 + 1, X ^ 3 + X + 1, ?_⟩
  have hderiv :
      (X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X : (ZMod 2)[X]).derivative = X ^ 6 + X ^ 2 + 1 := by
    simp only [derivative_add, derivative_X_pow, derivative_X]
    have h7 : ((7 : ℕ) : ZMod 2) = 1 := by decide
    have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
    have h3 : ((3 : ℕ) : ZMod 2) = 1 := by decide
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h7, h4, h3, h2]
    simp
  rw [hderiv]
  have h2p : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  calc (X ^ 2 + 1) * (X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X) +
        (X ^ 3 + X + 1) * (X ^ 6 + X ^ 2 + 1)
      = 1 + 2 * (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + 2 * X ^ 3 + X ^ 2 + X) := by ring
    _ = 1 := by rw [h2p, zero_mul, add_zero]

private theorem not_isCommonIndexDivisor_two_cor5 {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b)
    (ha8 : a ≡ 7 [ZMOD 8]) (hb8 : b ≡ 4 [ZMOD 8]) :
    ¬ TauCeti.NumberField.IsCommonIndexDivisor 2 K := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  obtain ⟨u, hu⟩ : ∃ u : ℤ, a = 7 + 8 * u := by
    have hdvd : (8 : ℤ) ∣ a - 7 := (Int.modEq_iff_dvd.mp ha8.symm)
    obtain ⟨u, hu⟩ := hdvd
    exact ⟨u, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, b = 4 + 8 * v := by
    have hdvd : (8 : ℤ) ∣ b - 4 := (Int.modEq_iff_dvd.mp hb8.symm)
    obtain ⟨v, hv⟩ := hdvd
    exact ⟨v, by omega⟩
  let c4 : ℤ := -16 * u ^ 2 - 22 * u - 7
  let c3 : ℤ := -52 * u * v - 26 * u - 42 * v - 21
  let c2 : ℤ := 64 * u * v ^ 2 + 64 * u * v + 16 * u + 28 * v ^ 2 + 28 * v + 7
  let c1 : ℤ := 64 * u ^ 4 + 248 * u ^ 3 + 360 * u ^ 2 + 232 * u +
    56 * v ^ 3 + 84 * v ^ 2 + 42 * v + 63
  let c0 : ℤ := 32 * u ^ 3 * v + 16 * u ^ 3 + 96 * u ^ 2 * v + 48 * u ^ 2 +
    96 * u * v + 48 * u - 32 * v ^ 4 - 64 * v ^ 3 - 48 * v ^ 2 + 16 * v + 14
  let P : ℤ[X] := X ^ 7 + C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hP_deg : P.natDegree = 7 := by
    dsimp [P]
    compute_degree!
  have hP_mon : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C]
    norm_num
  let t : K := (θ.1 : K)
  have ht_root : t ^ 7 + (a : K) * t + (b : K) = 0 := by
    have h0 := congrArg (algebraMap (𝓞 K) K) (theta_eq_zero hmin)
    simpa [t] using h0
  let βK : K := (t ^ 4 + t) / 2
  have hβK_root : Polynomial.aeval βK P = 0 := by
    have h2ne : (2 : K) ≠ 0 := by norm_num
    have haK : (a : K) = 7 + 8 * (u : K) := by exact_mod_cast hu
    have hbK : (b : K) = 4 + 8 * (v : K) := by exact_mod_cast hv
    have hft : t ^ 7 + (7 + 8 * (u : K)) * t + (4 + 8 * (v : K)) = 0 := by
      rw [← haK, ← hbK]
      exact ht_root
    simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C]
    simp only [eq_intCast]
    dsimp only [βK, c4, c3, c2, c1, c0]
    push_cast
    field_simp [h2ne]
    linear_combination
      (t ^ 21 + 7 * t ^ 18 + t ^ 15 * (14 - 8 * (u : K)) + t ^ 14 * (-8 * (v : K) - 4) +
        t ^ 12 * (-56 * (u : K) - 14) + t ^ 11 * (-56 * (v : K) - 28) +
        t ^ 9 * (-64 * (u : K) ^ 2 - 232 * (u : K) - 119) +
        t ^ 8 * (128 * (u : K) * (v : K) + 64 * (u : K) - 56 * (v : K) - 28) +
        t ^ 7 * (64 * (v : K) ^ 2 + 64 * (v : K) + 16) +
        t ^ 6 * (-64 * (u : K) ^ 2 - 200 * (u : K) - 105) +
        t ^ 5 * (64 * (u : K) * (v : K) + 32 * (u : K) - 168 * (v : K) - 84) +
        t ^ 4 * (448 * (v : K) ^ 2 + 448 * (v : K) + 112) +
        t ^ 3 * (512 * (u : K) ^ 3 + 1536 * (u : K) ^ 2 + 1520 * (u : K) + 504) +
        t ^ 2 * (-512 * (u : K) ^ 2 * (v : K) - 256 * (u : K) ^ 2 -
          1088 * (u : K) * (v : K) - 544 * (u : K) - 672 * (v : K) - 336) +
        t * (512 * (u : K) * (v : K) ^ 2 + 512 * (u : K) * (v : K) + 128 * (u : K) +
          896 * (v : K) ^ 2 + 896 * (v : K) + 224) +
        (512 * (u : K) ^ 3 + 1536 * (u : K) ^ 2 + 1536 * (u : K) -
          512 * (v : K) ^ 3 - 768 * (v : K) ^ 2 - 384 * (v : K) + 448)) * hft
  have hβ_int : IsIntegral ℤ βK := ⟨P, hP_mon, by rwa [← Polynomial.aeval_def]⟩
  let β : 𝓞 K := ⟨βK, hβ_int⟩
  have hβ_not_int : β ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
    rintro ⟨m, hm⟩
    have hmK : βK = (m : K) := by
      have h := congrArg (algebraMap (𝓞 K) K) hm.symm
      change βK = algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) m) at h
      simpa using h
    have ht4 : t ^ 4 + t - (2 * m : K) = 0 := by
      dsimp [βK] at hmK
      have h2ne : (2 : K) ≠ 0 := by norm_num
      field_simp [h2ne] at hmK
      linear_combination hmK
    let Q4 : ℚ[X] := X ^ 4 + X - C (2 * (m : ℚ))
    have hQ4_ne : Q4 ≠ 0 := by
      intro h0
      have hlc : Q4.coeff 4 = 1 := by simp [Q4, Polynomial.coeff_X]
      rw [h0] at hlc
      simp at hlc
    have hQ4_deg : Q4.natDegree ≤ 4 := by
      dsimp [Q4]
      compute_degree!
    have hQ4_root : Polynomial.aeval t Q4 = 0 := by
      simp only [Q4, map_sub, map_add, map_pow, aeval_X, aeval_C, map_mul, map_ofNat]
      simpa using ht4
    have hdvdQ : minpoly ℚ t ∣ Q4 := minpoly.dvd ℚ t hQ4_root
    have hdeg_min : (minpoly ℚ t).natDegree = 7 := by
      dsimp [t]
      rw [NumberField.RingOfIntegers.minpoly_rat_coe, hmin,
        (trinomial_monic a b).natDegree_map, trinomial_natDegree]
    have hle := Polynomial.natDegree_le_of_dvd hdvdQ hQ4_ne
    omega
  let θβ : TauCeti.NumberField.IntegralPrimitiveElement K :=
    ⟨β, isIntegralPrimitive_of_not_mem_range_int hK hβ_not_int⟩
  have hβ_aeval : Polynomial.aeval β P = 0 := by
    apply Subtype.ext
    change (algebraMap (𝓞 K) K) (Polynomial.aeval β P) = 0
    rw [← Polynomial.aeval_algebraMap_apply]
    exact hβK_root
  have hmin_β : minpoly ℤ θβ.1 = P :=
    minpoly_eq_of_aeval_eq_zero hK hP_mon hP_deg hβ_aeval hβ_not_int
  have hmap2 : (minpoly ℤ θβ.1).map (Int.castRingHom (ZMod 2)) =
      X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X := by
    rw [hmin_β]
    let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    have hφ2 : φ 2 = 0 := by
      rw [map_ofNat]
      exact CharP.cast_eq_zero (ZMod 2) 2
    have hc4' : φ c4 = 1 := by
      have : c4 = 2 * (-8 * u ^ 2 - 11 * u - 4) + 1 := by dsimp [c4]; ring
      rw [this, map_add, map_mul, map_one, hφ2, zero_mul, zero_add]
    have hc3' : φ c3 = 1 := by
      have : c3 = 2 * (-26 * u * v - 13 * u - 21 * v - 11) + 1 := by dsimp [c3]; ring
      rw [this, map_add, map_mul, map_one, hφ2, zero_mul, zero_add]
    have hc2' : φ c2 = 1 := by
      have : c2 = 2 * (32 * u * v ^ 2 + 32 * u * v + 8 * u + 14 * v ^ 2 + 14 * v + 3) + 1 := by
        dsimp [c2]; ring
      rw [this, map_add, map_mul, map_one, hφ2, zero_mul, zero_add]
    have hc1' : φ c1 = 1 := by
      have : c1 = 2 * (32 * u ^ 4 + 124 * u ^ 3 + 180 * u ^ 2 + 116 * u +
          28 * v ^ 3 + 42 * v ^ 2 + 21 * v + 31) + 1 := by dsimp [c1]; ring
      rw [this, map_add, map_mul, map_one, hφ2, zero_mul, zero_add]
    have hc0' : φ c0 = 0 := by
      have : c0 = 2 * (16 * u ^ 3 * v + 8 * u ^ 3 + 48 * u ^ 2 * v + 24 * u ^ 2 +
          48 * u * v + 24 * u - 16 * v ^ 4 - 32 * v ^ 3 - 24 * v ^ 2 + 8 * v + 7) := by
        dsimp [c0]; ring
      rw [this, map_mul, hφ2, zero_mul]
    simp only [P, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    change X ^ 7 + C (φ c4) * X ^ 4 + C (φ c3) * X ^ 3 + C (φ c2) * X ^ 2 +
      C (φ c1) * X + C (φ c0) = X ^ 7 + X ^ 4 + X ^ 3 + X ^ 2 + X
    rw [hc4', hc3', hc2', hc1', hc0']
    simp
  have hsq : Squarefree ((minpoly ℤ θβ.1).map (Int.castRingHom (ZMod 2))) := by
    rw [hmap2]
    exact separable_zmod2_cor5.squarefree
  intro hcid
  exact θβ.not_dvd_index_of_squarefree_map hsq (hcid.dvd_index θβ)

/-- If $K = \mathbb{Q}(\theta)$ is defined by an irreducible trinomial $x^7 + ax + b$ with
$a \equiv 15 \pmod{72}$ and $b \equiv 12 \pmod{72}$, then the field index of $K$ equals $1$. -/
theorem corollary_5 {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b)
    (ha : a ≡ 15 [ZMOD 72]) (hb : b ≡ 12 [ZMOD 72]) :
    NumberField.fieldIndex K = 1 := by
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  refine fieldIndex_eq_one_of_not_cid_two_three hmin ?_ ?_
  · have ha8 : a ≡ 7 [ZMOD 8] := (ha.of_dvd (by decide)).trans (by decide)
    have hb8 : b ≡ 4 [ZMOD 8] := (hb.of_dvd (by decide)).trans (by decide)
    exact not_isCommonIndexDivisor_two_cor5 hmin ha8 hb8
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have ha9 : a ≡ 6 [ZMOD 9] := (ha.of_dvd (by decide)).trans (by decide)
    have hb9 : b ≡ 3 [ZMOD 9] := (hb.of_dvd (by decide)).trans (by decide)
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0] at ha9
      exact absurd ha9 (by decide)
    have hb_ne : b ≠ 0 := b_ne_zero_of_minpoly_trinomial hmin
    have hva : padicValInt 3 a = 1 := by
      apply padicValInt_eq_one_of_dvd_not_sq_dvd ha_ne
      · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ha9.symm
        exact ⟨3 * k + 2, by omega⟩
      · intro h9
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ha9.symm
        obtain ⟨m, hm⟩ := h9
        omega
    have hvb : padicValInt 3 b = 1 := by
      apply padicValInt_eq_one_of_dvd_not_sq_dvd hb_ne
      · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hb9.symm
        exact ⟨3 * k + 1, by omega⟩
      · intro h9
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hb9.symm
        obtain ⟨m, hm⟩ := h9
        omega
    apply not_isCommonIndexDivisor_of_ncard_one_le hK 3 (by decide)
    have hcard := card_primesOver_le_one_of_single_slope hmin 3
      (by omega) (by omega) (Or.inr (by omega))
    exact le_trans (ncard_primesOverOfInertiaDeg_one_le_card 3) (by omega)

/-! ### Section 7: Analysis of $x^7 + 17x + 51$ -/

/-- The trinomial $x^7 + 17x + 51$ is irreducible in $\mathbb{Z}[x]$ by Eisenstein's criterion at
$p = 17$. -/
theorem irreducible_trinomial_17_51 : Irreducible (trinomial 17 51) := by
  have h17 : Prime (17 : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (17 : ℤ).natAbs)
  have hP : (Ideal.span {(17 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (17 : ℤ) ≠ 0)).mpr h17
  apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(17 : ℤ)}) hP
  · rw [Polynomial.leadingCoeff, trinomial_natDegree]
    have hlc : (trinomial 17 51).coeff 7 = 1 := by simp [trinomial_def, Polynomial.coeff_X]
    rw [hlc, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [Polynomial.degree_eq_natDegree (trinomial_ne_zero 17 51), trinomial_natDegree] at hn
    have hn7 : n < 7 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [trinomial_def, Polynomial.coeff_X]
  · rw [Polynomial.degree_eq_natDegree (trinomial_ne_zero 17 51), trinomial_natDegree]
    decide
  · rw [trinomial_coeff_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    decide
  · exact (trinomial_monic 17 51).isPrimitive

/-- The linear coefficient $a = 17$ is not congruent to $5$ modulo $9$. -/
theorem example_1_not_hyp_corollary_4 : ¬ ((17 : ℤ) ≡ 5 [ZMOD 9]) := by
  decide

/-- The number field defined by $x^7 + 17x + 51$ has field index $1$. -/
theorem example_1_fieldIndex_eq_one {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial 17 51) :
    NumberField.fieldIndex K = 1 := by
  classical
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  refine fieldIndex_eq_one_of_not_cid_two_three hmin ?_ ?_
  · intro hcid
    have hndvd : ¬ (2 : ℤ) ∣ (minpoly ℤ θ.1).discr := by
      rw [hmin, discr_trinomial]
      decide
    exact θ.not_dvd_index_of_not_dvd_discr_minpoly hndvd (hcid.dvd_index θ)
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    apply not_isCommonIndexDivisor_of_ncard_one_le hK 3 (by decide)
    refine le_trans (ncard_primesOverOfInertiaDeg_one_le_card 3) ?_
    set S := ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)).toFinset
    set S₀ := S.filter fun Q ↦ θ.1 ∈ Q
    set S₁ := S.filter fun Q ↦ θ.1 - 1 ∈ Q
    set S₂ := S.filter fun Q ↦ θ.1 + 1 ∈ Q
    have hcover : S ⊆ S₀ ∪ S₁ ∪ S₂ := by
      intro Q hQfin
      have hQ : Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := Set.mem_toFinset.mp hQfin
      have h3_mem : (3 : 𝓞 K) ∈ Q := by
        have h1 : ((3 : ℕ) : ℤ) ∈ Ideal.span {((3 : ℕ) : ℤ)} := Ideal.subset_span rfl
        rw [hQ.2.over] at h1
        simpa [Ideal.mem_comap] using h1
      have hroot := theta_eq_zero hmin
      have hfac : θ.1 * (θ.1 - 1) ^ 3 * (θ.1 + 1) ^ 3 =
          -(3 : 𝓞 K) * (θ.1 ^ 5 - θ.1 ^ 3 + 6 * θ.1 + 17) := by
        linear_combination hroot
      have hprod_mem : θ.1 * (θ.1 - 1) ^ 3 * (θ.1 + 1) ^ 3 ∈ Q := by
        rw [hfac]
        exact Q.mul_mem_right _ (Q.neg_mem h3_mem)
      rcases hQ.1.mem_or_mem hprod_mem with h01 | h2
      · rcases hQ.1.mem_or_mem h01 with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hQfin, h0⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hQfin, hQ.1.mem_of_pow_mem 3 h1⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hQfin, hQ.1.mem_of_pow_mem 3 h2⟩)
    have hcard_bound : ∀ {x : 𝓞 K}, x ≠ 0 → padicValInt 3 (Algebra.norm ℤ x) = 1 →
        (S.filter fun Q ↦ x ∈ Q).card ≤ 1 := by
      intro x hx hval1
      have hsum := padicValInt_norm_eq_sum (p := 3) hx
      rw [hval1] at hsum
      calc (S.filter fun Q ↦ x ∈ Q).card
          = ∑ _Q ∈ S.filter fun Q ↦ x ∈ Q, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ Q ∈ S.filter fun Q ↦ x ∈ Q, Q.inertiaDeg ℤ * primeVal Q x := by
            refine Finset.sum_le_sum fun Q hQf ↦ ?_
            have hQ : Q ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) :=
              Set.mem_toFinset.mp (Finset.mem_filter.mp hQf).1
            have : Q.IsPrime := hQ.1
            have hxQ : x ∈ Q := (Finset.mem_filter.mp hQf).2
            exact Nat.mul_pos (inertiaDeg_pos_of_mem_primesOver hQ)
              ((primeVal_pos_iff (primeOver_ne_bot hQ) hx).mpr hxQ)
        _ ≤ ∑ Q ∈ S, Q.inertiaDeg ℤ * primeVal Q x :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 1 := hsum.symm
    have hθ_ne : θ.1 ≠ 0 := theta_ne_zero_of_b_ne_zero hmin (by decide)
    have hθ1_ne : θ.1 - 1 ≠ 0 := by
      intro h0
      have hr := theta_eq_zero hmin
      rw [sub_eq_zero.mp h0] at hr
      have h69 : ((69 : ℤ) : 𝓞 K) = 0 := by push_cast; linear_combination hr
      exact (by decide : (69 : ℤ) ≠ 0) (Int.cast_eq_zero.mp h69)
    have hθm1_ne : θ.1 + 1 ≠ 0 := by
      intro h0
      have hr := theta_eq_zero hmin
      rw [eq_neg_of_add_eq_zero_left h0] at hr
      have h33 : ((33 : ℤ) : 𝓞 K) = 0 := by push_cast; linear_combination hr
      exact (by decide : (33 : ℤ) ≠ 0) (Int.cast_eq_zero.mp h33)
    have hval0 : padicValInt 3 (Algebra.norm ℤ θ.1) = 1 := by
      rw [norm_theta hmin]
      exact padicValInt_eq_one_of_dvd_not_sq_dvd (by decide) (by decide) (by decide)
    have hval1 : padicValInt 3 (Algebra.norm ℤ (θ.1 - 1)) = 1 := by
      have hn := norm_theta_sub hmin 1
      rw [Int.cast_one] at hn
      rw [hn]
      exact padicValInt_eq_one_of_dvd_not_sq_dvd (by decide) (by decide) (by decide)
    have hval2 : padicValInt 3 (Algebra.norm ℤ (θ.1 + 1)) = 1 := by
      have hn := norm_theta_add hmin 1
      rw [Int.cast_one] at hn
      rw [hn]
      exact padicValInt_eq_one_of_dvd_not_sq_dvd (by decide) (by decide) (by decide)
    have h0 : S₀.card ≤ 1 := hcard_bound hθ_ne hval0
    have h1 : S₁.card ≤ 1 := hcard_bound hθ1_ne hval1
    have h2 : S₂.card ≤ 1 := hcard_bound hθm1_ne hval2
    have hle := Finset.card_le_card hcover
    have hu1 := Finset.card_union_le (S₀ ∪ S₁) S₂
    have hu2 := Finset.card_union_le S₀ S₁
    omega

/-- Any integral primitive element with minimal polynomial $x^7 + 17x + 51$ has index $1$. -/
theorem example_1_index_eq_one {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial 17 51) : θ.index = 1 := by
  have h17_3ne : (3 : ZMod 17) ≠ 0 := by decide
  have h3_ne_neg1_1 : (-1 : ZMod 3) ≠ 1 := by decide
  have h3_ne_1_neg1 : (1 : ZMod 3) ≠ -1 := by decide
  have h3_eval1 : (1 ^ 5 - 1 ^ 3 + 6 * 1 + 17 : ZMod 3) ≠ 0 := by decide
  have h3_evalm1 : ((-1) ^ 5 - (-1) ^ 3 + 6 * (-1) + 17 : ZMod 3) ≠ 0 := by decide
  have h17_ndvd : ¬ 17 ∣ θ.index := by
    have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let φ : Unit → (ZMod 17)[X] := fun _ ↦ X
    let e : Unit → ℕ := fun _ ↦ 7
    let Φ : Unit → ℤ[X] := fun _ ↦ X
    let H : ℤ[X] := X + C 3
    have hH : C (17 : ℤ) * H = minpoly ℤ θ.1 - ∏ i : Unit, Φ i ^ e i := by
      rw [hmin, trinomial_def]
      simp [Φ, e, H]
      ring
    refine θ.not_dvd_index_of_forall_eq_one_or_not_dvd_map (p := 17)
      (φ := φ) (e := e) (Φ := Φ) (H := H)
      (fun _ ↦ Polynomial.irreducible_X) (fun _ ↦ Polynomial.monic_X)
      (fun _ _ _ ↦ rfl) (fun _ ↦ by decide) (fun _ ↦ by simp [φ, Φ]) hH ?_
    intro _
    right
    intro hdvd
    have heval : (H.map (Int.castRingHom (ZMod 17))).eval 0 = 0 := by
      rcases hdvd with ⟨q, hq⟩
      simp [φ, hq]
    have h3 : (3 : ZMod 17) = 0 := by simpa [H] using heval
    exact h17_3ne h3
  have h3_ndvd : ¬ 3 ∣ θ.index := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    let φ : Fin 3 → (ZMod 3)[X] := ![X, X - C 1, X + C 1]
    let e : Fin 3 → ℕ := ![1, 3, 3]
    let Φ : Fin 3 → ℤ[X] := ![X, X - C 1, X + C 1]
    let H : ℤ[X] := X ^ 5 - X ^ 3 + C 6 * X + C 17
    have hH : C (3 : ℤ) * H = minpoly ℤ θ.1 - ∏ i : Fin 3, Φ i ^ e i := by
      rw [hmin, trinomial_def, Fin.prod_univ_three]
      simp [Φ, e, H]
      ring
    have hφ_irr : ∀ i : Fin 3, Irreducible (φ i) := by
      intro i; fin_cases i
      · exact Polynomial.irreducible_X
      · dsimp [φ]; exact Polynomial.irreducible_of_degree_eq_one (by rw [degree_X_sub_C])
      · dsimp [φ]; exact Polynomial.irreducible_of_degree_eq_one (by rw [degree_X_add_C])
    have hφ_mon : ∀ i : Fin 3, (φ i).Monic := by
      intro i; fin_cases i
      · exact Polynomial.monic_X
      · exact Polynomial.monic_X_sub_C 1
      · exact Polynomial.monic_X_add_C 1
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      have h0 := congrArg (fun P : (ZMod 3)[X] ↦ P.eval 0) hij
      fin_cases i <;> fin_cases j
      · rfl
      · simp [φ] at h0
      · simp [φ] at h0
      · simp [φ] at h0
      · rfl
      · exact absurd (by simpa [φ] using h0) h3_ne_neg1_1
      · simp [φ] at h0
      · exact absurd (by simpa [φ] using h0) h3_ne_1_neg1
      · rfl
    have hΦ_map : ∀ i : Fin 3, (Φ i).map (Int.castRingHom (ZMod 3)) = φ i := by
      intro i; fin_cases i <;> simp [Φ, φ]
    refine θ.not_dvd_index_of_forall_eq_one_or_not_dvd_map (p := 3)
      (φ := φ) (e := e) (Φ := Φ) (H := H)
      hφ_irr hφ_mon hφ_inj (fun i ↦ by fin_cases i <;> decide) hΦ_map hH ?_
    intro i; fin_cases i
    · left; rfl
    · right
      intro hdvd
      have heval : (H.map (Int.castRingHom (ZMod 3))).eval 1 = 0 := by
        rcases hdvd with ⟨q, hq⟩
        simp [φ, hq]
      have h2 : (1 ^ 5 - 1 ^ 3 + 6 * 1 + 17 : ZMod 3) = 0 := by simpa [H] using heval
      exact h3_eval1 h2
    · right
      intro hdvd
      have heval : (H.map (Int.castRingHom (ZMod 3))).eval (-1) = 0 := by
        rcases hdvd with ⟨q, hq⟩
        simp [φ, hq]
      have h2 : ((-1) ^ 5 - (-1) ^ 3 + 6 * (-1) + 17 : ZMod 3) = 0 := by simpa [H] using heval
      exact h3_evalm1 h2
  by_contra hne
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hdiscr := discr_trinomial_eq_index_sq_mul_discr θ hmin
  have hval : (-7 ^ 7 * (51 : ℤ) ^ 6 - 6 ^ 6 * (17 : ℤ) ^ 7 : ℤ) =
      -(17 ^ 6 * 3 ^ 7 * 31 * 8867) := by norm_num
  rw [hval] at hdiscr
  have hp2_dvd : (p : ℤ) ^ 2 ∣ -(17 ^ 6 * 3 ^ 7 * 31 * 8867 : ℤ) := by
    rw [hdiscr]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr hp_dvd) 2) _
  have hp2_nat : p ^ 2 ∣ 17 ^ 6 * 3 ^ 7 * 31 * 8867 := by
    have := dvd_neg.mp hp2_dvd
    exact Int.natCast_dvd_natCast.mp (by exact_mod_cast this)
  have hp_ne17 : p ≠ 17 := fun h ↦ h17_ndvd (h ▸ hp_dvd)
  have hp_ne3 : p ≠ 3 := fun h ↦ h3_ndvd (h ▸ hp_dvd)
  have hcop17 : Nat.Coprime (p ^ 2) (17 ^ 6) :=
    ((Nat.coprime_primes hp (by norm_num)).mpr hp_ne17).pow 2 6
  have hcop3 : Nat.Coprime (p ^ 2) (3 ^ 7) :=
    ((Nat.coprime_primes hp (by norm_num)).mpr hp_ne3).pow 2 7
  have hcop_prod : Nat.Coprime (p ^ 2) (17 ^ 6 * 3 ^ 7) := hcop17.mul_right hcop3
  have hdvd_rem : p ^ 2 ∣ 31 * 8867 := by
    rw [mul_assoc (17 ^ 6 * 3 ^ 7) 31 8867] at hp2_nat
    exact hcop_prod.dvd_of_dvd_mul_left hp2_nat
  have hp_dvd_rem : p ∣ 31 * 8867 := dvd_trans (dvd_pow_self p (by decide)) hdvd_rem
  have hp31 : Nat.Prime 31 := by norm_num
  have hp8867 : Nat.Prime 8867 := by norm_num
  rcases hp.dvd_mul.mp hp_dvd_rem with h31 | h8867
  · have := (Nat.prime_dvd_prime_iff_eq hp hp31).mp h31
    subst this; norm_num at hdvd_rem
  · have := (Nat.prime_dvd_prime_iff_eq hp hp8867).mp h8867
    subst this; norm_num at hdvd_rem

/-- Every septic number field defined by $x^7 + 17x + 51$ is monogenic ($\mathcal{O}_K =
\mathbb{Z}[\theta]$). -/
theorem example_1_isMonogenic {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial 17 51) : TauCeti.NumberField.IsMonogenic K :=
  TauCeti.NumberField.isMonogenic_iff_exists_index_eq_one.mpr ⟨θ, example_1_index_eq_one hmin⟩

/-- Disproof of the claim in Example 1 that the number field defined by $x^7 + 17x + 51$ is
non-monogenic: the field is in fact monogenic with $\mathrm{ind}\,\theta = 1$. -/
theorem disproof_example_1 :
    ¬ (∀ (K : Type) [Field K] [NumberField K]
      (θ : TauCeti.NumberField.IntegralPrimitiveElement K),
      minpoly ℤ θ.1 = trinomial 17 51 → ¬ TauCeti.NumberField.IsMonogenic K) := by
  intro hall
  obtain ⟨K, _, _, θ, hmin⟩ :=
    exists_numberField_of_irreducible_trinomial irreducible_trinomial_17_51
  exact hall K θ hmin (example_1_isMonogenic hmin)

end DegreeSevenHelpers

end Papers.arxiv_2301_00365
