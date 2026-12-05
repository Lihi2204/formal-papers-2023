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

public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2301_00365.Defs
public import TauCeti.NumberTheory.NumberField.Index.CommonIndexDivisor
public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.RingTheory.Polynomial.Monic.Irreducible

/-!
# Corollary 1 (Sound Case) and Example 2 for $x^7 + ax + b$

This module provides shared valuation and prime-counting lemmas and proves the sound case of
Corollary 1 ($8 \mid (a + 1)$ and $8 \mid b$) together with Example 2 ($x^7 + 7x + 56$) of
arXiv:2301.00365, under standard Lean axioms.

## Main results

* `isCommonIndexDivisor_two_of_eight_dvd_add_one` and `corollary_1_plus` — if $8 \mid (a + 1)$
  and $8 \mid b$, then $2 \mid i(K)$ and $K$ is not monogenic.
* `irreducible_trinomial_7_56` and `example_2` — $x^7 + 7x + 56$ is irreducible and defines a
  non-monogenic number field with $2 \mid i(K)$.
-/

public section

namespace Papers.arxiv_2301_00365

open Polynomial
open scoped NumberField

/-! ### Section 1: Valuation and Prime-Counting Lemmas -/

section Helpers

variable {K : Type*} [Field K] [NumberField K]

private theorem span_prime_isMaximal (p : ℕ) [Fact p.Prime] :
    (Ideal.span {(p : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using (Fact.out : p.Prime))).irreducible

/-- Every prime ideal of `𝓞 K` lying over `(p)` is nonzero. -/
theorem primeOver_ne_bot {p : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : Q ≠ ⊥ := by
  intro hbot
  have hover := hQ.2.over
  rw [hbot] at hover
  have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
  rw [hover] at hp_mem
  exact (Fact.out : p.Prime).ne_zero (by simpa using Ideal.mem_bot.mp hp_mem)

omit [NumberField K] in
/-- Every prime ideal lying over `(p)` contains `p`. -/
theorem natCast_mem_primeOver {p : ℕ} {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : (p : 𝓞 K) ∈ Q := by
  have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.subset_span rfl
  rw [hQ.2.over] at hp_mem
  simpa using hp_mem

omit [NumberField K] in
/-- An integer `n` lies in a prime ideal above `(p)` if and only if `p ∣ n`. -/
theorem intCast_mem_primeOver_iff {p : ℕ} {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) (n : ℤ) :
    (n : 𝓞 K) ∈ Q ↔ (p : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, hQ.2.over]
  simp [Ideal.mem_comap]

omit [NumberField K] in
/-- A prime ideal of `𝓞 K` does not contain `1`. -/
theorem not_one_mem_prime {Q : Ideal (𝓞 K)} (hQ : Q.IsPrime) (h1 : (1 : 𝓞 K) ∈ Q) :
    False :=
  hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q h1 isUnit_one)

/-- Every prime ideal lying over `(p)` has positive ramification index. -/
theorem ramificationIdx_pos_of_primeOver {p : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : 0 < Q.ramificationIdx ℤ := by
  have : Q.IsPrime := hQ.1
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  rw [← primeVal_prime_eq_ramificationIdx (p := p)]
  exact (primeVal_pos_iff (primeOver_ne_bot hQ)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr (natCast_mem_primeOver hQ)

/-- Every prime ideal lying over `(p)` has positive inertia degree. -/
theorem inertiaDeg_pos_of_primeOver {p : ℕ} {Q : Ideal (𝓞 K)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)) : 0 < Q.inertiaDeg ℤ := by
  have : Q.IsPrime := hQ.1
  exact Ideal.inertiaDeg_pos (R := ℤ) (q := Q)

/-- An element outside a nonzero prime ideal `Q` has `Q`-adic valuation `0`. -/
theorem primeVal_eq_zero_of_not_mem {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    {x : 𝓞 K} (hx : x ∉ Q) : primeVal Q x = 0 := by
  by_cases h0 : x = 0
  · exact absurd (h0 ▸ Q.zero_mem) hx
  · by_contra hpos
    exact hx ((primeVal_pos_iff hQ h0).mp (Nat.pos_of_ne_zero hpos))

/-- Negation preserves the `Q`-adic valuation. -/
theorem primeVal_neg (Q : Ideal (𝓞 K)) (x : 𝓞 K) : primeVal Q (-x) = primeVal Q x := by
  rw [primeVal_def, primeVal_def, Ideal.span_singleton_neg]

/-- Ultrametric minimum-attained-twice property for a three-term zero sum. -/
theorem primeVal_three_sum_zero {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    {x y z : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hsum : x + y + z = 0) :
    (primeVal Q x = primeVal Q y ∧ primeVal Q x ≤ primeVal Q z) ∨
    (primeVal Q y = primeVal Q z ∧ primeVal Q y ≤ primeVal Q x) ∨
    (primeVal Q x = primeVal Q z ∧ primeVal Q x ≤ primeVal Q y) := by
  have hxy_ne : x + y ≠ 0 := fun h0 ↦ hz (by rwa [h0, zero_add] at hsum)
  have hxy_eq : primeVal Q (x + y) = primeVal Q z := by
    rw [eq_neg_of_add_eq_zero_left hsum, primeVal_neg]
  by_cases hlt1 : primeVal Q x < primeVal Q y
  · have h := (primeVal_add_eq_left hQ hx hy hlt1).2
    rw [hxy_eq] at h
    exact Or.inr (Or.inr ⟨h.symm, le_of_lt (h ▸ hlt1)⟩)
  · by_cases hlt2 : primeVal Q y < primeVal Q x
    · have h := (primeVal_add_eq_left hQ hy hx hlt2).2
      rw [add_comm, hxy_eq] at h
      exact Or.inr (Or.inl ⟨h.symm, le_of_lt (h ▸ hlt2)⟩)
    · have heq : primeVal Q x = primeVal Q y := by omega
      have hge := primeVal_add_ge_min hQ hx hy hxy_ne
      rw [heq, min_self, hxy_eq] at hge
      exact Or.inl ⟨heq, heq ▸ hge⟩

/-- In a four-term zero sum, no term can have strictly smaller `Q`-adic valuation than the other
three. -/
theorem primeVal_four_sum_zero_not_strict_min {Q : Ideal (𝓞 K)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    {a b c d : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hsum : a + b + c + d = 0)
    (hab : primeVal Q a < primeVal Q b) (hac : primeVal Q a < primeVal Q c)
    (had : primeVal Q a < primeVal Q d) : False := by
  have h1 := primeVal_add_eq_left hQ ha hb hab
  have h2 := primeVal_add_eq_left hQ h1.1 hc (h1.2.symm ▸ hac)
  have h3 := primeVal_add_eq_left hQ h2.1 hd (h2.2.symm ▸ (h1.2.symm ▸ had))
  exact h3.1 hsum

/-- A nonzero integer polynomial of degree `< 7` cannot vanish at a root of an irreducible septic
trinomial. -/
theorem aeval_ne_zero_of_natDegree_lt_seven {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) {P : ℤ[X]} (hP : P ≠ 0) (hdeg : P.natDegree < 7) :
    Polynomial.aeval θ.1 P ≠ 0 := by
  intro hroot
  have hdvd := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral _) hroot
  have hle := Polynomial.natDegree_le_of_dvd hdvd hP
  rw [hmin, trinomial_natDegree] at hle; omega

/-- If `x^7 + ax + b` is the minimal polynomial of `θ`, then `b ≠ 0`. -/
theorem b_ne_zero_of_minpoly {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) : b ≠ 0 := by
  intro hb0
  have hirr : Irreducible (trinomial a 0) := by
    rw [← hb0, ← hmin]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral θ.1)
  have hfac : trinomial a 0 = X * (X ^ 6 + C a) := by simp [trinomial_def]; ring
  rw [hfac] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hX | h6
  · have := Polynomial.natDegree_eq_zero_of_isUnit hX; simp at this
  · have hdeg6 : (X ^ 6 + C a : ℤ[X]).natDegree = 6 := by compute_degree!
    have := Polynomial.natDegree_eq_zero_of_isUnit h6; omega

/-- For any integer `c`, `θ - c ≠ 0`. -/
theorem theta_sub_int_ne_zero {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (c : ℤ) : θ.1 - (c : 𝓞 K) ≠ 0 := by
  have h := aeval_ne_zero_of_natDegree_lt_seven hmin (P := X - C c)
    (monic_X_sub_C c).ne_zero (by rw [natDegree_X_sub_C]; decide)
  simpa using h

/-- A root of an irreducible septic trinomial is nonzero. -/
theorem theta_ne_zero {a b : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) : θ.1 ≠ 0 := by
  simpa using theta_sub_int_ne_zero hmin 0

/-- If `β ∈ 𝓞 K \ ℤ` satisfies a monic degree-`7` polynomial `P`, then `N(β - 1) = -P(1)`. -/
theorem norm_sub_one_eq_neg_eval_one (hK : Module.finrank ℚ K = 7) {β : 𝓞 K} {P : ℤ[X]}
    (hP : P.Monic) (hdeg : P.natDegree = 7) (hroot : Polynomial.aeval β P = 0)
    (hβ : β ∉ Set.range (algebraMap ℤ (𝓞 K))) :
    Algebra.norm ℤ (β - 1) = -P.eval 1 := by
  let P1 : ℤ[X] := P.comp (X + 1)
  have hX1 : (X + 1 : ℤ[X]) = X + C 1 := by simp
  have hP1_mon : P1.Monic :=
    hP.comp (by rw [hX1]; exact monic_X_add_C 1) (by rw [hX1, natDegree_X_add_C]; decide)
  have hP1_deg : P1.natDegree = 7 := by
    dsimp only [P1]; rw [Polynomial.natDegree_comp, hdeg, hX1, natDegree_X_add_C, mul_one]
  have hP1_root : Polynomial.aeval (β - 1) P1 = 0 := by
    dsimp only [P1]; rw [Polynomial.aeval_comp]
    have h1 : Polynomial.aeval (β - 1) (X + 1 : ℤ[X]) = β := by simp
    rw [h1, hroot]
  have hnot : β - 1 ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
    rintro ⟨m, hm⟩; exact hβ ⟨m + 1, by rw [map_add, hm]; simp⟩
  have hn := norm_eq_neg_coeff_zero_of_aeval_eq_zero hK hP1_mon hP1_deg hP1_root hnot
  have hc0 : P1.coeff 0 = P.eval 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [P1, Polynomial.eval_comp]
  rwa [hc0] at hn

private theorem padicValInt_neg (p : ℕ) (n : ℤ) : padicValInt p (-n) = padicValInt p n := by
  simp [padicValInt]

/-- If `p^k ∣ n` and `p^(k + 1) ∤ n`, then `v_p(n) = k`. -/
theorem padicValInt_eq_of_dvd_not_dvd {p : ℕ} [Fact p.Prime] {n : ℤ} {k : ℕ}
    (hdvd : (p : ℤ) ^ k ∣ n) (hndvd : ¬ (p : ℤ) ^ (k + 1) ∣ n) : padicValInt p n = k := by
  have hn : n ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  have hge : k ≤ padicValInt p n := ((padicValInt_dvd_iff k n).mp hdvd).resolve_left hn
  have hlt : padicValInt p n < k + 1 := by
    by_contra h; push Not at h
    exact hndvd ((padicValInt_dvd_iff (k + 1) n).mpr (Or.inr h))
  omega

/-- If `n ≠ 0` and `p^k ∣ n`, then `k ≤ v_p(n)`. -/
theorem le_padicValInt_of_dvd {p : ℕ} [Fact p.Prime] {n : ℤ} {k : ℕ}
    (hn : n ≠ 0) (hdvd : (p : ℤ) ^ k ∣ n) : k ≤ padicValInt p n :=
  ((padicValInt_dvd_iff k n).mp hdvd).resolve_left hn

/-- Power rule for `padicValInt`. -/
theorem padicValInt_pow {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt p (a ^ n) = n * padicValInt p a := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, padicValInt.mul (pow_ne_zero k ha) ha, ih]; ring

/-- If a finite set of positive-valued terms sums to `1`, then it has a unique element of value
`1`. -/
theorem exists_unique_of_sum_eq_one {α : Type*} {S : Finset α} {f : α → ℕ}
    (hpos : ∀ x ∈ S, 0 < f x) (hsum : ∑ x ∈ S, f x = 1) :
    ∃ x ∈ S, f x = 1 ∧ ∀ y ∈ S, y = x := by
  classical
  obtain ⟨x, hxS⟩ : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hsum; omega
  have hsplit : ∑ y ∈ S.erase x, f y + f x = 1 := by
    rw [Finset.sum_erase_add _ _ hxS, hsum]
  have hfx : f x = 1 := by have := hpos x hxS; omega
  have herase : ∑ y ∈ S.erase x, f y = 0 := by omega
  refine ⟨x, hxS, hfx, fun y hyS ↦ ?_⟩
  by_contra hne
  have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_erase.mpr ⟨hne, hyS⟩)
  have := hpos y hyS; omega

/-- If more than `p` distinct prime ideals above `(p)` have inertia degree `1`, then `p` is a
common index divisor of `K`. -/
theorem isCommonIndexDivisor_of_primes_finset {p : ℕ} [Fact p.Prime]
    (S : Finset ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)))
    (hf : ∀ Q ∈ S, (Q : Ideal (𝓞 K)).inertiaDeg ℤ = 1) (hcard : p < S.card) :
    TauCeti.NumberField.IsCommonIndexDivisor p K := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := span_prime_isMaximal p
  apply TauCeti.NumberField.isCommonIndexDivisor_of_ncard_lt_ncard (p := p) (d := 1)
  rw [Polynomial.ncard_monicIrreduciblesOfDegree_one, Nat.card_zmod]
  have hsub : (S : Set ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K))) ⊆
      TauCeti.NumberField.primesOverOfInertiaDeg K p 1 :=
    fun Q hQ ↦ (TauCeti.NumberField.mem_primesOverOfInertiaDeg_iff p).mpr (hf Q hQ)
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle; omega

/-- Three distinct primes above `(2)` of inertia degree `1` force `2` to be a common index
divisor. -/
theorem isCommonIndexDivisor_two_of_three_primes
    {Q₀ Q₁ Q₂ : Ideal (𝓞 K)}
    (h0 : Q₀ ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K))
    (h1 : Q₁ ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K))
    (h2 : Q₂ ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K))
    (hf0 : Q₀.inertiaDeg ℤ = 1) (hf1 : Q₁.inertiaDeg ℤ = 1) (hf2 : Q₂.inertiaDeg ℤ = 1)
    (h01 : Q₀ ≠ Q₁) (h02 : Q₀ ≠ Q₂) (h12 : Q₁ ≠ Q₂) :
    TauCeti.NumberField.IsCommonIndexDivisor 2 K := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let p0 : (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Q₀, h0⟩
  let p1 : (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Q₁, h1⟩
  let p2 : (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Q₂, h2⟩
  let S : Finset ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K)) := {p0, p1, p2}
  have hcard : S.card = 3 := by
    have hp01 : p0 ≠ p1 := fun h ↦ h01 (congrArg Subtype.val h)
    have hp02 : p0 ≠ p2 := fun h ↦ h02 (congrArg Subtype.val h)
    have hp12 : p1 ≠ p2 := fun h ↦ h12 (congrArg Subtype.val h)
    simp [S, hp01, hp02, hp12]
  refine isCommonIndexDivisor_of_primes_finset S ?_ (by omega)
  intro Q hQ
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl
  · exact hf0
  · exact hf1
  · exact hf2

/-- Four distinct primes above `(3)` of inertia degree `1` force `3` to be a common index
divisor. -/
theorem isCommonIndexDivisor_three_of_four_primes
    {Q₀ Q₁ Q₂ Q₃ : Ideal (𝓞 K)}
    (h0 : Q₀ ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K))
    (h1 : Q₁ ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K))
    (h2 : Q₂ ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K))
    (h3 : Q₃ ∈ (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K))
    (hf0 : Q₀.inertiaDeg ℤ = 1) (hf1 : Q₁.inertiaDeg ℤ = 1)
    (hf2 : Q₂.inertiaDeg ℤ = 1) (hf3 : Q₃.inertiaDeg ℤ = 1)
    (h01 : Q₀ ≠ Q₁) (h02 : Q₀ ≠ Q₂) (h03 : Q₀ ≠ Q₃)
    (h12 : Q₁ ≠ Q₂) (h13 : Q₁ ≠ Q₃) (h23 : Q₂ ≠ Q₃) :
    TauCeti.NumberField.IsCommonIndexDivisor 3 K := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let p0 : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Q₀, h0⟩
  let p1 : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Q₁, h1⟩
  let p2 : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Q₂, h2⟩
  let p3 : (Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K) := ⟨Q₃, h3⟩
  let S : Finset ((Ideal.span {((3 : ℕ) : ℤ)}).primesOver (𝓞 K)) := {p0, p1, p2, p3}
  have hcard : S.card = 4 := by
    have hp01 : p0 ≠ p1 := fun h ↦ h01 (congrArg Subtype.val h)
    have hp02 : p0 ≠ p2 := fun h ↦ h02 (congrArg Subtype.val h)
    have hp03 : p0 ≠ p3 := fun h ↦ h03 (congrArg Subtype.val h)
    have hp12 : p1 ≠ p2 := fun h ↦ h12 (congrArg Subtype.val h)
    have hp13 : p1 ≠ p3 := fun h ↦ h13 (congrArg Subtype.val h)
    have hp23 : p2 ≠ p3 := fun h ↦ h23 (congrArg Subtype.val h)
    simp [S, hp01, hp02, hp03, hp12, hp13, hp23]
  refine isCommonIndexDivisor_of_primes_finset S ?_ (by omega)
  intro Q hQ
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQ
  rcases hQ with rfl | rfl | rfl | rfl
  · exact hf0
  · exact hf1
  · exact hf2
  · exact hf3

end Helpers

/-! ### Section 2: Corollary 1 ($8 \mid (a + 1)$ and $8 \mid b$) -/

section Corollary1

variable {K : Type*} [Field K] [NumberField K]

private noncomputable def cor1AuxPoly (u v : ℤ) : ℤ[X] :=
  X ^ 7 +
    (C (-16 * u ^ 2 - 22 * u - 7) * X ^ 4 + C (-52 * u * v - 42 * v) * X ^ 3 +
      C (64 * u * v ^ 2 + 28 * v ^ 2) * X ^ 2 +
      C (64 * u ^ 4 + 248 * u ^ 3 + 360 * u ^ 2 + 232 * u + 56 * v ^ 3 + 56) * X +
      C (32 * u ^ 3 * v + 96 * u ^ 2 * v + 96 * u * v - 32 * v ^ 4 + 32 * v))

private theorem cor1AuxPoly_monic (u v : ℤ) : (cor1AuxPoly u v).Monic :=
  monic_X_pow_add (by compute_degree!)

private theorem cor1AuxPoly_natDegree (u v : ℤ) : (cor1AuxPoly u v).natDegree = 7 := by
  unfold cor1AuxPoly; compute_degree!

private theorem cor1AuxPoly_eval_one_even (u v : ℤ) : (2 : ℤ) ∣ (cor1AuxPoly u v).eval 1 := by
  unfold cor1AuxPoly
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, one_pow, mul_one]
  refine ⟨-8 * u ^ 2 - 11 * u - 3 - 26 * u * v - 21 * v + 32 * u * v ^ 2 + 14 * v ^ 2 +
    32 * u ^ 4 + 124 * u ^ 3 + 180 * u ^ 2 + 116 * u + 28 * v ^ 3 + 28 +
    16 * u ^ 3 * v + 48 * u ^ 2 * v + 48 * u * v - 16 * v ^ 4 + 16 * v, ?_⟩
  ring

private theorem cor1AuxPoly_aeval_zero {u v : ℤ} {t β : K}
    (ht : t ^ 7 + ((7 + 8 * u : ℤ) : K) * t + ((8 * v : ℤ) : K) = 0)
    (hβ : 2 * β = t ^ 4 + t) (hβ0 : β ≠ 0) :
    Polynomial.aeval β (cor1AuxPoly u v) = 0 := by
  unfold cor1AuxPoly
  simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  simp only [eq_intCast]
  push_cast at ht ⊢
  set U : K := (u : K)
  set V : K := (v : K)
  have heq3 : β * t ^ 3 + 4 * (U + 1) * t + (4 * V - β) = 0 := by
    have h2 : 2 * (β * t ^ 3 + 4 * (U + 1) * t + (4 * V - β)) = 0 := by
      linear_combination ht + (t ^ 3 - 1) * hβ
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have heq2 : 2 * (U + 1) * t ^ 2 + (2 * V - β) * t + β ^ 2 = 0 := by
    have h2 : 2 * (2 * (U + 1) * t ^ 2 + (2 * V - β) * t + β ^ 2) = 0 := by
      linear_combination t * heq3 + β * hβ
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  by_cases hu : U + 1 = 0
  · have hU : U = -1 := eq_neg_of_add_eq_zero_left hu
    rw [hU] at heq3 heq2 ⊢
    have heq2' : (2 * V - β) * t = -(β ^ 2) := by linear_combination heq2
    have hpow : (2 * V - β) ^ 3 * (β * t ^ 3 + (4 * V - β)) = 0 := by
      linear_combination (2 * V - β) ^ 3 * heq3
    have hsub : (2 * V - β) ^ 3 * t ^ 3 = -(β ^ 6) := by
      calc (2 * V - β) ^ 3 * t ^ 3 = ((2 * V - β) * t) ^ 3 := by ring
        _ = (-(β ^ 2)) ^ 3 := by rw [heq2']
        _ = -(β ^ 6) := by ring
    linear_combination -hpow + β * hsub
  · let A : K := -2 * β ^ 3 * U - β ^ 3 - 4 * β ^ 2 * V + 4 * β * V ^ 2 +
      16 * U ^ 3 + 48 * U ^ 2 + 48 * U + 16
    let C0 : K := -β ^ 4 + 2 * β ^ 3 * V - 4 * β * U ^ 2 - 8 * β * U - 4 * β +
      16 * U ^ 2 * V + 32 * U * V + 16 * V
    have hlin : A * t + C0 = 0 := by
      dsimp only [A, C0]
      linear_combination 4 * (U + 1) ^ 2 * heq3 -
        (β ^ 2 - 2 * β * V + t * (2 * β * U + 2 * β)) * heq2
    have helim : 2 * (U + 1) * C0 ^ 2 - (2 * V - β) * A * C0 + β ^ 2 * A ^ 2 = 0 := by
      linear_combination (2 * (U + 1) * (C0 - A * t) - (2 * V - β) * A) * hlin + A ^ 2 * heq2
    have hfac : 4 * β * (U + 1) ^ 2 *
        (β ^ 7 + ((-16 * U ^ 2 - 22 * U - 7) * β ^ 4 + (-52 * U * V - 42 * V) * β ^ 3 +
          (64 * U * V ^ 2 + 28 * V ^ 2) * β ^ 2 +
          (64 * U ^ 4 + 248 * U ^ 3 + 360 * U ^ 2 + 232 * U + 56 * V ^ 3 + 56) * β +
          (32 * U ^ 3 * V + 96 * U ^ 2 * V + 96 * U * V - 32 * V ^ 4 + 32 * V))) = 0 := by
      dsimp only [A, C0] at helim; linear_combination helim
    have hne : 4 * β * (U + 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hβ0) (pow_ne_zero 2 hu)
    exact (mul_eq_zero.mp hfac).resolve_left hne

/-- Auxiliary step for Corollary 1: construct a prime $\mathfrak{Q}_5 \mid 2$ with
$z = \theta - 1 \in \mathfrak{Q}_5$ and $v_{\mathfrak{Q}_5}(z) > e(\mathfrak{Q}_5 / 2)$. -/
private theorem cor1_exists_high_val_prime {a b u v : ℤ}
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha_eq : a = 7 + 8 * u) (hb_eq : b = 8 * v)
    (hval_theta : ∀ Q ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K),
      θ.1 ∈ Q → primeVal Q θ.1 = padicValInt 2 b * Q.ramificationIdx ℤ) :
    ∃ Q₅ ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K),
      θ.1 - 1 ∈ Q₅ ∧ Q₅.ramificationIdx ℤ < primeVal Q₅ (θ.1 - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK : Module.finrank ℚ K = 7 := finrank_eq_seven hmin
  have hθ_eq : θ.1 ^ 7 + (a : 𝓞 K) * θ.1 + (b : 𝓞 K) = 0 := theta_eq_zero hmin
  have hθ_ne : θ.1 ≠ 0 := theta_ne_zero hmin
  have hb_ne : b ≠ 0 := b_ne_zero_of_minpoly hmin
  have hvb_ge : 3 ≤ padicValInt 2 b := le_padicValInt_of_dvd hb_ne ⟨v, by omega⟩
  set z : 𝓞 K := θ.1 - 1
  have hz_ne : z ≠ 0 := by simpa [z] using theta_sub_int_ne_zero hmin 1
  let βK : K := ((θ.1 : K) ^ 4 + (θ.1 : K)) / 2
  have hβK_eq : 2 * βK = (θ.1 : K) ^ 4 + (θ.1 : K) := by dsimp only [βK]; ring
  have hθK_eq : (θ.1 : K) ^ 7 + ((7 + 8 * u : ℤ) : K) * (θ.1 : K) + ((8 * v : ℤ) : K) = 0 := by
    have h := congrArg (algebraMap (𝓞 K) K) hθ_eq
    rw [ha_eq, hb_eq] at h
    simp only [map_add, map_mul, map_pow, map_intCast, map_zero] at h
    exact h
  have hβK_ne : βK ≠ 0 := by
    intro h0
    have h4O : θ.1 ^ 4 + θ.1 = 0 := Subtype.ext (by
      change (θ.1 : K) ^ 4 + (θ.1 : K) = 0; rw [← hβK_eq, h0, mul_zero])
    have hm : (X ^ 4 + X : ℤ[X]).Monic := monic_X_pow_add (by rw [degree_X]; decide)
    exact aeval_ne_zero_of_natDegree_lt_seven hmin hm.ne_zero
      (by compute_degree!) (by simpa using h4O)
  have hβK_root : Polynomial.aeval βK (cor1AuxPoly u v) = 0 :=
    cor1AuxPoly_aeval_zero hθK_eq hβK_eq hβK_ne
  let β : 𝓞 K := ⟨βK, cor1AuxPoly u v, cor1AuxPoly_monic u v,
    by rw [← Polynomial.aeval_def]; exact hβK_root⟩
  have h2β : 2 * β = θ.1 ^ 4 + θ.1 := Subtype.ext (by
    change (2 : K) * βK = (θ.1 : K) ^ 4 + (θ.1 : K); exact hβK_eq)
  have hβ_not_int : β ∉ Set.range (algebraMap ℤ (𝓞 K)) := by
    rintro ⟨m, hm⟩
    have hroot : Polynomial.aeval θ.1 (X ^ 4 + X - C (2 * m)) = 0 := by
      simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_add,
        Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      simp only [eq_intCast]
      have h2m : (2 : 𝓞 K) * β = ((2 * m : ℤ) : 𝓞 K) := by rw [← hm]; simp
      linear_combination h2m - h2β
    have hdeg : (X ^ 4 + X - C (2 * m) : ℤ[X]).natDegree = 4 := by compute_degree!
    have hne : (X ^ 4 + X - C (2 * m) : ℤ[X]) ≠ 0 := fun h0 ↦ by
      rw [h0, natDegree_zero] at hdeg; omega
    exact aeval_ne_zero_of_natDegree_lt_seven hmin hne (by omega) hroot
  have hβ_root : Polynomial.aeval β (cor1AuxPoly u v) = 0 := Subtype.ext (by
    change algebraMap (𝓞 K) K (Polynomial.aeval β (cor1AuxPoly u v)) = 0
    rw [← Polynomial.aeval_algebraMap_apply]; exact hβK_root)
  have hβ_sub1_ne : β - 1 ≠ 0 := fun h0 ↦
    hβ_not_int ⟨1, by simpa using (sub_eq_zero.mp h0).symm⟩
  have hdvd_norm : (2 : ℤ) ∣ Algebra.norm ℤ (β - 1) := by
    rw [norm_sub_one_eq_neg_eval_one hK (cor1AuxPoly_monic u v) (cor1AuxPoly_natDegree u v)
      hβ_root hβ_not_int]
    exact dvd_neg.mpr (cor1AuxPoly_eval_one_even u v)
  obtain ⟨Q₅, hQ₅_over, hβ_sub1_Q₅⟩ := exists_primeOver_mem_of_dvd_norm (p := 2)
    hβ_sub1_ne hdvd_norm
  have : Q₅.IsPrime := hQ₅_over.1
  have : Q₅.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hQ₅_over.2
  have hQ₅_ne := primeOver_ne_bot hQ₅_over
  have h2_Q₅ : (2 : 𝓞 K) ∈ Q₅ := by simpa using natCast_mem_primeOver hQ₅_over
  have hz_Q₅ : z ∈ Q₅ := by
    set φ₂ : 𝓞 K := θ.1 ^ 2 + θ.1 + 1
    have hmod2 : θ.1 * z ^ 2 * φ₂ ^ 2 =
        2 * (-(θ.1 ^ 4) + ((-4 * u - 3 : ℤ) : 𝓞 K) * θ.1 + ((-4 * v : ℤ) : 𝓞 K)) := by
      have ha' : (a : 𝓞 K) = 7 + 8 * (u : 𝓞 K) := by rw [ha_eq]; push_cast; ring
      have hb' : (b : 𝓞 K) = 8 * (v : 𝓞 K) := by rw [hb_eq]; push_cast; ring
      dsimp only [z, φ₂]; push_cast; linear_combination hθ_eq - ha' * θ.1 - hb'
    have hprod_mem : θ.1 * z ^ 2 * φ₂ ^ 2 ∈ Q₅ := by
      rw [hmod2]; exact Ideal.mul_mem_right _ Q₅ h2_Q₅
    rcases hQ₅_over.1.mem_or_mem hprod_mem with h1 | hφ2_pow
    · rcases hQ₅_over.1.mem_or_mem h1 with hθQ₅ | hz_pow
      · exfalso
        have hvθ := hval_theta Q₅ hQ₅_over hθQ₅
        have hβ_ne : β ≠ 0 := fun h0 ↦ hβ_not_int ⟨0, by simp [h0]⟩
        have h3_ne : θ.1 ^ 3 + 1 ≠ 0 := fun h0 ↦
          hβ_ne ((mul_eq_zero.mp
            (by rw [h2β]; linear_combination θ.1 * h0 : 2 * β = 0)).resolve_left
            (by norm_num))
        have hval := congrArg (primeVal Q₅) (show 2 * β = θ.1 * (θ.1 ^ 3 + 1) by rw [h2β]; ring)
        rw [primeVal_mul (by norm_num) hβ_ne, primeVal_mul hθ_ne h3_ne,
          show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by norm_num,
          primeVal_prime_eq_ramificationIdx (p := 2), hvθ] at hval
        have he_pos := ramificationIdx_pos_of_primeOver hQ₅_over
        have hβ_mem : β ∈ Q₅ :=
          (primeVal_pos_iff hQ₅_ne hβ_ne).mp (by nlinarith only [hval, hvb_ge, he_pos])
        exact not_one_mem_prime hQ₅_over.1 (by
          rw [show (1 : 𝓞 K) = β - (β - 1) by ring]; exact Q₅.sub_mem hβ_mem hβ_sub1_Q₅)
      · exact hQ₅_over.1.mem_of_pow_mem 2 hz_pow
    · exfalso
      have hφ2_Q₅ : φ₂ ∈ Q₅ := hQ₅_over.1.mem_of_pow_mem 2 hφ2_pow
      have hθ_not_Q₅ : θ.1 ∉ Q₅ := fun hm ↦ not_one_mem_prime hQ₅_over.1 (by
        have : (1 : 𝓞 K) = φ₂ - θ.1 * (θ.1 + 1) := by dsimp only [φ₂]; ring
        rw [this]; exact Q₅.sub_mem hφ2_Q₅ (Ideal.mul_mem_right _ Q₅ hm))
      have hz_not_Q₅ : z ∉ Q₅ := fun hm ↦ not_one_mem_prime hQ₅_over.1 (by
        have : (1 : 𝓞 K) = φ₂ - z * (θ.1 + 2) - 2 := by dsimp only [φ₂, z]; ring
        rw [this]; exact Q₅.sub_mem (Q₅.sub_mem hφ2_Q₅ (Ideal.mul_mem_right _ Q₅ hm)) h2_Q₅)
      have hφ2_ne : φ₂ ≠ 0 := by
        have hm : (X ^ 2 + X + 1 : ℤ[X]).Monic := by
          rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)
        simpa [φ₂] using aeval_ne_zero_of_natDegree_lt_seven hmin hm.ne_zero (by compute_degree!)
      have h2βθ : 2 * (β - θ.1) = θ.1 * z * φ₂ := by dsimp only [z, φ₂]; linear_combination h2β
      have hβθ_ne : β - θ.1 ≠ 0 := fun h0 ↦
        mul_ne_zero (mul_ne_zero hθ_ne hz_ne) hφ2_ne (by rw [← h2βθ, h0, mul_zero])
      set e := Q₅.ramificationIdx ℤ
      have he_pos : 0 < e := ramificationIdx_pos_of_primeOver hQ₅_over
      by_cases hgt : e < primeVal Q₅ φ₂
      · have hval := congrArg (primeVal Q₅) h2βθ
        rw [primeVal_mul (by norm_num) hβθ_ne,
          primeVal_mul (mul_ne_zero hθ_ne hz_ne) hφ2_ne, primeVal_mul hθ_ne hz_ne,
          show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by norm_num,
          primeVal_prime_eq_ramificationIdx (p := 2),
          primeVal_eq_zero_of_not_mem hQ₅_ne hθ_not_Q₅,
          primeVal_eq_zero_of_not_mem hQ₅_ne hz_not_Q₅, zero_add, zero_add] at hval
        have hβθ_mem : β - θ.1 ∈ Q₅ := (primeVal_pos_iff hQ₅_ne hβθ_ne).mp (by omega)
        exact hz_not_Q₅ (by
          have : z = (β - 1) - (β - θ.1) := by dsimp only [z]; ring
          rw [this]; exact Q₅.sub_mem hβ_sub1_Q₅ hβθ_mem)
      · push Not at hgt
        have hφ2_exp : (θ.1 - 3) * φ₂ ^ 3 + (3 * θ.1 + 5) * φ₂ ^ 2 +
            (-(4 * θ.1 + 2) * φ₂) + ((b : 𝓞 K) + θ.1 * ((a + 1 : ℤ) : 𝓞 K)) = 0 := by
          dsimp only [φ₂]; push_cast; linear_combination hθ_eq
        have ht4_ne : (b : 𝓞 K) + θ.1 * ((a + 1 : ℤ) : 𝓞 K) ≠ 0 := by
          by_cases ha1 : a + 1 = 0
          · rw [ha1]; simp [Int.cast_ne_zero.mpr hb_ne]
          · have hP_ne : C (a + 1) * X + C b ≠ 0 := by
              intro h0
              have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 1) h0
              rw [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc
              norm_num at hc
              exact ha1 hc
            have hdeg : (C (a + 1) * X + C b : ℤ[X]).natDegree < 7 := by compute_degree!
            intro h0
            exact aeval_ne_zero_of_natDegree_lt_seven hmin hP_ne hdeg (by
              simp only [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
                Polynomial.eval₂_C, Polynomial.eval₂_X]
              simp only [eq_intCast]; linear_combination h0)
        have ht4_val : 3 * e ≤ primeVal Q₅ ((b : 𝓞 K) + θ.1 * ((a + 1 : ℤ) : 𝓞 K)) := by
          have hfac8 : (b : 𝓞 K) + θ.1 * ((a + 1 : ℤ) : 𝓞 K) =
              ((8 : ℤ) : 𝓞 K) * ((v : 𝓞 K) + θ.1 * ((u + 1 : ℤ) : 𝓞 K)) := by
            rw [ha_eq, hb_eq]; push_cast; ring
          have hrem_ne : (v : 𝓞 K) + θ.1 * ((u + 1 : ℤ) : 𝓞 K) ≠ 0 := fun h0 ↦
            ht4_ne (by rw [hfac8, h0, mul_zero])
          rw [hfac8, primeVal_mul (by norm_num) hrem_ne,
            primeVal_intCast (p := 2) (by norm_num : (8 : ℤ) ≠ 0),
            show padicValInt 2 8 = 3 from padicValInt_eq_of_dvd_not_dvd (by norm_num) (by norm_num)]
          omega
        have h3θ5_not : 3 * θ.1 + 5 ∉ Q₅ := fun hm ↦ hz_not_Q₅ (by
          have : z = (3 * θ.1 + 5) - 2 * (θ.1 + 3) := by dsimp only [z]; ring
          rw [this]; exact Q₅.sub_mem hm (Ideal.mul_mem_right _ Q₅ h2_Q₅))
        have h3θ5_ne : 3 * θ.1 + 5 ≠ 0 := fun h0 ↦ h3θ5_not (h0 ▸ Q₅.zero_mem)
        have hθ3_not : θ.1 - 3 ∉ Q₅ := fun hm ↦ hz_not_Q₅ (by
          have : z = (θ.1 - 3) + 2 := by dsimp only [z]; ring
          rw [this]; exact Q₅.add_mem hm h2_Q₅)
        have hθ3_ne : θ.1 - 3 ≠ 0 := fun h0 ↦ hθ3_not (h0 ▸ Q₅.zero_mem)
        have h2θ1_not : 2 * θ.1 + 1 ∉ Q₅ := fun hm ↦ not_one_mem_prime hQ₅_over.1 (by
          have : (1 : 𝓞 K) = (2 * θ.1 + 1) - 2 * θ.1 := by ring
          rw [this]; exact Q₅.sub_mem hm (Ideal.mul_mem_right _ Q₅ h2_Q₅))
        have h2θ1_ne : 2 * θ.1 + 1 ≠ 0 := fun h0 ↦ h2θ1_not (h0 ▸ Q₅.zero_mem)
        have hv_φ2_pos : 0 < primeVal Q₅ φ₂ := (primeVal_pos_iff hQ₅_ne hφ2_ne).mpr hφ2_Q₅
        have hv_t1 : primeVal Q₅ ((θ.1 - 3) * φ₂ ^ 3) = 3 * primeVal Q₅ φ₂ := by
          rw [primeVal_mul hθ3_ne (pow_ne_zero 3 hφ2_ne), primeVal_eq_zero_of_not_mem hQ₅_ne
            hθ3_not, zero_add, primeVal_pow hφ2_ne 3]
        have hv_t2 : primeVal Q₅ ((3 * θ.1 + 5) * φ₂ ^ 2) = 2 * primeVal Q₅ φ₂ := by
          rw [primeVal_mul h3θ5_ne (pow_ne_zero 2 hφ2_ne), primeVal_eq_zero_of_not_mem hQ₅_ne
            h3θ5_not, zero_add, primeVal_pow hφ2_ne 2]
        have hv_t3 : primeVal Q₅ (-(4 * θ.1 + 2) * φ₂) = e + primeVal Q₅ φ₂ := by
          rw [neg_mul, primeVal_neg, show (4 * θ.1 + 2) * φ₂ = 2 * ((2 * θ.1 + 1) * φ₂) by ring,
            primeVal_mul (by norm_num) (mul_ne_zero h2θ1_ne hφ2_ne),
            primeVal_mul h2θ1_ne hφ2_ne, primeVal_eq_zero_of_not_mem hQ₅_ne h2θ1_not, zero_add,
            show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by norm_num,
            primeVal_prime_eq_ramificationIdx (p := 2)]
        have hv_φ2_eq : primeVal Q₅ φ₂ = e := by
          by_contra hne_e
          have hrearr : (3 * θ.1 + 5) * φ₂ ^ 2 + (θ.1 - 3) * φ₂ ^ 3 +
              (-(4 * θ.1 + 2) * φ₂) + ((b : 𝓞 K) + θ.1 * ((a + 1 : ℤ) : 𝓞 K)) = 0 := by
            linear_combination hφ2_exp
          have ht3_ne : -(4 * θ.1 + 2) * φ₂ ≠ 0 := by
            rw [neg_mul, neg_ne_zero, show (4 * θ.1 + 2) * φ₂ = 2 * (2 * θ.1 + 1) * φ₂ by ring]
            exact mul_ne_zero (mul_ne_zero (by norm_num) h2θ1_ne) hφ2_ne
          exact primeVal_four_sum_zero_not_strict_min hQ₅_ne
            (mul_ne_zero h3θ5_ne (pow_ne_zero 2 hφ2_ne))
            (mul_ne_zero hθ3_ne (pow_ne_zero 3 hφ2_ne)) ht3_ne ht4_ne hrearr
            (by omega) (by omega) (by omega)
        let wX : 𝓞 K := (3 * θ.1 + 5) * (β - θ.1) - θ.1 * z * (2 * θ.1 + 1)
        have hwX_mem : wX ∈ Q₅ := by
          by_cases hwX0 : wX = 0
          · exact hwX0 ▸ Q₅.zero_mem
          · have h2φX : 2 * φ₂ * wX =
                -(θ.1 * z) * ((θ.1 - 3) * φ₂ ^ 3 + ((b : 𝓞 K) + θ.1 * ((a + 1 : ℤ) : 𝓞 K))) := by
              dsimp only [wX]
              linear_combination (3 * θ.1 + 5) * φ₂ * h2βθ + θ.1 * z * hφ2_exp
            have hsum_ne : (θ.1 - 3) * φ₂ ^ 3 + ((b : 𝓞 K) + θ.1 * ((a + 1 : ℤ) : 𝓞 K)) ≠ 0 :=
              fun h0 ↦ mul_ne_zero (mul_ne_zero (by norm_num : (2 : 𝓞 K) ≠ 0) hφ2_ne) hwX0
                (by rw [h2φX, h0, mul_zero])
            have hge3e : 3 * e ≤ primeVal Q₅ ((θ.1 - 3) * φ₂ ^ 3 +
                ((b : 𝓞 K) + θ.1 * ((a + 1 : ℤ) : 𝓞 K))) := by
              have hm := primeVal_add_ge_min hQ₅_ne
                (mul_ne_zero hθ3_ne (pow_ne_zero 3 hφ2_ne)) ht4_ne hsum_ne
              rw [hv_t1, hv_φ2_eq] at hm; omega
            have hval := congrArg (primeVal Q₅) h2φX
            rw [primeVal_mul (mul_ne_zero (by norm_num) hφ2_ne) hwX0,
              primeVal_mul (by norm_num) hφ2_ne,
              show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by norm_num,
              primeVal_prime_eq_ramificationIdx (p := 2), hv_φ2_eq,
              primeVal_mul (neg_ne_zero.mpr (mul_ne_zero hθ_ne hz_ne)) hsum_ne] at hval
            exact (primeVal_pos_iff hQ₅_ne hwX0).mp (by omega)
        exact hz_not_Q₅ (by
          have : z = (3 * θ.1 + 5) * (β - 1) + 2 * (-(θ.1 ^ 3) - θ.1 ^ 2 + 2) - wX := by
            dsimp only [wX, z]; ring
          rw [this]
          exact Q₅.sub_mem (Q₅.add_mem (Ideal.mul_mem_left Q₅ _ hβ_sub1_Q₅)
            (Ideal.mul_mem_right _ Q₅ h2_Q₅)) hwX_mem)
  have h2β1 : 2 * (β - 1) = z * (z ^ 3 + 4 * z ^ 2 + 6 * z + 5) := by
    dsimp only [z]; linear_combination h2β
  have hfac_not : z ^ 3 + 4 * z ^ 2 + 6 * z + 5 ∉ Q₅ := fun hm ↦ not_one_mem_prime hQ₅_over.1 (by
    have : (1 : 𝓞 K) = (z ^ 3 + 4 * z ^ 2 + 6 * z + 5) - z * (z ^ 2 + 4 * z + 6) - 2 * 2 := by
      ring
    rw [this]
    exact Q₅.sub_mem (Q₅.sub_mem hm (Ideal.mul_mem_right _ Q₅ hz_Q₅))
      (Ideal.mul_mem_right _ Q₅ h2_Q₅))
  have hfac_ne : z ^ 3 + 4 * z ^ 2 + 6 * z + 5 ≠ 0 := fun h0 ↦ hfac_not (h0 ▸ Q₅.zero_mem)
  have hval := congrArg (primeVal Q₅) h2β1
  rw [primeVal_mul (by norm_num) hβ_sub1_ne, primeVal_mul hz_ne hfac_ne,
    show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by norm_num,
    primeVal_prime_eq_ramificationIdx (p := 2),
    primeVal_eq_zero_of_not_mem hQ₅_ne hfac_not, add_zero] at hval
  have hβ1_pos : 0 < primeVal Q₅ (β - 1) := (primeVal_pos_iff hQ₅_ne hβ_sub1_ne).mpr hβ_sub1_Q₅
  exact ⟨Q₅, hQ₅_over, hz_Q₅, by omega⟩

/-- If $8 \mid (a + 1)$ and $8 \mid b$, then $2$ is a common index divisor of
$K = \mathbb{Q}(\theta)$ where $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = x^7 + ax + b$. -/
theorem isCommonIndexDivisor_two_of_eight_dvd_add_one
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : (8 : ℤ) ∣ a + 1) (hb : (8 : ℤ) ∣ b) :
    TauCeti.NumberField.IsCommonIndexDivisor 2 K := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal := span_prime_isMaximal 2
  have hθ_eq : θ.1 ^ 7 + (a : 𝓞 K) * θ.1 + (b : 𝓞 K) = 0 := theta_eq_zero hmin
  have hθ_ne : θ.1 ≠ 0 := theta_ne_zero hmin
  have hb_ne : b ≠ 0 := b_ne_zero_of_minpoly hmin
  obtain ⟨w, hw⟩ := ha
  let u : ℤ := w - 1
  have ha_eq : a = 7 + 8 * u := by omega
  obtain ⟨v, hv⟩ := hb
  have hb_eq : b = 8 * v := hv
  have hvb_ge : 3 ≤ padicValInt 2 b := le_padicValInt_of_dvd hb_ne ⟨v, by omega⟩
  set P2 := ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K)).toFinset
  have hval_theta : ∀ Q ∈ (Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 K),
      θ.1 ∈ Q → primeVal Q θ.1 = padicValInt 2 b * Q.ramificationIdx ℤ := by
    intro Q hQover hθQ
    have : Q.IsPrime := hQover.1
    have : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hQover.2
    have hQne := primeOver_ne_bot hQover
    have hprod : θ.1 * (θ.1 ^ 6 + (a : 𝓞 K)) = -(b : 𝓞 K) := by linear_combination hθ_eq
    have ha_not : (a : 𝓞 K) ∉ Q := by rw [intCast_mem_primeOver_iff hQover]; norm_cast; omega
    have hfac_not : θ.1 ^ 6 + (a : 𝓞 K) ∉ Q := fun hm ↦
      ha_not (by simpa using Q.sub_mem hm (Ideal.pow_mem_of_mem Q hθQ 6 (by decide)))
    have hfac_ne : θ.1 ^ 6 + (a : 𝓞 K) ≠ 0 := fun h0 ↦ hfac_not (h0 ▸ Q.zero_mem)
    have h1 := congrArg (primeVal Q) hprod
    rw [primeVal_mul hθ_ne hfac_ne, primeVal_eq_zero_of_not_mem hQne hfac_not, add_zero,
      primeVal_neg, primeVal_intCast (p := 2) hb_ne] at h1
    exact h1
  let S0 := P2.filter fun Q ↦ θ.1 ∈ Q
  have hS0_sum : ∑ Q ∈ S0, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ = 1 := by
    have hnorm := padicValInt_norm_eq_sum (p := 2) hθ_ne
    rw [norm_theta hmin, padicValInt_neg] at hnorm
    have hsplit : ∑ Q ∈ P2, Q.inertiaDeg ℤ * primeVal Q θ.1 =
        padicValInt 2 b * ∑ Q ∈ S0, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q hQP ↦ ?_
      have hQover := Set.mem_toFinset.mp hQP
      have : Q.IsPrime := hQover.1
      split_ifs with hθQ
      · rw [hval_theta Q hQover hθQ]; ring
      · rw [primeVal_eq_zero_of_not_mem (primeOver_ne_bot hQover) hθQ, mul_zero]
    rw [hsplit] at hnorm; nlinarith only [hnorm, hvb_ge]
  obtain ⟨Q₀, hQ₀S0, hQ₀_ef, _⟩ := exists_unique_of_sum_eq_one
    (fun Q hQ ↦ by
      have hQover := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQ)
      exact Nat.mul_pos (ramificationIdx_pos_of_primeOver hQover)
        (inertiaDeg_pos_of_primeOver hQover))
    hS0_sum
  have hQ₀_over := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q₀ hQ₀S0)
  have hθ_Q₀ : θ.1 ∈ Q₀ := (Finset.mem_filter.mp hQ₀S0).2
  have hf_Q₀ : Q₀.inertiaDeg ℤ = 1 := by
    have h1 := ramificationIdx_pos_of_primeOver hQ₀_over
    have h2 := inertiaDeg_pos_of_primeOver hQ₀_over; nlinarith only [hQ₀_ef, h1, h2]
  -- Dichotomy on z = θ - 1
  set z : 𝓞 K := θ.1 - 1
  have hz_ne : z ≠ 0 := by simpa [z] using theta_sub_int_ne_zero hmin 1
  have hz_norm : Algebra.norm ℤ z = -(1 + a + b) := by simpa [z] using norm_theta_sub hmin 1
  have h1ab_ne : 1 + a + b ≠ 0 := fun h0 ↦
    hz_ne ((Algebra.norm_eq_zero_iff (R := ℤ) (S := 𝓞 K)).mp (by rw [hz_norm, h0, neg_zero]))
  set k : ℕ := padicValInt 2 (1 + a + b)
  have hk_ge : 3 ≤ k := le_padicValInt_of_dvd h1ab_ne ⟨u + v + 1, by omega⟩
  have ha7_ne : a + 7 ≠ 0 := by omega
  have hva7 : padicValInt 2 (a + 7) = 1 :=
    padicValInt_eq_of_dvd_not_dvd ⟨4 * u + 7, by omega⟩ (by rintro ⟨m, hm⟩; omega)
  have hz_poly : z ^ 2 * (z ^ 5 + 7 * z ^ 4 + 21 * z ^ 3 + 35 * z ^ 2 + 35 * z + 21) +
      ((a + 7 : ℤ) : 𝓞 K) * z + ((1 + a + b : ℤ) : 𝓞 K) = 0 := by
    dsimp only [z]; push_cast; linear_combination hθ_eq
  have hz_dich : ∀ Q ∈ P2, z ∈ Q →
      primeVal Q z = Q.ramificationIdx ℤ ∨ primeVal Q z = (k - 1) * Q.ramificationIdx ℤ := by
    intro Q hQP hzQ
    have hQover := Set.mem_toFinset.mp hQP
    have : Q.IsPrime := hQover.1
    have : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hQover.2
    have hQne := primeOver_ne_bot hQover
    set e := Q.ramificationIdx ℤ
    have he_pos : 0 < e := ramificationIdx_pos_of_primeOver hQover
    let g : 𝓞 K := z ^ 5 + 7 * z ^ 4 + 21 * z ^ 3 + 35 * z ^ 2 + 35 * z + 21
    have hg_not : g ∉ Q := by
      intro hmem
      have h21 : ((21 : ℤ) : 𝓞 K) ∈ Q := by
        have : ((21 : ℤ) : 𝓞 K) = g - z * (z ^ 4 + 7 * z ^ 3 + 21 * z ^ 2 + 35 * z + 35) := by
          dsimp only [g]; push_cast; ring
        rw [this]; exact Q.sub_mem hmem (Ideal.mul_mem_right _ Q hzQ)
      rw [intCast_mem_primeOver_iff hQover] at h21; norm_num at h21
    have hg_ne : g ≠ 0 := fun h0 ↦ hg_not (h0 ▸ Q.zero_mem)
    have hv1 : primeVal Q (z ^ 2 * g) = 2 * primeVal Q z := by
      rw [primeVal_mul (pow_ne_zero 2 hz_ne) hg_ne, primeVal_pow hz_ne 2,
        primeVal_eq_zero_of_not_mem hQne hg_not, add_zero]
    have hv2 : primeVal Q (((a + 7 : ℤ) : 𝓞 K) * z) = e + primeVal Q z := by
      rw [primeVal_mul (Int.cast_ne_zero.mpr ha7_ne) hz_ne,
        primeVal_intCast (p := 2) ha7_ne, hva7, one_mul]
    have hv3 : primeVal Q ((1 + a + b : ℤ) : 𝓞 K) = k * e := primeVal_intCast (p := 2) h1ab_ne
    have h3 := primeVal_three_sum_zero hQne (mul_ne_zero (pow_ne_zero 2 hz_ne) hg_ne)
      (mul_ne_zero (Int.cast_ne_zero.mpr ha7_ne) hz_ne) (Int.cast_ne_zero.mpr h1ab_ne) hz_poly
    rw [hv1, hv2, hv3] at h3
    rcases h3 with ⟨h12, _⟩ | ⟨h23, _⟩ | ⟨h13, hle⟩
    · exact Or.inl (by omega)
    · refine Or.inr ?_
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, add_mul, one_mul] at h23; omega
    · exfalso
      have hle2 : k * e ≤ 2 * e := by omega
      nlinarith only [hle2, hk_ge, he_pos]
  obtain ⟨Q₅, hQ₅_over, hz_Q₅, hQ₅_gt⟩ := cor1_exists_high_val_prime hmin ha_eq hb_eq hval_theta
  have hQ₅_mem : Q₅ ∈ P2 := Set.mem_toFinset.mpr hQ₅_over
  change Q₅.ramificationIdx ℤ < primeVal Q₅ z at hQ₅_gt
  have hv_Q₅ : primeVal Q₅ z = (k - 1) * Q₅.ramificationIdx ℤ :=
    (hz_dich Q₅ hQ₅_mem hz_Q₅).resolve_left (by omega)
  -- Arithmetic finish via k = A + (k - 1) * B
  let SA := P2.filter fun Q ↦ z ∈ Q ∧ primeVal Q z = Q.ramificationIdx ℤ
  let SB := P2.filter fun Q ↦ z ∈ Q ∧ primeVal Q z = (k - 1) * Q.ramificationIdx ℤ
  set A := ∑ Q ∈ SA, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  set B := ∑ Q ∈ SB, Q.ramificationIdx ℤ * Q.inertiaDeg ℤ
  have hk1 : (k - 1) + 1 = k := by omega
  have hk_sum : k = A + (k - 1) * B := by
    have hnorm : k = ∑ Q ∈ P2, Q.inertiaDeg ℤ * primeVal Q z := by
      have h := padicValInt_norm_eq_sum (p := 2) hz_ne
      rw [hz_norm, padicValInt_neg] at h
      convert h
    have hdisj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro Q hQA hQB
      have he := ramificationIdx_pos_of_primeOver
        (Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQA))
      have h1 := (Finset.mem_filter.mp hQA).2.2
      have h2 := (Finset.mem_filter.mp hQB).2.2
      nlinarith only [h1, h2, he, hk_ge, hk1]
    have hsub : SA ∪ SB ⊆ P2 :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hrest : ∀ Q ∈ P2, Q ∉ SA ∪ SB → Q.inertiaDeg ℤ * primeVal Q z = 0 := by
      intro Q hQP hnot
      have hQover := Set.mem_toFinset.mp hQP
      have : Q.IsPrime := hQover.1
      by_cases hzQ : z ∈ Q
      · exfalso
        rcases hz_dich Q hQP hzQ with hA | hB
        · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hQP, hzQ, hA⟩))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hQP, hzQ, hB⟩))
      · rw [primeVal_eq_zero_of_not_mem (primeOver_ne_bot hQover) hzQ, mul_zero]
    rw [← Finset.sum_subset hsub hrest, Finset.sum_union hdisj] at hnorm
    have hSA_eq : ∑ Q ∈ SA, Q.inertiaDeg ℤ * primeVal Q z = A :=
      Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2.2, mul_comm]
    have hSB_eq : ∑ Q ∈ SB, Q.inertiaDeg ℤ * primeVal Q z = (k - 1) * B := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2.2]; ring
    rw [hSA_eq, hSB_eq] at hnorm; exact hnorm
  have hQ₅_SB : Q₅ ∈ SB := Finset.mem_filter.mpr ⟨hQ₅_mem, hz_Q₅, hv_Q₅⟩
  have hB_ge : 1 ≤ B := by
    have hle : Q₅.ramificationIdx ℤ * Q₅.inertiaDeg ℤ ≤ B :=
      Finset.single_le_sum (f := fun Q ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ)
        (fun _ _ ↦ Nat.zero_le _) hQ₅_SB
    have := Nat.mul_pos (ramificationIdx_pos_of_primeOver hQ₅_over)
      (inertiaDeg_pos_of_primeOver hQ₅_over)
    omega
  have hB_eq : B = 1 := by nlinarith only [hk_sum, hk_ge, hk1, hB_ge]
  have hA_eq : A = 1 := by nlinarith only [hk_sum, hk1, hB_eq]
  obtain ⟨Q₄, hQ₄_SA, hQ₄_ef, _⟩ := exists_unique_of_sum_eq_one
    (fun Q hQ ↦ by
      have hQover := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q hQ)
      exact Nat.mul_pos (ramificationIdx_pos_of_primeOver hQover)
        (inertiaDeg_pos_of_primeOver hQover))
    hA_eq
  have hQ₄_over := Set.mem_toFinset.mp (Finset.mem_of_mem_filter Q₄ hQ₄_SA)
  have hf_Q₄ : Q₄.inertiaDeg ℤ = 1 := by
    have h1 := ramificationIdx_pos_of_primeOver hQ₄_over
    have h2 := inertiaDeg_pos_of_primeOver hQ₄_over; nlinarith only [hQ₄_ef, h1, h2]
  have hf_Q₅ : Q₅.inertiaDeg ℤ = 1 := by
    have hle : Q₅.ramificationIdx ℤ * Q₅.inertiaDeg ℤ ≤ B :=
      Finset.single_le_sum (f := fun Q ↦ Q.ramificationIdx ℤ * Q.inertiaDeg ℤ)
        (fun _ _ ↦ Nat.zero_le _) hQ₅_SB
    have h1 := ramificationIdx_pos_of_primeOver hQ₅_over
    have h2 := inertiaDeg_pos_of_primeOver hQ₅_over; nlinarith only [hle, hB_eq, h1, h2]
  have hQ₀_ne_Q₄ : Q₀ ≠ Q₄ := fun heq ↦ not_one_mem_prime hQ₀_over.1 (by
    have : (1 : 𝓞 K) = θ.1 - z := by dsimp only [z]; ring
    rw [this]; exact Q₀.sub_mem hθ_Q₀ (heq ▸ (Finset.mem_filter.mp hQ₄_SA).2.1))
  have hQ₀_ne_Q₅ : Q₀ ≠ Q₅ := fun heq ↦ not_one_mem_prime hQ₀_over.1 (by
    have : (1 : 𝓞 K) = θ.1 - z := by dsimp only [z]; ring
    rw [this]; exact Q₀.sub_mem hθ_Q₀ (heq ▸ hz_Q₅))
  have hQ₄_ne_Q₅ : Q₄ ≠ Q₅ := fun heq ↦ by
    have h1 := (Finset.mem_filter.mp hQ₄_SA).2.2
    rw [heq] at h1
    have he := ramificationIdx_pos_of_primeOver hQ₅_over
    nlinarith only [h1, hv_Q₅, he, hk_ge, hk1]
  exact isCommonIndexDivisor_two_of_three_primes hQ₀_over hQ₄_over hQ₅_over
    hf_Q₀ hf_Q₄ hf_Q₅ hQ₀_ne_Q₄ hQ₀_ne_Q₅ hQ₄_ne_Q₅

/-- Corollary 1 (sound case $8 \mid (a + 1)$ and $8 \mid b$): the degree-$7$ number field defined
by $x^7 + ax + b$ is not monogenic. -/
theorem corollary_1_plus
    {a b : ℤ} {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial a b) (ha : (8 : ℤ) ∣ a + 1) (hb : (8 : ℤ) ∣ b) :
    ¬ TauCeti.NumberField.IsMonogenic K :=
  (isCommonIndexDivisor_two_of_eight_dvd_add_one hmin ha hb).not_isMonogenic (by decide)

end Corollary1

/-! ### Section 5: Example 2 ($f(x) = x^7 + 7x + 56$) -/

section Example2

/-- The trinomial $x^7 + 7x + 56$ is irreducible in $\mathbb{Z}[x]$ by Eisenstein's criterion at
the prime $7$. -/
theorem irreducible_trinomial_7_56 : Irreducible (trinomial 7 56) := by
  have hP : (Ideal.span {(7 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by norm_num : (7 : ℤ) ≠ 0)]
    exact Int.prime_iff_natAbs_prime.mpr (by decide)
  have hdeg : (trinomial 7 56).degree = (7 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (trinomial_ne_zero 7 56), trinomial_natDegree]; rfl
  apply Polynomial.irreducible_of_eisenstein_criterion (P := Ideal.span {(7 : ℤ)}) hP
  · rw [(trinomial_monic 7 56).leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    rw [hdeg] at hn
    have hn7 : n < 7 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton, trinomial_def]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    interval_cases n <;> norm_num
  · rw [hdeg]; decide
  · rw [trinomial_coeff_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; norm_num
  · exact (trinomial_monic 7 56).isPrimitive

/-- Example 2: for the number field $K = \mathbb{Q}(\theta)$ defined by $x^7 + 7x + 56$,
$2$ is a common index divisor and $K$ is not monogenic. -/
theorem example_2 {K : Type*} [Field K] [NumberField K]
    {θ : TauCeti.NumberField.IntegralPrimitiveElement K}
    (hmin : minpoly ℤ θ.1 = trinomial 7 56) :
    TauCeti.NumberField.IsCommonIndexDivisor 2 K ∧ ¬ TauCeti.NumberField.IsMonogenic K :=
  ⟨isCommonIndexDivisor_two_of_eight_dvd_add_one hmin (by norm_num) (by norm_num),
   corollary_1_plus hmin (by norm_num) (by norm_num)⟩

end Example2

end Papers.arxiv_2301_00365
