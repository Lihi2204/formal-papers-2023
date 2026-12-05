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

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.LFunctions.DirichletLogDeriv
public import PaperLib.NumberTheory.LFunctions.DirichletSmoothedExplicit
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.DirichletCharacter.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

/-!
# Core Definitions for Elkies Primes and Riesz-Weighted Character Sums

Defines Elkies primes, Atkin primes, the Elkies prime counting function `N_E(X)`, the Frobenius
discriminant `t_E^2 - 4 q` and associated quadratic Dirichlet character `χ_E`, the Riesz-weighted
von Mangoldt sum for the Riemann zeta function, the Laurent constant `b_χ` of `L'(s, χ) / L(s, χ)`,
the nontrivial zero-order weight functions, and the explicit constants `C_1(X_0)` and
`C_2(m_0, X_0)` used in the character-sum estimates.

## Main declarations

* `elkiesDiscr`: the Frobenius discriminant `t_E^2 - 4 q` of a Weierstrass curve over a finite
  field `F` of cardinality `q`.
* `IsElkiesPrime`, `IsAtkinPrime`: predicates classifying primes `ℓ` coprime to `q` by the
  Kronecker (and Legendre, for odd `ℓ`) symbol `(t_E^2 - 4 q / ℓ)`.
* `elkiesCounting`, `elkiesCountingLt`: counting functions of Elkies primes `ℓ ≤ X` and `ℓ < X`.
* `elkiesChar`: the quadratic Dirichlet character `χ_E(n) = (t_E^2 - 4 q / n)` modulo
  `|t_E^2 - 4 q|`, together with proofs that it is odd, non-principal, and of modulus `3 ≤ m ≤ 4 q`.
* `weightedPsiZeta`: the Riesz-weighted von Mangoldt sum `∑_{n ≤ X} Λ(n) (1 - n / X)`.
* `laurentConstL`: the Laurent constant `b_χ` of `L'(s, χ) / L(s, χ)` at `s = -1` (odd `χ`) or
  `s = 0` (even `χ`).
* `nontrivialZeroOrder`, `zetaNontrivialZeroOrder`: critical-strip zero multiplicity functions.
* `constC1`, `constC2Odd`, `constC2Even`: explicit constant formulas in the character-sum bounds.

## Source correspondence

* `arXiv:2311.17231`, `elkies_primes_paper_to_submit_AMS.tex`: Section 1 (`\label{S:1}`, lines
  74--119), Section 2 (`\label{E:const1}`, `\label{E:const2}`, `\label{E:const3}`), Section 3
  (lines 412--418), and Appendix (lines 649--665).
-/

public section

open Complex Real Filter Finset Topology
open scoped ArithmeticFunction

namespace Papers.arxiv_2311_17231

/-! ### 1. Frobenius Discriminant, Elkies Primes, and Atkin Primes -/

/-- The Frobenius discriminant `t_E^2 - 4 q` of a Weierstrass curve `E` over a finite field `F` of
cardinality `q = Nat.card F`, where `t_E = E.frobeniusTrace`. -/
noncomputable def elkiesDiscr {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F) : ℤ :=
  E.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ)

/-- Definitional expansion of `elkiesDiscr`. -/
theorem elkiesDiscr_def {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F) :
    elkiesDiscr E = E.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ) := by rfl

/-- For an elliptic curve `E` over a finite field `F`, the Frobenius discriminant expressed in
terms of the affine point count `#E(F)`. -/
theorem elkiesDiscr_eq_card_point {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) [E.IsElliptic] :
    elkiesDiscr E =
      ((Nat.card F : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) ^ 2 - 4 * (Nat.card F : ℤ) := by
  rw [elkiesDiscr_def, E.frobeniusTrace_eq_card_point]

/-- By the Hasse bound, `elkiesDiscr E ≤ 0`. -/
theorem elkiesDiscr_nonpos {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F) :
    elkiesDiscr E ≤ 0 := by
  rw [elkiesDiscr_def]
  have h := E.frobeniusTrace_sq_le_four_mul_card
  omega

/-- Under the standing assumption `t_E^2 - 4 q ≠ 0`, the Frobenius discriminant is strictly
negative. -/
theorem elkiesDiscr_neg {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F)
    (hdisc : elkiesDiscr E ≠ 0) : elkiesDiscr E < 0 :=
  lt_of_le_of_ne (elkiesDiscr_nonpos E) hdisc

/-- The Frobenius discriminant is congruent to `0` or `1` modulo `4`. -/
theorem elkiesDiscr_modEq_four {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F) :
    elkiesDiscr E ≡ 0 [ZMOD 4] ∨ elkiesDiscr E ≡ 1 [ZMOD 4] := by
  rw [elkiesDiscr_def]
  have hmod : (E.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ)) % 4 = E.frobeniusTrace ^ 2 % 4 := by
    omega
  change (E.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ)) % 4 = 0 % 4 ∨
    (E.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ)) % 4 = 1 % 4
  rw [hmod]
  have hparity : E.frobeniusTrace % 2 = 0 ∨ E.frobeniusTrace % 2 = 1 := by omega
  rcases hparity with h0 | h1
  · left
    obtain ⟨k, hk⟩ : ∃ k : ℤ, E.frobeniusTrace = 2 * k := ⟨E.frobeniusTrace / 2, by omega⟩
    rw [hk]
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · right
    obtain ⟨k, hk⟩ : ∃ k : ℤ, E.frobeniusTrace = 2 * k + 1 := ⟨E.frobeniusTrace / 2, by omega⟩
    rw [hk]
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

/-- Under `t_E^2 - 4 q ≠ 0`, the Frobenius discriminant satisfies `t_E^2 - 4 q ≤ -3`. -/
theorem elkiesDiscr_le_neg_three {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F)
    (hdisc : elkiesDiscr E ≠ 0) : elkiesDiscr E ≤ -3 := by
  have hneg := elkiesDiscr_neg E hdisc
  have hmod := elkiesDiscr_modEq_four E
  change elkiesDiscr E % 4 = 0 % 4 ∨ elkiesDiscr E % 4 = 1 % 4 at hmod
  omega

/-- Under `t_E^2 - 4 q ≠ 0`, the modulus `m = |t_E^2 - 4 q|` satisfies `3 ≤ m`. -/
theorem three_le_elkiesDiscr_natAbs {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F)
    (hdisc : elkiesDiscr E ≠ 0) : 3 ≤ (elkiesDiscr E).natAbs := by
  have hle := elkiesDiscr_le_neg_three E hdisc
  omega

/-- Under `t_E^2 - 4 q ≠ 0`, the modulus `m = |t_E^2 - 4 q|` is nonzero. -/
theorem elkiesDiscr_natAbs_ne_zero {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F)
    (hdisc : elkiesDiscr E ≠ 0) : (elkiesDiscr E).natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr hdisc

/-- The modulus `m = |t_E^2 - 4 q|` satisfies `m ≤ 4 q`. -/
theorem elkiesDiscr_natAbs_le_four_mul_card {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) : (elkiesDiscr E).natAbs ≤ 4 * Nat.card F := by
  have hle := elkiesDiscr_nonpos E
  have hsq : 0 ≤ E.frobeniusTrace ^ 2 := sq_nonneg _
  rw [elkiesDiscr_def] at hle ⊢
  omega

/-- Under `t_E^2 - 4 q ≠ 0`, `t_E^2 - 4 q` is strictly negative and therefore never a square in `ℤ`.
-/
theorem not_isSquare_elkiesDiscr {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F)
    (hdisc : elkiesDiscr E ≠ 0) : ¬ IsSquare (elkiesDiscr E) := by
  rintro ⟨r, hr⟩
  have hneg := elkiesDiscr_neg E hdisc
  have hnn : 0 ≤ r * r := mul_self_nonneg r
  omega

/-- A prime `ℓ` is an **Elkies prime** for `E` over `F` if `gcd(ℓ, q) = 1` and the Kronecker symbol
`(t_E^2 - 4 q / ℓ)` equals `1`. For odd primes `ℓ`, this coincides with the Legendre symbol
`legendreSym ℓ (t_E^2 - 4 q) = 1`, while `ℓ = 2` is never an Elkies prime. -/
def IsElkiesPrime {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ.Coprime (Nat.card F) ∧ TauCeti.kroneckerSym (elkiesDiscr E) (ℓ : ℤ) = 1

/-- Definitional characterization of `IsElkiesPrime`. -/
@[simp] theorem isElkiesPrime_iff {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (ℓ : ℕ) :
    IsElkiesPrime E ℓ ↔
      ℓ.Prime ∧ ℓ.Coprime (Nat.card F) ∧ TauCeti.kroneckerSym (elkiesDiscr E) (ℓ : ℤ) = 1 := by
  rfl

/-- A prime `ℓ` is an **Atkin prime** for `E` over `F` if `gcd(ℓ, q) = 1` and the Kronecker symbol
`(t_E^2 - 4 q / ℓ)` equals `-1` or `0`. -/
def IsAtkinPrime {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F) (ℓ : ℕ) : Prop :=
  ℓ.Prime ∧ ℓ.Coprime (Nat.card F) ∧
    (TauCeti.kroneckerSym (elkiesDiscr E) (ℓ : ℤ) = -1 ∨
      TauCeti.kroneckerSym (elkiesDiscr E) (ℓ : ℤ) = 0)

/-- Definitional characterization of `IsAtkinPrime`. -/
@[simp] theorem isAtkinPrime_iff {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (ℓ : ℕ) :
    IsAtkinPrime E ℓ ↔
      ℓ.Prime ∧ ℓ.Coprime (Nat.card F) ∧
        (TauCeti.kroneckerSym (elkiesDiscr E) (ℓ : ℤ) = -1 ∨
          TauCeti.kroneckerSym (elkiesDiscr E) (ℓ : ℤ) = 0) := by
  rfl

/-- Every prime `ℓ` coprime to `q` is either an Elkies prime or an Atkin prime. -/
theorem isElkiesPrime_or_isAtkinPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) {ℓ : ℕ} (hℓ : ℓ.Prime) (hcop : ℓ.Coprime (Nat.card F)) :
    IsElkiesPrime E ℓ ∨ IsAtkinPrime E ℓ := by
  rcases TauCeti.kroneckerSym_trichotomy (elkiesDiscr E) (ℓ : ℤ) with h0 | h1 | hm1
  · exact Or.inr ⟨hℓ, hcop, Or.inr h0⟩
  · exact Or.inl ⟨hℓ, hcop, h1⟩
  · exact Or.inr ⟨hℓ, hcop, Or.inl hm1⟩

/-- No prime is simultaneously an Elkies prime and an Atkin prime. -/
theorem not_isElkiesPrime_and_isAtkinPrime {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (ℓ : ℕ) : ¬ (IsElkiesPrime E ℓ ∧ IsAtkinPrime E ℓ) := by
  rintro ⟨⟨_, _, h1⟩, ⟨_, _, hm1 | h0⟩⟩ <;> omega

/-- The prime `2` is never an Elkies prime: if `2 ∣ q` it fails coprimality, and if `2 ∤ q` then
`t_E^2 - 4 q` is congruent to `0`, `4`, or `5` modulo `8`, so the Kronecker symbol at `2` is `0` or
`-1`. -/
theorem not_isElkiesPrime_two {F : Type*} [Field F] [Finite F] (E : WeierstrassCurve F) :
    ¬ IsElkiesPrime E 2 := by
  rintro ⟨_, hcop, hk⟩
  have hodd_q : Nat.card F % 2 = 1 := by
    have hndiv : ¬ 2 ∣ Nat.card F := fun hd ↦ by
      have := Nat.Coprime.eq_one_of_dvd hcop hd; omega
    omega
  rw [show ((2 : ℕ) : ℤ) = 2 by rfl, TauCeti.kroneckerSym_two_right, elkiesDiscr_def] at hk
  have hmod8 : (E.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ)) % 8 = 0 ∨
      (E.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ)) % 8 = 4 ∨
      (E.frobeniusTrace ^ 2 - 4 * (Nat.card F : ℤ)) % 8 = 5 := by
    set r := E.frobeniusTrace % 4
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    obtain ⟨k, hk'⟩ : ∃ k : ℤ, E.frobeniusTrace = 4 * k + r := ⟨E.frobeniusTrace / 4, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (Nat.card F : ℤ) = 2 * m + 1 :=
      ⟨(Nat.card F : ℤ) / 2, by omega⟩
    rw [hk', hm]
    rcases hr with h | h | h | h <;> rw [h]
    · right; left; have : (4 * k + 0) ^ 2 - 4 * (2 * m + 1) = 8 * (2 * k ^ 2 - m) - 4 := by ring
      omega
    · right; right
      have : (4 * k + 1) ^ 2 - 4 * (2 * m + 1) = 8 * (2 * k ^ 2 + k - m) - 3 := by ring
      omega
    · left
      have : (4 * k + 2) ^ 2 - 4 * (2 * m + 1) = 8 * (2 * k ^ 2 + 2 * k - m) := by ring
      omega
    · right; right
      have : (4 * k + 3) ^ 2 - 4 * (2 * m + 1) = 8 * (2 * k ^ 2 + 3 * k - m + 1) - 3 := by ring
      omega
  have hχ8 : ∀ n : ℤ, (n % 8 = 0 ∨ n % 8 = 4 ∨ n % 8 = 5) → ZMod.χ₈ n ≠ 1 := by
    intro n hn
    have hmod : (n : ZMod 8) = ((n % 8 : ℤ) : ZMod 8) := by
      have h1 : n = 8 * (n / 8) + n % 8 := (Int.mul_ediv_add_emod n 8).symm
      conv_lhs => rw [h1]
      push_cast
      have h8 : (8 : ZMod 8) = 0 := rfl
      rw [h8, zero_mul, zero_add]
    rw [hmod]
    rcases hn with h | h | h <;> rw [h] <;> decide
  exact hχ8 _ hmod8 hk

/-- For every prime `ℓ`, `IsElkiesPrime E ℓ` is equivalent to `ℓ` being an odd prime coprime to `q`
with Legendre symbol `legendreSym ℓ (t_E^2 - 4 q) = 1`. -/
theorem isElkiesPrime_iff_legendreSym {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (ℓ : ℕ) [Fact ℓ.Prime] :
    IsElkiesPrime E ℓ ↔
      ℓ ≠ 2 ∧ ℓ.Coprime (Nat.card F) ∧ legendreSym ℓ (elkiesDiscr E) = 1 := by
  constructor
  · intro h
    have h2 : ℓ ≠ 2 := fun hEq ↦ not_isElkiesPrime_two E (hEq ▸ h)
    refine ⟨h2, h.2.1, ?_⟩
    rw [← TauCeti.kroneckerSym_eq_legendreSym (elkiesDiscr E) ℓ h2]
    exact h.2.2
  · rintro ⟨h2, hcop, hleg⟩
    refine ⟨Fact.out, hcop, ?_⟩
    rw [TauCeti.kroneckerSym_eq_legendreSym (elkiesDiscr E) ℓ h2]
    exact hleg

/-! ### 2. Elkies Prime Counting Functions -/

/-- The counting function `N_E(X)` of Elkies primes `ℓ ≤ X` for a curve `E` over a finite field
`F`. -/
noncomputable def elkiesCounting {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (X : ℝ) : ℕ :=
  Set.ncard {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ}

/-- Definitional expansion of `elkiesCounting`. -/
theorem elkiesCounting_def {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (X : ℝ) :
    elkiesCounting E X = Set.ncard {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ} := by rfl

/-- The strict counting function of Elkies primes `ℓ < X`. -/
noncomputable def elkiesCountingLt {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (X : ℝ) : ℕ :=
  Set.ncard {ℓ : ℕ | (ℓ : ℝ) < X ∧ IsElkiesPrime E ℓ}

/-- Definitional expansion of `elkiesCountingLt`. -/
theorem elkiesCountingLt_def {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (X : ℝ) :
    elkiesCountingLt E X = Set.ncard {ℓ : ℕ | (ℓ : ℝ) < X ∧ IsElkiesPrime E ℓ} := by rfl

/-- The finite set `{ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ}` is bounded above by `⌊X⌋₊`. -/
theorem finite_elkiesPrime_le {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (X : ℝ) :
    {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ}.Finite := by
  refine Set.Finite.subset (Finset.Iic ⌊X⌋₊).finite_toSet fun ℓ hℓ ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_Iic]
  exact Nat.le_floor hℓ.1

/-- `elkiesCounting E X` expressed as a `Finset.filter` cardinality over `Finset.Iic ⌊X⌋₊`. -/
theorem elkiesCounting_eq_card_filter {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) {X : ℝ} (hX : 0 ≤ X) :
    ∃ _ : DecidablePred (IsElkiesPrime E),
      elkiesCounting E X = ((Finset.Iic ⌊X⌋₊).filter (IsElkiesPrime E)).card := by
  classical
  refine ⟨inferInstance, ?_⟩
  rw [elkiesCounting_def]
  have hset : {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ} =
      (((Finset.Iic ⌊X⌋₊).filter (IsElkiesPrime E)) : Set ℕ) := by
    ext ℓ
    simp [Nat.le_floor_iff hX]
  rw [hset, Set.ncard_coe_finset]

/-- `elkiesCounting E X` and `elkiesCountingLt E X` differ by at most `1`. -/
theorem elkiesCounting_sub_elkiesCountingLt_le_one {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (X : ℝ) :
    elkiesCountingLt E X ≤ elkiesCounting E X ∧
      elkiesCounting E X ≤ elkiesCountingLt E X + 1 := by
  have hfin := finite_elkiesPrime_le E X
  have hsub : {ℓ : ℕ | (ℓ : ℝ) < X ∧ IsElkiesPrime E ℓ} ⊆
      {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ} :=
    fun ℓ h ↦ ⟨h.1.le, h.2⟩
  refine ⟨Set.ncard_le_ncard hsub hfin, ?_⟩
  rw [elkiesCounting_def, elkiesCountingLt_def]
  by_cases hX : 0 ≤ X
  · have hcov : {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ} ⊆
        insert ⌊X⌋₊ {ℓ : ℕ | (ℓ : ℝ) < X ∧ IsElkiesPrime E ℓ} := by
      intro ℓ ⟨hℓle, hℓE⟩
      rcases lt_or_eq_of_le hℓle with hlt | heq
      · exact Set.mem_insert_of_mem _ ⟨hlt, hℓE⟩
      · left
        have hfl : ⌊(ℓ : ℝ)⌋₊ = ℓ := Nat.floor_natCast ℓ
        rw [← heq, hfl]
    calc Set.ncard {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ}
        ≤ Set.ncard (insert ⌊X⌋₊ {ℓ : ℕ | (ℓ : ℝ) < X ∧ IsElkiesPrime E ℓ}) :=
          Set.ncard_le_ncard hcov ((hfin.subset hsub).insert _)
      _ ≤ Set.ncard {ℓ : ℕ | (ℓ : ℝ) < X ∧ IsElkiesPrime E ℓ} + 1 :=
          Set.ncard_insert_le _ _
  · have hemp : {ℓ : ℕ | (ℓ : ℝ) ≤ X ∧ IsElkiesPrime E ℓ} = ∅ := by
      ext ℓ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hle
      linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    rw [hemp, Set.ncard_empty]
    omega

/-! ### 3. The Quadratic Dirichlet Character `χ_E` -/

/-- The quadratic Dirichlet character `χ_E(n) = (t_E^2 - 4 q / n)` modulo `m = |t_E^2 - 4 q|`
defined via the Kronecker symbol, under the standing assumption `t_E^2 - 4 q ≠ 0`. -/
noncomputable def elkiesChar {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) :
    DirichletCharacter ℂ (elkiesDiscr E).natAbs :=
  TauCeti.kroneckerChar ℂ (elkiesDiscr E) (elkiesDiscr_modEq_four E) hdisc

/-- Evaluation of `elkiesChar E hdisc` on natural numbers via the Kronecker symbol. -/
@[simp] theorem elkiesChar_natCast {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (n : ℕ) :
    elkiesChar E hdisc n = (TauCeti.kroneckerSym (elkiesDiscr E) (n : ℤ) : ℂ) := by
  exact TauCeti.kroneckerChar_natCast (R := ℂ) (elkiesDiscr_modEq_four E) hdisc n

/-- Evaluation of `elkiesChar E hdisc` on integers via the Kronecker symbol. -/
@[simp] theorem elkiesChar_intCast {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (a : ℤ) :
    elkiesChar E hdisc a = (TauCeti.kroneckerSym (elkiesDiscr E) a : ℂ) := by
  exact TauCeti.kroneckerChar_intCast (R := ℂ) (elkiesDiscr_modEq_four E) hdisc a

/-- `elkiesChar E hdisc` is an odd Dirichlet character (`χ_E(-1) = -1`). -/
theorem elkiesChar_odd {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) :
    (elkiesChar E hdisc).Odd := by
  rw [DirichletCharacter.Odd]
  have h := TauCeti.kroneckerChar_neg_one (R := ℂ) (elkiesDiscr_modEq_four E) hdisc
  have hneg := elkiesDiscr_neg E hdisc
  rw [Int.sign_eq_neg_one_of_neg hneg] at h
  simpa [elkiesChar] using h

/-- `elkiesChar E hdisc` is non-principal (`χ_E ≠ 1`). -/
theorem elkiesChar_ne_one {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) :
    elkiesChar E hdisc ≠ 1 := by
  intro h1
  have hodd := elkiesChar_odd E hdisc
  rw [DirichletCharacter.Odd, h1] at hodd
  have : (1 : DirichletCharacter ℂ (elkiesDiscr E).natAbs) (-1) = 1 :=
    MulChar.one_apply isUnit_one.neg
  rw [this] at hodd
  norm_num at hodd

/-- The primitive character inducing `elkiesChar E hdisc` is odd. -/
theorem elkiesChar_primitive_odd {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) :
    (elkiesChar E hdisc).primitiveCharacter.Odd := by
  have : NeZero (elkiesDiscr E).natAbs := ⟨elkiesDiscr_natAbs_ne_zero E hdisc⟩
  have hodd := elkiesChar_odd E hdisc
  rw [DirichletCharacter.Odd] at hodd ⊢
  have hcop : IsCoprime (-1 : ℤ) ((elkiesDiscr E).natAbs : ℤ) := isCoprime_one_left.neg_left
  have hprim := DirichletCharacter.primitiveCharacter_apply_of_isCoprime
    (χ := elkiesChar E hdisc) hcop
  simpa only [Int.cast_neg, Int.cast_one] using hprim.trans (by simpa only [Int.cast_neg,
    Int.cast_one] using hodd)

/-- The primitive character inducing `elkiesChar E hdisc` is non-principal. -/
theorem elkiesChar_primitive_ne_one {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) :
    (elkiesChar E hdisc).primitiveCharacter ≠ 1 := by
  have : NeZero (elkiesDiscr E).natAbs := ⟨elkiesDiscr_natAbs_ne_zero E hdisc⟩
  intro h1
  have hcond : (elkiesChar E hdisc).conductor = 1 := by
    have : NeZero (elkiesChar E hdisc).conductor :=
      ⟨DirichletCharacter.conductor_ne_zero (elkiesChar E hdisc)⟩
    have hc := DirichletCharacter.conductor_one (R := ℂ) (n := (elkiesChar E hdisc).conductor)
    rw [← h1] at hc
    have hp := DirichletCharacter.primitiveCharacter_isPrimitive (elkiesChar E hdisc)
    rw [DirichletCharacter.isPrimitive_def] at hp
    exact hp.symm.trans hc
  exact elkiesChar_ne_one E hdisc
    ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := elkiesChar E hdisc)).mpr hcond)

/-- The conductor `m'` of `elkiesChar E hdisc` satisfies `3 ≤ m' ≤ |t_E^2 - 4 q| ≤ 4 q`. -/
theorem elkiesChar_conductor_bounds {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) :
    3 ≤ (elkiesChar E hdisc).conductor ∧
      (elkiesChar E hdisc).conductor ≤ (elkiesDiscr E).natAbs ∧
      (elkiesDiscr E).natAbs ≤ 4 * Nat.card F := by
  have : NeZero (elkiesDiscr E).natAbs := ⟨elkiesDiscr_natAbs_ne_zero E hdisc⟩
  have : NeZero (elkiesChar E hdisc).conductor :=
    ⟨DirichletCharacter.conductor_ne_zero (elkiesChar E hdisc)⟩
  refine ⟨?_, ?_, elkiesDiscr_natAbs_le_four_mul_card E⟩
  · exact DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds
      (elkiesChar_primitive_ne_one E hdisc)
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero (elkiesDiscr_natAbs_ne_zero E hdisc))
      (DirichletCharacter.conductor_dvd_level (elkiesChar E hdisc))

/-- Characterization of Elkies primes in terms of `elkiesChar E hdisc`. -/
theorem isElkiesPrime_iff_elkiesChar {F : Type*} [Field F] [Finite F]
    (E : WeierstrassCurve F) (hdisc : elkiesDiscr E ≠ 0) (ℓ : ℕ) :
    IsElkiesPrime E ℓ ↔ ℓ.Prime ∧ ℓ.Coprime (Nat.card F) ∧ elkiesChar E hdisc ℓ = 1 := by
  rw [isElkiesPrime_iff, elkiesChar_natCast]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by exact_mod_cast h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by exact_mod_cast h3⟩

/-! ### 4. Riesz-Weighted Sum, Laurent Constant `b_χ`, Zero Orders, and Explicit Constants -/

/-- The Riesz-weighted von Mangoldt sum `∑_{n ≤ X} Λ(n) (1 - n / X)` associated to `ζ(s)`. -/
noncomputable def weightedPsiZeta (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Iic ⌊X⌋₊, ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / X)

/-- Definitional expansion of `weightedPsiZeta`. -/
theorem weightedPsiZeta_def (X : ℝ) :
    weightedPsiZeta X =
      ∑ n ∈ Finset.Iic ⌊X⌋₊, ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / X) := by rfl

/-- Complex cast of `weightedPsiZeta X` equals `DirichletCharacter.weightedPsi X 1` (modulus `1`).
-/
theorem ofReal_weightedPsiZeta_eq (X : ℝ) :
    (weightedPsiZeta X : ℂ) = DirichletCharacter.weightedPsi X (1 : DirichletCharacter ℂ 1) := by
  rw [weightedPsiZeta_def, DirichletCharacter.weightedPsi_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have h1 : (1 : DirichletCharacter ℂ 1) n = 1 := by
    have hu : IsUnit ((n : ZMod 1)) := by
      rw [Subsingleton.elim (n : ZMod 1) 1]; exact isUnit_one
    exact MulChar.one_apply hu
  rw [h1, mul_one, Complex.ofReal_mul, mul_comm]

/-- The constant term `b_χ` in the Laurent expansion of `L'(s, χ) / L(s, χ)` at `s = -1` when
`χ(-1) = -1`, and at `s = 0` when `χ(-1) = 1`. -/
noncomputable def laurentConstL {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) : ℂ :=
  Filter.limUnder (𝓝[≠] DirichletCharacter.trivialZeroPole χ)
    fun s : ℂ ↦ logDeriv χ.LFunction s - (s - DirichletCharacter.trivialZeroPole χ)⁻¹

/-- Definitional expansion of `laurentConstL`. -/
theorem laurentConstL_def {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) :
    laurentConstL χ =
      Filter.limUnder (𝓝[≠] DirichletCharacter.trivialZeroPole χ)
        fun s : ℂ ↦ logDeriv χ.LFunction s - (s - DirichletCharacter.trivialZeroPole χ)⁻¹ := by
  rfl

/-- Multiplicity of `ρ` as a nontrivial zero (`0 < Re ρ < 1`) of `L(s, χ)`, and `0` outside the
critical strip. -/
noncomputable def nontrivialZeroOrder {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (ρ : ℂ) : ℕ :=
  if 0 < ρ.re ∧ ρ.re < 1 then DirichletCharacter.dirichletZeroOrder χ ρ else 0

/-- Definitional expansion of `nontrivialZeroOrder`. -/
theorem nontrivialZeroOrder_def {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (ρ : ℂ) :
    nontrivialZeroOrder χ ρ =
      if 0 < ρ.re ∧ ρ.re < 1 then DirichletCharacter.dirichletZeroOrder χ ρ else 0 := by rfl

/-- Multiplicity of `ρ` as a nontrivial zero (`0 < Re ρ < 1`) of `ζ(s)`, and `0` outside the
critical strip. -/
noncomputable def zetaNontrivialZeroOrder (ρ : ℂ) : ℕ :=
  if 0 < ρ.re ∧ ρ.re < 1 then RiemannZeta.zetaZeroOrder ρ else 0

/-- Definitional expansion of `zetaNontrivialZeroOrder`. -/
theorem zetaNontrivialZeroOrder_def (ρ : ℂ) :
    zetaNontrivialZeroOrder ρ =
      if 0 < ρ.re ∧ ρ.re < 1 then RiemannZeta.zetaZeroOrder ρ else 0 := by rfl

/-- Explicit constant `C_1(X_0) = γ + 2 - log(4 π) + 1.84 / √X_0` in the Riesz-weighted zeta
character-sum estimate. -/
noncomputable def constC1 (X₀ : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) + (184 / 100 : ℝ) / Real.sqrt X₀

/-- Definitional expansion of `constC1`. -/
theorem constC1_def (X₀ : ℝ) :
    constC1 X₀ =
      Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi) +
        (184 / 100 : ℝ) / Real.sqrt X₀ := by rfl

/-- Explicit constant `C_2(m_0, X_0)` for odd primitive Dirichlet characters (`χ(-1) = -1`). -/
noncomputable def constC2Odd (m₀ X₀ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (1 + 2 / Real.sqrt X₀ + 3 / (X₀ * Real.sqrt X₀)) *
    (1 + 5 / (3 * Real.log m₀)) + 2 / (Real.sqrt X₀ * Real.log m₀)

/-- Definitional expansion of `constC2Odd`. -/
theorem constC2Odd_def (m₀ X₀ : ℝ) :
    constC2Odd m₀ X₀ =
      (2 / 3 : ℝ) * (1 + 2 / Real.sqrt X₀ + 3 / (X₀ * Real.sqrt X₀)) *
        (1 + 5 / (3 * Real.log m₀)) + 2 / (Real.sqrt X₀ * Real.log m₀) := by rfl

/-- Explicit constant `C_2(m_0, X_0)` for even primitive Dirichlet characters (`χ(-1) = 1`). -/
noncomputable def constC2Even (m₀ X₀ : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (1 + 2 / Real.sqrt X₀ + 3 / (X₀ * Real.sqrt X₀)) *
    (1 + 5 / (3 * Real.log m₀)) + (1 + Real.log X₀) / (Real.sqrt X₀ * Real.log m₀)

/-- Definitional expansion of `constC2Even`. -/
theorem constC2Even_def (m₀ X₀ : ℝ) :
    constC2Even m₀ X₀ =
      (2 / 3 : ℝ) * (1 + 2 / Real.sqrt X₀ + 3 / (X₀ * Real.sqrt X₀)) *
        (1 + 5 / (3 * Real.log m₀)) + (1 + Real.log X₀) / (Real.sqrt X₀ * Real.log m₀) := by rfl

end Papers.arxiv_2311_17231
