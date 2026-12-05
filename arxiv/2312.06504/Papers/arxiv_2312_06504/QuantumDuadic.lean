module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.DivisibleThreeSplittings
public import Papers.arxiv_2312_06504.DuadicProperties
public import Papers.arxiv_2312_06504.LisonekLengthening

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Quantum Codes from Duadic Constacyclic Codes (Section 4)

This module formalizes the quantum duadic code constructions and infinite families from Section 4
(intro) of `arXiv:2312.06504v1`:

* **Theorem `\ref{T:3}`** (`quantumDuadicCode_of_splitting`,
  `exists_quantumDuadicCode_of_not_dvd`): from a `μ_{-2}`-splitting `(X, S₁, S₂)` of `Ω_a`,
  construction of `[[n, |X|, d_o(C)]]₂` binary stabilizer codes (`d_o(C) ≥ √d(E)`) and
  `[[n + |X|, 0, d]]₂` even-distance Hermitian self-dual stabilizer codes
  (`d ≥ min {d(D), d(C) + 1}`).
* **Corollary `\ref{C:Quantum}`** (`exists_splitting_three_pow_mul_general`, `cor_CQuantum`):
  explicit infinite family `[[3^i n₁, 3^i, d]]₂` (`d ≥ √n₁`) and `[[3^i n₁ + 3^i, 0, d]]₂` for
  `i ≥ 0`, `n₁ > 1`, and `gcd(n₁, 2^(2j-1)+1) = 1`.
* **Proposition `\ref{PP:2}`** (`not_dvd_two_pow_odd_add_one_of_prime_mod_eight`): primes
  `p ≡ 5, 7 (mod 8)` never divide `2 ^ (2 * j - 1) + 1`.
* **Corollary `\ref{C:3}`** (`coprime_odd_pow_add_one_of_primeFactors`, `cor_C3_part1`,
  `cor_C3_part2`): infinite families of quantum duadic codes with arbitrarily large minimum
  distance and non-zero asymptotic rate, and fixed-dimension `3^i` families with growing minimum
  distance `d ≥ √(n / 3^i)`.

## Source correspondence

* Section 4 (intro): `Theorem \ref{T:3}`, `Corollary \ref{C:Quantum}`, `Proposition \ref{PP:2}`,
  `Corollary \ref{C:3}`.

## Formalization Notes

None in this module (the permutation-equivalence erratum on `Theorem \ref{T:2}` is documented in
`DuadicProperties.lean` and proved in `BCHQuantumFamily.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Theorem `\ref{T:3}` & Corollary `\ref{C:Quantum}`: Infinite quantum duadic families -/

section QuantumDuadicFamilies

variable {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]

/-- **Theorem `\ref{T:3}` (Given a splitting)**: From a `μ_{-2}`-splitting `(X, S₁, S₂)` of `Ω_a`,
the odd-like code `C` (def. set `S₁`), even-like subcode `D` (def. set `S₁ ∪ X`), and `E` (def. set
`Ω_a \ X`) yield:
1. A binary stabilizer code `Q₁` with parameters `[[n, |X|, d_o(C)]]₂` (`d_o(C)^2 ≥ d(E)`).
2. A binary stabilizer code `Q₂` with parameters `[[n + |X|, 0, d]]₂`, where `d` is even and
   `d ≥ min {d(D), d(C) + 1}`. -/
theorem quantumDuadicCode_of_splitting {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {X S₁ S₂ : Finset (ZMod (orderOf a * n))} (hsp : IsSplitting n a X S₁ S₂ (-2))
    {α : K} (hα : IsConstacyclicRoot n a α) :
    let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
    let hS₁₂ := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_S₂
    let C := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁)
    let D := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁X)
    let E := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁₂)
    (∃ Q₁ : BinaryStabilizerCode n,
      Q₁.logicalDim = X.card ∧
      Q₁.minDist = oddLikeMinWeight C D ∧
      (let _ := Classical.decEq GF4; (E : Set (Fin n → GF4)).hammingMinDist) ≤ Q₁.minDist ^ 2) ∧
    (∃ Q₂ : BinaryStabilizerCode (n + X.card),
      Q₂.logicalDim = 0 ∧ Even Q₂.minDist ∧
      min (let _ := Classical.decEq GF4; (D : Set (Fin n → GF4)).hammingMinDist)
          ((let _ := Classical.decEq GF4; (C : Set (Fin n → GF4)).hammingMinDist) + 1) ≤
        Q₂.minDist) := by
  classical
  intro hS₁X hS₁₂ C D E
  have hT2 := duadicCode_properties hn a hsp hα
  rcases hT2 with ⟨_, ⟨hC_dim, _, hD_dim, _⟩, _, ⟨hdual, hCE, _⟩, ⟨hsq, _⟩⟩
  obtain ⟨hD1_dual, _, _⟩ := hdual rfl
  change hermitianDual D = C at hD1_dual
  change C ⊓ _ = E at hCE
  change (↑(C ⊓ _) : Set (Fin n → GF4)).hammingMinDist ≤ oddLikeMinWeight C D ^ 2 at hsq
  have hC_dual_eq : hermitianDual C = D := by rw [← hD1_dual, hermitianDual_hermitianDual]
  have hD_le_C : D ≤ C := by
    apply cyclicCodeOfGenPoly_antitone
    rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet,
      ← Finset.prod_sdiff (Finset.subset_union_left : S₁ ⊆ S₁ ∪ X)]
    exact dvd_mul_left _ _
  have hC_dual_cont : IsHermitianDualContaining C := by
    rw [isHermitianDualContaining_def, hC_dual_eq]; exact hD_le_C
  have hC_dual_ne : hermitianDual C ≠ C := by
    rw [hC_dual_eq]
    intro heq
    have hdim := congrArg (fun M : LinearCode GF4 (Fin n) ↦ Module.finrank GF4 M) heq
    rw [hD_dim, hC_dim] at hdim
    have hX_pos := hsp.nonempty_X.card_pos
    have hX_le : X.card ≤ n := by
      calc X.card ≤ (omegaSet n (orderOf a)).card := Finset.card_le_card (by
            rw [← hsp.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left)
        _ = n := card_omegaSet hn.pos a
    omega
  obtain ⟨hS₁₂_eq, hcard_sum⟩ := card_splitting_eq hn a hsp
  refine ⟨⟨crssStabilizerCode hC_dual_cont, ?_, ?_, ?_⟩, ?_⟩
  · rw [logicalDim_crssStabilizerCode, hC_dim]
    omega
  · rw [minDist_crssStabilizerCode_of_ne hC_dual_cont hC_dual_ne, hC_dual_eq, oddLikeMinWeight_def]
  · rw [minDist_crssStabilizerCode_of_ne hC_dual_cont hC_dual_ne, hC_dual_eq,
      ← oddLikeMinWeight_def, ← hCE]
    exact hsq
  · have hD_le_dual : D ≤ hermitianDual D := by rw [hD1_dual]; exact hD_le_C
    have hparam_eq : lisonekParam D = X.card := by
      rw [lisonekParam_def, inf_of_le_left hD_le_dual, hD_dim]
      omega
    obtain ⟨Q₂, hQ₂_dim, hQ₂_even, hQ₂_dist⟩ := exists_lisonek_stabilizerCode_selfDual D hD_le_dual
    have hsup_eq : (D ⊔ hermitianDual D : LinearCode GF4 (Fin n)) = C := by
      rw [hD1_dual]; exact sup_of_le_right hD_le_C
    rw [hsup_eq] at hQ₂_dist
    have hcast : ∀ (e : ℕ) (he : e = X.card) (Q₀ : BinaryStabilizerCode (n + e)),
        Q₀.logicalDim = 0 → Even Q₀.minDist →
        min ((D : Set (Fin n → GF4)).hammingMinDist)
            ((C : Set (Fin n → GF4)).hammingMinDist + 1) ≤ Q₀.minDist →
        ∃ Q : BinaryStabilizerCode (n + X.card),
          Q.logicalDim = 0 ∧ Even Q.minDist ∧
          min ((D : Set (Fin n → GF4)).hammingMinDist)
              ((C : Set (Fin n → GF4)).hammingMinDist + 1) ≤ Q.minDist := by
      intro e he Q₀ hd hev hdst; subst he; exact ⟨Q₀, hd, hev, hdst⟩
    exact hcast (lisonekParam D) hparam_eq Q₂ hQ₂_dim hQ₂_even hQ₂_dist

/-- **Theorem `\ref{T:3}` (Existence under non-divisibility)**: If `n` is odd, `a ∈ 𝔽₄ˣ` of
order `t`, and `t * n ∤ 2 ^ (2 * j - 1) + 1` for all `1 ≤ j ≤ orderOf (4 : ZMod (t * n))`,
then there exists a `μ_{-2}`-splitting `(X, S₁, S₂)` of `Ω_a` producing both quantum codes of
Theorem `\ref{T:3}`. -/
theorem exists_quantumDuadicCode_of_not_dvd {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (hndvd : ∀ j : ℕ, 1 ≤ j → j ≤ orderOf (4 : ZMod (orderOf a * n)) →
      ¬ (orderOf a * n ∣ 2 ^ (2 * j - 1) + 1)) :
    ∃ (X S₁ S₂ : Finset (ZMod (orderOf a * n))) (hsp : IsSplitting n a X S₁ S₂ (-2)),
      ∀ {L : Type*} [Field L] [Algebra GF4 L] [Algebra.IsAlgebraic GF4 L]
        {α : L} (hα : IsConstacyclicRoot n a α),
        let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
        let hS₁₂ := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_S₂
        let C := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁)
        let D := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁X)
        let E := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁₂)
        (∃ Q₁ : BinaryStabilizerCode n,
          Q₁.logicalDim = X.card ∧
          Q₁.minDist = oddLikeMinWeight C D ∧
          (let _ := Classical.decEq GF4; (E : Set (Fin n → GF4)).hammingMinDist) ≤
            Q₁.minDist ^ 2) ∧
        (∃ Q₂ : BinaryStabilizerCode (n + X.card),
          Q₂.logicalDim = 0 ∧ Even Q₂.minDist ∧
          min (let _ := Classical.decEq GF4; (D : Set (Fin n → GF4)).hammingMinDist)
              ((let _ := Classical.decEq GF4; (C : Set (Fin n → GF4)).hammingMinDist) + 1) ≤
            Q₂.minDist) := by
  have hnot_all : ¬ ∀ s ∈ omegaSet n (orderOf a),
      (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
        cyclotomicCoset4 (orderOf a * n) s := by
    intro hall
    obtain ⟨j, hj1, hjr, hdvd⟩ :=
      (exists_dvd_two_pow_odd_add_one_iff_forall_fix_coset hn a).mpr hall
    exact hndvd j hj1 hjr hdvd
  push Not at hnot_all
  obtain ⟨X, S₁, S₂, hsp, _⟩ := exists_splitting_of_exists_not_fix_coset hn a hnot_all
  exact ⟨X, S₁, S₂, hsp, fun hα ↦ quantumDuadicCode_of_splitting hn a hsp hα⟩

private lemma orderOf_four_congr {a b : ℕ} (h : a = b) :
    orderOf (4 : ZMod a) = orderOf (4 : ZMod b) := by
  subst h; rfl

/-- Existence of a `μ_{-2}`-splitting `(X, S₁, S₂)` of `Ω_a` for length `3 ^ i * n₁` with
`|X| = 3 ^ i` and `n₁ ∣ s.val` for every `s ∈ X`. -/
theorem exists_splitting_three_pow_mul_general (i n₁ : ℕ) (hn₁_gt : 1 < n₁)
    (hn : Odd (3 ^ i * n₁)) (a : GF4ˣ)
    (hcop_odd : ∀ j : ℕ, 1 ≤ j →
      j ≤ orderOf (4 : ZMod (orderOf a * (3 ^ i * n₁))) →
      Nat.Coprime n₁ (2 ^ (2 * j - 1) + 1)) :
    let n := 3 ^ i * n₁
    let m := orderOf a * n
    ∃ X S₁ S₂ : Finset (ZMod m),
      IsSplitting n a X S₁ S₂ (-2) ∧
      X.card = 3 ^ i ∧
      (∀ s ∈ X, n₁ ∣ s.val) := by
  intro n m
  have hn_pos : 0 < n := hn.pos
  have : NeZero m := neZero_orderOf_mul hn_pos a
  have hcop4 : Nat.Coprime 4 m := coprime_four_orderOf_mul hn a
  have hord4_pos : 0 < orderOf (4 : ZMod m) :=
    orderOf_pos_iff.mpr ((ZMod.isUnit_iff_coprime 4 m).mpr hcop4).isOfFinOrder
  have hcop3 : Nat.Coprime n₁ 3 := by
    simpa using hcop_odd 1 le_rfl hord4_pos
  have hnot_fix_1 : (cyclotomicCoset4 m 1).image (multiplier m (-2)) ≠ cyclotomicCoset4 m 1 := by
    have h1_mem : (1 : ZMod m) ∈ omegaSet n (orderOf a) := by
      rw [omegaSet_def, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr hn_pos, by simp⟩
    intro hfix
    obtain ⟨j, hj1, hjr, hdvd⟩ :=
      (fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn a h1_mem).mp hfix
    have hgt : 1 < m := by
      have ha1 : 1 ≤ orderOf a := by rcases gf4_orderOf_unit_eq_one_or_three a with h | h <;> omega
      have h3i : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by decide)
      have hn2 : 2 ≤ 3 ^ i * n₁ := by nlinarith
      dsimp only [m, n]
      nlinarith
    have : Fact (1 < m) := ⟨hgt⟩
    rw [ZMod.val_one, Nat.gcd_one_right, Nat.div_one] at hdvd
    have hn₁_dvd : n₁ ∣ 2 ^ (2 * j - 1) + 1 :=
      dvd_trans (dvd_mul_of_dvd_right (dvd_mul_left n₁ (3 ^ i)) (orderOf a)) hdvd
    have hg := Nat.dvd_gcd dvd_rfl hn₁_dvd
    rw [hcop_odd j hj1 hjr] at hg
    have hg_le := Nat.le_of_dvd (by decide) hg
    omega
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hn_eq : n = n₁ := by simp [n]
    have h1_mem : (1 : ZMod m) ∈ omegaSet n (orderOf a) := by
      rw [omegaSet_def, Finset.mem_image]
      exact ⟨0, Finset.mem_range.mpr hn_pos, by simp⟩
    obtain ⟨X, S₁, S₂, hsp, hX_filter⟩ :=
      exists_splitting_of_exists_not_fix_coset hn a ⟨1, h1_mem, hnot_fix_1⟩
    have hX_char : X = (omegaSet n (orderOf a)).filter (fun s ↦ n₁ ∣ s.val) := by
      rw [hX_filter]
      ext s
      simp only [Finset.mem_filter]
      refine and_congr_right fun hsO ↦ ?_
      rw [fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn a hsO]
      constructor
      · rintro ⟨j, hj1, hjr, hdvd⟩
        simp only [pow_zero, one_mul] at hdvd
        have hdvd_n₁ : n₁ / Nat.gcd n₁ s.val ∣ 2 ^ (2 * j - 1) + 1 :=
          dvd_trans (dvd_mul_left _ _) hdvd
        have hg := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n₁ s.val)) hdvd_n₁
        rw [hcop_odd j hj1 hjr] at hg
        have hdiv1 : n₁ / Nat.gcd n₁ s.val = 1 := Nat.dvd_one.mp hg
        have hm_eq : Nat.gcd n₁ s.val = n₁ := by
          have := Nat.div_mul_cancel (Nat.gcd_dvd_left n₁ s.val)
          rwa [hdiv1, one_mul] at this
        exact hm_eq ▸ Nat.gcd_dvd_right n₁ s.val
      · intro hn₁_dvd
        have hgcd : Nat.gcd n s.val = n₁ := by
          rw [hn_eq]
          exact Nat.gcd_eq_left hn₁_dvd
        refine ⟨1, le_rfl, hord4_pos, ?_⟩
        change orderOf a * (n / Nat.gcd n s.val) ∣ 2 ^ (2 * 1 - 1) + 1
        rw [hgcd, hn_eq, Nat.div_self (by omega : 0 < n₁), mul_one,
          show 2 * 1 - 1 = 1 by norm_num, pow_one]
        exact gf4_orderOf_unit_dvd_three a
    have hX_card : X.card = 3 ^ 0 := by
      change X.card = 1
      rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
      · have hm_eq : m = n₁ := by dsimp only [m]; rw [ht, one_mul, hn_eq]
        have hX_sing : X = {0} := by
          rw [hX_char]
          ext s
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hs_dvd⟩
            apply ZMod.val_injective
            have hs_lt : s.val < n₁ := hm_eq ▸ s.val_lt
            have hs0 : s.val = 0 := Nat.eq_zero_of_dvd_of_lt hs_dvd hs_lt
            rw [hs0, ZMod.val_zero]
          · rintro rfl
            refine ⟨?_, by simp⟩
            rw [mem_omegaSet_iff hn_pos a]
            exact (congrArg (fun t ↦ (0 : ZMod m).val % t) ht).trans (by simp [ht])
        rw [hX_sing, Finset.card_singleton]
      · have hm_eq : m = 3 * n₁ := by dsimp only [m]; rw [ht, hn_eq]
        let s₀ : ℕ := if n₁ % 3 = 1 then n₁ else 2 * n₁
        have hs₀_lt : s₀ < m := by
          rw [hm_eq]; dsimp only [s₀]; split_ifs <;> omega
        have hs₀_mod : s₀ % 3 = 1 := by
          have hnot3 : ¬ 3 ∣ n₁ := (Nat.prime_three.coprime_iff_not_dvd).mp hcop3.symm
          dsimp only [s₀]; split_ifs <;> omega
        have hX_sing : X = {(s₀ : ZMod m)} := by
          rw [hX_char]
          ext s
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hsO, hs_dvd⟩
            rw [mem_omegaSet_iff hn_pos a] at hsO
            have hs3 : s.val % 3 = 1 :=
              (congrArg (fun t ↦ s.val % t) ht).symm.trans (hsO.trans (by rw [ht]))
            have hs_lt : s.val < 3 * n₁ := hm_eq ▸ s.val_lt
            obtain ⟨q, hq⟩ := hs_dvd
            have hq_lt : q < 3 := by
              rw [hq, mul_comm] at hs_lt
              exact Nat.lt_of_mul_lt_mul_right hs_lt
            apply ZMod.val_injective
            rw [ZMod.val_natCast_of_lt hs₀_lt, hq]
            dsimp only [s₀]
            have hmod1 : (n₁ * q) % 3 = 1 := by rwa [← hq]
            split_ifs with h1
            · interval_cases q <;> omega
            · have h2 : n₁ % 3 = 2 := by
                have hnot3 : ¬ 3 ∣ n₁ := (Nat.prime_three.coprime_iff_not_dvd).mp hcop3.symm
                omega
              interval_cases q <;> omega
          · rintro rfl
            refine ⟨?_, ?_⟩
            · rw [mem_omegaSet_iff hn_pos a]
              have hval_s₀ : ((s₀ : ZMod m).val) = s₀ := by
                change ((s₀ : ZMod (orderOf a * n)).val) = s₀
                have hlt' : s₀ < orderOf a * n := hs₀_lt
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt']
              exact (congrArg (fun t ↦ ((s₀ : ZMod m).val) % t) ht).trans
                (by simpa [ht, hval_s₀] using hs₀_mod)
            · rw [ZMod.val_natCast_of_lt hs₀_lt]
              dsimp only [s₀]; split_ifs <;> simp
        rw [hX_sing, Finset.card_singleton]
    refine ⟨X, S₁, S₂, hsp, hX_card, fun s hs ↦ ?_⟩
    change s ∈ X at hs
    rw [hX_char, Finset.mem_filter] at hs
    exact hs.2
  · rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · have ha1 : a = 1 := orderOf_eq_one_iff.mp ht
      subst ha1
      obtain ⟨X₀, S₁₀, S₂₀, hsp₀, hX_eq₀, hX_card₀, _, _⟩ :=
        cor_C2_exists_cyclic_splitting hi hn₁_gt hn hcop_odd
      refine ⟨X₀, S₁₀, S₂₀, hsp₀, hX_card₀, fun s hs ↦ ?_⟩
      rw [hX_eq₀, Finset.mem_filter] at hs
      exact hs.2
    · have hcast : orderOf omegaUnit * n = m := by
        dsimp only [m]; rw [orderOf_omegaUnit, ht]
      have : NeZero (orderOf omegaUnit * n) := by rw [hcast]; infer_instance
      have hcop_w : ∀ j : ℕ, 1 ≤ j →
          j ≤ orderOf (4 : ZMod (orderOf omegaUnit * (3 ^ i * n₁))) →
          Nat.Coprime n₁ (2 ^ (2 * j - 1) + 1) := by
        intro j hj1 hjr
        exact hcop_odd j hj1 ((orderOf_four_congr hcast).symm ▸ hjr)
      obtain ⟨X₀, S₁₀, S₂₀, hsp₀, hX_eq₀, hX_card₀, _, _⟩ :=
        cor_C1_exists_omega_splitting hi hn₁_gt hn hcop_w
      let eZ : ZMod (orderOf omegaUnit * n) ≃+* ZMod m := ZMod.ringEquivCongr hcast
      let X := X₀.image eZ
      let S₁ := S₁₀.image eZ
      let S₂ := S₂₀.image eZ
      have heZ_val : ∀ x : ZMod (orderOf omegaUnit * n), (eZ x).val = x.val := fun x ↦ by
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod (orderOf omegaUnit * n)) = x :=
          ⟨x.val, ZMod.natCast_zmod_val x⟩
        rw [map_natCast, ZMod.val_natCast, ZMod.val_natCast, hcast]
      have heZ_omega : (omegaSet n (orderOf omegaUnit)).image eZ = omegaSet n (orderOf a) := by
        ext y
        rw [Finset.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [mem_omegaSet_iff hn_pos omegaUnit] at hx
          rw [mem_omegaSet_iff hn_pos a, heZ_val, ht, ← orderOf_omegaUnit]
          exact hx
        · intro hy
          rw [mem_omegaSet_iff hn_pos a] at hy
          refine ⟨eZ.symm y, ?_, eZ.apply_symm_apply y⟩
          rw [mem_omegaSet_iff hn_pos omegaUnit]
          have hsymm_val : (eZ.symm y).val = y.val := by
            conv_rhs => rw [← eZ.apply_symm_apply y]
            exact (heZ_val _).symm
          rw [hsymm_val, orderOf_omegaUnit, ← ht]
          exact hy
      have heZ_4 : eZ (4 : ZMod (orderOf omegaUnit * n)) = (4 : ZMod m) := by
        change eZ ((4 : ℕ) : ZMod (orderOf omegaUnit * n)) = ((4 : ℕ) : ZMod m)
        exact map_natCast eZ 4
      have heZ_cos : ∀ x : ZMod (orderOf omegaUnit * n),
          (cyclotomicCoset4 (orderOf omegaUnit * n) x).image eZ = cyclotomicCoset4 m (eZ x) := by
        intro x
        ext y
        simp only [Finset.mem_image, cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          exact ⟨k, by simp [heZ_4]⟩
        · rintro ⟨k, rfl⟩
          exact ⟨x * (4 : ZMod (orderOf omegaUnit * n)) ^ k, ⟨k, rfl⟩, by simp [heZ_4]⟩
      have heZ_mul : ∀ x : ZMod (orderOf omegaUnit * n),
          eZ (multiplier (orderOf omegaUnit * n) (-2) x) = multiplier m (-2) (eZ x) := fun x ↦ by
        rw [multiplier_apply, multiplier_apply, map_mul, map_intCast]
      have heZ_union : ∀ {T : Finset (ZMod (orderOf omegaUnit * n))},
          IsCyclotomicUnion (orderOf omegaUnit * n) T →
          IsCyclotomicUnion m (T.image eZ) := by
        intro T hT y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [← heZ_cos]
        exact Finset.image_subset_image (hT x hx)
      have heZ_img_neg2 : ∀ {T₁ T₂ : Finset (ZMod (orderOf omegaUnit * n))},
          T₁.image (multiplier (orderOf omegaUnit * n) (-2)) = T₂ →
          (T₁.image eZ).image (multiplier m (-2)) = T₂.image eZ := by
        intro T₁ T₂ himg
        rw [← himg, Finset.image_image, Finset.image_image]
        refine Finset.image_congr fun x _ ↦ ?_
        exact (heZ_mul x).symm
      have hdisj_img : ∀ {A B : Finset (ZMod (orderOf omegaUnit * n))},
          Disjoint A B → Disjoint (A.image eZ) (B.image eZ) := by
        intro A B hAB
        rw [Finset.disjoint_left]
        rintro z hz1 hz2
        obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨x₂, hx₂, hx12⟩ := Finset.mem_image.mp hz2
        exact Finset.disjoint_left.mp hAB hx₁ (eZ.injective hx12 ▸ hx₂)
      have hsp : IsSplitting n a X S₁ S₂ (-2) :=
        { coprime_mul := by change Int.gcd (-2) m = 1; rw [← hcast]; exact hsp₀.coprime_mul
          isUnion_X := heZ_union hsp₀.isUnion_X
          isUnion_S₁ := heZ_union hsp₀.isUnion_S₁
          isUnion_S₂ := heZ_union hsp₀.isUnion_S₂
          union_eq := by
            dsimp only [X, S₁, S₂]
            rw [← Finset.image_union, ← Finset.image_union, hsp₀.union_eq, heZ_omega]
          nonempty_X := hsp₀.nonempty_X.image _
          nonempty_S₁ := hsp₀.nonempty_S₁.image _
          nonempty_S₂ := hsp₀.nonempty_S₂.image _
          disjoint_XS₁ := hdisj_img hsp₀.disjoint_XS₁
          disjoint_XS₂ := hdisj_img hsp₀.disjoint_XS₂
          disjoint_S₁S₂ := hdisj_img hsp₀.disjoint_S₁S₂
          map_S₁ := heZ_img_neg2 hsp₀.map_S₁
          map_S₂ := heZ_img_neg2 hsp₀.map_S₂
          fix_coset := fun s hs ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
            rw [← heZ_cos, Finset.image_image]
            have himg_eq := hsp₀.fix_coset x hx
            calc
              (cyclotomicCoset4 (orderOf omegaUnit * n) x).image
                  (multiplier m (-2) ∘ eZ)
                  = ((cyclotomicCoset4 (orderOf omegaUnit * n) x).image
                      (multiplier (orderOf omegaUnit * n) (-2))).image eZ := by
                    rw [Finset.image_image]
                    exact Finset.image_congr fun z _ ↦ (heZ_mul z).symm
              _ = (cyclotomicCoset4 (orderOf omegaUnit * n) x).image eZ := by rw [himg_eq] }
      refine ⟨X, S₁, S₂, hsp, by rw [Finset.card_image_of_injective _ eZ.injective, hX_card₀], ?_⟩
      intro s hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      rw [hX_eq₀, cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hx
      obtain ⟨k, rfl⟩ := hx
      rw [heZ_val]
      have hn₁_dvd_m : n₁ ∣ orderOf omegaUnit * n :=
        dvd_mul_of_dvd_right (dvd_mul_left n₁ _) _
      rw [← ZMod.natCast_eq_zero_iff]
      have hcast_hom : ∀ z : ZMod (orderOf omegaUnit * n),
          (z.val : ZMod n₁) = ZMod.castHom hn₁_dvd_m (ZMod n₁) z := fun z ↦ by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [hcast_hom, map_mul, map_pow, map_natCast]
      have hs0_zero :
          (((if n₁ % 3 = 1 then n₁ else 2 * n₁ : ℕ) : ZMod n₁)) = 0 := by
        split_ifs <;> simp
      rw [hs0_zero, zero_mul]

/-- **Corollary `\ref{C:Quantum}`**: Let `n = 3 ^ i * n₁` be odd with `n₁ > 1`, `i ≥ 0`, and
`a ∈ 𝔽₄ˣ` of order `t`, such that `gcd(n₁, 2 ^ (2 * j - 1) + 1) = 1` for all
`1 ≤ j ≤ orderOf (4 : ZMod (t * n))`. Then there exists a `μ_{-2}`-splitting `(X, S₁, S₂)` of
`Ω_a` with `|X| = 3 ^ i` yielding:
1. A binary quantum stabilizer code `[[n, 3 ^ i, d]]₂` with `d = d_o(C) = d(C \ D) ≥ √n₁`
   (formulated exactly as `n₁ ≤ Q₁.minDist ^ 2`).
2. A binary quantum stabilizer code `[[n + 3 ^ i, 0, d]]₂` with `Even d` and
   `d ≥ min {d(D), d(C) + 1}`. -/
theorem cor_CQuantum {i n₁ : ℕ} (hn₁_gt : 1 < n₁)
    (hn : Odd (3 ^ i * n₁)) (a : GF4ˣ)
    (hcop_odd : ∀ j : ℕ, 1 ≤ j →
      j ≤ orderOf (4 : ZMod (orderOf a * (3 ^ i * n₁))) →
      Nat.Coprime n₁ (2 ^ (2 * j - 1) + 1)) :
    let n := 3 ^ i * n₁
    ∃ (X S₁ S₂ : Finset (ZMod (orderOf a * n))) (hsp : IsSplitting n a X S₁ S₂ (-2)),
      X.card = 3 ^ i ∧
      ∀ {L : Type*} [Field L] [Algebra GF4 L] [Algebra.IsAlgebraic GF4 L]
        {α : L} (hα : IsConstacyclicRoot n a α),
        let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
        let C := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁)
        let D := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁X)
        (∃ Q₁ : BinaryStabilizerCode n,
          Q₁.logicalDim = 3 ^ i ∧
          Q₁.minDist = oddLikeMinWeight C D ∧
          n₁ ≤ Q₁.minDist ^ 2) ∧
        (∃ Q₂ : BinaryStabilizerCode (n + 3 ^ i),
          Q₂.logicalDim = 0 ∧ Even Q₂.minDist ∧
          min (let _ := Classical.decEq GF4; (D : Set (Fin n → GF4)).hammingMinDist)
              ((let _ := Classical.decEq GF4; (C : Set (Fin n → GF4)).hammingMinDist) + 1) ≤
            Q₂.minDist) := by
  classical
  intro n
  have hn_pos : 0 < n := hn.pos
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hord4_pos : 0 < orderOf (4 : ZMod (orderOf a * n)) :=
    orderOf_pos_iff.mpr ((ZMod.isUnit_iff_coprime 4 (orderOf a * n)).mpr hcop4).isOfFinOrder
  have hcop3 : Nat.Coprime n₁ 3 := by
    simpa using hcop_odd 1 le_rfl hord4_pos
  obtain ⟨X, S₁, S₂, hsp, hX_card, hX_dvd⟩ :=
    exists_splitting_three_pow_mul_general i n₁ hn₁_gt hn a hcop_odd
  refine ⟨X, S₁, S₂, hsp, hX_card, ?_⟩
  intro L _ _ _ α hα
  have hS₁₂ := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_S₂
  let E := cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hS₁₂)
  obtain ⟨⟨Q₁, hQ₁_dim, hQ₁_dist, hQ₁_sq⟩, ⟨Q₂, hQ₂_dim, hQ₂_even, hQ₂_dist⟩⟩ :=
    quantumDuadicCode_of_splitting hn a hsp hα
  have hE_ne : E ≠ ⊥ := by
    intro hbot
    have hdim := congrArg (fun M : LinearCode GF4 (Fin n) ↦ Module.finrank GF4 M) hbot
    have hS₁₂_sub : S₁ ∪ S₂ ⊆ omegaSet n (orderOf a) := by
      rw [union_sdiff_eq_sdiff_of_splitting hsp]; exact Finset.sdiff_subset
    rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn.pos a hα hS₁₂_sub hS₁₂,
      union_sdiff_eq_sdiff_of_splitting hsp,
      Finset.card_sdiff_of_subset (by
        rw [← hsp.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left),
      card_omegaSet hn.pos a, hX_card, finrank_bot] at hdim
    have h3i_pos : 0 < 3 ^ i := pow_pos (by decide) i
    have hn_ge : 3 ^ i ≤ n := by dsimp only [n]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hE_bch : n₁ ≤ (E : Set (Fin n → GF4)).hammingMinDist := by
    let l : ℤ :=
      if orderOf a = 1 then 1
      else if n₁ % 3 = 1 then (n₁ : ℤ) + 3
      else 2 * (n₁ : ℤ) + 3
    refine le_hammingMinDist_constacyclic_bch hn a hα hE_ne (by omega : 2 ≤ n₁) ⟨l, ?_⟩
    intro j hj
    rw [Finset.mem_range] at hj
    have hS₁₂_sub : S₁ ∪ S₂ ⊆ omegaSet n (orderOf a) := by
      rw [union_sdiff_eq_sdiff_of_splitting hsp]; exact Finset.sdiff_subset
    rw [definingSet_genPolyOfSet hn.pos a hα hS₁₂_sub hS₁₂, union_sdiff_eq_sdiff_of_splitting hsp,
      Finset.mem_sdiff]
    let s : ZMod (orderOf a * n) :=
      ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod (orderOf a * n))
    have hs_omega : s ∈ omegaSet n (orderOf a) := by
      rw [mem_omegaSet_iff hn_pos a]
      rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
      · exact (congrArg (fun t ↦ s.val % t) ht).trans (by simp [ht, Nat.mod_one])
      · have h3_dvd : 3 ∣ orderOf a * n := ⟨n, by rw [ht]⟩
        have hl_mod : (l : ZMod 3) = 1 := by
          dsimp only [l]
          rw [ht, ite_eq_right_iff.mpr fun h ↦ by omega]
          split_ifs with h1
          · push_cast
            have : ((n₁ : ℕ) : ZMod 3) = 1 := by
              rw [← ZMod.natCast_mod, h1, Nat.cast_one]
            rw [this]
            decide
          · have h2 : n₁ % 3 = 2 := by
              have hnot3 : ¬ 3 ∣ n₁ := (Nat.prime_three.coprime_iff_not_dvd).mp hcop3.symm
              omega
            push_cast
            have : ((n₁ : ℕ) : ZMod 3) = 2 := by
              rw [← ZMod.natCast_mod, h2, Nat.cast_ofNat]
            rw [this]
            decide
        have hs_mod : ZMod.castHom h3_dvd (ZMod 3) s = 1 := by
          dsimp only [s]
          rw [map_intCast]
          push_cast
          rw [hl_mod, show ((orderOf a : ℕ) : ZMod 3) = 0 by rw [ht]; decide,
            mul_zero, add_zero]
        have hs_val_mod : (s.val : ZMod 3) = 1 := by
          calc (s.val : ZMod 3) = (s.cast : ZMod 3) := by rw [ZMod.cast_eq_val]
            _ = ZMod.castHom h3_dvd (ZMod 3) s := (ZMod.castHom_apply _).symm
            _ = 1 := hs_mod
        have hm := congrArg ZMod.val hs_val_mod
        rw [ZMod.val_natCast, ZMod.val_one] at hm
        exact (congrArg (fun t ↦ s.val % t) ht).trans (hm.trans (by rw [ht]))
    refine ⟨hs_omega, fun hsX ↦ ?_⟩
    have hn₁_dvd_s : n₁ ∣ s.val := hX_dvd s hsX
    have hn₁_dvd_m : n₁ ∣ orderOf a * n :=
      dvd_mul_of_dvd_right (dvd_mul_left n₁ (3 ^ i)) (orderOf a)
    have hs_n₁ : ZMod.castHom hn₁_dvd_m (ZMod n₁) s = 0 := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      exact hn₁_dvd_s
    have hs_n₁' : ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod n₁) = 0 := by
      dsimp only [s] at hs_n₁
      rwa [map_intCast] at hs_n₁
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · have hl1 : l = 1 := by dsimp only [l]; rw [ht]; simp
      rw [hl1, ht] at hs_n₁'
      have hcast : ((1 + j : ℕ) : ZMod n₁) = 0 := by simpa using hs_n₁'
      have hdvd := (ZMod.natCast_eq_zero_iff (1 + j) n₁).mp hcast
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hl_val : ((l + (j : ℤ) * (orderOf a : ℤ) : ℤ) : ZMod n₁) =
          ((3 * (j + 1) : ℕ) : ZMod n₁) := by
        dsimp only [l]
        rw [ht, ite_eq_right_iff.mpr fun h ↦ by omega]
        split_ifs <;> { push_cast; simp; ring }
      rw [hl_val, ZMod.natCast_eq_zero_iff] at hs_n₁'
      have hdvd : n₁ ∣ j + 1 := hcop3.dvd_of_dvd_mul_left hs_n₁'
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  refine ⟨⟨Q₁, hX_card ▸ hQ₁_dim, hQ₁_dist, le_trans hE_bch hQ₁_sq⟩, ?_⟩
  have hcast : ∀ (e : ℕ) (he : e = 3 ^ i) (Q₀ : BinaryStabilizerCode (n + e)),
      Q₀.logicalDim = 0 → Even Q₀.minDist →
      min ((cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα
          (isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X)) :
          Set (Fin n → GF4)).hammingMinDist)
          ((cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁) :
          Set (Fin n → GF4)).hammingMinDist + 1) ≤ Q₀.minDist →
      ∃ Q : BinaryStabilizerCode (n + 3 ^ i),
        Q.logicalDim = 0 ∧ Even Q.minDist ∧
        min ((cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα
            (isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X)) :
            Set (Fin n → GF4)).hammingMinDist)
            ((cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hsp.isUnion_S₁) :
            Set (Fin n → GF4)).hammingMinDist + 1) ≤ Q.minDist := by
    intro e he Q₀ hd hev hdst; subst he; exact ⟨Q₀, hd, hev, hdst⟩
  exact hcast X.card hX_card Q₂ hQ₂_dim hQ₂_even hQ₂_dist

end QuantumDuadicFamilies

/-! ### Proposition `\ref{PP:2}` and Corollary `\ref{C:3}`: Good infinite quantum families -/

section InfiniteGoodFamilies

/-- **Proposition `\ref{PP:2}`**: If `p` is a prime congruent to `5` or `7` modulo `8`, then
`p ∤ 2 ^ (2 * j - 1) + 1` for every `j ≥ 1`. -/
theorem not_dvd_two_pow_odd_add_one_of_prime_mod_eight {p : ℕ} (hp : Nat.Prime p)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) (j : ℕ) (hj : 1 ≤ j) :
    ¬ (p ∣ 2 ^ (2 * j - 1) + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by rcases hmod with h | h <;> omega
  intro hdvd
  have hzero : ((2 ^ (2 * j - 1) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hpow : 2 * (2 ^ (2 * j - 1) + 1) = (2 ^ j) ^ 2 + 2 := by
    have hexp : 2 * 2 ^ (2 * j - 1) = 2 ^ (2 * j) := by
      calc 2 * 2 ^ (2 * j - 1) = 2 ^ 1 * 2 ^ (2 * j - 1) := by ring
        _ = 2 ^ (1 + (2 * j - 1)) := (pow_add 2 1 (2 * j - 1)).symm
        _ = 2 ^ (2 * j) := by congr 1; omega
    calc
      2 * (2 ^ (2 * j - 1) + 1) = 2 * 2 ^ (2 * j - 1) + 2 := by ring
      _ = 2 ^ (2 * j) + 2 := by rw [hexp]
      _ = (2 ^ j) ^ 2 + 2 := by rw [← pow_mul, mul_comm j 2]
  have hz : ((2 * (2 ^ (2 * j - 1) + 1) : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_mul, hzero, mul_zero]
  rw [hpow, Nat.cast_add, Nat.cast_pow] at hz
  have hsq_eq : ((2 ^ j : ℕ) : ZMod p) ^ 2 = -2 := eq_neg_of_add_eq_zero_left hz
  have hsq : IsSquare (-2 : ZMod p) := ⟨((2 ^ j : ℕ) : ZMod p), by rw [← sq, hsq_eq]⟩
  rw [ZMod.exists_sq_eq_neg_two_iff hp_ne2] at hsq
  omega

/-- Any positive integer `n₁` whose prime factors are all congruent to `5` or `7` modulo `8` is
coprime to `2 ^ (2 * j - 1) + 1` for every `j ≥ 1`. -/
theorem coprime_odd_pow_add_one_of_primeFactors {n₁ : ℕ} (hn₁ : 0 < n₁)
    (hpf : ∀ p ∈ n₁.primeFactors, p % 8 = 5 ∨ p % 8 = 7) (j : ℕ) (hj : 1 ≤ j) :
    Nat.Coprime n₁ (2 ^ (2 * j - 1) + 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hdvd_gcd⟩ := Nat.exists_prime_and_dvd hne
  have hp_n₁ : p ∣ n₁ := hdvd_gcd.trans (Nat.gcd_dvd_left _ _)
  have hp_pow : p ∣ 2 ^ (2 * j - 1) + 1 := hdvd_gcd.trans (Nat.gcd_dvd_right _ _)
  have hmem : p ∈ n₁.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_n₁, hn₁.ne'⟩
  exact not_dvd_two_pow_odd_add_one_of_prime_mod_eight hp (hpf p hmem) j hj hp_pow

private lemma sq_lt_five_pow_succ (m : ℕ) : m ^ 2 < 5 ^ (m + 1) := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hpow : 5 ^ (k + 1 + 1) = 5 * 5 ^ (k + 1) := by ring
    nlinarith

private lemma coprime_five_pow_odd_add_one (m j : ℕ) (hj : 1 ≤ j) :
    Nat.Coprime (5 ^ (m + 1)) (2 ^ (2 * j - 1) + 1) := by
  refine coprime_odd_pow_add_one_of_primeFactors (pow_pos (by decide) _) ?_ j hj
  intro p hp
  have hdvd : p ∣ 5 ^ (m + 1) := (Nat.mem_primeFactors.mp hp).2.1
  have hp5 : p = 5 := ((Nat.prime_five.dvd_iff_eq (Nat.prime_of_mem_primeFactors hp).ne_one).mp
    ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow hdvd)).symm
  left; simp [hp5]

private lemma exists_quantumDuadicCode_three_pow_five_pow (i m : ℕ) (a : GF4ˣ) :
    ∃ (C : LinearCode GF4 (Fin (3 ^ i * 5 ^ (m + 1))))
      (hC : IsHermitianDualContaining C),
      TauCeti.IsConstacyclicCode a C ∧
      let Q := crssStabilizerCode hC
      Q.logicalDim = 3 ^ i ∧
      5 ^ (m + 1) ≤ Q.minDist ^ 2 := by
  classical
  have hn_odd : Odd (3 ^ i * 5 ^ (m + 1)) := (by decide : Odd 3).pow.mul (by decide : Odd 5).pow
  have : NeZero (3 ^ i * 5 ^ (m + 1)) := ⟨hn_odd.pos.ne'⟩
  have hgt1 : 1 < 5 ^ (m + 1) := by
    have : 5 ^ 1 ≤ 5 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨K, _, _, _, α, hα⟩ :=
    isPrimitiveRoot_constacyclic_exists (3 ^ i * 5 ^ (m + 1)) hn_odd a
  obtain ⟨X, S₁, S₂, hsp, hX_card, hres⟩ :=
    cor_CQuantum hgt1 hn_odd a (fun j hj _ ↦ coprime_five_pow_odd_add_one m j hj)
  obtain ⟨⟨Q₁, _, hdist_eq, hdist⟩, _⟩ := hres hα
  let hS₁X := isCyclotomicUnion_union hsp.isUnion_S₁ hsp.isUnion_X
  let C := cyclicCodeOfGenPoly (3 ^ i * 5 ^ (m + 1))
    (genPolyOfSet hn_odd.pos a hα hsp.isUnion_S₁)
  let D := cyclicCodeOfGenPoly (3 ^ i * 5 ^ (m + 1))
    (genPolyOfSet hn_odd.pos a hα hS₁X)
  have hT2 := duadicCode_properties hn_odd a hsp hα
  rcases hT2 with ⟨_, ⟨hC_dim, _, hD_dim, _⟩, _, ⟨hdual, _, _⟩, _⟩
  obtain ⟨hD1_dual, _, _⟩ := hdual rfl
  change hermitianDual D = C at hD1_dual
  have hC_dual_eq : hermitianDual C = D := by rw [← hD1_dual, hermitianDual_hermitianDual]
  have hD_le_C : D ≤ C := by
    apply cyclicCodeOfGenPoly_antitone
    rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet,
      ← Finset.prod_sdiff (Finset.subset_union_left : S₁ ⊆ S₁ ∪ X)]
    exact dvd_mul_left _ _
  have hC : IsHermitianDualContaining C := by
    rw [isHermitianDualContaining_def, hC_dual_eq]; exact hD_le_C
  have hS₁_sub : S₁ ⊆ omegaSet (3 ^ i * 5 ^ (m + 1)) (orderOf a) := by
    rw [← hsp.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hC_consta : TauCeti.IsConstacyclicCode a C :=
    TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly
      (genPolyOfSet_dvd_X_pow_sub_C hn_odd.pos a hα hS₁_sub hsp.isUnion_S₁)
  have hC_dual_ne : hermitianDual C ≠ C := by
    rw [hC_dual_eq]
    intro heq
    have hdim_eq := congrArg (fun M : LinearCode GF4 (Fin (3 ^ i * 5 ^ (m + 1))) ↦
      Module.finrank GF4 M) heq
    rw [hD_dim, hC_dim] at hdim_eq
    have hX_pos := hsp.nonempty_X.card_pos
    have h3i_pos : 0 < 3 ^ i := pow_pos (by decide) i
    have hle : X.card ≤ 3 ^ i * 5 ^ (m + 1) := by
      rw [hX_card]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hQ_dim : (crssStabilizerCode hC).logicalDim = 3 ^ i := by
    rw [logicalDim_crssStabilizerCode, hC_dim, hX_card]
    have h3i_pos : 0 < 3 ^ i := pow_pos (by decide) i
    have hle : 3 ^ i ≤ 3 ^ i * 5 ^ (m + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have heven : 2 ∣ 3 ^ i * 5 ^ (m + 1) + 3 ^ i := by
      have hodd_sum : Even (3 ^ i * 5 ^ (m + 1) + 3 ^ i) :=
        hn_odd.add_odd ((by decide : Odd 3).pow)
      exact even_iff_two_dvd.mp hodd_sum
    omega
  have hQ_dist : (crssStabilizerCode hC).minDist = Q₁.minDist := by
    rw [minDist_crssStabilizerCode_of_ne hC hC_dual_ne, hC_dual_eq, ← oddLikeMinWeight_def,
      ← hdist_eq]
  exact ⟨C, hC, hC_consta, hQ_dim, hQ_dist ▸ hdist⟩

/-- **Corollary `\ref{C:3}` Part (1)**: For any `δ > 0` and `a ∈ 𝔽₄ˣ`, there exists `n₁ > δ²`
such that for every `i ≥ 1`, `a`-constacyclic duadic codes of length `3 ^ i * n₁` yield binary
stabilizer codes `[[3 ^ i * n₁, 3 ^ i, d]]₂` with `d > δ` and non-zero asymptotic rate
`3 ^ i / (3 ^ i * n₁) = 1 / n₁ > 0`. -/
theorem cor_C3_part1 (δ : ℕ) (a : GF4ˣ) :
    ∃ n₁ : ℕ, 1 < n₁ ∧ δ ^ 2 < n₁ ∧ Odd n₁ ∧
      ∀ (i : ℕ), 1 ≤ i →
        ∃ (C : LinearCode GF4 (Fin (3 ^ i * n₁))) (hC : IsHermitianDualContaining C),
          TauCeti.IsConstacyclicCode a C ∧
          let Q := crssStabilizerCode hC
          Q.logicalDim = 3 ^ i ∧
          δ < Q.minDist ∧
          (Q.logicalDim : ℚ) / ((3 ^ i * n₁ : ℕ) : ℚ) = 1 / (n₁ : ℚ) ∧
          0 < (1 : ℚ) / (n₁ : ℚ) := by
  refine ⟨5 ^ (δ + 1), ?_, sq_lt_five_pow_succ δ, (by decide : Odd 5).pow, ?_⟩
  · have : 5 ^ 1 ≤ 5 ^ (δ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro i _
    obtain ⟨C, hC, hC_consta, hQ_dim, hdist⟩ :=
      exists_quantumDuadicCode_three_pow_five_pow i δ a
    have hlt_d : δ < (crssStabilizerCode hC).minDist := by
      have hsq : δ ^ 2 < (crssStabilizerCode hC).minDist ^ 2 :=
        lt_of_lt_of_le (sq_lt_five_pow_succ δ) hdist
      nlinarith
    have hrate : ((crssStabilizerCode hC).logicalDim : ℚ) /
        ((3 ^ i * 5 ^ (δ + 1) : ℕ) : ℚ) = 1 / ((5 ^ (δ + 1) : ℕ) : ℚ) := by
      rw [hQ_dim]
      push_cast
      have h3ne : (3 : ℚ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
      have h5ne : (5 : ℚ) ^ (δ + 1) ≠ 0 := pow_ne_zero (δ + 1) (by norm_num)
      field_simp [h3ne, h5ne]
    exact ⟨C, hC, hC_consta, hQ_dim, hlt_d, hrate, by positivity⟩

/-- **Corollary `\ref{C:3}` Part (2)**: For each `i ≥ 0` and `a ∈ 𝔽₄ˣ`, there exists an infinite
strictly increasing sequence of lengths `n(m) = 3 ^ i * n₁(m)` admitting binary quantum duadic
codes `[[n(m), 3 ^ i, d]]₂` with `d ≥ √(n(m) / 3 ^ i)` (equivalently `n(m) ≤ 3 ^ i * d ^ 2`)
and unbounded minimum distance. -/
theorem cor_C3_part2 (i : ℕ) (a : GF4ˣ) :
    ∃ len : ℕ → ℕ, StrictMono len ∧
      ∀ m : ℕ, 3 ^ i ∣ len m ∧ Odd (len m) ∧
        ∃ (C : LinearCode GF4 (Fin (len m))) (hC : IsHermitianDualContaining C),
          TauCeti.IsConstacyclicCode a C ∧
          let Q := crssStabilizerCode hC
          Q.logicalDim = 3 ^ i ∧
          len m ≤ 3 ^ i * Q.minDist ^ 2 ∧
          m < Q.minDist := by
  refine ⟨fun m ↦ 3 ^ i * 5 ^ (m + 1), fun m₁ m₂ hm ↦ ?_, fun m ↦ ?_⟩
  · have hpow : 5 ^ (m₁ + 1) < 5 ^ (m₂ + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ hm)
    exact Nat.mul_lt_mul_of_pos_left hpow (pow_pos (by decide) i)
  · have hn_odd : Odd (3 ^ i * 5 ^ (m + 1)) := (by decide : Odd 3).pow.mul (by decide : Odd 5).pow
    refine ⟨dvd_mul_right _ _, hn_odd, ?_⟩
    obtain ⟨C, hC, hC_consta, hQ_dim, hdist⟩ :=
      exists_quantumDuadicCode_three_pow_five_pow i m a
    have hbound : 3 ^ i * 5 ^ (m + 1) ≤ 3 ^ i * (crssStabilizerCode hC).minDist ^ 2 :=
      Nat.mul_le_mul_left (3 ^ i) hdist
    have hgt_m : m < (crssStabilizerCode hC).minDist := by
      have hsq : m ^ 2 < (crssStabilizerCode hC).minDist ^ 2 :=
        lt_of_lt_of_le (sq_lt_five_pow_succ m) hdist
      nlinarith
    exact ⟨C, hC, hC_consta, hQ_dim, hbound, hgt_m⟩

end InfiniteGoodFamilies

end Papers.arxiv_2312_06504
