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

public import Papers.arxiv_2312_06504.ExtendedSplittings

import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples for Extended Splittings (Errata 3 and 4)

This module formalizes sharp counterexamples for two discrepancies in Sections 4.1 and 4.2 of
`arXiv:2312.06504v1`:

* **Erratum 3 (`not_isSplitting_extSplit_of_general_multiplier`)**: Theorem `\ref{T:4}` asserts
  that `gcd(n₂, 2^(2j-1)+1) = 1` implies `(S₀, S₁, S₂)` is a `μ_b`-splitting of `Ω_a(n₁ * n₂)`
  for an arbitrary multiplier `μ_b`. At `n₁ = 5`, `n₂ = 35`, `a = 1`, and `b = 2`, both
  `(T₀, T₁, T₂)` (mod `5`) and `(U₀, U₁, U₂)` (mod `35`) are `μ₂`-splittings and
  `gcd(35, 2^(2j-1)+1) = 1` for all `j ≥ 1`, yet `|U₀| = 7` and `(S₀, S₁, S₂)` fails to cover `5`.
* **Erratum 4 (`not_exists_block_divisible_by_genPoly`)**: Equation `(\ref{E:6})` in Section 4.2
  claims that every codeword `v(x) = f(x) b(x) e(x^{n₁})` decomposes into `n₂` blocks
  `f(x) a_i(x)` supported on `[i n₁, (i + 1) n₁ - 1]`. At `n₁ = 5`, `n₂ = 5`, `a = 1`, with
  `f(x) = e(x) = x^2 + ω x + 1` (the length-`5` odd-like duadic cyclic generator polynomial) and
  `b(x) = x^4`, the `[0, 4]` block of `v(x)` is `x^4`, which is not divisible by `f(x)`.

## Main declarations

* `Papers.arxiv_2312_06504.not_isSplitting_extSplit_of_general_multiplier`
* `Papers.arxiv_2312_06504.not_exists_block_divisible_by_genPoly`

## Source correspondence

* Section 4.1, `Theorem \ref{T:4}` (`README.md#formalization-notes`, Erratum 3).
* Section 4.2, Eq. `(\ref{E:6})` (`README.md#formalization-notes`, Erratum 4).
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Erratum 3: General multiplier counterexample for Theorem `\ref{T:4}` -/

section Erratum3GeneralMultiplier

private def orbit4Ext (m b : ℕ) (s : ZMod m) : Finset (ZMod m) :=
  (Finset.range b).image (fun k ↦ s * (4 : ZMod m) ^ k)

private lemma cyclotomicCoset4_eq_orbit4Ext {m : ℕ} [NeZero m] {b : ℕ} (hb : 0 < b)
    (s : ZMod m) (hfix : s * (4 : ZMod m) ^ b = s) :
    cyclotomicCoset4 m s = orbit4Ext m b s := by
  have hpow_mul : ∀ q : ℕ, s * (4 : ZMod m) ^ (b * q) = s := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, hfix]
  refine Finset.Subset.antisymm ?_ ?_
  · intro x hx
    rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hx
    rcases hx with ⟨k, rfl⟩
    rw [orbit4Ext, Finset.mem_image]
    refine ⟨k % b, Finset.mem_range.mpr (Nat.mod_lt k hb), ?_⟩
    simp only [Nat.cast_ofNat]
    conv_rhs => rw [← Nat.div_add_mod k b]
    rw [pow_add, ← mul_assoc, hpow_mul]
  · intro x hx
    rw [orbit4Ext, Finset.mem_image] at hx
    rcases hx with ⟨k, _, rfl⟩
    rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
    exact ⟨k, by simp⟩

private lemma isCyclotomicUnion_coset4_ext {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s : ZMod (orderOf a * n)) :
    IsCyclotomicUnion (orderOf a * n) (cyclotomicCoset4 (orderOf a * n) s) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  intro x hx
  have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hx
  rw [cyclotomicCoset4_def, cyclotomicCoset4_def, heq]

private lemma image_two_coset4_pair {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s s' : ZMod (orderOf a * n)) (k : ℕ)
    (hk : (2 : ZMod (orderOf a * n)) * s = s' * (4 : ZMod (orderOf a * n)) ^ k) :
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) 2) =
        cyclotomicCoset4 (orderOf a * n) s' ∧
      (cyclotomicCoset4 (orderOf a * n) s').image (multiplier (orderOf a * n) 2) =
        cyclotomicCoset4 (orderOf a * n) s := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have h1 : (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) 2) =
      cyclotomicCoset4 (orderOf a * n) s' := by
    rw [image_two_cyclotomicCoset4 hn a s, cyclotomicCoset4_def, cyclotomicCoset4_def]
    exact ZMod.cyclotomicCoset_eq_of_mem hcop4 (ZMod.mem_cyclotomicCoset.mpr ⟨k, hk⟩)
  refine ⟨h1, ?_⟩
  rw [← h1, Finset.image_image]
  have hfour : (multiplier (orderOf a * n) 2 ∘ multiplier (orderOf a * n) 2) =
      fun x ↦ x * (4 : ZMod (orderOf a * n)) ^ 1 := by
    ext x; rw [Function.comp_apply, multiplier_apply, multiplier_apply]; push_cast; ring
  rw [hfour]
  ext y
  simp only [Finset.mem_image, cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j + 1, by rw [pow_succ]; ring⟩
  · rintro ⟨j, rfl⟩
    have hord_pos : 0 < orderOf (4 : ZMod (orderOf a * n)) :=
      orderOf_pos_iff.mpr ((ZMod.isUnit_iff_coprime 4 (orderOf a * n)).mpr hcop4).isOfFinOrder
    refine ⟨s * (4 : ZMod (orderOf a * n)) ^ (j + (orderOf (4 : ZMod (orderOf a * n)) - 1)),
      ⟨_, rfl⟩, ?_⟩
    calc s * (4 : ZMod (orderOf a * n)) ^ (j + (orderOf (4 : ZMod (orderOf a * n)) - 1)) *
          (4 : ZMod (orderOf a * n)) ^ 1
        = s * ((4 : ZMod (orderOf a * n)) ^ j *
            ((4 : ZMod (orderOf a * n)) ^ (orderOf (4 : ZMod (orderOf a * n)) - 1) *
              (4 : ZMod (orderOf a * n)) ^ 1)) := by rw [pow_add]; ring
      _ = s * ((4 : ZMod (orderOf a * n)) ^ j *
            (4 : ZMod (orderOf a * n)) ^ orderOf (4 : ZMod (orderOf a * n))) := by
          rw [← pow_add, Nat.sub_add_cancel hord_pos]
      _ = s * (4 : ZMod (orderOf a * n)) ^ j := by rw [pow_orderOf_eq_one, mul_one]

private lemma fix_two_coset4 {n : ℕ} (hn : Odd n) (a : GF4ˣ) (s : ZMod (orderOf a * n)) (k : ℕ)
    (hk : (2 : ZMod (orderOf a * n)) * s = s * (4 : ZMod (orderOf a * n)) ^ k) :
    ∀ x ∈ cyclotomicCoset4 (orderOf a * n) s,
      (cyclotomicCoset4 (orderOf a * n) x).image (multiplier (orderOf a * n) 2) =
        cyclotomicCoset4 (orderOf a * n) x := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  intro x hx
  have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hx
  rw [cyclotomicCoset4_def, heq, ← cyclotomicCoset4_def]
  exact (image_two_coset4_pair hn a s s k hk).1

private lemma coprime_35_two_pow_odd_add_one (j : ℕ) (hj : 1 ≤ j) :
    Nat.Coprime 35 (2 ^ (2 * j - 1) + 1) := by
  have h5 : ∀ m : ℕ, 1 ≤ m → (2 ^ (2 * m - 1)) % 5 = 2 ∨ (2 ^ (2 * m - 1)) % 5 = 3 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · left; decide
      · obtain hk2 | hk3 := ih hk
        · right
          rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
          omega
        · left
          rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
          omega
  have h7 : ∀ m : ℕ, 1 ≤ m → (2 ^ (2 * m - 1)) % 7 = 2 ∨ (2 ^ (2 * m - 1)) % 7 = 1 ∨
      (2 ^ (2 * m - 1)) % 7 = 4 := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · left; decide
      · rcases ih hk with hk2 | hk1 | hk4
        · right; left
          rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
          omega
        · right; right
          rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
          omega
        · left
          rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add]
          omega
  have h5j := h5 j hj
  have h7j := h7 j hj
  have hndvd5 : ¬ 5 ∣ 2 ^ (2 * j - 1) + 1 := by omega
  have hndvd7 : ¬ 7 ∣ 2 ^ (2 * j - 1) + 1 := by omega
  rw [show (35 : ℕ) = 5 * 7 by decide]
  exact Nat.Coprime.mul_left
    (Nat.prime_five.coprime_iff_not_dvd.mpr hndvd5)
    (Nat.prime_seven.coprime_iff_not_dvd.mpr hndvd7)

/-- **Erratum 3 (`README.md#formalization-notes`)**: For `n₁ = 5`, `n₂ = 35`, `a = 1`, and
multiplier `b = 2`,
both `(T₀, T₁, T₂)` (modulo `5`) and `(U₀, U₁, U₂)` (modulo `35`) are splittings given by `μ₂`,
and `gcd(35, 2^(2j-1)+1) = 1` holds for all `j ≥ 1`, yet `|U₀| = 7` and the extended triple
`(S₀, S₁, S₂)` fails to be a splitting of `Ω_1(175)`. -/
theorem not_isSplitting_extSplit_of_general_multiplier :
    let m₁ := orderOf (1 : GF4ˣ) * 5
    let m₂ := orderOf (1 : GF4ˣ) * 35
    let T₀ : Finset (ZMod m₁) := cyclotomicCoset4 m₁ 0
    let T₁ : Finset (ZMod m₁) := cyclotomicCoset4 m₁ 1
    let T₂ : Finset (ZMod m₁) := cyclotomicCoset4 m₁ 2
    let U₀ : Finset (ZMod m₂) :=
      cyclotomicCoset4 m₂ 0 ∪ cyclotomicCoset4 m₂ 5 ∪ cyclotomicCoset4 m₂ 15
    let U₁ : Finset (ZMod m₂) :=
      cyclotomicCoset4 m₂ 1 ∪ cyclotomicCoset4 m₂ 3 ∪ cyclotomicCoset4 m₂ 7
    let U₂ : Finset (ZMod m₂) :=
      cyclotomicCoset4 m₂ 2 ∪ cyclotomicCoset4 m₂ 6 ∪ cyclotomicCoset4 m₂ 14
    IsSplitting 5 1 T₀ T₁ T₂ 2 ∧
    IsSplitting 35 1 U₀ U₁ U₂ 2 ∧
    U₀.card = 7 ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ orderOf (4 : ZMod m₂) →
      Nat.Coprime 35 (2 ^ (2 * j - 1) + 1)) ∧
    ¬ IsSplitting (5 * 35) 1
        (extSplitX 5 35 1 T₀) (extSplitSet 5 35 1 T₁ U₁) (extSplitSet 5 35 1 T₂ U₂) 2 := by
  intro m₁ m₂ T₀ T₁ T₂ U₀ U₁ U₂
  have hn5 : Odd 5 := ⟨2, rfl⟩
  have hn35 : Odd 35 := ⟨17, rfl⟩
  have hm₁_ne : NeZero m₁ := neZero_orderOf_mul hn5.pos 1
  have hm₂_ne : NeZero m₂ := neZero_orderOf_mul hn35.pos 1
  have h5_aux : ∀ {t : ℕ}, t = 1 →
      cyclotomicCoset4 (t * 5) 0 = orbit4Ext (t * 5) 1 0 ∧
      cyclotomicCoset4 (t * 5) 1 = orbit4Ext (t * 5) 2 1 ∧
      cyclotomicCoset4 (t * 5) 2 = orbit4Ext (t * 5) 2 2 := by
    intro t ht; subst ht
    exact ⟨cyclotomicCoset4_eq_orbit4Ext (b := 1) (by decide) 0 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 2) (by decide) 1 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 2) (by decide) 2 (by decide)⟩
  obtain ⟨hT0_eq, hT1_eq, hT2_eq⟩ := h5_aux (@orderOf_one GF4ˣ _)
  have h5_sub : ∀ {t : ℕ}, t = 1 →
      let o0 := orbit4Ext (t * 5) 1 0
      let o1 := orbit4Ext (t * 5) 2 1
      let o2 := orbit4Ext (t * 5) 2 2
      Int.gcd 2 (t * 5) = 1 ∧ (o0 ∪ o1 ∪ o2).card = 5 ∧
      Disjoint o0 o1 ∧ Disjoint o0 o2 ∧ Disjoint o1 o2 ∧
      (2 : ZMod (t * 5)) * 1 = 2 * (4 : ZMod (t * 5)) ^ 0 ∧
      (2 : ZMod (t * 5)) * 0 = 0 * (4 : ZMod (t * 5)) ^ 0 := by
    intro t ht; subst ht; exact ⟨by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩
  obtain ⟨h5_cop, h5_card, h5_d01, h5_d02, h5_d12, h5_m12, h5_m0⟩ := h5_sub (@orderOf_one GF4ˣ _)
  simp only [← hT0_eq, ← hT1_eq, ← hT2_eq] at h5_card h5_d01 h5_d02 h5_d12
  have h5_uni : T₀ ∪ T₁ ∪ T₂ = omegaSet 5 (orderOf (1 : GF4ˣ)) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro s _
      rw [mem_omegaSet_iff hn5.pos 1]
      exact (congrArg (fun t ↦ s.val % t) (@orderOf_one GF4ˣ _)).trans
        ((Nat.mod_one _).trans ((Nat.mod_one 1).symm.trans
          (congrArg (fun t ↦ 1 % t) (@orderOf_one GF4ˣ _)).symm))
    · rw [card_omegaSet hn5.pos 1, h5_card]
  have hp5 := image_two_coset4_pair hn5 1 1 2 0 h5_m12
  have hsp5 : IsSplitting 5 1 T₀ T₁ T₂ 2 :=
    { coprime_mul := h5_cop
      isUnion_X := isCyclotomicUnion_coset4_ext hn5 1 0
      isUnion_S₁ := isCyclotomicUnion_coset4_ext hn5 1 1
      isUnion_S₂ := isCyclotomicUnion_coset4_ext hn5 1 2
      union_eq := h5_uni
      nonempty_X := ZMod.cyclotomicCoset_nonempty _ _ _
      nonempty_S₁ := ZMod.cyclotomicCoset_nonempty _ _ _
      nonempty_S₂ := ZMod.cyclotomicCoset_nonempty _ _ _
      disjoint_XS₁ := h5_d01
      disjoint_XS₂ := h5_d02
      disjoint_S₁S₂ := h5_d12
      map_S₁ := hp5.1
      map_S₂ := hp5.2
      fix_coset := fix_two_coset4 hn5 1 0 0 h5_m0 }
  have h35_aux : ∀ {t : ℕ}, t = 1 →
      cyclotomicCoset4 (t * 35) 0 ∪ cyclotomicCoset4 (t * 35) 5 ∪
          cyclotomicCoset4 (t * 35) 15 =
        orbit4Ext (t * 35) 1 0 ∪ orbit4Ext (t * 35) 3 5 ∪ orbit4Ext (t * 35) 3 15 ∧
      cyclotomicCoset4 (t * 35) 1 ∪ cyclotomicCoset4 (t * 35) 3 ∪
          cyclotomicCoset4 (t * 35) 7 =
        orbit4Ext (t * 35) 6 1 ∪ orbit4Ext (t * 35) 6 3 ∪ orbit4Ext (t * 35) 2 7 ∧
      cyclotomicCoset4 (t * 35) 2 ∪ cyclotomicCoset4 (t * 35) 6 ∪
          cyclotomicCoset4 (t * 35) 14 =
        orbit4Ext (t * 35) 6 2 ∪ orbit4Ext (t * 35) 6 6 ∪ orbit4Ext (t * 35) 2 14 := by
    intro t ht; subst ht
    rw [cyclotomicCoset4_eq_orbit4Ext (b := 1) (by decide) 0 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 3) (by decide) 5 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 3) (by decide) 15 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 6) (by decide) 1 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 6) (by decide) 3 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 2) (by decide) 7 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 6) (by decide) 2 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 6) (by decide) 6 (by decide),
      cyclotomicCoset4_eq_orbit4Ext (b := 2) (by decide) 14 (by decide)]
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hU0_eq, hU1_eq, hU2_eq⟩ := h35_aux (@orderOf_one GF4ˣ _)
  have h35_sub : ∀ {t : ℕ}, t = 1 →
      let o0 := orbit4Ext (t * 35) 1 0 ∪ orbit4Ext (t * 35) 3 5 ∪ orbit4Ext (t * 35) 3 15
      let o1 := orbit4Ext (t * 35) 6 1 ∪ orbit4Ext (t * 35) 6 3 ∪ orbit4Ext (t * 35) 2 7
      let o2 := orbit4Ext (t * 35) 6 2 ∪ orbit4Ext (t * 35) 6 6 ∪ orbit4Ext (t * 35) 2 14
      Int.gcd 2 (t * 35) = 1 ∧ o0.card = 7 ∧ (o0 ∪ o1 ∪ o2).card = 35 ∧
      Disjoint o0 o1 ∧ Disjoint o0 o2 ∧ Disjoint o1 o2 ∧
      (2 : ZMod (t * 35)) * 1 = 2 * (4 : ZMod (t * 35)) ^ 0 ∧
      (2 : ZMod (t * 35)) * 3 = 6 * (4 : ZMod (t * 35)) ^ 0 ∧
      (2 : ZMod (t * 35)) * 7 = 14 * (4 : ZMod (t * 35)) ^ 0 ∧
      (2 : ZMod (t * 35)) * 0 = 0 * (4 : ZMod (t * 35)) ^ 0 ∧
      (2 : ZMod (t * 35)) * 5 = 5 * (4 : ZMod (t * 35)) ^ 2 ∧
      (2 : ZMod (t * 35)) * 15 = 15 * (4 : ZMod (t * 35)) ^ 2 := by
    intro t ht; subst ht
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨h35_cop, hU0_card, h35_card, h35_d01, h35_d02, h35_d12, hk1, hk3, hk7,
    hk0, hk5, hk15⟩ := h35_sub (@orderOf_one GF4ˣ _)
  simp only [← hU0_eq, ← hU1_eq, ← hU2_eq] at hU0_card h35_card h35_d01 h35_d02 h35_d12
  have h35_uni : U₀ ∪ U₁ ∪ U₂ = omegaSet 35 (orderOf (1 : GF4ˣ)) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro s _
      rw [mem_omegaSet_iff hn35.pos 1]
      exact (congrArg (fun t ↦ s.val % t) (@orderOf_one GF4ˣ _)).trans
        ((Nat.mod_one _).trans ((Nat.mod_one 1).symm.trans
          (congrArg (fun t ↦ 1 % t) (@orderOf_one GF4ˣ _)).symm))
    · rw [card_omegaSet hn35.pos 1, h35_card]
  have hp1 := image_two_coset4_pair hn35 1 1 2 0 hk1
  have hp3 := image_two_coset4_pair hn35 1 3 6 0 hk3
  have hp7 := image_two_coset4_pair hn35 1 7 14 0 hk7
  have hsp35 : IsSplitting 35 1 U₀ U₁ U₂ 2 :=
    { coprime_mul := h35_cop
      isUnion_X := isCyclotomicUnion_union (isCyclotomicUnion_union
        (isCyclotomicUnion_coset4_ext hn35 1 0) (isCyclotomicUnion_coset4_ext hn35 1 5))
        (isCyclotomicUnion_coset4_ext hn35 1 15)
      isUnion_S₁ := isCyclotomicUnion_union (isCyclotomicUnion_union
        (isCyclotomicUnion_coset4_ext hn35 1 1) (isCyclotomicUnion_coset4_ext hn35 1 3))
        (isCyclotomicUnion_coset4_ext hn35 1 7)
      isUnion_S₂ := isCyclotomicUnion_union (isCyclotomicUnion_union
        (isCyclotomicUnion_coset4_ext hn35 1 2) (isCyclotomicUnion_coset4_ext hn35 1 6))
        (isCyclotomicUnion_coset4_ext hn35 1 14)
      union_eq := h35_uni
      nonempty_X := ((ZMod.cyclotomicCoset_nonempty _ _ _).mono Finset.subset_union_left).mono
        Finset.subset_union_left
      nonempty_S₁ := (ZMod.cyclotomicCoset_nonempty _ _ _).mono Finset.subset_union_right
      nonempty_S₂ := (ZMod.cyclotomicCoset_nonempty _ _ _).mono Finset.subset_union_right
      disjoint_XS₁ := h35_d01
      disjoint_XS₂ := h35_d02
      disjoint_S₁S₂ := h35_d12
      map_S₁ := by
        dsimp only [U₁, U₂]
        rw [Finset.image_union, Finset.image_union, hp1.1, hp3.1, hp7.1]
      map_S₂ := by
        dsimp only [U₁, U₂]
        rw [Finset.image_union, Finset.image_union, hp1.2, hp3.2, hp7.2]
      fix_coset := by
        intro s hs
        rcases Finset.mem_union.mp hs with hs05 | hs15
        · rcases Finset.mem_union.mp hs05 with hs0 | hs5
          · exact fix_two_coset4 hn35 1 0 0 hk0 s hs0
          · exact fix_two_coset4 hn35 1 5 2 hk5 s hs5
        · exact fix_two_coset4 hn35 1 15 2 hk15 s hs15 }
  refine ⟨hsp5, hsp35, hU0_card, fun j hj _ ↦ coprime_35_two_pow_odd_add_one j hj, ?_⟩
  intro hS
  have h5_mem : (5 : ZMod (orderOf (1 : GF4ˣ) * (5 * 35))) ∈
      omegaSet (5 * 35) (orderOf (1 : GF4ˣ)) := by
    rw [mem_omegaSet_iff (by decide : 0 < 5 * 35) 1]
    exact (congrArg (fun t ↦ (5 : ZMod _).val % t) (@orderOf_one GF4ˣ _)).trans
      ((Nat.mod_one _).trans ((Nat.mod_one 1).symm.trans
        (congrArg (fun t ↦ 1 % t) (@orderOf_one GF4ˣ _)).symm))
  rw [← hS.union_eq, Finset.mem_union, Finset.mem_union] at h5_mem
  have hcast5 : ZMod.castHom (dvd_mul_mid 5 35 1) (ZMod m₂)
      (5 : ZMod (orderOf (1 : GF4ˣ) * (5 * 35))) = (5 : ZMod m₂) := map_ofNat _ 5
  have h5_ne0 : (5 : ZMod m₂) ≠ 0 := by
    have hsub : ∀ {t : ℕ}, t = 1 → (5 : ZMod (t * 35)) ≠ 0 := fun ht ↦ by subst ht; decide
    exact hsub (@orderOf_one GF4ˣ _)
  have h5_in_U₀ : (5 : ZMod m₂) ∈ U₀ := by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [cyclotomicCoset4_def]
    exact ZMod.self_mem_cyclotomicCoset _ _ _
  have hT₀_sub : T₀ ⊆ omegaSet 5 (orderOf (1 : GF4ˣ)) := by
    rw [← hsp5.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hT₁_sub : T₁ ⊆ omegaSet 5 (orderOf (1 : GF4ˣ)) := by
    rw [← hsp5.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hT₂_sub : T₂ ⊆ omegaSet 5 (orderOf (1 : GF4ˣ)) := by
    rw [← hsp5.union_eq]; exact Finset.subset_union_right
  have hcT : ∀ {A : Finset (ZMod m₁)}, A ⊆ omegaSet 5 (orderOf (1 : GF4ˣ)) →
      (5 : ZMod (orderOf (1 : GF4ˣ) * (5 * 35))) ∉ extLiftT 5 35 1 A := by
    intro A hA hmem
    have hcast := castHom_mem_extLiftT hn5.pos 1 hA hmem
    rw [hcast5, extBaseU0_def] at hcast
    have hc11 : extShiftCoeff 1 35 = 1 := by simp [extShiftCoeff_def]
    have hmul : extShiftCoeff 1 35 * 35 = m₂ := by
      dsimp only [m₂]; rw [orderOf_one, one_mul, hc11, one_mul]
    rw [hmul, ZMod.natCast_self] at hcast
    exact h5_ne0 hcast
  rcases h5_mem with (h0 | h1) | h2
  · exact hcT hT₀_sub h0
  · rcases Finset.mem_union.mp h1 with h1T | h1U
    · exact hcT hT₁_sub h1T
    · rw [mem_extLiftU_iff hn5.pos hn35.pos, hcast5] at h1U
      exact Finset.disjoint_left.mp hsp35.disjoint_XS₁ h5_in_U₀ h1U
  · rcases Finset.mem_union.mp h2 with h2T | h2U
    · exact hcT hT₂_sub h2T
    · rw [mem_extLiftU_iff hn5.pos hn35.pos, hcast5] at h2U
      exact Finset.disjoint_left.mp hsp35.disjoint_XS₂ h5_in_U₀ h2U

end Erratum3GeneralMultiplier

/-! ### Erratum 4: Counterexample to block divisibility Eq. `(\ref{E:6})` -/

section Erratum4BlockDecomposition

private noncomputable def erratum4Gen : GF4[X] :=
  X ^ 2 + C omega * X + 1

private noncomputable def erratum4Other : GF4[X] :=
  X ^ 2 + C (omega ^ 2) * X + 1

private lemma erratum4Gen_dvd_X_pow_five_sub_one :
    erratum4Gen ∣ X ^ 5 - C (1 : GF4) := by
  have hw_sum : omega ^ 2 + omega = 1 := by
    calc omega ^ 2 + omega = (omega + 1) + omega := by rw [omega_sq]
      _ = (omega + omega) + 1 := by ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hc3 : (C omega + C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_add, add_comm omega _, hw_sum, map_one]
  have h2p : (2 : GF4[X]) = 0 := CharTwo.two_eq_zero
  have hc2 : (2 + C omega * C (omega ^ 2) : GF4[X]) = 1 := by
    rw [← map_mul, show omega * omega ^ 2 = omega ^ 3 by ring, omega_pow_three, map_one,
      h2p, zero_add]
  refine ⟨(X - 1) * erratum4Other, ?_⟩
  have hprod : erratum4Gen * erratum4Other = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    calc erratum4Gen * erratum4Other
        = X ^ 4 + (C omega + C (omega ^ 2)) * X ^ 3 + (2 + C omega * C (omega ^ 2)) * X ^ 2 +
            (C omega + C (omega ^ 2)) * X + 1 := by
          dsimp only [erratum4Gen, erratum4Other]; ring
      _ = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by rw [hc3, hc2, one_mul, one_mul, one_mul]
  calc (X ^ 5 - C (1 : GF4) : GF4[X])
      = (X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by rw [map_one]; ring
    _ = erratum4Gen * ((X - 1) * erratum4Other) := by rw [← hprod]; ring

/-- **Erratum 4 (`README.md#formalization-notes`)**: At `n₁ = 5`, `n₂ = 5`, `a = 1`, let
`f = e = x² + ω x + 1`
(the generator polynomial of a length-`5` odd-like duadic cyclic code over `𝔽₄`, since
`f ∣ x⁵ - 1`) and `b = x⁴`. The codeword `v = b * f * e(x⁵)` has `natDegree = 16 < 25` and is
divisible by `g = f * e(x⁵) ∣ x²⁵ - 1`, yet its `[0, 4]` coefficient block is `x⁴`, which is not
divisible by `f`; hence no polynomials `a_i ∈ 𝔽₄[x]` (`0 ≤ i < 5`) satisfy `v = ∑ i, f * a_i`
with each `f * a_i` supported in `[5i, 5i + 4]` (disproving Eq. `(\ref{E:6})`). -/
theorem not_exists_block_divisible_by_genPoly :
    let f : GF4[X] := X ^ 2 + C omega * X + 1
    let g : GF4[X] := f * f.comp (X ^ 5)
    let v : GF4[X] := X ^ 4 * g
    f ∣ X ^ 5 - C (1 : GF4) ∧
    g ∣ X ^ 25 - C (1 : GF4) ∧
    v.natDegree < 25 ∧
    ¬ ∃ a : Fin 5 → GF4[X],
      v = ∑ i : Fin 5, f * a i ∧
      ∀ (i : Fin 5) (k : ℕ), (f * a i).coeff k ≠ 0 →
        i.1 * 5 ≤ k ∧ k < (i.1 + 1) * 5 := by
  intro f g v
  have hf_dvd : f ∣ X ^ 5 - C (1 : GF4) := erratum4Gen_dvd_X_pow_five_sub_one
  have he_dvd : f.comp (X ^ 5) ∣ X ^ 25 - C (1 : GF4) := by
    obtain ⟨q, hq⟩ := hf_dvd
    refine ⟨q.comp (X ^ 5), ?_⟩
    have hcomp := congrArg (fun p : GF4[X] ↦ p.comp (X ^ 5)) hq
    rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
      Polynomial.mul_comp] at hcomp
    rwa [show (X ^ 5 : GF4[X]) ^ 5 = X ^ 25 by ring] at hcomp
  have hf_dvd_25 : f ∣ X ^ 25 - C (1 : GF4) := by
    have h5 : (X ^ 5 - C (1 : GF4) : GF4[X]) ∣ X ^ 25 - C (1 : GF4) := by
      rw [map_one]
      refine ⟨X ^ 20 + X ^ 15 + X ^ 10 + X ^ 5 + 1, by ring⟩
    exact dvd_trans hf_dvd h5
  have hf_cop : IsCoprime f (f.comp (X ^ 5)) := by
    have hx5_mod : f ∣ X ^ 5 - 1 := by simpa only [map_one] using hf_dvd
    have heval1 : f.eval 1 = omega := by
      dsimp only [f]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, one_pow, mul_one, Polynomial.eval_one]
      calc (1 : GF4) + omega + 1 = (1 + 1 : GF4) + omega := by ring
        _ = omega := by rw [CharTwo.add_self_eq_zero 1, zero_add]
    have hcong : f.comp (X ^ 5) - C (f.eval 1) =
        (X ^ 5 - 1) * (X ^ 5 + C (1 + omega)) := by
      rw [heval1]
      calc f.comp (X ^ 5) - C omega
          = X ^ 10 + C omega * X ^ 5 + 1 - C omega := by
            dsimp only [f]
            simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
              Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp]
            ring
        _ = X ^ 10 + C omega * X ^ 5 - C omega - 1 + (1 + 1) := by ring
        _ = (X ^ 5 - 1) * (X ^ 5 + C (1 + omega)) := by
            rw [CharTwo.add_self_eq_zero (1 : GF4[X]), add_zero, map_add, map_one]
            ring
    have hdvd_diff : f ∣ f.comp (X ^ 5) - C omega := by
      rw [← heval1, hcong]
      exact dvd_mul_of_dvd_left hx5_mod _
    obtain ⟨q, hq⟩ := hdvd_diff
    refine ⟨C (omega ^ 2) * q, C (omega ^ 2), ?_⟩
    have hmul : C (omega ^ 2) * C omega = (1 : GF4[X]) := by
      rw [← map_mul, show omega ^ 2 * omega = omega ^ 3 by ring, omega_pow_three, map_one]
    calc (C (omega ^ 2) * q) * f + C (omega ^ 2) * f.comp (X ^ 5)
        = C (omega ^ 2) * (f * q + f.comp (X ^ 5)) := by ring
      _ = C (omega ^ 2) * ((f.comp (X ^ 5) - C omega) + f.comp (X ^ 5)) := by rw [← hq]
      _ = C (omega ^ 2) * ((f.comp (X ^ 5) + f.comp (X ^ 5)) + (-C omega)) := by ring
      _ = C (omega ^ 2) * C omega := by
          rw [CharTwo.add_self_eq_zero (f.comp (X ^ 5)), zero_add, CharTwo.neg_eq]
      _ = 1 := hmul
  have hg_dvd : g ∣ X ^ 25 - C (1 : GF4) := hf_cop.mul_dvd hf_dvd_25 he_dvd
  have hdeg_f : f.natDegree = 2 := by
    dsimp only [f]
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · rw [Polynomial.natDegree_X_pow]
      have h1 : (C omega * X + 1 : GF4[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans
          (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      omega
  have hdeg_e : (f.comp (X ^ 5)).natDegree = 10 := by
    rw [Polynomial.natDegree_comp, hdeg_f, Polynomial.natDegree_X_pow]
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_f
  have he_ne : f.comp (X ^ 5) ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_e
  have hdeg_g : g.natDegree = 12 := by
    dsimp only [g]; rw [Polynomial.natDegree_mul hf_ne he_ne, hdeg_f, hdeg_e]
  have hg_ne : g ≠ 0 := mul_ne_zero hf_ne he_ne
  have hdeg_v : v.natDegree < 25 := by
    dsimp only [v]
    rw [Polynomial.natDegree_mul (pow_ne_zero 4 X_ne_zero) hg_ne,
      Polynomial.natDegree_X_pow, hdeg_g]
    omega
  refine ⟨hf_dvd, hg_dvd, hdeg_v, ?_⟩
  rintro ⟨a, hv_sum, ha_supp⟩
  have hblock0 : f * a 0 = X ^ 4 := by
    ext k
    by_cases hk : k < 5
    · have hk0 : (∑ i ∈ Finset.univ.erase (0 : Fin 5), (f * a i).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        by_contra hnz
        have hbounds := ha_supp i k hnz
        have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
        nlinarith
      have hcoeff_v : v.coeff k = (f * a 0).coeff k := by
        have hsum_coeff : v.coeff k = ∑ i : Fin 5, (f * a i).coeff k := by
          rw [hv_sum]
          simpa only [Polynomial.lcoeff_apply] using
            map_sum (Polynomial.lcoeff GF4 k) (fun i : Fin 5 ↦ f * a i) Finset.univ
        rw [hsum_coeff, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5)), hk0, add_zero]
      rw [← hcoeff_v]
      have hv_exp : v = X ^ 4 * (X ^ 2 + C omega * X + 1) +
          X ^ 5 * (X ^ 4 * f * (C omega + X ^ 5)) := by
        have hf_comp : f.comp (X ^ 5) = 1 + X ^ 5 * (C omega + X ^ 5) := by
          dsimp only [f]
          simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
            Polynomial.C_comp, Polynomial.X_comp, Polynomial.one_comp]
          ring
        dsimp only [v, g]
        rw [hf_comp]
        dsimp only [f]
        ring
      rw [hv_exp, Polynomial.coeff_add]
      have hhi : (X ^ 5 * (X ^ 4 * f * (C omega + X ^ 5))).coeff k = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [show ¬ 5 ≤ k by omega]
      rw [hhi, add_zero]
      have hlo : (X ^ 4 * (X ^ 2 + C omega * X + 1) : GF4[X]).coeff k =
          (X ^ 6 + C omega * X ^ 5 + X ^ 4 : GF4[X]).coeff k :=
        congrArg (fun p : GF4[X] ↦ p.coeff k) (by ring)
      rw [hlo, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow]
      have hk5 : k ≠ 5 := by omega
      have hk6 : k ≠ 6 := by omega
      simp [hk5, hk6]
    · have ha0_zero : (f * a 0).coeff k = 0 := by
        by_contra hnz
        have := ha_supp 0 k hnz
        omega
      have hx4_zero : (X ^ 4 : GF4[X]).coeff k = 0 := by
        rw [Polynomial.coeff_X_pow]
        split_ifs with h
        · omega
        · rfl
      rw [ha0_zero, hx4_zero]
  have hdvd_x4 : f ∣ X ^ 4 := ⟨a 0, hblock0.symm⟩
  have h1_not_dvd : ¬ (f ∣ 1) := fun h ↦ by
    have := Polynomial.natDegree_le_of_dvd h one_ne_zero
    rw [hdeg_f, Polynomial.natDegree_one] at this
    omega
  have hf_cop_X : IsCoprime f X := ⟨1, -(X + C omega), by dsimp only [f]; ring⟩
  exact h1_not_dvd ((hf_cop_X.pow_right (n := 4)).dvd_of_dvd_mul_right (by simpa using hdvd_x4))

end Erratum4BlockDecomposition

end Papers.arxiv_2312_06504
