/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2308_03981.Defs
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Affine Group Subgroups and Radical Extension Galois Theory for `arxiv-2308.03981`

This module formalizes Sections 4.1–4.2 of Masao Okazaki and Kaoru Sano,
*Northcott numbers for generalized weighted Weil heights* (`arXiv:2308.03981`,
DOI `10.4064/aa230919-9-7`): the subgroup classification of the one-dimensional modular affine
group `TauCeti.AffineGroup (ZMod d) = Multiplicative (ZMod d) ⋊ (ZMod d)ˣ` for a prime `d`,
the Galois theory of prime-degree pure radical extensions `M = K(α)` with Galois closure
`M̃ = K(α, ζ_d)`, and the subfield containment criterion (Proposition `\label{Sanosan}`).

## Main declarations

* `affineModMk`, `affineModMk_mul`, `affineModMk_pow_sum`, `affineModMk_pow_eq_inv`,
  `card_affineGroup_zmod_prime`, `card_affineTranslationSubgroup_zmod`,
  `card_stabilizer_affineGroup_zmod`: coordinate constructor, multiplication and power laws, and
  subgroup cardinalities in `TauCeti.AffineGroup (ZMod d)`.
* `unique_subgroup_card_eq_prime`, `subgroup_card_eq_sub_one_iff`,
  `card_subgroups_order_sub_one_two_eq_one`, `card_subgroups_order_sub_one_two_ne_two`,
  `card_zpowers_affineModMk_of_generator`, `zpowers_affineModMk_injective`,
  `card_subgroups_order_sub_one_eq_prime`, `affineTranslationSubgroup_le_of_dvd_card`,
  `exists_subgroup_card_sub_one_ge_of_not_dvd_card`: Lemma `\label{Sanosan2}`(1)–(4), together
  with the `d = 2` counterexample and repaired odd-prime statement for part (2).
* `minpoly_eq_X_pow_sub_C_iff_finrank_eq`, `ne_zero_of_minpoly_eq_X_pow_sub_C`,
  `isSplittingField_adjoin_pair`, `isGalois_adjoin_pair`, `adjoin_pair_le_of_normal`,
  `finrank_adjoin_zeta_adjoin_pair`, `finrank_adjoin_pair`, `galEquivAffineGroup`,
  `galEquivAffineGroup_apply_alpha`, `galEquivAffineGroup_apply_zeta`: Galois closure `K(α, ζ)`
  of a prime-degree radical extension, equation `\eqref{d}`, and the explicit affine Galois
  isomorphism `TauCeti.AffineGroup (ZMod d) ≃* (K(α, ζ) ≃ₐ[K] K(α, ζ))`.
* `unique_intermediateField_finrank_sub_one`, `intermediateField_finrank_eq_prime_iff`,
  `le_adjoin_zeta_of_not_dvd_finrank`, `exists_adjoin_zeta_pow_mul_le_of_dvd_finrank`:
  Lemma `\label{Sanosan3}`(1)–(4) for all primes `d` (including `d = 2`).
* `dvd_finrank_adjoin_of_lt`, `dvd_finrank_inf_adjoin_of_lt`, `exists_zeta_pow_mul_adjoin_le`:
  Lemma `\label{Sanosan1}`(1)–(2) and Proposition `\label{Sanosan}` for all primes `d`.

## Source correspondence

* `main.tex` (`arXiv:2308.03981`):
  * Section 4.1 (`\label{Group}`):
    * Group `G = ℤ/dℤ ⋊ (ℤ/dℤ)ˣ` and equation `\eqref{n22}`: `affineModMk`,
      `affineModMk_mul`, `affineModMk_pow_sum`, `affineModMk_pow_eq_inv`,
      `card_affineGroup_zmod_prime`, `card_affineTranslationSubgroup_zmod`.
    * Lemma `\label{Sanosan2}`(1): `unique_subgroup_card_eq_prime`.
    * Lemma `\label{Sanosan2}`(2): `card_subgroups_order_sub_one_two_eq_one`,
      `card_subgroups_order_sub_one_two_ne_two` (`d = 2` counterexample),
      `card_zpowers_affineModMk_of_generator`, `zpowers_affineModMk_injective`,
      `card_subgroups_order_sub_one_eq_prime` (repaired for odd primes `d ≠ 2`), and
      `subgroup_card_eq_sub_one_iff` (stabilizer classification for all primes `d`).
    * Lemma `\label{Sanosan2}`(3): `affineTranslationSubgroup_le_of_dvd_card`.
    * Lemma `\label{Sanosan2}`(4): `exists_subgroup_card_sub_one_ge_of_not_dvd_card`.
  * Section 4.2 (`\label{Field}`):
    * Equation `\eqref{d}` and `G ≃ Gal(M̃ / K)`: `isSplittingField_adjoin_pair`,
      `isGalois_adjoin_pair`, `adjoin_pair_le_of_normal`, `finrank_adjoin_zeta_adjoin_pair`,
      `finrank_adjoin_pair`, `galEquivAffineGroup`, `galEquivAffineGroup_apply_alpha`,
      `galEquivAffineGroup_apply_zeta`.
    * Lemma `\label{Sanosan3}`(1)–(4): `unique_intermediateField_finrank_sub_one`,
      `intermediateField_finrank_eq_prime_iff`, `le_adjoin_zeta_of_not_dvd_finrank`,
      `exists_adjoin_zeta_pow_mul_le_of_dvd_finrank`.
    * Lemma `\label{Sanosan1}`(1)–(2): `dvd_finrank_adjoin_of_lt`,
      `dvd_finrank_inf_adjoin_of_lt`.
    * Proposition `\label{Sanosan}`: `exists_zeta_pow_mul_adjoin_le`.

## Formalization notes

In `main.tex` (`arXiv:2308.03981`, Section 4.1, Lemma 4.1(2)), the statement asserts for every
prime `d` that `G = ℤ/dℤ ⋊ (ℤ/dℤ)ˣ` has exactly `d` subgroups of order `d - 1`. At `d = 2`, the
group `G = TauCeti.AffineGroup (ZMod 2)` has order `2` and only `1` subgroup of order `2 - 1 = 1`
(the trivial subgroup), rather than `2`, because `(ZMod 2)ˣ` is trivial and its generator `b₀ = 1`
satisfies `b₀ - 1 = 0`. Both the counterexample at `d = 2`
(`card_subgroups_order_sub_one_two_eq_one`, `card_subgroups_order_sub_one_two_ne_two`) and the
repaired statement for odd primes `d ≠ 2` (`card_subgroups_order_sub_one_eq_prime`) are proved
below. All remaining parts of Lemma 4.1, all four parts of Lemma 4.3, both parts of Lemma 4.4,
and Proposition 4.2 hold for every prime `d`, including `d = 2`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_03981

open Height IntermediateField Module Polynomial

/-! ### Section 4.1: Subgroup structure of `TauCeti.AffineGroup (ZMod d)` -/

section AffineGroup

/-- Coordinate constructor `(a, b) ↦ (ofAdd a, b)` for `TauCeti.AffineGroup (ZMod d)`. -/
def affineModMk (d : ℕ) (a : ZMod d) (b : (ZMod d)ˣ) : TauCeti.AffineGroup (ZMod d) :=
  ⟨Multiplicative.ofAdd a, b⟩

theorem affineModMk_def (d : ℕ) (a : ZMod d) (b : (ZMod d)ˣ) :
    affineModMk d a b = ⟨Multiplicative.ofAdd a, b⟩ := by
  rfl

@[simp]
theorem affineModMk_left_toAdd (d : ℕ) (a : ZMod d) (b : (ZMod d)ˣ) :
    (affineModMk d a b).left.toAdd = a := by
  rfl

@[simp]
theorem affineModMk_right (d : ℕ) (a : ZMod d) (b : (ZMod d)ˣ) :
    (affineModMk d a b).right = b := by
  rfl

@[simp]
theorem affineModMk_zero_one (d : ℕ) : affineModMk d 0 1 = 1 :=
  SemidirectProduct.ext (Multiplicative.ext rfl) rfl

/-- Multiplication in `TauCeti.AffineGroup (ZMod d)` satisfies
`(a₁, b₁) · (a₂, b₂) = (a₁ + a₂ * b₁, b₁ * b₂)`. -/
@[simp]
theorem affineModMk_mul (d : ℕ) (a₁ a₂ : ZMod d) (b₁ b₂ : (ZMod d)ˣ) :
    affineModMk d a₁ b₁ * affineModMk d a₂ b₂ =
      affineModMk d (a₁ + a₂ * (b₁ : ZMod d)) (b₁ * b₂) := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    simp [affineModMk_def, SemidirectProduct.mul_left, mul_comm]
  · rfl

/-- Power formula in `TauCeti.AffineGroup (ZMod d)` expressed as a geometric sum:
`(a, b)^s = (a * ∑_{i < s} b^i, b^s)`. -/
theorem affineModMk_pow_sum (d : ℕ) (a : ZMod d) (b : (ZMod d)ˣ) (s : ℕ) :
    affineModMk d a b ^ s =
      affineModMk d (a * ∑ i ∈ Finset.range s, (b : ZMod d) ^ i) (b ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ih, affineModMk_mul, Finset.sum_range_succ, pow_succ]
    congr 1
    rw [Units.val_pow_eq_pow_val]
    ring

/-- Closed-form geometric-series power law `(a, b)^s = (a * (b^s - 1) * (b - 1)⁻¹, b^s)` for a
prime `d` and a non-identity unit `b ≠ 1`. -/
theorem affineModMk_pow_eq_inv {d : ℕ} (hd : d.Prime) (a : ZMod d) {b : (ZMod d)ˣ}
    (hb : (b : ZMod d) ≠ 1) (s : ℕ) :
    affineModMk d a b ^ s =
      affineModMk d (a * ((b : ZMod d) ^ s - 1) * ((b : ZMod d) - 1)⁻¹) (b ^ s) := by
  have : Fact d.Prime := ⟨hd⟩
  rw [affineModMk_pow_sum]
  congr 1
  have hb1 : (b : ZMod d) - 1 ≠ 0 := sub_ne_zero.mpr hb
  calc a * ∑ i ∈ Finset.range s, (b : ZMod d) ^ i
      = a * ((∑ i ∈ Finset.range s, (b : ZMod d) ^ i) * ((b : ZMod d) - 1) *
          ((b : ZMod d) - 1)⁻¹) := by rw [mul_inv_cancel_right₀ hb1]
    _ = a * ((b : ZMod d) ^ s - 1) * ((b : ZMod d) - 1)⁻¹ := by
        rw [geom_sum_mul, mul_assoc]

/-- For a prime `d`, `TauCeti.AffineGroup (ZMod d)` has cardinality `d * (d - 1)`. -/
theorem card_affineGroup_zmod_prime {d : ℕ} (hd : d.Prime) :
    Nat.card (TauCeti.AffineGroup (ZMod d)) = d * (d - 1) := by
  have : Fact d.Prime := ⟨hd⟩
  rw [TauCeti.card_affineGroup, Nat.card_zmod]

/-- For `d ≠ 0`, the translation subgroup `TauCeti.affineTranslationSubgroup (ZMod d)` has
cardinality `d`. -/
theorem card_affineTranslationSubgroup_zmod {d : ℕ} (hd : d ≠ 0) :
    Nat.card (TauCeti.affineTranslationSubgroup (ZMod d)) = d := by
  have : NeZero d := ⟨hd⟩
  rw [TauCeti.card_affineTranslationSubgroup, Nat.card_zmod]

private lemma factorization_card_affineGroup_prime {d : ℕ} (hd : d.Prime) :
    (Nat.card (TauCeti.AffineGroup (ZMod d))).factorization d = 1 := by
  have hd1_pos : 0 < d - 1 := Nat.sub_pos_of_lt hd.one_lt
  have hndvd : ¬ d ∣ d - 1 := fun h ↦ by have := Nat.le_of_dvd hd1_pos h; omega
  rw [card_affineGroup_zmod_prime hd, Nat.factorization_mul hd.ne_zero hd1_pos.ne',
    Finsupp.add_apply, hd.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-- For a prime `d`, every point stabilizer `MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) k`
has cardinality `d - 1`. -/
theorem card_stabilizer_affineGroup_zmod {d : ℕ} (hd : d.Prime) (k : ZMod d) :
    Nat.card (MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) k) = d - 1 := by
  have : Fact d.Prime := ⟨hd⟩
  let e : (ZMod d)ˣ ≃ MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) k :=
    { toFun := fun b ↦ ⟨affineModMk d ((1 - (b : ZMod d)) * k) b, by
        rw [MulAction.mem_stabilizer_iff, TauCeti.AffineGroup.smul_def, affineModMk_left_toAdd,
          affineModMk_right]
        ring⟩
      invFun := fun g ↦ g.1.right
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ Subtype.ext <| SemidirectProduct.ext
        (Multiplicative.toAdd.injective <| by
          have hg : g.1.left.toAdd + (g.1.right : ZMod d) * k = k := by
            have h := MulAction.mem_stabilizer_iff.mp g.2
            rwa [TauCeti.AffineGroup.smul_def] at h
          rw [affineModMk_left_toAdd]
          linear_combination -hg) rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card_units d]

private lemma mem_stabilizer_of_right_ne_one {d : ℕ} (hd : d.Prime)
    (g : TauCeti.AffineGroup (ZMod d)) (hg : (g.right : ZMod d) ≠ 1) :
    g ∈ MulAction.stabilizer (TauCeti.AffineGroup (ZMod d))
      (g.left.toAdd * (1 - (g.right : ZMod d))⁻¹) := by
  have : Fact d.Prime := ⟨hd⟩
  have h1r : (1 : ZMod d) - (g.right : ZMod d) ≠ 0 := sub_ne_zero.mpr hg.symm
  rw [MulAction.mem_stabilizer_iff, TauCeti.AffineGroup.smul_def]
  calc g.left.toAdd + (g.right : ZMod d) * (g.left.toAdd * (1 - (g.right : ZMod d))⁻¹)
      = g.left.toAdd * (1 - (g.right : ZMod d)) * (1 - (g.right : ZMod d))⁻¹ +
          (g.right : ZMod d) * (g.left.toAdd * (1 - (g.right : ZMod d))⁻¹) := by
            rw [mul_inv_cancel_right₀ h1r]
    _ = g.left.toAdd * (1 - (g.right : ZMod d))⁻¹ := by ring

private lemma ker_rightHom_comp_subtype_eq_bot {d : ℕ} (hd : d.Prime)
    {H : Subgroup (TauCeti.AffineGroup (ZMod d))} (hndvd : ¬ d ∣ Nat.card H) :
    (SemidirectProduct.rightHom.comp H.subtype).ker = ⊥ := by
  have : Fact d.Prime := ⟨hd⟩
  let K := (SemidirectProduct.rightHom.comp H.subtype).ker
  have hdvdH : Nat.card K ∣ Nat.card H := Subgroup.card_subgroup_dvd_card K
  have hle_trans : K.map H.subtype ≤ TauCeti.affineTranslationSubgroup (ZMod d) := by
    rintro g ⟨⟨x, hxH⟩, hxK, rfl⟩
    exact (TauCeti.mem_affineTranslationSubgroup_iff x).mpr hxK
  have hcard_map : Nat.card (K.map H.subtype) = Nat.card K :=
    Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).symm.toEquiv
  have hdvd_d : Nat.card K ∣ d := by
    calc Nat.card K = Nat.card (K.map H.subtype) := hcard_map.symm
      _ ∣ Nat.card (TauCeti.affineTranslationSubgroup (ZMod d)) :=
          Subgroup.card_dvd_of_le hle_trans
      _ = d := card_affineTranslationSubgroup_zmod hd.ne_zero
  have hK_eq_one : Nat.card K = 1 :=
    ((Nat.dvd_prime hd).mp hdvd_d).resolve_right fun h ↦
      hndvd (by obtain ⟨c, hc⟩ := hdvdH; exact ⟨c, hc.trans (congrArg (· * c) h)⟩)
  exact Subgroup.eq_bot_of_card_eq K hK_eq_one

private lemma rightHom_comp_subtype_injective {d : ℕ} (hd : d.Prime)
    {H : Subgroup (TauCeti.AffineGroup (ZMod d))} (hndvd : ¬ d ∣ Nat.card H) :
    Function.Injective (SemidirectProduct.rightHom.comp H.subtype) :=
  (MonoidHom.ker_eq_bot_iff _).mp (ker_rightHom_comp_subtype_eq_bot hd hndvd)

private lemma rightHom_comp_subtype_bijective_of_card_eq {d : ℕ} (hd : d.Prime)
    {H : Subgroup (TauCeti.AffineGroup (ZMod d))} (hcard : Nat.card H = d - 1) :
    Function.Bijective (SemidirectProduct.rightHom.comp H.subtype) := by
  have : Fact d.Prime := ⟨hd⟩
  have : Fintype H := Fintype.ofFinite H
  have hndvd : ¬ d ∣ Nat.card H := by
    rw [hcard]
    intro h
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hd.one_lt) h
    have := hd.one_lt
    omega
  have hcard_eq : Fintype.card H = Fintype.card (ZMod d)ˣ := by
    rw [← Nat.card_eq_fintype_card, hcard, ZMod.card_units d]
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rightHom_comp_subtype_injective hd hndvd, hcard_eq⟩

/-- **Lemma 4.1(1) (`\label{Sanosan2}`(1))**: for any prime `d`, the translation subgroup
`TauCeti.affineTranslationSubgroup (ZMod d)` is the unique subgroup of
`TauCeti.AffineGroup (ZMod d)` of order `d`. -/
theorem unique_subgroup_card_eq_prime {d : ℕ} (hd : d.Prime)
    (H : Subgroup (TauCeti.AffineGroup (ZMod d))) :
    Nat.card H = d ↔ H = TauCeti.affineTranslationSubgroup (ZMod d) := by
  have : Fact d.Prime := ⟨hd⟩
  constructor
  · intro hcard
    have hcard_pow : d = d ^ (Nat.card (TauCeti.AffineGroup (ZMod d))).factorization d := by
      rw [factorization_card_affineGroup_prime hd, pow_one]
    let P₁ : Sylow d (TauCeti.AffineGroup (ZMod d)) :=
      Sylow.ofCard (TauCeti.affineTranslationSubgroup (ZMod d))
        ((card_affineTranslationSubgroup_zmod hd.ne_zero).trans hcard_pow)
    let P₂ : Sylow d (TauCeti.AffineGroup (ZMod d)) :=
      Sylow.ofCard H (hcard.trans hcard_pow)
    have hP₁_norm : P₁.Normal :=
      show (TauCeti.affineTranslationSubgroup (ZMod d)).Normal from inferInstance
    have huniq := Sylow.unique_of_normal P₁ hP₁_norm
    exact congrArg Sylow.toSubgroup ((huniq.uniq P₂).trans (huniq.uniq P₁).symm)
  · rintro rfl
    exact card_affineTranslationSubgroup_zmod hd.ne_zero

/-- For any prime `d` (including `d = 2`), a subgroup `H` of `TauCeti.AffineGroup (ZMod d)` has
order `d - 1` if and only if it is the point stabilizer of some `k : ZMod d`. -/
theorem subgroup_card_eq_sub_one_iff {d : ℕ} (hd : d.Prime)
    (H : Subgroup (TauCeti.AffineGroup (ZMod d))) :
    Nat.card H = d - 1 ↔ ∃ k : ZMod d, H = MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) k :=
  by
  have : Fact d.Prime := ⟨hd⟩
  constructor
  · intro hcard
    by_cases hd2 : d = 2
    · subst hd2
      refine ⟨0, (Subgroup.eq_bot_of_card_eq H (by simpa using hcard)).trans ?_⟩
      exact (Subgroup.eq_bot_of_card_eq _ (card_stabilizer_affineGroup_zmod hd 0)).symm
    · have hd_gt : 2 < d := lt_of_le_of_ne hd.two_le (Ne.symm hd2)
      obtain ⟨hinj, hsurj⟩ := rightHom_comp_subtype_bijective_of_card_eq hd hcard
      obtain ⟨b₀, hb₀⟩ := IsCyclic.exists_generator (α := (ZMod d)ˣ)
      have hb₀_ne : (b₀ : ZMod d) ≠ 1 := by
        intro h1
        have hb1 : b₀ = 1 := Units.ext h1
        have hord := orderOf_eq_card_of_forall_mem_zpowers hb₀
        rw [hb1, orderOf_one, Nat.card_eq_fintype_card, ZMod.card_units d] at hord
        omega
      obtain ⟨⟨g₀, hg₀H⟩, hg₀_right⟩ := hsurj b₀
      have hgenH : H = Subgroup.zpowers g₀ := by
        refine le_antisymm (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr hg₀H)
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hb₀ x.right)
        have heq : (⟨g₀, hg₀H⟩ : H) ^ n = ⟨x, hx⟩ := hinj (by
          rw [map_zpow, hg₀_right, hn]; rfl)
        exact Subgroup.mem_zpowers_iff.mpr ⟨n, by simpa using congrArg Subtype.val heq⟩
      have hg₀_ne : (g₀.right : ZMod d) ≠ 1 := by
        have hr : g₀.right = b₀ := hg₀_right
        rwa [hr]
      let k := g₀.left.toAdd * (1 - (g₀.right : ZMod d))⁻¹
      have hle : H ≤ MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) k := by
        rw [hgenH]
        exact Subgroup.zpowers_le.mpr (mem_stabilizer_of_right_ne_one hd g₀ hg₀_ne)
      exact ⟨k, Subgroup.eq_of_le_of_card_ge hle
        (by rw [hcard, card_stabilizer_affineGroup_zmod hd k])⟩
  · rintro ⟨k, rfl⟩
    exact card_stabilizer_affineGroup_zmod hd k

/-- Counterexample at `d = 2` to the unqualified statement of Lemma `\label{Sanosan2}`(2):
`TauCeti.AffineGroup (ZMod 2)` has only `1` subgroup of order `2 - 1 = 1` (the trivial subgroup),
not `2`. -/
theorem card_subgroups_order_sub_one_two_eq_one :
    Nat.card {H : Subgroup (TauCeti.AffineGroup (ZMod 2)) // Nat.card H = 2 - 1} = 1 := by
  have : Unique {H : Subgroup (TauCeti.AffineGroup (ZMod 2)) // Nat.card H = 2 - 1} :=
    { default := ⟨⊥, by simp⟩
      uniq := fun ⟨H, hH⟩ ↦ Subtype.ext (Subgroup.eq_bot_of_card_eq H (by simpa using hH)) }
  exact Nat.card_unique

/-- Counterexample at `d = 2` to Lemma `\label{Sanosan2}`(2): the number of subgroups of
`TauCeti.AffineGroup (ZMod 2)` of order `2 - 1` is not `2`. -/
theorem card_subgroups_order_sub_one_two_ne_two :
    Nat.card {H : Subgroup (TauCeti.AffineGroup (ZMod 2)) // Nat.card H = 2 - 1} ≠ 2 := by
  rw [card_subgroups_order_sub_one_two_eq_one]
  decide

/-- For an odd prime `d` and a generator `b₀` of `(ZMod d)ˣ`, every cyclic subgroup
`H_a = ⟨(a, b₀)⟩` of `TauCeti.AffineGroup (ZMod d)` has cardinality `d - 1`. -/
theorem card_zpowers_affineModMk_of_generator {d : ℕ} (hd : d.Prime) (hd2 : d ≠ 2)
    {b₀ : (ZMod d)ˣ} (hb₀ : ∀ u : (ZMod d)ˣ, u ∈ Subgroup.zpowers b₀) (a : ZMod d) :
    Nat.card (Subgroup.zpowers (affineModMk d a b₀)) = d - 1 := by
  have : Fact d.Prime := ⟨hd⟩
  have hd_gt : 2 < d := lt_of_le_of_ne hd.two_le (Ne.symm hd2)
  have hord_b₀ : orderOf b₀ = d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hb₀, Nat.card_eq_fintype_card, ZMod.card_units d]
  have hb₀_ne : (b₀ : ZMod d) ≠ 1 := fun h1 ↦ by
    have hb1 : b₀ = 1 := Units.ext h1
    rw [hb1, orderOf_one] at hord_b₀
    omega
  rw [Nat.card_zpowers]
  have hpow : affineModMk d a b₀ ^ (d - 1) = 1 := by
    rw [affineModMk_pow_eq_inv hd a hb₀_ne (d - 1), ← Units.val_pow_eq_pow_val,
      ZMod.units_pow_card_sub_one_eq_one d b₀]
    simp
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow)
    (hord_b₀ ▸ orderOf_map_dvd SemidirectProduct.rightHom (affineModMk d a b₀))

/-- For an odd prime `d` and a generator `b₀` of `(ZMod d)ˣ`, the cyclic subgroups
`H_a = ⟨(a, b₀)⟩` are pairwise distinct as `a` ranges over `ZMod d`. -/
theorem zpowers_affineModMk_injective {d : ℕ} (hd : d.Prime) (hd2 : d ≠ 2)
    {b₀ : (ZMod d)ˣ} (hb₀ : ∀ u : (ZMod d)ˣ, u ∈ Subgroup.zpowers b₀) :
    Function.Injective (fun a : ZMod d ↦ Subgroup.zpowers (affineModMk d a b₀)) := by
  have : Fact d.Prime := ⟨hd⟩
  have hd_gt : 2 < d := lt_of_le_of_ne hd.two_le (Ne.symm hd2)
  have hord_b₀ : orderOf b₀ = d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hb₀, Nat.card_eq_fintype_card, ZMod.card_units d]
  intro a₁ a₂ heq
  dsimp only at heq
  have hmem : affineModMk d a₁ b₀ ∈ Subgroup.zpowers (affineModMk d a₂ b₀) := by
    rw [← heq]
    exact Subgroup.mem_zpowers _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hord2 : orderOf (affineModMk d a₂ b₀) = d - 1 := by
    rw [← Nat.card_zpowers]
    exact card_zpowers_affineModMk_of_generator hd hd2 hb₀ a₂
  let s : ℕ := (k % ((d - 1 : ℕ) : ℤ)).toNat
  have hpos : (0 : ℤ) < (d - 1 : ℕ) := by omega
  have hmod_nonneg : 0 ≤ k % ((d - 1 : ℕ) : ℤ) := Int.emod_nonneg k hpos.ne'
  have hmod_lt : k % ((d - 1 : ℕ) : ℤ) < (d - 1 : ℕ) := Int.emod_lt_of_pos k hpos
  have hs_lt : s < orderOf b₀ := by rw [hord_b₀]; omega
  have h1_lt : 1 < orderOf b₀ := by rw [hord_b₀]; omega
  have hs_pow : affineModMk d a₂ b₀ ^ s = affineModMk d a₁ b₀ := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg, ← hord2, zpow_mod_orderOf, hk]
  have hright : b₀ ^ s = b₀ ^ 1 := by
    simpa [affineModMk_pow_sum] using congrArg SemidirectProduct.right hs_pow
  have hs_eq : s = 1 := pow_injOn_Iio_orderOf (x := b₀) hs_lt h1_lt hright
  rw [hs_eq, pow_one] at hs_pow
  exact congrArg (fun g : TauCeti.AffineGroup (ZMod d) ↦ g.left.toAdd) hs_pow.symm

/-- **Lemma 4.1(2) (`\label{Sanosan2}`(2), repaired for odd primes)**: for every odd prime `d`,
`TauCeti.AffineGroup (ZMod d)` has exactly `d` subgroups of order `d - 1`. -/
theorem card_subgroups_order_sub_one_eq_prime {d : ℕ} (hd : d.Prime) (hd2 : d ≠ 2) :
    Nat.card {H : Subgroup (TauCeti.AffineGroup (ZMod d)) // Nat.card H = d - 1} = d := by
  have : Fact d.Prime := ⟨hd⟩
  obtain ⟨b₀, hb₀⟩ := IsCyclic.exists_generator (α := (ZMod d)ˣ)
  let f : ZMod d → {H : Subgroup (TauCeti.AffineGroup (ZMod d)) // Nat.card H = d - 1} :=
    fun a ↦ ⟨Subgroup.zpowers (affineModMk d a b₀),
      card_zpowers_affineModMk_of_generator hd hd2 hb₀ a⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ zpowers_affineModMk_injective hd hd2 hb₀ (congrArg Subtype.val h), ?_⟩
    rintro ⟨H, hH⟩
    obtain ⟨_, hsurj⟩ := rightHom_comp_subtype_bijective_of_card_eq hd hH
    obtain ⟨⟨g₀, hg₀H⟩, hg₀_right⟩ := hsurj b₀
    have hg₀_eq : g₀ = affineModMk d g₀.left.toAdd b₀ :=
      SemidirectProduct.ext (Multiplicative.toAdd.injective rfl) hg₀_right
    refine ⟨g₀.left.toAdd, Subtype.ext <| Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
    · change Subgroup.zpowers (affineModMk d g₀.left.toAdd b₀) ≤ H
      rw [← hg₀_eq]
      exact Subgroup.zpowers_le.mpr hg₀H
    · change Nat.card H ≤ Nat.card (Subgroup.zpowers (affineModMk d g₀.left.toAdd b₀))
      rw [hH, card_zpowers_affineModMk_of_generator hd hd2 hb₀]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_zmod]

/-- **Lemma 4.1(3) (`\label{Sanosan2}`(3))**: for any prime `d` (including `d = 2`), every subgroup
`H` of `TauCeti.AffineGroup (ZMod d)` with `d ∣ Nat.card H` contains the translation subgroup
`TauCeti.affineTranslationSubgroup (ZMod d)`. -/
theorem affineTranslationSubgroup_le_of_dvd_card {d : ℕ} (hd : d.Prime)
    {H : Subgroup (TauCeti.AffineGroup (ZMod d))} (hdvd : d ∣ Nat.card H) :
    TauCeti.affineTranslationSubgroup (ZMod d) ≤ H := by
  have : Fact d.Prime := ⟨hd⟩
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hG_pos : 0 < Nat.card (TauCeti.AffineGroup (ZMod d)) := Nat.card_pos
  have hfac_eq : (Nat.card H).factorization d = 1 :=
    le_antisymm
      (((Nat.factorization_le_iff_dvd hH_pos.ne' hG_pos.ne').mpr
        (Subgroup.card_subgroup_dvd_card H) d).trans_eq
        (factorization_card_affineGroup_prime hd))
      ((hd.dvd_iff_one_le_factorization hH_pos.ne').mp hdvd)
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow d H))
  let H' : Subgroup (TauCeti.AffineGroup (ZMod d)) := P.toSubgroup.map H.subtype
  have hcard_H' : Nat.card H' = d := by
    rw [Nat.card_congr
      (Subgroup.equivMapOfInjective P.toSubgroup H.subtype H.subtype_injective).symm.toEquiv,
      Sylow.card_eq_multiplicity, hfac_eq, pow_one]
  rw [← (unique_subgroup_card_eq_prime hd H').mp hcard_H']
  rintro g ⟨⟨x, hxH⟩, _, rfl⟩
  exact hxH

/-- **Lemma 4.1(4) (`\label{Sanosan2}`(4))**: for any prime `d` (including `d = 2`), every subgroup
`H` of `TauCeti.AffineGroup (ZMod d)` with `¬ d ∣ Nat.card H` is contained in a subgroup of order
`d - 1`. -/
theorem exists_subgroup_card_sub_one_ge_of_not_dvd_card {d : ℕ} (hd : d.Prime)
    {H : Subgroup (TauCeti.AffineGroup (ZMod d))} (hndvd : ¬ d ∣ Nat.card H) :
    ∃ H' : Subgroup (TauCeti.AffineGroup (ZMod d)), Nat.card H' = d - 1 ∧ H ≤ H' := by
  have : Fact d.Prime := ⟨hd⟩
  by_cases hH1 : Nat.card H = 1
  · exact ⟨TauCeti.affineLinearSubgroup (ZMod d),
      by rw [TauCeti.card_affineLinearSubgroup, Nat.card_zmod],
      (Subgroup.eq_bot_of_card_eq H hH1) ▸ bot_le⟩
  · have hH_ge : 2 ≤ Nat.card H := by have := Nat.card_pos (α := H); omega
    have hinj := rightHom_comp_subtype_injective hd hndvd
    have hcyc : IsCyclic H := (MonoidHom.ofInjective hinj).isCyclic.mpr inferInstance
    obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
    have hg₀_right_ne : (g₀.1.right : ZMod d) ≠ 1 := by
      intro h1
      have hker : g₀ ∈ (SemidirectProduct.rightHom.comp H.subtype).ker := Units.ext h1
      rw [ker_rightHom_comp_subtype_eq_bot hd hndvd, Subgroup.mem_bot] at hker
      have hord := orderOf_eq_card_of_forall_mem_zpowers hg₀
      rw [hker, orderOf_one] at hord
      omega
    refine ⟨MulAction.stabilizer (TauCeti.AffineGroup (ZMod d))
      (g₀.1.left.toAdd * (1 - (g₀.1.right : ZMod d))⁻¹),
      card_stabilizer_affineGroup_zmod hd _, fun x hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ ⟨x, hx⟩)
    have hx_eq : g₀.1 ^ n = x := by simpa using congrArg Subtype.val hn
    rw [← hx_eq]
    exact Subgroup.zpow_mem _ (mem_stabilizer_of_right_ne_one hd g₀.1 hg₀_right_ne) n

end AffineGroup

/-! ### Section 4.2: Galois theory of prime-degree radical extensions -/

section RadicalGalois

private lemma isIntegral_over_field (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (x : AlgebraicClosure ℚ) : IsIntegral K x :=
  (isIntegral_qbar x).tower_top

/-- If `α ^ d ∈ K` and `d ≠ 0`, then `minpoly K α = X ^ d - C (α ^ d)` if and only if
`[K(α) : K] = d`. -/
theorem minpoly_eq_X_pow_sub_C_iff_finrank_eq
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d ≠ 0)
    {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K) :
    minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K) ↔
      Module.finrank K K⟮α⟯ = d := by
  have : NeZero d := ⟨hd⟩
  have hint := isIntegral_over_field K α
  have hp_monic : (Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K) : K[X]).Monic :=
    Polynomial.monic_X_pow_sub_C _ hd
  have hp_deg : (Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K) : K[X]).natDegree = d :=
    Polynomial.natDegree_X_pow_sub_C _
  have hp_aeval : Polynomial.aeval α (Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K)) = 0 :=
    by simp [map_sub, map_pow]
  rw [IntermediateField.adjoin.finrank hint]
  exact ⟨fun h ↦ by rw [h, hp_deg], fun h ↦
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp_monic
      (minpoly.dvd K α hp_aeval) (by rw [hp_deg, h])).symm⟩

/-- If `d` is prime, `α ^ d ∈ K`, and `minpoly K α = X ^ d - C (α ^ d)`, then `α ≠ 0`. -/
theorem ne_zero_of_minpoly_eq_X_pow_sub_C
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d.Prime)
    {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K)
    (hα_min : minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K)) :
    α ≠ 0 := by
  intro hα0
  have hirr : Irreducible (Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K) : K[X]) :=
    hα_min ▸ minpoly.irreducible (isIntegral_over_field K α)
  have hc0 : (⟨α ^ d, hα_pow⟩ : K) = 0 := Subtype.ext (by simp [hα0, hd.ne_zero])
  rw [hc0, map_zero, sub_zero] at hirr
  have hfac : (Polynomial.X : K[X]) ^ d = Polynomial.X * Polynomial.X ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd.pos, pow_succ']
  rcases hirr.isUnit_or_isUnit hfac with hX | hXpow
  · exact Polynomial.not_isUnit_X hX
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hXpow
    rw [Polynomial.natDegree_X_pow] at hdeg0
    have := hd.two_le
    omega

private lemma mem_adjoin_pair_left (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (α ζ : AlgebraicClosure ℚ) :
    α ∈ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) :=
  IntermediateField.subset_adjoin K _ (by simp)

private lemma mem_adjoin_pair_right (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (α ζ : AlgebraicClosure ℚ) :
    ζ ∈ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) :=
  IntermediateField.subset_adjoin K _ (by simp)

private lemma adjoin_zeta_le_adjoin_pair (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (α ζ : AlgebraicClosure ℚ) :
    K⟮ζ⟯ ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) := by
  rw [IntermediateField.adjoin_le_iff]
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact mem_adjoin_pair_right K α ζ

private lemma adjoin_zeta_pow_mul_le_adjoin_pair (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (α ζ : AlgebraicClosure ℚ) (k : ℕ) :
    K⟮ζ ^ k * α⟯ ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) := by
  rw [IntermediateField.adjoin_le_iff]
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  exact mul_mem (pow_mem (mem_adjoin_pair_right K α ζ) k) (mem_adjoin_pair_left K α ζ)

private lemma pow_val_natCast_eq_pow_qbar {d : ℕ} (hd : d ≠ 0) {ζ : AlgebraicClosure ℚ}
    (hζ : IsPrimitiveRoot ζ d) (m : ℕ) :
    ζ ^ (m : ZMod d).val = ζ ^ m := by
  have : NeZero d := ⟨hd⟩
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div m d]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

private lemma adjoin_simple_adjoin_simple_toSubfield
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (x y : AlgebraicClosure ℚ) :
    (K⟮x⟯⟮y⟯).toSubfield =
      (IntermediateField.adjoin K ({x, y} : Set (AlgebraicClosure ℚ))).toSubfield := by
  apply le_antisymm
  · let L : IntermediateField K⟮x⟯ (AlgebraicClosure ℚ) :=
      (IntermediateField.adjoin K
        ({x, y} : Set (AlgebraicClosure ℚ))).toSubfield.toIntermediateField fun z ↦
          (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
            rw [Set.mem_singleton_iff.mp hw]; exact mem_adjoin_pair_left K x y) z.2
    exact show K⟮x⟯⟮y⟯ ≤ L from IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw]; exact mem_adjoin_pair_right K x y
  · have hle : IntermediateField.adjoin K ({x, y} : Set (AlgebraicClosure ℚ)) ≤
        (K⟮x⟯⟮y⟯).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hw | hw
      · rw [hw]
        exact IntermediateField.algebraMap_mem K⟮x⟯⟮y⟯ ⟨x,
          IntermediateField.mem_adjoin_simple_self K x⟩
      · rw [hw]
        exact IntermediateField.mem_adjoin_simple_self K⟮x⟯ y
    exact hle

private lemma finrank_adjoin_pair_eq_mul (K : IntermediateField ℚ (AlgebraicClosure ℚ))
    (α ζ : AlgebraicClosure ℚ) :
    Module.finrank K (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) =
      Module.finrank K K⟮ζ⟯ * Module.finrank K⟮ζ⟯ K⟮ζ⟯⟮α⟯ := by
  have heq : (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))).toSubfield =
      (K⟮ζ⟯⟮α⟯).toSubfield := by
    rw [adjoin_simple_adjoin_simple_toSubfield K ζ α, Set.pair_comm]
  let e : IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₗ[K] K⟮ζ⟯⟮α⟯ :=
    { toFun := fun x ↦ ⟨x.1, show x.1 ∈ (K⟮ζ⟯⟮α⟯).toSubfield by rw [← heq]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, show x.1 ∈ (IntermediateField.adjoin K _).toSubfield by
        rw [heq]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, ← Module.finrank_mul_finrank K K⟮ζ⟯ K⟮ζ⟯⟮α⟯]

/-- **Equation `\eqref{d}`**: under the hypotheses of Section 4.2, `[K(ζ)(α) : K(ζ)] = d`. -/
theorem finrank_adjoin_zeta_adjoin_pair
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d.Prime)
    {ζ : AlgebraicClosure ℚ} (hζ_deg : Module.finrank K K⟮ζ⟯ = d - 1)
    {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K)
    (hα_min : minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K)) :
    Module.finrank K⟮ζ⟯ K⟮ζ⟯⟮α⟯ = d := by
  have : NeZero d := ⟨hd.ne_zero⟩
  have hα_deg := (minpoly_eq_X_pow_sub_C_iff_finrank_eq hd.ne_zero hα_pow).mp hα_min
  have : FiniteDimensional K K⟮ζ⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_over_field K ζ)
  have : FiniteDimensional K⟮ζ⟯ K⟮ζ⟯⟮α⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_over_field K α).tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :=
    Module.finite_of_finrank_pos <| by
      rw [finrank_adjoin_pair_eq_mul, hζ_deg]
      exact Nat.mul_pos (Nat.sub_pos_of_lt hd.one_lt) Module.finrank_pos
  have hle_M : K⟮α⟯ ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) :=
    IntermediateField.adjoin_le_iff.mpr fun _ h ↦ by
      rw [Set.mem_singleton_iff.mp h]; exact mem_adjoin_pair_left K α ζ
  have hdvd_Mtilde : d ∣ Module.finrank K
      (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :=
    hα_deg ▸ IntermediateField.finrank_dvd_of_le_right hle_M
  rw [finrank_adjoin_pair_eq_mul, hζ_deg] at hdvd_Mtilde
  have hcop : d.Coprime (d - 1) := hd.coprime_iff_not_dvd.mpr fun h ↦ by
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hd.one_lt) h
    have := hd.one_lt
    omega
  have hdvd : d ∣ Module.finrank K⟮ζ⟯ K⟮ζ⟯⟮α⟯ := hcop.dvd_of_dvd_mul_left hdvd_Mtilde
  have hle_d : Module.finrank K⟮ζ⟯ K⟮ζ⟯⟮α⟯ ≤ d := by
    rw [IntermediateField.adjoin.finrank (isIntegral_over_field K α).tower_top]
    let q : (K⟮ζ⟯)[X] :=
      Polynomial.X ^ d - Polynomial.C ⟨α ^ d, K⟮ζ⟯.algebraMap_mem ⟨α ^ d, hα_pow⟩⟩
    calc (minpoly K⟮ζ⟯ α).natDegree
        ≤ q.natDegree := Polynomial.natDegree_le_of_dvd
            (minpoly.dvd K⟮ζ⟯ α (by simp [q, map_sub, map_pow]))
            (Polynomial.monic_X_pow_sub_C _ hd.ne_zero).ne_zero
      _ = d := Polynomial.natDegree_X_pow_sub_C _
  exact le_antisymm hle_d (Nat.le_of_dvd Module.finrank_pos hdvd)

/-- The Galois closure `K(α, ζ)` has degree `d * (d - 1)` over `K`. -/
theorem finrank_adjoin_pair
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d.Prime)
    {ζ : AlgebraicClosure ℚ} (hζ_deg : Module.finrank K K⟮ζ⟯ = d - 1)
    {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K)
    (hα_min : minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K)) :
    Module.finrank K (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) =
      d * (d - 1) := by
  rw [finrank_adjoin_pair_eq_mul, hζ_deg,
    finrank_adjoin_zeta_adjoin_pair hd hζ_deg hα_pow hα_min, mul_comm]

private noncomputable def scaleCoord
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d.Prime)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ d) (α : AlgebraicClosure ℚ) :
    (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) →* (ZMod d)ˣ :=
  have : NeZero d := ⟨hd.ne_zero⟩
  have hζ_M : IsPrimitiveRoot
      (⟨ζ, mem_adjoin_pair_right K α ζ⟩ :
        IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) d :=
    IsPrimitiveRoot.of_map_of_injective
      (f := (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))).val.toRingHom)
      hζ (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))).val.injective
  hζ_M.autToPow K

private lemma scaleCoord_spec
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d.Prime)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ d) (α : AlgebraicClosure ℚ)
    (σ : IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :
    (σ ⟨ζ, mem_adjoin_pair_right K α ζ⟩ : AlgebraicClosure ℚ) =
      ζ ^ (scaleCoord hd hζ α σ : ZMod d).val := by
  have : NeZero d := ⟨hd.ne_zero⟩
  have hζ_M : IsPrimitiveRoot
      (⟨ζ, mem_adjoin_pair_right K α ζ⟩ :
        IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) d :=
    IsPrimitiveRoot.of_map_of_injective
      (f := (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))).val.toRingHom)
      hζ (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))).val.injective
  exact (congrArg Subtype.val (hζ_M.autToPow_spec K σ)).symm

section GaloisClosure

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d.Prime)
  {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ d)
  {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K)
  (hα_min : minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K))

include hd hζ hα_pow hα_min

/-- The field `K(α, ζ)` is a splitting field of `X ^ d - C (α ^ d)` over `K`. -/
theorem isSplittingField_adjoin_pair :
    Polynomial.IsSplittingField K
      (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)))
      (Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K)) := by
  classical
  have : NeZero d := ⟨hd.ne_zero⟩
  set Mtilde := IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))
  set c : K := ⟨α ^ d, hα_pow⟩
  set p : K[X] := Polynomial.X ^ d - Polynomial.C c
  have hα_ne := ne_zero_of_minpoly_eq_X_pow_sub_C hd hα_pow hα_min
  have hα_mem := mem_adjoin_pair_left K α ζ
  have hζ_mem := mem_adjoin_pair_right K α ζ
  have hp_ne : p ≠ 0 := (Polynomial.monic_X_pow_sub_C c hd.ne_zero).ne_zero
  have hroot_mem (k : Fin d) :
      (⟨ζ ^ (k : ℕ) * α, mul_mem (pow_mem hζ_mem _) hα_mem⟩ : Mtilde) ∈
        (p.map (algebraMap K Mtilde)).roots := by
    rw [Polynomial.mem_roots ((Polynomial.monic_X_pow_sub_C c hd.ne_zero).map _).ne_zero,
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    apply Subtype.ext
    simp only [c, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change (ζ ^ (k : ℕ) * α) ^ d - α ^ d = 0
    rw [mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul, sub_self]
  have hroots_inj : Function.Injective (fun k : Fin d ↦
      (⟨ζ ^ (k : ℕ) * α, mul_mem (pow_mem hζ_mem _) hα_mem⟩ : Mtilde)) := fun k₁ k₂ hk ↦
    Fin.ext (hζ.pow_inj k₁.isLt k₂.isLt (mul_right_cancel₀ hα_ne (congrArg Subtype.val hk)))
  have hsplits : (p.map (algebraMap K Mtilde)).Splits := by
    rw [Polynomial.splits_iff_card_roots]
    have hmap_deg : (p.map (algebraMap K Mtilde)).natDegree = d := by
      rw [(Polynomial.monic_X_pow_sub_C c hd.ne_zero).natDegree_map,
        Polynomial.natDegree_X_pow_sub_C]
    let s : Finset Mtilde := Finset.univ.image fun k : Fin d ↦
      (⟨ζ ^ (k : ℕ) * α, mul_mem (pow_mem hζ_mem _) hα_mem⟩ : Mtilde)
    have hs_sub : s.val ≤ (p.map (algebraMap K Mtilde)).roots := by
      rw [Multiset.le_iff_subset s.nodup]
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      exact hroot_mem k
    have hge : d ≤ (p.map (algebraMap K Mtilde)).roots.card := by
      have hsc : s.card = d := by rw [Finset.card_image_of_injective _ hroots_inj, Finset.card_fin]
      exact hsc ▸ Multiset.card_le_card hs_sub
    exact le_antisymm (Polynomial.card_roots' _) (hmap_deg.symm ▸ hge)
  refine ⟨hsplits, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hα_adj : (⟨α, hα_mem⟩ : Mtilde) ∈ Algebra.adjoin K (p.rootSet Mtilde) :=
    Algebra.subset_adjoin <| by
      rw [Polynomial.mem_rootSet_of_ne hp_ne, map_sub, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C]
      exact Subtype.ext (sub_self (α ^ d))
  have hζα_adj : (⟨ζ * α, mul_mem hζ_mem hα_mem⟩ : Mtilde) ∈ Algebra.adjoin K (p.rootSet Mtilde) :=
    Algebra.subset_adjoin <| by
      rw [Polynomial.mem_rootSet_of_ne hp_ne, map_sub, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C]
      apply Subtype.ext
      change (ζ * α) ^ d - α ^ d = 0
      rw [mul_pow, hζ.pow_eq_one, one_mul, sub_self]
  have hζ_eq : (⟨ζ, hζ_mem⟩ : Mtilde) =
      c⁻¹ • ((⟨ζ * α, mul_mem hζ_mem hα_mem⟩ : Mtilde) * (⟨α, hα_mem⟩ : Mtilde) ^ (d - 1)) := by
    apply Subtype.ext
    change ζ = (α ^ d)⁻¹ * ((ζ * α) * α ^ (d - 1))
    have hpow : α * α ^ (d - 1) = α ^ d := by
      conv_rhs => rw [← Nat.sub_add_cancel hd.pos, pow_succ']
    calc ζ = (α ^ d)⁻¹ * (ζ * α ^ d) := by
          rw [← mul_assoc, mul_comm _ ζ, mul_assoc, inv_mul_cancel₀ (pow_ne_zero d hα_ne), mul_one]
      _ = (α ^ d)⁻¹ * ((ζ * α) * α ^ (d - 1)) := by rw [← hpow, mul_assoc]
  have hζ_adj : (⟨ζ, hζ_mem⟩ : Mtilde) ∈ Algebra.adjoin K (p.rootSet Mtilde) := by
    rw [hζ_eq]
    exact Subalgebra.smul_mem _ (mul_mem hζα_adj (pow_mem hα_adj (d - 1))) c⁻¹
  have halg_eq : Mtilde.toSubalgebra =
      Algebra.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y _ ↦
      (isIntegral_over_field K y).isAlgebraic
  have hsub : Algebra.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≤
      (Algebra.adjoin K (p.rootSet Mtilde)).map Mtilde.val := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hy | hy
    · exact ⟨⟨α, hα_mem⟩, hα_adj, hy.symm⟩
    · exact ⟨⟨ζ, hζ_mem⟩, hζ_adj, hy.symm⟩
  have hx_alg : (x : AlgebraicClosure ℚ) ∈ Algebra.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) :=
    by rw [← halg_eq]; exact x.2
  obtain ⟨y, hy, hyx⟩ := hsub hx_alg
  have hyx' : y = x := Subtype.ext hyx
  rwa [← hyx']

/-- The field `K(α, ζ)` is Galois over `K`. -/
theorem isGalois_adjoin_pair :
    IsGalois K (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) := by
  have := isSplittingField_adjoin_pair hd hζ hα_pow hα_min
  have : Normal K (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :=
    Normal.of_isSplittingField (Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K))
  exact IsGalois.mk

private lemma finiteDimensional_adjoin_pair :
    FiniteDimensional K (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) := by
  have := isSplittingField_adjoin_pair hd hζ hα_pow hα_min
  exact Polynomial.IsSplittingField.finiteDimensional _
    (Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K))

/-- `K(α, ζ)` is the minimal normal extension of `K` containing `K(α)` (i.e., the Galois closure
of `K(α) / K`). -/
theorem adjoin_pair_le_of_normal
    {L : IntermediateField K (AlgebraicClosure ℚ)} (hML : K⟮α⟯ ≤ L) [hnorm : Normal K L] :
    IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≤ L := by
  have : NeZero d := ⟨hd.ne_zero⟩
  have hαL : α ∈ L := hML (IntermediateField.mem_adjoin_simple_self K α)
  have hα_ne := ne_zero_of_minpoly_eq_X_pow_sub_C hd hα_pow hα_min
  set p : K[X] := Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K)
  have hsplits : (p.map (algebraMap K L)).Splits := by
    have hmin_L : minpoly K (⟨α, hαL⟩ : L) = p :=
      (minpoly.algHom_eq L.val L.val.injective ⟨α, hαL⟩).symm.trans hα_min
    rw [← hmin_L]
    exact hnorm.splits ⟨α, hαL⟩
  have hroots_map : ((p.map (algebraMap K L)).roots.map L.val) =
      (p.map (algebraMap K (AlgebraicClosure ℚ))).roots := by
    have hcomp : algebraMap K (AlgebraicClosure ℚ) = L.val.toRingHom.comp (algebraMap K L) := rfl
    have hle : ((p.map (algebraMap K L)).roots.map L.val) ≤
        (p.map (algebraMap K (AlgebraicClosure ℚ))).roots := by
      rw [hcomp, ← Polynomial.map_map]
      exact Polynomial.map_roots_le (by
        rw [Polynomial.map_map, ← hcomp]
        exact ((Polynomial.monic_X_pow_sub_C _ hd.ne_zero).map _).ne_zero)
    apply Multiset.eq_of_le_of_card_le hle
    rw [Multiset.card_map, Polynomial.splits_iff_card_roots.mp hsplits,
      (Polynomial.monic_X_pow_sub_C _ hd.ne_zero).natDegree_map,
      ← (Polynomial.monic_X_pow_sub_C _ hd.ne_zero).natDegree_map
        (algebraMap K (AlgebraicClosure ℚ))]
    exact Polynomial.card_roots' _
  have hζα_root : ζ * α ∈ (p.map (algebraMap K (AlgebraicClosure ℚ))).roots := by
    rw [Polynomial.mem_roots ((Polynomial.monic_X_pow_sub_C _ hd.ne_zero).map _).ne_zero,
      Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    change (ζ * α) ^ d - α ^ d = 0
    rw [mul_pow, hζ.pow_eq_one, one_mul, sub_self]
  rw [← hroots_map, Multiset.mem_map] at hζα_root
  obtain ⟨r, _, hr⟩ := hζα_root
  have hζαL : ζ * α ∈ L := by
    have hr' : (r : AlgebraicClosure ℚ) = ζ * α := hr
    rw [← hr']
    exact r.2
  have hζL : ζ ∈ L := by
    simpa [mul_assoc, mul_inv_cancel₀ hα_ne] using mul_mem hζαL (inv_mem hαL)
  rw [IntermediateField.adjoin_le_iff]
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with hy | hy
  · rw [hy]; exact hαL
  · rw [hy]; exact hζL

private lemma exists_unique_zmod_pow_mul_eq
    (σ : IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :
    ∃! a : ZMod d,
      (σ ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) = ζ ^ a.val * α := by
  have : NeZero d := ⟨hd.ne_zero⟩
  have hα_ne := ne_zero_of_minpoly_eq_X_pow_sub_C hd hα_pow hα_min
  have hpow : (σ ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) ^ d = α ^ d := by
    have h1 : (⟨α, mem_adjoin_pair_left K α ζ⟩ :
        IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) ^ d =
        algebraMap K _ ⟨α ^ d, hα_pow⟩ := Subtype.ext rfl
    have h2 : σ ⟨α, mem_adjoin_pair_left K α ζ⟩ ^ d = algebraMap K _ ⟨α ^ d, hα_pow⟩ := by
      rw [← map_pow, h1, AlgEquiv.commutes]
    exact congrArg Subtype.val h2
  have hquot : ((σ ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) * α⁻¹) ^ d = 1 := by
    rw [mul_pow, hpow, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hα_ne)]
  obtain ⟨m, hm_lt, hm_eq⟩ := hζ.eq_pow_of_pow_eq_one hquot
  refine ⟨(m : ZMod d), ?_, fun a ha ↦ ?_⟩
  · dsimp only
    rw [ZMod.val_cast_of_lt hm_lt, hm_eq, inv_mul_cancel_right₀ hα_ne]
  · dsimp only at ha
    have hmul : ζ ^ a.val * α = ζ ^ ((m : ZMod d).val) * α := by
      rw [← ha, ZMod.val_cast_of_lt hm_lt, hm_eq, inv_mul_cancel_right₀ hα_ne]
    exact ZMod.val_injective d
      (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt _) (mul_right_cancel₀ hα_ne hmul))

private noncomputable def transCoord
    (σ : IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) : ZMod d :=
  (exists_unique_zmod_pow_mul_eq hd hζ hα_pow hα_min σ).exists.choose

private lemma transCoord_spec
    (σ : IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :
    (σ ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) =
      ζ ^ (transCoord hd hζ hα_pow hα_min σ).val * α :=
  (exists_unique_zmod_pow_mul_eq hd hζ hα_pow hα_min σ).exists.choose_spec

private lemma transCoord_unique
    (σ : IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)))
    {a : ZMod d}
    (ha : (σ ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) = ζ ^ a.val * α) :
    a = transCoord hd hζ hα_pow hα_min σ :=
  (exists_unique_zmod_pow_mul_eq hd hζ hα_pow hα_min σ).unique ha
    (transCoord_spec hd hζ hα_pow hα_min σ)

private noncomputable def galToAffineHom :
    (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) →*
      TauCeti.AffineGroup (ZMod d) where
  toFun σ := affineModMk d (transCoord hd hζ hα_pow hα_min σ) (scaleCoord hd hζ α σ)
  map_one' := by
    have h0 : (0 : ZMod d) = transCoord hd hζ hα_pow hα_min 1 :=
      transCoord_unique hd hζ hα_pow hα_min 1 (by simp)
    rw [← h0, map_one, affineModMk_zero_one]
  map_mul' σ τ := by
    rw [affineModMk_mul, map_mul]
    congr 1
    refine (transCoord_unique hd hζ hα_pow hα_min (σ * τ) ?_).symm
    have hτα : τ ⟨α, mem_adjoin_pair_left K α ζ⟩ =
        ⟨ζ, mem_adjoin_pair_right K α ζ⟩ ^ (transCoord hd hζ hα_pow hα_min τ).val *
          ⟨α, mem_adjoin_pair_left K α ζ⟩ :=
      Subtype.ext (transCoord_spec hd hζ hα_pow hα_min τ)
    change (σ (τ ⟨α, mem_adjoin_pair_left K α ζ⟩) : AlgebraicClosure ℚ) = _
    rw [hτα, map_mul, map_pow]
    change (σ ⟨ζ, mem_adjoin_pair_right K α ζ⟩ : AlgebraicClosure ℚ) ^
          (transCoord hd hζ hα_pow hα_min τ).val *
        (σ ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) = _
    rw [scaleCoord_spec hd hζ α σ, transCoord_spec hd hζ hα_pow hα_min σ, ← pow_mul,
      ← mul_assoc, ← pow_add]
    congr 1
    have hcast : transCoord hd hζ hα_pow hα_min σ +
        transCoord hd hζ hα_pow hα_min τ * (scaleCoord hd hζ α σ : ZMod d) =
        (((scaleCoord hd hζ α σ : ZMod d).val * (transCoord hd hζ hα_pow hα_min τ).val +
          (transCoord hd hζ hα_pow hα_min σ).val : ℕ) : ZMod d) := by
      have : NeZero d := ⟨hd.ne_zero⟩
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, add_comm, mul_comm]
    rw [hcast, pow_val_natCast_eq_pow_qbar hd.ne_zero hζ]

end GaloisClosure

private def subOfLe {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {Mtilde M' : IntermediateField K (AlgebraicClosure ℚ)} (_hle : M' ≤ Mtilde) :
    IntermediateField K Mtilde where
  carrier := {x : Mtilde | (x : AlgebraicClosure ℚ) ∈ M'}
  mul_mem' := fun ha hb ↦ M'.mul_mem ha hb
  one_mem' := M'.one_mem
  add_mem' := fun ha hb ↦ M'.add_mem ha hb
  zero_mem' := M'.zero_mem
  inv_mem' := fun _ ha ↦ M'.inv_mem ha
  algebraMap_mem' := fun k ↦ M'.algebraMap_mem k

private lemma mem_subOfLe {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {Mtilde M' : IntermediateField K (AlgebraicClosure ℚ)} (hle : M' ≤ Mtilde) (x : Mtilde) :
    x ∈ subOfLe hle ↔ (x : AlgebraicClosure ℚ) ∈ M' :=
  Iff.rfl

private lemma finrank_subOfLe {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {Mtilde M' : IntermediateField K (AlgebraicClosure ℚ)} (hle : M' ≤ Mtilde) :
    Module.finrank K (subOfLe hle) = Module.finrank K M' :=
  LinearEquiv.finrank_eq
    { toFun := fun x ↦ ⟨x.1.1, (mem_subOfLe hle x.1).mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, (mem_subOfLe hle ⟨y.1, hle y.2⟩).mpr y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma subOfLe_le_subOfLe_iff {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {Mtilde M₁ M₂ : IntermediateField K (AlgebraicClosure ℚ)}
    (h₁ : M₁ ≤ Mtilde) (h₂ : M₂ ≤ Mtilde) :
    subOfLe h₁ ≤ subOfLe h₂ ↔ M₁ ≤ M₂ :=
  ⟨fun h x hx ↦ (mem_subOfLe h₂ ⟨x, h₁ hx⟩).mp (h ((mem_subOfLe h₁ ⟨x, h₁ hx⟩).mpr hx)),
    fun h x hx ↦ (mem_subOfLe h₂ x).mpr (h ((mem_subOfLe h₁ x).mp hx))⟩

private lemma subOfLe_adjoin_simple {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {Mtilde : IntermediateField K (AlgebraicClosure ℚ)} {x : AlgebraicClosure ℚ}
    (hx : x ∈ Mtilde) (hle : K⟮x⟯ ≤ Mtilde) :
    subOfLe hle = K⟮(⟨x, hx⟩ : Mtilde)⟯ := by
  refine le_antisymm (fun y hy ↦ ?_) (IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
    rw [Set.mem_singleton_iff.mp hw]
    exact (mem_subOfLe hle ⟨x, hx⟩).mpr (IntermediateField.mem_adjoin_simple_self K x))
  have hmap : K⟮x⟯ ≤ (K⟮(⟨x, hx⟩ : Mtilde)⟯).map Mtilde.val :=
    IntermediateField.adjoin_le_iff.mpr fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw]
      exact ⟨⟨x, hx⟩, IntermediateField.mem_adjoin_simple_self K _, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hmap ((mem_subOfLe hle y).mp hy)
  have hzy' : z = y := Subtype.ext hzy
  rwa [← hzy']

private lemma mem_fixingSubgroup_adjoin_simple_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    (x : E) (σ : E ≃ₐ[F] E) :
    σ ∈ (IntermediateField.adjoin F ({x} : Set E)).fixingSubgroup ↔ σ x = x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h ↦ h x (IntermediateField.mem_adjoin_simple_self F x), fun h y hy ↦ ?_⟩
  refine IntermediateField.adjoin_induction (F := F) (s := ({x} : Set E))
    (motive := fun z _ ↦ σ z = z) ?_ ?_ ?_ ?_ ?_ hy
  · intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact h
  · exact σ.commutes
  · intro a b _ _ ha hb; rw [map_add, ha, hb]
  · intro a _ ha; rw [map_inv₀, ha]
  · intro a b _ _ ha hb; rw [map_mul, ha, hb]

section SubfieldClassification

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d.Prime)
  {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ d) (hζ_deg : Module.finrank K K⟮ζ⟯ = d - 1)
  {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K)
  (hα_min : minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K))

include hd hζ hζ_deg hα_pow hα_min

private lemma galToAffineHom_bijective :
    Function.Bijective (galToAffineHom hd hζ hα_pow hα_min) := by
  have : Fact d.Prime := ⟨hd⟩
  have := finiteDimensional_adjoin_pair hd hζ hα_pow hα_min
  have := isGalois_adjoin_pair hd hζ hα_pow hα_min
  have : Fintype (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) := Fintype.ofFinite _
  have : Fintype (TauCeti.AffineGroup (ZMod d)) := Fintype.ofFinite _
  have hinj : Function.Injective (galToAffineHom hd hζ hα_pow hα_min) := by
    intro σ τ hστ
    have htr : transCoord hd hζ hα_pow hα_min σ = transCoord hd hζ hα_pow hα_min τ :=
      congrArg (fun g : TauCeti.AffineGroup (ZMod d) ↦ g.left.toAdd) hστ
    have hsc : scaleCoord hd hζ α σ = scaleCoord hd hζ α τ :=
      congrArg SemidirectProduct.right hστ
    have hα_eq : (σ ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) =
        (τ ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) := by
      rw [transCoord_spec hd hζ hα_pow hα_min, transCoord_spec hd hζ hα_pow hα_min, htr]
    have hζ_eq : (σ ⟨ζ, mem_adjoin_pair_right K α ζ⟩ : AlgebraicClosure ℚ) =
        (τ ⟨ζ, mem_adjoin_pair_right K α ζ⟩ : AlgebraicClosure ℚ) := by
      rw [scaleCoord_spec hd hζ α, scaleCoord_spec hd hζ α, hsc]
    apply AlgEquiv.ext; intro x; apply Subtype.ext
    refine IntermediateField.adjoin_induction (F := K)
      (s := ({α, ζ} : Set (AlgebraicClosure ℚ)))
      (motive := fun y hy ↦ (σ ⟨y, hy⟩ : AlgebraicClosure ℚ) =
        (τ ⟨y, hy⟩ : AlgebraicClosure ℚ)) ?_ ?_ ?_ ?_ ?_ x.2
    · intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hα_eq
      · exact hζ_eq
    · intro k; exact congrArg Subtype.val ((σ.commutes k).trans (τ.commutes k).symm)
    · intro y z hy hz hiy hiz
      change ((σ (⟨y, hy⟩ + ⟨z, hz⟩) : _) : AlgebraicClosure ℚ) =
        ((τ (⟨y, hy⟩ + ⟨z, hz⟩) : _) : AlgebraicClosure ℚ)
      rw [map_add, map_add]; exact congrArg₂ (· + ·) hiy hiz
    · intro y hy hiy
      change ((σ (⟨y, hy⟩⁻¹) : _) : AlgebraicClosure ℚ) =
        ((τ (⟨y, hy⟩⁻¹) : _) : AlgebraicClosure ℚ)
      rw [map_inv₀, map_inv₀]; exact congrArg (·⁻¹) hiy
    · intro y z hy hz hiy hiz
      change ((σ (⟨y, hy⟩ * ⟨z, hz⟩) : _) : AlgebraicClosure ℚ) =
        ((τ (⟨y, hy⟩ * ⟨z, hz⟩) : _) : AlgebraicClosure ℚ)
      rw [map_mul, map_mul]; exact congrArg₂ (· * ·) hiy hiz
  have hcard : Fintype.card (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
      IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) =
      Fintype.card (TauCeti.AffineGroup (ZMod d)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      finrank_adjoin_pair hd hζ_deg hα_pow hα_min, card_affineGroup_zmod_prime hd]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Explicit isomorphism `TauCeti.AffineGroup (ZMod d) ≃* Gal(K(α, ζ) / K)` sending `(a, b)` to
the automorphism `σ_{(a, b)}` with `σ_{(a, b)}(α) = ζ^a α` and `σ_{(a, b)}(ζ) = ζ^b`. -/
noncomputable def galEquivAffineGroup :
    TauCeti.AffineGroup (ZMod d) ≃*
      (IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ≃ₐ[K]
        IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :=
  (MulEquiv.ofBijective (galToAffineHom hd hζ hα_pow hα_min)
    (galToAffineHom_bijective hd hζ hζ_deg hα_pow hα_min)).symm

/-- Action of `galEquivAffineGroup` on `α`: `σ_{(a, b)}(α) = ζ ^ a * α`. -/
theorem galEquivAffineGroup_apply_alpha (g : TauCeti.AffineGroup (ZMod d)) :
    (galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min g
      ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) =
      ζ ^ g.left.toAdd.val * α := by
  have hinv := (MulEquiv.ofBijective _
    (galToAffineHom_bijective hd hζ hζ_deg hα_pow hα_min)).apply_symm_apply g
  rw [transCoord_spec hd hζ hα_pow hα_min]
  exact congrArg (fun x : ZMod d ↦ ζ ^ x.val * α)
    (congrArg (fun x : TauCeti.AffineGroup (ZMod d) ↦ x.left.toAdd) hinv)

/-- Action of `galEquivAffineGroup` on `ζ`: `σ_{(a, b)}(ζ) = ζ ^ b`. -/
theorem galEquivAffineGroup_apply_zeta (g : TauCeti.AffineGroup (ZMod d)) :
    (galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min g
      ⟨ζ, mem_adjoin_pair_right K α ζ⟩ : AlgebraicClosure ℚ) =
      ζ ^ (g.right : ZMod d).val := by
  have hinv := (MulEquiv.ofBijective _
    (galToAffineHom_bijective hd hζ hζ_deg hα_pow hα_min)).apply_symm_apply g
  rw [scaleCoord_spec hd hζ α]
  exact congrArg (fun x : (ZMod d)ˣ ↦ ζ ^ (x : ZMod d).val)
    (congrArg SemidirectProduct.right hinv)

private lemma galEquivAffineGroup_mem_fixingSubgroup_zeta_iff (g : TauCeti.AffineGroup (ZMod d)) :
    galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min g ∈
        (subOfLe (adjoin_zeta_le_adjoin_pair K α ζ)).fixingSubgroup ↔
      g ∈ TauCeti.affineTranslationSubgroup (ZMod d) := by
  have : Fact (1 < d) := ⟨hd.one_lt⟩
  rw [subOfLe_adjoin_simple (mem_adjoin_pair_right K α ζ) (adjoin_zeta_le_adjoin_pair K α ζ),
    mem_fixingSubgroup_adjoin_simple_iff, TauCeti.mem_affineTranslationSubgroup_iff,
    Subtype.ext_iff, galEquivAffineGroup_apply_zeta hd hζ hζ_deg hα_pow hα_min g]
  refine ⟨fun hfix ↦ Units.ext (ZMod.val_injective d <| by
    rw [Units.val_one, ZMod.val_one]
    exact hζ.pow_inj (ZMod.val_lt _) hd.one_lt (by simpa using hfix)),
    fun h1 ↦ by rw [h1, Units.val_one, ZMod.val_one, pow_one]⟩

private lemma galEquivAffineGroup_mem_fixingSubgroup_zeta_pow_mul_iff
    (k : ZMod d) (g : TauCeti.AffineGroup (ZMod d)) :
    galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min g ∈
        (subOfLe (adjoin_zeta_pow_mul_le_adjoin_pair K α ζ k.val)).fixingSubgroup ↔
      g ∈ MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) k := by
  have : NeZero d := ⟨hd.ne_zero⟩
  have hα_ne := ne_zero_of_minpoly_eq_X_pow_sub_C hd hα_pow hα_min
  have hmem : ζ ^ k.val * α ∈ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) :=
    mul_mem (pow_mem (mem_adjoin_pair_right K α ζ) k.val) (mem_adjoin_pair_left K α ζ)
  rw [subOfLe_adjoin_simple hmem (adjoin_zeta_pow_mul_le_adjoin_pair K α ζ k.val),
    mem_fixingSubgroup_adjoin_simple_iff, MulAction.mem_stabilizer_iff]
  have hact : (galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min g
      ⟨ζ ^ k.val * α, hmem⟩ : AlgebraicClosure ℚ) = ζ ^ (g • k).val * α := by
    have hsplit : (⟨ζ ^ k.val * α, hmem⟩ :
        IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) =
        ⟨ζ, mem_adjoin_pair_right K α ζ⟩ ^ k.val * ⟨α, mem_adjoin_pair_left K α ζ⟩ :=
      Subtype.ext rfl
    rw [hsplit, map_mul, map_pow]
    change (galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min g
        ⟨ζ, mem_adjoin_pair_right K α ζ⟩ : AlgebraicClosure ℚ) ^ k.val *
      (galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min g
        ⟨α, mem_adjoin_pair_left K α ζ⟩ : AlgebraicClosure ℚ) = ζ ^ (g • k).val * α
    rw [galEquivAffineGroup_apply_zeta, galEquivAffineGroup_apply_alpha, ← pow_mul, ← mul_assoc,
      ← pow_add]
    congr 1
    have hcast : g • k = (((g.right : ZMod d).val * k.val + g.left.toAdd.val : ℕ) : ZMod d) := by
      rw [TauCeti.AffineGroup.smul_def, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]
    rw [hcast, pow_val_natCast_eq_pow_qbar hd.ne_zero hζ]
  rw [Subtype.ext_iff, hact]
  exact ⟨fun heq ↦ ZMod.val_injective d
      (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ hα_ne heq)),
    fun hgk ↦ by rw [hgk]⟩

private lemma finrank_mul_card_comap_fixingSubgroup_eq
    {M' : IntermediateField K (AlgebraicClosure ℚ)}
    (hM' : M' ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :
    Module.finrank K M' *
      Nat.card ((subOfLe hM').fixingSubgroup.comap
        (galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min).toMonoidHom) = d * (d - 1) := by
  have := finiteDimensional_adjoin_pair hd hζ hα_pow hα_min
  have := isGalois_adjoin_pair hd hζ hα_pow hα_min
  let e := galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min
  have hcard : Nat.card ((subOfLe hM').fixingSubgroup.comap e.toMonoidHom) =
      Nat.card (subOfLe hM').fixingSubgroup :=
    Nat.card_congr
      { toFun := fun g ↦ ⟨e g.1, g.2⟩
        invFun := fun σ ↦ ⟨e.symm σ.1, by simp [σ.2]⟩
        left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.1)
        right_inv := fun σ ↦ Subtype.ext (e.apply_symm_apply σ.1) }
  rw [hcard, IsGalois.card_fixingSubgroup_eq_finrank, ← finrank_subOfLe hM',
    Module.finrank_mul_finrank K (subOfLe hM'), finrank_adjoin_pair hd hζ_deg hα_pow hα_min]

private lemma le_iff_comap_fixingSubgroup_le
    {M₁ M₂ : IntermediateField K (AlgebraicClosure ℚ)}
    (h₁ : M₁ ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)))
    (h₂ : M₂ ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :
    M₁ ≤ M₂ ↔
      (subOfLe h₂).fixingSubgroup.comap
          (galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min).toMonoidHom ≤
        (subOfLe h₁).fixingSubgroup.comap
          (galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min).toMonoidHom := by
  have := finiteDimensional_adjoin_pair hd hζ hα_pow hα_min
  have := isGalois_adjoin_pair hd hζ hα_pow hα_min
  let e := galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min
  rw [← subOfLe_le_subOfLe_iff h₁ h₂, ← IsGalois.intermediateFieldEquivSubgroup.map_rel_iff]
  change (subOfLe h₂).fixingSubgroup ≤ (subOfLe h₁).fixingSubgroup ↔ _
  refine ⟨fun h _ hg ↦ h hg, fun h σ hσ ↦ ?_⟩
  have h1 : e.symm σ ∈ (subOfLe h₂).fixingSubgroup.comap e.toMonoidHom := by
    change e (e.symm σ) ∈ (subOfLe h₂).fixingSubgroup
    rw [e.apply_symm_apply]; exact hσ
  have h2 : e (e.symm σ) ∈ (subOfLe h₁).fixingSubgroup := h h1
  rwa [e.apply_symm_apply] at h2

/-- **Lemma 4.3(1) (`\label{Sanosan3}`(1))**: for any prime `d` (including `d = 2`), `K(ζ)` is the
unique intermediate field of `K(α, ζ) / K` of degree `d - 1` over `K`. -/
theorem unique_intermediateField_finrank_sub_one
    {M' : IntermediateField K (AlgebraicClosure ℚ)}
    (hM' : M' ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :
    Module.finrank K M' = d - 1 ↔ M' = K⟮ζ⟯ := by
  let e := galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min
  let H := (subOfLe hM').fixingSubgroup.comap e.toMonoidHom
  have hmul : Module.finrank K M' * Nat.card H = d * (d - 1) :=
    finrank_mul_card_comap_fixingSubgroup_eq hd hζ hζ_deg hα_pow hα_min hM'
  have hKζ_sub : (subOfLe (adjoin_zeta_le_adjoin_pair K α ζ)).fixingSubgroup.comap e.toMonoidHom =
      TauCeti.affineTranslationSubgroup (ZMod d) :=
    Subgroup.ext (galEquivAffineGroup_mem_fixingSubgroup_zeta_iff hd hζ hζ_deg hα_pow hα_min)
  refine ⟨fun hdeg ↦ ?_, fun h ↦ h ▸ hζ_deg⟩
  have hcardH : Nat.card H = d :=
    mul_left_cancel₀ (Nat.sub_pos_of_lt hd.one_lt).ne' (by rw [hdeg] at hmul; linarith)
  have hH_eq : H =
      (subOfLe (adjoin_zeta_le_adjoin_pair K α ζ)).fixingSubgroup.comap e.toMonoidHom :=
    ((unique_subgroup_card_eq_prime hd H).mp hcardH).trans hKζ_sub.symm
  exact le_antisymm
    ((le_iff_comap_fixingSubgroup_le hd hζ hζ_deg hα_pow hα_min hM' _).mpr hH_eq.ge)
    ((le_iff_comap_fixingSubgroup_le hd hζ hζ_deg hα_pow hα_min _ hM').mpr hH_eq.le)

/-- **Lemma 4.3(2) (`\label{Sanosan3}`(2))**: for any prime `d` (including `d = 2`), an
intermediate field `M'` of `K(α, ζ) / K` has degree `d` over `K` if and only if
`M' = K(ζ ^ k * α)` for some `k : Fin d`. -/
theorem intermediateField_finrank_eq_prime_iff
    {M' : IntermediateField K (AlgebraicClosure ℚ)}
    (hM' : M' ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))) :
    Module.finrank K M' = d ↔ ∃ k : Fin d, M' = K⟮ζ ^ (k : ℕ) * α⟯ := by
  have : NeZero d := ⟨hd.ne_zero⟩
  let e := galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min
  let H := (subOfLe hM').fixingSubgroup.comap e.toMonoidHom
  have hmul : Module.finrank K M' * Nat.card H = d * (d - 1) :=
    finrank_mul_card_comap_fixingSubgroup_eq hd hζ hζ_deg hα_pow hα_min hM'
  constructor
  · intro hdeg
    have hcardH : Nat.card H = d - 1 := by
      rw [hdeg] at hmul
      exact mul_left_cancel₀ hd.ne_zero hmul
    obtain ⟨k, hk⟩ := (subgroup_card_eq_sub_one_iff hd H).mp hcardH
    have hk_sub : (subOfLe (adjoin_zeta_pow_mul_le_adjoin_pair K α ζ k.val)).fixingSubgroup.comap
        e.toMonoidHom = MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) k :=
      Subgroup.ext (galEquivAffineGroup_mem_fixingSubgroup_zeta_pow_mul_iff
        hd hζ hζ_deg hα_pow hα_min k)
    have hH_eq := hk.trans hk_sub.symm
    exact ⟨⟨k.val, ZMod.val_lt k⟩, le_antisymm
      ((le_iff_comap_fixingSubgroup_le hd hζ hζ_deg hα_pow hα_min hM' _).mpr hH_eq.ge)
      ((le_iff_comap_fixingSubgroup_le hd hζ hζ_deg hα_pow hα_min _ hM').mpr hH_eq.le)⟩
  · rintro ⟨k, rfl⟩
    let kz : ZMod d := (k : ℕ)
    have hval : kz.val = (k : ℕ) := ZMod.val_cast_of_lt k.isLt
    have hk_sub : H = MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) kz :=
      Subgroup.ext fun g ↦ by
        simpa [H, hval] using galEquivAffineGroup_mem_fixingSubgroup_zeta_pow_mul_iff
          hd hζ hζ_deg hα_pow hα_min kz g
    rw [hk_sub, card_stabilizer_affineGroup_zmod hd kz] at hmul
    exact mul_right_cancel₀ (Nat.sub_pos_of_lt hd.one_lt).ne' hmul

/-- **Lemma 4.3(3) (`\label{Sanosan3}`(3))**: for any prime `d` (including `d = 2`), every
intermediate field `M'` of `K(α, ζ) / K` with `¬ d ∣ [M' : K]` is contained in `K(ζ)`. -/
theorem le_adjoin_zeta_of_not_dvd_finrank
    {M' : IntermediateField K (AlgebraicClosure ℚ)}
    (hM' : M' ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)))
    (hndvd : ¬ d ∣ Module.finrank K M') :
    M' ≤ K⟮ζ⟯ := by
  let e := galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min
  let H := (subOfLe hM').fixingSubgroup.comap e.toMonoidHom
  have hmul : Module.finrank K M' * Nat.card H = d * (d - 1) :=
    finrank_mul_card_comap_fixingSubgroup_eq hd hζ hζ_deg hα_pow hα_min hM'
  have hdvdH : d ∣ Nat.card H := (hd.dvd_mul.mp ⟨d - 1, hmul⟩).resolve_left hndvd
  have hle_H := affineTranslationSubgroup_le_of_dvd_card hd hdvdH
  have hKζ_sub : (subOfLe (adjoin_zeta_le_adjoin_pair K α ζ)).fixingSubgroup.comap e.toMonoidHom =
      TauCeti.affineTranslationSubgroup (ZMod d) :=
    Subgroup.ext (galEquivAffineGroup_mem_fixingSubgroup_zeta_iff hd hζ hζ_deg hα_pow hα_min)
  exact (le_iff_comap_fixingSubgroup_le hd hζ hζ_deg hα_pow hα_min hM'
    (adjoin_zeta_le_adjoin_pair K α ζ)).mpr (hKζ_sub.symm ▸ hle_H)

/-- **Lemma 4.3(4) (`\label{Sanosan3}`(4))**: for any prime `d` (including `d = 2`), every
intermediate field `M'` of `K(α, ζ) / K` with `d ∣ [M' : K]` contains `K(ζ ^ k * α)` for some
`k : Fin d`. -/
theorem exists_adjoin_zeta_pow_mul_le_of_dvd_finrank
    {M' : IntermediateField K (AlgebraicClosure ℚ)}
    (hM' : M' ≤ IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)))
    (hdvd : d ∣ Module.finrank K M') :
    ∃ k : Fin d, K⟮ζ ^ (k : ℕ) * α⟯ ≤ M' := by
  have : NeZero d := ⟨hd.ne_zero⟩
  let e := galEquivAffineGroup hd hζ hζ_deg hα_pow hα_min
  let H := (subOfLe hM').fixingSubgroup.comap e.toMonoidHom
  have hmul : Module.finrank K M' * Nat.card H = d * (d - 1) :=
    finrank_mul_card_comap_fixingSubgroup_eq hd hζ hζ_deg hα_pow hα_min hM'
  have hndvdH : ¬ d ∣ Nat.card H := by
    rintro ⟨m₂, hm₂⟩
    obtain ⟨m₁, hm₁⟩ := hdvd
    have hdvd_sub : d ∣ d - 1 := ⟨m₁ * m₂, mul_left_cancel₀ hd.ne_zero <| by
      calc d * (d - 1) = Module.finrank K M' * Nat.card H := hmul.symm
        _ = (d * m₁) * (d * m₂) := by rw [hm₁, hm₂]
        _ = d * (d * (m₁ * m₂)) := by ring⟩
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hd.one_lt) hdvd_sub
    have := hd.one_lt
    omega
  obtain ⟨H', hH'_card, hle_H'⟩ := exists_subgroup_card_sub_one_ge_of_not_dvd_card hd hndvdH
  obtain ⟨k, rfl⟩ := (subgroup_card_eq_sub_one_iff hd H').mp hH'_card
  have hk_sub : (subOfLe (adjoin_zeta_pow_mul_le_adjoin_pair K α ζ k.val)).fixingSubgroup.comap
      e.toMonoidHom = MulAction.stabilizer (TauCeti.AffineGroup (ZMod d)) k :=
    Subgroup.ext (galEquivAffineGroup_mem_fixingSubgroup_zeta_pow_mul_iff
      hd hζ hζ_deg hα_pow hα_min k)
  exact ⟨⟨k.val, ZMod.val_lt k⟩,
    (le_iff_comap_fixingSubgroup_le hd hζ hζ_deg hα_pow hα_min
      (adjoin_zeta_pow_mul_le_adjoin_pair K α ζ k.val) hM').mpr (hk_sub.symm ▸ hle_H')⟩

end SubfieldClassification

private lemma finrank_restrictScalars_adjoin_eq
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (α a : AlgebraicClosure ℚ) :
    Module.finrank ((K⟮α⟯).restrictScalars ℚ) ((K⟮α⟯).restrictScalars ℚ)⟮a⟯ =
      Module.finrank K⟮α⟯ K⟮α⟯⟮a⟯ := by
  let M : IntermediateField ℚ (AlgebraicClosure ℚ) := (K⟮α⟯).restrictScalars ℚ
  have haM := isIntegral_over_field M a
  have haMK : IsIntegral K⟮α⟯ a := (isIntegral_over_field K a).tower_top
  rw [IntermediateField.adjoin.finrank haM, IntermediateField.adjoin.finrank haMK]
  let e : M ≃+* K⟮α⟯ := RingEquiv.refl _
  have hirr : Irreducible ((minpoly M a).map e.toRingHom) := by
    have h := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e).toMulEquiv).mpr
      (minpoly.irreducible haM)
    rwa [show (Polynomial.mapEquiv e).toMulEquiv (minpoly M a) =
      (minpoly M a).map e.toRingHom from rfl] at h
  have hmin : minpoly K⟮α⟯ a = (minpoly M a).map e.toRingHom :=
    (minpoly.eq_of_irreducible_of_monic hirr
      (by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact minpoly.aeval M a)
      ((minpoly.monic haM).map e.toRingHom)).symm
  rw [hmin, (minpoly.monic haM).natDegree_map]

private lemma finrank_tower_comm
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (α a : AlgebraicClosure ℚ) :
    Module.finrank K K⟮a⟯ * Module.finrank K⟮a⟯ K⟮a⟯⟮α⟯ =
      Module.finrank K K⟮α⟯ * Module.finrank K⟮α⟯ K⟮α⟯⟮a⟯ := by
  have hsub : (K⟮a⟯⟮α⟯).toSubfield = (K⟮α⟯⟮a⟯).toSubfield := by
    rw [adjoin_simple_adjoin_simple_toSubfield K a α,
      adjoin_simple_adjoin_simple_toSubfield K α a, Set.pair_comm]
  let e : K⟮a⟯⟮α⟯ ≃ₗ[K] K⟮α⟯⟮a⟯ :=
    { toFun := fun x ↦ ⟨x.1, show x.1 ∈ (K⟮α⟯⟮a⟯).toSubfield by rw [← hsub]; exact x.2⟩
      invFun := fun x ↦ ⟨x.1, show x.1 ∈ (K⟮a⟯⟮α⟯).toSubfield by rw [hsub]; exact x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [Module.finrank_mul_finrank K K⟮a⟯ K⟮a⟯⟮α⟯,
    Module.finrank_mul_finrank K K⟮α⟯ K⟮α⟯⟮a⟯, LinearEquiv.finrank_eq e]

/-- **Lemma 4.4(1) (`\label{Sanosan1}`(1))**: if `d` is prime, `α ^ d ∈ K`,
`minpoly K α = X ^ d - C (α ^ d)`, and `[M(a) : M] < [K(a) : K]` where `M = K(α)`, then
`d ∣ [K(a) : K]`. -/
theorem dvd_finrank_adjoin_of_lt
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {d : ℕ} (hd : d.Prime)
    {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K)
    (hα_min : minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K))
    {a : AlgebraicClosure ℚ}
    (hlt : Module.finrank ((K⟮α⟯).restrictScalars ℚ) ((K⟮α⟯).restrictScalars ℚ)⟮a⟯ <
      Module.finrank K K⟮a⟯) :
    d ∣ Module.finrank K K⟮a⟯ := by
  have hcomm := finrank_tower_comm K α a
  rw [(minpoly_eq_X_pow_sub_C_iff_finrank_eq hd.ne_zero hα_pow).mp hα_min,
    ← finrank_restrictScalars_adjoin_eq K α a] at hcomm
  by_contra hndvd
  have hdvd_s := (hd.coprime_iff_not_dvd.mpr hndvd).symm.dvd_of_dvd_mul_left
    ⟨Module.finrank K⟮a⟯ K⟮a⟯⟮α⟯, hcomm.symm⟩
  have : FiniteDimensional ((K⟮α⟯).restrictScalars ℚ) ((K⟮α⟯).restrictScalars ℚ)⟮a⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_over_field _ a)
  have := Nat.le_of_dvd Module.finrank_pos hdvd_s
  omega

private lemma prod_X_sub_C_coeff_mem {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (L : IntermediateField K (AlgebraicClosure ℚ))
    {s : Multiset (AlgebraicClosure ℚ)} (hs : ∀ r ∈ s, r ∈ L) (i : ℕ) :
    ((s.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod).coeff i ∈ L := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs
    · exact one_mem L
    · exact zero_mem L
  | cons r t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul]
    have hr : r ∈ L := hs r (Multiset.mem_cons_self r t)
    have ht : ∀ x ∈ t, x ∈ L := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    refine sub_mem ?_ (mul_mem hr (ih ht i))
    cases i with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero]
      exact zero_mem L
    | succ j =>
      rw [Polynomial.coeff_X_mul]
      exact ih ht j

/-- **Lemma 4.4(2) (`\label{Sanosan1}`(2))**: under the hypotheses of Proposition `\ref{Sanosan}`,
the prime `d` divides `[K(α, ζ) ∩ K(a) : K]`. -/
theorem dvd_finrank_inf_adjoin_of_lt
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {N d : ℕ} (hd : d.Prime) (hNd : N < d)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ d) (hζ_deg : Module.finrank K K⟮ζ⟯ = d - 1)
    {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K)
    (hα_min : minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K))
    {a : AlgebraicClosure ℚ}
    (ha : a ∈ Height.boundedDegreeSet ((K⟮α⟯).restrictScalars ℚ) N)
    (hlt : Module.finrank ((K⟮α⟯).restrictScalars ℚ) ((K⟮α⟯).restrictScalars ℚ)⟮a⟯ <
      Module.finrank K K⟮a⟯) :
    d ∣ Module.finrank K
      ((IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ)) ⊓ K⟮a⟯ :
        IntermediateField K (AlgebraicClosure ℚ))) := by
  have : NeZero d := ⟨hd.ne_zero⟩
  by_contra hndvd
  set Mtilde := IntermediateField.adjoin K ({α, ζ} : Set (AlgebraicClosure ℚ))
  have hinf_le : Mtilde ⊓ K⟮a⟯ ≤ K⟮ζ⟯ :=
    le_adjoin_zeta_of_not_dvd_finrank hd hζ hζ_deg hα_pow hα_min inf_le_left hndvd
  have hα_ne := ne_zero_of_minpoly_eq_X_pow_sub_C hd hα_pow hα_min
  have hint_Ka : IsIntegral K⟮a⟯ α := (isIntegral_over_field K α).tower_top
  set f : (K⟮a⟯)[X] := minpoly K⟮a⟯ α
  let q_Ka : (K⟮a⟯)[X] :=
    Polynomial.X ^ d - Polynomial.C ⟨α ^ d, K⟮a⟯.algebraMap_mem ⟨α ^ d, hα_pow⟩⟩
  have hf_dvd_q : f ∣ q_Ka := minpoly.dvd K⟮a⟯ α (by simp [q_Ka, map_sub, map_pow])
  let f_bar : (AlgebraicClosure ℚ)[X] := f.map (algebraMap K⟮a⟯ (AlgebraicClosure ℚ))
  have hf_bar_monic : f_bar.Monic := (minpoly.monic hint_Ka).map _
  have hf_bar_prod : f_bar = (f_bar.roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod :=
    (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf_bar_monic
      (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits f_bar))).symm
  have hroots_mem : ∀ r ∈ f_bar.roots, r ∈ Mtilde := by
    intro r hr
    have hr_root := (Polynomial.mem_roots hf_bar_monic.ne_zero).mp hr
    obtain ⟨u, hu⟩ : f_bar ∣
        (Polynomial.X ^ d - Polynomial.C (α ^ d) : (AlgebraicClosure ℚ)[X]) := by
      simpa [f_bar, q_Ka] using
        Polynomial.map_dvd (algebraMap K⟮a⟯ (AlgebraicClosure ℚ)) hf_dvd_q
    have hr_pow : r ^ d = α ^ d := by
      have hev := congrArg (Polynomial.eval r) hu
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_mul, hr_root.eq_zero, zero_mul] at hev
      exact sub_eq_zero.mp hev
    have hquot : (r * α⁻¹) ^ d = 1 := by
      rw [mul_pow, hr_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero d hα_ne)]
    obtain ⟨m, _, hm⟩ := hζ.eq_pow_of_pow_eq_one hquot
    rw [show r = ζ ^ m * α by rw [hm, inv_mul_cancel_right₀ hα_ne]]
    exact mul_mem (pow_mem (mem_adjoin_pair_right K α ζ) m) (mem_adjoin_pair_left K α ζ)
  have hf_coeff_mem (i : ℕ) : (f.coeff i : AlgebraicClosure ℚ) ∈ K⟮ζ⟯ :=
    hinf_le ⟨by
      have hcoeff : f_bar.coeff i = (f.coeff i : AlgebraicClosure ℚ) := by simp [f_bar]
      rw [← hcoeff, hf_bar_prod]
      exact prod_X_sub_C_coeff_mem Mtilde hroots_mem i, (f.coeff i).2⟩
  let g : (K⟮ζ⟯)[X] := ∑ i ∈ Finset.range (f.natDegree + 1),
    Polynomial.monomial i ⟨(f.coeff i : AlgebraicClosure ℚ), hf_coeff_mem i⟩
  have hg_map : g.map (algebraMap K⟮ζ⟯ (AlgebraicClosure ℚ)) = f_bar := by
    dsimp only [g, f_bar]
    rw [Polynomial.map_sum]
    conv_rhs => rw [Polynomial.as_sum_range f, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.map_monomial, Polynomial.map_monomial]; rfl
  have hg_aeval : Polynomial.aeval α g = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hg_map, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact minpoly.aeval K⟮a⟯ α
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf_bar_monic.ne_zero (by rw [← hg_map, hg0, Polynomial.map_zero])
  have hg_deg : g.natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective
        (algebraMap K⟮ζ⟯ (AlgebraicClosure ℚ)).injective g, hg_map,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K⟮a⟯ (AlgebraicClosure ℚ)).injective f]
  have hfin_Ka_α : Module.finrank K⟮a⟯ K⟮a⟯⟮α⟯ = d := by
    rw [IntermediateField.adjoin.finrank hint_Ka]
    refine le_antisymm
      ((Polynomial.natDegree_le_of_dvd hf_dvd_q
        (Polynomial.monic_X_pow_sub_C _ hd.ne_zero).ne_zero).trans_eq
        (Polynomial.natDegree_X_pow_sub_C _))
      ?_
    have hd_eq := finrank_adjoin_zeta_adjoin_pair hd hζ_deg hα_pow hα_min
    rw [IntermediateField.adjoin.finrank (isIntegral_over_field K α).tower_top] at hd_eq
    rw [← hd_eq, ← hg_deg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K⟮ζ⟯ α hg_aeval) hg_ne
  obtain ⟨t, ht⟩ := dvd_finrank_adjoin_of_lt hd hα_pow hα_min hlt
  have : FiniteDimensional K K⟮a⟯ :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_over_field K a)
  have ht_pos : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ Module.finrank_pos (R := K) (M := K⟮a⟯))
  have hcomm := finrank_tower_comm K α a
  rw [ht, hfin_Ka_α, (minpoly_eq_X_pow_sub_C_iff_finrank_eq hd.ne_zero hα_pow).mp hα_min,
    ← finrank_restrictScalars_adjoin_eq K α a] at hcomm
  have hs_eq : Module.finrank ((K⟮α⟯).restrictScalars ℚ) ((K⟮α⟯).restrictScalars ℚ)⟮a⟯ = d * t :=
    mul_left_cancel₀ hd.ne_zero (by linarith)
  have hs_lt_d : Module.finrank ((K⟮α⟯).restrictScalars ℚ) ((K⟮α⟯).restrictScalars ℚ)⟮a⟯ < d :=
    lt_of_le_of_lt (Height.mem_boundedDegreeSet.mp ha) hNd
  have := Nat.le_mul_of_pos_right d ht_pos
  omega

/-- **Proposition 4.2 (`\label{Sanosan}`)**: let `d > N` be a prime, let `ζ` be a primitive `d`-th
root of unity with `[K(ζ) : K] = d - 1`, let `α ∈ ℚ̄` satisfy `α ^ d ∈ K` and
`minpoly K α = X ^ d - C (α ^ d)`, and set `M = K(α)`. For any `a ∈ M^(N)` (which in particular
implies `1 ≤ N`) with `[M(a) : M] < [K(a) : K]`, there exists `k < d` such that
`K(ζ ^ k * α) ≤ K(a)`. -/
theorem exists_zeta_pow_mul_adjoin_le
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {N d : ℕ} (hd : d.Prime) (hNd : N < d)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ d) (hζ_deg : Module.finrank K K⟮ζ⟯ = d - 1)
    {α : AlgebraicClosure ℚ} (hα_pow : α ^ d ∈ K)
    (hα_min : minpoly K α = Polynomial.X ^ d - Polynomial.C (⟨α ^ d, hα_pow⟩ : K))
    {a : AlgebraicClosure ℚ}
    (ha : a ∈ Height.boundedDegreeSet ((K⟮α⟯).restrictScalars ℚ) N)
    (hlt : Module.finrank ((K⟮α⟯).restrictScalars ℚ) ((K⟮α⟯).restrictScalars ℚ)⟮a⟯ <
      Module.finrank K K⟮a⟯) :
    ∃ k < d, K⟮ζ ^ k * α⟯ ≤ K⟮a⟯ := by
  have hdvd := dvd_finrank_inf_adjoin_of_lt hd hNd hζ hζ_deg hα_pow hα_min ha hlt
  obtain ⟨k, hk⟩ := exists_adjoin_zeta_pow_mul_le_of_dvd_finrank
    hd hζ hζ_deg hα_pow hα_min inf_le_left hdvd
  exact ⟨k.val, k.isLt, hk.trans inf_le_right⟩

end RadicalGalois

end Papers.arxiv_2308_03981
