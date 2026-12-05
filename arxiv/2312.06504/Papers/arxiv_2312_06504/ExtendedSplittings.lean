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

public import Papers.arxiv_2312_06504.QuantumDuadic

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Extended Splittings of Duadic Constacyclic Codes (Theorem `\ref{T:4}`)

This module formalizes the extended-splitting construction and Theorem `\ref{T:4}` from Section 4.1
of `arXiv:2312.06504v1`:

* **Extended splitting lift (`extShiftCoeff`, `extBaseU0`, `extLiftTMap`, `extLiftUMap`, `extLiftT`,
  `extLiftU`, `extSplitX`, `extSplitSet`)**: lifting a splitting (or trivial splitting)
  `(T₀, T₁, T₂)` of `Ω_a(n₁)` and a splitting `(U₀, U₁, U₂)` of `Ω_a(n₂)` to `Ω_a(n₁ * n₂)`,
  with the second-component preimage lift `extLiftU` and first-component shifted lift `extLiftT`.
* **Theorem `\ref{T:4}`** (`extSplit_isSplitting_of_card_eq_one`, `extSplit_isSplitting_negTwo`):
  lifting `(T₀, T₁, T₂)` and `(U₀, U₁, U₂)` whenever `|U₀| = 1` (forced automatically when
  `b = -2` and `gcd(n₂, 2^(2j-1)+1) = 1`) produces a `μ_b`-splitting `(S₀, S₁, S₂)` of
  `Ω_a(n₁ * n₂)` with `|S₀| = |T₀|` and `|S_k| = |T_k| + n₁ |U_k|`.

## Main declarations

* `Papers.arxiv_2312_06504.extShiftCoeff`, `extBaseU0`, `extLiftTMap`, `extLiftUMap`,
  `extLiftT`, `extLiftU`, `extSplitX`, `extSplitSet`
* `Papers.arxiv_2312_06504.extSplit_isSplitting_of_card_eq_one`,
  `Papers.arxiv_2312_06504.extSplit_isSplitting_negTwo`

## Source correspondence

* Section 4.1: Extended splitting construction and `Theorem \ref{T:4}`.
* See `DegenerateFamilies.lean` for `Theorem \ref{T:5}`, `Corollary \ref{C:Q2}`, and
  `Corollary \ref{C:4}`, and `ExtendedSplittingErrata.lean` for Erratum 3 and Erratum 4.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Extended splitting lift maps and sets -/

section ExtendedSplittingDefs

/-- Shift coefficient `1` (when `a = 1`, i.e. `orderOf a = 1`, or `n₂ ≡ 1 mod 3`) or `2`
(otherwise) in the first component of an extended splitting. -/
noncomputable def extShiftCoeff (a : GF4ˣ) (n₂ : ℕ) : ℕ :=
  if orderOf a = 1 ∨ n₂ % 3 = 1 then 1 else 2

/-- Definitional unfolding of `extShiftCoeff`. -/
theorem extShiftCoeff_def (a : GF4ˣ) (n₂ : ℕ) :
    extShiftCoeff a n₂ = if orderOf a = 1 ∨ n₂ % 3 = 1 then 1 else 2 := rfl

/-- The canonical fixed element `u₀ ∈ Ω_a(n₂)` divisible by `n₂`. -/
noncomputable def extBaseU0 (a : GF4ˣ) (n₂ : ℕ) : ZMod (orderOf a * n₂) :=
  ((extShiftCoeff a n₂ * n₂ : ℕ) : ZMod (orderOf a * n₂))

/-- Definitional unfolding of `extBaseU0`. -/
theorem extBaseU0_def (a : GF4ˣ) (n₂ : ℕ) :
    extBaseU0 a n₂ = ((extShiftCoeff a n₂ * n₂ : ℕ) : ZMod (orderOf a * n₂)) := rfl

/-- First-component embedding `i ↦ (extShiftCoeff a n₂ * i.val * n₂) mod (t * n₁ * n₂)`. -/
noncomputable def extLiftTMap (n₁ n₂ : ℕ) (a : GF4ˣ) (i : ZMod (orderOf a * n₁)) :
    ZMod (orderOf a * (n₁ * n₂)) :=
  ((extShiftCoeff a n₂ * i.val * n₂ : ℕ) : ZMod (orderOf a * (n₁ * n₂)))

/-- Definitional unfolding of `extLiftTMap`. -/
theorem extLiftTMap_def (n₁ n₂ : ℕ) (a : GF4ˣ) (i : ZMod (orderOf a * n₁)) :
    extLiftTMap n₁ n₂ a i =
      ((extShiftCoeff a n₂ * i.val * n₂ : ℕ) : ZMod (orderOf a * (n₁ * n₂))) := rfl

/-- Second-component lift `(i, j) ↦ i.val + j * (t * n₂)` modulo `t * n₁ * n₂`. -/
noncomputable def extLiftUMap (n₁ n₂ : ℕ) (a : GF4ˣ) (i : ZMod (orderOf a * n₂)) (j : ℕ) :
    ZMod (orderOf a * (n₁ * n₂)) :=
  ((i.val + j * (orderOf a * n₂) : ℕ) : ZMod (orderOf a * (n₁ * n₂)))

/-- Definitional unfolding of `extLiftUMap`. -/
theorem extLiftUMap_def (n₁ n₂ : ℕ) (a : GF4ˣ) (i : ZMod (orderOf a * n₂)) (j : ℕ) :
    extLiftUMap n₁ n₂ a i j =
      ((i.val + j * (orderOf a * n₂) : ℕ) : ZMod (orderOf a * (n₁ * n₂))) := rfl

/-- First-component lifted set `{extLiftTMap i : i ∈ T}`. -/
noncomputable def extLiftT (n₁ n₂ : ℕ) (a : GF4ˣ) (T : Finset (ZMod (orderOf a * n₁))) :
    Finset (ZMod (orderOf a * (n₁ * n₂))) :=
  T.image (extLiftTMap n₁ n₂ a)

/-- Definitional unfolding of `extLiftT`. -/
theorem extLiftT_def (n₁ n₂ : ℕ) (a : GF4ˣ) (T : Finset (ZMod (orderOf a * n₁))) :
    extLiftT n₁ n₂ a T = T.image (extLiftTMap n₁ n₂ a) := rfl

/-- Second-component preimage lift `{i + j * (t * n₂) : i ∈ U, 0 ≤ j < n₁}`. -/
noncomputable def extLiftU (n₁ n₂ : ℕ) (a : GF4ˣ) (U : Finset (ZMod (orderOf a * n₂))) :
    Finset (ZMod (orderOf a * (n₁ * n₂))) :=
  (U ×ˢ Finset.range n₁).image fun p ↦ extLiftUMap n₁ n₂ a p.1 p.2

/-- Definitional unfolding of `extLiftU`. -/
theorem extLiftU_def (n₁ n₂ : ℕ) (a : GF4ˣ) (U : Finset (ZMod (orderOf a * n₂))) :
    extLiftU n₁ n₂ a U =
      (U ×ˢ Finset.range n₁).image fun p ↦ extLiftUMap n₁ n₂ a p.1 p.2 := rfl

/-- Fixed component `S₀` of an extended splitting. -/
noncomputable def extSplitX (n₁ n₂ : ℕ) (a : GF4ˣ) (T₀ : Finset (ZMod (orderOf a * n₁))) :
    Finset (ZMod (orderOf a * (n₁ * n₂))) :=
  extLiftT n₁ n₂ a T₀

/-- Definitional unfolding of `extSplitX`. -/
theorem extSplitX_def (n₁ n₂ : ℕ) (a : GF4ˣ) (T₀ : Finset (ZMod (orderOf a * n₁))) :
    extSplitX n₁ n₂ a T₀ = extLiftT n₁ n₂ a T₀ := rfl

/-- Non-fixed component `S_k` (`k = 1, 2`) of an extended splitting. -/
noncomputable def extSplitSet (n₁ n₂ : ℕ) (a : GF4ˣ) (T : Finset (ZMod (orderOf a * n₁)))
    (U : Finset (ZMod (orderOf a * n₂))) : Finset (ZMod (orderOf a * (n₁ * n₂))) :=
  extLiftT n₁ n₂ a T ∪ extLiftU n₁ n₂ a U

/-- Definitional unfolding of `extSplitSet`. -/
theorem extSplitSet_def (n₁ n₂ : ℕ) (a : GF4ˣ) (T : Finset (ZMod (orderOf a * n₁)))
    (U : Finset (ZMod (orderOf a * n₂))) :
    extSplitSet n₁ n₂ a T U = extLiftT n₁ n₂ a T ∪ extLiftU n₁ n₂ a U := rfl

/-- `extShiftCoeff a n₂` is either `1` or `2`. -/
theorem extShiftCoeff_eq_one_or_two (a : GF4ˣ) (n₂ : ℕ) :
    extShiftCoeff a n₂ = 1 ∨ extShiftCoeff a n₂ = 2 := by
  rw [extShiftCoeff_def]
  split_ifs
  · left; rfl
  · right; rfl

/-- `extShiftCoeff a n₂` is coprime to any odd natural number. -/
theorem extShiftCoeff_coprime {m : ℕ} (hm : Odd m) (a : GF4ˣ) (n₂ : ℕ) :
    Nat.Coprime (extShiftCoeff a n₂) m := by
  rcases extShiftCoeff_eq_one_or_two a n₂ with hc | hc <;> rw [hc]
  · exact Nat.coprime_one_left m
  · exact hm.coprime_two_left

/-- `orderOf a * n` is odd whenever `n` is odd. -/
theorem odd_orderOf_mul {n : ℕ} (hn : Odd n) (a : GF4ˣ) : Odd (orderOf a * n) := by
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht <;> rw [ht]
  · simpa using hn
  · exact (by decide : Odd 3).mul hn

/-- Divisibility `orderOf a * n₂ ∣ orderOf a * (n₁ * n₂)`. -/
theorem dvd_mul_mid (n₁ n₂ : ℕ) (a : GF4ˣ) :
    orderOf a * n₂ ∣ orderOf a * (n₁ * n₂) :=
  ⟨n₁, by ring⟩

/-- Powers of a root `α` satisfying `α ^ m = 1` depend only on the exponent modulo `m`. -/
theorem pow_eq_pow_of_modEq {K : Type*} [Monoid K] {α : K} {m x y : ℕ}
    (hα : α ^ m = 1) (h : x ≡ y [MOD m]) : α ^ x = α ^ y := by
  calc
    α ^ x = α ^ (m * (x / m) + x % m) := by rw [Nat.div_add_mod]
    _ = (α ^ m) ^ (x / m) * α ^ (x % m) := by rw [pow_add, pow_mul]
    _ = α ^ (x % m) := by rw [hα, one_pow, one_mul]
    _ = α ^ (y % m) := by rw [h]
    _ = (α ^ m) ^ (y / m) * α ^ (y % m) := by rw [hα, one_pow, one_mul]
    _ = α ^ (m * (y / m) + y % m) := by rw [pow_add, pow_mul]
    _ = α ^ y := by rw [Nat.div_add_mod]

/-- Membership in `extLiftU` is characterized by projection under `ZMod.castHom`. -/
theorem mem_extLiftU_iff {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (a : GF4ˣ)
    {U : Finset (ZMod (orderOf a * n₂))} {x : ZMod (orderOf a * (n₁ * n₂))} :
    x ∈ extLiftU n₁ n₂ a U ↔
      ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) x ∈ U := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂ a
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁ hn₂) a
  rw [extLiftU_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j⟩, hij, rfl⟩
    rw [Finset.mem_product] at hij
    rw [extLiftUMap_def, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      add_zero, ZMod.natCast_zmod_val]
    exact hij.1
  · intro hx
    let i := ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) x
    let j := x.val / (orderOf a * n₂)
    have hj_lt : j < n₁ := by
      dsimp only [j]
      rw [Nat.div_lt_iff_lt_mul hne₂.pos]
      calc x.val < orderOf a * (n₁ * n₂) := x.val_lt
        _ = n₁ * (orderOf a * n₂) := by ring
    refine ⟨(i, j), Finset.mem_product.mpr ⟨hx, Finset.mem_range.mpr hj_lt⟩, ?_⟩
    apply ZMod.val_injective
    have hi_val : i.val = x.val % (orderOf a * n₂) := by
      change (ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) x).val = _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
    have hlt_sum : i.val + j * (orderOf a * n₂) < orderOf a * (n₁ * n₂) := by
      have hi_lt : i.val < orderOf a * n₂ := i.val_lt
      have hmul_eq : orderOf a * (n₁ * n₂) = (orderOf a * n₂) * n₁ := by ring
      rw [hmul_eq]
      nlinarith
    rw [extLiftUMap_def, ZMod.val_natCast_of_lt hlt_sum, hi_val, mul_comm j _, add_comm]
    exact Nat.div_add_mod x.val (orderOf a * n₂)

/-- Cardinality of `extLiftU n₁ n₂ a U` equals `n₁ * U.card` for positive `n₁, n₂`. -/
theorem card_extLiftU {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (a : GF4ˣ)
    (U : Finset (ZMod (orderOf a * n₂))) :
    (extLiftU n₁ n₂ a U).card = n₁ * U.card := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂ a
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁ hn₂) a
  rw [extLiftU_def, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, mul_comm]
  rintro ⟨i₁, j₁⟩ hij₁ ⟨i₂, j₂⟩ hij₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hij₁ hij₂
  have hmul_eq : orderOf a * (n₁ * n₂) = (orderOf a * n₂) * n₁ := by ring
  have hlt₁ : i₁.val + j₁ * (orderOf a * n₂) < orderOf a * (n₁ * n₂) := by
    have := i₁.val_lt; rw [hmul_eq]; nlinarith [hij₁.2]
  have hlt₂ : i₂.val + j₂ * (orderOf a * n₂) < orderOf a * (n₁ * n₂) := by
    have := i₂.val_lt; rw [hmul_eq]; nlinarith [hij₂.2]
  have hv := congrArg ZMod.val heq
  dsimp only at hv
  rw [extLiftUMap_def, extLiftUMap_def, ZMod.val_natCast_of_lt hlt₁,
    ZMod.val_natCast_of_lt hlt₂] at hv
  have hi_lt₁ : i₁.val < orderOf a * n₂ := i₁.val_lt
  have hi_lt₂ : i₂.val < orderOf a * n₂ := i₂.val_lt
  have hj_eq : j₁ = j₂ := by
    by_contra hne_j
    rcases lt_or_gt_of_ne hne_j with hlt | hlt <;> nlinarith
  have hi_eq : i₁ = i₂ := by
    subst hj_eq
    exact ZMod.val_injective _ (by omega)
  exact Prod.ext hi_eq hj_eq

/-- `extLiftTMap` is injective for odd `n₁, n₂`. -/
theorem extLiftTMap_injective {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ) :
    Function.Injective (extLiftTMap n₁ n₂ a) := by
  have hm_odd : Odd (orderOf a * (n₁ * n₂)) := odd_orderOf_mul (hn₁.mul hn₂) a
  have hc_unit : IsUnit (extShiftCoeff a n₂ : ZMod (orderOf a * (n₁ * n₂))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (extShiftCoeff_coprime hm_odd a n₂)
  intro i₁ i₂ heq
  rw [extLiftTMap_def, extLiftTMap_def] at heq
  have hmul : (extShiftCoeff a n₂ : ZMod (orderOf a * (n₁ * n₂))) * ((i₁.val * n₂ : ℕ) :
      ZMod (orderOf a * (n₁ * n₂))) =
      (extShiftCoeff a n₂ : ZMod (orderOf a * (n₁ * n₂))) * ((i₂.val * n₂ : ℕ) :
      ZMod (orderOf a * (n₁ * n₂))) := by
    simpa [Nat.cast_mul, mul_assoc] using heq
  have hcancel := hc_unit.mul_left_cancel hmul
  rw [Nat.cast_mul, Nat.cast_mul] at hcancel
  rcases le_total i₁.val i₂.val with hle | hle
  · have hsub0 : (((i₂.val - i₁.val) * n₂ : ℕ) : ZMod (orderOf a * (n₁ * n₂))) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub hle, sub_mul, hcancel, sub_self]
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsub0
    have hdvd' : (orderOf a * n₁) * n₂ ∣ (i₂.val - i₁.val) * n₂ := by
      rwa [mul_assoc]
    have hdvd_n₁ := (Nat.mul_dvd_mul_iff_right hn₂.pos).mp hdvd'
    have hne₁ : NeZero (orderOf a * n₁) := neZero_orderOf_mul hn₁.pos a
    have hlt₁ : i₁.val < orderOf a * n₁ := i₁.val_lt
    have hlt₂ : i₂.val < orderOf a * n₁ := i₂.val_lt
    have hzero : i₂.val - i₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_n₁ (by omega)
    exact ZMod.val_injective _ (by omega)
  · have hsub0 : (((i₁.val - i₂.val) * n₂ : ℕ) : ZMod (orderOf a * (n₁ * n₂))) = 0 := by
      rw [Nat.cast_mul, Nat.cast_sub hle, sub_mul, hcancel, sub_self]
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsub0
    have hdvd' : (orderOf a * n₁) * n₂ ∣ (i₁.val - i₂.val) * n₂ := by
      rwa [mul_assoc]
    have hdvd_n₁ := (Nat.mul_dvd_mul_iff_right hn₂.pos).mp hdvd'
    have hne₁ : NeZero (orderOf a * n₁) := neZero_orderOf_mul hn₁.pos a
    have hlt₁ : i₁.val < orderOf a * n₁ := i₁.val_lt
    have hlt₂ : i₂.val < orderOf a * n₁ := i₂.val_lt
    have hzero : i₁.val - i₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_n₁ (by omega)
    exact ZMod.val_injective _ (by omega)

/-- `extLiftTMap` commutes with multiplication by any integer `b`. -/
theorem extLiftTMap_mul_int {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (a : GF4ˣ) (b : ℤ)
    (i : ZMod (orderOf a * n₁)) :
    extLiftTMap n₁ n₂ a (multiplier (orderOf a * n₁) b i) =
      multiplier (orderOf a * (n₁ * n₂)) b (extLiftTMap n₁ n₂ a i) := by
  have hne₁ : NeZero (orderOf a * n₁) := neZero_orderOf_mul hn₁ a
  rw [multiplier_apply, multiplier_apply, extLiftTMap_def, extLiftTMap_def]
  have hz : (((extShiftCoeff a n₂ * ((b : ZMod (orderOf a * n₁)) * i).val * n₂ : ℕ) : ℤ) :
      ZMod (orderOf a * (n₁ * n₂))) =
      (b : ZMod (orderOf a * (n₁ * n₂))) *
        ((extShiftCoeff a n₂ * i.val * n₂ : ℕ) : ZMod (orderOf a * (n₁ * n₂))) := by
    have hdvd : ((orderOf a * n₁ : ℕ) : ℤ) ∣
        (((b : ZMod (orderOf a * n₁)) * i).val : ℤ) - b * (i.val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hmul_dvd : ((orderOf a * (n₁ * n₂) : ℕ) : ℤ) ∣
        ((extShiftCoeff a n₂ : ℤ) * (((b : ZMod (orderOf a * n₁)) * i).val : ℤ) * n₂ -
          b * ((extShiftCoeff a n₂ : ℤ) * (i.val : ℤ) * n₂)) := by
      refine ⟨(extShiftCoeff a n₂ : ℤ) * q, ?_⟩
      calc
        (extShiftCoeff a n₂ : ℤ) * (((b : ZMod (orderOf a * n₁)) * i).val : ℤ) * n₂ -
            b * ((extShiftCoeff a n₂ : ℤ) * (i.val : ℤ) * n₂)
            = (extShiftCoeff a n₂ : ℤ) *
                ((((b : ZMod (orderOf a * n₁)) * i).val : ℤ) - b * (i.val : ℤ)) * n₂ := by ring
        _ = (extShiftCoeff a n₂ : ℤ) * (((orderOf a * n₁ : ℕ) : ℤ) * q) * n₂ := by rw [hq]
        _ = ((orderOf a * (n₁ * n₂) : ℕ) : ℤ) * ((extShiftCoeff a n₂ : ℤ) * q) := by
              push_cast; ring
    have hz0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (orderOf a * (n₁ * n₂))).mpr hmul_dvd
    push_cast at hz0 ⊢
    exact sub_eq_zero.mp hz0
  simpa only [Int.cast_natCast] using hz

/-- `extLiftTMap` commutes with multiplication by `4`. -/
theorem extLiftTMap_mul_four {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (a : GF4ˣ) (i : ZMod (orderOf a * n₁)) :
    extLiftTMap n₁ n₂ a (i * 4) = extLiftTMap n₁ n₂ a i * 4 := by
  have h := extLiftTMap_mul_int (n₂ := n₂) hn₁ a 4 i
  rw [multiplier_apply, multiplier_apply] at h
  push_cast at h
  simpa only [mul_comm (4 : ZMod _) _] using h

/-- `extLiftTMap` projects to `extBaseU0 a n₂` modulo `orderOf a * n₂` for `i ∈ Ω_a(n₁)`. -/
theorem castHom_extLiftTMap {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (a : GF4ˣ)
    {i : ZMod (orderOf a * n₁)} (hi : i ∈ omegaSet n₁ (orderOf a)) :
    ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) (extLiftTMap n₁ n₂ a i) =
      extBaseU0 a n₂ := by
  rw [mem_omegaSet_iff hn₁ a] at hi
  rw [extLiftTMap_def, map_natCast, extBaseU0_def]
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · have hmul : orderOf a * n₂ = n₂ := by rw [ht, one_mul]
    have h0 : ((n₂ : ℕ) : ZMod (orderOf a * n₂)) = 0 := by
      rw [hmul, ZMod.natCast_self]
    simp only [Nat.cast_mul, h0, mul_zero]
  · have hi3 : i.val % 3 = 1 :=
      (congrArg (fun t ↦ i.val % t) ht).symm.trans (hi.trans (by rw [ht]))
    have hi_eq : i.val = 3 * (i.val / 3) + 1 := by omega
    have hnat : extShiftCoeff a n₂ * i.val * n₂ =
        extShiftCoeff a n₂ * (i.val / 3) * (orderOf a * n₂) + extShiftCoeff a n₂ * n₂ := by
      calc extShiftCoeff a n₂ * i.val * n₂
          = extShiftCoeff a n₂ * (3 * (i.val / 3) + 1) * n₂ := by rw [← hi_eq]
        _ = extShiftCoeff a n₂ * (i.val / 3) * (3 * n₂) + extShiftCoeff a n₂ * n₂ := by ring
        _ = extShiftCoeff a n₂ * (i.val / 3) * (orderOf a * n₂) + extShiftCoeff a n₂ * n₂ :=
            congrArg (fun t ↦ extShiftCoeff a n₂ * (i.val / 3) * (t * n₂) + extShiftCoeff a n₂ * n₂)
              ht.symm
    rw [hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]

/-- Every element of `extLiftT` maps to `extBaseU0` modulo `orderOf a * n₂`. -/
theorem castHom_mem_extLiftT {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (a : GF4ˣ)
    {T : Finset (ZMod (orderOf a * n₁))} (hT : T ⊆ omegaSet n₁ (orderOf a))
    {x : ZMod (orderOf a * (n₁ * n₂))} (hx : x ∈ extLiftT n₁ n₂ a T) :
    ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) x = extBaseU0 a n₂ := by
  rw [extLiftT_def, Finset.mem_image] at hx
  obtain ⟨i, hiT, rfl⟩ := hx
  exact castHom_extLiftTMap hn₁ a (hT hiT)

private lemma extShiftCoeff_mul_mod_three {a : GF4ˣ} {n₂ : ℕ} (ha : a ≠ 1)
    (hcop : Nat.Coprime 3 n₂) : (extShiftCoeff a n₂ * n₂) % 3 = 1 := by
  have hndvd : ¬ 3 ∣ n₂ := (Nat.prime_three.coprime_iff_not_dvd).mp hcop
  have hord : orderOf a ≠ 1 := fun h ↦ ha (orderOf_eq_one_iff.mp h)
  rw [extShiftCoeff_def]
  split_ifs with h
  · have hmod : n₂ % 3 = 1 := h.resolve_left hord
    omega
  · have hmod : n₂ % 3 = 2 := by
      have : n₂ % 3 ≠ 1 := fun h1 ↦ h (Or.inr h1)
      omega
    omega

/-- `extBaseU0 a n₂` is fixed by any multiplier `μ_b` satisfying `U₁.image μ_b = U₂ ⊆ Ω_a(n₂)`
and `U₁ ∩ U₂ = ∅`, hence `extBaseU0 a n₂ ∈ U₀`. -/
theorem extBaseU0_mem_of_splitting {n₂ : ℕ} (hn₂ : Odd n₂) (a : GF4ˣ)
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))} {b : ℤ}
    (hU : IsSplitting n₂ a U₀ U₁ U₂ b) (hcop3 : a = 1 ∨ Nat.Coprime 3 n₂) :
    extBaseU0 a n₂ ∈ U₀ := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hu0_omega : extBaseU0 a n₂ ∈ omegaSet n₂ (orderOf a) := by
    rw [mem_omegaSet_iff hn₂.pos a, extBaseU0_def]
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · exact (congrArg (fun t ↦ _ % t) ht).trans
        ((Nat.mod_one _).trans ((Nat.mod_one 1).symm.trans (congrArg (fun t ↦ 1 % t) ht).symm))
    · have ha_ne1 : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ht; omega
      have hcop_n₂ : Nat.Coprime 3 n₂ := hcop3.resolve_left ha_ne1
      have hc_mod : (extShiftCoeff a n₂ * n₂) % 3 = 1 :=
        extShiftCoeff_mul_mod_three ha_ne1 hcop_n₂
      have hm_eq : orderOf a * n₂ = 3 * n₂ := congrArg (· * n₂) ht
      have hlt : extShiftCoeff a n₂ * n₂ < orderOf a * n₂ := by
        have := hn₂.pos
        rw [hm_eq]
        rcases extShiftCoeff_eq_one_or_two a n₂ with hc | hc <;> rw [hc] <;> omega
      rw [ZMod.val_natCast_of_lt hlt]
      have heq1 : (extShiftCoeff a n₂ * n₂) % orderOf a = 1 :=
        (congrArg (fun t ↦ (extShiftCoeff a n₂ * n₂) % t) ht).trans hc_mod
      exact heq1.trans (congrArg (fun t ↦ 1 % t) ht).symm
  have hfix_u0 : multiplier (orderOf a * n₂) b (extBaseU0 a n₂) = extBaseU0 a n₂ := by
    rw [multiplier_apply, extBaseU0_def]
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · have hmul : orderOf a * n₂ = n₂ := by rw [ht, one_mul]
      have h0 : ((extShiftCoeff a n₂ * n₂ : ℕ) : ZMod (orderOf a * n₂)) = 0 := by
        rw [Nat.cast_mul, hmul, ZMod.natCast_self, mul_zero]
      rw [h0, mul_zero]
    · obtain ⟨s, hsU₁⟩ := hU.nonempty_S₁
      have hsO : s ∈ omegaSet n₂ (orderOf a) := by
        rw [← hU.union_eq]
        exact Finset.mem_union_left _ (Finset.mem_union_right _ hsU₁)
      have hbsO : multiplier (orderOf a * n₂) b s ∈ omegaSet n₂ (orderOf a) := by
        rw [← hU.union_eq]
        exact Finset.mem_union_right _ (hU.map_S₁ ▸ Finset.mem_image_of_mem _ hsU₁)
      have hs3 : s.val % 3 = 1 := by
        have hm := (mem_omegaSet_iff hn₂.pos a s).mp hsO
        exact (congrArg (fun t ↦ s.val % t) ht).symm.trans (hm.trans (by rw [ht]))
      have hbs3 : (multiplier (orderOf a * n₂) b s).val % 3 = 1 := by
        have hm := (mem_omegaSet_iff hn₂.pos a _).mp hbsO
        exact (congrArg (fun t ↦ (multiplier (orderOf a * n₂) b s).val % t) ht).symm.trans
          (hm.trans (by rw [ht]))
      have h3_dvd : 3 ∣ orderOf a * n₂ := ⟨n₂, by rw [ht]⟩
      have hs_z3 : ZMod.castHom h3_dvd (ZMod 3) s = 1 := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_mod, hs3, Nat.cast_one]
      have hbs_z3 : ZMod.castHom h3_dvd (ZMod 3) (multiplier (orderOf a * n₂) b s) = 1 := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_mod, hbs3, Nat.cast_one]
      have hb_z3 : (b : ZMod 3) = 1 := by
        rw [multiplier_apply, map_mul, map_intCast, hs_z3, mul_one] at hbs_z3
        exact hbs_z3
      have hdvd_b3 : (3 : ℤ) ∣ b - 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (b - 1) 3).mp (by
        push_cast; rw [hb_z3, sub_self])
      obtain ⟨q, hq⟩ := hdvd_b3
      have hmul_dvd : ((orderOf a * n₂ : ℕ) : ℤ) ∣
          (b - 1) * ((extShiftCoeff a n₂ : ℤ) * (n₂ : ℤ)) := by
        refine ⟨(extShiftCoeff a n₂ : ℤ) * q, ?_⟩
        calc (b - 1) * ((extShiftCoeff a n₂ : ℤ) * (n₂ : ℤ))
            = ((3 : ℤ) * q) * ((extShiftCoeff a n₂ : ℤ) * (n₂ : ℤ)) := by rw [hq]
          _ = ((orderOf a * n₂ : ℕ) : ℤ) * ((extShiftCoeff a n₂ : ℤ) * q) := by
                push_cast; rw [ht]; push_cast; ring
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (orderOf a * n₂)).mpr hmul_dvd
      push_cast at hz ⊢
      linear_combination hz
  rw [← hU.union_eq, Finset.mem_union, Finset.mem_union] at hu0_omega
  rcases hu0_omega with (h0 | h1) | h2
  · exact h0
  · exfalso
    have hmem2 : multiplier (orderOf a * n₂) b (extBaseU0 a n₂) ∈ U₂ :=
      hU.map_S₁ ▸ Finset.mem_image_of_mem _ h1
    rw [hfix_u0] at hmem2
    exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ h1 hmem2
  · exfalso
    have hmem1 : multiplier (orderOf a * n₂) b (extBaseU0 a n₂) ∈ U₁ :=
      hU.map_S₂ ▸ Finset.mem_image_of_mem _ h2
    rw [hfix_u0] at hmem1
    exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ hmem1 h2

private lemma extLiftTMap_mul_four_pow {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (a : GF4ˣ) (k : ℕ)
    (i : ZMod (orderOf a * n₁)) :
    extLiftTMap n₁ n₂ a (i * (4 : ZMod (orderOf a * n₁)) ^ k) =
      extLiftTMap n₁ n₂ a i * (4 : ZMod (orderOf a * (n₁ * n₂))) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc extLiftTMap n₁ n₂ a (i * (4 : ZMod (orderOf a * n₁)) ^ (k + 1))
        = extLiftTMap n₁ n₂ a ((i * (4 : ZMod (orderOf a * n₁)) ^ k) * 4) := by
          rw [pow_succ, mul_assoc]
      _ = extLiftTMap n₁ n₂ a (i * (4 : ZMod (orderOf a * n₁)) ^ k) * 4 :=
          extLiftTMap_mul_four hn₁ a _
      _ = (extLiftTMap n₁ n₂ a i * (4 : ZMod (orderOf a * (n₁ * n₂))) ^ k) * 4 := by rw [ih]
      _ = extLiftTMap n₁ n₂ a i * (4 : ZMod (orderOf a * (n₁ * n₂))) ^ (k + 1) := by
          rw [pow_succ, mul_assoc]

/-- `extLiftT` preserves `4`-cyclotomic unions. -/
theorem isCyclotomicUnion_extLiftT {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ)
    {T : Finset (ZMod (orderOf a * n₁))} (hT : IsCyclotomicUnion (orderOf a * n₁) T) :
    IsCyclotomicUnion (orderOf a * (n₁ * n₂)) (extLiftT n₁ n₂ a T) := by
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁.pos hn₂.pos) a
  have hne₁ : NeZero (orderOf a * n₁) := neZero_orderOf_mul hn₁.pos a
  intro y hy x hx
  rw [extLiftT_def, Finset.mem_image] at hy
  obtain ⟨i, hiT, rfl⟩ := hy
  rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hx
  obtain ⟨k, rfl⟩ := hx
  rw [Nat.cast_ofNat, ← extLiftTMap_mul_four_pow hn₁.pos a k i, extLiftT_def]
  refine Finset.mem_image_of_mem _ (hT i hiT ?_)
  rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
  exact ⟨k, by rw [Nat.cast_ofNat]⟩

/-- `extLiftU` preserves `4`-cyclotomic unions. -/
theorem isCyclotomicUnion_extLiftU {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ)
    {U : Finset (ZMod (orderOf a * n₂))} (hU : IsCyclotomicUnion (orderOf a * n₂) U) :
    IsCyclotomicUnion (orderOf a * (n₁ * n₂)) (extLiftU n₁ n₂ a U) := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁.pos hn₂.pos) a
  intro y hy x hx
  rw [mem_extLiftU_iff hn₁.pos hn₂.pos] at hy ⊢
  rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hx
  obtain ⟨k, rfl⟩ := hx
  refine hU _ hy ?_
  rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
  exact ⟨k, by rw [map_mul, map_pow, map_natCast]⟩

/-- `extLiftTMap` sends `Ω_a(n₁)` into `Ω_a(n₁ * n₂)` when `a = 1 ∨ Nat.Coprime 3 n₂`. -/
theorem extLiftTMap_mem_omegaSet {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ)
    (hcop3 : a = 1 ∨ Nat.Coprime 3 n₂) {i : ZMod (orderOf a * n₁)}
    (hi : i ∈ omegaSet n₁ (orderOf a)) :
    extLiftTMap n₁ n₂ a i ∈ omegaSet (n₁ * n₂) (orderOf a) := by
  rw [mem_omegaSet_iff hn₁.pos a] at hi
  rw [mem_omegaSet_iff (Nat.mul_pos hn₁.pos hn₂.pos) a]
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · exact (congrArg (fun t ↦ _ % t) ht).trans
      ((Nat.mod_one _).trans ((Nat.mod_one 1).symm.trans (congrArg (fun t ↦ 1 % t) ht).symm))
  · have ha_ne1 : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ht; omega
    have hcop_n₂ : Nat.Coprime 3 n₂ := hcop3.resolve_left ha_ne1
    have hc_mod : (extShiftCoeff a n₂ * n₂) % 3 = 1 :=
      extShiftCoeff_mul_mod_three ha_ne1 hcop_n₂
    have hi3 : i.val % 3 = 1 :=
      (congrArg (fun t ↦ i.val % t) ht).symm.trans (hi.trans (by rw [ht]))
    have h3_dvd : 3 ∣ orderOf a * (n₁ * n₂) := ⟨n₁ * n₂, by rw [ht]⟩
    have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁.pos hn₂.pos) a
    have hval_z3 : ((extLiftTMap n₁ n₂ a i).val : ZMod 3) = 1 := by
      calc ((extLiftTMap n₁ n₂ a i).val : ZMod 3)
          = ((extLiftTMap n₁ n₂ a i).cast : ZMod 3) := by rw [ZMod.cast_eq_val]
        _ = ZMod.castHom h3_dvd (ZMod 3) (extLiftTMap n₁ n₂ a i) := (ZMod.castHom_apply _).symm
        _ = ((extShiftCoeff a n₂ * i.val * n₂ : ℕ) : ZMod 3) := by rw [extLiftTMap_def, map_natCast]
        _ = ((extShiftCoeff a n₂ * n₂ : ℕ) : ZMod 3) * (i.val : ZMod 3) := by push_cast; ring
        _ = 1 * 1 := by
            rw [← ZMod.natCast_mod (extShiftCoeff a n₂ * n₂) 3, hc_mod,
              ← ZMod.natCast_mod i.val 3, hi3, Nat.cast_one]
        _ = 1 := one_mul 1
    have hm := congrArg ZMod.val hval_z3
    rw [ZMod.val_natCast, ZMod.val_one] at hm
    exact (congrArg (fun t ↦ (extLiftTMap n₁ n₂ a i).val % t) ht).trans (hm.trans (by rw [ht]))

/-- `extLiftU` preserves subsets of `Ω_a`. -/
theorem extLiftU_subset_omegaSet {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂) (a : GF4ˣ)
    {U : Finset (ZMod (orderOf a * n₂))} (hU : U ⊆ omegaSet n₂ (orderOf a)) :
    extLiftU n₁ n₂ a U ⊆ omegaSet (n₁ * n₂) (orderOf a) := by
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁.pos hn₂.pos) a
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  intro x hx
  rw [mem_extLiftU_iff hn₁.pos hn₂.pos] at hx
  have hu := hU hx
  rw [mem_omegaSet_iff hn₂.pos a] at hu
  rw [mem_omegaSet_iff (Nat.mul_pos hn₁.pos hn₂.pos) a]
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · exact (congrArg (fun t ↦ x.val % t) ht).trans
      ((Nat.mod_one _).trans ((Nat.mod_one 1).symm.trans (congrArg (fun t ↦ 1 % t) ht).symm))
  · have ht_dvd : 3 ∣ orderOf a * (n₁ * n₂) := ⟨n₁ * n₂, by rw [ht]⟩
    have ht_dvd₂ : 3 ∣ orderOf a * n₂ := ⟨n₂, by rw [ht]⟩
    have hu3 : (ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) x).val % 3 = 1 :=
      (congrArg (fun t ↦ _ % t) ht).symm.trans (hu.trans (by rw [ht]))
    have hx3 : ZMod.castHom ht_dvd (ZMod 3) x = 1 := by
      have hcomp : (ZMod.castHom ht_dvd₂ (ZMod 3)).comp
          (ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂))) =
          ZMod.castHom ht_dvd (ZMod 3) := by
        ext1; simp
      rw [← hcomp, RingHom.comp_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
        ← ZMod.natCast_mod, hu3, Nat.cast_one]
    have hval_z3 : (x.val : ZMod 3) = 1 := by
      calc (x.val : ZMod 3) = (x.cast : ZMod 3) := by rw [ZMod.cast_eq_val]
        _ = ZMod.castHom ht_dvd (ZMod 3) x := (ZMod.castHom_apply _).symm
        _ = 1 := hx3
    have hm := congrArg ZMod.val hval_z3
    rw [ZMod.val_natCast, ZMod.val_one] at hm
    exact (congrArg (fun t ↦ x.val % t) ht).trans (hm.trans (by rw [ht]))

/-- `extLiftT` commutes with multipliers `μ_b`. -/
theorem image_extLiftT_multiplier {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (a : GF4ˣ) (b : ℤ)
    (T : Finset (ZMod (orderOf a * n₁))) :
    (extLiftT n₁ n₂ a T).image (multiplier (orderOf a * (n₁ * n₂)) b) =
      extLiftT n₁ n₂ a (T.image (multiplier (orderOf a * n₁) b)) := by
  ext y
  simp only [extLiftT_def, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨i, hiT, rfl⟩, rfl⟩
    exact ⟨multiplier (orderOf a * n₁) b i, ⟨i, hiT, rfl⟩,
      extLiftTMap_mul_int hn₁ a b i⟩
  · rintro ⟨_, ⟨i, hiT, rfl⟩, rfl⟩
    exact ⟨extLiftTMap n₁ n₂ a i, ⟨i, hiT, rfl⟩,
      (extLiftTMap_mul_int hn₁ a b i).symm⟩

/-- `extLiftU` commutes with multipliers `μ_b` coprime to `orderOf a * (n₁ * n₂)`. -/
theorem image_extLiftU_multiplier {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (a : GF4ˣ)
    {b : ℤ} (hb : Int.gcd b (orderOf a * (n₁ * n₂)) = 1)
    (U : Finset (ZMod (orderOf a * n₂))) :
    (extLiftU n₁ n₂ a U).image (multiplier (orderOf a * (n₁ * n₂)) b) =
      extLiftU n₁ n₂ a (U.image (multiplier (orderOf a * n₂) b)) := by
  have hb₂ : Int.gcd b (orderOf a * n₂) = 1 := by
    have hcop_all : Nat.Coprime b.natAbs (orderOf a * (n₁ * n₂)) := by
      have hb' := hb
      rw [Int.gcd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        Int.natAbs_natCast] at hb'
      exact Nat.coprime_iff_gcd_eq_one.mpr hb'
    have hcop₂ : Nat.Coprime b.natAbs (orderOf a * n₂) :=
      hcop_all.coprime_dvd_right (dvd_mul_mid n₁ n₂ a)
    change b.natAbs.gcd ((orderOf a : ℤ) * (n₂ : ℤ)).natAbs = 1
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop₂.gcd_eq_one
  have hu : IsUnit (b : ZMod (orderOf a * (n₁ * n₂))) := isUnit_intCast_zmod_of_gcd hb
  have hu₂ : IsUnit (b : ZMod (orderOf a * n₂)) := isUnit_intCast_zmod_of_gcd hb₂
  obtain ⟨ub, hub⟩ := hu
  ext y
  simp only [Finset.mem_image, mem_extLiftU_iff hn₁ hn₂]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ZMod.castHom (dvd_mul_mid n₁ n₂ a) _ x, hx, ?_⟩
    rw [multiplier_apply, multiplier_apply, map_mul, map_intCast]
  · rintro ⟨u, huU, hy⟩
    have hub_cancel : (ub : ZMod (orderOf a * (n₁ * n₂))) *
        ((ub⁻¹ : (ZMod (orderOf a * (n₁ * n₂)))ˣ) * y) = y := by
      simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    refine ⟨(ub⁻¹ : (ZMod (orderOf a * (n₁ * n₂)))ˣ) * y, ?_, ?_⟩
    · have hcast_eq : (b : ZMod (orderOf a * n₂)) *
          ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂))
            ((ub⁻¹ : (ZMod (orderOf a * (n₁ * n₂)))ˣ) * y) =
          (b : ZMod (orderOf a * n₂)) * u := by
        calc
          (b : ZMod (orderOf a * n₂)) *
              ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂))
                ((ub⁻¹ : (ZMod (orderOf a * (n₁ * n₂)))ˣ) * y)
              = ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂))
                  ((ub : ZMod (orderOf a * (n₁ * n₂))) *
                    ((ub⁻¹ : (ZMod (orderOf a * (n₁ * n₂)))ˣ) * y)) := by
                  conv_rhs => rw [map_mul, hub, map_intCast]
          _ = ZMod.castHom (dvd_mul_mid n₁ n₂ a) (ZMod (orderOf a * n₂)) y :=
                congrArg _ hub_cancel
          _ = multiplier (orderOf a * n₂) b u := hy.symm
          _ = (b : ZMod (orderOf a * n₂)) * u := multiplier_apply _ b u
      have hu_eq := hu₂.mul_left_cancel hcast_eq
      rwa [hu_eq]
    · rw [multiplier_apply, ← hub]
      exact hub_cancel

/-- When `U₀ = {extBaseU0 a n₂}`, `extLiftT` of `Ω_a(n₁)` coincides with `extLiftU` of `U₀`. -/
theorem extLiftT_omegaSet_eq_extLiftU_singleton {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂)
    (a : GF4ˣ) :
    extLiftT n₁ n₂ a (omegaSet n₁ (orderOf a)) = extLiftU n₁ n₂ a {extBaseU0 a n₂} := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rw [mem_extLiftU_iff hn₁.pos hn₂.pos, Finset.mem_singleton]
    exact castHom_mem_extLiftT hn₁.pos a (Finset.Subset.refl _) hx
  · rw [card_extLiftU hn₁.pos hn₂.pos, Finset.card_singleton, mul_one,
      extLiftT_def, Finset.card_image_of_injective _ (extLiftTMap_injective hn₁ hn₂ a),
      card_omegaSet hn₁.pos a]

end ExtendedSplittingDefs

/-! ### Theorem `\ref{T:4}`: Extending splittings of lengths `n₁` and `n₂` to `n₁ * n₂` -/

section TheoremT4

/-- Any splitting `(U₀, U₁, U₂)` of `Ω_a(n₂)` with `|U₀| = 1` automatically forces
`a = 1 ∨ Nat.Coprime 3 n₂`. -/
theorem coprime_three_of_splitting_card_eq_one {n₂ : ℕ} (hn₂ : Odd n₂) (a : GF4ˣ)
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))} {b : ℤ}
    (hU : IsSplitting n₂ a U₀ U₁ U₂ b) (hU₀_card : U₀.card = 1) :
    a = 1 ∨ Nat.Coprime 3 n₂ := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hU₀_card
  have hu₀_mem : u₀ ∈ U₀ := by rw [hu₀]; exact Finset.mem_singleton_self u₀
  have h4u₀ : u₀ * (4 : ZMod (orderOf a * n₂)) = u₀ := by
    have hmem : u₀ * (4 : ZMod (orderOf a * n₂)) ∈ U₀ :=
      hU.isUnion_X u₀ hu₀_mem ((ZMod.mem_cyclotomicCoset).mpr ⟨1, by simp⟩)
    rwa [hu₀, Finset.mem_singleton] at hmem
  have h3u₀ : ((3 * u₀.val : ℕ) : ZMod (orderOf a * n₂)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    have h4sub : (4 : ZMod (orderOf a * n₂)) * u₀ - u₀ = 0 := by
      rw [mul_comm (4 : ZMod (orderOf a * n₂)) u₀, h4u₀, sub_self]
    linear_combination h4sub
  have hdvd_3u₀ : orderOf a * n₂ ∣ 3 * u₀.val := (ZMod.natCast_eq_zero_iff _ _).mp h3u₀
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · exact Or.inl (orderOf_eq_one_iff.mp ht)
  · right
    have hu₀_omega : u₀ ∈ omegaSet n₂ (orderOf a) := by
      rw [← hU.union_eq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hu₀_mem)
    rw [mem_omegaSet_iff hn₂.pos a] at hu₀_omega
    have hu₀_mod3 : u₀.val % 3 = 1 :=
      (congrArg (fun t ↦ u₀.val % t) ht).symm.trans (hu₀_omega.trans (by rw [ht]))
    have hn₂_dvd_u₀ : n₂ ∣ u₀.val := by
      have hd3 : 3 * n₂ ∣ 3 * u₀.val := by convert hdvd_3u₀ using 2; exact ht.symm
      exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hd3
    refine Nat.prime_three.coprime_iff_not_dvd.mpr fun hd3 ↦ ?_
    have h3_u₀ : 3 ∣ u₀.val := dvd_trans hd3 hn₂_dvd_u₀
    omega

/-- **Theorem `\ref{T:4}` (General multiplier with `|U₀| = 1`)**: Let `n₁, n₂` be positive odd
integers, `a ∈ 𝔽₄ˣ`, `(T₀, T₁, T₂)` a (possibly trivial) `μ_b`-splitting of `Ω_a(n₁)`, and
`(U₀, U₁, U₂)` a non-trivial `μ_b`-splitting of `Ω_a(n₂)` with `|U₀| = 1`. Then
`(extSplitX, extSplitSet T₁ U₁, extSplitSet T₂ U₂)` is a `μ_b`-splitting of `Ω_a(n₁ * n₂)` with
`|S₀| = |T₀|` and `|S_k| = |T_k| + n₁ |U_k|`. -/
theorem extSplit_isSplitting_of_card_eq_one {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂)
    (a : GF4ˣ) {b : ℤ} {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT : IsSplitting n₁ a T₀ T₁ T₂ b ∨
      (IsTrivialSplitting n₁ a T₀ T₁ T₂ ∧ Int.gcd b (orderOf a * n₁) = 1 ∧
        ∀ s ∈ T₀, (cyclotomicCoset4 (orderOf a * n₁) s).image
          (multiplier (orderOf a * n₁) b) = cyclotomicCoset4 (orderOf a * n₁) s))
    (hU : IsSplitting n₂ a U₀ U₁ U₂ b) (hU₀_card : U₀.card = 1) :
    let S₀ := extSplitX n₁ n₂ a T₀
    let S₁ := extSplitSet n₁ n₂ a T₁ U₁
    let S₂ := extSplitSet n₁ n₂ a T₂ U₂
    IsSplitting (n₁ * n₂) a S₀ S₁ S₂ b ∧
    S₀.card = T₀.card ∧
    S₁.card = T₁.card + n₁ * U₁.card ∧
    S₂.card = T₂.card + n₁ * U₂.card := by
  intro S₀ S₁ S₂
  have hne₁ : NeZero (orderOf a * n₁) := neZero_orderOf_mul hn₁.pos a
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hne : NeZero (orderOf a * (n₁ * n₂)) := neZero_orderOf_mul (Nat.mul_pos hn₁.pos hn₂.pos) a
  have hT_cop : Int.gcd b (orderOf a * n₁) = 1 := by
    rcases hT with hTs | ⟨_, hbc, _⟩
    · exact hTs.coprime_mul
    · exact hbc
  have hT_unions : IsCyclotomicUnion (orderOf a * n₁) T₀ ∧
      IsCyclotomicUnion (orderOf a * n₁) T₁ ∧
      IsCyclotomicUnion (orderOf a * n₁) T₂ := by
    rcases hT with hTs | ⟨⟨hT0, rfl, rfl⟩, _, _⟩
    · exact ⟨hTs.isUnion_X, hTs.isUnion_S₁, hTs.isUnion_S₂⟩
    · refine ⟨fun s hs x hx ↦ hT0 ▸ cyclotomicCoset4_subset_omegaSet hn₁.pos a (hT0 ▸ hs) hx,
        by simp [isCyclotomicUnion_def], by simp [isCyclotomicUnion_def]⟩
  have hT_union_eq : T₀ ∪ T₁ ∪ T₂ = omegaSet n₁ (orderOf a) := by
    rcases hT with hTs | ⟨⟨hT0, hT1, hT2⟩, _, _⟩
    · exact hTs.union_eq
    · rw [hT0, hT1, hT2, Finset.union_empty, Finset.union_empty]
  have hT_disj : Disjoint T₀ T₁ ∧ Disjoint T₀ T₂ ∧ Disjoint T₁ T₂ := by
    rcases hT with hTs | ⟨⟨_, rfl, rfl⟩, _, _⟩
    · exact ⟨hTs.disjoint_XS₁, hTs.disjoint_XS₂, hTs.disjoint_S₁S₂⟩
    · simp
  have hT_maps : T₁.image (multiplier (orderOf a * n₁) b) = T₂ ∧
      T₂.image (multiplier (orderOf a * n₁) b) = T₁ := by
    rcases hT with hTs | ⟨⟨_, rfl, rfl⟩, _, _⟩
    · exact ⟨hTs.map_S₁, hTs.map_S₂⟩
    · simp
  have hT_fix : ∀ s ∈ T₀, (cyclotomicCoset4 (orderOf a * n₁) s).image
      (multiplier (orderOf a * n₁) b) = cyclotomicCoset4 (orderOf a * n₁) s := by
    rcases hT with hTs | ⟨_, _, hfx⟩
    · exact hTs.fix_coset
    · exact hfx
  have hT₀_ne : T₀.Nonempty := by
    rcases hT with hTs | ⟨⟨hT0, _, _⟩, _, _⟩
    · exact hTs.nonempty_X
    · rw [hT0, omegaSet_def]
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn₁.pos)⟩
  have hT₀_sub : T₀ ⊆ omegaSet n₁ (orderOf a) := by
    rw [← hT_union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hT₁_sub : T₁ ⊆ omegaSet n₁ (orderOf a) := by
    rw [← hT_union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hT₂_sub : T₂ ⊆ omegaSet n₁ (orderOf a) := by
    rw [← hT_union_eq]; exact Finset.subset_union_right
  have hU₀_sub : U₀ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hU₁_sub : U₁ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hU₂_sub : U₂ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]; exact Finset.subset_union_right
  have hcop_mul : Int.gcd b (orderOf a * (n₁ * n₂)) = 1 := by
    have hc1 : Nat.Coprime b.natAbs (orderOf a * n₁) := by
      have h' := hT_cop
      rw [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h'
      exact Nat.coprime_iff_gcd_eq_one.mpr h'
    have hc2 : Nat.Coprime b.natAbs (orderOf a * n₂) := by
      have hc2' := hU.coprime_mul
      rw [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hc2'
      exact Nat.coprime_iff_gcd_eq_one.mpr hc2'
    have hc_n₁ : Nat.Coprime b.natAbs n₁ := hc1.coprime_dvd_right (dvd_mul_left _ _)
    have hcm : Nat.Coprime b.natAbs (orderOf a * n₂ * n₁) := hc2.mul_right hc_n₁
    have hcm' : Nat.Coprime b.natAbs (orderOf a * (n₁ * n₂)) := by
      rwa [show orderOf a * (n₁ * n₂) = orderOf a * n₂ * n₁ by ring]
    change b.natAbs.gcd ((orderOf a : ℤ) * ((n₁ : ℤ) * (n₂ : ℤ))).natAbs = 1
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcm'.gcd_eq_one
  have hcop3 : a = 1 ∨ Nat.Coprime 3 n₂ := coprime_three_of_splitting_card_eq_one hn₂ a hU hU₀_card
  have hu0_mem : extBaseU0 a n₂ ∈ U₀ := extBaseU0_mem_of_splitting hn₂ a hU hcop3
  have hU₀_eq : U₀ = {extBaseU0 a n₂} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu0_mem) ?_).symm
    rw [Finset.card_singleton, hU₀_card]
  have hu0_not₁ : extBaseU0 a n₂ ∉ U₁ :=
    fun h ↦ Finset.disjoint_left.mp hU.disjoint_XS₁ hu0_mem h
  have hu0_not₂ : extBaseU0 a n₂ ∉ U₂ :=
    fun h ↦ Finset.disjoint_left.mp hU.disjoint_XS₂ hu0_mem h
  have hinjT := extLiftTMap_injective hn₁ hn₂ a
  have hdisj_T : ∀ {A B : Finset (ZMod (orderOf a * n₁))}, Disjoint A B →
      Disjoint (extLiftT n₁ n₂ a A) (extLiftT n₁ n₂ a B) := by
    intro A B hAB
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [extLiftT_def, Finset.mem_image] at hxA hxB
    obtain ⟨i₁, hi₁, rfl⟩ := hxA
    obtain ⟨i₂, hi₂, heq⟩ := hxB
    exact Finset.disjoint_left.mp hAB hi₁ (hinjT heq ▸ hi₂)
  have hdisj_TU₁ : ∀ {A : Finset (ZMod (orderOf a * n₁))}, A ⊆ omegaSet n₁ (orderOf a) →
      Disjoint (extLiftT n₁ n₂ a A) (extLiftU n₁ n₂ a U₁) := by
    intro A hA
    rw [Finset.disjoint_left]
    intro x hxT hxU
    rw [mem_extLiftU_iff hn₁.pos hn₂.pos] at hxU
    rw [castHom_mem_extLiftT hn₁.pos a hA hxT] at hxU
    exact hu0_not₁ hxU
  have hdisj_TU₂ : ∀ {A : Finset (ZMod (orderOf a * n₁))}, A ⊆ omegaSet n₁ (orderOf a) →
      Disjoint (extLiftT n₁ n₂ a A) (extLiftU n₁ n₂ a U₂) := by
    intro A hA
    rw [Finset.disjoint_left]
    intro x hxT hxU
    rw [mem_extLiftU_iff hn₁.pos hn₂.pos] at hxU
    rw [castHom_mem_extLiftT hn₁.pos a hA hxT] at hxU
    exact hu0_not₂ hxU
  have hdisj_U₁₂ : Disjoint (extLiftU n₁ n₂ a U₁) (extLiftU n₁ n₂ a U₂) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [mem_extLiftU_iff hn₁.pos hn₂.pos] at hx1 hx2
    exact Finset.disjoint_left.mp hU.disjoint_S₁S₂ hx1 hx2
  have hdisj_S₀₁ : Disjoint S₀ S₁ :=
    Finset.disjoint_union_right.mpr ⟨hdisj_T hT_disj.1, hdisj_TU₁ hT₀_sub⟩
  have hdisj_S₀₂ : Disjoint S₀ S₂ :=
    Finset.disjoint_union_right.mpr ⟨hdisj_T hT_disj.2.1, hdisj_TU₂ hT₀_sub⟩
  have hdisj_S₁₂ : Disjoint S₁ S₂ := by
    dsimp only [S₁, S₂, extSplitSet]
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨hdisj_T hT_disj.2.2, hdisj_TU₂ hT₁_sub⟩,
      ⟨(hdisj_TU₁ hT₂_sub).symm, hdisj_U₁₂⟩⟩
  have hcard_S₀ : S₀.card = T₀.card := by
    dsimp only [S₀, extSplitX, extLiftT]
    exact Finset.card_image_of_injective T₀ hinjT
  have hcard_S₁ : S₁.card = T₁.card + n₁ * U₁.card := by
    dsimp only [S₁, extSplitSet]
    rw [Finset.card_union_of_disjoint (hdisj_TU₁ hT₁_sub), extLiftT_def,
      Finset.card_image_of_injective T₁ hinjT, card_extLiftU hn₁.pos hn₂.pos]
  have hcard_S₂ : S₂.card = T₂.card + n₁ * U₂.card := by
    dsimp only [S₂, extSplitSet]
    rw [Finset.card_union_of_disjoint (hdisj_TU₂ hT₂_sub), extLiftT_def,
      Finset.card_image_of_injective T₂ hinjT, card_extLiftU hn₁.pos hn₂.pos]
  have hsub_omega : S₀ ∪ S₁ ∪ S₂ ⊆ omegaSet (n₁ * n₂) (orderOf a) := by
    have hLT : ∀ {A : Finset (ZMod (orderOf a * n₁))}, A ⊆ omegaSet n₁ (orderOf a) →
        extLiftT n₁ n₂ a A ⊆ omegaSet (n₁ * n₂) (orderOf a) := by
      intro A hA x hx
      rw [extLiftT_def, Finset.mem_image] at hx
      obtain ⟨i, hiA, rfl⟩ := hx
      exact extLiftTMap_mem_omegaSet hn₁ hn₂ a hcop3 (hA hiA)
    refine Finset.union_subset (Finset.union_subset (hLT hT₀_sub)
      (Finset.union_subset (hLT hT₁_sub) (extLiftU_subset_omegaSet hn₁ hn₂ a hU₁_sub)))
      (Finset.union_subset (hLT hT₂_sub) (extLiftU_subset_omegaSet hn₁ hn₂ a hU₂_sub))
  have hT_card_sum : T₀.card + T₁.card + T₂.card = n₁ := by
    rw [← Finset.card_union_of_disjoint hT_disj.1,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT_disj.2.1, hT_disj.2.2⟩),
      hT_union_eq, card_omegaSet hn₁.pos a]
  have hU_card_sum : U₁.card + U₂.card = n₂ - 1 := by
    have hsum : U₀.card + U₁.card + U₂.card = n₂ := by
      rw [← Finset.card_union_of_disjoint hU.disjoint_XS₁,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨hU.disjoint_XS₂, hU.disjoint_S₁S₂⟩),
        hU.union_eq, card_omegaSet hn₂.pos a]
    omega
  have hunion_eq : S₀ ∪ S₁ ∪ S₂ = omegaSet (n₁ * n₂) (orderOf a) := by
    refine Finset.eq_of_subset_of_card_le hsub_omega ?_
    rw [card_omegaSet (Nat.mul_pos hn₁.pos hn₂.pos) a,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_S₀₂, hdisj_S₁₂⟩),
      Finset.card_union_of_disjoint hdisj_S₀₁, hcard_S₀, hcard_S₁, hcard_S₂]
    have hle1 : 1 ≤ n₂ := hn₂.pos
    calc n₁ * n₂
        = n₁ * (1 + (n₂ - 1)) := by rw [add_comm 1 (n₂ - 1), Nat.sub_add_cancel hle1]
      _ = n₁ + n₁ * (n₂ - 1) := by ring
      _ = (T₀.card + T₁.card + T₂.card) + n₁ * (U₁.card + U₂.card) := by
          rw [hT_card_sum, hU_card_sum]
      _ ≤ T₀.card + (T₁.card + n₁ * U₁.card) + (T₂.card + n₁ * U₂.card) := by
          apply le_of_eq; ring
  have hmap_S₁ : S₁.image (multiplier (orderOf a * (n₁ * n₂)) b) = S₂ := by
    dsimp only [S₁, S₂, extSplitSet]
    rw [Finset.image_union, image_extLiftT_multiplier hn₁.pos,
      image_extLiftU_multiplier hn₁.pos hn₂.pos a hcop_mul, hT_maps.1, hU.map_S₁]
  have hmap_S₂ : S₂.image (multiplier (orderOf a * (n₁ * n₂)) b) = S₁ := by
    dsimp only [S₁, S₂, extSplitSet]
    rw [Finset.image_union, image_extLiftT_multiplier hn₁.pos,
      image_extLiftU_multiplier hn₁.pos hn₂.pos a hcop_mul, hT_maps.2, hU.map_S₂]
  have hfix_S₀ : ∀ s ∈ S₀,
      (cyclotomicCoset4 (orderOf a * (n₁ * n₂)) s).image
          (multiplier (orderOf a * (n₁ * n₂)) b) =
        cyclotomicCoset4 (orderOf a * (n₁ * n₂)) s := by
    intro s hs
    dsimp only [S₀] at hs
    rw [extSplitX_def, extLiftT_def, Finset.mem_image] at hs
    obtain ⟨i, hiT₀, rfl⟩ := hs
    have hcos_eq : cyclotomicCoset4 (orderOf a * (n₁ * n₂)) (extLiftTMap n₁ n₂ a i) =
        (cyclotomicCoset4 (orderOf a * n₁) i).image (extLiftTMap n₁ n₂ a) := by
      ext z
      simp only [Finset.mem_image, cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨i * (4 : ZMod (orderOf a * n₁)) ^ k, ⟨k, rfl⟩,
          extLiftTMap_mul_four_pow hn₁.pos a k i⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, by simp only [Nat.cast_ofNat]; exact extLiftTMap_mul_four_pow hn₁.pos a k i⟩
    rw [hcos_eq, ← extLiftT_def, image_extLiftT_multiplier hn₁.pos, hT_fix i hiT₀]
  refine ⟨⟨hcop_mul, isCyclotomicUnion_extLiftT hn₁ hn₂ a hT_unions.1,
      isCyclotomicUnion_union (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT_unions.2.1)
        (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU.isUnion_S₁),
      isCyclotomicUnion_union (isCyclotomicUnion_extLiftT hn₁ hn₂ a hT_unions.2.2)
        (isCyclotomicUnion_extLiftU hn₁ hn₂ a hU.isUnion_S₂),
      hunion_eq, hT₀_ne.image _, (hU.nonempty_S₁.product ⟨0, Finset.mem_range.mpr hn₁.pos⟩).image _
        |>.mono Finset.subset_union_right,
      (hU.nonempty_S₂.product ⟨0, Finset.mem_range.mpr hn₁.pos⟩).image _
        |>.mono Finset.subset_union_right,
      hdisj_S₀₁, hdisj_S₀₂, hdisj_S₁₂, hmap_S₁, hmap_S₂, hfix_S₀⟩,
    hcard_S₀, hcard_S₁, hcard_S₂⟩

/-- **Theorem `\ref{T:4}` (Exact statement for `μ_{-2}`)**: Let `n₁, n₂` be positive odd
integers, `a ∈ 𝔽₄ˣ`, `(T₀, T₁, T₂)` a `μ_{-2}`-splitting of `Ω_a(n₁)` (or a trivial splitting
with `t n₁ ∣ 2^(2j-1)+1`), and `(U₀, U₁, U₂)` a `μ_{-2}`-splitting of `Ω_a(n₂)`. If
`gcd(n₂, 2^(2j-1)+1) = 1` for all `1 ≤ j ≤ orderOf (4 : ZMod (t * n₂))`, then `|U₀| = 1` and
`(extSplitX, extSplitSet T₁ U₁, extSplitSet T₂ U₂)` is a `μ_{-2}`-splitting of `Ω_a(n₁ * n₂)`
with `|S₀| = |T₀|` and `|S_k| = |T_k| + n₁ |U_k|`. -/
theorem extSplit_isSplitting_negTwo {n₁ n₂ : ℕ} (hn₁ : Odd n₁) (hn₂ : Odd n₂)
    (a : GF4ˣ) {T₀ T₁ T₂ : Finset (ZMod (orderOf a * n₁))}
    {U₀ U₁ U₂ : Finset (ZMod (orderOf a * n₂))}
    (hT : IsSplitting n₁ a T₀ T₁ T₂ (-2) ∨
      (IsTrivialSplitting n₁ a T₀ T₁ T₂ ∧
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ orderOf (4 : ZMod (orderOf a * n₁)) ∧
          (orderOf a * n₁) ∣ 2 ^ (2 * j - 1) + 1))
    (hU : IsSplitting n₂ a U₀ U₁ U₂ (-2))
    (hcop_odd : ∀ j : ℕ, 1 ≤ j → j ≤ orderOf (4 : ZMod (orderOf a * n₂)) →
      Nat.Coprime n₂ (2 ^ (2 * j - 1) + 1)) :
    let S₀ := extSplitX n₁ n₂ a T₀
    let S₁ := extSplitSet n₁ n₂ a T₁ U₁
    let S₂ := extSplitSet n₁ n₂ a T₂ U₂
    IsSplitting (n₁ * n₂) a S₀ S₁ S₂ (-2) ∧
    U₀.card = 1 ∧
    S₀.card = T₀.card ∧
    S₁.card = T₁.card + n₁ * U₁.card ∧
    S₂.card = T₂.card + n₁ * U₂.card := by
  have hne₂ : NeZero (orderOf a * n₂) := neZero_orderOf_mul hn₂.pos a
  have hcop4₂ : Nat.Coprime 4 (orderOf a * n₂) := coprime_four_orderOf_mul hn₂ a
  have hord4_pos : 0 < orderOf (4 : ZMod (orderOf a * n₂)) :=
    orderOf_pos_iff.mpr ((ZMod.isUnit_iff_coprime 4 (orderOf a * n₂)).mpr hcop4₂).isOfFinOrder
  have hcop3 : Nat.Coprime 3 n₂ := by
    simpa using (hcop_odd 1 le_rfl hord4_pos).symm
  have hU₀_sub : U₀ ⊆ omegaSet n₂ (orderOf a) := by
    rw [← hU.union_eq]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hU₀_eq : U₀ = {extBaseU0 a n₂} := by
    have hu0_mem : extBaseU0 a n₂ ∈ U₀ := extBaseU0_mem_of_splitting hn₂ a hU (Or.inr hcop3)
    refine Finset.eq_of_subset_of_card_le ?_
      (Finset.card_le_card (Finset.singleton_subset_iff.mpr hu0_mem))
    intro u hu
    rw [Finset.mem_singleton]
    obtain ⟨j, hj1, hjr, hdvd⟩ :=
      (fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn₂ a (hU₀_sub hu)).mp (hU.fix_coset u hu)
    have hdvd_n₂ : n₂ / Nat.gcd n₂ u.val ∣ 2 ^ (2 * j - 1) + 1 :=
      dvd_trans (dvd_mul_left _ _) hdvd
    have hg := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n₂ u.val)) hdvd_n₂
    rw [hcop_odd j hj1 hjr] at hg
    have hdiv1 : n₂ / Nat.gcd n₂ u.val = 1 := Nat.dvd_one.mp hg
    have hm_eq : Nat.gcd n₂ u.val = n₂ := by
      have := Nat.div_mul_cancel (Nat.gcd_dvd_left n₂ u.val)
      rwa [hdiv1, one_mul] at this
    have hn₂_dvd : n₂ ∣ u.val := by
      calc n₂ = Nat.gcd n₂ u.val := hm_eq.symm
        _ ∣ u.val := Nat.gcd_dvd_right n₂ u.val
    obtain ⟨q, hq⟩ := hn₂_dvd
    have huO := (mem_omegaSet_iff hn₂.pos a u).mp (hU₀_sub hu)
    apply ZMod.val_injective
    rw [extBaseU0_def]
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · have hmul : orderOf a * n₂ = n₂ := by rw [ht, one_mul]
      have hu_lt : u.val < n₂ := by
        calc u.val < orderOf a * n₂ := u.val_lt
          _ = n₂ := hmul
      have hu0 : u.val = 0 := Nat.eq_zero_of_dvd_of_lt (⟨q, hq⟩) hu_lt
      rw [hu0, ZMod.val_natCast, hmul, mul_comm (extShiftCoeff a n₂) n₂, Nat.mul_mod_right]
    · have hmul : orderOf a * n₂ = 3 * n₂ := congrArg (· * n₂) ht
      have hu_lt : u.val < 3 * n₂ := by
        calc u.val < orderOf a * n₂ := u.val_lt
          _ = 3 * n₂ := hmul
      have hq_lt : q < 3 := by rw [hq, mul_comm] at hu_lt; exact Nat.lt_of_mul_lt_mul_right hu_lt
      have hu3 : u.val % 3 = 1 :=
        (congrArg (fun t ↦ u.val % t) ht).symm.trans (huO.trans (by rw [ht]))
      have hndvd3 : ¬ 3 ∣ n₂ := (Nat.prime_three.coprime_iff_not_dvd).mp hcop3
      have hlt_b : extShiftCoeff a n₂ * n₂ < orderOf a * n₂ := by
        have := hn₂.pos
        rw [hmul, extShiftCoeff_def]; split_ifs <;> omega
      rw [ZMod.val_natCast_of_lt hlt_b, hq, extShiftCoeff_def]
      split_ifs with h1
      · have hn1 : n₂ % 3 = 1 := h1.resolve_left (by omega)
        interval_cases q <;> omega
      · have hn2 : n₂ % 3 = 2 := by
          have : n₂ % 3 ≠ 1 := fun h1' ↦ h1 (Or.inr h1')
          omega
        interval_cases q <;> omega
  have hU₀_card : U₀.card = 1 := by rw [hU₀_eq, Finset.card_singleton]
  have hT' : IsSplitting n₁ a T₀ T₁ T₂ (-2) ∨
      (IsTrivialSplitting n₁ a T₀ T₁ T₂ ∧ Int.gcd (-2) (orderOf a * n₁) = 1 ∧
        ∀ s ∈ T₀, (cyclotomicCoset4 (orderOf a * n₁) s).image
          (multiplier (orderOf a * n₁) (-2)) = cyclotomicCoset4 (orderOf a * n₁) s) := by
    rcases hT with hTs | ⟨hTtr, hj⟩
    · exact Or.inl hTs
    · refine Or.inr ⟨hTtr, ?_, ?_⟩
      · have hcop4₁ : Nat.Coprime 4 (orderOf a * n₁) := coprime_four_orderOf_mul hn₁ a
        have hcop2₁ : Nat.Coprime 2 (orderOf a * n₁) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4₁
          exact hcop4₁
        change ((-2 : ℤ).natAbs).gcd ((orderOf a : ℤ) * (n₁ : ℤ)).natAbs = 1
        rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, show (-2 : ℤ).natAbs = 2 by rfl]
        exact hcop2₁.gcd_eq_one
      · rw [hTtr.1]
        exact (exists_dvd_two_pow_odd_add_one_iff_forall_fix_coset hn₁ a).mp hj
  obtain ⟨hS, hS₀, hS₁, hS₂⟩ :=
    extSplit_isSplitting_of_card_eq_one hn₁ hn₂ a hT' hU hU₀_card
  exact ⟨hS, hU₀_card, hS₀, hS₁, hS₂⟩

end TheoremT4

end Papers.arxiv_2312_06504
