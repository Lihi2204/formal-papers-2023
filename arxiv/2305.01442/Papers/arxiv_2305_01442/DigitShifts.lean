module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Kumar, Sudhan Majhi, Subhabrata
   Paul, "A Direct Construction of Optimal Symmetrical Z-Complementary Code Sets of Prime Power
   Lengths", arXiv:2305.01442 (v1), https://arxiv.org/abs/2305.01442v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementaryCode.CorrelationBound
public import PaperLib.InformationTheory.Coding.ComplementaryCode.MultivariablePhase

import TauCeti.Data.ZMod.Count

/-!
# Little-Endian Digit Shifts and Linear Phase Sum Orthogonality

This module provides single-coordinate little-endian $p$-ary digit updates and cyclic shifts on
`Fin (p ^ m)` built directly over `InformationTheory.littleEndianDigit` and
`InformationTheory.littleEndianDigitEquiv`, together with modular subgroup scaling and prime
character sum orthogonality via `InformationTheory.rootOfUnity`.

## Main declarations

* `Papers.arxiv_2305_01442.updateLittleEndianDigit`,
  `Papers.arxiv_2305_01442.shiftLittleEndianDigit`,
  `Papers.arxiv_2305_01442.shiftLittleEndianDigitEquiv`: coordinate-wise little-endian digit
  update and cyclic shift equivalences preserving integer differences $s - r$ when coordinate
  $i_0$ agrees.
* `Papers.arxiv_2305_01442.mul_div_mul_natCast_eq`,
  `Papers.arxiv_2305_01442.mul_div_mul_sub_eq`,
  `Papers.arxiv_2305_01442.rootOfUnity_mul_div_val`: modular scaling identities for $p \mid q$.
* `Papers.arxiv_2305_01442.sum_rootOfUnity_zmod_eq_zero_of_prime`,
  `Papers.arxiv_2305_01442.sum_rootOfUnity_linear_littleEndian_eq_zero`: prime character sum
  vanishing and balancedness of nontrivial linear forms in little-endian $p$-ary digits.

## Source correspondence

Supports the cancellation and orthogonality arguments of Section III
(`arXiv:2305.01442v1`, `accepted_isit_v1.tex`, Theorem 1, lines 284–377).

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2305_01442

/-! ### Little-Endian Digit Updates and Cyclic Shifts -/

section LittleEndianShifts

/-- Replace the `i₀`-th little-endian base-$p$ digit of `r : Fin (p ^ m)` with `d : Fin p`. -/
def updateLittleEndianDigit (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m)) (i₀ : Fin m)
    (d : Fin p) : Fin (p ^ m) :=
  (InformationTheory.littleEndianDigitEquiv p m hp).symm
    (Function.update (InformationTheory.littleEndianDigitEquiv p m hp r) i₀ d)

/-- Definitional formula for `updateLittleEndianDigit`. -/
theorem updateLittleEndianDigit_def (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m)) (i₀ : Fin m)
    (d : Fin p) :
    updateLittleEndianDigit p m hp r i₀ d =
      (InformationTheory.littleEndianDigitEquiv p m hp).symm
        (Function.update (InformationTheory.littleEndianDigitEquiv p m hp r) i₀ d) := by
  rfl

/-- Reading coordinate `i₀` of `updateLittleEndianDigit p m hp r i₀ d` returns `d`. -/
@[simp, grind =]
theorem littleEndianDigit_updateLittleEndianDigit_self (p m : ℕ) (hp : 0 < p)
    (r : Fin (p ^ m)) (i₀ : Fin m) (d : Fin p) :
    InformationTheory.littleEndianDigit p m hp (updateLittleEndianDigit p m hp r i₀ d) i₀ = d := by
  rw [updateLittleEndianDigit_def, ← InformationTheory.littleEndianDigitEquiv_apply,
    Equiv.apply_symm_apply, Function.update_self]

/-- Reading any coordinate `i ≠ i₀` of `updateLittleEndianDigit p m hp r i₀ d` returns the
original digit `InformationTheory.littleEndianDigit p m hp r i`. -/
@[simp, grind =]
theorem littleEndianDigit_updateLittleEndianDigit_of_ne (p m : ℕ) (hp : 0 < p)
    (r : Fin (p ^ m)) (i₀ : Fin m) (d : Fin p) {i : Fin m} (hi : i ≠ i₀) :
    InformationTheory.littleEndianDigit p m hp (updateLittleEndianDigit p m hp r i₀ d) i =
      InformationTheory.littleEndianDigit p m hp r i := by
  rw [updateLittleEndianDigit_def, ← InformationTheory.littleEndianDigitEquiv_apply,
    Equiv.apply_symm_apply, Function.update_of_ne hi,
    InformationTheory.littleEndianDigitEquiv_apply]

/-- Updating coordinate `i₀` with its existing digit leaves `r` unchanged. -/
@[simp]
theorem updateLittleEndianDigit_self (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m)) (i₀ : Fin m) :
    updateLittleEndianDigit p m hp r i₀ (InformationTheory.littleEndianDigit p m hp r i₀) = r := by
  rw [updateLittleEndianDigit_def, InformationTheory.littleEndianDigitEquiv_apply,
    ← InformationTheory.littleEndianDigitEquiv_apply p m hp r, Function.update_eq_self,
    Equiv.symm_apply_apply]

/-- Updating coordinate `i₀` twice overwrites the first digit update. -/
@[simp]
theorem updateLittleEndianDigit_idem (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m)) (i₀ : Fin m)
    (d₁ d₂ : Fin p) :
    updateLittleEndianDigit p m hp (updateLittleEndianDigit p m hp r i₀ d₁) i₀ d₂ =
      updateLittleEndianDigit p m hp r i₀ d₂ := by
  apply (InformationTheory.littleEndianDigitEquiv p m hp).injective
  ext i
  rcases eq_or_ne i i₀ with rfl | hi
  · simp [InformationTheory.littleEndianDigitEquiv_apply]
  · simp [InformationTheory.littleEndianDigitEquiv_apply, hi]

/-- Exact integer identity relating `(updateLittleEndianDigit p m hp r i₀ d).1` and `r.1`. -/
theorem val_updateLittleEndianDigit_add (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m))
    (i₀ : Fin m) (d : Fin p) :
    (updateLittleEndianDigit p m hp r i₀ d).1 +
        (InformationTheory.littleEndianDigit p m hp r i₀).1 * p ^ i₀.1 =
      r.1 + d.1 * p ^ i₀.1 := by
  have hr : r.1 = ∑ i : Fin m, (InformationTheory.littleEndianDigit p m hp r i).1 * p ^ i.1 :=
    (InformationTheory.sum_littleEndianDigit_mul_pow p m hp r).symm
  have hu : (updateLittleEndianDigit p m hp r i₀ d).1 =
      ∑ i : Fin m,
        (InformationTheory.littleEndianDigit p m hp
          (updateLittleEndianDigit p m hp r i₀ d) i).1 * p ^ i.1 :=
    (InformationTheory.sum_littleEndianDigit_mul_pow p m hp _).symm
  rw [hu, hr, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [littleEndianDigit_updateLittleEndianDigit_self]
  have herase :
      (∑ i ∈ Finset.univ.erase i₀,
        (InformationTheory.littleEndianDigit p m hp
          (updateLittleEndianDigit p m hp r i₀ d) i).1 * p ^ i.1) =
      ∑ i ∈ Finset.univ.erase i₀,
        (InformationTheory.littleEndianDigit p m hp r i).1 * p ^ i.1 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [littleEndianDigit_updateLittleEndianDigit_of_ne p m hp r i₀ d
      (Finset.ne_of_mem_erase hi)]
  rw [herase]
  ring

/-- Updating coordinate `i₀` to the same digit `d` in two indices agreeing at `i₀` preserves
their integer difference `s - r`. -/
theorem int_val_updateLittleEndianDigit_sub_eq (p m : ℕ) (hp : 0 < p) {r s : Fin (p ^ m)}
    {i₀ : Fin m}
    (hdig : InformationTheory.littleEndianDigit p m hp r i₀ =
      InformationTheory.littleEndianDigit p m hp s i₀) (d : Fin p) :
    ((updateLittleEndianDigit p m hp s i₀ d).1 : ℤ) -
        ((updateLittleEndianDigit p m hp r i₀ d).1 : ℤ) =
      (s.1 : ℤ) - (r.1 : ℤ) := by
  have hr := val_updateLittleEndianDigit_add p m hp r i₀ d
  have hs := val_updateLittleEndianDigit_add p m hp s i₀ d
  rw [hdig] at hr
  omega

/-- Cyclically shift the `i₀`-th little-endian $p$-ary digit of `r : Fin (p ^ m)` by
`j : ZMod p`. -/
def shiftLittleEndianDigit (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m)) (i₀ : Fin m)
    (j : ZMod p) : Fin (p ^ m) :=
  have : NeZero p := ⟨hp.ne'⟩
  updateLittleEndianDigit p m hp r i₀
    ⟨(((InformationTheory.littleEndianDigit p m hp r i₀).1 : ZMod p) + j).val, ZMod.val_lt _⟩

/-- Definitional formula for `shiftLittleEndianDigit`. -/
theorem shiftLittleEndianDigit_def (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m)) (i₀ : Fin m)
    (j : ZMod p) :
    shiftLittleEndianDigit p m hp r i₀ j =
      have : NeZero p := ⟨hp.ne'⟩
      updateLittleEndianDigit p m hp r i₀
        ⟨(((InformationTheory.littleEndianDigit p m hp r i₀).1 : ZMod p) + j).val,
          ZMod.val_lt _⟩ := by
  rfl

/-- Reading the shifted coordinate `i₀` in `ZMod p` adds `j`. -/
@[grind =]
theorem natCast_littleEndianDigit_shiftLittleEndianDigit_self (p m : ℕ) (hp : 0 < p)
    (r : Fin (p ^ m)) (i₀ : Fin m) (j : ZMod p) :
    ((InformationTheory.littleEndianDigit p m hp
        (shiftLittleEndianDigit p m hp r i₀ j) i₀).1 : ZMod p) =
      ((InformationTheory.littleEndianDigit p m hp r i₀).1 : ZMod p) + j := by
  have : NeZero p := ⟨hp.ne'⟩
  rw [shiftLittleEndianDigit_def, littleEndianDigit_updateLittleEndianDigit_self,
    ZMod.natCast_zmod_val]

/-- Reading any coordinate `i ≠ i₀` of `shiftLittleEndianDigit p m hp r i₀ j` returns the
original digit. -/
@[simp, grind =]
theorem littleEndianDigit_shiftLittleEndianDigit_of_ne (p m : ℕ) (hp : 0 < p)
    (r : Fin (p ^ m)) (i₀ : Fin m) (j : ZMod p) {i : Fin m} (hi : i ≠ i₀) :
    InformationTheory.littleEndianDigit p m hp (shiftLittleEndianDigit p m hp r i₀ j) i =
      InformationTheory.littleEndianDigit p m hp r i := by
  rw [shiftLittleEndianDigit_def, littleEndianDigit_updateLittleEndianDigit_of_ne _ _ _ _ _ _ hi]

/-- Shifting coordinate `i₀` by `0 : ZMod p` is the identity. -/
@[simp]
theorem shiftLittleEndianDigit_zero (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m)) (i₀ : Fin m) :
    shiftLittleEndianDigit p m hp r i₀ 0 = r := by
  apply (InformationTheory.littleEndianDigitEquiv p m hp).injective
  ext i
  rcases eq_or_ne i i₀ with rfl | hi
  · simp only [InformationTheory.littleEndianDigitEquiv_apply]
    have hcast :
        ((InformationTheory.littleEndianDigit p m hp
            (shiftLittleEndianDigit p m hp r i 0) i).1 : ZMod p) =
          ((InformationTheory.littleEndianDigit p m hp r i).1 : ZMod p) := by
      rw [natCast_littleEndianDigit_shiftLittleEndianDigit_self, add_zero]
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p m hp _ i).2,
      ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p m hp r i).2] at hval
  · simp [InformationTheory.littleEndianDigitEquiv_apply, hi]

/-- Sequential cyclic shifts at coordinate `i₀` add in `ZMod p`. -/
@[simp]
theorem shiftLittleEndianDigit_add (p m : ℕ) (hp : 0 < p) (r : Fin (p ^ m)) (i₀ : Fin m)
    (j₁ j₂ : ZMod p) :
    shiftLittleEndianDigit p m hp (shiftLittleEndianDigit p m hp r i₀ j₁) i₀ j₂ =
      shiftLittleEndianDigit p m hp r i₀ (j₁ + j₂) := by
  apply (InformationTheory.littleEndianDigitEquiv p m hp).injective
  ext i
  rcases eq_or_ne i i₀ with rfl | hi
  · simp only [InformationTheory.littleEndianDigitEquiv_apply]
    have hcast :
        ((InformationTheory.littleEndianDigit p m hp
            (shiftLittleEndianDigit p m hp
              (shiftLittleEndianDigit p m hp r i j₁) i j₂) i).1 : ZMod p) =
          ((InformationTheory.littleEndianDigit p m hp
            (shiftLittleEndianDigit p m hp r i (j₁ + j₂)) i).1 : ZMod p) := by
      rw [natCast_littleEndianDigit_shiftLittleEndianDigit_self,
        natCast_littleEndianDigit_shiftLittleEndianDigit_self,
        natCast_littleEndianDigit_shiftLittleEndianDigit_self, add_assoc]
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p m hp _ i).2,
      ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p m hp _ i).2] at hval
  · simp [InformationTheory.littleEndianDigitEquiv_apply, hi]

/-- Cyclic digit shift at coordinate `i₀` by `j : ZMod p` as a bijection
`Fin (p ^ m) ≃ Fin (p ^ m)`. -/
def shiftLittleEndianDigitEquiv (p m : ℕ) (hp : 0 < p) (i₀ : Fin m) (j : ZMod p) :
    Fin (p ^ m) ≃ Fin (p ^ m) where
  toFun r := shiftLittleEndianDigit p m hp r i₀ j
  invFun r := shiftLittleEndianDigit p m hp r i₀ (-j)
  left_inv r := by
    dsimp only
    rw [shiftLittleEndianDigit_add, add_neg_cancel, shiftLittleEndianDigit_zero]
  right_inv r := by
    dsimp only
    rw [shiftLittleEndianDigit_add, neg_add_cancel, shiftLittleEndianDigit_zero]

/-- Forward evaluation of `shiftLittleEndianDigitEquiv`. -/
@[simp, grind =]
theorem shiftLittleEndianDigitEquiv_apply (p m : ℕ) (hp : 0 < p) (i₀ : Fin m) (j : ZMod p)
    (r : Fin (p ^ m)) :
    shiftLittleEndianDigitEquiv p m hp i₀ j r = shiftLittleEndianDigit p m hp r i₀ j := by
  rfl

/-- Shifting coordinate `i₀` by `j : ZMod p` in two indices agreeing at `i₀` preserves `s - r`. -/
theorem int_val_shiftLittleEndianDigit_sub_eq (p m : ℕ) (hp : 0 < p) {r s : Fin (p ^ m)}
    {i₀ : Fin m}
    (hdig : InformationTheory.littleEndianDigit p m hp r i₀ =
      InformationTheory.littleEndianDigit p m hp s i₀) (j : ZMod p) :
    ((shiftLittleEndianDigit p m hp s i₀ j).1 : ℤ) -
        ((shiftLittleEndianDigit p m hp r i₀ j).1 : ℤ) =
      (s.1 : ℤ) - (r.1 : ℤ) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hs_eq : shiftLittleEndianDigit p m hp s i₀ j =
      updateLittleEndianDigit p m hp s i₀
        ⟨(((InformationTheory.littleEndianDigit p m hp r i₀).1 : ZMod p) + j).val,
          ZMod.val_lt _⟩ := by
    rw [shiftLittleEndianDigit_def, hdig]
  rw [hs_eq, shiftLittleEndianDigit_def]
  exact int_val_updateLittleEndianDigit_sub_eq p m hp hdig _

end LittleEndianShifts

/-! ### Modular Subgroup Scaling and Prime Character Orthogonality -/

section ModularAndOrthogonality

/-- Congruence lifting for products when scaling by `q / p` modulo `q` under `p ∣ q`. -/
theorem mul_div_mul_natCast_eq {p q : ℕ} (hp : 0 < p) (hpq : p ∣ q)
    (a b : ℕ) (u : ZMod p) (hu : (a : ZMod p) * (b : ZMod p) = u) :
    ((q / p : ℕ) : ZMod q) * ((a * b : ℕ) : ZMod q) =
      ((q / p : ℕ) : ZMod q) * (u.val : ZMod q) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hmod : a * b ≡ u.val [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, hu, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ (a * b : ℤ) - (u.val : ℤ) := by
    exact_mod_cast (Nat.modEq_iff_dvd.mp hmod.symm)
  obtain ⟨d, hd⟩ := hpq
  have hqp : q / p = d := by rw [hd, Nat.mul_div_cancel_left _ hp]
  rw [hqp]
  have heq : (d : ℤ) * ((a * b : ℕ) : ℤ) - (d : ℤ) * (u.val : ℤ) = (q : ℤ) * k := by
    calc (d : ℤ) * ((a * b : ℕ) : ℤ) - (d : ℤ) * (u.val : ℤ)
        = (d : ℤ) * ((a * b : ℤ) - (u.val : ℤ)) := by push_cast; ring
      _ = (d : ℤ) * ((p : ℤ) * k) := by rw [hk]
      _ = ((p * d : ℕ) : ℤ) * k := by push_cast; ring
      _ = (q : ℤ) * k := by rw [← hd]
  have hcast := congrArg (Int.cast : ℤ → ZMod q) heq
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    sub_eq_zero] at hcast
  exact hcast

/-- Congruence lifting for differences when scaling by `q / p` modulo `q` under `p ∣ q`. -/
theorem mul_div_mul_sub_eq {p q : ℕ} (hp : 0 < p) (hpq : p ∣ q)
    (a b : ℕ) (u : ZMod p) (hu : (a : ZMod p) - (b : ZMod p) = u) :
    ((q / p : ℕ) : ZMod q) * ((a : ZMod q) - (b : ZMod q)) =
      ((q / p : ℕ) : ZMod q) * (u.val : ZMod q) := by
  have : NeZero p := ⟨hp.ne'⟩
  have hmod : (a : ℤ) - (b : ℤ) ≡ (u.val : ℤ) [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, hu]
  obtain ⟨k, hk⟩ : (p : ℤ) ∣ ((a : ℤ) - (b : ℤ)) - (u.val : ℤ) :=
    Int.modEq_iff_dvd.mp hmod.symm
  obtain ⟨d, hd⟩ := hpq
  have hqp : q / p = d := by rw [hd, Nat.mul_div_cancel_left _ hp]
  rw [hqp]
  have heq : (d : ℤ) * ((a : ℤ) - (b : ℤ)) - (d : ℤ) * (u.val : ℤ) = (q : ℤ) * k := by
    calc (d : ℤ) * ((a : ℤ) - (b : ℤ)) - (d : ℤ) * (u.val : ℤ)
        = (d : ℤ) * (((a : ℤ) - (b : ℤ)) - (u.val : ℤ)) := by ring
      _ = (d : ℤ) * ((p : ℤ) * k) := by rw [hk]
      _ = ((p * d : ℕ) : ℤ) * k := by push_cast; ring
      _ = (q : ℤ) * k := by rw [← hd]
  have hcast := congrArg (Int.cast : ℤ → ZMod q) heq
  push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, sub_eq_zero] at hcast
  exact hcast

/-- Embedding of `InformationTheory.rootOfUnity p hp d` into `InformationTheory.rootOfUnity q hq`
via `q / p` scaling when `p ∣ q`. -/
theorem rootOfUnity_mul_div_val {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ∣ q) (d : ZMod p) :
    InformationTheory.rootOfUnity q hq (((q / p : ℕ) : ZMod q) * (d.val : ZMod q)) =
      InformationTheory.rootOfUnity p hp d := by
  have : NeZero p := ⟨hp.ne'⟩
  have h := InformationTheory.rootOfUnity_mul_div hp hq hpq (d.val : ℤ)
  rw [Int.cast_natCast] at h
  simpa [ZMod.natCast_zmod_val] using h

/-- For prime `p`, `c ≠ 0` in `ZMod p`, and `b : ZMod p`, summing
`InformationTheory.rootOfUnity p hp (c * j + b)` over `j : ZMod p` vanishes. -/
theorem sum_rootOfUnity_zmod_eq_zero_of_prime {p : ℕ} (hp : p.Prime) [NeZero p] {c : ZMod p}
    (hc : c ≠ 0) (b : ZMod p) :
    ∑ j : ZMod p, InformationTheory.rootOfUnity p hp.pos (c * j + b) = 0 := by
  have hterm : ∀ j : ZMod p,
      InformationTheory.rootOfUnity p hp.pos (c * j + b) =
        InformationTheory.rootOfUnity p hp.pos b *
          InformationTheory.rootOfUnity p hp.pos (c * j) := fun j ↦ by
    rw [add_comm, InformationTheory.rootOfUnity_add hp.pos]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ j : ZMod p, InformationTheory.rootOfUnity p hp.pos (c * j) = 0 := by
    have hz := ZMod.sum_val_eq_sum_range (n := p)
      (fun k : ℕ ↦ InformationTheory.rootOfUnity p hp.pos (c * (k : ZMod p)))
    rw [← Fin.sum_univ_eq_sum_range] at hz
    have h1 : (∑ j : ZMod p, InformationTheory.rootOfUnity p hp.pos (c * j)) =
        ∑ j : Fin p, InformationTheory.rootOfUnity p hp.pos (c * (j.1 : ZMod p)) :=
      (Finset.sum_congr rfl fun j _ ↦ by simp only [ZMod.natCast_zmod_val]).trans hz
    rw [h1]
    have hcast : ∀ j : Fin p,
        InformationTheory.rootOfUnity p hp.pos (c * (j.1 : ZMod p)) =
          InformationTheory.rootOfUnity p hp.pos
            ((((c.val : ℤ) : ZMod p)) * ((j.1 : ℕ) : ZMod p)) := fun j ↦ by
      congr 2
      simp
    simp_rw [hcast]
    have hc_ndvd : ¬ ((p : ℤ) ∣ (c.val : ℤ)) := by
      intro hd
      have hlt : c.val < p := ZMod.val_lt c
      have hpos : 0 < c.val := Nat.pos_of_ne_zero fun h0 ↦ hc (by
        rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero])
      have hle : (p : ℤ) ≤ (c.val : ℤ) := Int.le_of_dvd (by omega) hd
      omega
    exact InformationTheory.sum_rootOfUnity_eq_zero hp.two_le hc_ndvd
  rw [hsum, mul_zero]

/-- Balancedness of nontrivial `ZMod p`-linear forms in the little-endian $p$-ary digits of
`r : Fin (p ^ m)` embedded into `ZMod q` via `q / p` for prime `p ∣ q`. -/
theorem sum_rootOfUnity_linear_littleEndian_eq_zero {p q m : ℕ} (hp : p.Prime) (hq : 0 < q)
    (hpq : p ∣ q) (c : Fin m → ZMod p) (hc : ∃ i₀ : Fin m, c i₀ ≠ 0) (b : ZMod q) :
    ∑ r : Fin (p ^ m),
      InformationTheory.rootOfUnity q hq
        (b + ((q / p : ℕ) : ZMod q) *
          ∑ i : Fin m, ((c i).val : ZMod q) *
            ((InformationTheory.littleEndianDigit p m hp.pos r i).val : ZMod q)) = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨i₀, hci₀⟩ := hc
  let step : ZMod q := ((q / p : ℕ) : ZMod q)
  let F : Fin (p ^ m) → ℂ := fun r ↦
    InformationTheory.rootOfUnity q hq
      (b + step * ∑ i : Fin m, ((c i).val : ZMod q) *
        ((InformationTheory.littleEndianDigit p m hp.pos r i).val : ZMod q))
  change ∑ r : Fin (p ^ m), F r = 0
  have hshift : ∀ j : ZMod p, ∑ r : Fin (p ^ m), F r =
      ∑ r : Fin (p ^ m), F (shiftLittleEndianDigit p m hp.pos r i₀ j) := fun j ↦
    (Fintype.sum_equiv (shiftLittleEndianDigitEquiv p m hp.pos i₀ j)
      (fun r ↦ F (shiftLittleEndianDigit p m hp.pos r i₀ j)) F (fun _ ↦ rfl)).symm
  have hmul : (p : ℂ) * ∑ r : Fin (p ^ m), F r =
      ∑ r : Fin (p ^ m), ∑ j : ZMod p, F (shiftLittleEndianDigit p m hp.pos r i₀ j) := by
    calc (p : ℂ) * ∑ r : Fin (p ^ m), F r
        = ∑ _j : ZMod p, ∑ r : Fin (p ^ m), F r := by simp
      _ = ∑ j : ZMod p, ∑ r : Fin (p ^ m), F (shiftLittleEndianDigit p m hp.pos r i₀ j) :=
          Finset.sum_congr rfl fun j _ ↦ hshift j
      _ = ∑ r : Fin (p ^ m), ∑ j : ZMod p, F (shiftLittleEndianDigit p m hp.pos r i₀ j) :=
          Finset.sum_comm
  have hinner : ∀ r : Fin (p ^ m),
      ∑ j : ZMod p, F (shiftLittleEndianDigit p m hp.pos r i₀ j) = 0 := by
    intro r
    let rest : ZMod q := b + step *
      ∑ i ∈ Finset.univ.erase i₀, ((c i).val : ZMod q) *
        ((InformationTheory.littleEndianDigit p m hp.pos r i).val : ZMod q)
    have hF : ∀ j : ZMod p,
        F (shiftLittleEndianDigit p m hp.pos r i₀ j) =
          InformationTheory.rootOfUnity q hq rest *
            InformationTheory.rootOfUnity p hp.pos
              (c i₀ * j + c i₀ *
                ((InformationTheory.littleEndianDigit p m hp.pos r i₀).1 : ZMod p)) := by
      intro j
      dsimp only [F, rest]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have herase :
          (∑ i ∈ Finset.univ.erase i₀,
            ((c i).val : ZMod q) *
              ((InformationTheory.littleEndianDigit p m hp.pos
                (shiftLittleEndianDigit p m hp.pos r i₀ j) i).val : ZMod q)) =
          ∑ i ∈ Finset.univ.erase i₀, ((c i).val : ZMod q) *
            ((InformationTheory.littleEndianDigit p m hp.pos r i).val : ZMod q) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [littleEndianDigit_shiftLittleEndianDigit_of_ne p m hp.pos r i₀ j
          (Finset.ne_of_mem_erase hi)]
      rw [herase]
      have hexp :
          b + step * (((c i₀).val : ZMod q) *
              ((InformationTheory.littleEndianDigit p m hp.pos
                (shiftLittleEndianDigit p m hp.pos r i₀ j) i₀).val : ZMod q) +
            ∑ i ∈ Finset.univ.erase i₀, ((c i).val : ZMod q) *
              ((InformationTheory.littleEndianDigit p m hp.pos r i).val : ZMod q)) =
          (b + step * ∑ i ∈ Finset.univ.erase i₀,
            ((c i).val : ZMod q) *
              ((InformationTheory.littleEndianDigit p m hp.pos r i).val : ZMod q)) +
          step * (((c i₀).val : ZMod q) *
            ((InformationTheory.littleEndianDigit p m hp.pos
              (shiftLittleEndianDigit p m hp.pos r i₀ j) i₀).val : ZMod q)) := by
        ring
      rw [hexp, InformationTheory.rootOfUnity_add hq]
      congr 1
      let u : ZMod p :=
        c i₀ * j + c i₀ * ((InformationTheory.littleEndianDigit p m hp.pos r i₀).1 : ZMod p)
      have hu : ((c i₀).val : ZMod p) *
          ((InformationTheory.littleEndianDigit p m hp.pos
            (shiftLittleEndianDigit p m hp.pos r i₀ j) i₀).val : ZMod p) = u := by
        rw [InformationTheory.littleEndianDigit_val, ZMod.natCast_zmod_val,
          ← InformationTheory.littleEndianDigit_val (hp := hp.pos),
          natCast_littleEndianDigit_shiftLittleEndianDigit_self]
        dsimp only [u]
        ring
      have hdiv := mul_div_mul_natCast_eq hp.pos hpq (c i₀).val
        (InformationTheory.littleEndianDigit p m hp.pos
          (shiftLittleEndianDigit p m hp.pos r i₀ j) i₀).val u hu
      dsimp only [step]
      rw [← Nat.cast_mul, hdiv, rootOfUnity_mul_div_val hp.pos hq hpq u]
    simp_rw [hF, ← Finset.mul_sum]
    rw [sum_rootOfUnity_zmod_eq_zero_of_prime hp hci₀, mul_zero]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply mul_left_cancel₀ hp_ne
  rw [hmul, Finset.sum_eq_zero (fun r _ ↦ hinner r), mul_zero]

end ModularAndOrthogonality

end Papers.arxiv_2305_01442
