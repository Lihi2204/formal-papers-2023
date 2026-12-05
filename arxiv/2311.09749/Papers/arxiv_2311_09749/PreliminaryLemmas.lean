module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Hosseini, Wu Jing, "Commuting Jordan
   derivations on triangular rings are zero", arXiv:2311.09749,
   https://arxiv.org/abs/2311.09749. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_09749/README.md.
-/

public import Papers.arxiv_2311_09749.Defs

import Mathlib.Tactic.Abel

/-!
# Preliminary Algebraic Lemmas for Commuting Jordan Derivations

This module establishes the structural and commutator identities from Section 1 and Section 2 of
`arXiv:2311.09749`:

1. Necessary and sufficient conditions for a triangular ring `TriangularRing A M B` to admit a
   multiplicative identity, together with elementwise sandwich characterizations of non-unital
   semiprime rings and annihilation elimination in rings that are semiprime or satisfy
   Condition (P).
2. **Lemma 1**: linearization identities for a commuting Jordan derivation `Δ` on a
   2-torsion-free associative ring `R`:
   - `Δ (x * y + y * x) = (2 : ℕ) • (x * Δ y + y * Δ x)`,
   - `Δ (x * y + y * x) = (2 : ℕ) • (Δ x * y + Δ y * x)`,
   - `Δ (x * y * x) = (3 : ℕ) • (Δ x * y * x) + Δ y * (x * x) - Δ x * x * y`,
   - `Δ (x * y * x) = (x * x) * Δ y + (3 : ℕ) • (x * y * Δ x) - y * x * Δ x`.
3. **Lemma 2**: if `R` is a 2-torsion-free associative ring and `a ∈ Z(R)` satisfies
   `x ^ 2 * a = 0` for all `x : R`, then `a = 0` whenever `R` is semiprime or satisfies
   Condition (P).
4. **Lemma 3** (`\label{2*}`, Vukman): if `R` is a semiprime associative ring and `f : R →+ R` is
   an additive map satisfying `∀ x, f x * x = 0` or `∀ x, x * f x = 0`, then `f = 0`.

## Main declarations

* `TriangularRing.exists_twoSidedOne_imp`: if `TriangularRing A M B` has a two-sided identity,
  then both `A` and `B` have two-sided identities.
* `isSemiprimeRing_iff_forall_mul_mul_eq_zero`: elementwise sandwich characterization
  `a * r * a = 0` for non-unital semiprime rings.
* `eq_zero_of_forall_mul_right_eq_zero`, `eq_zero_of_forall_mul_left_eq_zero`: annihilation
  elimination in rings that are semiprime or satisfy Condition (P).
* `lemma1_i`, `lemma1_ii`, `lemma1_iii`, `lemma1_iv`, `lemma1`: four identities for commuting
  Jordan derivations on 2-torsion-free rings.
* `lemma1Star_i`, `lemma1Star_ii`, `lemma1Star`: vanishing of central elements annihilating all
  squares in semiprime or Condition (P) rings.
* `lemma2Star_right`, `lemma2Star_left`, `lemma2Star`: Vukman's lemma for additive maps on
  semiprime rings.

## Source correspondence

* `main.tex`:
  * Section 1, line 91 — `TriangularRing.exists_twoSidedOne_imp`.
  * Section 1, line 71 — `isSemiprimeRing_iff_forall_mul_mul_eq_zero`,
    `eq_zero_of_forall_mul_right_eq_zero`, `eq_zero_of_forall_mul_left_eq_zero`.
  * Section 2, Lemma `\label{1}` (lines 134–161) — `lemma1_i`, `lemma1_ii`, `lemma1_iii`,
    `lemma1_iv`, `lemma1`.
  * Section 2, Lemma `\label{1*}` (lines 163–170) — `lemma1Star_i`, `lemma1Star_ii`, `lemma1Star`.
  * Section 2, Lemma `\label{2*}` (lines 172–173) — `lemma2Star_right`, `lemma2Star_left`,
    `lemma2Star`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09749

open MulOpposite

universe u v w

/-! ### 1. Unitality of Triangular Rings and Non-Unital Semiprime Characterization -/

section TriangularUnitality

/-- If `TriangularRing A M B` admits a two-sided multiplicative identity `e`, then `e.topLeft` is a
two-sided multiplicative identity of `A` and `e.botRight` is a two-sided multiplicative identity
of `B`. -/
theorem TriangularRing.exists_twoSidedOne_imp {A : Type u} {M : Type v} {B : Type w}
    [NonUnitalRing A] [NonUnitalRing B] [AddCommGroup M]
    [NonUnitalModule A M] [NonUnitalModule Bᵐᵒᵖ M]
    (h : ∃ e : TriangularRing A M B, ∀ x : TriangularRing A M B, e * x = x ∧ x * e = x) :
    (∃ eA : A, ∀ a : A, eA * a = a ∧ a * eA = a) ∧
      (∃ eB : B, ∀ b : B, eB * b = b ∧ b * eB = b) := by
  obtain ⟨e, he⟩ := h
  refine ⟨⟨e.topLeft, fun a ↦ ?_⟩, ⟨e.botRight, fun b ↦ ?_⟩⟩
  · have h1 := congrArg TriangularRing.topLeft (he (TriangularRing.diagTopLeft a)).1
    have h2 := congrArg TriangularRing.topLeft (he (TriangularRing.diagTopLeft a)).2
    simpa only [TriangularRing.mul_topLeft, TriangularRing.diagTopLeft_topLeft] using ⟨h1, h2⟩
  · have h1 := congrArg TriangularRing.botRight (he (TriangularRing.diagBotRight b)).1
    have h2 := congrArg TriangularRing.botRight (he (TriangularRing.diagBotRight b)).2
    simpa only [TriangularRing.mul_botRight, TriangularRing.diagBotRight_botRight] using ⟨h1, h2⟩

end TriangularUnitality

section SemiprimeAndConditionP

variable {R : Type u} [NonUnitalRing R]

private lemma span_range_mul_self_eq_zero {a : R} (ha : ∀ r : R, a * r * a = 0) :
    let J : TwoSidedIdeal R := TwoSidedIdeal.span (Set.range fun r : R ↦ a * r)
    ∀ u ∈ J, ∀ v ∈ J, u * v = 0 := by
  intro J u hu v hv
  have hgen : ∀ w ∈ J, ∀ r : R, (a * r) * w = 0 := by
    intro w hw
    induction hw using TwoSidedIdeal.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      intro r
      calc
        a * r * (a * t) = a * r * a * t := by rw [← mul_assoc]
        _ = 0 * t := by rw [ha r]
        _ = 0 := zero_mul t
    | zero => intro r; exact mul_zero _
    | add x y _ _ ihx ihy =>
      intro r
      rw [mul_add, ihx r, ihy r, add_zero]
    | neg x _ ihx =>
      intro r
      rw [mul_neg, ihx r, neg_zero]
    | left_absorb s x _ ihx =>
      intro r
      calc
        a * r * (s * x) = a * (r * s) * x := by rw [← mul_assoc, ← mul_assoc]
        _ = 0 := ihx (r * s)
    | right_absorb x s _ ihx =>
      intro r
      rw [← mul_assoc, ihx r, zero_mul]
  induction hu using TwoSidedIdeal.span_induction generalizing v with
  | mem x hx =>
    obtain ⟨r, rfl⟩ := hx
    exact hgen v hv r
  | zero => exact zero_mul v
  | add x y _ _ ihx ihy =>
    rw [add_mul, ihx v hv, ihy v hv, add_zero]
  | neg x _ ihx =>
    rw [neg_mul, ihx v hv, neg_zero]
  | left_absorb s x _ ihx =>
    rw [mul_assoc, ihx v hv, mul_zero]
  | right_absorb r x _ ihx =>
    rw [mul_assoc]
    exact ihx (r * v) (J.mul_mem_left r v hv)

private lemma span_singleton_mul_self_eq_zero {a : R} (ha : ∀ r : R, a * r = 0) :
    let I : TwoSidedIdeal R := TwoSidedIdeal.span {a}
    ∀ u ∈ I, ∀ v ∈ I, u * v = 0 := by
  intro I u hu v hv
  have hgen : ∀ w ∈ I, a * w = 0 := by
    intro w hw
    induction hw using TwoSidedIdeal.span_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ha _
    | zero => exact mul_zero _
    | add x y _ _ ihx ihy =>
      rw [mul_add, ihx, ihy, add_zero]
    | neg x _ ihx =>
      rw [mul_neg, ihx, neg_zero]
    | left_absorb s x _ _ =>
      rw [← mul_assoc, ha s, zero_mul]
    | right_absorb r x _ ihx =>
      rw [← mul_assoc, ihx, zero_mul]
  induction hu using TwoSidedIdeal.span_induction generalizing v with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact hgen v hv
  | zero => exact zero_mul v
  | add x y _ _ ihx ihy =>
    rw [add_mul, ihx v hv, ihy v hv, add_zero]
  | neg x _ ihx =>
    rw [neg_mul, ihx v hv, neg_zero]
  | left_absorb s x _ ihx =>
    rw [mul_assoc, ihx v hv, mul_zero]
  | right_absorb r x _ ihx =>
    rw [mul_assoc]
    exact ihx (r * v) (I.mul_mem_left r v hv)

/-- Elementwise sandwich characterization of non-unital semiprime rings: an associative ring `R`
is semiprime if and only if `(∀ r : R, a * r * a = 0) → a = 0` for all `a : R`. -/
theorem isSemiprimeRing_iff_forall_mul_mul_eq_zero :
    IsSemiprimeRing R ↔ ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0 := by
  rw [isSemiprimeRing_iff_isSemiprime_bot, TwoSidedIdeal.isSemiprime_iff]
  refine ⟨fun h a ha ↦ ?_, fun h J hJ a haJ ↦ ?_⟩
  · have hmul : ∀ r : R, a * r = 0 := by
      intro r
      let J : TwoSidedIdeal R := TwoSidedIdeal.span (Set.range fun s : R ↦ a * s)
      have hJJ : J * J ≤ ⊥ := TwoSidedIdeal.mul_le.mpr fun u hu v hv ↦ by
        rw [TwoSidedIdeal.mem_bot]
        exact span_range_mul_self_eq_zero ha u hu v hv
      have hJbot : J ≤ ⊥ := h hJJ
      exact (TwoSidedIdeal.mem_bot R).mp (hJbot (TwoSidedIdeal.subset_span ⟨r, rfl⟩))
    let I : TwoSidedIdeal R := TwoSidedIdeal.span {a}
    have hII : I * I ≤ ⊥ := TwoSidedIdeal.mul_le.mpr fun u hu v hv ↦ by
      rw [TwoSidedIdeal.mem_bot]
      exact span_singleton_mul_self_eq_zero hmul u hu v hv
    have hIbot : I ≤ ⊥ := h hII
    exact (TwoSidedIdeal.mem_bot R).mp (hIbot (TwoSidedIdeal.subset_span rfl))
  · rw [TwoSidedIdeal.mem_bot]
    refine h a fun r ↦ ?_
    have hmem : a * r * a ∈ J * J :=
      TwoSidedIdeal.mul_mem_mul (J.mul_mem_right a r haJ) haJ
    exact (TwoSidedIdeal.mem_bot R).mp (hJ hmem)

/-- In a semiprime associative ring `R`, `a * r * a = 0` for all `r : R` implies `a = 0`. -/
theorem IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero [IsSemiprimeRing R] {a : R}
    (ha : ∀ r : R, a * r * a = 0) : a = 0 :=
  isSemiprimeRing_iff_forall_mul_mul_eq_zero.mp ‹IsSemiprimeRing R› a ha

/-- In an associative ring `R` that is either semiprime or satisfies Condition (P), if
`a * r = 0` for all `r : R`, then `a = 0`. -/
theorem eq_zero_of_forall_mul_right_eq_zero
    (hR : IsSemiprimeRing R ∨ IsConditionPRing R) {a : R} (ha : ∀ r : R, a * r = 0) : a = 0 := by
  rcases hR with hsp | hcp
  · exact @IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero R _ hsp a fun r ↦ by
      rw [ha r, zero_mul]
  · exact hcp.eq_zero_of_mul_self_sandwich a fun x ↦ by
      rw [mul_assoc, ha x, mul_zero]

/-- In an associative ring `R` that is either semiprime or satisfies Condition (P), if
`r * a = 0` for all `r : R`, then `a = 0`. -/
theorem eq_zero_of_forall_mul_left_eq_zero
    (hR : IsSemiprimeRing R ∨ IsConditionPRing R) {a : R} (ha : ∀ r : R, r * a = 0) : a = 0 := by
  rcases hR with hsp | hcp
  · exact @IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero R _ hsp a fun r ↦ by
      rw [mul_assoc, ha r, mul_zero]
  · exact hcp.eq_zero_of_mul_self_sandwich a fun x ↦ by
      rw [ha x, zero_mul]

end SemiprimeAndConditionP

/-! ### 2. Lemma 1: Commuting Jordan Derivation Identities -/

section Lemma1

variable {R : Type u} [NonUnitalRing R]

/-- Every commuting Jordan derivation on an associative ring is a left Jordan derivation. -/
theorem IsJordanDerivation.isLeftJordanDerivation_of_isCommutingMap {Δ : R →+ R}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) : IsLeftJordanDerivation Δ := by
  rw [isLeftJordanDerivation_iff]
  intro a
  rw [(isJordanDerivation_iff Δ).mp hJ a, isCommutingMap_iff_mul_eq.mp hC a, two_nsmul]

/-- Every commuting Jordan derivation on an associative ring is a right Jordan derivation. -/
theorem IsJordanDerivation.isRightJordanDerivation_of_isCommutingMap {Δ : R →+ R}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) : IsRightJordanDerivation Δ := by
  rw [isRightJordanDerivation_iff]
  intro a
  rw [(isJordanDerivation_iff Δ).mp hJ a, ← isCommutingMap_iff_mul_eq.mp hC a, two_nsmul]

/-- **Lemma 1 (i)**: for a commuting Jordan derivation `Δ` on an associative ring `R`,
`Δ (x * y + y * x) = (2 : ℕ) • (x * Δ y + y * Δ x)` for all `x, y : R`. -/
theorem lemma1_i {Δ : R →+ R} (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (x y : R) :
    Δ (x * y + y * x) = (2 : ℕ) • (x * Δ y + y * Δ x) := by
  have hL := (isLeftJordanDerivation_iff Δ).mp
    (hJ.isLeftJordanDerivation_of_isCommutingMap hC)
  have hlin : Δ ((x + y) * (x + y)) = Δ (x * x) + Δ (y * y) + Δ (x * y + y * x) := by
    have hmul : (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by
      simp only [add_mul, mul_add]
      abel
    rw [hmul, map_add, map_add]
  have hleft : Δ ((x + y) * (x + y)) =
      (2 : ℕ) • (x * Δ x) + (2 : ℕ) • (y * Δ y) + (2 : ℕ) • (x * Δ y + y * Δ x) := by
    rw [hL (x + y), map_add, add_mul, mul_add, mul_add, nsmul_add, nsmul_add, nsmul_add]
    abel
  rw [hL x, hL y] at hlin
  exact add_left_cancel (hlin.symm.trans hleft)

/-- **Lemma 1 (ii)**: for a commuting Jordan derivation `Δ` on an associative ring `R`,
`Δ (x * y + y * x) = (2 : ℕ) • (Δ x * y + Δ y * x)` for all `x, y : R`. -/
theorem lemma1_ii {Δ : R →+ R} (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (x y : R) :
    Δ (x * y + y * x) = (2 : ℕ) • (Δ x * y + Δ y * x) := by
  have hR := (isRightJordanDerivation_iff Δ).mp
    (hJ.isRightJordanDerivation_of_isCommutingMap hC)
  have hlin : Δ ((x + y) * (x + y)) = Δ (x * x) + Δ (y * y) + Δ (x * y + y * x) := by
    have hmul : (x + y) * (x + y) = x * x + y * y + (x * y + y * x) := by
      simp only [add_mul, mul_add]
      abel
    rw [hmul, map_add, map_add]
  have hright : Δ ((x + y) * (x + y)) =
      (2 : ℕ) • (Δ x * x) + (2 : ℕ) • (Δ y * y) + (2 : ℕ) • (Δ x * y + Δ y * x) := by
    rw [hR (x + y), map_add, add_mul, mul_add, mul_add, nsmul_add, nsmul_add, nsmul_add]
    abel
  rw [hR x, hR y] at hlin
  exact add_left_cancel (hlin.symm.trans hright)

/-- **Lemma 1 (iii)**: for a commuting Jordan derivation `Δ` on a 2-torsion-free associative ring
`R`, `Δ (x * y * x) = (3 : ℕ) • (Δ x * y * x) + Δ y * (x * x) - Δ x * x * y` for all
`x, y : R`. -/
theorem lemma1_iii [IsTwoTorsionFree R] {Δ : R →+ R}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (x y : R) :
    Δ (x * y * x) = (3 : ℕ) • (Δ x * y * x) + Δ y * (x * x) - Δ x * x * y := by
  have hR := (isRightJordanDerivation_iff Δ).mp
    (hJ.isRightJordanDerivation_of_isCommutingMap hC)
  have h1 : Δ (x * (x * y + y * x) + (x * y + y * x) * x) =
      (6 : ℕ) • (Δ x * y * x) + (2 : ℕ) • (Δ x * x * y) + (4 : ℕ) • (Δ y * (x * x)) := by
    rw [lemma1_ii hJ hC x (x * y + y * x), lemma1_ii hJ hC x y]
    simp only [mul_add, add_mul, two_nsmul, mul_assoc]
    abel
  have h2 : Δ (x * (x * y + y * x) + (x * y + y * x) * x) =
      (4 : ℕ) • (Δ x * x * y) + (2 : ℕ) • (Δ y * (x * x)) + (2 : ℕ) • Δ (x * y * x) := by
    have hrew : x * (x * y + y * x) + (x * y + y * x) * x =
        ((x * x) * y + y * (x * x)) + (2 : ℕ) • (x * y * x) := by
      simp only [mul_add, add_mul, two_nsmul, mul_assoc]
      abel
    rw [hrew, map_add, map_nsmul, lemma1_ii hJ hC (x * x) y, hR x]
    simp only [two_nsmul, add_mul, mul_assoc]
    abel
  have heq : (2 : ℕ) • Δ (x * y * x) =
      (2 : ℕ) • ((3 : ℕ) • (Δ x * y * x) + Δ y * (x * x) - Δ x * x * y) := by
    have h12 := h1.symm.trans h2
    simp only [nsmul_add, nsmul_sub]
    refine eq_sub_of_add_eq ?_
    calc
      (2 : ℕ) • Δ (x * y * x) + (2 : ℕ) • (Δ x * x * y)
        = (4 : ℕ) • (Δ x * x * y) + (2 : ℕ) • (Δ y * (x * x)) + (2 : ℕ) • Δ (x * y * x)
            - (2 : ℕ) • (Δ x * x * y) - (2 : ℕ) • (Δ y * (x * x)) := by abel
      _ = (6 : ℕ) • (Δ x * y * x) + (2 : ℕ) • (Δ x * x * y) + (4 : ℕ) • (Δ y * (x * x))
            - (2 : ℕ) • (Δ x * x * y) - (2 : ℕ) • (Δ y * (x * x)) := by rw [← h12]
      _ = (2 : ℕ) • (3 : ℕ) • (Δ x * y * x) + (2 : ℕ) • (Δ y * (x * x)) := by abel
  exact IsTwoTorsionFree.eq_of_two_nsmul_eq heq

/-- **Lemma 1 (iv)**: for a commuting Jordan derivation `Δ` on a 2-torsion-free associative ring
`R`, `Δ (x * y * x) = (x * x) * Δ y + (3 : ℕ) • (x * y * Δ x) - y * x * Δ x` for all
`x, y : R`. -/
theorem lemma1_iv [IsTwoTorsionFree R] {Δ : R →+ R}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (x y : R) :
    Δ (x * y * x) = (x * x) * Δ y + (3 : ℕ) • (x * y * Δ x) - y * x * Δ x := by
  have hL := (isLeftJordanDerivation_iff Δ).mp
    (hJ.isLeftJordanDerivation_of_isCommutingMap hC)
  have h1 : Δ (x * (x * y + y * x) + (x * y + y * x) * x) =
      (2 : ℕ) • (y * x * Δ x) + (6 : ℕ) • (x * y * Δ x) + (4 : ℕ) • ((x * x) * Δ y) := by
    rw [lemma1_i hJ hC x (x * y + y * x), lemma1_i hJ hC x y]
    simp only [mul_add, add_mul, two_nsmul, mul_assoc]
    abel
  have h2 : Δ (x * (x * y + y * x) + (x * y + y * x) * x) =
      (4 : ℕ) • (y * x * Δ x) + (2 : ℕ) • ((x * x) * Δ y) + (2 : ℕ) • Δ (x * y * x) := by
    have hrew : x * (x * y + y * x) + (x * y + y * x) * x =
        ((x * x) * y + y * (x * x)) + (2 : ℕ) • (x * y * x) := by
      simp only [mul_add, add_mul, two_nsmul, mul_assoc]
      abel
    rw [hrew, map_add, map_nsmul, lemma1_i hJ hC (x * x) y, hL x]
    simp only [two_nsmul, mul_add, mul_assoc]
    abel
  have heq : (2 : ℕ) • Δ (x * y * x) =
      (2 : ℕ) • ((x * x) * Δ y + (3 : ℕ) • (x * y * Δ x) - y * x * Δ x) := by
    have h12 := h1.symm.trans h2
    simp only [nsmul_add, nsmul_sub]
    refine eq_sub_of_add_eq ?_
    calc
      (2 : ℕ) • Δ (x * y * x) + (2 : ℕ) • (y * x * Δ x)
        = (4 : ℕ) • (y * x * Δ x) + (2 : ℕ) • ((x * x) * Δ y) + (2 : ℕ) • Δ (x * y * x)
            - (2 : ℕ) • (y * x * Δ x) - (2 : ℕ) • ((x * x) * Δ y) := by abel
      _ = (2 : ℕ) • (y * x * Δ x) + (6 : ℕ) • (x * y * Δ x) + (4 : ℕ) • ((x * x) * Δ y)
            - (2 : ℕ) • (y * x * Δ x) - (2 : ℕ) • ((x * x) * Δ y) := by rw [← h12]
      _ = (2 : ℕ) • ((x * x) * Δ y) + (2 : ℕ) • (3 : ℕ) • (x * y * Δ x) := by abel
  exact IsTwoTorsionFree.eq_of_two_nsmul_eq heq

/-- **Lemma 1**: combined statement of all four identities (i)–(iv) for a commuting
Jordan derivation on a 2-torsion-free associative ring. -/
theorem lemma1 [IsTwoTorsionFree R] {Δ : R →+ R}
    (hJ : IsJordanDerivation Δ) (hC : IsCommutingMap Δ) (x y : R) :
    Δ (x * y + y * x) = (2 : ℕ) • (x * Δ y + y * Δ x) ∧
    Δ (x * y + y * x) = (2 : ℕ) • (Δ x * y + Δ y * x) ∧
    Δ (x * y * x) = (3 : ℕ) • (Δ x * y * x) + Δ y * (x * x) - Δ x * x * y ∧
    Δ (x * y * x) = (x * x) * Δ y + (3 : ℕ) • (x * y * Δ x) - y * x * Δ x :=
  ⟨lemma1_i hJ hC x y, lemma1_ii hJ hC x y, lemma1_iii hJ hC x y, lemma1_iv hJ hC x y⟩

end Lemma1

/-! ### 3. Lemma 2: Vanishing of Central Elements Annihilating Squares -/

section Lemma2

variable {R : Type u} [NonUnitalRing R]

/-- **Lemma 2 (i)**: if `R` is a 2-torsion-free semiprime associative ring and `a ∈ Z(R)` satisfies
`x ^ 2 * a = 0` for all `x : R`, then `a = 0`. -/
theorem lemma1Star_i [IsTwoTorsionFree R] [IsSemiprimeRing R] {a : R}
    (ha : a ∈ NonUnitalSubring.center R) (hx : ∀ x : R, (x * x) * a = 0) : a = 0 := by
  have hlin : ∀ x y : R, (x * y + y * x) * a = 0 := by
    intro x y
    have hxy := hx (x + y)
    have hexp : ((x + y) * (x + y)) * a =
        (x * x) * a + (y * y) * a + (x * y + y * x) * a := by
      simp only [add_mul, mul_add]
      abel
    rw [hexp, hx x, hx y, zero_add, zero_add] at hxy
    exact hxy
  have htwo : ∀ x : R, (2 : ℕ) • (a * x * a) = 0 := by
    intro x
    have hxa := hlin x a
    have hcomm : x * a = a * x := Subsemigroup.mem_center_iff.mp ha x
    rw [hcomm, ← two_nsmul] at hxa
    simpa only [two_nsmul, add_mul, mul_assoc] using hxa
  exact IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun x ↦
    IsTwoTorsionFree.two_nsmul_eq_zero (a * x * a) (htwo x)

/-- **Lemma 2 (ii)**: if `R` is an associative ring satisfying Condition (P) and `a ∈ Z(R)`
satisfies `x ^ 2 * a = 0` for all `x : R`, then `a = 0`. -/
theorem lemma1Star_ii [IsConditionPRing R] {a : R}
    (ha : a ∈ NonUnitalSubring.center R) (hx : ∀ x : R, (x * x) * a = 0) : a = 0 := by
  refine IsConditionPRing.eq_zero_of_mul_self_sandwich a fun x ↦ ?_
  have hcomm : a * x = x * a := (Subsemigroup.mem_center_iff.mp ha x).symm
  calc
    x * a * x = x * (a * x) := mul_assoc x a x
    _ = x * (x * a) := by rw [hcomm]
    _ = (x * x) * a := (mul_assoc x x a).symm
    _ = 0 := hx x

/-- **Lemma 2**: if `R` is a 2-torsion-free associative ring, `a ∈ Z(R)`, and
`x ^ 2 * a = 0` for all `x : R`, then `a = 0` whenever `R` is semiprime or satisfies
Condition (P). -/
theorem lemma1Star [IsTwoTorsionFree R] {a : R}
    (hR : IsSemiprimeRing R ∨ IsConditionPRing R)
    (ha : a ∈ NonUnitalSubring.center R) (hx : ∀ x : R, (x * x) * a = 0) : a = 0 := by
  rcases hR with hsp | hcp
  · exact @lemma1Star_i R _ _ hsp a ha hx
  · exact @lemma1Star_ii R _ hcp a ha hx

end Lemma2

/-! ### 4. Lemma 3 (`\label{2*}`, Vukman): Additive Maps Annihilated by Identity Multiplier -/

section Lemma3

variable {R : Type u} [NonUnitalRing R] [IsSemiprimeRing R]

/-- **Lemma 3 (right case)**: if `R` is a semiprime associative ring and `f : R →+ R` is an
additive map satisfying `f x * x = 0` for all `x : R`, then `f = 0`. -/
theorem lemma2Star_right {f : R →+ R} (hf : ∀ x : R, f x * x = 0) : f = 0 := by
  have hlin : ∀ a b : R, f a * b = -(f b * a) := by
    intro a b
    have hab := hf (a + b)
    rw [map_add, add_mul, mul_add, mul_add, hf a, hf b, zero_add, add_zero] at hab
    exact eq_neg_of_add_eq_zero_left hab
  have hshift : ∀ u v w : R, f (u * v) * w = f u * w * v := by
    intro u v w
    calc
      f (u * v) * w = -(f w * (u * v)) := hlin (u * v) w
      _ = -((f w * u) * v) := by rw [← mul_assoc]
      _ = -(-(f u * w) * v) := by rw [hlin w u]
      _ = f u * w * v := by rw [neg_mul, neg_neg]
  have hxfx : ∀ x : R, x * f x = 0 := by
    intro x
    refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun y ↦ ?_
    have h1 : f (y * x) * (x * f x) = 0 := by
      calc
        f (y * x) * (x * f x) = f y * (x * f x) * x := hshift y x (x * f x)
        _ = f y * (x * (f x * x)) := by simp only [mul_assoc]
        _ = f y * (x * 0) := by rw [hf x]
        _ = 0 := by rw [mul_zero, mul_zero]
    have h2 : f y * x * x * f x = 0 := by
      rw [← hshift y x x]
      calc
        f (y * x) * x * f x = f (y * x) * (x * f x) := mul_assoc _ _ _
        _ = 0 := h1
    calc
      (x * f x) * y * (x * f x) = x * (f x * y * x * f x) := by simp only [mul_assoc]
      _ = x * (-(f y * x) * x * f x) := by rw [hlin x y]
      _ = x * (-(f y * x * x * f x)) := by simp only [neg_mul]
      _ = x * (-0) := by rw [h2]
      _ = 0 := by rw [neg_zero, mul_zero]
  ext x
  refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun y ↦ ?_
  calc
    f x * y * f x = -(f y * x) * f x := by rw [hlin x y]
    _ = -(f y * (x * f x)) := by rw [neg_mul, mul_assoc]
    _ = -(f y * 0) := by rw [hxfx x]
    _ = 0 := by rw [mul_zero, neg_zero]

/-- **Lemma 3 (left case)**: if `R` is a semiprime associative ring and `f : R →+ R` is an
additive map satisfying `x * f x = 0` for all `x : R`, then `f = 0`. -/
theorem lemma2Star_left {f : R →+ R} (hf : ∀ x : R, x * f x = 0) : f = 0 := by
  have hlin : ∀ a b : R, a * f b = -(b * f a) := by
    intro a b
    have hab := hf (a + b)
    rw [map_add, add_mul, mul_add, mul_add, hf a, hf b, zero_add, add_zero] at hab
    exact eq_neg_of_add_eq_zero_left hab
  have hshift : ∀ w u v : R, w * f (u * v) = u * (w * f v) := by
    intro w u v
    calc
      w * f (u * v) = -((u * v) * f w) := hlin w (u * v)
      _ = -(u * (v * f w)) := by rw [mul_assoc]
      _ = -(u * (-(w * f v))) := by rw [hlin v w]
      _ = u * (w * f v) := by rw [mul_neg, neg_neg]
  have hfxx : ∀ x : R, f x * x = 0 := by
    intro x
    refine IsSemiprimeRing.eq_zero_of_forall_mul_mul_eq_zero fun y ↦ ?_
    have h1 : (f x * x) * f (x * y) = 0 := by
      calc
        (f x * x) * f (x * y) = x * ((f x * x) * f y) := hshift (f x * x) x y
        _ = x * ((f x * (x * f y))) := by simp only [mul_assoc]
        _ = x * (-(f x * (y * f x))) := by rw [hlin x y, mul_neg]
        _ = -((x * f x) * y * f x) := by simp only [mul_assoc, mul_neg]
        _ = -(0 * y * f x) := by rw [hf x]
        _ = 0 := by rw [zero_mul, zero_mul, neg_zero]
    have h2 : f x * (x * (x * f y)) = 0 := by
      have hs : x * f (x * y) = x * (x * f y) := hshift x x y
      calc
        f x * (x * (x * f y)) = f x * (x * f (x * y)) := by rw [hs]
        _ = (f x * x) * f (x * y) := (mul_assoc _ _ _).symm
        _ = 0 := h1
    calc
      (f x * x) * y * (f x * x) = f x * (x * (y * f x)) * x := by simp only [mul_assoc]
      _ = f x * (x * (-(x * f y))) * x := by rw [hlin y x]
      _ = -(f x * (x * (x * f y))) * x := by simp only [mul_neg, neg_mul]
      _ = -0 * x := by rw [h2]
      _ = 0 := by rw [neg_zero, zero_mul]
  exact lemma2Star_right hfxx

/-- **Lemma 3** (`\label{2*}`, Vukman): if `R` is a semiprime associative ring and `f : R →+ R` is
an additive map satisfying either `∀ x, f x * x = 0` or `∀ x, x * f x = 0`, then `f = 0`. -/
theorem lemma2Star {f : R →+ R}
    (hf : (∀ x : R, f x * x = 0) ∨ (∀ x : R, x * f x = 0)) : f = 0 :=
  hf.elim lemma2Star_right lemma2Star_left

end Lemma3

end Papers.arxiv_2311_09749
