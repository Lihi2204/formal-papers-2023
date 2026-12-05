module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Mizerka, Piotr W. Nowak, "On order
   units in the augmentation ideal", arXiv:2301.07590, https://arxiv.org/abs/2301.07590, DOI:
   https://doi.org/10.1090/proc/16699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Papers.arxiv_2301_07590.MainTheorem
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Concrete Witnesses and Hypothesis-Sharpness Counterexamples

This module validates the hypotheses and boundaries of the theorems in `arXiv:2301.07590` on
genuine, non-degenerate mathematical groups:

1. **Infinite non-abelian group with finite abelianization**: constructs the two-generator
   generating set `c2c3GenFinset` of
   `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))` (`≅ PSL₂(ℤ)`), proves it is
   infinite, non-abelian, and has finite abelianization, and instantiates `mainTheorem`,
   `isOrderUnit_ozawa_square`, and `tfae_finite_abelianization_augIdeal_idempotent` on it.
2. **Finite non-abelian witness (`S₃`)**: constructs `sym3GenFinset` on `Equiv.Perm (Fin 3)` and
   instantiates `mainTheorem` and `isOrderUnit_ozawa_square`.
3. **Torsion-free nilpotent non-example (Section 3, Chen / Ozawa)**: proves on the integer
   Heisenberg group `TauCeti.HeisenbergGroup ℤ` with `heisenbergGenFinset` that the group is
   infinite, non-abelian, nilpotent, and has infinite abelianization, so `I[H₃(ℤ)]^2 ≠ I[H₃(ℤ)]`,
   `augCodiffMap` is not surjective, and `H¹` injectivity fails—while Ozawa's Lemma (`□_1` in
   `I[H₃(ℤ)]`) and Section 4, Remark 2 (`□` in `I⁴[H₃(ℤ)]`) still hold unconditionally.
4. **Sharpness on `Multiplicative ℤ`**: proves that neither `n = 0` (`□_0 = 1 ∉ I[ℤ]`) nor
   dropping `Finite (Group.Abelianization G)` for `n = 2` (`¬ IsOrderUnit I[ℤ] □_2`, proved via
   rational Cayley-circle unitary characters `ℝ[ℤ] →⋆ₐ[ℝ] ℂ`) yields an order unit in `I[ℤ]`,
   whereas `□_1` is an order unit in `I[ℤ]` and `□_2` is an order unit in `I⁴[ℤ]`.

## Main declarations (in `namespace Papers.arxiv_2301_07590`)

- **Free product `C₂ ∗ C₃ ≅ PSL₂(ℤ)`**: `c2c3GenFinset`, `c2c3GenFinset_def`,
  `mem_c2c3GenFinset_iff`, `c2c3GenFinset_card`, `closure_c2c3GenFinset_eq_top`,
  `infinite_c2c3FreeProd`, `nonabelian_c2c3FreeProd`, `finite_abelianization_c2c3FreeProd`,
  `mainTheorem_c2c3FreeProd`, `isOrderUnit_ozawa_square_c2c3FreeProd`, `tfae_c2c3FreeProd`.
- **Symmetric group `S₃`**: `sym3GenFinset`, `sym3GenFinset_def`,
  `closure_sym3GenFinset_eq_top`, `nonabelian_sym3`, `mainTheorem_sym3`,
  `isOrderUnit_ozawa_square_sym3`.
- **Integer Heisenberg group `H₃(ℤ)`**: `heisenbergGenFinset`, `heisenbergGenFinset_def`,
  `mem_heisenbergGenFinset_iff`, `closure_heisenbergGenFinset_eq_top`,
  `infinite_heisenbergInt`, `isNilpotent_heisenbergInt`,
  `not_finite_abelianization_heisenbergInt`, `augIdeal_sq_ne_self_heisenbergInt`,
  `not_surjective_augCodiffMap_heisenbergInt`,
  `exists_not_injective_groupCohomology_H1_heisenbergInt`,
  `isOrderUnit_laplacian_heisenbergInt`, `isOrderUnit_ozawa_square_pow_four_heisenbergInt`.
- **Sharpness on `Multiplicative ℤ`**: `intGenFinset`, `intGenFinset_def`,
  `closure_intGenFinset_eq_top`, `not_isOrderUnit_augIdeal_squareElem_zero_int`,
  `not_isOrderUnit_augIdeal_squareElem_two_int`, `isOrderUnit_laplacian_int`,
  `isOrderUnit_squareElem_two_augIdeal_pow_four_int`.

## Source correspondence

`main.tex`:
-  (non-degenerate infinite and finite non-abelian witnesses):
  `mainTheorem_c2c3FreeProd`, `isOrderUnit_ozawa_square_c2c3FreeProd`, `mainTheorem_sym3`,
  `isOrderUnit_ozawa_square_sym3`.
- Section 3 (, torsion-free nilpotent / Heisenberg non-example at
  lines 288–291): `not_finite_abelianization_heisenbergInt`, `augIdeal_sq_ne_self_heisenbergInt`,
  `not_surjective_augCodiffMap_heisenbergInt`,
  `exists_not_injective_groupCohomology_H1_heisenbergInt`.
- Section 4, Remark 2 & Theorem 1 sharpness: `isOrderUnit_laplacian_heisenbergInt`,
  `isOrderUnit_ozawa_square_pow_four_heisenbergInt`,
  `not_isOrderUnit_augIdeal_squareElem_zero_int`, `not_isOrderUnit_augIdeal_squareElem_two_int`,
  `isOrderUnit_laplacian_int`, `isOrderUnit_squareElem_two_augIdeal_pow_four_int`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_07590

open MonoidAlgebra
open scoped GroupStarAlgebra commutatorElement

/-! ### 1. Infinite non-abelian witness with finite abelianization: `C₂ ∗ C₃ ≅ PSL₂(ℤ)` -/

section C2C3Witness

/-- Standard two-element generating set `{inl 1, inr 1}` of `C₂ ∗ C₃`. -/
def c2c3GenFinset :
    Finset (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) :=
  Finset.cons (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)))
    {Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))}
    (by
      rw [Finset.mem_singleton]
      intro h
      have hfst := congrArg Monoid.Coprod.fst h
      simp only [Monoid.Coprod.fst_apply_inl, Monoid.Coprod.fst_apply_inr] at hfst
      have h10 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hfst
      revert h10
      decide)

/-- Definitional expansion of `c2c3GenFinset`. -/
theorem c2c3GenFinset_def :
    c2c3GenFinset =
      Finset.cons (Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)))
        {Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))}
        (by
          rw [Finset.mem_singleton]
          intro h
          have hfst := congrArg Monoid.Coprod.fst h
          simp only [Monoid.Coprod.fst_apply_inl, Monoid.Coprod.fst_apply_inr] at hfst
          have h10 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd hfst
          revert h10
          decide) := by
  rfl

/-- Membership characterization for `c2c3GenFinset`. -/
@[simp, grind =]
theorem mem_c2c3GenFinset_iff
    {g : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))} :
    g ∈ c2c3GenFinset ↔
      g = Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)) ∨
        g = Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3)) := by
  simp [c2c3GenFinset]

/-- `c2c3GenFinset` has cardinality `2`. -/
theorem c2c3GenFinset_card : c2c3GenFinset.card = 2 := by
  simp [c2c3GenFinset]

private lemma mem_closure_multiplicative_zmod (m : ℕ) (a : Multiplicative (ZMod (m + 1))) :
    a ∈ Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod (m + 1))} :
      Set (Multiplicative (ZMod (m + 1)))) := by
  have ha :
      (Multiplicative.ofAdd (1 : ZMod (m + 1))) ^ ZMod.val (Multiplicative.toAdd a) = a := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  rw [← ha]
  exact Subgroup.pow_mem _ (Subgroup.subset_closure rfl) _

/-- `c2c3GenFinset` generates `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))`.
-/
theorem closure_c2c3GenFinset_eq_top :
    Subgroup.closure
        (c2c3GenFinset :
          Set (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))) =
      ⊤ := by
  refine eq_top_iff.mpr fun g hg ↦ ?_
  clear hg
  induction g using Monoid.Coprod.induction_on with
  | inl a =>
    have ha := mem_closure_multiplicative_zmod 1 a
    have hinl :
        Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod 2)} : Set (Multiplicative (ZMod 2))) ≤
          (Subgroup.closure
              (c2c3GenFinset :
                Set (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))))).comap
            Monoid.Coprod.inl := by
      rw [Subgroup.closure_le]
      rintro x rfl
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (mem_c2c3GenFinset_iff.mpr (Or.inl rfl)))
    exact hinl ha
  | inr b =>
    have hb := mem_closure_multiplicative_zmod 2 b
    have hinr :
        Subgroup.closure ({Multiplicative.ofAdd (1 : ZMod 3)} : Set (Multiplicative (ZMod 3))) ≤
          (Subgroup.closure
              (c2c3GenFinset :
                Set (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))))).comap
            Monoid.Coprod.inr := by
      rw [Subgroup.closure_le]
      rintro y rfl
      exact Subgroup.subset_closure (Finset.mem_coe.mpr (mem_c2c3GenFinset_iff.mpr (Or.inr rfl)))
    exact hinr hb
  | mul x y hx hy =>
    exact Subgroup.mul_mem _ hx hy

private def finModToGroup (n : ℕ) {G : Type*} [Group G] (g : G) (hg : g ^ (n + 1) = 1) :
    Multiplicative (ZMod (n + 1)) →* G where
  toFun x := g ^ ZMod.val (Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add]
    set k : ℕ := ZMod.val (Multiplicative.toAdd x) + ZMod.val (Multiplicative.toAdd y)
    have hpow : g ^ k = g ^ (k % (n + 1)) := by
      conv_lhs => rw [← Nat.div_add_mod k (n + 1), pow_add, pow_mul, hg, one_pow, one_mul]
    rw [← hpow, pow_add]

private lemma finModToGroup_ofAdd_one (n : ℕ) {G : Type*} [Group G] (g : G) (hg : g ^ (n + 2) = 1) :
    finModToGroup (n + 1) g hg (Multiplicative.ofAdd (1 : ZMod (n + 2))) = g := by
  have h1 : (1 : ZMod (n + 2)).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (by omega : 1 < n + 2)
  change g ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod (n + 2)))).val = g
  rw [toAdd_ofAdd, h1, pow_one]

private def permTwoOptionRatFun : Option ℚ → Option ℚ
  | none => some 0
  | some x => if x = 0 then none else some (-x⁻¹)

private lemma permTwoOptionRatFun_involutive (x : Option ℚ) :
    permTwoOptionRatFun (permTwoOptionRatFun x) = x := by
  cases x with
  | none => simp [permTwoOptionRatFun]
  | some q =>
    by_cases hq : q = 0
    · subst hq
      simp [permTwoOptionRatFun]
    · have hnq : -q⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq)
      simp [permTwoOptionRatFun, hq, hnq]

private def permTwoOptionRat : Equiv.Perm (Option ℚ) where
  toFun := permTwoOptionRatFun
  invFun := permTwoOptionRatFun
  left_inv := permTwoOptionRatFun_involutive
  right_inv := permTwoOptionRatFun_involutive

private lemma permTwoOptionRat_sq : permTwoOptionRat * permTwoOptionRat = 1 := by
  refine Equiv.ext fun x ↦ ?_
  exact permTwoOptionRatFun_involutive x

private def permThreeOptionRatFun : Option ℚ → Option ℚ
  | none => some 0
  | some x => if x = -1 then none else some (-(x + 1)⁻¹)

private def permThreeOptionRatInvFun : Option ℚ → Option ℚ
  | none => some (-1)
  | some x => if x = 0 then none else some (-x⁻¹ - 1)

private lemma permThreeOptionRat_left_inv (x : Option ℚ) :
    permThreeOptionRatInvFun (permThreeOptionRatFun x) = x := by
  cases x with
  | none => simp [permThreeOptionRatFun, permThreeOptionRatInvFun]
  | some q =>
    by_cases hq : q = -1
    · subst hq
      simp [permThreeOptionRatFun, permThreeOptionRatInvFun]
    · have hq1 : q + 1 ≠ 0 := by intro h; apply hq; linarith
      have hval : -(q + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq1)
      simp [permThreeOptionRatFun, permThreeOptionRatInvFun, hq, hval]

private lemma permThreeOptionRat_right_inv (x : Option ℚ) :
    permThreeOptionRatFun (permThreeOptionRatInvFun x) = x := by
  cases x with
  | none => simp [permThreeOptionRatFun, permThreeOptionRatInvFun]
  | some q =>
    by_cases hq : q = 0
    · subst hq
      simp [permThreeOptionRatFun, permThreeOptionRatInvFun]
    · have hq1 : -q⁻¹ - 1 ≠ -1 := by
        intro h
        have hneg : -q⁻¹ = 0 := by linarith
        exact hq (inv_eq_zero.mp (neg_eq_zero.mp hneg))
      simp only [permThreeOptionRatInvFun, hq, ↓reduceIte, permThreeOptionRatFun, hq1,
        Option.some.injEq]
      have hsimp : -q⁻¹ - 1 + 1 = -q⁻¹ := by ring
      rw [hsimp, neg_inv, neg_neg, inv_inv]

private def permThreeOptionRat : Equiv.Perm (Option ℚ) where
  toFun := permThreeOptionRatFun
  invFun := permThreeOptionRatInvFun
  left_inv := permThreeOptionRat_left_inv
  right_inv := permThreeOptionRat_right_inv

private lemma permThreeOptionRat_cube :
    permThreeOptionRat * permThreeOptionRat * permThreeOptionRat = 1 := by
  refine Equiv.ext fun x ↦ ?_
  change permThreeOptionRatFun (permThreeOptionRatFun (permThreeOptionRatFun x)) = x
  cases x with
  | none =>
    simp [permThreeOptionRatFun]
  | some q =>
    by_cases h1 : q = -1
    · subst h1
      simp [permThreeOptionRatFun]
    · by_cases h0 : q = 0
      · subst h0
        simp [permThreeOptionRatFun]
      · have hq1 : q + 1 ≠ 0 := by intro h; apply h1; linarith
        have hstep1 : -(q + 1)⁻¹ ≠ -1 := by
          intro h
          have hinv : (q + 1)⁻¹ = 1 := by linarith
          have hq0 : q + 1 = 1 := inv_eq_one.mp hinv
          exact h0 (by linarith)
        have hstep2_eq : -(q + 1)⁻¹ + 1 = q / (q + 1) := by
          field_simp
          ring
        have hstep2_ne0 : q / (q + 1) ≠ 0 := div_ne_zero h0 hq1
        have hstep2_neg_inv : -(-(q + 1)⁻¹ + 1)⁻¹ = -(q + 1) / q := by
          rw [hstep2_eq, inv_div]
          ring
        have hstep2_ne_neg1 : -(-(q + 1)⁻¹ + 1)⁻¹ ≠ -1 := by
          rw [hstep2_neg_inv]
          intro h
          have hqeq : -(q + 1) = -q := (div_eq_iff h0).mp h |>.trans (by ring)
          linarith
        simp only [permThreeOptionRatFun, h1, ↓reduceIte, hstep1, hstep2_ne_neg1, Option.some.injEq]
        rw [hstep2_neg_inv]
        have hfinal : -(q + 1) / q + 1 = -q⁻¹ := by
          field_simp
          ring
        rw [hfinal, neg_inv, neg_neg, inv_inv]

private lemma permTwo_mul_permThree_pow_some_zero (k : ℕ) :
    ((permTwoOptionRat * permThreeOptionRat) ^ k) (some 0) = some (k : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply]
    change permTwoOptionRatFun (permThreeOptionRatFun (some (k : ℚ))) = some ((k + 1 : ℕ) : ℚ)
    have hkne : (k : ℚ) ≠ -1 := by
      intro h
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      linarith
    have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have hinv_ne : -((k : ℚ) + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hk1_pos.ne')
    simp [permThreeOptionRatFun, hkne, permTwoOptionRatFun, hinv_ne]

/-- `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))` is infinite. -/
theorem infinite_c2c3FreeProd :
    Infinite (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) := by
  have h2 : permTwoOptionRat ^ 2 = 1 := by
    rw [sq]
    exact permTwoOptionRat_sq
  have h3 : permThreeOptionRat ^ 3 = 1 := by
    rw [pow_succ, sq]
    exact permThreeOptionRat_cube
  let φ :
      Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →*
        Equiv.Perm (Option ℚ) :=
    Monoid.Coprod.lift (finModToGroup 1 permTwoOptionRat h2)
      (finModToGroup 2 permThreeOptionRat h3)
  let x : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
    Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)) *
      Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))
  have hφx : φ x = permTwoOptionRat * permThreeOptionRat := by
    simp only [φ, x, map_mul, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
      finModToGroup_ofAdd_one]
  refine Infinite.of_injective (fun k : ℕ ↦ x ^ k) fun a b hab ↦ ?_
  change x ^ a = x ^ b at hab
  have hpow : (φ x ^ a) (some 0) = (φ x ^ b) (some 0) := by
    rw [← map_pow, ← map_pow, hab]
  rw [hφx, permTwo_mul_permThree_pow_some_zero, permTwo_mul_permThree_pow_some_zero,
    Option.some.injEq, Nat.cast_inj] at hpow
  exact hpow

/-- `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))` is non-abelian. -/
theorem nonabelian_c2c3FreeProd :
    ∃ a b : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)), a * b ≠ b * a := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ2 : σ ^ 2 = 1 := by decide
  have hτ3 : τ ^ 3 = 1 := by decide
  let ψ :
      Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) →*
        Equiv.Perm (Fin 3) :=
    Monoid.Coprod.lift (finModToGroup 1 σ hσ2) (finModToGroup 2 τ hτ3)
  refine ⟨Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2)),
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3)), fun hcomm ↦ ?_⟩
  have hψ := congrArg ψ hcomm
  simp only [map_mul, ψ, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
    finModToGroup_ofAdd_one] at hψ
  revert hψ
  decide

/-- `Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))` has finite
abelianization. -/
theorem finite_abelianization_c2c3FreeProd :
    Finite
      (Group.Abelianization
        (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))) := by
  let f :
      Multiplicative (ZMod 2) × Multiplicative (ZMod 3) →*
        Group.Abelianization
          (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) :=
    { toFun p := Group.Abelianization.of (Monoid.Coprod.inl p.1 * Monoid.Coprod.inr p.2)
      map_one' := by simp
      map_mul' p q := by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        ac_rfl }
  have hf : Function.Surjective f := by
    intro y
    induction y using QuotientGroup.induction_on with | @H g =>
    change ∃ p, f p = Group.Abelianization.of g
    induction g using Monoid.Coprod.induction_on with
    | inl a =>
      refine ⟨(a, 1), ?_⟩
      change Group.Abelianization.of (Monoid.Coprod.inl a * Monoid.Coprod.inr 1) =
        Group.Abelianization.of _
      simp
    | inr b =>
      refine ⟨(1, b), ?_⟩
      change Group.Abelianization.of (Monoid.Coprod.inl 1 * Monoid.Coprod.inr b) =
        Group.Abelianization.of _
      simp
    | mul x y ihx ihy =>
      rcases ihx with ⟨px, hpx⟩
      rcases ihy with ⟨py, hpy⟩
      refine ⟨px * py, ?_⟩
      rw [map_mul, hpx, hpy, map_mul]
  exact Finite.of_surjective f hf

/-- Main-theorem witness on the infinite non-abelian group `C₂ ∗ C₃ ≅ PSL₂(ℤ)`: for every
`n ≥ 1`, `squareElem c2c3GenFinset n` is an order unit in `I[C₂ ∗ C₃]` and
`Matrix.diagonal (fun _ : Fin c2c3GenFinset.card ↦ squareElem c2c3GenFinset n)` is an order unit
in `M_{|S| × |S|}(I[C₂ ∗ C₃])`. -/
theorem mainTheorem_c2c3FreeProd {n : ℕ} (hn : 1 ≤ n) :
    StarAlgebra.IsOrderUnit
        ((augIdeal ℝ (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))))
          |>.restrictScalars ℝ)
        (squareElem c2c3GenFinset n) ∧
      StarAlgebra.IsOrderUnit
        (matrixIdealSubmodule (Fin c2c3GenFinset.card)
          (augIdeal ℝ (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))))
        (Matrix.diagonal fun _ : Fin c2c3GenFinset.card ↦ squareElem c2c3GenFinset n) := by
  have := finite_abelianization_c2c3FreeProd
  exact mainTheorem closure_c2c3GenFinset_eq_top hn

/-- Ozawa's normalized element `(1 / 4) • squareElem c2c3GenFinset 2` is an order unit in
`I[C₂ ∗ C₃]`. -/
theorem isOrderUnit_ozawa_square_c2c3FreeProd :
    StarAlgebra.IsOrderUnit
      ((augIdeal ℝ (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))))
        |>.restrictScalars ℝ)
      ((4 : ℝ)⁻¹ • squareElem c2c3GenFinset 2) := by
  have := finite_abelianization_c2c3FreeProd
  exact isOrderUnit_ozawa_square closure_c2c3GenFinset_eq_top

/-- All four equivalent conditions of `tfae_finite_abelianization_augIdeal_idempotent` hold on
`C₂ ∗ C₃` with generating set `c2c3GenFinset`. -/
theorem tfae_c2c3FreeProd :
    Finite
        (Group.Abelianization
          (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))) ∧
      augIdeal ℝ (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) ^ 2 =
        augIdeal ℝ (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) ∧
      (∀ (M N : Rep ℝ (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))))
          [M.IsTrivial] (ι : M ⟶ N),
        Function.Injective ι.hom →
          Function.Injective (CategoryTheory.ConcreteCategory.hom
            (groupCohomology.map
              (MonoidHom.id (Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))))
              ι 1))) ∧
      Function.Surjective (augCodiffMap c2c3GenFinset) := by
  have hfin := finite_abelianization_c2c3FreeProd
  have htfae := tfae_finite_abelianization_augIdeal_idempotent c2c3GenFinset
    closure_c2c3GenFinset_eq_top
  refine ⟨hfin, htfae.out 1 2 |>.mp hfin, htfae.out 1 3 |>.mp hfin, htfae.out 1 4 |>.mp hfin⟩

end C2C3Witness

/-! ### 2. Finite non-abelian witness: the symmetric group `Equiv.Perm (Fin 3)` -/

section Sym3Witness

/-- Standard two-transposition generating set `{swap 0 1, swap 1 2}` of `Equiv.Perm (Fin 3)`. -/
def sym3GenFinset : Finset (Equiv.Perm (Fin 3)) :=
  {Equiv.swap 0 1, Equiv.swap 1 2}

/-- Definitional expansion of `sym3GenFinset`. -/
theorem sym3GenFinset_def :
    sym3GenFinset = ({Equiv.swap 0 1, Equiv.swap 1 2} : Finset (Equiv.Perm (Fin 3))) := by
  rfl

/-- `sym3GenFinset` generates `Equiv.Perm (Fin 3)`. -/
theorem closure_sym3GenFinset_eq_top :
    Subgroup.closure (sym3GenFinset : Set (Equiv.Perm (Fin 3))) = ⊤ := by
  refine eq_top_iff.mpr fun σ _ ↦ ?_
  have hswap : ∀ f ∈ (sym3GenFinset : Set (Equiv.Perm (Fin 3))), f.IsSwap := by
    intro f hf
    simp only [sym3GenFinset_def, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 2, by decide, rfl⟩
  rw [mem_closure_isSwap hswap]
  refine ⟨Set.toFinite _, fun x ↦ ?_⟩
  have h01 : Equiv.swap (0 : Fin 3) 1 ∈
      Subgroup.closure (sym3GenFinset : Set (Equiv.Perm (Fin 3))) :=
    Subgroup.subset_closure (by simp [sym3GenFinset_def])
  have h12 : Equiv.swap (1 : Fin 3) 2 ∈
      Subgroup.closure (sym3GenFinset : Set (Equiv.Perm (Fin 3))) :=
    Subgroup.subset_closure (by simp [sym3GenFinset_def])
  have h02 : Equiv.swap (0 : Fin 3) 2 ∈
      Subgroup.closure (sym3GenFinset : Set (Equiv.Perm (Fin 3))) := by
    have heq : Equiv.swap (0 : Fin 3) 2 =
        Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h01 h12) h01
  have horb : ∀ a b : Fin 3,
      a ∈ MulAction.orbit (Subgroup.closure (sym3GenFinset : Set (Equiv.Perm (Fin 3)))) b := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact MulAction.mem_orbit_self 0
    · exact ⟨⟨Equiv.swap 0 1, h01⟩, by change Equiv.swap (0 : Fin 3) 1 1 = 0; decide⟩
    · exact ⟨⟨Equiv.swap 0 2, h02⟩, by change Equiv.swap (0 : Fin 3) 2 2 = 0; decide⟩
    · exact ⟨⟨Equiv.swap 0 1, h01⟩, by change Equiv.swap (0 : Fin 3) 1 0 = 1; decide⟩
    · exact MulAction.mem_orbit_self 1
    · exact ⟨⟨Equiv.swap 1 2, h12⟩, by change Equiv.swap (1 : Fin 3) 2 2 = 1; decide⟩
    · exact ⟨⟨Equiv.swap 0 2, h02⟩, by change Equiv.swap (0 : Fin 3) 2 0 = 2; decide⟩
    · exact ⟨⟨Equiv.swap 1 2, h12⟩, by change Equiv.swap (1 : Fin 3) 2 1 = 2; decide⟩
    · exact MulAction.mem_orbit_self 2
  exact horb (σ x) x

/-- `Equiv.Perm (Fin 3)` is non-abelian. -/
theorem nonabelian_sym3 : ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩

/-- Main-theorem witness on `Equiv.Perm (Fin 3)` for every `n ≥ 1`. -/
theorem mainTheorem_sym3 {n : ℕ} (hn : 1 ≤ n) :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ (Equiv.Perm (Fin 3))).restrictScalars ℝ)
        (squareElem sym3GenFinset n) ∧
      StarAlgebra.IsOrderUnit
        (matrixIdealSubmodule (Fin sym3GenFinset.card) (augIdeal ℝ (Equiv.Perm (Fin 3))))
        (Matrix.diagonal fun _ : Fin sym3GenFinset.card ↦ squareElem sym3GenFinset n) := by
  have : Finite (Group.Abelianization (Equiv.Perm (Fin 3))) :=
    Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  exact mainTheorem closure_sym3GenFinset_eq_top hn

/-- Ozawa's element `(1 / 4) • squareElem sym3GenFinset 2` is an order unit in
`I[Equiv.Perm (Fin 3)]`. -/
theorem isOrderUnit_ozawa_square_sym3 :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ (Equiv.Perm (Fin 3))).restrictScalars ℝ)
      ((4 : ℝ)⁻¹ • squareElem sym3GenFinset 2) := by
  have : Finite (Group.Abelianization (Equiv.Perm (Fin 3))) :=
    Finite.of_surjective QuotientGroup.mk QuotientGroup.mk_surjective
  exact isOrderUnit_ozawa_square closure_sym3GenFinset_eq_top

end Sym3Witness

/-! ### 3. Paper-cited non-abelian torsion-free nilpotent witness: `TauCeti.HeisenbergGroup ℤ` -/

section HeisenbergWitness

/-- Standard two-element generating set `{(1, 0, 0), (0, 1, 0)}` of `TauCeti.HeisenbergGroup ℤ`.
-/
def heisenbergGenFinset : Finset (TauCeti.HeisenbergGroup ℤ) :=
  Finset.cons (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) {⟨0, 1, 0⟩}
    (by
      rw [Finset.mem_singleton]
      intro h
      have hx := congrArg TauCeti.HeisenbergGroup.x h
      simp at hx)

/-- Definitional expansion of `heisenbergGenFinset`. -/
theorem heisenbergGenFinset_def :
    heisenbergGenFinset =
      Finset.cons (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) {⟨0, 1, 0⟩}
        (by
          rw [Finset.mem_singleton]
          intro h
          have hx := congrArg TauCeti.HeisenbergGroup.x h
          simp at hx) := by
  rfl

/-- Membership characterization for `heisenbergGenFinset`. -/
@[simp, grind =]
theorem mem_heisenbergGenFinset_iff {g : TauCeti.HeisenbergGroup ℤ} :
    g ∈ heisenbergGenFinset ↔
      g = (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ∨
        g = (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) := by
  simp [heisenbergGenFinset]

private lemma heisenberg_zpow_x (x : ℤ) :
    (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ x = ⟨x, 0, 0⟩ := by
  have hnat (n : ℕ) : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ n = ⟨n, 0, 0⟩ := by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    ext <;> simp
  rcases Int.eq_nat_or_neg x with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · rw [zpow_neg, zpow_natCast, hnat n]
    ext <;> simp

private lemma heisenberg_zpow_y (y : ℤ) :
    (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ y = ⟨0, y, 0⟩ := by
  have hnat (n : ℕ) : (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ n = ⟨0, n, 0⟩ := by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    ext <;> simp
  rcases Int.eq_nat_or_neg y with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · rw [zpow_neg, zpow_natCast, hnat n]
    ext <;> simp

private lemma heisenberg_zpow_z (z : ℤ) :
    (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ^ z = ⟨0, 0, z⟩ := by
  have hnat (n : ℕ) : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ^ n = ⟨0, 0, n⟩ := by
    rw [TauCeti.HeisenbergGroup.pow_eq]
    ext <;> simp
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · rw [zpow_neg, zpow_natCast, hnat n]
    ext <;> simp

/-- `heisenbergGenFinset` generates `TauCeti.HeisenbergGroup ℤ`. -/
theorem closure_heisenbergGenFinset_eq_top :
    Subgroup.closure (heisenbergGenFinset : Set (TauCeti.HeisenbergGroup ℤ)) = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  have hx : (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ∈
      Subgroup.closure (heisenbergGenFinset : Set (TauCeti.HeisenbergGroup ℤ)) :=
    Subgroup.subset_closure (Finset.mem_coe.mpr (mem_heisenbergGenFinset_iff.mpr (Or.inl rfl)))
  have hy : (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) ∈
      Subgroup.closure (heisenbergGenFinset : Set (TauCeti.HeisenbergGroup ℤ)) :=
    Subgroup.subset_closure (Finset.mem_coe.mpr (mem_heisenbergGenFinset_iff.mpr (Or.inr rfl)))
  have hz : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ∈
      Subgroup.closure (heisenbergGenFinset : Set (TauCeti.HeisenbergGroup ℤ)) := by
    have hcomm :
        ⁅(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ), (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ)⁆ =
          ⟨0, 0, 1⟩ := by
      rw [TauCeti.HeisenbergGroup.commutatorElement_eq]
      ext <;> simp
    rw [← hcomm, commutatorElement_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hx hy) (Subgroup.inv_mem _ hx))
      (Subgroup.inv_mem _ hy)
  have hdecomp :
      (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) ^ (g.z - g.x * g.y) *
          ((⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ g.x *
            (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ) ^ g.y) = g := by
    rw [heisenberg_zpow_z, heisenberg_zpow_x, heisenberg_zpow_y]
    ext <;> simp
  exact hdecomp ▸ Subgroup.mul_mem _ (Subgroup.zpow_mem _ hz _)
    (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hx _) (Subgroup.zpow_mem _ hy _))

/-- `TauCeti.HeisenbergGroup ℤ` is infinite. -/
theorem infinite_heisenbergInt : Infinite (TauCeti.HeisenbergGroup ℤ) :=
  Infinite.of_injective (fun n : ℤ ↦ (⟨n, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ)) fun _ _ h ↦
    congrArg TauCeti.HeisenbergGroup.x h

/-- `TauCeti.HeisenbergGroup ℤ` is non-abelian. -/
theorem nonabelian_heisenbergInt :
    ∃ a b : TauCeti.HeisenbergGroup ℤ, a * b ≠ b * a :=
  ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, fun h ↦ by
    have hz := congrArg TauCeti.HeisenbergGroup.z h
    simp at hz⟩

/-- `TauCeti.HeisenbergGroup ℤ` is nilpotent (step 2). -/
theorem isNilpotent_heisenbergInt : Group.IsNilpotent (TauCeti.HeisenbergGroup ℤ) := by
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, ?_⟩
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one,
    TauCeti.HeisenbergGroup.commutator_eq_zAxis,
    Subgroup.commutator_top_right_eq_bot_iff_le_center]
  exact TauCeti.HeisenbergGroup.zAxis_le_center

/-- `TauCeti.HeisenbergGroup ℤ` has infinite abelianization (`≅ ℤ × ℤ`). -/
theorem not_finite_abelianization_heisenbergInt :
    ¬ Finite (Group.Abelianization (TauCeti.HeisenbergGroup ℤ)) := by
  intro hfin
  have hinj : Function.Injective
      (fun p : ℤ × ℤ ↦ TauCeti.HeisenbergGroup.abelianizationMulEquiv.symm
        (Multiplicative.ofAdd p)) :=
    TauCeti.HeisenbergGroup.abelianizationMulEquiv.symm.injective.comp
      Multiplicative.ofAdd.injective
  have : Finite (ℤ × ℤ) := Finite.of_injective _ hinj
  exact not_finite (ℤ × ℤ)

/-- On `TauCeti.HeisenbergGroup ℤ`, the augmentation ideal is not idempotent: `I[H₃(ℤ)]^2 ≠
I[H₃(ℤ)]`. -/
theorem augIdeal_sq_ne_self_heisenbergInt :
    augIdeal ℝ (TauCeti.HeisenbergGroup ℤ) ^ 2 ≠ augIdeal ℝ (TauCeti.HeisenbergGroup ℤ) := by
  have hfg : Group.FG (TauCeti.HeisenbergGroup ℤ) :=
    Group.fg_iff'.mpr ⟨heisenbergGenFinset.card, heisenbergGenFinset, rfl,
      closure_heisenbergGenFinset_eq_top⟩
  intro h
  exact not_finite_abelianization_heisenbergInt
    ((augIdeal_sq_eq_self_iff_finite_abelianization (K := ℝ)
      (G := TauCeti.HeisenbergGroup ℤ)).mp h)

/-- On `TauCeti.HeisenbergGroup ℤ`, `augCodiffMap heisenbergGenFinset` is not surjective. -/
theorem not_surjective_augCodiffMap_heisenbergInt :
    ¬ Function.Surjective (augCodiffMap heisenbergGenFinset) :=
  fun hsurj ↦ augIdeal_sq_ne_self_heisenbergInt
    (augIdeal_sq_eq_self_of_surjective_augCodiffMap hsurj)

/-- On `TauCeti.HeisenbergGroup ℤ`, injectivity on first group cohomology fails for some
inclusion `M ↪ N` of a trivial representation `M` into an `ℝ[H₃(ℤ)]`-module `N`. -/
theorem exists_not_injective_groupCohomology_H1_heisenbergInt :
    ∃ (M N : Rep ℝ (TauCeti.HeisenbergGroup ℤ)) (_ : M.IsTrivial) (ι : M ⟶ N),
      Function.Injective ι.hom ∧
        ¬ Function.Injective (CategoryTheory.ConcreteCategory.hom
          (groupCohomology.map (MonoidHom.id (TauCeti.HeisenbergGroup ℤ)) ι 1)) := by
  have htfae := tfae_augIdeal_idempotent heisenbergGenFinset closure_heisenbergGenFinset_eq_top
  by_contra h
  push Not at h
  exact augIdeal_sq_ne_self_heisenbergInt ((htfae.out 2 1).mp h)

/-- Ozawa's Lemma holds unconditionally on `TauCeti.HeisenbergGroup ℤ`: `squareElem
heisenbergGenFinset 1` is an order unit in `I[H₃(ℤ)]`. -/
theorem isOrderUnit_laplacian_heisenbergInt :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ (TauCeti.HeisenbergGroup ℤ)).restrictScalars ℝ)
      (squareElem heisenbergGenFinset 1) :=
  isOrderUnit_laplacian closure_heisenbergGenFinset_eq_top

/-- Section 4, Remark 2 holds unconditionally on `TauCeti.HeisenbergGroup ℤ`:
`(1 / 4) • squareElem heisenbergGenFinset 2` is an order unit in `I[H₃(ℤ)]^4`. -/
theorem isOrderUnit_ozawa_square_pow_four_heisenbergInt :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ (TauCeti.HeisenbergGroup ℤ) ^ 4).restrictScalars ℝ)
      ((4 : ℝ)⁻¹ • squareElem heisenbergGenFinset 2) :=
  isOrderUnit_ozawa_square_augIdeal_pow_four closure_heisenbergGenFinset_eq_top

end HeisenbergWitness

/-! ### 4. Hypothesis sharpness on `Multiplicative ℤ` -/

section IntSharpness

/-- Standard single-element generating set `{ofAdd 1}` of `Multiplicative ℤ`. -/
def intGenFinset : Finset (Multiplicative ℤ) :=
  {Multiplicative.ofAdd (1 : ℤ)}

/-- Definitional expansion of `intGenFinset`. -/
theorem intGenFinset_def :
    intGenFinset = ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) := by
  rfl

/-- `intGenFinset` generates `Multiplicative ℤ`. -/
theorem closure_intGenFinset_eq_top :
    Subgroup.closure (intGenFinset : Set (Multiplicative ℤ)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈
      Subgroup.closure (intGenFinset : Set (Multiplicative ℤ)) :=
    Subgroup.subset_closure (by simp [intGenFinset_def])
  have hz : (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd z) = z := by
    apply Multiplicative.toAdd.injective
    simp
  exact hz ▸ Subgroup.zpow_mem _ h1 _

/-- Sharpness of `1 ≤ n` in `mainTheorem`: `squareElem intGenFinset 0 = 1` does not lie in
`augIdeal ℝ (Multiplicative ℤ)` and therefore is not an order unit in `I[ℤ]`. -/
theorem not_isOrderUnit_augIdeal_squareElem_zero_int :
    ¬ StarAlgebra.IsOrderUnit ((augIdeal ℝ (Multiplicative ℤ)).restrictScalars ℝ)
      (squareElem intGenFinset 0) := by
  intro h
  have hmem : (1 : MonoidAlgebra ℝ (Multiplicative ℤ)) ∈ augIdeal ℝ (Multiplicative ℤ) := by
    simpa [squareElem_zero] using h.mem
  rw [mem_augIdeal_iff, map_one] at hmem
  exact one_ne_zero hmem

private lemma re_nonneg_of_mem_sumOfHermitianSquares_complex {z : ℂ}
    (hz : z ∈ StarAlgebra.sumOfHermitianSquares ℂ) : 0 ≤ z.re := by
  induction hz using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  | zero => simp
  | add y w _ _ hy hw =>
    rw [Complex.add_re]
    exact add_nonneg hy hw

private lemma univ_intGenFinset_eq_singleton :
    (Finset.univ : Finset ↥intGenFinset) =
      {⟨Multiplicative.ofAdd (1 : ℤ), by simp [intGenFinset_def]⟩} := by
  ext ⟨x, hx⟩
  simp only [intGenFinset_def, Finset.mem_singleton] at hx
  simp [hx]

/-- Sharpness of `Finite (Group.Abelianization G)` in `mainTheorem`: on `G = Multiplicative ℤ`,
`□_2 = squareElem intGenFinset 2` is not an order unit in `I[ℤ]` (whereas `□_1` is an order unit
in `I[ℤ]` and `□_2` is an order unit in `I⁴[ℤ]`). -/
theorem not_isOrderUnit_augIdeal_squareElem_two_int :
    ¬ StarAlgebra.IsOrderUnit ((augIdeal ℝ (Multiplicative ℤ)).restrictScalars ℝ)
      (squareElem intGenFinset 2) := by
  intro hu
  have hv_mem : -squareElem intGenFinset 1 ∈ (augIdeal ℝ (Multiplicative ℤ)).restrictScalars ℝ :=
    ((augIdeal ℝ (Multiplicative ℤ)).restrictScalars ℝ).neg_mem
      (squareElem_mem_augIdeal intGenFinset le_rfl)
  have hv_sa : IsSelfAdjoint (-squareElem intGenFinset 1) :=
    (isSelfAdjoint_squareElem intGenFinset 1).neg
  rcases hu.exists_nonneg_smul_add_mem hv_mem hv_sa with ⟨r, hr, hpos⟩
  let q : ℝ := 4 * r + 1
  have hq_ge : 1 ≤ q := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hden_pos : 0 < q ^ 2 + 1 := by positivity
  have hden_ne : q ^ 2 + 1 ≠ 0 := hden_pos.ne'
  let z : ℂ := ⟨(q ^ 2 - 1) / (q ^ 2 + 1), (2 * q) / (q ^ 2 + 1)⟩
  have hz_unitary : z ∈ unitary ℂ := by
    rw [Unitary.mem_iff]
    have hmul : star z * z = 1 := by
      apply Complex.ext
      · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, z,
          Complex.one_re]
        field_simp
        ring
      · simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im, z,
          Complex.one_im]
        field_simp
        ring
    exact ⟨hmul, (mul_comm z (star z)).trans hmul⟩
  let u : unitary ℂ := ⟨z, hz_unitary⟩
  let ρ : Multiplicative ℤ →* unitary ℂ :=
    { toFun k := u ^ (Multiplicative.toAdd k)
      map_one' := by simp
      map_mul' a b := by simp [toAdd_mul, zpow_add] }
  let Φ : MonoidAlgebra ℝ (Multiplicative ℤ) →⋆ₐ[ℝ] ℂ :=
    MonoidAlgebra.liftUnitary ℝ ρ
  have hΦ_gen : Φ ((1 : MonoidAlgebra ℝ (Multiplicative ℤ)) - single (Multiplicative.ofAdd 1) 1) =
      1 - z := by
    simp [Φ, liftUnitary_apply_single, ρ, u]
  have h1_val :
      squareElem intGenFinset 1 =
        star ((1 : MonoidAlgebra ℝ (Multiplicative ℤ)) - single (Multiplicative.ofAdd 1) 1) *
          ((1 : MonoidAlgebra ℝ (Multiplicative ℤ)) - single (Multiplicative.ofAdd 1) 1) := by
    rw [squareElem_one_eq_laplacian, univ_intGenFinset_eq_singleton, Finset.sum_singleton]
  have h2_val :
      squareElem intGenFinset 2 =
        star ((1 : MonoidAlgebra ℝ (Multiplicative ℤ)) - single (Multiplicative.ofAdd 1) 1) *
          squareElem intGenFinset 1 *
          ((1 : MonoidAlgebra ℝ (Multiplicative ℤ)) - single (Multiplicative.ofAdd 1) 1) := by
    rw [squareElem_succ, univ_intGenFinset_eq_singleton, Finset.sum_singleton]
  have hζ_sq : star (1 - z) * (1 - z) = ((4 / (q ^ 2 + 1) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.star_def, map_sub, map_one, Complex.mul_re, Complex.sub_re,
        Complex.one_re, Complex.sub_im, Complex.one_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, z]
      field_simp
      ring
    · simp only [Complex.star_def, map_sub, map_one, Complex.mul_im, Complex.sub_re,
        Complex.one_re, Complex.sub_im, Complex.one_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im, z]
      field_simp
      ring
  have hΦ1 : Φ (squareElem intGenFinset 1) = ((4 / (q ^ 2 + 1) : ℝ) : ℂ) := by
    rw [h1_val, map_mul, map_star, hΦ_gen, hζ_sq]
  have hΦ2 : Φ (squareElem intGenFinset 2) = (((4 / (q ^ 2 + 1)) ^ 2 : ℝ) : ℂ) := by
    rw [h2_val, map_mul, map_mul, map_star, hΦ_gen, hΦ1]
    have hcomm : star (1 - z) * ((4 / (q ^ 2 + 1) : ℝ) : ℂ) * (1 - z) =
        ((4 / (q ^ 2 + 1) : ℝ) : ℂ) * (star (1 - z) * (1 - z)) := by ring
    rw [hcomm, hζ_sq, ← Complex.ofReal_mul, ← sq]
  have hre_nonneg : 0 ≤ (Φ (-squareElem intGenFinset 1 + r • squareElem intGenFinset 2)).re :=
    re_nonneg_of_mem_sumOfHermitianSquares_complex
      (StarAlgebra.map_mem_sumOfHermitianSquares Φ hpos)
  rw [map_add, map_neg, map_smul, hΦ1, hΦ2, Complex.add_re, Complex.neg_re, Complex.smul_re,
    Complex.ofReal_re, Complex.ofReal_re] at hre_nonneg
  have h4r : q ^ 2 + 1 ≤ 4 * r := by
    have hmul : 0 ≤ (-(4 / (q ^ 2 + 1)) + r * (4 / (q ^ 2 + 1)) ^ 2) * ((q ^ 2 + 1) ^ 2 / 4) :=
      mul_nonneg hre_nonneg (by positivity)
    have hsimp : (-(4 / (q ^ 2 + 1)) + r * (4 / (q ^ 2 + 1)) ^ 2) * ((q ^ 2 + 1) ^ 2 / 4) =
        4 * r - (q ^ 2 + 1) := by
      field_simp
      ring
    linarith
  have hle_sq : q ≤ q ^ 2 := by nlinarith
  dsimp only [q] at hle_sq h4r
  linarith

/-- Ozawa's Lemma on `Multiplicative ℤ`: `squareElem intGenFinset 1` is an order unit in
`I[ℤ]`. -/
theorem isOrderUnit_laplacian_int :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ (Multiplicative ℤ)).restrictScalars ℝ)
      (squareElem intGenFinset 1) :=
  isOrderUnit_laplacian closure_intGenFinset_eq_top

/-- Ozawa's observation (Section 4, Remark 2) on `Multiplicative ℤ`: `squareElem intGenFinset 2`
is an order unit in `I⁴[ℤ]` (even though it is not an order unit in `I[ℤ]`). -/
theorem isOrderUnit_squareElem_two_augIdeal_pow_four_int :
    StarAlgebra.IsOrderUnit ((augIdeal ℝ (Multiplicative ℤ) ^ 4).restrictScalars ℝ)
      (squareElem intGenFinset 2) :=
  isOrderUnit_squareElem_two_augIdeal_pow_four closure_intGenFinset_eq_top

end IntSharpness

end Papers.arxiv_2301_07590
