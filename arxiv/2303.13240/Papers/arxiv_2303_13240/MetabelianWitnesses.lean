module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail A. Mikheenko,
   Vitaly A. Roman'kov, "Equations over solvable groups", arXiv:2303.13240,
   https://arxiv.org/abs/2303.13240v3, DOI: https://doi.org/10.1016/j.jalgebra.2023.10.004.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Algebra.Field.ZMod

/-!
# Metabelian Obstruction Lemma and Concrete Metabelian Witness Groups

This module formalizes the metabelian conjugation obstruction and the two concrete metabelian
witness groups (finite of order `42`, and torsion-free central product of a shift semidirect
product with the integral Heisenberg group, equipped with a length-3 subnormal series with
torsion-free abelian factors) from Section 1 of Klyachko–Mikheenko–Roman'kov,
*Equations over solvable groups* (`arXiv:2303.13240`).

## Main declarations

- **Metabelian obstruction**: `Papers.arxiv_2303_13240.isMetabelian_conj_prod_eq_one`.
- **Finite order-42 witness (`TauCeti.AffineGroup (ZMod 7)`)**:
  `Papers.arxiv_2303_13240.isMetabelian_affineGroup_zmod_seven`,
  `Papers.arxiv_2303_13240.natCard_affineGroup_zmod_seven`,
  `Papers.arxiv_2303_13240.affine7A`, `Papers.arxiv_2303_13240.affine7A_def`,
  `Papers.arxiv_2303_13240.affine7C`, `Papers.arxiv_2303_13240.affine7C_def`,
  `Papers.arxiv_2303_13240.affine7A_pow_six`, `Papers.arxiv_2303_13240.affine7C_mem_commutator`,
  `Papers.arxiv_2303_13240.affine7_obstruction_ne_one`.
- **Shift semidirect product (`Papers.arxiv_2303_13240.MetabelianShiftGroup`) and Heisenberg
  isolation**:
  `Papers.arxiv_2303_13240.shiftGroupRingAction`,
  `Papers.arxiv_2303_13240.shiftGroupRingAction_apply_toAdd`,
  `Papers.arxiv_2303_13240.MetabelianShiftGroup`, `Papers.arxiv_2303_13240.shiftA`,
  `Papers.arxiv_2303_13240.shiftA_def`, `Papers.arxiv_2303_13240.shiftB`,
  `Papers.arxiv_2303_13240.shiftB_def`, `Papers.arxiv_2303_13240.shiftC`,
  `Papers.arxiv_2303_13240.shiftC_def`,
  `Papers.arxiv_2303_13240.instIsMulTorsionFreeMetabelianShiftGroup`,
  `Papers.arxiv_2303_13240.shiftA_pow_six_mem_center`,
  `Papers.arxiv_2303_13240.shiftA_pow_six_ne_one`,
  `Papers.arxiv_2303_13240.shiftC_mem_commutator`,
  `Papers.arxiv_2303_13240.shift_obstruction_ne_one`,
  `Papers.arxiv_2303_13240.shiftCenterSubgroup`,
  `Papers.arxiv_2303_13240.shiftCenterSubgroup_def`,
  `Papers.arxiv_2303_13240.shiftA_pow_six_mem_shiftCenterSubgroup`,
  `Papers.arxiv_2303_13240.shiftCenterSubgroup_le_center`,
  `Papers.arxiv_2303_13240.shiftCenterEquivInt`,
  `Papers.arxiv_2303_13240.shiftCenterEquivInt_apply_pow_six`,
  `Papers.arxiv_2303_13240.shiftCenterEquivInt_symm_apply`,
  `Papers.arxiv_2303_13240.instIsMulTorsionFreeHeisenbergInt`,
  `Papers.arxiv_2303_13240.heisenbergInt_zAxis_isolated`,
  `Papers.arxiv_2303_13240.heisenbergIntZAxisEquivInt`,
  `Papers.arxiv_2303_13240.heisenbergIntZAxisEquivInt_apply`,
  `Papers.arxiv_2303_13240.heisenbergIntZAxisEquivInt_symm_apply`.
- **Torsion-free metabelian central product
  (`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`)**:
  `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`, `Papers.arxiv_2303_13240.tfWitnessA`,
  `Papers.arxiv_2303_13240.tfWitnessA_def`,
  `Papers.arxiv_2303_13240.tfWitnessC`, `Papers.arxiv_2303_13240.tfWitnessC_def`,
  `Papers.arxiv_2303_13240.isMetabelian_torsionFreeMetabelianWitness`,
  `Papers.arxiv_2303_13240.instIsMulTorsionFreeTorsionFreeMetabelianWitness`,
  `Papers.arxiv_2303_13240.tfWitnessA_pow_six_mem_commutator`,
  `Papers.arxiv_2303_13240.tfWitnessC_mem_commutator`,
  `Papers.arxiv_2303_13240.tfWitness_obstruction_ne_one`,
  `Papers.arxiv_2303_13240.tfWitnessC_ne_one`,
  `Papers.arxiv_2303_13240.not_isMulCommutative_torsionFreeMetabelianWitness`,
  `Papers.arxiv_2303_13240.derivedLength_torsionFreeMetabelianWitness`.
- **Length-3 subnormal series with torsion-free abelian quotients**:
  `Papers.arxiv_2303_13240.tfWitnessSub1`, `Papers.arxiv_2303_13240.tfWitnessSub1_def`,
  `Papers.arxiv_2303_13240.tfWitnessSub2`,
  `Papers.arxiv_2303_13240.tfWitnessSub2_def`, `Papers.arxiv_2303_13240.tfWitnessSub1_normal`,
  `Papers.arxiv_2303_13240.tfWitnessSub2_le_tfWitnessSub1`,
  `Papers.arxiv_2303_13240.tfWitnessSub2_subgroupOf_normal`,
  `Papers.arxiv_2303_13240.quotientTfWitnessSub1Equiv`,
  `Papers.arxiv_2303_13240.quotientTfWitnessSub1Equiv_symm_apply`,
  `Papers.arxiv_2303_13240.isMulCommutative_quotient_tfWitnessSub1`,
  `Papers.arxiv_2303_13240.isMulTorsionFree_quotient_tfWitnessSub1`,
  `Papers.arxiv_2303_13240.quotientTfWitnessSub1Sub2Equiv`,
  `Papers.arxiv_2303_13240.quotientTfWitnessSub1Sub2Equiv_symm_apply`,
  `Papers.arxiv_2303_13240.isMulCommutative_quotient_tfWitnessSub1_sub2`,
  `Papers.arxiv_2303_13240.isMulTorsionFree_quotient_tfWitnessSub1_sub2`,
  `Papers.arxiv_2303_13240.tfWitnessSub2Equiv`,
  `Papers.arxiv_2303_13240.tfWitnessSub2Equiv_symm_apply`,
  `Papers.arxiv_2303_13240.isMulCommutative_tfWitnessSub2`,
  `Papers.arxiv_2303_13240.isMulTorsionFree_tfWitnessSub2`.

## Source correspondence

- `RAZR-U-E.TEX`:
  - Section 1, Lemma 1 (lines 310–343): `Papers.arxiv_2303_13240.isMetabelian_conj_prod_eq_one`.
  - Section 1, Proposition 1(a) construction (lines 408–458):
    `Papers.arxiv_2303_13240.isMetabelian_affineGroup_zmod_seven`,
    `Papers.arxiv_2303_13240.natCard_affineGroup_zmod_seven`,
    `Papers.arxiv_2303_13240.affine7A`, `Papers.arxiv_2303_13240.affine7C`,
    `Papers.arxiv_2303_13240.affine7A_pow_six`,
    `Papers.arxiv_2303_13240.affine7C_mem_commutator`,
    `Papers.arxiv_2303_13240.affine7_obstruction_ne_one`.
  - Section 1, Proposition 1(b) construction (lines 465–547):
    `Papers.arxiv_2303_13240.MetabelianShiftGroup`,
    `Papers.arxiv_2303_13240.instIsMulTorsionFreeMetabelianShiftGroup`,
    `Papers.arxiv_2303_13240.shiftA_pow_six_mem_center`,
    `Papers.arxiv_2303_13240.shiftA_pow_six_ne_one`,
    `Papers.arxiv_2303_13240.shiftC_mem_commutator`,
    `Papers.arxiv_2303_13240.shift_obstruction_ne_one`,
    `Papers.arxiv_2303_13240.shiftCenterEquivInt`,
    `Papers.arxiv_2303_13240.instIsMulTorsionFreeHeisenbergInt`,
    `Papers.arxiv_2303_13240.heisenbergInt_zAxis_isolated`,
    `Papers.arxiv_2303_13240.heisenbergIntZAxisEquivInt`,
    `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`,
    `Papers.arxiv_2303_13240.isMetabelian_torsionFreeMetabelianWitness`,
    `Papers.arxiv_2303_13240.instIsMulTorsionFreeTorsionFreeMetabelianWitness`,
    `Papers.arxiv_2303_13240.tfWitnessA_pow_six_mem_commutator`,
    `Papers.arxiv_2303_13240.tfWitnessC_mem_commutator`,
    `Papers.arxiv_2303_13240.tfWitness_obstruction_ne_one`,
    `Papers.arxiv_2303_13240.tfWitnessC_ne_one`,
    `Papers.arxiv_2303_13240.not_isMulCommutative_torsionFreeMetabelianWitness`,
    `Papers.arxiv_2303_13240.derivedLength_torsionFreeMetabelianWitness`,
    `Papers.arxiv_2303_13240.tfWitnessSub1`, `Papers.arxiv_2303_13240.tfWitnessSub2`,
    `Papers.arxiv_2303_13240.tfWitnessSub1_normal`,
    `Papers.arxiv_2303_13240.tfWitnessSub2_le_tfWitnessSub1`,
    `Papers.arxiv_2303_13240.tfWitnessSub2_subgroupOf_normal`,
    `Papers.arxiv_2303_13240.isMulCommutative_quotient_tfWitnessSub1`,
    `Papers.arxiv_2303_13240.isMulTorsionFree_quotient_tfWitnessSub1`,
    `Papers.arxiv_2303_13240.isMulCommutative_quotient_tfWitnessSub1_sub2`,
    `Papers.arxiv_2303_13240.isMulTorsionFree_quotient_tfWitnessSub1_sub2`,
    `Papers.arxiv_2303_13240.isMulCommutative_tfWitnessSub2`,
    `Papers.arxiv_2303_13240.isMulTorsionFree_tfWitnessSub2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13240

open Group
open scoped commutatorElement

/-! ### Private Algebraic Helpers -/

private lemma isMulTorsionFree_of_pow_eq_one {G : Type*} [Group G]
    (h : ∀ (g : G) {n : ℕ}, n ≠ 0 → g ^ n = 1 → g = 1) : IsMulTorsionFree G where
  eq_of_pow_eq_pow_of_commute n hn a b hab hpow := by
    have hdiv : (a * b⁻¹) ^ n = 1 := by
      rw [hab.inv_right.mul_pow, inv_pow, hpow, mul_inv_cancel]
    exact mul_inv_eq_one.mp (h _ hn hdiv)

private lemma isMetabelian_semidirectProduct {N K : Type*} [CommGroup N] [CommGroup K]
    {φ : K →* MulAut N} : IsMetabelian (N ⋊[φ] K) := by
  rw [isMetabelian_iff_isMulCommutative_commutator]
  have hle : commutator (N ⋊[φ] K) ≤ (SemidirectProduct.inl : N →* N ⋊[φ] K).range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    exact Group.Abelianization.commutator_le_ker SemidirectProduct.rightHom
  exact ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
    obtain ⟨nx, rfl⟩ := hle hx
    obtain ⟨ny, rfl⟩ := hle hy
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← map_mul, mul_comm, map_mul]⟩⟩

private lemma isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    [IsMulCommutative H] (e : G ≃* H) : IsMulCommutative G :=
  ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

private lemma isMulTorsionFree_multiplicative_addMonoidAlgebra :
    IsMulTorsionFree (Multiplicative (AddMonoidAlgebra ℤ (ZMod 6))) :=
  have : IsAddTorsionFree (AddMonoidAlgebra ℤ (ZMod 6)) :=
    Function.Injective.isAddTorsionFree
      (AddMonoidAlgebra.coeffAddEquiv (R := ℤ) (M := ZMod 6)).toAddMonoidHom
      (AddMonoidAlgebra.coeffAddEquiv (R := ℤ) (M := ZMod 6)).injective
  inferInstance

/-! ### 1. Metabelian Conjugation Obstruction -/

section MetabelianObstruction

/-- In any metabelian group `G`, if `y ^ 6` and `u = x * (y⁻¹ * x⁻¹ * y) * ((y ^ 2)⁻¹ * x * y ^ 2)`
both lie in the commutator subgroup `commutator G`, then
`u * (y⁻¹ * u * y) * ((y ^ 3)⁻¹ * u⁻¹ * y ^ 3) * ((y ^ 4)⁻¹ * u⁻¹ * y ^ 4) = 1`. -/
theorem isMetabelian_conj_prod_eq_one {G : Type*} [Group G] (hG : IsMetabelian G)
    {x y : G} (hy6 : y ^ 6 ∈ commutator G)
    (hu : x * (y⁻¹ * x⁻¹ * y) * ((y ^ 2)⁻¹ * x * y ^ 2) ∈ commutator G) :
    let u := x * (y⁻¹ * x⁻¹ * y) * ((y ^ 2)⁻¹ * x * y ^ 2)
    u * (y⁻¹ * u * y) * ((y ^ 3)⁻¹ * u⁻¹ * y ^ 3) * ((y ^ 4)⁻¹ * u⁻¹ * y ^ 4) = 1 := by
  intro u
  have hx : x ∈ commutator G := by
    have hq1 : Group.Abelianization.of u = 1 :=
      (Group.Abelianization.ker_of G ▸ hu : u ∈ (Group.Abelianization.of (G := G)).ker)
    have hqu : Group.Abelianization.of u = Group.Abelianization.of x := by
      simp only [u, map_mul, map_inv, map_pow]
      have hc1 : (Group.Abelianization.of y)⁻¹ * (Group.Abelianization.of x)⁻¹ *
        Group.Abelianization.of y =
          (Group.Abelianization.of x)⁻¹ := by
        rw [mul_comm (Group.Abelianization.of y)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      have hc2 : (Group.Abelianization.of y ^ 2)⁻¹ * Group.Abelianization.of x *
        Group.Abelianization.of y ^ 2 =
          Group.Abelianization.of x := by
        rw [mul_comm (Group.Abelianization.of y ^ 2)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      rw [hc1, hc2, mul_inv_cancel, one_mul]
    rw [hqu] at hq1
    exact Group.Abelianization.ker_of G ▸ (hq1 : x ∈ (Group.Abelianization.of (G := G)).ker)
  have hcomm : IsMulCommutative (commutator G) := hG.isMulCommutative_commutator
  let c : ℕ → commutator G := fun k ↦
    ⟨(y ^ k)⁻¹ * x * y ^ k, Subgroup.Normal.conj_mem' inferInstance x hx (y ^ k)⟩
  have hconj : ∀ (k m : ℕ), (y ^ m)⁻¹ * (c k : G) * y ^ m = (c (k + m) : G) := fun k m ↦ by
    change (y ^ m)⁻¹ * ((y ^ k)⁻¹ * x * y ^ k) * y ^ m = (y ^ (k + m))⁻¹ * x * y ^ (k + m)
    rw [pow_add, mul_inv_rev]; group
  have hc0 : (c 0 : G) = x := by change (y ^ 0)⁻¹ * x * y ^ 0 = x; simp
  have hc1 : (c 1 : G) = y⁻¹ * x * y := by change (y ^ 1)⁻¹ * x * y ^ 1 = y⁻¹ * x * y; simp
  have hc6 : c 6 = c 0 := Subtype.ext <| by
    rw [hc0]; change (y ^ 6)⁻¹ * x * y ^ 6 = x
    have hxy6 : x * y ^ 6 = y ^ 6 * x :=
      congrArg Subtype.val (@mul_comm' (commutator G) _ hcomm ⟨x, hx⟩ ⟨y ^ 6, hy6⟩)
    rw [mul_assoc, hxy6, ← mul_assoc, inv_mul_cancel, one_mul]
  let u₀ : commutator G := c 0 * (c 1)⁻¹ * c 2
  have hu₀ : (u₀ : G) = u := by
    change (c 0 : G) * (c 1 : G)⁻¹ * (c 2 : G) = x * (y⁻¹ * x⁻¹ * y) * ((y ^ 2)⁻¹ * x * y ^ 2)
    rw [hc0, hc1, show (y⁻¹ * x * y)⁻¹ = y⁻¹ * x⁻¹ * y by group]
  have hconj_u : ∀ m : ℕ,
      (y ^ m)⁻¹ * u * y ^ m = ((c m * (c (m + 1))⁻¹ * c (m + 2) : commutator G) : G) := by
    intro m
    rw [← hu₀]
    change (y ^ m)⁻¹ * ((c 0 : G) * (c 1 : G)⁻¹ * (c 2 : G)) * y ^ m =
      (c m : G) * (c (m + 1) : G)⁻¹ * (c (m + 2) : G)
    have h0 : (y ^ m)⁻¹ * (c 0 : G) * y ^ m = (c m : G) := by simpa using hconj 0 m
    have h1 : (y ^ m)⁻¹ * (c 1 : G) * y ^ m = (c (m + 1) : G) := by
      simpa [Nat.add_comm] using hconj 1 m
    have h2 : (y ^ m)⁻¹ * (c 2 : G) * y ^ m = (c (m + 2) : G) := by
      simpa [Nat.add_comm] using hconj 2 m
    rw [← h2, ← h1, ← h0]; group
  have hconj_u_inv : ∀ m : ℕ,
      (y ^ m)⁻¹ * u⁻¹ * y ^ m = (((c m * (c (m + 1))⁻¹ * c (m + 2))⁻¹ : commutator G) : G) := by
    intro m
    rw [Subgroup.coe_inv, ← hconj_u m]; group
  have hterm1 : y⁻¹ * u * y = ((c 1 * (c 2)⁻¹ * c 3 : commutator G) : G) := by
    simpa [pow_one] using hconj_u 1
  rw [hterm1, hconj_u_inv 3, hconj_u_inv 4, ← hu₀]
  change ((u₀ * (c 1 * (c 2)⁻¹ * c 3) * (c 3 * (c 4)⁻¹ * c 5)⁻¹ *
    (c 4 * (c 5)⁻¹ * c 6)⁻¹ : commutator G) : G) = 1
  suffices hprod : u₀ * (c 1 * (c 2)⁻¹ * c 3) * (c 3 * (c 4)⁻¹ * c 5)⁻¹ *
      (c 4 * (c 5)⁻¹ * c 6)⁻¹ = 1 by
    rw [hprod, OneMemClass.coe_one]
  have : IsMulCommutative (commutator G) := hcomm
  have hpair1 : (c 0 * (c 1)⁻¹ * c 2) * (c 1 * (c 2)⁻¹ * c 3) = c 0 * c 3 := by
    calc (c 0 * (c 1)⁻¹ * c 2) * (c 1 * (c 2)⁻¹ * c 3)
        = c 0 * ((c 1)⁻¹ * c 1) * (c 2 * (c 2)⁻¹) * c 3 := by ac_rfl
      _ = c 0 * c 3 := by simp
  have hpair2 : (c 3 * (c 4)⁻¹ * c 5) * (c 4 * (c 5)⁻¹ * c 0) = c 3 * c 0 := by
    calc (c 3 * (c 4)⁻¹ * c 5) * (c 4 * (c 5)⁻¹ * c 0)
        = c 3 * ((c 4)⁻¹ * c 4) * (c 5 * (c 5)⁻¹) * c 0 := by ac_rfl
      _ = c 3 * c 0 := by simp
  rw [show u₀ = c 0 * (c 1)⁻¹ * c 2 from rfl, hc6, hpair1, mul_assoc, ← mul_inv_rev,
    mul_comm' (c 4 * (c 5)⁻¹ * c 0), hpair2, mul_comm' (c 3) (c 0), mul_inv_cancel]

end MetabelianObstruction

/-! ### 2. Concrete Finite Order-42 Metabelian Witness -/

section AffineZModSeven

/-- The one-dimensional affine group `TauCeti.AffineGroup (ZMod 7)` is metabelian. -/
theorem isMetabelian_affineGroup_zmod_seven : IsMetabelian (TauCeti.AffineGroup (ZMod 7)) :=
  isMetabelian_semidirectProduct

/-- The one-dimensional affine group `TauCeti.AffineGroup (ZMod 7)` has order `42`. -/
theorem natCard_affineGroup_zmod_seven : Nat.card (TauCeti.AffineGroup (ZMod 7)) = 42 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [TauCeti.card_affineGroup (ZMod 7), Nat.card_zmod]

private def unitThreeZMod7 : (ZMod 7)ˣ :=
  ⟨3, 5, by decide, by decide⟩

/-- The order-`6` linear element `(0, 3)` of `TauCeti.AffineGroup (ZMod 7)`, whose
inverse-conjugation multiplies translations by `3⁻¹ = 5` in `ZMod 7`. -/
def affine7A : TauCeti.AffineGroup (ZMod 7) :=
  SemidirectProduct.inr unitThreeZMod7

/-- Definitional expansion of `Papers.arxiv_2303_13240.affine7A`. -/
theorem affine7A_def :
    affine7A = SemidirectProduct.inr ⟨(3 : ZMod 7), 5, by decide, by decide⟩ := (rfl)

/-- The translation element `(4, 1)` of `TauCeti.AffineGroup (ZMod 7)`. -/
def affine7C : TauCeti.AffineGroup (ZMod 7) :=
  SemidirectProduct.inl (Multiplicative.ofAdd (4 : ZMod 7))

/-- Definitional expansion of `Papers.arxiv_2303_13240.affine7C`. -/
theorem affine7C_def :
    affine7C = SemidirectProduct.inl (Multiplicative.ofAdd (4 : ZMod 7)) := (rfl)

/-- The linear element `Papers.arxiv_2303_13240.affine7A` satisfies `affine7A ^ 6 = 1`. -/
theorem affine7A_pow_six : affine7A ^ 6 = 1 := by
  rw [affine7A_def, ← map_pow]
  have hu6 : (⟨(3 : ZMod 7), 5, by decide, by decide⟩ : (ZMod 7)ˣ) ^ 6 = 1 := by
    apply Units.ext; change ((3 : ZMod 7) ^ 6) = 1; decide
  rw [hu6, map_one]

private lemma affine7A_conj_inl (k : ℕ) (t : ZMod 7) :
    (affine7A ^ k)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd t) * affine7A ^ k =
      SemidirectProduct.inl (Multiplicative.ofAdd ((5 : ZMod 7) ^ k * t)) := by
  rw [affine7A, ← map_pow, ← map_inv, ← SemidirectProduct.inl_aut_inv]
  apply congrArg SemidirectProduct.inl
  apply Multiplicative.toAdd.injective
  rw [← map_inv, TauCeti.affineAction_apply_toAdd, toAdd_ofAdd, toAdd_ofAdd, ← inv_pow,
    Units.val_pow_eq_pow_val]
  rfl

/-- The translation `Papers.arxiv_2303_13240.affine7C` lies in `commutator (TauCeti.AffineGroup
(ZMod 7))`. -/
theorem affine7C_mem_commutator : affine7C ∈ commutator (TauCeti.AffineGroup (ZMod 7)) := by
  let b : TauCeti.AffineGroup (ZMod 7) := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod 7))
  have hconj : affine7A⁻¹ * b * affine7A =
      SemidirectProduct.inl (Multiplicative.ofAdd (5 : ZMod 7)) := by
    simpa [pow_one, mul_one, b] using affine7A_conj_inl 1 1
  have hcomm : affine7C = ⁅b⁻¹, affine7A⁻¹⁆ := by
    rw [commutatorElement_def, inv_inv, inv_inv, mul_assoc b⁻¹, mul_assoc b⁻¹, hconj,
      affine7C_def, ← map_inv, ← map_mul]
    apply congrArg SemidirectProduct.inl
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]; decide
  rw [hcomm, _root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The metabelian obstruction product evaluated at
`(Papers.arxiv_2303_13240.affine7C, Papers.arxiv_2303_13240.affine7A)` in
`TauCeti.AffineGroup (ZMod 7)` is nontrivial. -/
theorem affine7_obstruction_ne_one :
    affine7C * (affine7A⁻¹ * affine7C * affine7A) *
      ((affine7A ^ 3)⁻¹ * affine7C⁻¹ * affine7A ^ 3) *
      ((affine7A ^ 4)⁻¹ * affine7C⁻¹ * affine7A ^ 4) ≠ 1 := by
  intro h
  have hleft := congrArg (fun g : TauCeti.AffineGroup (ZMod 7) ↦ g.left.toAdd) h
  have hc_inv : affine7C⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (-4 : ZMod 7)) := by
    rw [affine7C_def, ← map_inv]; rfl
  have h1 : affine7A⁻¹ * affine7C * affine7A =
      SemidirectProduct.inl (Multiplicative.ofAdd ((5 : ZMod 7) ^ 1 * 4)) := by
    simpa [pow_one, affine7C_def] using affine7A_conj_inl 1 4
  have h3 : (affine7A ^ 3)⁻¹ * affine7C⁻¹ * affine7A ^ 3 =
      SemidirectProduct.inl (Multiplicative.ofAdd ((5 : ZMod 7) ^ 3 * (-4))) := by
    rw [hc_inv]; exact affine7A_conj_inl 3 (-4)
  have h4 : (affine7A ^ 4)⁻¹ * affine7C⁻¹ * affine7A ^ 4 =
      SemidirectProduct.inl (Multiplicative.ofAdd ((5 : ZMod 7) ^ 4 * (-4))) := by
    rw [hc_inv]; exact affine7A_conj_inl 4 (-4)
  rw [h1, h3, h4, affine7C_def, ← map_mul, ← map_mul, ← map_mul, SemidirectProduct.left_inl,
    SemidirectProduct.one_left, toAdd_one] at hleft
  simp only [toAdd_mul, toAdd_ofAdd] at hleft
  exact absurd hleft (by decide)

end AffineZModSeven

/-! ### 3. Torsion-Free Shift Semidirect Product and Integral Heisenberg Isolation -/

noncomputable section MetabelianShiftAndHeisenberg

private def shiftMulAddEquiv (k : Multiplicative ℤ) :
    AddMonoidAlgebra ℤ (ZMod 6) ≃+ AddMonoidAlgebra ℤ (ZMod 6) where
  toFun x := AddMonoidAlgebra.single (-(k.toAdd : ZMod 6)) (1 : ℤ) * x
  invFun x := AddMonoidAlgebra.single (k.toAdd : ZMod 6) (1 : ℤ) * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      ← AddMonoidAlgebra.one_def, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
      ← AddMonoidAlgebra.one_def, one_mul]
  map_add' x y := mul_add _ x y

/-- Action of `Multiplicative ℤ` on `Multiplicative (AddMonoidAlgebra ℤ (ZMod 6))` where
`Multiplicative.ofAdd k` multiplies by `AddMonoidAlgebra.single (-(k : ZMod 6)) 1`. -/
def shiftGroupRingAction :
    Multiplicative ℤ →* MulAut (Multiplicative (AddMonoidAlgebra ℤ (ZMod 6))) where
  toFun k := (shiftMulAddEquiv k).toMultiplicative
  map_one' := by
    refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
    change AddMonoidAlgebra.single (-(0 : ZMod 6)) (1 : ℤ) * x.toAdd = x.toAdd
    rw [neg_zero, ← AddMonoidAlgebra.one_def, one_mul]
  map_mul' j k := by
    refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
    change AddMonoidAlgebra.single (-((j.toAdd + k.toAdd : ℤ) : ZMod 6)) (1 : ℤ) * x.toAdd =
      AddMonoidAlgebra.single (-(j.toAdd : ZMod 6)) (1 : ℤ) *
        (AddMonoidAlgebra.single (-(k.toAdd : ZMod 6)) (1 : ℤ) * x.toAdd)
    rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, Int.cast_add, neg_add]

/-- Evaluation of `Papers.arxiv_2303_13240.shiftGroupRingAction` in additive coordinates. -/
@[simp]
theorem shiftGroupRingAction_apply_toAdd (k : Multiplicative ℤ)
    (x : Multiplicative (AddMonoidAlgebra ℤ (ZMod 6))) :
    (shiftGroupRingAction k x).toAdd =
      AddMonoidAlgebra.single (-(k.toAdd : ZMod 6)) (1 : ℤ) * x.toAdd :=
  (rfl)

/-- The torsion-free metabelian shift group
`Multiplicative (AddMonoidAlgebra ℤ (ZMod 6)) ⋊[shiftGroupRingAction] Multiplicative ℤ`. -/
abbrev MetabelianShiftGroup : Type :=
  Multiplicative (AddMonoidAlgebra ℤ (ZMod 6)) ⋊[shiftGroupRingAction] Multiplicative ℤ

/-- The infinite-order shift generator `SemidirectProduct.inr (Multiplicative.ofAdd 1)` of
`Papers.arxiv_2303_13240.MetabelianShiftGroup`. -/
def shiftA : MetabelianShiftGroup :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

/-- Definitional expansion of `Papers.arxiv_2303_13240.shiftA`. -/
theorem shiftA_def :
    shiftA = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) := (rfl)

/-- The base element `SemidirectProduct.inl (Multiplicative.ofAdd (single 0 1))` of
`Papers.arxiv_2303_13240.MetabelianShiftGroup`. -/
def shiftB : MetabelianShiftGroup :=
  SemidirectProduct.inl (Multiplicative.ofAdd (AddMonoidAlgebra.single (0 : ZMod 6) (1 : ℤ)))

/-- Definitional expansion of `Papers.arxiv_2303_13240.shiftB`. -/
theorem shiftB_def :
    shiftB = SemidirectProduct.inl
      (Multiplicative.ofAdd (AddMonoidAlgebra.single (0 : ZMod 6) (1 : ℤ))) := (rfl)

/-- The commutator element `shiftB⁻¹ * shiftA⁻¹ * shiftB * shiftA` in
`Papers.arxiv_2303_13240.MetabelianShiftGroup`. -/
def shiftC : MetabelianShiftGroup :=
  shiftB⁻¹ * shiftA⁻¹ * shiftB * shiftA

/-- Definitional expansion of `Papers.arxiv_2303_13240.shiftC`. -/
theorem shiftC_def : shiftC = shiftB⁻¹ * shiftA⁻¹ * shiftB * shiftA := (rfl)

/-- `Papers.arxiv_2303_13240.MetabelianShiftGroup` is torsion-free. -/
scoped instance instIsMulTorsionFreeMetabelianShiftGroup :
    IsMulTorsionFree MetabelianShiftGroup :=
  isMulTorsionFree_of_pow_eq_one fun g n hn hgn ↦ by
    have hright_pow : g.right ^ n = 1 := by
      have hmap := congrArg SemidirectProduct.rightHom hgn
      rwa [map_pow, map_one, SemidirectProduct.rightHom_eq_right] at hmap
    have hright : g.right = 1 := (pow_eq_one_iff_left hn).mp hright_pow
    have hgl : g = SemidirectProduct.inl g.left := SemidirectProduct.ext rfl hright
    rw [hgl, ← map_pow] at hgn
    have hleft_pow : g.left ^ n = 1 := SemidirectProduct.inl_injective (by simpa using hgn)
    have : IsMulTorsionFree (Multiplicative (AddMonoidAlgebra ℤ (ZMod 6))) :=
      isMulTorsionFree_multiplicative_addMonoidAlgebra
    exact SemidirectProduct.ext ((pow_eq_one_iff_left hn).mp hleft_pow) hright

private lemma shiftA_pow (k : ℕ) :
    shiftA ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (k : ℤ)) := by
  rw [shiftA_def, ← map_pow]
  exact congrArg SemidirectProduct.inr (Multiplicative.toAdd.injective (by simp))

private lemma shiftA_zpow (k : ℤ) :
    shiftA ^ k = SemidirectProduct.inr (Multiplicative.ofAdd k) := by
  rw [shiftA_def, ← map_zpow]
  exact congrArg SemidirectProduct.inr (Multiplicative.toAdd.injective (by simp))

private lemma shiftA_pow_six_zpow (k : ℤ) :
    (shiftA ^ 6) ^ k = SemidirectProduct.inr (Multiplicative.ofAdd (6 * k)) := by
  rw [← zpow_natCast, ← zpow_mul, shiftA_zpow]; rfl

private lemma shiftGroupRingAction_ofAdd_six :
    shiftGroupRingAction (Multiplicative.ofAdd (6 : ℤ)) = 1 := by
  refine MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
  rw [shiftGroupRingAction_apply_toAdd, toAdd_ofAdd, show (-(6 : ℤ) : ZMod 6) = 0 by decide,
    ← AddMonoidAlgebra.one_def, one_mul]; rfl

/-- The element `Papers.arxiv_2303_13240.shiftA ^ 6` lies in the center of
`Papers.arxiv_2303_13240.MetabelianShiftGroup`. -/
theorem shiftA_pow_six_mem_center : shiftA ^ 6 ∈ Subgroup.center MetabelianShiftGroup := by
  rw [Subgroup.mem_center_iff]
  intro g
  rw [shiftA_pow]
  apply SemidirectProduct.ext
  · simp [shiftGroupRingAction_ofAdd_six]
  · simp [mul_comm]

/-- The element `Papers.arxiv_2303_13240.shiftA ^ 6` is nontrivial. -/
theorem shiftA_pow_six_ne_one : shiftA ^ 6 ≠ 1 := by
  intro h
  have hr := congrArg (fun g : MetabelianShiftGroup ↦ g.right.toAdd) h
  rw [shiftA_pow, SemidirectProduct.right_inr, toAdd_ofAdd, SemidirectProduct.one_right,
    toAdd_one] at hr
  omega

/-- The element `Papers.arxiv_2303_13240.shiftC` lies in
`commutator Papers.arxiv_2303_13240.MetabelianShiftGroup`. -/
theorem shiftC_mem_commutator : shiftC ∈ commutator MetabelianShiftGroup := by
  rw [shiftC_def, show shiftB⁻¹ * shiftA⁻¹ * shiftB * shiftA = ⁅shiftB⁻¹, shiftA⁻¹⁆ by
    rw [commutatorElement_def, inv_inv, inv_inv], _root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma shiftA_conj_inl (k : ℕ) (u : AddMonoidAlgebra ℤ (ZMod 6)) :
    (shiftA ^ k)⁻¹ * SemidirectProduct.inl (Multiplicative.ofAdd u) * shiftA ^ k =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (AddMonoidAlgebra.single (k : ZMod 6) (1 : ℤ) * u)) := by
  rw [shiftA_pow, ← map_inv, ← SemidirectProduct.inl_aut_inv]
  apply congrArg SemidirectProduct.inl
  apply Multiplicative.toAdd.injective
  rw [← map_inv, shiftGroupRingAction_apply_toAdd, toAdd_inv, toAdd_ofAdd, Int.cast_neg, neg_neg,
    Int.cast_natCast, toAdd_ofAdd, toAdd_ofAdd]

private lemma shiftC_eq_inl :
    shiftC = SemidirectProduct.inl (Multiplicative.ofAdd
      (AddMonoidAlgebra.single (1 : ZMod 6) (1 : ℤ) -
        AddMonoidAlgebra.single (0 : ZMod 6) (1 : ℤ))) := by
  rw [shiftC_def]
  have hconj1 : shiftA⁻¹ * shiftB * shiftA =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (AddMonoidAlgebra.single (1 : ZMod 6) (1 : ℤ))) := by
    simpa [pow_one, shiftB_def, AddMonoidAlgebra.single_mul_single] using
      shiftA_conj_inl 1 (AddMonoidAlgebra.single (0 : ZMod 6) (1 : ℤ))
  rw [show shiftB⁻¹ * shiftA⁻¹ * shiftB * shiftA = shiftB⁻¹ * (shiftA⁻¹ * shiftB * shiftA) by group,
    hconj1, shiftB_def, ← map_inv, ← map_mul]
  exact congrArg SemidirectProduct.inl (Multiplicative.toAdd.injective (by simp [sub_eq_neg_add]))

/-- The metabelian obstruction product evaluated at
`(Papers.arxiv_2303_13240.shiftC, Papers.arxiv_2303_13240.shiftA)` in
`Papers.arxiv_2303_13240.MetabelianShiftGroup` is nontrivial. -/
theorem shift_obstruction_ne_one :
    shiftC * (shiftA⁻¹ * shiftC * shiftA) *
      ((shiftA ^ 3)⁻¹ * shiftC⁻¹ * shiftA ^ 3) *
      ((shiftA ^ 4)⁻¹ * shiftC⁻¹ * shiftA ^ 4) ≠ 1 := by
  intro h
  set u : AddMonoidAlgebra ℤ (ZMod 6) :=
    AddMonoidAlgebra.single (1 : ZMod 6) (1 : ℤ) - AddMonoidAlgebra.single (0 : ZMod 6) (1 : ℤ)
  have hc : shiftC = SemidirectProduct.inl (Multiplicative.ofAdd u) := shiftC_eq_inl
  have hc_inv : shiftC⁻¹ = SemidirectProduct.inl (Multiplicative.ofAdd (-u)) := by
    rw [hc, ← map_inv]; rfl
  have h1 : shiftA⁻¹ * shiftC * shiftA =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (AddMonoidAlgebra.single (1 : ZMod 6) (1 : ℤ) * u)) := by
    simpa [pow_one, hc] using shiftA_conj_inl 1 u
  have h3 : (shiftA ^ 3)⁻¹ * shiftC⁻¹ * shiftA ^ 3 =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (AddMonoidAlgebra.single (3 : ZMod 6) (1 : ℤ) * (-u))) := by
    rw [hc_inv]; simpa using shiftA_conj_inl 3 (-u)
  have h4 : (shiftA ^ 4)⁻¹ * shiftC⁻¹ * shiftA ^ 4 =
      SemidirectProduct.inl (Multiplicative.ofAdd
        (AddMonoidAlgebra.single (4 : ZMod 6) (1 : ℤ) * (-u))) := by
    rw [hc_inv]; simpa using shiftA_conj_inl 4 (-u)
  rw [h1, h3, h4, hc, ← map_mul, ← map_mul, ← map_mul] at h
  have hleft := congrArg (fun g : MetabelianShiftGroup ↦ g.left.toAdd.coeff (0 : ZMod 6)) h
  simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_mul, toAdd_ofAdd,
    toAdd_one, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero, Finsupp.coe_add,
    Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply] at hleft
  have hmul_u : ∀ k : ZMod 6, AddMonoidAlgebra.single k (1 : ℤ) * u =
      AddMonoidAlgebra.single (k + 1) (1 : ℤ) - AddMonoidAlgebra.single k (1 : ℤ) := fun k ↦ by
    simp [u, mul_sub, AddMonoidAlgebra.single_mul_single]
  have hmul_negu : ∀ k : ZMod 6, AddMonoidAlgebra.single k (1 : ℤ) * (-u) =
      AddMonoidAlgebra.single k (1 : ℤ) - AddMonoidAlgebra.single (k + 1) (1 : ℤ) := fun k ↦ by
    rw [mul_neg, hmul_u, neg_sub]
  rw [hmul_u 1, hmul_negu 3, hmul_negu 4] at hleft
  simp only [u, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hleft
  exact absurd hleft (by decide)

/-- The cyclic central subgroup `Subgroup.zpowers (Papers.arxiv_2303_13240.shiftA ^ 6)` of
`Papers.arxiv_2303_13240.MetabelianShiftGroup`. -/
def shiftCenterSubgroup : Subgroup MetabelianShiftGroup :=
  Subgroup.zpowers (shiftA ^ 6)

/-- Definitional expansion of `Papers.arxiv_2303_13240.shiftCenterSubgroup`. -/
theorem shiftCenterSubgroup_def :
    shiftCenterSubgroup = Subgroup.zpowers (shiftA ^ 6) := (rfl)

/-- The generator `Papers.arxiv_2303_13240.shiftA ^ 6` lies in
`Papers.arxiv_2303_13240.shiftCenterSubgroup`. -/
theorem shiftA_pow_six_mem_shiftCenterSubgroup : shiftA ^ 6 ∈ shiftCenterSubgroup :=
  Subgroup.mem_zpowers (shiftA ^ 6)

/-- `Papers.arxiv_2303_13240.shiftCenterSubgroup` is contained in the center of
`Papers.arxiv_2303_13240.MetabelianShiftGroup`. -/
theorem shiftCenterSubgroup_le_center :
    shiftCenterSubgroup ≤ Subgroup.center MetabelianShiftGroup :=
  Subgroup.zpowers_le.mpr shiftA_pow_six_mem_center

private lemma right_toAdd_of_zpow_shiftA_pow_six {g : MetabelianShiftGroup} {m : ℤ}
    (hm : (shiftA ^ 6) ^ m = g) : g.right.toAdd = 6 * m := by
  rw [← hm, shiftA_pow_six_zpow, SemidirectProduct.right_inr, toAdd_ofAdd]

/-- Multiplicative isomorphism `Papers.arxiv_2303_13240.shiftCenterSubgroup ≃* Multiplicative ℤ`
sending
`Papers.arxiv_2303_13240.shiftA ^ 6` to `Multiplicative.ofAdd 1`. -/
def shiftCenterEquivInt : shiftCenterSubgroup ≃* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (x.1.right.toAdd / 6)
  invFun k := ⟨(shiftA ^ 6) ^ k.toAdd, Subgroup.mem_zpowers_iff.mpr ⟨k.toAdd, rfl⟩⟩
  left_inv x := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp x.2
    apply Subtype.ext
    change (shiftA ^ 6) ^ (x.1.right.toAdd / 6) = x.1
    rw [right_toAdd_of_zpow_shiftA_pow_six hm,
      Int.mul_ediv_cancel_left m (by decide : (6 : ℤ) ≠ 0), hm]
  right_inv k := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, shiftA_pow_six_zpow, SemidirectProduct.right_inr]
    exact Int.mul_ediv_cancel_left k.toAdd (by decide : (6 : ℤ) ≠ 0)
  map_mul' x y := by
    obtain ⟨mx, hmx⟩ := Subgroup.mem_zpowers_iff.mp x.2
    obtain ⟨my, hmy⟩ := Subgroup.mem_zpowers_iff.mp y.2
    have hmxy : (shiftA ^ 6) ^ (mx + my) = (x * y : shiftCenterSubgroup).1 := by
      rw [zpow_add, hmx, hmy]; rfl
    apply Multiplicative.toAdd.injective
    change (x * y : shiftCenterSubgroup).1.right.toAdd / 6 =
      x.1.right.toAdd / 6 + y.1.right.toAdd / 6
    rw [right_toAdd_of_zpow_shiftA_pow_six hmxy, right_toAdd_of_zpow_shiftA_pow_six hmx,
      right_toAdd_of_zpow_shiftA_pow_six hmy,
      Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0),
      Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]

/-- `Papers.arxiv_2303_13240.shiftCenterEquivInt` sends the generator
`Papers.arxiv_2303_13240.shiftA ^ 6` to
`Multiplicative.ofAdd 1`. -/
@[simp]
theorem shiftCenterEquivInt_apply_pow_six :
    shiftCenterEquivInt ⟨shiftA ^ 6, shiftA_pow_six_mem_shiftCenterSubgroup⟩ =
      Multiplicative.ofAdd (1 : ℤ) := by
  apply Multiplicative.toAdd.injective
  change (shiftA ^ 6).right.toAdd / 6 = 1
  rw [shiftA_pow, SemidirectProduct.right_inr, toAdd_ofAdd]; decide

/-- Inverse evaluation of `Papers.arxiv_2303_13240.shiftCenterEquivInt`. -/
@[simp]
theorem shiftCenterEquivInt_symm_apply (k : Multiplicative ℤ) :
    (shiftCenterEquivInt.symm k : MetabelianShiftGroup) = (shiftA ^ 6) ^ k.toAdd :=
  (rfl)

/-- The integral Heisenberg group `TauCeti.HeisenbergGroup ℤ` is torsion-free. -/
scoped instance instIsMulTorsionFreeHeisenbergInt : IsMulTorsionFree (TauCeti.HeisenbergGroup ℤ) :=
  isMulTorsionFree_of_pow_eq_one fun h n hn hhn ↦ by
    rw [TauCeti.HeisenbergGroup.pow_eq] at hhn
    have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
    have hx0 : h.x = 0 := (mul_eq_zero.mp (by
      simpa [Int.nsmul_eq_mul] using congrArg TauCeti.HeisenbergGroup.x hhn)).resolve_left hnZ
    have hy0 : h.y = 0 := (mul_eq_zero.mp (by
      simpa [Int.nsmul_eq_mul] using congrArg TauCeti.HeisenbergGroup.y hhn)).resolve_left hnZ
    have hz0 : h.z = 0 := (mul_eq_zero.mp (by
      simpa [Int.nsmul_eq_mul, hx0, hy0] using
        congrArg TauCeti.HeisenbergGroup.z hhn)).resolve_left hnZ
    exact TauCeti.HeisenbergGroup.ext hx0 hy0 hz0

/-- The central `z`-axis of `TauCeti.HeisenbergGroup ℤ` is isolated: if `h ^ n ∈ zAxis` for
`n ≠ 0`, then `h ∈ zAxis`. -/
theorem heisenbergInt_zAxis_isolated :
    ∀ (h : TauCeti.HeisenbergGroup ℤ) {n : ℕ},
      n ≠ 0 → h ^ n ∈ TauCeti.HeisenbergGroup.zAxis → h ∈ TauCeti.HeisenbergGroup.zAxis := by
  intro h n hn hmem
  rw [TauCeti.HeisenbergGroup.pow_eq, TauCeti.HeisenbergGroup.mem_zAxis_iff] at hmem
  rw [TauCeti.HeisenbergGroup.mem_zAxis_iff]
  have hnZ : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  exact ⟨(mul_eq_zero.mp (by simpa [Int.nsmul_eq_mul] using hmem.1)).resolve_left hnZ,
    (mul_eq_zero.mp (by simpa [Int.nsmul_eq_mul] using hmem.2)).resolve_left hnZ⟩

/-- Multiplicative isomorphism `(TauCeti.HeisenbergGroup.zAxis (R := ℤ)) ≃* Multiplicative ℤ`
sending `⟨0, 0, 1⟩` to `Multiplicative.ofAdd 1`. -/
def heisenbergIntZAxisEquivInt :
    (TauCeti.HeisenbergGroup.zAxis (R := ℤ)) ≃* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd a.1.z
  invFun k := ⟨⟨0, 0, k.toAdd⟩, TauCeti.HeisenbergGroup.mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv a := by
    obtain ⟨hax, hay⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp a.2
    exact Subtype.ext (TauCeti.HeisenbergGroup.ext hax.symm hay.symm rfl)
  right_inv _ := rfl
  map_mul' a b := by
    obtain ⟨hax, _⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp a.2
    apply Multiplicative.toAdd.injective
    change a.1.z + b.1.z + a.1.x * b.1.y = a.1.z + b.1.z
    rw [hax, zero_mul, add_zero]

/-- Forward evaluation of `Papers.arxiv_2303_13240.heisenbergIntZAxisEquivInt`. -/
@[simp]
theorem heisenbergIntZAxisEquivInt_apply (a : TauCeti.HeisenbergGroup.zAxis (R := ℤ)) :
    heisenbergIntZAxisEquivInt a = Multiplicative.ofAdd a.1.z :=
  (rfl)

/-- Inverse evaluation of `Papers.arxiv_2303_13240.heisenbergIntZAxisEquivInt`. -/
@[simp]
theorem heisenbergIntZAxisEquivInt_symm_apply (k : Multiplicative ℤ) :
    (heisenbergIntZAxisEquivInt.symm k : TauCeti.HeisenbergGroup ℤ) = ⟨0, 0, k.toAdd⟩ :=
  (rfl)

end MetabelianShiftAndHeisenberg

/-! ### 4. Torsion-Free Metabelian Central Product and Length-3 Subnormal Series -/

noncomputable section TorsionFreeMetabelianWitness

/-- The torsion-free metabelian central product
`Papers.arxiv_2303_13240.MetabelianShiftGroup ×_{a^6 = f} TauCeti.HeisenbergGroup ℤ`. -/
abbrev TorsionFreeMetabelianWitness : Type :=
  CentralProduct shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center
    (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm)

private abbrev tfTheta := shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm

private abbrev tfMkHom :
    MetabelianShiftGroup × TauCeti.HeisenbergGroup ℤ →* TorsionFreeMetabelianWitness :=
  CentralProduct.mkHom shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta

private abbrev tfInl : MetabelianShiftGroup →* TorsionFreeMetabelianWitness :=
  CentralProduct.inl shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta

private abbrev tfInr : TauCeti.HeisenbergGroup ℤ →* TorsionFreeMetabelianWitness :=
  CentralProduct.inr shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta

/-- The image of `Papers.arxiv_2303_13240.shiftA` inside
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`. -/
def tfWitnessA : TorsionFreeMetabelianWitness :=
  CentralProduct.inl shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center
    (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm) shiftA

/-- Definitional expansion of `Papers.arxiv_2303_13240.tfWitnessA`. -/
theorem tfWitnessA_def :
    tfWitnessA = CentralProduct.inl shiftCenterSubgroup_le_center
      TauCeti.HeisenbergGroup.zAxis_le_center
      (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm) shiftA := (rfl)

/-- The image of `Papers.arxiv_2303_13240.shiftC` inside
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`. -/
def tfWitnessC : TorsionFreeMetabelianWitness :=
  CentralProduct.inl shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center
    (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm) shiftC

/-- Definitional expansion of `Papers.arxiv_2303_13240.tfWitnessC`. -/
theorem tfWitnessC_def :
    tfWitnessC = CentralProduct.inl shiftCenterSubgroup_le_center
      TauCeti.HeisenbergGroup.zAxis_le_center
      (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm) shiftC := (rfl)

private lemma isMetabelian_heisenbergInt : IsMetabelian (TauCeti.HeisenbergGroup ℤ) := by
  rw [isMetabelian_iff_isMulCommutative_commutator]
  exact ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| (Subgroup.mem_center_iff.mp
    (TauCeti.HeisenbergGroup.zAxis_le_center
      (TauCeti.HeisenbergGroup.commutator_eq_zAxis (R := ℤ) ▸ hx)) y).symm⟩⟩

private lemma isMetabelian_prod_shift_heisenberg :
    IsMetabelian (MetabelianShiftGroup × TauCeti.HeisenbergGroup ℤ) := by
  rw [isMetabelian_iff_isMulCommutative_commutator]
  have h1 : IsMulCommutative (commutator MetabelianShiftGroup) :=
    isMetabelian_semidirectProduct.isMulCommutative_commutator
  have h2 : IsMulCommutative (commutator (TauCeti.HeisenbergGroup ℤ)) :=
    isMetabelian_heisenbergInt.isMulCommutative_commutator
  have hle : commutator (MetabelianShiftGroup × TauCeti.HeisenbergGroup ℤ) ≤
      (commutator MetabelianShiftGroup).prod (commutator (TauCeti.HeisenbergGroup ℤ)) := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    rintro ⟨a₁, a₂⟩ _ ⟨b₁, b₂⟩ _
    exact ⟨_root_.commutator_def MetabelianShiftGroup ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a₁) (Subgroup.mem_top b₁),
      _root_.commutator_def (TauCeti.HeisenbergGroup ℤ) ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a₂) (Subgroup.mem_top b₂)⟩
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| Prod.ext ?_ ?_⟩⟩
  · exact congrArg Subtype.val
      (@mul_comm' (commutator MetabelianShiftGroup) _ h1 ⟨x.1, (hle hx).1⟩ ⟨y.1, (hle hy).1⟩)
  · exact congrArg Subtype.val
      (@mul_comm' (commutator (TauCeti.HeisenbergGroup ℤ)) _ h2
        ⟨x.2, (hle hx).2⟩ ⟨y.2, (hle hy).2⟩)

/-- `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness` is metabelian. -/
theorem isMetabelian_torsionFreeMetabelianWitness :
    IsMetabelian TorsionFreeMetabelianWitness := by
  rw [isMetabelian_iff]
  rw [← Subgroup.map_derivedSeries_eq (f := tfMkHom) (CentralProduct.mkHom_surjective _ _ _) 2,
    isMetabelian_prod_shift_heisenberg.derivedSeries_two_eq_bot, Subgroup.map_bot]

private lemma tfMkHom_eq_tfInl_of_mem_zAxis (g : MetabelianShiftGroup)
    {h : TauCeti.HeisenbergGroup ℤ} (hh : h ∈ TauCeti.HeisenbergGroup.zAxis) :
    tfMkHom (g, h) = tfInl (g * (tfTheta.symm ⟨h, hh⟩ : MetabelianShiftGroup)) := by
  let w : shiftCenterSubgroup := tfTheta.symm ⟨h, hh⟩
  have hθw : tfTheta w = ⟨h, hh⟩ := tfTheta.apply_symm_apply ⟨h, hh⟩
  have hinr_eq : tfInr h = tfInl (w : MetabelianShiftGroup) := by
    have hident := CentralProduct.inl_coe_eq_inr_theta
      shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta w
    simpa [tfInl, tfInr, hθw] using hident.symm
  have hsplit : tfMkHom (g, h) = tfInl g * tfInr h := by
    rw [CentralProduct.inl_apply, CentralProduct.inr_apply, ← map_mul, Prod.mk_mul_mk,
      mul_one, one_mul]
  rw [hsplit, hinr_eq, ← map_mul]

/-- `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness` is torsion-free. -/
scoped instance instIsMulTorsionFreeTorsionFreeMetabelianWitness :
    IsMulTorsionFree TorsionFreeMetabelianWitness :=
  isMulTorsionFree_of_pow_eq_one fun q n hn hqn ↦ by
    obtain ⟨⟨g, h⟩, rfl⟩ := CentralProduct.mkHom_surjective
      shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta q
    have hpow_ker : (g ^ n, h ^ n) ∈
        Subgroup.centralProductDiag shiftCenterSubgroup_le_center
          TauCeti.HeisenbergGroup.zAxis_le_center tfTheta := by
      rw [← CentralProduct.ker_mkHom, MonoidHom.mem_ker]
      exact (show tfMkHom (g ^ n, h ^ n) = tfMkHom (g, h) ^ n by rw [← map_pow]; rfl).trans hqn
    obtain ⟨z, hz⟩ := Subgroup.mem_centralProductDiag_iff.mp hpow_ker
    have hhn_z : h ^ n ∈ TauCeti.HeisenbergGroup.zAxis := by
      have hh_eq : ((tfTheta z : TauCeti.HeisenbergGroup ℤ))⁻¹ = h ^ n := congrArg Prod.snd hz
      rw [← hh_eq]
      exact inv_mem (tfTheta z).2
    have hh_z : h ∈ TauCeti.HeisenbergGroup.zAxis := heisenbergInt_zAxis_isolated h hn hhn_z
    have hq_eq := tfMkHom_eq_tfInl_of_mem_zAxis g hh_z
    rw [hq_eq, ← map_pow] at hqn
    have hgw_pow : (g * (tfTheta.symm ⟨h, hh_z⟩ : MetabelianShiftGroup)) ^ n = 1 :=
      CentralProduct.inl_injective _ _ _ (hqn.trans (map_one tfInl).symm)
    rw [hq_eq, (pow_eq_one_iff_left hn).mp hgw_pow, map_one]

/-- The element `Papers.arxiv_2303_13240.tfWitnessA ^ 6` lies in
`commutator Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`. -/
theorem tfWitnessA_pow_six_mem_commutator :
    tfWitnessA ^ 6 ∈ commutator TorsionFreeMetabelianWitness := by
  let z₀ : shiftCenterSubgroup := ⟨shiftA ^ 6, shiftA_pow_six_mem_shiftCenterSubgroup⟩
  have hθz : (tfTheta z₀ : TauCeti.HeisenbergGroup ℤ) = ⟨0, 0, 1⟩ := by
    change (heisenbergIntZAxisEquivInt.symm (shiftCenterEquivInt z₀) :
      TauCeti.HeisenbergGroup ℤ) = ⟨0, 0, 1⟩
    rw [shiftCenterEquivInt_apply_pow_six, heisenbergIntZAxisEquivInt_symm_apply, toAdd_ofAdd]
  have ha6 : tfWitnessA ^ 6 = tfInr ⟨0, 0, 1⟩ := by
    rw [tfWitnessA_def, ← map_pow]
    exact (CentralProduct.inl_coe_eq_inr_theta
      shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta z₀).trans
      (congrArg tfInr hθz)
  have hcomm_heis : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℤ) =
      ⁅(⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ), (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ)⁆ := by
    rw [TauCeti.HeisenbergGroup.commutatorElement_eq]; ext <;> simp
  rw [ha6, hcomm_heis, map_commutatorElement, _root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- The element `Papers.arxiv_2303_13240.tfWitnessC` lies in
`commutator Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`. -/
theorem tfWitnessC_mem_commutator :
    tfWitnessC ∈ commutator TorsionFreeMetabelianWitness := by
  have hle : (commutator MetabelianShiftGroup).map tfInl ≤
      commutator TorsionFreeMetabelianWitness := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact hle ⟨shiftC, shiftC_mem_commutator, tfWitnessC_def.symm⟩

/-- The metabelian obstruction product evaluated at
`(Papers.arxiv_2303_13240.tfWitnessC, Papers.arxiv_2303_13240.tfWitnessA)` in
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness` is nontrivial. -/
theorem tfWitness_obstruction_ne_one :
    tfWitnessC * (tfWitnessA⁻¹ * tfWitnessC * tfWitnessA) *
      ((tfWitnessA ^ 3)⁻¹ * tfWitnessC⁻¹ * tfWitnessA ^ 3) *
      ((tfWitnessA ^ 4)⁻¹ * tfWitnessC⁻¹ * tfWitnessA ^ 4) ≠ 1 := by
  intro h
  apply shift_obstruction_ne_one
  apply CentralProduct.inl_injective
    shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta
  simpa only [tfWitnessA_def, tfWitnessC_def, map_mul, map_inv, map_pow, map_one] using h

/-- The element `Papers.arxiv_2303_13240.tfWitnessC` is nontrivial. -/
theorem tfWitnessC_ne_one : tfWitnessC ≠ 1 := by
  intro h
  apply tfWitness_obstruction_ne_one
  simp [h]

/-- `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness` is not commutative. -/
theorem not_isMulCommutative_torsionFreeMetabelianWitness :
    ¬ IsMulCommutative TorsionFreeMetabelianWitness := by
  intro h
  have hbot : commutator TorsionFreeMetabelianWitness ≤ ⊥ := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_def, mul_comm' x y, mul_inv_cancel_right,
      mul_inv_cancel]
  exact tfWitnessC_ne_one (Subgroup.mem_bot.mp (hbot tfWitnessC_mem_commutator))

/-- `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness` has derived length `2`. -/
theorem derivedLength_torsionFreeMetabelianWitness :
    Group.derivedLength TorsionFreeMetabelianWitness = 2 := by
  have : IsMetabelian TorsionFreeMetabelianWitness := isMetabelian_torsionFreeMetabelianWitness
  have hle : Group.derivedLength TorsionFreeMetabelianWitness ≤ 2 :=
    Group.derivedLength_le_two_iff_isMetabelian.mpr this
  have hgt : ¬ Group.derivedLength TorsionFreeMetabelianWitness ≤ 1 := by
    rw [Group.derivedLength_le_one_iff_isMulCommutative]
    exact not_isMulCommutative_torsionFreeMetabelianWitness
  omega

/-- First subnormal term `G₁` embedded in `Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`.
-/
def tfWitnessSub1 : Subgroup TorsionFreeMetabelianWitness :=
  (CentralProduct.inl shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center
    (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm)).range

/-- Definitional expansion of `Papers.arxiv_2303_13240.tfWitnessSub1`. -/
theorem tfWitnessSub1_def :
    tfWitnessSub1 =
      (CentralProduct.inl shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center
        (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm)).range := (rfl)

/-- Second subnormal term `U ≅ ℤ[C₆]` embedded in
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`. -/
def tfWitnessSub2 : Subgroup TorsionFreeMetabelianWitness :=
  ((CentralProduct.inl shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center
    (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm)).comp SemidirectProduct.inl).range

/-- Definitional expansion of `Papers.arxiv_2303_13240.tfWitnessSub2`. -/
theorem tfWitnessSub2_def :
    tfWitnessSub2 =
      ((CentralProduct.inl shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center
        (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm)).comp
          SemidirectProduct.inl).range := (rfl)

private def tfWitnessProjXY : TorsionFreeMetabelianWitness →* Multiplicative (ℤ × ℤ) :=
  QuotientGroup.lift
    (Subgroup.centralProductDiag shiftCenterSubgroup_le_center
      TauCeti.HeisenbergGroup.zAxis_le_center tfTheta)
    (TauCeti.HeisenbergGroup.projXY.comp
      (MonoidHom.snd MetabelianShiftGroup (TauCeti.HeisenbergGroup ℤ)))
    (by
      rintro x hx
      obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp hx
      change TauCeti.HeisenbergGroup.projXY ((tfTheta z : TauCeti.HeisenbergGroup ℤ))⁻¹ = 1
      rw [← MonoidHom.mem_ker, TauCeti.HeisenbergGroup.ker_projXY]
      exact inv_mem (tfTheta z).2)

private lemma tfWitnessProjXY_mkHom (g : MetabelianShiftGroup) (h : TauCeti.HeisenbergGroup ℤ) :
    tfWitnessProjXY (tfMkHom (g, h)) = TauCeti.HeisenbergGroup.projXY h := by
  change tfWitnessProjXY (CentralProduct.mkHom _ _ _ (g, h)) = _
  rw [CentralProduct.mkHom_def]; rfl

private lemma ker_tfWitnessProjXY : tfWitnessProjXY.ker = tfWitnessSub1 := by
  ext q
  obtain ⟨⟨g, h⟩, rfl⟩ := CentralProduct.mkHom_surjective
    shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta q
  rw [MonoidHom.mem_ker, tfWitnessProjXY_mkHom, ← MonoidHom.mem_ker,
    TauCeti.HeisenbergGroup.ker_projXY, tfWitnessSub1_def, MonoidHom.mem_range]
  constructor
  · intro hh
    exact ⟨g * (tfTheta.symm ⟨h, hh⟩ : MetabelianShiftGroup),
      (tfMkHom_eq_tfInl_of_mem_zAxis g hh).symm⟩
  · rintro ⟨g', hg'⟩
    have hker : (g'⁻¹ * g, h) ∈
        Subgroup.centralProductDiag shiftCenterSubgroup_le_center
          TauCeti.HeisenbergGroup.zAxis_le_center tfTheta := by
      rw [← CentralProduct.ker_mkHom, MonoidHom.mem_ker]
      have h1 : tfMkHom (g'⁻¹ * g, h) = (tfInl g')⁻¹ * tfMkHom (g, h) := by
        rw [CentralProduct.inl_apply, ← map_inv, ← map_mul, Prod.inv_mk, inv_one,
          Prod.mk_mul_mk, one_mul]
      rw [h1, hg', inv_mul_cancel]
    obtain ⟨z, hz⟩ := Subgroup.mem_centralProductDiag_iff.mp hker
    have hh_eq : ((tfTheta z : TauCeti.HeisenbergGroup ℤ))⁻¹ = h := congrArg Prod.snd hz
    rw [← hh_eq]
    exact inv_mem (tfTheta z).2

/-- `Papers.arxiv_2303_13240.tfWitnessSub1` is a normal subgroup of
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness`. -/
scoped instance tfWitnessSub1_normal : tfWitnessSub1.Normal := by
  rw [← ker_tfWitnessProjXY]
  exact tfWitnessProjXY.normal_ker

/-- `Papers.arxiv_2303_13240.tfWitnessSub2` is contained in
`Papers.arxiv_2303_13240.tfWitnessSub1`. -/
theorem tfWitnessSub2_le_tfWitnessSub1 : tfWitnessSub2 ≤ tfWitnessSub1 := by
  rw [tfWitnessSub2_def, tfWitnessSub1_def]
  rintro _ ⟨u, rfl⟩
  exact ⟨SemidirectProduct.inl u, rfl⟩

/-- Canonical isomorphism
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness ⧸ Papers.arxiv_2303_13240.tfWitnessSub1`
`≃* Multiplicative (ℤ × ℤ)`. -/
def quotientTfWitnessSub1Equiv :
    (TorsionFreeMetabelianWitness ⧸ tfWitnessSub1) ≃* Multiplicative (ℤ × ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq ker_tfWitnessProjXY.symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse tfWitnessProjXY
      (fun v ↦ tfInr ⟨v.toAdd.1, v.toAdd.2, 0⟩) fun v ↦ by
        dsimp only
        rw [CentralProduct.inr_apply, tfWitnessProjXY_mkHom, TauCeti.HeisenbergGroup.projXY_apply]
        rfl)

/-- Inverse evaluation of `Papers.arxiv_2303_13240.quotientTfWitnessSub1Equiv`. -/
@[simp]
theorem quotientTfWitnessSub1Equiv_symm_apply (v : Multiplicative (ℤ × ℤ)) :
    quotientTfWitnessSub1Equiv.symm v =
      QuotientGroup.mk (CentralProduct.inr shiftCenterSubgroup_le_center
        TauCeti.HeisenbergGroup.zAxis_le_center
        (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm)
        ⟨v.toAdd.1, v.toAdd.2, 0⟩) :=
  (rfl)

/-- The quotient
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness ⧸ Papers.arxiv_2303_13240.tfWitnessSub1`
is commutative. -/
theorem isMulCommutative_quotient_tfWitnessSub1 :
    IsMulCommutative (TorsionFreeMetabelianWitness ⧸ tfWitnessSub1) :=
  isMulCommutative_of_mulEquiv quotientTfWitnessSub1Equiv

/-- The quotient
`Papers.arxiv_2303_13240.TorsionFreeMetabelianWitness ⧸ Papers.arxiv_2303_13240.tfWitnessSub1`
is torsion-free. -/
theorem isMulTorsionFree_quotient_tfWitnessSub1 :
    IsMulTorsionFree (TorsionFreeMetabelianWitness ⧸ tfWitnessSub1) :=
  Function.Injective.isMulTorsionFree
    quotientTfWitnessSub1Equiv.toMonoidHom quotientTfWitnessSub1Equiv.injective

private def tfWitnessSub1EquivShift : tfWitnessSub1 ≃* MetabelianShiftGroup :=
  (MonoidHom.ofInjective (CentralProduct.inl_injective
    shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center tfTheta)).symm

private def tfWitnessSub1RightHom : tfWitnessSub1 →* Multiplicative ℤ :=
  SemidirectProduct.rightHom.comp tfWitnessSub1EquivShift.toMonoidHom

private lemma ker_tfWitnessSub1RightHom :
    tfWitnessSub1RightHom.ker = tfWitnessSub2.subgroupOf tfWitnessSub1 := by
  ext x
  rw [MonoidHom.mem_ker, tfWitnessSub1RightHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← MonoidHom.mem_ker, ← SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_range,
    Subgroup.mem_subgroupOf, tfWitnessSub2_def, MonoidHom.mem_range]
  have hx : tfInl (tfWitnessSub1EquivShift x) = x.1 :=
    congrArg Subtype.val (tfWitnessSub1EquivShift.symm_apply_apply x)
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u, by rw [MonoidHom.comp_apply, hu]; exact hx⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, CentralProduct.inl_injective shiftCenterSubgroup_le_center
      TauCeti.HeisenbergGroup.zAxis_le_center tfTheta (by rw [hx]; exact hu)⟩

/-- `Papers.arxiv_2303_13240.tfWitnessSub2.subgroupOf Papers.arxiv_2303_13240.tfWitnessSub1`
is normal in `Papers.arxiv_2303_13240.tfWitnessSub1`. -/
scoped instance tfWitnessSub2_subgroupOf_normal :
    (tfWitnessSub2.subgroupOf tfWitnessSub1).Normal := by
  rw [← ker_tfWitnessSub1RightHom]
  exact tfWitnessSub1RightHom.normal_ker

/-- Canonical isomorphism
`Papers.arxiv_2303_13240.tfWitnessSub1 ⧸ (Papers.arxiv_2303_13240.tfWitnessSub2.subgroupOf`
`Papers.arxiv_2303_13240.tfWitnessSub1) ≃* Multiplicative ℤ`. -/
def quotientTfWitnessSub1Sub2Equiv :
    (tfWitnessSub1 ⧸ tfWitnessSub2.subgroupOf tfWitnessSub1) ≃* Multiplicative ℤ :=
  (QuotientGroup.quotientMulEquivOfEq ker_tfWitnessSub1RightHom.symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse tfWitnessSub1RightHom
      (fun k ↦ tfWitnessSub1EquivShift.symm (SemidirectProduct.inr k)) fun k ↦ by
        simp [tfWitnessSub1RightHom])

/-- Inverse evaluation of `Papers.arxiv_2303_13240.quotientTfWitnessSub1Sub2Equiv`. -/
@[simp]
theorem quotientTfWitnessSub1Sub2Equiv_symm_apply (k : Multiplicative ℤ) :
    quotientTfWitnessSub1Sub2Equiv.symm k =
      QuotientGroup.mk ⟨CentralProduct.inl shiftCenterSubgroup_le_center
        TauCeti.HeisenbergGroup.zAxis_le_center
        (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm)
        (SemidirectProduct.inr k), tfWitnessSub1_def.symm ▸ ⟨SemidirectProduct.inr k, rfl⟩⟩ :=
  (rfl)

/-- The quotient `Papers.arxiv_2303_13240.tfWitnessSub1 ⧸`
`(Papers.arxiv_2303_13240.tfWitnessSub2.subgroupOf Papers.arxiv_2303_13240.tfWitnessSub1)` is
commutative. -/
theorem isMulCommutative_quotient_tfWitnessSub1_sub2 :
    IsMulCommutative (tfWitnessSub1 ⧸ tfWitnessSub2.subgroupOf tfWitnessSub1) :=
  isMulCommutative_of_mulEquiv quotientTfWitnessSub1Sub2Equiv

/-- The quotient `Papers.arxiv_2303_13240.tfWitnessSub1 ⧸`
`(Papers.arxiv_2303_13240.tfWitnessSub2.subgroupOf Papers.arxiv_2303_13240.tfWitnessSub1)` is
torsion-free. -/
theorem isMulTorsionFree_quotient_tfWitnessSub1_sub2 :
    IsMulTorsionFree (tfWitnessSub1 ⧸ tfWitnessSub2.subgroupOf tfWitnessSub1) :=
  Function.Injective.isMulTorsionFree
    quotientTfWitnessSub1Sub2Equiv.toMonoidHom quotientTfWitnessSub1Sub2Equiv.injective

/-- Canonical isomorphism
`Papers.arxiv_2303_13240.tfWitnessSub2 ≃* Multiplicative (AddMonoidAlgebra ℤ (ZMod 6))`. -/
def tfWitnessSub2Equiv :
    tfWitnessSub2 ≃* Multiplicative (AddMonoidAlgebra ℤ (ZMod 6)) :=
  (MonoidHom.ofInjective (f := tfInl.comp SemidirectProduct.inl)
    ((CentralProduct.inl_injective shiftCenterSubgroup_le_center
      TauCeti.HeisenbergGroup.zAxis_le_center tfTheta).comp
      SemidirectProduct.inl_injective)).symm

/-- Inverse evaluation of `Papers.arxiv_2303_13240.tfWitnessSub2Equiv`. -/
@[simp]
theorem tfWitnessSub2Equiv_symm_apply (u : Multiplicative (AddMonoidAlgebra ℤ (ZMod 6))) :
    (tfWitnessSub2Equiv.symm u : TorsionFreeMetabelianWitness) =
      CentralProduct.inl shiftCenterSubgroup_le_center TauCeti.HeisenbergGroup.zAxis_le_center
        (shiftCenterEquivInt.trans heisenbergIntZAxisEquivInt.symm) (SemidirectProduct.inl u) :=
  (rfl)

/-- `Papers.arxiv_2303_13240.tfWitnessSub2` is commutative. -/
theorem isMulCommutative_tfWitnessSub2 : IsMulCommutative tfWitnessSub2 :=
  isMulCommutative_of_mulEquiv tfWitnessSub2Equiv

/-- `Papers.arxiv_2303_13240.tfWitnessSub2` is torsion-free. -/
theorem isMulTorsionFree_tfWitnessSub2 : IsMulTorsionFree tfWitnessSub2 :=
  have : IsMulTorsionFree (Multiplicative (AddMonoidAlgebra ℤ (ZMod 6))) :=
    isMulTorsionFree_multiplicative_addMonoidAlgebra
  Function.Injective.isMulTorsionFree tfWitnessSub2Equiv.toMonoidHom tfWitnessSub2Equiv.injective

end TorsionFreeMetabelianWitness

end Papers.arxiv_2303_13240
