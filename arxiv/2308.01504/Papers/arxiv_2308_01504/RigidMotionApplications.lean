module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Boqing Xue, "New-type
   Quasirandom Groups and Applications", arXiv:2308.01504, https://arxiv.org/abs/2308.01504,
   DOI: https://doi.org/10.1007/s00041-024-10118-7. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01504.PlanarRigidMotion
public import Papers.arxiv_2308_01504.SemidirectMixing

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Bruhat

/-!
# Applications to Planar Rigid Motions and Affine Special Linear Groups

This module formalizes the applications to $G_0 = F^2 \rtimes \mathrm{SO}_2(F)$ and
$G_1 = F^2 \rtimes \mathrm{SL}_2(F)$ in Sections 1.2 and 5 of `arXiv:2308.01504` for finite
fields `F` of odd characteristic (`ringChar F ≠ 2`) under standard Lean axioms:

1. **Mixing and product growth on $G_0$ (`thm_mixing_G0`, `thm_lowXY_G0`)**:
   `rigidMotion_mixing` and `rigidMotion_product_growth`.
2. **Analogs on $G_1 = F^2 \rtimes \mathrm{SL}_2(F)$ (Remark after `ex1`)**:
   `card_sl2`, `sl2Affine_mixing`, and `sl2Affine_product_growth`.
3. **Sharpness subgroup `Example \ref{ex1}`**:
   `exSubgroup`, `exFinset`, cardinality, triple/energy evaluations, and matching the growth
   bound up to the constant `1 / 2`.
4. **Fourier-bias product growth (`thm_bias`) and `Example \ref{ex2}`**:
   cyclic orthogonality `sum_typeIRep_norm_pow_four`, convolution $L^2$ bound
   `l2NormSq_normConv_rigidMotion_le`, `rigidMotion_product_growth_of_fourierBias`, the `M = 0`
   case `rigidMotion_product_growth_of_fourierBias_zero`, the `Γ₀ = ∅` case
   `rigidMotion_product_growth_of_fourierBias_all`, and exact Fourier evaluation on `exFinset`.

## Main declarations

* `Papers.arxiv_2308_01504.rigidMotion_mixing`,
  `Papers.arxiv_2308_01504.rigidMotion_product_growth`:
  mixing and product growth on `RigidMotionGroup F`.
* `Papers.arxiv_2308_01504.card_sl2`, `Papers.arxiv_2308_01504.sl2Affine_mixing`,
  `Papers.arxiv_2308_01504.sl2Affine_product_growth`:
  cardinality of `SL(2, F)` and mixing / growth on `F² ⋊ SL₂(F)`.
* `Papers.arxiv_2308_01504.exSubgroup`, `Papers.arxiv_2308_01504.exFinset`:
  sharpness subgroup of `RigidMotionGroup F` and its triple, energy, and growth computations.
* `Papers.arxiv_2308_01504.sum_typeIRep_norm_pow_four`,
  `Papers.arxiv_2308_01504.rigidMotion_product_growth_of_fourierBias`,
  `Papers.arxiv_2308_01504.rigidMotion_product_growth_of_fourierBias_zero`,
  `Papers.arxiv_2308_01504.rigidMotion_product_growth_of_fourierBias_all`,
  `Papers.arxiv_2308_01504.ex2_fourier_eval`:
  Fourier-bias product growth theorem and its sharpness example.

## Source correspondence

* Section 1.2 (`main.tex`, lines 405–475): `rigidMotion_mixing`,
  `rigidMotion_product_growth`, `exSubgroup` / `exFinset`, `sl2Affine_mixing`,
  `sl2Affine_product_growth`,
  `rigidMotion_product_growth_of_fourierBias`.
* Section 5 (`main.tex`, lines 788–826): `sum_typeIRep_norm_pow_four`,
  `l2NormSq_normConv_rigidMotion_le`, `ex2_fourier_eval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01504

open scoped Finset MatrixGroups Pointwise Papers.arxiv_2308_01504

/-! ### Private counting and cardinality helpers -/

section Helpers

private lemma card_pair_triples_eq {N H : Type*} [Group N] [Group H] [DecidableEq N] [DecidableEq H]
    {φ : H →* MulAut N} (X Y Z : Finset (N ⋊[φ] H)) :
    #((Z ×ˢ Fintype.piFinset ![X, Y]).filter fun p ↦ orderedProd p.2 = p.1) =
      #((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1 * p.2.2 = p.1) := by
  refine Finset.card_bij (fun p _ ↦ (p.1, (p.2 0, p.2 1)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hp ⊢
    refine ⟨⟨hp.1.1, hp.1.2⟩, ?_⟩
    rw [← hp.2, orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one]; rfl
  · exact Prod.ext (congrArg (·.1) h) (funext fun i ↦ by
      fin_cases i <;> [exact congrArg (·.2.1) h; exact congrArg (·.2.2) h])
  · simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(q.1, ![q.2.1, q.2.2]), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨hq.1.1, hq.1.2⟩, by rw [orderedProd_pair, hq.2]⟩

private lemma card_pair_rightTriples_eq {N H : Type*} [Group N] [Group H] [DecidableEq H]
    {φ : H →* MulAut N} (X Y Z : Finset (N ⋊[φ] H)) :
    #((Z ×ˢ Fintype.piFinset ![X, Y]).filter fun p ↦
        orderedProd (fun i ↦ (p.2 i).right) = p.1.right) =
      #((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1.right * p.2.2.right = p.1.right) := by
  classical
  refine Finset.card_bij (fun p _ ↦ (p.1, (p.2 0, p.2 1)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hp ⊢
    refine ⟨⟨hp.1.1, hp.1.2⟩, ?_⟩
    rw [← hp.2, orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one]; rfl
  · exact Prod.ext (congrArg (·.1) h) (funext fun i ↦ by
      fin_cases i <;> [exact congrArg (·.2.1) h; exact congrArg (·.2.2) h])
  · simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(q.1, ![q.2.1, q.2.2]), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨hq.1.1, hq.1.2⟩, ?_⟩
    rw [orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one]
    exact hq.2

private lemma card_piFinset_pair_rightEnergy {N H : Type*} [Group N] [Group H] [DecidableEq H]
    {φ : H →* MulAut N} (X Y : Finset (N ⋊[φ] H)) :
    #((Fintype.piFinset ![X, Y] ×ˢ Fintype.piFinset ![X, Y]).filter fun p ↦
        orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right)) =
      rightMulEnergy X Y := by
  classical
  rw [rightMulEnergy_def]
  refine Finset.card_bij (fun p _ ↦ ((p.1 0, p.2 0), (p.1 1, p.2 1)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hp ⊢
    refine ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, ⟨hp.1.1.2, hp.1.2.2⟩⟩, ?_⟩
    have h1 := hp.2
    rw [orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one,
      orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one] at h1
    exact h1
  · exact Prod.ext
      (funext fun i ↦ by fin_cases i <;> [exact congrArg (·.1.1) h; exact congrArg (·.2.1) h])
      (funext fun i ↦ by fin_cases i <;> [exact congrArg (·.1.2) h; exact congrArg (·.2.2) h])
  · simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(![q.1.1, q.2.1], ![q.1.2, q.2.2]), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, ?_⟩
    rw [orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one,
      orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one]
    exact hq.2

private lemma card_multiplicative_fin_two (F : Type*) [Fintype F] :
    Fintype.card (Multiplicative (Fin 2 → F)) = Fintype.card F ^ 2 := by
  rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, Fintype.card_fin]

private lemma card_rigidMotion_eq {F : Type*} [Field F] [Fintype F]
    [Fintype (RigidMotionGroup F)] (hF : ringChar F ≠ 2) :
    Fintype.card (RigidMotionGroup F) = Fintype.card F ^ 2 * so2Order F := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_rigidMotion hF

end Helpers

/-! ### 1. Mixing and Product Growth on `G₀ = F² ⋊ SO₂(F)` -/

section RigidMotionMixingGrowth

/-- **Theorem `\ref{thm_mixing_G0}`**: mixing for triples in the planar rigid-motion group
`G₀ = F² ⋊ SO₂(F)`. -/
theorem rigidMotion_mixing {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (X Y Z : Finset (RigidMotionGroup F)) :
    |(#((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1 * p.2.2 = p.1) : ℝ) -
        (#((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1.right * p.2.2.right = p.1.right) : ℝ) /
          (Fintype.card F : ℝ) ^ 2| ≤
      (Fintype.card F : ℝ) * Real.sqrt ((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) := by
  classical
  have hmix := semidirect_mixing (rigidMotion_isQuasirandomOn hF) (k := 2) (by omega) Z ![X, Y]
  rw [card_pair_triples_eq, card_pair_rightTriples_eq, card_multiplicative_fin_two,
    card_rigidMotion_eq hF] at hmix
  have hQne : (so2Order F : ℝ) ≠ 0 := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : so2Order F ≠ 0)
  have hrad : ((Fintype.card F ^ 2 * so2Order F : ℕ) : ℝ) ^ (2 - 1) * (#Z : ℝ) *
      (∏ i : Fin 2, (#(![X, Y] i) : ℝ)) / (so2Order F : ℝ) ^ (2 - 1) =
      (Fintype.card F : ℝ) ^ 2 * ((#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub,
      pow_one, Nat.cast_mul, Nat.cast_pow]
    field_simp [hQne]
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)] at hmix
  simpa only [Nat.cast_pow] using hmix

/-- **Theorem `\ref{thm_lowXY_G0}`**: product growth in the planar rigid-motion group
`G₀ = F² ⋊ SO₂(F)`. -/
theorem rigidMotion_product_growth {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (X Y : Finset (RigidMotionGroup F)) :
    (#(X * Y) : ℝ) ≥ (1 / 2 : ℝ) * min
      ((Fintype.card F : ℝ) ^ 2 * (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (rightMulEnergy X Y : ℝ))
      ((#X : ℝ) * (#Y : ℝ) / (Fintype.card F : ℝ) ^ 2) := by
  classical
  have hgr := semidirect_product_growth (rigidMotion_isQuasirandomOn hF) (k := 2) (by omega) ![X, Y]
  rw [prodFinset_pair, card_piFinset_pair_rightEnergy, card_multiplicative_fin_two,
    card_rigidMotion_eq hF] at hgr
  have hQne : (so2Order F : ℝ) ≠ 0 := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : so2Order F ≠ 0)
  have hqne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (Fintype.card F ^ 2 : ℝ) / (rightMulEnergy X Y : ℝ) *
      (∏ i : Fin 2, (#(![X, Y] i) : ℝ) ^ 2) =
      (Fintype.card F : ℝ) ^ 2 * (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (rightMulEnergy X Y : ℝ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h2 : (so2Order F : ℝ) ^ (2 - 1) / ((Fintype.card F ^ 2 * so2Order F : ℕ) : ℝ) ^ (2 - 1) *
      (∏ i : Fin 2, (#(![X, Y] i) : ℝ)) =
      (#X : ℝ) * (#Y : ℝ) / (Fintype.card F : ℝ) ^ 2 := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub,
      pow_one, Nat.cast_mul, Nat.cast_pow]
    field_simp [hQne, hqne]
  rw [h2] at hgr
  rw [Nat.cast_pow] at hgr
  rw [h1] at hgr
  exact hgr

end RigidMotionMixingGrowth

/-! ### 2. Analogs for `G₁ = F² ⋊ SL₂(F)` -/

section SL2AffineApplications

/-- The cardinality of `SL(2, F)` over a finite field `F` is `|F| * (|F|^2 - 1)`. -/
theorem natCard_sl2 (F : Type*) [Field F] [Fintype F] :
    Nat.card SL(2, F) = Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  classical
  let _ : Fintype SL(2, F) := Fintype.ofFinite SL(2, F)
  let _ : Fintype (TauCeti.SL2Borel F) := Fintype.ofEquiv _ TauCeti.SL2Borel.equivProd.symm
  have hB_card : Fintype.card (TauCeti.SL2Borel F) = (Fintype.card F - 1) * Fintype.card F := by
    rw [Fintype.card_congr TauCeti.SL2Borel.equivProd, Fintype.card_prod, Fintype.card_units]
  have hpart : Fintype.card SL(2, F) = Fintype.card {g : SL(2, F) // g ∈ TauCeti.SL2Borel F} +
      Fintype.card {g : SL(2, F) // g ∉ TauCeti.SL2Borel F} := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (· ∈ TauCeti.SL2Borel F)).symm
  have hB1 : Fintype.card {g : SL(2, F) // g ∈ TauCeti.SL2Borel F} =
      Fintype.card (TauCeti.SL2Borel F) :=
    Fintype.card_congr
      { toFun := fun g ↦ ⟨g.1, g.2⟩
        invFun := fun g ↦ ⟨g.1, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let f : F × TauCeti.SL2Borel F → {g : SL(2, F) // g ∉ TauCeti.SL2Borel F} := fun p ↦
    ⟨TauCeti.SL2Borel.bruhat p.1 p.2, fun hmem ↦ by
      rw [TauCeti.SL2Borel.mem_iff, TauCeti.SL2Borel.bruhat_apply_one_zero] at hmem
      exact (TauCeti.SL2Borel.diag p.2).ne_zero hmem⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p₁ p₂ h ↦ TauCeti.SL2Borel.bruhat_injective (congrArg Subtype.val h), fun g ↦ ?_⟩
    have hg0 : g.1 1 0 ≠ 0 := fun h0 ↦ g.2 (TauCeti.SL2Borel.mem_iff.mpr h0)
    obtain ⟨p, hp⟩ := (TauCeti.SL2Borel.exists_bruhat_iff g.1).mpr (isUnit_iff_ne_zero.mpr hg0)
    exact ⟨p, Subtype.ext hp⟩
  have hB2 : Fintype.card {g : SL(2, F) // g ∉ TauCeti.SL2Borel F} =
      Fintype.card F * Fintype.card (TauCeti.SL2Borel F) := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_of_bijective hf_bij).symm
  rw [Nat.card_eq_fintype_card, hpart, hB1, hB2, hB_card]
  have h1le : 1 ≤ Fintype.card F := Fintype.card_pos
  have h1sq : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 (Fintype.card F) h1le
  zify [h1le, h1sq]
  ring

/-- `Fintype.card` version of `natCard_sl2`. -/
theorem card_sl2 (F : Type*) [Field F] [Fintype F] [Fintype SL(2, F)] :
    Fintype.card SL(2, F) = Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  rw [Fintype.card_eq_nat_card]
  exact natCard_sl2 F

/-- Mixing for triples in `G₁ = F² ⋊ SL₂(F)` (`Remark` after `Example \ref{ex1}`). -/
theorem sl2Affine_mixing {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2)
    (X Y Z : Finset (Multiplicative (Fin 2 → F) ⋊[sl2Action F] SL(2, F))) :
    |(#((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1 * p.2.2 = p.1) : ℝ) -
        (#((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1.right * p.2.2.right = p.1.right) : ℝ) /
          (Fintype.card F : ℝ) ^ 2| ≤
      Real.sqrt ((Fintype.card SL(2, F) : ℝ) * (Fintype.card F : ℝ) ^ 2 / (so2Order F : ℝ) *
        (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) := by
  classical
  have hmix := semidirect_mixing (sl2Affine_isQuasirandomOn hF) (k := 2) (by omega) Z ![X, Y]
  rw [card_pair_triples_eq, card_pair_rightTriples_eq, card_multiplicative_fin_two,
    fintype_card_semidirectProduct, card_multiplicative_fin_two] at hmix
  have hrad : ((Fintype.card F ^ 2 * Fintype.card SL(2, F) : ℕ) : ℝ) ^ (2 - 1) * (#Z : ℝ) *
      (∏ i : Fin 2, (#(![X, Y] i) : ℝ)) / (so2Order F : ℝ) ^ (2 - 1) =
      (Fintype.card SL(2, F) : ℝ) * (Fintype.card F : ℝ) ^ 2 / (so2Order F : ℝ) *
        (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub,
      pow_one, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hrad] at hmix
  simpa only [Nat.cast_pow] using hmix

/-- Simplified `q³ (q + ε_q)` form of `sl2Affine_mixing`. -/
theorem sl2Affine_mixing_simplified {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2)
    (X Y Z : Finset (Multiplicative (Fin 2 → F) ⋊[sl2Action F] SL(2, F))) :
    |(#((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1 * p.2.2 = p.1) : ℝ) -
        (#((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1.right * p.2.2.right = p.1.right) : ℝ) /
          (Fintype.card F : ℝ) ^ 2| ≤
      Real.sqrt ((Fintype.card F : ℝ) ^ 3 * (so2DualOrder F : ℝ) *
        (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)) := by
  have h := sl2Affine_mixing hF X Y Z
  have hQne : (so2Order F : ℝ) ≠ 0 := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : so2Order F ≠ 0)
  have hsl : (Fintype.card SL(2, F) : ℝ) =
      (Fintype.card F : ℝ) * ((so2Order F : ℝ) * (so2DualOrder F : ℝ)) := by
    rw [card_sl2, ← so2Order_mul_so2DualOrder hF]
    push_cast
    ring
  rw [hsl] at h
  have hEq : (Fintype.card F : ℝ) * ((so2Order F : ℝ) * (so2DualOrder F : ℝ)) *
      (Fintype.card F : ℝ) ^ 2 / (so2Order F : ℝ) * (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) =
      (Fintype.card F : ℝ) ^ 3 * (so2DualOrder F : ℝ) * (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) := by
    field_simp [hQne]
  rwa [hEq] at h

/-- Product growth in `G₁ = F² ⋊ SL₂(F)` (`Remark` after `Example \ref{ex1}`). -/
theorem sl2Affine_product_growth {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2)
    (X Y : Finset (Multiplicative (Fin 2 → F) ⋊[sl2Action F] SL(2, F))) :
    (#(X * Y) : ℝ) ≥ (1 / 2 : ℝ) * min
      ((Fintype.card F : ℝ) ^ 2 * (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (rightMulEnergy X Y : ℝ))
      ((so2Order F : ℝ) / ((Fintype.card F : ℝ) ^ 2 * (Fintype.card SL(2, F) : ℝ)) *
        (#X : ℝ) * (#Y : ℝ)) := by
  classical
  have hgr := semidirect_product_growth (sl2Affine_isQuasirandomOn hF) (k := 2) (by omega) ![X, Y]
  rw [prodFinset_pair, card_piFinset_pair_rightEnergy, card_multiplicative_fin_two,
    fintype_card_semidirectProduct, card_multiplicative_fin_two] at hgr
  have h1 : (Fintype.card F ^ 2 : ℝ) / (rightMulEnergy X Y : ℝ) *
      (∏ i : Fin 2, (#(![X, Y] i) : ℝ) ^ 2) =
      (Fintype.card F : ℝ) ^ 2 * (#X : ℝ) ^ 2 * (#Y : ℝ) ^ 2 / (rightMulEnergy X Y : ℝ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h2 : (so2Order F : ℝ) ^ (2 - 1) /
      ((Fintype.card F ^ 2 * Fintype.card SL(2, F) : ℕ) : ℝ) ^ (2 - 1) *
      (∏ i : Fin 2, (#(![X, Y] i) : ℝ)) =
      (so2Order F : ℝ) / ((Fintype.card F : ℝ) ^ 2 * (Fintype.card SL(2, F) : ℝ)) *
        (#X : ℝ) * (#Y : ℝ) := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub,
      pow_one, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [h2] at hgr
  rw [Nat.cast_pow] at hgr
  rw [h1] at hgr
  exact hgr

end SL2AffineApplications

/-! ### 3. Sharpness Subgroup `Example \ref{ex1}` -/

section SharpnessExample1

/-- Subgroup `X = {(z, (γ^k)^j) : z ∈ F², j ∈ ℤ}` of `RigidMotionGroup F` (`Example \ref{ex1}`).
-/
def exSubgroup (F : Type*) [CommRing F]
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F) (k : ℕ) :
    Subgroup (RigidMotionGroup F) where
  carrier := {g | g.right ∈ Subgroup.zpowers (γ ^ k)}
  mul_mem' {g₁ g₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, SemidirectProduct.mul_right]
    exact Subgroup.mul_mem _ h₁ h₂
  one_mem' := by
    rw [Set.mem_ofPred_eq, SemidirectProduct.one_right]
    exact Subgroup.one_mem _
  inv_mem' {g} hg := by
    rw [Set.mem_ofPred_eq, SemidirectProduct.inv_right]
    exact Subgroup.inv_mem _ hg

/-- Definitional characterization of `exSubgroup`. -/
theorem exSubgroup_def (F : Type*) [CommRing F]
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F) (k : ℕ) (g : RigidMotionGroup F) :
    g ∈ exSubgroup F γ k ↔ g.right ∈ Subgroup.zpowers (γ ^ k) :=
  Iff.rfl

/-- Membership characterization of `exSubgroup`. -/
@[simp, grind =]
theorem mem_exSubgroup_iff {F : Type*} [CommRing F]
    {γ : Matrix.specialOrthogonalGroup (Fin 2) F} {k : ℕ} {g : RigidMotionGroup F} :
    g ∈ exSubgroup F γ k ↔ g.right ∈ Subgroup.zpowers (γ ^ k) :=
  Iff.rfl

/-- Finite subset of `RigidMotionGroup F` underlying `exSubgroup F γ k`. -/
noncomputable def exFinset (F : Type*) [Field F] [Fintype F]
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F) (k : ℕ) :
    Finset (RigidMotionGroup F) :=
  let _ := Classical.propDecidable
  Finset.univ.filter (· ∈ exSubgroup F γ k)

/-- Membership characterization of `exFinset`. -/
@[simp, grind =]
theorem mem_exFinset {F : Type*} [Field F] [Fintype F]
    {γ : Matrix.specialOrthogonalGroup (Fin 2) F} {k : ℕ} {g : RigidMotionGroup F} :
    g ∈ exFinset F γ k ↔ g.right ∈ Subgroup.zpowers (γ ^ k) := by
  classical
  change g ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ exSubgroup F γ k)) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_exSubgroup_iff]

/-- Coercion of `exFinset` to `Set (RigidMotionGroup F)` equals `exSubgroup`. -/
theorem coe_exFinset (F : Type*) [Field F] [Fintype F]
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F) (k : ℕ) :
    (exFinset F γ k : Set (RigidMotionGroup F)) = exSubgroup F γ k := by
  ext g
  simp [SetLike.mem_coe]

/-- `exFinset` is closed under multiplication: `X * X = X` (`Example \ref{ex1}`). -/
theorem exFinset_mul_self (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F) (k : ℕ) :
    exFinset F γ k * exFinset F γ k = exFinset F γ k := by
  ext g
  rw [Finset.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact mem_exFinset.mpr ((exSubgroup F γ k).mul_mem (mem_exFinset.mp ha) (mem_exFinset.mp hb))
  · intro hg
    refine ⟨g, hg, 1, mem_exFinset.mpr ((exSubgroup F γ k).one_mem), mul_one g⟩

private lemma orderOf_so2_generator {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {γ : Matrix.specialOrthogonalGroup (Fin 2) F}
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) :
    orderOf γ = so2Order F := by
  rw [orderOf_eq_card_of_forall_mem_zpowers fun h ↦
    let ⟨j, _, hj⟩ := hγ h
    ⟨(j : ℤ), by simpa using hj⟩, natCard_so2 hF]

private lemma orderOf_so2_pow {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {γ : Matrix.specialOrthogonalGroup (Fin 2) F}
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) {k l : ℕ} (hkl : k * l = so2Order F) :
    orderOf (γ ^ k) = l := by
  have hk_pos : 0 < k := by
    have := four_le_so2Order hF
    rcases k with _ | k <;> [omega; omega]
  rw [orderOf_pow, orderOf_so2_generator hF hγ, ← hkl, Nat.gcd_comm,
    Nat.gcd_eq_left (Nat.dvd_mul_right k l), Nat.mul_div_cancel_left l hk_pos]

private noncomputable def zpowersEquivFin {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {γ : Matrix.specialOrthogonalGroup (Fin 2) F}
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) {k l : ℕ} (hkl : k * l = so2Order F) :
    Fin l ≃ Subgroup.zpowers (γ ^ k) := by
  have hl_pos : 0 < l := by
    have := four_le_so2Order hF
    rcases l with _ | l <;> [omega; omega]
  have hord : orderOf (γ ^ k) = l := orderOf_so2_pow hF hγ hkl
  refine Equiv.ofBijective (fun j : Fin l ↦ ⟨(γ ^ k) ^ (j : ℕ), ⟨(j : ℤ), by simp⟩⟩) ⟨?_, ?_⟩
  · intro j₁ j₂ hEq
    have hpow : (γ ^ k) ^ (j₁ : ℕ) = (γ ^ k) ^ (j₂ : ℕ) := congrArg Subtype.val hEq
    have hmod := pow_inj_mod.mp hpow
    rw [hord, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod
    exact Fin.ext hmod
  · rintro ⟨h, m, rfl⟩
    let jNat : ℕ := (m % (l : ℤ)).toNat
    have hj_lt : jNat < l := by
      have := Int.emod_lt_of_pos m (by exact_mod_cast hl_pos : (0 : ℤ) < l)
      have := Int.emod_nonneg m (by exact_mod_cast hl_pos.ne' : (l : ℤ) ≠ 0)
      omega
    refine ⟨⟨jNat, hj_lt⟩, Subtype.ext ?_⟩
    have hj_coe : (jNat : ℤ) = m % (l : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg m (by exact_mod_cast hl_pos.ne'))
    have hm_mod : (γ ^ k) ^ m = (γ ^ k) ^ (jNat : ℤ) := by
      rw [← zpow_mod_orderOf, hord, ← hj_coe]
    simpa using hm_mod.symm

/-- Cardinality of `exFinset`: `|X| = l * q²` (`Example \ref{ex1}`). -/
theorem card_exFinset {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {γ : Matrix.specialOrthogonalGroup (Fin 2) F}
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) {k l : ℕ} (hkl : k * l = so2Order F) :
    #(exFinset F γ k) = l * Fintype.card F ^ 2 := by
  classical
  let _ : Fintype (Subgroup.zpowers (γ ^ k)) := Fintype.ofFinite _
  let e : (exFinset F γ k : Set (RigidMotionGroup F)) ≃
      (Fin 2 → F) × Subgroup.zpowers (γ ^ k) :=
    { toFun := fun g ↦ (g.1.left.toAdd, ⟨g.1.right, mem_exFinset.mp g.2⟩)
      invFun := fun p ↦ ⟨⟨Multiplicative.ofAdd p.1, p.2.1⟩, mem_exFinset.mpr p.2.2⟩
      left_inv := fun g ↦ Subtype.ext (SemidirectProduct.ext (ofAdd_toAdd g.1.left) rfl)
      right_inv := fun _ ↦ rfl }
  have h1 : #(exFinset F γ k) = Fintype.card ((Fin 2 → F) × Subgroup.zpowers (γ ^ k)) := by
    rw [← Fintype.card_coe (exFinset F γ k)]
    exact Fintype.card_congr e
  rw [h1, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← Fintype.card_congr (zpowersEquivFin hF hγ hkl), Fintype.card_fin, mul_comm]

/-- Triple count in `exFinset`: `#{(x, y, z) ∈ X³ : x * y = z} = (l * q²)²` (`Example \ref{ex1}`).
-/
theorem card_exFinset_triples {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {γ : Matrix.specialOrthogonalGroup (Fin 2) F}
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) {k l : ℕ} (hkl : k * l = so2Order F) :
    #((exFinset F γ k ×ˢ (exFinset F γ k ×ˢ exFinset F γ k)).filter
        fun p ↦ p.2.1 * p.2.2 = p.1) = (l * Fintype.card F ^ 2) ^ 2 := by
  classical
  let X := exFinset F γ k
  have hbij : #((X ×ˢ (X ×ˢ X)).filter fun p ↦ p.2.1 * p.2.2 = p.1) = #(X ×ˢ X) := by
    refine Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.symm.trans (congrArg (fun u ↦ u.1 * u.2) h |>.trans h2)) h
    · refine ⟨(q.1 * q.2, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hq⟩, rfl⟩, rfl⟩
      exact mem_exFinset.mpr ((exSubgroup F γ k).mul_mem
        (mem_exFinset.mp (Finset.mem_product.mp hq).1)
        (mem_exFinset.mp (Finset.mem_product.mp hq).2))
  rw [hbij, Finset.card_product, ← sq, card_exFinset hF hγ hkl]

/-- Right-projection triple count in `exFinset`:
`#{(x, y, z) ∈ X³ : x.right * y.right = z.right} = |X|² * q²` (`Example \ref{ex1}`). -/
theorem card_exFinset_rightTriples {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F) (k : ℕ) :
    #((exFinset F γ k ×ˢ (exFinset F γ k ×ˢ exFinset F γ k)).filter
        fun p ↦ p.2.1.right * p.2.2.right = p.1.right) =
      (#(exFinset F γ k)) ^ 2 * Fintype.card F ^ 2 := by
  classical
  let X := exFinset F γ k
  have hbij : #((X ×ˢ (X ×ˢ X)).filter fun p ↦ p.2.1.right * p.2.2.right = p.1.right) =
      #((X ×ˢ X) ×ˢ (Finset.univ : Finset (Fin 2 → F))) := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1.left.toAdd))
      (fun p hp ↦ Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2, Finset.mem_univ _⟩)
      (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
    · have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      refine Prod.ext (SemidirectProduct.ext (Multiplicative.toAdd.injective (congrArg Prod.snd h))
        ?_) (congrArg Prod.fst h)
      exact h1.symm.trans
        ((congrArg (fun u ↦ u.1.right * u.2.right) (congrArg Prod.fst h)).trans h2)
    · have hq1 := (Finset.mem_product.mp hq).1
      have hqX := Finset.mem_product.mp hq1
      refine ⟨(⟨Multiplicative.ofAdd q.2, q.1.1.right * q.1.2.right⟩, q.1), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, hq1⟩, rfl⟩
        exact mem_exFinset.mpr (Subgroup.mul_mem _ (mem_exFinset.mp hqX.1) (mem_exFinset.mp hqX.2))
      · rfl
  rw [hbij, Finset.card_product, Finset.card_product, ← sq, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]

/-- Right-projection energy of `exFinset`: `rightMulEnergy X X = |X|³ * q²` (`Example \ref{ex1}`).
-/
theorem rightMulEnergy_exFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F) (k : ℕ) :
    rightMulEnergy (exFinset F γ k) (exFinset F γ k) =
      (#(exFinset F γ k)) ^ 3 * Fintype.card F ^ 2 := by
  classical
  let X := exFinset F γ k
  rw [rightMulEnergy_def]
  have hbij : #(((X ×ˢ X) ×ˢ (X ×ˢ X)).filter
        fun p ↦ p.1.1.right * p.2.1.right = p.1.2.right * p.2.2.right) =
      #(((X ×ˢ X) ×ˢ X) ×ˢ (Finset.univ : Finset (Fin 2 → F))) := by
    refine Finset.card_bij (fun p _ ↦ (((p.1.1, p.1.2), p.2.1), p.2.2.left.toAdd))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_)
    · have hp1 := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hp11 := Finset.mem_product.mp hp1.1
      have hp12 := Finset.mem_product.mp hp1.2
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hp11.1, hp11.2⟩, hp12.1⟩, Finset.mem_univ _⟩
    · have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hx1 : p₁.1.1 = p₂.1.1 := congrArg (·.1.1.1) h
      have hx2 : p₁.1.2 = p₂.1.2 := congrArg (·.1.1.2) h
      have hy1 : p₁.2.1 = p₂.2.1 := congrArg (·.1.2) h
      have hy2r : p₁.2.2.right = p₂.2.2.right := by
        rw [hx1, hx2, hy1] at h1
        exact mul_left_cancel (h1.symm.trans h2)
      have hy2 : p₁.2.2 = p₂.2.2 :=
        SemidirectProduct.ext (Multiplicative.toAdd.injective (congrArg Prod.snd h)) hy2r
      exact Prod.ext (Prod.ext hx1 hx2) (Prod.ext hy1 hy2)
    · have hq1 := Finset.mem_product.mp (Finset.mem_product.mp hq).1
      have hq11 := Finset.mem_product.mp hq1.1
      let y₂ : RigidMotionGroup F :=
        ⟨Multiplicative.ofAdd q.2, q.1.1.2.right⁻¹ * (q.1.1.1.right * q.1.2.right)⟩
      refine ⟨((q.1.1.1, q.1.1.2), (q.1.2, y₂)), ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq1.1,
        Finset.mem_product.mpr ⟨hq1.2, ?_⟩⟩, ?_⟩
      · exact mem_exFinset.mpr (Subgroup.mul_mem _ (Subgroup.inv_mem _ (mem_exFinset.mp hq11.2))
          (Subgroup.mul_mem _ (mem_exFinset.mp hq11.1) (mem_exFinset.mp hq1.2)))
      · simp [y₂]
  rw [hbij, Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]
  ring

/-- The product-growth lower bound of `rigidMotion_product_growth` applied to `exFinset` evaluates
to `(1 / 2) * |exFinset|` (`Example \ref{ex1}`). -/
theorem ex1_growth_rhs_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {γ : Matrix.specialOrthogonalGroup (Fin 2) F}
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) {k l : ℕ} (hkl : k * l = so2Order F) :
    (1 / 2 : ℝ) * min
      ((Fintype.card F : ℝ) ^ 2 * (#(exFinset F γ k) : ℝ) ^ 2 * (#(exFinset F γ k) : ℝ) ^ 2 /
        (rightMulEnergy (exFinset F γ k) (exFinset F γ k) : ℝ))
      ((#(exFinset F γ k) : ℝ) * (#(exFinset F γ k) : ℝ) / (Fintype.card F : ℝ) ^ 2) =
      (1 / 2 : ℝ) * ((l : ℝ) * (Fintype.card F : ℝ) ^ 2) := by
  have hl_pos : 1 ≤ l := by
    have := four_le_so2Order hF
    rcases l with _ | l <;> [omega; omega]
  have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hX_card : (#(exFinset F γ k) : ℝ) = (l : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
    exact_mod_cast card_exFinset hF hγ hkl
  have hX_pos : (0 : ℝ) < (#(exFinset F γ k) : ℝ) := by
    rw [hX_card]
    positivity
  rw [rightMulEnergy_exFinset]
  push_cast
  have h1 : (Fintype.card F : ℝ) ^ 2 * (#(exFinset F γ k) : ℝ) ^ 2 *
      (#(exFinset F γ k) : ℝ) ^ 2 /
      ((#(exFinset F γ k) : ℝ) ^ 3 * (Fintype.card F : ℝ) ^ 2) =
      (#(exFinset F γ k) : ℝ) := by
    field_simp [hq_pos.ne', hX_pos.ne']
  have h2 : (#(exFinset F γ k) : ℝ) * (#(exFinset F γ k) : ℝ) / (Fintype.card F : ℝ) ^ 2 =
      (l : ℝ) * (#(exFinset F γ k) : ℝ) := by
    rw [hX_card]
    field_simp [hq_pos.ne']
  rw [h1, h2, min_eq_left (le_mul_of_one_le_left hX_pos.le hl_r), hX_card]

end SharpnessExample1

/-! ### 4. Fourier-Bias Product Growth (`thm_bias`) and `Example \ref{ex2}` -/

section FourierBiasGrowth

private lemma sum_fin_exp_eq {Q j : ℕ} (hQ : 0 < Q) (hj : j < Q) :
    ∑ r : Fin Q, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (Q : ℂ)) =
      if j = 0 then (Q : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (Q : ℂ))
  have hsum : ∑ r : Fin Q, Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (Q : ℂ)) =
      ∑ r ∈ Finset.range Q, w ^ r := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum]
  split_ifs with hj0
  · subst hj0
    simp [w]
  · have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne'
    have hw1 : w ≠ 1 := by
      intro hw
      rw [Complex.exp_eq_one_iff] at hw
      obtain ⟨m, hm⟩ := hw
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (j : ℂ) / (Q : ℂ) = m := by
        apply mul_left_cancel₀ hpi
        linear_combination hm
      have hj_eq : (j : ℤ) = m * (Q : ℤ) := by
        have hmul : (j : ℂ) = (m : ℂ) * (Q : ℂ) := by
          calc
            (j : ℂ) = ((j : ℂ) / (Q : ℂ)) * (Q : ℂ) := by field_simp [hQne]
            _ = (m : ℂ) * (Q : ℂ) := by rw [hdiv]
        exact_mod_cast hmul
      have hj_pos : (0 : ℤ) < j := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hj0)
      have hj_lt : (j : ℤ) < Q := Int.ofNat_lt.mpr hj
      rcases le_or_gt m 0 with hm0 | hm1
      · have hQ_nn : (0 : ℤ) ≤ Q := Int.natCast_nonneg _
        nlinarith
      · have hQ_pos : (0 : ℤ) < Q := Int.natCast_pos.mpr hQ
        nlinarith
    have hwQ : w ^ Q = 1 := by
      rw [← Complex.exp_nat_mul]
      have hexp : (Q : ℕ) * (2 * Real.pi * Complex.I * (j : ℂ) / (Q : ℂ)) =
          (j : ℕ) * (2 * Real.pi * Complex.I) := by
        field_simp [hQne]
      rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
    rw [geom_sum_eq hw1 Q, hwQ, sub_self, zero_div]

private lemma norm_typeILinearChar_eq_one {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F)) (g : RigidMotionGroup F) :
    ‖(typeILinearChar F hF γ hγ r g : ℂ)‖ = 1 := by
  obtain ⟨j, _, hj⟩ := hγ g.right
  have hg : g = ⟨g.left, γ ^ j⟩ := SemidirectProduct.ext rfl hj.symm
  rw [hg, typeILinearChar_apply]
  have harg : 2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (so2Order F : ℂ) =
      (((2 * Real.pi * (r : ℝ) * (j : ℝ) / (so2Order F : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_typeILinearChar {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (r : Fin (so2Order F)) (g : RigidMotionGroup F) :
    star (typeILinearChar F hF γ hγ r g : ℂ) = (typeILinearChar F hF γ hγ r g⁻¹ : ℂ) := by
  let u : ℂ := (typeILinearChar F hF γ hγ r g : ℂ)
  have hu_norm : ‖u‖ = 1 := norm_typeILinearChar_eq_one hF γ hγ r g
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  have h1 : u * star u = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hu_norm]
    norm_num
  have h2 : u * (typeILinearChar F hF γ hγ r g⁻¹ : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  exact mul_left_cancel₀ hu_ne (h1.trans h2.symm)

private lemma normFourier_typeIRep_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (X : Finset (RigidMotionGroup F))
    (r : Fin (so2Order F)) :
    normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ) =
      (Fintype.card (RigidMotionGroup F) : ℂ)⁻¹ *
        ∑ x ∈ X, (typeILinearChar F hF γ hγ r x : ℂ) := by
  rw [normFourier_apply, smul_eq_mul]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ X) fun x _ hx ↦ by
    rw [setIndicator_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx, zero_smul]]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [setIndicator_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h, one_smul, typeIRep_apply,
    mul_one]

/-- Cyclic discrete Fourier orthogonality on `Fin (so2Order F)`:
`∑ r, ‖normFourier (1_X) (typeIRep r) 1‖^4 = Q * Edot(X, X) / |G₀|^4`. -/
theorem sum_typeIRep_norm_pow_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (X : Finset (RigidMotionGroup F)) :
    ∑ r : Fin (so2Order F),
        ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4 =
      (so2Order F : ℝ) * (rightMulEnergy X X : ℝ) /
        (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4 := by
  classical
  have hQ_pos : 0 < so2Order F := by
    have := four_le_so2Order hF
    omega
  let S : Fin (so2Order F) → ℂ := fun r ↦ ∑ x ∈ X, (typeILinearChar F hF γ hγ r x : ℂ)
  have hpow4 : ∀ r : Fin (so2Order F),
      ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4 =
        (Fintype.card (RigidMotionGroup F) : ℝ)⁻¹ ^ 4 * ‖S r‖ ^ 4 := fun r ↦ by
    rw [normFourier_typeIRep_one, norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  simp_rw [hpow4, ← Finset.mul_sum]
  have hS_sum : ((∑ r : Fin (so2Order F), ‖S r‖ ^ 4 : ℝ) : ℂ) =
      (so2Order F : ℂ) * (rightMulEnergy X X : ℂ) := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ r : Fin (so2Order F), ((‖S r‖ ^ 4 : ℝ) : ℂ) =
        ∑ p ∈ (X ×ˢ X) ×ˢ (X ×ˢ X),
          (typeILinearChar F hF γ hγ r (p.1.1 * p.2.1 * (p.1.2 * p.2.2)⁻¹) : ℂ) := fun r ↦ by
      have hsq : ((‖S r‖ ^ 2 : ℝ) : ℂ) = S r * star (S r) := by
        rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
      have h4 : ((‖S r‖ ^ 4 : ℝ) : ℂ) = (S r * star (S r)) * (S r * star (S r)) := by
        calc
          ((‖S r‖ ^ 4 : ℝ) : ℂ) = (((‖S r‖ ^ 2 : ℝ) ^ 2 : ℝ) : ℂ) := by ring_nf
          _ = (S r * star (S r)) ^ 2 := by rw [Complex.ofReal_pow, hsq]
          _ = (S r * star (S r)) * (S r * star (S r)) := sq _
      have hss : S r * star (S r) =
          ∑ p ∈ X ×ˢ X, (typeILinearChar F hF γ hγ r p.1 : ℂ) *
            (typeILinearChar F hF γ hγ r p.2⁻¹ : ℂ) := by
        rw [Finset.sum_product]
        dsimp [S]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← RCLike.star_def, star_typeILinearChar]
      rw [h4, hss, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ p : (RigidMotionGroup F × RigidMotionGroup F) ×
          (RigidMotionGroup F × RigidMotionGroup F),
        ∑ r : Fin (so2Order F),
          (typeILinearChar F hF γ hγ r (p.1.1 * p.2.1 * (p.1.2 * p.2.2)⁻¹) : ℂ) =
          if p.1.1.right * p.2.1.right = p.1.2.right * p.2.2.right then
            (so2Order F : ℂ) else 0 := fun p ↦ by
      let g := p.1.1 * p.2.1 * (p.1.2 * p.2.2)⁻¹
      obtain ⟨j, hj_lt, hj⟩ := hγ g.right
      have hg_eq : g = ⟨g.left, γ ^ j⟩ := SemidirectProduct.ext rfl hj.symm
      have hchi : ∀ r : Fin (so2Order F), (typeILinearChar F hF γ hγ r g : ℂ) =
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (j : ℂ) / (so2Order F : ℂ)) :=
        fun r ↦ by rw [hg_eq, typeILinearChar_apply]
      rw [Finset.sum_congr rfl fun r _ ↦ hchi r, sum_fin_exp_eq hQ_pos hj_lt]
      have hj0_iff : j = 0 ↔ p.1.1.right * p.2.1.right = p.1.2.right * p.2.2.right := by
        have hord : orderOf γ = so2Order F := orderOf_so2_generator hF hγ
        have h1 : j = 0 ↔ γ ^ j = 1 := by
          constructor
          · rintro rfl; simp
          · intro hpow
            have hdvd : orderOf γ ∣ j := orderOf_dvd_iff_pow_eq_one.mpr hpow
            rw [hord] at hdvd
            exact Nat.eq_zero_of_dvd_of_lt hdvd hj_lt
        rw [h1, hj]
        change (p.1.1 * p.2.1 * (p.1.2 * p.2.2)⁻¹).right = 1 ↔ _
        rw [SemidirectProduct.mul_right, SemidirectProduct.inv_right, mul_inv_eq_one,
          SemidirectProduct.mul_right, SemidirectProduct.mul_right]
      simp [hj0_iff]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, rightMulEnergy_def]
  have hS_real : ∑ r : Fin (so2Order F), ‖S r‖ ^ 4 =
      (so2Order F : ℝ) * (rightMulEnergy X X : ℝ) := by
    have hre := congrArg Complex.re hS_sum
    rw [Complex.ofReal_re, ← Nat.cast_mul, Complex.natCast_re, Nat.cast_mul] at hre
    exact hre
  rw [hS_real]
  ring

/-- Combined Type I + Type II bound for `l2NormSq (normConv (setIndicator X) (setIndicator X))` on
`RigidMotionGroup F`. -/
theorem l2NormSq_normConv_rigidMotion_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (X : Finset (RigidMotionGroup F)) :
    l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤
      (∑ r : Fin (so2Order F),
          ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4) +
        (#X : ℝ) ^ 2 / ((so2Order F : ℝ) * (Fintype.card (RigidMotionGroup F) : ℝ) ^ 2) := by
  classical
  have hl2 := (semidirect_conv_l2_bounds (rigidMotion_isQuasirandomOn hF) (k := 2) (by omega)
    ![X, X]).2
  have hsum := sum_typeIRep_norm_pow_four hF γ hγ X
  have hfun : (fun i : Fin 2 ↦ setIndicator (![X, X] i)) = ![setIndicator X, setIndicator X] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hfun, finNormConv_pair, card_piFinset_pair_rightEnergy] at hl2
  simp_rw [Fintype.card_eq_nat_card] at hl2 hsum
  have hso2 : (Nat.card (Matrix.specialOrthogonalGroup (Fin 2) F) : ℝ) = (so2Order F : ℝ) := by
    rw [natCard_so2 hF]
  have hprod : (∏ i : Fin 2, (#(![X, X] i) : ℝ)) = (#X : ℝ) ^ 2 := by
    simp [Fin.prod_univ_two, sq]
  rw [hso2, hprod, show (2 * 2 : ℕ) = 4 from rfl, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
    ← hsum] at hl2
  simpa only [Fintype.card_eq_nat_card] using hl2

private lemma two_thirds_card_le_so2Order {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) :
    (2 / 3 : ℝ) * (Fintype.card F : ℝ) ≤ (so2Order F : ℝ) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 3 ≤ Fintype.card F)
  have hQ4 : (4 : ℝ) ≤ (so2Order F : ℝ) := by exact_mod_cast four_le_so2Order hF
  have hcoe : (so2Order F : ℝ) = (Fintype.card F : ℝ) - (epsChar F : ℝ) := by
    exact_mod_cast coe_so2Order hF
  rcases epsChar_eq_one_or_neg_one (F := F) with h | h <;> rw [h] at hcoe <;> push_cast at hcoe <;>
    linarith

private lemma so2Order_le_four_thirds_card {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) :
    (so2Order F : ℝ) ≤ (4 / 3 : ℝ) * (Fintype.card F : ℝ) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hq3 : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 3 ≤ Fintype.card F)
  have hcoe : (so2Order F : ℝ) = (Fintype.card F : ℝ) - (epsChar F : ℝ) := by
    exact_mod_cast coe_so2Order hF
  rcases epsChar_eq_one_or_neg_one (F := F) with h | h <;> rw [h] at hcoe <;> push_cast at hcoe <;>
    linarith

private lemma norm_normFourier_typeIRep_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (X : Finset (RigidMotionGroup F))
    (r : Fin (so2Order F)) :
    ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ≤
      (#X : ℝ) / (Fintype.card (RigidMotionGroup F) : ℝ) := by
  rw [normFourier_typeIRep_one, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (norm_sum_le _ _).trans_eq ?_
  rw [Finset.sum_congr rfl fun x _ ↦ norm_typeILinearChar_eq_one hF γ hγ r x,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma normConv_setIndicator_sq_eq_zero_of_not_mem {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (X : Finset G) {x : G} (hx : x ∉ X * X) :
    normConv (setIndicator X) (setIndicator X) x = 0 := by
  have hfun : ![setIndicator X, setIndicator X] = fun i : Fin 2 ↦ setIndicator (![X, X] i) :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [← finNormConv_pair, hfun, finNormConv_setIndicator_of_pos (k := 2) (by omega) ![X, X] x]
  rw [Finset.filter_eq_empty_iff.mpr fun y hy heq ↦ hx ?_, Finset.card_empty, Nat.cast_zero,
    mul_zero]
  rw [← prodFinset_pair]
  exact (mem_prodFinset ![X, X] x).mpr ⟨y, hy, heq⟩

private lemma l1Norm_sq_mul_card_le_rigidMotion {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (X : Finset (RigidMotionGroup F)) :
    (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 3 ≤
      (#(X * X) : ℝ) * l2NormSq (normConv (setIndicator X) (setIndicator X)) := by
  have hlem := l1Norm_sq_mul_card_le_card_mul_l2NormSq (X * X)
    (normConv (setIndicator X) (setIndicator X)) fun x hx ↦
      normConv_setIndicator_sq_eq_zero_of_not_mem X hx
  have hfun : ![setIndicator X, setIndicator X] = fun i : Fin 2 ↦ setIndicator (![X, X] i) :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hl1 : l1Norm (normConv (setIndicator X) (setIndicator X)) =
      (#X : ℝ) ^ 2 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 2 := by
    rw [← finNormConv_pair, hfun, l1Norm_finNormConv_setIndicator (k := 1) ![X, X]]
    simp [Fin.prod_univ_two, sq]
  rw [hl1] at hlem
  have hGpos : (0 : ℝ) < (Fintype.card (RigidMotionGroup F) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  refine le_trans ?_ hlem
  rw [div_pow]
  field_simp [hGpos.ne']
  exact le_rfl

private lemma rigidMotion_card_pos_eq {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    (0 : ℝ) < (Fintype.card F : ℝ) ∧ (0 : ℝ) < (so2Order F : ℝ) ∧
      (Fintype.card (RigidMotionGroup F) : ℝ) =
        (Fintype.card F : ℝ) ^ 2 * (so2Order F : ℝ) := by
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQ : (0 : ℝ) < (so2Order F : ℝ) := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : 0 < so2Order F)
  exact ⟨hq, hQ, by exact_mod_cast card_rigidMotion_eq hF⟩

private lemma l2NormSq_normConv_rigidMotion_split_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (X : Finset (RigidMotionGroup F))
    (Γ₀ : Finset (Fin (so2Order F))) {k : ℕ} (hk : Γ₀.card ≤ k) {M : ℝ}
    (hbound : ∀ r, r ∉ Γ₀ →
      ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ≤ M) :
    l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤
      (k : ℝ) * (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4 +
        (so2Order F : ℝ) * M ^ 4 +
        (#X : ℝ) ^ 2 / ((so2Order F : ℝ) * (Fintype.card (RigidMotionGroup F) : ℝ) ^ 2) := by
  classical
  have hl2 := l2NormSq_normConv_rigidMotion_le hF γ hγ X
  have hsplit : ∑ r : Fin (so2Order F),
        ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4 =
      (∑ r ∈ Γ₀, ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4) +
        ∑ r ∈ Finset.univ \ Γ₀,
          ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4 := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Γ₀), add_comm]
  have hS0 : ∑ r ∈ Γ₀,
        ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4 ≤
      (k : ℝ) * (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4 := by
    have hle : ∀ r ∈ Γ₀, ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4 ≤
        (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4 := fun r _ ↦ by
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_normFourier_typeIRep_le hF γ hγ X r) 4
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hk_r : (Γ₀.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc
      (Γ₀.card : ℝ) * ((#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4)
          ≤ (k : ℝ) * ((#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hk_r (by positivity)
      _ = (k : ℝ) * (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4 := by ring
  have hS1 : ∑ r ∈ Finset.univ \ Γ₀,
        ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4 ≤
      (so2Order F : ℝ) * M ^ 4 := by
    have hle : ∀ r ∈ Finset.univ \ Γ₀,
        ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ^ 4 ≤ M ^ 4 :=
      fun r hr ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound r (Finset.mem_sdiff.mp hr).2) 4
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Finset.univ \ Γ₀).card : ℝ) ≤ (so2Order F : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (so2Order F))
    exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
  linarith

private lemma card_mul_self_ge_of_l2NormSq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (X : Finset (RigidMotionGroup F)) {C : ℝ} (hC : 0 < C)
    (hle : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤ C) :
    (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 3 / C ≤ (#(X * X) : ℝ) := by
  rw [div_le_iff₀ hC]
  exact (l1Norm_sq_mul_card_le_rigidMotion X).trans
    (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

private lemma fourierBias_T1_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {X : Finset (RigidMotionGroup F)} (hX : X.Nonempty)
    {k : ℕ} (hk0 : k ≠ 0) {c : ℝ} (hc : 0 < c)
    (hle : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤
      c * ((k : ℝ) * (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4)) :
    (2 / (3 * c) : ℝ) * ((Fintype.card F : ℝ) ^ 3 / (k : ℝ)) ≤ (#(X * X) : ℝ) := by
  obtain ⟨hq_pos, hQ_pos, hG_eq⟩ := rigidMotion_card_pos_eq hF
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hbound := card_mul_self_ge_of_l2NormSq_le X (by rw [hG_eq]; positivity) hle
  have hval : (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 3 /
      (c * ((k : ℝ) * (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4)) =
      (Fintype.card F : ℝ) ^ 2 * (so2Order F : ℝ) / (c * (k : ℝ)) := by
    rw [hG_eq]
    field_simp [hq_pos.ne', hQ_pos.ne', hX_pos.ne', hk_pos.ne', hc.ne']
  rw [hval] at hbound
  refine hbound.trans' ?_
  calc
    (2 / (3 * c) : ℝ) * ((Fintype.card F : ℝ) ^ 3 / (k : ℝ))
        = (Fintype.card F : ℝ) ^ 2 * ((2 / 3 : ℝ) * (Fintype.card F : ℝ)) /
            (c * (k : ℝ)) := by ring
    _ ≤ (Fintype.card F : ℝ) ^ 2 * (so2Order F : ℝ) / (c * (k : ℝ)) := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (two_thirds_card_le_so2Order hF) (sq_nonneg _))
          (by positivity)

private lemma fourierBias_T2_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {X : Finset (RigidMotionGroup F)}
    {M : ℝ} (hM : 0 < M) {c : ℝ} (hc : 0 < c)
    (hle : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤
      c * ((so2Order F : ℝ) * M ^ 4)) :
    (81 / (256 * c) : ℝ) * ((#X : ℝ) ^ 4 / ((Fintype.card F : ℝ) ^ 10 * M ^ 4)) ≤
      (#(X * X) : ℝ) := by
  obtain ⟨_, hQ_pos, hG_eq⟩ := rigidMotion_card_pos_eq hF
  have hbound := card_mul_self_ge_of_l2NormSq_le X (by positivity) hle
  have hval : (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 3 /
      (c * ((so2Order F : ℝ) * M ^ 4)) =
      (#X : ℝ) ^ 4 / (c * (Fintype.card F : ℝ) ^ 6 * (so2Order F : ℝ) ^ 4 * M ^ 4) := by
    rw [hG_eq]
    ring
  rw [hval] at hbound
  have hQ4 : (so2Order F : ℝ) ^ 4 ≤ (256 / 81 : ℝ) * (Fintype.card F : ℝ) ^ 4 := by
    calc
      (so2Order F : ℝ) ^ 4 ≤ ((4 / 3 : ℝ) * (Fintype.card F : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hQ_pos.le (so2Order_le_four_thirds_card hF) 4
      _ = (256 / 81 : ℝ) * (Fintype.card F : ℝ) ^ 4 := by ring
  have hden : c * (Fintype.card F : ℝ) ^ 6 * (so2Order F : ℝ) ^ 4 * M ^ 4 ≤
      (256 * c / 81 : ℝ) * ((Fintype.card F : ℝ) ^ 10 * M ^ 4) := by
    calc
      c * (Fintype.card F : ℝ) ^ 6 * (so2Order F : ℝ) ^ 4 * M ^ 4
          ≤ c * (Fintype.card F : ℝ) ^ 6 * ((256 / 81 : ℝ) * (Fintype.card F : ℝ) ^ 4) *
              M ^ 4 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hQ4 (by positivity)) (by positivity)
      _ = (256 * c / 81 : ℝ) * ((Fintype.card F : ℝ) ^ 10 * M ^ 4) := by ring
  refine hbound.trans' ?_
  rw [show (81 / (256 * c) : ℝ) * ((#X : ℝ) ^ 4 / ((Fintype.card F : ℝ) ^ 10 * M ^ 4)) =
      (#X : ℝ) ^ 4 / ((256 * c / 81 : ℝ) * ((Fintype.card F : ℝ) ^ 10 * M ^ 4)) by
        field_simp [hc.ne']]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma fourierBias_T3_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {X : Finset (RigidMotionGroup F)} (hX : X.Nonempty)
    {c : ℝ} (hc : 0 < c)
    (hle : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤
      c * ((#X : ℝ) ^ 2 / ((so2Order F : ℝ) * (Fintype.card (RigidMotionGroup F) : ℝ) ^ 2))) :
    (1 / c : ℝ) * ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) ≤ (#(X * X) : ℝ) := by
  obtain ⟨hq_pos, hQ_pos, hG_eq⟩ := rigidMotion_card_pos_eq hF
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hbound := card_mul_self_ge_of_l2NormSq_le X (by rw [hG_eq]; positivity) hle
  have hval : (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 3 /
      (c * ((#X : ℝ) ^ 2 / ((so2Order F : ℝ) * (Fintype.card (RigidMotionGroup F) : ℝ) ^ 2))) =
      (1 / c : ℝ) * ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) := by
    rw [hG_eq]
    field_simp [hq_pos.ne', hQ_pos.ne', hX_pos.ne', hc.ne']
  rwa [hval] at hbound

/-- **Theorem `\ref{thm_bias}` (`M > 0` case)**: Fourier-bias product growth in
`RigidMotionGroup F`. -/
theorem rigidMotion_product_growth_of_fourierBias {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (X : Finset (RigidMotionGroup F))
    (Γ₀ : Finset (Fin (so2Order F))) {k : ℕ} (hk_pos : 0 < k) (hk : Γ₀.card ≤ k)
    {M : ℝ} (hM : 0 < M)
    (hbound : ∀ r, r ∉ Γ₀ →
      ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ≤ M) :
    (#(X * X) : ℝ) ≥ (27 / 256 : ℝ) * min
      ((Fintype.card F : ℝ) ^ 3 / (k : ℝ))
      (min ((#X : ℝ) ^ 4 / ((Fintype.card F : ℝ) ^ 10 * M ^ 4))
        ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2)) := by
  classical
  by_cases hX : X.Nonempty
  · have hk0 : k ≠ 0 := hk_pos.ne'
    have hl2_le := l2NormSq_normConv_rigidMotion_split_le hF γ hγ X Γ₀ hk hbound
    let T₁ : ℝ := (k : ℝ) * (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4
    let T₂ : ℝ := (so2Order F : ℝ) * M ^ 4
    let T₃ : ℝ := (#X : ℝ) ^ 2 / ((so2Order F : ℝ) *
      (Fintype.card (RigidMotionGroup F) : ℝ) ^ 2)
    rcases le_total T₁ (max T₂ T₃) with h1 | h1
    · rcases le_total T₂ T₃ with h23 | h32
      · have hl2_3 : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤ 3 * T₃ := by
          rw [max_eq_right h23] at h1; linarith
        have hb3 := fourierBias_T3_bound hF hX (by norm_num : (0 : ℝ) < 3) hl2_3
        refine hb3.trans' ?_
        calc
          (27 / 256 : ℝ) * min ((Fintype.card F : ℝ) ^ 3 / (k : ℝ))
              (min ((#X : ℝ) ^ 4 / ((Fintype.card F : ℝ) ^ 10 * M ^ 4))
                ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2))
              ≤ (27 / 256 : ℝ) * ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
          _ ≤ (1 / 3 : ℝ) * ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      · have hl2_2 : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤ 3 * T₂ := by
          rw [max_eq_left h32] at h1; linarith
        have hb2 := fourierBias_T2_bound hF hM (by norm_num : (0 : ℝ) < 3) hl2_2
        norm_num at hb2
        refine hb2.trans' ?_
        exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
          (by norm_num)
    · have h21 : T₂ ≤ T₁ := (le_max_left T₂ T₃).trans h1
      have h31 : T₃ ≤ T₁ := (le_max_right T₂ T₃).trans h1
      have hl2_1 : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤ 3 * T₁ := by linarith
      have hb1 := fourierBias_T1_bound hF hX hk0 (by norm_num : (0 : ℝ) < 3) hl2_1
      norm_num at hb1
      refine hb1.trans' ?_
      calc
        (27 / 256 : ℝ) * min ((Fintype.card F : ℝ) ^ 3 / (k : ℝ))
            (min ((#X : ℝ) ^ 4 / ((Fintype.card F : ℝ) ^ 10 * M ^ 4))
              ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2))
            ≤ (27 / 256 : ℝ) * ((Fintype.card F : ℝ) ^ 3 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
        _ ≤ (2 / 9 : ℝ) * ((Fintype.card F : ℝ) ^ 3 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    rw [hX, Finset.card_empty, Nat.cast_zero, zero_pow (by decide), zero_div,
      zero_pow (by decide), zero_div, min_self, min_eq_right (by positivity), mul_zero,
      Finset.empty_mul, Finset.card_empty, Nat.cast_zero]

/-- **Theorem `\ref{thm_bias}` (`M = 0` omitted-middle-term case)**: Fourier-bias product growth
in `RigidMotionGroup F` when `normFourier` vanishes outside `Γ₀`. -/
theorem rigidMotion_product_growth_of_fourierBias_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (X : Finset (RigidMotionGroup F))
    (Γ₀ : Finset (Fin (so2Order F))) {k : ℕ} (hk_pos : 0 < k) (hk : Γ₀.card ≤ k)
    (hzero : ∀ r, r ∉ Γ₀ →
      normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ) = 0) :
    (#(X * X) : ℝ) ≥ (1 / 3 : ℝ) * min
      ((Fintype.card F : ℝ) ^ 3 / (k : ℝ))
      ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) := by
  classical
  by_cases hX : X.Nonempty
  · have hk0 : k ≠ 0 := hk_pos.ne'
    have hl2_le := l2NormSq_normConv_rigidMotion_split_le hF γ hγ X Γ₀ hk
      fun r hr ↦ by rw [hzero r hr, norm_zero]
    simp only [zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero] at hl2_le
    let T₁ : ℝ := (k : ℝ) * (#X : ℝ) ^ 4 / (Fintype.card (RigidMotionGroup F) : ℝ) ^ 4
    let T₃ : ℝ := (#X : ℝ) ^ 2 / ((so2Order F : ℝ) *
      (Fintype.card (RigidMotionGroup F) : ℝ) ^ 2)
    rcases le_total T₁ T₃ with h13 | h31
    · have hl2_3 : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤ 2 * T₃ := by linarith
      have hb3 := fourierBias_T3_bound hF hX (by norm_num : (0 : ℝ) < 2) hl2_3
      refine hb3.trans' ?_
      calc
        (1 / 3 : ℝ) * min ((Fintype.card F : ℝ) ^ 3 / (k : ℝ))
            ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2)
            ≤ (1 / 3 : ℝ) * ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · have hl2_1 : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤ 2 * T₁ := by linarith
      have hb1 := fourierBias_T1_bound hF hX hk0 (by norm_num : (0 : ℝ) < 2) hl2_1
      norm_num at hb1
      exact hb1.trans' (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    rw [hX, Finset.card_empty, Nat.cast_zero, zero_pow (by decide), zero_div,
      min_eq_right (by positivity), mul_zero, Finset.empty_mul, Finset.card_empty, Nat.cast_zero]

/-- **Theorem `\ref{thm_bias}` (`Γ₀ = ∅` case)**: when all Type I Fourier coefficients satisfy
`‖normFourier (1_X) (typeIRep r) 1‖ ≤ M` (`M > 0`), no `k` exception term is needed. -/
theorem rigidMotion_product_growth_of_fourierBias_all {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) (X : Finset (RigidMotionGroup F))
    {M : ℝ} (hM : 0 < M)
    (hbound : ∀ r : Fin (so2Order F),
      ‖normFourier (setIndicator X) (typeIRep F hF γ hγ r) (1 : ℂ)‖ ≤ M) :
    (#(X * X) : ℝ) ≥ (81 / 512 : ℝ) * min
      ((#X : ℝ) ^ 4 / ((Fintype.card F : ℝ) ^ 10 * M ^ 4))
      ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) := by
  classical
  by_cases hX : X.Nonempty
  · have hl2_le := l2NormSq_normConv_rigidMotion_split_le hF γ hγ X (∅ : Finset (Fin (so2Order F)))
      (k := 0) (by simp) fun r _ ↦ hbound r
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add] at hl2_le
    let T₂ : ℝ := (so2Order F : ℝ) * M ^ 4
    let T₃ : ℝ := (#X : ℝ) ^ 2 / ((so2Order F : ℝ) *
      (Fintype.card (RigidMotionGroup F) : ℝ) ^ 2)
    rcases le_total T₂ T₃ with h23 | h32
    · have hl2_3 : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤ 2 * T₃ := by linarith
      have hb3 := fourierBias_T3_bound hF hX (by norm_num : (0 : ℝ) < 2) hl2_3
      refine hb3.trans' ?_
      calc
        (81 / 512 : ℝ) * min ((#X : ℝ) ^ 4 / ((Fintype.card F : ℝ) ^ 10 * M ^ 4))
            ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2)
            ≤ (81 / 512 : ℝ) * ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((#X : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · have hl2_2 : l2NormSq (normConv (setIndicator X) (setIndicator X)) ≤ 2 * T₂ := by linarith
      have hb2 := fourierBias_T2_bound hF hM (by norm_num : (0 : ℝ) < 2) hl2_2
      norm_num at hb2
      exact hb2.trans' (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  · rw [Finset.not_nonempty_iff_eq_empty] at hX
    simp [hX]

/-- Exact evaluation of Type I Fourier coefficients of `exFinset F γ k` (`Example \ref{ex2}`). -/
theorem ex2_fourier_eval {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) {k l : ℕ} (hkl : k * l = so2Order F)
    (r : Fin (so2Order F)) :
    normFourier (setIndicator (exFinset F γ k)) (typeIRep F hF γ hγ r) (1 : ℂ) =
      if l ∣ (r : ℕ) then (k : ℂ)⁻¹ else 0 := by
  classical
  have hQ_pos : 0 < so2Order F := by
    have := four_le_so2Order hF
    omega
  have hk_pos : 0 < k := by rcases k with _ | k <;> [omega; omega]
  have hl_pos : 0 < l := by rcases l with _ | l <;> [omega; omega]
  rw [normFourier_typeIRep_one]
  let e : (Fin 2 → F) × Fin l ≃ {x : RigidMotionGroup F // x ∈ exFinset F γ k} :=
    { toFun := fun p ↦ ⟨⟨Multiplicative.ofAdd p.1, (γ ^ k) ^ (p.2 : ℕ)⟩,
        mem_exFinset.mpr ⟨(p.2 : ℤ), by simp⟩⟩
      invFun := fun g ↦ (g.1.left.toAdd,
        (zpowersEquivFin hF hγ hkl).symm ⟨g.1.right, mem_exFinset.mp g.2⟩)
      left_inv := fun p ↦ by
        apply Prod.ext
        · rfl
        · exact (zpowersEquivFin hF hγ hkl).symm_apply_apply p.2
      right_inv := fun g ↦ by
        apply Subtype.ext
        have hEq := congrArg Subtype.val ((zpowersEquivFin hF hγ hkl).apply_symm_apply
          ⟨g.1.right, mem_exFinset.mp g.2⟩)
        exact SemidirectProduct.ext (ofAdd_toAdd g.1.left) hEq }
  have hsum : ∑ x ∈ exFinset F γ k, (typeILinearChar F hF γ hγ r x : ℂ) =
      ∑ p : (Fin 2 → F) × Fin l,
        (typeILinearChar F hF γ hγ r (e p).1 : ℂ) := by
    rw [← Finset.sum_coe_sort (exFinset F γ k)]
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  rw [hsum, Fintype.sum_prod_type]
  have hterm : ∀ z : Fin 2 → F, ∀ j : Fin l,
      (typeILinearChar F hF γ hγ r (e (z, j)).1 : ℂ) =
        (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (l : ℂ))) ^ (j : ℕ) := fun z j ↦ by
    change (typeILinearChar F hF γ hγ r ⟨Multiplicative.ofAdd z, (γ ^ k) ^ (j : ℕ)⟩ : ℂ) = _
    rw [← pow_mul, typeILinearChar_apply, ← Complex.exp_nat_mul]
    congr 1
    have hQne : (so2Order F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hQ_pos.ne'
    have hkl_c : (so2Order F : ℂ) = (k : ℂ) * (l : ℂ) := by exact_mod_cast hkl.symm
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hl_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
    rw [hkl_c]
    push_cast
    field_simp [hk_ne, hl_ne]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Fin.sum_univ_eq_sum_range]
  have hcardG : (Fintype.card (RigidMotionGroup F) : ℂ) =
      (Fintype.card F : ℂ) ^ 2 * ((k : ℂ) * (l : ℂ)) := by
    rw [card_rigidMotion_eq hF, ← hkl]
    push_cast
    ring
  rw [hcardG]
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hl_ne : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (l : ℂ))
  rw [Nat.cast_pow]
  change ((Fintype.card F : ℂ) ^ 2 * ((k : ℂ) * (l : ℂ)))⁻¹ *
      ((Fintype.card F : ℂ) ^ 2 * ∑ x ∈ Finset.range l, w ^ x) = _
  split_ifs with hdvd
  · obtain ⟨m, hm⟩ := hdvd
    have hw : w = 1 := by
      dsimp [w]
      rw [hm]
      have hexp : 2 * Real.pi * Complex.I * ((l * m : ℕ) : ℂ) / (l : ℂ) =
          (m : ℕ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hl_ne]
      rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
    simp only [hw, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp [hq_ne, hk_ne, hl_ne]
  · have hw1 : w ≠ 1 := by
      intro hw
      dsimp [w] at hw
      rw [Complex.exp_eq_one_iff] at hw
      obtain ⟨m, hm⟩ := hw
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (r : ℂ) / (l : ℂ) = m := by
        apply mul_left_cancel₀ hpi
        linear_combination hm
      have hr_eq : (r : ℤ) = m * (l : ℤ) := by
        have hmul : (r : ℂ) = (m : ℂ) * (l : ℂ) := by
          calc
            (r : ℂ) = ((r : ℂ) / (l : ℂ)) * (l : ℂ) := by field_simp [hl_ne]
            _ = (m : ℂ) * (l : ℂ) := by rw [hdiv]
        exact_mod_cast hmul
      have hm_nn : 0 ≤ m := by
        have hr_nn : (0 : ℤ) ≤ r := Int.natCast_nonneg _
        have hl_pos_z : (0 : ℤ) < l := Int.natCast_pos.mpr hl_pos
        nlinarith
      refine hdvd ⟨m.toNat, ?_⟩
      zify
      rw [Int.toNat_of_nonneg hm_nn, hr_eq, mul_comm]
    have hwl : w ^ l = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have hexp : (l : ℕ) * (2 * Real.pi * Complex.I * (r : ℂ) / (l : ℂ)) =
          (r : ℕ) * (2 * Real.pi * Complex.I) := by
        field_simp [hl_ne]
      rw [hexp, Complex.exp_nat_mul_two_pi_mul_I]
    rw [geom_sum_eq hw1 l, hwl, sub_self, zero_div, mul_zero, mul_zero]

/-- Number of exceptional frequencies `r : Fin (so2Order F)` where `normFourier` of
`exFinset F γ k` is nonzero equals `k` (`Example \ref{ex2}`). -/
theorem ex2_card_bad_indices {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    {k l : ℕ} (hkl : k * l = so2Order F) :
    (Finset.univ.filter fun r : Fin (so2Order F) ↦ l ∣ (r : ℕ)).card = k := by
  have hl_pos : 0 < l := by
    have := four_le_so2Order hF
    rcases l with _ | l <;> [omega; omega]
  have hbij : (Finset.univ.filter fun r : Fin (so2Order F) ↦ l ∣ (r : ℕ)).card =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij
      (fun r hr ↦ ⟨(r : ℕ) / l, by
        have hlt : (r : ℕ) < k * l := by rw [hkl]; exact r.isLt
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have hd₁ := (Finset.mem_filter.mp hr₁).2
        have hd₂ := (Finset.mem_filter.mp hr₂).2
        have hdiv : (r₁ : ℕ) / l = (r₂ : ℕ) / l := congrArg Fin.val h
        exact Fin.ext (by
          rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hdiv]))
      (fun m _ ↦ ⟨⟨l * m, by
        rw [← hkl, mul_comm k l]
        exact Nat.mul_lt_mul_of_pos_left m.isLt hl_pos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right l m⟩,
        Fin.ext (Nat.mul_div_cancel_left m hl_pos)⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Sharpness check for `Example \ref{ex2}`: `rigidMotion_product_growth_of_fourierBias_zero`
yields `#(X * X) ≥ (1 / 4) * #X` while `#(X * X) = #X`. -/
theorem ex2_growth_sharp {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) (γ : Matrix.specialOrthogonalGroup (Fin 2) F)
    (hγ : ∀ h, ∃ j < so2Order F, γ ^ j = h) {k l : ℕ} (hkl : k * l = so2Order F) :
    (1 / 4 : ℝ) * (#(exFinset F γ k) : ℝ) ≤
      (1 / 3 : ℝ) * min ((Fintype.card F : ℝ) ^ 3 / (k : ℝ))
        ((#(exFinset F γ k) : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) := by
  have hk_pos : 0 < k := by
    have := four_le_so2Order hF
    rcases k with _ | k <;> [omega; omega]
  have hl_pos : 1 ≤ l := by
    have := four_le_so2Order hF
    rcases l with _ | l <;> [omega; omega]
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hl_r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_pos
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_pos : (0 : ℝ) < (so2Order F : ℝ) := by
    have := four_le_so2Order hF
    exact_mod_cast (by omega : 0 < so2Order F)
  have hX_card : (#(exFinset F γ k) : ℝ) = (l : ℝ) * (Fintype.card F : ℝ) ^ 2 := by
    exact_mod_cast card_exFinset hF hγ hkl
  have hQ_hi := so2Order_le_four_thirds_card hF
  have hkl_r : (k : ℝ) * (l : ℝ) = (so2Order F : ℝ) := by exact_mod_cast hkl
  have hterm1 : (3 / 4 : ℝ) * (#(exFinset F γ k) : ℝ) ≤ (Fintype.card F : ℝ) ^ 3 / (k : ℝ) := by
    rw [hX_card, le_div_iff₀ hk_r]
    calc
      (3 / 4 : ℝ) * ((l : ℝ) * (Fintype.card F : ℝ) ^ 2) * (k : ℝ)
          = (3 / 4 : ℝ) * ((k : ℝ) * (l : ℝ)) * (Fintype.card F : ℝ) ^ 2 := by ring
      _ = (3 / 4 : ℝ) * (so2Order F : ℝ) * (Fintype.card F : ℝ) ^ 2 := by rw [hkl_r]
      _ ≤ (3 / 4 : ℝ) * ((4 / 3 : ℝ) * (Fintype.card F : ℝ)) * (Fintype.card F : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQ_hi (by norm_num)) (sq_nonneg _)
      _ = (Fintype.card F : ℝ) ^ 3 := by ring
  have hterm2 : (3 / 4 : ℝ) * (#(exFinset F γ k) : ℝ) ≤
      (#(exFinset F γ k) : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2 := by
    rw [hX_card]
    have heq : ((l : ℝ) * (Fintype.card F : ℝ) ^ 2) ^ 2 / (Fintype.card F : ℝ) ^ 2 =
        (l : ℝ) * ((l : ℝ) * (Fintype.card F : ℝ) ^ 2) := by
      field_simp [hq_pos.ne']
    rw [heq]
    nlinarith [sq_nonneg (Fintype.card F : ℝ)]
  calc
    (1 / 4 : ℝ) * (#(exFinset F γ k) : ℝ)
        = (1 / 3 : ℝ) * ((3 / 4 : ℝ) * (#(exFinset F γ k) : ℝ)) := by ring
    _ ≤ (1 / 3 : ℝ) * min ((Fintype.card F : ℝ) ^ 3 / (k : ℝ))
          ((#(exFinset F γ k) : ℝ) ^ 2 / (Fintype.card F : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (le_min hterm1 hterm2) (by norm_num)

end FourierBiasGrowth

end Papers.arxiv_2308_01504
