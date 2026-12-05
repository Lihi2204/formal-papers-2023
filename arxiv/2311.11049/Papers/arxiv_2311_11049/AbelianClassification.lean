module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.Defs

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Ring

/-!
# Bilinear Cocycle Classification, Facts 1–2, and Degree Theorem (`arXiv:2311.11049`, §3)

This module formalizes the bilinear cohomology classification, skew-symmetric block matrix
correspondence (Fact 1), radical subgroup `G₀` and `α`-regularity characterization (Fact 2),
and the main projective degree and central-type theorem `(i)–(v)` of Sumana Hatui, *On
Projective representations of direct product of groups* (`arXiv:2311.11049`, Section 3).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2311_11049.bilinearPairingOfMatrixEquiv`,
  `Papers.arxiv_2311_11049.schurMultiplierBilinearMatrixEquiv`,
  `Papers.arxiv_2311_11049.existsUnique_bilinearMatrix_of_isBilinearCocycle`,
  `Papers.arxiv_2311_11049.bilinearMatrixOfCocycle`,
  `Papers.arxiv_2311_11049.natCard_schurMultiplierBilinear_abelianPProd`.
* `Papers.arxiv_2311_11049.skewBlockMatrixAddHom`,
  `Papers.arxiv_2311_11049.skewBlockMatrix_injective`,
  `Papers.arxiv_2311_11049.schurMultiplierBilinearSkewEquiv` (Fact 1).
* `Papers.arxiv_2311_11049.coordHom`,
  `Papers.arxiv_2311_11049.pPowSubgroupG₁`,
  `Papers.arxiv_2311_11049.ker_coordHom`,
  `Papers.arxiv_2311_11049.mem_skewPairingRadical_bilinearCocycleOfMatrix_iff`,
  `Papers.arxiv_2311_11049.isAlphaRegular_bilinearCocycleOfMatrix_prod_pow_iff` (Fact 2).
* `Papers.arxiv_2311_11049.rank_skewBlockMatrix`,
  `Papers.arxiv_2311_11049.index_skewPairingRadical_bilinearCocycleOfMatrix`,
  `Papers.arxiv_2311_11049.finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix`,
  `Papers.arxiv_2311_11049.abelianBilinear_classification_of_matrix`,
  `Papers.arxiv_2311_11049.abelianBilinear_classification`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 3 (`lines 333–348`): `\eqref{bilinea}` matrix parametrization and `p^{st}` classes.
  - Section 3 (`lines 356–402`): Fact 1 (`A_α` bijection).
  - Section 3 (`lines 405–408`): Fact 2 (`α`-regular elements via `A_α b = 0 (mod p)` and
    `⟨x_1^p⟩ × ⋯ × ⟨x_t^p⟩ ≤ G₀`).
  - Section 3 (`lines 411–438`): Unlabelled Theorem `(i)–(v)` on `|G/G₀|`, `dim(ρ)`, degree
    uniqueness, and `α`-central type.

## Formalization Notes

None in Section 3 (`lines 319–438`).
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep groupCohomology
open scoped Matrix

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-! ### 1. Bilinear Cohomology and Matrix Classification -/

section BilinearMatrixClassification

private theorem yGen_pow_prime (p : ℕ) (s : ℕ) (j : Fin s) :
    yGen p s j ^ p = 1 := by
  ext k
  simp only [Pi.pow_apply, Pi.one_apply, yGen_apply]
  split_ifs with h
  · rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  · simp

private theorem exists_zmodUnitHom_eq (p : ℕ) [Fact p.Prime] {u : ℂˣ} (hu : u ^ p = 1) :
    ∃ c : ZMod p, zmodUnitHom p (Multiplicative.ofAdd c) = u := by
  have hu' : ((u : ℂˣ) : ℂ) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  obtain ⟨c, hc, hce⟩ := (isPrimitiveRoot_coe_xi p).eq_pow_of_pow_eq_one hu'
  refine ⟨(c : ZMod p), ?_⟩
  rw [zmodUnitHom_apply, ZMod.val_cast_of_lt hc]
  exact Units.ext (by push_cast; exact hce)

private noncomputable def unitPowPrimeToZMod (p : ℕ) [Fact p.Prime] {u : ℂˣ} (hu : u ^ p = 1) :
    ZMod p :=
  Classical.choose (exists_zmodUnitHom_eq p hu)

private theorem zmodUnitHom_unitPowPrimeToZMod (p : ℕ) [Fact p.Prime] {u : ℂˣ}
    (hu : u ^ p = 1) :
    zmodUnitHom p (Multiplicative.ofAdd (unitPowPrimeToZMod p hu)) = u :=
  Classical.choose_spec (exists_zmodUnitHom_eq p hu)

private theorem pairing_xGen_yGen_pow_prime (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (b : G₁ p r →* G₂ p s →* ℂˣ) (i : Fin t) (j : Fin s) :
    b (xGen p r i) (yGen p s j) ^ p = 1 := by
  rw [← map_pow, yGen_pow_prime, map_one]

private theorem bilinearPairing_eq_of_xGen_yGen (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ}
    (b₁ b₂ : G₁ p r →* G₂ p s →* ℂˣ)
    (hgen : ∀ (i : Fin t) (j : Fin s),
      b₁ (xGen p r i) (yGen p s j) = b₂ (xGen p r i) (yGen p s j)) :
    b₁ = b₂ := by
  apply DFunLike.ext; intro a; apply DFunLike.ext; intro b
  let evalB : (G₂ p s →* ℂˣ) →* ℂˣ :=
    { toFun := fun f ↦ f b, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  change evalB (b₁ a) = evalB (b₂ a)
  rw [← prod_xGen_pow p r a, map_prod, map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_pow, map_pow, map_pow, map_pow]
  congr 1
  change b₁ (xGen p r i) b = b₂ (xGen p r i) b
  rw [← prod_yGen_pow p s b, map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, map_pow, hgen i j]

/-- Explicit additive isomorphism between `t × s` matrices over `ZMod p` and bilinear pairings
`G₁ p r →* G₂ p s →* ℂˣ` (`\eqref{bilinea}`). -/
noncomputable def bilinearPairingOfMatrixEquiv (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) :
    Matrix (Fin t) (Fin s) (ZMod p) ≃+ Additive (G₁ p r →* G₂ p s →* ℂˣ) where
  toFun C := Additive.ofMul (bilinearPairingOfMatrix p hr C)
  invFun f := Matrix.of fun i j ↦
    unitPowPrimeToZMod p (pairing_xGen_yGen_pow_prime p (Additive.toMul f) i j)
  left_inv C := by
    ext i j
    apply Multiplicative.ofAdd.injective
    apply zmodUnitHom_injective p
    dsimp only
    rw [Matrix.of_apply, zmodUnitHom_unitPowPrimeToZMod, toMul_ofMul,
      bilinearPairingOfMatrix_xGen_yGen, zmodUnitHom_apply]
  right_inv f := by
    apply Additive.toMul.injective
    rw [toMul_ofMul]
    refine bilinearPairing_eq_of_xGen_yGen p _ _ fun i j ↦ ?_
    dsimp only
    rw [bilinearPairingOfMatrix_xGen_yGen, Matrix.of_apply, ← zmodUnitHom_apply,
      zmodUnitHom_unitPowPrimeToZMod]
  map_add' C₁ C₂ := by
    apply Additive.toMul.injective
    rw [toMul_add, toMul_ofMul, toMul_ofMul, toMul_ofMul]
    apply DFunLike.ext; intro a; apply DFunLike.ext; intro b
    simp only [MonoidHom.mul_apply, bilinearPairingOfMatrix_def, ← map_mul, ← ofAdd_add]
    congr 2
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

/-- Definitional unfolding of `bilinearPairingOfMatrixEquiv`. -/
theorem bilinearPairingOfMatrixEquiv_def (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    bilinearPairingOfMatrixEquiv p hr C = Additive.ofMul (bilinearPairingOfMatrix p hr C) := by
  rfl

/-- Evaluation of `bilinearPairingOfMatrixEquiv` on a matrix `C`. -/
@[simp] theorem bilinearPairingOfMatrixEquiv_apply (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    bilinearPairingOfMatrixEquiv p hr C = Additive.ofMul (bilinearPairingOfMatrix p hr C) := by
  rfl

/-- Recovery of generator pairing values from `(bilinearPairingOfMatrixEquiv p hr).symm`. -/
theorem zmodUnitHom_bilinearPairingOfMatrixEquiv_symm (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (f : Additive (G₁ p r →* G₂ p s →* ℂˣ))
    (i : Fin t) (j : Fin s) :
    zmodUnitHom p (Multiplicative.ofAdd ((bilinearPairingOfMatrixEquiv p hr).symm f i j)) =
      Additive.toMul f (xGen p r i) (yGen p s j) := by
  have h := congrArg
    (fun g : Additive (G₁ p r →* G₂ p s →* ℂˣ) ↦ Additive.toMul g (xGen p r i) (yGen p s j))
    ((bilinearPairingOfMatrixEquiv p hr).apply_symm_apply f)
  rw [bilinearPairingOfMatrixEquiv_apply, toMul_ofMul, bilinearPairingOfMatrix_xGen_yGen,
    ← zmodUnitHom_apply] at h
  exact h

/-- Explicit root-of-unity power evaluation of `(bilinearPairingOfMatrixEquiv p hr).symm` on
generators `xGen p r i` and `yGen p s j`. -/
theorem xi_pow_bilinearPairingOfMatrixEquiv_symm (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (f : Additive (G₁ p r →* G₂ p s →* ℂˣ))
    (i : Fin t) (j : Fin s) :
    xi p ^ ((bilinearPairingOfMatrixEquiv p hr).symm f i j).val =
      Additive.toMul f (xGen p r i) (yGen p s j) := by
  simpa only [zmodUnitHom_apply] using zmodUnitHom_bilinearPairingOfMatrixEquiv_symm p hr f i j

/-- Characterization of `(bilinearPairingOfMatrixEquiv p hr).symm` via values on `xGen` and
`yGen`. -/
theorem bilinearPairingOfMatrixEquiv_symm_eq_of_xGen_yGen (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (f : Additive (G₁ p r →* G₂ p s →* ℂˣ))
    (C : Matrix (Fin t) (Fin s) (ZMod p))
    (h : ∀ i j, zmodUnitHom p (Multiplicative.ofAdd (C i j)) =
      Additive.toMul f (xGen p r i) (yGen p s j)) :
    (bilinearPairingOfMatrixEquiv p hr).symm f = C := by
  rw [AddEquiv.symm_apply_eq, bilinearPairingOfMatrixEquiv_apply]
  apply Additive.toMul.injective
  rw [toMul_ofMul]
  refine bilinearPairing_eq_of_xGen_yGen p _ _ fun i j ↦ ?_
  rw [bilinearPairingOfMatrix_xGen_yGen, ← zmodUnitHom_apply, h i j]

private noncomputable def schurMultiplierBilinearEquivPairing (p : ℕ) {t s : ℕ}
    (r : Fin t → ℕ) :
    schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) ≃+ Additive (G₁ p r →* G₂ p s →* ℂˣ) where
  toFun c := directProductBilinearPair
    (trivialMulDistribMulAction_smul (G := G₁ p r × G₂ p s) (M := ℂˣ)) c.1
  invFun b := ⟨bilinearH2Hom
    (trivialMulDistribMulAction_smul (G := G₁ p r × G₂ p s) (M := ℂˣ)) b,
    (mem_schurMultiplierBilinear_iff ℂ (G₁ p r) (G₂ p s)).mpr
      ⟨Additive.toMul b, by rw [← bilinearH2Hom_apply, ofMul_toMul]⟩⟩
  left_inv c := by
    apply Subtype.ext; dsimp only
    obtain ⟨b, hb⟩ := (mem_schurMultiplierBilinear_iff ℂ (G₁ p r) (G₂ p s)).mp c.2
    have hc : directProductBilinearPair
        (trivialMulDistribMulAction_smul (G := G₁ p r × G₂ p s) (M := ℂˣ)) c.1 =
        Additive.ofMul b := by
      rw [← hb, directProductBilinearPair_cohomologyClass,
        FactorSet.bilinearPairing_bilinearFactorSet]
    rw [hc, bilinearH2Hom_apply, hb]
  right_inv b := directProductBilinearPair_bilinearH2Hom _ b
  map_add' c₁ c₂ := map_add _ c₁.1 c₂.1

/-- Additive isomorphism between the bilinear Schur multiplier `schurMultiplierBilinear ℂ (G₁ p r)
(G₂ p s)` and `Matrix (Fin t) (Fin s) (ZMod p)` (`\eqref{bilinea}`). -/
noncomputable def schurMultiplierBilinearMatrixEquiv (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) :
    schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) ≃+ Matrix (Fin t) (Fin s) (ZMod p) :=
  (schurMultiplierBilinearEquivPairing p r).trans (bilinearPairingOfMatrixEquiv p hr).symm

/-- Definitional unfolding of `schurMultiplierBilinearMatrixEquiv`. -/
theorem schurMultiplierBilinearMatrixEquiv_def (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
    schurMultiplierBilinearMatrixEquiv p hr c =
      (bilinearPairingOfMatrixEquiv p hr).symm
        (directProductBilinearPair
          (trivialMulDistribMulAction_smul (G := G₁ p r × G₂ p s) (M := ℂˣ)) c.1) := by
  rfl

/-- Evaluation of `schurMultiplierBilinearMatrixEquiv`. -/
@[simp] theorem schurMultiplierBilinearMatrixEquiv_apply (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
    schurMultiplierBilinearMatrixEquiv p hr c =
      (bilinearPairingOfMatrixEquiv p hr).symm
        (directProductBilinearPair
          (trivialMulDistribMulAction_smul (G := G₁ p r × G₂ p s) (M := ℂˣ)) c.1) := by
  rfl

/-- Evaluation of the inverse of `schurMultiplierBilinearMatrixEquiv` on `C` as the cohomology
class of `bilinearCocycleOfMatrix p hr C`. -/
@[simp] theorem coe_schurMultiplierBilinearMatrixEquiv_symm (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (((schurMultiplierBilinearMatrixEquiv p hr).symm C :
        schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
        schurMultiplier ℂ (AbelianPProd p r s)) =
      (IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr C)
        (trivialMulDistribMulAction_smul (G := AbelianPProd p r s)
          (M := ℂˣ))).cohomologyClass := by
  change (bilinearH2Hom (trivialMulDistribMulAction_smul (G := G₁ p r × G₂ p s) (M := ℂˣ))
    (bilinearPairingOfMatrixEquiv p hr C)) = _
  rw [bilinearPairingOfMatrixEquiv_apply, bilinearH2Hom_apply]
  congr 1; ext ⟨g, h⟩
  simp [FactorSet.bilinearFactorSet_def, IsFactorSet.toFactorSet_apply,
    bilinearCocycleOfMatrix_def]

/-- The unique `t × s` matrix over `ZMod p` representing a bilinear cocycle `α` up to
cohomology. -/
noncomputable def bilinearMatrixOfCocycle (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) : Matrix (Fin t) (Fin s) (ZMod p) :=
  schurMultiplierBilinearMatrixEquiv p hr
    ⟨(IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass,
      (isBilinearCocycle_def (G₁ p r) (G₂ p s) α).mp hα⟩

/-- Definitional unfolding of `bilinearMatrixOfCocycle`. -/
theorem bilinearMatrixOfCocycle_def (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    bilinearMatrixOfCocycle p hr hα =
      schurMultiplierBilinearMatrixEquiv p hr
        ⟨(IsFactorSet.toFactorSet α
          (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass,
          (isBilinearCocycle_def (G₁ p r) (G₂ p s) α).mp hα⟩ := by
  rfl

/-- Cohomology class equality between `α` and `bilinearCocycleOfMatrix p hr
(bilinearMatrixOfCocycle p hr hα)`. -/
theorem cohomologyClass_eq_bilinearCocycleOfMatrix (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    (IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
    (IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr (bilinearMatrixOfCocycle p hr hα))
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s)
        (M := ℂˣ))).cohomologyClass := by
  let c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) :=
    ⟨(IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass,
      (isBilinearCocycle_def (G₁ p r) (G₂ p s) α).mp hα⟩
  have hsymm : (((schurMultiplierBilinearMatrixEquiv p hr).symm
      (schurMultiplierBilinearMatrixEquiv p hr c) :
      schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
      schurMultiplier ℂ (AbelianPProd p r s)) = c.1 :=
    congrArg Subtype.val ((schurMultiplierBilinearMatrixEquiv p hr).symm_apply_apply c)
  rw [coe_schurMultiplierBilinearMatrixEquiv_symm] at hsymm
  exact hsymm.symm

/-- Every bilinear `2`-cocycle `α` on `AbelianPProd p r s` is cohomologous to
`bilinearCocycleOfMatrix p hr C` for a unique matrix `C : Matrix (Fin t) (Fin s) (ZMod p)`. -/
theorem existsUnique_bilinearMatrix_of_isBilinearCocycle (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    (α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ) [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    ∃! C : Matrix (Fin t) (Fin s) (ZMod p),
      (IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr C)
        (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass =
      (IsFactorSet.toFactorSet α
        (trivialMulDistribMulAction_smul (G := AbelianPProd p r s)
          (M := ℂˣ))).cohomologyClass := by
  refine ⟨bilinearMatrixOfCocycle p hr hα,
    (cohomologyClass_eq_bilinearCocycleOfMatrix p hr hα).symm, fun C' hC' ↦ ?_⟩
  let c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) :=
    ⟨(IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass,
      (isBilinearCocycle_def (G₁ p r) (G₂ p s) α).mp hα⟩
  have hsub : (schurMultiplierBilinearMatrixEquiv p hr).symm C' = c := by
    apply Subtype.ext; rw [coe_schurMultiplierBilinearMatrixEquiv_symm]; exact hC'
  exact (AddEquiv.symm_apply_eq (schurMultiplierBilinearMatrixEquiv p hr)).mp hsub

/-- Recovery of `C` from `bilinearMatrixOfCocycle` applied to `bilinearCocycleOfMatrix p hr C`. -/
@[simp] theorem bilinearMatrixOfCocycle_bilinearCocycleOfMatrix (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    bilinearMatrixOfCocycle p hr (isBilinearCocycle_bilinearCocycleOfMatrix p hr C) = C := by
  rw [bilinearMatrixOfCocycle_def]
  have hsub : (⟨(IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr C)
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))).cohomologyClass,
      (isBilinearCocycle_def (G₁ p r) (G₂ p s) (bilinearCocycleOfMatrix p hr C)).mp
        (isBilinearCocycle_bilinearCocycleOfMatrix p hr C)⟩ :
      schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) =
      (schurMultiplierBilinearMatrixEquiv p hr).symm C :=
    Subtype.ext (coe_schurMultiplierBilinearMatrixEquiv_symm p hr C).symm
  rw [hsub, (schurMultiplierBilinearMatrixEquiv p hr).apply_symm_apply]

/-- Skew pairing equality between `α` and its canonical matrix representative
`bilinearCocycleOfMatrix p hr (bilinearMatrixOfCocycle p hr hα)`. -/
theorem skewPairing_eq_bilinearCocycleOfMatrix (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    skewPairing α =
      skewPairing (bilinearCocycleOfMatrix p hr (bilinearMatrixOfCocycle p hr hα)) := by
  have h := FactorSet.skewPairing_eq_of_cohomologyClass_eq
    (cohomologyClass_eq_bilinearCocycleOfMatrix p hr hα)
  have h1 : Function.curry ⇑(IsFactorSet.toFactorSet α
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))) = α :=
    funext fun x ↦ funext fun y ↦ by rw [Function.curry_apply, IsFactorSet.toFactorSet_apply]
  have h2 : Function.curry ⇑(IsFactorSet.toFactorSet
      (bilinearCocycleOfMatrix p hr (bilinearMatrixOfCocycle p hr hα))
      (trivialMulDistribMulAction_smul (G := AbelianPProd p r s) (M := ℂˣ))) =
      bilinearCocycleOfMatrix p hr (bilinearMatrixOfCocycle p hr hα) :=
    funext fun x ↦ funext fun y ↦ by rw [Function.curry_apply, IsFactorSet.toFactorSet_apply]
  rw [h1, h2] at h
  exact h

/-- Equality of skew-pairing radicals for any bilinear cocycle `α` and its matrix cocycle
representative. -/
theorem skewPairingRadical_eq_bilinearCocycleOfMatrix (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    skewPairingRadical α =
      skewPairingRadical (bilinearCocycleOfMatrix p hr (bilinearMatrixOfCocycle p hr hα)) := by
  ext g
  simp only [mem_skewPairingRadical, skewPairing_eq_bilinearCocycleOfMatrix p hr hα]

/-- Exact count `p ^ (s * t)` of bilinear cohomology classes in `H²(G₁ × G₂, ℂˣ)`. -/
theorem natCard_schurMultiplierBilinear_abelianPProd (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Nat.card (schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) = p ^ (s * t) := by
  rw [Nat.card_congr (schurMultiplierBilinearMatrixEquiv p hr).toEquiv]
  change Nat.card (Fin t → Fin s → ZMod p) = p ^ (s * t)
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm]

end BilinearMatrixClassification

/-! ### 2. Fact 1: Skew-Symmetric Block Matrix Correspondence -/

section Fact1

/-- Additive homomorphism `C ↦ skewBlockMatrix C` sending `t × s` matrices over `ZMod p` to
`(t + s) × (t + s)` skew-symmetric block matrices. -/
def skewBlockMatrixAddHom (p t s : ℕ) :
    Matrix (Fin t) (Fin s) (ZMod p) →+ Matrix (Fin t ⊕ Fin s) (Fin t ⊕ Fin s) (ZMod p) where
  toFun C := skewBlockMatrix C
  map_zero' := by ext a b; rcases a with i | j <;> rcases b with i' | j' <;> simp
  map_add' C₁ C₂ := by
    ext a b; rcases a with i | j <;> rcases b with i' | j' <;> simp [add_comm]

/-- Definitional unfolding of `skewBlockMatrixAddHom`. -/
theorem skewBlockMatrixAddHom_def (p t s : ℕ) :
    (skewBlockMatrixAddHom p t s :
        Matrix (Fin t) (Fin s) (ZMod p) → Matrix (Fin t ⊕ Fin s) (Fin t ⊕ Fin s) (ZMod p)) =
      skewBlockMatrix := by
  rfl

/-- Evaluation of `skewBlockMatrixAddHom`. -/
@[simp] theorem skewBlockMatrixAddHom_apply (p t s : ℕ) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    skewBlockMatrixAddHom p t s C = skewBlockMatrix C := by
  rfl

/-- `skewBlockMatrix` is injective: `A_α` uniquely determines `A_{1α}`. -/
theorem skewBlockMatrix_injective {p t s : ℕ} :
    Function.Injective (skewBlockMatrix (p := p) (t := t) (s := s)) := by
  intro C₁ C₂ h
  ext i j
  have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
  simpa only [skewBlockMatrix_inl_inr] using hij

/-- Membership in the range of `skewBlockMatrixAddHom p t s`. -/
theorem mem_range_skewBlockMatrixAddHom_iff {p t s : ℕ}
    {M : Matrix (Fin t ⊕ Fin s) (Fin t ⊕ Fin s) (ZMod p)} :
    M ∈ (skewBlockMatrixAddHom p t s).range ↔
      ∃ C : Matrix (Fin t) (Fin s) (ZMod p), skewBlockMatrix C = M :=
  Iff.rfl

/-- **Fact 1**: the bilinear cohomology subgroup `schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)` is
additively isomorphic to the space of `(t + s) × (t + s)` skew-block matrices `A_α`. -/
noncomputable def schurMultiplierBilinearSkewEquiv (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) :
    schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s) ≃+ (skewBlockMatrixAddHom p t s).range :=
  (schurMultiplierBilinearMatrixEquiv p hr).trans
    (AddEquiv.ofBijective
      ((skewBlockMatrixAddHom p t s).codRestrict (skewBlockMatrixAddHom p t s).range
        fun C ↦ ⟨C, by rfl⟩)
      ⟨fun _ _ h ↦ skewBlockMatrix_injective (congrArg Subtype.val h),
        fun ⟨_, C, hC⟩ ↦ ⟨C, Subtype.ext hC⟩⟩)

/-- Definitional unfolding of `schurMultiplierBilinearSkewEquiv`. -/
theorem schurMultiplierBilinearSkewEquiv_def (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
    (schurMultiplierBilinearSkewEquiv p hr c :
        Matrix (Fin t ⊕ Fin s) (Fin t ⊕ Fin s) (ZMod p)) =
      skewBlockMatrix (schurMultiplierBilinearMatrixEquiv p hr c) := by
  rfl

/-- Forward evaluation of `schurMultiplierBilinearSkewEquiv`. -/
@[simp] theorem coe_schurMultiplierBilinearSkewEquiv_apply (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (c : schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
    (schurMultiplierBilinearSkewEquiv p hr c :
        Matrix (Fin t ⊕ Fin s) (Fin t ⊕ Fin s) (ZMod p)) =
      skewBlockMatrix (schurMultiplierBilinearMatrixEquiv p hr c) := by
  rfl

/-- Inverse evaluation of `schurMultiplierBilinearSkewEquiv` on `⟨skewBlockMatrix C, _⟩`. -/
@[simp] theorem coe_schurMultiplierBilinearSkewEquiv_symm (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (((schurMultiplierBilinearSkewEquiv p hr).symm ⟨skewBlockMatrix C, C, by rfl⟩ :
        schurMultiplierBilinear ℂ (G₁ p r) (G₂ p s)) :
        schurMultiplier ℂ (AbelianPProd p r s)) =
      (IsFactorSet.toFactorSet (bilinearCocycleOfMatrix p hr C)
        (trivialMulDistribMulAction_smul (G := AbelianPProd p r s)
          (M := ℂˣ))).cohomologyClass := by
  have hsymm : (schurMultiplierBilinearSkewEquiv p hr).symm ⟨skewBlockMatrix C, C, by rfl⟩ =
      (schurMultiplierBilinearMatrixEquiv p hr).symm C := by
    rw [AddEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [coe_schurMultiplierBilinearSkewEquiv_apply,
      (schurMultiplierBilinearMatrixEquiv p hr).apply_symm_apply]
  rw [hsymm, coe_schurMultiplierBilinearMatrixEquiv_symm]

end Fact1

/-! ### 3. Fact 2 and the Radical Subgroup `G₀` -/

section Fact2AndRadical

/-- Canonical coordinate quotient homomorphism `AbelianPProd p r s →* Multiplicative (Fin t ⊕
Fin s → ZMod p)` reducing each `G₁`-coordinate modulo `p` and reading each `G₂`-coordinate. -/
def coordHom (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) :
    AbelianPProd p r s →* Multiplicative (Fin t ⊕ Fin s → ZMod p) where
  toFun g := Multiplicative.ofAdd
    (Sum.elim (fun i ↦ castToZModP p (hr i) (g.1 i).toAdd) (fun j ↦ (g.2 j).toAdd))
  map_one' := by
    apply Multiplicative.toAdd.injective; ext x; rcases x with i | j <;> simp
  map_mul' g h := by
    rw [← ofAdd_add]; apply Multiplicative.toAdd.injective; ext x; rcases x with i | j <;> simp

/-- Definitional unfolding of `coordHom`. -/
theorem coordHom_def (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    (g : AbelianPProd p r s) :
    coordHom p hr g = Multiplicative.ofAdd
      (Sum.elim (fun i ↦ castToZModP p (hr i) (g.1 i).toAdd) (fun j ↦ (g.2 j).toAdd)) := by
  rfl

/-- Evaluation of `coordHom p hr` on a pair `(a, b)`. -/
@[simp] theorem coordHom_apply (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (a : G₁ p r) (b : G₂ p s) :
    coordHom p hr (a, b) = Multiplicative.ofAdd
      (Sum.elim (fun i ↦ castToZModP p (hr i) (a i).toAdd) (fun j ↦ (b j).toAdd)) := by
  rfl

/-- Surjectivity of `coordHom p hr`. -/
theorem coordHom_surjective (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) :
    Function.Surjective (coordHom p (s := s) hr) := by
  intro w
  let v := w.toAdd
  refine ⟨(fun i ↦ Multiplicative.ofAdd ((v (Sum.inl i)).val : ZMod (p ^ r i)),
      fun j ↦ Multiplicative.ofAdd (v (Sum.inr j))), ?_⟩
  apply Multiplicative.toAdd.injective; ext x
  rcases x with i | j <;> simp [castToZModP_def, v]

/-- Evaluation of `(coordHom p hr _).toAdd` on generator products `(∏ i, xGen p r i ^ m i, ∏ j,
yGen p s j ^ k j)`. -/
theorem toAdd_coordHom_prod_pow (p : ℕ) {t s : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (m : Fin t → ℕ) (k : Fin s → ℕ) :
    (coordHom p hr (∏ i : Fin t, xGen p r i ^ m i, ∏ j : Fin s, yGen p s j ^ k j)).toAdd =
      Sum.elim (fun i ↦ (m i : ZMod p)) (fun j ↦ (k j : ZMod p)) := by
  rw [coordHom_apply, toAdd_ofAdd]
  ext x
  rcases x with i₀ | j₀
  · simp only [Sum.elim_inl]
    rw [Finset.prod_apply, Finset.prod_eq_single i₀
      (fun i _ hii₀ ↦ by simp [xGen_apply, hii₀.symm])
      (fun hi₀ ↦ (hi₀ (Finset.mem_univ i₀)).elim)]
    simp [xGen_apply, ← ofAdd_nsmul, castToZModP_def]
  · simp only [Sum.elim_inr]
    rw [Finset.prod_apply, Finset.prod_eq_single j₀
      (fun j _ hjj₀ ↦ by simp [yGen_apply, hjj₀.symm])
      (fun hj₀ ↦ (hj₀ (Finset.mem_univ j₀)).elim)]
    simp [yGen_apply, ← ofAdd_nsmul]

/-- Subgroup `S = ⟨x_1^p⟩ × ⋯ × ⟨x_t^p⟩` of `G₁ p r`. -/
def pPowSubgroupG₁ (p : ℕ) {t : ℕ} (r : Fin t → ℕ) : Subgroup (G₁ p r) :=
  Subgroup.pi Set.univ fun i ↦ Subgroup.zpowers ((xGen p r i ^ p) i)

/-- Definitional unfolding of `pPowSubgroupG₁`. -/
theorem pPowSubgroupG₁_def (p : ℕ) {t : ℕ} (r : Fin t → ℕ) :
    pPowSubgroupG₁ p r = Subgroup.pi Set.univ fun i ↦ Subgroup.zpowers ((xGen p r i ^ p) i) := by
  rfl

/-- Membership in `pPowSubgroupG₁ p r` holds iff every coordinate vanishes modulo `p`. -/
@[simp] theorem mem_pPowSubgroupG₁_iff (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) {a : G₁ p r} :
    a ∈ pPowSubgroupG₁ p r ↔ ∀ i, castToZModP p (hr i) (a i).toAdd = 0 := by
  rw [pPowSubgroupG₁_def, Subgroup.mem_pi]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (h i (Set.mem_univ i))
    rw [← hz]
    simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, ← ofAdd_zsmul, toAdd_ofAdd,
      nsmul_eq_mul, mul_one, zsmul_eq_mul, map_mul, map_intCast, map_natCast,
      ZMod.natCast_self, mul_zero]
  · have hval : ((a i).toAdd.val : ZMod p) = 0 := by
      have hi := h i
      rwa [← ZMod.natCast_zmod_val (a i).toAdd, castToZModP_natCast] at hi
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (a i).toAdd.val p).mp hval
    refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), Multiplicative.toAdd.injective ?_⟩
    rw [← ofAdd_toAdd ((xGen p r i ^ p) i), ← ofAdd_zsmul, toAdd_ofAdd]
    calc
      (k : ℤ) • ((xGen p r i ^ p) i).toAdd
          = (k : ZMod (p ^ r i)) * (p : ZMod (p ^ r i)) := by
            simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, toAdd_ofAdd,
              zsmul_eq_mul, Int.cast_natCast, nsmul_eq_mul, mul_one]
      _ = ((p * k : ℕ) : ZMod (p ^ r i)) := by push_cast; ring
      _ = (a i).toAdd := by rw [← hk, ZMod.natCast_zmod_val]

/-- Every `p`-th power generator `xGen p r i ^ p` belongs to `pPowSubgroupG₁ p r`. -/
theorem xGen_pow_mem_pPowSubgroupG₁ (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ}
    (hr : ∀ i, 1 ≤ r i) (i : Fin t) :
    xGen p r i ^ p ∈ pPowSubgroupG₁ p r := by
  rw [mem_pPowSubgroupG₁_iff p hr]
  intro j; simp only [Pi.pow_apply, xGen_apply]; split_ifs
  · simp [← ofAdd_nsmul, castToZModP_def]
  · simp

/-- The kernel of `coordHom p hr` equals `pPowSubgroupG₁ p r × ⊥`. -/
theorem ker_coordHom (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) :
    (coordHom p hr).ker = Subgroup.prod (pPowSubgroupG₁ p r) (⊥ : Subgroup (G₂ p s)) := by
  ext ⟨a, b⟩
  simp only [MonoidHom.mem_ker, coordHom_apply, ofAdd_eq_one, Subgroup.mem_prod,
    mem_pPowSubgroupG₁_iff p hr, Subgroup.mem_bot]
  constructor
  · intro h
    exact ⟨fun i ↦ congrFun h (Sum.inl i),
      funext fun j ↦ Multiplicative.toAdd.injective (by simpa using congrFun h (Sum.inr j))⟩
  · rintro ⟨ha, rfl⟩
    ext x; rcases x with i | j <;> simp [ha]

private theorem dotProduct_skewBlockMatrix_mulVec {p t s : ℕ}
    (C : Matrix (Fin t) (Fin s) (ZMod p)) (m m' : Fin t → ZMod p) (k k' : Fin s → ZMod p) :
    dotProduct (Sum.elim m' k') (skewBlockMatrix C *ᵥ Sum.elim m k) =
      (∑ i : Fin t, ∑ j : Fin s, m' i * C i j * k j) -
        ∑ i : Fin t, ∑ j : Fin s, m i * C i j * k' j := by
  rw [dotProduct, Fintype.sum_sum_type]
  have hL : (∑ i : Fin t, Sum.elim m' k' (Sum.inl i) *
      (skewBlockMatrix C *ᵥ Sum.elim m k) (Sum.inl i)) =
      ∑ i : Fin t, ∑ j : Fin s, m' i * C i j * k j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Sum.elim_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      skewBlockMatrix_inl_inl, zero_mul, Finset.sum_const_zero, zero_add,
      skewBlockMatrix_inl_inr, Sum.elim_inr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : (∑ j : Fin s, Sum.elim m' k' (Sum.inr j) *
      (skewBlockMatrix C *ᵥ Sum.elim m k) (Sum.inr j)) =
      -∑ i : Fin t, ∑ j : Fin s, m i * C i j * k' j := by
    have hR' : (∑ j : Fin s, Sum.elim m' k' (Sum.inr j) *
        (skewBlockMatrix C *ᵥ Sum.elim m k) (Sum.inr j)) =
        ∑ j : Fin s, -(∑ i : Fin t, m i * C i j * k' j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        skewBlockMatrix_inr_inl, skewBlockMatrix_inr_inr, zero_mul, Finset.sum_const_zero,
        add_zero, Sum.elim_inl, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, mul_neg, neg_inj]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hR', Finset.sum_neg_distrib, Finset.sum_comm]
  rw [hL, hR, sub_eq_add_neg]

/-- Characterization of the radical `G₀ = skewPairingRadical (bilinearCocycleOfMatrix p hr C)`
as the kernel of `v ↦ skewBlockMatrix C *ᵥ v` composed with `coordHom p hr`. -/
theorem mem_skewPairingRadical_bilinearCocycleOfMatrix_iff (p : ℕ) [NeZero p] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    {g : AbelianPProd p r s} :
    g ∈ skewPairingRadical (bilinearCocycleOfMatrix p hr C) ↔
      skewBlockMatrix C *ᵥ (coordHom p hr g).toAdd = 0 := by
  rcases g with ⟨a, b⟩
  rw [mem_skewPairingRadical]
  have hskew : (∀ x : AbelianPProd p r s,
      skewPairing (bilinearCocycleOfMatrix p hr C) x (a, b) = 1) ↔
      (∀ (a' : G₁ p r) (b' : G₂ p s),
        dotProduct (coordHom p hr (a', b')).toAdd
          (skewBlockMatrix C *ᵥ (coordHom p hr (a, b)).toAdd) = 0) := by
    refine ⟨fun h a' b' ↦ ?_, fun h ⟨a', b'⟩ ↦ ?_⟩
    · have h1 := h (a', b')
      rw [skewPairing_swap, inv_eq_one, skewPairing_bilinearCocycleOfMatrix,
        zmodUnitHom_eq_one_iff, ofAdd_eq_one] at h1
      simpa only [coordHom_apply, toAdd_ofAdd, dotProduct_skewBlockMatrix_mulVec] using h1
    · rw [skewPairing_swap, inv_eq_one, skewPairing_bilinearCocycleOfMatrix,
        zmodUnitHom_eq_one_iff, ofAdd_eq_one]
      simpa only [coordHom_apply, toAdd_ofAdd, dotProduct_skewBlockMatrix_mulVec] using h a' b'
  rw [hskew]
  constructor
  · intro h; ext x
    obtain ⟨⟨a', b'⟩, hg'⟩ := coordHom_surjective p hr (Multiplicative.ofAdd (Pi.single x 1))
    have hdot := h a' b'
    rwa [hg', toAdd_ofAdd, single_dotProduct, one_mul] at hdot
  · intro h a' b'; rw [h, dotProduct_zero]

/-- For every bilinear `2`-cocycle `α` on `AbelianPProd p r s`, `⟨x_1^p⟩ × ⋯ × ⟨x_t^p⟩` lies in
the radical `G₀`. -/
theorem pPowSubgroupG₁_prod_bot_le_skewPairingRadical (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    Subgroup.prod (pPowSubgroupG₁ p r) (⊥ : Subgroup (G₂ p s)) ≤ skewPairingRadical α := by
  intro g hg
  rw [skewPairingRadical_eq_bilinearCocycleOfMatrix p hr hα,
    mem_skewPairingRadical_bilinearCocycleOfMatrix_iff]
  rw [← ker_coordHom p hr, MonoidHom.mem_ker] at hg
  rw [hg, toAdd_one, Matrix.mulVec_zero]

/-- **Fact 2**: `(∏ i, x_i^{m_i}, ∏ j, y_j^{k_j})` is `α`-regular for
`bilinearCocycleOfMatrix p hr C` iff `A_α b = 0 (mod p)` (`b = [m₁, ..., m_t, k₁, ..., k_s]`). -/
theorem isAlphaRegular_bilinearCocycleOfMatrix_prod_pow_iff (p : ℕ) [NeZero p] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p))
    (m : Fin t → ℕ) (k : Fin s → ℕ) :
    IsAlphaRegular (bilinearCocycleOfMatrix p hr C)
        (∏ i : Fin t, xGen p r i ^ m i, ∏ j : Fin s, yGen p s j ^ k j) ↔
      skewBlockMatrix C *ᵥ
        Sum.elim (fun i ↦ (m i : ZMod p)) (fun j ↦ (k j : ZMod p)) = 0 := by
  rw [← mem_skewPairingRadical_iff_isAlphaRegular,
    mem_skewPairingRadical_bilinearCocycleOfMatrix_iff, toAdd_coordHom_prod_pow]

/-- **Fact 2** for an arbitrary bilinear `2`-cocycle `α`: `(∏ i, x_i^{m_i}, ∏ j, y_j^{k_j})` is
`α`-regular iff `A_α b = 0 (mod p)` (`A_α = skewBlockMatrix (bilinearMatrixOfCocycle ...)`). -/
theorem isAlphaRegular_of_isBilinearCocycle_prod_pow_iff (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) (m : Fin t → ℕ) (k : Fin s → ℕ) :
    IsAlphaRegular α (∏ i : Fin t, xGen p r i ^ m i, ∏ j : Fin s, yGen p s j ^ k j) ↔
      skewBlockMatrix (bilinearMatrixOfCocycle p hr hα) *ᵥ
        Sum.elim (fun i ↦ (m i : ZMod p)) (fun j ↦ (k j : ZMod p)) = 0 := by
  rw [← mem_skewPairingRadical_iff_isAlphaRegular,
    skewPairingRadical_eq_bilinearCocycleOfMatrix p hr hα,
    mem_skewPairingRadical_iff_isAlphaRegular]
  exact isAlphaRegular_bilinearCocycleOfMatrix_prod_pow_iff p hr
    (bilinearMatrixOfCocycle p hr hα) m k

end Fact2AndRadical

/-! ### 4. Rank, Radical Index, Irreducible Degree, and Classification Theorem -/

section RankAndClassification

/-- Rank of a skew-symmetric block matrix `fromBlocks 0 C (-Cᵀ) 0` over any field `F`: its rank
equals `2 * C.rank`. -/
theorem rank_fromBlocks_skew {F : Type*} [Field F] {t s : ℕ} (C : Matrix (Fin t) (Fin s) F) :
    (Matrix.fromBlocks (0 : Matrix (Fin t) (Fin t) F) C (-Cᵀ)
      (0 : Matrix (Fin s) (Fin s) F)).rank = 2 * C.rank := by
  let B : Matrix (Fin t ⊕ Fin s) (Fin t ⊕ Fin s) F := Matrix.fromBlocks 0 C (-Cᵀ) 0
  have hmulVec (v : Fin t ⊕ Fin s → F) :
      B *ᵥ v = Sum.elim (C *ᵥ (v ∘ Sum.inr)) (-(Cᵀ *ᵥ (v ∘ Sum.inl))) := by
    ext x; rcases x with i | j
    · simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  let eKer : LinearMap.ker B.mulVecLin ≃ₗ[F]
      LinearMap.ker Cᵀ.mulVecLin × LinearMap.ker C.mulVecLin :=
    { toFun := fun ⟨v, hv⟩ ↦
        (⟨v ∘ Sum.inl, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          have hv0 : B *ᵥ v = 0 := LinearMap.mem_ker.mp hv
          rw [hmulVec v] at hv0
          ext j; simpa using neg_eq_zero.mp (congrFun hv0 (Sum.inr j))⟩,
         ⟨v ∘ Sum.inr, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          have hv0 : B *ᵥ v = 0 := LinearMap.mem_ker.mp hv
          rw [hmulVec v] at hv0
          ext i; simpa using congrFun hv0 (Sum.inl i)⟩)
      invFun := fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ ↦
        ⟨Sum.elim v₁ v₂, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmulVec]
          have h1 : Cᵀ *ᵥ v₁ = 0 := LinearMap.mem_ker.mp hv₁
          have h2 : C *ᵥ v₂ = 0 := LinearMap.mem_ker.mp hv₂
          ext x; rcases x with i | j
          · simpa using congrFun h2 i
          · simpa using neg_eq_zero.mpr (congrFun h1 j)⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (by ext x; rcases x with i | j <;> rfl)
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hker : Module.finrank F (LinearMap.ker B.mulVecLin) =
      Module.finrank F (LinearMap.ker Cᵀ.mulVecLin) +
        Module.finrank F (LinearMap.ker C.mulVecLin) := by
    rw [eKer.finrank_eq, Module.finrank_prod]
  have hB := B.mulVecLin.finrank_range_add_finrank_ker
  have hC := C.mulVecLin.finrank_range_add_finrank_ker
  have hCt := Cᵀ.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at hB hC hCt
  change B.rank = 2 * C.rank
  have hrankB : B.rank = Module.finrank F (LinearMap.range B.mulVecLin) := rfl
  have hrankC : C.rank = Module.finrank F (LinearMap.range C.mulVecLin) := rfl
  have hrankCt : Cᵀ.rank = Module.finrank F (LinearMap.range Cᵀ.mulVecLin) := rfl
  have hCt_eq : Cᵀ.rank = C.rank := Matrix.rank_transpose C
  omega

/-- Rank of `skewBlockMatrix C` over `ZMod p` equals `2 * C.rank`. -/
theorem rank_skewBlockMatrix {p t s : ℕ} [Fact p.Prime] (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (skewBlockMatrix C).rank = 2 * C.rank := by
  rw [skewBlockMatrix_def]
  exact rank_fromBlocks_skew C

/-- Index of the radical subgroup `G₀ = skewPairingRadical (bilinearCocycleOfMatrix p hr C)`
equals `p ^ (2 * C.rank)`. -/
theorem index_skewPairingRadical_bilinearCocycleOfMatrix (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (skewPairingRadical (bilinearCocycleOfMatrix p hr C)).index = p ^ (2 * C.rank) := by
  let Φ : AbelianPProd p r s →* Multiplicative (Fin t ⊕ Fin s → ZMod p) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (skewBlockMatrix C *ᵥ (coordHom p hr g).toAdd)
      map_one' := by simp
      map_mul' := fun g h ↦ by rw [map_mul, toAdd_mul, Matrix.mulVec_add, ofAdd_add] }
  have hker : Φ.ker = skewPairingRadical (bilinearCocycleOfMatrix p hr C) := by
    ext g
    rw [MonoidHom.mem_ker, mem_skewPairingRadical_bilinearCocycleOfMatrix_iff]
    change Multiplicative.ofAdd (skewBlockMatrix C *ᵥ (coordHom p hr g).toAdd) = 1 ↔ _
    rw [ofAdd_eq_one]
  have hrange : Φ.range ≃* Multiplicative (LinearMap.range (skewBlockMatrix C).mulVecLin) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ⟨x.1.toAdd, by
        obtain ⟨g, hg⟩ := x.2
        refine ⟨(coordHom p hr g).toAdd, ?_⟩
        change skewBlockMatrix C *ᵥ (coordHom p hr g).toAdd = x.1.toAdd
        rw [← hg]; rfl⟩
      invFun := fun y ↦ ⟨Multiplicative.ofAdd y.toAdd.1, by
        obtain ⟨v, hv⟩ := y.toAdd.2
        obtain ⟨g, hg⟩ := coordHom_surjective p hr (Multiplicative.ofAdd v)
        refine ⟨g, Multiplicative.toAdd.injective ?_⟩
        change skewBlockMatrix C *ᵥ (coordHom p hr g).toAdd = y.toAdd.1
        rw [hg, toAdd_ofAdd]; exact hv⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Multiplicative.toAdd.injective (Subtype.ext (by simp))
      map_mul' := fun _ _ ↦ Multiplicative.toAdd.injective (Subtype.ext (by simp [toAdd_mul])) }
  rw [← hker, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv,
    Nat.card_congr hrange.toEquiv, Nat.card_congr Multiplicative.toAdd]
  let V := LinearMap.range (skewBlockMatrix C).mulVecLin
  let b := Module.finBasis (ZMod p) V
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]
  have hdim : Module.finrank (ZMod p) V = (skewBlockMatrix C).rank := rfl
  rw [hdim, rank_skewBlockMatrix]

/-- Cardinality of `G₀ = skewPairingRadical (bilinearCocycleOfMatrix p hr C)`. -/
theorem natCard_skewPairingRadical_bilinearCocycleOfMatrix (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    Nat.card (skewPairingRadical (bilinearCocycleOfMatrix p hr C)) =
      Nat.card (AbelianPProd p r s) / p ^ (2 * C.rank) := by
  have hmul := Subgroup.index_mul_card (skewPairingRadical (bilinearCocycleOfMatrix p hr C))
  rw [index_skewPairingRadical_bilinearCocycleOfMatrix] at hmul
  exact Nat.eq_div_of_mul_eq_right (pow_pos (Nat.Prime.pos Fact.out) _).ne' hmul

/-- Degree formula for irreducible projective representations of `bilinearCocycleOfMatrix p hr C`:
every irreducible `α`-representation `ρ` on `V` has `Module.finrank ℂ V = p ^ C.rank`. -/
theorem finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix {V : Type*}
    (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) [AddCommGroup V] [Module ℂ V]
    {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V}
    (hρ : IsProjectiveRep ρ (bilinearCocycleOfMatrix p hr C))
    (hirr : IsIrreducibleProjectiveRep ρ) :
    Module.finrank ℂ V = p ^ C.rank := by
  have _ : Module.Finite ℂ V := module_finite_of_isIrreducibleProjectiveRep hρ hirr
  have hsq := finrank_sq_eq_index_skewPairingRadical hρ hirr
  have hidx : (let _ := hρ.isFactorSet;
      skewPairingRadical (bilinearCocycleOfMatrix p hr C)).index =
      p ^ (2 * C.rank) := by
    convert index_skewPairingRadical_bilinearCocycleOfMatrix p hr C
  rw [hidx, mul_comm 2 C.rank, pow_mul] at hsq
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

/-- Exact count of linear-equivalence classes of irreducible `α`-representations for
`bilinearCocycleOfMatrix p hr C`: it equals `Nat.card (skewPairingRadical ...)`. -/
theorem natCard_simpleSubmoduleClasses_bilinearCocycleOfMatrix (p : ℕ) [Fact p.Prime]
    {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    Nat.card (SimpleSubmoduleClasses
        (twistedMonoidAlgebra ℂ (AbelianPProd p r s) (bilinearCocycleOfMatrix p hr C))
        (twistedMonoidAlgebra ℂ (AbelianPProd p r s) (bilinearCocycleOfMatrix p hr C))) =
      Nat.card (skewPairingRadical (bilinearCocycleOfMatrix p hr C)) :=
  natCard_simpleSubmoduleClasses_twistedMonoidAlgebra (bilinearCocycleOfMatrix p hr C)
    (natCard_AbelianPProd_cast_ne_zero p r s)

/-- Radical index for an arbitrary bilinear `2`-cocycle `α`. -/
theorem index_skewPairingRadical_of_isBilinearCocycle (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    (skewPairingRadical α).index = p ^ (2 * (bilinearMatrixOfCocycle p hr hα).rank) := by
  rw [skewPairingRadical_eq_bilinearCocycleOfMatrix p hr hα]
  exact index_skewPairingRadical_bilinearCocycleOfMatrix p hr (bilinearMatrixOfCocycle p hr hα)

/-- Radical cardinality for an arbitrary bilinear `2`-cocycle `α`. -/
theorem natCard_skewPairingRadical_of_isBilinearCocycle (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    Nat.card (skewPairingRadical α) =
      Nat.card (AbelianPProd p r s) / p ^ (2 * (bilinearMatrixOfCocycle p hr hα).rank) := by
  rw [skewPairingRadical_eq_bilinearCocycleOfMatrix p hr hα]
  exact natCard_skewPairingRadical_bilinearCocycleOfMatrix p hr (bilinearMatrixOfCocycle p hr hα)

/-- Irreducible degree formula for an arbitrary bilinear `2`-cocycle `α`. -/
theorem finrank_eq_of_isIrreducibleProjectiveRep_of_isBilinearCocycle {V : Type*}
    (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) [AddCommGroup V] [Module ℂ V]
    {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V} (hρ : IsProjectiveRep ρ α)
    (hirr : IsIrreducibleProjectiveRep ρ) :
    Module.finrank ℂ V = p ^ (bilinearMatrixOfCocycle p hr hα).rank := by
  have _ : Module.Finite ℂ V := module_finite_of_isIrreducibleProjectiveRep hρ hirr
  have hsq := finrank_sq_eq_index_skewPairingRadical hρ hirr
  have hidx : (let _ := hρ.isFactorSet; skewPairingRadical α).index =
      p ^ (2 * (bilinearMatrixOfCocycle p hr hα).rank) := by
    convert index_skewPairingRadical_of_isBilinearCocycle p hr hα
  rw [hidx, mul_comm 2 _, pow_mul] at hsq
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

/-- Count of simple module classes for an arbitrary `2`-cocycle `α` on `AbelianPProd p r s`. -/
theorem natCard_simpleSubmoduleClasses_abelianPProd (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α] :
    Nat.card (SimpleSubmoduleClasses
        (twistedMonoidAlgebra ℂ (AbelianPProd p r s) α)
        (twistedMonoidAlgebra ℂ (AbelianPProd p r s) α)) =
      Nat.card (skewPairingRadical α) :=
  natCard_simpleSubmoduleClasses_twistedMonoidAlgebra α (natCard_AbelianPProd_cast_ne_zero p r s)

private theorem rank_le_min_cols_rows {F : Type*} [Field F] {t s : ℕ}
    (C : Matrix (Fin t) (Fin s) F) :
    C.rank ≤ min s t := by
  refine le_min (Matrix.rank_le_width C) ?_
  rw [← Matrix.rank_transpose C]
  exact Matrix.rank_le_width Cᵀ

private theorem centralType_bilinearCocycleOfMatrix_aux (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ i, 1 ≤ r i) (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    IsAlphaCentralType ℂ (AbelianPProd p r s) (bilinearCocycleOfMatrix p hr C) ↔
      s = t ∧ (∀ i, r i = 1) ∧ C.rank = t := by
  rw [isAlphaCentralType_iff_skewPairingRadical_eq_bot (bilinearCocycleOfMatrix p hr C)
    (natCard_AbelianPProd_cast_ne_zero p r s), ← Subgroup.card_eq_one]
  have hmul := Subgroup.index_mul_card (skewPairingRadical (bilinearCocycleOfMatrix p hr C))
  rw [index_skewPairingRadical_bilinearCocycleOfMatrix] at hmul
  have hcard_eq : Nat.card (skewPairingRadical (bilinearCocycleOfMatrix p hr C)) = 1 ↔
      p ^ (2 * C.rank) = Nat.card (AbelianPProd p r s) := by
    refine ⟨fun h1 ↦ by rwa [h1, mul_one] at hmul, fun heq ↦ ?_⟩
    rw [heq] at hmul
    exact mul_left_cancel₀ (Nat.card_pos (α := AbelianPProd p r s)).ne'
      (hmul.trans (mul_one _).symm)
  rw [hcard_eq, natCard_AbelianPProd, Finset.prod_pow_eq_pow_sum, ← pow_add,
    (Nat.pow_right_injective (Nat.Prime.one_lt Fact.out)).eq_iff]
  have hCs : C.rank ≤ s := Matrix.rank_le_width C
  have hCt : C.rank ≤ t := by
    rw [← Matrix.rank_transpose C]; exact Matrix.rank_le_width Cᵀ
  have hsum : t ≤ ∑ i : Fin t, r i :=
    (by simp : t = ∑ _i : Fin t, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hr i)
  constructor
  · intro heq
    have hsum_eq : ∑ _i : Fin t, (1 : ℕ) = ∑ i : Fin t, r i := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    exact ⟨by omega, fun i ↦
      ((Finset.sum_eq_sum_iff_of_le fun j _ ↦ hr j).mp hsum_eq i (Finset.mem_univ i)).symm,
      by omega⟩
  · rintro ⟨hst, hr1, hCt_eq⟩
    have hsum1 : ∑ i : Fin t, r i = t := by simp [hr1]
    omega

/-- **Unlabelled Classification Theorem `(i)–(v)`** (Section 3) for the explicit bilinear
cocycle `bilinearCocycleOfMatrix p hr C`. -/
theorem abelianBilinear_classification_of_matrix.{u, v} (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (_ht : 1 ≤ t) (_hs : 1 ≤ s) (hr : ∀ i, 1 ≤ r i)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (1 ≤ (skewPairingRadical (bilinearCocycleOfMatrix p hr C)).index ∧
      (skewPairingRadical (bilinearCocycleOfMatrix p hr C)).index ≤ p ^ (2 * min s t)) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
      IsProjectiveRep ρ (bilinearCocycleOfMatrix p hr C) → IsIrreducibleProjectiveRep ρ →
      1 ≤ Module.finrank ℂ V ∧ Module.finrank ℂ V ≤ p ^ min s t) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
      IsProjectiveRep ρ (bilinearCocycleOfMatrix p hr C) → IsIrreducibleProjectiveRep ρ →
      ∀ k : ℕ, Module.finrank ℂ V = p ^ k ↔ C.rank = k) ∧
    (∀ {V₁ : Type u} {V₂ : Type v} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
      [Module ℂ V₂] {ρ₁ : AbelianPProd p r s → V₁ ≃ₗ[ℂ] V₁}
      {ρ₂ : AbelianPProd p r s → V₂ ≃ₗ[ℂ] V₂},
      IsProjectiveRep ρ₁ (bilinearCocycleOfMatrix p hr C) → IsIrreducibleProjectiveRep ρ₁ →
      IsProjectiveRep ρ₂ (bilinearCocycleOfMatrix p hr C) → IsIrreducibleProjectiveRep ρ₂ →
      Module.finrank ℂ V₁ = Module.finrank ℂ V₂) ∧
    (IsAlphaCentralType ℂ (AbelianPProd p r s) (bilinearCocycleOfMatrix p hr C) ↔
      s = t ∧ (∀ i, r i = 1) ∧ C.rank = t) := by
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have hle : C.rank ≤ min s t := rank_le_min_cols_rows C
  refine ⟨?_, ?_, ?_, ?_, centralType_bilinearCocycleOfMatrix_aux p hr C⟩
  · rw [index_skewPairingRadical_bilinearCocycleOfMatrix]
    exact ⟨Nat.one_le_pow _ p hp_pos, Nat.pow_le_pow_right hp_pos (Nat.mul_le_mul_left 2 hle)⟩
  · intro V _ _ ρ hρ hirr
    rw [finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr C hρ hirr]
    exact ⟨Nat.one_le_pow _ p hp_pos, Nat.pow_le_pow_right hp_pos hle⟩
  · intro V _ _ ρ hρ hirr k
    rw [finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr C hρ hirr]
    exact (Nat.pow_right_injective (Nat.Prime.one_lt Fact.out)).eq_iff
  · intro V₁ V₂ _ _ _ _ ρ₁ ρ₂ h₁ hirr₁ h₂ hirr₂
    rw [finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr C h₁ hirr₁,
      finrank_eq_of_isIrreducibleProjectiveRep_bilinearCocycleOfMatrix p hr C h₂ hirr₂]

/-- **Unlabelled Classification Theorem `(i)–(v)`** (Section 3) for an arbitrary bilinear
`2`-cocycle `α` on `AbelianPProd p r s`. -/
theorem abelianBilinear_classification.{u, v} (p : ℕ) [Fact p.Prime] {t s : ℕ} {r : Fin t → ℕ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hr : ∀ i, 1 ≤ r i)
    {α : AbelianPProd p r s → AbelianPProd p r s → ℂˣ} [IsFactorSet α]
    (hα : IsBilinearCocycle (G₁ p r) (G₂ p s) α) :
    let n := (bilinearMatrixOfCocycle p hr hα).rank
    (1 ≤ (skewPairingRadical α).index ∧ (skewPairingRadical α).index ≤ p ^ (2 * min s t)) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
      IsProjectiveRep ρ α → IsIrreducibleProjectiveRep ρ →
      1 ≤ Module.finrank ℂ V ∧ Module.finrank ℂ V ≤ p ^ min s t) ∧
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : AbelianPProd p r s → V ≃ₗ[ℂ] V},
      IsProjectiveRep ρ α → IsIrreducibleProjectiveRep ρ →
      ∀ k : ℕ, Module.finrank ℂ V = p ^ k ↔ n = k) ∧
    (∀ {V₁ : Type u} {V₂ : Type v} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
      [Module ℂ V₂] {ρ₁ : AbelianPProd p r s → V₁ ≃ₗ[ℂ] V₁}
      {ρ₂ : AbelianPProd p r s → V₂ ≃ₗ[ℂ] V₂},
      IsProjectiveRep ρ₁ α → IsIrreducibleProjectiveRep ρ₁ →
      IsProjectiveRep ρ₂ α → IsIrreducibleProjectiveRep ρ₂ →
      Module.finrank ℂ V₁ = Module.finrank ℂ V₂) ∧
    (IsAlphaCentralType ℂ (AbelianPProd p r s) α ↔ s = t ∧ (∀ i, r i = 1) ∧ n = t) := by
  let C := bilinearMatrixOfCocycle p hr hα
  have hmain := abelianBilinear_classification_of_matrix.{u, v} p ht hs hr C
  have hp_pos : 0 < p := Nat.Prime.pos Fact.out
  have hle : C.rank ≤ min s t := rank_le_min_cols_rows C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [index_skewPairingRadical_of_isBilinearCocycle p hr hα]
    exact ⟨Nat.one_le_pow _ p hp_pos, Nat.pow_le_pow_right hp_pos (Nat.mul_le_mul_left 2 hle)⟩
  · intro V _ _ ρ hρ hirr
    rw [finrank_eq_of_isIrreducibleProjectiveRep_of_isBilinearCocycle p hr hα hρ hirr]
    exact ⟨Nat.one_le_pow _ p hp_pos, Nat.pow_le_pow_right hp_pos hle⟩
  · intro V _ _ ρ hρ hirr k
    rw [finrank_eq_of_isIrreducibleProjectiveRep_of_isBilinearCocycle p hr hα hρ hirr]
    exact (Nat.pow_right_injective (Nat.Prime.one_lt Fact.out)).eq_iff
  · intro V₁ V₂ _ _ _ _ ρ₁ ρ₂ h₁ hirr₁ h₂ hirr₂
    rw [finrank_eq_of_isIrreducibleProjectiveRep_of_isBilinearCocycle p hr hα h₁ hirr₁,
      finrank_eq_of_isIrreducibleProjectiveRep_of_isBilinearCocycle p hr hα h₂ hirr₂]
  · rw [isAlphaCentralType_iff_skewPairingRadical_eq_bot α
        (natCard_AbelianPProd_cast_ne_zero p r s),
      skewPairingRadical_eq_bilinearCocycleOfMatrix p hr hα,
      ← isAlphaCentralType_iff_skewPairingRadical_eq_bot (bilinearCocycleOfMatrix p hr C)
        (natCard_AbelianPProd_cast_ne_zero p r s)]
    exact hmain.2.2.2.2

end RankAndClassification

end Papers.arxiv_2311_11049
