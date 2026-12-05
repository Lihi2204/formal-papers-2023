module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Futorny, Mikhail Neklyudov,
   Kaiming Zhao, "Stretching maps for tensors", arXiv:2302.03160,
   https://arxiv.org/abs/2302.03160. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Data.Fintype.BigOperators

/-!
# Stretching Maps, Convolution Product, and Permutation Operators

This module formalizes the foundational definitions and algebraic properties of stretching maps
for even-order square tensors from Sections 2 and 3 of Vyacheslav Futorny, Mikhail Neklyudov,
and Kaiming Zhao, *Stretching maps for tensors* (`arXiv:2302.03160`):

1. **Index equivalence and dot-product maps**: fiber equivalence `stretchingRel F i j`
   (`F i = F j`) and integer linear forms `dotProductMap k i`.
2. **Matrix and vector stretching maps**: `stretchingMap F T : Matrix ℤ ℤ R` (`\rho_F(T)`),
   `vecStretchingMap F x : ℤ → R` (`\rho_F^0(x)`), restricted finite submatrices
   `restrictedStretchingMap F T`, linearity, support outside `Set.range F`, and injectivity
   when `F` is injective.
3. **Convolution product and action**: `convMul F T₁ T₂` (`T^1 \ast T^2`) and
   `convAction F T x` (`T \ast x`), associativity, identity multiplication formulas,
   homomorphism properties under `\rho_F` and `\rho_F^\mathbb{A}`, transpose compatibility with
   the adjoint `\star T = Tᵀ`, and multiplicativity of the restricted determinant
   `\kappa(T) = \det \rho_F^\mathbb{A}(T)`.
4. **Permutation operators**: `reversalPerm` (`r`), `permOp` (`R_\sigma`) on
   `\rho_F(\mathrm{Mat}(\mathbb{A}))` under the sharp fiber-compatibility condition
   `IsSubPermCompatible`, composition and left/right inverse identities
   `R_{\sigma_1} \circ R_{\sigma_2} = R_{\sigma_2 \sigma_1}`, a non-degenerate non-injective
   witness `isSubPermCompatible_witness`, and a concrete counterexample
   `erratum_permOp_not_wellDefined_witness` showing ill-definedness when `F` fails fiber
   compatibility.

## Main declarations

* `Papers.«arxiv-2302.03160».stretchingRel`, `Papers.«arxiv-2302.03160».dotProductMap`,
  `Papers.«arxiv-2302.03160».dotProductMap_eq_dotProduct`:
  fiber equivalence relation and integer dot-product maps.
* `Papers.«arxiv-2302.03160».stretchingMap`, `Papers.«arxiv-2302.03160».stretchingMapInf`,
  `Papers.«arxiv-2302.03160».vecStretchingMap`, `Papers.«arxiv-2302.03160».vecStretchingMapInf`,
  `Papers.«arxiv-2302.03160».vecStretchingMapInf_eq_vecStretchingMap`,
  `Papers.«arxiv-2302.03160».stretchingMapLinearMap`,
  `Papers.«arxiv-2302.03160».vecStretchingMapLinearMap`: matrix, finite-fiber infinite, and vector
  stretching maps.
* `Papers.«arxiv-2302.03160».convMul`, `Papers.«arxiv-2302.03160».convAction`,
  `Papers.«arxiv-2302.03160».stretchingMap_convMul`,
  `Papers.«arxiv-2302.03160».stretchingMap_convMul_tsum`,
  `Papers.«arxiv-2302.03160».vecStretchingMap_convAction`,
  `Papers.«arxiv-2302.03160».vecStretchingMap_convAction_tsum`,
  `Papers.«arxiv-2302.03160».convMul_assoc`, `Papers.«arxiv-2302.03160».one_apply_eq_prod_delta`,
  `Papers.«arxiv-2302.03160».one_subtype_apply_eq_prod_delta`:
  convolution product, action, `tsum` forms, and identity Kronecker-delta formulas.
* `Papers.«arxiv-2302.03160».adjointTensor`,
  `Papers.«arxiv-2302.03160».transpose_stretchingMap_convMul`: tensor transpose `\star` and
  anti-multiplicativity under stretching.
* `Papers.«arxiv-2302.03160».restrictedStretchingMap`, `Papers.«arxiv-2302.03160».hyperdet`,
  `Papers.«arxiv-2302.03160».hyperdet_convMul`: restricted finite stretching map and
  multiplicative determinant `\kappa`.
* `Papers.«arxiv-2302.03160».stretchingMap_injective_of_injective`,
  `Papers.«arxiv-2302.03160».stretchingMapInf_injective_of_injective`,
  `Papers.«arxiv-2302.03160».vecStretchingMap_injective_of_injective`,
  `Papers.«arxiv-2302.03160».vecStretchingMapInf_injective_of_injective`,
  `Papers.«arxiv-2302.03160».reversalPerm`, `Papers.«arxiv-2302.03160».tuplePerm_mem_pow_of_mem`,
  `Papers.«arxiv-2302.03160».tuplePerm_mem_inv_of_mem`,
  `Papers.«arxiv-2302.03160».IsSubPermCompatible.pow`,
  `Papers.«arxiv-2302.03160».IsSubPermCompatible.inv`, `Papers.«arxiv-2302.03160».permOp`,
  `Papers.«arxiv-2302.03160».permOp_add`, `Papers.«arxiv-2302.03160».permOp_smul`,
  `Papers.«arxiv-2302.03160».permOp_reversalPerm`, `Papers.«arxiv-2302.03160».permOp_comp`,
  `Papers.«arxiv-2302.03160».permOp_inv`, `Papers.«arxiv-2302.03160».permOpLinearMap`,
  `Papers.«arxiv-2302.03160».permOpLinearMap_comp`,
  `Papers.«arxiv-2302.03160».permOpLinearEquiv`,
  `Papers.«arxiv-2302.03160».permOpLinearEquiv_symm`,
  `Papers.«arxiv-2302.03160».isSubPermCompatible_witness`,
  `Papers.«arxiv-2302.03160».erratum_permOp_not_wellDefined_witness`: injectivity, reversal and
  permutation operators `R_\sigma` (including linear map/equiv bundling), witness, and
  counterexample.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.03160`), Sections 2 and 3:
* Section 2: fiber relation `\sim_F`, dot product `F_{\overline{k}}`, `\label{def:StretchingMap}`
  (`stretchingMap`, `stretchingMapInf`, `vecStretchingMap`, `vecStretchingMapInf`,
  `vecStretchingMapInf_eq_vecStretchingMap`, `convAction`), reversal permutation `r`
  (`reversalPerm`), permutation operator `R_\sigma` (`permOp`, `permOp_comp`, `permOp_inv`), and
  `\label{thm:Injectivity}` (`stretchingMap_injective_of_injective`,
  `vecStretchingMapInf_injective_of_injective`).
* Section 3: `\label{def:product}` (`convMul`), `\label{thm:ProductProp}`
  (`stretchingMap_convMul`, `vecStretchingMap_convAction`), properties of `\ast`
  (`convMul_assoc`, `convMul_one_apply`, `one_convMul_apply`), `\label{lem:Adjoint}`
  (`transpose_stretchingMap_convMul`), and `\label{cor:Hyperdet}` (`hyperdet_convMul`).

## Formalization notes

In Section 2 (Definition 2.3 and the following remark), the paper defines
`R_\sigma(\rho_F(T)) := \rho_{F \circ \sigma}(T)` for any `\sigma \in S_l` preserving `\mathbb{A}`
and states it is independent of the choice of `T` representing `\rho_F(T)`. This fails unless
`F(i) = F(j) \implies F(\sigma(i)) = F(\sigma(j))` on `\mathbb{A}` (`IsSubPermCompatible`); see
`erratum_permOp_not_wellDefined_witness` for the counterexample and `isSubPermCompatible_witness`
for a non-injective compatible example.
-/

@[expose] public section

namespace Papers.arxiv_2302_03160

open scoped Matrix

/-! ### 1. Equivalence relation and integer dot-product maps -/

section Relations

/-- Two multi-indices `i, j : 𝔸` are `F`-equivalent (`i ∼_F j`) iff `F i = F j`. -/
def stretchingRel {𝔸 : Type*} (F : 𝔸 → ℤ) (i j : 𝔸) : Prop := F i = F j

/-- Definitional expansion of `stretchingRel`. -/
theorem stretchingRel_def {𝔸 : Type*} (F : 𝔸 → ℤ) (i j : 𝔸) :
    stretchingRel F i j ↔ F i = F j := Iff.rfl

/-- `stretchingRel F` is reflexive. -/
theorem stretchingRel_refl {𝔸 : Type*} (F : 𝔸 → ℤ) (i : 𝔸) : stretchingRel F i i := rfl

/-- `stretchingRel F` is symmetric. -/
theorem stretchingRel_symm {𝔸 : Type*} (F : 𝔸 → ℤ) {i j : 𝔸} (h : stretchingRel F i j) :
    stretchingRel F j i := h.symm

/-- `stretchingRel F` is transitive. -/
theorem stretchingRel_trans {𝔸 : Type*} (F : 𝔸 → ℤ) {i j k : 𝔸}
    (h₁ : stretchingRel F i j) (h₂ : stretchingRel F j k) :
    stretchingRel F i k := h₁.trans h₂

/-- The integer linear form `F_k(i) = ∑ s, k s * i s` on `Fin l → ℤ`. -/
def dotProductMap {l : ℕ} (k : Fin l → ℤ) (i : Fin l → ℤ) : ℤ := ∑ s : Fin l, k s * i s

/-- Definitional expansion of `dotProductMap`. -/
theorem dotProductMap_def {l : ℕ} (k i : Fin l → ℤ) :
    dotProductMap k i = ∑ s : Fin l, k s * i s := rfl

/-- Pointwise evaluation of `dotProductMap`. -/
@[simp, grind =] theorem dotProductMap_apply {l : ℕ} (k i : Fin l → ℤ) :
    dotProductMap k i = ∑ s : Fin l, k s * i s := rfl

/-- Connection between `dotProductMap` and Mathlib's `Matrix.dotProduct`. -/
theorem dotProductMap_eq_dotProduct {l : ℕ} (k i : Fin l → ℤ) :
    dotProductMap k i = k ⬝ᵥ i := rfl

/-- Orthogonality characterization of `stretchingRel (dotProductMap k)`. -/
theorem stretchingRel_dotProductMap_iff {l : ℕ} (k i j : Fin l → ℤ) :
    stretchingRel (dotProductMap k) i j ↔ ∑ s : Fin l, k s * (i s - j s) = 0 := by
  simp only [stretchingRel_def, dotProductMap_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]

end Relations

/-! ### 2. Stretching maps and vector stretching maps -/

section StretchingMaps

variable {𝔸 R : Type*} [Fintype 𝔸] [AddCommMonoid R]

/-- The matrix stretching map `\rho_F(T) : Matrix ℤ ℤ R` associated to `F : 𝔸 → ℤ`, summing
`T i j` over all pairs `(i, j) ∈ 𝔸 × 𝔸` with `F i = a` and `F j = b`. -/
def stretchingMap (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) : Matrix ℤ ℤ R :=
  Matrix.of fun a b ↦ ∑ i : 𝔸, ∑ j : 𝔸, if F i = a ∧ F j = b then T i j else 0

/-- Definitional expansion of `stretchingMap`. -/
theorem stretchingMap_def (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) :
    stretchingMap F T =
      Matrix.of fun a b ↦ ∑ i : 𝔸, ∑ j : 𝔸, if F i = a ∧ F j = b then T i j else 0 :=
  rfl

/-- Entrywise evaluation of `stretchingMap F T`. -/
@[simp, grind =]
theorem stretchingMap_apply (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) (a b : ℤ) :
    stretchingMap F T a b = ∑ i : 𝔸, ∑ j : 𝔸, if F i = a ∧ F j = b then T i j else 0 :=
  rfl

/-- `stretchingMap F` sends `0` to `0`. -/
@[simp]
theorem stretchingMap_zero (F : 𝔸 → ℤ) :
    stretchingMap F (0 : Matrix 𝔸 𝔸 R) = 0 := by
  ext a b
  simp

/-- `stretchingMap F` is additive. -/
theorem stretchingMap_add (F : 𝔸 → ℤ) (T₁ T₂ : Matrix 𝔸 𝔸 R) :
    stretchingMap F (T₁ + T₂) = stretchingMap F T₁ + stretchingMap F T₂ := by
  ext a b
  simp only [stretchingMap_apply, Matrix.add_apply, ite_add_zero, Finset.sum_add_distrib]

/-- `stretchingMap F` commutes with scalar multiplication. -/
theorem stretchingMap_smul {S : Type*} [Monoid S] [DistribMulAction S R]
    (F : 𝔸 → ℤ) (c : S) (T : Matrix 𝔸 𝔸 R) :
    stretchingMap F (c • T) = c • stretchingMap F T := by
  ext a b
  simp only [stretchingMap_apply, Matrix.smul_apply, smul_ite, smul_zero, Finset.smul_sum]

/-- `stretchingMap F` bundled as an `R`-linear map over a semiring `R`. -/
def stretchingMapLinearMap {S : Type*} [Semiring S] [Module S R] (F : 𝔸 → ℤ) :
    Matrix 𝔸 𝔸 R →ₗ[S] Matrix ℤ ℤ R where
  toFun := stretchingMap F
  map_add' := stretchingMap_add F
  map_smul' := stretchingMap_smul F

/-- Entries of `stretchingMap F T` vanish when the row index `a` is outside `Set.range F`. -/
theorem stretchingMap_apply_eq_zero_of_not_mem_range_left (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R)
    {a : ℤ} (ha : a ∉ Set.range F) (b : ℤ) :
    stretchingMap F T a b = 0 := by
  rw [stretchingMap_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : F i ≠ a := fun h ↦ ha ⟨i, h⟩
  simp [hne]

/-- Entries of `stretchingMap F T` vanish when the column index `b` is outside `Set.range F`. -/
theorem stretchingMap_apply_eq_zero_of_not_mem_range_right (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R)
    (a : ℤ) {b : ℤ} (hb : b ∉ Set.range F) :
    stretchingMap F T a b = 0 := by
  rw [stretchingMap_apply]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : F j ≠ b := fun h ↦ hb ⟨j, h⟩
  simp [hne]

/-- Image of a single matrix unit `Matrix.single i₀ j₀ c` under `stretchingMap F`. -/
theorem stretchingMap_single [DecidableEq 𝔸] (F : 𝔸 → ℤ) (i₀ j₀ : 𝔸) (c : R) (a b : ℤ) :
    stretchingMap F (Matrix.single i₀ j₀ c) a b =
      if F i₀ = a ∧ F j₀ = b then c else 0 := by
  rw [stretchingMap_apply, Finset.sum_eq_single i₀, Finset.sum_eq_single j₀]
  · simp [Matrix.single]
  · intro j _ hj
    simp [Matrix.single, hj.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j₀))
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Matrix.single, hi.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i₀))

/-- The vector stretching map `\rho_F^0(x) : ℤ → R` associated to `F : 𝔸 → ℤ`. -/
def vecStretchingMap (F : 𝔸 → ℤ) (x : 𝔸 → R) : ℤ → R :=
  fun a ↦ ∑ i : 𝔸, if F i = a then x i else 0

/-- Definitional expansion of `vecStretchingMap`. -/
theorem vecStretchingMap_def (F : 𝔸 → ℤ) (x : 𝔸 → R) :
    vecStretchingMap F x = fun a ↦ ∑ i : 𝔸, if F i = a then x i else 0 :=
  rfl

/-- Pointwise evaluation of `vecStretchingMap F x`. -/
@[simp, grind =]
theorem vecStretchingMap_apply (F : 𝔸 → ℤ) (x : 𝔸 → R) (a : ℤ) :
    vecStretchingMap F x a = ∑ i : 𝔸, if F i = a then x i else 0 :=
  rfl

/-- `vecStretchingMap F` sends `0` to `0`. -/
@[simp]
theorem vecStretchingMap_zero (F : 𝔸 → ℤ) :
    vecStretchingMap F (0 : 𝔸 → R) = 0 := by
  ext a
  simp

/-- `vecStretchingMap F` is additive. -/
theorem vecStretchingMap_add (F : 𝔸 → ℤ) (x y : 𝔸 → R) :
    vecStretchingMap F (x + y) = vecStretchingMap F x + vecStretchingMap F y := by
  ext a
  simp only [vecStretchingMap_apply, Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]

/-- `vecStretchingMap F` commutes with scalar multiplication. -/
theorem vecStretchingMap_smul {S : Type*} [Monoid S] [DistribMulAction S R]
    (F : 𝔸 → ℤ) (c : S) (x : 𝔸 → R) :
    vecStretchingMap F (c • x) = c • vecStretchingMap F x := by
  ext a
  simp only [vecStretchingMap_apply, Pi.smul_apply, smul_ite, smul_zero, Finset.smul_sum]

/-- `vecStretchingMap F` bundled as a linear map. -/
def vecStretchingMapLinearMap {S : Type*} [Semiring S] [Module S R] (F : 𝔸 → ℤ) :
    (𝔸 → R) →ₗ[S] (ℤ → R) where
  toFun := vecStretchingMap F
  map_add' := vecStretchingMap_add F
  map_smul' := vecStretchingMap_smul F

/-- When `F : 𝔸 → ℤ` is injective, `stretchingMap F` is injective. -/
theorem stretchingMap_injective_of_injective {F : 𝔸 → ℤ} (hF : Function.Injective F) :
    Function.Injective (stretchingMap F (R := R)) := by
  intro T₁ T₂ h
  ext i j
  have hij := congrFun (congrFun h (F i)) (F j)
  have hsum : ∀ T : Matrix 𝔸 𝔸 R, stretchingMap F T (F i) (F j) = T i j := by
    intro T
    rw [stretchingMap_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hF.eq_iff, hj']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      simp [hF.eq_iff, hi']
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rwa [hsum T₁, hsum T₂] at hij

/-- When `F : 𝔸 → ℤ` is injective, `vecStretchingMap F` is injective. -/
theorem vecStretchingMap_injective_of_injective {F : 𝔸 → ℤ} (hF : Function.Injective F) :
    Function.Injective (vecStretchingMap F (R := R)) := by
  intro x y h
  ext i
  have hi := congrFun h (F i)
  have hsum : ∀ z : 𝔸 → R, vecStretchingMap F z (F i) = z i := by
    intro z
    rw [vecStretchingMap_apply, Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hF.eq_iff, hi']
    · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
  rwa [hsum x, hsum y] at hi

end StretchingMaps

section InfiniteStretchingMaps

variable {𝔸 R : Type*} [AddCommMonoid R]

/-- Stretching map `\rho_F(T) : Matrix ℤ ℤ R` for a possibly infinite index type `𝔸` when every
`F`-fiber `F ⁻¹' {a}` is finite. -/
noncomputable def stretchingMapInf (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite)
    (T : Matrix 𝔸 𝔸 R) : Matrix ℤ ℤ R :=
  Matrix.of fun a b ↦ ∑ i ∈ (hfiber a).toFinset, ∑ j ∈ (hfiber b).toFinset, T i j

/-- Definitional expansion of `stretchingMapInf`. -/
theorem stretchingMapInf_def (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite)
    (T : Matrix 𝔸 𝔸 R) :
    stretchingMapInf F hfiber T =
      Matrix.of fun a b ↦ ∑ i ∈ (hfiber a).toFinset, ∑ j ∈ (hfiber b).toFinset, T i j :=
  rfl

/-- Entrywise evaluation of `stretchingMapInf F hfiber T`. -/
@[simp, grind =]
theorem stretchingMapInf_apply (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite)
    (T : Matrix 𝔸 𝔸 R) (a b : ℤ) :
    stretchingMapInf F hfiber T a b =
      ∑ i ∈ (hfiber a).toFinset, ∑ j ∈ (hfiber b).toFinset, T i j :=
  rfl

/-- `stretchingMapInf` sends `0` to `0`. -/
@[simp]
theorem stretchingMapInf_zero (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) :
    stretchingMapInf F hfiber (0 : Matrix 𝔸 𝔸 R) = 0 := by
  ext a b
  simp

/-- `stretchingMapInf` is additive. -/
theorem stretchingMapInf_add (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite)
    (T₁ T₂ : Matrix 𝔸 𝔸 R) :
    stretchingMapInf F hfiber (T₁ + T₂) =
      stretchingMapInf F hfiber T₁ + stretchingMapInf F hfiber T₂ := by
  ext a b
  simp only [stretchingMapInf_apply, Matrix.add_apply, Finset.sum_add_distrib]

/-- `stretchingMapInf` commutes with scalar multiplication. -/
theorem stretchingMapInf_smul {S : Type*} [Monoid S] [DistribMulAction S R]
    (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (c : S) (T : Matrix 𝔸 𝔸 R) :
    stretchingMapInf F hfiber (c • T) = c • stretchingMapInf F hfiber T := by
  ext a b
  simp only [stretchingMapInf_apply, Matrix.smul_apply, Finset.smul_sum]

/-- When `𝔸` is finite, `stretchingMapInf` agrees with `stretchingMap`. -/
theorem stretchingMapInf_eq_stretchingMap [Fintype 𝔸] (F : 𝔸 → ℤ)
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (T : Matrix 𝔸 𝔸 R) :
    stretchingMapInf F hfiber T = stretchingMap F T := by
  classical
  ext a b
  simp only [stretchingMapInf_apply, stretchingMap_apply]
  have h1 : ∀ i : 𝔸,
      (∑ j ∈ (hfiber b).toFinset, T i j) = ∑ j : 𝔸, if F j = b then T i j else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
  simp_rw [h1]
  have h2 :
      (∑ i ∈ (hfiber a).toFinset, ∑ j : 𝔸, if F j = b then T i j else 0) =
        ∑ i : 𝔸, if F i = a then ∑ j : 𝔸, if F j = b then T i j else 0 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
  rw [h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hia : F i = a <;> simp [hia]

/-- When `F : 𝔸 → ℤ` has finite fibers and is injective, `stretchingMapInf F hfiber` is
injective. -/
theorem stretchingMapInf_injective_of_injective {F : 𝔸 → ℤ}
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (hF : Function.Injective F) :
    Function.Injective (stretchingMapInf F hfiber (R := R)) := by
  intro T₁ T₂ h
  ext i j
  have hij := congrFun (congrFun h (F i)) (F j)
  have hfi : (hfiber (F i)).toFinset = {i} := by
    ext x
    simp [hF.eq_iff]
  have hfj : (hfiber (F j)).toFinset = {j} := by
    ext y
    simp [hF.eq_iff]
  simpa [stretchingMapInf_apply, hfi, hfj] using hij

/-- Vector stretching map `\rho_F^0(x) : ℤ → R` when `F` has finite fibers. -/
noncomputable def vecStretchingMapInf (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite)
    (x : 𝔸 → R) : ℤ → R := fun a ↦ ∑ i ∈ (hfiber a).toFinset, x i

/-- Definitional expansion of `vecStretchingMapInf`. -/
theorem vecStretchingMapInf_def (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (x : 𝔸 → R) :
    vecStretchingMapInf F hfiber x = fun a ↦ ∑ i ∈ (hfiber a).toFinset, x i := rfl

/-- Pointwise evaluation of `vecStretchingMapInf F hfiber x`. -/
@[simp, grind =] theorem vecStretchingMapInf_apply (F : 𝔸 → ℤ)
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (x : 𝔸 → R) (a : ℤ) :
    vecStretchingMapInf F hfiber x a = ∑ i ∈ (hfiber a).toFinset, x i := rfl

/-- `vecStretchingMapInf` sends `0` to `0`. -/
@[simp] theorem vecStretchingMapInf_zero (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) :
    vecStretchingMapInf F hfiber (0 : 𝔸 → R) = 0 := by ext a; simp

/-- `vecStretchingMapInf` is additive. -/
theorem vecStretchingMapInf_add (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (x y : 𝔸 → R) :
    vecStretchingMapInf F hfiber (x + y) =
      vecStretchingMapInf F hfiber x + vecStretchingMapInf F hfiber y := by
  ext a; simp only [vecStretchingMapInf_apply, Pi.add_apply, Finset.sum_add_distrib]

/-- `vecStretchingMapInf` commutes with scalar multiplication. -/
theorem vecStretchingMapInf_smul {S : Type*} [Monoid S] [DistribMulAction S R]
    (F : 𝔸 → ℤ) (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (c : S) (x : 𝔸 → R) :
    vecStretchingMapInf F hfiber (c • x) = c • vecStretchingMapInf F hfiber x := by
  ext a; simp only [vecStretchingMapInf_apply, Pi.smul_apply, Finset.smul_sum]

/-- When `𝔸` is finite, `vecStretchingMapInf` agrees with `vecStretchingMap`. -/
theorem vecStretchingMapInf_eq_vecStretchingMap [Fintype 𝔸] (F : 𝔸 → ℤ)
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (x : 𝔸 → R) :
    vecStretchingMapInf F hfiber x = vecStretchingMap F x := by
  ext a; simp only [vecStretchingMapInf_apply, vecStretchingMap_apply]
  rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

/-- When `F : 𝔸 → ℤ` has finite fibers and is injective, `vecStretchingMapInf` is injective. -/
theorem vecStretchingMapInf_injective_of_injective {F : 𝔸 → ℤ}
    (hfiber : ∀ a : ℤ, (F ⁻¹' {a}).Finite) (hF : Function.Injective F) :
    Function.Injective (vecStretchingMapInf F hfiber (R := R)) := by
  intro x y h; ext i
  have hfi : (hfiber (F i)).toFinset = {i} := by ext z; simp [hF.eq_iff]
  simpa [vecStretchingMapInf_apply, hfi] using congrFun h (F i)

end InfiniteStretchingMaps

/-! ### 3. Convolution product, convolution action, and algebraic properties -/

private theorem sum_image_mul_fiber {𝔸 R : Type*} [NonUnitalSemiring R]
    (s : Finset 𝔸) (F : 𝔸 → ℤ) (u v : 𝔸 → R) :
    (∑ c ∈ s.image F, (∑ m ∈ s, if F m = c then u m else 0) *
        (∑ n ∈ s, if F n = c then v n else 0)) =
      ∑ m ∈ s, ∑ n ∈ s, if F m = F n then u m * v n else 0 := by
  have h1 :
      (∑ c ∈ s.image F, (∑ m ∈ s, if F m = c then u m else 0) *
          (∑ n ∈ s, if F n = c then v n else 0)) =
        ∑ c ∈ s.image F, ∑ m ∈ s, ∑ n ∈ s,
          if F m = c ∧ F n = c then u m * v n else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hm : F m = c <;> by_cases hn : F n = c <;> simp [hm, hn]
  rw [h1]
  simp_rw [Finset.sum_comm (s := s.image F) (t := s)]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hmn : F m = F n
  · rw [Finset.sum_eq_single (F m)]
    · simp [hmn]
    · intro c _ hc; simp [hc.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_image_of_mem F hm))
  · have hzero :
        (∑ c ∈ s.image F, if F m = c ∧ F n = c then u m * v n else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with h
      · exact False.elim (hmn (h.1.trans h.2.symm))
      · rfl
    simp [hmn, hzero]

section Convolution

variable {𝔸 R : Type*} [Fintype 𝔸]

/-- Left action `\ast` of `Matrix 𝔸 𝔸 R` on `𝔸 → R` associated to `F : 𝔸 → ℤ`:
`(T \ast x)_i = ∑_{j ∼_F l} T_{i, j} * x_l`. -/
def convAction [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) (x : 𝔸 → R) :
    𝔸 → R := fun i ↦ ∑ j : 𝔸, ∑ l : 𝔸, if F j = F l then T i j * x l else 0

/-- Definitional expansion of `convAction`. -/
theorem convAction_def [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) (x : 𝔸 → R) :
    convAction F T x = fun i ↦ ∑ j : 𝔸, ∑ l : 𝔸, if F j = F l then T i j * x l else 0 := rfl

/-- Pointwise evaluation of `convAction F T x`. -/
@[simp, grind =] theorem convAction_apply [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ)
    (T : Matrix 𝔸 𝔸 R) (x : 𝔸 → R) (i : 𝔸) :
    convAction F T x i = ∑ j : 𝔸, ∑ l : 𝔸, if F j = F l then T i j * x l else 0 := rfl

/-- Convolution product `T₁ \ast T₂` on `Matrix 𝔸 𝔸 R` associated to `F : 𝔸 → ℤ`:
`(T₁ \ast T₂)_{i, j} = ∑_{m ∼_F n} T₁_{i, m} * T₂_{n, j}`. -/
def convMul [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ) (T₁ T₂ : Matrix 𝔸 𝔸 R) : Matrix 𝔸 𝔸 R :=
  Matrix.of fun i j ↦ ∑ m : 𝔸, ∑ n : 𝔸, if F m = F n then T₁ i m * T₂ n j else 0

/-- Definitional expansion of `convMul`. -/
theorem convMul_def [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ) (T₁ T₂ : Matrix 𝔸 𝔸 R) :
    convMul F T₁ T₂ =
      Matrix.of fun i j ↦ ∑ m : 𝔸, ∑ n : 𝔸, if F m = F n then T₁ i m * T₂ n j else 0 := rfl

/-- Entrywise evaluation of `convMul F T₁ T₂`. -/
@[simp, grind =] theorem convMul_apply [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ)
    (T₁ T₂ : Matrix 𝔸 𝔸 R) (i j : 𝔸) :
    convMul F T₁ T₂ i j = ∑ m : 𝔸, ∑ n : 𝔸, if F m = F n then T₁ i m * T₂ n j else 0 := rfl

/-- `convMul F 0 T = 0`. -/
@[simp] theorem convMul_zero_left [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) :
    convMul F 0 T = 0 := by ext i j; simp

/-- `convMul F T 0 = 0`. -/
@[simp]
theorem convMul_zero_right [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) :
    convMul F T 0 = 0 := by
  ext i j
  simp

/-- Left distributivity of `convMul`. -/
theorem convMul_add_left [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ)
    (T₁ T₂ T₃ : Matrix 𝔸 𝔸 R) :
    convMul F (T₁ + T₂) T₃ = convMul F T₁ T₃ + convMul F T₂ T₃ := by
  ext i j
  simp only [convMul_apply, Matrix.add_apply, add_mul, ite_add_zero, Finset.sum_add_distrib]

/-- Right distributivity of `convMul`. -/
theorem convMul_add_right [NonUnitalNonAssocSemiring R] (F : 𝔸 → ℤ)
    (T₁ T₂ T₃ : Matrix 𝔸 𝔸 R) :
    convMul F T₁ (T₂ + T₃) = convMul F T₁ T₂ + convMul F T₁ T₃ := by
  ext i j
  simp only [convMul_apply, Matrix.add_apply, mul_add, ite_add_zero, Finset.sum_add_distrib]

/-- Stretching map intertwines convolution multiplication with matrix multiplication:
`\rho_F(T₁ \ast T₂)_{a, b} = ∑_{c ∈ F(𝔸)} \rho_F(T₁)_{a, c} * \rho_F(T₂)_{c, b}`. -/
theorem stretchingMap_convMul [NonUnitalSemiring R] (F : 𝔸 → ℤ) (T₁ T₂ : Matrix 𝔸 𝔸 R)
    (a b : ℤ) :
    stretchingMap F (convMul F T₁ T₂) a b =
      ∑ c ∈ Finset.image F Finset.univ, stretchingMap F T₁ a c * stretchingMap F T₂ c b := by
  classical
  simp only [stretchingMap_apply, convMul_apply]
  calc
    (∑ i : 𝔸, ∑ j : 𝔸, if F i = a ∧ F j = b then
        ∑ m : 𝔸, ∑ n : 𝔸, if F m = F n then T₁ i m * T₂ n j else 0 else 0)
      = ∑ i : 𝔸, ∑ j : 𝔸, ∑ c ∈ Finset.image F Finset.univ,
          (∑ m : 𝔸, if F m = c then (if F i = a then T₁ i m else 0) else 0) *
            (∑ n : 𝔸, if F n = c then (if F j = b then T₂ n j else 0) else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sum_image_mul_fiber Finset.univ F
          (fun m ↦ if F i = a then T₁ i m else 0) (fun n ↦ if F j = b then T₂ n j else 0)]
        by_cases hia : F i = a <;> by_cases hjb : F j = b <;> simp [hia, hjb]
    _ = ∑ i : 𝔸, ∑ c ∈ Finset.image F Finset.univ, ∑ j : 𝔸,
          (∑ m : 𝔸, if F m = c then (if F i = a then T₁ i m else 0) else 0) *
            (∑ n : 𝔸, if F n = c then (if F j = b then T₂ n j else 0) else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c ∈ Finset.image F Finset.univ,
          (∑ i : 𝔸, ∑ m : 𝔸, if F i = a ∧ F m = c then T₁ i m else 0) *
            (∑ n : 𝔸, ∑ j : 𝔸, if F n = c ∧ F j = b then T₂ n j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset 𝔸)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
        · by_cases hia : F i = a <;> by_cases hkc : F k = c <;> simp [hia, hkc]
        · by_cases hkc : F k = c <;> by_cases hjb : F j = b <;> simp [hkc, hjb]

/-- Vector stretching map intertwines convolution action with matrix-vector multiplication:
`\rho_F^0(T \ast x)_a = ∑_{c ∈ F(𝔸)} \rho_F(T)_{a, c} * \rho_F^0(x)_c`. -/
theorem vecStretchingMap_convAction [NonUnitalSemiring R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R)
    (x : 𝔸 → R) (a : ℤ) :
    vecStretchingMap F (convAction F T x) a =
      ∑ c ∈ Finset.image F Finset.univ, stretchingMap F T a c * vecStretchingMap F x c := by
  classical
  simp only [vecStretchingMap_apply, stretchingMap_apply, convAction_apply]
  have h1 :
      (∑ i : 𝔸, if F i = a then
          ∑ j : 𝔸, ∑ l : 𝔸, if F j = F l then T i j * x l else 0 else 0) =
        ∑ i : 𝔸, ∑ c ∈ Finset.image F Finset.univ,
          (∑ j : 𝔸, if F j = c then (if F i = a then T i j else 0) else 0) *
            (∑ l : 𝔸, if F l = c then x l else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_image_mul_fiber Finset.univ F (fun j ↦ if F i = a then T i j else 0) x]
    by_cases hia : F i = a <;> simp [hia]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hia : F i = a <;> by_cases hjc : F j = c <;> simp [hia, hjc]

private theorem sum_four_comm {α β : Type*} [Fintype α] [AddCommMonoid β]
    (f : α → α → α → α → β) :
    (∑ m : α, ∑ n : α, ∑ p : α, ∑ q : α, f m n p q) =
      ∑ p : α, ∑ q : α, ∑ m : α, ∑ n : α, f m n p q := by
  have h1 :
      (∑ m : α, ∑ n : α, ∑ p : α, ∑ q : α, f m n p q) =
        ∑ x : α × α, ∑ y : α × α, f x.1 x.2 y.1 y.2 := by
    simp [Fintype.sum_prod_type]
  have h2 :
      (∑ p : α, ∑ q : α, ∑ m : α, ∑ n : α, f m n p q) =
        ∑ y : α × α, ∑ x : α × α, f x.1 x.2 y.1 y.2 := by
    simp [Fintype.sum_prod_type]
  rw [h1, h2, Finset.sum_comm]

private theorem sum_conv_assoc_aux [Semiring R] (F : 𝔸 → ℤ) (f g h : 𝔸 → 𝔸 → R) (i j : 𝔸) :
    (∑ m : 𝔸, ∑ n : 𝔸, if F m = F n then
      (∑ p : 𝔸, ∑ q : 𝔸, if F p = F q then f i p * g q m else 0) * h n j else 0) =
    ∑ p : 𝔸, ∑ q : 𝔸, if F p = F q then
      f i p * ∑ m : 𝔸, ∑ n : 𝔸, if F m = F n then g q m * h n j else 0 else 0 := by
  have hite : ∀ (P : Prop) [Decidable P] (u : 𝔸 → R),
      (if P then ∑ x : 𝔸, u x else 0) = ∑ x : 𝔸, if P then u x else 0 := by
    intro P _ u; split_ifs <;> simp
  simp only [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  simp_rw [hite]
  rw [sum_four_comm (fun m n p q ↦
    if F m = F n then if F p = F q then f i p * g q m * h n j else 0 else 0)]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h1 : F m = F n <;> by_cases h2 : F p = F q <;> simp [h1, h2, mul_assoc]

/-- Associativity of the convolution product `convMul F`. -/
theorem convMul_assoc [Semiring R] (F : 𝔸 → ℤ) (T₁ T₂ T₃ : Matrix 𝔸 𝔸 R) :
    convMul F (convMul F T₁ T₂) T₃ = convMul F T₁ (convMul F T₂ T₃) := by
  ext i j
  exact sum_conv_assoc_aux F (fun a b ↦ T₁ a b) (fun a b ↦ T₂ a b) (fun a b ↦ T₃ a b) i j

/-- Right convolution multiplication by the identity matrix `1` sums over the `F`-fiber of `j`. -/
theorem convMul_one_apply [DecidableEq 𝔸] [Semiring R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R)
    (i j : 𝔸) :
    convMul F T 1 i j = ∑ m : 𝔸, if F m = F j then T i m else 0 := by
  rw [convMul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro n _ hn; simp [hn]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Left convolution multiplication by the identity matrix `1` sums over the `F`-fiber of `i`. -/
theorem one_convMul_apply [DecidableEq 𝔸] [Semiring R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R)
    (i j : 𝔸) :
    convMul F 1 T i j = ∑ m : 𝔸, if F m = F i then T m j else 0 := by
  rw [convMul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [eq_comm]
  · intro m _ hm; simp [hm.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- When `F` is injective, `1` is a right identity for `convMul F`. -/
theorem convMul_one_eq_of_injective [DecidableEq 𝔸] [Semiring R] {F : 𝔸 → ℤ}
    (hF : Function.Injective F) (T : Matrix 𝔸 𝔸 R) :
    convMul F T 1 = T := by
  ext i j
  rw [convMul_one_apply, Finset.sum_eq_single j]
  · simp
  · intro m _ hm
    have hne : F m ≠ F j := fun h ↦ hm (hF h)
    simp [hne]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- When `F` is injective, `1` is a left identity for `convMul F`. -/
theorem one_convMul_eq_of_injective [DecidableEq 𝔸] [Semiring R] {F : 𝔸 → ℤ}
    (hF : Function.Injective F) (T : Matrix 𝔸 𝔸 R) :
    convMul F 1 T = T := by
  ext i j
  rw [one_convMul_apply, Finset.sum_eq_single i]
  · simp
  · intro m _ hm
    have hne : F m ≠ F i := fun h ↦ hm (hF h)
    simp [hne]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Entrywise Kronecker-delta product formula for the identity matrix on `Fin l → ℤ`:
`\mathrm{Id}_{i, j} = \prod_{m=0}^{l-1} \delta_{i_m, j_m}`. -/
theorem one_apply_eq_prod_delta {l : ℕ} {R : Type*} [CommSemiring R] (i j : Fin l → ℤ) :
    (1 : Matrix (Fin l → ℤ) (Fin l → ℤ) R) i j =
      ∏ m : Fin l, if i m = j m then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.one_apply_ne hij]
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hij
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])

/-- Entrywise Kronecker-delta product formula for `1` on `𝔸 : Set (Fin l → ℤ)`. -/
theorem one_subtype_apply_eq_prod_delta {l : ℕ} {𝔸 : Set (Fin l → ℤ)} {R : Type*}
    [CommSemiring R] (i j : 𝔸) :
    (1 : Matrix 𝔸 𝔸 R) i j = ∏ m : Fin l, if i.1 m = j.1 m then 1 else 0 := by
  rw [← one_apply_eq_prod_delta (R := R) i.1 j.1]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Subtype.coe_injective.ne hij]

/-- Infinite-sum form of `stretchingMap_convMul` over `ℤ`. -/
theorem stretchingMap_convMul_tsum [NonUnitalSemiring R] [TopologicalSpace R]
    (F : 𝔸 → ℤ) (T₁ T₂ : Matrix 𝔸 𝔸 R) (a b : ℤ) :
    stretchingMap F (convMul F T₁ T₂) a b =
      ∑' c : ℤ, stretchingMap F T₁ a c * stretchingMap F T₂ c b := by
  classical
  rw [stretchingMap_convMul]
  exact (tsum_eq_sum (s := Finset.image F Finset.univ) fun c hc ↦ by
    rw [stretchingMap_apply_eq_zero_of_not_mem_range_right F T₁ a (by simpa using hc),
      zero_mul]).symm

/-- Infinite-sum form of `vecStretchingMap_convAction` over `ℤ`. -/
theorem vecStretchingMap_convAction_tsum [NonUnitalSemiring R] [TopologicalSpace R]
    (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) (x : 𝔸 → R) (a : ℤ) :
    vecStretchingMap F (convAction F T x) a =
      ∑' c : ℤ, stretchingMap F T a c * vecStretchingMap F x c := by
  classical
  rw [vecStretchingMap_convAction]
  exact (tsum_eq_sum (s := Finset.image F Finset.univ) fun c hc ↦ by
    rw [stretchingMap_apply_eq_zero_of_not_mem_range_right F T a (by simpa using hc),
      zero_mul]).symm

end Convolution

/-! ### 4. Adjoint operator and restricted stretching determinant -/

section AdjointAndRestricted

variable {𝔸 R : Type*}

/-- The adjoint (transpose) operator `\star : Matrix 𝔸 𝔸 R → Matrix 𝔸 𝔸 R`,
`(\star T)_{i, j} = T_{j, i}`. -/
def adjointTensor (T : Matrix 𝔸 𝔸 R) : Matrix 𝔸 𝔸 R := Tᵀ

/-- Definitional expansion of `adjointTensor`. -/
theorem adjointTensor_def (T : Matrix 𝔸 𝔸 R) : adjointTensor T = Tᵀ := rfl

/-- Entrywise evaluation of `adjointTensor`. -/
@[simp, grind =] theorem adjointTensor_apply (T : Matrix 𝔸 𝔸 R) (i j : 𝔸) :
    adjointTensor T i j = T j i := rfl

/-- `adjointTensor` is an involution. -/
@[simp] theorem adjointTensor_adjointTensor (T : Matrix 𝔸 𝔸 R) :
    adjointTensor (adjointTensor T) = T := Matrix.transpose_transpose T

/-- Transposing `stretchingMap F T` equals `stretchingMap F (adjointTensor T)`. -/
theorem transpose_stretchingMap [Fintype 𝔸] [AddCommMonoid R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) :
    (stretchingMap F T)ᵀ = stretchingMap F (adjointTensor T) := by
  ext a b
  rw [Matrix.transpose_apply, stretchingMap_apply, stretchingMap_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [and_comm]

/-- Adjoint anti-multiplicativity under `stretchingMap`:
`(\rho_F(T₂ \ast T₁))ᵀ = \rho_F((\star T₁) \ast (\star T₂))`. -/
theorem transpose_stretchingMap_convMul [Fintype 𝔸] [CommSemiring R]
    (F : 𝔸 → ℤ) (T₁ T₂ : Matrix 𝔸 𝔸 R) :
    (stretchingMap F (convMul F T₂ T₁))ᵀ =
      stretchingMap F (convMul F (adjointTensor T₁) (adjointTensor T₂)) := by
  rw [transpose_stretchingMap]
  congr 1
  ext i j
  simp only [adjointTensor_apply, convMul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp [eq_comm, mul_comm]

/-- The restricted finite square submatrix `\rho_F^\mathbb{A}(T)` indexed by `Set.range F`. -/
def restrictedStretchingMap [Fintype 𝔸] [AddCommMonoid R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) :
    Matrix (Set.range F) (Set.range F) R :=
  (stretchingMap F T).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `restrictedStretchingMap`. -/
theorem restrictedStretchingMap_def [Fintype 𝔸] [AddCommMonoid R] (F : 𝔸 → ℤ)
    (T : Matrix 𝔸 𝔸 R) :
    restrictedStretchingMap F T = (stretchingMap F T).submatrix Subtype.val Subtype.val := rfl

/-- Entrywise evaluation of `restrictedStretchingMap F T`. -/
@[simp, grind =] theorem restrictedStretchingMap_apply [Fintype 𝔸] [AddCommMonoid R] (F : 𝔸 → ℤ)
    (T : Matrix 𝔸 𝔸 R) (a b : Set.range F) :
    restrictedStretchingMap F T a b = stretchingMap F T a.1 b.1 := rfl

/-- Restriction of `vecStretchingMap F x` to `Set.range F`. -/
def restrictedVecStretchingMap [Fintype 𝔸] [AddCommMonoid R] (F : 𝔸 → ℤ) (x : 𝔸 → R) :
    Set.range F → R := fun a ↦ vecStretchingMap F x a.1

/-- Pointwise evaluation of `restrictedVecStretchingMap`. -/
@[simp, grind =] theorem restrictedVecStretchingMap_apply [Fintype 𝔸] [AddCommMonoid R] (F : 𝔸 → ℤ)
    (x : 𝔸 → R) (a : Set.range F) :
    restrictedVecStretchingMap F x a = vecStretchingMap F x a.1 := rfl

private theorem sum_image_univ_eq_sum_range {𝔸 M : Type*} [Fintype 𝔸] [AddCommMonoid M]
    (F : 𝔸 → ℤ) (g : ℤ → M) :
    ∑ c ∈ Finset.image F Finset.univ, g c = ∑ c : Set.range F, g c.1 := by
  classical
  have hrange : (Finset.image F Finset.univ : Finset ℤ) =
      Finset.univ.image (fun c : Set.range F ↦ c.1) := by ext z; simp
  rw [hrange, Finset.sum_image]
  intro x _ y _ hxy
  exact Subtype.ext hxy

/-- `restrictedStretchingMap F` maps convolution product to matrix product on `Set.range F`. -/
theorem restrictedStretchingMap_convMul [Fintype 𝔸] [NonUnitalSemiring R]
    (F : 𝔸 → ℤ) (T₁ T₂ : Matrix 𝔸 𝔸 R) :
    restrictedStretchingMap F (convMul F T₁ T₂) =
      restrictedStretchingMap F T₁ * restrictedStretchingMap F T₂ := by
  classical
  ext a b
  rw [restrictedStretchingMap_apply, stretchingMap_convMul, Matrix.mul_apply,
    sum_image_univ_eq_sum_range]
  rfl

/-- `restrictedStretchingMap F` intertwines `convAction` with `Matrix.mulVec` on `Set.range F`. -/
theorem restrictedVecStretchingMap_convAction [Fintype 𝔸] [NonUnitalSemiring R]
    (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) (x : 𝔸 → R) :
    restrictedVecStretchingMap F (convAction F T x) =
      restrictedStretchingMap F T *ᵥ restrictedVecStretchingMap F x := by
  classical
  ext a
  rw [restrictedVecStretchingMap_apply, vecStretchingMap_convAction, Matrix.mulVec, dotProduct,
    sum_image_univ_eq_sum_range]
  rfl

/-- When `F` is injective, `restrictedStretchingMap F` is injective. -/
theorem restrictedStretchingMap_injective_of_injective [Fintype 𝔸] [AddCommMonoid R]
    {F : 𝔸 → ℤ} (hF : Function.Injective F) :
    Function.Injective (restrictedStretchingMap F (R := R)) := by
  intro T₁ T₂ h
  apply stretchingMap_injective_of_injective hF
  ext a b
  by_cases ha : a ∈ Set.range F
  · by_cases hb : b ∈ Set.range F
    · exact congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩
    · rw [stretchingMap_apply_eq_zero_of_not_mem_range_right F T₁ a hb,
        stretchingMap_apply_eq_zero_of_not_mem_range_right F T₂ a hb]
  · rw [stretchingMap_apply_eq_zero_of_not_mem_range_left F T₁ ha b,
      stretchingMap_apply_eq_zero_of_not_mem_range_left F T₂ ha b]

/-- The restricted stretching determinant `\kappa(T) = \det \rho_F^\mathbb{A}(T)`. -/
noncomputable def hyperdet [Fintype 𝔸] [CommRing R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) : R :=
  (restrictedStretchingMap F T).det

/-- Definitional expansion of `hyperdet`. -/
theorem hyperdet_def [Fintype 𝔸] [CommRing R] (F : 𝔸 → ℤ) (T : Matrix 𝔸 𝔸 R) :
    hyperdet F T = (restrictedStretchingMap F T).det :=
  rfl

/-- Multiplicativity of `\kappa` with respect to convolution:
`\kappa(T₁ \ast T₂) = \kappa(T₁) \kappa(T₂)`. -/
theorem hyperdet_convMul [Fintype 𝔸] [CommRing R] (F : 𝔸 → ℤ) (T₁ T₂ : Matrix 𝔸 𝔸 R) :
    hyperdet F (convMul F T₁ T₂) = hyperdet F T₁ * hyperdet F T₂ := by
  classical
  rw [hyperdet_def, restrictedStretchingMap_convMul, Matrix.det_mul, ← hyperdet_def, ← hyperdet_def]

end AdjointAndRestricted

/-! ### 5. Permutation operators and fiber compatibility -/

section PermutationOperator

/-- The reversal permutation `r ∈ S_l` sending `s ↦ l - 1 - s` (`Fin.rev`). -/
def reversalPerm (l : ℕ) : Equiv.Perm (Fin l) := Fin.revPerm

/-- Pointwise evaluation of `reversalPerm`. -/
@[simp] theorem reversalPerm_apply (l : ℕ) (s : Fin l) : reversalPerm l s = Fin.rev s := rfl

/-- `reversalPerm l` is an involution: `r * r = 1`. -/
theorem reversalPerm_mul_self (l : ℕ) : reversalPerm l * reversalPerm l = 1 := by
  ext s; simp

/-- `reversalPerm l` equals its own inverse. -/
theorem reversalPerm_inv (l : ℕ) : (reversalPerm l)⁻¹ = reversalPerm l := rfl

/-- Right action of `\sigma \in S_l` on tuples `i : Fin l → ℤ`:
`(\sigma \cdot i)_s = i_{\sigma(s)}`. -/
def tuplePerm {l : ℕ} (σ : Equiv.Perm (Fin l)) (i : Fin l → ℤ) : Fin l → ℤ := fun s ↦ i (σ s)

/-- Definitional expansion of `tuplePerm`. -/
theorem tuplePerm_def {l : ℕ} (σ : Equiv.Perm (Fin l)) (i : Fin l → ℤ) :
    tuplePerm σ i = fun s ↦ i (σ s) := rfl

/-- Pointwise evaluation of `tuplePerm`. -/
@[simp, grind =] theorem tuplePerm_apply {l : ℕ} (σ : Equiv.Perm (Fin l)) (i : Fin l → ℤ)
    (s : Fin l) : tuplePerm σ i s = i (σ s) := rfl

/-- Identity permutation acts trivially on tuples. -/
@[simp] theorem tuplePerm_one {l : ℕ} (i : Fin l → ℤ) :
    tuplePerm (1 : Equiv.Perm (Fin l)) i = i := rfl

/-- Composition law
`tuplePerm \sigma_1 (tuplePerm \sigma_2 i) = tuplePerm (\sigma_2 * \sigma_1) i`. -/
theorem tuplePerm_tuplePerm {l : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin l)) (i : Fin l → ℤ) :
    tuplePerm σ₁ (tuplePerm σ₂ i) = tuplePerm (σ₂ * σ₁) i := rfl

/-- Injectivity of `tuplePerm \sigma`. -/
theorem tuplePerm_injective {l : ℕ} (σ : Equiv.Perm (Fin l)) :
    Function.Injective (tuplePerm σ) := by
  intro i j h
  ext s
  have hs := congrFun h (σ.symm s)
  simpa using hs

/-- If `\sigma` preserves `𝔸`, then `\sigma ^ k` preserves `𝔸` for every `k : ℕ`. -/
theorem tuplePerm_mem_pow_of_mem {l : ℕ} {𝔸 : Set (Fin l → ℤ)} {σ : Equiv.Perm (Fin l)}
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸) (k : ℕ) (x : 𝔸) :
    tuplePerm (σ ^ k) x.1 ∈ 𝔸 := by
  induction k with
  | zero =>
    rw [pow_zero, tuplePerm_one]
    exact x.2
  | succ k hk =>
    rw [pow_succ, ← tuplePerm_tuplePerm]
    exact hσ ⟨tuplePerm (σ ^ k) x.1, hk⟩

private theorem perm_inv_eq_pow_pred {l : ℕ} (σ : Equiv.Perm (Fin l)) :
    σ⁻¹ = σ ^ (orderOf σ - 1) := by
  have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
  have hpos : 0 < orderOf σ := hfin.orderOf_pos
  have hpow : σ * σ ^ (orderOf σ - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  exact inv_eq_of_mul_eq_one_right hpow

/-- If `\sigma` preserves `𝔸`, then `\sigma⁻¹` automatically preserves `𝔸` (no finiteness on `𝔸`
is required because `Equiv.Perm (Fin l)` is finite). -/
theorem tuplePerm_mem_inv_of_mem {l : ℕ} {𝔸 : Set (Fin l → ℤ)} {σ : Equiv.Perm (Fin l)}
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸) (x : 𝔸) :
    tuplePerm σ⁻¹ x.1 ∈ 𝔸 := by
  rw [perm_inv_eq_pow_pred σ]
  exact tuplePerm_mem_pow_of_mem hσ (orderOf σ - 1) x

/-- Bijection on a finite subset `𝔸 : Set (Fin l → ℤ)` induced by `\sigma` preserving `𝔸`. -/
noncomputable def permEquivOfSub {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸]
    (σ : Equiv.Perm (Fin l)) (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸) : 𝔸 ≃ 𝔸 :=
  Equiv.ofBijective (fun x : 𝔸 ↦ ⟨tuplePerm σ x.1, hσ x⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h ↦
      Subtype.ext (tuplePerm_injective σ (congrArg Subtype.val h)))

/-- Evaluation of `permEquivOfSub`. -/
@[simp]
theorem permEquivOfSub_apply {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸]
    (σ : Equiv.Perm (Fin l)) (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸) (x : 𝔸) :
    permEquivOfSub σ hσ x = ⟨tuplePerm σ x.1, hσ x⟩ :=
  rfl

/-- Sharp well-definedness condition for `R_\sigma` on `\rho_F(\mathrm{Mat}(\mathbb{A}))`:
`F` respects `\sigma`-fibers on `𝔸`. -/
def IsSubPermCompatible {l : ℕ} {𝔸 : Set (Fin l → ℤ)}
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l)) (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸) : Prop :=
  ∀ i j : 𝔸, F i = F j → F ⟨tuplePerm σ i.1, hσ i⟩ = F ⟨tuplePerm σ j.1, hσ j⟩

/-- `IsSubPermCompatible` holds automatically whenever `F` is injective. -/
theorem isSubPermCompatible_of_injective {l : ℕ} {𝔸 : Set (Fin l → ℤ)}
    {F : 𝔸 → ℤ} (hF : Function.Injective F) (σ : Equiv.Perm (Fin l))
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸) :
    IsSubPermCompatible F σ hσ := by
  intro i j hij
  have hij' : i = j := hF hij
  subst hij'
  rfl

/-- Fiber compatibility composes: if `F` is `\sigma_1`-compatible and `\sigma_2`-compatible on
`𝔸`, then `F` is `(\sigma_2 * \sigma_1)`-compatible on `𝔸`. -/
theorem IsSubPermCompatible.comp {l : ℕ} {𝔸 : Set (Fin l → ℤ)} {F : 𝔸 → ℤ}
    {σ₁ σ₂ : Equiv.Perm (Fin l)}
    {hσ₁ : ∀ x : 𝔸, tuplePerm σ₁ x.1 ∈ 𝔸}
    {hσ₂ : ∀ x : 𝔸, tuplePerm σ₂ x.1 ∈ 𝔸}
    (hcompat₁ : IsSubPermCompatible F σ₁ hσ₁)
    (hcompat₂ : IsSubPermCompatible F σ₂ hσ₂) :
    IsSubPermCompatible F (σ₂ * σ₁) (fun x ↦ hσ₁ ⟨tuplePerm σ₂ x.1, hσ₂ x⟩) := by
  intro i j hij
  exact hcompat₁ ⟨tuplePerm σ₂ i.1, hσ₂ i⟩ ⟨tuplePerm σ₂ j.1, hσ₂ j⟩ (hcompat₂ i j hij)

/-- Fiber compatibility is preserved by powers `\sigma ^ k`. -/
theorem IsSubPermCompatible.pow {l : ℕ} {𝔸 : Set (Fin l → ℤ)} {F : 𝔸 → ℤ}
    {σ : Equiv.Perm (Fin l)} {hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸}
    (hcompat : IsSubPermCompatible F σ hσ) (k : ℕ) :
    IsSubPermCompatible F (σ ^ k) (tuplePerm_mem_pow_of_mem hσ k) := by
  induction k with
  | zero =>
    intro i j hij
    have hi : (⟨tuplePerm (σ ^ 0) i.1, tuplePerm_mem_pow_of_mem hσ 0 i⟩ : 𝔸) = i :=
      Subtype.ext (by dsimp only; rw [pow_zero, tuplePerm_one])
    have hj : (⟨tuplePerm (σ ^ 0) j.1, tuplePerm_mem_pow_of_mem hσ 0 j⟩ : 𝔸) = j :=
      Subtype.ext (by dsimp only; rw [pow_zero, tuplePerm_one])
    rw [hi, hj]
    exact hij
  | succ k ih =>
    intro i j hij
    have hi : (⟨tuplePerm (σ ^ (k + 1)) i.1, tuplePerm_mem_pow_of_mem hσ (k + 1) i⟩ : 𝔸) =
        ⟨tuplePerm σ (tuplePerm (σ ^ k) i.1),
          hσ ⟨tuplePerm (σ ^ k) i.1, tuplePerm_mem_pow_of_mem hσ k i⟩⟩ :=
      Subtype.ext (by dsimp only; rw [pow_succ, ← tuplePerm_tuplePerm])
    have hj : (⟨tuplePerm (σ ^ (k + 1)) j.1, tuplePerm_mem_pow_of_mem hσ (k + 1) j⟩ : 𝔸) =
        ⟨tuplePerm σ (tuplePerm (σ ^ k) j.1),
          hσ ⟨tuplePerm (σ ^ k) j.1, tuplePerm_mem_pow_of_mem hσ k j⟩⟩ :=
      Subtype.ext (by dsimp only; rw [pow_succ, ← tuplePerm_tuplePerm])
    rw [hi, hj]
    exact hcompat _ _ (ih i j hij)

/-- Fiber compatibility is automatically inherited by `\sigma⁻¹`. -/
theorem IsSubPermCompatible.inv {l : ℕ} {𝔸 : Set (Fin l → ℤ)} {F : 𝔸 → ℤ}
    {σ : Equiv.Perm (Fin l)} {hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸}
    (hcompat : IsSubPermCompatible F σ hσ) :
    IsSubPermCompatible F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) := by
  intro i j hij
  have hinv := perm_inv_eq_pow_pred σ
  have hi : (⟨tuplePerm σ⁻¹ i.1, tuplePerm_mem_inv_of_mem hσ i⟩ : 𝔸) =
      ⟨tuplePerm (σ ^ (orderOf σ - 1)) i.1, tuplePerm_mem_pow_of_mem hσ (orderOf σ - 1) i⟩ :=
    Subtype.ext (by dsimp only; rw [hinv])
  have hj : (⟨tuplePerm σ⁻¹ j.1, tuplePerm_mem_inv_of_mem hσ j⟩ : 𝔸) =
      ⟨tuplePerm (σ ^ (orderOf σ - 1)) j.1, tuplePerm_mem_pow_of_mem hσ (orderOf σ - 1) j⟩ :=
    Subtype.ext (by dsimp only; rw [hinv])
  rw [hi, hj]
  exact hcompat.pow (orderOf σ - 1) i j hij

/-- Key fiber invariance: when `IsSubPermCompatible` holds,
`stretchingMap F T₁ = stretchingMap F T₂` implies
`stretchingMap (F ∘ permEquivOfSub σ hσ) T₁ = stretchingMap (F ∘ permEquivOfSub σ hσ) T₂`. -/
theorem stretchingMap_comp_perm_congr {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸]
    {R : Type*} [CommRing R] {F : 𝔸 → ℤ} {σ : Equiv.Perm (Fin l)}
    {hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸}
    (hcompat : IsSubPermCompatible F σ hσ)
    {T₁ T₂ : Matrix 𝔸 𝔸 R} (hT : stretchingMap F T₁ = stretchingMap F T₂) :
    stretchingMap (fun x : 𝔸 ↦ F ⟨tuplePerm σ x.1, hσ x⟩) T₁ =
      stretchingMap (fun x : 𝔸 ↦ F ⟨tuplePerm σ x.1, hσ x⟩) T₂ := by
  classical
  let g : ℤ → ℤ := fun c ↦
    if hc : c ∈ Set.range F then F ⟨tuplePerm σ (Classical.choose hc).1, hσ _⟩ else 0
  have hg (i : 𝔸) : g (F i) = F ⟨tuplePerm σ i.1, hσ i⟩ := by
    have hi : F i ∈ Set.range F := ⟨i, rfl⟩
    simp only [g, hi, ↓reduceDIte]
    exact hcompat _ i (Classical.choose_spec hi)
  have hsum_eq :
      ∀ (f : 𝔸 → 𝔸 → R) (a b : ℤ),
        (∑ i : 𝔸, ∑ j : 𝔸,
          if F ⟨tuplePerm σ i.1, hσ i⟩ = a ∧ F ⟨tuplePerm σ j.1, hσ j⟩ = b then f i j else 0) =
        ∑ c ∈ Finset.image F Finset.univ, ∑ d ∈ Finset.image F Finset.univ,
          if g c = a ∧ g d = b then
            (∑ i : 𝔸, ∑ j : 𝔸, if F i = c ∧ F j = d then f i j else 0) else 0 := by
    intro f a b
    have h1 :
        (∑ c ∈ Finset.image F Finset.univ, ∑ d ∈ Finset.image F Finset.univ,
          if g c = a ∧ g d = b then
            (∑ i : 𝔸, ∑ j : 𝔸, if F i = c ∧ F j = d then f i j else 0) else 0) =
        ∑ c ∈ Finset.image F Finset.univ, ∑ d ∈ Finset.image F Finset.univ,
          ∑ i : 𝔸, ∑ j : 𝔸,
            if g c = a ∧ g d = b then (if F i = c ∧ F j = d then f i j else 0) else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hgcd : g c = a ∧ g d = b
      · simp [hgcd]
      · simp [hgcd]
    rw [h1]
    simp_rw [Finset.sum_comm (s := Finset.image F Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (F i), Finset.sum_eq_single (F j)]
    · simp only [hg i, hg j, and_self, ↓reduceIte]
    · intro d _ hd; simp [hd.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_image_of_mem F (Finset.mem_univ j)))
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [hc.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_image_of_mem F (Finset.mem_univ i)))
  ext a b
  rw [stretchingMap_apply, stretchingMap_apply,
    hsum_eq (fun i j ↦ T₁ i j) a b, hsum_eq (fun i j ↦ T₂ i j) a b]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hgcd : g c = a ∧ g d = b
  · have hcd := congrFun (congrFun hT c) d
    simp only [stretchingMap_apply] at hcd
    simp [hgcd, hcd]
  · simp [hgcd]

/-- The permutation operator `R_\sigma` on `Set.range (stretchingMap F)` sending `\rho_F(T)` to
`\rho_{F \circ \sigma}(T)` (well-defined whenever `IsSubPermCompatible F \sigma h\sigma` holds). -/
noncomputable def permOp {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l)) (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (M : Set.range (stretchingMap F (R := R))) : Matrix ℤ ℤ R :=
  stretchingMap (fun x : 𝔸 ↦ F ⟨tuplePerm σ x.1, hσ x⟩) (Classical.choose M.2)

/-- Evaluation of `permOp` on `stretchingMap F T` under fiber compatibility:
`R_\sigma(\rho_F(T)) = \rho_{F \circ \sigma}(T)`. -/
theorem permOp_stretchingMap {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l)) (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F σ hσ) (T : Matrix 𝔸 𝔸 R) :
    permOp F σ hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩ =
      stretchingMap (fun x : 𝔸 ↦ F ⟨tuplePerm σ x.1, hσ x⟩) T :=
  stretchingMap_comp_perm_congr hcompat (Classical.choose_spec M_mem)
where
  M_mem : stretchingMap F T ∈ Set.range (stretchingMap F (R := R)) := ⟨T, rfl⟩

/-- `permOp` maps into `Set.range (stretchingMap F)` whenever `\sigma` preserves `𝔸`. -/
theorem permOp_mem_range {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l)) (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (M : Set.range (stretchingMap F (R := R))) :
    permOp F σ hσ M ∈ Set.range (stretchingMap F (R := R)) := by
  let e : 𝔸 ≃ 𝔸 := permEquivOfSub σ hσ
  let T₀ : Matrix 𝔸 𝔸 R := Classical.choose M.2
  refine ⟨T₀.submatrix e.symm e.symm, ?_⟩
  ext a b
  have hdef : permOp F σ hσ M a b =
      stretchingMap (fun x : 𝔸 ↦ F (e x)) T₀ a b := rfl
  rw [hdef]
  simp only [stretchingMap_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.symm_apply_apply]

/-- Composition law `R_{\sigma_1}(R_{\sigma_2}(\rho_F(T))) = R_{\sigma_2 * \sigma_1}(\rho_F(T))`
under fiber compatibility. -/
theorem permOp_comp {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ₁ σ₂ : Equiv.Perm (Fin l))
    (hσ₁ : ∀ x : 𝔸, tuplePerm σ₁ x.1 ∈ 𝔸)
    (hσ₂ : ∀ x : 𝔸, tuplePerm σ₂ x.1 ∈ 𝔸)
    (hcompat₁ : IsSubPermCompatible F σ₁ hσ₁)
    (hcompat₂ : IsSubPermCompatible F σ₂ hσ₂)
    (T : Matrix 𝔸 𝔸 R) :
    permOp F σ₁ hσ₁ ⟨permOp F σ₂ hσ₂ ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
      permOp_mem_range F σ₂ hσ₂ ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ =
      permOp F (σ₂ * σ₁) (fun x ↦ hσ₁ ⟨tuplePerm σ₂ x.1, hσ₂ x⟩)
        ⟨stretchingMap F T, ⟨T, rfl⟩⟩ := by
  let hσ₁₂ : ∀ x : 𝔸, tuplePerm (σ₂ * σ₁) x.1 ∈ 𝔸 :=
    fun x ↦ hσ₁ ⟨tuplePerm σ₂ x.1, hσ₂ x⟩
  have hcompat₁₂ : IsSubPermCompatible F (σ₂ * σ₁) hσ₁₂ :=
    hcompat₁.comp hcompat₂
  let e₂ : 𝔸 ≃ 𝔸 := permEquivOfSub σ₂ hσ₂
  have he₂ :
      permOp F σ₂ hσ₂ ⟨stretchingMap F T, ⟨T, rfl⟩⟩ =
        stretchingMap F (T.submatrix e₂.symm e₂.symm) := by
    rw [permOp_stretchingMap F σ₂ hσ₂ hcompat₂ T]
    ext a b
    have hsubf :
        (fun x : 𝔸 ↦ F ⟨tuplePerm σ₂ x.1, hσ₂ x⟩) = fun x : 𝔸 ↦ F (e₂ x) := rfl
    rw [hsubf]
    simp only [stretchingMap_apply, Matrix.submatrix_apply]
    conv_rhs => rw [← e₂.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← e₂.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
  have hsub :
      (⟨permOp F σ₂ hσ₂ ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
        permOp_mem_range F σ₂ hσ₂ ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ :
        Set.range (stretchingMap F (R := R))) =
      ⟨stretchingMap F (T.submatrix e₂.symm e₂.symm), ⟨T.submatrix e₂.symm e₂.symm, rfl⟩⟩ :=
    Subtype.ext he₂
  rw [hsub, permOp_stretchingMap F σ₁ hσ₁ hcompat₁,
    permOp_stretchingMap F (σ₂ * σ₁) hσ₁₂ hcompat₁₂]
  ext a b
  have hsubf :
      (fun x : 𝔸 ↦ F ⟨tuplePerm σ₁ x.1, hσ₁ x⟩) =
        fun x : 𝔸 ↦ F (permEquivOfSub σ₁ hσ₁ x) := rfl
  rw [hsubf]
  simp only [stretchingMap_apply, Matrix.submatrix_apply]
  rw [← e₂.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← e₂.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h_eq_i :
      (⟨tuplePerm σ₁ (e₂ i).1, hσ₁ (e₂ i)⟩ : 𝔸) = ⟨tuplePerm (σ₂ * σ₁) i.1, hσ₁₂ i⟩ := by
    ext s
    rfl
  have h_eq_j :
      (⟨tuplePerm σ₁ (e₂ j).1, hσ₁ (e₂ j)⟩ : 𝔸) = ⟨tuplePerm (σ₂ * σ₁) j.1, hσ₁₂ j⟩ := by
    ext s
    rfl
  simp only [permEquivOfSub_apply, Equiv.symm_apply_apply, h_eq_i, h_eq_j]

/-- Left inverse law `R_{\sigma⁻¹}(R_\sigma(\rho_F(T))) = \rho_F(T)` under sharp fiber
compatibility of `\sigma`. -/
theorem permOp_inv_left {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l))
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F σ hσ)
    (T : Matrix 𝔸 𝔸 R) :
    permOp F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ)
      ⟨permOp F σ hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
        permOp_mem_range F σ hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ =
      stretchingMap F T := by
  let hσinv : ∀ x : 𝔸, tuplePerm σ⁻¹ x.1 ∈ 𝔸 := tuplePerm_mem_inv_of_mem hσ
  have hcompat_inv : IsSubPermCompatible F σ⁻¹ hσinv := hcompat.inv
  let hσ₁₂ : ∀ x : 𝔸, tuplePerm (σ * σ⁻¹) x.1 ∈ 𝔸 := fun x ↦ hσinv ⟨tuplePerm σ x.1, hσ x⟩
  have hcompat₁₂ : IsSubPermCompatible F (σ * σ⁻¹) hσ₁₂ := hcompat_inv.comp hcompat
  rw [permOp_comp F σ⁻¹ σ hσinv hσ hcompat_inv hcompat T,
    permOp_stretchingMap F (σ * σ⁻¹) hσ₁₂ hcompat₁₂ T]
  ext a b
  simp only [stretchingMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : (⟨tuplePerm (σ * σ⁻¹) i.1, hσ₁₂ i⟩ : 𝔸) = i := Subtype.ext (by ext s; simp)
  have hj : (⟨tuplePerm (σ * σ⁻¹) j.1, hσ₁₂ j⟩ : 𝔸) = j := Subtype.ext (by ext s; simp)
  rw [hi, hj]

/-- Right inverse law `R_\sigma(R_{\sigma⁻¹}(\rho_F(T))) = \rho_F(T)` under sharp fiber
compatibility of `\sigma`. -/
theorem permOp_inv_right {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l))
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F σ hσ)
    (T : Matrix 𝔸 𝔸 R) :
    permOp F σ hσ
      ⟨permOp F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
        permOp_mem_range F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ =
      stretchingMap F T := by
  let hσinv : ∀ x : 𝔸, tuplePerm σ⁻¹ x.1 ∈ 𝔸 := tuplePerm_mem_inv_of_mem hσ
  have hcompat_inv : IsSubPermCompatible F σ⁻¹ hσinv := hcompat.inv
  let hσ₁₂ : ∀ x : 𝔸, tuplePerm (σ⁻¹ * σ) x.1 ∈ 𝔸 := fun x ↦ hσ ⟨tuplePerm σ⁻¹ x.1, hσinv x⟩
  have hcompat₁₂ : IsSubPermCompatible F (σ⁻¹ * σ) hσ₁₂ := hcompat.comp hcompat_inv
  rw [permOp_comp F σ σ⁻¹ hσ hσinv hcompat hcompat_inv T,
    permOp_stretchingMap F (σ⁻¹ * σ) hσ₁₂ hcompat₁₂ T]
  ext a b
  simp only [stretchingMap_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hi : (⟨tuplePerm (σ⁻¹ * σ) i.1, hσ₁₂ i⟩ : 𝔸) = i := Subtype.ext (by ext s; simp)
  have hj : (⟨tuplePerm (σ⁻¹ * σ) j.1, hσ₁₂ j⟩ : 𝔸) = j := Subtype.ext (by ext s; simp)
  rw [hi, hj]

/-- Two-sided inverse laws `R_{\sigma⁻¹}(R_\sigma(\rho_F(T))) = \rho_F(T)` and
`R_\sigma(R_{\sigma⁻¹}(\rho_F(T))) = \rho_F(T)` under sharp fiber compatibility. -/
theorem permOp_inv {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l))
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F σ hσ)
    (T : Matrix 𝔸 𝔸 R) :
    permOp F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ)
      ⟨permOp F σ hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
        permOp_mem_range F σ hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ =
      stretchingMap F T ∧
    permOp F σ hσ
      ⟨permOp F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
        permOp_mem_range F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ =
      stretchingMap F T :=
  ⟨permOp_inv_left F σ hσ hcompat T, permOp_inv_right F σ hσ hcompat T⟩

/-- Two-sided inverse laws when `F` is injective. -/
theorem permOp_inv_of_injective {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    {F : 𝔸 → ℤ} (hF : Function.Injective F) (σ : Equiv.Perm (Fin l))
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (T : Matrix 𝔸 𝔸 R) :
    permOp F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ)
      ⟨permOp F σ hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
        permOp_mem_range F σ hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ =
      stretchingMap F T ∧
    permOp F σ hσ
      ⟨permOp F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
        permOp_mem_range F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ =
      stretchingMap F T :=
  permOp_inv F σ hσ (isSubPermCompatible_of_injective hF σ hσ) T

/-- `Set.range (stretchingMap F)` is closed under addition. -/
theorem add_mem_range_stretchingMap {𝔸 R : Type*} [Fintype 𝔸] [AddCommMonoid R]
    {F : 𝔸 → ℤ} {M₁ M₂ : Matrix ℤ ℤ R}
    (h₁ : M₁ ∈ Set.range (stretchingMap F (R := R)))
    (h₂ : M₂ ∈ Set.range (stretchingMap F (R := R))) :
    M₁ + M₂ ∈ Set.range (stretchingMap F (R := R)) := by
  rcases h₁ with ⟨T₁, rfl⟩
  rcases h₂ with ⟨T₂, rfl⟩
  exact ⟨T₁ + T₂, stretchingMap_add F T₁ T₂⟩

/-- `Set.range (stretchingMap F)` is closed under scalar multiplication. -/
theorem smul_mem_range_stretchingMap {𝔸 R S : Type*} [Fintype 𝔸] [AddCommMonoid R]
    [Monoid S] [DistribMulAction S R] {F : 𝔸 → ℤ} (c : S) {M : Matrix ℤ ℤ R}
    (h : M ∈ Set.range (stretchingMap F (R := R))) :
    c • M ∈ Set.range (stretchingMap F (R := R)) := by
  rcases h with ⟨T, rfl⟩
  exact ⟨c • T, stretchingMap_smul F c T⟩

/-- `permOp F \sigma h\sigma` is additive on `Set.range (stretchingMap F)` under fiber
compatibility. -/
theorem permOp_add {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l)) (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F σ hσ)
    (M₁ M₂ : Set.range (stretchingMap F (R := R))) :
    permOp F σ hσ ⟨M₁.1 + M₂.1, add_mem_range_stretchingMap M₁.2 M₂.2⟩ =
      permOp F σ hσ M₁ + permOp F σ hσ M₂ := by
  rcases M₁ with ⟨_, ⟨T₁, rfl⟩⟩
  rcases M₂ with ⟨_, ⟨T₂, rfl⟩⟩
  have hsum :
      (⟨stretchingMap F T₁ + stretchingMap F T₂,
          add_mem_range_stretchingMap ⟨T₁, rfl⟩ ⟨T₂, rfl⟩⟩ :
        Set.range (stretchingMap F (R := R))) =
      ⟨stretchingMap F (T₁ + T₂), ⟨T₁ + T₂, rfl⟩⟩ :=
    Subtype.ext (stretchingMap_add F T₁ T₂).symm
  rw [hsum, permOp_stretchingMap F σ hσ hcompat (T₁ + T₂),
    permOp_stretchingMap F σ hσ hcompat T₁, permOp_stretchingMap F σ hσ hcompat T₂,
    stretchingMap_add]

/-- `permOp F \sigma h\sigma` commutes with scalar multiplication on `Set.range (stretchingMap F)`
under fiber compatibility. -/
theorem permOp_smul {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ) (σ : Equiv.Perm (Fin l)) (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F σ hσ)
    (c : R) (M : Set.range (stretchingMap F (R := R))) :
    permOp F σ hσ ⟨c • M.1, smul_mem_range_stretchingMap c M.2⟩ =
      c • permOp F σ hσ M := by
  rcases M with ⟨_, ⟨T, rfl⟩⟩
  have hsmul :
      (⟨c • stretchingMap F T, smul_mem_range_stretchingMap c ⟨T, rfl⟩⟩ :
        Set.range (stretchingMap F (R := R))) =
      ⟨stretchingMap F (c • T), ⟨c • T, rfl⟩⟩ :=
    Subtype.ext (stretchingMap_smul F c T).symm
  rw [hsmul, permOp_stretchingMap F σ hσ hcompat (c • T),
    permOp_stretchingMap F σ hσ hcompat T, stretchingMap_smul]

/-- Involution property `R_r(R_r(\rho_F(T))) = \rho_F(T)` for the reversal permutation
`reversalPerm l` under fiber compatibility. -/
theorem permOp_reversalPerm {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R]
    (F : 𝔸 → ℤ)
    (hσ : ∀ x : 𝔸, tuplePerm (reversalPerm l) x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F (reversalPerm l) hσ)
    (T : Matrix 𝔸 𝔸 R) :
    permOp F (reversalPerm l) hσ
      ⟨permOp F (reversalPerm l) hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩,
        permOp_mem_range F (reversalPerm l) hσ ⟨stretchingMap F T, ⟨T, rfl⟩⟩⟩ =
      stretchingMap F T :=
  permOp_inv_left F (reversalPerm l) hσ hcompat T

/-- Scoped `AddCommMonoid` instance on `Set.range (stretchingMap F)`. -/
scoped instance instAddCommMonoidRangeStretchingMap {𝔸 R : Type*} [Fintype 𝔸] [CommRing R]
    (F : 𝔸 → ℤ) : AddCommMonoid (Set.range (stretchingMap F (R := R))) where
  zero := ⟨0, ⟨0, stretchingMap_zero F⟩⟩
  add M₁ M₂ := ⟨M₁.1 + M₂.1, add_mem_range_stretchingMap M₁.2 M₂.2⟩
  nsmul n M := ⟨n • M.1, smul_mem_range_stretchingMap n M.2⟩
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_smul ℕ _)
  nsmul_succ _ _ := Subtype.ext (succ_nsmul _ _)
  add_comm _ _ := Subtype.ext (add_comm _ _)
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)

/-- Scoped `Module R` instance on `Set.range (stretchingMap F)`. -/
scoped instance instModuleRangeStretchingMap {𝔸 R : Type*} [Fintype 𝔸] [CommRing R]
    (F : 𝔸 → ℤ) : Module R (Set.range (stretchingMap F (R := R))) where
  smul c M := ⟨c • M.1, smul_mem_range_stretchingMap c M.2⟩
  one_smul _ := Subtype.ext (one_smul R _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_zero _ := Subtype.ext (smul_zero _)
  smul_add _ _ _ := Subtype.ext (smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (add_smul _ _ _)
  zero_smul _ := Subtype.ext (zero_smul R _)

section
variable {l : ℕ} {𝔸 : Set (Fin l → ℤ)} [Fintype 𝔸] {R : Type*} [CommRing R] (F : 𝔸 → ℤ)

/-- Permutation operator `R_\sigma` as an `R`-linear map on `Set.range (stretchingMap F)`. -/
noncomputable def permOpLinearMap (σ : Equiv.Perm (Fin l))
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸) (hcompat : IsSubPermCompatible F σ hσ) :
    Set.range (stretchingMap F (R := R)) →ₗ[R] Set.range (stretchingMap F (R := R)) where
  toFun M := ⟨permOp F σ hσ M, permOp_mem_range F σ hσ M⟩
  map_add' M₁ M₂ := Subtype.ext (permOp_add F σ hσ hcompat M₁ M₂)
  map_smul' c M := Subtype.ext (permOp_smul F σ hσ hcompat c M)

/-- Composition law `R_{\sigma_1} \circ R_{\sigma_2} = R_{\sigma_2 * \sigma_1}`. -/
theorem permOpLinearMap_comp (σ₁ σ₂ : Equiv.Perm (Fin l))
    (hσ₁ : ∀ x : 𝔸, tuplePerm σ₁ x.1 ∈ 𝔸) (hσ₂ : ∀ x : 𝔸, tuplePerm σ₂ x.1 ∈ 𝔸)
    (hcompat₁ : IsSubPermCompatible F σ₁ hσ₁) (hcompat₂ : IsSubPermCompatible F σ₂ hσ₂) :
    (permOpLinearMap (R := R) F σ₁ hσ₁ hcompat₁).comp
        (permOpLinearMap (R := R) F σ₂ hσ₂ hcompat₂) =
      permOpLinearMap F (σ₂ * σ₁) (fun x ↦ hσ₁ ⟨tuplePerm σ₂ x.1, hσ₂ x⟩)
        (hcompat₁.comp hcompat₂) :=
  LinearMap.ext fun ⟨_, ⟨T, rfl⟩⟩ ↦ Subtype.ext (permOp_comp F σ₁ σ₂ hσ₁ hσ₂ hcompat₁ hcompat₂ T)

/-- Permutation operator `R_\sigma` as an `R`-linear automorphism. -/
noncomputable def permOpLinearEquiv (σ : Equiv.Perm (Fin l))
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F σ hσ) :
    Set.range (stretchingMap F (R := R)) ≃ₗ[R] Set.range (stretchingMap F (R := R)) where
  __ := permOpLinearMap (R := R) F σ hσ hcompat
  invFun := permOpLinearMap (R := R) F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) hcompat.inv
  left_inv := fun ⟨_, ⟨T, rfl⟩⟩ ↦
    Subtype.ext (permOp_inv_left F σ hσ hcompat T)
  right_inv := fun ⟨_, ⟨T, rfl⟩⟩ ↦
    Subtype.ext (permOp_inv_right F σ hσ hcompat T)

/-- Inverse law `R_\sigma^{-1} = R_{\sigma^{-1}}`. -/
theorem permOpLinearEquiv_symm (σ : Equiv.Perm (Fin l))
    (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸)
    (hcompat : IsSubPermCompatible F σ hσ) :
    (permOpLinearEquiv (R := R) F σ hσ hcompat).symm =
      permOpLinearEquiv F σ⁻¹ (tuplePerm_mem_inv_of_mem hσ) hcompat.inv :=
  LinearEquiv.ext fun _ ↦ rfl

end

/-- Non-degenerate witness of `IsSubPermCompatible` for a non-injective `F`:
on `\mathbb{A} = \{0, 1\}^2 \subset \mathbb{Z}^2`, `\sigma = \mathrm{swap}(0, 1)`, and
`F(x_0, x_1) = x_0 + x_1`, `\sigma` preserves `\mathbb{A}`, `F` is `\sigma`-compatible on
fibers (`IsSubPermCompatible F \sigma h\sigma`), `F` is not injective, and
`R_\sigma(\rho_F(E_{(0,1),(0,1)}))_{1,1} = 1`. -/
theorem isSubPermCompatible_witness :
    let 𝔸 : Set (Fin 2 → ℤ) := {i | ∀ s, i s = 0 ∨ i s = 1}
    let instFin : Fintype 𝔸 :=
      Fintype.ofEquiv (Fin 2 → Fin 2)
        { toFun := fun f ↦ ⟨fun s ↦ (f s : ℤ), fun s ↦ by
            dsimp only
            rcases Fin.exists_fin_two.mp ⟨f s, rfl⟩ with h | h <;> rw [h] <;> simp⟩
          invFun := fun x s ↦ ⟨(x.1 s).toNat, by rcases x.2 s with h | h <;> simp [h]⟩
          left_inv := fun f ↦ funext fun s ↦ Fin.ext (Int.toNat_natCast _)
          right_inv := fun x ↦ Subtype.ext (funext fun s ↦ by
            rcases x.2 s with h | h <;> simp [h]) }
    let σ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
    let F : 𝔸 → ℤ := fun x ↦ x.1 0 + x.1 1
    ∃ (hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸),
      IsSubPermCompatible F σ hσ ∧
      ¬ Function.Injective F ∧
      let x₀ : 𝔸 := ⟨![0, 1], fun s ↦ by fin_cases s <;> simp⟩
      let T : Matrix 𝔸 𝔸 ℂ := Matrix.single x₀ x₀ 1
      @permOp 2 𝔸 instFin ℂ _ F σ hσ
        ⟨@stretchingMap 𝔸 ℂ instFin _ F T, ⟨T, rfl⟩⟩ 1 1 = 1 := by
  intro 𝔸 instFin σ F
  have hσ : ∀ x : 𝔸, tuplePerm σ x.1 ∈ 𝔸 := fun x s ↦ x.2 (σ s)
  have hcompat : IsSubPermCompatible F σ hσ := by
    intro i j hij
    have hi : F ⟨tuplePerm σ i.1, hσ i⟩ = F i := by
      simp only [F, tuplePerm_apply, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact add_comm _ _
    have hj : F ⟨tuplePerm σ j.1, hσ j⟩ = F j := by
      simp only [F, tuplePerm_apply, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact add_comm _ _
    rw [hi, hj, hij]
  refine ⟨hσ, hcompat, ?_, ?_⟩
  · intro hinj
    let x₀ : 𝔸 := ⟨![0, 1], fun s ↦ by fin_cases s <;> simp⟩
    let x₁ : 𝔸 := ⟨![1, 0], fun s ↦ by fin_cases s <;> simp⟩
    have h01 : x₀ = x₁ := hinj (by simp [F, x₀, x₁])
    have h0 := congrFun (congrArg Subtype.val h01) 0
    simp [x₀, x₁] at h0
  · intro x₀ T
    dsimp only [T]
    rw [@permOp_stretchingMap 2 𝔸 instFin ℂ _ F σ hσ hcompat (Matrix.single x₀ x₀ 1),
      @stretchingMap_single 𝔸 ℂ instFin _ _ _ x₀ x₀ 1 1 1]
    have hFx : F ⟨tuplePerm σ x₀.1, hσ x₀⟩ = 1 := by simp [F, tuplePerm_apply, σ, x₀]
    simp [hFx]

/-- Counterexample showing that `R_\sigma(\rho_F(T)) := \rho_{F \circ \sigma}(T)` is not
well-defined on `\mathrm{range}(\rho_F)` without fiber compatibility: on `\mathbb{A} = \{0,1\}^2`
with `\sigma = \mathrm{swap}` and `F(0,0) = F(0,1) = 0`, `F(1,0) = 1`, `F(1,1) = 2`, the rank-one
matrix units `T₁ = E_{(0,0),(0,0)}` and `T₂ = E_{(0,1),(0,1)}` satisfy `\rho_F(T₁) = \rho_F(T₂)`
while `\rho_{F \circ \sigma}(T₁) \neq \rho_{F \circ \sigma}(T₂)`. -/
theorem erratum_permOp_not_wellDefined_witness :
    let 𝔸 := Fin 2 → Fin 2
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let F : 𝔸 → ℤ := fun i ↦ if i 0 = 0 then 0 else if i 1 = 0 then 1 else 2
    let T₁ : Matrix 𝔸 𝔸 ℂ := Matrix.single (fun _ ↦ 0) (fun _ ↦ 0) 1
    let T₂ : Matrix 𝔸 𝔸 ℂ := Matrix.single ![0, 1] ![0, 1] 1
    stretchingMap F T₁ = stretchingMap F T₂ ∧
      stretchingMap (fun i : 𝔸 ↦ F (fun s ↦ i (σ s))) T₁ ≠
        stretchingMap (fun i : 𝔸 ↦ F (fun s ↦ i (σ s))) T₂ := by
  intro 𝔸 σ F T₁ T₂
  refine ⟨?_, ?_⟩
  · ext a b
    rw [stretchingMap_single, stretchingMap_single]
    have h0 : F (fun _ ↦ 0) = 0 := rfl
    have h1 : F ![0, 1] = 0 := rfl
    rw [h0, h1]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [stretchingMap_single, stretchingMap_single] at h00
    have ha : F (fun s ↦ (fun _ : Fin 2 ↦ (0 : Fin 2)) (σ s)) = 0 := rfl
    have hb : F (fun s ↦ (![(0 : Fin 2), 1] : 𝔸) (σ s)) = 1 := rfl
    rw [ha, hb] at h00
    simp at h00

end PermutationOperator

end Papers.arxiv_2302_03160
