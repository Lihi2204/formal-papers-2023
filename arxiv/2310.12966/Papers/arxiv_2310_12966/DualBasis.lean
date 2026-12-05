module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Papers.arxiv_2310_12966.AlgebraDefs
public import Papers.arxiv_2310_12966.ExteriorDefs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dual Basis and Bivector Coordinates on Flat Lie Algebras

This module provides dual basis functionals `{s_1^*, …, s_{k_0}^*, z_1^*, …, z_{l_0}^*, d_1^*, …,
d_{2m}^*}` and canonical bivector coordinate extraction `coeffsOfWedge2` / `BivectorCoeffs.toWedge2`
on `⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)` supporting Section 2.3 and Section 4 of Amine Bahayou,
*Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups* (`arXiv:2310.12966v2`).

## Main definitions

* `Papers.arxiv_2310_12966.sDual`, `zDual`, `dOddDual`, `dEvenDual`.
* `Papers.arxiv_2310_12966.BivectorCoeffs`, `coeffsOfWedge2`, `BivectorCoeffs.toWedge2`.

## Main results

* `Papers.arxiv_2310_12966.pairWedge2_adWedge2`, `toWedge2_coeffsOfWedge2`,
  `wedge2_eq_iff_coeffsOfWedge2_eq`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 2.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 1. Dual Basis Functionals and Adjoint Action on `pairWedge2` -/

section DualBasis

/-- Dual pairing identity for `adWedge2`: for any `α, β ∈ L^*`, `x ∈ L`, and `r ∈ ⋀^2 L`,
`⟨α ∧ β, ad_x r⟩ = ⟨α ∘ ad_x ∧ β, r⟩ + ⟨α ∧ β ∘ ad_x, r⟩`. -/
theorem pairWedge2_adWedge2 {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (α β : Module.Dual R L) (x : L) (r : ⋀[R]^2 L) :
    pairWedge2 α β (adWedge2 (R := R) x r) =
      pairWedge2 (α ∘ₗ LieModule.toEnd R L L x) β r +
        pairWedge2 α (β ∘ₗ LieModule.toEnd R L L x) r := by
  let lhs : ⋀[R]^2 L →ₗ[R] R := (pairWedge2 α β).comp (adWedge2 (R := R) x)
  let rhs : ⋀[R]^2 L →ₗ[R] R :=
    pairWedge2 (α ∘ₗ LieModule.toEnd R L L x) β + pairWedge2 α (β ∘ₗ LieModule.toEnd R L L x)
  have h : lhs = rhs := by
    apply linearMap_wedge2_ext; intro u v
    simp only [lhs, rhs, LinearMap.comp_apply, LinearMap.add_apply, adWedge2_wedge2, map_add,
      pairWedge2_wedge2, LieModule.toEnd_apply_apply]
    ring
  exact congrArg (fun f : ⋀[R]^2 L →ₗ[R] R ↦ f r) h

@[simp] theorem pairWedge2_zero_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (β : Module.Dual R M) (r : ⋀[R]^2 M) : pairWedge2 0 β r = 0 := by
  have h : pairWedge2 (0 : Module.Dual R M) β = 0 := by
    apply linearMap_wedge2_ext; intro x y; simp
  exact congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

@[simp] theorem pairWedge2_zero_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α : Module.Dual R M) (r : ⋀[R]^2 M) : pairWedge2 α 0 r = 0 := by
  have h : pairWedge2 α (0 : Module.Dual R M) = 0 := by
    apply linearMap_wedge2_ext; intro x y; simp
  exact congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

@[simp] theorem pairWedge2_self {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α : Module.Dual R M) (r : ⋀[R]^2 M) : pairWedge2 α α r = 0 := by
  have h : pairWedge2 α α = 0 := by
    apply linearMap_wedge2_ext; intro x y; simp; ring
  exact congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

@[simp] theorem pairWedge2_neg_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α β : Module.Dual R M) (r : ⋀[R]^2 M) : pairWedge2 (-α) β r = -pairWedge2 α β r := by
  have h : pairWedge2 (-α) β = -pairWedge2 α β := by
    apply linearMap_wedge2_ext; intro x y; simp; ring
  exact congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

@[simp] theorem pairWedge2_smul_left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c : R) (α β : Module.Dual R M) (r : ⋀[R]^2 M) :
    pairWedge2 (c • α) β r = c * pairWedge2 α β r := by
  have h : pairWedge2 (c • α) β = c • pairWedge2 α β := by
    apply linearMap_wedge2_ext; intro x y; simp; ring
  exact congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

@[simp] theorem pairWedge2_smul_right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (c : R) (α β : Module.Dual R M) (r : ⋀[R]^2 M) :
    pairWedge2 α (c • β) r = c * pairWedge2 α β r := by
  have h : pairWedge2 α (c • β) = c • pairWedge2 α β := by
    apply linearMap_wedge2_ext; intro x y; simp; ring
  exact congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

theorem pairWedge2_sum_left {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (s : Finset ι) (α : ι → Module.Dual R M) (β : Module.Dual R M) (r : ⋀[R]^2 M) :
    pairWedge2 (∑ i ∈ s, α i) β r = ∑ i ∈ s, pairWedge2 (α i) β r := by
  have h : pairWedge2 (∑ i ∈ s, α i) β = ∑ i ∈ s, pairWedge2 (α i) β := by
    apply linearMap_wedge2_ext; intro x y
    simp [Finset.sum_apply, Finset.sum_mul, Finset.sum_sub_distrib]
  simpa [LinearMap.sum_apply] using congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

theorem pairWedge2_sum_right {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (α : Module.Dual R M) (s : Finset ι) (β : ι → Module.Dual R M) (r : ⋀[R]^2 M) :
    pairWedge2 α (∑ i ∈ s, β i) r = ∑ i ∈ s, pairWedge2 α (β i) r := by
  have h : pairWedge2 α (∑ i ∈ s, β i) = ∑ i ∈ s, pairWedge2 α (β i) := by
    apply linearMap_wedge2_ext; intro x y
    simp [Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib]
  simpa [LinearMap.sum_apply] using congrArg (fun f : ⋀[R]^2 M →ₗ[R] R ↦ f r) h

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- Dual basis functional `s_i^*` on `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] def sDual (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) (i : Fin k₀) :
    Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  toFun x := x (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dual basis functional `z_j^*` on `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] def zDual (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) (j : Fin l₀) :
    Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  toFun x := x (Sum.inr (Sum.inl j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dual basis functional `d_{2j-1}^*` on `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] def dOddDual (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) (j : Fin m) :
    Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  toFun x := x (Sum.inr (Sum.inr (j, 0)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dual basis functional `d_{2j}^*` on `FlatLieAlgebra k₀ l₀ m Λ`. -/
@[expose] def dEvenDual (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ) (j : Fin m) :
    Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ) where
  toFun x := x (Sum.inr (Sum.inr (j, 1)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sDual_apply (i : Fin k₀) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    sDual k₀ l₀ m Λ i x = x (Sum.inl i) := by rfl

@[simp] theorem zDual_apply (j : Fin l₀) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    zDual k₀ l₀ m Λ j x = x (Sum.inr (Sum.inl j)) := by rfl

@[simp] theorem dOddDual_apply (j : Fin m) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    dOddDual k₀ l₀ m Λ j x = x (Sum.inr (Sum.inr (j, 0))) := by rfl

@[simp] theorem dEvenDual_apply (j : Fin m) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    dEvenDual k₀ l₀ m Λ j x = x (Sum.inr (Sum.inr (j, 1))) := by rfl

@[simp] theorem sDual_comp_ad_sVec (i l : Fin k₀) :
    (sDual k₀ l₀ m Λ i) ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0 := by
  ext x; simp [flatLieAlgebra_bracket, flatLieBracket_inl]

@[simp] theorem zDual_comp_ad_sVec (j : Fin l₀) (l : Fin k₀) :
    (zDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0 := by
  ext x; simp [flatLieAlgebra_bracket, flatLieBracket_inr_inl]

@[simp] theorem dOddDual_comp_ad_sVec (j : Fin m) (l : Fin k₀) :
    (dOddDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) =
      -(Λ j l) • dEvenDual k₀ l₀ m Λ j := by
  ext x; simp [flatLieAlgebra_bracket, sVec_apply, flatLieBracket_dOdd]

@[simp] theorem dEvenDual_comp_ad_sVec (j : Fin m) (l : Fin k₀) :
    (dEvenDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) =
      (Λ j l) • dOddDual k₀ l₀ m Λ j := by
  ext x; simp [flatLieAlgebra_bracket, sVec_apply, flatLieBracket_dEven]

@[simp] theorem ad_zVec_eq_zero (j : Fin l₀) :
    LieModule.toEnd ℝ (FlatLieAlgebra k₀ l₀ m Λ) (FlatLieAlgebra k₀ l₀ m Λ)
      (zVec k₀ l₀ m Λ j) = 0 := by
  ext x idx; exact congrFun (bracket_zVec_left k₀ l₀ m Λ j x) idx

@[simp] theorem sDual_comp_ad_dOdd (i : Fin k₀) (l : Fin m) :
    (sDual k₀ l₀ m Λ i) ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ l) = 0 := by
  ext x; simp [flatLieAlgebra_bracket, flatLieBracket_inl]

@[simp] theorem zDual_comp_ad_dOdd (j : Fin l₀) (l : Fin m) :
    (zDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ l) = 0 := by
  ext x; simp [flatLieAlgebra_bracket, flatLieBracket_inr_inl]

@[simp] theorem dOddDual_comp_ad_dOdd (j l : Fin m) :
    (dOddDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ l) = 0 := by
  ext x; simp [flatLieAlgebra_bracket, dOdd_apply, flatLieBracket_dOdd]

@[simp] theorem dEvenDual_comp_ad_dOdd (j l : Fin m) :
    (dEvenDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ l) =
      if j = l then -∑ k : Fin k₀, (Λ l k) • sDual k₀ l₀ m Λ k else 0 := by
  ext x
  by_cases hjl : j = l
  · subst hjl
    simp [flatLieAlgebra_bracket, dOdd_apply, flatLieBracket_dEven,
      ← Finset.sum_neg_distrib, mul_comm]
  · simp [flatLieAlgebra_bracket, hjl, Ne.symm hjl, dOdd_apply, flatLieBracket_dEven]

@[simp] theorem sDual_comp_ad_dEven (i : Fin k₀) (l : Fin m) :
    (sDual k₀ l₀ m Λ i) ∘ₗ LieModule.toEnd ℝ _ _ (dEven k₀ l₀ m Λ l) = 0 := by
  ext x; simp [flatLieAlgebra_bracket, flatLieBracket_inl]

@[simp] theorem zDual_comp_ad_dEven (j : Fin l₀) (l : Fin m) :
    (zDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (dEven k₀ l₀ m Λ l) = 0 := by
  ext x; simp [flatLieAlgebra_bracket, flatLieBracket_inr_inl]

@[simp] theorem dOddDual_comp_ad_dEven (j l : Fin m) :
    (dOddDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (dEven k₀ l₀ m Λ l) =
      if j = l then ∑ k : Fin k₀, (Λ l k) • sDual k₀ l₀ m Λ k else 0 := by
  ext x
  by_cases hjl : j = l
  · subst hjl
    simp [flatLieAlgebra_bracket, dEven_apply, flatLieBracket_dOdd, mul_comm]
  · simp [flatLieAlgebra_bracket, hjl, Ne.symm hjl, dEven_apply, flatLieBracket_dOdd]

@[simp] theorem dEvenDual_comp_ad_dEven (j l : Fin m) :
    (dEvenDual k₀ l₀ m Λ j) ∘ₗ LieModule.toEnd ℝ _ _ (dEven k₀ l₀ m Λ l) = 0 := by
  ext x; simp [flatLieAlgebra_bracket, dEven_apply, flatLieBracket_dEven]

end DualBasis

/-! ### 2. Canonical Bivector Coefficients -/

section BivectorCoordinates

/-- Coordinate representation of a bivector `r ∈ ⋀^2 \mathfrak{g}` in the normal-form basis
(`arXiv:2310.12966v2`, Section 2.2–2.3, supporting Proposition 2.5 `prop:inv2`). -/
@[ext]
structure BivectorCoeffs (k₀ l₀ m : ℕ) where
  /-- Coefficient `a_{ij}` of `s_i ∧ s_j` (`i < j`). -/
  a : Fin k₀ → Fin k₀ → ℝ
  /-- Coefficient `b_{ij}` of `s_i ∧ z_j`. -/
  b : Fin k₀ → Fin l₀ → ℝ
  /-- Coefficient `c_{ij}` of `s_i ∧ d_{2j-1}`. -/
  c : Fin k₀ → Fin m → ℝ
  /-- Coefficient `e_{ij}` of `s_i ∧ d_{2j}`. -/
  e : Fin k₀ → Fin m → ℝ
  /-- Coefficient `f_{ij}` of `z_i ∧ z_j` (`i < j`). -/
  f : Fin l₀ → Fin l₀ → ℝ
  /-- Coefficient `g_{ij}` of `z_i ∧ d_{2j-1}`. -/
  g : Fin l₀ → Fin m → ℝ
  /-- Coefficient `h_{ij}` of `z_i ∧ d_{2j}`. -/
  h : Fin l₀ → Fin m → ℝ
  /-- Coefficient `m_{ij}` of `d_{2i-1} ∧ d_{2j-1}` (`i < j`). -/
  mCoeff : Fin m → Fin m → ℝ
  /-- Coefficient `n_{ij}` of `d_{2i-1} ∧ d_{2j}` (all `i, j`). -/
  nCoeff : Fin m → Fin m → ℝ
  /-- Coefficient `p_{ij}` of `d_{2i} ∧ d_{2j}` (`i < j`). -/
  pCoeff : Fin m → Fin m → ℝ

/-- Extract the canonical basis coefficients of any bivector
`r ∈ ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)` via dual basis pairings. -/
@[expose] noncomputable def coeffsOfWedge2 {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) : BivectorCoeffs k₀ l₀ m where
  a i j := if i < j then pairWedge2 (sDual k₀ l₀ m Λ i) (sDual k₀ l₀ m Λ j) r else 0
  b i j := pairWedge2 (sDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) r
  c i j := pairWedge2 (sDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r
  e i j := pairWedge2 (sDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r
  f i j := if i < j then pairWedge2 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) r else 0
  g i j := pairWedge2 (zDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r
  h i j := pairWedge2 (zDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r
  mCoeff i j := if i < j then pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r else 0
  nCoeff i j := pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r
  pCoeff i j := if i < j then pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r else 0

theorem coeffsOfWedge2_def {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    coeffsOfWedge2 r =
      { a := fun i j ↦ if i < j then pairWedge2 (sDual k₀ l₀ m Λ i) (sDual k₀ l₀ m Λ j) r else 0
        b := fun i j ↦ pairWedge2 (sDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) r
        c := fun i j ↦ pairWedge2 (sDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r
        e := fun i j ↦ pairWedge2 (sDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r
        f := fun i j ↦ if i < j then pairWedge2 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) r else 0
        g := fun i j ↦ pairWedge2 (zDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r
        h := fun i j ↦ pairWedge2 (zDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r
        mCoeff := fun i j ↦
          if i < j then pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r else 0
        nCoeff := fun i j ↦ pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r
        pCoeff := fun i j ↦
          if i < j then pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r else 0 } := by
  rfl

/-- Reconstruct a bivector in `⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)` from its canonical basis
coefficients (`arXiv:2310.12966v2`, Section 2.2–2.3, supporting Proposition 2.5 `prop:inv2`). -/
noncomputable def BivectorCoeffs.toWedge2 {k₀ l₀ m : ℕ} (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (C : BivectorCoeffs k₀ l₀ m) : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
  (∑ i : Fin k₀, ∑ j : Fin k₀, if i < j then
    C.a i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (sVec k₀ l₀ m Λ j) else 0) +
  (∑ i : Fin k₀, ∑ j : Fin l₀,
    C.b i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j)) +
  (∑ i : Fin k₀, ∑ j : Fin m,
    C.c i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j)) +
  (∑ i : Fin k₀, ∑ j : Fin m,
    C.e i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
  (∑ i : Fin l₀, ∑ j : Fin l₀, if i < j then
    C.f i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j) else 0) +
  (∑ i : Fin l₀, ∑ j : Fin m,
    C.g i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j)) +
  (∑ i : Fin l₀, ∑ j : Fin m,
    C.h i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
  (∑ i : Fin m, ∑ j : Fin m, if i < j then
    C.mCoeff i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) else 0) +
  (∑ i : Fin m, ∑ j : Fin m,
    C.nCoeff i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
  (∑ i : Fin m, ∑ j : Fin m, if i < j then
    C.pCoeff i j • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) else 0)

theorem BivectorCoeffs.toWedge2_def {k₀ l₀ m : ℕ} (Λ : Matrix (Fin m) (Fin k₀) ℝ)
    (C : BivectorCoeffs k₀ l₀ m) :
    C.toWedge2 Λ =
      (∑ i : Fin k₀, ∑ j : Fin k₀, if i < j then
        C.a i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (sVec k₀ l₀ m Λ j) else 0) +
      (∑ i : Fin k₀, ∑ j : Fin l₀,
        C.b i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j)) +
      (∑ i : Fin k₀, ∑ j : Fin m,
        C.c i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j)) +
      (∑ i : Fin k₀, ∑ j : Fin m,
        C.e i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
      (∑ i : Fin l₀, ∑ j : Fin l₀, if i < j then
        C.f i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j) else 0) +
      (∑ i : Fin l₀, ∑ j : Fin m,
        C.g i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j)) +
      (∑ i : Fin l₀, ∑ j : Fin m,
        C.h i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
      (∑ i : Fin m, ∑ j : Fin m, if i < j then
        C.mCoeff i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) else 0) +
      (∑ i : Fin m, ∑ j : Fin m,
        C.nCoeff i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
      (∑ i : Fin m, ∑ j : Fin m, if i < j then
        C.pCoeff i j • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) else 0) := by
  rfl

private lemma sum_strict_lt_pair {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : Fin n → Fin n → M) (a b : Fin n) :
    (∑ x : Fin n, ∑ y : Fin n, if x < y then
      (if x < y then
        (if b = y then if a = x then (1 : ℝ) else 0 else 0) -
        (if a = y then if b = x then (1 : ℝ) else 0 else 0)
      else 0) • f x y else 0) =
      if a < b then f a b else if b < a then -f b a else 0 := by
  calc (∑ x : Fin n, ∑ y : Fin n, if x < y then
        (if x < y then
          (if b = y then if a = x then (1 : ℝ) else 0 else 0) -
          (if a = y then if b = x then (1 : ℝ) else 0 else 0)
        else 0) • f x y else 0)
    _ = ∑ x : Fin n, ∑ y : Fin n,
          ((if x = a then if y = b then if a < b then f a b else 0 else 0 else 0) -
           (if x = b then if y = a then if b < a then f b a else 0 else 0 else 0)) := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> subst_vars <;> simp_all
    _ = (if a < b then f a b else 0) - (if b < a then f b a else 0) := by
        simp [Finset.sum_sub_distrib]
    _ = if a < b then f a b else if b < a then -f b a else 0 := by
        split_ifs <;> simp_all only [sub_eq_self, zero_sub, neg_zero]
        exact absurd ‹a < b› (lt_asymm ‹b < a›)

private lemma sum_eq_pair {n m : ℕ} {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : Fin n → Fin m → M) (a : Fin n) (b : Fin m) :
    (∑ x : Fin n, ∑ y : Fin m, (if a = x ∧ b = y then (1 : ℝ) else 0) • f x y) = f a b := by
  have h : ∀ x y, (if a = x ∧ b = y then (1 : ℝ) else 0) • f x y =
      if x = a then if y = b then f a b else 0 else 0 := by
    intro x y; split_ifs <;> simp_all
  simp_rw [h]
  simp

private lemma toWedge2_of_only_a {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin k₀ → Fin k₀ → ℝ) :
    (BivectorCoeffs.mk f 0 0 0 0 0 0 0 0 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin k₀, ∑ j : Fin k₀, if i < j then
        f i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (sVec k₀ l₀ m Λ j) else 0 := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_b {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin k₀ → Fin l₀ → ℝ) :
    (BivectorCoeffs.mk 0 f 0 0 0 0 0 0 0 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin k₀, ∑ j : Fin l₀,
        f i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j) := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_c {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin k₀ → Fin m → ℝ) :
    (BivectorCoeffs.mk 0 0 f 0 0 0 0 0 0 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin k₀, ∑ j : Fin m,
        f i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_e {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin k₀ → Fin m → ℝ) :
    (BivectorCoeffs.mk 0 0 0 f 0 0 0 0 0 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin k₀, ∑ j : Fin m,
        f i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_f {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin l₀ → Fin l₀ → ℝ) :
    (BivectorCoeffs.mk 0 0 0 0 f 0 0 0 0 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin l₀, ∑ j : Fin l₀, if i < j then
        f i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (zVec k₀ l₀ m Λ j) else 0 := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_g {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin l₀ → Fin m → ℝ) :
    (BivectorCoeffs.mk 0 0 0 0 0 f 0 0 0 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin l₀, ∑ j : Fin m,
        f i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_h {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin l₀ → Fin m → ℝ) :
    (BivectorCoeffs.mk 0 0 0 0 0 0 f 0 0 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin l₀, ∑ j : Fin m,
        f i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_m {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin m → Fin m → ℝ) :
    (BivectorCoeffs.mk 0 0 0 0 0 0 0 f 0 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then
        f i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) else 0 := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_n {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin m → Fin m → ℝ) :
    (BivectorCoeffs.mk 0 0 0 0 0 0 0 0 f 0 : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin m, ∑ j : Fin m,
        f i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_of_only_p {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (f : Fin m → Fin m → ℝ) :
    (BivectorCoeffs.mk 0 0 0 0 0 0 0 0 0 f : BivectorCoeffs k₀ l₀ m).toWedge2 Λ =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then
        f i j • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) else 0 := by
  simp [BivectorCoeffs.toWedge2]

private lemma toWedge2_coeffsOfWedge2_neg {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    (coeffsOfWedge2 (-r)).toWedge2 Λ = -(coeffsOfWedge2 r).toWedge2 Λ := by
  have hite : ∀ {P : Prop} [Decidable P] (x : ℝ), (if P then -x else 0) = -(if P then x else 0) :=
    fun x ↦ by split_ifs <;> simp
  have hite_smul : ∀ {P : Prop} [Decidable P] (x : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)),
      (if P then -x else 0) = -(if P then x else 0) :=
    fun x ↦ by split_ifs <;> simp
  simp only [coeffsOfWedge2, BivectorCoeffs.toWedge2, map_neg, hite, neg_smul, hite_smul,
    Finset.sum_neg_distrib]
  abel

private lemma coeffs_s_s {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ} (i₁ i₂ : Fin k₀) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (sVec k₀ l₀ m Λ i₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (sVec k₀ l₀ m Λ i₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (sVec k₀ l₀ m Λ i₂)) =
      BivectorCoeffs.mk
        (fun i j ↦ if i < j then
          (if i₂ = j then if i₁ = i then 1 else 0 else 0) -
          (if i₁ = j then if i₂ = i then 1 else 0 else 0) else 0)
        0 0 0 0 0 0 0 0 0 := by
    ext i j <;> simp [coeffsOfWedge2, mul_ite]
  rw [hC, toWedge2_of_only_a, sum_strict_lt_pair]
  rcases lt_trichotomy i₁ i₂ with h | rfl | h
  · simp [h]
  · simp
  · simp [h, lt_asymm h, wedge2_swap (R := ℝ) (sVec k₀ l₀ m Λ i₁)]

private lemma coeffs_s_z {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (i₁ : Fin k₀) (j₂ : Fin l₀) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (zVec k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (zVec k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (zVec k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 (fun i j ↦ if i₁ = i ∧ j₂ = j then 1 else 0) 0 0 0 0 0 0 0 0 := by
    ext i j <;> simp [coeffsOfWedge2]; split_ifs <;> simp_all
  rw [hC, toWedge2_of_only_b, sum_eq_pair]

private lemma coeffs_s_dOdd {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (i₁ : Fin k₀) (j₂ : Fin m) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (dOdd k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (dOdd k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (dOdd k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 0 (fun i j ↦ if i₁ = i ∧ j₂ = j then 1 else 0) 0 0 0 0 0 0 0 := by
    ext i j <;> simp [coeffsOfWedge2]; split_ifs <;> simp_all
  rw [hC, toWedge2_of_only_c, sum_eq_pair]

private lemma coeffs_s_dEven {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (i₁ : Fin k₀) (j₂ : Fin m) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (dEven k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (dEven k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i₁) (dEven k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 0 0 (fun i j ↦ if i₁ = i ∧ j₂ = j then 1 else 0) 0 0 0 0 0 0 := by
    ext i j <;> simp [coeffsOfWedge2]; split_ifs <;> simp_all
  rw [hC, toWedge2_of_only_e, sum_eq_pair]

private lemma coeffs_z_z {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ} (j₁ j₂ : Fin l₀) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (zVec k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (zVec k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (zVec k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 0 0 0
        (fun i j ↦ if i < j then
          (if j₂ = j then if j₁ = i then 1 else 0 else 0) -
          (if j₁ = j then if j₂ = i then 1 else 0 else 0) else 0)
        0 0 0 0 0 := by
    ext i j <;> simp [coeffsOfWedge2, mul_ite]
  rw [hC, toWedge2_of_only_f, sum_strict_lt_pair]
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · simp [h]
  · simp
  · simp [h, lt_asymm h, wedge2_swap (R := ℝ) (zVec k₀ l₀ m Λ j₁)]

private lemma coeffs_z_dOdd {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (j₁ : Fin l₀) (j₂ : Fin m) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (dOdd k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (dOdd k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (dOdd k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 0 0 0 0 (fun i j ↦ if j₁ = i ∧ j₂ = j then 1 else 0) 0 0 0 0 := by
    ext i j <;> simp [coeffsOfWedge2]; split_ifs <;> simp_all
  rw [hC, toWedge2_of_only_g, sum_eq_pair]

private lemma coeffs_z_dEven {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (j₁ : Fin l₀) (j₂ : Fin m) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 0 0 0 0 0 (fun i j ↦ if j₁ = i ∧ j₂ = j then 1 else 0) 0 0 0 := by
    ext i j <;> simp [coeffsOfWedge2]; split_ifs <;> simp_all
  rw [hC, toWedge2_of_only_h, sum_eq_pair]

private lemma coeffs_dOdd_dOdd {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ} (j₁ j₂ : Fin m) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j₁) (dOdd k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j₁) (dOdd k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j₁) (dOdd k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 0 0 0 0 0 0
        (fun i j ↦ if i < j then
          (if j₂ = j then if j₁ = i then 1 else 0 else 0) -
          (if j₁ = j then if j₂ = i then 1 else 0 else 0) else 0)
        0 0 := by
    ext i j <;> simp [coeffsOfWedge2, mul_ite]
  rw [hC, toWedge2_of_only_m, sum_strict_lt_pair]
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · simp [h]
  · simp
  · simp [h, lt_asymm h, wedge2_swap (R := ℝ) (dOdd k₀ l₀ m Λ j₁)]

private lemma coeffs_dOdd_dEven {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ} (j₁ j₂ : Fin m) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 0 0 0 0 0 0 0 (fun i j ↦ if j₁ = i ∧ j₂ = j then 1 else 0) 0 := by
    ext i j <;> simp [coeffsOfWedge2]; split_ifs <;> simp_all
  rw [hC, toWedge2_of_only_n, sum_eq_pair]

private lemma coeffs_dEven_dEven {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ} (j₁ j₂ : Fin m) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) (dEven k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (dEven k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂) := by
  have hC : coeffsOfWedge2 (wedge2 (R := ℝ) (dEven k₀ l₀ m Λ j₁) (dEven k₀ l₀ m Λ j₂)) =
      BivectorCoeffs.mk 0 0 0 0 0 0 0 0 0
        (fun i j ↦ if i < j then
          (if j₂ = j then if j₁ = i then 1 else 0 else 0) -
          (if j₁ = j then if j₂ = i then 1 else 0 else 0) else 0) := by
    ext i j <;> simp [coeffsOfWedge2, mul_ite]
  rw [hC, toWedge2_of_only_p, sum_strict_lt_pair]
  rcases lt_trichotomy j₁ j₂ with h | rfl | h
  · simp [h]
  · simp
  · simp [h, lt_asymm h, wedge2_swap (R := ℝ) (dEven k₀ l₀ m Λ j₁)]

private lemma toWedge2_coeffsOfWedge2_swap {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    {u v : FlatLieAlgebra k₀ l₀ m Λ}
    (h : (coeffsOfWedge2 (wedge2 (R := ℝ) v u)).toWedge2 Λ = wedge2 (R := ℝ) v u) :
    (coeffsOfWedge2 (wedge2 (R := ℝ) u v)).toWedge2 Λ = wedge2 (R := ℝ) u v := by
  rw [wedge2_swap (R := ℝ) v u, toWedge2_coeffsOfWedge2_neg, h]

private lemma basis_toWedge2_coeffsOfWedge2 {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (idx₁ idx₂ : FlatLieIndex k₀ l₀ m) :
    (coeffsOfWedge2 (wedge2 (R := ℝ)
      (flatLieBasis k₀ l₀ m Λ idx₁) (flatLieBasis k₀ l₀ m Λ idx₂))).toWedge2 Λ =
      wedge2 (R := ℝ) (flatLieBasis k₀ l₀ m Λ idx₁) (flatLieBasis k₀ l₀ m Λ idx₂) := by
  rcases idx₁ with i₁ | j₁ | ⟨j₁, p₁⟩ <;> rcases idx₂ with i₂ | j₂ | ⟨j₂, p₂⟩
  · exact coeffs_s_s i₁ i₂
  · exact coeffs_s_z i₁ j₂
  · fin_cases p₂
    · exact coeffs_s_dOdd i₁ j₂
    · exact coeffs_s_dEven i₁ j₂
  · exact toWedge2_coeffsOfWedge2_swap (coeffs_s_z i₂ j₁)
  · exact coeffs_z_z j₁ j₂
  · fin_cases p₂
    · exact coeffs_z_dOdd j₁ j₂
    · exact coeffs_z_dEven j₁ j₂
  · fin_cases p₁
    · exact toWedge2_coeffsOfWedge2_swap (coeffs_s_dOdd i₂ j₁)
    · exact toWedge2_coeffsOfWedge2_swap (coeffs_s_dEven i₂ j₁)
  · fin_cases p₁
    · exact toWedge2_coeffsOfWedge2_swap (coeffs_z_dOdd j₂ j₁)
    · exact toWedge2_coeffsOfWedge2_swap (coeffs_z_dEven j₂ j₁)
  · fin_cases p₁ <;> fin_cases p₂
    · exact coeffs_dOdd_dOdd j₁ j₂
    · exact coeffs_dOdd_dEven j₁ j₂
    · exact toWedge2_coeffsOfWedge2_swap (coeffs_dOdd_dEven j₂ j₁)
    · exact coeffs_dEven_dEven j₁ j₂

/-- Every bivector `r ∈ ⋀^2 \mathfrak{g}` is uniquely recovered from `coeffsOfWedge2 r`. -/
theorem toWedge2_coeffsOfWedge2 {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    (coeffsOfWedge2 r).toWedge2 Λ = r := by
  let reconstruct : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ]
      ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
    { toFun := fun w ↦ (coeffsOfWedge2 w).toWedge2 Λ
      map_add' := fun w₁ w₂ ↦ by
        simp only [coeffsOfWedge2, BivectorCoeffs.toWedge2, map_add, ite_add_zero, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun t w ↦ by
        simp only [coeffsOfWedge2, BivectorCoeffs.toWedge2, map_smul, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_add, smul_ite, smul_zero, ite_smul, zero_smul, mul_smul] }
  have hid : reconstruct = LinearMap.id := by
    have hw_sum_l : ∀ (s : Finset (FlatLieIndex k₀ l₀ m))
        (f : FlatLieIndex k₀ l₀ m → FlatLieAlgebra k₀ l₀ m Λ)
        (y : FlatLieAlgebra k₀ l₀ m Λ),
        wedge2 (R := ℝ) (∑ i ∈ s, f i) y = ∑ i ∈ s, wedge2 (R := ℝ) (f i) y := by
      intro s f y
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, wedge2_add_left, ih]
    have hw_sum_r : ∀ (x : FlatLieAlgebra k₀ l₀ m Λ)
        (s : Finset (FlatLieIndex k₀ l₀ m))
        (f : FlatLieIndex k₀ l₀ m → FlatLieAlgebra k₀ l₀ m Λ),
        wedge2 (R := ℝ) x (∑ i ∈ s, f i) = ∑ i ∈ s, wedge2 (R := ℝ) x (f i) := by
      intro x s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, wedge2_add_right, ih]
    apply linearMap_wedge2_ext; intro u v
    conv_lhs =>
      rw [← (flatLieBasis k₀ l₀ m Λ).sum_repr u, ← (flatLieBasis k₀ l₀ m Λ).sum_repr v]
    conv_rhs =>
      rw [← (flatLieBasis k₀ l₀ m Λ).sum_repr u, ← (flatLieBasis k₀ l₀ m Λ).sum_repr v]
    simp only [hw_sum_l, hw_sum_r, wedge2_smul_left, wedge2_smul_right, map_sum, map_smul]
    refine Finset.sum_congr rfl fun idx₁ _ ↦ Finset.sum_congr rfl fun idx₂ _ ↦ ?_
    congr 2
    exact basis_toWedge2_coeffsOfWedge2 (Λ := Λ) idx₁ idx₂
  exact congrArg (fun f : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ]
      ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) ↦ f r) hid

theorem wedge2_eq_iff_coeffsOfWedge2_eq {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (r₁ r₂ : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    r₁ = r₂ ↔ coeffsOfWedge2 r₁ = coeffsOfWedge2 r₂ :=
  ⟨fun h ↦ by rw [h], fun h ↦ by rw [← toWedge2_coeffsOfWedge2 r₁, ← toWedge2_coeffsOfWedge2 r₂, h]⟩

end BivectorCoordinates


end Papers.arxiv_2310_12966

end
