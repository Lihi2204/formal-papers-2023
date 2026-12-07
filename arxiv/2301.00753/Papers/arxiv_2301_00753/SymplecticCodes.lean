module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Khalil Shivji, "Polynomial
   representation of additive cyclic codes and new quantum codes", arXiv:2301.00753 (v1),
   https://arxiv.org/abs/2301.00753. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.Hull
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Symplectic Inner Product, Symplectic Dual, and Extended Minimum Distance over `𝔽_{p^2}`

Foundational definitions and properties from Section 2 of Dastbasteh and Shivji
(`arXiv:2301.00753v1`), built on `TauCeti.AdditiveCode`, `TauCeti.symplecticForm`, and
`Set.hammingMinDist`:

1. **Quadratic extension basis `{1, ω}` (`QuadraticBasis`)**: decomposition of a degree-`2`
   extension `F` of `ZMod p` along the `ZMod p`-basis `{1, ω}`, coordinate projections
   `coordZero`, `coordOne : F →ₗ[ZMod p] ZMod p`, and linear equivalence
   `quadraticCoordEquiv : (Fin n → F) ≃ₗ[ZMod p] ((Fin n → ZMod p) × (Fin n → ZMod p))`.
2. **Symplectic inner product and symplectic dual**:
   - `symplecticForm p F ω n`: alternating nondegenerate `ZMod p`-bilinear form on `Fin n → F`;
   - `symplecticDual p F ω n C`: orthogonal complement `C^{⊥_s}` with
     `finrank_add_finrank_symplecticDual : dim C + dim C^{⊥_s} = 2n` and double-dual involution;
   - `IsSymplecticSelfOrthogonal`, `IsSymplecticSelfDual`, and `nearlySelfOrthogonalParam`
     `e(C) = dim C - dim (C ⊓ C^{⊥_s})`.
3. **Extended minimum Hamming distance (`extendedMinDist`)**: `WithTop ℕ`-valued minimum nonzero
   Hamming weight agreeing with `(Set.hammingMinDist (C : Set (Fin n → F)) : WithTop ℕ)` on
   nontrivial additive codes and equal to `⊤` on `{0}`.

## Main declarations

* `QuadraticBasis`, `coordZero`, `coordOne`, `quadraticCoordEquiv`.
* `symplecticForm`, `symplecticForm_apply`, `isAlt_symplecticForm`, `nondegenerate_symplecticForm`,
  `symplecticForm_cyclicShift`.
* `symplecticDual`, `finrank_add_finrank_symplecticDual`, `symplecticDual_symplecticDual`,
  `IsSymplecticSelfOrthogonal`, `IsSymplecticSelfDual`, `nearlySelfOrthogonalParam`,
  `nearlySelfOrthogonalParam_symplecticDual`.
* `extendedMinDist`, `extendedMinDist_of_nontrivial`, `extendedMinDist_bot`,
  `le_extendedMinDist_iff`.

## Source correspondence

* `AdditiveCyclicCodes_Dastbasteh-Shivji.tex` (`arXiv:2301.00753v1`):
  Section 2, Eq. (2.1), and Section 4 parameter `e`.

## Formalization Notes

None.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2301_00753

/-! ### Quadratic extension basis `{1, ω}` over `ZMod p` -/

section QuadraticExtension

/-- A quadratic extension `F` of `ZMod p` equipped with a distinguished element `ω : F` such that
`{1, ω}` forms a `ZMod p`-basis of `F` (so every element of `F` is uniquely `a + b * ω` with
`a, b : ZMod p`). -/
class QuadraticBasis (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (ω : F) : Prop where
  linearIndependent_one_ω : LinearIndependent (ZMod p) (![1, ω] : Fin 2 → F)
  finrank_eq_two : Module.finrank (ZMod p) F = 2

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F] {ω : F}

/-- Constructing a `QuadraticBasis p F ω` from `Module.finrank (ZMod p) F = 2` and `ω` not lying in
the base field `ZMod p`. -/
theorem quadraticBasis_of_notMem_range (hfin : Module.finrank (ZMod p) F = 2)
    (hω : ω ∉ (algebraMap (ZMod p) F).range) : QuadraticBasis p F ω where
  finrank_eq_two := hfin
  linearIndependent_one_ω := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, Algebra.smul_def] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hωeq : ω = algebraMap (ZMod p) F (-g 0 * (g 1)⁻¹) := by
        rw [map_mul, map_neg, map_inv₀]
        have hunit : algebraMap (ZMod p) F (g 1) ≠ 0 := by
          rw [← map_zero (algebraMap (ZMod p) F)]
          exact (RingHom.injective (algebraMap (ZMod p) F)).ne h1
        calc
          ω = (algebraMap (ZMod p) F (g 1) * ω + algebraMap (ZMod p) F (g 0) -
                algebraMap (ZMod p) F (g 0)) * (algebraMap (ZMod p) F (g 1))⁻¹ := by
              rw [add_sub_cancel_right, mul_comm (algebraMap (ZMod p) F (g 1)), mul_assoc,
                mul_inv_cancel₀ hunit, mul_one]
          _ = (-algebraMap (ZMod p) F (g 0)) * (algebraMap (ZMod p) F (g 1))⁻¹ := by
              rw [add_comm, hg, zero_sub]
      exact hω ⟨-g 0 * (g 1)⁻¹, hωeq.symm⟩
    have hg0 : g 0 = 0 := by
      rw [hg1, map_zero, zero_mul, add_zero] at hg
      exact (RingHom.injective (algebraMap (ZMod p) F)) (hg.trans (map_zero _).symm)
    intro i
    fin_cases i
    · exact hg0
    · exact hg1

/-- Every quadratic extension `F` of `ZMod p` admits some `ω : F` with `QuadraticBasis p F ω`. -/
theorem exists_quadraticBasis_of_finrank_eq_two (hfin : Module.finrank (ZMod p) F = 2) :
    ∃ ω : F, QuadraticBasis p F ω := by
  have hlt : 1 < Module.finrank (ZMod p) F := by omega
  have hne : (⊥ : Subalgebra (ZMod p) F) ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank (ZMod p) (⊥ : Subalgebra (ZMod p) F) = 1 := Subalgebra.finrank_bot
    have h2 : Module.finrank (ZMod p) (⊤ : Subalgebra (ZMod p) F) = 2 := by
      rw [Subalgebra.topEquiv.toLinearEquiv.finrank_eq, hfin]
    rw [htop] at h1
    omega
  obtain ⟨ω, _, hω⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne)
  refine ⟨ω, quadraticBasis_of_notMem_range hfin fun ⟨c, hc⟩ ↦ hω ?_⟩
  rw [← hc]
  exact Subalgebra.algebraMap_mem ⊥ c

end QuadraticExtension

section ExplicitQuadraticBasis

/-- Every `GaloisField p 2` admits some `ω` with `QuadraticBasis p (GaloisField p 2) ω`. -/
theorem exists_quadraticBasis_galoisField (p : ℕ) [Fact p.Prime] :
    ∃ ω : GaloisField p 2, QuadraticBasis p (GaloisField p 2) ω :=
  exists_quadraticBasis_of_finrank_eq_two (GaloisField.finrank p (by decide))

/-- Finite-dimensionality of `F` over `ZMod p` deduced from `QuadraticBasis p F ω`. -/
theorem finiteDimensional_of_quadraticBasis (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (ω : F) [hb : QuadraticBasis p F ω] : FiniteDimensional (ZMod p) F :=
  Module.finite_of_finrank_pos (hb.finrank_eq_two ▸ Nat.two_pos)

section WithBasis

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
  (ω : F) [hb : QuadraticBasis p F ω]

/-- The `ZMod p`-basis `(1, ω)` of `F`. -/
noncomputable def quadraticModuleBasis : Module.Basis (Fin 2) (ZMod p) F :=
  basisOfLinearIndependentOfCardEqFinrank hb.linearIndependent_one_ω
    (by rw [Fintype.card_fin, hb.finrank_eq_two])

@[simp]
theorem quadraticModuleBasis_zero : quadraticModuleBasis p F ω 0 = 1 := by
  simp [quadraticModuleBasis]

@[simp]
theorem quadraticModuleBasis_one : quadraticModuleBasis p F ω 1 = ω := by
  simp [quadraticModuleBasis]

/-- First coordinate projection `a + b * ω ↦ a` in the basis `{1, ω}`. -/
noncomputable def coordZero : F →ₗ[ZMod p] ZMod p :=
  (quadraticModuleBasis p F ω).coord 0

/-- Second coordinate projection `a + b * ω ↦ b` in the basis `{1, ω}`. -/
noncomputable def coordOne : F →ₗ[ZMod p] ZMod p :=
  (quadraticModuleBasis p F ω).coord 1

@[simp]
theorem coordZero_algebraMap (a : ZMod p) :
    coordZero p F ω (algebraMap (ZMod p) F a) = a := by
  have h : algebraMap (ZMod p) F a = a • (quadraticModuleBasis p F ω 0) := by
    simp [Algebra.smul_def]
  rw [coordZero, h, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

@[simp]
theorem coordOne_algebraMap (a : ZMod p) :
    coordOne p F ω (algebraMap (ZMod p) F a) = 0 := by
  have h : algebraMap (ZMod p) F a = a • (quadraticModuleBasis p F ω 0) := by
    simp [Algebra.smul_def]
  rw [coordOne, h, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp

@[simp]
theorem coordZero_one : coordZero p F ω 1 = 1 := by
  simpa using coordZero_algebraMap (p := p) (F := F) (ω := ω) 1

@[simp]
theorem coordOne_one : coordOne p F ω 1 = 0 := by
  simpa using coordOne_algebraMap (p := p) (F := F) (ω := ω) 1

@[simp]
theorem coordZero_omega : coordZero p F ω ω = 0 := by
  have h : (quadraticModuleBasis p F ω).coord 0 (quadraticModuleBasis p F ω 1) = 0 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self]
    simp
  simpa [coordZero] using h

@[simp]
theorem coordOne_omega : coordOne p F ω ω = 1 := by
  have h : (quadraticModuleBasis p F ω).coord 1 (quadraticModuleBasis p F ω 1) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self]
    simp
  simpa [coordOne] using h

@[simp]
theorem coordZero_algebraMap_mul_omega (b : ZMod p) :
    coordZero p F ω (algebraMap (ZMod p) F b * ω) = 0 := by
  have h : algebraMap (ZMod p) F b * ω = b • ω := by simp [Algebra.smul_def]
  rw [h, map_smul, coordZero_omega, smul_zero]

@[simp]
theorem coordOne_algebraMap_mul_omega (b : ZMod p) :
    coordOne p F ω (algebraMap (ZMod p) F b * ω) = b := by
  have h : algebraMap (ZMod p) F b * ω = b • ω := by simp [Algebra.smul_def]
  rw [h, map_smul, coordOne_omega, smul_eq_mul, mul_one]

end WithBasis

/-- Every `x : F` decomposes as
`algebraMap (ZMod p) F (coordZero x) + algebraMap (ZMod p) F (coordOne x) * ω`. -/
theorem eq_coordZero_add_coordOne_mul (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {ω : F} [QuadraticBasis p F ω] (x : F) :
    x = algebraMap (ZMod p) F (coordZero p F ω x) +
      algebraMap (ZMod p) F (coordOne p F ω x) * ω := by
  conv_lhs => rw [← (quadraticModuleBasis p F ω).sum_repr x]
  rw [Fin.sum_univ_two]
  simp [coordZero, coordOne, Algebra.smul_def]

section
variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
  (ω : F) [hb : QuadraticBasis p F ω]

/-- Uniqueness of coordinates in the `{1, ω}` representation. -/
theorem coord_ext {x y : F} (h0 : coordZero p F ω x = coordZero p F ω y)
    (h1 : coordOne p F ω x = coordOne p F ω y) : x = y := by
  rw [eq_coordZero_add_coordOne_mul (p := p) (F := F) (ω := ω) x,
    eq_coordZero_add_coordOne_mul (p := p) (F := F) (ω := ω) y, h0, h1]

/-- Coordinatewise `ZMod p`-linear equivalence between `Fin n → F` and
`(Fin n → ZMod p) × (Fin n → ZMod p)` sending
`u ↦ (fun i ↦ coordZero (u i), fun i ↦ coordOne (u i))`. -/
@[expose] noncomputable def quadraticCoordEquiv (n : ℕ) :
    (Fin n → F) ≃ₗ[ZMod p] ((Fin n → ZMod p) × (Fin n → ZMod p)) where
  toFun u := (fun i ↦ coordZero p F ω (u i), fun i ↦ coordOne p F ω (u i))
  invFun uv i := algebraMap (ZMod p) F (uv.1 i) + algebraMap (ZMod p) F (uv.2 i) * ω
  map_add' u v := by ext i <;> simp
  map_smul' c u := by ext i <;> simp
  left_inv u := by
    ext i
    exact (eq_coordZero_add_coordOne_mul (p := p) (F := F) (ω := ω) (u i)).symm
  right_inv uv := by
    ext i <;> simp

@[simp]
theorem quadraticCoordEquiv_apply_fst (n : ℕ) (u : Fin n → F) (i : Fin n) :
    (quadraticCoordEquiv p F ω n u).1 i = coordZero p F ω (u i) := by rfl

@[simp]
theorem quadraticCoordEquiv_apply_snd (n : ℕ) (u : Fin n → F) (i : Fin n) :
    (quadraticCoordEquiv p F ω n u).2 i = coordOne p F ω (u i) := by rfl

@[simp]
theorem quadraticCoordEquiv_symm_apply (n : ℕ)
    (uv : (Fin n → ZMod p) × (Fin n → ZMod p)) (i : Fin n) :
    (quadraticCoordEquiv p F ω n).symm uv i =
      algebraMap (ZMod p) F (uv.1 i) + algebraMap (ZMod p) F (uv.2 i) * ω := by rfl

section
include hb

/-- `Module.finrank (ZMod p) (Fin n → F) = 2 * n`. -/
theorem finrank_fin_fun_quadratic (n : ℕ) :
    Module.finrank (ZMod p) (Fin n → F) = 2 * n := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  rw [LinearEquiv.finrank_eq (quadraticCoordEquiv p F ω n), Module.finrank_prod,
    Module.finrank_fin_fun]
  omega

end

end

end ExplicitQuadraticBasis

/-! ### Symplectic inner product and symplectic dual -/

section Symplectic

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
  (ω : F) [QuadraticBasis p F ω] (n : ℕ)

/-- The **symplectic inner product** on `Fin n → F`:
`⟨a + b ω, a' + b' ω⟩_s = a' · b - a · b'`. -/
noncomputable def symplecticForm : LinearMap.BilinForm (ZMod p) (Fin n → F) :=
  ((TauCeti.symplecticForm (F := ZMod p) (ι := Fin n)).compl₁₂
    ((quadraticCoordEquiv p F ω n).toLinearMap)
    ((quadraticCoordEquiv p F ω n).toLinearMap)).flip

/-- Explicit coordinate formula for `symplecticForm`:
`symplecticForm u v = ∑ i, (coordZero (v i) * coordOne (u i) - coordZero (u i) * coordOne (v i))`.
-/
theorem symplecticForm_apply (u v : Fin n → F) :
    symplecticForm p F ω n u v =
      ∑ i : Fin n, (coordZero p F ω (v i) * coordOne p F ω (u i) -
        coordZero p F ω (u i) * coordOne p F ω (v i)) := by
  simp only [symplecticForm, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
    TauCeti.symplecticForm_apply, dotProduct, LinearEquiv.coe_coe,
    quadraticCoordEquiv_apply_fst, quadraticCoordEquiv_apply_snd,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Relation between `symplecticForm` on `Fin n → F` and `TauCeti.symplecticForm` on phase space. -/
theorem symplecticForm_eq_tauCeti (u v : Fin n → F) :
    symplecticForm p F ω n u v =
      TauCeti.symplecticForm (quadraticCoordEquiv p F ω n v) (quadraticCoordEquiv p F ω n u) :=
  by rfl

/-- `symplecticForm` is alternating (`⟨u, u⟩_s = 0`). -/
theorem isAlt_symplecticForm :
    (symplecticForm p F ω n).IsAlt := fun u ↦ by
  rw [symplecticForm_eq_tauCeti]
  exact TauCeti.isAlt_symplecticForm (quadraticCoordEquiv p F ω n u)

/-- `symplecticForm` is skew-symmetric (`⟨u, v⟩_s = -⟨v, u⟩_s`). -/
theorem symplecticForm_neg_symm (u v : Fin n → F) :
    symplecticForm p F ω n u v = -symplecticForm p F ω n v u := by
  simp only [symplecticForm_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `symplecticForm` is reflexive (`⟨u, v⟩_s = 0 ↔ ⟨v, u⟩_s = 0`). -/
theorem isRefl_symplecticForm :
    (symplecticForm p F ω n).IsRefl :=
  (isAlt_symplecticForm p F ω n).isRefl

/-- `symplecticForm` is nondegenerate on `Fin n → F`. -/
theorem nondegenerate_symplecticForm :
    (symplecticForm p F ω n).Nondegenerate := by
  have hleft : (symplecticForm p F ω n).SeparatingLeft := by
    intro u hu
    apply (quadraticCoordEquiv p F ω n).injective
    rw [map_zero]
    apply TauCeti.nondegenerate_symplecticForm.1
    intro y
    obtain ⟨v, rfl⟩ := (quadraticCoordEquiv p F ω n).surjective y
    rw [TauCeti.isRefl_symplecticForm.eq_iff]
    exact hu v
  exact ⟨hleft, fun v hv ↦ hleft v fun u ↦ isRefl_symplecticForm p F ω n u v (hv u)⟩

/-- Cyclic shifts preserve `symplecticForm`. -/
@[simp]
theorem symplecticForm_cyclicShift (u v : Fin n → F) :
    symplecticForm p F ω n (TauCeti.cyclicShift F n u) (TauCeti.cyclicShift F n v) =
      symplecticForm p F ω n u v := by
  simp only [symplecticForm_apply, TauCeti.cyclicShift_apply]
  exact Equiv.sum_comp (TauCeti.cyclicShiftPerm n).symm
    (fun i ↦ coordZero p F ω (v i) * coordOne p F ω (u i) -
      coordZero p F ω (u i) * coordOne p F ω (v i))

/-- The **symplectic dual** `C^{⊥_s}` of an additive code `C ≤ (Fin n → F)`. -/
@[expose] noncomputable def symplecticDual (C : Submodule (ZMod p) (Fin n → F)) :
    Submodule (ZMod p) (Fin n → F) :=
  C.orthogonalBilin (symplecticForm p F ω n)

@[simp]
theorem mem_symplecticDual {C : Submodule (ZMod p) (Fin n → F)} {x : Fin n → F} :
    x ∈ symplecticDual p F ω n C ↔ ∀ y ∈ C, symplecticForm p F ω n y x = 0 :=
  Iff.rfl

theorem mem_symplecticDual_iff_left {C : Submodule (ZMod p) (Fin n → F)} {x : Fin n → F} :
    x ∈ symplecticDual p F ω n C ↔ ∀ y ∈ C, symplecticForm p F ω n x y = 0 := by
  rw [mem_symplecticDual]
  exact ⟨fun h y hy ↦ isRefl_symplecticForm p F ω n y x (h y hy),
    fun h y hy ↦ isRefl_symplecticForm p F ω n x y (h y hy)⟩

/-- Double symplectic dual recovers `C`. -/
@[simp]
theorem symplecticDual_symplecticDual (C : Submodule (ZMod p) (Fin n → F)) :
    symplecticDual p F ω n (symplecticDual p F ω n C) = C := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  exact LinearMap.BilinForm.orthogonal_orthogonal
    (nondegenerate_symplecticForm p F ω n) (isRefl_symplecticForm p F ω n) C

theorem symplecticDual_antitone :
    Antitone (symplecticDual p F ω n) :=
  fun _ _ h ↦ LinearMap.BilinForm.orthogonal_le h

@[simp]
theorem symplecticDual_bot :
    symplecticDual p F ω n ⊥ = ⊤ := by
  ext x; simp

@[simp]
theorem symplecticDual_top :
    symplecticDual p F ω n ⊤ = ⊥ := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  ext x
  simp only [mem_symplecticDual, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  exact ⟨fun h ↦ (nondegenerate_symplecticForm p F ω n).2 x h,
    fun hx y ↦ by rw [hx, map_zero]⟩

@[simp]
theorem symplecticDual_sup (C D : Submodule (ZMod p) (Fin n → F)) :
    symplecticDual p F ω n (C ⊔ D) = symplecticDual p F ω n C ⊓ symplecticDual p F ω n D :=
  Submodule.orthogonalBilin_sup C D

@[simp]
theorem symplecticDual_inf (C D : Submodule (ZMod p) (Fin n → F)) :
    symplecticDual p F ω n (C ⊓ D) = symplecticDual p F ω n C ⊔ symplecticDual p F ω n D := by
  have h1 : symplecticDual p F ω n (symplecticDual p F ω n C ⊔ symplecticDual p F ω n D) =
      C ⊓ D := by
    rw [symplecticDual_sup, symplecticDual_symplecticDual, symplecticDual_symplecticDual]
  rw [← h1, symplecticDual_symplecticDual]

/-- Dimension formula `dim_{𝔽_p}(C) + dim_{𝔽_p}(C^{⊥_s}) = 2n`. -/
theorem finrank_add_finrank_symplecticDual (C : Submodule (ZMod p) (Fin n → F)) :
    Module.finrank (ZMod p) C + Module.finrank (ZMod p) (symplecticDual p F ω n C) = 2 * n := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  let e := quadraticCoordEquiv p F ω n
  have hmap : (symplecticDual p F ω n C).map e.toLinearMap =
      TauCeti.symplecticDual (C.map e.toLinearMap) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, e.injective.eq_iff, exists_eq_right,
      mem_symplecticDual, TauCeti.mem_symplecticDual]
    constructor
    · rintro h _ ⟨u, hu, rfl⟩
      rw [TauCeti.isRefl_symplecticForm.eq_iff]
      exact h u hu
    · intro h u hu
      have h0 : TauCeti.symplecticForm (e u) (e x) = 0 := h (e u) ⟨u, hu, rfl⟩
      rw [TauCeti.isRefl_symplecticForm.eq_iff] at h0
      exact h0
  let S : Submodule (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)) := C.map e.toLinearMap
  have hS : Module.finrank (ZMod p) S = Module.finrank (ZMod p) C :=
    (e.submoduleMap C).symm.finrank_eq
  have hSd : Module.finrank (ZMod p) (TauCeti.symplecticDual S) =
      Module.finrank (ZMod p) (symplecticDual p F ω n C) := by
    rw [← hmap]
    exact (e.submoduleMap (symplecticDual p F ω n C)).symm.finrank_eq
  let φ : ((Fin n → ZMod p) × (Fin n → ZMod p)) →ₗ[ZMod p] Module.Dual (ZMod p) S :=
    { toFun := fun v ↦
        { toFun := fun u ↦ TauCeti.symplecticForm v u.1
          map_add' := fun u₁ u₂ ↦
            map_add (TauCeti.symplecticForm (F := ZMod p) (ι := Fin n) v) u₁.1 u₂.1
          map_smul' := fun c u ↦
            map_smul (TauCeti.symplecticForm (F := ZMod p) (ι := Fin n) v) c u.1 }
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          TauCeti.symplecticForm_apply, dotProduct, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ LinearMap.ext fun u ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          TauCeti.symplecticForm_apply, dotProduct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_eq_mul]
        simp_rw [mul_assoc c, ← Finset.mul_sum, ← mul_sub] }
  have hkerφ : LinearMap.ker φ = TauCeti.symplecticDual S := by
    ext v
    simp only [LinearMap.mem_ker, TauCeti.mem_symplecticDual, LinearMap.ext_iff,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Subtype.forall, φ]
    exact ⟨fun h u hu ↦ TauCeti.isRefl_symplecticForm.eq_iff.mp (h u hu),
      fun h u hu ↦ TauCeti.isRefl_symplecticForm.eq_iff.mpr (h u hu)⟩
  let eDual :=
    (TauCeti.symplecticForm (F := ZMod p) (ι := Fin n)).toDual TauCeti.nondegenerate_symplecticForm
  have hsurjφ : Function.Surjective φ := by
    intro f
    obtain ⟨g, hg⟩ := f.exists_extend
    obtain ⟨v, hv⟩ := eDual.surjective g
    refine ⟨v, LinearMap.ext fun u ↦ ?_⟩
    exact (LinearMap.congr_fun hv u.1).trans (LinearMap.congr_fun hg u)
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurjφ, finrank_top, hkerφ, Subspace.dual_finrank_eq] at hrk
  have h1 : Module.finrank (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)) = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  rw [h1, hS, hSd] at hrk
  exact hrk

/-- An additive code `C ≤ (Fin n → F)` is **symplectic self-orthogonal** if `C ≤ C^{⊥_s}`. -/
@[expose] def IsSymplecticSelfOrthogonal (C : Submodule (ZMod p) (Fin n → F)) : Prop :=
  C ≤ symplecticDual p F ω n C

/-- An additive code `C ≤ (Fin n → F)` is **symplectic self-dual** if `C = C^{⊥_s}`. -/
@[expose] def IsSymplecticSelfDual (C : Submodule (ZMod p) (Fin n → F)) : Prop :=
  C = symplecticDual p F ω n C

theorem isSymplecticSelfOrthogonal_iff {C : Submodule (ZMod p) (Fin n → F)} :
    IsSymplecticSelfOrthogonal p F ω n C ↔
      ∀ x ∈ C, ∀ y ∈ C, symplecticForm p F ω n x y = 0 := by
  simp only [IsSymplecticSelfOrthogonal, IsConcreteLE.le_iff, mem_symplecticDual]
  exact ⟨fun h x hx y hy ↦ h hy x hx, fun h y hy x hx ↦ h x hx y hy⟩

theorem IsSymplecticSelfDual.isSymplecticSelfOrthogonal {C : Submodule (ZMod p) (Fin n → F)}
    (h : IsSymplecticSelfDual p F ω n C) : IsSymplecticSelfOrthogonal p F ω n C :=
  le_of_eq h

theorem IsSymplecticSelfDual.finrank_eq {C : Submodule (ZMod p) (Fin n → F)}
    (h : IsSymplecticSelfDual p F ω n C) : Module.finrank (ZMod p) C = n := by
  have hd := finrank_add_finrank_symplecticDual p F ω n C
  rw [← h] at hd
  omega

/-- The **nearly self-orthogonality parameter**
`e(C) = dim_{𝔽_p}(C) - dim_{𝔽_p}(C ∩ C^{⊥_s})`. -/
@[expose] noncomputable def nearlySelfOrthogonalParam (C : Submodule (ZMod p) (Fin n → F)) : ℕ :=
  Module.finrank (ZMod p) C -
    Module.finrank (ZMod p) (C ⊓ symplecticDual p F ω n C : Submodule (ZMod p) (Fin n → F))

theorem nearlySelfOrthogonalParam_eq_zero_iff {C : Submodule (ZMod p) (Fin n → F)} :
    nearlySelfOrthogonalParam p F ω n C = 0 ↔ IsSymplecticSelfOrthogonal p F ω n C := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  rw [nearlySelfOrthogonalParam, Nat.sub_eq_zero_iff_le]
  constructor
  · intro hle
    have heq : (C ⊓ symplecticDual p F ω n C : Submodule (ZMod p) (Fin n → F)) = C :=
      Submodule.eq_of_le_of_finrank_le inf_le_left hle
    exact inf_eq_left.mp heq
  · intro hso
    rw [inf_eq_left.mpr hso]

/-- Relating `nearlySelfOrthogonalParam C^{⊥_s}` and `nearlySelfOrthogonalParam C`. -/
theorem nearlySelfOrthogonalParam_symplecticDual (C : Submodule (ZMod p) (Fin n → F)) :
    nearlySelfOrthogonalParam p F ω n (symplecticDual p F ω n C) +
      2 * Module.finrank (ZMod p) C =
      2 * n + nearlySelfOrthogonalParam p F ω n C := by
  let _ : FiniteDimensional (ZMod p) F := finiteDimensional_of_quadraticBasis p F ω
  have hd := finrank_add_finrank_symplecticDual p F ω n C
  have hle1 : Module.finrank (ZMod p)
      (C ⊓ symplecticDual p F ω n C : Submodule (ZMod p) (Fin n → F)) ≤
      Module.finrank (ZMod p) C := Submodule.finrank_mono inf_le_left
  have hle2 : Module.finrank (ZMod p)
      (C ⊓ symplecticDual p F ω n C : Submodule (ZMod p) (Fin n → F)) ≤
      Module.finrank (ZMod p) (symplecticDual p F ω n C) := Submodule.finrank_mono inf_le_right
  rw [nearlySelfOrthogonalParam, nearlySelfOrthogonalParam, symplecticDual_symplecticDual, inf_comm]
  omega

end Symplectic

/-! ### Extended minimum Hamming distance in `WithTop ℕ` -/

section ExtendedMinDist

/-- Extended minimum Hamming distance in `WithTop ℕ`, equal to `(Set.hammingMinDist C : WithTop ℕ)`
when `C` is nontrivial and `⊤` when `C` is subsingleton (in particular `{0}`). -/
@[expose] noncomputable def extendedMinDist {α : Type*} [Zero α] {n : ℕ}
    (C : Set (Fin n → α)) : WithTop ℕ := by
  classical
  exact ⨅ x ∈ C, ⨅ (_ : x ≠ 0), (hammingNorm x : WithTop ℕ)

theorem extendedMinDist_def {α : Type*} [Zero α] {n : ℕ} (C : Set (Fin n → α)) :
    extendedMinDist C =
      by classical exact ⨅ x ∈ C, ⨅ (_ : x ≠ 0), (hammingNorm x : WithTop ℕ) := by rfl

theorem extendedMinDist_of_nontrivial {α : Type*} [instDec : DecidableEq α] [AddGroup α] {n : ℕ}
    {C : AddSubgroup (Fin n → α)} (hC : (C : Set (Fin n → α)).Nontrivial) :
    extendedMinDist (C : Set (Fin n → α)) =
      (Set.hammingMinDist (C : Set (Fin n → α)) : WithTop ℕ) := by
  classical
  have hdec : (fun (_ : Fin n) (a b : α) ↦ Classical.propDecidable (a = b)) =
      fun _ : Fin n ↦ instDec :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  have hC0 : C ≠ ⊥ := by
    rintro rfl
    exact hC.not_subsingleton Set.subsingleton_singleton
  obtain ⟨x₀, hx₀, hx₀0, hmin⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC0
  apply le_antisymm
  · refine iInf₂_le_of_le x₀ hx₀ (iInf_le_of_le hx₀0 ?_)
    rw [hdec]
    exact Nat.cast_le.mpr hmin.le
  · refine le_iInf₂ fun x hx ↦ le_iInf fun hx0 ↦ ?_
    rw [hdec]
    exact Nat.cast_le.mpr (Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0)

theorem extendedMinDist_bot {α : Type*} [Zero α] (n : ℕ) :
    extendedMinDist (({0} : Set (Fin n → α))) = ⊤ := by
  classical
  simp [extendedMinDist]

theorem le_extendedMinDist_iff {α : Type*} [Zero α] {n : ℕ}
    {C : Set (Fin n → α)} {d : WithTop ℕ} :
    d ≤ extendedMinDist C ↔
      ∀ x ∈ C, x ≠ 0 → d ≤ (by classical exact (hammingNorm x : WithTop ℕ)) := by
  classical
  simp only [extendedMinDist, le_iInf_iff]

end ExtendedMinDist

end Papers.arxiv_2301_00753
