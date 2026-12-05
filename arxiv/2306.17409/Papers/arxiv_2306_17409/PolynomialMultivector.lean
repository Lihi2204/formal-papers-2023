module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kentaro Mikami, Tadayoshi Mizutani, Hajime
   Sato, "Poisson-like cohomologies associated with some Lie superalgebras",
   arXiv:2306.17409 (v1), https://arxiv.org/abs/2306.17409v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.ExteriorPairing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.ExteriorAlgebra.IntegerGrading

import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Bi-Graded Polynomial Multivectors, Differential Forms, and Exterior Differentiation

This module formalizes the first half of Section 4.1 (up to Remark 4.2, together with the
polynomial Euler–Koszul contracting homotopy underlying de Rham acyclicity in positive total
degree) of Kentaro Mikami, Tadayoshi Mizutani, and Hajime Sato,
*Poisson-like cohomologies associated with some Lie superalgebras* (`arXiv:2306.17409v1`), under
standard Lean axioms:

1. **Bi-graded polynomial multivector and differential form carriers**: defines
   `PolyMultivector R n` and `PolyDiffForm R n`, their `ℤ`-graded exterior-degree decompositions
   `polyMultivectorGrading R n` and `polyDiffFormGrading R n`, their bi-graded homogeneous
   subspaces `polyMultivectorPiece R n k m` (`C^m_k`) and `polyDiffFormPiece R n m k` (`ℭ^m_k`),
   and their integer-indexed extensions `polyMultivectorPieceInt` and `polyDiffFormPieceInt`.
2. **Explicit bases and bi-graded dimension formulas**: constructs the homogeneous monomial basis
   `homogeneousMonomialBasis`, the bi-graded tensor bases `polyMultivectorPieceBasis` and
   `polyDiffFormPieceBasis`, vanishing above top exterior degree `n < m` and in negative degrees,
   and the exact dimension formula `n.choose m * (n - 1 + k).choose (n - 1)` for `0 < n`.
3. **Polynomial exterior derivative, total-degree invariance, and Euler homotopy**: defines
   `polyExtDeriv R n`, proves the bi-degree shift `ℭ^m_k → ℭ^{m+1}_{k-1}`, `d ∘ₗ d = 0`,
   invariance of the total-degree slice `m + k = N` (`polyDiffFormTotalSlice`), and the
   Cartan–Euler identity `d (K ω) + K (d ω) = (m + k) • ω` on `ℭ^m_k` for `polyEulerHomotopy`.

## Main declarations

- `Papers.arxiv_2306_17409.PolyMultivector`, `Papers.arxiv_2306_17409.PolyDiffForm`,
  `Papers.arxiv_2306_17409.polyMultivectorGrading`,
  `Papers.arxiv_2306_17409.polyDiffFormGrading`,
  `Papers.arxiv_2306_17409.polyMultivectorPiece`,
  `Papers.arxiv_2306_17409.polyDiffFormPiece`,
  `Papers.arxiv_2306_17409.polyMultivectorPieceInt`,
  `Papers.arxiv_2306_17409.polyDiffFormPieceInt`.
- `Papers.arxiv_2306_17409.homogeneousMonomialBasis`,
  `Papers.arxiv_2306_17409.polyMultivectorPieceBasis`,
  `Papers.arxiv_2306_17409.polyDiffFormPieceBasis`,
  `Papers.arxiv_2306_17409.finrank_polyMultivectorPiece`,
  `Papers.arxiv_2306_17409.finrank_polyDiffFormPiece`,
  `Papers.arxiv_2306_17409.polyMultivectorPiece_eq_bot_of_gt`,
  `Papers.arxiv_2306_17409.polyDiffFormPiece_eq_bot_of_gt`.
- `Papers.arxiv_2306_17409.polyExtDeriv`, `Papers.arxiv_2306_17409.polyExtDeriv_mapsTo`,
  `Papers.arxiv_2306_17409.polyExtDeriv_mapsTo_int`,
  `Papers.arxiv_2306_17409.polyExtDeriv_comp_self`,
  `Papers.arxiv_2306_17409.polyDiffFormTotalSlice`,
  `Papers.arxiv_2306_17409.polyExtDeriv_mem_totalSlice`,
  `Papers.arxiv_2306_17409.polyEulerHomotopy`,
  `Papers.arxiv_2306_17409.polyEulerHomotopy_mapsTo_int`,
  `Papers.arxiv_2306_17409.polyExtDeriv_polyEulerHomotopy_add`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Section 4.1 (`lines 2218–2237`, ): `PolyMultivector`, `PolyDiffForm`,
    `polyMultivectorPiece`, `polyDiffFormPiece`, `polyExtDeriv`, `polyExtDeriv_mapsTo`,
    `polyExtDeriv_mapsTo_int`, `polyExtDeriv_comp_self`.
  - Section 4.1 Proposition (`lines 2238–2246`): `finrank_polyDiffFormPiece`,
    `finrank_polyMultivectorPiece`, `polyMultivectorPiece_eq_bot_of_gt`,
    `polyDiffFormPiece_eq_bot_of_gt`, `polyMultivectorPieceInt_eq_bot_of_neg_left`,
    `polyDiffFormPieceInt_eq_bot_of_neg_right`.
  - Section 4.1 Remark (`lines 2247–2251`): `polyDiffFormTotalSlice`,
    `polyExtDeriv_mapsTo_int_sum_eq`, `polyExtDeriv_mem_totalSlice`.
  - Section 4.1 polynomial de Rham homotopy (`lines 2414–2416`): `polyEulerHomotopy`,
    `polyEulerHomotopy_mapsTo_int`, `polyExtDeriv_polyEulerHomotopy_add`,
    `eq_polyExtDeriv_of_polyExtDeriv_eq_zero`.

## Formalization Notes

None.
-/

public section

open scoped DirectSum TensorProduct ExteriorAlgebra

namespace Papers.arxiv_2306_17409

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Bi-graded carriers and exterior gradings -/

/-- Multivector fields with polynomial coefficients on `R^n`. -/
abbrev PolyMultivector (R : Type*) (n : ℕ) [CommRing R] : Type _ :=
  MvPolynomial (Fin n) R ⊗[R] ExteriorAlgebra R (Fin n → R)

/-- Differential forms with polynomial coefficients on `R^n`. -/
abbrev PolyDiffForm (R : Type*) (n : ℕ) [CommRing R] : Type _ :=
  MvPolynomial (Fin n) R ⊗[R] ExteriorAlgebra R (Module.Dual R (Fin n → R))

private lemma lTensor_subtype_injective {R A B : Type*} {ι : Type*} [DecidableEq ι]
    [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (ℬ : ι → Submodule R B) [DirectSum.Decomposition ℬ] (i : ι) :
    Function.Injective ((ℬ i).subtype.lTensor A) := by
  have hcomp : (ℬ i).subtype.lTensor A =
      (TensorProduct.comm R B A).toLinearMap ∘ₗ
        ((ℬ i).subtype.rTensor A ∘ₗ (TensorProduct.comm R A (ℬ i)).toLinearMap) := by
    ext a b
    rfl
  rw [hcomp]
  exact (TensorProduct.comm R B A).injective.comp
    ((DirectSum.subtype_rTensor_injective ℬ A i).comp (TensorProduct.comm R A (ℬ i)).injective)

/-- `ℤ`-graded algebra structure on `A ⊗[R] B` induced by a `ℤ`-grading `ℬ` on the right factor
`B`. -/
@[instance_reducible]
noncomputable def tensorRightGradedAlgebra {R A B : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Ring B] [Algebra R B]
    (ℬ : ℤ → Submodule R B) [GradedAlgebra ℬ] :
    GradedAlgebra (fun p : ℤ ↦ LinearMap.range ((ℬ p).subtype.lTensor A)) :=
  let 𝒜 : ℤ → Submodule R (A ⊗[R] B) := fun p ↦ LinearMap.range ((ℬ p).subtype.lTensor A)
  let ePiece (p : ℤ) : (A ⊗[R] ℬ p) ≃ₗ[R] 𝒜 p :=
    LinearEquiv.ofInjective ((ℬ p).subtype.lTensor A) (lTensor_subtype_injective ℬ p)
  let eAll : (A ⊗[R] B) ≃ₗ[R] ⨁ p : ℤ, ↥(𝒜 p) :=
    (LinearEquiv.lTensor A (DirectSum.decomposeLinearEquiv ℬ)).trans
      ((TensorProduct.directSumRight R R A (fun p : ℤ ↦ ↥(ℬ p))).trans
        (DirectSum.congrLinearEquiv ePiece))
  have hleft : (DirectSum.coeLinearMap 𝒜).comp eAll.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun t ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      induction b using DirectSum.Decomposition.inductionOn ℬ with
      | zero => simp
      | add x y hx hy =>
        simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
        rw [hx, hy]
      | @homogeneous p b =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearEquiv.coe_coe, eAll,
          LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
          DirectSum.decomposeLinearEquiv_apply_coe, TensorProduct.directSumRight_tmul_lof,
          DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
        rfl
    | add x y hx hy =>
      simp only [map_add, hx, hy]
  have hright : eAll.toLinearMap.comp (DirectSum.coeLinearMap 𝒜) = LinearMap.id := by
    refine DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun x ↦ ?_
    obtain ⟨t, rfl⟩ := (ePiece p).surjective x
    simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof,
      LinearEquiv.coe_coe]
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      have hcoe : ((ePiece p (a ⊗ₜ[R] b) : 𝒜 p) : A ⊗[R] B) = a ⊗ₜ[R] (b : B) := rfl
      rw [hcoe]
      simp only [eAll, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
        DirectSum.decomposeLinearEquiv_apply_coe, TensorProduct.directSumRight_tmul_lof,
        DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, LinearEquiv.coe_coe]
    | add u v hu hv =>
      rw [map_add, Submodule.coe_add, map_add, map_add, hu, hv]
  { one_mem := ⟨1 ⊗ₜ[R] ⟨1, SetLike.one_mem_graded ℬ⟩, by simp [Algebra.TensorProduct.one_def]⟩
    mul_mem := fun {p q x y} hx hy ↦ by
      rcases hx with ⟨tx, rfl⟩
      rcases hy with ⟨ty, rfl⟩
      induction tx using TensorProduct.inductionOn with
      | add u v hu hv =>
        simp only [map_add, add_mul]
        exact Submodule.add_mem _ hu hv
      | tmul a₁ b₁ =>
        induction ty using TensorProduct.inductionOn with
        | add u v hu hv =>
          simp only [map_add, mul_add]
          exact Submodule.add_mem _ hu hv
        | tmul a₂ b₂ =>
          exact ⟨(a₁ * a₂) ⊗ₜ[R] ⟨b₁.1 * b₂.1, SetLike.mul_mem_graded b₁.2 b₂.2⟩,
            by simp [Algebra.TensorProduct.tmul_mul_tmul]⟩
    __ := DirectSum.Decomposition.ofLinearMap 𝒜 eAll.toLinearMap hleft hright }

/-- Total exterior-degree `ℤ`-grading on `PolyMultivector R n`, placing `MvPolynomial ⊗ ⋀^p` in
degree `p ≥ 0` and `⊥` in negative degrees. -/
@[expose]
noncomputable def polyMultivectorGrading (R : Type*) (n : ℕ) [CommRing R] (p : ℤ) :
    Submodule R (PolyMultivector R n) :=
  LinearMap.range
    ((TauCeti.ExteriorAlgebra.integerGrading R (Fin n → R) p).subtype.lTensor
      (MvPolynomial (Fin n) R))

/-- Definitional characterization of `polyMultivectorGrading`. -/
theorem polyMultivectorGrading_def (R : Type*) (n : ℕ) [CommRing R] (p : ℤ) :
    polyMultivectorGrading R n p =
      LinearMap.range
        ((TauCeti.ExteriorAlgebra.integerGrading R (Fin n → R) p).subtype.lTensor
          (MvPolynomial (Fin n) R)) := by
  rfl

/-- `PolyMultivector R n` is a `ℤ`-graded `R`-algebra under `polyMultivectorGrading R n`. -/
noncomputable instance instGradedAlgebraPolyMultivector (R : Type*) (n : ℕ) [CommRing R] :
    GradedAlgebra (polyMultivectorGrading R n) :=
  tensorRightGradedAlgebra (TauCeti.ExteriorAlgebra.integerGrading R (Fin n → R))

/-- `polyMultivectorGrading R n p` vanishes for `p < 0`. -/
@[simp, grind =]
theorem polyMultivectorGrading_of_neg (R : Type*) (n : ℕ) [CommRing R] {p : ℤ} (hp : p < 0) :
    polyMultivectorGrading R n p = ⊥ := by
  rw [polyMultivectorGrading_def, eq_bot_iff]
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul f u =>
    have hu : (u : ExteriorAlgebra R (Fin n → R)) = 0 := by
      simpa [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp] using u.2
    simp [hu]
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- Pure tensors `f ⊗ₜ U` with `U ∈ ⋀[R]^m (Fin n → R)` lie in `polyMultivectorGrading R n m`. -/
theorem tmul_mem_polyMultivectorGrading {R : Type*} {n m : ℕ} [CommRing R]
    (f : MvPolynomial (Fin n) R) {U : ExteriorAlgebra R (Fin n → R)}
    (hU : U ∈ ⋀[R]^m (Fin n → R)) :
    f ⊗ₜ[R] U ∈ polyMultivectorGrading R n m :=
  ⟨f ⊗ₜ[R] ⟨U, by rwa [TauCeti.ExteriorAlgebra.integerGrading_natCast]⟩, rfl⟩

/-- Total exterior-degree `ℤ`-grading on `PolyDiffForm R n`, placing `MvPolynomial ⊗ ⋀^p` in
degree `p ≥ 0` and `⊥` in negative degrees. -/
@[expose]
noncomputable def polyDiffFormGrading (R : Type*) (n : ℕ) [CommRing R] (p : ℤ) :
    Submodule R (PolyDiffForm R n) :=
  LinearMap.range
    ((TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R (Fin n → R)) p).subtype.lTensor
      (MvPolynomial (Fin n) R))

/-- Definitional characterization of `polyDiffFormGrading`. -/
theorem polyDiffFormGrading_def (R : Type*) (n : ℕ) [CommRing R] (p : ℤ) :
    polyDiffFormGrading R n p =
      LinearMap.range
        ((TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R (Fin n → R)) p).subtype.lTensor
          (MvPolynomial (Fin n) R)) := by
  rfl

/-- `PolyDiffForm R n` is a `ℤ`-graded `R`-algebra under `polyDiffFormGrading R n`. -/
noncomputable instance instGradedAlgebraPolyDiffForm (R : Type*) (n : ℕ) [CommRing R] :
    GradedAlgebra (polyDiffFormGrading R n) :=
  tensorRightGradedAlgebra (TauCeti.ExteriorAlgebra.integerGrading R (Module.Dual R (Fin n → R)))

/-- `polyDiffFormGrading R n p` vanishes for `p < 0`. -/
@[simp, grind =]
theorem polyDiffFormGrading_of_neg (R : Type*) (n : ℕ) [CommRing R] {p : ℤ} (hp : p < 0) :
    polyDiffFormGrading R n p = ⊥ := by
  rw [polyDiffFormGrading_def, eq_bot_iff]
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul f u =>
    have hu : (u : ExteriorAlgebra R (Module.Dual R (Fin n → R))) = 0 := by
      simpa [TauCeti.ExteriorAlgebra.integerGrading_of_neg hp] using u.2
    simp [hu]
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- Pure tensors `f ⊗ₜ Ω` with `Ω ∈ ⋀[R]^m (Module.Dual R (Fin n → R))` lie in
`polyDiffFormGrading R n m`. -/
theorem tmul_mem_polyDiffFormGrading {R : Type*} {n m : ℕ} [CommRing R]
    (f : MvPolynomial (Fin n) R) {Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))}
    (hΩ : Ω ∈ ⋀[R]^m (Module.Dual R (Fin n → R))) :
    f ⊗ₜ[R] Ω ∈ polyDiffFormGrading R n m :=
  ⟨f ⊗ₜ[R] ⟨Ω, by rwa [TauCeti.ExteriorAlgebra.integerGrading_natCast]⟩, rfl⟩

/-- Bi-graded subspace `C^m_k(R^n)` of `m`-vector fields with `k`-homogeneous polynomial
coefficients on `R^n`. -/
noncomputable def polyMultivectorPiece (R : Type*) (n k m : ℕ) [CommRing R] :
    Submodule R (PolyMultivector R n) :=
  LinearMap.range (TensorProduct.map
    (MvPolynomial.homogeneousSubmodule (Fin n) R k).subtype
    (⋀[R]^m (Fin n → R)).subtype)

/-- Definitional characterization of `polyMultivectorPiece`. -/
theorem polyMultivectorPiece_def (R : Type*) (n k m : ℕ) [CommRing R] :
    polyMultivectorPiece R n k m =
      LinearMap.range (TensorProduct.map
        (MvPolynomial.homogeneousSubmodule (Fin n) R k).subtype
        (⋀[R]^m (Fin n → R)).subtype) := by
  rfl

/-- Pure tensors `f ⊗ₜ U` with `k`-homogeneous `f` and `m`-multivector `U` lie in
`polyMultivectorPiece R n k m`. -/
theorem tmul_mem_polyMultivectorPiece {R : Type*} {n k m : ℕ} [CommRing R]
    {f : MvPolynomial (Fin n) R} (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin n) R k)
    {U : ExteriorAlgebra R (Fin n → R)} (hU : U ∈ ⋀[R]^m (Fin n → R)) :
    f ⊗ₜ[R] U ∈ polyMultivectorPiece R n k m :=
  ⟨⟨f, hf⟩ ⊗ₜ[R] ⟨U, hU⟩, rfl⟩

/-- Every bi-graded piece `polyMultivectorPiece R n k m` sits inside exterior grade `m`. -/
theorem polyMultivectorPiece_le_grading (R : Type*) (n k m : ℕ) [CommRing R] :
    polyMultivectorPiece R n k m ≤ polyMultivectorGrading R n m := by
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul f u => exact tmul_mem_polyMultivectorGrading f.1 u.2
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- Bi-graded subspace `ℭ^m_k(R^n)` of `m`-forms with `k`-homogeneous polynomial coefficients on
`R^n`. -/
noncomputable def polyDiffFormPiece (R : Type*) (n m k : ℕ) [CommRing R] :
    Submodule R (PolyDiffForm R n) :=
  LinearMap.range (TensorProduct.map
    (MvPolynomial.homogeneousSubmodule (Fin n) R k).subtype
    (⋀[R]^m (Module.Dual R (Fin n → R))).subtype)

/-- Definitional characterization of `polyDiffFormPiece`. -/
theorem polyDiffFormPiece_def (R : Type*) (n m k : ℕ) [CommRing R] :
    polyDiffFormPiece R n m k =
      LinearMap.range (TensorProduct.map
        (MvPolynomial.homogeneousSubmodule (Fin n) R k).subtype
        (⋀[R]^m (Module.Dual R (Fin n → R))).subtype) := by
  rfl

/-- Pure tensors `f ⊗ₜ Ω` with `k`-homogeneous `f` and `m`-form `Ω` lie in
`polyDiffFormPiece R n m k`. -/
theorem tmul_mem_polyDiffFormPiece {R : Type*} {n m k : ℕ} [CommRing R]
    {f : MvPolynomial (Fin n) R} (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin n) R k)
    {Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))}
    (hΩ : Ω ∈ ⋀[R]^m (Module.Dual R (Fin n → R))) :
    f ⊗ₜ[R] Ω ∈ polyDiffFormPiece R n m k :=
  ⟨⟨f, hf⟩ ⊗ₜ[R] ⟨Ω, hΩ⟩, rfl⟩

/-- Every bi-graded piece `polyDiffFormPiece R n m k` sits inside exterior grade `m`. -/
theorem polyDiffFormPiece_le_grading (R : Type*) (n m k : ℕ) [CommRing R] :
    polyDiffFormPiece R n m k ≤ polyDiffFormGrading R n m := by
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul f ω => exact tmul_mem_polyDiffFormGrading f.1 ω.2
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- Integer-indexed polynomial multivector subspace `C^m_k(R^n)`, equal to `⊥` when `k < 0` or
`m < 0`. -/
noncomputable def polyMultivectorPieceInt (R : Type*) (n : ℕ) (k m : ℤ) [CommRing R] :
    Submodule R (PolyMultivector R n) :=
  if 0 ≤ k then
    if 0 ≤ m then polyMultivectorPiece R n k.toNat m.toNat else ⊥
  else ⊥

/-- Definitional characterization of `polyMultivectorPieceInt`. -/
theorem polyMultivectorPieceInt_def (R : Type*) (n : ℕ) (k m : ℤ) [CommRing R] :
    polyMultivectorPieceInt R n k m =
      if 0 ≤ k then
        if 0 ≤ m then polyMultivectorPiece R n k.toNat m.toNat else ⊥
      else ⊥ := by
  rfl

/-- On natural-number indices, `polyMultivectorPieceInt` agrees with `polyMultivectorPiece`. -/
@[simp, grind =]
theorem polyMultivectorPieceInt_natCast (R : Type*) (n k m : ℕ) [CommRing R] :
    polyMultivectorPieceInt R n k m = polyMultivectorPiece R n k m := by
  simp [polyMultivectorPieceInt]

/-- For nonnegative integer indices `0 ≤ k` and `0 ≤ m`, `polyMultivectorPieceInt` reduces to
`polyMultivectorPiece R n k.toNat m.toNat`. -/
theorem polyMultivectorPieceInt_of_nonneg (R : Type*) (n : ℕ) {k m : ℤ} [CommRing R]
    (hk : 0 ≤ k) (hm : 0 ≤ m) :
    polyMultivectorPieceInt R n k m = polyMultivectorPiece R n k.toNat m.toNat := by
  simp [polyMultivectorPieceInt, hk, hm]

/-- `polyMultivectorPieceInt R n k m` vanishes whenever `k < 0` or `m < 0`. -/
theorem polyMultivectorPieceInt_eq_bot_of_neg (R : Type*) (n : ℕ) {k m : ℤ} [CommRing R]
    (h : k < 0 ∨ m < 0) : polyMultivectorPieceInt R n k m = ⊥ := by
  rcases h with hk | hm
  · simp [polyMultivectorPieceInt, not_le.mpr hk]
  · simp [polyMultivectorPieceInt, not_le.mpr hm]

/-- `C^m_k(R^n) = {0}` when the polynomial homogeneity degree `k < 0`. -/
@[simp, grind =]
theorem polyMultivectorPieceInt_eq_bot_of_neg_left (R : Type*) (n : ℕ) {k : ℤ} (m : ℤ)
    [CommRing R] (hk : k < 0) : polyMultivectorPieceInt R n k m = ⊥ :=
  polyMultivectorPieceInt_eq_bot_of_neg R n (Or.inl hk)

/-- `C^m_k(R^n) = {0}` when the multivector degree `m < 0`. -/
@[simp, grind =]
theorem polyMultivectorPieceInt_eq_bot_of_neg_right (R : Type*) (n : ℕ) (k : ℤ) {m : ℤ}
    [CommRing R] (hm : m < 0) : polyMultivectorPieceInt R n k m = ⊥ :=
  polyMultivectorPieceInt_eq_bot_of_neg R n (Or.inr hm)

/-- Integer-indexed polynomial differential form subspace `ℭ^m_k(R^n)`, equal to `⊥` when `m < 0`
or `k < 0`. -/
noncomputable def polyDiffFormPieceInt (R : Type*) (n : ℕ) (m k : ℤ) [CommRing R] :
    Submodule R (PolyDiffForm R n) :=
  if 0 ≤ m then
    if 0 ≤ k then polyDiffFormPiece R n m.toNat k.toNat else ⊥
  else ⊥

/-- Definitional characterization of `polyDiffFormPieceInt`. -/
theorem polyDiffFormPieceInt_def (R : Type*) (n : ℕ) (m k : ℤ) [CommRing R] :
    polyDiffFormPieceInt R n m k =
      if 0 ≤ m then
        if 0 ≤ k then polyDiffFormPiece R n m.toNat k.toNat else ⊥
      else ⊥ := by
  rfl

/-- On natural-number indices, `polyDiffFormPieceInt` agrees with `polyDiffFormPiece`. -/
@[simp, grind =]
theorem polyDiffFormPieceInt_natCast (R : Type*) (n m k : ℕ) [CommRing R] :
    polyDiffFormPieceInt R n m k = polyDiffFormPiece R n m k := by
  simp [polyDiffFormPieceInt]

/-- For nonnegative integer indices `0 ≤ m` and `0 ≤ k`, `polyDiffFormPieceInt` reduces to
`polyDiffFormPiece R n m.toNat k.toNat`. -/
theorem polyDiffFormPieceInt_of_nonneg (R : Type*) (n : ℕ) {m k : ℤ} [CommRing R]
    (hm : 0 ≤ m) (hk : 0 ≤ k) :
    polyDiffFormPieceInt R n m k = polyDiffFormPiece R n m.toNat k.toNat := by
  simp [polyDiffFormPieceInt, hm, hk]

/-- `polyDiffFormPieceInt R n m k` vanishes whenever `m < 0` or `k < 0`. -/
theorem polyDiffFormPieceInt_eq_bot_of_neg (R : Type*) (n : ℕ) {m k : ℤ} [CommRing R]
    (h : m < 0 ∨ k < 0) : polyDiffFormPieceInt R n m k = ⊥ := by
  rcases h with hm | hk
  · simp [polyDiffFormPieceInt, not_le.mpr hm]
  · simp [polyDiffFormPieceInt, not_le.mpr hk]

/-- `ℭ^m_k(R^n) = {0}` when the form degree `m < 0`. -/
@[simp, grind =]
theorem polyDiffFormPieceInt_eq_bot_of_neg_left (R : Type*) (n : ℕ) {m : ℤ} (k : ℤ)
    [CommRing R] (hm : m < 0) : polyDiffFormPieceInt R n m k = ⊥ :=
  polyDiffFormPieceInt_eq_bot_of_neg R n (Or.inl hm)

/-- `ℭ^m_k(R^n) = {0}` when the polynomial homogeneity degree `k < 0`. -/
@[simp, grind =]
theorem polyDiffFormPieceInt_eq_bot_of_neg_right (R : Type*) (n : ℕ) (m : ℤ) {k : ℤ}
    [CommRing R] (hk : k < 0) : polyDiffFormPieceInt R n m k = ⊥ :=
  polyDiffFormPieceInt_eq_bot_of_neg R n (Or.inr hk)

/-! ### 2. Explicit bases, vanishing bounds, and bi-graded dimension formulas -/

private noncomputable def symToFinsuppEmb (n k : ℕ) : Sym (Fin n) k ↪ (Fin n →₀ ℕ) where
  toFun s := (Sym.equivNatSum (Fin n) k s).1
  inj' _ _ h := (Sym.equivNatSum (Fin n) k).injective (Subtype.ext h)

private lemma weight_one_eq_degree {n : ℕ} (d : Fin n →₀ ℕ) :
    (Finsupp.weight (1 : Fin n → ℕ)) d = d.degree :=
  DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin n)).symm d

private lemma mem_image_symToFinsuppEmb_iff (n k : ℕ) (d : Fin n →₀ ℕ) :
    d ∈ (Finset.univ : Finset (Sym (Fin n) k)).image (symToFinsuppEmb n k) ↔
      d.degree = k := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    exact (Sym.equivNatSum (Fin n) k s).2
  · intro hd
    refine ⟨(Sym.equivNatSum (Fin n) k).symm ⟨d, hd⟩, ?_⟩
    change ((Sym.equivNatSum (Fin n) k) ((Sym.equivNatSum (Fin n) k).symm ⟨d, hd⟩)).1 = d
    simp

private noncomputable def homogeneousSubmoduleEquivFinsupp (R : Type*) (n k : ℕ) [CommRing R] :
    MvPolynomial.homogeneousSubmodule (Fin n) R k ≃ₗ[R] (Sym (Fin n) k →₀ R) :=
  (LinearEquiv.mk
    { toFun := fun (p : MvPolynomial.homogeneousSubmodule (Fin n) R k) (s : Sym (Fin n) k) ↦
        p.1.coeff (symToFinsuppEmb n k s)
      map_add' := fun p q ↦ by ext s; simp
      map_smul' := fun r p ↦ by ext s; simp }
    (fun c ↦
      ⟨∑ s : Sym (Fin n) k, c s • MvPolynomial.monomial (symToFinsuppEmb n k s) (1 : R),
        Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _
          ((MvPolynomial.mem_homogeneousSubmodule k _).mpr <|
            MvPolynomial.isHomogeneous_monomial 1 (Sym.equivNatSum (Fin n) k s).2)⟩)
    (fun p ↦ Subtype.ext <| by
      let T : Finset (Fin n →₀ ℕ) :=
        (Finset.univ : Finset (Sym (Fin n) k)).image (symToFinsuppEmb n k)
      change ∑ s : Sym (Fin n) k, p.1.coeff (symToFinsuppEmb n k s) •
        MvPolynomial.monomial (symToFinsuppEmb n k s) (1 : R) = p.1
      rw [← Finset.sum_image (f := fun d ↦ p.1.coeff d • MvPolynomial.monomial d (1 : R))
        (fun s₁ _ s₂ _ h ↦ (symToFinsuppEmb n k).injective h)]
      have hsupp : p.1.support ⊆ T := by
        intro d hd
        rw [mem_image_symToFinsuppEmb_iff, ← weight_one_eq_degree]
        exact p.2 (MvPolynomial.mem_support_iff.mp hd)
      rw [← Finset.sum_subset hsupp (fun d _ hd ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hd, zero_smul])]
      conv_rhs => rw [p.1.as_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      simp [MvPolynomial.smul_monomial])
    (fun c ↦ by
      ext s
      change (∑ s' : Sym (Fin n) k,
        c s' • MvPolynomial.monomial (symToFinsuppEmb n k s') (1 : R)).coeff
          (symToFinsuppEmb n k s) = c s
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single s]
      · simp
      · intro s' _ hs'
        have hne : symToFinsuppEmb n k s' ≠ symToFinsuppEmb n k s :=
          fun h ↦ hs' ((symToFinsuppEmb n k).injective h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]
      · simp)).trans (Finsupp.linearEquivFunOnFinite R R (Sym (Fin n) k)).symm

/-- Explicit monomial `R`-basis of the `k`-homogeneous polynomial submodule
`MvPolynomial.homogeneousSubmodule (Fin n) R k` indexed by `Sym (Fin n) k`. -/
noncomputable def homogeneousMonomialBasis (R : Type*) (n k : ℕ) [CommRing R] :
    Module.Basis (Sym (Fin n) k) R (MvPolynomial.homogeneousSubmodule (Fin n) R k) :=
  Module.Basis.ofRepr (homogeneousSubmoduleEquivFinsupp R n k)

/-- Underlying polynomial of `homogeneousMonomialBasis R n k s` is `monomial s.toFinsupp 1`. -/
@[simp, grind =]
theorem coe_homogeneousMonomialBasis_apply (R : Type*) (n k : ℕ) [CommRing R]
    (s : Sym (Fin n) k) :
    ((homogeneousMonomialBasis R n k s : MvPolynomial.homogeneousSubmodule (Fin n) R k) :
      MvPolynomial (Fin n) R) = MvPolynomial.monomial (Sym.equivNatSum (Fin n) k s).1 1 := by
  change ((homogeneousSubmoduleEquivFinsupp R n k).symm (Finsupp.single s 1)).1 =
    MvPolynomial.monomial (symToFinsuppEmb n k s) 1
  simp [homogeneousSubmoduleEquivFinsupp]

/-- Coordinate of `p` along `s : Sym (Fin n) k` in `homogeneousMonomialBasis`. -/
@[simp, grind =]
theorem homogeneousMonomialBasis_repr_apply (R : Type*) (n k : ℕ) [CommRing R]
    (p : MvPolynomial.homogeneousSubmodule (Fin n) R k) (s : Sym (Fin n) k) :
    (homogeneousMonomialBasis R n k).repr p s = p.1.coeff (Sym.equivNatSum (Fin n) k s).1 := by
  rfl

private lemma tensorProduct_map_subtype_injective {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (𝒜 : ℕ → Submodule R A) [DirectSum.Decomposition 𝒜]
    (ℬ : ℕ → Submodule R B) [DirectSum.Decomposition ℬ] (k m : ℕ) :
    Function.Injective (TensorProduct.map (𝒜 k).subtype (ℬ m).subtype) := by
  have hcomp : TensorProduct.map (𝒜 k).subtype (ℬ m).subtype =
      (𝒜 k).subtype.rTensor B ∘ₗ
        ((TensorProduct.comm R (𝒜 k) B).symm.toLinearMap ∘ₗ
          ((ℬ m).subtype.rTensor (𝒜 k) ∘ₗ
            (TensorProduct.comm R (𝒜 k) (ℬ m)).toLinearMap)) := by
    ext x y
    rfl
  rw [hcomp]
  exact (DirectSum.subtype_rTensor_injective 𝒜 B k).comp
    ((TensorProduct.comm R (𝒜 k) B).symm.injective.comp
      ((DirectSum.subtype_rTensor_injective ℬ (𝒜 k) m).comp
        (TensorProduct.comm R (𝒜 k) (ℬ m)).injective))

/-- Canonical `R`-linear isomorphism between the tensor product of homogeneous components and
`polyMultivectorPiece R n k m`. -/
noncomputable def polyMultivectorPieceEquiv (R : Type*) (n k m : ℕ) [CommRing R] :
    (MvPolynomial.homogeneousSubmodule (Fin n) R k ⊗[R] ⋀[R]^m (Fin n → R)) ≃ₗ[R]
      polyMultivectorPiece R n k m :=
  LinearEquiv.ofInjective
    (TensorProduct.map
      (MvPolynomial.homogeneousSubmodule (Fin n) R k).subtype
      (⋀[R]^m (Fin n → R)).subtype)
    (tensorProduct_map_subtype_injective
      (MvPolynomial.homogeneousSubmodule (Fin n) R) (fun j ↦ ⋀[R]^j (Fin n → R)) k m)

/-- Underlying multivector of `polyMultivectorPieceEquiv` on a pure tensor `f ⊗ₜ U`. -/
@[simp, grind =]
theorem coe_polyMultivectorPieceEquiv_tmul (R : Type*) (n k m : ℕ) [CommRing R]
    (f : MvPolynomial.homogeneousSubmodule (Fin n) R k)
    (U : ⋀[R]^m (Fin n → R)) :
    ((polyMultivectorPieceEquiv R n k m (f ⊗ₜ[R] U) : polyMultivectorPiece R n k m) :
      PolyMultivector R n) =
      (f : MvPolynomial (Fin n) R) ⊗ₜ[R] (U : ExteriorAlgebra R (Fin n → R)) := by
  rfl

/-- Canonical `R`-linear isomorphism between the tensor product of homogeneous components and
`polyDiffFormPiece R n m k`. -/
noncomputable def polyDiffFormPieceEquiv (R : Type*) (n m k : ℕ) [CommRing R] :
    (MvPolynomial.homogeneousSubmodule (Fin n) R k ⊗[R]
      ⋀[R]^m (Module.Dual R (Fin n → R))) ≃ₗ[R] polyDiffFormPiece R n m k :=
  LinearEquiv.ofInjective
    (TensorProduct.map
      (MvPolynomial.homogeneousSubmodule (Fin n) R k).subtype
      (⋀[R]^m (Module.Dual R (Fin n → R))).subtype)
    (tensorProduct_map_subtype_injective
      (MvPolynomial.homogeneousSubmodule (Fin n) R)
      (fun j ↦ ⋀[R]^j (Module.Dual R (Fin n → R))) k m)

/-- Underlying differential form of `polyDiffFormPieceEquiv` on a pure tensor `f ⊗ₜ Ω`. -/
@[simp, grind =]
theorem coe_polyDiffFormPieceEquiv_tmul (R : Type*) (n m k : ℕ) [CommRing R]
    (f : MvPolynomial.homogeneousSubmodule (Fin n) R k)
    (Ω : ⋀[R]^m (Module.Dual R (Fin n → R))) :
    ((polyDiffFormPieceEquiv R n m k (f ⊗ₜ[R] Ω) : polyDiffFormPiece R n m k) :
      PolyDiffForm R n) =
      (f : MvPolynomial (Fin n) R) ⊗ₜ[R] (Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))) := by
  rfl

/-- Explicit `R`-basis of `polyMultivectorPiece R n k m` (`C^m_k(R^n)`) indexed by
`Sym (Fin n) k × Set.powersetCard (Fin n) m`. -/
noncomputable def polyMultivectorPieceBasis (R : Type*) (n k m : ℕ) [CommRing R] :
    Module.Basis (Sym (Fin n) k × Set.powersetCard (Fin n) m) R (polyMultivectorPiece R n k m) :=
  ((homogeneousMonomialBasis R n k).tensorProduct
    ((Pi.basisFun R (Fin n)).exteriorPower m)).map (polyMultivectorPieceEquiv R n k m)

/-- Value in `PolyMultivector R n` of `polyMultivectorPieceBasis R n k m (s, I)`. -/
@[simp, grind =]
theorem coe_polyMultivectorPieceBasis_apply (R : Type*) (n k m : ℕ) [CommRing R]
    (s : Sym (Fin n) k) (I : Set.powersetCard (Fin n) m) :
    ((polyMultivectorPieceBasis R n k m (s, I) : polyMultivectorPiece R n k m) :
      PolyMultivector R n) =
      MvPolynomial.monomial (Sym.equivNatSum (Fin n) k s).1 1 ⊗ₜ[R]
        (Pi.basisFun R (Fin n)).ExteriorAlgebra I.1 := by
  simp [polyMultivectorPieceBasis, ExteriorAlgebra.basis_eq_coe_basis]

/-- Coordinate of `polyMultivectorPieceEquiv R n k m (f ⊗ₜ U)` in `polyMultivectorPieceBasis`. -/
@[simp, grind =]
theorem polyMultivectorPieceBasis_repr_tmul (R : Type*) (n k m : ℕ) [CommRing R]
    (f : MvPolynomial.homogeneousSubmodule (Fin n) R k)
    (U : ⋀[R]^m (Fin n → R)) (s : Sym (Fin n) k) (I : Set.powersetCard (Fin n) m) :
    (polyMultivectorPieceBasis R n k m).repr (polyMultivectorPieceEquiv R n k m (f ⊗ₜ[R] U))
      (s, I) =
      ((Pi.basisFun R (Fin n)).exteriorPower m).repr U I *
        f.1.coeff (Sym.equivNatSum (Fin n) k s).1 := by
  simp [polyMultivectorPieceBasis, smul_eq_mul]

/-- Explicit `R`-basis of `polyDiffFormPiece R n m k` (`ℭ^m_k(R^n)`) indexed by
`Sym (Fin n) k × Set.powersetCard (Fin n) m`. -/
noncomputable def polyDiffFormPieceBasis (R : Type*) (n m k : ℕ) [CommRing R] :
    Module.Basis (Sym (Fin n) k × Set.powersetCard (Fin n) m) R (polyDiffFormPiece R n m k) :=
  ((homogeneousMonomialBasis R n k).tensorProduct
    ((Pi.basisFun R (Fin n)).dualBasis.exteriorPower m)).map (polyDiffFormPieceEquiv R n m k)

/-- Value in `PolyDiffForm R n` of `polyDiffFormPieceBasis R n m k (s, I)`. -/
@[simp, grind =]
theorem coe_polyDiffFormPieceBasis_apply (R : Type*) (n m k : ℕ) [CommRing R]
    (s : Sym (Fin n) k) (I : Set.powersetCard (Fin n) m) :
    ((polyDiffFormPieceBasis R n m k (s, I) : polyDiffFormPiece R n m k) :
      PolyDiffForm R n) =
      MvPolynomial.monomial (Sym.equivNatSum (Fin n) k s).1 1 ⊗ₜ[R]
        (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra I.1 := by
  simp [polyDiffFormPieceBasis, ExteriorAlgebra.basis_eq_coe_basis]

/-- Coordinate of `polyDiffFormPieceEquiv R n m k (f ⊗ₜ Ω)` in `polyDiffFormPieceBasis`. -/
@[simp, grind =]
theorem polyDiffFormPieceBasis_repr_tmul (R : Type*) (n m k : ℕ) [CommRing R]
    (f : MvPolynomial.homogeneousSubmodule (Fin n) R k)
    (Ω : ⋀[R]^m (Module.Dual R (Fin n → R)))
    (s : Sym (Fin n) k) (I : Set.powersetCard (Fin n) m) :
    (polyDiffFormPieceBasis R n m k).repr (polyDiffFormPieceEquiv R n m k (f ⊗ₜ[R] Ω))
      (s, I) =
      ((Pi.basisFun R (Fin n)).dualBasis.exteriorPower m).repr Ω I *
        f.1.coeff (Sym.equivNatSum (Fin n) k s).1 := by
  simp [polyDiffFormPieceBasis, smul_eq_mul]

/-- Dimension of the space of `k`-homogeneous polynomials in `n > 0` variables over a field `K`:
`finrank K (homogeneousSubmodule (Fin n) K k) = (n - 1 + k).choose (n - 1)`. -/
theorem finrank_homogeneousSubmodule (K : Type*) (n k : ℕ) [Field K] (hn : 0 < n) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K k) =
      (n - 1 + k).choose (n - 1) := by
  rw [Module.finrank_eq_card_basis (homogeneousMonomialBasis K n k), Sym.card_sym_eq_choose,
    Fintype.card_fin]
  have hn1 : n + k - 1 = k + (n - 1) := by omega
  rw [hn1, Nat.choose_symm_add, add_comm]

/-- Dimension formula for polynomial multivector fields (`C^m_k(K^n)`, `0 < n`):
`dim_K C^m_k = n.choose m * (n - 1 + k).choose (n - 1)`. -/
theorem finrank_polyMultivectorPiece (K : Type*) (n k m : ℕ) [Field K] (hn : 0 < n) :
    Module.finrank K (polyMultivectorPiece K n k m) =
      n.choose m * (n - 1 + k).choose (n - 1) := by
  rw [← (polyMultivectorPieceEquiv K n k m).finrank_eq, Module.finrank_tensorProduct,
    finrank_homogeneousSubmodule K n k hn, _root_.exteriorPower.finrank_eq, Module.finrank_fin_fun,
    mul_comm]

/-- Dimension formula for polynomial differential forms (`ℭ^m_k(K^n)`, `0 < n`):
`dim_K ℭ^m_k = n.choose m * (n - 1 + k).choose (n - 1)`. -/
theorem finrank_polyDiffFormPiece (K : Type*) (n m k : ℕ) [Field K] (hn : 0 < n) :
    Module.finrank K (polyDiffFormPiece K n m k) =
      n.choose m * (n - 1 + k).choose (n - 1) := by
  have hdual : Module.finrank K (Module.Dual K (Fin n → K)) = n := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun K (Fin n)).dualBasis, Fintype.card_fin]
  rw [← (polyDiffFormPieceEquiv K n m k).finrank_eq, Module.finrank_tensorProduct,
    finrank_homogeneousSubmodule K n k hn, _root_.exteriorPower.finrank_eq, hdual, mul_comm]

/-- `C^m_k(R^n) = {0}` whenever `n < m` (`m > n`). -/
theorem polyMultivectorPiece_eq_bot_of_gt (R : Type*) (n k : ℕ) {m : ℕ} [CommRing R]
    (hm : n < m) : polyMultivectorPiece R n k m = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  suffices h0 : (⟨x, hx⟩ : polyMultivectorPiece R n k m) = 0 from congrArg Subtype.val h0
  rw [← (polyMultivectorPieceBasis R n k m).repr.map_eq_zero_iff]
  ext ⟨_, I⟩
  have hcard := Finset.card_le_univ I.1
  rw [Fintype.card_fin, I.2] at hcard
  omega

/-- `ℭ^m_k(R^n) = {0}` whenever `n < m` (`m > n`). -/
theorem polyDiffFormPiece_eq_bot_of_gt (R : Type*) (n : ℕ) {m : ℕ} (k : ℕ) [CommRing R]
    (hm : n < m) : polyDiffFormPiece R n m k = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  suffices h0 : (⟨x, hx⟩ : polyDiffFormPiece R n m k) = 0 from congrArg Subtype.val h0
  rw [← (polyDiffFormPieceBasis R n m k).repr.map_eq_zero_iff]
  ext ⟨_, I⟩
  have hcard := Finset.card_le_univ I.1
  rw [Fintype.card_fin, I.2] at hcard
  omega

/-- Integer-indexed `C^m_k(R^n) = {0}` whenever `(n : ℤ) < m`. -/
theorem polyMultivectorPieceInt_eq_bot_of_gt (R : Type*) (n : ℕ) (k : ℤ) {m : ℤ} [CommRing R]
    (hm : (n : ℤ) < m) : polyMultivectorPieceInt R n k m = ⊥ := by
  by_cases hk : 0 ≤ k
  · rw [polyMultivectorPieceInt_of_nonneg R n hk (by omega)]
    exact polyMultivectorPiece_eq_bot_of_gt R n k.toNat (by omega)
  · exact polyMultivectorPieceInt_eq_bot_of_neg_left R n m (not_le.mp hk)

/-- Integer-indexed `ℭ^m_k(R^n) = {0}` whenever `(n : ℤ) < m`. -/
theorem polyDiffFormPieceInt_eq_bot_of_gt (R : Type*) (n : ℕ) {m : ℤ} (k : ℤ) [CommRing R]
    (hm : (n : ℤ) < m) : polyDiffFormPieceInt R n m k = ⊥ := by
  by_cases hk : 0 ≤ k
  · rw [polyDiffFormPieceInt_of_nonneg R n (by omega) hk]
    exact polyDiffFormPiece_eq_bot_of_gt R n k.toNat (by omega)
  · exact polyDiffFormPieceInt_eq_bot_of_neg_right R n m (not_le.mp hk)

/-! ### 3. Polynomial exterior derivative, total-degree invariance, and Euler homotopy -/

/-- Polynomial exterior derivative `d : PolyDiffForm R n →ₗ[R] PolyDiffForm R n` sending
`P ⊗ₜ Ω` to `∑ i : Fin n, pderiv i P ⊗ₜ (zᵢ ∧ Ω)`. -/
noncomputable def polyExtDeriv (R : Type*) (n : ℕ) [CommRing R] :
    PolyDiffForm R n →ₗ[R] PolyDiffForm R n :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂ R
      (fun (P : MvPolynomial (Fin n) R)
          (Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))) ↦
        ∑ i : Fin n, MvPolynomial.pderiv i P ⊗ₜ[R]
          (ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis i) * Ω))
      (fun P₁ P₂ Ω ↦ by
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
      (fun r P Ω ↦ by
        simp only [Derivation.map_smul, TensorProduct.smul_tmul', Finset.smul_sum])
      (fun P Ω₁ Ω₂ ↦ by
        simp only [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
      (fun r P Ω ↦ by
        simp only [mul_smul_comm, TensorProduct.tmul_smul, Finset.smul_sum]))

/-- Definitional characterization of `polyExtDeriv`. -/
theorem polyExtDeriv_def (R : Type*) (n : ℕ) [CommRing R] :
    polyExtDeriv R n =
      TensorProduct.AlgebraTensorModule.lift
        (LinearMap.mk₂ R
          (fun (P : MvPolynomial (Fin n) R)
              (Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))) ↦
            ∑ i : Fin n, MvPolynomial.pderiv i P ⊗ₜ[R]
              (ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis i) * Ω))
          (fun P₁ P₂ Ω ↦ by
            simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
          (fun r P Ω ↦ by
            simp only [Derivation.map_smul, TensorProduct.smul_tmul', Finset.smul_sum])
          (fun P Ω₁ Ω₂ ↦ by
            simp only [mul_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
          (fun r P Ω ↦ by
            simp only [mul_smul_comm, TensorProduct.tmul_smul, Finset.smul_sum])) := by
  rfl

/-- Evaluation of `polyExtDeriv R n` on a pure tensor `P ⊗ₜ Ω`. -/
@[simp, grind =]
theorem polyExtDeriv_tmul (R : Type*) (n : ℕ) [CommRing R] (P : MvPolynomial (Fin n) R)
    (Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))) :
    polyExtDeriv R n (P ⊗ₜ[R] Ω) =
      ∑ i : Fin n, MvPolynomial.pderiv i P ⊗ₜ[R]
        (ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis i) * Ω) := by
  rfl

/-- Coordinate partial differentiation lowers polynomial homogeneity degree from `k + 1` to `k`. -/
theorem pderiv_isHomogeneous {R : Type*} {n k : ℕ} [CommRing R] (i : Fin n)
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous (k + 1)) :
    (MvPolynomial.pderiv i f).IsHomogeneous k := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp [MvPolynomial.isHomogeneous_zero]
  | add p q _ _ hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial d r hr =>
    rw [MvPolynomial.pderiv_monomial]
    by_cases hdi : d i = 0
    · simp [hdi, MvPolynomial.isHomogeneous_zero]
    · apply MvPolynomial.isHomogeneous_monomial
      rw [← weight_one_eq_degree]
      have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hdi)
      have hadd := congrArg (Finsupp.weight (1 : Fin n → ℕ)) (tsub_add_cancel_of_le hle)
      rw [map_add, hr] at hadd
      have hs : (Finsupp.weight (1 : Fin n → ℕ)) (Finsupp.single i 1) = 1 := by
        simp [Finsupp.weight_apply]
      omega

/-- Coordinate partial differentiation annihilates `0`-homogeneous polynomials. -/
theorem pderiv_isHomogeneous_zero {R : Type*} {n : ℕ} [CommRing R] (i : Fin n)
    {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous 0) :
    MvPolynomial.pderiv i f = 0 := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, hp, hq, add_zero]
  | monomial d r hr =>
    have hsum : ∑ j : Fin n, d j = 0 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hr
    have hd : d = 0 := by
      ext j
      exact Finset.sum_eq_zero_iff.mp hsum j (Finset.mem_univ j)
    subst hd
    simp

/-- `polyExtDeriv R n` maps `ℭ^m_{k+1}(R^n)` into `ℭ^{m+1}_k(R^n)`. -/
theorem polyExtDeriv_mapsTo (R : Type*) (n m k : ℕ) [CommRing R]
    {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormPiece R n m (k + 1)) :
    polyExtDeriv R n ω ∈ polyDiffFormPiece R n (m + 1) k := by
  rcases hω with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul f Ω =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, polyExtDeriv_tmul]
    refine Submodule.sum_mem _ fun i _ ↦ tmul_mem_polyDiffFormPiece (pderiv_isHomogeneous i f.2) ?_
    have h1 := TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (R := R)
      ((Pi.basisFun R (Fin n)).dualBasis i)
    have hm := SetLike.mul_mem_graded h1 Ω.2
    rwa [add_comm 1 m] at hm
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ h₁ h₂

/-- `polyExtDeriv R n` vanishes on `0`-homogeneous forms `ℭ^m_0(R^n)`. -/
theorem polyExtDeriv_zero_deg (R : Type*) (n m : ℕ) [CommRing R]
    {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormPiece R n m 0) :
    polyExtDeriv R n ω = 0 := by
  rcases hω with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul f Ω =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, polyExtDeriv_tmul,
      pderiv_isHomogeneous_zero _ f.2, TensorProduct.zero_tmul, Finset.sum_const_zero]
  | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]

/-- Unified integer-indexed bi-degree shift `d(ℭ^m_k) ⊂ ℭ^{m+1}_{k-1}` for all `m, k : ℤ`. -/
theorem polyExtDeriv_mapsTo_int (R : Type*) (n : ℕ) (m k : ℤ) [CommRing R]
    {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormPieceInt R n m k) :
    polyExtDeriv R n ω ∈ polyDiffFormPieceInt R n (m + 1) (k - 1) := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_left R n k hm, Submodule.mem_bot] at hω
    simp [hω]
  rcases lt_or_ge k 0 with hk | hk
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_right R n m hk, Submodule.mem_bot] at hω
    simp [hω]
  lift m to ℕ using hm
  lift k to ℕ using hk
  rw [polyDiffFormPieceInt_natCast] at hω
  rcases k with _ | k
  · rw [polyExtDeriv_zero_deg R n m hω]
    exact zero_mem _
  · have hdeg : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hdeg, ← Nat.cast_add_one, polyDiffFormPieceInt_natCast]
    exact polyExtDeriv_mapsTo R n m k hω

/-- Square-zero identity `d ∘ₗ d = 0` on `PolyDiffForm R n`. -/
@[simp, grind =]
theorem polyExtDeriv_comp_self (R : Type*) (n : ℕ) [CommRing R] :
    polyExtDeriv R n ∘ₗ polyExtDeriv R n = 0 := by
  refine LinearMap.ext fun ω ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  induction ω using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul P Ω =>
    simp only [polyExtDeriv_tmul, map_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    let g : Fin n → Fin n → PolyDiffForm R n := fun j i ↦
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) ⊗ₜ[R]
        ((ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis j) *
          ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis i)) * Ω)
    change ∑ j : Fin n, ∑ i : Fin n, g j i = 0
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_involution (fun p _ ↦ p.swap) (fun ⟨j, i⟩ _ ↦ ?_)
      (fun ⟨j, i⟩ _ h hp ↦ h ?_) (fun p _ ↦ Finset.mem_univ _) (fun p _ ↦ p.swap_swap)
    · simp only [Prod.swap_prod_mk, g, MvPolynomial.pderiv_comm j i P]
      have hswap : ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis i) *
          ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis j) =
          -(ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis j) *
            ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis i)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [hswap, neg_mul, TensorProduct.tmul_neg, add_neg_cancel]
    · obtain rfl : i = j := congrArg Prod.fst hp
      simp [g]

/-- Pointwise square-zero identity `d(d(ω)) = 0`. -/
@[simp, grind =]
theorem polyExtDeriv_apply_polyExtDeriv (R : Type*) (n : ℕ) [CommRing R] (ω : PolyDiffForm R n) :
    polyExtDeriv R n (polyExtDeriv R n ω) = 0 :=
  LinearMap.congr_fun (polyExtDeriv_comp_self R n) ω

/-- Total-degree slice `⨁_{m + k = N} ℭ^m_k(R^n)` with invariant sum `m + k = N`. -/
noncomputable def polyDiffFormTotalSlice (R : Type*) (n : ℕ) (N : ℤ) [CommRing R] :
    Submodule R (PolyDiffForm R n) :=
  ⨆ m : ℕ, polyDiffFormPieceInt R n m (N - m)

/-- Definitional characterization of `polyDiffFormTotalSlice`. -/
theorem polyDiffFormTotalSlice_def (R : Type*) (n : ℕ) (N : ℤ) [CommRing R] :
    polyDiffFormTotalSlice R n N = ⨆ m : ℕ, polyDiffFormPieceInt R n m (N - m) := by
  rfl

/-- Every piece `ℭ^m_k(R^n)` with `m + k = N` lies in `polyDiffFormTotalSlice R n N`. -/
theorem polyDiffFormPieceInt_le_totalSlice (R : Type*) (n : ℕ) {m k N : ℤ} [CommRing R]
    (hN : m + k = N) :
    polyDiffFormPieceInt R n m k ≤ polyDiffFormTotalSlice R n N := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_left R n k hm]
    exact bot_le
  · lift m to ℕ using hm
    have hk : k = N - m := by omega
    rw [hk, polyDiffFormTotalSlice_def]
    exact le_iSup (fun m : ℕ ↦ polyDiffFormPieceInt R n m (N - m)) m

/-- Index-sum invariance of `polyExtDeriv`: `d` maps `ℭ^m_k` with `m + k = N` into `ℭ^{m+1}_{k-1}`
with `(m + 1) + (k - 1) = N`. -/
theorem polyExtDeriv_mapsTo_int_sum_eq (R : Type*) (n : ℕ) {m k N : ℤ} [CommRing R]
    (hN : m + k = N) {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormPieceInt R n m k) :
    polyExtDeriv R n ω ∈ polyDiffFormPieceInt R n (m + 1) (k - 1) ∧ (m + 1) + (k - 1) = N :=
  ⟨polyExtDeriv_mapsTo_int R n m k hω, by omega⟩

/-- Total-degree invariance of `polyExtDeriv`: `d` preserves `polyDiffFormTotalSlice R n N` for
every `N : ℤ`. -/
theorem polyExtDeriv_mem_totalSlice (R : Type*) (n : ℕ) (N : ℤ) [CommRing R]
    {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormTotalSlice R n N) :
    polyExtDeriv R n ω ∈ polyDiffFormTotalSlice R n N := by
  have hmap : Submodule.map (polyExtDeriv R n) (polyDiffFormTotalSlice R n N) ≤
      polyDiffFormTotalSlice R n N := by
    rw [polyDiffFormTotalSlice_def, Submodule.map_iSup]
    refine iSup_le fun m ↦ ?_
    rintro _ ⟨η, hη, rfl⟩
    exact polyDiffFormPieceInt_le_totalSlice R n (by omega)
      (polyExtDeriv_mapsTo_int R n m (N - m) hη)
  exact hmap (Submodule.mem_map_of_mem hω)

/-- Euler–Koszul contracting homotopy `K : PolyDiffForm R n →ₗ[R] PolyDiffForm R n` sending
`P ⊗ₜ Ω` to `∑ i : Fin n, (X i * P) ⊗ₜ (ι (eᵢ) ⌟ Ω)`. -/
noncomputable def polyEulerHomotopy (R : Type*) (n : ℕ) [CommRing R] :
    PolyDiffForm R n →ₗ[R] PolyDiffForm R n :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂ R
      (fun (P : MvPolynomial (Fin n) R)
          (Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))) ↦
        ∑ i : Fin n, (MvPolynomial.X i * P) ⊗ₜ[R]
          ExteriorAlgebra.interiorContract R (Fin n → R)
            (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) Ω)
      (fun P₁ P₂ Ω ↦ by
        simp only [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
      (fun r P Ω ↦ by
        simp only [mul_smul_comm, TensorProduct.smul_tmul', Finset.smul_sum])
      (fun P Ω₁ Ω₂ ↦ by
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
      (fun r P Ω ↦ by
        simp only [map_smul, TensorProduct.tmul_smul, Finset.smul_sum]))

/-- Definitional characterization of `polyEulerHomotopy`. -/
theorem polyEulerHomotopy_def (R : Type*) (n : ℕ) [CommRing R] :
    polyEulerHomotopy R n =
      TensorProduct.AlgebraTensorModule.lift
        (LinearMap.mk₂ R
          (fun (P : MvPolynomial (Fin n) R)
              (Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))) ↦
            ∑ i : Fin n, (MvPolynomial.X i * P) ⊗ₜ[R]
              ExteriorAlgebra.interiorContract R (Fin n → R)
                (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) Ω)
          (fun P₁ P₂ Ω ↦ by
            simp only [mul_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
          (fun r P Ω ↦ by
            simp only [mul_smul_comm, TensorProduct.smul_tmul', Finset.smul_sum])
          (fun P Ω₁ Ω₂ ↦ by
            simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib])
          (fun r P Ω ↦ by
            simp only [map_smul, TensorProduct.tmul_smul, Finset.smul_sum])) := by
  rfl

/-- Evaluation of `polyEulerHomotopy R n` on a pure tensor `P ⊗ₜ Ω`. -/
@[simp, grind =]
theorem polyEulerHomotopy_tmul (R : Type*) (n : ℕ) [CommRing R] (P : MvPolynomial (Fin n) R)
    (Ω : ExteriorAlgebra R (Module.Dual R (Fin n → R))) :
    polyEulerHomotopy R n (P ⊗ₜ[R] Ω) =
      ∑ i : Fin n, (MvPolynomial.X i * P) ⊗ₜ[R]
        ExteriorAlgebra.interiorContract R (Fin n → R)
          (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) Ω := by
  rfl

/-- `polyEulerHomotopy R n` maps `ℭ^{m+1}_k(R^n)` into `ℭ^m_{k+1}(R^n)`. -/
theorem polyEulerHomotopy_mapsTo (R : Type*) (n m k : ℕ) [CommRing R]
    {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormPiece R n (m + 1) k) :
    polyEulerHomotopy R n ω ∈ polyDiffFormPiece R n m (k + 1) := by
  rcases hω with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul f Ω =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, polyEulerHomotopy_tmul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hf : MvPolynomial.X i * f.1 ∈ MvPolynomial.homogeneousSubmodule (Fin n) R (k + 1) := by
      rw [MvPolynomial.mem_homogeneousSubmodule, add_comm k 1]
      exact (MvPolynomial.isHomogeneous_X R i).mul f.2
    have hΩ' : ExteriorAlgebra.interiorContract R (Fin n → R)
        (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) Ω.1 ∈
        ⋀[R]^m (Module.Dual R (Fin n → R)) := by
      simpa using ExteriorAlgebra.interiorContract_mem_exteriorPower (Nat.le_add_left 1 m)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (Pi.basisFun R (Fin n) i)) Ω.2
    exact tmul_mem_polyDiffFormPiece hf hΩ'
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy

/-- `polyEulerHomotopy R n` vanishes on `0`-forms `ℭ^0_k(R^n)`. -/
theorem polyEulerHomotopy_zero_form (R : Type*) (n k : ℕ) [CommRing R]
    {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormPiece R n 0 k) :
    polyEulerHomotopy R n ω = 0 := by
  rcases hω with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul f Ω =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, polyEulerHomotopy_tmul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : ExteriorAlgebra.interiorContract R (Fin n → R)
        (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) Ω.1 = 0 :=
      ExteriorAlgebra.interiorContract_eq_zero_of_lt (by omega)
        (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one (Pi.basisFun R (Fin n) i)) Ω.2
    rw [h0, TensorProduct.tmul_zero]

/-- Unified integer-indexed bi-degree shift `K(ℭ^m_k) ⊂ ℭ^{m-1}_{k+1}` for all `m, k : ℤ`. -/
theorem polyEulerHomotopy_mapsTo_int (R : Type*) (n : ℕ) (m k : ℤ) [CommRing R]
    {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormPieceInt R n m k) :
    polyEulerHomotopy R n ω ∈ polyDiffFormPieceInt R n (m - 1) (k + 1) := by
  rcases lt_or_ge m 0 with hm | hm
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_left R n k hm, Submodule.mem_bot] at hω
    simp [hω]
  rcases lt_or_ge k 0 with hk | hk
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_right R n m hk, Submodule.mem_bot] at hω
    simp [hω]
  lift m to ℕ using hm
  lift k to ℕ using hk
  rw [polyDiffFormPieceInt_natCast] at hω
  rcases m with _ | m
  · rw [polyEulerHomotopy_zero_form R n k hω]
    exact zero_mem _
  · have hdeg : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hdeg, ← Nat.cast_add_one, polyDiffFormPieceInt_natCast]
    exact polyEulerHomotopy_mapsTo R n m k hω

private lemma euler_sum_X_mul_pderiv {R : Type*} {n k : ℕ} [CommRing R]
    {P : MvPolynomial (Fin n) R} (hP : P.IsHomogeneous k) :
    ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.pderiv i P = (k : R) • P := by
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq, smul_add]
  | monomial d r hd =>
    have hterm : ∀ i : Fin n,
        MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial d r) =
          (d i : R) • MvPolynomial.monomial d r := by
      intro i
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
      by_cases hdi : d i = 0
      · simp [hdi]
      · have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hdi)
        rw [add_tsub_cancel_of_le hle, one_mul, mul_comm r, ← smul_eq_mul,
          ← MvPolynomial.smul_monomial]
    simp_rw [hterm, ← Finset.sum_smul]
    have hsum : (∑ i : Fin n, (d i : R)) = (k : R) := by
      rw [← Nat.cast_sum]
      have hdeg : ∑ i : Fin n, d i = k := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd
      rw [hdeg]
    rw [hsum]

private lemma exterior_sum_ι_mul_interiorContract {R : Type*} {n m : ℕ} [CommRing R]
    (Ω : ⋀[R]^m (Module.Dual R (Fin n → R))) :
    (∑ i : Fin n,
      ExteriorAlgebra.ι R ((Pi.basisFun R (Fin n)).dualBasis i) *
        ExteriorAlgebra.interiorContract R (Fin n → R)
          (ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i)) Ω.1) =
      (m : R) • Ω.1 := by
  have hcoord : ∀ i : Fin n,
      Module.Dual.eval R (Fin n → R) (Pi.basisFun R (Fin n) i) =
        (Pi.basisFun R (Fin n)).dualBasis.coord i := by
    intro i
    refine (Pi.basisFun R (Fin n)).dualBasis.ext fun j ↦ ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      Module.Dual.eval_apply, (Pi.basisFun R (Fin n)).dualBasis_apply]
    split_ifs with h <;> simp [h]
  have hmem : Ω ∈
      Submodule.span R (Set.range ((Pi.basisFun R (Fin n)).dualBasis.exteriorPower m)) := by
    rw [((Pi.basisFun R (Fin n)).dualBasis.exteriorPower m).span_eq]
    trivial
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, rfl⟩ := hy
    have hval : (((Pi.basisFun R (Fin n)).dualBasis.exteriorPower m I :
          ⋀[R]^m (Module.Dual R (Fin n → R))) :
        ExteriorAlgebra R (Module.Dual R (Fin n → R))) =
        (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra I.1 :=
      (ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin n)).dualBasis I).symm
    simp_rw [hval, ExteriorAlgebra.interiorContract_ι, hcoord,
      TauCeti.ExteriorAlgebra.ι_mul_contractLeft_coord_basis]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, I.2, ← Nat.cast_smul_eq_nsmul R]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Submodule.coe_add, map_add, mul_add, Finset.sum_add_distrib, smul_add] at hx hy ⊢
    rw [hx, hy]
  | smul r x _ hx =>
    simp only [SetLike.val_smul, map_smul, mul_smul_comm, ← Finset.smul_sum] at hx ⊢
    rw [hx, smul_comm]

/-- Cartan–Euler homotopy identity on `ℭ^m_k(R^n)`:
`d(K(ω)) + K(d(ω)) = (m + k) • ω` for every `ω ∈ polyDiffFormPiece R n m k`. -/
theorem polyExtDeriv_polyEulerHomotopy_add (R : Type*) (n m k : ℕ) [CommRing R]
    {ω : PolyDiffForm R n} (hω : ω ∈ polyDiffFormPiece R n m k) :
    polyExtDeriv R n (polyEulerHomotopy R n ω) + polyEulerHomotopy R n (polyExtDeriv R n ω) =
      ((m + k : ℕ) : R) • ω := by
  let b := Pi.basisFun R (Fin n)
  rcases hω with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add]
    rw [← hx, ← hy]
    abel
  | tmul f Ω =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, polyEulerHomotopy_tmul,
      polyExtDeriv_tmul, map_sum]
    have hpderiv : ∀ j i : Fin n,
        MvPolynomial.pderiv j (MvPolynomial.X i * f.1) =
          (if i = j then (1 : MvPolynomial (Fin n) R) else 0) * f.1 +
            MvPolynomial.X i * MvPolynomial.pderiv j f.1 := by
      intro j i
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]
      simp [smul_eq_mul, add_comm]
    simp_rw [hpderiv, TensorProduct.add_tmul, Finset.sum_add_distrib]
    rw [add_assoc]
    have hfirst :
        (∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then (1 : MvPolynomial (Fin n) R) else 0) * f.1) ⊗ₜ[R]
            (ExteriorAlgebra.ι R (b.dualBasis j) *
              ExteriorAlgebra.interiorContract R (Fin n → R)
                (ExteriorAlgebra.ι R (b i)) Ω.1)) =
          (m : R) • (f.1 ⊗ₜ[R] Ω.1) := by
      have hdiag : ∀ i : Fin n,
          (∑ j : Fin n,
            ((if i = j then (1 : MvPolynomial (Fin n) R) else 0) * f.1) ⊗ₜ[R]
              (ExteriorAlgebra.ι R (b.dualBasis j) *
                ExteriorAlgebra.interiorContract R (Fin n → R)
                  (ExteriorAlgebra.ι R (b i)) Ω.1)) =
            f.1 ⊗ₜ[R]
              (ExteriorAlgebra.ι R (b.dualBasis i) *
                ExteriorAlgebra.interiorContract R (Fin n → R)
                  (ExteriorAlgebra.ι R (b i)) Ω.1) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, one_mul]
        · intro j _ hji
          simp [hji.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      simp_rw [hdiag]
      rw [← TensorProduct.tmul_sum, exterior_sum_ι_mul_interiorContract Ω,
        TensorProduct.tmul_smul]
    have hsecond :
        (∑ i : Fin n, ∑ j : Fin n,
          (MvPolynomial.X i * MvPolynomial.pderiv j f.1) ⊗ₜ[R]
            (ExteriorAlgebra.ι R (b.dualBasis j) *
              ExteriorAlgebra.interiorContract R (Fin n → R)
                (ExteriorAlgebra.ι R (b i)) Ω.1)) +
        (∑ j : Fin n, ∑ i : Fin n,
          (MvPolynomial.X i * MvPolynomial.pderiv j f.1) ⊗ₜ[R]
            ExteriorAlgebra.interiorContract R (Fin n → R)
              (ExteriorAlgebra.ι R (b i))
              (ExteriorAlgebra.ι R (b.dualBasis j) * Ω.1)) =
          (k : R) • (f.1 ⊗ₜ[R] Ω.1) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i ↦
        (MvPolynomial.X i * MvPolynomial.pderiv j f.1) ⊗ₜ[R]
          ExteriorAlgebra.interiorContract R (Fin n → R)
            (ExteriorAlgebra.ι R (b i))
            (ExteriorAlgebra.ι R (b.dualBasis j) * Ω.1)),
        ← Finset.sum_add_distrib]
      have hinner : ∀ i : Fin n,
          (∑ j : Fin n,
            (MvPolynomial.X i * MvPolynomial.pderiv j f.1) ⊗ₜ[R]
              (ExteriorAlgebra.ι R (b.dualBasis j) *
                ExteriorAlgebra.interiorContract R (Fin n → R)
                  (ExteriorAlgebra.ι R (b i)) Ω.1)) +
          (∑ j : Fin n,
            (MvPolynomial.X i * MvPolynomial.pderiv j f.1) ⊗ₜ[R]
              ExteriorAlgebra.interiorContract R (Fin n → R)
                (ExteriorAlgebra.ι R (b i))
                (ExteriorAlgebra.ι R (b.dualBasis j) * Ω.1)) =
            (MvPolynomial.X i * MvPolynomial.pderiv i f.1) ⊗ₜ[R] Ω.1 := by
        intro i
        rw [← Finset.sum_add_distrib]
        have hanticomm : ∀ j : Fin n,
            ExteriorAlgebra.ι R (b.dualBasis j) *
              ExteriorAlgebra.interiorContract R (Fin n → R)
                (ExteriorAlgebra.ι R (b i)) Ω.1 +
            ExteriorAlgebra.interiorContract R (Fin n → R)
              (ExteriorAlgebra.ι R (b i))
              (ExteriorAlgebra.ι R (b.dualBasis j) * Ω.1) =
              if j = i then Ω.1 else 0 := by
          intro j
          rw [ExteriorAlgebra.interiorContract_ι, ExteriorAlgebra.interiorContract_ι,
            CliffordAlgebra.contractLeft_ι_mul, add_sub_cancel, Module.Dual.eval_apply,
            b.dualBasis_apply]
          split_ifs with h <;> simp [h]
        simp_rw [← TensorProduct.tmul_add, hanticomm]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [hji]
        · simp
      simp_rw [hinner, ← TensorProduct.sum_tmul, euler_sum_X_mul_pderiv f.2,
        TensorProduct.smul_tmul']
    rw [hfirst, hsecond, Nat.cast_add, add_smul]

/-- Polynomial Poincaré lemma in positive total degree `0 < m + k` over a characteristic-zero
field `K`: every `d`-closed form `ω ∈ ℭ^m_k(K^n)` is `d` of `((m + k : K)⁻¹ • K(ω))` in
`ℭ^{m-1}_{k+1}(K^n)`. -/
theorem eq_polyExtDeriv_of_polyExtDeriv_eq_zero (K : Type*) (n m k : ℕ) [Field K] [CharZero K]
    (hmk : 0 < m + k) {ω : PolyDiffForm K n} (hω : ω ∈ polyDiffFormPiece K n m k)
    (hdω : polyExtDeriv K n ω = 0) :
    ((m + k : ℕ) : K)⁻¹ • polyEulerHomotopy K n ω ∈
        polyDiffFormPieceInt K n ((m : ℤ) - 1) (k + 1) ∧
      polyExtDeriv K n (((m + k : ℕ) : K)⁻¹ • polyEulerHomotopy K n ω) = ω := by
  refine ⟨Submodule.smul_mem _ _ ?_, ?_⟩
  · simpa using polyEulerHomotopy_mapsTo_int K n m k
      (by rwa [polyDiffFormPieceInt_natCast])
  · have hcartan := polyExtDeriv_polyEulerHomotopy_add K n m k hω
    rw [hdω, map_zero, add_zero] at hcartan
    have hne : ((m + k : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmk)
    rw [map_smul, hcartan, smul_smul, inv_mul_cancel₀ hne, one_smul]

end Papers.arxiv_2306_17409
