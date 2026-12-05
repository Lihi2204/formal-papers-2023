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
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_17409.CoboundaryCohomology
public import Papers.arxiv_2306_17409.PolynomialMultivector
public import Papers.arxiv_2306_17409.PolynomialSchouten

import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Volume-Form Duality of Homogeneous Polynomial Poisson Complexes and Four-Dimensional Examples

This module formalizes the volume-form duality construction (Definition 4.1), the induced dual
chain complex on homogeneous polynomial differential forms, and the 6-parameter and 1-parameter
2-homogeneous Poisson bivector families on `ℝ⁴` (up to Remark 4.4) of Section 4.1 of Kentaro
Mikami, Tadayoshi Mizutani, and Hajime Sato,
*Poisson-like cohomologies associated with some Lie superalgebras* (`arXiv:2306.17409v1`), under
standard Lean axioms:

1. **Standard volume form and bi-graded volume isomorphism**: defines `polyVolForm R n`
   (`z₁ ∧ ⋯ ∧ zₙ`), extends interior contraction against `polyVolForm R n` polynomial-linearly to
   `polyVolEquiv R n : PolyMultivector R n ≃ₗ[R] PolyDiffForm R n`, and restricts to the bi-graded
   linear equivalence `polyVolPieceEquiv R n k m hm : C^m_k(R^n) ≃ₗ[R] ℭ^{n-m}_k(R^n)` for
   `m ≤ n`.
2. **Dual coboundary operator `δ_π`, dual chain complex, and cohomology isomorphism**: defines
   `polyDualOp R n π` making the square `δ_π ∘ vol = vol ∘ d_π` commute, proves the bi-degree
   chain shift `ℭ^{n-m}_k → ℭ^{n-(m+1)}_{k+1}` and terminal vanishing `ℭ^0_{k+n} → 0` for
   `π ∈ C^2_2(R^n)`, establishes `δ_π ∘ₗ δ_π = 0` when `[π, π]_S = 0`, and constructs the
   generalized Poisson cohomology isomorphism between `d_π` and `δ_π`.
3. **2-homogeneous Poisson bivectors on `ℝ⁴`**: proves `finrank ℝ C^2_2(ℝ⁴) = 60`, defines the
   6-parameter family `sixParamPolyPoisson` and proves `[π, π]_S = 0` for `C₄ ≠ 0`, specializes to
   `targetPolyPoisson C₇`, and proves both identities of Remark 4.4
   (`[π, π]_S = 0` and `π ∧ π = -2 (x₁ + C₇ x₂) x₄³ y₁ ∧ y₂ ∧ y₃ ∧ y₄`) for all `C₇ : ℝ`.

## Main declarations

- `Papers.arxiv_2306_17409.polyVolForm`, `Papers.arxiv_2306_17409.polyVolEquiv`,
  `Papers.arxiv_2306_17409.polyVolPieceEquiv`, `Papers.arxiv_2306_17409.polyDualOp`,
  `Papers.arxiv_2306_17409.polyDualOp_polyVolEquiv`,
  `Papers.arxiv_2306_17409.polyDualOp_chain_complex`,
  `Papers.arxiv_2306_17409.polyDualOp_comp_self`.
- `Papers.arxiv_2306_17409.polyMultivectorDiffComplex`,
  `Papers.arxiv_2306_17409.polyDiffFormTotalComplex`,
  `Papers.arxiv_2306_17409.polyVolCohomologyEquiv`,
  `Papers.arxiv_2306_17409.polyVolCohomologyPieceEquiv`,
  `Papers.arxiv_2306_17409.polyPoissonPieceMap`,
  `Papers.arxiv_2306_17409.polyDualPieceMap`,
  `Papers.arxiv_2306_17409.polyDualChainPieceMap`,
  `Papers.arxiv_2306_17409.polyExtDerivPieceMap`.
- `Papers.arxiv_2306_17409.finrank_polyMultivectorPiece_four_two_two`,
  `Papers.arxiv_2306_17409.sixParamPolyPoisson`,
  `Papers.arxiv_2306_17409.sixParamPolyPoisson_mem`,
  `Papers.arxiv_2306_17409.sixParamPolyPoisson_schouten_self`,
  `Papers.arxiv_2306_17409.targetPolyPoisson`,
  `Papers.arxiv_2306_17409.targetPolyPoisson_schouten_self`,
  `Papers.arxiv_2306_17409.targetPolyPoisson_mul_self`.

## Source correspondence

* `Poisson-like-va.tex` (`arXiv:2306.17409v1`):
  - Section 4.1 Definition (`lines 2277–2302`): `polyVolForm`, `polyVolEquiv`,
    `polyVolPieceEquiv`, `polyDualOp`, `polyDualOp_polyVolEquiv`, `polyDualOp_mapsTo`,
    `polyDualOp_chain_complex`, `polyDualOp_comp_self`, `polyVolCohomologyEquiv`,
    `polyVolCohomologyPieceEquiv`.
  - Section 4.1 60-parameter space and 6-parameter solution (`lines 2309–2369`):
    `finrank_polyMultivectorPiece_four_two_two`, `sixParamPolyPoisson`,
    `sixParamPolyPoisson_mem`, `sixParamPolyPoisson_schouten_self`.
  - Section 4.1 Equation  and Remark (`lines 2371–2385`):
    `targetPolyPoisson`, `targetPolyPoisson_eq_sixParamPolyPoisson`,
    `targetPolyPoisson_schouten_self`, `targetPolyPoisson_mul_self`,
    `targetPolyPoisson_schouten_and_mul_self`.

## Formalization Notes

None.
-/

public section

open scoped DirectSum TensorProduct ExteriorAlgebra

namespace Papers.arxiv_2306_17409

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Standard volume form and bi-graded volume isomorphism -/

/-- Standard coordinate volume `n`-form `Vol = z₁ ∧ ⋯ ∧ zₙ` on `R^n`. -/
noncomputable def polyVolForm (R : Type*) (n : ℕ) [CommRing R] :
    ExteriorAlgebra R (Module.Dual R (Fin n → R)) :=
  (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra Finset.univ

/-- Definitional characterization of `polyVolForm`. -/
theorem polyVolForm_def (R : Type*) (n : ℕ) [CommRing R] :
    polyVolForm R n = (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra Finset.univ := by
  rfl

/-- `polyVolForm R n` lies in the top exterior power `⋀[R]^n (Module.Dual R (Fin n → R))`. -/
theorem polyVolForm_mem_exteriorPower (R : Type*) (n : ℕ) [CommRing R] :
    polyVolForm R n ∈ ⋀[R]^n (Module.Dual R (Fin n → R)) := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [polyVolForm_def,
    ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin n)).dualBasis ⟨Finset.univ, hcard⟩]
  exact Subtype.prop _

private noncomputable def volSign (R : Type*) (n : ℕ) [CommRing R] (s : Finset (Fin n)) : ℤˣ :=
  Classical.choose (ExteriorAlgebra.interiorContract_basis_univ (Pi.basisFun R (Fin n)) s)

private lemma interiorContract_basis_univ_eq (R : Type*) (n : ℕ) [CommRing R]
    (s : Finset (Fin n)) :
    ExteriorAlgebra.interiorContract R (Fin n → R)
        ((Pi.basisFun R (Fin n)).ExteriorAlgebra s) (polyVolForm R n) =
      volSign R n s •
        (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra (Finset.univ \ s) :=
  Classical.choose_spec (ExteriorAlgebra.interiorContract_basis_univ (Pi.basisFun R (Fin n)) s)

private def finsetComplEquiv (n : ℕ) : Finset (Fin n) ≃ Finset (Fin n) where
  toFun s := Finset.univ \ s
  invFun s := Finset.univ \ s
  left_inv s := sdiff_sdiff_eq_self (Finset.subset_univ s)
  right_inv s := sdiff_sdiff_eq_self (Finset.subset_univ s)

private noncomputable def volExtEquiv (R : Type*) (n : ℕ) [CommRing R] :
    ExteriorAlgebra R (Fin n → R) ≃ₗ[R]
      ExteriorAlgebra R (Module.Dual R (Fin n → R)) :=
  let b := Pi.basisFun R (Fin n)
  let B₁ := b.ExteriorAlgebra
  let B₂ := (b.dualBasis.ExteriorAlgebra.unitsSMul
    (fun s ↦ Units.map (Int.castRingHom R).toMonoidHom
      (volSign R n (Finset.univ \ s)))).reindex
    (finsetComplEquiv n)
  B₁.equiv B₂ (Equiv.refl _)

private lemma volExtEquiv_apply (R : Type*) (n : ℕ) [CommRing R]
    (U : ExteriorAlgebra R (Fin n → R)) :
    volExtEquiv R n U =
      ExteriorAlgebra.interiorContract R (Fin n → R) U (polyVolForm R n) := by
  have hrep :
      U = ∑ s : Finset (Fin n),
        (Pi.basisFun R (Fin n)).ExteriorAlgebra.repr U s •
          (Pi.basisFun R (Fin n)).ExteriorAlgebra s := by
    simp
  rw [hrep]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 1
  change ((Pi.basisFun R (Fin n)).ExteriorAlgebra.equiv
    (((Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra.unitsSMul
      (fun t ↦ Units.map (Int.castRingHom R).toMonoidHom
        (volSign R n (Finset.univ \ t)))).reindex
      (finsetComplEquiv n)) (Equiv.refl _))
      ((Pi.basisFun R (Fin n)).ExteriorAlgebra s) = _
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.reindex_apply,
    Module.Basis.unitsSMul_apply, interiorContract_basis_univ_eq]
  have hs : (finsetComplEquiv n).symm s = Finset.univ \ s := rfl
  rw [hs, sdiff_sdiff_eq_self (Finset.subset_univ s), Units.smul_def, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Int.coe_castRingHom,
    Int.cast_smul_eq_zsmul]
  rfl

/-- Volume-form contraction equivalence `PolyMultivector R n ≃ₗ[R] PolyDiffForm R n` extending
`U ↦ U ⌟ Vol` `MvPolynomial`-linearly. -/
noncomputable def polyVolEquiv (R : Type*) (n : ℕ) [CommRing R] :
    PolyMultivector R n ≃ₗ[R] PolyDiffForm R n :=
  TensorProduct.congr (LinearEquiv.refl R (MvPolynomial (Fin n) R)) (volExtEquiv R n)

/-- Evaluation of `polyVolEquiv R n` on a pure tensor `f ⊗ₜ U`. -/
@[simp, grind =]
theorem polyVolEquiv_tmul (R : Type*) (n : ℕ) [CommRing R]
    (f : MvPolynomial (Fin n) R) (U : ExteriorAlgebra R (Fin n → R)) :
    polyVolEquiv R n (f ⊗ₜ[R] U) =
      f ⊗ₜ[R] ExteriorAlgebra.interiorContract R (Fin n → R) U (polyVolForm R n) := by
  simp [polyVolEquiv, volExtEquiv_apply]

/-- `MvPolynomial`-linearity of `polyVolEquiv R n` with respect to left polynomial multiplication.
-/
theorem polyVolEquiv_poly_mul (R : Type*) (n : ℕ) [CommRing R]
    (f : MvPolynomial (Fin n) R) (U : PolyMultivector R n) :
    polyVolEquiv R n ((f ⊗ₜ[R] 1) * U) = (f ⊗ₜ[R] 1) * polyVolEquiv R n U := by
  induction U using TensorProduct.inductionOn with
  | add x y hx hy => simp [mul_add, hx, hy]
  | tmul g P => simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- `polyVolEquiv R n` maps `C^m_k(R^n)` into `ℭ^{n-m}_k(R^n)`. -/
theorem polyVolEquiv_mapsTo (R : Type*) (n k m : ℕ) [CommRing R]
    {U : PolyMultivector R n} (hU : U ∈ polyMultivectorPiece R n k m) :
    polyVolEquiv R n U ∈ polyDiffFormPiece R n (n - m) k := by
  rw [polyMultivectorPiece_def] at hU
  rcases hU with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ h₁ h₂
  | tmul f P =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype, polyVolEquiv_tmul]
    rcases le_or_gt m n with hmn | hmn
    · exact tmul_mem_polyDiffFormPiece f.2
        (ExteriorAlgebra.interiorContract_mem_exteriorPower hmn P.2
          (polyVolForm_mem_exteriorPower R n))
    · rw [ExteriorAlgebra.interiorContract_eq_zero_of_lt hmn P.2
          (polyVolForm_mem_exteriorPower R n), TensorProduct.tmul_zero]
      exact zero_mem _

private lemma basis_mem_exteriorPower_of_card {R : Type*} {n m : ℕ} [CommRing R]
    {s : Finset (Fin n)} (hs : s.card = m) :
    (Pi.basisFun R (Fin n)).ExteriorAlgebra s ∈ ⋀[R]^m (Fin n → R) := by
  subst hs
  rw [ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin n)) ⟨s, rfl⟩]
  exact Subtype.prop _

/-- `(polyVolEquiv R n).symm` maps `ℭ^{n-m}_k(R^n)` into `C^m_k(R^n)` whenever `m ≤ n`. -/
theorem polyVolEquiv_symm_mapsTo (R : Type*) (n k m : ℕ) [CommRing R] (hm : m ≤ n)
    {η : PolyDiffForm R n} (hη : η ∈ polyDiffFormPiece R n (n - m) k) :
    (polyVolEquiv R n).symm η ∈ polyMultivectorPiece R n k m := by
  rw [polyDiffFormPiece_def] at hη
  rcases hη with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ h₁ h₂
  | tmul f Ω =>
    simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
    have hΩspan : Ω ∈
        Submodule.span R (Set.range ((Pi.basisFun R (Fin n)).dualBasis.exteriorPower (n - m))) := by
      rw [((Pi.basisFun R (Fin n)).dualBasis.exteriorPower (n - m)).span_eq]
      trivial
    induction hΩspan using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv =>
      rw [Submodule.coe_add, TensorProduct.tmul_add, map_add]
      exact Submodule.add_mem _ hu hv
    | smul r u _ hu =>
      rw [SetLike.val_smul, TensorProduct.tmul_smul, map_smul]
      exact Submodule.smul_mem _ r hu
    | mem u hu =>
      obtain ⟨I, rfl⟩ := hu
      have hI :
          (((Pi.basisFun R (Fin n)).dualBasis.exteriorPower (n - m) I :
            ⋀[R]^(n - m) (Module.Dual R (Fin n → R))) :
            ExteriorAlgebra R (Module.Dual R (Fin n → R))) =
          (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra I.1 :=
        (ExteriorAlgebra.basis_eq_coe_basis (Pi.basisFun R (Fin n)).dualBasis I).symm
      rw [hI]
      let t' := Finset.univ \ I.1
      have ht_card : t'.card = m := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, I.2]
        omega
      rcases Int.units_eq_one_or (volSign R n t') with hsgn | hsgn
      · have hvol :
            polyVolEquiv R n (f.1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra t') =
              f.1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra I.1 := by
          rw [polyVolEquiv_tmul, interiorContract_basis_univ_eq,
            sdiff_sdiff_eq_self (Finset.subset_univ I.1), hsgn, one_smul]
        have hsymm :
            (polyVolEquiv R n).symm
                (f.1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra I.1) =
              f.1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra t' :=
          (polyVolEquiv R n).symm_apply_eq.mpr hvol.symm
        rw [hsymm]
        exact tmul_mem_polyMultivectorPiece f.2 (basis_mem_exteriorPower_of_card ht_card)
      · have hvol :
            polyVolEquiv R n (-(f.1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra t')) =
              f.1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra I.1 := by
          rw [map_neg, polyVolEquiv_tmul, interiorContract_basis_univ_eq,
            sdiff_sdiff_eq_self (Finset.subset_univ I.1), hsgn, Units.neg_smul, one_smul,
            TensorProduct.tmul_neg, neg_neg]
        have hsymm :
            (polyVolEquiv R n).symm
                (f.1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).dualBasis.ExteriorAlgebra I.1) =
              -(f.1 ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra t') :=
          (polyVolEquiv R n).symm_apply_eq.mpr hvol.symm
        rw [hsymm]
        exact Submodule.neg_mem _
          (tmul_mem_polyMultivectorPiece f.2 (basis_mem_exteriorPower_of_card ht_card))

/-- Bi-graded volume-form linear equivalence `C^m_k(R^n) ≃ₗ[R] ℭ^{n-m}_k(R^n)` for `m ≤ n`. -/
noncomputable def polyVolPieceEquiv (R : Type*) (n k m : ℕ) [CommRing R] (hm : m ≤ n) :
    polyMultivectorPiece R n k m ≃ₗ[R] polyDiffFormPiece R n (n - m) k where
  toFun U := ⟨polyVolEquiv R n U.1, polyVolEquiv_mapsTo R n k m U.2⟩
  invFun η := ⟨(polyVolEquiv R n).symm η.1, polyVolEquiv_symm_mapsTo R n k m hm η.2⟩
  left_inv U := Subtype.ext ((polyVolEquiv R n).symm_apply_apply U.1)
  right_inv η := Subtype.ext ((polyVolEquiv R n).apply_symm_apply η.1)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Underlying differential form of `polyVolPieceEquiv`. -/
@[simp, grind =]
theorem coe_polyVolPieceEquiv_apply (R : Type*) (n k m : ℕ) [CommRing R] (hm : m ≤ n)
    (U : polyMultivectorPiece R n k m) :
    (polyVolPieceEquiv R n k m hm U : PolyDiffForm R n) = polyVolEquiv R n U.1 := by
  rfl

/-- Underlying multivector field of `(polyVolPieceEquiv R n k m hm).symm`. -/
@[simp, grind =]
theorem coe_polyVolPieceEquiv_symm_apply (R : Type*) (n k m : ℕ) [CommRing R] (hm : m ≤ n)
    (η : polyDiffFormPiece R n (n - m) k) :
    ((polyVolPieceEquiv R n k m hm).symm η : PolyMultivector R n) =
      (polyVolEquiv R n).symm η.1 := by
  rfl

/-- Exact integer-indexed bi-degree correspondence of `polyVolEquiv R n` across all `k, m : ℤ`:
`polyVolEquiv R n U ∈ ℭ^{n-m}_k(R^n)` if and only if `U ∈ C^m_k(R^n)`. -/
theorem polyVolEquiv_mem_pieceInt_iff (R : Type*) (n : ℕ) (k m : ℤ) [CommRing R]
    (U : PolyMultivector R n) :
    polyVolEquiv R n U ∈ polyDiffFormPieceInt R n ((n : ℤ) - m) k ↔
      U ∈ polyMultivectorPieceInt R n k m := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_right R n ((n : ℤ) - m) hk,
      polyMultivectorPieceInt_eq_bot_of_neg_left R n m hk]
    simp
  rcases lt_or_ge m 0 with hm | hm
  · rw [polyDiffFormPieceInt_eq_bot_of_gt R n k (by omega),
      polyMultivectorPieceInt_eq_bot_of_neg_right R n k hm]
    simp
  rcases le_or_gt m (n : ℤ) with hmn | hmn
  · lift k to ℕ using hk
    lift m to ℕ using hm
    have hmn' : m ≤ n := by omega
    have hsub : (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
    rw [hsub, polyDiffFormPieceInt_natCast, polyMultivectorPieceInt_natCast]
    refine ⟨fun h ↦ ?_, polyVolEquiv_mapsTo R n k m⟩
    simpa using polyVolEquiv_symm_mapsTo R n k m hmn' h
  · rw [polyDiffFormPieceInt_eq_bot_of_neg_left R n k (by omega),
      polyMultivectorPieceInt_eq_bot_of_gt R n k hmn]
    simp

/-- Exact integer-indexed bi-degree correspondence of `(polyVolEquiv R n).symm` across all
`q, k : ℤ`. -/
theorem polyVolEquiv_symm_mem_pieceInt_iff (R : Type*) (n : ℕ) (q k : ℤ) [CommRing R]
    (η : PolyDiffForm R n) :
    (polyVolEquiv R n).symm η ∈ polyMultivectorPieceInt R n k ((n : ℤ) - q) ↔
      η ∈ polyDiffFormPieceInt R n q k := by
  have h := polyVolEquiv_mem_pieceInt_iff R n k ((n : ℤ) - q) ((polyVolEquiv R n).symm η)
  rw [LinearEquiv.apply_symm_apply, show (n : ℤ) - ((n : ℤ) - q) = q by omega] at h
  exact h.symm

/-! ### 2. Dual coboundary operator `δ_π`, chain complex, and cohomology isomorphism -/

/-- Dual coboundary operator `δ_π` on `PolyDiffForm R n` induced by `d_π = coboundaryOp [·,·]_S π`
and the volume-form isomorphism `polyVolEquiv R n`. -/
noncomputable def polyDualOp (R : Type*) (n : ℕ) [CommRing R] (π : PolyMultivector R n) :
    PolyDiffForm R n →ₗ[R] PolyDiffForm R n :=
  (polyVolEquiv R n).toLinearMap ∘ₗ
    coboundaryOp (polySchoutenBracket R n) π ∘ₗ (polyVolEquiv R n).symm.toLinearMap

/-- Definitional characterization of `polyDualOp`. -/
theorem polyDualOp_def (R : Type*) (n : ℕ) [CommRing R] (π : PolyMultivector R n) :
    polyDualOp R n π =
      (polyVolEquiv R n).toLinearMap ∘ₗ
        coboundaryOp (polySchoutenBracket R n) π ∘ₗ (polyVolEquiv R n).symm.toLinearMap := by
  rfl

/-- Pointwise evaluation of `polyDualOp`. -/
theorem polyDualOp_apply (R : Type*) (n : ℕ) [CommRing R]
    (π : PolyMultivector R n) (η : PolyDiffForm R n) :
    polyDualOp R n π η =
      polyVolEquiv R n
        (coboundaryOp (polySchoutenBracket R n) π ((polyVolEquiv R n).symm η)) := by
  rfl

/-- Commutative square `δ_π (⟨Vol, U⟩) = ⟨Vol, d_π U⟩`. -/
@[simp, grind =]
theorem polyDualOp_polyVolEquiv (R : Type*) (n : ℕ) [CommRing R]
    (π U : PolyMultivector R n) :
    polyDualOp R n π (polyVolEquiv R n U) =
      polyVolEquiv R n (coboundaryOp (polySchoutenBracket R n) π U) := by
  simp [polyDualOp]

/-- Operator-level commutative square `δ_π ∘ₗ vol = vol ∘ₗ d_π`. -/
theorem polyDualOp_comp_polyVolEquiv (R : Type*) (n : ℕ) [CommRing R]
    (π : PolyMultivector R n) :
    polyDualOp R n π ∘ₗ (polyVolEquiv R n).toLinearMap =
      (polyVolEquiv R n).toLinearMap ∘ₗ coboundaryOp (polySchoutenBracket R n) π :=
  LinearMap.ext fun U ↦ polyDualOp_polyVolEquiv R n π U

/-- Unified integer-indexed bi-degree shift of `polyDualOp`: for any `π ∈ C^2_h(R^n)`,
`polyDualOp R n π` maps `ℭ^q_k(R^n)` into `ℭ^{q-1}_{h+k-1}(R^n)` across all `q, k : ℤ`. -/
theorem polyDualOp_mapsTo_pieceInt (R : Type*) (n h : ℕ) (q k : ℤ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n h 2)
    {η : PolyDiffForm R n} (hη : η ∈ polyDiffFormPieceInt R n q k) :
    polyDualOp R n π η ∈ polyDiffFormPieceInt R n (q - 1) ((h : ℤ) + k - 1) := by
  rw [polyDualOp_apply]
  have hsymm := (polyVolEquiv_symm_mem_pieceInt_iff R n q k η).mpr hη
  have hd := polyCoboundary_mapsTo_pieceInt R n h k ((n : ℤ) - q) hπ hsymm
  have hq : (n : ℤ) - ((n : ℤ) - q + 1) = q - 1 := by omega
  rw [← hq]
  exact (polyVolEquiv_mem_pieceInt_iff R n ((h : ℤ) + k - 1) ((n : ℤ) - q + 1) _).mpr hd

/-- Integer-indexed bi-degree shift of `polyDualOp` for a `2`-homogeneous bivector
`π ∈ C^2_2(R^n)`: `δ_π` maps `ℭ^{n-m}_k` into `ℭ^{n-(m+1)}_{k+1}` for all `m, k : ℤ`. -/
theorem polyDualOp_mapsTo_int (R : Type*) (n : ℕ) (m k : ℤ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    {η : PolyDiffForm R n} (hη : η ∈ polyDiffFormPieceInt R n ((n : ℤ) - m) k) :
    polyDualOp R n π η ∈ polyDiffFormPieceInt R n ((n : ℤ) - (m + 1)) (k + 1) := by
  have hm := polyDualOp_mapsTo_pieceInt R n 2 ((n : ℤ) - m) k hπ hη
  have h1 : (n : ℤ) - m - 1 = (n : ℤ) - (m + 1) := by omega
  have h2 : ((2 : ℕ) : ℤ) + k - 1 = k + 1 := by omega
  rwa [h1, h2] at hm

/-- Natural-number bi-degree shift of `polyDualOp` for `π ∈ C^2_2(R^n)`:
`δ_π` maps `ℭ^{q+1}_k(R^n)` into `ℭ^q_{k+1}(R^n)`. -/
theorem polyDualOp_mapsTo_succ (R : Type*) (n q k : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    {η : PolyDiffForm R n} (hη : η ∈ polyDiffFormPiece R n (q + 1) k) :
    polyDualOp R n π η ∈ polyDiffFormPiece R n q (k + 1) := by
  have hm := polyDualOp_mapsTo_pieceInt R n 2 ((q + 1 : ℕ) : ℤ) (k : ℤ) hπ
    (by rwa [polyDiffFormPieceInt_natCast])
  have h1 : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by omega
  have h2 : ((2 : ℕ) : ℤ) + (k : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
  rwa [h1, h2, polyDiffFormPieceInt_natCast] at hm

/-- Natural-number bi-degree shift `δ_π(ℭ^{n-m}_k) ⊂ ℭ^{n-(m+1)}_{k+1}` for `π ∈ C^2_2(R^n)` and
`m + 1 ≤ n`. -/
theorem polyDualOp_mapsTo (R : Type*) (n k m : ℕ) [CommRing R] (hm : m + 1 ≤ n)
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    {η : PolyDiffForm R n} (hη : η ∈ polyDiffFormPiece R n (n - m) k) :
    polyDualOp R n π η ∈ polyDiffFormPiece R n (n - (m + 1)) (k + 1) := by
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  rw [hsub] at hη
  exact polyDualOp_mapsTo_succ R n (n - (m + 1)) k hπ hη

/-- `polyDualOp R n π` vanishes on `0`-forms `ℭ^0_l(R^n)` since `C^{n+1}_{h+l-1}(R^n) = ⊥`. -/
theorem polyDualOp_zero_form (R : Type*) (n h l : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n h 2)
    {η : PolyDiffForm R n} (hη : η ∈ polyDiffFormPiece R n 0 l) :
    polyDualOp R n π η = 0 := by
  have hη' : η ∈ polyDiffFormPieceInt R n (0 : ℕ) l := by
    rwa [polyDiffFormPieceInt_natCast]
  have hm := polyDualOp_mapsTo_pieceInt R n h (0 : ℕ) l hπ hη'
  rwa [polyDiffFormPieceInt_eq_bot_of_neg_left R n _ (by omega), Submodule.mem_bot] at hm

/-- Dual chain-complex transitions `ℭ^n_k → ℭ^{n-1}_{k+1} → ⋯ → ℭ^1_{k+n-1} → ℭ^0_{k+n} → 0`
for any `2`-homogeneous bivector `π ∈ C^2_2(R^n)`. -/
theorem polyDualOp_chain_complex (R : Type*) (n k : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2) :
    (∀ j : ℕ, j + 1 ≤ n → ∀ {η : PolyDiffForm R n},
      η ∈ polyDiffFormPiece R n (n - j) (k + j) →
      polyDualOp R n π η ∈ polyDiffFormPiece R n (n - (j + 1)) (k + (j + 1))) ∧
    (∀ {η : PolyDiffForm R n},
      η ∈ polyDiffFormPiece R n 0 (k + n) → polyDualOp R n π η = 0) :=
  ⟨fun j hj _ hη ↦ by
      simpa [Nat.add_assoc] using polyDualOp_mapsTo R n (k + j) j hj hπ hη,
    fun hη ↦ polyDualOp_zero_form R n 2 (k + n) hπ hη⟩

/-- For any `2`-homogeneous bivector `π ∈ C^2_2(R^n)`, `polyDualOp R n π` preserves the
total-degree slice `polyDiffFormTotalSlice R n N` (`q + k = N`). -/
theorem polyDualOp_mem_totalSlice (R : Type*) (n : ℕ) (N : ℤ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    {η : PolyDiffForm R n} (hη : η ∈ polyDiffFormTotalSlice R n N) :
    polyDualOp R n π η ∈ polyDiffFormTotalSlice R n N := by
  have hmap : Submodule.map (polyDualOp R n π) (polyDiffFormTotalSlice R n N) ≤
      polyDiffFormTotalSlice R n N := by
    nth_rw 1 [polyDiffFormTotalSlice_def]
    rw [Submodule.map_iSup]
    refine iSup_le fun q ↦ ?_
    rintro _ ⟨ω, hω, rfl⟩
    exact polyDiffFormPieceInt_le_totalSlice R n (N := N) (by omega)
      (polyDualOp_mapsTo_pieceInt R n 2 q (N - q) hπ hω)
  exact hmap (Submodule.mem_map_of_mem hη)

/-- If `d_π ∘ₗ d_π = 0`, then `δ_π ∘ₗ δ_π = 0`. -/
theorem polyDualOp_comp_self_of_coboundary (R : Type*) (n : ℕ) [CommRing R]
    (π : PolyMultivector R n)
    (hd : coboundaryOp (polySchoutenBracket R n) π ∘ₗ
      coboundaryOp (polySchoutenBracket R n) π = 0) :
    polyDualOp R n π ∘ₗ polyDualOp R n π = 0 := by
  refine LinearMap.ext fun η ↦ ?_
  simp only [polyDualOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  have h0 := LinearMap.congr_fun hd ((polyVolEquiv R n).symm η)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [h0, map_zero]
  rfl

/-- Square-zero identity `δ_π ∘ₗ δ_π = 0` for any `h`-homogeneous Poisson bivector
`π ∈ C^2_h(R^n)` (`[π, π]_S = 0`) over a torsion-free polynomial multivector module. -/
theorem polyDualOp_comp_self (R : Type*) (n h : ℕ) [CommRing R]
    [IsAddTorsionFree (PolyMultivector R n)]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n h 2)
    (hππ : polySchoutenBracket R n π π = 0) :
    polyDualOp R n π ∘ₗ polyDualOp R n π = 0 :=
  polyDualOp_comp_self_of_coboundary R n π (polyCoboundary_comp_self R n h hπ hππ)

/-- Bi-graded piece restriction `d_π : C^m_k(R^n) →ₗ[R] C^{m+1}_{k+1}(R^n)` for a `2`-homogeneous
bivector `π ∈ C^2_2(R^n)`. -/
noncomputable def polyPoissonPieceMap (R : Type*) (n k m : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2) :
    polyMultivectorPiece R n k m →ₗ[R] polyMultivectorPiece R n (k + 1) (m + 1) :=
  ((coboundaryOp (polySchoutenBracket R n) π).comp
    (polyMultivectorPiece R n k m).subtype).codRestrict
    (polyMultivectorPiece R n (k + 1) (m + 1)) fun U ↦ by
      simpa [Nat.add_comm 2 k] using polyCoboundary_mapsTo R n 2 k m (by omega) hπ U.2

/-- Definitional characterization of `polyPoissonPieceMap`. -/
theorem polyPoissonPieceMap_def (R : Type*) (n k m : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2) :
    polyPoissonPieceMap R n k m hπ =
      ((coboundaryOp (polySchoutenBracket R n) π).comp
        (polyMultivectorPiece R n k m).subtype).codRestrict
        (polyMultivectorPiece R n (k + 1) (m + 1)) (fun U ↦ by
          simpa [Nat.add_comm 2 k] using polyCoboundary_mapsTo R n 2 k m (by omega) hπ U.2) := by
  rfl

/-- Underlying multivector of `polyPoissonPieceMap`. -/
@[simp, grind =]
theorem coe_polyPoissonPieceMap_apply (R : Type*) (n k m : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (U : polyMultivectorPiece R n k m) :
    (polyPoissonPieceMap R n k m hπ U : PolyMultivector R n) =
      coboundaryOp (polySchoutenBracket R n) π U.1 := by
  rfl

/-- Bi-graded piece restriction `δ_π : ℭ^{q+1}_k(R^n) →ₗ[R] ℭ^q_{k+1}(R^n)` for a `2`-homogeneous
bivector `π ∈ C^2_2(R^n)`. -/
noncomputable def polyDualPieceMap (R : Type*) (n q k : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2) :
    polyDiffFormPiece R n (q + 1) k →ₗ[R] polyDiffFormPiece R n q (k + 1) :=
  ((polyDualOp R n π).comp (polyDiffFormPiece R n (q + 1) k).subtype).codRestrict
    (polyDiffFormPiece R n q (k + 1)) fun η ↦ polyDualOp_mapsTo_succ R n q k hπ η.2

/-- Definitional characterization of `polyDualPieceMap`. -/
theorem polyDualPieceMap_def (R : Type*) (n q k : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2) :
    polyDualPieceMap R n q k hπ =
      ((polyDualOp R n π).comp (polyDiffFormPiece R n (q + 1) k).subtype).codRestrict
        (polyDiffFormPiece R n q (k + 1)) (fun η ↦ polyDualOp_mapsTo_succ R n q k hπ η.2) := by
  rfl

/-- Underlying differential form of `polyDualPieceMap`. -/
@[simp, grind =]
theorem coe_polyDualPieceMap_apply (R : Type*) (n q k : ℕ) [CommRing R]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (η : polyDiffFormPiece R n (q + 1) k) :
    (polyDualPieceMap R n q k hπ η : PolyDiffForm R n) = polyDualOp R n π η.1 := by
  rfl

/-- Bi-graded piece restriction `δ_π : ℭ^{n-m}_k(R^n) →ₗ[R] ℭ^{n-(m+1)}_{k+1}(R^n)` for `m + 1 ≤ n`
and `π ∈ C^2_2(R^n)`. -/
noncomputable def polyDualChainPieceMap (R : Type*) (n k m : ℕ) [CommRing R] (hm : m + 1 ≤ n)
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2) :
    polyDiffFormPiece R n (n - m) k →ₗ[R] polyDiffFormPiece R n (n - (m + 1)) (k + 1) :=
  ((polyDualOp R n π).comp (polyDiffFormPiece R n (n - m) k).subtype).codRestrict
    (polyDiffFormPiece R n (n - (m + 1)) (k + 1)) fun η ↦ polyDualOp_mapsTo R n k m hm hπ η.2

/-- Definitional characterization of `polyDualChainPieceMap`. -/
theorem polyDualChainPieceMap_def (R : Type*) (n k m : ℕ) [CommRing R] (hm : m + 1 ≤ n)
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2) :
    polyDualChainPieceMap R n k m hm hπ =
      ((polyDualOp R n π).comp (polyDiffFormPiece R n (n - m) k).subtype).codRestrict
        (polyDiffFormPiece R n (n - (m + 1)) (k + 1))
        (fun η ↦ polyDualOp_mapsTo R n k m hm hπ η.2) := by
  rfl

/-- Underlying differential form of `polyDualChainPieceMap`. -/
@[simp, grind =]
theorem coe_polyDualChainPieceMap_apply (R : Type*) (n k m : ℕ) [CommRing R] (hm : m + 1 ≤ n)
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (η : polyDiffFormPiece R n (n - m) k) :
    (polyDualChainPieceMap R n k m hm hπ η : PolyDiffForm R n) = polyDualOp R n π η.1 := by
  rfl

/-- Piece-level commutative square `vol ∘ₗ d_π = δ_π ∘ₗ vol` between `C^m_k → C^{m+1}_{k+1}` and
`ℭ^{n-m}_k → ℭ^{n-(m+1)}_{k+1}` for `m + 1 ≤ n`. -/
theorem polyVolPieceEquiv_comp_polyPoissonPieceMap (R : Type*) (n k m : ℕ) [CommRing R]
    (hm : m + 1 ≤ n) {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2) :
    (polyVolPieceEquiv R n (k + 1) (m + 1) hm).toLinearMap ∘ₗ polyPoissonPieceMap R n k m hπ =
      polyDualChainPieceMap R n k m hm hπ ∘ₗ
        (polyVolPieceEquiv R n k m (Nat.le_of_succ_le hm)).toLinearMap := by
  refine LinearMap.ext fun U ↦ Subtype.ext ?_
  simp

/-- Bi-graded piece restriction `d : ℭ^m_{k+1}(R^n) →ₗ[R] ℭ^{m+1}_k(R^n)` of the polynomial
exterior derivative. -/
noncomputable def polyExtDerivPieceMap (R : Type*) (n m k : ℕ) [CommRing R] :
    polyDiffFormPiece R n m (k + 1) →ₗ[R] polyDiffFormPiece R n (m + 1) k :=
  ((polyExtDeriv R n).comp (polyDiffFormPiece R n m (k + 1)).subtype).codRestrict
    (polyDiffFormPiece R n (m + 1) k) fun ω ↦ polyExtDeriv_mapsTo R n m k ω.2

/-- Definitional characterization of `polyExtDerivPieceMap`. -/
theorem polyExtDerivPieceMap_def (R : Type*) (n m k : ℕ) [CommRing R] :
    polyExtDerivPieceMap R n m k =
      ((polyExtDeriv R n).comp (polyDiffFormPiece R n m (k + 1)).subtype).codRestrict
        (polyDiffFormPiece R n (m + 1) k) (fun ω ↦ polyExtDeriv_mapsTo R n m k ω.2) := by
  rfl

/-- Underlying differential form of `polyExtDerivPieceMap`. -/
@[simp, grind =]
theorem coe_polyExtDerivPieceMap_apply (R : Type*) (n m k : ℕ) [CommRing R]
    (ω : polyDiffFormPiece R n m (k + 1)) :
    (polyExtDerivPieceMap R n m k ω : PolyDiffForm R n) = polyExtDeriv R n ω.1 := by
  rfl

/-- Invariant difference-`D` multivector complex `m ↦ C^m_{m-D}(R^n)` (`m - k = D`) for
`2`-homogeneous Poisson bivector cohomology. -/
noncomputable def polyMultivectorDiffComplex (R : Type*) (n : ℕ) (D : ℤ) [CommRing R] (m : ℤ) :
    Submodule R (PolyMultivector R n) :=
  polyMultivectorPieceInt R n (m - D) m

/-- Definitional characterization of `polyMultivectorDiffComplex`. -/
theorem polyMultivectorDiffComplex_def (R : Type*) (n : ℕ) (D : ℤ) [CommRing R] :
    polyMultivectorDiffComplex R n D = fun m ↦ polyMultivectorPieceInt R n (m - D) m := by
  rfl

/-- Evaluation of `polyMultivectorDiffComplex` at multivector degree `m : ℤ`. -/
@[simp, grind =]
theorem polyMultivectorDiffComplex_apply (R : Type*) (n : ℕ) (D m : ℤ) [CommRing R] :
    polyMultivectorDiffComplex R n D m = polyMultivectorPieceInt R n (m - D) m := by
  rfl

/-- Invariant sum-`N` differential-form complex `q ↦ ℭ^q_{N-q}(R^n)` (`q + k = N`) shared by both
the polynomial de Rham operator `d` (degree `+1`) and the dual Poisson operator `δ_π`
(degree `-1`). -/
noncomputable def polyDiffFormTotalComplex (R : Type*) (n : ℕ) (N : ℤ) [CommRing R] (q : ℤ) :
    Submodule R (PolyDiffForm R n) :=
  polyDiffFormPieceInt R n q (N - q)

/-- Definitional characterization of `polyDiffFormTotalComplex`. -/
theorem polyDiffFormTotalComplex_def (R : Type*) (n : ℕ) (N : ℤ) [CommRing R] :
    polyDiffFormTotalComplex R n N = fun q ↦ polyDiffFormPieceInt R n q (N - q) := by
  rfl

/-- Evaluation of `polyDiffFormTotalComplex` at form degree `q : ℤ`. -/
@[simp, grind =]
theorem polyDiffFormTotalComplex_apply (R : Type*) (n : ℕ) (N q : ℤ) [CommRing R] :
    polyDiffFormTotalComplex R n N q = polyDiffFormPieceInt R n q (N - q) := by
  rfl

/-- Every `2`-homogeneous Poisson bivector `π ∈ C^2_2(R^n)` (`[π, π]_S = 0`) defines a degree-`1`
generalized coboundary operator on `polyMultivectorDiffComplex R n D`. -/
theorem polyCoboundary_isCoboundaryOp_diffComplex (R : Type*) (n : ℕ) (D : ℤ) [CommRing R]
    [IsAddTorsionFree (PolyMultivector R n)]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (hππ : polySchoutenBracket R n π π = 0) :
    IsCoboundaryOp (polyMultivectorDiffComplex R n D) 1
      (coboundaryOp (polySchoutenBracket R n) π) where
  map_mem {m U} hU := by
    have hm := polyCoboundary_mapsTo_pieceInt R n 2 (m - D) m hπ hU
    rw [polyMultivectorDiffComplex_apply]
    rwa [show ((2 : ℕ) : ℤ) + (m - D) - 1 = m + 1 - D by omega] at hm
  comp_self := polyCoboundary_comp_self R n 2 hπ hππ

/-- Every `2`-homogeneous Poisson bivector `π ∈ C^2_2(R^n)` (`[π, π]_S = 0`) defines a degree-`-1`
generalized coboundary operator `polyDualOp R n π` on `polyDiffFormTotalComplex R n N`. -/
theorem polyDualOp_isCoboundaryOp_totalComplex (R : Type*) (n : ℕ) (N : ℤ) [CommRing R]
    [IsAddTorsionFree (PolyMultivector R n)]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (hππ : polySchoutenBracket R n π π = 0) :
    IsCoboundaryOp (polyDiffFormTotalComplex R n N) (-1) (polyDualOp R n π) where
  map_mem {q η} hη := by
    have hm := polyDualOp_mapsTo_pieceInt R n 2 q (N - q) hπ hη
    rw [polyDiffFormTotalComplex_apply, show q + -1 = q - 1 by omega]
    rwa [show ((2 : ℕ) : ℤ) + (N - q) - 1 = N - (q - 1) by omega] at hm
  comp_self := polyDualOp_comp_self R n 2 hπ hππ

/-- The polynomial exterior derivative `polyExtDeriv R n` is a degree-`1` generalized coboundary
operator on `polyDiffFormTotalComplex R n N`. -/
theorem polyExtDeriv_isCoboundaryOp_totalComplex (R : Type*) (n : ℕ) (N : ℤ) [CommRing R] :
    IsCoboundaryOp (polyDiffFormTotalComplex R n N) 1 (polyExtDeriv R n) where
  map_mem {q ω} hω := by
    have hm := polyExtDeriv_mapsTo_int R n q (N - q) hω
    rw [polyDiffFormTotalComplex_apply]
    rwa [show N - q - 1 = N - (q + 1) by omega] at hm
  comp_self := polyExtDeriv_comp_self R n

/-- Volume-duality linear isomorphism between the `d_π` cohomology at grade `m` along `m - k = D`
and the `δ_π` cohomology at grade `n - m` along `q + k = n - D`. -/
noncomputable def polyVolCohomologyEquiv (R : Type*) (n : ℕ) (D : ℤ) [CommRing R]
    [IsAddTorsionFree (PolyMultivector R n)]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (hππ : polySchoutenBracket R n π π = 0) (m : ℤ) :
    GeneralizedPoissonCohomology (polyMultivectorDiffComplex R n D) 1
        (coboundaryOp (polySchoutenBracket R n) π)
        (polyCoboundary_isCoboundaryOp_diffComplex R n D hπ hππ) m ≃ₗ[R]
      GeneralizedPoissonCohomology (polyDiffFormTotalComplex R n ((n : ℤ) - D)) (-1)
        (polyDualOp R n π)
        (polyDualOp_isCoboundaryOp_totalComplex R n ((n : ℤ) - D) hπ hππ) ((n : ℤ) - m) :=
  generalizedPoissonCohomologyEquivOfLinearEquiv
    (polyCoboundary_isCoboundaryOp_diffComplex R n D hπ hππ)
    (polyDualOp_isCoboundaryOp_totalComplex R n ((n : ℤ) - D) hπ hππ)
    (polyVolEquiv R n)
    (fun j : ℤ ↦ (n : ℤ) - j)
    (fun j U ↦ by
      simp only [polyMultivectorDiffComplex_apply, polyDiffFormTotalComplex_apply,
        show (n : ℤ) - D - ((n : ℤ) - j) = j - D by omega]
      exact (polyVolEquiv_mem_pieceInt_iff R n (j - D) j U).symm)
    (fun U ↦ polyDualOp_polyVolEquiv R n π U)
    m
    (by omega)
    (by omega)

/-- Bi-degree `(k, m)` volume-duality cohomology isomorphism (`m ≤ n`) identifying the `d_π`
cohomology at `C^m_k(R^n)` with the `δ_π` cohomology at `ℭ^{n-m}_k(R^n)`. -/
noncomputable def polyVolCohomologyPieceEquiv (R : Type*) (n k m : ℕ) [CommRing R] (hm : m ≤ n)
    [IsAddTorsionFree (PolyMultivector R n)]
    {π : PolyMultivector R n} (hπ : π ∈ polyMultivectorPiece R n 2 2)
    (hππ : polySchoutenBracket R n π π = 0) :
    GeneralizedPoissonCohomology (polyMultivectorDiffComplex R n ((m : ℤ) - (k : ℤ))) 1
        (coboundaryOp (polySchoutenBracket R n) π)
        (polyCoboundary_isCoboundaryOp_diffComplex R n ((m : ℤ) - (k : ℤ)) hπ hππ) m ≃ₗ[R]
      GeneralizedPoissonCohomology
        (polyDiffFormTotalComplex R n ((n - m + k : ℕ) : ℤ)) (-1)
        (polyDualOp R n π)
        (polyDualOp_isCoboundaryOp_totalComplex R n ((n - m + k : ℕ) : ℤ) hπ hππ)
        ((n - m : ℕ) : ℤ) :=
  let hN : (n : ℤ) - ((m : ℤ) - (k : ℤ)) = ((n - m + k : ℕ) : ℤ) := by omega
  let hq : (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
  (polyVolCohomologyEquiv R n ((m : ℤ) - (k : ℤ)) hπ hππ m).trans
    (generalizedPoissonCohomologyEquiv
      (polyDualOp_isCoboundaryOp_totalComplex R n ((n : ℤ) - ((m : ℤ) - (k : ℤ))) hπ hππ)
      ((n : ℤ) - (m : ℤ))
      (polyDualOp_isCoboundaryOp_totalComplex R n ((n - m + k : ℕ) : ℤ) hπ hππ)
      ((n - m : ℕ) : ℤ)
      (LinearEquiv.ofEq _ _ (by rw [hN, hq]))
      (LinearEquiv.ofEq _ _ (by rw [hN, hq]))
      (LinearEquiv.ofEq _ _ (by rw [hN, hq]))
      (fun _ ↦ rfl)
      (fun y ↦ by
        change ((gradedPieceHom _ (-1) (polyDualOp R n π) _ _) y : PolyDiffForm R n) =
          polyDualOp R n π y.1
        rw [coe_gradedPieceHom_apply]))

/-! ### 3. 60-parameter `C^2_2(ℝ⁴)`, 6-parameter Poisson family, and Remark 4.4 -/

/-- The space `C^2_2(ℝ⁴)` of `2`-homogeneous polynomial bivectors on `ℝ⁴` has dimension `60`
(`C(4, 2) * C(5, 3) = 6 * 10 = 60`). -/
theorem finrank_polyMultivectorPiece_four_two_two :
    Module.finrank ℝ (polyMultivectorPiece ℝ 4 2 2) = 60 := by
  rw [finrank_polyMultivectorPiece ℝ 4 2 2 (by decide)]
  decide

/-- The 6-parameter family of `2`-homogeneous bivector fields on `ℝ⁴` with independent parameters
`(C₄, C₇, C₁₀, C₁₄, C₃₇, C₄₀)` and dependent coefficients `C₁₇ = C₇ (C₁₄ - C₃₇) / C₄`,
`C₂₀ = -(C₇ C₄₀ - C₁₀ C₁₄ + C₁₀ C₃₇) / C₄`, and `C₆₀ = -C₃₇`. -/
noncomputable def sixParamPolyPoisson (C₄ C₇ C₁₀ C₁₄ C₃₇ C₄₀ : ℝ) : PolyMultivector ℝ 4 :=
  let b := Pi.basisFun ℝ (Fin 4)
  let C₁₇ := C₇ * (C₁₄ - C₃₇) / C₄
  let C₂₀ := -(C₇ * C₄₀ - C₁₀ * C₁₄ + C₁₀ * C₃₇) / C₄
  ((C₄ • (MvPolynomial.X 0 * MvPolynomial.X 3) +
      C₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) +
      C₁₀ • MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {0, 1}) +
    ((C₁₄ • (MvPolynomial.X 0 * MvPolynomial.X 3) +
        C₁₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) +
        C₂₀ • MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {0, 2}) +
    ((C₃₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) +
        C₄₀ • MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {1, 2}) +
    ((-C₃₇ • MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {2, 3})

/-- Definitional expansion of `sixParamPolyPoisson`. -/
theorem sixParamPolyPoisson_def (C₄ C₇ C₁₀ C₁₄ C₃₇ C₄₀ : ℝ) :
    sixParamPolyPoisson C₄ C₇ C₁₀ C₁₄ C₃₇ C₄₀ =
      let b := Pi.basisFun ℝ (Fin 4)
      let C₁₇ := C₇ * (C₁₄ - C₃₇) / C₄
      let C₂₀ := -(C₇ * C₄₀ - C₁₀ * C₁₄ + C₁₀ * C₃₇) / C₄
      ((C₄ • (MvPolynomial.X 0 * MvPolynomial.X 3) +
          C₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) +
          C₁₀ • MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {0, 1}) +
        ((C₁₄ • (MvPolynomial.X 0 * MvPolynomial.X 3) +
            C₁₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) +
            C₂₀ • MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {0, 2}) +
        ((C₃₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) +
            C₄₀ • MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {1, 2}) +
        ((-C₃₇ • MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {2, 3}) := by
  rfl

private lemma x_mul_x_mem_hom2 {R : Type*} {n : ℕ} [CommRing R] (i j : Fin n) :
    MvPolynomial.X i * MvPolynomial.X j ∈ MvPolynomial.homogeneousSubmodule (Fin n) R 2 := by
  rw [MvPolynomial.mem_homogeneousSubmodule]
  simpa using (MvPolynomial.isHomogeneous_X R i).mul (MvPolynomial.isHomogeneous_X R j)

private lemma x_sq_mem_hom2 {R : Type*} {n : ℕ} [CommRing R] (i : Fin n) :
    MvPolynomial.X i ^ 2 ∈ MvPolynomial.homogeneousSubmodule (Fin n) R 2 := by
  rw [sq]
  exact x_mul_x_mem_hom2 i i

private lemma eraseSign_eval {n : ℕ} (i : Fin n) (s : Finset (Fin n)) (u : ℤˣ)
    (h : (-1 : ℤˣ) ^ (s.filter (fun x ↦ x < i)).card = u) :
    TauCeti.ExteriorAlgebra.basisEraseSign i s = u := by
  rwa [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]

private lemma ι_mul_basis_eq_zero {R : Type*} {n : ℕ} [CommRing R]
    (i : Fin n) (s : Finset (Fin n)) (hi : i ∈ s) :
    ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i) *
      (Pi.basisFun R (Fin n)).ExteriorAlgebra s = 0 := by
  rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]

private lemma ι_mul_basis_eq_smul {R : Type*} {n : ℕ} [CommRing R]
    (i : Fin n) (s t : Finset (Fin n)) (u : ℤˣ)
    (hi : i ∉ s) (ht : insert i s = t)
    (hu : (-1 : ℤˣ) ^ (t.filter (fun x ↦ x < i)).card = u) :
    ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i) *
      (Pi.basisFun R (Fin n)).ExteriorAlgebra s =
      u • (Pi.basisFun R (Fin n)).ExteriorAlgebra t := by
  rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ht,
    eraseSign_eval i t u hu]

private lemma pair_basis_eq_mul {R : Type*} {n : ℕ} [CommRing R] {i j : Fin n} (hij : i < j) :
    (Pi.basisFun R (Fin n)).ExteriorAlgebra {i, j} =
      ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) i) *
        ExteriorAlgebra.ι R (Pi.basisFun R (Fin n) j) := by
  let b := Pi.basisFun R (Fin n)
  have hnot : i ∉ ({j} : Finset (Fin n)) := by simp [hij.ne]
  have hfilt : ({i, j} : Finset (Fin n)).filter (fun x ↦ x < i) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl) hlt
    · exact lt_irrefl _ hlt
    · exact not_lt_of_gt hij hlt
  have hmul := TauCeti.ExteriorAlgebra.ι_mul_basis b i {j}
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), TauCeti.ExteriorAlgebra.basis_singleton,
    TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilt,
    Finset.card_empty, pow_zero, one_smul] at hmul
  exact hmul.symm

/-- Every member of `sixParamPolyPoisson` belongs to `polyMultivectorPiece ℝ 4 2 2`. -/
theorem sixParamPolyPoisson_mem (C₄ C₇ C₁₀ C₁₄ C₃₇ C₄₀ : ℝ) :
    sixParamPolyPoisson C₄ C₇ C₁₀ C₁₄ C₃₇ C₄₀ ∈ polyMultivectorPiece ℝ 4 2 2 := by
  rw [sixParamPolyPoisson_def]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · refine tmul_mem_polyMultivectorPiece
      (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (x_mul_x_mem_hom2 0 3))
        (Submodule.smul_mem _ _ (x_mul_x_mem_hom2 1 3)))
        (Submodule.smul_mem _ _ (x_sq_mem_hom2 3)))
      (basis_mem_exteriorPower_of_card (by decide))
  · refine tmul_mem_polyMultivectorPiece
      (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (x_mul_x_mem_hom2 0 3))
        (Submodule.smul_mem _ _ (x_mul_x_mem_hom2 1 3)))
        (Submodule.smul_mem _ _ (x_sq_mem_hom2 3)))
      (basis_mem_exteriorPower_of_card (by decide))
  · refine tmul_mem_polyMultivectorPiece
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ (x_mul_x_mem_hom2 1 3))
        (Submodule.smul_mem _ _ (x_sq_mem_hom2 3)))
      (basis_mem_exteriorPower_of_card (by decide))
  · exact tmul_mem_polyMultivectorPiece
      (Submodule.smul_mem _ _ (x_sq_mem_hom2 3))
      (basis_mem_exteriorPower_of_card (by decide))

private lemma schouten_bivector_symm {R : Type*} {n : ℕ} [CommRing R]
    {A B : PolyMultivector R n}
    (hA : A ∈ polyMultivectorGrading R n 2)
    (hB : B ∈ polyMultivectorGrading R n 2) :
    polySchoutenBracket R n B A = polySchoutenBracket R n A B := by
  have hG := polySchoutenBracket_isGerstenhaberAlgebra R n
  rw [hG.skew hA hB]
  have hp : (((2 : ℤ) + -1) * ((2 : ℤ) + -1)).negOnePow = (-1 : ℤˣ) := by decide
  rw [hp, Units.neg_smul, one_smul, neg_neg]

private lemma schouten_pure_bivector_self {R : Type*} {n : ℕ} [CommRing R]
    {a c : Fin n} (hac : a < c) (f : MvPolynomial (Fin n) R) :
    polySchoutenBracket R n
      (f ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra {a, c})
      (f ⊗ₜ[R] (Pi.basisFun R (Fin n)).ExteriorAlgebra {a, c}) = 0 := by
  let b := Pi.basisFun R (Fin n)
  nth_rw 1 [pair_basis_eq_mul hac]
  rw [polySchoutenBracket_tmul_bivector_tmul_basis]
  have ha : ExteriorAlgebra.ι R (b a) * b.ExteriorAlgebra {a, c} = 0 :=
    ι_mul_basis_eq_zero a {a, c} (by simp)
  have hc : ExteriorAlgebra.ι R (b c) * b.ExteriorAlgebra {a, c} = 0 :=
    ι_mul_basis_eq_zero c {a, c} (by simp)
  rw [ha, hc, TensorProduct.tmul_zero, TensorProduct.tmul_zero, sub_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [← pair_basis_eq_mul hac]
  have her_a : ({a, c} : Finset (Fin n)).erase a = {c} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hxa, hxc⟩ ↦ hxc.resolve_left hxa, fun hxc ↦ ⟨hxc ▸ hac.ne.symm, Or.inr hxc⟩⟩
  have her_c : ({a, c} : Finset (Fin n)).erase c = {a} := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hxc, hxa⟩ ↦ hxa.resolve_right hxc, fun hxa ↦ ⟨hxa ▸ hac.ne, Or.inl hxa⟩⟩
  rcases Finset.mem_insert.mp hj with hja | hjc
  · subst hja
    rw [her_a, TauCeti.ExteriorAlgebra.basis_singleton, hc, TensorProduct.tmul_zero, smul_zero]
  · rw [Finset.mem_singleton.mp hjc, her_c, TauCeti.ExteriorAlgebra.basis_singleton, ha,
      TensorProduct.tmul_zero, smul_zero]

private lemma schouten_sum4_eq_two_smul {R : Type*} {n : ℕ} [CommRing R]
    {A₁ A₂ A₃ A₄ : PolyMultivector R n}
    (h₁ : A₁ ∈ polyMultivectorGrading R n 2) (h₂ : A₂ ∈ polyMultivectorGrading R n 2)
    (h₃ : A₃ ∈ polyMultivectorGrading R n 2) (h₄ : A₄ ∈ polyMultivectorGrading R n 2)
    (h11 : polySchoutenBracket R n A₁ A₁ = 0) (h22 : polySchoutenBracket R n A₂ A₂ = 0)
    (h33 : polySchoutenBracket R n A₃ A₃ = 0) (h44 : polySchoutenBracket R n A₄ A₄ = 0) :
    polySchoutenBracket R n (A₁ + A₂ + A₃ + A₄) (A₁ + A₂ + A₃ + A₄) =
      (2 : ℕ) •
        (polySchoutenBracket R n A₁ A₂ + polySchoutenBracket R n A₁ A₃ +
          polySchoutenBracket R n A₁ A₄ + polySchoutenBracket R n A₂ A₃ +
          polySchoutenBracket R n A₂ A₄ + polySchoutenBracket R n A₃ A₄) := by
  simp only [map_add, LinearMap.add_apply, h11, h22, h33, h44,
    schouten_bivector_symm h₁ h₂, schouten_bivector_symm h₁ h₃, schouten_bivector_symm h₁ h₄,
    schouten_bivector_symm h₂ h₃, schouten_bivector_symm h₂ h₄, schouten_bivector_symm h₃ h₄,
    two_nsmul]
  abel

private lemma schouten_pair_01_02 {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 4) R) :
    polySchoutenBracket R 4
        (f ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1})
        (g ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 2}) =
      (f * MvPolynomial.pderiv 0 g - g * MvPolynomial.pderiv 0 f) ⊗ₜ[R]
        (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1, 2} := by
  nth_rw 1 [pair_basis_eq_mul (by decide : (0 : Fin 4) < 1)]
  rw [polySchoutenBracket_tmul_bivector_tmul_basis,
    Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
    ← pair_basis_eq_mul (by decide : (0 : Fin 4) < 1),
    show ({0, 2} : Finset (Fin 4)).erase 0 = {2} by decide,
    show ({0, 2} : Finset (Fin 4)).erase 2 = {0} by decide,
    TauCeti.ExteriorAlgebra.basis_singleton, TauCeti.ExteriorAlgebra.basis_singleton,
    ι_mul_basis_eq_zero 0 {0, 2} (by decide),
    ι_mul_basis_eq_smul 1 {0, 2} {0, 1, 2} (-1) (by decide) (by decide) (by decide),
    ι_mul_basis_eq_smul 2 {0, 1} {0, 1, 2} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_zero 0 {0, 1} (by decide),
    eraseSign_eval 0 {0, 2} 1 (by decide),
    eraseSign_eval 2 {0, 2} (-1) (by decide)]
  simp only [Units.neg_smul, one_smul, TensorProduct.tmul_zero, TensorProduct.tmul_neg,
    TensorProduct.sub_tmul, smul_zero, add_zero, zero_sub, neg_neg]

private lemma schouten_pair_01_12 {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 4) R) :
    polySchoutenBracket R 4
        (f ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1})
        (g ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {1, 2}) =
      (f * MvPolynomial.pderiv 1 g - g * MvPolynomial.pderiv 1 f) ⊗ₜ[R]
        (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1, 2} := by
  nth_rw 1 [pair_basis_eq_mul (by decide : (0 : Fin 4) < 1)]
  rw [polySchoutenBracket_tmul_bivector_tmul_basis,
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
    ← pair_basis_eq_mul (by decide : (0 : Fin 4) < 1),
    show ({1, 2} : Finset (Fin 4)).erase 1 = {2} by decide,
    show ({1, 2} : Finset (Fin 4)).erase 2 = {1} by decide,
    TauCeti.ExteriorAlgebra.basis_singleton, TauCeti.ExteriorAlgebra.basis_singleton,
    ι_mul_basis_eq_smul 0 {1, 2} {0, 1, 2} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_zero 1 {1, 2} (by decide),
    ι_mul_basis_eq_smul 2 {0, 1} {0, 1, 2} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_zero 1 {0, 1} (by decide),
    eraseSign_eval 1 {1, 2} 1 (by decide),
    eraseSign_eval 2 {1, 2} (-1) (by decide)]
  simp only [one_smul, TensorProduct.tmul_zero, TensorProduct.sub_tmul,
    smul_zero, add_zero, sub_zero]

private lemma schouten_pair_01_23 {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 4) R) :
    polySchoutenBracket R 4
        (f ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1})
        (g ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {2, 3}) =
      ((f * MvPolynomial.pderiv 1 g) ⊗ₜ[R]
          (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 2, 3}) -
        ((f * MvPolynomial.pderiv 0 g) ⊗ₜ[R]
          (Pi.basisFun R (Fin 4)).ExteriorAlgebra {1, 2, 3}) -
        ((g * MvPolynomial.pderiv 2 f) ⊗ₜ[R]
          (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1, 3}) +
        ((g * MvPolynomial.pderiv 3 f) ⊗ₜ[R]
          (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1, 2}) := by
  nth_rw 1 [pair_basis_eq_mul (by decide : (0 : Fin 4) < 1)]
  rw [polySchoutenBracket_tmul_bivector_tmul_basis,
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    ← pair_basis_eq_mul (by decide : (0 : Fin 4) < 1),
    show ({2, 3} : Finset (Fin 4)).erase 2 = {3} by decide,
    show ({2, 3} : Finset (Fin 4)).erase 3 = {2} by decide,
    TauCeti.ExteriorAlgebra.basis_singleton, TauCeti.ExteriorAlgebra.basis_singleton,
    ι_mul_basis_eq_smul 0 {2, 3} {0, 2, 3} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_smul 1 {2, 3} {1, 2, 3} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_smul 3 {0, 1} {0, 1, 3} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_smul 2 {0, 1} {0, 1, 2} 1 (by decide) (by decide) (by decide),
    eraseSign_eval 2 {2, 3} 1 (by decide),
    eraseSign_eval 3 {2, 3} (-1) (by decide)]
  simp only [Units.neg_smul, one_smul]
  abel

private lemma schouten_pair_02_12 {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 4) R) :
    polySchoutenBracket R 4
        (f ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 2})
        (g ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {1, 2}) =
      (f * MvPolynomial.pderiv 2 g - g * MvPolynomial.pderiv 2 f) ⊗ₜ[R]
        (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1, 2} := by
  nth_rw 1 [pair_basis_eq_mul (by decide : (0 : Fin 4) < 2)]
  rw [polySchoutenBracket_tmul_bivector_tmul_basis,
    Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
    ← pair_basis_eq_mul (by decide : (0 : Fin 4) < 2),
    show ({1, 2} : Finset (Fin 4)).erase 1 = {2} by decide,
    show ({1, 2} : Finset (Fin 4)).erase 2 = {1} by decide,
    TauCeti.ExteriorAlgebra.basis_singleton, TauCeti.ExteriorAlgebra.basis_singleton,
    ι_mul_basis_eq_smul 0 {1, 2} {0, 1, 2} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_zero 2 {1, 2} (by decide),
    ι_mul_basis_eq_zero 2 {0, 2} (by decide),
    ι_mul_basis_eq_smul 1 {0, 2} {0, 1, 2} (-1) (by decide) (by decide) (by decide),
    eraseSign_eval 1 {1, 2} 1 (by decide),
    eraseSign_eval 2 {1, 2} (-1) (by decide)]
  simp only [Units.neg_smul, one_smul, TensorProduct.tmul_zero, TensorProduct.tmul_neg,
    TensorProduct.sub_tmul, smul_zero, zero_add, sub_zero, neg_neg]

private lemma schouten_pair_02_23 {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 4) R) :
    polySchoutenBracket R 4
        (f ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 2})
        (g ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {2, 3}) =
      (f * MvPolynomial.pderiv 2 g - g * MvPolynomial.pderiv 2 f) ⊗ₜ[R]
        (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 2, 3} := by
  nth_rw 1 [pair_basis_eq_mul (by decide : (0 : Fin 4) < 2)]
  rw [polySchoutenBracket_tmul_bivector_tmul_basis,
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    ← pair_basis_eq_mul (by decide : (0 : Fin 4) < 2),
    show ({2, 3} : Finset (Fin 4)).erase 2 = {3} by decide,
    show ({2, 3} : Finset (Fin 4)).erase 3 = {2} by decide,
    TauCeti.ExteriorAlgebra.basis_singleton, TauCeti.ExteriorAlgebra.basis_singleton,
    ι_mul_basis_eq_smul 0 {2, 3} {0, 2, 3} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_zero 2 {2, 3} (by decide),
    ι_mul_basis_eq_smul 3 {0, 2} {0, 2, 3} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_zero 2 {0, 2} (by decide),
    eraseSign_eval 2 {2, 3} 1 (by decide),
    eraseSign_eval 3 {2, 3} (-1) (by decide)]
  simp only [one_smul, TensorProduct.tmul_zero, TensorProduct.sub_tmul,
    smul_zero, add_zero, sub_zero]

private lemma schouten_pair_12_23 {R : Type*} [CommRing R]
    (f g : MvPolynomial (Fin 4) R) :
    polySchoutenBracket R 4
        (f ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {1, 2})
        (g ⊗ₜ[R] (Pi.basisFun R (Fin 4)).ExteriorAlgebra {2, 3}) =
      (f * MvPolynomial.pderiv 2 g - g * MvPolynomial.pderiv 2 f) ⊗ₜ[R]
        (Pi.basisFun R (Fin 4)).ExteriorAlgebra {1, 2, 3} := by
  nth_rw 1 [pair_basis_eq_mul (by decide : (1 : Fin 4) < 2)]
  rw [polySchoutenBracket_tmul_bivector_tmul_basis,
    Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
    ← pair_basis_eq_mul (by decide : (1 : Fin 4) < 2),
    show ({2, 3} : Finset (Fin 4)).erase 2 = {3} by decide,
    show ({2, 3} : Finset (Fin 4)).erase 3 = {2} by decide,
    TauCeti.ExteriorAlgebra.basis_singleton, TauCeti.ExteriorAlgebra.basis_singleton,
    ι_mul_basis_eq_smul 1 {2, 3} {1, 2, 3} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_zero 2 {2, 3} (by decide),
    ι_mul_basis_eq_smul 3 {1, 2} {1, 2, 3} 1 (by decide) (by decide) (by decide),
    ι_mul_basis_eq_zero 2 {1, 2} (by decide),
    eraseSign_eval 2 {2, 3} 1 (by decide),
    eraseSign_eval 3 {2, 3} (-1) (by decide)]
  simp only [one_smul, TensorProduct.tmul_zero, TensorProduct.sub_tmul,
    smul_zero, add_zero, sub_zero]

/-- Poisson integrability `[π, π]_S = 0` for the 6-parameter family `sixParamPolyPoisson` whenever
`C₄ ≠ 0`. -/
theorem sixParamPolyPoisson_schouten_self {C₄ : ℝ} (C₇ C₁₀ C₁₄ C₃₇ C₄₀ : ℝ) (hC₄ : C₄ ≠ 0) :
    polySchoutenBracket ℝ 4 (sixParamPolyPoisson C₄ C₇ C₁₀ C₁₄ C₃₇ C₄₀)
      (sixParamPolyPoisson C₄ C₇ C₁₀ C₁₄ C₃₇ C₄₀) = 0 := by
  let C₁₇ := C₇ * (C₁₄ - C₃₇) / C₄
  let C₂₀ := -(C₇ * C₄₀ - C₁₀ * C₁₄ + C₁₀ * C₃₇) / C₄
  let f₀₁ : MvPolynomial (Fin 4) ℝ :=
    C₄ • (MvPolynomial.X 0 * MvPolynomial.X 3) +
      C₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) + C₁₀ • MvPolynomial.X 3 ^ 2
  let f₀₂ : MvPolynomial (Fin 4) ℝ :=
    C₁₄ • (MvPolynomial.X 0 * MvPolynomial.X 3) +
      C₁₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) + C₂₀ • MvPolynomial.X 3 ^ 2
  let f₁₂ : MvPolynomial (Fin 4) ℝ :=
    C₃₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) + C₄₀ • MvPolynomial.X 3 ^ 2
  let f₂₃ : MvPolynomial (Fin 4) ℝ := -C₃₇ • MvPolynomial.X 3 ^ 2
  have hg₀₁ : f₀₁ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1} ∈
      polyMultivectorGrading ℝ 4 2 :=
    tmul_mem_polyMultivectorGrading f₀₁ (basis_mem_exteriorPower_of_card (by decide))
  have hg₀₂ : f₀₂ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2} ∈
      polyMultivectorGrading ℝ 4 2 :=
    tmul_mem_polyMultivectorGrading f₀₂ (basis_mem_exteriorPower_of_card (by decide))
  have hg₁₂ : f₁₂ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2} ∈
      polyMultivectorGrading ℝ 4 2 :=
    tmul_mem_polyMultivectorGrading f₁₂ (basis_mem_exteriorPower_of_card (by decide))
  have hg₂₃ : f₂₃ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2, 3} ∈
      polyMultivectorGrading ℝ 4 2 :=
    tmul_mem_polyMultivectorGrading f₂₃ (basis_mem_exteriorPower_of_card (by decide))
  change polySchoutenBracket ℝ 4
    ((f₀₁ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1}) +
      (f₀₂ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2}) +
      (f₁₂ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2}) +
      (f₂₃ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2, 3}))
    ((f₀₁ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1}) +
      (f₀₂ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2}) +
      (f₁₂ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2}) +
      (f₂₃ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2, 3})) = 0
  rw [schouten_sum4_eq_two_smul hg₀₁ hg₀₂ hg₁₂ hg₂₃
      (schouten_pure_bivector_self (by decide) f₀₁)
      (schouten_pure_bivector_self (by decide) f₀₂)
      (schouten_pure_bivector_self (by decide) f₁₂)
      (schouten_pure_bivector_self (by decide) f₂₃),
    schouten_pair_01_02, schouten_pair_01_12, schouten_pair_01_23,
    schouten_pair_02_12, schouten_pair_02_23, schouten_pair_12_23]
  have hd₀_01 : MvPolynomial.pderiv 0 f₀₁ = C₄ • MvPolynomial.X 3 := by
    simp [f₀₁, Derivation.leibniz]
  have hd₁_01 : MvPolynomial.pderiv 1 f₀₁ = C₇ • MvPolynomial.X 3 := by
    simp [f₀₁, Derivation.leibniz]
  have hd₂_01 : MvPolynomial.pderiv 2 f₀₁ = 0 := by
    simp [f₀₁, Derivation.leibniz]
  have hd₃_01 : MvPolynomial.pderiv 3 f₀₁ =
      C₄ • MvPolynomial.X 0 + C₇ • MvPolynomial.X 1 + (2 * C₁₀) • MvPolynomial.X 3 := by
    simp [f₀₁, Derivation.leibniz, Algebra.smul_def, map_ofNat]
    ring
  have hd₀_02 : MvPolynomial.pderiv 0 f₀₂ = C₁₄ • MvPolynomial.X 3 := by
    simp [f₀₂, Derivation.leibniz]
  have hd₂_02 : MvPolynomial.pderiv 2 f₀₂ = 0 := by
    simp [f₀₂, Derivation.leibniz]
  have hd₁_12 : MvPolynomial.pderiv 1 f₁₂ = C₃₇ • MvPolynomial.X 3 := by
    simp [f₁₂, Derivation.leibniz]
  have hd₂_12 : MvPolynomial.pderiv 2 f₁₂ = 0 := by
    simp [f₁₂, Derivation.leibniz]
  have hd₀_23 : MvPolynomial.pderiv 0 f₂₃ = 0 := by
    simp [f₂₃]
  have hd₁_23 : MvPolynomial.pderiv 1 f₂₃ = 0 := by
    simp [f₂₃]
  have hd₂_23 : MvPolynomial.pderiv 2 f₂₃ = 0 := by
    simp [f₂₃]
  rw [hd₀_01, hd₁_01, hd₂_01, hd₃_01, hd₀_02, hd₂_02, hd₁_12, hd₂_12, hd₀_23, hd₁_23, hd₂_23]
  simp only [mul_zero, TensorProduct.zero_tmul, sub_zero, add_zero, zero_add]
  rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
  have h17 : C₁₇ * C₄ = C₇ * (C₁₄ - C₃₇) := div_mul_cancel₀ _ hC₄
  have h20 : C₂₀ * C₄ = -(C₇ * C₄₀ - C₁₀ * C₁₄ + C₁₀ * C₃₇) := div_mul_cancel₀ _ hC₄
  have h17C : (MvPolynomial.C C₁₇ : MvPolynomial (Fin 4) ℝ) * MvPolynomial.C C₄ =
      MvPolynomial.C C₇ * (MvPolynomial.C C₁₄ - MvPolynomial.C C₃₇) := by
    rw [← map_mul, h17]
    simp
  have h20C : (MvPolynomial.C C₂₀ : MvPolynomial (Fin 4) ℝ) * MvPolynomial.C C₄ =
      -(MvPolynomial.C C₇ * MvPolynomial.C C₄₀ -
        MvPolynomial.C C₁₀ * MvPolynomial.C C₁₄ +
        MvPolynomial.C C₁₀ * MvPolynomial.C C₃₇) := by
    rw [← map_mul, h20]
    simp
  have hpoly :
      (f₀₁ * (C₁₄ • MvPolynomial.X 3) - f₀₂ * (C₄ • MvPolynomial.X 3) +
            (f₀₁ * (C₃₇ • MvPolynomial.X 3) - f₁₂ * (C₇ • MvPolynomial.X 3))) +
          f₂₃ * (C₄ • MvPolynomial.X 0 + C₇ • MvPolynomial.X 1 +
            (2 * C₁₀) • MvPolynomial.X 3) = 0 := by
    have hpoly_eq :
        (f₀₁ * (C₁₄ • MvPolynomial.X 3) - f₀₂ * (C₄ • MvPolynomial.X 3) +
              (f₀₁ * (C₃₇ • MvPolynomial.X 3) - f₁₂ * (C₇ • MvPolynomial.X 3))) +
            f₂₃ * (C₄ • MvPolynomial.X 0 + C₇ • MvPolynomial.X 1 +
              (2 * C₁₀) • MvPolynomial.X 3) =
          ((MvPolynomial.C C₁₇ * MvPolynomial.C C₄ -
              MvPolynomial.C C₇ * (MvPolynomial.C C₁₄ - MvPolynomial.C C₃₇)) *
            (-MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2)) +
          ((MvPolynomial.C C₂₀ * MvPolynomial.C C₄ +
              (MvPolynomial.C C₇ * MvPolynomial.C C₄₀ -
                MvPolynomial.C C₁₀ * MvPolynomial.C C₁₄ +
                MvPolynomial.C C₁₀ * MvPolynomial.C C₃₇)) *
            (-MvPolynomial.X 3 ^ 3)) := by
      dsimp [f₀₁, f₀₂, f₁₂, f₂₃]
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_neg, map_mul, map_ofNat]
      ring
    rw [hpoly_eq, h17C, h20C]
    ring
  rw [hpoly, TensorProduct.zero_tmul, smul_zero]

/-- The 1-parameter `2`-homogeneous target Poisson bivector on `ℝ⁴` obtained by setting
`C₄ = C₃₇ = 1` and `C₁₀ = C₁₄ = C₄₀ = 0`:
`π = (x₁ + C₇ x₂) x₄ y₁ ∧ y₂ - C₇ x₂ x₄ y₁ ∧ y₃ + x₂ x₄ y₂ ∧ y₃ - x₄² y₃ ∧ y₄`. -/
noncomputable def targetPolyPoisson (C₇ : ℝ) : PolyMultivector ℝ 4 :=
  let b := Pi.basisFun ℝ (Fin 4)
  (((MvPolynomial.X 0 + C₇ • MvPolynomial.X 1) * MvPolynomial.X 3) ⊗ₜ[ℝ]
      b.ExteriorAlgebra {0, 1}) -
    ((C₇ • (MvPolynomial.X 1 * MvPolynomial.X 3)) ⊗ₜ[ℝ] b.ExteriorAlgebra {0, 2}) +
    ((MvPolynomial.X 1 * MvPolynomial.X 3) ⊗ₜ[ℝ] b.ExteriorAlgebra {1, 2}) -
    ((MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {2, 3})

/-- Definitional expansion of `targetPolyPoisson`. -/
theorem targetPolyPoisson_def (C₇ : ℝ) :
    targetPolyPoisson C₇ =
      let b := Pi.basisFun ℝ (Fin 4)
      (((MvPolynomial.X 0 + C₇ • MvPolynomial.X 1) * MvPolynomial.X 3) ⊗ₜ[ℝ]
          b.ExteriorAlgebra {0, 1}) -
        ((C₇ • (MvPolynomial.X 1 * MvPolynomial.X 3)) ⊗ₜ[ℝ] b.ExteriorAlgebra {0, 2}) +
        ((MvPolynomial.X 1 * MvPolynomial.X 3) ⊗ₜ[ℝ] b.ExteriorAlgebra {1, 2}) -
        ((MvPolynomial.X 3 ^ 2) ⊗ₜ[ℝ] b.ExteriorAlgebra {2, 3}) := by
  rfl

/-- `targetPolyPoisson C₇` coincides with the specialization
`sixParamPolyPoisson 1 C₇ 0 0 1 0`. -/
theorem targetPolyPoisson_eq_sixParamPolyPoisson (C₇ : ℝ) :
    targetPolyPoisson C₇ = sixParamPolyPoisson 1 C₇ 0 0 1 0 := by
  rw [targetPolyPoisson_def, sixParamPolyPoisson_def]
  have hp1 : ((MvPolynomial.X 0 + C₇ • MvPolynomial.X 1) * MvPolynomial.X 3 :
        MvPolynomial (Fin 4) ℝ) =
      (1 : ℝ) • (MvPolynomial.X 0 * MvPolynomial.X 3) +
        C₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) +
        (0 : ℝ) • MvPolynomial.X 3 ^ 2 := by
    simp [add_mul]
  have hp2 : -(C₇ • (MvPolynomial.X 1 * MvPolynomial.X 3) : MvPolynomial (Fin 4) ℝ) =
      (0 : ℝ) • (MvPolynomial.X 0 * MvPolynomial.X 3) +
        (C₇ * ((0 : ℝ) - 1) / 1) • (MvPolynomial.X 1 * MvPolynomial.X 3) +
        (-(C₇ * (0 : ℝ) - 0 * 0 + 0 * 1) / 1 : ℝ) • MvPolynomial.X 3 ^ 2 := by
    simp
  have hp3 : (MvPolynomial.X 1 * MvPolynomial.X 3 : MvPolynomial (Fin 4) ℝ) =
      (1 : ℝ) • (MvPolynomial.X 1 * MvPolynomial.X 3) + (0 : ℝ) • MvPolynomial.X 3 ^ 2 := by
    simp
  have hp4 : -(MvPolynomial.X 3 ^ 2 : MvPolynomial (Fin 4) ℝ) =
      (-1 : ℝ) • MvPolynomial.X 3 ^ 2 := by
    simp
  rw [sub_eq_add_neg, sub_eq_add_neg, ← TensorProduct.neg_tmul, ← TensorProduct.neg_tmul]
  dsimp only []
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact congrArg (fun p : MvPolynomial (Fin 4) ℝ ↦
      p ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1}) hp1
  · exact congrArg (fun p : MvPolynomial (Fin 4) ℝ ↦
      p ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2}) hp2
  · exact congrArg (fun p : MvPolynomial (Fin 4) ℝ ↦
      p ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2}) hp3
  · exact congrArg (fun p : MvPolynomial (Fin 4) ℝ ↦
      p ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2, 3}) hp4

/-- `targetPolyPoisson C₇` lies in `polyMultivectorPiece ℝ 4 2 2` for every `C₇ : ℝ`. -/
theorem targetPolyPoisson_mem (C₇ : ℝ) :
    targetPolyPoisson C₇ ∈ polyMultivectorPiece ℝ 4 2 2 := by
  rw [targetPolyPoisson_eq_sixParamPolyPoisson]
  exact sixParamPolyPoisson_mem 1 C₇ 0 0 1 0

/-- Poisson integrability `[π, π]_S = 0` for `targetPolyPoisson C₇` across all `C₇ : ℝ`. -/
@[simp, grind =]
theorem targetPolyPoisson_schouten_self (C₇ : ℝ) :
    polySchoutenBracket ℝ 4 (targetPolyPoisson C₇) (targetPolyPoisson C₇) = 0 := by
  rw [targetPolyPoisson_eq_sixParamPolyPoisson]
  exact sixParamPolyPoisson_schouten_self C₇ 0 0 1 0 one_ne_zero

private lemma basis_pair_mul_zero_of_mem {R : Type*} {n : ℕ} [CommRing R]
    {a c : Fin n} (hac : a < c) (s : Finset (Fin n)) (h : a ∈ s ∨ c ∈ s) :
    (Pi.basisFun R (Fin n)).ExteriorAlgebra {a, c} *
      (Pi.basisFun R (Fin n)).ExteriorAlgebra s = 0 := by
  rw [pair_basis_eq_mul hac, mul_assoc]
  rcases h with ha | hc
  · by_cases hcs : c ∈ s
    · rw [ι_mul_basis_eq_zero c s hcs, mul_zero]
    · rw [TauCeti.ExteriorAlgebra.ι_mul_basis, ite_eq_right_iff.mpr (fun hc' ↦ absurd hc' hcs),
        mul_smul_comm, ι_mul_basis_eq_zero a (insert c s) (Finset.mem_insert_of_mem ha),
        smul_zero]
  · rw [ι_mul_basis_eq_zero c s hc, mul_zero]

private lemma basis_01_mul_23 {R : Type*} [CommRing R] :
    (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1} *
      (Pi.basisFun R (Fin 4)).ExteriorAlgebra {2, 3} =
      (Pi.basisFun R (Fin 4)).ExteriorAlgebra Finset.univ := by
  rw [pair_basis_eq_mul (by decide : (0 : Fin 4) < 1), mul_assoc,
    ι_mul_basis_eq_smul 1 {2, 3} {1, 2, 3} 1 (by decide) (by decide) (by decide), one_smul,
    ι_mul_basis_eq_smul 0 {1, 2, 3} Finset.univ 1 (by decide) (by decide) (by decide), one_smul]

private lemma basis_23_mul_01 {R : Type*} [CommRing R] :
    (Pi.basisFun R (Fin 4)).ExteriorAlgebra {2, 3} *
      (Pi.basisFun R (Fin 4)).ExteriorAlgebra {0, 1} =
      (Pi.basisFun R (Fin 4)).ExteriorAlgebra Finset.univ := by
  rw [pair_basis_eq_mul (by decide : (2 : Fin 4) < 3), mul_assoc,
    ι_mul_basis_eq_smul 3 {0, 1} {0, 1, 3} 1 (by decide) (by decide) (by decide), one_smul,
    ι_mul_basis_eq_smul 2 {0, 1, 3} Finset.univ 1 (by decide) (by decide) (by decide), one_smul]

/-- Exterior square `π ∧ π` of `targetPolyPoisson C₇`:
`targetPolyPoisson C₇ * targetPolyPoisson C₇ = (-2 • ((X 0 + C₇ • X 1) * X 3 ^ 3)) ⊗ₜ y_{0123}`
for all `C₇ : ℝ`. -/
theorem targetPolyPoisson_mul_self (C₇ : ℝ) :
    targetPolyPoisson C₇ * targetPolyPoisson C₇ =
      (-2 • ((MvPolynomial.X 0 + C₇ • MvPolynomial.X 1) * MvPolynomial.X 3 ^ 3)) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ := by
  let p₁ : MvPolynomial (Fin 4) ℝ := (MvPolynomial.X 0 + C₇ • MvPolynomial.X 1) * MvPolynomial.X 3
  let p₂ : MvPolynomial (Fin 4) ℝ := -(C₇ • (MvPolynomial.X 1 * MvPolynomial.X 3))
  let p₃ : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1 * MvPolynomial.X 3
  let p₄ : MvPolynomial (Fin 4) ℝ := -(MvPolynomial.X 3 ^ 2)
  have htarget : targetPolyPoisson C₇ =
      (p₁ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 1}) +
        (p₂ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {0, 2}) +
        (p₃ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {1, 2}) +
        (p₄ ⊗ₜ[ℝ] (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra {2, 3}) := by
    rw [targetPolyPoisson_def, sub_eq_add_neg, sub_eq_add_neg, ← TensorProduct.neg_tmul,
      ← TensorProduct.neg_tmul]
  rw [htarget]
  have z01_01 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (0 : Fin 4) < 1) {0, 1}
    (Or.inl (by decide))
  have z01_02 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (0 : Fin 4) < 1) {0, 2}
    (Or.inl (by decide))
  have z01_12 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (0 : Fin 4) < 1) {1, 2}
    (Or.inr (by decide))
  have z02_01 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (0 : Fin 4) < 2) {0, 1}
    (Or.inl (by decide))
  have z02_02 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (0 : Fin 4) < 2) {0, 2}
    (Or.inl (by decide))
  have z02_12 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (0 : Fin 4) < 2) {1, 2}
    (Or.inr (by decide))
  have z02_23 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (0 : Fin 4) < 2) {2, 3}
    (Or.inr (by decide))
  have z12_01 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (1 : Fin 4) < 2) {0, 1}
    (Or.inl (by decide))
  have z12_02 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (1 : Fin 4) < 2) {0, 2}
    (Or.inr (by decide))
  have z12_12 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (1 : Fin 4) < 2) {1, 2}
    (Or.inl (by decide))
  have z12_23 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (1 : Fin 4) < 2) {2, 3}
    (Or.inr (by decide))
  have z23_02 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (2 : Fin 4) < 3) {0, 2}
    (Or.inl (by decide))
  have z23_12 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (2 : Fin 4) < 3) {1, 2}
    (Or.inl (by decide))
  have z23_23 := basis_pair_mul_zero_of_mem (R := ℝ) (by decide : (2 : Fin 4) < 3) {2, 3}
    (Or.inl (by decide))
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]
  rw [z01_01, z01_02, z01_12, z02_01, z02_02, z02_12, z02_23,
    z12_01, z12_02, z12_12, z12_23, z23_02, z23_12, z23_23,
    basis_01_mul_23, basis_23_mul_01]
  simp only [TensorProduct.tmul_zero, add_zero, zero_add]
  rw [← TensorProduct.add_tmul]
  congr 1
  dsimp [p₁, p₄]
  simp only [Algebra.smul_def, map_neg, map_ofNat]
  ring

/-- Combined confirmation for `targetPolyPoisson C₇` across all `C₇ : ℝ`:
`[π, π]_S = 0` and `π ∧ π = -2 (x₁ + C₇ x₂) x₄³ y₁ ∧ y₂ ∧ y₃ ∧ y₄`. -/
theorem targetPolyPoisson_schouten_and_mul_self (C₇ : ℝ) :
    polySchoutenBracket ℝ 4 (targetPolyPoisson C₇) (targetPolyPoisson C₇) = 0 ∧
      targetPolyPoisson C₇ * targetPolyPoisson C₇ =
        (-2 • ((MvPolynomial.X 0 + C₇ • MvPolynomial.X 1) * MvPolynomial.X 3 ^ 3)) ⊗ₜ[ℝ]
          (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ :=
  ⟨targetPolyPoisson_schouten_self C₇, targetPolyPoisson_mul_self C₇⟩

/-- `targetPolyPoisson C₇ * targetPolyPoisson C₇ ≠ 0` for every `C₇ : ℝ` (generic rank `4`). -/
theorem targetPolyPoisson_mul_self_ne_zero (C₇ : ℝ) :
    targetPolyPoisson C₇ * targetPolyPoisson C₇ ≠ 0 := by
  let b := Pi.basisFun ℝ (Fin 4)
  let φ : PolyMultivector ℝ 4 →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
    TensorProduct.AlgebraTensorModule.lift
      (LinearMap.mk₂ ℝ
        (fun f U ↦
          ExteriorAlgebra.exteriorPairing ℝ (Fin 4 → ℝ)
            (b.dualBasis.ExteriorAlgebra Finset.univ) U • f)
        (fun _ _ _ ↦ smul_add _ _ _)
        (fun r f U ↦ by rw [smul_comm])
        (fun f U₁ U₂ ↦ by simp [add_smul])
        (fun r f U ↦ by simp [mul_smul]))
  intro h0
  have hφ : φ (targetPolyPoisson C₇ * targetPolyPoisson C₇) = 0 := by rw [h0, map_zero]
  rw [targetPolyPoisson_mul_self] at hφ
  have hpair :
      φ ((-2 • ((MvPolynomial.X 0 + C₇ • MvPolynomial.X 1) * MvPolynomial.X 3 ^ 3)) ⊗ₜ[ℝ]
        (Pi.basisFun ℝ (Fin 4)).ExteriorAlgebra Finset.univ) =
      -2 • ((MvPolynomial.X 0 + C₇ • MvPolynomial.X 1) * MvPolynomial.X 3 ^ 3) := by
    dsimp [φ, b]
    rw [ExteriorAlgebra.exteriorPairing_basis, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      one_smul]
  rw [hpair] at hφ
  have hval := congrArg (MvPolynomial.eval ![1, 0, 0, 1]) hφ
  simp only [Algebra.smul_def, map_mul, map_add, map_pow, map_neg, map_ofNat, map_zero,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hval
  have hx3 : (![(1 : ℝ), 0, 0, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  rw [hx3] at hval
  norm_num at hval

end Papers.arxiv_2306_17409

