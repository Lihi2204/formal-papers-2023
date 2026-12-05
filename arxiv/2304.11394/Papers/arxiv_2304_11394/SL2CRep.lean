module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.SU2.ClebschGordan
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2304_11394.Spacetime
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational.SpecialLinear
public import TauCeti.RepresentationTheory.ClassicalGroups.TensorPower.Form
public import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
public import TauCeti.RepresentationTheory.SU2.HolomorphicExtension
public import TauCeti.RepresentationTheory.SU2.Weight

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.SU2.Irreducible

/-!
# Finite-Dimensional `(A, B)` Representations of `SL(2, ℂ)`

This module constructs the finite-dimensional irreducible representations `D^{A, B}` of
`SL(2, ℂ)` (parametrized by doubled spins `d₁ = 2A`, `d₂ = 2B` in `ℕ`) on canonical symmetric-power
carriers, proves their unitarity on `SU(2)`, establishes the conjugate-transpose and
swap-intertwiner identities (`Ω_{CD}`), and records the Clebsch–Gordan selection rule.

## Main declarations

* `conjTransposeSL`, `conjTransposeInvSL`: the conjugate-transpose and conjugate-inverse
  automorphisms of `SL(2, ℂ)`.
* `symPowerHermForm`, `unitaryWeightBasis`: the `SL(2, ℂ)`-contravariant Hermitian form on
  `Sym[ℂ]^d(Fin 2 → ℂ)` and its orthonormal weight basis.
* `repSpinMatrix`, `repSpin`: the unitary spin-`d/2` matrix and linear representation of
  `SL(2, ℂ)`, restricting on `SU(2)` to `TauCeti.SU2.symPower d`.
* `repABMatrix`: the `(A, B) = (d₁/2, d₂/2)` representation `D^{d₁/2, d₂/2}` of
  `SL(2, ℂ)` on `Fin (d₁ + 1) × Fin (d₂ + 1)`, with conjugate-transpose law, `SU(2)` unitarity,
  and `(0, j)` vs `(j, 0)` duality.
* `swapIntertwiner`: the tensor-factor swap matrix `Ω_{CD}` satisfying
  `repABMatrix d₂ d₁ (conjTransposeInvSL A) * swapIntertwiner d₁ d₂ =
    swapIntertwiner d₁ d₂ * repABMatrix d₁ d₂ A`.
* `IsClebschGordanHalfInt`, `IsAdmissibleGammaDegree`: Clebsch–Gordan admissibility conditions
  governing the spin-sum and generalized gamma-matrix decompositions.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 1 (`L148–L192`): `SL(2, ℂ)` finite-dimensional representations `D^{AB}` and
    `SU(2)` restriction `D^{(j)}`.
  * Section 2.1 (`L309–L356`): Clebsch–Gordan decomposition `(A, B) ⊗ (D, C)` and admissibility
    condition `\eqref{ABCDK}`.
  * Section 3 (`L557–L574`): `SU(2)`-invariant subspace decomposition of `(A, B) ⊗ (D, C)`.
  * Section 4.1 (`L882–L958`): factor-swap intertwiner `Ω_{CD}` and identity
    `D^{0, j}(Λ) = D^{j, 0}(Λ)^{-†}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate Kronecker TensorProduct

namespace Papers.arxiv_2304_11394

/-! ### 1. Conjugate-Transpose and Conjugate-Inverse Automorphisms of `SL(2, ℂ)` -/

/-- The conjugate-transpose map `A ↦ Aᴴ` on `SL(2, ℂ)`. -/
@[expose] def conjTransposeSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨(A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ, by
    rw [Matrix.det_conjTranspose, Matrix.SpecialLinearGroup.det_coe, star_one]⟩

@[simp]
theorem coe_conjTransposeSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (conjTransposeSL A : Matrix (Fin 2) (Fin 2) ℂ) = (A : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := rfl

@[simp]
theorem conjTransposeSL_one : conjTransposeSL 1 = 1 := by
  ext i j; simp [conjTransposeSL]

@[simp]
theorem conjTransposeSL_conjTransposeSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    conjTransposeSL (conjTransposeSL A) = A := by
  ext i j; simp [conjTransposeSL]

theorem conjTransposeSL_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    conjTransposeSL (A * B) = conjTransposeSL B * conjTransposeSL A := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_conjTransposeSL, coe_conjTransposeSL,
    coe_conjTransposeSL]
  exact Matrix.conjTranspose_mul A.1 B.1

/-- The conjugate-inverse group homomorphism `A ↦ (Aᴴ)⁻¹` on `SL(2, ℂ)`. -/
@[expose] def conjTransposeInvSL :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun A := (conjTransposeSL A)⁻¹
  map_one' := by simp
  map_mul' A B := by
    simp only [conjTransposeSL_mul, _root_.mul_inv_rev]

/-- Evaluation formula for `conjTransposeInvSL`. -/
theorem conjTransposeInvSL_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    conjTransposeInvSL A = (conjTransposeSL A)⁻¹ := rfl

@[simp]
theorem conjTransposeInvSL_conjTransposeInvSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    conjTransposeInvSL (conjTransposeInvSL A) = A := by
  have hcomm : ∀ B : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      conjTransposeSL B⁻¹ = (conjTransposeSL B)⁻¹ := by
    intro B
    apply mul_left_cancel (a := conjTransposeSL B)
    rw [← conjTransposeSL_mul, inv_mul_cancel, conjTransposeSL_one, mul_inv_cancel]
  simp only [conjTransposeInvSL_apply, hcomm, conjTransposeSL_conjTransposeSL, inv_inv]

@[simp]
theorem conjTransposeSL_conjTransposeInvSL (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    conjTransposeSL (conjTransposeInvSL A) = A⁻¹ := by
  have hcomm : conjTransposeSL (conjTransposeSL A)⁻¹ =
      (conjTransposeSL (conjTransposeSL A))⁻¹ := by
    apply mul_left_cancel (a := conjTransposeSL (conjTransposeSL A))
    rw [← conjTransposeSL_mul, inv_mul_cancel, conjTransposeSL_one, mul_inv_cancel]
  rw [conjTransposeInvSL_apply, hcomm, conjTransposeSL_conjTransposeSL]

@[simp]
theorem conjTransposeInvSL_toSL (U : TauCeti.SU2) :
    conjTransposeInvSL (Matrix.specialUnitaryGroup.toSL U) =
      Matrix.specialUnitaryGroup.toSL U := by
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
  have hmul : conjTransposeSL (Matrix.specialUnitaryGroup.toSL U) *
      Matrix.specialUnitaryGroup.toSL U = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      coe_conjTransposeSL, Matrix.specialUnitaryGroup.coe_toSL]
    exact hU
  rw [conjTransposeInvSL_apply, inv_eq_of_mul_eq_one_right hmul]

/-! ### 2. `SL(2, ℂ)`-Contravariant Hermitian Form and Orthonormal Weight Basis on `Symᵈ(ℂ²)` -/

/-- The normalized `SL(2, ℂ)`-contravariant Hermitian form on `Sym[ℂ]^d(Fin 2 → ℂ)`, obtained by
pulling back `TauCeti.tensorPowerForm 2 d` along `SymmetricPower.toTensorPower` and normalizing by
`(d!)⁻²`. -/
def symPowerHermForm (d : ℕ) (x y : Sym[ℂ]^d(Fin 2 → ℂ)) : ℂ :=
  (((d.factorial : ℝ) ^ 2 : ℝ)⁻¹ : ℂ) *
    TauCeti.tensorPowerForm 2 d
      (SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) x)
      (SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) y)

/-- Hermitian symmetry of `symPowerHermForm d`. -/
theorem star_symPowerHermForm (d : ℕ) (x y : Sym[ℂ]^d(Fin 2 → ℂ)) :
    star (symPowerHermForm d x y) = symPowerHermForm d y x := by
  have hsymm := (TauCeti.isSymm_tensorPowerForm (𝕜 := ℂ) (n := 2) (d := d)).eq
    (SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) x)
    (SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) y)
  rw [symPowerHermForm, star_mul, Complex.star_def, Complex.conj_inv,
    Complex.conj_ofReal, hsymm, mul_comm]
  rfl

/-- Linearity of `symPowerHermForm d` in the second argument. -/
theorem symPowerHermForm_zero_right (d : ℕ) (x : Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPowerHermForm d x 0 = 0 := by
  simp only [symPowerHermForm, map_zero, mul_zero]

theorem symPowerHermForm_add_right (d : ℕ) (x y z : Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPowerHermForm d x (y + z) = symPowerHermForm d x y + symPowerHermForm d x z := by
  simp only [symPowerHermForm, map_add, mul_add]

theorem symPowerHermForm_sum_right {ι : Type*} (s : Finset ι) (d : ℕ)
    (x : Sym[ℂ]^d(Fin 2 → ℂ)) (f : ι → Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPowerHermForm d x (∑ j ∈ s, f j) = ∑ j ∈ s, symPowerHermForm d x (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symPowerHermForm_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, symPowerHermForm_add_right, ih, Finset.sum_insert ha]

theorem symPowerHermForm_smul_right (d : ℕ) (c : ℂ) (x y : Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPowerHermForm d x (c • y) = c * symPowerHermForm d x y := by
  simp only [symPowerHermForm, map_smul, smul_eq_mul]
  ring

theorem symPowerHermForm_smul_left (d : ℕ) (c : ℂ) (x y : Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPowerHermForm d (c • x) y = star c * symPowerHermForm d x y := by
  rw [← star_symPowerHermForm, symPowerHermForm_smul_right, star_mul, star_symPowerHermForm]
  ring

/-- Contravariance of `symPowerHermForm d` under `symPowerRep ℂ 2 d`: the adjoint of `g` is
`star g` (`gᴴ`). -/
theorem symPowerHermForm_symPowerRep_apply (d : ℕ) (g : GL (Fin 2) ℂ)
    (x y : Sym[ℂ]^d(Fin 2 → ℂ)) :
    symPowerHermForm d (TauCeti.symPowerRep ℂ 2 d g x) y =
      symPowerHermForm d x (TauCeti.symPowerRep ℂ 2 d (star g) y) := by
  simp only [symPowerHermForm]
  congr 1
  have h1 := LinearMap.congr_fun
    (_root_.SymmetricPower.toTensorPower_comp_map (R := ℂ) (ι := Fin d)
      (TauCeti.stdRep ℂ 2 g)) x
  have h2 := LinearMap.congr_fun
    (_root_.SymmetricPower.toTensorPower_comp_map (R := ℂ) (ι := Fin d)
      (TauCeti.stdRep ℂ 2 (star g))) y
  rw [TauCeti.symPowerRep, Representation.symmetricPower_apply,
    Representation.symmetricPower_apply]
  change TauCeti.tensorPowerForm 2 d
    ((SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) ∘ₗ
      SymmetricPower.map (TauCeti.stdRep ℂ 2 g)) x) _ =
    TauCeti.tensorPowerForm 2 d _
      ((SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) ∘ₗ
        SymmetricPower.map (TauCeti.stdRep ℂ 2 (star g))) y)
  rw [h1, h2]
  have hact1 : (PiTensorProduct.map fun _ : Fin d ↦ TauCeti.stdRep ℂ 2 g) =
      TauCeti.tensorPowerRep ℂ 2 d g :=
    (Representation.tensorPower_apply (TauCeti.stdRep ℂ 2) d g).symm
  have hact2 : (PiTensorProduct.map fun _ : Fin d ↦ TauCeti.stdRep ℂ 2 (star g)) =
      TauCeti.tensorPowerRep ℂ 2 d (star g) :=
    (Representation.tensorPower_apply (TauCeti.stdRep ℂ 2) d (star g)).symm
  simp only [LinearMap.comp_apply, hact1, hact2]
  exact TauCeti.tensorPowerForm_tensorPowerRep_apply g _ _

/-- Equivalence decomposing stabilizer permutations of `f : Fin d → Fin 2` into permutations of the
`0`-fiber and permutations of the non-`0` fiber. -/
private def permStabilizerEquiv {d : ℕ} (f : Fin d → Fin 2) :
    {σ : Equiv.Perm (Fin d) // f ∘ σ = f} ≃
      Equiv.Perm {k : Fin d // f k = 0} × Equiv.Perm {k : Fin d // f k ≠ 0} where
  toFun σ :=
    (σ.1.subtypePerm fun k ↦ by
      have hk := congrFun σ.2 k
      simp only [Function.comp_apply] at hk
      rw [hk],
     σ.1.subtypePerm fun k ↦ by
      have hk := congrFun σ.2 k
      simp only [Function.comp_apply] at hk
      rw [hk])
  invFun p :=
    ⟨(Equiv.sumCompl (fun k : Fin d ↦ f k = 0)).symm.trans
      ((Equiv.sumCongr p.1 p.2).trans (Equiv.sumCompl (fun k : Fin d ↦ f k = 0))),
     by
      funext k
      simp only [Function.comp_apply, Equiv.trans_apply]
      by_cases hk : f k = 0
      · have h1 : (Equiv.sumCompl (fun j : Fin d ↦ f j = 0)).symm k = Sum.inl ⟨k, hk⟩ :=
          (Equiv.symm_apply_eq _).mpr rfl
        rw [h1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
        exact (p.1 ⟨k, hk⟩).2.trans hk.symm
      · have h1 : (Equiv.sumCompl (fun j : Fin d ↦ f j = 0)).symm k = Sum.inr ⟨k, hk⟩ :=
          (Equiv.symm_apply_eq _).mpr rfl
        rw [h1, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        have hne : f (p.2 ⟨k, hk⟩).1 ≠ 0 := (p.2 ⟨k, hk⟩).2
        have hfk1 : f k = 1 := Fin.ext (by omega)
        have hfp1 : f (p.2 ⟨k, hk⟩).1 = 1 := Fin.ext (by omega)
        rw [hfp1, hfk1]⟩
  left_inv σ := by
    ext k
    simp only [Equiv.trans_apply]
    by_cases hk : f k = 0
    · have h1 : (Equiv.sumCompl (fun j : Fin d ↦ f j = 0)).symm k = Sum.inl ⟨k, hk⟩ :=
        (Equiv.symm_apply_eq _).mpr rfl
      rw [h1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
      rfl
    · have h1 : (Equiv.sumCompl (fun j : Fin d ↦ f j = 0)).symm k = Sum.inr ⟨k, hk⟩ :=
        (Equiv.symm_apply_eq _).mpr rfl
      rw [h1, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
      rfl
  right_inv p := by
    ext ⟨k, hk⟩
    · simp only [Equiv.Perm.subtypePerm_apply, Equiv.trans_apply]
      have h1 : (Equiv.sumCompl (fun j : Fin d ↦ f j = 0)).symm k = Sum.inl ⟨k, hk⟩ :=
        (Equiv.symm_apply_eq _).mpr rfl
      rw [h1, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    · simp only [Equiv.Perm.subtypePerm_apply, Equiv.trans_apply]
      have h1 : (Equiv.sumCompl (fun j : Fin d ↦ f j = 0)).symm k = Sum.inr ⟨k, hk⟩ :=
        (Equiv.symm_apply_eq _).mpr rfl
      rw [h1, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]

private lemma card_perm_stabilizer_eq {d i : ℕ} (f : Fin d → Fin 2)
    (hi : (Finset.univ.filter fun k ↦ f k = 0).card = i) :
    Fintype.card {σ : Equiv.Perm (Fin d) // f ∘ σ = f} = i.factorial * (d - i).factorial := by
  rw [Fintype.card_congr (permStabilizerEquiv f), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm]
  have hc0 : Fintype.card {k : Fin d // f k = 0} = i := by
    simpa [Fintype.card_subtype] using hi
  have hc1 : Fintype.card {k : Fin d // f k ≠ 0} = d - i := by
    have hsum := Fintype.card_subtype_compl (fun k : Fin d ↦ f k = 0)
    simp only [Fintype.card_fin] at hsum
    rw [hc0] at hsum
    omega
  rw [hc0, hc1]

private lemma tensorPowerForm_toTensorPower_weightBasis (d : ℕ) (i j : Fin (d + 1)) :
    TauCeti.tensorPowerForm 2 d
      (SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) (TauCeti.SU2.weightBasis d i))
      (SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) (TauCeti.SU2.weightBasis d j)) =
      if i = j then
        ((d.factorial * (i.val.factorial * (d - i.val).factorial) : ℕ) : ℂ)
      else 0 := by
  obtain ⟨fi, hfi⟩ := TauCeti.SU2.exists_weightBasis_eq_tprod d i
  obtain ⟨fj, hfj⟩ := TauCeti.SU2.exists_weightBasis_eq_tprod d j
  have hof_i : Sym.ofFn fi = (TauCeti.symFinTwoEquiv d).symm i := by
    have h2 : (Pi.basisFun ℂ (Fin 2)).symmetricPower d (Sym.ofFn fi) =
        (Pi.basisFun ℂ (Fin 2)).symmetricPower d ((TauCeti.symFinTwoEquiv d).symm i) := by
      rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn,
        ← TauCeti.SU2.weightBasis_apply]
      exact hfi.symm
    exact ((Pi.basisFun ℂ (Fin 2)).symmetricPower d).injective h2
  have hof_j : Sym.ofFn fj = (TauCeti.symFinTwoEquiv d).symm j := by
    have h2 : (Pi.basisFun ℂ (Fin 2)).symmetricPower d (Sym.ofFn fj) =
        (Pi.basisFun ℂ (Fin 2)).symmetricPower d ((TauCeti.symFinTwoEquiv d).symm j) := by
      rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn,
        ← TauCeti.SU2.weightBasis_apply]
      exact hfj.symm
    exact ((Pi.basisFun ℂ (Fin 2)).symmetricPower d).injective h2
  have ht_i : SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) (TauCeti.SU2.weightBasis d i) =
      ∑ σ : Equiv.Perm (Fin d), TauCeti.tensorPowerBasis ℂ 2 d (fi ∘ σ) := by
    rw [hfi, SymmetricPower.toTensorPower_tprod]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [TauCeti.tensorPowerBasis_apply]
    congr 1
    ext k
    simp [Pi.basisFun_apply]
  have ht_j : SymmetricPower.toTensorPower ℂ (Fin d) (Fin 2 → ℂ) (TauCeti.SU2.weightBasis d j) =
      ∑ τ : Equiv.Perm (Fin d), TauCeti.tensorPowerBasis ℂ 2 d (fj ∘ τ) := by
    rw [hfj, SymmetricPower.toTensorPower_tprod]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [TauCeti.tensorPowerBasis_apply]
    congr 1
    ext k
    simp [Pi.basisFun_apply]
  have hsum_l : ∀ (y : Fin d → Fin 2),
      TauCeti.tensorPowerForm 2 d
        (∑ σ : Equiv.Perm (Fin d), TauCeti.tensorPowerBasis ℂ 2 d (fi ∘ σ))
        (TauCeti.tensorPowerBasis ℂ 2 d y) =
      ∑ σ : Equiv.Perm (Fin d), if fi ∘ σ = y then (1 : ℂ) else 0 := by
    intro y
    have hmap : TauCeti.tensorPowerForm 2 d
        (∑ σ : Equiv.Perm (Fin d), TauCeti.tensorPowerBasis ℂ 2 d (fi ∘ σ))
        (TauCeti.tensorPowerBasis ℂ 2 d y) =
        ∑ σ : Equiv.Perm (Fin d), TauCeti.tensorPowerForm 2 d
          (TauCeti.tensorPowerBasis ℂ 2 d (fi ∘ σ)) (TauCeti.tensorPowerBasis ℂ 2 d y) := by
      induction (Finset.univ : Finset (Equiv.Perm (Fin d))) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, map_add, LinearMap.add_apply, ih, Finset.sum_insert ha]
    rw [hmap]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [TauCeti.tensorPowerForm_apply, Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single (fi ∘ σ)]
    · by_cases heq : fi ∘ σ = y
      · simp [heq]
      · rw [ite_eq_right_iff.mpr fun (h : y = fi ∘ σ) ↦ absurd h.symm heq]
        simp [heq]
    · intro w _ hw
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw.symm, star_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [ht_i, ht_j, map_sum, Finset.sum_congr rfl fun (τ : Equiv.Perm (Fin d)) _ ↦ hsum_l (fj ∘ τ)]
  split_ifs with hij
  · subst hij
    obtain ⟨ρ₀, hρ₀⟩ := Sym.ofFn_eq_ofFn_iff.mp (hof_i.trans hof_j.symm)
    have hcnt : (Finset.univ.filter fun k ↦ fi k = 0).card = i.val := by
      rw [← Sym.count_coe_ofFn, hof_i, TauCeti.coe_symFinTwoEquiv_symm_apply]
      simp [Multiset.mem_replicate]
    have hterm : ∀ τ : Equiv.Perm (Fin d),
        (∑ σ : Equiv.Perm (Fin d), if fi ∘ σ = fj ∘ τ then (1 : ℂ) else 0) =
        ((i.val.factorial * (d - i.val).factorial : ℕ) : ℂ) := by
      intro τ
      have hbi : (∑ σ : Equiv.Perm (Fin d), if fi ∘ σ = fj ∘ τ then (1 : ℂ) else 0) =
          ∑ ρ : Equiv.Perm (Fin d), if fi ∘ ρ = fi then (1 : ℂ) else 0 := by
        refine Fintype.sum_bijective (· * (ρ₀ * τ)⁻¹) (Group.mulRight_bijective _) _ _ fun σ ↦ ?_
        have heq : fi ∘ (σ * (ρ₀ * τ)⁻¹) = fi ↔ fi ∘ σ = fj ∘ τ := by
          constructor
          · intro h
            ext k : 1
            have hk := congrFun h ((ρ₀ * τ) k)
            change fi ((σ * ((ρ₀ * τ)⁻¹ * (ρ₀ * τ))) k) = fi ((ρ₀ * τ) k) at hk
            rw [inv_mul_cancel, mul_one] at hk
            change fi (σ k) = (fi ∘ ρ₀) (τ k) at hk
            rw [hρ₀] at hk
            exact hk
          · intro h
            ext k : 1
            have hk := congrFun h ((ρ₀ * τ)⁻¹ k)
            rw [← hρ₀] at hk
            change fi (σ ((ρ₀ * τ)⁻¹ k)) = fi (((ρ₀ * τ) * (ρ₀ * τ)⁻¹) k) at hk
            rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at hk
            exact hk
        simp only [heq]
      rw [hbi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_f : (Finset.univ.filter fun ρ : Equiv.Perm (Fin d) ↦ fi ∘ ρ = fi).card =
          Fintype.card {ρ : Equiv.Perm (Fin d) // fi ∘ ρ = fi} :=
        (Fintype.card_subtype _).symm
      rw [hcard_f, card_perm_stabilizer_eq fi hcnt]
    rw [Finset.sum_congr rfl fun τ _ ↦ hterm τ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
    have hne : fi ∘ σ ≠ fj ∘ τ := by
      intro heq
      apply hij
      apply (TauCeti.symFinTwoEquiv d).symm.injective
      rw [← hof_i, ← hof_j, Sym.ofFn_eq_ofFn_iff]
      refine ⟨σ * τ⁻¹, ?_⟩
      ext k : 1
      have hk := congrFun heq (τ⁻¹ k)
      change (fi ∘ (σ * τ⁻¹)) k = fj ((τ * τ⁻¹) k) at hk
      rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at hk
      exact hk
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- Inner product of weight basis vectors under `symPowerHermForm d`. -/
theorem symPowerHermForm_weightBasis (d : ℕ) (i j : Fin (d + 1)) :
    symPowerHermForm d (TauCeti.SU2.weightBasis d i) (TauCeti.SU2.weightBasis d j) =
      if i = j then ((Nat.choose d i.val : ℝ)⁻¹ : ℂ) else 0 := by
  rw [symPowerHermForm, tensorPowerForm_toTensorPower_weightBasis]
  split_ifs with hij
  · subst hij
    have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
    have hchoose : Nat.choose d i.val * (i.val.factorial * (d - i.val).factorial) =
        d.factorial := by
      rw [← mul_assoc]
      exact Nat.choose_mul_factorial_mul_factorial hi
    have hpos_d : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr d.factorial_pos
    have hpos_c : (0 : ℝ) < Nat.choose d i.val := Nat.cast_pos.mpr (Nat.choose_pos hi)
    have hpos_f : (0 : ℝ) < (i.val.factorial * (d - i.val).factorial : ℕ) :=
      Nat.cast_pos.mpr (Nat.mul_pos i.val.factorial_pos (d - i.val).factorial_pos)
    have hreal : ((d.factorial : ℝ) ^ 2)⁻¹ *
        ((d.factorial * (i.val.factorial * (d - i.val).factorial) : ℕ) : ℝ) =
        (Nat.choose d i.val : ℝ)⁻¹ := by
      have hcast : ((Nat.choose d i.val : ℝ)) *
          ((i.val.factorial * (d - i.val).factorial : ℕ) : ℝ) = (d.factorial : ℝ) := by
        exact_mod_cast hchoose
      push_cast at hcast ⊢
      field_simp [hpos_d.ne', hpos_c.ne', hpos_f.ne']
      linarith [hcast]
    exact_mod_cast hreal
  · simp

/-- The `SU(2)`-orthonormal weight basis of `Sym[ℂ]^d(Fin 2 → ℂ)`, ordered from highest weight
`+d` (`i = 0`, `e₀^d`) to lowest weight `-d` (`i = d`, `e₁^d`), normalized so that
`symPowerHermForm d (unitaryWeightBasis d i) (unitaryWeightBasis d j) = δ_{ij}`. -/
def unitaryWeightBasis (d : ℕ) :
    Module.Basis (Fin (d + 1)) ℂ (Sym[ℂ]^d(Fin 2 → ℂ)) :=
  ((TauCeti.SU2.weightBasis d).reindex Fin.revPerm).unitsSMul fun i ↦
    Units.mk0 ((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) (by
      have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hi))).ne')

theorem unitaryWeightBasis_apply (d : ℕ) (i : Fin (d + 1)) :
    unitaryWeightBasis d i =
      ((Real.sqrt (Nat.choose d i.val : ℝ) : ℝ) : ℂ) • TauCeti.SU2.weightBasis d i.rev := by
  simp [unitaryWeightBasis, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply]

/-- Orthonormality of `unitaryWeightBasis d` with respect to `symPowerHermForm d`. -/
theorem symPowerHermForm_unitaryWeightBasis (d : ℕ) (i j : Fin (d + 1)) :
    symPowerHermForm d (unitaryWeightBasis d i) (unitaryWeightBasis d j) =
      if i = j then 1 else 0 := by
  rw [unitaryWeightBasis_apply, unitaryWeightBasis_apply, symPowerHermForm_smul_left,
    symPowerHermForm_smul_right, symPowerHermForm_weightBasis]
  by_cases hij : i = j
  · subst hij
    have hi : i.val ≤ d := Nat.lt_succ_iff.mp i.isLt
    have hrev : i.rev.val = d - i.val := by
      have h := Fin.val_rev i
      omega
    have hch_rev : Nat.choose d i.rev.val = Nat.choose d i.val := by
      rw [hrev, Nat.choose_symm hi]
    have hpos : (0 : ℝ) < Nat.choose d i.val := Nat.cast_pos.mpr (Nat.choose_pos hi)
    simp only [↓reduceIte, hch_rev, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
      mul_inv_cancel₀ (by exact_mod_cast hpos.ne')]
  · have hrev_ne : i.rev ≠ j.rev := fun h ↦ hij (Fin.rev_injective h)
    simp [hij, hrev_ne]

/-- Coordinate expansion in `unitaryWeightBasis d` via `symPowerHermForm d`. -/
theorem unitaryWeightBasis_repr_eq_symPowerHermForm (d : ℕ)
    (v : Sym[ℂ]^d(Fin 2 → ℂ)) (i : Fin (d + 1)) :
    (unitaryWeightBasis d).repr v i = symPowerHermForm d (unitaryWeightBasis d i) v := by
  conv_rhs => rw [← (unitaryWeightBasis d).sum_repr v]
  rw [symPowerHermForm_sum_right]
  simp only [symPowerHermForm_smul_right, symPowerHermForm_unitaryWeightBasis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

/-! ### 3. Unitary Spin-`d/2` Representation of `SL(2, ℂ)` -/

/-- The spin-`d/2` representation of `SL(2, ℂ)` on `Sym[ℂ]^d(Fin 2 → ℂ)`. -/
@[expose] def repSpin (d : ℕ) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℂ) (Sym[ℂ]^d(Fin 2 → ℂ)) :=
  (TauCeti.symPowerRep ℂ 2 d).comp Matrix.SpecialLinearGroup.toGL

@[simp]
theorem repSpin_apply (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repSpin d A = TauCeti.symPowerRep ℂ 2 d (Matrix.SpecialLinearGroup.toGL A) := rfl

/-- Restricting `repSpin d` to `SU(2)` recovers `TauCeti.SU2.symPower d`. -/
@[simp]
theorem repSpin_comp_toSL (d : ℕ) :
    (repSpin d).comp Matrix.specialUnitaryGroup.toSL = TauCeti.SU2.symPower d := by
  ext U x
  simp only [MonoidHom.comp_apply, repSpin_apply, TauCeti.SU2.symPower_apply,
    ← TauCeti.SU2.toGL_comp_toSL]

/-- The `(d + 1) × (d + 1)` matrix representation `D^{d/2, 0}(A)` of `A ∈ SL(2, ℂ)` in the
orthonormal weight basis `unitaryWeightBasis d`. -/
def repSpinMatrix (d : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ where
  toFun A := LinearMap.toMatrix (unitaryWeightBasis d) (unitaryWeightBasis d) (repSpin d A)
  map_one' := by simp
  map_mul' A B := by rw [map_mul, LinearMap.toMatrix_mul]

/-- Matrix entries of `repSpinMatrix d A` as inner products in `symPowerHermForm d`. -/
theorem repSpinMatrix_apply (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (i j : Fin (d + 1)) :
    repSpinMatrix d A i j =
      symPowerHermForm d (unitaryWeightBasis d i) (repSpin d A (unitaryWeightBasis d j)) := by
  change LinearMap.toMatrix (unitaryWeightBasis d) (unitaryWeightBasis d)
    (repSpin d A) i j = _
  rw [LinearMap.toMatrix_apply, unitaryWeightBasis_repr_eq_symPowerHermForm]

/-- Conjugate-transpose identity `D^{d/2, 0}(Aᴴ) = (D^{d/2, 0}(A))ᴴ` for all `A ∈ SL(2, ℂ)`. -/
@[simp]
theorem repSpinMatrix_conjTransposeSL (d : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repSpinMatrix d (conjTransposeSL A) = (repSpinMatrix d A)ᴴ := by
  ext i j
  rw [repSpinMatrix_apply, Matrix.conjTranspose_apply, repSpinMatrix_apply,
    ← star_symPowerHermForm]
  congr 1
  have hstar : star (Matrix.SpecialLinearGroup.toGL (conjTransposeSL A)) =
      Matrix.SpecialLinearGroup.toGL A := by
    apply Units.ext
    ext a b
    change star ((conjTransposeSL A : Matrix (Fin 2) (Fin 2) ℂ) b a) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) a b
    rw [coe_conjTransposeSL, Matrix.conjTranspose_apply, star_star]
  have h := symPowerHermForm_symPowerRep_apply d
    (Matrix.SpecialLinearGroup.toGL (conjTransposeSL A))
    (unitaryWeightBasis d j) (unitaryWeightBasis d i)
  rw [hstar] at h
  exact h

/-- Unitarity of `repSpinMatrix d` on `SU(2)`: `D^{(j)}(U)ᴴ * D^{(j)}(U) = 1`. -/
theorem repSpinMatrix_toSL_unitary (d : ℕ) (U : TauCeti.SU2) :
    (repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U))ᴴ *
      repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) = 1 := by
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.2)
  have h1 : conjTransposeSL (Matrix.specialUnitaryGroup.toSL U) *
      Matrix.specialUnitaryGroup.toSL U = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
      coe_conjTransposeSL, Matrix.specialUnitaryGroup.coe_toSL]
    exact hU
  rw [← repSpinMatrix_conjTransposeSL, ← map_mul, h1, map_one]

/-- In degree `d = 0` (spin `0`), `repSpinMatrix 0 A = 1`. -/
@[simp]
theorem repSpinMatrix_zero (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repSpinMatrix 0 A = 1 := by
  ext i j
  fin_cases i; fin_cases j
  rw [repSpinMatrix_apply]
  have h1 : repSpin 0 A (unitaryWeightBasis 0 0) = unitaryWeightBasis 0 0 := by
    obtain ⟨f, hf⟩ := TauCeti.SU2.exists_weightBasis_eq_tprod 0 0
    have hu : unitaryWeightBasis 0 0 = ⨂ₛ[ℂ] k, Pi.basisFun ℂ (Fin 2) (f k) := by
      rw [unitaryWeightBasis_apply]
      have h0 : (0 : Fin 1).rev = 0 := rfl
      rw [h0, hf]
      simp
    rw [hu, repSpin_apply, TauCeti.symPowerRep, Representation.symmetricPower_apply_tprod]
    congr 1
    ext k
    exact Fin.elim0 k
  change symPowerHermForm 0 (unitaryWeightBasis 0 0) (repSpin 0 A (unitaryWeightBasis 0 0)) =
    (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
  rw [h1, symPowerHermForm_unitaryWeightBasis]
  simp

/-- In degree `d = 1` (spin `1/2`), `repSpinMatrix 1 A` equals the `2 × 2` matrix `A`. -/
@[simp]
theorem repSpinMatrix_one (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repSpinMatrix 1 A = (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hbasis0 : unitaryWeightBasis 1 0 = ⨂ₛ[ℂ] (_ : Fin 1), Pi.basisFun ℂ (Fin 2) 0 := by
    rw [unitaryWeightBasis_apply]
    have hchoose : ((Real.sqrt (Nat.choose 1 (0 : Fin 2).val : ℝ) : ℝ) : ℂ) = 1 := by simp
    have hrev0 : (0 : Fin 2).rev = 1 := rfl
    rw [hchoose, one_smul, hrev0, TauCeti.SU2.weightBasis_apply,
      Module.Basis.symmetricPower_apply]
    have hsym : (TauCeti.symFinTwoEquiv 1).symm 1 =
        Sym.ofFn (fun _ : Fin 1 ↦ (0 : Fin 2)) := by
      apply Sym.coe_injective
      rw [TauCeti.coe_symFinTwoEquiv_symm_apply, Sym.coe_ofFn]
      decide
    rw [hsym, SymmetricPower.tprodOfSym_ofFn]
  have hbasis1 : unitaryWeightBasis 1 1 = ⨂ₛ[ℂ] (_ : Fin 1), Pi.basisFun ℂ (Fin 2) 1 := by
    rw [unitaryWeightBasis_apply]
    have hchoose : ((Real.sqrt (Nat.choose 1 (1 : Fin 2).val : ℝ) : ℝ) : ℂ) = 1 := by simp
    have hrev1 : (1 : Fin 2).rev = 0 := rfl
    rw [hchoose, one_smul, hrev1, TauCeti.SU2.weightBasis_apply,
      Module.Basis.symmetricPower_apply]
    have hsym : (TauCeti.symFinTwoEquiv 1).symm 0 =
        Sym.ofFn (fun _ : Fin 1 ↦ (1 : Fin 2)) := by
      apply Sym.coe_injective
      rw [TauCeti.coe_symFinTwoEquiv_symm_apply, Sym.coe_ofFn]
      decide
    rw [hsym, SymmetricPower.tprodOfSym_ofFn]
  have hbasis : ∀ i : Fin 2, unitaryWeightBasis 1 i =
      ⨂ₛ[ℂ] (_ : Fin 1), Pi.basisFun ℂ (Fin 2) i := by
    intro i; fin_cases i
    · exact hbasis0
    · exact hbasis1
  ext i j
  rw [repSpinMatrix_apply, hbasis j, repSpin_apply, TauCeti.symPowerRep,
    Representation.symmetricPower_apply_tprod]
  have hstd : (fun _ : Fin 1 ↦ TauCeti.stdRep ℂ 2 (Matrix.SpecialLinearGroup.toGL A)
      (Pi.basisFun ℂ (Fin 2) j)) =
      fun _ : Fin 1 ↦ (A : Matrix (Fin 2) (Fin 2) ℂ) 0 j • Pi.basisFun ℂ (Fin 2) 0 +
        (A : Matrix (Fin 2) (Fin 2) ℂ) 1 j • Pi.basisFun ℂ (Fin 2) 1 := by
    funext _
    rw [TauCeti.stdRep_apply_apply]
    ext a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
      Pi.basisFun_apply, smul_eq_mul]
    fin_cases j <;> fin_cases a <;> simp [mul_comm]
  rw [hstd]
  have hlin : (⨂ₛ[ℂ] (_ : Fin 1),
      (A : Matrix (Fin 2) (Fin 2) ℂ) 0 j • Pi.basisFun ℂ (Fin 2) 0 +
      (A : Matrix (Fin 2) (Fin 2) ℂ) 1 j • Pi.basisFun ℂ (Fin 2) 1) =
      (A : Matrix (Fin 2) (Fin 2) ℂ) 0 j • unitaryWeightBasis 1 0 +
      (A : Matrix (Fin 2) (Fin 2) ℂ) 1 j • unitaryWeightBasis 1 1 := by
    have hu0 : ∀ (v : Fin 2 → ℂ),
        (Function.update (fun _ : Fin 1 ↦ (0 : Fin 2 → ℂ)) 0 v) = fun _ : Fin 1 ↦ v := by
      intro v; ext k; fin_cases k; rfl
    have hadd := (SymmetricPower.tprod ℂ (ι := Fin 1) (M := Fin 2 → ℂ)).map_update_add
      (fun _ : Fin 1 ↦ (0 : Fin 2 → ℂ)) 0
      ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 j • Pi.basisFun ℂ (Fin 2) 0)
      ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 j • Pi.basisFun ℂ (Fin 2) 1)
    have hsm0 := (SymmetricPower.tprod ℂ (ι := Fin 1) (M := Fin 2 → ℂ)).map_update_smul
      (fun _ : Fin 1 ↦ (0 : Fin 2 → ℂ)) 0
      ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 j) (Pi.basisFun ℂ (Fin 2) 0)
    have hsm1 := (SymmetricPower.tprod ℂ (ι := Fin 1) (M := Fin 2 → ℂ)).map_update_smul
      (fun _ : Fin 1 ↦ (0 : Fin 2 → ℂ)) 0
      ((A : Matrix (Fin 2) (Fin 2) ℂ) 1 j) (Pi.basisFun ℂ (Fin 2) 1)
    rw [hu0, hu0, hu0] at hadd
    rw [hu0, hu0] at hsm0 hsm1
    rw [hadd, hsm0, hsm1, ← hbasis0, ← hbasis1]
    simp only [RingHom.id_apply]
  rw [hlin, symPowerHermForm_add_right, symPowerHermForm_smul_right, symPowerHermForm_smul_right,
    symPowerHermForm_unitaryWeightBasis, symPowerHermForm_unitaryWeightBasis]
  fin_cases i <;> simp

/-- Every matrix entry of `repSpinMatrix d A` is a polynomial in the entries of `A`. -/
theorem exists_mvPolynomial_repSpinMatrix (d : ℕ) :
    ∃ P : Fin (d + 1) → Fin (d + 1) → MvPolynomial (Fin 2 × Fin 2) ℂ,
      ∀ (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (i j : Fin (d + 1)),
        repSpinMatrix d A i j =
          MvPolynomial.eval (fun p ↦ (A : Matrix (Fin 2) (Fin 2) ℂ) p.1 p.2) (P i j) := by
  have hpoly := (TauCeti.isPolynomialRep_symPowerRep 2 d).isRationalRep.comp_toGL
  exact (TauCeti.isRationalSLRep_iff_exists_toMatrix_eq_eval (unitaryWeightBasis d)).mp hpoly

/-! ### 4. Finite-Dimensional `(A, B)` Representations of `SL(2, ℂ)` -/

/-- The `(A, B) = (d₁/2, d₂/2)` matrix representation `D^{A, B}(Λ) = D^{A, 0}(Λ) ⊗ D^{0, B}(Λ)` of
`SL(2, ℂ)`, acting on `Fin (d₁ + 1) × Fin (d₂ + 1)`. -/
@[expose] def repABMatrix (d₁ d₂ : ℕ) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →*
      Matrix (Fin (d₁ + 1) × Fin (d₂ + 1)) (Fin (d₁ + 1) × Fin (d₂ + 1)) ℂ where
  toFun A := repSpinMatrix d₁ A ⊗ₖ repSpinMatrix d₂ (conjTransposeInvSL A)
  map_one' := by simp
  map_mul' A B := by
    simp only [map_mul, ← Matrix.mul_kronecker_mul]

/-- Explicit Kronecker-product formula for `repABMatrix d₁ d₂ A`. -/
theorem repABMatrix_apply (d₁ d₂ : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repABMatrix d₁ d₂ A =
      repSpinMatrix d₁ A ⊗ₖ repSpinMatrix d₂ (conjTransposeInvSL A) := rfl

/-- Conjugate-transpose law `D^{A, B}(Λᴴ) = (D^{A, B}(Λ))ᴴ` for every `(A, B)`. -/
@[simp]
theorem repABMatrix_conjTransposeSL (d₁ d₂ : ℕ) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repABMatrix d₁ d₂ (conjTransposeSL A) = (repABMatrix d₁ d₂ A)ᴴ := by
  have hcomm : conjTransposeInvSL (conjTransposeSL A) =
      conjTransposeSL (conjTransposeInvSL A) := by
    rw [conjTransposeInvSL_apply, conjTransposeSL_conjTransposeSL,
      conjTransposeSL_conjTransposeInvSL]
  simp only [repABMatrix_apply, repSpinMatrix_conjTransposeSL, hcomm,
    Matrix.conjTranspose_kronecker]

/-- Unitarity of `repABMatrix d₁ d₂` restricted to `SU(2)`. -/
theorem repABMatrix_toSL_unitary (d₁ d₂ : ℕ) (U : TauCeti.SU2) :
    (repABMatrix d₁ d₂ (Matrix.specialUnitaryGroup.toSL U))ᴴ *
      repABMatrix d₁ d₂ (Matrix.specialUnitaryGroup.toSL U) = 1 := by
  simp only [repABMatrix_apply, conjTransposeInvSL_toSL, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, repSpinMatrix_toSL_unitary, Matrix.one_kronecker_one]

/-- Direct equality `D^{0, j}(Λ) = (D^{j, 0}(Λ)ᴴ)⁻¹` (`L953–L954` of `arXiv:2304.11394v1`) up to the
canonical trivial-factor index equivalence `Fin 1 × Fin (d + 1) ≃ Fin (d + 1) × Fin 1`. -/
theorem repABMatrix_zero_right_eq_conjTransposeInv_left (d : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b : Fin (d + 1)) :
    repABMatrix 0 d A (0, a) (0, b) = (repABMatrix d 0 A⁻¹)ᴴ (a, 0) (b, 0) := by
  have h1 : repABMatrix 0 d A (0, a) (0, b) = repSpinMatrix d (conjTransposeInvSL A) a b := by
    simp [repABMatrix_apply, Matrix.kroneckerMap_apply]
  have h2 : (repABMatrix d 0 A⁻¹)ᴴ (a, 0) (b, 0) =
      repSpinMatrix d (conjTransposeSL A⁻¹) a b := by
    rw [← repABMatrix_conjTransposeSL]
    simp [repABMatrix_apply, Matrix.kroneckerMap_apply]
  have hgrp : conjTransposeInvSL A = conjTransposeSL A⁻¹ := by
    rw [← conjTransposeSL_conjTransposeInvSL A, conjTransposeSL_conjTransposeSL]
  rw [h1, h2, hgrp]

/-! ### 5. Factor-Swap Intertwiner `Ω_{CD}` (`L885–L922`) -/

/-- The tensor-factor swap matrix `Ω_{CD}` exchanging `Fin (d₁ + 1) × Fin (d₂ + 1)` and
`Fin (d₂ + 1) × Fin (d₁ + 1)` (`v ⊗ w ↦ w ⊗ v`, `L885–L899` of `arXiv:2304.11394v1`). -/
@[expose] def swapIntertwiner (d₁ d₂ : ℕ) :
    Matrix (Fin (d₂ + 1) × Fin (d₁ + 1)) (Fin (d₁ + 1) × Fin (d₂ + 1)) ℂ :=
  Matrix.of fun p q ↦ if p = (q.2, q.1) then 1 else 0

@[simp]
theorem swapIntertwiner_apply (d₁ d₂ : ℕ)
    (p : Fin (d₂ + 1) × Fin (d₁ + 1)) (q : Fin (d₁ + 1) × Fin (d₂ + 1)) :
    swapIntertwiner d₁ d₂ p q = if p = (q.2, q.1) then 1 else 0 := rfl

/-- `swapIntertwiner d₁ d₂` is unitary: `Ω_{CD}ᴴ * Ω_{CD} = 1`. -/
theorem conjTranspose_swapIntertwiner_mul_self (d₁ d₂ : ℕ) :
    (swapIntertwiner d₁ d₂)ᴴ * swapIntertwiner d₁ d₂ = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapIntertwiner_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (p.2, p.1) ≠ (q.2, q.1) := fun h ↦ hpq (Prod.ext (congrArg Prod.snd h)
        (congrArg Prod.fst h))
      simp [hpq, hne]
  · intro r _ hr
    simp [hr]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `swapIntertwiner d₁ d₂ * (swapIntertwiner d₂ d₁) = 1`. -/
theorem swapIntertwiner_mul_swapIntertwiner (d₁ d₂ : ℕ) :
    swapIntertwiner d₁ d₂ * swapIntertwiner d₂ d₁ = 1 := by
  ext p q
  simp only [Matrix.mul_apply, swapIntertwiner_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (p.2, p.1) ≠ (q.2, q.1) := fun h ↦ hpq (Prod.ext (congrArg Prod.snd h)
        (congrArg Prod.fst h))
      simp [hpq, hne]
  · intro r _ hr
    have hne : p ≠ (r.2, r.1) := fun h ↦ hr (Prod.ext (congrArg Prod.snd h).symm
      (congrArg Prod.fst h).symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `(swapIntertwiner d₁ d₂)ᴴ = swapIntertwiner d₂ d₁`. -/
theorem conjTranspose_swapIntertwiner (d₁ d₂ : ℕ) :
    (swapIntertwiner d₁ d₂)ᴴ = swapIntertwiner d₂ d₁ := by
  ext p q
  simp only [Matrix.conjTranspose_apply, swapIntertwiner_apply]
  by_cases h : q = (p.2, p.1)
  · subst h; simp
  · have h' : p ≠ (q.2, q.1) := fun hp ↦ h (Prod.ext (congrArg Prod.snd hp).symm
      (congrArg Prod.fst hp).symm)
    simp [h, h']

/-- **Intertwining identity for `Ω_{CD}`** (`L907` of `arXiv:2304.11394v1`):
`D^{D, C}(Λ)^{-†} Ω_{CD} = Ω_{CD} D^{C, D}(Λ)`, i.e.,
`repABMatrix d₂ d₁ (conjTransposeInvSL A) * swapIntertwiner d₁ d₂ =
  swapIntertwiner d₁ d₂ * repABMatrix d₁ d₂ A`. -/
theorem repABMatrix_conjTransposeInvSL_mul_swapIntertwiner (d₁ d₂ : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    repABMatrix d₂ d₁ (conjTransposeInvSL A) * swapIntertwiner d₁ d₂ =
      swapIntertwiner d₁ d₂ * repABMatrix d₁ d₂ A := by
  ext p q
  simp only [Matrix.mul_apply, repABMatrix_apply, Matrix.kroneckerMap_apply,
    swapIntertwiner_apply, conjTransposeInvSL_conjTransposeInvSL]
  rw [Finset.sum_eq_single (q.2, q.1), Finset.sum_eq_single (p.2, p.1)]
  · simp [mul_comm]
  · intro r _ hr
    have hne : p ≠ (r.2, r.1) := fun h ↦ hr (Prod.ext (congrArg Prod.snd h).symm
      (congrArg Prod.fst h).symm)
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r _ hr
    simp [hr]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### 6. Clebsch–Gordan Admissibility for Half-Integer Spins (`L310–L314`, `L827`) -/

/-- Clebsch–Gordan admissibility for doubled half-integer spins `(d₁, d₂, d₃) = (2j₁, 2j₂, 2j₃)`:
`|j₁ - j₂| ≤ j₃ ≤ j₁ + j₂` with `2j₃` having the same parity as `2j₁ + 2j₂`. -/
@[expose] def IsClebschGordanHalfInt (d₁ d₂ d₃ : ℕ) : Prop :=
  TauCeti.SU2.IsClebschGordanTriple d₁ d₂ d₃

theorem isClebschGordanHalfInt_def (d₁ d₂ d₃ : ℕ) :
    IsClebschGordanHalfInt d₁ d₂ d₃ = TauCeti.SU2.IsClebschGordanTriple d₁ d₂ d₃ := rfl

@[simp]
theorem isClebschGordanHalfInt_iff {d₁ d₂ d₃ : ℕ} :
    IsClebschGordanHalfInt d₁ d₂ d₃ ↔
      d₁ ≤ d₂ + d₃ ∧ d₂ ≤ d₁ + d₃ ∧ d₃ ≤ d₁ + d₂ ∧ Even (d₁ + d₂ + d₃) :=
  TauCeti.SU2.isClebschGordanTriple_iff

instance instDecidableIsClebschGordanHalfInt (d₁ d₂ d₃ : ℕ) :
    Decidable (IsClebschGordanHalfInt d₁ d₂ d₃) :=
  TauCeti.SU2.instDecidableIsClebschGordanTriple d₁ d₂ d₃

/-- Admissibility condition `\eqref{ABCDK}` (`L310–L314` of `arXiv:2304.11394v1`) for doubled
half-integer spins `(dA, dB, dC, dD, dK) = (2A, 2B, 2C, 2D, 2K)`:
`max(|A - D|, |B - C|) ≤ K ≤ min(A + D, B + C)` with `2K, 2A + 2D, 2B + 2C` having the same
parity. -/
@[expose] def IsAdmissibleGammaDegree (dA dB dC dD dK : ℕ) : Prop :=
  IsClebschGordanHalfInt dA dD dK ∧ IsClebschGordanHalfInt dB dC dK

theorem isAdmissibleGammaDegree_def (dA dB dC dD dK : ℕ) :
    IsAdmissibleGammaDegree dA dB dC dD dK =
      (IsClebschGordanHalfInt dA dD dK ∧ IsClebschGordanHalfInt dB dC dK) := rfl

@[simp]
theorem isAdmissibleGammaDegree_iff {dA dB dC dD dK : ℕ} :
    IsAdmissibleGammaDegree dA dB dC dD dK ↔
      IsClebschGordanHalfInt dA dD dK ∧ IsClebschGordanHalfInt dB dC dK := Iff.rfl

instance instDecidableIsAdmissibleGammaDegree (dA dB dC dD dK : ℕ) :
    Decidable (IsAdmissibleGammaDegree dA dB dC dD dK) :=
  instDecidableAnd

end Papers.arxiv_2304_11394
