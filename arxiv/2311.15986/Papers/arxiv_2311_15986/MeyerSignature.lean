module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Xie, "On rank two theories with eight
   supercharges part II: Lefschetz pencils", arXiv:2311.15986 (v1),
   https://arxiv.org/abs/2311.15986. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Symplectic.MeyerCocycle
public import Papers.arxiv_2311_15986.DegenerationData
public import Papers.arxiv_2311_15986.GenusTwoFactorizations
public import Papers.arxiv_2311_15986.Representations

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Signature

/-!
# Meyer's Cocycle, Meyer's Function, and Local Signature Conservation in Genus Two

This module formalizes under standard Lean axioms the genus-two Meyer 2-cocycle `meyerTau`
(denoted `τ₂` in the paper), Meyer's rational class function `meyerFun : GenusTwoMCG → ℚ`
(denoted `φ₂`) constructed via the central extension `MeyerCentralExt`, the local signature
function `σ(F)` on singular fibers, and the conservation derivation of the non-separating (`I₁`)
and separating (`Ĩ₁`) Dehn twist counts `#I₁ = 2δ_x - d_x` and `#Ĩ₁ = d_x - δ_x`.

## Main definitions

* `Papers.arxiv_2311_15986.meyerTau`: Meyer's 2-cocycle `GenusTwoMCG → GenusTwoMCG → ℤ`, pulled
  back from `Matrix.symplecticGroup.meyerCocycle` along `sympRepReal` (named `meyerTau` to avoid
  clashing with the second Dehn twist generator `tau2 : GenusTwoMCG`).
* `Papers.arxiv_2311_15986.printedMeyerJ`, `printedMeyerBilin`: the printed `4 × 4` block form
  `[[0, I₂], [-I₂, 0]]` paired with the `(a₁, b₁, a₂, b₂)`-basis homology matrices.
* `Papers.arxiv_2311_15986.MeyerCentralExt`, `meyerBraidHom`, `meyerExtHom`, `meyerFun`: the
  rational central extension determined by `-meyerTau`, its lift from `TauCeti.BraidGroup 6` to
  `GenusTwoMCG`, and Meyer's class function `φ₂ : GenusTwoMCG → ℚ`.
* `Papers.arxiv_2311_15986.SignedMeyerCentralExt`, `signedMeyerBraidHom`: the opposite-sign
  extension determined by `+meyerTau`, witnessing that negating `meyerTau` obstructs descent to
  `GenusTwoMCG`.
* `Papers.arxiv_2311_15986.localSignatureOfDisk`, `localSignature`: the local singular-fiber
  signature `σ(F) = -φ₂(F) + sgn(f⁻¹(D))` and its invariant formula `(2/5) d_x - δ_x`.

## Main results

* Cocycle axioms (`meyerTau_cocycle`, `meyerTau_comm`, `meyerTau_one_left`, `meyerTau_one_right`,
  `meyerTau_self_inv`, `meyerTau_inv_self`, `meyerTau_inv`, `meyerTau_conj`,
  `meyerTau_mul_inv_self`, `meyerTau_mul_inv_right`, `meyerTau_cyclic`, `abs_meyerTau_le`) and
  explicit signature evaluations (`meyerTau_tau1_tau2`, `meyerTau_tau12_tau3`,
  `meyerTau_tau123_tau4`, `meyerTau_eta_tau5`, `meyerTau_zeta_zeta`, `meyerTau_zeta_sq_zeta`,
  `meyerTau_zeta_cube_zeta`, `meyerTau_zeta_pow_four_zeta`, `meyerTau_zeta_pow_five_zeta`,
  `meyerTau_zeta_zetaRev`, `meyerTau_hyperellipticInv_self`, `meyerTau_t12_t12`,
  `meyerTau_t12_sq_t12`, `meyerTau_t12_cube_self`).
* Meyer's function identities (`meyerFun_tau`, `meyerFun_one`, `meyerFun_inv`, `meyerFun_mul`,
  `meyerFun_coboundary`, `meyerFun_conj`, `meyerFun_word`, `meyerFun_of_isNonSepDehnTwist`,
  `meyerFun_hyperellipticInv`, `meyerFun_zeta`, `meyerFun_eta`, `meyerFun_sepTwist`,
  `meyerFun_of_isSepDehnTwist`).
* Local signature and conservation results (`localSignatureOfDisk_I1`,
  `localSignatureOfDisk_I1Tilde`, `localSignature_eq_decomposition`, `localSignature_I1`,
  `localSignature_I1Tilde`, `twist_counts_of_signature_conservation`,
  `global_pencil_signature_of_rational_surface`).

## Source correspondence and errata

Formalizes Section 4.3 of Dan Xie, *On rank two theories with eight supercharges part II:
Lefschetz pencils*, `arXiv:2311.15986v1` (`lefchetz.tex`,
lines 3240–3303). Two discrepancies in `arXiv:2311.15986v1` are recorded and proved:
* `printed_meyer_J_asymmetric`: pairing the `(a₁, b₁, a₂, b₂)`-basis matrices of Section 4.1 with
  the printed block matrix `[[0, I₂], [-I₂, 0]]` produces an asymmetric bilinear form on `V_{A, B}`
  (reordering to `(a₁, a₂, b₁, b₂)` via `sympBasisEquiv` aligns with `Matrix.J (Fin 2) ℝ`).
* `meyerFun_sepTwist_ne_pos_four_fifths` and `plusMeyerFun_I_sq_ne_zero`: the printed value
  `φ₂(Ĩ₁) = 4/5` has the opposite sign; the true value is `φ₂(σ) = -4/5`, which agrees with
  `σ(Ĩ₁) = -φ₂(Ĩ₁) + sgn(f⁻¹(D)) = 4/5 - 1 = -1/5`, and reversing the cocycle sign yields
  `val(I²) = 24 ≠ 0`.
-/

public section

namespace Papers.arxiv_2311_15986

open Matrix TauCeti

/-! ### Section 4.3.1: Meyer's 2-Cocycle `τ₂` and Printed-`J` Counterexample -/

/-- Meyer's 2-cocycle `τ₂ : GenusTwoMCG → GenusTwoMCG → ℤ`, pulled back from
`Matrix.symplecticGroup.meyerCocycle` along the real symplectic representation `sympRepReal`. -/
noncomputable def meyerTau (g h : GenusTwoMCG) : ℤ :=
  Matrix.symplecticGroup.meyerCocycle (sympRepReal g) (sympRepReal h)

/-- Unapplied definitional unfolding of `meyerTau`. -/
theorem meyerTau_def :
    meyerTau = fun g h : GenusTwoMCG ↦
      Matrix.symplecticGroup.meyerCocycle (sympRepReal g) (sympRepReal h) := (rfl)

/-- Evaluation of `meyerTau`. -/
theorem meyerTau_apply (g h : GenusTwoMCG) :
    meyerTau g h = Matrix.symplecticGroup.meyerCocycle (sympRepReal g) (sympRepReal h) := (rfl)

/-- The 2-cocycle identity `τ₂(g, h) + τ₂(g h, k) = τ₂(g, h k) + τ₂(h, k)`. -/
theorem meyerTau_cocycle (g h k : GenusTwoMCG) :
    meyerTau g h + meyerTau (g * h) k = meyerTau g (h * k) + meyerTau h k := by
  simp only [meyerTau_apply, map_mul]
  exact Matrix.symplecticGroup.meyerCocycle_cocycle (sympRepReal g) (sympRepReal h) (sympRepReal k)

/-- Symmetry `τ₂(g, h) = τ₂(h, g)` of Meyer's 2-cocycle. -/
theorem meyerTau_comm (g h : GenusTwoMCG) : meyerTau g h = meyerTau h g :=
  Matrix.symplecticGroup.meyerCocycle_comm (sympRepReal g) (sympRepReal h)

/-- Left normalization `τ₂(1, h) = 0`. -/
@[simp] theorem meyerTau_one_left (h : GenusTwoMCG) : meyerTau 1 h = 0 := by
  rw [meyerTau_apply, map_one]; exact Matrix.symplecticGroup.meyerCocycle_one_left (sympRepReal h)

/-- Right normalization `τ₂(g, 1) = 0`. -/
@[simp] theorem meyerTau_one_right (g : GenusTwoMCG) : meyerTau g 1 = 0 := by
  rw [meyerTau_apply, map_one]; exact Matrix.symplecticGroup.meyerCocycle_one_right (sympRepReal g)

/-- Right inverse vanishing `τ₂(g, g⁻¹) = 0`. -/
@[simp] theorem meyerTau_self_inv (g : GenusTwoMCG) : meyerTau g g⁻¹ = 0 := by
  rw [meyerTau_apply, map_inv]; exact Matrix.symplecticGroup.meyerCocycle_self_inv (sympRepReal g)

/-- Left inverse vanishing `τ₂(g⁻¹, g) = 0`. -/
@[simp] theorem meyerTau_inv_self (g : GenusTwoMCG) : meyerTau g⁻¹ g = 0 := by
  rw [meyerTau_apply, map_inv]; exact Matrix.symplecticGroup.meyerCocycle_inv_self (sympRepReal g)

/-- Inversion antisymmetry `τ₂(g⁻¹, h⁻¹) = -τ₂(g, h)`. -/
theorem meyerTau_inv (g h : GenusTwoMCG) : meyerTau g⁻¹ h⁻¹ = -meyerTau g h := by
  simp only [meyerTau_apply, map_inv]
  exact Matrix.symplecticGroup.meyerCocycle_inv (sympRepReal g) (sympRepReal h)

/-- Conjugation invariance `τ₂(k g k⁻¹, k h k⁻¹) = τ₂(g, h)`. -/
theorem meyerTau_conj (g h k : GenusTwoMCG) :
    meyerTau (k * g * k⁻¹) (k * h * k⁻¹) = meyerTau g h := by
  simp only [meyerTau_apply, map_mul, map_inv]
  exact Matrix.symplecticGroup.meyerCocycle_conj (sympRepReal g) (sympRepReal h) (sympRepReal k)

/-- Right-cancellation identity `τ₂(g h, h⁻¹) = -τ₂(g, h)`. -/
theorem meyerTau_mul_inv_self (g h : GenusTwoMCG) : meyerTau (g * h) h⁻¹ = -meyerTau g h := by
  simp only [meyerTau_apply, map_mul, map_inv]
  exact Matrix.symplecticGroup.meyerCocycle_mul_inv_self (sympRepReal g) (sympRepReal h)

/-- Left-cancellation identity `τ₂(g h, g⁻¹) = -τ₂(g, h)`. -/
theorem meyerTau_mul_inv_right (g h : GenusTwoMCG) : meyerTau (g * h) g⁻¹ = -meyerTau g h := by
  simp only [meyerTau_apply, map_mul, map_inv]
  exact Matrix.symplecticGroup.meyerCocycle_mul_inv_right (sympRepReal g) (sympRepReal h)

/-- Cyclic invariance: if `g * h * k = 1`, then `τ₂(g, h) = τ₂(h, k)`. -/
theorem meyerTau_cyclic {g h k : GenusTwoMCG} (hghk : g * h * k = 1) :
    meyerTau g h = meyerTau h k := by
  have hS : sympRepReal g * sympRepReal h * sympRepReal k = 1 := by
    rw [← map_mul, ← map_mul, hghk, map_one]
  exact Matrix.symplecticGroup.meyerCocycle_cyclic hS

/-- Sharp genus-two signature bound `|τ₂(g, h)| ≤ 4`. -/
theorem abs_meyerTau_le (g h : GenusTwoMCG) : |meyerTau g h| ≤ 4 := by
  have h := Matrix.symplecticGroup.abs_meyerCocycle_le (sympRepReal g) (sympRepReal h)
  simpa [meyerTau_apply] using h

/-- The `4 × 4` block matrix `[[0, I₂], [-I₂, 0]]` printed in Section 4.3. -/
def printedMeyerJ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]]

/-- Defining formula for `printedMeyerJ`. -/
theorem printedMeyerJ_def :
    printedMeyerJ =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]] := (rfl)

/-- The printed Meyer bilinear pairing `(x₁ + y₁)ᵀ J (I₄ - B) y₂` using `printedMeyerJ` on
`ℝ⁴ × ℝ⁴`. -/
def printedMeyerBilin (_A B : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : ℝ :=
  (u.1 + u.2) ⬝ᵥ printedMeyerJ *ᵥ ((1 - B) *ᵥ v.2)

/-- Unapplied definitional unfolding of `printedMeyerBilin`. -/
theorem printedMeyerBilin_def :
    printedMeyerBilin = fun (_A B : Matrix (Fin 4) (Fin 4) ℝ)
      (u v : (Fin 4 → ℝ) × (Fin 4 → ℝ)) ↦
      (u.1 + u.2) ⬝ᵥ printedMeyerJ *ᵥ ((1 - B) *ᵥ v.2) := (rfl)

/-- Evaluation of `printedMeyerBilin`. -/
@[simp] theorem printedMeyerBilin_apply (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    printedMeyerBilin A B u v = (u.1 + u.2) ⬝ᵥ printedMeyerJ *ᵥ ((1 - B) *ᵥ v.2) := (rfl)

/-- Counterexample showing that combining the `(a₁, b₁, a₂, b₂)`-basis homology matrices of Section
4.1 with the printed matrix `printedMeyerJ = [[0, I₂], [-I₂, 0]]` fails to yield a symmetric
bilinear form on `V_{A, B}`: for `A = B = homologyMat tau1`, concrete vectors `u, v ∈ V_{A, B}`
satisfy `printedMeyerBilin A B u v = -1 ≠ 0 = printedMeyerBilin A B v u`. -/
theorem printed_meyer_J_asymmetric :
    let A : Matrix (Fin 4) (Fin 4) ℝ := (homologyMat tau1).map (Int.castRingHom ℝ)
    let Ainv : Matrix (Fin 4) (Fin 4) ℝ := (homologyMat tau1⁻¹).map (Int.castRingHom ℝ)
    let u : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (![0, 0, 1, 0], ![0, 0, 0, 0])
    let v : (Fin 4 → ℝ) × (Fin 4 → ℝ) := (![0, 1, 0, 0], ![0, 1, 0, 0])
    A * Ainv = 1 ∧
      (1 - Ainv) *ᵥ u.1 + (1 - A) *ᵥ u.2 = 0 ∧
      (1 - Ainv) *ᵥ v.1 + (1 - A) *ᵥ v.2 = 0 ∧
      printedMeyerBilin A A u v ≠ printedMeyerBilin A A v u := by
  have hinv_int : homologyMat tau1⁻¹ =
      Matrix.of ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
    let M : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    have hmul : homologyMat tau1 * M = 1 := by rw [homologyMat_tau1, homologyTauMat_zero]; decide
    rw [← mul_one (homologyMat tau1⁻¹), ← hmul, ← Matrix.mul_assoc, homologyMat_inv_mul, one_mul]
  dsimp only
  rw [homologyMat_tau1, homologyTauMat_zero, hinv_int]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Int.castRingHom]
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Int.castRingHom]
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Int.castRingHom]
  · rw [printedMeyerBilin_apply, printedMeyerBilin_apply, printedMeyerJ_def]
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Int.castRingHom]

/-! ### Section 4.3.2: Exact Signature Evaluations for `τ₂` -/

private theorem castMat_zero {m n : Type*} :
    (0 : Matrix m n ℤ).map (Int.castRingHom ℝ) = 0 := by
  ext i j; simp

private theorem castMat_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map (Int.castRingHom ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem castMat_add {m n : Type*} (A B : Matrix m n ℤ) :
    (A + B).map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) + B.map (Int.castRingHom ℝ) := by
  ext i j; simp

private theorem castMat_sub {m n : Type*} (A B : Matrix m n ℤ) :
    (A - B).map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) - B.map (Int.castRingHom ℝ) := by
  ext i j; simp

private theorem castMat_mul {m n p : Type*} [Fintype n]
    (A : Matrix m n ℤ) (B : Matrix n p ℤ) :
    (A * B).map (Int.castRingHom ℝ) =
      A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private theorem castMat_smul {m n : Type*} (s : ℤ) (A : Matrix m n ℤ) :
    (s • A).map (Int.castRingHom ℝ) = (s : ℝ) • A.map (Int.castRingHom ℝ) := by
  ext i j; simp [Matrix.map_apply]

private theorem castMat_transpose {m n : Type*} (A : Matrix m n ℤ) :
    Aᵀ.map (Int.castRingHom ℝ) = (A.map (Int.castRingHom ℝ))ᵀ := rfl

private theorem castMat_diagonal {n : Type*} [DecidableEq n] (d : n → ℤ) :
    (Matrix.diagonal d).map (Int.castRingHom ℝ) = Matrix.diagonal (fun i ↦ (d i : ℝ)) := by
  ext i j; by_cases h : i = j <;> simp [h]

private theorem submatrix_mulVec_comp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) (v : α → ℝ) :
    M.submatrix e e *ᵥ v = (M *ᵥ (v ∘ e.symm)) ∘ e := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.submatrix_apply]
  exact (Fintype.sum_equiv e (fun x ↦ M (e a) (e x) * v x)
    (fun y ↦ M (e a) y * v (e.symm y)) fun x ↦ by simp).trans rfl

private theorem dotProduct_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (u v : β → ℝ) : (u ∘ e) ⬝ᵥ (v ∘ e) = u ⬝ᵥ v :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

private theorem coe_sympRepReal_eq (g : GenusTwoMCG) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : homologyMat g = M) :
    (sympRepReal g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (M.map (Int.castRingHom ℝ)).submatrix sympBasisEquiv sympBasisEquiv := by
  rw [coe_sympRepReal, coe_sympRep_eq_submatrix_homologyMat, hM]; rfl

private theorem coe_sympRepReal_inv_eq (g : GenusTwoMCG) {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : homologyMat g * M = 1) :
    (↑(sympRepReal g)⁻¹ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (M.map (Int.castRingHom ℝ)).submatrix sympBasisEquiv sympBasisEquiv := by
  have hinv : homologyMat g⁻¹ = M := by
    rw [← mul_one (homologyMat g⁻¹), ← hM, ← Matrix.mul_assoc, homologyMat_inv_mul, one_mul]
  rw [← map_inv]
  exact coe_sympRepReal_eq g⁻¹ hinv

private theorem matrix_J_eq_submatrix_neg_homologyJ :
    Matrix.J (Fin 2) ℝ =
      ((-homologyJ).map (Int.castRingHom ℝ)).submatrix sympBasisEquiv sympBasisEquiv := by
  have h1 : Matrix.J (Fin 2) ℤ = (-homologyJ).submatrix sympBasisEquiv sympBasisEquiv := by
    ext x y
    have h := congrFun (congrFun homologyJ_submatrix_sympBasisEquiv x) y
    simp only [Matrix.submatrix_apply, Matrix.neg_apply] at h ⊢
    linarith
  have h2 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ ↦
    M.map (Int.castRingHom ℝ)) h1
  rw [Matrix.map_J] at h2
  exact h2.trans (by ext x y; rfl)

private theorem meyerTau_eq_zero_of_int_proj {g h : GenusTwoMCG}
    {M_Ainv M_B R : Matrix (Fin 4) (Fin 4) ℤ}
    (hAinv : homologyMat g * M_Ainv = 1) (hB : homologyMat h = M_B)
    (hRA : R * (1 - M_Ainv) = 0) (hRB : R * (1 - M_B) = 1 - M_B) :
    meyerTau g h = 0 := by
  have hA' := coe_sympRepReal_inv_eq g hAinv
  have hB' := coe_sympRepReal_eq h hB
  let A := sympRepReal g
  let B := sympRepReal h
  let ω := Matrix.symplecticGroup.stdSymplecticForm (Fin 2)
  have hRA_R : R.map (Int.castRingHom ℝ) * (1 - M_Ainv.map (Int.castRingHom ℝ)) = 0 := by
    have := congrArg (Matrix.map · (Int.castRingHom ℝ)) hRA
    simpa only [castMat_mul, castMat_sub, castMat_one, castMat_zero] using this
  have hRB_R : R.map (Int.castRingHom ℝ) * (1 - M_B.map (Int.castRingHom ℝ)) =
      1 - M_B.map (Int.castRingHom ℝ) := by
    have := congrArg (Matrix.map · (Int.castRingHom ℝ)) hRB
    simpa only [castMat_mul, castMat_sub, castMat_one] using this
  have hform : ω.meyerForm (Matrix.symplecticGroup.toLinearEquiv A)
      (Matrix.symplecticGroup.toLinearEquiv B) = 0 := by
    ext ⟨⟨u, v⟩, huv⟩
    have hm := (ω.mem_meyerSubspace_iff _ _ _).mp huv
    simp only [Matrix.symplecticGroup.toLinearEquiv_apply,
      Matrix.symplecticGroup.toLinearEquiv_symm_apply, A, B, hA', hB'] at hm
    have h4 : (1 - M_Ainv.map (Int.castRingHom ℝ)) *ᵥ (u ∘ sympBasisEquiv.symm) +
        (1 - M_B.map (Int.castRingHom ℝ)) *ᵥ (v ∘ sympBasisEquiv.symm) = 0 := by
      ext j
      have hje := congrFun hm (sympBasisEquiv.symm j)
      rw [submatrix_mulVec_comp, submatrix_mulVec_comp] at hje
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Function.comp_apply,
        Equiv.apply_symm_apply, Matrix.sub_mulVec, Matrix.one_mulVec] using hje
    have hv4 : (1 - M_B.map (Int.castRingHom ℝ)) *ᵥ (v ∘ sympBasisEquiv.symm) = 0 := by
      have hm' := congrArg (fun w ↦ R.map (Int.castRingHom ℝ) *ᵥ w) h4
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRA_R, hRB_R,
        Matrix.zero_mulVec, zero_add, Matrix.mulVec_zero] at hm'
      exact hm'
    have hv0 : v - (B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *ᵥ v = 0 := by
      ext s
      have hs := congrFun hv4 (sympBasisEquiv s)
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hs
      simpa only [B, hB', submatrix_mulVec_comp, Pi.sub_apply, Pi.zero_apply,
        Function.comp_apply, Equiv.symm_apply_apply] using hs
    rw [TauCeti.SymplecticForm.meyerForm_apply, Matrix.symplecticGroup.stdSymplecticForm_apply,
      Matrix.symplecticGroup.toLinearEquiv_apply, hv0, Matrix.mulVec_zero, dotProduct_zero,
      zero_apply]
  rw [meyerTau_apply, Matrix.symplecticGroup.meyerCocycle_def,
    TauCeti.SymplecticForm.meyerCocycle_def, hform, QuadraticForm.signature_zero]

private theorem meyerTau_eq_of_int_cert {k : ℕ} {g h : GenusTwoMCG}
    {M_Ainv M_B : Matrix (Fin 4) (Fin 4) ℤ}
    {X Y : Matrix (Fin 4) (Fin k) ℤ} {Cu Cv : Matrix (Fin k) (Fin 4) ℤ}
    {Rx Ry : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} {P : Matrix (Fin k) (Fin k) ℤ} {d : Fin k → ℤ}
    (hs : s ≠ 0) (hAinv : homologyMat g * M_Ainv = 1) (hB : homologyMat h = M_B)
    (hmem : (1 - M_Ainv) * X + (1 - M_B) * Y = 0)
    (hXCu : X * Cu - s • (1 : Matrix (Fin 4) (Fin 4) ℤ) = Rx * (1 - M_Ainv))
    (hXCv : X * Cv = Rx * (1 - M_B))
    (hYCu : Y * Cu = Ry * (1 - M_Ainv))
    (hYCv : Y * Cv - s • (1 : Matrix (Fin 4) (Fin 4) ℤ) = Ry * (1 - M_B))
    (hPL : (Matrix.of fun i j : Fin k ↦ if i.val < j.val then P i j else 0) = 0)
    (hPdiag : ∀ i : Fin k, P i i ≠ 0)
    (hd : P * ((X + Y)ᵀ * (-homologyJ) * ((1 - M_B) * Y)) * Pᵀ = Matrix.diagonal d) :
    meyerTau g h = ∑ i : Fin k, if 0 < d i then (1 : ℤ) else if d i < 0 then -1 else 0 := by
  have hA' := coe_sympRepReal_inv_eq g hAinv
  have hB' := coe_sympRepReal_eq h hB
  let Xr : Matrix (Fin 4) (Fin k) ℝ := X.map (Int.castRingHom ℝ)
  let Yr : Matrix (Fin 4) (Fin k) ℝ := Y.map (Int.castRingHom ℝ)
  let Ar : Matrix (Fin 4) (Fin 4) ℝ := M_Ainv.map (Int.castRingHom ℝ)
  let Br : Matrix (Fin 4) (Fin 4) ℝ := M_B.map (Int.castRingHom ℝ)
  let x : Fin k → (Fin 2 ⊕ Fin 2 → ℝ) := fun i s ↦ Xr (sympBasisEquiv s) i
  let y : Fin k → (Fin 2 ⊕ Fin 2 → ℝ) := fun i s ↦ Yr (sympBasisEquiv s) i
  have hsum_col : ∀ (M : Matrix (Fin 4) (Fin k) ℝ) (c : Fin k → ℝ) (a : Fin 2 ⊕ Fin 2),
      (∑ i : Fin k, c i • fun s : Fin 2 ⊕ Fin 2 ↦ M (sympBasisEquiv s) i) a =
        (M *ᵥ c) (sympBasisEquiv a) := fun M c a ↦ by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hspec := Matrix.symplecticGroup.meyerCocycle_eq_signature_of_span
    (sympRepReal g) (sympRepReal h) x y
    (fun i ↦ by
      have hm : (1 - Ar) * Xr + (1 - Br) * Yr = 0 := by
        have := congrArg (Matrix.map · (Int.castRingHom ℝ)) hmem
        simpa only [castMat_add, castMat_mul, castMat_sub, castMat_one, castMat_zero] using this
      rw [hA', hB']
      ext a
      have entry := congrFun (congrFun hm (sympBasisEquiv a)) i
      have hx_comp : x i ∘ sympBasisEquiv.symm = fun r ↦ Xr r i := by ext r; simp [x]
      have hy_comp : y i ∘ sympBasisEquiv.symm = fun r ↦ Yr r i := by ext r; simp [y]
      rw [submatrix_mulVec_comp, submatrix_mulVec_comp]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Function.comp_apply, hx_comp, hy_comp]
      simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.mulVec, dotProduct, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.zero_apply, x, y, Ar, Br] using
        entry)
    (fun u v huv ↦ by
      rw [hA', hB'] at huv
      let u4 : Fin 4 → ℝ := u ∘ sympBasisEquiv.symm
      let v4 : Fin 4 → ℝ := v ∘ sympBasisEquiv.symm
      have h4 : (1 - Ar) *ᵥ u4 + (1 - Br) *ᵥ v4 = 0 := by
        ext j
        have hj := congrFun huv (sympBasisEquiv.symm j)
        rw [submatrix_mulVec_comp, submatrix_mulVec_comp] at hj
        simpa only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Function.comp_apply,
          Equiv.apply_symm_apply, Matrix.sub_mulVec, Matrix.one_mulVec, u4, v4, Ar, Br] using hj
      have hsR : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs
      let Cur := Cu.map (Int.castRingHom ℝ)
      let Cvr := Cv.map (Int.castRingHom ℝ)
      let Rxr := Rx.map (Int.castRingHom ℝ)
      let Ryr := Ry.map (Int.castRingHom ℝ)
      let c : Fin k → ℝ := (s : ℝ)⁻¹ • (Cur *ᵥ u4 + Cvr *ᵥ v4)
      have hXCu_R : Xr * Cur - (s : ℝ) • 1 = Rxr * (1 - Ar) := by
        have := congrArg (Matrix.map · (Int.castRingHom ℝ)) hXCu
        simpa only [castMat_sub, castMat_mul, castMat_smul, castMat_one] using this
      have hXCv_R : Xr * Cvr = Rxr * (1 - Br) := by
        have := congrArg (Matrix.map · (Int.castRingHom ℝ)) hXCv
        simpa only [castMat_mul, castMat_sub, castMat_one] using this
      have hYCu_R : Yr * Cur = Ryr * (1 - Ar) := by
        have := congrArg (Matrix.map · (Int.castRingHom ℝ)) hYCu
        simpa only [castMat_mul, castMat_sub, castMat_one] using this
      have hYCv_R : Yr * Cvr - (s : ℝ) • 1 = Ryr * (1 - Br) := by
        have := congrArg (Matrix.map · (Int.castRingHom ℝ)) hYCv
        simpa only [castMat_sub, castMat_mul, castMat_smul, castMat_one] using this
      have hXc : Xr *ᵥ c = u4 := by
        have hdiff : (Xr * Cur - (s : ℝ) • 1) *ᵥ u4 + (Xr * Cvr) *ᵥ v4 = 0 := by
          rw [hXCu_R, hXCv_R, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
            h4, Matrix.mulVec_zero]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec] at hdiff
        have heq : Xr *ᵥ (Cur *ᵥ u4 + Cvr *ᵥ v4) = (s : ℝ) • u4 := by
          rw [Matrix.mulVec_add]; exact sub_eq_zero.mp (by rw [← hdiff]; abel)
        rw [show c = (s : ℝ)⁻¹ • (Cur *ᵥ u4 + Cvr *ᵥ v4) from rfl, Matrix.mulVec_smul,
          heq, inv_smul_smul₀ hsR]
      have hYc : Yr *ᵥ c = v4 := by
        have hdiff : (Yr * Cur) *ᵥ u4 + (Yr * Cvr - (s : ℝ) • 1) *ᵥ v4 = 0 := by
          rw [hYCu_R, hYCv_R, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_add,
            h4, Matrix.mulVec_zero]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec] at hdiff
        have heq : Yr *ᵥ (Cur *ᵥ u4 + Cvr *ᵥ v4) = (s : ℝ) • v4 := by
          rw [Matrix.mulVec_add]; exact sub_eq_zero.mp (by rw [← hdiff]; abel)
        rw [show c = (s : ℝ)⁻¹ • (Cur *ᵥ u4 + Cvr *ᵥ v4) from rfl, Matrix.mulVec_smul,
          heq, inv_smul_smul₀ hsR]
      refine ⟨c, ?_, ?_⟩
      · ext a; rw [hsum_col Xr c a, hXc]; simp [u4]
      · ext a; rw [hsum_col Yr c a, hYc]; simp [v4])
  let G_int : Matrix (Fin k) (Fin k) ℤ := (X + Y)ᵀ * (-homologyJ) * ((1 - M_B) * Y)
  let Jr : Matrix (Fin 4) (Fin 4) ℝ := (-homologyJ).map (Int.castRingHom ℝ)
  have hG : (Matrix.of fun i j : Fin k ↦
      (x i + y i) ⬝ᵥ Matrix.J (Fin 2) ℝ *ᵥ
        (y j - (sympRepReal h : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) *ᵥ y j)) =
      G_int.map (Int.castRingHom ℝ) := by
    rw [hB', matrix_J_eq_submatrix_neg_homologyJ]
    ext i j
    have hyj_comp : y j ∘ sympBasisEquiv.symm = fun r ↦ Yr r j := by ext r; simp [y]
    have hyj : y j - Br.submatrix sympBasisEquiv sympBasisEquiv *ᵥ y j =
        ((1 - Br) *ᵥ (fun r ↦ Yr r j)) ∘ sympBasisEquiv := by
      ext a
      rw [submatrix_mulVec_comp, hyj_comp]
      simp only [Pi.sub_apply, Function.comp_apply, y, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hxy : x i + y i = (fun r ↦ Xr r i + Yr r i) ∘ sympBasisEquiv := rfl
    rw [Matrix.of_apply, hyj, submatrix_mulVec_comp, hxy]
    have hcomp : (((1 - Br) *ᵥ fun r ↦ Yr r j) ∘ sympBasisEquiv) ∘ sympBasisEquiv.symm =
        (1 - Br) *ᵥ fun r ↦ Yr r j := by ext r; simp
    rw [hcomp, dotProduct_comp_equiv]
    have hGmap : G_int.map (Int.castRingHom ℝ) = (Xr + Yr)ᵀ * Jr * ((1 - Br) * Yr) := by
      simp only [G_int, castMat_mul, castMat_transpose, castMat_add, castMat_sub, castMat_one,
        Xr, Yr, Br, Jr]
    rw [hGmap, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
    congr 1
  have hPL_R : (P.map (Int.castRingHom ℝ)).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i.val < j.val := OrderDual.toDual_lt_toDual.mp hij
    have hp := congrFun (congrFun hPL i) j
    simp only [Matrix.of_apply, Matrix.zero_apply, hij', ↓reduceIte] at hp
    simp [Matrix.map_apply, hp]
  have hPunit : IsUnit (P.map (Int.castRingHom ℝ)).det := by
    rw [isUnit_iff_ne_zero, hPL_R.det_ne_zero_iff]
    intro i; simp [Matrix.map_apply, Matrix.diag_apply, hPdiag i]
  have hd_R : P.map (Int.castRingHom ℝ) * G_int.map (Int.castRingHom ℝ) *
      (P.map (Int.castRingHom ℝ))ᵀ = Matrix.diagonal (fun i ↦ (d i : ℝ)) := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) hd
    simpa only [castMat_mul, castMat_transpose, castMat_diagonal, G_int] using h
  rw [meyerTau_apply, hspec, hG, Matrix.signature_eq_of_congr_diagonal hPunit hd_R]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hlt1 : (0 : ℝ) < (d i : ℝ) ↔ (0 : ℤ) < d i := Int.cast_pos
  have hlt2 : (d i : ℝ) < (0 : ℝ) ↔ d i < (0 : ℤ) := Int.cast_lt_zero
  simp only [hlt1, hlt2]

private theorem meyerTau_eq_of_int_inv_cert {g h : GenusTwoMCG}
    {M_Ainv M_B Rx P : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} {d : Fin 4 → ℤ}
    (hs : s ≠ 0) (hAinv : homologyMat g * M_Ainv = 1) (hB : homologyMat h = M_B)
    (hRx : Rx * (1 - M_Ainv) = -s • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hRx' : (1 - M_Ainv) * Rx = -s • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hPL : (Matrix.of fun i j : Fin 4 ↦ if i.val < j.val then P i j else 0) = 0)
    (hPdiag : ∀ i : Fin 4, P i i ≠ 0)
    (hd : P * ((Rx * (1 - M_B) + s • 1)ᵀ * (-homologyJ) * ((1 - M_B) * (s • 1))) * Pᵀ =
      Matrix.diagonal d) :
    meyerTau g h = ∑ i : Fin 4, if 0 < d i then (1 : ℤ) else if d i < 0 then -1 else 0 :=
  meyerTau_eq_of_int_cert (X := Rx * (1 - M_B)) (Y := s • 1) (Cu := 0) (Cv := 1) (Rx := Rx)
    (Ry := 0) (s := s) (P := P) (d := d) hs hAinv hB
    (by
      rw [← Matrix.mul_assoc, hRx', Matrix.smul_mul, Matrix.mul_smul, neg_smul,
        Matrix.one_mul, Matrix.mul_one, neg_add_cancel])
    (by rw [Matrix.mul_zero, zero_sub, hRx, neg_smul])
    (by rw [Matrix.mul_one])
    (by rw [Matrix.mul_zero, Matrix.zero_mul])
    (by rw [Matrix.mul_one, sub_self, Matrix.zero_mul])
    hPL hPdiag hd

/-- `τ₂(τ₁, τ₂) = 0`. -/
theorem meyerTau_tau1_tau2 : meyerTau tau1 tau2 = 0 :=
  meyerTau_eq_zero_of_int_proj
    (M_Ainv := Matrix.of ![![1, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])
    (M_B := homologyTauMat 1)
    (R := Matrix.of ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
    (by rw [homologyMat_tau1, homologyTauMat_zero]; decide) homologyMat_tau2
    (by decide) (by rw [homologyTauMat_one]; decide)

/-- `τ₂(τ₁ τ₂, τ₃) = 0`. -/
theorem meyerTau_tau12_tau3 : meyerTau (tau1 * tau2) tau3 = 0 :=
  meyerTau_eq_zero_of_int_proj
    (M_Ainv := Matrix.of ![![1, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])
    (M_B := homologyTauMat 2)
    (R := Matrix.of ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1]])
    (by rw [homologyMat_mul, homologyMat_tau1, homologyMat_tau2, homologyTauMat_zero,
      homologyTauMat_one]; decide)
    homologyMat_tau3 (by decide) (by rw [homologyTauMat_two]; decide)

/-- `τ₂(τ₁ τ₂ τ₃, τ₄) = 0`. -/
theorem meyerTau_tau123_tau4 : meyerTau (tau1 * tau2 * tau3) tau4 = 0 :=
  meyerTau_eq_zero_of_int_proj
    (M_Ainv := Matrix.of ![![0, 1, -1, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![-1, 0, -1, 1]])
    (M_B := homologyTauMat 3)
    (R := Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]])
    (by rw [homologyMat_mul, homologyMat_mul, homologyMat_tau1, homologyMat_tau2, homologyMat_tau3,
      homologyTauMat_zero, homologyTauMat_one, homologyTauMat_two]; decide)
    homologyMat_tau4 (by decide) (by rw [homologyTauMat_three]; decide)

/-- `τ₂(η, τ₅) = 1`. -/
theorem meyerTau_eta_tau5 : meyerTau eta tau5 = 1 := by
  have h := meyerTau_eq_of_int_inv_cert (g := eta) (h := tau5) (s := 1)
    (M_Ainv := Matrix.of ![![0, 1, -1, 0], ![-1, 0, 0, 0], ![-1, 0, 0, 1], ![-1, 0, -1, 1]])
    (M_B := homologyTauMat 4)
    (Rx := Matrix.of ![![-1, -1, 0, 1], ![1, 0, 0, -1], ![1, 1, 0, -2], ![0, 0, 1, -1]])
    (P := 1) (d := ![0, 0, 3, 0]) (by decide)
    (by rw [homologyMat_eta]; decide) homologyMat_tau5 (by decide) (by decide)
    (by decide) (by decide) (by rw [homologyTauMat_four, homologyJ_def]; decide)
  rw [h]; decide

/-- `τ₂(ζ, ζ) = 4`. -/
theorem meyerTau_zeta_zeta : meyerTau zeta zeta = 4 := by
  have h := meyerTau_eq_of_int_inv_cert (g := zeta) (h := zeta) (s := 3)
    (M_Ainv := Matrix.of ![![0, 1, -1, 0], ![-1, 0, 0, 0], ![-1, 0, 0, 1], ![0, 0, -1, 0]])
    (M_B := Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, -1], ![0, 0, 0, -1], ![0, -1, 1, 0]])
    (Rx := Matrix.of ![![-2, -2, 1, 1], ![2, -1, -1, -1], ![1, 1, -2, -2], ![-1, -1, 2, -1]])
    (P := Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 1, 2, 0], ![1, 0, 0, 2]])
    (d := ![18, 18, 54, 54]) (by decide)
    (by rw [homologyMat_zeta]; decide) homologyMat_zeta (by decide) (by decide)
    (by decide) (by decide) (by rw [homologyJ_def]; decide)
  rw [h]; decide

/-- `τ₂(ζ², ζ) = 2`. -/
theorem meyerTau_zeta_sq_zeta : meyerTau (zeta ^ 2) zeta = 2 := by
  have h := meyerTau_eq_of_int_inv_cert (g := zeta ^ 2) (h := zeta) (s := 3)
    (M_Ainv := Matrix.of ![![0, 0, 0, -1], ![0, -1, 1, 0], ![0, -1, 0, 0], ![1, 0, 0, -1]])
    (M_B := Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, -1], ![0, 0, 0, -1], ![0, -1, 1, 0]])
    (Rx := Matrix.of ![![-2, 0, 0, 1], ![0, -1, -1, 0], ![0, 1, -2, 0], ![-1, 0, 0, -1]])
    (P := Matrix.of ![![1, 0, 0, 0], ![-1, 2, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 1]])
    (d := ![6, 18, 0, 0]) (by decide)
    (by rw [homologyMat_pow, homologyMat_zeta]; decide) homologyMat_zeta (by decide) (by decide)
    (by decide) (by decide) (by rw [homologyJ_def]; decide)
  rw [h]; decide

/-- `τ₂(ζ³, ζ) = 2`, deduced from `τ₂(ζ², ζ) = 2` by cyclic invariance on `ζ² · ζ · ζ³ = 1`. -/
theorem meyerTau_zeta_cube_zeta : meyerTau (zeta ^ 3) zeta = 2 := by
  have hcyc : zeta ^ 2 * zeta * zeta ^ 3 = 1 := by
    calc zeta ^ 2 * zeta * zeta ^ 3 = zeta ^ 6 := by rw [← pow_succ, ← pow_add]
      _ = 1 := zeta_pow_six
  rw [meyerTau_comm, ← meyerTau_cyclic hcyc, meyerTau_zeta_sq_zeta]

/-- `τ₂(ζ⁴, ζ) = 4`, deduced from `τ₂(ζ, ζ) = 4` by cyclic invariance on `ζ · ζ · ζ⁴ = 1`. -/
theorem meyerTau_zeta_pow_four_zeta : meyerTau (zeta ^ 4) zeta = 4 := by
  have hcyc : zeta * zeta * zeta ^ 4 = 1 := by
    calc zeta * zeta * zeta ^ 4 = zeta ^ 6 := by rw [← sq, ← pow_add]
      _ = 1 := zeta_pow_six
  rw [meyerTau_comm, ← meyerTau_cyclic hcyc, meyerTau_zeta_zeta]

/-- `τ₂(ζ⁵, ζ) = 0`, since `ζ⁵ = ζ⁻¹`. -/
theorem meyerTau_zeta_pow_five_zeta : meyerTau (zeta ^ 5) zeta = 0 := by
  have hz5 : zeta ^ 5 = zeta⁻¹ :=
    eq_inv_of_mul_eq_one_left ((pow_succ zeta 5).symm.trans zeta_pow_six)
  rw [hz5, meyerTau_inv_self]

/-- `τ₂(ζ, ζ_rev) = 4`. -/
theorem meyerTau_zeta_zetaRev : meyerTau zeta zetaRev = 4 := by
  have h := meyerTau_eq_of_int_inv_cert (g := zeta) (h := zetaRev) (s := 3)
    (M_Ainv := Matrix.of ![![0, 1, -1, 0], ![-1, 0, 0, 0], ![-1, 0, 0, 1], ![0, 0, -1, 0]])
    (M_B := Matrix.of ![![0, -1, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, -1], ![0, 0, 1, 0]])
    (Rx := Matrix.of ![![-2, -2, 1, 1], ![2, -1, -1, -1], ![1, 1, -2, -2], ![-1, -1, 2, -1]])
    (P := Matrix.of ![![1, 0, 0, 0], ![-1, 4, 0, 0], ![2, 2, 5, 0], ![2, 2, 1, 4]])
    (d := ![24, 360, 360, 216]) (by decide)
    (by rw [homologyMat_zeta]; decide)
    (by
      rw [zetaRev_def, homologyMat_mul, homologyMat_mul, homologyMat_mul, homologyMat_mul,
        homologyMat_tau1, homologyMat_tau2, homologyMat_tau3, homologyMat_tau4, homologyMat_tau5,
        homologyTauMat_zero, homologyTauMat_one, homologyTauMat_two, homologyTauMat_three,
        homologyTauMat_four]; decide)
    (by decide) (by decide) (by decide) (by decide) (by rw [homologyJ_def]; decide)
  rw [h]; decide

/-- `τ₂(I, I) = 0`, since `I⁻¹ = I`. -/
@[simp] theorem meyerTau_hyperellipticInv_self :
    meyerTau hyperellipticInv hyperellipticInv = 0 := by
  nth_rw 2 [← hyperellipticInv_inv]; exact meyerTau_self_inv hyperellipticInv

/-- `τ₂(τ₁ τ₂, τ₁ τ₂) = 2`. -/
theorem meyerTau_t12_t12 : meyerTau (tau1 * tau2) (tau1 * tau2) = 2 := by
  have h := meyerTau_eq_of_int_cert (k := 6) (g := tau1 * tau2) (h := tau1 * tau2) (s := 1)
    (M_Ainv := Matrix.of ![![1, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])
    (M_B := Matrix.of ![![0, -1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])
    (X := Matrix.of ![![0, 0, 0, -1, 0, 0], ![0, 0, 1, 1, 0, 0],
      ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]])
    (Y := Matrix.of ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]])
    (Cu := Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
    (Cv := Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0],
      ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])
    (Rx := Matrix.of ![![-1, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]) (Ry := 0)
    (P := Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 0, -1, 2, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]])
    (d := ![0, 0, 2, 6, 0, 0]) (by decide)
    (by rw [homologyMat_mul, homologyMat_tau1, homologyMat_tau2, homologyTauMat_zero,
      homologyTauMat_one]; decide)
    (by rw [homologyMat_mul, homologyMat_tau1, homologyMat_tau2, homologyTauMat_zero,
      homologyTauMat_one]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [homologyJ_def]; decide)
  rw [h]; decide

/-- `τ₂((τ₁ τ₂)², τ₁ τ₂) = 2`. -/
theorem meyerTau_t12_sq_t12 : meyerTau ((tau1 * tau2) ^ 2) (tau1 * tau2) = 2 := by
  have h := meyerTau_eq_of_int_cert (k := 6) (g := (tau1 * tau2) ^ 2) (h := tau1 * tau2) (s := 3)
    (M_Ainv := Matrix.of ![![0, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])
    (M_B := Matrix.of ![![0, -1, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])
    (X := Matrix.of ![![0, 0, -1, -2, 0, 0], ![0, 0, 2, 1, 0, 0],
      ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]])
    (Y := Matrix.of ![![0, 0, 3, 0, 0, 0], ![0, 0, 0, 3, 0, 0],
      ![0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 3]])
    (Cu := Matrix.of ![![0, 0, 3, 0], ![0, 0, 0, 3], ![0, 0, 0, 0],
      ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
    (Cv := Matrix.of ![![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0],
      ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])
    (Rx := Matrix.of ![![-2, -1, 0, 0], ![1, -1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]) (Ry := 0)
    (P := Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 0, -1, 2, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]])
    (d := ![0, 0, 12, 36, 0, 0]) (by decide)
    (by rw [homologyMat_pow, homologyMat_mul, homologyMat_tau1, homologyMat_tau2,
      homologyTauMat_zero, homologyTauMat_one]; decide)
    (by rw [homologyMat_mul, homologyMat_tau1, homologyMat_tau2, homologyTauMat_zero,
      homologyTauMat_one]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [homologyJ_def]; decide)
  rw [h]; decide

/-- `τ₂((τ₁ τ₂)³, (τ₁ τ₂)³) = 0`, since `sympRepReal ((τ₁ τ₂)³)` has order two. -/
theorem meyerTau_t12_cube_self : meyerTau ((tau1 * tau2) ^ 3) ((tau1 * tau2) ^ 3) = 0 := by
  have hsq : sympRepReal ((tau1 * tau2) ^ 3) * sympRepReal ((tau1 * tau2) ^ 3) = 1 := by
    rw [← map_mul, ← pow_add, ← sepTwist_def, sympRepReal_sepTwist]
  have hinv : sympRepReal ((tau1 * tau2) ^ 3) = (sympRepReal ((tau1 * tau2) ^ 3))⁻¹ :=
    eq_inv_of_mul_eq_one_left hsq
  rw [meyerTau_apply]; nth_rw 2 [hinv]
  exact Matrix.symplecticGroup.meyerCocycle_self_inv _

/-! ### Section 4.3.3: Central Extension `MeyerCentralExt` and Meyer's Function `φ₂` -/

private theorem meyerTau_braid_eq {i j : Fin 5} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    meyerTau (tau i * tau j) (tau i) = meyerTau (tau j * tau i) (tau j) := by
  let c : GenusTwoMCG := tau i * tau j * tau i
  have hc1 : c * tau i * c⁻¹ = tau j := by
    calc (tau i * tau j * tau i) * tau i * (tau i * tau j * tau i)⁻¹
        = (tau j * tau i * tau j) * tau i * (tau i * tau j * tau i)⁻¹ := by rw [tau_braid h]
      _ = tau j := by group
  have hc2 : c * (tau i * tau j) * c⁻¹ = tau j * tau i := by
    calc (tau i * tau j * tau i) * (tau i * tau j) * (tau i * tau j * tau i)⁻¹
        = (tau j * tau i * tau j) * (tau i * tau j) * (tau i * tau j * tau i)⁻¹ := by
          rw [tau_braid h]
      _ = tau j * tau i * (tau j * tau i * tau j) * (tau i * tau j * tau i)⁻¹ := by group
      _ = tau j * tau i * (tau i * tau j * tau i) * (tau i * tau j * tau i)⁻¹ := by
          rw [← tau_braid h]
      _ = tau j * tau i := by group
  rw [← meyerTau_conj (tau i * tau j) (tau i) c, hc1, hc2]

/-- Rational central extension `ℚ ×_{−τ₂} GenusTwoMCG` determined by Meyer's 2-cocycle, with
multiplication `(r, g) * (s, h) = (r + s - τ₂(g, h), g h)`. -/
@[ext]
structure MeyerCentralExt where
  /-- Rational cocycle-splitting coordinate. -/
  val : ℚ
  /-- Underlying genus-two mapping class. -/
  mcg : GenusTwoMCG

/-- Group structure on `MeyerCentralExt` induced by the 2-cocycle `-meyerTau`. -/
noncomputable instance instGroupMeyerCentralExt : Group MeyerCentralExt where
  mul a b := ⟨a.val + b.val - (meyerTau a.mcg b.mcg : ℚ), a.mcg * b.mcg⟩
  one := ⟨0, 1⟩
  inv a := ⟨-a.val, a.mcg⁻¹⟩
  mul_assoc a b c := by
    apply MeyerCentralExt.ext
    · have hc : (meyerTau a.mcg b.mcg : ℚ) + (meyerTau (a.mcg * b.mcg) c.mcg : ℚ) =
          (meyerTau a.mcg (b.mcg * c.mcg) : ℚ) + (meyerTau b.mcg c.mcg : ℚ) := by
        exact_mod_cast meyerTau_cocycle a.mcg b.mcg c.mcg
      change (a.val + b.val - (meyerTau a.mcg b.mcg : ℚ)) + c.val -
          (meyerTau (a.mcg * b.mcg) c.mcg : ℚ) =
        a.val + (b.val + c.val - (meyerTau b.mcg c.mcg : ℚ)) -
          (meyerTau a.mcg (b.mcg * c.mcg) : ℚ)
      linarith
    · exact mul_assoc a.mcg b.mcg c.mcg
  one_mul a := by
    apply MeyerCentralExt.ext
    · change 0 + a.val - (meyerTau 1 a.mcg : ℚ) = a.val; rw [meyerTau_one_left]; norm_num
    · exact one_mul a.mcg
  mul_one a := by
    apply MeyerCentralExt.ext
    · change a.val + 0 - (meyerTau a.mcg 1 : ℚ) = a.val; rw [meyerTau_one_right]; norm_num
    · exact mul_one a.mcg
  inv_mul_cancel a := by
    apply MeyerCentralExt.ext
    · change -a.val + a.val - (meyerTau a.mcg⁻¹ a.mcg : ℚ) = 0; rw [meyerTau_inv_self]; norm_num
    · exact inv_mul_cancel a.mcg

/-- Value coordinate of the identity in `MeyerCentralExt`. -/
@[simp] theorem MeyerCentralExt.one_val : (1 : MeyerCentralExt).val = 0 := (rfl)
/-- Mapping-class coordinate of the identity in `MeyerCentralExt`. -/
@[simp] theorem MeyerCentralExt.one_mcg : (1 : MeyerCentralExt).mcg = 1 := (rfl)
/-- Value coordinate of a product in `MeyerCentralExt`. -/
@[simp] theorem MeyerCentralExt.mul_val (a b : MeyerCentralExt) :
    (a * b).val = a.val + b.val - (meyerTau a.mcg b.mcg : ℚ) := (rfl)
/-- Mapping-class coordinate of a product in `MeyerCentralExt`. -/
@[simp] theorem MeyerCentralExt.mul_mcg (a b : MeyerCentralExt) :
    (a * b).mcg = a.mcg * b.mcg := (rfl)
/-- Value coordinate of an inverse in `MeyerCentralExt`. -/
@[simp] theorem MeyerCentralExt.inv_val (a : MeyerCentralExt) : (a⁻¹).val = -a.val := (rfl)
/-- Mapping-class coordinate of an inverse in `MeyerCentralExt`. -/
@[simp] theorem MeyerCentralExt.inv_mcg (a : MeyerCentralExt) : (a⁻¹).mcg = a.mcg⁻¹ := (rfl)

/-- Conjugation in `MeyerCentralExt` preserves the rational coordinate `val`. -/
theorem MeyerCentralExt.conj_val (a b : MeyerCentralExt) :
    (a * b * a⁻¹).val = b.val := by
  have h1 : (meyerTau (a.mcg * b.mcg) a.mcg⁻¹ : ℚ) = -(meyerTau a.mcg b.mcg : ℚ) := by
    exact_mod_cast meyerTau_mul_inv_right a.mcg b.mcg
  simp only [MeyerCentralExt.mul_val, MeyerCentralExt.mul_mcg, MeyerCentralExt.inv_val,
    MeyerCentralExt.inv_mcg, h1]; ring

/-- Value coordinate of `a ^ 2` in `MeyerCentralExt`. -/
theorem MeyerCentralExt.sq_val (a : MeyerCentralExt) :
    (a ^ 2).val = 2 * a.val - (meyerTau a.mcg a.mcg : ℚ) := by
  rw [sq, MeyerCentralExt.mul_val]; ring

/-- Lift of `i ↦ ⟨3 / 5, tau i⟩` to a homomorphism `TauCeti.BraidGroup 6 →* MeyerCentralExt`. -/
noncomputable def meyerBraidHom : BraidGroup 6 →* MeyerCentralExt :=
  BraidGroup.lift (fun i : Fin 5 ↦ ⟨3 / 5, tau i⟩)
    (fun {i j} h ↦ by
      apply MeyerCentralExt.ext
      · simp only [MeyerCentralExt.mul_val, meyerTau_comm (tau i) (tau j)]
      · exact tau_comm h)
    (fun {i j} h ↦ by
      apply MeyerCentralExt.ext
      · simp only [MeyerCentralExt.mul_val, MeyerCentralExt.mul_mcg, meyerTau_comm (tau i) (tau j),
          meyerTau_braid_eq h]
      · exact tau_braid h)

/-- `meyerBraidHom` maps each braid generator `σ_i` to `⟨3 / 5, tau i⟩`. -/
@[simp] theorem meyerBraidHom_sigma (i : Fin 5) :
    meyerBraidHom (BraidGroup.sigma i) = ⟨3 / 5, tau i⟩ := by
  rw [meyerBraidHom, BraidGroup.lift_sigma]

/-- The mapping-class coordinate of `meyerBraidHom b` equals `ofBraid b`. -/
@[simp] theorem meyerBraidHom_mcg (b : BraidGroup 6) : (meyerBraidHom b).mcg = ofBraid b := by
  refine BraidGroup.sigma_induction_on (p := fun b ↦ (meyerBraidHom b).mcg = ofBraid b) b
    (fun i ↦ by rw [meyerBraidHom_sigma, ofBraid_sigma])
    (by rw [map_one, map_one, MeyerCentralExt.one_mcg])
    (fun x y hx hy ↦ by rw [map_mul, map_mul, MeyerCentralExt.mul_mcg, hx, hy])
    (fun x hx ↦ by rw [map_inv, map_inv, MeyerCentralExt.inv_mcg, hx])

private def braidZetaRev : BraidGroup 6 :=
  BraidGroup.sigma 4 * BraidGroup.sigma 3 * BraidGroup.sigma 2 * BraidGroup.sigma 1 *
    BraidGroup.sigma 0

private theorem braidHyperellipticInv_eq_mul :
    braidHyperellipticInv = braidZeta * braidZetaRev := by
  rw [braidHyperellipticInv_def, braidZeta_def, braidZetaRev, sq]; group

private theorem isConj_braidZeta_braidZetaRev : IsConj braidZeta braidZetaRev := by
  set s0 := BraidGroup.sigma (n := 6) 0
  set s1 := BraidGroup.sigma (n := 6) 1
  set s2 := BraidGroup.sigma (n := 6) 2
  set s3 := BraidGroup.sigma (n := 6) 3
  set s4 := BraidGroup.sigma (n := 6) 4
  have c02 : s0 * s2 = s2 * s0 := BraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))
  have c03 : s0 * s3 = s3 * s0 := BraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))
  have c04 : s0 * s4 = s4 * s0 := BraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))
  have c13 : s1 * s3 = s3 * s1 := BraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))
  have c14 : s1 * s4 = s4 * s1 := BraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))
  have c24 : s2 * s4 = s4 * s2 := BraidGroup.sigma_mul_sigma_comm (Or.inl (by decide))
  have b01 : s0 * s1 * s0 = s1 * s0 * s1 := BraidGroup.sigma_braid (Or.inl rfl)
  have b12 : s1 * s2 * s1 = s2 * s1 * s2 := BraidGroup.sigma_braid (Or.inl rfl)
  have b23 : s2 * s3 * s2 = s3 * s2 * s3 := BraidGroup.sigma_braid (Or.inl rfl)
  have b34 : s3 * s4 * s3 = s4 * s3 * s4 := BraidGroup.sigma_braid (Or.inl rfl)
  have z2_s0 : (s0 * s1 * s2) * s0 = s1 * (s0 * s1 * s2) := by
    calc s0 * s1 * s2 * s0 = s0 * s1 * (s2 * s0) := by group
      _ = (s0 * s1 * s0) * s2 := by rw [← c02]; group
      _ = s1 * (s0 * s1 * s2) := by rw [b01]; group
  have z3_s0 : (s0 * s1 * s2 * s3) * s0 = s1 * (s0 * s1 * s2 * s3) := by
    calc s0 * s1 * s2 * s3 * s0 = (s0 * s1 * s2) * (s3 * s0) := by group
      _ = ((s0 * s1 * s2) * s0) * s3 := by rw [← c03]; group
      _ = s1 * (s0 * s1 * s2 * s3) := by rw [z2_s0]; group
  have z3_s1 : (s0 * s1 * s2 * s3) * s1 = s2 * (s0 * s1 * s2 * s3) := by
    calc s0 * s1 * s2 * s3 * s1 = (s0 * s1 * s2) * (s3 * s1) := by group
      _ = s0 * (s1 * s2 * s1) * s3 := by rw [← c13]; group
      _ = (s0 * s2) * s1 * s2 * s3 := by rw [b12]; group
      _ = s2 * (s0 * s1 * s2 * s3) := by rw [c02]; group
  have z4_s0 : (s0 * s1 * s2 * s3 * s4) * s0 = s1 * (s0 * s1 * s2 * s3 * s4) := by
    calc s0 * s1 * s2 * s3 * s4 * s0 = (s0 * s1 * s2 * s3) * (s4 * s0) := by group
      _ = ((s0 * s1 * s2 * s3) * s0) * s4 := by rw [← c04]; group
      _ = s1 * (s0 * s1 * s2 * s3 * s4) := by rw [z3_s0]; group
  have z4_s1 : (s0 * s1 * s2 * s3 * s4) * s1 = s2 * (s0 * s1 * s2 * s3 * s4) := by
    calc s0 * s1 * s2 * s3 * s4 * s1 = (s0 * s1 * s2 * s3) * (s4 * s1) := by group
      _ = ((s0 * s1 * s2 * s3) * s1) * s4 := by rw [← c14]; group
      _ = s2 * (s0 * s1 * s2 * s3 * s4) := by rw [z3_s1]; group
  have z4_s2 : (s0 * s1 * s2 * s3 * s4) * s2 = s3 * (s0 * s1 * s2 * s3 * s4) := by
    calc s0 * s1 * s2 * s3 * s4 * s2 = (s0 * s1 * s2 * s3) * (s4 * s2) := by group
      _ = s0 * s1 * (s2 * s3 * s2) * s4 := by rw [← c24]; group
      _ = s0 * (s1 * s3) * s2 * s3 * s4 := by rw [b23]; group
      _ = (s0 * s3) * s1 * s2 * s3 * s4 := by rw [c13]; group
      _ = s3 * (s0 * s1 * s2 * s3 * s4) := by rw [c03]; group
  have z4_s3 : (s0 * s1 * s2 * s3 * s4) * s3 = s4 * (s0 * s1 * s2 * s3 * s4) := by
    calc s0 * s1 * s2 * s3 * s4 * s3 = s0 * s1 * s2 * (s3 * s4 * s3) := by group
      _ = s0 * s1 * (s2 * s4) * s3 * s4 := by rw [b34]; group
      _ = s0 * (s1 * s4) * s2 * s3 * s4 := by rw [c24]; group
      _ = (s0 * s4) * s1 * s2 * s3 * s4 := by rw [c14]; group
      _ = s4 * (s0 * s1 * s2 * s3 * s4) := by rw [c04]; group
  have z2_sq : (s0 * s1 * s2) * (s0 * s1 * s2) = s0 * (s0 * s1 * s2) * (s0 * s1) := by
    calc s0 * s1 * s2 * (s0 * s1 * s2) = s0 * s1 * (s2 * s0) * s1 * s2 := by group
      _ = (s0 * s1 * s0) * (s2 * s1 * s2) := by rw [← c02]; group
      _ = (s0 * s1 * s0) * (s1 * s2 * s1) := by rw [← b12]
      _ = (s0 * (s1 * s0 * s1)) * s2 * s1 := by group
      _ = (s0 * (s0 * s1 * s0)) * s2 * s1 := by rw [← b01]
      _ = s0 * s0 * s1 * (s0 * s2) * s1 := by group
      _ = s0 * (s0 * s1 * s2) * (s0 * s1) := by rw [c02]; group
  have h3_01 : s3 * (s0 * s1) = (s0 * s1) * s3 := by
    calc s3 * (s0 * s1) = (s3 * s0) * s1 := by group
      _ = s0 * (s3 * s1) := by rw [← c03]; group
      _ = (s0 * s1) * s3 := by rw [← c13]; group
  have z3_sq :
      (s0 * s1 * s2 * s3) * (s0 * s1 * s2 * s3) = s0 * (s0 * s1 * s2 * s3) * (s0 * s1 * s2) := by
    calc s0 * s1 * s2 * s3 * (s0 * s1 * s2 * s3)
        = (s0 * s1 * s2) * (s3 * (s0 * s1)) * s2 * s3 := by group
      _ = (s0 * s1 * s2) * (s0 * s1) * (s3 * s2 * s3) := by rw [h3_01]; group
      _ = (s0 * s1 * s2) * (s0 * s1) * (s2 * s3 * s2) := by rw [← b23]
      _ = ((s0 * s1 * s2) * (s0 * s1 * s2)) * s3 * s2 := by group
      _ = s0 * (s0 * s1 * s2) * ((s0 * s1) * s3) * s2 := by rw [z2_sq]; group
      _ = s0 * (s0 * s1 * s2 * s3) * (s0 * s1 * s2) := by rw [← h3_01]; group
  have h4_012 : s4 * (s0 * s1 * s2) = (s0 * s1 * s2) * s4 := by
    calc s4 * (s0 * s1 * s2) = (s4 * s0) * s1 * s2 := by group
      _ = s0 * (s4 * s1) * s2 := by rw [← c04]; group
      _ = s0 * s1 * (s4 * s2) := by rw [← c14]; group
      _ = (s0 * s1 * s2) * s4 := by rw [← c24]; group
  have z4_sq : (s0 * s1 * s2 * s3 * s4) * (s0 * s1 * s2 * s3 * s4) =
      s0 * (s0 * s1 * s2 * s3 * s4) * (s0 * s1 * s2 * s3) := by
    calc s0 * s1 * s2 * s3 * s4 * (s0 * s1 * s2 * s3 * s4)
        = (s0 * s1 * s2 * s3) * (s4 * (s0 * s1 * s2)) * s3 * s4 := by group
      _ = (s0 * s1 * s2 * s3) * (s0 * s1 * s2) * (s4 * s3 * s4) := by rw [h4_012]; group
      _ = (s0 * s1 * s2 * s3) * (s0 * s1 * s2) * (s3 * s4 * s3) := by rw [← b34]
      _ = ((s0 * s1 * s2 * s3) * (s0 * s1 * s2 * s3)) * s4 * s3 := by group
      _ = s0 * (s0 * s1 * s2 * s3) * ((s0 * s1 * s2) * s4) * s3 := by rw [z3_sq]; group
      _ = s0 * (s0 * s1 * s2 * s3 * s4) * (s0 * s1 * s2 * s3) := by rw [← h4_012]; group
  let d1 := s0 * s1 * s0
  let d2 := (s0 * s1 * s2) * d1
  let d3 := (s0 * s1 * s2 * s3) * d2
  let d4 := (s0 * s1 * s2 * s3 * s4) * d3
  have d1_s0 : d1 * s0 = s1 * d1 := by
    calc d1 * s0 = (s1 * s0 * s1) * s0 := by dsimp only [d1]; rw [b01]
      _ = s1 * d1 := by dsimp only [d1]; group
  have d1_s1 : d1 * s1 = s0 * d1 := by
    calc d1 * s1 = s0 * (s1 * s0 * s1) := by dsimp only [d1]; group
      _ = s0 * d1 := by dsimp only [d1]; rw [← b01]
  have d2_s0 : d2 * s0 = s2 * d2 := by
    calc d2 * s0 = (s0 * s1 * s2) * (d1 * s0) := by dsimp only [d2]; group
      _ = (s0 * (s1 * s2 * s1)) * d1 := by rw [d1_s0]; group
      _ = (s0 * s2) * s1 * s2 * d1 := by rw [b12]; group
      _ = s2 * d2 := by rw [c02]; dsimp only [d2]; group
  have d2_s1 : d2 * s1 = s1 * d2 := by
    calc d2 * s1 = (s0 * s1 * s2) * (d1 * s1) := by dsimp only [d2]; group
      _ = ((s0 * s1 * s2) * s0) * d1 := by rw [d1_s1]; group
      _ = s1 * d2 := by rw [z2_s0]; dsimp only [d2]; group
  have d2_s2 : d2 * s2 = s0 * d2 := by
    calc d2 * s2 = (s0 * s1 * s2) * (s0 * s1) * (s0 * s2) := by dsimp only [d2, d1]; group
      _ = ((s0 * s1 * s2) * (s0 * s1 * s2)) * s0 := by rw [c02]; group
      _ = s0 * d2 := by rw [z2_sq]; dsimp only [d2, d1]; group
  have d3_s0 : d3 * s0 = s3 * d3 := by
    calc d3 * s0 = (s0 * s1 * s2 * s3) * (d2 * s0) := by dsimp only [d3]; group
      _ = s0 * s1 * (s2 * s3 * s2) * d2 := by rw [d2_s0]; group
      _ = s0 * (s1 * s3) * s2 * s3 * d2 := by rw [b23]; group
      _ = (s0 * s3) * s1 * s2 * s3 * d2 := by rw [c13]; group
      _ = s3 * d3 := by rw [c03]; dsimp only [d3]; group
  have d3_s1 : d3 * s1 = s2 * d3 := by
    calc d3 * s1 = (s0 * s1 * s2 * s3) * (d2 * s1) := by dsimp only [d3]; group
      _ = ((s0 * s1 * s2 * s3) * s1) * d2 := by rw [d2_s1]; group
      _ = s2 * d3 := by rw [z3_s1]; dsimp only [d3]; group
  have d3_s2 : d3 * s2 = s1 * d3 := by
    calc d3 * s2 = (s0 * s1 * s2 * s3) * (d2 * s2) := by dsimp only [d3]; group
      _ = ((s0 * s1 * s2 * s3) * s0) * d2 := by rw [d2_s2]; group
      _ = s1 * d3 := by rw [z3_s0]; dsimp only [d3]; group
  have d3_s3 : d3 * s3 = s0 * d3 := by
    have hcomm : d1 * s3 = s3 * d1 := by
      calc d1 * s3 = (s0 * s1) * (s0 * s3) := by dsimp only [d1]; group
        _ = ((s0 * s1) * s3) * s0 := by rw [c03]; group
        _ = s3 * d1 := by rw [← h3_01]; dsimp only [d1]; group
    calc d3 * s3 = (s0 * s1 * s2 * s3) * (s0 * s1 * s2) * (d1 * s3) := by dsimp only [d3, d2]; group
      _ = ((s0 * s1 * s2 * s3) * (s0 * s1 * s2 * s3)) * d1 := by rw [hcomm]; group
      _ = s0 * d3 := by rw [z3_sq]; dsimp only [d3, d2]; group
  have d4_s0 : d4 * s0 = s4 * d4 := by
    calc d4 * s0 = (s0 * s1 * s2 * s3 * s4) * (d3 * s0) := by dsimp only [d4]; group
      _ = ((s0 * s1 * s2 * s3 * s4) * s3) * d3 := by rw [d3_s0]; group
      _ = s4 * d4 := by rw [z4_s3]; dsimp only [d4]; group
  have d4_s1 : d4 * s1 = s3 * d4 := by
    calc d4 * s1 = (s0 * s1 * s2 * s3 * s4) * (d3 * s1) := by dsimp only [d4]; group
      _ = ((s0 * s1 * s2 * s3 * s4) * s2) * d3 := by rw [d3_s1]; group
      _ = s3 * d4 := by rw [z4_s2]; dsimp only [d4]; group
  have d4_s2 : d4 * s2 = s2 * d4 := by
    calc d4 * s2 = (s0 * s1 * s2 * s3 * s4) * (d3 * s2) := by dsimp only [d4]; group
      _ = ((s0 * s1 * s2 * s3 * s4) * s1) * d3 := by rw [d3_s2]; group
      _ = s2 * d4 := by rw [z4_s1]; dsimp only [d4]; group
  have d4_s3 : d4 * s3 = s1 * d4 := by
    calc d4 * s3 = (s0 * s1 * s2 * s3 * s4) * (d3 * s3) := by dsimp only [d4]; group
      _ = ((s0 * s1 * s2 * s3 * s4) * s0) * d3 := by rw [d3_s3]; group
      _ = s1 * d4 := by rw [z4_s0]; dsimp only [d4]; group
  have d4_s4 : d4 * s4 = s0 * d4 := by
    have hcomm : d2 * s4 = s4 * d2 := by
      calc d2 * s4 = (s0 * s1 * s2) * (s0 * s1) * (s0 * s4) := by dsimp only [d2, d1]; group
        _ = (s0 * s1 * s2) * s0 * (s1 * s4) * s0 := by rw [c04]; group
        _ = (s0 * s1 * s2) * (s0 * s4) * s1 * s0 := by rw [c14]; group
        _ = ((s0 * s1 * s2) * s4) * d1 := by rw [c04]; dsimp only [d1]; group
        _ = s4 * d2 := by rw [← h4_012]; dsimp only [d2]; group
    calc d4 * s4 = (s0 * s1 * s2 * s3 * s4) * (s0 * s1 * s2 * s3) * (d2 * s4) := by
          dsimp only [d4, d3]; group
      _ = ((s0 * s1 * s2 * s3 * s4) * (s0 * s1 * s2 * s3 * s4)) * d2 := by rw [hcomm]; group
      _ = s0 * d4 := by rw [z4_sq]; dsimp only [d4, d3]; group
  rw [isConj_iff]
  refine ⟨d4, ?_⟩
  rw [braidZeta_def, braidZetaRev]
  calc d4 * (s0 * s1 * s2 * s3 * s4) * d4⁻¹
      = (d4 * s0) * s1 * s2 * s3 * s4 * d4⁻¹ := by group
    _ = s4 * (d4 * s1) * s2 * s3 * s4 * d4⁻¹ := by rw [d4_s0]; group
    _ = s4 * s3 * (d4 * s2) * s3 * s4 * d4⁻¹ := by rw [d4_s1]; group
    _ = s4 * s3 * s2 * (d4 * s3) * s4 * d4⁻¹ := by rw [d4_s2]; group
    _ = s4 * s3 * s2 * s1 * (d4 * s4) * d4⁻¹ := by rw [d4_s3]; group
    _ = s4 * s3 * s2 * s1 * s0 := by rw [d4_s4]; group

private theorem meyerBraidHom_braidZeta : meyerBraidHom braidZeta = ⟨2, zeta⟩ := by
  have h1 : meyerBraidHom (BraidGroup.sigma 0 * BraidGroup.sigma 1) = ⟨6 / 5, tau1 * tau2⟩ := by
    apply MeyerCentralExt.ext
    · rw [map_mul, meyerBraidHom_sigma, meyerBraidHom_sigma, MeyerCentralExt.mul_val,
        ← tau1_def, ← tau2_def, meyerTau_tau1_tau2]; norm_num
    · simp [tau1_def, tau2_def]
  have h2 : meyerBraidHom (BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 2) =
      ⟨9 / 5, tau1 * tau2 * tau3⟩ := by
    apply MeyerCentralExt.ext
    · rw [map_mul, h1, meyerBraidHom_sigma, MeyerCentralExt.mul_val, ← tau3_def,
        meyerTau_tau12_tau3]; norm_num
    · simp [tau1_def, tau2_def, tau3_def]
  have h3 : meyerBraidHom (BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 2 *
      BraidGroup.sigma 3) = ⟨12 / 5, eta⟩ := by
    apply MeyerCentralExt.ext
    · rw [map_mul, h2, meyerBraidHom_sigma, MeyerCentralExt.mul_val, ← tau4_def,
        meyerTau_tau123_tau4]; norm_num
    · simp [eta_def, tau1_def, tau2_def, tau3_def, tau4_def]
  apply MeyerCentralExt.ext
  · rw [braidZeta_def, map_mul, h3, meyerBraidHom_sigma, MeyerCentralExt.mul_val, ← tau5_def,
      meyerTau_eta_tau5]; norm_num
  · simp [ofBraid_braidZeta]

private theorem meyerBraidHom_braidZetaRev : meyerBraidHom braidZetaRev = ⟨2, zetaRev⟩ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp isConj_braidZeta_braidZetaRev
  apply MeyerCentralExt.ext
  · rw [← hc, map_mul, map_mul, map_inv, MeyerCentralExt.conj_val, meyerBraidHom_braidZeta]
  · rw [meyerBraidHom_mcg, braidZetaRev, zetaRev_def, tau1_def, tau2_def, tau3_def, tau4_def,
      tau5_def]
    simp only [map_mul, ofBraid_sigma]

private theorem meyerBraidHom_braidHyperellipticInv :
    meyerBraidHom braidHyperellipticInv = ⟨0, hyperellipticInv⟩ := by
  apply MeyerCentralExt.ext
  · rw [braidHyperellipticInv_eq_mul, map_mul, meyerBraidHom_braidZeta,
      meyerBraidHom_braidZetaRev, MeyerCentralExt.mul_val, meyerTau_zeta_zetaRev]
    norm_num
  · simp [ofBraid_braidHyperellipticInv]

private theorem meyerBraidHom_braidZeta_pow_six : meyerBraidHom braidZeta ^ 6 = 1 := by
  have h2 : meyerBraidHom braidZeta ^ 2 = ⟨0, zeta ^ 2⟩ := by
    apply MeyerCentralExt.ext
    · rw [MeyerCentralExt.sq_val, meyerBraidHom_braidZeta, meyerTau_zeta_zeta]; norm_num
    · rw [sq, MeyerCentralExt.mul_mcg, meyerBraidHom_braidZeta, sq]
  have h3 : meyerBraidHom braidZeta ^ 3 = ⟨0, zeta ^ 3⟩ := by
    apply MeyerCentralExt.ext
    · rw [pow_succ, MeyerCentralExt.mul_val, h2, meyerBraidHom_braidZeta, meyerTau_zeta_sq_zeta]
      norm_num
    · rw [pow_succ, MeyerCentralExt.mul_mcg, h2, meyerBraidHom_braidZeta, ← pow_succ]
  have h4 : meyerBraidHom braidZeta ^ 4 = ⟨0, zeta ^ 4⟩ := by
    apply MeyerCentralExt.ext
    · rw [pow_succ, MeyerCentralExt.mul_val, h3, meyerBraidHom_braidZeta, meyerTau_zeta_cube_zeta]
      norm_num
    · rw [pow_succ, MeyerCentralExt.mul_mcg, h3, meyerBraidHom_braidZeta, ← pow_succ]
  have h5 : meyerBraidHom braidZeta ^ 5 = ⟨-2, zeta ^ 5⟩ := by
    apply MeyerCentralExt.ext
    · rw [pow_succ, MeyerCentralExt.mul_val, h4, meyerBraidHom_braidZeta,
        meyerTau_zeta_pow_four_zeta]
      norm_num
    · rw [pow_succ, MeyerCentralExt.mul_mcg, h4, meyerBraidHom_braidZeta, ← pow_succ]
  apply MeyerCentralExt.ext
  · rw [pow_succ, MeyerCentralExt.mul_val, h5, meyerBraidHom_braidZeta,
      meyerTau_zeta_pow_five_zeta]
    norm_num
  · rw [pow_succ, MeyerCentralExt.mul_mcg, h5, meyerBraidHom_braidZeta, ← pow_succ,
      zeta_pow_six, MeyerCentralExt.one_mcg]

/-- Canonical splitting homomorphism `GenusTwoMCG →* MeyerCentralExt` sending `g ↦ ⟨φ₂(g), g⟩`. -/
noncomputable def meyerExtHom : GenusTwoMCG →* MeyerCentralExt :=
  GenusTwoMCG.lift (fun i : Fin 5 ↦ ⟨3 / 5, tau i⟩)
    (fun {i j} h ↦ by
      have hm := congrArg meyerBraidHom (BraidGroup.sigma_mul_sigma_comm (n := 6) h)
      simpa only [map_mul, meyerBraidHom_sigma] using hm)
    (fun {i j} h ↦ by
      have hm := congrArg meyerBraidHom (BraidGroup.sigma_braid (n := 6) h)
      simpa only [map_mul, meyerBraidHom_sigma] using hm)
    (fun j ↦ by
      have hI : (⟨3 / 5, tau 0⟩ : MeyerCentralExt) * ⟨3 / 5, tau 1⟩ * ⟨3 / 5, tau 2⟩ *
          ⟨3 / 5, tau 3⟩ * ⟨3 / 5, tau 4⟩ ^ 2 * ⟨3 / 5, tau 3⟩ * ⟨3 / 5, tau 2⟩ *
          ⟨3 / 5, tau 1⟩ * ⟨3 / 5, tau 0⟩ = ⟨0, hyperellipticInv⟩ := by
        simpa only [braidHyperellipticInv_def, map_mul, map_pow, meyerBraidHom_sigma] using
          meyerBraidHom_braidHyperellipticInv
      rw [hI]
      apply MeyerCentralExt.ext
      · simp only [MeyerCentralExt.mul_val, meyerTau_comm hyperellipticInv (tau j)]; ring
      · exact hyperellipticInv_mul_tau j)
    (by
      have hI : (⟨3 / 5, tau 0⟩ : MeyerCentralExt) * ⟨3 / 5, tau 1⟩ * ⟨3 / 5, tau 2⟩ *
          ⟨3 / 5, tau 3⟩ * ⟨3 / 5, tau 4⟩ ^ 2 * ⟨3 / 5, tau 3⟩ * ⟨3 / 5, tau 2⟩ *
          ⟨3 / 5, tau 1⟩ * ⟨3 / 5, tau 0⟩ = ⟨0, hyperellipticInv⟩ := by
        simpa only [braidHyperellipticInv_def, map_mul, map_pow, meyerBraidHom_sigma] using
          meyerBraidHom_braidHyperellipticInv
      rw [hI]
      apply MeyerCentralExt.ext
      · rw [MeyerCentralExt.sq_val, meyerTau_hyperellipticInv_self]; norm_num
      · rw [sq, MeyerCentralExt.mul_mcg, ← sq, hyperellipticInv_sq, MeyerCentralExt.one_mcg])
    (by
      simpa only [braidZeta_def, map_mul, meyerBraidHom_sigma] using
        meyerBraidHom_braidZeta_pow_six)

/-- `meyerExtHom` maps each generator `tau i` to `⟨3 / 5, tau i⟩`. -/
@[simp] theorem meyerExtHom_tau (i : Fin 5) : meyerExtHom (tau i) = ⟨3 / 5, tau i⟩ := by
  rw [meyerExtHom, GenusTwoMCG.lift_tau]

/-- `meyerExtHom` is a section of the projection `MeyerCentralExt.mcg`. -/
@[simp] theorem meyerExtHom_mcg (g : GenusTwoMCG) : (meyerExtHom g).mcg = g := by
  refine tau_induction_on (p := fun g ↦ (meyerExtHom g).mcg = g) g
    (fun i ↦ by rw [meyerExtHom_tau])
    (by rw [map_one, MeyerCentralExt.one_mcg])
    (fun x y hx hy ↦ by rw [map_mul, MeyerCentralExt.mul_mcg, hx, hy])
    (fun x hx ↦ by rw [map_inv, MeyerCentralExt.inv_mcg, hx])

/-- Meyer's rational signature function `φ₂ : GenusTwoMCG → ℚ` (Section 4.3, Endo 2000). -/
noncomputable def meyerFun (g : GenusTwoMCG) : ℚ := (meyerExtHom g).val

/-- Unapplied definitional unfolding of `meyerFun`. -/
theorem meyerFun_def : meyerFun = fun g : GenusTwoMCG ↦ (meyerExtHom g).val := (rfl)

/-- Evaluation of `meyerFun`. -/
theorem meyerFun_apply (g : GenusTwoMCG) : meyerFun g = (meyerExtHom g).val := (rfl)

/-- Generator value `φ₂(τ_i) = 3 / 5` for every Dehn twist generator `tau i`. -/
@[simp] theorem meyerFun_tau (i : Fin 5) : meyerFun (tau i) = 3 / 5 := by
  rw [meyerFun_apply, meyerExtHom_tau]

/-- Identity value `φ₂(1) = 0`. -/
@[simp] theorem meyerFun_one : meyerFun 1 = 0 := by
  rw [meyerFun_apply, map_one, MeyerCentralExt.one_val]

/-- Inversion law `φ₂(g⁻¹) = -φ₂(g)`. -/
@[simp] theorem meyerFun_inv (g : GenusTwoMCG) : meyerFun g⁻¹ = -meyerFun g := by
  rw [meyerFun_apply, map_inv, MeyerCentralExt.inv_val, meyerFun_apply]

/-- Product law `φ₂(g h) = φ₂(g) + φ₂(h) - τ₂(g, h)`. -/
theorem meyerFun_mul (g h : GenusTwoMCG) :
    meyerFun (g * h) = meyerFun g + meyerFun h - (meyerTau g h : ℚ) := by
  rw [meyerFun_apply, map_mul, MeyerCentralExt.mul_val, meyerExtHom_mcg, meyerExtHom_mcg,
    meyerFun_apply, meyerFun_apply]

/-- Coboundary relation `φ₂(h) - φ₂(g h) + φ₂(g) = τ₂(g, h)`. -/
theorem meyerFun_coboundary (g h : GenusTwoMCG) :
    meyerFun h - meyerFun (g * h) + meyerFun g = (meyerTau g h : ℚ) := by
  rw [meyerFun_mul]; ring

/-- Conjugacy invariance `φ₂(h g h⁻¹) = φ₂(g)`. -/
@[simp] theorem meyerFun_conj (g h : GenusTwoMCG) : meyerFun (h * g * h⁻¹) = meyerFun g := by
  rw [meyerFun_apply, map_mul, map_mul, map_inv, MeyerCentralExt.conj_val, meyerFun_apply]

/-- Word formula (Section 4.3): for any list `w : List (Fin 5)` of generator indices,
`φ₂(τ_{w₀} ⋯ τ_{w_{r-1}}) = (3 / 5) r - ∑_{j=0}^{r-2} τ₂(τ_{w₀} ⋯ τ_{w_j}, τ_{w_{j+1}})`. -/
theorem meyerFun_word (w : List (Fin 5)) :
    meyerFun (w.map tau).prod =
      (3 / 5 : ℚ) * (w.length : ℚ) -
        ∑ j : Fin (w.length - 1),
          (meyerTau (((w.take (j.val + 1)).map tau).prod)
            (tau (w.get ⟨j.val + 1, by omega⟩)) : ℚ) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    cases l with
    | nil => simp
    | cons b t =>
      have hlen : ((b :: t) ++ [a]).length - 1 = t.length + 1 := by simp
      rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        meyerFun_mul, meyerFun_tau, ih]
      have hsum :
          (∑ j : Fin (((b :: t) ++ [a]).length - 1),
            (meyerTau (((((b :: t) ++ [a]).take (j.val + 1)).map tau).prod)
              (tau (((b :: t) ++ [a]).get ⟨j.val + 1, by omega⟩)) : ℚ)) =
          (∑ j : Fin ((b :: t).length - 1),
            (meyerTau ((((b :: t).take (j.val + 1)).map tau).prod)
              (tau ((b :: t).get ⟨j.val + 1, by omega⟩)) : ℚ)) +
          (meyerTau (((b :: t).map tau).prod) (tau a) : ℚ) := by
        let f : Fin (t.length + 1) → ℚ := fun j ↦
          (meyerTau (((((b :: t) ++ [a]).take (j.val + 1)).map tau).prod)
            (tau (((b :: t) ++ [a]).get ⟨j.val + 1, by simp; omega⟩)) : ℚ)
        have hcast :
            (∑ j : Fin (((b :: t) ++ [a]).length - 1),
              (meyerTau (((((b :: t) ++ [a]).take (j.val + 1)).map tau).prod)
                (tau (((b :: t) ++ [a]).get ⟨j.val + 1, by omega⟩)) : ℚ)) =
            ∑ j : Fin (t.length + 1), f j := by
          refine Fintype.sum_equiv (finCongr hlen) _ _ fun j ↦ ?_
          simp [f]
        rw [hcast, Fin.sum_univ_castSucc]
        congr 1
        · refine Fintype.sum_equiv (finCongr (by simp : t.length = (b :: t).length - 1)) _ _
            fun j ↦ ?_
          have hj : j.val + 1 < (b :: t).length := by simp
          have htake : ((b :: t) ++ [a]).take (j.val + 1) = (b :: t).take (j.val + 1) :=
            List.take_append_of_le_length (le_of_lt hj)
          have hget : ((b :: t) ++ [a]).get ⟨j.val + 1, by simp⟩ =
              (b :: t).get ⟨j.val + 1, hj⟩ := by
            simpa only [List.get_eq_getElem] using List.getElem_append_left hj
          simp only [f, Fin.val_castSucc, htake, hget, finCongr_apply, Fin.val_cast]
        · have htake : ((b :: t) ++ [a]).take (t.length + 1) = b :: t := by
            have hl : (b :: t).length = t.length + 1 := rfl
            rw [← hl, List.take_left]
          have hget : ((b :: t) ++ [a]).get ⟨t.length + 1, by simp⟩ = a := by
            simp [List.get_eq_getElem]
          simp only [f, Fin.val_last, htake, hget]
      rw [hsum]
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.cast_add, Nat.cast_one,
        zero_add]
      ring

/-- Every non-separating positive Dehn twist has Meyer value `3 / 5`. -/
theorem meyerFun_of_isNonSepDehnTwist {g : GenusTwoMCG} (hg : IsNonSepDehnTwist g) :
    meyerFun g = 3 / 5 := by
  obtain ⟨h, rfl⟩ := isNonSepDehnTwist_iff.mp hg
  rw [meyerFun_conj, tau1_def, meyerFun_tau]

/-- Meyer's function vanishes on the hyperelliptic involution: `φ₂(I) = 0`. -/
@[simp] theorem meyerFun_hyperellipticInv : meyerFun hyperellipticInv = 0 := by
  have h : meyerFun (hyperellipticInv ^ 2) = 2 * meyerFun hyperellipticInv := by
    rw [sq, meyerFun_mul, meyerTau_hyperellipticInv_self]; norm_num; ring
  rw [hyperellipticInv_sq, meyerFun_one] at h
  linarith

/-- Meyer's function on `η = τ₁ τ₂ τ₃ τ₄` equals `12 / 5`. -/
theorem meyerFun_eta : meyerFun eta = 12 / 5 := by
  rw [eta_def, meyerFun_mul, meyerFun_mul, meyerFun_mul, tau1_def, tau2_def, tau3_def, tau4_def,
    meyerFun_tau, meyerFun_tau, meyerFun_tau, meyerFun_tau, ← tau1_def, ← tau2_def, ← tau3_def,
    ← tau4_def, meyerTau_tau1_tau2, meyerTau_tau12_tau3, meyerTau_tau123_tau4]
  norm_num

/-- Meyer's function on `ζ = τ₁ τ₂ τ₃ τ₄ τ₅` equals `2`. -/
theorem meyerFun_zeta : meyerFun zeta = 2 := by
  rw [zeta_eq_eta_mul_tau5, meyerFun_mul, meyerFun_eta, tau5_def, meyerFun_tau, ← tau5_def,
    meyerTau_eta_tau5]
  norm_num

/-- Meyer's function on the separating Dehn twist `σ = (τ₁ τ₂)⁶` equals `-4 / 5`. -/
theorem meyerFun_sepTwist : meyerFun sepTwist = -4 / 5 := by
  have h1 : meyerFun (tau1 * tau2) = 6 / 5 := by
    rw [meyerFun_mul, tau1_def, tau2_def, meyerFun_tau, meyerFun_tau, ← tau1_def, ← tau2_def,
      meyerTau_tau1_tau2]
    norm_num
  have h2 : meyerFun ((tau1 * tau2) ^ 2) = 2 / 5 := by
    rw [sq, meyerFun_mul, h1, meyerTau_t12_t12]; norm_num
  have h3 : meyerFun ((tau1 * tau2) ^ 3) = -2 / 5 := by
    rw [pow_succ, meyerFun_mul, h2, h1, meyerTau_t12_sq_t12]; norm_num
  have h6 : sepTwist = (tau1 * tau2) ^ 3 * (tau1 * tau2) ^ 3 := by
    rw [sepTwist_def, ← pow_add]
  rw [h6, meyerFun_mul, h3, meyerTau_t12_cube_self]
  norm_num

/-- Every separating positive Dehn twist has Meyer value `-4 / 5`. -/
theorem meyerFun_of_isSepDehnTwist {g : GenusTwoMCG} (hg : IsSepDehnTwist g) :
    meyerFun g = -4 / 5 := by
  obtain ⟨h, rfl⟩ := isSepDehnTwist_iff.mp hg
  rw [meyerFun_conj, meyerFun_sepTwist]

/-- Counterexample refuting the printed sign `φ₂(Ĩ₁) = 4 / 5` in Section 4.3: the true value is
`φ₂(σ) = -4 / 5 ≠ 4 / 5`. -/
theorem meyerFun_sepTwist_ne_pos_four_fifths : meyerFun sepTwist ≠ 4 / 5 := by
  rw [meyerFun_sepTwist]; norm_num

/-- Opposite-sign central extension `ℚ ×_{+τ₂} GenusTwoMCG`, with multiplication
`(r, g) * (s, h) = (r + s + τ₂(g, h), g h)` corresponding to using `+homologyJ` rather than
`-homologyJ`. -/
@[ext]
structure SignedMeyerCentralExt where
  /-- Rational coordinate under the sign-flipped cocycle `+meyerTau`. -/
  val : ℚ
  /-- Underlying genus-two mapping class. -/
  mcg : GenusTwoMCG

/-- Group structure on `SignedMeyerCentralExt` induced by `+meyerTau`. -/
noncomputable instance instGroupSignedMeyerCentralExt : Group SignedMeyerCentralExt where
  mul a b := ⟨a.val + b.val + (meyerTau a.mcg b.mcg : ℚ), a.mcg * b.mcg⟩
  one := ⟨0, 1⟩
  inv a := ⟨-a.val, a.mcg⁻¹⟩
  mul_assoc a b c := by
    apply SignedMeyerCentralExt.ext
    · have hc : (meyerTau a.mcg b.mcg : ℚ) + (meyerTau (a.mcg * b.mcg) c.mcg : ℚ) =
          (meyerTau a.mcg (b.mcg * c.mcg) : ℚ) + (meyerTau b.mcg c.mcg : ℚ) := by
        exact_mod_cast meyerTau_cocycle a.mcg b.mcg c.mcg
      change (a.val + b.val + (meyerTau a.mcg b.mcg : ℚ)) + c.val +
          (meyerTau (a.mcg * b.mcg) c.mcg : ℚ) =
        a.val + (b.val + c.val + (meyerTau b.mcg c.mcg : ℚ)) +
          (meyerTau a.mcg (b.mcg * c.mcg) : ℚ)
      linarith
    · exact mul_assoc a.mcg b.mcg c.mcg
  one_mul a := by
    apply SignedMeyerCentralExt.ext
    · change 0 + a.val + (meyerTau 1 a.mcg : ℚ) = a.val; rw [meyerTau_one_left]; norm_num
    · exact one_mul a.mcg
  mul_one a := by
    apply SignedMeyerCentralExt.ext
    · change a.val + 0 + (meyerTau a.mcg 1 : ℚ) = a.val; rw [meyerTau_one_right]; norm_num
    · exact mul_one a.mcg
  inv_mul_cancel a := by
    apply SignedMeyerCentralExt.ext
    · change -a.val + a.val + (meyerTau a.mcg⁻¹ a.mcg : ℚ) = 0; rw [meyerTau_inv_self]; norm_num
    · exact inv_mul_cancel a.mcg

/-- Value coordinate of a product in `SignedMeyerCentralExt`. -/
@[simp] theorem SignedMeyerCentralExt.mul_val (a b : SignedMeyerCentralExt) :
    (a * b).val = a.val + b.val + (meyerTau a.mcg b.mcg : ℚ) := (rfl)
/-- Mapping-class coordinate of a product in `SignedMeyerCentralExt`. -/
@[simp] theorem SignedMeyerCentralExt.mul_mcg (a b : SignedMeyerCentralExt) :
    (a * b).mcg = a.mcg * b.mcg := (rfl)
/-- Value coordinate of an inverse in `SignedMeyerCentralExt`. -/
@[simp] theorem SignedMeyerCentralExt.inv_val (a : SignedMeyerCentralExt) :
    (a⁻¹).val = -a.val := (rfl)
/-- Mapping-class coordinate of an inverse in `SignedMeyerCentralExt`. -/
@[simp] theorem SignedMeyerCentralExt.inv_mcg (a : SignedMeyerCentralExt) :
    (a⁻¹).mcg = a.mcg⁻¹ := (rfl)

/-- Conjugation in `SignedMeyerCentralExt` preserves the rational coordinate `val`. -/
theorem SignedMeyerCentralExt.conj_val (a b : SignedMeyerCentralExt) :
    (a * b * a⁻¹).val = b.val := by
  have h1 : (meyerTau (a.mcg * b.mcg) a.mcg⁻¹ : ℚ) = -(meyerTau a.mcg b.mcg : ℚ) := by
    exact_mod_cast meyerTau_mul_inv_right a.mcg b.mcg
  simp only [SignedMeyerCentralExt.mul_val, SignedMeyerCentralExt.mul_mcg,
    SignedMeyerCentralExt.inv_val, SignedMeyerCentralExt.inv_mcg, h1]; ring

/-- Lift of `i ↦ ⟨3 / 5, tau i⟩` into the sign-flipped extension `SignedMeyerCentralExt`. -/
noncomputable def signedMeyerBraidHom : BraidGroup 6 →* SignedMeyerCentralExt :=
  BraidGroup.lift (fun i : Fin 5 ↦ ⟨3 / 5, tau i⟩)
    (fun {i j} h ↦ by
      apply SignedMeyerCentralExt.ext
      · simp only [SignedMeyerCentralExt.mul_val, meyerTau_comm (tau i) (tau j)]
      · exact tau_comm h)
    (fun {i j} h ↦ by
      apply SignedMeyerCentralExt.ext
      · simp only [SignedMeyerCentralExt.mul_val, SignedMeyerCentralExt.mul_mcg,
          meyerTau_comm (tau i) (tau j), meyerTau_braid_eq h]
      · exact tau_braid h)

/-- `signedMeyerBraidHom` maps each braid generator `σ_i` to `⟨3 / 5, tau i⟩`. -/
@[simp] theorem signedMeyerBraidHom_sigma (i : Fin 5) :
    signedMeyerBraidHom (BraidGroup.sigma i) = ⟨3 / 5, tau i⟩ := by
  rw [signedMeyerBraidHom, BraidGroup.lift_sigma]

/-- The mapping-class coordinate of `signedMeyerBraidHom b` equals `ofBraid b`. -/
@[simp] theorem signedMeyerBraidHom_mcg (b : BraidGroup 6) :
    (signedMeyerBraidHom b).mcg = ofBraid b := by
  refine BraidGroup.sigma_induction_on
    (p := fun b ↦ (signedMeyerBraidHom b).mcg = ofBraid b) b
    (fun i ↦ by rw [signedMeyerBraidHom_sigma, ofBraid_sigma])
    (by rw [map_one, map_one]; rfl)
    (fun x y hx hy ↦ by rw [map_mul, map_mul, SignedMeyerCentralExt.mul_mcg, hx, hy])
    (fun x hx ↦ by rw [map_inv, map_inv, SignedMeyerCentralExt.inv_mcg, hx])

/-- Sign-mismatch obstruction: under the sign-flipped cocycle `+meyerTau` (corresponding to
`+homologyJ` instead of `-homologyJ`), the braid lift of `I²` has rational coordinate `24 ≠ 0`,
so it does not descend to `GenusTwoMCG`. -/
theorem plusMeyerFun_I_sq_ne_zero :
    (signedMeyerBraidHom (braidHyperellipticInv ^ 2)).val = 24 ∧
      (signedMeyerBraidHom (braidHyperellipticInv ^ 2)).val ≠ 0 := by
  have h1 : signedMeyerBraidHom (BraidGroup.sigma 0 * BraidGroup.sigma 1) =
      ⟨6 / 5, tau1 * tau2⟩ := by
    apply SignedMeyerCentralExt.ext
    · rw [map_mul, signedMeyerBraidHom_sigma, signedMeyerBraidHom_sigma,
        SignedMeyerCentralExt.mul_val, ← tau1_def, ← tau2_def, meyerTau_tau1_tau2]; norm_num
    · simp [tau1_def, tau2_def]
  have h2 : signedMeyerBraidHom (BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 2) =
      ⟨9 / 5, tau1 * tau2 * tau3⟩ := by
    apply SignedMeyerCentralExt.ext
    · rw [map_mul, h1, signedMeyerBraidHom_sigma, SignedMeyerCentralExt.mul_val, ← tau3_def,
        meyerTau_tau12_tau3]; norm_num
    · simp [tau1_def, tau2_def, tau3_def]
  have h3 : signedMeyerBraidHom (BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 2 *
      BraidGroup.sigma 3) = ⟨12 / 5, eta⟩ := by
    apply SignedMeyerCentralExt.ext
    · rw [map_mul, h2, signedMeyerBraidHom_sigma, SignedMeyerCentralExt.mul_val, ← tau4_def,
        meyerTau_tau123_tau4]; norm_num
    · simp [eta_def, tau1_def, tau2_def, tau3_def, tau4_def]
  have hz : signedMeyerBraidHom braidZeta = ⟨4, zeta⟩ := by
    apply SignedMeyerCentralExt.ext
    · rw [braidZeta_def, map_mul, h3, signedMeyerBraidHom_sigma, SignedMeyerCentralExt.mul_val,
        ← tau5_def, meyerTau_eta_tau5]; norm_num
    · simp [ofBraid_braidZeta]
  have hzR : signedMeyerBraidHom braidZetaRev = ⟨4, zetaRev⟩ := by
    obtain ⟨c, hc⟩ := isConj_iff.mp isConj_braidZeta_braidZetaRev
    apply SignedMeyerCentralExt.ext
    · rw [← hc, map_mul, map_mul, map_inv, SignedMeyerCentralExt.conj_val, hz]
    · rw [signedMeyerBraidHom_mcg, braidZetaRev, zetaRev_def, tau1_def, tau2_def, tau3_def,
        tau4_def, tau5_def]
      simp only [map_mul, ofBraid_sigma]
  have hI : signedMeyerBraidHom braidHyperellipticInv = ⟨12, hyperellipticInv⟩ := by
    apply SignedMeyerCentralExt.ext
    · rw [braidHyperellipticInv_eq_mul, map_mul, hz, hzR, SignedMeyerCentralExt.mul_val,
        meyerTau_zeta_zetaRev]; norm_num
    · simp [ofBraid_braidHyperellipticInv]
  have hI2 : (signedMeyerBraidHom (braidHyperellipticInv ^ 2)).val = 24 := by
    rw [sq, map_mul, hI, SignedMeyerCentralExt.mul_val, meyerTau_hyperellipticInv_self]; norm_num
  exact ⟨hI2, by rw [hI2]; norm_num⟩

/-! ### Section 4.3.4: Local Signature Function `σ(F)` and Conservation Derivation -/

/-- Local signature of a singular fiber with monodromy `g : GenusTwoMCG` and local disk-preimage
signature `diskSgn : ℤ`, defined by `σ(F) = -φ₂(g) + diskSgn`. -/
noncomputable def localSignatureOfDisk (g : GenusTwoMCG) (diskSgn : ℤ) : ℚ :=
  -meyerFun g + (diskSgn : ℚ)

/-- Unapplied definitional unfolding of `localSignatureOfDisk`. -/
theorem localSignatureOfDisk_def :
    localSignatureOfDisk = fun (g : GenusTwoMCG) (diskSgn : ℤ) ↦ -meyerFun g + (diskSgn : ℚ) :=
  (rfl)

/-- Evaluation of `localSignatureOfDisk`. -/
@[simp] theorem localSignatureOfDisk_apply (g : GenusTwoMCG) (diskSgn : ℤ) :
    localSignatureOfDisk g diskSgn = -meyerFun g + (diskSgn : ℚ) := (rfl)

/-- Local signature `σ(I₁) = -3 / 5` from `φ₂(τ₁) = 3 / 5` and `sgn(f⁻¹(D)) = 0`. -/
theorem localSignatureOfDisk_I1 : localSignatureOfDisk tau1 0 = -3 / 5 := by
  rw [localSignatureOfDisk_apply, tau1_def, meyerFun_tau]; norm_num

/-- Local signature `σ(Ĩ₁) = -1 / 5` from `φ₂(σ) = -4 / 5` and `sgn(f⁻¹(D)) = -1`. -/
theorem localSignatureOfDisk_I1Tilde : localSignatureOfDisk sepTwist (-1) = -1 / 5 := by
  rw [localSignatureOfDisk_apply, meyerFun_sepTwist]; norm_num

/-- Local signature formula `σ(F) = (2 / 5) d_x - δ_x` in terms of the local invariants
`(d_x, δ_x)` of a genus-two singular fiber. -/
def localSignature (dx deltax : ℚ) : ℚ := (2 / 5) * dx - deltax

/-- Unapplied definitional unfolding of `localSignature`. -/
theorem localSignature_def :
    localSignature = fun dx deltax : ℚ ↦ (2 / 5) * dx - deltax := (rfl)

/-- Evaluation of `localSignature`. -/
@[simp] theorem localSignature_apply (dx deltax : ℚ) :
    localSignature dx deltax = (2 / 5) * dx - deltax := (rfl)

/-- Elementary-fiber decomposition identity
`(2 / 5) d_x - δ_x = -(3 / 5)(2 δ_x - d_x) - (1 / 5)(d_x - δ_x)`. -/
theorem localSignature_eq_decomposition (dx deltax : ℚ) :
    localSignature dx deltax = -(3 / 5) * (2 * deltax - dx) - (1 / 5) * (dx - deltax) := by
  rw [localSignature_apply]; ring

/-- Elementary local signature `σ(I₁) = -3 / 5` at `(d_x, δ_x) = (1, 1)`. -/
theorem localSignature_I1 : localSignature 1 1 = -3 / 5 := by
  rw [localSignature_apply]; norm_num

/-- Elementary local signature `σ(Ĩ₁) = -1 / 5` at `(d_x, δ_x) = (2, 1)`. -/
theorem localSignature_I1Tilde : localSignature 2 1 = -1 / 5 := by
  rw [localSignature_apply]; norm_num

/-- Signature-conservation derivation of the elementary twist counts `#I₁ = 2 δ_x - d_x` and
`#Ĩ₁ = d_x - δ_x` from `σ(F) = n · (-3 / 5) + m · (-1 / 5)` together with either
`δ_x = n + m` or `d_x = n + 2 m`. -/
theorem twist_counts_of_signature_conservation {dx deltax n m : ℚ}
    (hsig : localSignature dx deltax = n * (-3 / 5) + m * (-1 / 5))
    (hinv : deltax = n + m ∨ dx = n + 2 * m) :
    n = 2 * deltax - dx ∧ m = dx - deltax := by
  rw [localSignature_apply] at hsig
  rcases hinv with hδ | hd <;> constructor <;> linarith

/-- Global signature of a rational-surface genus-two Lefschetz pencil with `(n, m)` singularities
of types `(I₁, Ĩ₁)` satisfying `n + 2 m = 20`: the total signature is the integer `m - 12`, giving
`-12`, `-11`, and `-10` for `(20, 0)`, `(18, 1)`, and `(16, 2)`. -/
theorem global_pencil_signature_of_rational_surface {n m : ℕ}
    (hrat : SatisfiesRationalSurfaceConstraint n m) :
    (n : ℚ) * (-3 / 5) + (m : ℚ) * (-1 / 5) = (m : ℚ) - 12 := by
  have hnm : n + 2 * m = 20 := by
    rw [satisfiesRationalSurfaceConstraint_iff] at hrat; omega
  have hnmQ : (n : ℚ) + 2 * (m : ℚ) = 20 := by exact_mod_cast hnm
  linarith

end Papers.arxiv_2311_15986
