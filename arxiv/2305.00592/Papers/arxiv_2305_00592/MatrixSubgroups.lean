module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Automorphism groups of some 3-dimensional Leibniz algebras", arXiv:2305.00592 (v1),
   https://arxiv.org/abs/2305.00592v1. Original paper copyright (c) 2023 L. A. Kurdachenko,
   O. O. Pypka, M. M. Semko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2305_00592.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Matrix Subgroups of `GL₃(F)` and Endomorphism Analysis for `Lei3`

This module formalizes the explicit `3 × 3` matrix groups `G`, `S₃(L, F)`, `D₃(L, F)`,
`T₃(L, F)`, `J₃(L, F)`, and `UT₃(F)`, the faithful matrix representations `xiHom` and `xiAutHom`
of `End_{[,]}(Lei3 F)` and `Aut_{[,]}(Lei3 F)`, the parameterized endomorphisms `vEnd` and
`zEnd`, and the sharp bijectivity criteria and counterexamples from Section 3 of
L. A. Kurdachenko, O. O. Pypka, and M. M. Semko, *Automorphism groups of some 3-dimensional
Leibniz algebras* (`main.tex`, lines 144–273, `arXiv:2305.00592v1`).

## Main declarations

- `Lei3.autMatrix`, `Lei3.autMatrix_mul`, `Lei3.det_autMatrix`, `Lei3.autMatrixGL`, `Lei3.sMatrix`,
  `Lei3.sMatrixGL`, `Lei3.dMatrix`, `Lei3.dMatrixGL`, `Lei3.tMatrix`, `Lei3.tMatrixGL`,
  `Lei3.jMatrix`, `Lei3.jMatrixGL`, `Lei3.matrixSubgroupG`, `Lei3.matrixSubgroupS3`,
  `Lei3.matrixSubgroupD3`, `Lei3.matrixSubgroupT3`, `Lei3.matrixSubgroupJ3`,
  `Lei3.unitriangularGL3`, `Lei3.matrixSubgroupG_inf_unitriangularGL3`.
- `Lei3.xiHom`, `Lei3.xiAutHom`, `Lei3.xiAutHom_range`, `Lei3.autMulEquivMatrixG`, `Lei3.vEnd`,
  `Lei3.zEnd`, `Lei3.endCentralizerLeftCenter`, `Lei3.endCentralizerLeftCenter_ne_setOf_a1`,
  `Lei3.mem_endCentralizerLeftCenter_iff_exists_vEnd`,
  `Lei3.vEnd_neg_one_mem_endCentralizerLeftCenter`, `Lei3.det_xiHom_vEnd_neg_one`,
  `Lei3.not_bijective_vEnd_neg_one`, `Lei3.exists_mem_endCentralizerLeftCenter_not_bijective`,
  `Lei3.bijective_vEnd_iff`, `Lei3.bijective_zEnd`,
  `Lei3.bijective_of_mem_endCentralizerDerived`.

## Source correspondence

- `main.tex`, , lines 145–209 (`arXiv:2305.00592v1`):
  `Lei3.autMatrix`, `Lei3.sMatrix`, `Lei3.dMatrix`, `Lei3.tMatrix`, `Lei3.jMatrix`,
  `Lei3.matrixSubgroupG`, `Lei3.matrixSubgroupS3`, `Lei3.matrixSubgroupD3`, `Lei3.matrixSubgroupT3`,
  `Lei3.matrixSubgroupJ3`, `Lei3.xiHom`, `Lei3.xiAutHom`, `Lei3.xiAutHom_range`,
  `Lei3.autMulEquivMatrixG`.
- `main.tex`, lines 211–273 (`arXiv:2305.00592v1`): `Lei3.vEnd`,
  `Lei3.endCentralizerLeftCenter`, `Lei3.zEnd`, `Lei3.bijective_zEnd`, `Lei3.unitriangularGL3`,
  `Lei3.matrixSubgroupG_inf_unitriangularGL3`.

## Formalization Notes

- Statement discrepancies (, lines 155–185): the displayed matrix forms for
  $S_3(L, F)$, $D_3(L, F)$, and $J_3(L, F)$ omit $1 + \alpha_2 \ne 0$, $\sigma \ne 0$, and
  $1 + \lambda \ne 0$ (`Lei3.matrixSubgroupS3`, `Lei3.matrixSubgroupD3`, `Lei3.matrixSubgroupJ3`),
  whereas $T_3(L, F)$ has determinant $1$ for all $\alpha_3, \beta_3 \in F$ (`Lei3.tMatrixGL`).
- Proof discrepancies (lines 212–234): $x \mapsto (x_1 + x_2)(a_1 - a_2)$ shows
  $C_{\mathrm{End}(L_3)}(L_3 / \zeta^{\mathrm{left}}(L_3)) \ne \{f \mid f(a_1) - a_1 \in
  \zeta^{\mathrm{left}}(L_3)\}$ (`Lei3.endCentralizerLeftCenter_ne_setOf_a1`), and $v_{-1,0,0} \in
  C_{\mathrm{End}(L_3)}(L_3 / \zeta^{\mathrm{left}}(L_3))$ has determinant $0$ and is not bijective
  (`Lei3.vEnd_neg_one_mem_endCentralizerLeftCenter`, `Lei3.det_xiHom_vEnd_neg_one`,
  `Lei3.not_bijective_vEnd_neg_one`, `Lei3.bijective_vEnd_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00592

universe u

namespace Lei3

/-! ### Explicit `3 × 3` matrices over a commutative ring -/

section MatricesCommRing
variable {F : Type u} [CommRing F]

private theorem fin3_forall {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ match i with
    | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2⟩

private theorem fin3_lt {P : Fin 3 → Fin 3 → Prop} :
    (∀ i j : Fin 3, i < j → P i j) ↔ P 0 1 ∧ P 0 2 ∧ P 1 2 := by
  simp only [fin3_forall]
  exact ⟨fun h ↦ ⟨h.1.2.1 (by decide), h.1.2.2 (by decide), h.2.1.2.2 (by decide)⟩,
    fun ⟨h01, h02, h12⟩ ↦ ⟨⟨fun h ↦ absurd h (by decide), fun _ ↦ h01, fun _ ↦ h02⟩,
      ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ h12⟩,
      ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩⟩⟩

private theorem matrix3_ext {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h10 : A 1 0 = B 1 0)
    (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1)
    (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; revert j; rw [fin3_forall]; revert i; rw [fin3_forall]
  exact ⟨⟨h00, h01, h02⟩, ⟨h10, h11, h12⟩, ⟨h20, h21, h22⟩⟩

private theorem matrix3_mul_apply (A B : Matrix (Fin 3) (Fin 3) F) (i j : Fin 3) :
    (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

/-- Lower-triangular `3 × 3` matrix with rows `(α₁, 0, 0)`, `(α₂, α₁ + α₂, 0)`, and
`(α₃, β₃, α₁ ^ 2 + α₁ * α₂)`. -/
def autMatrix (α₁ α₂ α₃ β₃ : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![α₁, 0, 0], ![α₂, α₁ + α₂, 0], ![α₃, β₃, α₁ ^ 2 + α₁ * α₂]]

theorem autMatrix_def (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ =
    Matrix.of ![![α₁, 0, 0], ![α₂, α₁ + α₂, 0], ![α₃, β₃, α₁ ^ 2 + α₁ * α₂]] := rfl

@[simp] theorem autMatrix_zero_zero (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ 0 0 = α₁ := rfl
@[simp] theorem autMatrix_zero_one (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ 0 1 = 0 := rfl
@[simp] theorem autMatrix_zero_two (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ 0 2 = 0 := rfl
@[simp] theorem autMatrix_one_zero (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ 1 0 = α₂ := rfl
@[simp] theorem autMatrix_one_one (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ 1 1 = α₁ + α₂ := rfl
@[simp] theorem autMatrix_one_two (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ 1 2 = 0 := rfl
@[simp] theorem autMatrix_two_zero (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ 2 0 = α₃ := rfl
@[simp] theorem autMatrix_two_one (α₁ α₂ α₃ β₃ : F) : autMatrix α₁ α₂ α₃ β₃ 2 1 = β₃ := rfl
@[simp] theorem autMatrix_two_two (α₁ α₂ α₃ β₃ : F) :
    autMatrix α₁ α₂ α₃ β₃ 2 2 = α₁ ^ 2 + α₁ * α₂ := rfl

@[simp] theorem autMatrix_one_zero_zero_zero : autMatrix (1 : F) 0 0 0 = 1 :=
  matrix3_ext (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp)

/-- Multiplication law for matrices of the form `autMatrix`. -/
theorem autMatrix_mul (α₁ α₂ α₃ β₃ γ₁ γ₂ γ₃ δ₃ : F) :
    autMatrix α₁ α₂ α₃ β₃ * autMatrix γ₁ γ₂ γ₃ δ₃ = autMatrix (α₁ * γ₁) (α₂ * γ₁ + (α₁ + α₂) * γ₂)
      (α₃ * γ₁ + β₃ * γ₂ + (α₁ ^ 2 + α₁ * α₂) * γ₃) (β₃ * (γ₁ + γ₂) + (α₁ ^ 2 + α₁ * α₂) * δ₃) :=
  matrix3_ext (by rw [matrix3_mul_apply]; simp) (by rw [matrix3_mul_apply]; simp)
    (by rw [matrix3_mul_apply]; simp) (by rw [matrix3_mul_apply]; simp)
    (by rw [matrix3_mul_apply]; simp; ring) (by rw [matrix3_mul_apply]; simp)
    (by rw [matrix3_mul_apply]; simp) (by rw [matrix3_mul_apply]; simp)
    (by rw [matrix3_mul_apply]; simp; ring)

@[simp] theorem det_autMatrix (α₁ α₂ α₃ β₃ : F) :
    (autMatrix α₁ α₂ α₃ β₃).det = α₁ * (α₁ + α₂) * (α₁ ^ 2 + α₁ * α₂) := by
  rw [Matrix.det_fin_three]; simp

/-- Matrix constructor `autMatrix 1 α₂ α₃ β₃` for `S₃(L, F)`. -/
def sMatrix (α₂ α₃ β₃ : F) : Matrix (Fin 3) (Fin 3) F := autMatrix 1 α₂ α₃ β₃
theorem sMatrix_def (α₂ α₃ β₃ : F) : sMatrix α₂ α₃ β₃ = autMatrix 1 α₂ α₃ β₃ := rfl
@[simp] theorem sMatrix_zero_zero_zero : sMatrix (0 : F) 0 0 = 1 := autMatrix_one_zero_zero_zero

/-- Multiplication formula for `sMatrix`. -/
theorem sMatrix_mul (α₂ α₃ β₃ γ₂ γ₃ δ₃ : F) : sMatrix α₂ α₃ β₃ * sMatrix γ₂ γ₃ δ₃ =
    sMatrix (α₂ + (1 + α₂) * γ₂) (α₃ + β₃ * γ₂ + (1 + α₂) * γ₃)
      (β₃ * (1 + γ₂) + (1 + α₂) * δ₃) := by
  rw [sMatrix_def, sMatrix_def, autMatrix_mul, sMatrix_def]; congr 1 <;> ring

/-- Diagonal matrix constructor `autMatrix σ 0 0 0` with diagonal `(σ, σ, σ ^ 2)` for `D₃(L, F)`. -/
def dMatrix (σ : F) : Matrix (Fin 3) (Fin 3) F := autMatrix σ 0 0 0
theorem dMatrix_def (σ : F) : dMatrix σ = autMatrix σ 0 0 0 := rfl
@[simp] theorem dMatrix_zero_zero (σ : F) : dMatrix σ 0 0 = σ := rfl
@[simp] theorem dMatrix_one_one (σ : F) : dMatrix σ 1 1 = σ := add_zero σ
@[simp] theorem dMatrix_two_two (σ : F) : dMatrix σ 2 2 = σ ^ 2 := by
  change σ ^ 2 + σ * 0 = σ ^ 2; rw [mul_zero, add_zero]
@[simp] theorem dMatrix_one : dMatrix (1 : F) = 1 := autMatrix_one_zero_zero_zero

/-- All off-diagonal entries of `dMatrix σ` vanish. -/
theorem dMatrix_offDiag (σ : F) {i j : Fin 3} (hij : i ≠ j) : dMatrix σ i j = 0 := by
  revert hij; revert j; rw [fin3_forall]; revert i; rw [fin3_forall]
  exact ⟨⟨fun h ↦ absurd rfl h, fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨fun _ ↦ rfl, fun h ↦ absurd rfl h,
    fun _ ↦ rfl⟩, ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ absurd rfl h⟩⟩

/-- Multiplication of diagonal matrices `dMatrix σ` corresponds to scalar multiplication. -/
theorem dMatrix_mul (σ τ : F) : dMatrix σ * dMatrix τ = dMatrix (σ * τ) := by
  rw [dMatrix_def, dMatrix_def, autMatrix_mul, dMatrix_def]; congr 1 <;> ring

/-- Lower unitriangular matrix constructor `autMatrix 1 0 α₃ β₃` for `T₃(L, F)`. -/
def tMatrix (α₃ β₃ : F) : Matrix (Fin 3) (Fin 3) F := autMatrix 1 0 α₃ β₃
theorem tMatrix_def (α₃ β₃ : F) : tMatrix α₃ β₃ = autMatrix 1 0 α₃ β₃ := rfl
@[simp] theorem tMatrix_zero_zero_eq_one : tMatrix (0 : F) 0 = 1 := autMatrix_one_zero_zero_zero

/-- Multiplication of `tMatrix` matrices adds their `(2, 0)` and `(2, 1)` entries. -/
theorem tMatrix_mul (α₃ β₃ γ₃ δ₃ : F) :
    tMatrix α₃ β₃ * tMatrix γ₃ δ₃ = tMatrix (α₃ + γ₃) (β₃ + δ₃) := by
  rw [tMatrix_def, tMatrix_def, autMatrix_mul, tMatrix_def]; congr 1 <;> ring

@[simp] theorem det_tMatrix (α₃ β₃ : F) : (tMatrix α₃ β₃).det = 1 := by
  rw [tMatrix_def, det_autMatrix]; ring

/-- Matrix constructor `autMatrix 1 lam 0 0` for `J₃(L, F)`. -/
def jMatrix (lam : F) : Matrix (Fin 3) (Fin 3) F := autMatrix 1 lam 0 0
theorem jMatrix_def (lam : F) : jMatrix lam = autMatrix 1 lam 0 0 := rfl
@[simp] theorem jMatrix_zero : jMatrix (0 : F) = 1 := autMatrix_one_zero_zero_zero

/-- Multiplication law for `jMatrix`, matching `(1 + lam) * (1 + μ) - 1` in the `(1, 0)` entry. -/
theorem jMatrix_mul (lam μ : F) : jMatrix lam * jMatrix μ = jMatrix ((1 + lam) * (1 + μ) - 1) := by
  rw [jMatrix_def, jMatrix_def, autMatrix_mul, jMatrix_def]; congr 1 <;> ring

end MatricesCommRing

/-! ### Invertible matrix constructors and subgroups of `GL₃(F)` over a field -/

section MatrixSubgroups
variable {F : Type u} [Field F]

/-- Promotes `autMatrix α₁ α₂ α₃ β₃` with `α₁ ≠ 0` and `α₁ + α₂ ≠ 0` to `GL₃(F)`. -/
def autMatrixGL (α₁ α₂ α₃ β₃ : F) (h₁ : α₁ ≠ 0) (h₁₂ : α₁ + α₂ ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 3) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (autMatrix α₁ α₂ α₃ β₃) <| by
    rw [det_autMatrix, show α₁ ^ 2 + α₁ * α₂ = α₁ * (α₁ + α₂) by ring]
    exact mul_ne_zero (mul_ne_zero h₁ h₁₂) (mul_ne_zero h₁ h₁₂)

@[simp] theorem val_autMatrixGL (α₁ α₂ α₃ β₃ : F) (h₁ : α₁ ≠ 0) (h₁₂ : α₁ + α₂ ≠ 0) :
    (autMatrixGL α₁ α₂ α₃ β₃ h₁ h₁₂ : Matrix (Fin 3) (Fin 3) F) = autMatrix α₁ α₂ α₃ β₃ := rfl

/-- Promotes `sMatrix α₂ α₃ β₃` with `1 + α₂ ≠ 0` to `GL₃(F)`. -/
def sMatrixGL (α₂ α₃ β₃ : F) (h : 1 + α₂ ≠ 0) : Matrix.GeneralLinearGroup (Fin 3) F :=
  autMatrixGL 1 α₂ α₃ β₃ one_ne_zero h

@[simp] theorem val_sMatrixGL (α₂ α₃ β₃ : F) (h : 1 + α₂ ≠ 0) :
    (sMatrixGL α₂ α₃ β₃ h : Matrix (Fin 3) (Fin 3) F) = sMatrix α₂ α₃ β₃ := rfl

/-- Promotes `dMatrix σ` for any unit `σ : Fˣ` to `GL₃(F)`. -/
def dMatrixGL (σ : Fˣ) : Matrix.GeneralLinearGroup (Fin 3) F :=
  autMatrixGL (σ : F) 0 0 0 σ.ne_zero (by simp)

@[simp] theorem val_dMatrixGL (σ : Fˣ) :
    (dMatrixGL σ : Matrix (Fin 3) (Fin 3) F) = dMatrix (σ : F) := rfl

/-- Promotes `tMatrix α₃ β₃` unconditionally to `GL₃(F)` for all `α₃, β₃ : F`. -/
def tMatrixGL (α₃ β₃ : F) : Matrix.GeneralLinearGroup (Fin 3) F :=
  autMatrixGL 1 0 α₃ β₃ one_ne_zero (by simp)

@[simp] theorem val_tMatrixGL (α₃ β₃ : F) :
    (tMatrixGL α₃ β₃ : Matrix (Fin 3) (Fin 3) F) = tMatrix α₃ β₃ := rfl

/-- Promotes `jMatrix lam` with `1 + lam ≠ 0` to `GL₃(F)`. -/
def jMatrixGL (lam : F) (h : 1 + lam ≠ 0) : Matrix.GeneralLinearGroup (Fin 3) F :=
  autMatrixGL 1 lam 0 0 one_ne_zero h

@[simp] theorem val_jMatrixGL (lam : F) (h : 1 + lam ≠ 0) :
    (jMatrixGL lam h : Matrix (Fin 3) (Fin 3) F) = jMatrix lam := rfl

private theorem inv_val_eq_of_mul_eq_one {g : Matrix.GeneralLinearGroup (Fin 3) F}
    {B : Matrix (Fin 3) (Fin 3) F} (h : (g : Matrix (Fin 3) (Fin 3) F) * B = 1) :
    ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = B := by
  calc Units.val g⁻¹ = Units.val g⁻¹ * (Units.val g * B) := by rw [h, mul_one]
    _ = Units.val (g⁻¹ * g) * B := (mul_assoc _ _ _).symm
    _ = B := by rw [inv_mul_cancel, Units.val_one, one_mul]

private theorem sMatrix_mul_inv_params {lam : F} (μ ν : F) (h : 1 + lam ≠ 0) :
    sMatrix lam μ ν * sMatrix ((1 + lam)⁻¹ - 1)
      (-(μ + ν * ((1 + lam)⁻¹ - 1)) * (1 + lam)⁻¹) (-(ν * (1 + lam)⁻¹) * (1 + lam)⁻¹) = 1 ∧
    sMatrix ((1 + lam)⁻¹ - 1) (-(μ + ν * ((1 + lam)⁻¹ - 1)) * (1 + lam)⁻¹)
      (-(ν * (1 + lam)⁻¹) * (1 + lam)⁻¹) * sMatrix lam μ ν = 1 :=
  ⟨by rw [sMatrix_mul, ← sMatrix_zero_zero_zero]; congr 1 <;> field_simp <;> ring,
   by rw [sMatrix_mul, ← sMatrix_zero_zero_zero]; congr 1 <;> field_simp <;> ring⟩

variable (F)

/-- Matrix subgroup `G ≤ GL₃(F)` of `autMatrix α₁ α₂ α₃ β₃` (`α₁ ≠ 0`, `α₁ + α₂ ≠ 0`). -/
def matrixSubgroupG : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {g | ∃ α₁ α₂ α₃ β₃ : F, α₁ ≠ 0 ∧ α₁ + α₂ ≠ 0 ∧
    (g : Matrix (Fin 3) (Fin 3) F) = autMatrix α₁ α₂ α₃ β₃}
  one_mem' := ⟨1, 0, 0, 0, one_ne_zero, by simp, autMatrix_one_zero_zero_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨α₁, α₂, α₃, β₃, hα₁, hα₁₂, hg₁⟩ ⟨γ₁, γ₂, γ₃, δ₃, hγ₁, hγ₁₂, hg₂⟩
    refine ⟨α₁ * γ₁, α₂ * γ₁ + (α₁ + α₂) * γ₂, α₃ * γ₁ + β₃ * γ₂ + (α₁ ^ 2 + α₁ * α₂) * γ₃,
      β₃ * (γ₁ + γ₂) + (α₁ ^ 2 + α₁ * α₂) * δ₃, mul_ne_zero hα₁ hγ₁, ?_,
      by rw [Matrix.GeneralLinearGroup.coe_mul, hg₁, hg₂, autMatrix_mul]⟩
    rw [show α₁ * γ₁ + (α₂ * γ₁ + (α₁ + α₂) * γ₂) = (α₁ + α₂) * (γ₁ + γ₂) by ring]
    exact mul_ne_zero hα₁₂ hγ₁₂
  inv_mem' := by
    rintro _ ⟨α₁, α₂, α₃, β₃, h₁, h₁₂, hg⟩
    refine ⟨α₁⁻¹, (α₁ + α₂)⁻¹ - α₁⁻¹,
      -(α₃ * α₁⁻¹ + β₃ * ((α₁ + α₂)⁻¹ - α₁⁻¹)) * (α₁ * (α₁ + α₂))⁻¹,
      -(β₃ * (α₁ + α₂)⁻¹) * (α₁ * (α₁ + α₂))⁻¹, inv_ne_zero h₁,
      by simpa [add_sub_cancel] using inv_ne_zero h₁₂, inv_val_eq_of_mul_eq_one ?_⟩
    rw [hg, autMatrix_mul, ← autMatrix_one_zero_zero_zero]; congr 1 <;> field_simp <;> ring

/-- Matrix subgroup `S₃(L, F) ≤ GL₃(F)` of `sMatrix α₂ α₃ β₃` with `1 + α₂ ≠ 0`. -/
def matrixSubgroupS3 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {g | ∃ α₂ α₃ β₃ : F, 1 + α₂ ≠ 0 ∧ (g : Matrix (Fin 3) (Fin 3) F) = sMatrix α₂ α₃ β₃}
  one_mem' := ⟨0, 0, 0, by simp, sMatrix_zero_zero_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨α₂, α₃, β₃, hα, hg₁⟩ ⟨γ₂, γ₃, δ₃, hγ, hg₂⟩
    refine ⟨α₂ + (1 + α₂) * γ₂, α₃ + β₃ * γ₂ + (1 + α₂) * γ₃, β₃ * (1 + γ₂) + (1 + α₂) * δ₃,
      ?_, by rw [Matrix.GeneralLinearGroup.coe_mul, hg₁, hg₂, sMatrix_mul]⟩
    rw [show 1 + (α₂ + (1 + α₂) * γ₂) = (1 + α₂) * (1 + γ₂) by ring]; exact mul_ne_zero hα hγ
  inv_mem' := by
    rintro _ ⟨α₂, α₃, β₃, h, hg⟩
    exact ⟨_, _, _, by simpa [add_sub_cancel] using inv_ne_zero h,
      inv_val_eq_of_mul_eq_one (hg ▸ (sMatrix_mul_inv_params α₃ β₃ h).1)⟩

/-- Diagonal matrix subgroup `D₃(L, F) ≤ GL₃(F)` of `dMatrix σ` with `σ ≠ 0`. -/
def matrixSubgroupD3 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {g | ∃ σ : F, σ ≠ 0 ∧ (g : Matrix (Fin 3) (Fin 3) F) = dMatrix σ}
  one_mem' := ⟨1, one_ne_zero, dMatrix_one.symm⟩
  mul_mem' := by rintro _ _ ⟨σ, hσ, hg₁⟩ ⟨τ, hτ, hg₂⟩; exact ⟨σ * τ, mul_ne_zero hσ hτ,
    by rw [Matrix.GeneralLinearGroup.coe_mul, hg₁, hg₂, dMatrix_mul]⟩
  inv_mem' := by rintro _ ⟨σ, hσ, hg⟩; exact ⟨σ⁻¹, inv_ne_zero hσ,
    inv_val_eq_of_mul_eq_one (by rw [hg, dMatrix_mul, mul_inv_cancel₀ hσ, dMatrix_one])⟩

/-- Unitriangular matrix subgroup `T₃(L, F) ≤ GL₃(F)` of all `tMatrix α₃ β₃`. -/
def matrixSubgroupT3 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {g | ∃ α₃ β₃ : F, (g : Matrix (Fin 3) (Fin 3) F) = tMatrix α₃ β₃}
  one_mem' := ⟨0, 0, tMatrix_zero_zero_eq_one.symm⟩
  mul_mem' := by rintro _ _ ⟨α₃, β₃, hg₁⟩ ⟨γ₃, δ₃, hg₂⟩; exact ⟨α₃ + γ₃, β₃ + δ₃,
    by rw [Matrix.GeneralLinearGroup.coe_mul, hg₁, hg₂, tMatrix_mul]⟩
  inv_mem' := by rintro _ ⟨α₃, β₃, hg⟩; exact ⟨-α₃, -β₃, inv_val_eq_of_mul_eq_one
    (by rw [hg, tMatrix_mul, add_neg_cancel, add_neg_cancel, tMatrix_zero_zero_eq_one])⟩

/-- Matrix subgroup `J₃(L, F) ≤ GL₃(F)` of `jMatrix lam` with `1 + lam ≠ 0`. -/
def matrixSubgroupJ3 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {g | ∃ lam : F, 1 + lam ≠ 0 ∧ (g : Matrix (Fin 3) (Fin 3) F) = jMatrix lam}
  one_mem' := ⟨0, by simp, jMatrix_zero.symm⟩
  mul_mem' := by
    rintro _ _ ⟨lam, hlam, hg₁⟩ ⟨μ, hμ, hg₂⟩
    refine ⟨(1 + lam) * (1 + μ) - 1, ?_,
      by rw [Matrix.GeneralLinearGroup.coe_mul, hg₁, hg₂, jMatrix_mul]⟩
    rw [show 1 + ((1 + lam) * (1 + μ) - 1) = (1 + lam) * (1 + μ) by ring]; exact mul_ne_zero hlam hμ
  inv_mem' := by
    rintro _ ⟨lam, hlam, hg⟩
    refine ⟨(1 + lam)⁻¹ - 1, by simpa [add_sub_cancel] using inv_ne_zero hlam,
      inv_val_eq_of_mul_eq_one ?_⟩
    rw [hg, jMatrix_mul, ← jMatrix_zero]; congr 1; field_simp; ring

/-- Subgroup `UT₃(F) ≤ GL₃(F)` of lower unitriangular `3 × 3` matrices over `F`. -/
def unitriangularGL3 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) F) where
  carrier := {g | (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) F) i i = 1) ∧
    ∀ i j : Fin 3, i < j → (g : Matrix (Fin 3) (Fin 3) F) i j = 0}
  one_mem' := ⟨fun i ↦ Matrix.one_apply_eq i, fun _ _ hij ↦ Matrix.one_apply_ne hij.ne⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨hd₁, hu₁⟩ ⟨hd₂, hu₂⟩
    change (∀ i : Fin 3, Units.val (g₁ * g₂) i i = 1) ∧
      ∀ i j : Fin 3, i < j → Units.val (g₁ * g₂) i j = 0
    rw [fin3_forall] at hd₁ hd₂ ⊢; rw [fin3_lt] at hu₁ hu₂ ⊢
    obtain ⟨d₁0, d₁1, d₁2⟩ := hd₁; obtain ⟨d₂0, d₂1, d₂2⟩ := hd₂
    obtain ⟨u₁01, u₁02, u₁12⟩ := hu₁; obtain ⟨u₂01, u₂02, u₂12⟩ := hu₂
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      (rw [Units.val_mul, matrix3_mul_apply];
        simp only [d₁0, d₁1, d₁2, d₂0, d₂1, d₂2, u₁01, u₁02, u₁12, u₂01, u₂02, u₂12]; ring)
  inv_mem' := by
    rintro g ⟨hd, hu⟩
    change (∀ i : Fin 3, Units.val g⁻¹ i i = 1) ∧ ∀ i j : Fin 3, i < j → Units.val g⁻¹ i j = 0
    rw [fin3_forall] at hd ⊢; rw [fin3_lt] at hu ⊢
    obtain ⟨h00, h11, h22⟩ := hd; obtain ⟨h01, h02, h12⟩ := hu
    have e (i j : Fin 3) : Units.val g⁻¹ i 0 * Units.val g 0 j +
        Units.val g⁻¹ i 1 * Units.val g 1 j + Units.val g⁻¹ i 2 * Units.val g 2 j =
        (1 : Matrix (Fin 3) (Fin 3) F) i j := by
      rw [← matrix3_mul_apply, ← Units.val_mul, inv_mul_cancel]; rfl
    have u02 : Units.val g⁻¹ 0 2 = 0 := by simpa [h02, h12, h22] using e 0 2
    have u01 : Units.val g⁻¹ 0 1 = 0 := by simpa [h01, h11, u02] using e 0 1
    have u12 : Units.val g⁻¹ 1 2 = 0 := by simpa [h02, h12, h22] using e 1 2
    exact ⟨⟨by simpa [h00, u01, u02] using e 0 0, by simpa [h01, h11, u12] using e 1 1,
      by simpa [h02, h12, h22] using e 2 2⟩, ⟨u01, u02, u12⟩⟩

variable {F}

@[simp, grind =] theorem mem_matrixSubgroupG {g : Matrix.GeneralLinearGroup (Fin 3) F} :
    g ∈ matrixSubgroupG F ↔ ∃ α₁ α₂ α₃ β₃ : F, α₁ ≠ 0 ∧ α₁ + α₂ ≠ 0 ∧
      (g : Matrix (Fin 3) (Fin 3) F) = autMatrix α₁ α₂ α₃ β₃ := Iff.rfl

@[simp, grind =] theorem mem_matrixSubgroupS3 {g : Matrix.GeneralLinearGroup (Fin 3) F} :
    g ∈ matrixSubgroupS3 F ↔ ∃ α₂ α₃ β₃ : F, 1 + α₂ ≠ 0 ∧
      (g : Matrix (Fin 3) (Fin 3) F) = sMatrix α₂ α₃ β₃ := Iff.rfl

@[simp, grind =] theorem mem_matrixSubgroupD3 {g : Matrix.GeneralLinearGroup (Fin 3) F} :
    g ∈ matrixSubgroupD3 F ↔ ∃ σ : F, σ ≠ 0 ∧ (g : Matrix (Fin 3) (Fin 3) F) = dMatrix σ := Iff.rfl

@[simp, grind =] theorem mem_matrixSubgroupT3 {g : Matrix.GeneralLinearGroup (Fin 3) F} :
    g ∈ matrixSubgroupT3 F ↔ ∃ α₃ β₃ : F, (g : Matrix (Fin 3) (Fin 3) F) = tMatrix α₃ β₃ := Iff.rfl

@[simp, grind =] theorem mem_matrixSubgroupJ3 {g : Matrix.GeneralLinearGroup (Fin 3) F} :
    g ∈ matrixSubgroupJ3 F ↔ ∃ lam : F, 1 + lam ≠ 0 ∧
      (g : Matrix (Fin 3) (Fin 3) F) = jMatrix lam := Iff.rfl

@[simp, grind =] theorem mem_unitriangularGL3 {g : Matrix.GeneralLinearGroup (Fin 3) F} :
    g ∈ unitriangularGL3 F ↔ (∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) F) i i = 1) ∧
      ∀ i j : Fin 3, i < j → (g : Matrix (Fin 3) (Fin 3) F) i j = 0 := Iff.rfl

variable (F) in
/-- Intersection of `G` with the lower unitriangular group `UT₃(F)` equals `T₃(L, F)`. -/
theorem matrixSubgroupG_inf_unitriangularGL3 :
    matrixSubgroupG F ⊓ unitriangularGL3 F = matrixSubgroupT3 F := by
  ext g
  simp only [Subgroup.mem_inf, mem_matrixSubgroupG, mem_unitriangularGL3, mem_matrixSubgroupT3]
  refine ⟨?_, fun ⟨α₃, β₃, hg⟩ ↦ ⟨⟨1, 0, α₃, β₃, one_ne_zero, by simp, hg⟩,
    by rw [hg, fin3_forall]; simp [tMatrix_def], by rw [hg, fin3_lt]; simp [tMatrix_def]⟩⟩
  rintro ⟨⟨α₁, α₂, α₃, β₃, -, -, hg⟩, hd, -⟩; have hα₁ : α₁ = 1 := by simpa [hg] using hd 0
  exact ⟨α₃, β₃, by rw [hg, hα₁, show α₂ = 0 by simpa [hg, hα₁] using hd 1, tMatrix_def]⟩

end MatrixSubgroups

/-! ### Matrix representation `Ξ`, endomorphisms `vEnd` and `zEnd`, and centralizer analysis -/

section EndomorphismsAndXi
variable {F : Type u} [Field F]

private theorem mem_leftCenter_iff_c₁ {z : Lei3 F} :
    z ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F) ↔ z.c₁ = 0 := by
  rw [LeftLeibnizAlgebra.mem_leftCenter_iff]
  exact ⟨fun hz ↦ by simpa using congrArg c₃ (hz a₁), fun h₁ y ↦ by ext <;> simp [h₁]⟩

private theorem mem_derived_iff_c₁_c₂ {z : Lei3 F} :
    z ∈ LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤ ↔ z.c₁ = 0 ∧ z.c₂ = 0 := by
  rw [derived_eq F, Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨r, rfl⟩; simp, fun ⟨h₁, h₂⟩ ↦ ⟨z.c₃, by ext <;> simp [h₁, h₂]⟩⟩

private theorem leibnizHom_ext_basis {f g : LeibnizHom F (Lei3 F) (Lei3 F)}
    (h₁ : f a₁ = g a₁) (h₂ : f a₂ = g a₂) (h₃ : f a₃ = g a₃) : f = g := by
  apply LeibnizHom.ext; intro x
  rw [eq_smul_basis x, map_add, map_add, map_smul, map_smul, map_smul, h₁, h₂, h₃,
    ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]

variable (F) in
/-- Canonical injective representation `Ξ : End_{[,]}(Lei3 F) → M₃(F)` in `(a₁, a₂, a₃)`. -/
noncomputable def xiHom (f : LeibnizHom F (Lei3 F) (Lei3 F)) : Matrix (Fin 3) (Fin 3) F :=
  LinearMap.toMatrix (basis F) (basis F) f.toLinearMap

theorem xiHom_def (f : LeibnizHom F (Lei3 F) (Lei3 F)) :
    xiHom F f = LinearMap.toMatrix (basis F) (basis F) f.toLinearMap := rfl

@[simp] theorem xiHom_id : xiHom F (LeibnizHom.id : LeibnizHom F (Lei3 F) (Lei3 F)) = 1 :=
  LinearMap.toMatrix_id (basis F)

theorem xiHom_comp (f g : LeibnizHom F (Lei3 F) (Lei3 F)) :
    xiHom F (f.comp g) = xiHom F f * xiHom F g :=
  LinearMap.toMatrix_comp (basis F) (basis F) (basis F) f.toLinearMap g.toLinearMap

variable (F) in
/-- `xiHom F` is injective. -/
theorem xiHom_injective : Function.Injective (xiHom F) := fun _ _ h ↦
  LeibnizHom.ext fun x ↦
    LinearMap.congr_fun ((LinearMap.toMatrix (basis F) (basis F)).injective h) x

private theorem xiHom_eq_of (f : LeibnizHom F (Lei3 F) (Lei3 F)) :
    xiHom F f = Matrix.of ![![(f a₁).c₁, (f a₂).c₁, (f a₃).c₁],
      ![(f a₁).c₂, (f a₂).c₂, (f a₃).c₂], ![(f a₁).c₃, (f a₂).c₃, (f a₃).c₃]] := by
  refine matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [xiHom_def, LinearMap.toMatrix_apply]

variable (F) in
/-- Canonical injective group homomorphism `Ξ : Aut_{[,]}(Lei3 F) →* GL₃(F)` in `(a₁, a₂, a₃)`. -/
noncomputable def xiAutHom :
    LeftLeibnizAlgebra.Aut F (Lei3 F) →* Matrix.GeneralLinearGroup (Fin 3) F :=
  LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F)

theorem xiAutHom_def : xiAutHom F = LeftLeibnizAlgebra.Aut.toGLMonoidHom (basis F) := rfl

/-- Underlying `3 × 3` matrix of `xiAutHom F e` equals `xiHom F e.toLeibnizHom`. -/
theorem coe_xiAutHom (e : LeftLeibnizAlgebra.Aut F (Lei3 F)) :
    (xiAutHom F e : Matrix (Fin 3) (Fin 3) F) = xiHom F e.toLeibnizHom := rfl

private theorem coe_xiAutHom_eq_of (e : LeftLeibnizAlgebra.Aut F (Lei3 F)) :
    (xiAutHom F e : Matrix (Fin 3) (Fin 3) F) = Matrix.of ![![(e a₁).c₁, (e a₂).c₁, (e a₃).c₁],
      ![(e a₁).c₂, (e a₂).c₂, (e a₃).c₂], ![(e a₁).c₃, (e a₂).c₃, (e a₃).c₃]] := by
  rw [coe_xiAutHom, xiHom_eq_of]; rfl

variable (F) in
/-- `xiAutHom F` is injective. -/
theorem xiAutHom_injective : Function.Injective (xiAutHom F) :=
  LeftLeibnizAlgebra.Aut.toGLMonoidHom_injective (basis F)

/-- Three-parameter endomorphism `v_{lam, μ, ν}` of `Lei3 F`. -/
def vEnd (lam μ ν : F) : LeibnizHom F (Lei3 F) (Lei3 F) where
  toFun x := ⟨x.c₁, x.c₁ * lam + x.c₂ + x.c₂ * lam, x.c₁ * μ + x.c₂ * ν + x.c₃ * (1 + lam)⟩
  map_add' _ _ := Lei3.ext rfl (by simp; ring) (by simp; ring)
  map_smul' _ _ := Lei3.ext rfl (by simp; ring) (by simp; ring)
  map_lie' _ _ := Lei3.ext rfl (by simp) (by simp; ring)

@[simp] theorem vEnd_c₁ (lam μ ν : F) (x : Lei3 F) : (vEnd lam μ ν x).c₁ = x.c₁ := rfl
@[simp] theorem vEnd_c₂ (lam μ ν : F) (x : Lei3 F) :
    (vEnd lam μ ν x).c₂ = x.c₁ * lam + x.c₂ + x.c₂ * lam := rfl
@[simp] theorem vEnd_c₃ (lam μ ν : F) (x : Lei3 F) :
    (vEnd lam μ ν x).c₃ = x.c₁ * μ + x.c₂ * ν + x.c₃ * (1 + lam) := rfl

/-- Matrix of `vEnd lam μ ν` in the canonical basis of `Lei3 F` is `sMatrix lam μ ν`. -/
theorem xiHom_vEnd (lam μ ν : F) : xiHom F (vEnd lam μ ν) = sMatrix lam μ ν := by
  rw [xiHom_eq_of, sMatrix_def, autMatrix_def]
  refine matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Endomorphism `z_{lam, μ}` sending `(x₁, x₂, x₃)` to `(x₁, x₂, x₁ * lam + x₂ * μ + x₃)`. -/
def zEnd (lam μ : F) : LeibnizHom F (Lei3 F) (Lei3 F) where
  toFun x := ⟨x.c₁, x.c₂, x.c₁ * lam + x.c₂ * μ + x.c₃⟩
  map_add' _ _ := Lei3.ext rfl rfl (by simp; ring)
  map_smul' _ _ := Lei3.ext rfl rfl (by simp; ring)
  map_lie' _ _ := by ext <;> simp

@[simp] theorem zEnd_c₁ (lam μ : F) (x : Lei3 F) : (zEnd lam μ x).c₁ = x.c₁ := rfl
@[simp] theorem zEnd_c₂ (lam μ : F) (x : Lei3 F) : (zEnd lam μ x).c₂ = x.c₂ := rfl
@[simp] theorem zEnd_c₃ (lam μ : F) (x : Lei3 F) :
    (zEnd lam μ x).c₃ = x.c₁ * lam + x.c₂ * μ + x.c₃ := rfl

/-- Matrix of `zEnd lam μ` in the canonical basis of `Lei3 F` is `tMatrix lam μ`. -/
theorem xiHom_zEnd (lam μ : F) : xiHom F (zEnd lam μ) = tMatrix lam μ := by
  rw [xiHom_eq_of, tMatrix_def, autMatrix_def]
  refine matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

private def dAutFun (σ : F) (x : Lei3 F) : Lei3 F := ⟨σ * x.c₁, σ * x.c₂, σ ^ 2 * x.c₃⟩

private def dAut (σ : Fˣ) : LeftLeibnizAlgebra.Aut F (Lei3 F) where
  toFun := dAutFun σ
  invFun := dAutFun ↑σ⁻¹
  left_inv x := Lei3.ext (by simp [dAutFun]) (by simp [dAutFun])
    (by dsimp [dAutFun]; rw [← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul])
  right_inv x := Lei3.ext (by simp [dAutFun]) (by simp [dAutFun])
    (by dsimp [dAutFun]; rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul])
  map_add' _ _ := Lei3.ext (by simp [dAutFun, mul_add]) (by simp [dAutFun, mul_add])
    (by simp [dAutFun, mul_add])
  map_smul' _ _ := Lei3.ext (by simp [dAutFun]; ring) (by simp [dAutFun]; ring)
    (by simp [dAutFun]; ring)
  map_lie' _ _ := Lei3.ext (by simp [dAutFun]) (by simp [dAutFun]) (by simp [dAutFun]; ring)

private theorem xiAutHom_dAut (σ : Fˣ) : xiAutHom F (dAut σ) = dMatrixGL σ := by
  apply Units.ext; rw [coe_xiAutHom_eq_of, val_dMatrixGL, dMatrix_def, autMatrix_def]
  refine matrix3_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [dAut, dAutFun]

variable (F) in
/-- Endomorphism centralizer `C_{End(L₃)}(L₃ / ζ^{left}(L₃))` of the left-center quotient. -/
def endCentralizerLeftCenter : Set (LeibnizHom F (Lei3 F) (Lei3 F)) :=
  {f | ∀ x : Lei3 F, f x - x ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F)}

theorem endCentralizerLeftCenter_def : endCentralizerLeftCenter F =
    {f : LeibnizHom F (Lei3 F) (Lei3 F) |
      ∀ x : Lei3 F, f x - x ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F)} := rfl

@[simp, grind =] theorem mem_endCentralizerLeftCenter {f : LeibnizHom F (Lei3 F) (Lei3 F)} :
    f ∈ endCentralizerLeftCenter F ↔
      ∀ x : Lei3 F, f x - x ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F) := Iff.rfl

private theorem vEnd_mem_endCentralizer (lam μ ν : F) :
    vEnd lam μ ν ∈ endCentralizerLeftCenter F := fun x ↦ by rw [mem_leftCenter_iff_c₁]; simp

/-- An endomorphism of `Lei3 F` centralizes `Lei3 F / leftCenter` iff it equals `vEnd lam μ ν`. -/
theorem mem_endCentralizerLeftCenter_iff_exists_vEnd {f : LeibnizHom F (Lei3 F) (Lei3 F)} :
    f ∈ endCentralizerLeftCenter F ↔ ∃ lam μ ν : F, f = vEnd lam μ ν := by
  refine ⟨fun hf ↦ ?_, fun ⟨lam, μ, ν, h⟩ ↦ h ▸ vEnd_mem_endCentralizer lam μ ν⟩
  have ha₁ : (f a₁).c₁ = 1 := sub_eq_zero.mp (by simpa using mem_leftCenter_iff_c₁.mp (hf a₁))
  have ha₂ : (f a₂).c₁ = 0 := by simpa using mem_leftCenter_iff_c₁.mp (hf a₂)
  have h3_1 : f a₃ = ⁅f a₁, f a₁⁆ := by rw [← f.map_lie, lie_a₁_a₁]
  have h3_2 : f a₃ = ⁅f a₁, f a₂⁆ := by rw [← f.map_lie, lie_a₁_a₂]
  have hb₂ : (f a₂).c₂ = 1 + (f a₁).c₂ := by
    simpa [ha₁, ha₂] using (congrArg c₃ h3_2).symm.trans (congrArg c₃ h3_1)
  exact ⟨(f a₁).c₂, (f a₁).c₃, (f a₂).c₃, leibnizHom_ext_basis (by ext <;> simp [ha₁])
    (by ext <;> simp [ha₂, hb₂, add_comm]) (by rw [h3_1]; ext <;> simp [ha₁])⟩

variable (F) in
/-- Over any field `F`, `endCentralizerLeftCenter F` differs from `{f | f a₁ - a₁ ∈ leftCenter}`,
witnessed by `x ↦ (x₁ + x₂) • (a₁ - a₂)`. -/
theorem endCentralizerLeftCenter_ne_setOf_a1 : endCentralizerLeftCenter F ≠
    {f : LeibnizHom F (Lei3 F) (Lei3 F) |
      f a₁ - a₁ ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F)} := by
  intro heq
  let w : LeibnizHom F (Lei3 F) (Lei3 F) :=
    { toFun := fun x ↦ ⟨x.c₁ + x.c₂, -(x.c₁ + x.c₂), 0⟩
      map_add' := fun _ _ ↦ Lei3.ext (by simp; ring) (by simp; ring) (by simp)
      map_smul' := fun _ _ ↦ Lei3.ext (by simp; ring) (by simp; ring) (by simp)
      map_lie' := fun _ _ ↦ by ext <;> simp }
  have hw₁ : w a₁ - a₁ ∈ LeftLeibnizAlgebra.leftCenter F (Lei3 F) := by
    rw [mem_leftCenter_iff_c₁]; simp [w]
  have hw₂ := mem_leftCenter_iff_c₁.mp ((heq.symm ▸ hw₁ : w ∈ endCentralizerLeftCenter F) a₂)
  simp [w] at hw₂

variable (F) in
/-- `vEnd (-1) 0 0` belongs to `endCentralizerLeftCenter F` over every field `F`. -/
theorem vEnd_neg_one_mem_endCentralizerLeftCenter :
    vEnd (-1 : F) 0 0 ∈ endCentralizerLeftCenter F := vEnd_mem_endCentralizer (-1) 0 0

variable (F) in
/-- The matrix of `vEnd (-1) 0 0` in the canonical basis of `Lei3 F` has determinant `0`. -/
theorem det_xiHom_vEnd_neg_one : (xiHom F (vEnd (-1 : F) 0 0)).det = 0 := by
  rw [xiHom_vEnd, sMatrix_def, det_autMatrix]; ring

/-- Sharp bijectivity criterion: `vEnd lam μ ν` is bijective if and only if `1 + lam ≠ 0`. -/
theorem bijective_vEnd_iff (lam μ ν : F) : Function.Bijective (vEnd lam μ ν) ↔ 1 + lam ≠ 0 := by
  refine ⟨fun hb h0 ↦ one_ne_zero (a₃_c₃ (F := F) ▸ congrArg c₃
    (hb.1 (show vEnd lam μ ν a₃ = vEnd lam μ ν 0 by ext <;> simp [h0]))), fun h ↦ ?_⟩
  obtain ⟨hfg, hgf⟩ := sMatrix_mul_inv_params μ ν h
  let g := vEnd ((1 + lam)⁻¹ - 1) (-(μ + ν * ((1 + lam)⁻¹ - 1)) * (1 + lam)⁻¹)
    (-(ν * (1 + lam)⁻¹) * (1 + lam)⁻¹)
  have hfg' : (vEnd lam μ ν).comp g = LeibnizHom.id :=
    xiHom_injective F (by rw [xiHom_comp, xiHom_id, xiHom_vEnd, xiHom_vEnd]; exact hfg)
  have hgf' : g.comp (vEnd lam μ ν) = LeibnizHom.id :=
    xiHom_injective F (by rw [xiHom_comp, xiHom_id, xiHom_vEnd, xiHom_vEnd]; exact hgf)
  exact Function.bijective_iff_has_inverse.mpr
    ⟨g, fun x ↦ by
        simpa [LeibnizHom.comp_apply, LeibnizHom.id_apply] using DFunLike.congr_fun hgf' x,
      fun y ↦ by
        simpa [LeibnizHom.comp_apply, LeibnizHom.id_apply] using DFunLike.congr_fun hfg' y⟩

variable (F) in
/-- Over any field `F`, `vEnd (-1) 0 0` is not bijective. -/
theorem not_bijective_vEnd_neg_one : ¬ Function.Bijective (vEnd (-1 : F) 0 0) := by
  rw [bijective_vEnd_iff]; simp

variable (F) in
/-- Over any field `F`, `endCentralizerLeftCenter F` contains a non-bijective endomorphism. -/
theorem exists_mem_endCentralizerLeftCenter_not_bijective :
    ∃ f ∈ endCentralizerLeftCenter F, ¬ Function.Bijective f :=
  ⟨vEnd (-1) 0 0, vEnd_neg_one_mem_endCentralizerLeftCenter F, not_bijective_vEnd_neg_one F⟩

/-- Every endomorphism `zEnd lam μ` is unconditionally bijective for all `lam, μ : F`. -/
theorem bijective_zEnd (lam μ : F) : Function.Bijective (zEnd lam μ) :=
  Function.bijective_iff_has_inverse.mpr ⟨zEnd (-lam) (-μ),
    fun _ ↦ Lei3.ext rfl rfl (by simp; ring), fun _ ↦ Lei3.ext rfl rfl (by simp; ring)⟩

/-- Every endomorphism of `Lei3 F` centralizing `Lei3 F / [Lei3 F, Lei3 F]` is bijective. -/
theorem bijective_of_mem_endCentralizerDerived {f : LeibnizHom F (Lei3 F) (Lei3 F)}
    (hf : ∀ x : Lei3 F, f x - x ∈ LeftLeibnizAlgebra.bracketSubmodule F (Lei3 F) ⊤ ⊤) :
    Function.Bijective f := by
  obtain ⟨ha₁₁, ha₁₂⟩ := mem_derived_iff_c₁_c₂.mp (hf a₁)
  obtain ⟨ha₂₁, ha₂₂⟩ := mem_derived_iff_c₁_c₂.mp (hf a₂)
  have hc₁₁ : (f a₁).c₁ = 1 := sub_eq_zero.mp (by simpa using ha₁₁)
  have hc₁₂ : (f a₁).c₂ = 0 := by simpa using ha₁₂
  have hc₂₁ : (f a₂).c₁ = 0 := by simpa using ha₂₁
  have hc₂₂ : (f a₂).c₂ = 1 := sub_eq_zero.mp (by simpa using ha₂₂)
  have h3 : f a₃ = a₃ := by rw [← lie_a₁_a₁, f.map_lie]; ext <;> simp [hc₁₁, hc₁₂]
  have hf_eq : f = zEnd (f a₁).c₃ (f a₂).c₃ := leibnizHom_ext_basis
    (by ext <;> simp [hc₁₁, hc₁₂]) (by ext <;> simp [hc₂₁, hc₂₂]) (by rw [h3]; ext <;> simp)
  exact hf_eq ▸ bijective_zEnd _ _

private theorem xiAutHom_val_eq_autMatrix (e : LeftLeibnizAlgebra.Aut F (Lei3 F)) :
    (e a₁).c₁ ≠ 0 ∧ (e a₁).c₁ + (e a₁).c₂ ≠ 0 ∧ (xiAutHom F e : Matrix (Fin 3) (Fin 3) F) =
      autMatrix (e a₁).c₁ (e a₁).c₂ (e a₁).c₃ (e a₂).c₃ := by
  have he₃ : e a₃ = ⁅e a₁, e a₁⁆ := by rw [← e.map_lie, lie_a₁_a₁]
  have he₃' : e a₃ = ⁅e a₁, e a₂⁆ := by rw [← e.map_lie, lie_a₁_a₂]
  have ha₂_c₁ : (e a₂).c₁ = 0 := by
    have hz : ⁅(a₂ : Lei3 F), e.symm a₁⁆ = (0 : Lei3 F) := by ext <;> simp
    have h0 : ⁅e a₂, a₁⁆ = (0 : Lei3 F) := by
      rw [← e.apply_symm_apply a₁, ← e.map_lie, hz, map_zero]
    simpa using congrArg c₃ h0
  have ha₃_c₁ : (e a₃).c₁ = 0 := by rw [he₃]; simp
  have ha₃_c₂ : (e a₃).c₂ = 0 := by rw [he₃]; simp
  have ha₃_c₃ : (e a₃).c₃ = (e a₁).c₁ ^ 2 + (e a₁).c₁ * (e a₁).c₂ := by rw [he₃]; simp; ring
  have hc₃_ne : (e a₃).c₃ ≠ 0 := fun h ↦ one_ne_zero (a₃_c₃ (F := F) ▸ congrArg c₃ (e.injective
    ((show e a₃ = 0 by ext <;> simp [ha₃_c₁, ha₃_c₂, h]).trans (map_zero e).symm)))
  have hprod_ne : (e a₁).c₁ * ((e a₁).c₁ + (e a₁).c₂) ≠ 0 := by
    rwa [show (e a₁).c₁ * ((e a₁).c₁ + (e a₁).c₂) = (e a₁).c₁ ^ 2 + (e a₁).c₁ * (e a₁).c₂ by ring,
      ← ha₃_c₃]
  have h₁ : (e a₁).c₁ ≠ 0 := left_ne_zero_of_mul hprod_ne
  have ha₂_c₂ : (e a₂).c₂ = (e a₁).c₁ + (e a₁).c₂ := mul_left_cancel₀ h₁ <| by
    calc (e a₁).c₁ * (e a₂).c₂ = ⁅e a₁, e a₂⁆.c₃ := by rw [lie_c₃, ha₂_c₁, zero_add]
      _ = (e a₃).c₃ := (congrArg c₃ he₃').symm
      _ = (e a₁).c₁ * ((e a₁).c₁ + (e a₁).c₂) := by rw [ha₃_c₃]; ring
  rw [coe_xiAutHom_eq_of, autMatrix_def]
  exact ⟨h₁, right_ne_zero_of_mul hprod_ne,
    matrix3_ext rfl ha₂_c₁ ha₃_c₁ rfl ha₂_c₂ ha₃_c₂ rfl rfl ha₃_c₃⟩

variable (F)

/-- The image of `xiAutHom F` in `GL₃(F)` is precisely `matrixSubgroupG F`. -/
theorem xiAutHom_range : (xiAutHom F).range = matrixSubgroupG F := by
  ext g; simp only [MonoidHom.mem_range, mem_matrixSubgroupG]
  refine ⟨fun ⟨e, he⟩ ↦ he ▸ let ⟨h₁, h₁₂, hmat⟩ := xiAutHom_val_eq_autMatrix e
    ⟨(e a₁).c₁, (e a₁).c₂, (e a₁).c₃, (e a₂).c₃, h₁, h₁₂, hmat⟩, ?_⟩
  rintro ⟨α₁, α₂, α₃, β₃, h₁, h₁₂, hg⟩
  have hq : 1 + α₂ * α₁⁻¹ ≠ 0 := by
    rw [show 1 + α₂ * α₁⁻¹ = (α₁ + α₂) * α₁⁻¹ by field_simp]; exact mul_ne_zero h₁₂ (inv_ne_zero h₁)
  let v := LeibnizEquiv.ofBijective (vEnd (α₂ * α₁⁻¹) (α₃ * α₁⁻¹) (β₃ * α₁⁻¹))
    ((bijective_vEnd_iff _ _ _).mpr hq)
  refine ⟨v * dAut (Units.mk0 α₁ h₁), Units.ext ?_⟩
  have hv : xiAutHom F v = sMatrixGL (α₂ * α₁⁻¹) (α₃ * α₁⁻¹) (β₃ * α₁⁻¹) hq :=
    Units.ext <| by rw [coe_xiAutHom]; exact xiHom_vEnd _ _ _
  rw [map_mul, Matrix.GeneralLinearGroup.coe_mul, hv, xiAutHom_dAut, val_sMatrixGL,
    val_dMatrixGL, sMatrix_def, dMatrix_def, Units.val_mk0, autMatrix_mul, hg]
  congr 1 <;> field_simp <;> ring

/-- Canonical group isomorphism `Aut_{[,]}(Lei3 F) ≃* matrixSubgroupG F` induced by `xiAutHom F`. -/
noncomputable def autMulEquivMatrixG : LeftLeibnizAlgebra.Aut F (Lei3 F) ≃* matrixSubgroupG F :=
  (MonoidHom.ofInjective (xiAutHom_injective F)).trans (MulEquiv.subgroupCongr (xiAutHom_range F))

@[simp] theorem coe_autMulEquivMatrixG_apply (e : LeftLeibnizAlgebra.Aut F (Lei3 F)) :
    (autMulEquivMatrixG F e : Matrix.GeneralLinearGroup (Fin 3) F) = xiAutHom F e := rfl

end EndomorphismsAndXi

end Lei3

end Papers.arxiv_2305_00592
