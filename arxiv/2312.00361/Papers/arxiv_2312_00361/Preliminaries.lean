module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali, Fahed Zulfeqarr, Akhil Prakash, and
   Prabhat Kumar, "Matrix representations of linear transformations on bicomplex space",
   arXiv:2312.00361 (v1), https://arxiv.org/abs/2312.00361v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Preliminaries and Notations on Bicomplex Space

This module formalizes the algebraic foundations of the bicomplex algebra $\mathbb{C}_2$, its
complementary idempotents $e_1, e_2$, the idempotent representation of bicomplex scalars, vectors,
and matrices, and the Cartesian idempotent product $\times_e$ from `arXiv:2312.00361v1`.

## Main declarations

- `Bicomplex`: the commutative algebra $\mathbb{C}_2 = \mathbb{C}[i_2] / (i_2^2 + 1)$, realized as
  `QuadraticAlgebra ℂ (-1 : ℂ) (0 : ℂ)`.
- `Bicomplex.i₁`, `Bicomplex.i₂`: the commuting imaginary units satisfying $i_1^2 = i_2^2 = -1$ and
  $(i_1 i_2)^2 = 1$.
- `Bicomplex.complexBasis`, `Bicomplex.finrank_complex`, `Bicomplex.realBasis`,
  `Bicomplex.finrank_real`: the $\mathbb{C}$-basis $\{1, i_2\}$ ($\dim_{\mathbb{C}} \mathbb{C}_2 =
  2$) and the $\mathbb{R}$-basis $\{1, i_1, i_2, i_1 i_2\}$ ($\dim_{\mathbb{R}} \mathbb{C}_2 = 4$).
- `Bicomplex.e₁`, `Bicomplex.e₂`, `Bicomplex.idemMinus`, `Bicomplex.idemPlus`,
  `Bicomplex.idemAlgEquiv`, `Bicomplex.idemBasis`: the complementary orthogonal idempotents
  $e_1 = (1 + i_1 i_2)/2$ and $e_2 = (1 - i_1 i_2)/2$, the idempotent components
  $\xi^- = z_1 - i_1 z_2$ and $\xi^+ = z_1 + i_1 z_2$, the $\mathbb{C}$-algebra splitting
  $\mathbb{C}_2 \simeq_{\mathbb{C}} \mathbb{C} \times \mathbb{C}$, and the $\mathbb{C}$-basis
  $\{e_1, e_2\}$.
- `Bicomplex.isIdempotentElem_iff`, `Bicomplex.idempotents_eq_four_set`,
  `Bicomplex.ncard_idempotents`: exact classification of the four idempotents
  $\{0, 1, e_1, e_2\}$ in $\mathbb{C}_2$.
- `Bicomplex.isUnit_iff_idem`, `Bicomplex.mem_nonZeroDivisors_iff_idem`,
  `Bicomplex.isUnit_iff_mem_nonZeroDivisors`, `Bicomplex.unitOfIdem`: characterization of units and
  non-zero-divisors in $\mathbb{C}_2$ via nonzero idempotent components.
- `Bicomplex.embedVec`, `Bicomplex.vecMinus`, `Bicomplex.vecPlus`, `Bicomplex.vecAlgEquivProd`,
  `Bicomplex.idemProdVec`, `Bicomplex.idemProdSubmodule`, `Bicomplex.idemProdSubmoduleEquiv`:
  idempotent representation and Cartesian idempotent product $S_1 \times_e S_2$ on
  $\mathbb{C}_2^n$.
- `Bicomplex.embedMat`, `Bicomplex.matMinus`, `Bicomplex.matPlus`,
  `Bicomplex.matLinearEquivProd`, `Bicomplex.matAlgEquivProd`, `Bicomplex.idemProdMat`,
  `Bicomplex.idemProdComplexMat`: idempotent representation and Cartesian idempotent product
  $H_1 \times_e H_2$ on $m \times n$ bicomplex matrices.

## Source correspondence

Corresponds to Section 1 ("Preliminaries and Notations", lines 101–187) of
`main.tex` (`arXiv:2312.00361v1`):

- Bicomplex numbers, imaginary units, and real/complex representations (`main.tex` lines 104–117):
  `Bicomplex`, `Bicomplex.i₁`, `Bicomplex.i₂`, `Bicomplex.i₁_mul_i₂_comm`, `Bicomplex.i₁_sq`,
  `Bicomplex.i₂_sq`, `Bicomplex.i₁_mul_i₂_sq`, `Bicomplex.eq_algebraMap_add_i₂_mul`,
  `Bicomplex.algebraMap_add_i₂_mul_eq_iff`, `Bicomplex.complexBasis`, `Bicomplex.finrank_complex`,
  `Bicomplex.eq_real_four`, `Bicomplex.real_four_eq_iff`, `Bicomplex.realBasis`,
  `Bicomplex.finrank_real`.
- Zero divisors, non-field property, complementary idempotents, and the four idempotents of
  $\mathbb{C}_2$ (`main.tex` lines 114–117): `Bicomplex.e₁`, `Bicomplex.e₂`, `Bicomplex.e₁_eq`,
  `Bicomplex.e₂_eq`, `Bicomplex.isIdempotentElem_e₁`, `Bicomplex.isIdempotentElem_e₂`,
  `Bicomplex.e₁_add_e₂`, `Bicomplex.e₁_mul_e₂`, `Bicomplex.e₂_mul_e₁`,
  `Bicomplex.exists_zero_divisors`, `Bicomplex.not_isDomain`, `Bicomplex.not_isField`,
  `Bicomplex.isIdempotentElem_iff`, `Bicomplex.idempotents_eq_four_set`,
  `Bicomplex.ncard_idempotents`.
- Idempotent representation, product formula, and units (`main.tex` lines 119–130):
  `Bicomplex.idemMinus`, `Bicomplex.idemPlus`, `Bicomplex.idemMinusAlgHom`,
  `Bicomplex.idemPlusAlgHom`, `Bicomplex.idemAlgEquiv`,
  `Bicomplex.eq_idemMinus_smul_add_idemPlus_smul`, `Bicomplex.smul_e₁_add_smul_e₂_eq_iff`,
  `Bicomplex.idemBasis`, `Bicomplex.mul_eq_idem`, `Bicomplex.isUnit_iff_idem`,
  `Bicomplex.mem_nonZeroDivisors_iff_idem`, `Bicomplex.isUnit_iff_mem_nonZeroDivisors`,
  `Bicomplex.unitOfIdem`.
- Cartesian bicomplex space $\mathbb{C}_2^n$ (`main.tex` lines 132–170): `Bicomplex.embedVec`,
  `Bicomplex.vecMinus`, `Bicomplex.vecPlus`, `Bicomplex.vec_eq_e₁_smul_add_e₂_smul`,
  `Bicomplex.vecAlgEquivProd`, `Bicomplex.vec_eq_iff_idem`, `Bicomplex.finrank_complex_vec`,
  `Bicomplex.finrank_complex_vec_eq_two_mul`, `Bicomplex.e₁_smul_vec`,
  `Bicomplex.e₁_smul_vec_apply`, `Bicomplex.vec_mul_const_e₁`, `Bicomplex.e₂_smul_vec`,
  `Bicomplex.e₂_smul_vec_apply`, `Bicomplex.vec_mul_const_e₂`,
  `Bicomplex.bicomplex_smul_vec_apply`, `Bicomplex.bicomplex_vec_mul_apply`.
- Cartesian idempotent product (`main.tex` lines 171–187, `\label{idem.def}`,
  `\label{idemmatrix.def}`): `Bicomplex.idemProdVec`, `Bicomplex.mem_idemProdVec_iff`,
  `Bicomplex.idemProdVec_univ`, `Bicomplex.idemProdSubmodule`,
  `Bicomplex.idemProdSubmoduleEquiv`, `Bicomplex.embedMat`, `Bicomplex.matMinus`,
  `Bicomplex.matPlus`, `Bicomplex.matLinearEquivProd`, `Bicomplex.matAlgEquivProd`,
  `Bicomplex.idemProdMat`, `Bicomplex.idemProdComplexMat`, `Bicomplex.idemProdMat_image_embedMat`,
  `Bicomplex.idemProdComplexMat_univ`, `Bicomplex.idemProdMat_univ`. (The linear-map idempotent
  product previewed at lines 182–187 is given concrete meaning in Section 3.)
-/

@[expose] public section

namespace Papers.arxiv_2312_00361

/-- The commutative algebra $\mathbb{C}_2$ of bicomplex numbers, realized as the quadratic algebra
`QuadraticAlgebra ℂ (-1 : ℂ) (0 : ℂ)` over $\mathbb{C}$ whose canonical generator satisfies
$\omega^2 = -1$. -/
abbrev Bicomplex : Type :=
  QuadraticAlgebra ℂ (-1 : ℂ) (0 : ℂ)

namespace Bicomplex

open scoped QuadraticAlgebra

/-! ### 1. Bicomplex algebra, imaginary units, and real/complex bases -/

/-- The first imaginary unit $i_1 \in \mathbb{C}_2$, given by embedding the complex imaginary unit
$i \in \mathbb{C}$ into $\mathbb{C}_2$. -/
noncomputable def i₁ : Bicomplex :=
  algebraMap ℂ Bicomplex Complex.I

/-- The second imaginary unit $i_2 \in \mathbb{C}_2$, given by the canonical quadratic generator
$\omega = \langle 0, 1 \rangle$. -/
def i₂ : Bicomplex :=
  QuadraticAlgebra.omega

lemma i₁_def : i₁ = algebraMap ℂ Bicomplex Complex.I := rfl
lemma i₂_def : (i₂ : Bicomplex) = QuadraticAlgebra.omega := rfl

@[simp] lemma re_i₁ : i₁.re = Complex.I := rfl
@[simp] lemma im_i₁ : i₁.im = 0 := rfl
@[simp] lemma re_i₂ : i₂.re = 0 := rfl
@[simp] lemma im_i₂ : i₂.im = 1 := rfl

/-- The two imaginary units $i_1$ and $i_2$ commute in $\mathbb{C}_2$. -/
theorem i₁_mul_i₂_comm : i₁ * i₂ = i₂ * i₁ :=
  mul_comm i₁ i₂

/-- Multiplication identity $i_1 \cdot i_1 = -1$ in $\mathbb{C}_2$. -/
@[simp]
theorem i₁_mul_i₁ : i₁ * i₁ = -1 := by
  ext <;> simp

/-- Square identity $i_1^2 = -1$ in $\mathbb{C}_2$. -/
@[simp]
theorem i₁_sq : i₁ ^ 2 = -1 := by
  rw [sq, i₁_mul_i₁]

/-- Multiplication identity $i_2 \cdot i_2 = -1$ in $\mathbb{C}_2$. -/
@[simp]
theorem i₂_mul_i₂ : i₂ * i₂ = -1 := by
  ext <;> simp

/-- Square identity $i_2^2 = -1$ in $\mathbb{C}_2$. -/
@[simp]
theorem i₂_sq : i₂ ^ 2 = -1 := by
  rw [sq, i₂_mul_i₂]

/-- Multiplication identity $(i_1 i_2)(i_1 i_2) = 1$ in $\mathbb{C}_2$. -/
@[simp]
theorem i₁_mul_i₂_mul_self : (i₁ * i₂) * (i₁ * i₂) = 1 := by
  ext <;> simp

/-- Square identity $(i_1 i_2)^2 = 1$ in $\mathbb{C}_2$. -/
theorem i₁_mul_i₂_sq : (i₁ * i₂) ^ 2 = 1 := by
  rw [sq, i₁_mul_i₂_mul_self]

/-- Every bicomplex number $\xi \in \mathbb{C}_2$ decomposes as $z_1 + i_2 z_2$ with
$z_1 = \xi.\mathrm{re}$ and $z_2 = \xi.\mathrm{im}$ in $\mathbb{C}$. -/
theorem eq_algebraMap_add_i₂_mul (ξ : Bicomplex) :
    ξ = algebraMap ℂ Bicomplex ξ.re + i₂ * algebraMap ℂ Bicomplex ξ.im := by
  ext <;> simp

/-- Uniqueness of the complex representation $z_1 + i_2 z_2$ in $\mathbb{C}_2$. -/
@[simp]
theorem algebraMap_add_i₂_mul_eq_iff {z₁ z₂ w₁ w₂ : ℂ} :
    algebraMap ℂ Bicomplex z₁ + i₂ * algebraMap ℂ Bicomplex z₂ =
      algebraMap ℂ Bicomplex w₁ + i₂ * algebraMap ℂ Bicomplex w₂ ↔
      z₁ = w₁ ∧ z₂ = w₂ := by
  constructor
  · intro h
    rw [QuadraticAlgebra.ext_iff] at h
    simpa using h
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The standard $\mathbb{C}$-basis $(1, i_2)$ of $\mathbb{C}_2$. -/
noncomputable def complexBasis : Module.Basis (Fin 2) ℂ Bicomplex :=
  QuadraticAlgebra.basis (-1 : ℂ) (0 : ℂ)

lemma complexBasis_def : complexBasis = QuadraticAlgebra.basis (-1 : ℂ) (0 : ℂ) := rfl

@[simp] lemma complexBasis_zero : complexBasis 0 = 1 := by simp [complexBasis_def]
@[simp] lemma complexBasis_one : complexBasis 1 = i₂ := by simp [complexBasis_def, i₂_def]
@[simp] lemma complexBasis_repr_apply (ξ : Bicomplex) : complexBasis.repr ξ = ![ξ.re, ξ.im] := rfl

/-- The underlying tuple of `Bicomplex.complexBasis` is `![1, i₂]`. -/
theorem coe_complexBasis : (complexBasis : Fin 2 → Bicomplex) = ![1, i₂] :=
  funext fun k ↦ by fin_cases k <;> simp

/-- The dimension of $\mathbb{C}_2$ as a $\mathbb{C}$-vector space is $2$. -/
theorem finrank_complex : Module.finrank ℂ Bicomplex = 2 :=
  QuadraticAlgebra.finrank_eq_two (-1 : ℂ) (0 : ℂ)

@[simp] lemma algebraMap_real_re (r : ℝ) : (algebraMap ℝ Bicomplex r).re = (r : ℂ) := rfl
@[simp] lemma algebraMap_real_im (r : ℝ) : (algebraMap ℝ Bicomplex r).im = 0 := rfl

/-- Four-component real representation $\xi = u_1 + i_1 u_2 + i_2 u_3 + i_1 i_2 u_4$ of a
bicomplex number $\xi \in \mathbb{C}_2$ with $u_1, u_2, u_3, u_4 \in \mathbb{R}$. -/
theorem eq_real_four (ξ : Bicomplex) :
    ξ = algebraMap ℝ Bicomplex ξ.re.re + i₁ * algebraMap ℝ Bicomplex ξ.re.im +
      i₂ * algebraMap ℝ Bicomplex ξ.im.re + i₁ * i₂ * algebraMap ℝ Bicomplex ξ.im.im := by
  refine QuadraticAlgebra.ext ?_ ?_ <;> refine Complex.ext ?_ ?_ <;> simp

/-- Uniqueness of the four-component real representation $u_1 + i_1 u_2 + i_2 u_3 + i_1 i_2 u_4$
in $\mathbb{C}_2$. -/
@[simp]
theorem real_four_eq_iff {u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : ℝ} :
    algebraMap ℝ Bicomplex u₁ + i₁ * algebraMap ℝ Bicomplex u₂ +
        i₂ * algebraMap ℝ Bicomplex u₃ + i₁ * i₂ * algebraMap ℝ Bicomplex u₄ =
      algebraMap ℝ Bicomplex v₁ + i₁ * algebraMap ℝ Bicomplex v₂ +
        i₂ * algebraMap ℝ Bicomplex v₃ + i₁ * i₂ * algebraMap ℝ Bicomplex v₄ ↔
      u₁ = v₁ ∧ u₂ = v₂ ∧ u₃ = v₃ ∧ u₄ = v₄ := by
  constructor
  · intro h
    have hre : (u₁ : ℂ) + Complex.I * u₂ = v₁ + Complex.I * v₂ := by
      simpa using congr_arg QuadraticAlgebra.re h
    have him : (u₃ : ℂ) + Complex.I * u₄ = v₃ + Complex.I * v₄ := by
      simpa using congr_arg QuadraticAlgebra.im h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congr_arg Complex.re hre
    · simpa using congr_arg Complex.im hre
    · simpa using congr_arg Complex.re him
    · simpa using congr_arg Complex.im him
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Coordinate $\mathbb{R}$-linear equivalence between $\mathbb{C}_2$ and $\mathbb{R}^4$. -/
def realLinearEquivTuple : Bicomplex ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun ξ := ![ξ.re.re, ξ.re.im, ξ.im.re, ξ.im.im]
  invFun u := ⟨⟨u 0, u 1⟩, ⟨u 2, u 3⟩⟩
  left_inv _ := QuadraticAlgebra.ext (Complex.ext rfl rfl) (Complex.ext rfl rfl)
  right_inv u := funext fun k ↦ by fin_cases k <;> rfl
  map_add' _ _ := funext fun k ↦ by fin_cases k <;> rfl
  map_smul' _ _ := funext fun k ↦ by fin_cases k <;> simp

lemma realLinearEquivTuple_def (ξ : Bicomplex) :
    realLinearEquivTuple ξ = ![ξ.re.re, ξ.re.im, ξ.im.re, ξ.im.im] := rfl

@[simp]
lemma realLinearEquivTuple_apply (ξ : Bicomplex) :
    realLinearEquivTuple ξ = ![ξ.re.re, ξ.re.im, ξ.im.re, ξ.im.im] := rfl

@[simp]
lemma realLinearEquivTuple_symm_apply (u : Fin 4 → ℝ) :
    realLinearEquivTuple.symm u = ⟨⟨u 0, u 1⟩, ⟨u 2, u 3⟩⟩ := rfl

/-- The canonical four-element $\mathbb{R}$-basis $(1, i_1, i_2, i_1 i_2)$ of $\mathbb{C}_2$. -/
noncomputable def realBasis : Module.Basis (Fin 4) ℝ Bicomplex :=
  Module.Basis.ofEquivFun realLinearEquivTuple

lemma realBasis_def : realBasis = Module.Basis.ofEquivFun realLinearEquivTuple := rfl

@[simp]
lemma realBasis_repr_apply (ξ : Bicomplex) :
    realBasis.repr ξ = ![ξ.re.re, ξ.re.im, ξ.im.re, ξ.im.im] := rfl

@[simp]
lemma realBasis_zero : realBasis 0 = 1 := by
  refine QuadraticAlgebra.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realBasis_def]

@[simp]
lemma realBasis_one : realBasis 1 = i₁ := by
  refine QuadraticAlgebra.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realBasis_def]

@[simp]
lemma realBasis_two : realBasis 2 = i₂ := by
  refine QuadraticAlgebra.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realBasis_def]

@[simp]
lemma realBasis_three : realBasis 3 = i₁ * i₂ := by
  refine QuadraticAlgebra.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realBasis_def]

/-- The underlying tuple of `Bicomplex.realBasis` is `![1, i₁, i₂, i₁ * i₂]`. -/
theorem coe_realBasis : (realBasis : Fin 4 → Bicomplex) = ![1, i₁, i₂, i₁ * i₂] :=
  funext fun k ↦ by fin_cases k <;> simp

/-- Finite-module instance for $\mathbb{C}_2$ over $\mathbb{R}$. -/
instance instModuleFiniteReal : Module.Finite ℝ Bicomplex :=
  Module.Finite.of_basis realBasis

/-- Free-module instance for $\mathbb{C}_2$ over $\mathbb{R}$. -/
instance instModuleFreeReal : Module.Free ℝ Bicomplex :=
  Module.Free.of_basis realBasis

/-- The dimension of $\mathbb{C}_2$ as an $\mathbb{R}$-vector space is $4$. -/
theorem finrank_real : Module.finrank ℝ Bicomplex = 4 := by
  rw [Module.finrank_eq_card_basis realBasis, Fintype.card_fin]

/-! ### 2. Complementary idempotents, zero divisors, and idempotent representation -/

/-- The first nontrivial idempotent $e_1 = (1 + i_1 i_2) / 2 \in \mathbb{C}_2$. -/
noncomputable def e₁ : Bicomplex :=
  ⟨(1 / 2 : ℂ), Complex.I / 2⟩

/-- The second nontrivial idempotent $e_2 = (1 - i_1 i_2) / 2 \in \mathbb{C}_2$. -/
noncomputable def e₂ : Bicomplex :=
  ⟨(1 / 2 : ℂ), -Complex.I / 2⟩

lemma e₁_def : (e₁ : Bicomplex) = ⟨(1 / 2 : ℂ), Complex.I / 2⟩ := rfl
lemma e₂_def : (e₂ : Bicomplex) = ⟨(1 / 2 : ℂ), -Complex.I / 2⟩ := rfl

@[simp] lemma re_e₁ : e₁.re = 1 / 2 := rfl
@[simp] lemma im_e₁ : e₁.im = Complex.I / 2 := rfl
@[simp] lemma re_e₂ : e₂.re = 1 / 2 := rfl
@[simp] lemma im_e₂ : e₂.im = -Complex.I / 2 := rfl

/-- Expression of $e_1$ as $(1 + i_1 i_2) / 2$. -/
theorem e₁_eq : e₁ = (2⁻¹ : ℂ) • (1 + i₁ * i₂) := by
  ext <;> simp [div_eq_inv_mul]

/-- Expression of $e_2$ as $(1 - i_1 i_2) / 2$. -/
theorem e₂_eq : e₂ = (2⁻¹ : ℂ) • (1 - i₁ * i₂) := by
  ext <;> simp [div_eq_inv_mul]

/-- Multiplication identity $e_1 e_1 = e_1$ in $\mathbb{C}_2$. -/
@[simp]
theorem e₁_mul_e₁ : e₁ * e₁ = e₁ := by
  ext
  · simp only [QuadraticAlgebra.re_mul, re_e₁, im_e₁]
    linear_combination -(1 / 4 : ℂ) * Complex.I_sq
  · simp only [QuadraticAlgebra.im_mul, re_e₁, im_e₁]
    ring

/-- The element $e_1 \in \mathbb{C}_2$ is idempotent. -/
@[simp]
theorem isIdempotentElem_e₁ : IsIdempotentElem e₁ :=
  e₁_mul_e₁

/-- Square identity $e_1^2 = e_1$ in $\mathbb{C}_2$. -/
@[simp]
theorem e₁_sq : e₁ ^ 2 = e₁ := by
  rw [sq, e₁_mul_e₁]

/-- Multiplication identity $e_2 e_2 = e_2$ in $\mathbb{C}_2$. -/
@[simp]
theorem e₂_mul_e₂ : e₂ * e₂ = e₂ := by
  ext
  · simp only [QuadraticAlgebra.re_mul, re_e₂, im_e₂]
    linear_combination -(1 / 4 : ℂ) * Complex.I_sq
  · simp only [QuadraticAlgebra.im_mul, re_e₂, im_e₂]
    ring

/-- The element $e_2 \in \mathbb{C}_2$ is idempotent. -/
@[simp]
theorem isIdempotentElem_e₂ : IsIdempotentElem e₂ :=
  e₂_mul_e₂

/-- Square identity $e_2^2 = e_2$ in $\mathbb{C}_2$. -/
@[simp]
theorem e₂_sq : e₂ ^ 2 = e₂ := by
  rw [sq, e₂_mul_e₂]

/-- The complementary idempotents sum to unity: $e_1 + e_2 = 1$. -/
@[simp]
theorem e₁_add_e₂ : e₁ + e₂ = 1 := by
  ext <;> simp <;> ring

/-- Orthogonality of the complementary idempotents: $e_1 e_2 = 0$. -/
@[simp]
theorem e₁_mul_e₂ : e₁ * e₂ = 0 := by
  ext
  · simp only [QuadraticAlgebra.re_mul, re_e₁, re_e₂, im_e₁, im_e₂, QuadraticAlgebra.re_zero]
    linear_combination (1 / 4 : ℂ) * Complex.I_sq
  · simp only [QuadraticAlgebra.im_mul, re_e₁, re_e₂, im_e₁, im_e₂, QuadraticAlgebra.im_zero]
    ring

/-- Orthogonality of the complementary idempotents: $e_2 e_1 = 0$. -/
@[simp]
theorem e₂_mul_e₁ : e₂ * e₁ = 0 := by
  rw [mul_comm, e₁_mul_e₂]

@[simp]
theorem e₁_ne_zero : e₁ ≠ 0 := by
  intro h
  have hre : (1 / 2 : ℂ) = 0 := congr_arg QuadraticAlgebra.re h
  norm_num at hre

@[simp]
theorem e₂_ne_zero : e₂ ≠ 0 := by
  intro h
  have hre : (1 / 2 : ℂ) = 0 := congr_arg QuadraticAlgebra.re h
  norm_num at hre

@[simp]
theorem e₁_ne_one : e₁ ≠ 1 := by
  intro h
  have hre : (1 / 2 : ℂ) = 1 := congr_arg QuadraticAlgebra.re h
  norm_num at hre

@[simp]
theorem e₂_ne_one : e₂ ≠ 1 := by
  intro h
  have hre : (1 / 2 : ℂ) = 1 := congr_arg QuadraticAlgebra.re h
  norm_num at hre

@[simp]
theorem e₁_ne_e₂ : e₁ ≠ e₂ := by
  intro h
  have him : Complex.I / 2 = -Complex.I / 2 := congr_arg QuadraticAlgebra.im h
  have hI : Complex.I = 0 := by linear_combination him
  exact Complex.I_ne_zero hI

/-- The bicomplex algebra $\mathbb{C}_2$ contains nonzero zero-divisors, witnessed by $e_1$ and
$e_2$. -/
theorem exists_zero_divisors : ∃ x y : Bicomplex, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0 :=
  ⟨e₁, e₂, e₁_ne_zero, e₂_ne_zero, e₁_mul_e₂⟩

/-- The bicomplex algebra $\mathbb{C}_2$ is not an integral domain. -/
theorem not_isDomain : ¬ IsDomain Bicomplex := by
  intro hDom
  exact e₁_ne_zero ((mul_eq_zero.mp e₁_mul_e₂).resolve_right e₂_ne_zero)

/-- The bicomplex algebra $\mathbb{C}_2$ is not a field. -/
theorem not_isField : ¬ IsField Bicomplex := by
  intro hField
  let _ : Field Bicomplex := hField.toField
  exact not_isDomain inferInstance

/-- The first idempotent component $\xi^- = z_1 - i z_2 \in \mathbb{C}$ of a bicomplex number
$\xi = z_1 + i_2 z_2 \in \mathbb{C}_2$. -/
noncomputable def idemMinus (ξ : Bicomplex) : ℂ :=
  ξ.re - Complex.I * ξ.im

/-- The second idempotent component $\xi^+ = z_1 + i z_2 \in \mathbb{C}$ of a bicomplex number
$\xi = z_1 + i_2 z_2 \in \mathbb{C}_2$. -/
noncomputable def idemPlus (ξ : Bicomplex) : ℂ :=
  ξ.re + Complex.I * ξ.im

lemma idemMinus_def (ξ : Bicomplex) : ξ.idemMinus = ξ.re - Complex.I * ξ.im := rfl
lemma idemPlus_def (ξ : Bicomplex) : ξ.idemPlus = ξ.re + Complex.I * ξ.im := rfl

@[simp] lemma idemMinus_mk (z₁ z₂ : ℂ) : idemMinus ⟨z₁, z₂⟩ = z₁ - Complex.I * z₂ := rfl
@[simp] lemma idemPlus_mk (z₁ z₂ : ℂ) : idemPlus ⟨z₁, z₂⟩ = z₁ + Complex.I * z₂ := rfl
@[simp] lemma idemMinus_zero : (0 : Bicomplex).idemMinus = 0 := by simp [idemMinus_def]
@[simp] lemma idemPlus_zero : (0 : Bicomplex).idemPlus = 0 := by simp [idemPlus_def]
@[simp] lemma idemMinus_one : (1 : Bicomplex).idemMinus = 1 := by simp [idemMinus_def]
@[simp] lemma idemPlus_one : (1 : Bicomplex).idemPlus = 1 := by simp [idemPlus_def]

@[simp]
lemma idemMinus_add (ξ η : Bicomplex) : (ξ + η).idemMinus = ξ.idemMinus + η.idemMinus := by
  simp only [idemMinus_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  ring

@[simp]
lemma idemPlus_add (ξ η : Bicomplex) : (ξ + η).idemPlus = ξ.idemPlus + η.idemPlus := by
  simp only [idemPlus_def, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  ring

@[simp]
lemma idemMinus_neg (ξ : Bicomplex) : (-ξ).idemMinus = -ξ.idemMinus := by
  simp only [idemMinus_def, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
  ring

@[simp]
lemma idemPlus_neg (ξ : Bicomplex) : (-ξ).idemPlus = -ξ.idemPlus := by
  simp only [idemPlus_def, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]
  ring

@[simp]
lemma idemMinus_sub (ξ η : Bicomplex) : (ξ - η).idemMinus = ξ.idemMinus - η.idemMinus := by
  simp only [idemMinus_def, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  ring

@[simp]
lemma idemPlus_sub (ξ η : Bicomplex) : (ξ - η).idemPlus = ξ.idemPlus - η.idemPlus := by
  simp only [idemPlus_def, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  ring

@[simp]
lemma idemMinus_mul (ξ η : Bicomplex) : (ξ * η).idemMinus = ξ.idemMinus * η.idemMinus := by
  simp only [idemMinus_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  linear_combination (-ξ.im * η.im) * Complex.I_sq

@[simp]
lemma idemPlus_mul (ξ η : Bicomplex) : (ξ * η).idemPlus = ξ.idemPlus * η.idemPlus := by
  simp only [idemPlus_def, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  linear_combination (-ξ.im * η.im) * Complex.I_sq

@[simp]
lemma idemMinus_pow (ξ : Bicomplex) (n : ℕ) : (ξ ^ n).idemMinus = ξ.idemMinus ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, idemMinus_mul, ih, pow_succ]

@[simp]
lemma idemPlus_pow (ξ : Bicomplex) (n : ℕ) : (ξ ^ n).idemPlus = ξ.idemPlus ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, idemPlus_mul, ih, pow_succ]

@[simp]
lemma idemMinus_algebraMap (z : ℂ) : (algebraMap ℂ Bicomplex z).idemMinus = z := by
  simp [idemMinus_def]

@[simp]
lemma idemPlus_algebraMap (z : ℂ) : (algebraMap ℂ Bicomplex z).idemPlus = z := by
  simp [idemPlus_def]

@[simp]
lemma idemMinus_smul (z : ℂ) (ξ : Bicomplex) : (z • ξ).idemMinus = z * ξ.idemMinus := by
  simp only [idemMinus_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]
  ring

@[simp]
lemma idemPlus_smul (z : ℂ) (ξ : Bicomplex) : (z • ξ).idemPlus = z * ξ.idemPlus := by
  simp only [idemPlus_def, QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul]
  ring

@[simp]
lemma idemMinus_e₁ : e₁.idemMinus = 1 := by
  simp only [idemMinus_def, re_e₁, im_e₁]
  linear_combination -(1 / 2 : ℂ) * Complex.I_sq

@[simp]
lemma idemMinus_e₂ : e₂.idemMinus = 0 := by
  simp only [idemMinus_def, re_e₂, im_e₂]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

@[simp]
lemma idemPlus_e₁ : e₁.idemPlus = 0 := by
  simp only [idemPlus_def, re_e₁, im_e₁]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

@[simp]
lemma idemPlus_e₂ : e₂.idemPlus = 1 := by
  simp only [idemPlus_def, re_e₂, im_e₂]
  linear_combination -(1 / 2 : ℂ) * Complex.I_sq

@[simp] lemma idemMinus_i₁ : i₁.idemMinus = Complex.I := by simp [idemMinus_def]
@[simp] lemma idemPlus_i₁ : i₁.idemPlus = Complex.I := by simp [idemPlus_def]
@[simp] lemma idemMinus_i₂ : i₂.idemMinus = -Complex.I := by simp [idemMinus_def]
@[simp] lemma idemPlus_i₂ : i₂.idemPlus = Complex.I := by simp [idemPlus_def]

/-- First idempotent component $\xi \mapsto \xi^-$ bundled as a $\mathbb{C}$-algebra
homomorphism $\mathbb{C}_2 \to \mathbb{C}$. -/
noncomputable def idemMinusAlgHom : Bicomplex →ₐ[ℂ] ℂ where
  toFun := idemMinus
  map_one' := idemMinus_one
  map_mul' := idemMinus_mul
  map_zero' := idemMinus_zero
  map_add' := idemMinus_add
  commutes' := idemMinus_algebraMap

/-- Second idempotent component $\xi \mapsto \xi^+$ bundled as a $\mathbb{C}$-algebra
homomorphism $\mathbb{C}_2 \to \mathbb{C}$. -/
noncomputable def idemPlusAlgHom : Bicomplex →ₐ[ℂ] ℂ where
  toFun := idemPlus
  map_one' := idemPlus_one
  map_mul' := idemPlus_mul
  map_zero' := idemPlus_zero
  map_add' := idemPlus_add
  commutes' := idemPlus_algebraMap

lemma idemMinusAlgHom_def (ξ : Bicomplex) : idemMinusAlgHom ξ = ξ.idemMinus := rfl
lemma idemPlusAlgHom_def (ξ : Bicomplex) : idemPlusAlgHom ξ = ξ.idemPlus := rfl

@[simp] lemma idemMinusAlgHom_apply (ξ : Bicomplex) : idemMinusAlgHom ξ = ξ.idemMinus := rfl
@[simp] lemma idemPlusAlgHom_apply (ξ : Bicomplex) : idemPlusAlgHom ξ = ξ.idemPlus := rfl

/-- Idempotent representation of a bicomplex number: every $\xi \in \mathbb{C}_2$ satisfies
$\xi = \xi^- e_1 + \xi^+ e_2$. -/
theorem eq_idemMinus_smul_add_idemPlus_smul (ξ : Bicomplex) :
    ξ = ξ.idemMinus • e₁ + ξ.idemPlus • e₂ := by
  ext
  · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, re_e₁, re_e₂, smul_eq_mul,
      idemMinus_def, idemPlus_def]
    ring
  · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, im_e₁, im_e₂, smul_eq_mul,
      idemMinus_def, idemPlus_def]
    linear_combination ξ.im * Complex.I_sq

/-- Two bicomplex numbers are equal if and only if both of their idempotent components coincide. -/
theorem eq_iff_idem (ξ η : Bicomplex) :
    ξ = η ↔ ξ.idemMinus = η.idemMinus ∧ ξ.idemPlus = η.idemPlus := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    rw [eq_idemMinus_smul_add_idemPlus_smul ξ, eq_idemMinus_smul_add_idemPlus_smul η, h₁, h₂]

/-- Extensionality of bicomplex numbers via their two idempotent components. -/
theorem ext_idem {ξ η : Bicomplex} (h₁ : ξ.idemMinus = η.idemMinus)
    (h₂ : ξ.idemPlus = η.idemPlus) : ξ = η :=
  (eq_iff_idem ξ η).mpr ⟨h₁, h₂⟩

/-- Uniqueness of complex linear combinations $z_1 e_1 + w_1 e_2$ in $\mathbb{C}_2$. -/
@[simp]
theorem smul_e₁_add_smul_e₂_eq_iff {z₁ z₂ w₁ w₂ : ℂ} :
    z₁ • e₁ + w₁ • e₂ = z₂ • e₁ + w₂ • e₂ ↔ z₁ = z₂ ∧ w₁ = w₂ := by
  rw [eq_iff_idem]
  simp

/-- Linear independence criterion $z_1 e_1 + z_2 e_2 = 0 \iff z_1 = 0 \wedge z_2 = 0$. -/
@[simp]
theorem smul_e₁_add_smul_e₂_eq_zero_iff {z₁ z₂ : ℂ} :
    z₁ • e₁ + z₂ • e₂ = 0 ↔ z₁ = 0 ∧ z₂ = 0 := by
  rw [eq_iff_idem]
  simp

/-- Peirce projection identity $e_1 \xi = \xi^- e_1$ in $\mathbb{C}_2$. -/
theorem e₁_mul_eq_idemMinus_smul (ξ : Bicomplex) : e₁ * ξ = ξ.idemMinus • e₁ := by
  apply ext_idem <;> simp

/-- Right Peirce projection identity $\xi e_1 = \xi^- e_1$ in $\mathbb{C}_2$. -/
theorem mul_e₁_eq_idemMinus_smul (ξ : Bicomplex) : ξ * e₁ = ξ.idemMinus • e₁ := by
  rw [mul_comm, e₁_mul_eq_idemMinus_smul]

/-- Peirce projection identity $e_2 \xi = \xi^+ e_2$ in $\mathbb{C}_2$. -/
theorem e₂_mul_eq_idemPlus_smul (ξ : Bicomplex) : e₂ * ξ = ξ.idemPlus • e₂ := by
  apply ext_idem <;> simp

/-- Right Peirce projection identity $\xi e_2 = \xi^+ e_2$ in $\mathbb{C}_2$. -/
theorem mul_e₂_eq_idemPlus_smul (ξ : Bicomplex) : ξ * e₂ = ξ.idemPlus • e₂ := by
  rw [mul_comm, e₂_mul_eq_idemPlus_smul]

/-- The $\mathbb{C}$-algebra isomorphism $\mathbb{C}_2 \simeq_{\mathbb{C}} \mathbb{C} \times
\mathbb{C}$ sending $\xi$ to $(\xi^-, \xi^+)$ with inverse $(z, w) \mapsto z e_1 + w e_2$. -/
noncomputable def idemAlgEquiv : Bicomplex ≃ₐ[ℂ] ℂ × ℂ where
  toFun ξ := (ξ.idemMinus, ξ.idemPlus)
  invFun p := p.1 • e₁ + p.2 • e₂
  left_inv ξ := (eq_idemMinus_smul_add_idemPlus_smul ξ).symm
  right_inv p := by ext <;> simp
  map_mul' ξ η := by ext <;> simp
  map_add' ξ η := by ext <;> simp
  commutes' z := by ext <;> simp

lemma idemAlgEquiv_def (ξ : Bicomplex) : idemAlgEquiv ξ = (ξ.idemMinus, ξ.idemPlus) := rfl

@[simp] lemma idemAlgEquiv_apply (ξ : Bicomplex) : idemAlgEquiv ξ = (ξ.idemMinus, ξ.idemPlus) := rfl

@[simp]
lemma idemAlgEquiv_symm_apply (p : ℂ × ℂ) : idemAlgEquiv.symm p = p.1 • e₁ + p.2 • e₂ := rfl

/-- Coordinate $\mathbb{C}$-linear equivalence $\mathbb{C}_2 \simeq_{\mathbb{C}} \mathbb{C}^2$ in
the idempotent basis $(e_1, e_2)$. -/
noncomputable def idemLinearEquivTuple : Bicomplex ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun ξ := ![ξ.idemMinus, ξ.idemPlus]
  invFun u := u 0 • e₁ + u 1 • e₂
  left_inv ξ := (eq_idemMinus_smul_add_idemPlus_smul ξ).symm
  right_inv u := funext fun k ↦ by fin_cases k <;> simp
  map_add' ξ η := funext fun k ↦ by fin_cases k <;> simp
  map_smul' z ξ := funext fun k ↦ by fin_cases k <;> simp

lemma idemLinearEquivTuple_def (ξ : Bicomplex) :
    idemLinearEquivTuple ξ = ![ξ.idemMinus, ξ.idemPlus] := rfl

@[simp]
lemma idemLinearEquivTuple_apply (ξ : Bicomplex) :
    idemLinearEquivTuple ξ = ![ξ.idemMinus, ξ.idemPlus] := rfl

@[simp]
lemma idemLinearEquivTuple_symm_apply (u : Fin 2 → ℂ) :
    idemLinearEquivTuple.symm u = u 0 • e₁ + u 1 • e₂ := rfl

/-- The idempotent $\mathbb{C}$-basis $(e_1, e_2)$ of $\mathbb{C}_2$. -/
noncomputable def idemBasis : Module.Basis (Fin 2) ℂ Bicomplex :=
  Module.Basis.ofEquivFun idemLinearEquivTuple

lemma idemBasis_def : idemBasis = Module.Basis.ofEquivFun idemLinearEquivTuple := rfl

@[simp]
lemma idemBasis_repr_apply (ξ : Bicomplex) :
    idemBasis.repr ξ = ![ξ.idemMinus, ξ.idemPlus] := rfl

@[simp]
lemma idemBasis_zero : idemBasis 0 = e₁ := by
  simp [idemBasis_def]

@[simp]
lemma idemBasis_one : idemBasis 1 = e₂ := by
  simp [idemBasis_def]

/-- The underlying tuple of `Bicomplex.idemBasis` is `![e₁, e₂]`. -/
theorem coe_idemBasis : (idemBasis : Fin 2 → Bicomplex) = ![e₁, e₂] :=
  funext fun k ↦ by fin_cases k <;> simp

/-- Linear independence of the complementary idempotents $(e_1, e_2)$ over $\mathbb{C}$. -/
theorem linearIndependent_e₁_e₂ : LinearIndependent ℂ ![e₁, e₂] :=
  coe_idemBasis ▸ idemBasis.linearIndependent

/-- Idempotent representation of a bicomplex product:
$\xi \cdot \eta = (\xi^- \eta^-) e_1 + (\xi^+ \eta^+) e_2$. -/
theorem mul_eq_idem (ξ η : Bicomplex) :
    ξ * η = (ξ.idemMinus * η.idemMinus) • e₁ + (ξ.idemPlus * η.idemPlus) • e₂ := by
  simpa using eq_idemMinus_smul_add_idemPlus_smul (ξ * η)

/-- Exact classification of the idempotent elements of $\mathbb{C}_2$: an element is idempotent
if and only if it belongs to $\{0, 1, e_1, e_2\}$. -/
theorem isIdempotentElem_iff (ξ : Bicomplex) :
    IsIdempotentElem ξ ↔ ξ = 0 ∨ ξ = 1 ∨ ξ = e₁ ∨ ξ = e₂ := by
  constructor
  · intro h
    have hm : ξ.idemMinus * (ξ.idemMinus - 1) = 0 := by
      have h₁ : (ξ * ξ).idemMinus = ξ.idemMinus := congr_arg idemMinus h
      rw [idemMinus_mul] at h₁
      linear_combination h₁
    have hp : ξ.idemPlus * (ξ.idemPlus - 1) = 0 := by
      have h₂ : (ξ * ξ).idemPlus = ξ.idemPlus := congr_arg idemPlus h
      rw [idemPlus_mul] at h₂
      linear_combination h₂
    rcases mul_eq_zero.mp hm with hm0 | hm1 <;>
      rcases mul_eq_zero.mp hp with hp0 | hp1
    · exact Or.inl (ext_idem (by simp [hm0]) (by simp [hp0]))
    · exact Or.inr (Or.inr (Or.inr (ext_idem (by simp [hm0]) (by simp [sub_eq_zero.mp hp1]))))
    · exact Or.inr (Or.inr (Or.inl (ext_idem (by simp [sub_eq_zero.mp hm1]) (by simp [hp0]))))
    · exact Or.inr (Or.inl (ext_idem (by simp [sub_eq_zero.mp hm1]) (by simp [sub_eq_zero.mp hp1])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one
    · exact isIdempotentElem_e₁
    · exact isIdempotentElem_e₂

/-- The set of idempotent elements of $\mathbb{C}_2$ is $\{0, 1, e_1, e_2\}$. -/
theorem idempotents_eq_four_set :
    {ξ : Bicomplex | IsIdempotentElem ξ} = ({0, 1, e₁, e₂} : Set Bicomplex) := by
  ext ξ
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using isIdempotentElem_iff ξ

/-- There are exactly four idempotent elements in $\mathbb{C}_2$. -/
theorem ncard_idempotents : {ξ : Bicomplex | IsIdempotentElem ξ}.ncard = 4 := by
  rw [idempotents_eq_four_set]
  have h0 : (0 : Bicomplex) ∉ ({1, e₁, e₂} : Set Bicomplex) := by
    simp [e₁_ne_zero.symm, e₂_ne_zero.symm]
  have h1 : (1 : Bicomplex) ∉ ({e₁, e₂} : Set Bicomplex) := by
    simp [e₁_ne_one.symm, e₂_ne_one.symm]
  have h2 : e₁ ∉ ({e₂} : Set Bicomplex) := by
    simp [e₁_ne_e₂]
  rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
    Set.ncard_insert_of_notMem h2, Set.ncard_singleton]

/-- The quadratic norm on $\mathbb{C}_2$ equals the product $\xi^- \xi^+$ of the idempotent
components. -/
theorem norm_eq_idemMinus_mul_idemPlus (ξ : Bicomplex) :
    QuadraticAlgebra.norm ξ = ξ.idemMinus * ξ.idemPlus := by
  rw [QuadraticAlgebra.norm_def, idemMinus_def, idemPlus_def]
  linear_combination (ξ.im * ξ.im) * Complex.I_sq

/-- A bicomplex number $\xi \in \mathbb{C}_2$ is invertible if and only if both idempotent
components $\xi^-$ and $\xi^+$ are nonzero. -/
theorem isUnit_iff_idem (ξ : Bicomplex) :
    IsUnit ξ ↔ ξ.idemMinus ≠ 0 ∧ ξ.idemPlus ≠ 0 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, norm_eq_idemMinus_mul_idemPlus, isUnit_iff_ne_zero,
    mul_ne_zero_iff]

/-- A bicomplex number $\xi \in \mathbb{C}_2$ is a non-zero-divisor if and only if both idempotent
components $\xi^-$ and $\xi^+$ are nonzero. -/
theorem mem_nonZeroDivisors_iff_idem (ξ : Bicomplex) :
    ξ ∈ nonZeroDivisors Bicomplex ↔ ξ.idemMinus ≠ 0 ∧ ξ.idemPlus ≠ 0 := by
  rw [← QuadraticAlgebra.norm_mem_nonZeroDivisors_iff, norm_eq_idemMinus_mul_idemPlus,
    mem_nonZeroDivisors_iff_ne_zero, mul_ne_zero_iff]

/-- In $\mathbb{C}_2$, an element is a unit if and only if it is a non-zero-divisor. -/
theorem isUnit_iff_mem_nonZeroDivisors (ξ : Bicomplex) :
    IsUnit ξ ↔ ξ ∈ nonZeroDivisors Bicomplex := by
  rw [isUnit_iff_idem, mem_nonZeroDivisors_iff_idem]

/-- Product identity $(z_1 e_1 + z_2 e_2)(z_1^{-1} e_1 + z_2^{-1} e_2) = 1$ for nonzero complex
components $z_1, z_2 \in \mathbb{C}$. -/
theorem smul_e₁_add_smul_e₂_mul_inv {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (z₁ • e₁ + z₂ • e₂) * (z₁⁻¹ • e₁ + z₂⁻¹ • e₂) = (1 : Bicomplex) := by
  apply ext_idem <;> simp [hz₁, hz₂]

/-- Product identity $(z_1^{-1} e_1 + z_2^{-1} e_2)(z_1 e_1 + z_2 e_2) = 1$ for nonzero complex
components $z_1, z_2 \in \mathbb{C}$. -/
theorem inv_mul_smul_e₁_add_smul_e₂ {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (z₁⁻¹ • e₁ + z₂⁻¹ • e₂) * (z₁ • e₁ + z₂ • e₂) = (1 : Bicomplex) := by
  rw [mul_comm, smul_e₁_add_smul_e₂_mul_inv hz₁ hz₂]

/-- Explicit unit of $\mathbb{C}_2$ attached to nonzero idempotent components $z_1, z_2 \in
\mathbb{C}$, with inverse $z_1^{-1} e_1 + z_2^{-1} e_2$. -/
noncomputable def unitOfIdem {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) : Bicomplexˣ where
  val := z₁ • e₁ + z₂ • e₂
  inv := z₁⁻¹ • e₁ + z₂⁻¹ • e₂
  val_inv := smul_e₁_add_smul_e₂_mul_inv hz₁ hz₂
  inv_val := inv_mul_smul_e₁_add_smul_e₂ hz₁ hz₂

lemma unitOfIdem_def {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (unitOfIdem hz₁ hz₂ : Bicomplex) = z₁ • e₁ + z₂ • e₂ := rfl

@[simp]
lemma val_unitOfIdem {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (unitOfIdem hz₁ hz₂ : Bicomplex) = z₁ • e₁ + z₂ • e₂ := rfl

@[simp]
lemma val_inv_unitOfIdem {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) :
    (↑(unitOfIdem hz₁ hz₂)⁻¹ : Bicomplex) = z₁⁻¹ • e₁ + z₂⁻¹ • e₂ := rfl

/-! ### 3. Cartesian bicomplex space `Fin n → Bicomplex` -/

/-- Canonical componentwise $\mathbb{C}$-algebra embedding $\mathbb{C}^n \to \mathbb{C}_2^n$. -/
noncomputable def embedVec {n : ℕ} : (Fin n → ℂ) →ₐ[ℂ] (Fin n → Bicomplex) where
  toFun x i := algebraMap ℂ Bicomplex (x i)
  map_one' := funext fun _ ↦ by simp
  map_mul' x y := funext fun i ↦ by simp
  map_zero' := funext fun _ ↦ by simp
  map_add' x y := funext fun i ↦ by simp
  commutes' z := funext fun _ ↦ by simp

lemma embedVec_def {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    embedVec x i = algebraMap ℂ Bicomplex (x i) := rfl

@[simp]
lemma embedVec_apply {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    embedVec x i = algebraMap ℂ Bicomplex (x i) := rfl

/-- The canonical embedding $\mathbb{C}^n \to \mathbb{C}_2^n$ is injective. -/
theorem embedVec_injective {n : ℕ} : Function.Injective (embedVec (n := n)) := by
  intro x y h
  ext i
  exact QuadraticAlgebra.algebraMap_injective (congr_fun h i)

@[simp]
lemma embedVec_inj {n : ℕ} {x y : Fin n → ℂ} : embedVec x = embedVec y ↔ x = y :=
  embedVec_injective.eq_iff

/-- Componentwise first idempotent projection $\mathbb{C}_2^n \to \mathbb{C}^n$, sending
$(\xi_1, \dots, \xi_n)$ to $(\xi_1^-, \dots, \xi_n^-)$. -/
noncomputable def vecMinus {n : ℕ} : (Fin n → Bicomplex) →ₐ[ℂ] (Fin n → ℂ) where
  toFun ξ i := (ξ i).idemMinus
  map_one' := funext fun _ ↦ by simp
  map_mul' ξ η := funext fun i ↦ by simp
  map_zero' := funext fun _ ↦ by simp
  map_add' ξ η := funext fun i ↦ by simp
  commutes' z := funext fun _ ↦ by simp

/-- Componentwise second idempotent projection $\mathbb{C}_2^n \to \mathbb{C}^n$, sending
$(\xi_1, \dots, \xi_n)$ to $(\xi_1^+, \dots, \xi_n^+)$. -/
noncomputable def vecPlus {n : ℕ} : (Fin n → Bicomplex) →ₐ[ℂ] (Fin n → ℂ) where
  toFun ξ i := (ξ i).idemPlus
  map_one' := funext fun _ ↦ by simp
  map_mul' ξ η := funext fun i ↦ by simp
  map_zero' := funext fun _ ↦ by simp
  map_add' ξ η := funext fun i ↦ by simp
  commutes' z := funext fun _ ↦ by simp

lemma vecMinus_def {n : ℕ} (ξ : Fin n → Bicomplex) (i : Fin n) :
    vecMinus ξ i = (ξ i).idemMinus := rfl

lemma vecPlus_def {n : ℕ} (ξ : Fin n → Bicomplex) (i : Fin n) :
    vecPlus ξ i = (ξ i).idemPlus := rfl

@[simp]
lemma vecMinus_apply {n : ℕ} (ξ : Fin n → Bicomplex) (i : Fin n) :
    vecMinus ξ i = (ξ i).idemMinus := rfl

@[simp]
lemma vecPlus_apply {n : ℕ} (ξ : Fin n → Bicomplex) (i : Fin n) :
    vecPlus ξ i = (ξ i).idemPlus := rfl

@[simp]
lemma vecMinus_embedVec {n : ℕ} (x : Fin n → ℂ) : vecMinus (embedVec x) = x :=
  funext fun i ↦ by simp

@[simp]
lemma vecPlus_embedVec {n : ℕ} (x : Fin n → ℂ) : vecPlus (embedVec x) = x :=
  funext fun i ↦ by simp

@[simp]
lemma vecMinus_smul_bicomplex {n : ℕ} (α : Bicomplex) (ξ : Fin n → Bicomplex) :
    vecMinus (α • ξ) = α.idemMinus • vecMinus ξ :=
  funext fun i ↦ by simp

@[simp]
lemma vecPlus_smul_bicomplex {n : ℕ} (α : Bicomplex) (ξ : Fin n → Bicomplex) :
    vecPlus (α • ξ) = α.idemPlus • vecPlus ξ :=
  funext fun i ↦ by simp

lemma vecMinus_e₁_smul {n : ℕ} (ξ : Fin n → Bicomplex) : vecMinus (e₁ • ξ) = vecMinus ξ := by simp
lemma vecMinus_e₂_smul {n : ℕ} (ξ : Fin n → Bicomplex) : vecMinus (e₂ • ξ) = 0 := by simp
lemma vecPlus_e₁_smul {n : ℕ} (ξ : Fin n → Bicomplex) : vecPlus (e₁ • ξ) = 0 := by simp
lemma vecPlus_e₂_smul {n : ℕ} (ξ : Fin n → Bicomplex) : vecPlus (e₂ • ξ) = vecPlus ξ := by simp

/-- Unique idempotent representation of a bicomplex $n$-tuple:
$\xi = e_1 \xi^- + e_2 \xi^+$ in $\mathbb{C}_2^n$. -/
theorem vec_eq_e₁_smul_add_e₂_smul {n : ℕ} (ξ : Fin n → Bicomplex) :
    ξ = e₁ • embedVec (vecMinus ξ) + e₂ • embedVec (vecPlus ξ) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embedVec_apply, vecMinus_apply,
    vecPlus_apply]
  rw [e₁_mul_eq_idemMinus_smul, e₂_mul_eq_idemPlus_smul, idemMinus_algebraMap,
    idemPlus_algebraMap]
  exact eq_idemMinus_smul_add_idemPlus_smul (ξ i)

/-- Uniqueness of the vector idempotent decomposition $e_1 x + e_2 y$ in $\mathbb{C}_2^n$. -/
@[simp]
theorem e₁_smul_embedVec_add_e₂_smul_embedVec_eq_iff {n : ℕ} {x₁ x₂ y₁ y₂ : Fin n → ℂ} :
    e₁ • embedVec x₁ + e₂ • embedVec x₂ = e₁ • embedVec y₁ + e₂ • embedVec y₂ ↔
      x₁ = y₁ ∧ x₂ = y₂ := by
  constructor
  · intro h
    have hm := congr_arg vecMinus h
    have hp := congr_arg vecPlus h
    simp only [map_add, vecMinus_smul_bicomplex, idemMinus_e₁, one_smul, vecMinus_embedVec,
      idemMinus_e₂, zero_smul, add_zero, vecPlus_smul_bicomplex, idemPlus_e₁, zero_add,
      idemPlus_e₂, vecPlus_embedVec] at hm hp
    exact ⟨hm, hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem e₁_smul_embedVec_add_e₂_smul_embedVec_eq_zero_iff {n : ℕ} {x₁ x₂ : Fin n → ℂ} :
    e₁ • embedVec x₁ + e₂ • embedVec x₂ = 0 ↔ x₁ = 0 ∧ x₂ = 0 := by
  simpa using (e₁_smul_embedVec_add_e₂_smul_embedVec_eq_iff (x₁ := x₁) (x₂ := x₂)
    (y₁ := 0) (y₂ := 0))

/-- The $\mathbb{C}$-algebra isomorphism $\mathbb{C}_2^n \simeq_{\mathbb{C}} \mathbb{C}^n \times
\mathbb{C}^n$ given by componentwise idempotent decomposition. -/
noncomputable def vecAlgEquivProd {n : ℕ} :
    (Fin n → Bicomplex) ≃ₐ[ℂ] (Fin n → ℂ) × (Fin n → ℂ) where
  toFun ξ := (vecMinus ξ, vecPlus ξ)
  invFun p := e₁ • embedVec p.1 + e₂ • embedVec p.2
  left_inv ξ := (vec_eq_e₁_smul_add_e₂_smul ξ).symm
  right_inv p := by ext i <;> simp
  map_mul' ξ η := by ext i <;> simp
  map_add' ξ η := by ext i <;> simp
  commutes' z := by ext i <;> simp

lemma vecAlgEquivProd_def {n : ℕ} (ξ : Fin n → Bicomplex) :
    vecAlgEquivProd ξ = (vecMinus ξ, vecPlus ξ) := rfl

@[simp]
lemma vecAlgEquivProd_apply {n : ℕ} (ξ : Fin n → Bicomplex) :
    vecAlgEquivProd ξ = (vecMinus ξ, vecPlus ξ) := rfl

@[simp]
lemma vecAlgEquivProd_symm_apply {n : ℕ} (p : (Fin n → ℂ) × (Fin n → ℂ)) :
    vecAlgEquivProd.symm p = e₁ • embedVec p.1 + e₂ • embedVec p.2 := rfl

/-- Componentwise idempotent comparison criterion for bicomplex $n$-tuples. -/
theorem vec_eq_iff_idem {n : ℕ} (ξ η : Fin n → Bicomplex) :
    ξ = η ↔ ∀ i, (ξ i).idemMinus = (η i).idemMinus ∧ (ξ i).idemPlus = (η i).idemPlus := by
  simp_rw [← eq_iff_idem, funext_iff]

/-- The complex dimension of $\mathbb{C}_2^n$ is $2n$. -/
theorem finrank_complex_vec (n : ℕ) : Module.finrank ℂ (Fin n → Bicomplex) = 2 * n := by
  rw [LinearEquiv.finrank_eq vecAlgEquivProd.toLinearEquiv, Module.finrank_prod,
    Module.finrank_pi, Fintype.card_fin, two_mul]

/-- The complex dimension of $\mathbb{C}_2^n$ is twice that of $\mathbb{C}^n$. -/
theorem finrank_complex_vec_eq_two_mul (n : ℕ) :
    Module.finrank ℂ (Fin n → Bicomplex) = 2 * Module.finrank ℂ (Fin n → ℂ) := by
  rw [finrank_complex_vec, Module.finrank_pi, Fintype.card_fin]

/-- Scalar projection identity $e_1 \cdot \xi = e_1 \cdot \xi^-$ in $\mathbb{C}_2^n$. -/
theorem e₁_smul_vec {n : ℕ} (ξ : Fin n → Bicomplex) :
    e₁ • ξ = e₁ • embedVec (vecMinus ξ) := by
  conv_lhs => rw [vec_eq_e₁_smul_add_e₂_smul ξ]
  simp [smul_add, ← mul_smul]

/-- Componentwise evaluation $(e_1 \cdot \xi)_i = \xi_i^- e_1$ in $\mathbb{C}_2^n$. -/
theorem e₁_smul_vec_apply {n : ℕ} (ξ : Fin n → Bicomplex) (i : Fin n) :
    (e₁ • ξ) i = (ξ i).idemMinus • e₁ :=
  e₁_mul_eq_idemMinus_smul (ξ i)

/-- Right multiplication by the constant tuple $e_1$ coincides with $e_1$-scalar multiplication on
$\mathbb{C}_2^n$. -/
theorem vec_mul_const_e₁ {n : ℕ} (ξ : Fin n → Bicomplex) :
    ξ * (fun _ ↦ e₁) = e₁ • ξ :=
  funext fun i ↦ mul_comm (ξ i) e₁

/-- Scalar projection identity $e_2 \cdot \xi = e_2 \cdot \xi^+$ in $\mathbb{C}_2^n$. -/
theorem e₂_smul_vec {n : ℕ} (ξ : Fin n → Bicomplex) :
    e₂ • ξ = e₂ • embedVec (vecPlus ξ) := by
  conv_lhs => rw [vec_eq_e₁_smul_add_e₂_smul ξ]
  simp [smul_add, ← mul_smul]

/-- Componentwise evaluation $(e_2 \cdot \xi)_i = \xi_i^+ e_2$ in $\mathbb{C}_2^n$. -/
theorem e₂_smul_vec_apply {n : ℕ} (ξ : Fin n → Bicomplex) (i : Fin n) :
    (e₂ • ξ) i = (ξ i).idemPlus • e₂ :=
  e₂_mul_eq_idemPlus_smul (ξ i)

/-- Right multiplication by the constant tuple $e_2$ coincides with $e_2$-scalar multiplication on
$\mathbb{C}_2^n$. -/
theorem vec_mul_const_e₂ {n : ℕ} (ξ : Fin n → Bicomplex) :
    ξ * (fun _ ↦ e₂) = e₂ • ξ :=
  funext fun i ↦ mul_comm (ξ i) e₂

/-- Componentwise $\mathbb{C}_2$-scalar multiplication on $\mathbb{C}_2^n$. -/
theorem bicomplex_smul_vec_apply {n : ℕ} (η : Bicomplex) (ξ : Fin n → Bicomplex) (i : Fin n) :
    (η • ξ) i = η * ξ i := rfl

/-- Componentwise algebra multiplication on $\mathbb{C}_2^n$. -/
theorem bicomplex_vec_mul_apply {n : ℕ} (ξ ζ : Fin n → Bicomplex) (i : Fin n) :
    (ξ * ζ) i = ξ i * ζ i := rfl

/-! ### 4. Cartesian idempotent product on vectors and matrices -/

/-- Cartesian idempotent product $S_1 \times_e S_2 = \{e_1 x + e_2 y : x \in S_1, y \in S_2\}$ of
two subsets $S_1, S_2 \subseteq \mathbb{C}^n$ inside $\mathbb{C}_2^n$. -/
def idemProdVec {n : ℕ} (S₁ S₂ : Set (Fin n → ℂ)) : Set (Fin n → Bicomplex) :=
  { ξ | ∃ x ∈ S₁, ∃ y ∈ S₂, e₁ • embedVec x + e₂ • embedVec y = ξ }

lemma idemProdVec_def {n : ℕ} (S₁ S₂ : Set (Fin n → ℂ)) :
    idemProdVec S₁ S₂ = { ξ | ∃ x ∈ S₁, ∃ y ∈ S₂, e₁ • embedVec x + e₂ • embedVec y = ξ } := rfl

@[simp]
theorem mem_idemProdVec_iff {n : ℕ} {S₁ S₂ : Set (Fin n → ℂ)} {ξ : Fin n → Bicomplex} :
    ξ ∈ idemProdVec S₁ S₂ ↔ vecMinus ξ ∈ S₁ ∧ vecPlus ξ ∈ S₂ := by
  rw [idemProdVec_def]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simpa using ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨vecMinus ξ, hx, vecPlus ξ, hy, (vec_eq_e₁_smul_add_e₂_smul ξ).symm⟩

/-- Membership criterion for $e_1 x + e_2 y$ in the vector idempotent product $S_1 \times_e S_2$. -/
theorem e₁_smul_add_e₂_smul_mem_idemProdVec_iff {n : ℕ} {S₁ S₂ : Set (Fin n → ℂ)}
    {x y : Fin n → ℂ} :
    e₁ • embedVec x + e₂ • embedVec y ∈ idemProdVec S₁ S₂ ↔ x ∈ S₁ ∧ y ∈ S₂ := by
  simp

/-- The full bicomplex space $\mathbb{C}_2^n$ decomposes as $\mathbb{C}^n \times_e \mathbb{C}^n$. -/
@[simp]
theorem idemProdVec_univ (n : ℕ) :
    idemProdVec (Set.univ : Set (Fin n → ℂ)) Set.univ = Set.univ := by
  ext ξ
  simp

/-- Submodule idempotent product $U_1 \times_e U_2 \le \mathbb{C}_2^n$ attached to two
$\mathbb{C}$-subspaces $U_1, U_2 \le \mathbb{C}^n$. -/
noncomputable def idemProdSubmodule {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (Fin n → Bicomplex) where
  carrier := idemProdVec (U₁ : Set (Fin n → ℂ)) (U₂ : Set (Fin n → ℂ))
  add_mem' {ξ η} hξ hη := by
    simp only [mem_idemProdVec_iff, SetLike.mem_coe] at hξ hη ⊢
    simp only [map_add]
    exact ⟨U₁.add_mem hξ.1 hη.1, U₂.add_mem hξ.2 hη.2⟩
  zero_mem' := by simp
  smul_mem' c {ξ} hξ := by
    simp only [mem_idemProdVec_iff, SetLike.mem_coe] at hξ ⊢
    simp only [AlgHom.map_smul_of_tower]
    exact ⟨U₁.smul_mem c hξ.1, U₂.smul_mem c hξ.2⟩

lemma idemProdSubmodule_def {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ)) :
    (idemProdSubmodule U₁ U₂ : Set (Fin n → Bicomplex)) =
      idemProdVec (U₁ : Set (Fin n → ℂ)) (U₂ : Set (Fin n → ℂ)) := rfl

@[simp]
theorem coe_idemProdSubmodule {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ)) :
    (idemProdSubmodule U₁ U₂ : Set (Fin n → Bicomplex)) =
      idemProdVec (U₁ : Set (Fin n → ℂ)) (U₂ : Set (Fin n → ℂ)) := rfl

@[simp]
theorem mem_idemProdSubmodule_iff {n : ℕ} {U₁ U₂ : Submodule ℂ (Fin n → ℂ)}
    {ξ : Fin n → Bicomplex} :
    ξ ∈ idemProdSubmodule U₁ U₂ ↔ vecMinus ξ ∈ U₁ ∧ vecPlus ξ ∈ U₂ := by
  rw [← SetLike.mem_coe, coe_idemProdSubmodule, mem_idemProdVec_iff]
  rfl

@[simp]
theorem idemProdSubmodule_bot (n : ℕ) :
    idemProdSubmodule (⊥ : Submodule ℂ (Fin n → ℂ)) ⊥ = ⊥ := by
  ext ξ
  rw [mem_idemProdSubmodule_iff, Submodule.mem_bot, Submodule.mem_bot, Submodule.mem_bot,
    vec_eq_iff_idem]
  simp [funext_iff, forall_and]

@[simp]
theorem idemProdSubmodule_top (n : ℕ) :
    idemProdSubmodule (⊤ : Submodule ℂ (Fin n → ℂ)) ⊤ = ⊤ := by
  ext ξ
  simp

@[simp]
theorem idemProdSubmodule_eq_bot_iff {n : ℕ} {U₁ U₂ : Submodule ℂ (Fin n → ℂ)} :
    idemProdSubmodule U₁ U₂ = ⊥ ↔ U₁ = ⊥ ∧ U₂ = ⊥ := by
  simp only [Submodule.eq_bot_iff, mem_idemProdSubmodule_iff]
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hx0 := h (e₁ • embedVec x) ⟨by simpa using hx, by simp⟩
      simpa using congr_arg vecMinus hx0
    · have hy0 := h (e₂ • embedVec y) ⟨by simp, by simpa using hy⟩
      simpa using congr_arg vecPlus hy0
  · rintro ⟨h₁, h₂⟩ ξ ⟨hξ₁, hξ₂⟩
    rw [vec_eq_e₁_smul_add_e₂_smul ξ, h₁ _ hξ₁, h₂ _ hξ₂]
    simp

/-- Canonical $\mathbb{C}$-linear equivalence $(U_1 \times_e U_2) \simeq_{\mathbb{C}} U_1 \times
U_2$ for subspaces $U_1, U_2 \le \mathbb{C}^n$. -/
noncomputable def idemProdSubmoduleEquiv {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ)) :
    ↥(idemProdSubmodule U₁ U₂) ≃ₗ[ℂ] ↥U₁ × ↥U₂ where
  toFun ξ :=
    (⟨vecMinus ξ.1, (mem_idemProdSubmodule_iff.mp ξ.2).1⟩,
     ⟨vecPlus ξ.1, (mem_idemProdSubmodule_iff.mp ξ.2).2⟩)
  invFun p :=
    ⟨e₁ • embedVec p.1.1 + e₂ • embedVec p.2.1, by simp [p.1.2, p.2.2]⟩
  left_inv ξ := Subtype.ext (vec_eq_e₁_smul_add_e₂_smul ξ.1).symm
  right_inv p := by ext i <;> simp
  map_add' ξ η := by ext i <;> simp
  map_smul' z ξ := by ext i <;> simp

lemma idemProdSubmoduleEquiv_def {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ))
    (ξ : ↥(idemProdSubmodule U₁ U₂)) :
    idemProdSubmoduleEquiv U₁ U₂ ξ =
      (⟨vecMinus ξ.1, (mem_idemProdSubmodule_iff.mp ξ.2).1⟩,
       ⟨vecPlus ξ.1, (mem_idemProdSubmodule_iff.mp ξ.2).2⟩) := rfl

@[simp]
lemma idemProdSubmoduleEquiv_apply_fst_coe {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ))
    (ξ : ↥(idemProdSubmodule U₁ U₂)) :
    ((idemProdSubmoduleEquiv U₁ U₂ ξ).1 : Fin n → ℂ) = vecMinus ξ.1 := rfl

@[simp]
lemma idemProdSubmoduleEquiv_apply_snd_coe {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ))
    (ξ : ↥(idemProdSubmodule U₁ U₂)) :
    ((idemProdSubmoduleEquiv U₁ U₂ ξ).2 : Fin n → ℂ) = vecPlus ξ.1 := rfl

@[simp]
lemma coe_idemProdSubmoduleEquiv_symm_apply {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ))
    (p : ↥U₁ × ↥U₂) :
    ((idemProdSubmoduleEquiv U₁ U₂).symm p : Fin n → Bicomplex) =
      e₁ • embedVec p.1.1 + e₂ • embedVec p.2.1 := rfl

/-- The complex dimension of the subspace idempotent product $U_1 \times_e U_2$ is the sum of the
complex dimensions of $U_1$ and $U_2$. -/
theorem finrank_idemProdSubmodule {n : ℕ} (U₁ U₂ : Submodule ℂ (Fin n → ℂ)) :
    Module.finrank ℂ ↥(idemProdSubmodule U₁ U₂) =
      Module.finrank ℂ ↥U₁ + Module.finrank ℂ ↥U₂ := by
  rw [LinearEquiv.finrank_eq (idemProdSubmoduleEquiv U₁ U₂), Module.finrank_prod]

/-- Entrywise $\mathbb{C}$-linear embedding $\mathbb{C}^{m \times n} \to \mathbb{C}_2^{m \times n}$
of complex matrices into bicomplex matrices. -/
noncomputable def embedMat {m n : ℕ} :
    Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin n) Bicomplex where
  toFun A := Matrix.of fun i j ↦ algebraMap ℂ Bicomplex (A i j)
  map_add' A B := Matrix.ext fun i j ↦ by simp
  map_smul' z A := Matrix.ext fun i j ↦ by simp [Algebra.smul_def]

/-- Entrywise first idempotent projection $\mathbb{C}_2^{m \times n} \to \mathbb{C}^{m \times n}$
sending $[\xi_{ij}]$ to $[\xi_{ij}^-]$. -/
noncomputable def matMinus {m n : ℕ} :
    Matrix (Fin m) (Fin n) Bicomplex →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun A := Matrix.of fun i j ↦ (A i j).idemMinus
  map_add' A B := Matrix.ext fun i j ↦ by simp
  map_smul' z A := Matrix.ext fun i j ↦ by simp

/-- Entrywise second idempotent projection $\mathbb{C}_2^{m \times n} \to \mathbb{C}^{m \times n}$
sending $[\xi_{ij}]$ to $[\xi_{ij}^+]$. -/
noncomputable def matPlus {m n : ℕ} :
    Matrix (Fin m) (Fin n) Bicomplex →ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ where
  toFun A := Matrix.of fun i j ↦ (A i j).idemPlus
  map_add' A B := Matrix.ext fun i j ↦ by simp
  map_smul' z A := Matrix.ext fun i j ↦ by simp

lemma embedMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    embedMat A i j = algebraMap ℂ Bicomplex (A i j) := rfl

lemma matMinus_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (i : Fin m) (j : Fin n) :
    matMinus A i j = (A i j).idemMinus := rfl

lemma matPlus_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (i : Fin m) (j : Fin n) :
    matPlus A i j = (A i j).idemPlus := rfl

@[simp]
lemma embedMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    embedMat A i j = algebraMap ℂ Bicomplex (A i j) := rfl

@[simp]
lemma matMinus_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (i : Fin m) (j : Fin n) :
    matMinus A i j = (A i j).idemMinus := rfl

@[simp]
lemma matPlus_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) (i : Fin m) (j : Fin n) :
    matPlus A i j = (A i j).idemPlus := rfl

/-- Entrywise injectivity of `Bicomplex.embedMat`. -/
theorem embedMat_injective {m n : ℕ} : Function.Injective (embedMat (m := m) (n := n)) := by
  intro A B h
  ext i j
  exact QuadraticAlgebra.algebraMap_injective (congr_fun (congr_fun h i) j)

@[simp]
lemma embedMat_inj {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℂ} :
    embedMat A = embedMat B ↔ A = B :=
  embedMat_injective.eq_iff

@[simp]
lemma matMinus_embedMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matMinus (embedMat A) = A :=
  Matrix.ext fun i j ↦ by simp

@[simp]
lemma matPlus_embedMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    matPlus (embedMat A) = A :=
  Matrix.ext fun i j ↦ by simp

@[simp]
lemma matMinus_smul_bicomplex {m n : ℕ} (α : Bicomplex) (A : Matrix (Fin m) (Fin n) Bicomplex) :
    matMinus (α • A) = α.idemMinus • matMinus A :=
  Matrix.ext fun i j ↦ by simp

@[simp]
lemma matPlus_smul_bicomplex {m n : ℕ} (α : Bicomplex) (A : Matrix (Fin m) (Fin n) Bicomplex) :
    matPlus (α • A) = α.idemPlus • matPlus A :=
  Matrix.ext fun i j ↦ by simp

@[simp]
lemma embedMat_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    embedMat (A * B) = embedMat A * embedMat B :=
  Matrix.ext fun i k ↦ by simp [Matrix.mul_apply, map_sum]

@[simp]
lemma embedMat_one {n : ℕ} : embedMat (1 : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
lemma matMinus_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) Bicomplex)
    (B : Matrix (Fin m) (Fin n) Bicomplex) :
    matMinus (A * B) = matMinus A * matMinus B :=
  Matrix.ext fun i k ↦ by
    simp only [matMinus_apply, Matrix.mul_apply, ← idemMinusAlgHom_apply, map_sum, map_mul]

@[simp]
lemma matPlus_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) Bicomplex)
    (B : Matrix (Fin m) (Fin n) Bicomplex) :
    matPlus (A * B) = matPlus A * matPlus B :=
  Matrix.ext fun i k ↦ by
    simp only [matPlus_apply, Matrix.mul_apply, ← idemPlusAlgHom_apply, map_sum, map_mul]

@[simp]
lemma matMinus_one {n : ℕ} : matMinus (1 : Matrix (Fin n) (Fin n) Bicomplex) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
lemma matPlus_one {n : ℕ} : matPlus (1 : Matrix (Fin n) (Fin n) Bicomplex) = 1 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- First idempotent component of the determinant of a square bicomplex matrix:
$(\det A)^- = \det(A^-)$. -/
@[simp]
theorem idemMinus_det {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    (Matrix.det A).idemMinus = Matrix.det (matMinus A) := by
  have hmap : A.map ⇑idemMinusAlgHom = matMinus A := rfl
  simpa [hmap] using RingHom.map_det idemMinusAlgHom.toRingHom A

/-- Second idempotent component of the determinant of a square bicomplex matrix:
$(\det A)^+ = \det(A^+)$. -/
@[simp]
theorem idemPlus_det {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    (Matrix.det A).idemPlus = Matrix.det (matPlus A) := by
  have hmap : A.map ⇑idemPlusAlgHom = matPlus A := rfl
  simpa [hmap] using RingHom.map_det idemPlusAlgHom.toRingHom A

/-- Unique idempotent decomposition $A = e_1 A^- + e_2 A^+$ of an $m \times n$ bicomplex
matrix. -/
theorem mat_eq_e₁_smul_add_e₂_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) :
    A = e₁ • embedMat (matMinus A) + e₂ • embedMat (matPlus A) :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, embedMat_apply, matMinus_apply,
      matPlus_apply]
    rw [e₁_mul_eq_idemMinus_smul, e₂_mul_eq_idemPlus_smul, idemMinus_algebraMap,
      idemPlus_algebraMap]
    exact eq_idemMinus_smul_add_idemPlus_smul (A i j)

/-- Uniqueness of the matrix idempotent decomposition $e_1 A_1 + e_2 A_2$ in
$\mathbb{C}_2^{m \times n}$. -/
@[simp]
theorem e₁_smul_embedMat_add_e₂_smul_embedMat_eq_iff {m n : ℕ}
    {A₁ A₂ B₁ B₂ : Matrix (Fin m) (Fin n) ℂ} :
    e₁ • embedMat A₁ + e₂ • embedMat A₂ = e₁ • embedMat B₁ + e₂ • embedMat B₂ ↔
      A₁ = B₁ ∧ A₂ = B₂ := by
  constructor
  · intro h
    have hm := congr_arg matMinus h
    have hp := congr_arg matPlus h
    simp only [map_add, matMinus_smul_bicomplex, idemMinus_e₁, one_smul, matMinus_embedMat,
      idemMinus_e₂, zero_smul, add_zero, matPlus_smul_bicomplex, idemPlus_e₁, zero_add,
      idemPlus_e₂, matPlus_embedMat] at hm hp
    exact ⟨hm, hp⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[simp]
theorem e₁_smul_embedMat_add_e₂_smul_embedMat_eq_zero_iff {m n : ℕ}
    {A₁ A₂ : Matrix (Fin m) (Fin n) ℂ} :
    e₁ • embedMat A₁ + e₂ • embedMat A₂ = 0 ↔ A₁ = 0 ∧ A₂ = 0 := by
  simpa using (e₁_smul_embedMat_add_e₂_smul_embedMat_eq_iff (A₁ := A₁) (A₂ := A₂)
    (B₁ := 0) (B₂ := 0))

/-- Orthogonality of $e_1$-scaled and $e_2$-scaled complex matrices under matrix multiplication. -/
theorem e₁_smul_embedMat_mul_e₂_smul_embedMat {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    (e₁ • embedMat A) * (e₂ • embedMat B) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, e₁_mul_e₂, zero_smul]

/-- Orthogonality of $e_2$-scaled and $e_1$-scaled complex matrices under matrix multiplication. -/
theorem e₂_smul_embedMat_mul_e₁_smul_embedMat {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    (e₂ • embedMat A) * (e₁ • embedMat B) = 0 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, e₂_mul_e₁, zero_smul]

/-- Blockwise multiplication law for bicomplex matrices in idempotent form:
$(e_1 A_1 + e_2 A_2)(e_1 B_1 + e_2 B_2) = e_1 (A_1 B_1) + e_2 (A_2 B_2)$. -/
theorem e₁_smul_embedMat_add_e₂_smul_embedMat_mul {l m n : ℕ}
    (A₁ A₂ : Matrix (Fin l) (Fin m) ℂ) (B₁ B₂ : Matrix (Fin m) (Fin n) ℂ) :
    (e₁ • embedMat A₁ + e₂ • embedMat A₂) * (e₁ • embedMat B₁ + e₂ • embedMat B₂) =
      e₁ • embedMat (A₁ * B₁) + e₂ • embedMat (A₂ * B₂) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e₁_smul_embedMat_mul_e₂_smul_embedMat,
    e₂_smul_embedMat_mul_e₁_smul_embedMat, add_zero, zero_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, e₁_mul_e₁, embedMat_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e₂_mul_e₂,
    embedMat_mul]

/-- The $\mathbb{C}$-linear isomorphism $\mathbb{C}_2^{m \times n} \simeq_{\mathbb{C}}
\mathbb{C}^{m \times n} \times \mathbb{C}^{m \times n}$ induced by entrywise idempotent
decomposition. -/
noncomputable def matLinearEquivProd {m n : ℕ} :
    Matrix (Fin m) (Fin n) Bicomplex ≃ₗ[ℂ]
      Matrix (Fin m) (Fin n) ℂ × Matrix (Fin m) (Fin n) ℂ where
  toFun A := (matMinus A, matPlus A)
  invFun P := e₁ • embedMat P.1 + e₂ • embedMat P.2
  left_inv A := (mat_eq_e₁_smul_add_e₂_smul A).symm
  right_inv P := Prod.ext (by simp) (by simp)
  map_add' A B := Prod.ext (map_add matMinus A B) (map_add matPlus A B)
  map_smul' z A := Prod.ext (map_smul matMinus z A) (map_smul matPlus z A)

lemma matLinearEquivProd_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) :
    matLinearEquivProd A = (matMinus A, matPlus A) := rfl

@[simp]
lemma matLinearEquivProd_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) :
    matLinearEquivProd A = (matMinus A, matPlus A) := rfl

@[simp]
lemma matLinearEquivProd_symm_apply {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℂ × Matrix (Fin m) (Fin n) ℂ) :
    matLinearEquivProd.symm P = e₁ • embedMat P.1 + e₂ • embedMat P.2 := rfl

/-- The complex dimension of the $m \times n$ bicomplex matrix space $\mathbb{C}_2^{m \times n}$ is
$2mn$. -/
theorem finrank_complex_mat (m n : ℕ) :
    Module.finrank ℂ (Matrix (Fin m) (Fin n) Bicomplex) = 2 * (m * n) := by
  rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, finrank_complex, mul_comm _ 2]

/-- The complex dimension of $\mathbb{C}_2^{m \times n}$ is twice that of $\mathbb{C}^{m \times
n}$. -/
theorem finrank_complex_mat_eq_two_mul (m n : ℕ) :
    Module.finrank ℂ (Matrix (Fin m) (Fin n) Bicomplex) =
      2 * Module.finrank ℂ (Matrix (Fin m) (Fin n) ℂ) := by
  rw [finrank_complex_mat, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin,
    Module.finrank_self, mul_one]

/-- The $\mathbb{C}$-algebra isomorphism $\mathbb{C}_2^{n \times n} \simeq_{\mathbb{C}}
\mathbb{C}^{n \times n} \times \mathbb{C}^{n \times n}$ on square bicomplex matrices. -/
noncomputable def matAlgEquivProd {n : ℕ} :
    Matrix (Fin n) (Fin n) Bicomplex ≃ₐ[ℂ]
      Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ where
  toFun A := (matMinus A, matPlus A)
  invFun P := e₁ • embedMat P.1 + e₂ • embedMat P.2
  left_inv A := (mat_eq_e₁_smul_add_e₂_smul A).symm
  right_inv P := Prod.ext (by simp) (by simp)
  map_mul' A B := Prod.ext (matMinus_mul A B) (matPlus_mul A B)
  map_add' A B := Prod.ext (map_add matMinus A B) (map_add matPlus A B)
  commutes' z := Prod.ext
    (Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h])
    (Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h])

lemma matAlgEquivProd_def {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    matAlgEquivProd A = (matMinus A, matPlus A) := rfl

@[simp]
lemma matAlgEquivProd_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    matAlgEquivProd A = (matMinus A, matPlus A) := rfl

@[simp]
lemma matAlgEquivProd_symm_apply {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    matAlgEquivProd.symm P = e₁ • embedMat P.1 + e₂ • embedMat P.2 := rfl

/-- Cartesian idempotent product $H_1 \times_e H_2 = \{e_1 A + e_2 B : A \in H_1, B \in H_2\}$ of
two subsets $H_1, H_2 \subseteq \mathbb{C}_2^{m \times n}$. -/
def idemProdMat {m n : ℕ} (H₁ H₂ : Set (Matrix (Fin m) (Fin n) Bicomplex)) :
    Set (Matrix (Fin m) (Fin n) Bicomplex) :=
  { M | ∃ A ∈ H₁, ∃ B ∈ H₂, e₁ • A + e₂ • B = M }

lemma idemProdMat_def {m n : ℕ} (H₁ H₂ : Set (Matrix (Fin m) (Fin n) Bicomplex)) :
    idemProdMat H₁ H₂ = { M | ∃ A ∈ H₁, ∃ B ∈ H₂, e₁ • A + e₂ • B = M } := rfl

/-- Cartesian idempotent product $H_1 \times_e H_2 = \{e_1 A + e_2 B : A \in H_1, B \in H_2\}$ of
two subsets $H_1, H_2 \subseteq \mathbb{C}^{m \times n}$ inside $\mathbb{C}_2^{m \times n}$. -/
def idemProdComplexMat {m n : ℕ} (H₁ H₂ : Set (Matrix (Fin m) (Fin n) ℂ)) :
    Set (Matrix (Fin m) (Fin n) Bicomplex) :=
  { M | ∃ A ∈ H₁, ∃ B ∈ H₂, e₁ • embedMat A + e₂ • embedMat B = M }

lemma idemProdComplexMat_def {m n : ℕ} (H₁ H₂ : Set (Matrix (Fin m) (Fin n) ℂ)) :
    idemProdComplexMat H₁ H₂ =
      { M | ∃ A ∈ H₁, ∃ B ∈ H₂, e₁ • embedMat A + e₂ • embedMat B = M } := rfl

/-- Compatibility between `Bicomplex.idemProdMat` on embedded subsets of $\mathbb{C}^{m \times n}$
and `Bicomplex.idemProdComplexMat`. -/
theorem idemProdMat_image_embedMat {m n : ℕ} (H₁ H₂ : Set (Matrix (Fin m) (Fin n) ℂ)) :
    idemProdMat (embedMat '' H₁) (embedMat '' H₂) = idemProdComplexMat H₁ H₂ := by
  ext M
  simp [idemProdMat_def, idemProdComplexMat_def]

@[simp]
theorem mem_idemProdComplexMat_iff {m n : ℕ} {H₁ H₂ : Set (Matrix (Fin m) (Fin n) ℂ)}
    {M : Matrix (Fin m) (Fin n) Bicomplex} :
    M ∈ idemProdComplexMat H₁ H₂ ↔ matMinus M ∈ H₁ ∧ matPlus M ∈ H₂ := by
  rw [idemProdComplexMat_def]
  constructor
  · rintro ⟨A, hA, B, hB, rfl⟩
    simpa using ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    exact ⟨matMinus M, hA, matPlus M, hB, (mat_eq_e₁_smul_add_e₂_smul M).symm⟩

/-- Membership criterion for $e_1 A + e_2 B$ in `Bicomplex.idemProdComplexMat`. -/
theorem e₁_smul_add_e₂_smul_mem_idemProdComplexMat_iff {m n : ℕ}
    {H₁ H₂ : Set (Matrix (Fin m) (Fin n) ℂ)} {A B : Matrix (Fin m) (Fin n) ℂ} :
    e₁ • embedMat A + e₂ • embedMat B ∈ idemProdComplexMat H₁ H₂ ↔ A ∈ H₁ ∧ B ∈ H₂ := by
  simp

/-- The full bicomplex matrix space $\mathbb{C}_2^{m \times n}$ decomposes as
$\mathbb{C}^{m \times n} \times_e \mathbb{C}^{m \times n}$. -/
@[simp]
theorem idemProdComplexMat_univ (m n : ℕ) :
    idemProdComplexMat (Set.univ : Set (Matrix (Fin m) (Fin n) ℂ)) Set.univ = Set.univ := by
  ext M
  simp

/-- The full bicomplex matrix space $\mathbb{C}_2^{m \times n}$ equals its self-idempotent product
$\mathbb{C}_2^{m \times n} \times_e \mathbb{C}_2^{m \times n}$. -/
@[simp]
theorem idemProdMat_univ (m n : ℕ) :
    idemProdMat (Set.univ : Set (Matrix (Fin m) (Fin n) Bicomplex)) Set.univ = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun M ↦
    ⟨M, Set.mem_univ M, M, Set.mem_univ M, by rw [← add_smul, e₁_add_e₂, one_smul]⟩

end Bicomplex

end Papers.arxiv_2312_00361
