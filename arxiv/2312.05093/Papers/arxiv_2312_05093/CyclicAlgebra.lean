module

/-
Source paper attribution (adapted work):
Authors: Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Title: "Potentials for solenoidal fields using the three-dimensional φ-harmonic cyclic algebra",
arXiv:2312.05093 (v1), https://arxiv.org/abs/2312.05093.
Copyright © 2023 Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation of the
source preprint; changes were made to express definitions, statements, and proofs in Lean 4.
Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
original authors or licensors.
-/

public import Papers.arxiv_2312_05093.ThreeDimCommAlg

/-!
# The Three-Dimensional Cyclic Algebra and Nodal Plane Ideal

Formalization of the cyclic algebra $\mathbb{A}^3_1(0, 1, 0, 0, 1, 0)$, its tricomplex norm and
unit group, Proposition 1.1, and Corollary 1.1 from Section 1.1 of `arXiv:2312.05093v1`.

## Main declarations

- `Papers.arxiv_2312_05093.cyclicParams`, `Papers.arxiv_2312_05093.CyclicAlg3D`,
  `Papers.arxiv_2312_05093.e1`, `Papers.arxiv_2312_05093.e2`, `Papers.arxiv_2312_05093.e3`.
- `Papers.arxiv_2312_05093.realComplexBlockSubalgebra`,
  `Papers.arxiv_2312_05093.isConjugateMatrixSubalgebra_cyclicFirstFundRep`.
- `Papers.arxiv_2312_05093.tricomplexNorm`, `Papers.arxiv_2312_05093.tricomplexInv`,
  `Papers.arxiv_2312_05093.isUnit_iff_tricomplexNorm_ne_zero`,
  `Papers.arxiv_2312_05093.nodalPlane`, `Papers.arxiv_2312_05093.trisectorLine`,
  `Papers.arxiv_2312_05093.unitNormal`.
- `Papers.arxiv_2312_05093.nodalPlane_mul_mem_right`,
  `Papers.arxiv_2312_05093.trisectorLine_mul_mem_right`,
  `Papers.arxiv_2312_05093.mul_eq_zero_of_mem_nodalPlane_of_mem_trisectorLine`,
  `Papers.arxiv_2312_05093.mem_trisectorLine_of_mul_eq_zero`,
  `Papers.arxiv_2312_05093.exists_mul_eq_of_mem_nodalPlane`,
  `Papers.arxiv_2312_05093.existsUnique_mem_nodalPlane_mul_eq`,
  `Papers.arxiv_2312_05093.existsUnique_mem_nodalPlane_mul_eq_mul`,
  `Papers.arxiv_2312_05093.nodalIdeal`.

## Implementation notes

The unit normal to the nodal plane $\Pi$ is formalized as
`unitNormal` ($\mathbf{n} = \frac{1}{\sqrt{3}}(e_1 + e_2 + e_3)$), rather than the expression
$\frac{1}{\sqrt{3}}(e + e_1 + e_2) = \frac{1}{\sqrt{3}}(2e_1 + e_2)$ in Equation (15) of
`arXiv:2312.05093v1`, which is not orthogonal to $e_1 - e_3 \in \Pi$
(`literalUnitNormal_inner_ne_zero`) and does not lie in $\mathsf{t}$
(`literalUnitNormal_not_mem_trisectorLine`).
-/

@[expose] public section

noncomputable section

open Matrix Module Submodule
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_05093

/-! ### 2. The Three-Dimensional Cyclic Algebra $\mathbb{A}^3_1(0, 1, 0, 0, 1, 0)$ -/

/-- Six-parameter tuple `(0, 1, 0, 0, 1, 0)` defining the 3D cyclic (tricomplex) algebra
$\mathbb{A} = \mathbb{A}^3_1(0, 1, 0, 0, 1, 0)$. -/
def cyclicParams : Fin 6 → ℝ := ![0, 1, 0, 0, 1, 0]

theorem cyclicParams_def : cyclicParams = ![0, 1, 0, 0, 1, 0] := rfl

@[simp]
theorem cyclicParams_zero : cyclicParams 0 = 0 := rfl

@[simp]
theorem cyclicParams_one : cyclicParams 1 = 1 := rfl

@[simp]
theorem cyclicParams_two : cyclicParams 2 = 0 := rfl

@[simp]
theorem cyclicParams_three : cyclicParams 3 = 0 := rfl

@[simp]
theorem cyclicParams_four : cyclicParams 4 = 1 := rfl

@[simp]
theorem cyclicParams_five : cyclicParams 5 = 0 := rfl

@[simp, grind =]
theorem assocParam7_cyclicParams : assocParam7 cyclicParams = 0 := by
  rw [assocParam7_def]
  norm_num [cyclicParams]

@[simp, grind =]
theorem assocParam8_cyclicParams : assocParam8 cyclicParams = 1 := by
  rw [assocParam8_def]
  norm_num [cyclicParams]

@[simp, grind =]
theorem assocParam9_cyclicParams : assocParam9 cyclicParams = 0 := by
  rw [assocParam9_def]
  norm_num [cyclicParams]

/-- The 3D cyclic (tricomplex) algebra $\mathbb{A} = \mathbb{A}^3_1(0, 1, 0, 0, 1, 0)$. -/
abbrev CyclicAlg3D : Type := ThreeDimCommAlg1 cyclicParams

/-- First canonical basis vector $e_1 = 1 \in \mathbb{A}$. -/
abbrev e1 : CyclicAlg3D := basisElem 0

/-- Second canonical basis vector $e_2 \in \mathbb{A}$. -/
abbrev e2 : CyclicAlg3D := basisElem 1

/-- Third canonical basis vector $e_3 \in \mathbb{A}$. -/
abbrev e3 : CyclicAlg3D := basisElem 2

theorem coord_e1 (i : Fin 3) : coord i e1 = if i = 0 then 1 else 0 :=
  coord_basisElem i 0

theorem coord_e2 (i : Fin 3) : coord i e2 = if i = 1 then 1 else 0 :=
  coord_basisElem i 1

theorem coord_e3 (i : Fin 3) : coord i e3 = if i = 2 then 1 else 0 :=
  coord_basisElem i 2

@[simp]
theorem e1_eq_one : e1 = (1 : CyclicAlg3D) := rfl

@[simp]
theorem coord_one_cyclic (i : Fin 3) :
    coord i (1 : CyclicAlg3D) = if i = 0 then 1 else 0 :=
  coord_basisElem i 0

theorem e1_mul (u : CyclicAlg3D) : e1 * u = u := one_mul u

theorem mul_e1 (u : CyclicAlg3D) : u * e1 = u := mul_one u

theorem e2_mul_e2 : e2 * e2 = e3 := by
  apply ext_coord
  intro i
  fin_cases i <;> simp

theorem e2_mul_e3 : e2 * e3 = e1 := by
  apply ext_coord
  intro i
  fin_cases i <;> simp

theorem e3_mul_e2 : e3 * e2 = e1 := by
  rw [mul_comm, e2_mul_e3]

theorem e3_mul_e3 : e3 * e3 = e2 := by
  apply ext_coord
  intro i
  fin_cases i <;> simp

/-- Explicit coordinate formulas for multiplication in `CyclicAlg3D` (lines 500–509):
`(u * v)₀ = u₀v₀ + u₁v₂ + u₂v₁`, `(u * v)₁ = u₀v₁ + u₁v₀ + u₂v₂`,
`(u * v)₂ = u₀v₂ + u₁v₁ + u₂v₀`. -/
theorem coord_zero_mul_cyclic (u v : CyclicAlg3D) :
    coord 0 (u * v) = coord 0 u * coord 0 v + coord 1 u * coord 2 v + coord 2 u * coord 1 v := by
  simp only [coord_zero_mul_threeDimCommAlg1, assocParam7_cyclicParams, assocParam8_cyclicParams,
    assocParam9_cyclicParams]
  ring

theorem coord_one_mul_cyclic (u v : CyclicAlg3D) :
    coord 1 (u * v) = coord 0 u * coord 1 v + coord 1 u * coord 0 v + coord 2 u * coord 2 v := by
  simp only [coord_one_mul_threeDimCommAlg1, cyclicParams_zero, cyclicParams_two, cyclicParams_four]
  ring

theorem coord_two_mul_cyclic (u v : CyclicAlg3D) :
    coord 2 (u * v) = coord 0 u * coord 2 v + coord 1 u * coord 1 v + coord 2 u * coord 0 v := by
  simp only [coord_two_mul_threeDimCommAlg1, cyclicParams_one, cyclicParams_three,
    cyclicParams_five]
  ring

/-- Explicit matrix $R(e_1) = I_3$ in `\eqref{eq:rel}`. -/
theorem firstFundRep_e1 : firstFundRep e1 = 1 :=
  firstFundRep_threeDimCommAlg1_basisElem_zero cyclicParams

/-- Explicit cyclic permutation matrix $R(e_2)$ in `\eqref{eq:rel}`. -/
theorem firstFundRep_e2 :
    firstFundRep e2 = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
  rw [firstFundRep_threeDimCommAlg1_basisElem_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit cyclic permutation matrix $R(e_3) = R(e_2)^2$ in `\eqref{eq:rel}`. -/
theorem firstFundRep_e3 :
    firstFundRep e3 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
  rw [firstFundRep_threeDimCommAlg1_basisElem_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Representation relation $R(e_2)^3 = 1$ in `\eqref{eq:rel}`. -/
theorem firstFundRep_e2_pow_three : firstFundRep e2 ^ 3 = 1 := by
  rw [← map_pow, pow_three, e2_mul_e2, e2_mul_e3, e1_eq_one, map_one]

/-- Representation relation $R(e_3) = R(e_2)^2$ in `\eqref{eq:rel}`. -/
theorem firstFundRep_e3_eq_sq : firstFundRep e3 = firstFundRep e2 ^ 2 := by
  rw [← map_pow, sq, e2_mul_e2]

/-- Normal-form block-diagonal matrix subalgebra
$\mathbb{R} \oplus \mathbb{C} \subseteq M_3(\mathbb{R})$ spanned by matrices
$\mathrm{diag}(a, \begin{pmatrix} b & -c \\ c & b \end{pmatrix})$ (lines 384–386). -/
def realComplexBlockSubalgebra : Subalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {A | A 0 1 = 0 ∧ A 0 2 = 0 ∧ A 1 0 = 0 ∧ A 2 0 = 0 ∧
    A 1 1 = A 2 2 ∧ A 2 1 = -A 1 2}
  mul_mem' := by
    rintro A B ⟨h01, h02, h10, h20, h11, h21⟩ ⟨k01, k02, k10, k20, k11, k21⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h01, h02, h10, h20, h11, h21,
        k01, k02, k10, k20, k11, k21]; ring
  one_mem' := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  add_mem' := by
    rintro A B ⟨h01, h02, h10, h20, h11, h21⟩ ⟨k01, k02, k10, k20, k11, k21⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.add_apply] <;> linarith
  zero_mem' := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
  algebraMap_mem' r := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Conjugacy matrix $T$ diagonalizing the cyclic representation into
$\mathbb{R} \oplus \mathbb{C}$ (whose columns correspond to $v_1, v_2, v_3$). -/
private def cyclicConjMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 0], ![1, -1, Real.sqrt 3], ![1, -1, -Real.sqrt 3]]

private def cyclicConjInvMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / 3, 1 / 3, 1 / 3],
              ![1 / 3, -1 / 6, -1 / 6],
              ![0, 1 / (2 * Real.sqrt 3), -1 / (2 * Real.sqrt 3)]]

private lemma cyclicConjMat_mul_inv : cyclicConjMat * cyclicConjInvMat = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicConjMat, cyclicConjInvMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hne] <;> linarith [hs]

private lemma cyclicConjInvMat_mul : cyclicConjInvMat * cyclicConjMat = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cyclicConjMat, cyclicConjInvMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hne] <;> linarith [hs]

/-- Conjugacy of `firstFundRep.range` (the cyclic matrix algebra $\mathbb{M} = R(\mathbb{A})$)
to the block-diagonal real-plus-complex matrix subalgebra `realComplexBlockSubalgebra`
(lines 384–386). -/
theorem isConjugateMatrixSubalgebra_cyclicFirstFundRep :
    IsConjugateMatrixSubalgebra (firstFundRep (perm := 1) (p := cyclicParams)).range
      realComplexBlockSubalgebra := by
  let T : (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
    ⟨cyclicConjMat, cyclicConjInvMat, cyclicConjMat_mul_inv, cyclicConjInvMat_mul⟩
  rw [isConjugateMatrixSubalgebra_iff_mem]
  refine ⟨T, fun A ↦ ?_⟩
  have hTinv : (↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = cyclicConjInvMat := rfl
  have hTval : (T : Matrix (Fin 3) (Fin 3) ℝ) = cyclicConjMat := rfl
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hconj_e1 :
      cyclicConjInvMat * (firstFundRep e1 : Matrix (Fin 3) (Fin 3) ℝ) * cyclicConjMat = 1 := by
    rw [firstFundRep_e1, mul_one, cyclicConjInvMat_mul]
  have hconj_e2 :
      cyclicConjInvMat * (firstFundRep e2 : Matrix (Fin 3) (Fin 3) ℝ) * cyclicConjMat =
        Matrix.of ![![1, 0, 0], ![0, -1 / 2, -(Real.sqrt 3 / 2)],
          ![0, Real.sqrt 3 / 2, -1 / 2]] := by
    rw [firstFundRep_e2]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cyclicConjMat, cyclicConjInvMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hne] <;> nlinarith [hsq]
  have hconj_e3 :
      cyclicConjInvMat * (firstFundRep e3 : Matrix (Fin 3) (Fin 3) ℝ) * cyclicConjMat =
        Matrix.of ![![1, 0, 0], ![0, -1 / 2, Real.sqrt 3 / 2],
          ![0, -(Real.sqrt 3 / 2), -1 / 2]] := by
    rw [firstFundRep_e3]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cyclicConjMat, cyclicConjInvMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp [hne] <;> nlinarith [hsq]
  have hconj_basis : ∀ u : CyclicAlg3D,
      cyclicConjInvMat * (firstFundRep u : Matrix (Fin 3) (Fin 3) ℝ) * cyclicConjMat =
        Matrix.of ![![coord 0 u + coord 1 u + coord 2 u, 0, 0],
                    ![0, coord 0 u - (coord 1 u + coord 2 u) / 2,
                      -(Real.sqrt 3 / 2 * (coord 1 u - coord 2 u))],
                    ![0, Real.sqrt 3 / 2 * (coord 1 u - coord 2 u),
                      coord 0 u - (coord 1 u + coord 2 u) / 2]] := by
    intro u
    have hu : (firstFundRep u : Matrix (Fin 3) (Fin 3) ℝ) =
        coord 0 u • firstFundRep e1 + coord 1 u • firstFundRep e2 +
          coord 2 u • firstFundRep e3 := by
      conv_lhs => rw [eq_coord_smul_basisElem u]
      simp [e1, e2, e3]
    rw [hu]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      hconj_e1, hconj_e2, hconj_e3]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  constructor
  · rintro ⟨u, rfl⟩
    change (↑T⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) * (firstFundRep u) * (T : Matrix (Fin 3) (Fin 3) ℝ) ∈
      realComplexBlockSubalgebra
    rw [hTinv, hTval, hconj_basis]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [neg_neg]
  · rintro ⟨h01, h02, h10, h20, h11, h21⟩
    set a : ℝ := (cyclicConjInvMat * A * cyclicConjMat) 0 0
    set b : ℝ := (cyclicConjInvMat * A * cyclicConjMat) 1 1
    set c : ℝ := (cyclicConjInvMat * A * cyclicConjMat) 2 1
    have hB_eq : cyclicConjInvMat * A * cyclicConjMat =
        Matrix.of ![![a, 0, 0], ![0, b, -c], ![0, c, b]] := by
      ext i j
      have hB01 : (cyclicConjInvMat * A * cyclicConjMat) 0 1 = 0 := h01
      have hB02 : (cyclicConjInvMat * A * cyclicConjMat) 0 2 = 0 := h02
      have hB10 : (cyclicConjInvMat * A * cyclicConjMat) 1 0 = 0 := h10
      have hB20 : (cyclicConjInvMat * A * cyclicConjMat) 2 0 = 0 := h20
      have hB11 : (cyclicConjInvMat * A * cyclicConjMat) 1 1 =
          (cyclicConjInvMat * A * cyclicConjMat) 2 2 := h11
      have hB21 : (cyclicConjInvMat * A * cyclicConjMat) 2 1 =
          -(cyclicConjInvMat * A * cyclicConjMat) 1 2 := h21
      fin_cases i <;> fin_cases j <;> simp [a, b, c] <;> linarith
    let u : CyclicAlg3D :=
      ((a + 2 * b) / 3) • e1 +
      ((a - b) / 3 + c / Real.sqrt 3) • e2 +
      ((a - b) / 3 - c / Real.sqrt 3) • e3
    refine ⟨u, ?_⟩
    change (firstFundRep u : Matrix (Fin 3) (Fin 3) ℝ) = A
    have hconj_u :
        cyclicConjInvMat * (firstFundRep u : Matrix (Fin 3) (Fin 3) ℝ) * cyclicConjMat =
          Matrix.of ![![a, 0, 0], ![0, b, -c], ![0, c, b]] := by
      rw [hconj_basis u]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [u, e1, e2, e3] <;> field_simp [hne] <;> ring_nf
    calc (firstFundRep u : Matrix (Fin 3) (Fin 3) ℝ)
        = (cyclicConjMat * cyclicConjInvMat) * (firstFundRep u : Matrix (Fin 3) (Fin 3) ℝ) *
            (cyclicConjMat * cyclicConjInvMat) := by rw [cyclicConjMat_mul_inv, one_mul, mul_one]
      _ = cyclicConjMat *
            (cyclicConjInvMat * (firstFundRep u : Matrix (Fin 3) (Fin 3) ℝ) * cyclicConjMat) *
            cyclicConjInvMat := by simp only [mul_assoc]
      _ = cyclicConjMat * (cyclicConjInvMat * A * cyclicConjMat) * cyclicConjInvMat := by
            rw [hconj_u, ← hB_eq]
      _ = (cyclicConjMat * cyclicConjInvMat) * A * (cyclicConjMat * cyclicConjInvMat) := by
            simp only [mul_assoc]
      _ = A := by rw [cyclicConjMat_mul_inv, one_mul, mul_one]

/-- The cubic tricomplex norm
$\nu(u) = x^3 + y^3 + z^3 - 3xyz = (x + y + z)(x^2 + y^2 + z^2 - xy - yz - zx)$ on
`CyclicAlg3D` (lines 434–436). -/
def tricomplexNorm (u : CyclicAlg3D) : ℝ :=
  coord 0 u ^ 3 + coord 1 u ^ 3 + coord 2 u ^ 3 - 3 * coord 0 u * coord 1 u * coord 2 u

theorem tricomplexNorm_def (u : CyclicAlg3D) :
    tricomplexNorm u =
      coord 0 u ^ 3 + coord 1 u ^ 3 + coord 2 u ^ 3 - 3 * coord 0 u * coord 1 u * coord 2 u := rfl

/-- Factorization $\nu(u) = (x + y + z)(x^2 + y^2 + z^2 - xy - yz - zx)$ (line 435). -/
theorem tricomplexNorm_eq_mul (u : CyclicAlg3D) :
    tricomplexNorm u =
      (coord 0 u + coord 1 u + coord 2 u) *
        (coord 0 u ^ 2 + coord 1 u ^ 2 + coord 2 u ^ 2 -
          coord 0 u * coord 1 u - coord 1 u * coord 2 u - coord 2 u * coord 0 u) := by
  rw [tricomplexNorm_def]
  ring

/-- Explicit inverse candidate
$\frac{1}{\nu(u)}((x^2 - yz) e_1 + (z^2 - xy) e_2 + (y^2 - zx) e_3)$ (lines 439–445). -/
def tricomplexInv (u : CyclicAlg3D) : CyclicAlg3D :=
  (1 / tricomplexNorm u) •
    ((coord 0 u ^ 2 - coord 1 u * coord 2 u) • e1 +
     (coord 2 u ^ 2 - coord 0 u * coord 1 u) • e2 +
     (coord 1 u ^ 2 - coord 2 u * coord 0 u) • e3)

theorem tricomplexInv_def (u : CyclicAlg3D) :
    tricomplexInv u =
      (1 / tricomplexNorm u) •
        ((coord 0 u ^ 2 - coord 1 u * coord 2 u) • e1 +
         (coord 2 u ^ 2 - coord 0 u * coord 1 u) • e2 +
         (coord 1 u ^ 2 - coord 2 u * coord 0 u) • e3) := rfl

@[simp, grind =]
theorem coord_zero_tricomplexInv (u : CyclicAlg3D) :
    coord 0 (tricomplexInv u) = (coord 0 u ^ 2 - coord 1 u * coord 2 u) / tricomplexNorm u := by
  simp [tricomplexInv, e1, e2, e3]
  ring

@[simp, grind =]
theorem coord_one_tricomplexInv (u : CyclicAlg3D) :
    coord 1 (tricomplexInv u) = (coord 2 u ^ 2 - coord 0 u * coord 1 u) / tricomplexNorm u := by
  simp [tricomplexInv, e1, e2, e3]
  ring

@[simp, grind =]
theorem coord_two_tricomplexInv (u : CyclicAlg3D) :
    coord 2 (tricomplexInv u) = (coord 1 u ^ 2 - coord 2 u * coord 0 u) / tricomplexNorm u := by
  simp [tricomplexInv, e1, e2, e3]
  ring

theorem mul_tricomplexInv_eq_one {u : CyclicAlg3D} (hu : tricomplexNorm u ≠ 0) :
    u * tricomplexInv u = 1 := by
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i
  · change coord 0 (u * tricomplexInv u) = coord 0 (1 : CyclicAlg3D)
    rw [coord_zero_mul_cyclic, coord_zero_tricomplexInv, coord_one_tricomplexInv,
      coord_two_tricomplexInv, coord_one_cyclic]
    simp only [Fin.isValue, ↓reduceIte]
    field_simp [hu]
    rw [tricomplexNorm_def]
    ring
  · change coord 1 (u * tricomplexInv u) = coord 1 (1 : CyclicAlg3D)
    rw [coord_one_mul_cyclic, coord_zero_tricomplexInv, coord_one_tricomplexInv,
      coord_two_tricomplexInv, coord_one_cyclic]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    field_simp [hu]
    ring
  · change coord 2 (u * tricomplexInv u) = coord 2 (1 : CyclicAlg3D)
    rw [coord_two_mul_cyclic, coord_zero_tricomplexInv, coord_one_tricomplexInv,
      coord_two_tricomplexInv, coord_one_cyclic]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    field_simp [hu]
    ring

theorem tricomplexInv_mul_eq_one {u : CyclicAlg3D} (hu : tricomplexNorm u ≠ 0) :
    tricomplexInv u * u = 1 := by
  rw [mul_comm, mul_tricomplexInv_eq_one hu]

/-- Multiplicativity of the tricomplex norm $\nu(u \cdot v) = \nu(u) \nu(v)$. -/
theorem tricomplexNorm_mul (u v : CyclicAlg3D) :
    tricomplexNorm (u * v) = tricomplexNorm u * tricomplexNorm v := by
  simp only [tricomplexNorm_def, coord_zero_mul_cyclic, coord_one_mul_cyclic, coord_two_mul_cyclic]
  ring

@[simp]
theorem tricomplexNorm_one : tricomplexNorm (1 : CyclicAlg3D) = 1 := by
  simp [tricomplexNorm_def]

/-- Regularity characterization in `CyclicAlg3D`: $u \in \mathbb{A}^* \iff \nu(u) \neq 0$
(lines 432–437). -/
theorem isUnit_iff_tricomplexNorm_ne_zero (u : CyclicAlg3D) :
    IsUnit u ↔ tricomplexNorm u ≠ 0 := by
  constructor
  · rintro ⟨u', rfl⟩ h0
    have hmul : tricomplexNorm ((u' : CyclicAlg3D) * ↑u'⁻¹) = 1 := by simp
    rw [tricomplexNorm_mul, h0, zero_mul] at hmul
    norm_num at hmul
  · intro hu
    exact ⟨⟨u, tricomplexInv u, mul_tricomplexInv_eq_one hu, tricomplexInv_mul_eq_one hu⟩, rfl⟩

/-- The nodal plane $\Pi = \{ u \in \mathbb{A} \mid u^1 + u^2 + u^3 = 0 \}$ (`\eqref{eq:Pi}`). -/
def nodalPlane : Submodule ℝ CyclicAlg3D where
  carrier := {u | coord 0 u + coord 1 u + coord 2 u = 0}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, coord_add] at hu hv ⊢
    linarith
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, coord_smul] at hu ⊢
    calc c * coord 0 u + c * coord 1 u + c * coord 2 u =
        c * (coord 0 u + coord 1 u + coord 2 u) := by ring
      _ = 0 := by rw [hu, mul_zero]

@[simp, grind =]
theorem mem_nodalPlane_iff (u : CyclicAlg3D) :
    u ∈ nodalPlane ↔ coord 0 u + coord 1 u + coord 2 u = 0 := Iff.rfl

/-- The trisector line $\mathsf{t} = \{ u \in \mathbb{A} \mid u^1 = u^2 = u^3 \}$
(`\eqref{eq:trisector}`). -/
def trisectorLine : Submodule ℝ CyclicAlg3D where
  carrier := {u | coord 0 u = coord 1 u ∧ coord 1 u = coord 2 u}
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, coord_add] at hu hv ⊢
    exact ⟨by linarith, by linarith⟩
  zero_mem' := by simp
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, coord_smul] at hu ⊢
    exact ⟨by rw [hu.1], by rw [hu.2]⟩

@[simp, grind =]
theorem mem_trisectorLine_iff (u : CyclicAlg3D) :
    u ∈ trisectorLine ↔ coord 0 u = coord 1 u ∧ coord 1 u = coord 2 u := Iff.rfl

/-- Equivalence between the quadratic locus $x^2 + y^2 + z^2 - xy - yz - zx = 0$
(`\eqref{eq:trisector}`) and the trisector line $\mathsf{t}$. -/
theorem mem_trisectorLine_iff_quad_eq_zero (u : CyclicAlg3D) :
    u ∈ trisectorLine ↔
      coord 0 u ^ 2 + coord 1 u ^ 2 + coord 2 u ^ 2 -
        coord 0 u * coord 1 u - coord 1 u * coord 2 u - coord 2 u * coord 0 u = 0 := by
  have hid :
      2 * (coord 0 u ^ 2 + coord 1 u ^ 2 + coord 2 u ^ 2 -
        coord 0 u * coord 1 u - coord 1 u * coord 2 u - coord 2 u * coord 0 u) =
      (coord 0 u - coord 1 u) ^ 2 + (coord 1 u - coord 2 u) ^ 2 + (coord 2 u - coord 0 u) ^ 2 := by
    ring
  rw [mem_trisectorLine_iff]
  constructor
  · rintro ⟨h01, h12⟩
    nlinarith [hid]
  · intro hq
    have hsum : (coord 0 u - coord 1 u) ^ 2 + (coord 1 u - coord 2 u) ^ 2 +
        (coord 2 u - coord 0 u) ^ 2 = 0 := by linarith
    have h01 : (coord 0 u - coord 1 u) ^ 2 = 0 := by
      nlinarith [sq_nonneg (coord 1 u - coord 2 u), sq_nonneg (coord 2 u - coord 0 u)]
    have h12 : (coord 1 u - coord 2 u) ^ 2 = 0 := by
      nlinarith [sq_nonneg (coord 0 u - coord 1 u), sq_nonneg (coord 2 u - coord 0 u)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h01), sub_eq_zero.mp (sq_eq_zero_iff.mp h12)⟩

/-- Geometric regularity criterion in `CyclicAlg3D`: $u \in \mathbb{A}^* \iff u \notin \Pi \wedge
u \notin \mathsf{t}$ (lines 448–458). -/
theorem isUnit_iff_not_mem_nodalPlane_and_not_mem_trisectorLine (u : CyclicAlg3D) :
    IsUnit u ↔ u ∉ nodalPlane ∧ u ∉ trisectorLine := by
  rw [isUnit_iff_tricomplexNorm_ne_zero, tricomplexNorm_eq_mul, mul_ne_zero_iff,
    mem_nodalPlane_iff, mem_trisectorLine_iff_quad_eq_zero]

/-- Unit normal vector $\mathbf{n} = \frac{1}{\sqrt{3}}(e_1 + e_2 + e_3)$ perpendicular to $\Pi$
and spanning $\mathsf{t}$ (repaired `\eqref{eq:n}`). -/
def unitNormal : CyclicAlg3D :=
  (1 / Real.sqrt 3) • (e1 + e2 + e3)

theorem unitNormal_def : unitNormal = (1 / Real.sqrt 3) • (e1 + e2 + e3) := rfl

@[simp, grind =]
theorem coord_unitNormal (i : Fin 3) : coord i unitNormal = 1 / Real.sqrt 3 := by
  fin_cases i <;> simp [unitNormal, e1, e2, e3]

@[simp]
theorem norm_unitNormal : ‖unitNormal‖ = 1 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_eq_sum_coord]
  simp only [coord_unitNormal]
  field_simp [hne]
  linarith [hs]

theorem span_unitNormal_eq_trisectorLine : Submodule.span ℝ {unitNormal} = trisectorLine := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro u hu
    rw [Set.mem_singleton_iff.mp hu, SetLike.mem_coe, mem_trisectorLine_iff]
    simp
  · intro u hu
    rw [mem_trisectorLine_iff] at hu
    rw [Submodule.mem_span_singleton]
    refine ⟨coord 0 u * Real.sqrt 3, ?_⟩
    refine ext_coord fun i ↦ ?_
    have hne : Real.sqrt 3 ≠ 0 := by positivity
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change coord 0 ((coord 0 u * Real.sqrt 3) • unitNormal) = coord 0 u
      simp only [coord_smul, coord_unitNormal]
      field_simp [hne]
    · change coord 1 ((coord 0 u * Real.sqrt 3) • unitNormal) = coord 1 u
      simp only [coord_smul, coord_unitNormal]
      rw [← hu.1]
      field_simp [hne]
    · change coord 2 ((coord 0 u * Real.sqrt 3) • unitNormal) = coord 2 u
      simp only [coord_smul, coord_unitNormal]
      rw [← hu.2, ← hu.1]
      field_simp [hne]

theorem inner_unitNormal_eq_zero_iff (u : CyclicAlg3D) :
    inner ℝ unitNormal u = 0 ↔ u ∈ nodalPlane := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [inner_eq_sum_coord, mem_nodalPlane_iff]
  simp only [coord_unitNormal]
  have hid : (1 / Real.sqrt 3) * coord 0 u + (1 / Real.sqrt 3) * coord 1 u +
      (1 / Real.sqrt 3) * coord 2 u =
      (1 / Real.sqrt 3) * (coord 0 u + coord 1 u + coord 2 u) := by ring
  rw [hid, mul_eq_zero, or_iff_right (one_div_ne_zero hne)]

theorem inner_unitNormal_of_mem_nodalPlane {u : CyclicAlg3D} (hu : u ∈ nodalPlane) :
    inner ℝ unitNormal u = 0 :=
  (inner_unitNormal_eq_zero_iff u).mpr hu

theorem nodalPlane_eq_orthogonal_span_unitNormal :
    nodalPlane = (Submodule.span ℝ {unitNormal})ᗮ := by
  ext u
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← inner_unitNormal_eq_zero_iff,
    real_inner_comm]

theorem nodalPlane_inf_trisectorLine_eq_bot : nodalPlane ⊓ trisectorLine = ⊥ := by
  rw [eq_bot_iff]
  intro u ⟨hu1, hu2⟩
  have h1 : coord 0 u + coord 1 u + coord 2 u = 0 := (mem_nodalPlane_iff u).mp hu1
  have h2 : coord 0 u = coord 1 u ∧ coord 1 u = coord 2 u := (mem_trisectorLine_iff u).mp hu2
  rw [Submodule.mem_bot]
  apply ext_coord
  intro i
  fin_cases i <;> simp <;> linarith

/-- **Erratum 1 counterexample (`\eqref{eq:n}`, line 462)**: the literal formula
$\frac{1}{\sqrt{3}}(e + e_1 + e_2)$ (with $e = e_1$) equals $\frac{1}{\sqrt{3}}(2e_1 + e_2)$, is not
orthogonal to $e_1 - e_3 \in \Pi$, and does not belong to $\mathsf{t}$. -/
theorem literalUnitNormal_inner_ne_zero :
    e1 - e3 ∈ nodalPlane ∧
      inner ℝ ((1 / Real.sqrt 3) • (e1 + e1 + e2)) (e1 - e3) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [mem_nodalPlane_iff]
    simp [e1, e3]
  · rw [inner_eq_sum_coord]
    simp only [e1, e2, e3, coord_smul, coord_add, coord_sub, coord_basisElem]
    norm_num

theorem literalUnitNormal_not_mem_trisectorLine :
    ((1 / Real.sqrt 3) • (e1 + e1 + e2)) ∉ trisectorLine := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [mem_trisectorLine_iff]
  simp only [coord_smul, coord_add, coord_basisElem, e1, e2]
  intro h
  have h0 := congrArg (· * Real.sqrt 3) h.1
  norm_num at h0
  field_simp [hne] at h0
  linarith

/-! ### 3. Proposition 1.1 and Corollary 1.1 -/

/-- Proposition 1.1(1): if $u' \in \Pi$, then $u \cdot u' \in \Pi$ for every
$u \in \mathbb{A}$. -/
theorem nodalPlane_mul_mem_right {u' : CyclicAlg3D} (hu' : u' ∈ nodalPlane) (u : CyclicAlg3D) :
    u * u' ∈ nodalPlane := by
  rw [mem_nodalPlane_iff] at hu' ⊢
  simp only [coord_zero_mul_cyclic, coord_one_mul_cyclic, coord_two_mul_cyclic]
  calc coord 0 u * coord 0 u' + coord 1 u * coord 2 u' + coord 2 u * coord 1 u' +
        (coord 0 u * coord 1 u' + coord 1 u * coord 0 u' + coord 2 u * coord 2 u') +
        (coord 0 u * coord 2 u' + coord 1 u * coord 1 u' + coord 2 u * coord 0 u')
      = (coord 0 u + coord 1 u + coord 2 u) * (coord 0 u' + coord 1 u' + coord 2 u') := by ring
    _ = 0 := by rw [hu', mul_zero]

/-- Proposition 1.1(2): if $u' \in \mathsf{t}$, then $u \cdot u' \in \mathsf{t}$
for every $u \in \mathbb{A}$. -/
theorem trisectorLine_mul_mem_right {u' : CyclicAlg3D} (hu' : u' ∈ trisectorLine)
    (u : CyclicAlg3D) : u * u' ∈ trisectorLine := by
  rw [mem_trisectorLine_iff] at hu' ⊢
  simp only [coord_zero_mul_cyclic, coord_one_mul_cyclic, coord_two_mul_cyclic]
  rw [← hu'.2, ← hu'.1]
  exact ⟨by ring, by ring⟩

/-- Proposition 1.1(3): whenever $u \in \Pi$ and $u' \in \mathsf{t}$,
$u \cdot u' = 0$. -/
theorem mul_eq_zero_of_mem_nodalPlane_of_mem_trisectorLine
    {u u' : CyclicAlg3D} (hu : u ∈ nodalPlane) (hu' : u' ∈ trisectorLine) :
    u * u' = 0 := by
  have hmem : u * u' ∈ nodalPlane ⊓ trisectorLine :=
    ⟨by rw [mul_comm]; exact nodalPlane_mul_mem_right hu u', trisectorLine_mul_mem_right hu' u⟩
  rw [nodalPlane_inf_trisectorLine_eq_bot, Submodule.mem_bot] at hmem
  exact hmem

/-- Proposition 1.1(4): whenever $0 \neq u' \in \Pi$ and $u \cdot u' = 0$,
we have $u \in \mathsf{t}$ (generalizing the source statement by dropping $u \neq 0$). -/
theorem mem_trisectorLine_of_mul_eq_zero {u u' : CyclicAlg3D} (hu'0 : u' ≠ 0)
    (hu' : u' ∈ nodalPlane) (hmul : u * u' = 0) : u ∈ trisectorLine := by
  rw [mem_nodalPlane_iff] at hu'
  rw [mem_trisectorLine_iff]
  have h0 : coord 0 (u * u') = 0 := by rw [hmul, coord_zero]
  have h1 : coord 1 (u * u') = 0 := by rw [hmul, coord_zero]
  rw [coord_zero_mul_cyclic] at h0
  rw [coord_one_mul_cyclic] at h1
  have hu'2 : coord 2 u' = -(coord 0 u' + coord 1 u') := by linarith
  have hq : coord 0 u' ^ 2 + coord 1 u' ^ 2 + coord 2 u' ^ 2 ≠ 0 := by
    intro hsq
    apply hu'0
    refine ext_coord fun i ↦ ?_
    have h0sq : coord 0 u' ^ 2 = 0 :=
      by nlinarith [sq_nonneg (coord 1 u'), sq_nonneg (coord 2 u')]
    have h1sq : coord 1 u' ^ 2 = 0 :=
      by nlinarith [sq_nonneg (coord 0 u'), sq_nonneg (coord 2 u')]
    have h2sq : coord 2 u' ^ 2 = 0 :=
      by nlinarith [sq_nonneg (coord 0 u'), sq_nonneg (coord 1 u')]
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact sq_eq_zero_iff.mp h0sq
    · exact sq_eq_zero_iff.mp h1sq
    · exact sq_eq_zero_iff.mp h2sq
  have hq' : (coord 0 u') ^ 2 + coord 0 u' * coord 1 u' + (coord 1 u') ^ 2 ≠ 0 := by
    have hid : 2 * ((coord 0 u') ^ 2 + coord 0 u' * coord 1 u' + (coord 1 u') ^ 2) =
        coord 0 u' ^ 2 + coord 1 u' ^ 2 + coord 2 u' ^ 2 := by
      rw [hu'2]
      ring
    intro h0'
    apply hq
    linarith
  have hlin1 : (coord 0 u' + coord 1 u') * (coord 1 u - coord 0 u) -
      coord 1 u' * (coord 2 u - coord 0 u) = 0 := by
    calc (coord 0 u' + coord 1 u') * (coord 1 u - coord 0 u) -
            coord 1 u' * (coord 2 u - coord 0 u)
        = -(coord 0 u * coord 0 u' + coord 1 u * (-(coord 0 u' + coord 1 u')) +
            coord 2 u * coord 1 u') := by ring
      _ = 0 := by rw [← hu'2, h0, neg_zero]
  have hlin2 : coord 0 u' * (coord 1 u - coord 0 u) -
      (coord 0 u' + coord 1 u') * (coord 2 u - coord 0 u) = 0 := by
    calc coord 0 u' * (coord 1 u - coord 0 u) -
            (coord 0 u' + coord 1 u') * (coord 2 u - coord 0 u)
        = coord 0 u * coord 1 u' + coord 1 u * coord 0 u' +
            coord 2 u * (-(coord 0 u' + coord 1 u')) := by ring
      _ = 0 := by rw [← hu'2, h1]
  have hdet1 : ((coord 0 u') ^ 2 + coord 0 u' * coord 1 u' + (coord 1 u') ^ 2) *
      (coord 1 u - coord 0 u) = 0 := by
    calc ((coord 0 u') ^ 2 + coord 0 u' * coord 1 u' + (coord 1 u') ^ 2) *
            (coord 1 u - coord 0 u)
        = (coord 0 u' + coord 1 u') *
              ((coord 0 u' + coord 1 u') * (coord 1 u - coord 0 u) -
                coord 1 u' * (coord 2 u - coord 0 u)) -
            coord 1 u' *
              (coord 0 u' * (coord 1 u - coord 0 u) -
                (coord 0 u' + coord 1 u') * (coord 2 u - coord 0 u)) := by ring
      _ = 0 := by rw [hlin1, hlin2, mul_zero, mul_zero, sub_zero]
  have h10 : coord 1 u = coord 0 u := sub_eq_zero.mp ((mul_eq_zero.mp hdet1).resolve_left hq')
  have hdet2 : ((coord 0 u') ^ 2 + coord 0 u' * coord 1 u' + (coord 1 u') ^ 2) *
      (coord 2 u - coord 0 u) = 0 := by
    calc ((coord 0 u') ^ 2 + coord 0 u' * coord 1 u' + (coord 1 u') ^ 2) *
            (coord 2 u - coord 0 u)
        = coord 0 u' *
              ((coord 0 u' + coord 1 u') * (coord 1 u - coord 0 u) -
                coord 1 u' * (coord 2 u - coord 0 u)) -
            (coord 0 u' + coord 1 u') *
              (coord 0 u' * (coord 1 u - coord 0 u) -
                (coord 0 u' + coord 1 u') * (coord 2 u - coord 0 u)) := by ring
      _ = 0 := by rw [hlin1, hlin2, mul_zero, mul_zero, sub_zero]
  have h20 : coord 2 u = coord 0 u := sub_eq_zero.mp ((mul_eq_zero.mp hdet2).resolve_left hq')
  exact ⟨h10.symm, by rw [h10, h20]⟩

/-- Explicit witness for the unique solution $\omega \in \Pi$ to $\omega \cdot u' = \mu$ for
$0 \neq u' \in \Pi$ and $\mu \in \Pi$. -/
private def nodalDiv (u' μ : CyclicAlg3D) : CyclicAlg3D :=
  let d := 3 * (coord 0 u' ^ 2 + coord 0 u' * coord 1 u' + coord 1 u' ^ 2)
  ((coord 0 u' * (2 * coord 0 μ + coord 1 μ) + coord 1 u' * (coord 0 μ + 2 * coord 1 μ)) / d) • e1 +
    ((coord 0 u' * (coord 1 μ - coord 0 μ) +
      coord 1 u' * (-2 * coord 0 μ - coord 1 μ)) / d) • e2 +
    ((coord 0 u' * (-coord 0 μ - 2 * coord 1 μ) + coord 1 u' * (coord 0 μ - coord 1 μ)) / d) • e3

private lemma nodalDiv_spec {u' μ : CyclicAlg3D} (hu'0 : u' ≠ 0) (hu' : u' ∈ nodalPlane)
    (hμ : μ ∈ nodalPlane) : nodalDiv u' μ ∈ nodalPlane ∧ nodalDiv u' μ * u' = μ := by
  rw [mem_nodalPlane_iff] at hu' hμ
  have hq : coord 0 u' ^ 2 + coord 0 u' * coord 1 u' + coord 1 u' ^ 2 ≠ 0 := by
    have hid : 2 * (coord 0 u' ^ 2 + coord 0 u' * coord 1 u' + coord 1 u' ^ 2) =
        coord 0 u' ^ 2 + coord 1 u' ^ 2 + coord 2 u' ^ 2 := by
      have h2' : coord 2 u' = -(coord 0 u' + coord 1 u') := by linarith
      rw [h2']
      ring
    intro h0
    apply hu'0
    refine ext_coord fun i ↦ ?_
    have hsum : coord 0 u' ^ 2 + coord 1 u' ^ 2 + coord 2 u' ^ 2 = 0 := by linarith
    have h0sq : coord 0 u' ^ 2 = 0 :=
      by nlinarith [sq_nonneg (coord 1 u'), sq_nonneg (coord 2 u')]
    have h1sq : coord 1 u' ^ 2 = 0 :=
      by nlinarith [sq_nonneg (coord 0 u'), sq_nonneg (coord 2 u')]
    have h2sq : coord 2 u' ^ 2 = 0 :=
      by nlinarith [sq_nonneg (coord 0 u'), sq_nonneg (coord 1 u')]
    rcases i with ⟨i, hi⟩
    interval_cases i
    · exact sq_eq_zero_iff.mp h0sq
    · exact sq_eq_zero_iff.mp h1sq
    · exact sq_eq_zero_iff.mp h2sq
  have hq3 : 3 * (coord 0 u' ^ 2 + coord 0 u' * coord 1 u' + coord 1 u' ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) hq
  have hu'2 : coord 2 u' = -(coord 0 u' + coord 1 u') := by linarith
  have hμ2 : coord 2 μ = -(coord 0 μ + coord 1 μ) := by linarith
  refine ⟨?_, ?_⟩
  · rw [mem_nodalPlane_iff]
    simp only [nodalDiv, e1, e2, e3, coord_add, coord_smul, coord_basisElem,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
    field_simp [hq3]
    ring
  · refine ext_coord fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change coord 0 (nodalDiv u' μ * u') = coord 0 μ
      rw [coord_zero_mul_cyclic]
      simp only [nodalDiv, e1, e2, e3, coord_add, coord_smul, coord_basisElem,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
      rw [hu'2]
      set d := coord 0 u' ^ 2 + coord 0 u' * coord 1 u' + coord 1 u' ^ 2
      have hd3 : 3 * d ≠ 0 := hq3
      calc _ = (3 * d * coord 0 μ) / (3 * d) := by ring
        _ = coord 0 μ := by rw [mul_div_cancel_left₀ _ hd3]
    · change coord 1 (nodalDiv u' μ * u') = coord 1 μ
      rw [coord_one_mul_cyclic]
      simp only [nodalDiv, e1, e2, e3, coord_add, coord_smul, coord_basisElem,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
      rw [hu'2]
      set d := coord 0 u' ^ 2 + coord 0 u' * coord 1 u' + coord 1 u' ^ 2
      have hd3 : 3 * d ≠ 0 := hq3
      calc _ = (3 * d * coord 1 μ) / (3 * d) := by ring
        _ = coord 1 μ := by rw [mul_div_cancel_left₀ _ hd3]
    · change coord 2 (nodalDiv u' μ * u') = coord 2 μ
      rw [coord_two_mul_cyclic]
      simp only [nodalDiv, e1, e2, e3, coord_add, coord_smul, coord_basisElem,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
      rw [hu'2, hμ2]
      set d := coord 0 u' ^ 2 + coord 0 u' * coord 1 u' + coord 1 u' ^ 2
      have hd3 : 3 * d ≠ 0 := hq3
      calc _ = (3 * d * (-(coord 0 μ + coord 1 μ))) / (3 * d) := by ring
        _ = -(coord 0 μ + coord 1 μ) := by rw [mul_div_cancel_left₀ _ hd3]

/-- Proposition 1.1(5), existence in $\mathbb{A}$: for any
$u', \mu \in \Pi$ with $u' \neq 0$, there exists $\omega \in \mathbb{A}$ with
$\omega \cdot u' = \mu$ (generalizing the source statement by dropping $\mu \neq 0$). -/
theorem exists_mul_eq_of_mem_nodalPlane {u' μ : CyclicAlg3D} (hu' : u' ∈ nodalPlane)
    (hμ : μ ∈ nodalPlane) (hu'0 : u' ≠ 0) :
    ∃ ω : CyclicAlg3D, ω * u' = μ :=
  ⟨nodalDiv u' μ, (nodalDiv_spec hu'0 hu' hμ).2⟩

/-- Proposition 1.1(5), uniqueness in $\Pi$: for any $u', \mu \in \Pi$ with
$u' \neq 0$, there exists a unique $\omega \in \Pi$ such that $\omega \cdot u' = \mu$
(generalizing the source statement by dropping $\mu \neq 0$). -/
theorem existsUnique_mem_nodalPlane_mul_eq {u' μ : CyclicAlg3D} (hu' : u' ∈ nodalPlane)
    (hμ : μ ∈ nodalPlane) (hu'0 : u' ≠ 0) :
    ∃! ω : CyclicAlg3D, ω ∈ nodalPlane ∧ ω * u' = μ := by
  refine ⟨nodalDiv u' μ, nodalDiv_spec hu'0 hu' hμ, ?_⟩
  rintro ω' ⟨hω', hmul'⟩
  have hdiff_mem : ω' - nodalDiv u' μ ∈ nodalPlane :=
    nodalPlane.sub_mem hω' (nodalDiv_spec hu'0 hu' hμ).1
  have hdiff_mul : (ω' - nodalDiv u' μ) * u' = 0 := by
    rw [sub_mul, hmul', (nodalDiv_spec hu'0 hu' hμ).2, sub_self]
  have ht : ω' - nodalDiv u' μ ∈ trisectorLine :=
    mem_trisectorLine_of_mul_eq_zero hu'0 hu' hdiff_mul
  have hbot : ω' - nodalDiv u' μ ∈ nodalPlane ⊓ trisectorLine := ⟨hdiff_mem, ht⟩
  rwa [nodalPlane_inf_trisectorLine_eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot

/-- Proposition 1.1(6): for any $0 \neq u' \in \Pi$ and any $u \in \mathbb{A}$,
there exists a unique $\omega \in \Pi$ such that $\omega \cdot u' = u \cdot u'$
(generalizing the source statement from $u \in \mathbb{A} \setminus \mathsf{t}$ to all
$u \in \mathbb{A}$). -/
theorem existsUnique_mem_nodalPlane_mul_eq_mul {u' : CyclicAlg3D} (hu'0 : u' ≠ 0)
    (hu' : u' ∈ nodalPlane) (u : CyclicAlg3D) :
    ∃! ω : CyclicAlg3D, ω ∈ nodalPlane ∧ ω * u' = u * u' :=
  existsUnique_mem_nodalPlane_mul_eq hu' (nodalPlane_mul_mem_right hu' u) hu'0

/-- Corollary 1.1 (lines 604–606): the nodal plane $\Pi$ is an ideal of $\mathbb{A}$. -/
def nodalIdeal : Ideal CyclicAlg3D where
  __ := nodalPlane
  smul_mem' u {v} hv := by
    change u * v ∈ nodalPlane
    exact nodalPlane_mul_mem_right hv u

@[simp, grind =]
theorem mem_nodalIdeal_iff (u : CyclicAlg3D) : u ∈ nodalIdeal ↔ u ∈ nodalPlane := Iff.rfl

end Papers.arxiv_2312_05093
