module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kate Howell, Rongwei Yang, "The
   characteristic polynomial of projections", arXiv:2306.12613,
   https://arxiv.org/abs/2306.12613, DOI: https://doi.org/10.1016/j.laa.2023.10.003. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ProcesiUnitary
public import PaperLib.LinearAlgebra.Charpoly.PlemeljSmithies
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Multivariable Characteristic Polynomials of Matrix Pencils and Cofactor Generating Identities

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the introductory
definitions, invariant-subspace and linear-factor observations, Plemelj–Smithies expansions, and
cofactor differential identities in Section 1 and Section 2 of Kate Howell and Rongwei Yang,
*The Characteristic Polynomial of Projections* (`main.tex`,
lines 117–206).

Given a finite family `A : ι → Matrix m m R` of square matrices of equal size, we construct:

1. **Homogeneous and inhomogeneous linear pencils and the multivariable characteristic polynomial**:
   `linearPencilHomog` ($A_*(z') = \sum_i z_i A_i$), `univLinearPencilHomog`,
   `linearPencil` ($A(z) = z_0 I + \sum_i z_i A_i$ over `MvPolynomial (Option ι) R`), and
   `jointCharpoly` ($Q_A(z) = \det A(z)$), together with evaluation, polynomial-identity
   extensionality over infinite integral domains, variable-renaming, index-reindexing,
   transposition, unit-conjugation, simultaneous unitary similarity invariance, block-triangular
   multiplicativity, `degreeOf none` and `totalDegree` equal to `Fintype.card m`, and affine
   pencil transformations $A_i \mapsto a A_i + b I$.
2. **Introductory algebraic observations on `jointCharpoly`**:
   irreducibility of `jointCharpoly A` rules out proper nonzero common invariant subspaces
   (`eq_bot_or_eq_top_of_irreducible_jointCharpoly`), and any monic linear divisor
   $z_0 + \sum_i \mu_i z_i \mid Q_A(z)$ forces each $\mu_j$ to be an eigenvalue of $A_j$
   (`hasEigenvalue_of_linear_dvd_jointCharpoly`).
3. **Plemelj–Smithies expansion and spectral invariance**:
   bridge via `MvPolynomial.optionEquivLeft` identifying `jointCharpoly A` with the univariate
   characteristic polynomial `(-univLinearPencilHomog A).charpoly`, invariance of
   `(linearPencilHomog A z').charpoly`, root multisets `(linearPencilHomog A z').charpoly.roots`,
   and componentwise spectra `spectrum R (A j)` whenever `jointCharpoly A = jointCharpoly B`.
4. **Homogeneous coefficient polynomials $q_r(z')$ and low-order trace formulas**:
   `jointCharpolyCoeff`, agreement with `Matrix.plemeljCoeff (univLinearPencilHomog A) r`
   over commutative `ℚ`-algebras, the $z_0$-expansion of `jointCharpoly A`, coefficient invariance
   under equality of `jointCharpoly`, explicit linear and quadratic formulas for $q_1$ and $q_2$,
   and recovery of `(A j).trace` and `(A i * A j).trace` from `jointCharpoly A`.
5. **Cofactor Laplace, Fréchet/Jacobi differential, and partial-derivative generating formulas**:
   row and column Laplace expansions along `Matrix.cofactor`, Fréchet differential formulas
   `fderiv 𝕜 det M H = (M.cofactorᵀ * H).trace = ∑ i, ∑ j, M.cofactor i j * H i j`, entrywise
   partial derivatives `HasDerivAt`, Jacobi's invertible determinant derivative formula, the formal
   $z_0$-derivative identity
   `MvPolynomial.pderiv none (jointCharpoly A) = (linearPencil A).cofactor.trace`,
   and the iterated $z_0$-derivative formula expressing $q_{|m| - r}(z')$ from
   `(linearPencil A).cofactor.trace`.
6. **Non-vacuity witness**:
   a concrete non-commuting pair of $2 \times 2$ orthogonal projection matrices over `ℂ` in generic
   position verifying all main identities simultaneously.

## Main declarations

* `linearPencilHomog`, `linearPencilHomog_def`, `univLinearPencilHomog`,
  `univLinearPencilHomog_def`, `linearPencil`, `linearPencil_def`,
  `jointCharpoly`, `jointCharpoly_def`
* `eval_jointCharpoly`, `eval_jointCharpoly_option`,
  `jointCharpoly_eq_iff_forall_eval`, `jointCharpoly_comp_equiv`,
  `rename_option_map_jointCharpoly`, `jointCharpoly_reindex`,
  `jointCharpoly_transpose`, `jointCharpoly_conj_units`,
  `jointCharpoly_eq_of_areUnitarilySimilarFamily`,
  `jointCharpoly_fromBlocks_zero_right`, `jointCharpoly_fromBlocks_zero_left`,
  `jointCharpoly_fromBlocks_zero`, `optionEquivLeft_jointCharpoly`,
  `degreeOf_none_jointCharpoly`, `totalDegree_jointCharpoly`,
  `jointCharpoly_smul_add_one`, `jointCharpoly_smul_add_one_eq_iff`,
  `jointCharpoly_two_smul_sub_one_eq_iff`, `jointCharpoly_one_sub`,
  `jointCharpoly_one_sub_eq_iff`
* `eq_bot_or_eq_top_of_irreducible_jointCharpoly`,
  `hasEigenvalue_of_linear_dvd_jointCharpoly`
* `eval_jointCharpoly_eq_sum_plemeljCoeff`,
  `charpoly_linearPencilHomog_eq_of_jointCharpoly_eq`,
  `roots_charpoly_linearPencilHomog_eq_of_jointCharpoly_eq`,
  `spectrum_eq_of_jointCharpoly_eq`
* `jointCharpolyCoeff`, `jointCharpolyCoeff_def`,
  `jointCharpolyCoeff_eq_plemeljCoeff`, `jointCharpoly_eq_sum_jointCharpolyCoeff`,
  `jointCharpolyCoeff_eq_of_jointCharpoly_eq`, `jointCharpolyCoeff_one`,
  `coeff_single_jointCharpolyCoeff_one`, `trace_eq_of_jointCharpoly_eq`,
  `two_smul_jointCharpolyCoeff_two`, `jointCharpolyCoeff_two`,
  `coeff_single_add_single_jointCharpolyCoeff_two`,
  `coeff_single_two_jointCharpolyCoeff_two`, `trace_mul_eq_of_jointCharpoly_eq`
* `sum_mul_cofactor_eq_det`, `sum_cofactor_mul_eq_det`,
  `fderiv_det_eq_trace_cofactor_transpose_mul`, `fderiv_det_eq_sum_cofactor_mul`,
  `hasDerivAt_det_add_smul_single`, `hasDerivAt_det_update_entry`,
  `fderiv_det_eq_det_mul_trace_inv_mul`, `pderiv_none_jointCharpoly`,
  `factorial_smul_jointCharpolyCoeff_sub`,
  `jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor`,
  `jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor_of_le_pred`
* `noncommutingProjPair`, `noncommutingProjPair_witness`

## Source correspondence

Coverage of `main.tex` Section 1 (`lines 117–139`) and Section 2
(`lines 140–206`):
* Section 1 (`Introduction`):
  - Definition 1.1 (`lines 122–123`): `linearPencilHomog`, `univLinearPencilHomog`,
    `linearPencil`, `jointCharpoly`, `eval_jointCharpoly`.
  - Irreducibility vs. common invariant subspaces (`line 124`):
    `eq_bot_or_eq_top_of_irreducible_jointCharpoly`.
  - Linear divisor $z_0 + \sum_i \lambda_i z_i \mid Q_A(z)$ implies $\lambda_j$ is an eigenvalue
    of $A_j$ (`line 124`): `hasEigenvalue_of_linear_dvd_jointCharpoly`.
* Section 2 (`Preliminaries`):
  - Equations (2.1)–(2.2) (`\label{wedgeA}`, `\label{cpexpand}`, `lines 142–156`):
    `Matrix.plemeljMatrix` and `Matrix.plemeljCoeff` (imported from
    `PaperLib.LinearAlgebra.Charpoly.PlemeljSmithies`), together with
    `eval_jointCharpoly_eq_sum_plemeljCoeff` and `optionEquivLeft_jointCharpoly`.
  - Proposition 2.1 (`\label{eigen}`, `lines 157–161`):
    `charpoly_linearPencilHomog_eq_of_jointCharpoly_eq`,
    `roots_charpoly_linearPencilHomog_eq_of_jointCharpoly_eq`,
    `spectrum_eq_of_jointCharpoly_eq`.
  - Equation (2.3) (`\label{Q_A}`, `lines 162–166`):
    `jointCharpolyCoeff`, `jointCharpolyCoeff_eq_plemeljCoeff`,
    `jointCharpoly_eq_sum_jointCharpolyCoeff`,
    `jointCharpolyCoeff_eq_of_jointCharpoly_eq`.
  - Lemma 2.2 (`\label{q1,q2}`, `lines 167–173`):
    `jointCharpolyCoeff_one`, `two_smul_jointCharpolyCoeff_two`,
    `jointCharpolyCoeff_two`.
  - Equation (2.4) (`\label{cofactor}`, `lines 175–177`):
    `sum_mul_cofactor_eq_det`, `sum_cofactor_mul_eq_det`.
  - Entrywise determinant derivative and Equation (2.5) (`\label{ddet}`, `lines 178–185`):
    `hasDerivAt_det_add_smul_single`, `hasDerivAt_det_update_entry`,
    `fderiv_det_eq_sum_cofactor_mul`, `fderiv_det_eq_trace_cofactor_transpose_mul`.
  - Equation (2.6) (`\label{jacobi}`, `lines 186–189`):
    `fderiv_det_eq_det_mul_trace_inv_mul`.
  - Proposition 2.3 and Equation (2.7) (`\label{dmdet}`, `lines 192–204`):
    `pderiv_none_jointCharpoly`, `factorial_smul_jointCharpolyCoeff_sub`,
    `jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor`,
    `jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor_of_le_pred`.

## Formalization notes

* In Equation (2.5) (`\label{ddet}`, `line 184`), the summation upper bound is written $n$ instead
  of the matrix size $k$ ($A \in M_k(\mathbb{C})$); `fderiv_det_eq_sum_cofactor_mul` sums
  over the matrix index type `m`.
* In `line 191`, the prose introduces Proposition 2.3 as describing $q_1, \dots, q_k$, whereas the
  displayed range $1 \le m \le k - 1$ in Proposition 2.3 (`line 193`) covers $q_1, \dots, q_{k-1}$
  (and $m = k$ additionally yields $q_0 = 1$, while $q_k(z') = \det A_*(z')$ requires $m = 0$
  without differentiating $\mathrm{tr}\, C_A(z)$). We formalize both $1 \le r \le |m|$
  (`jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor`) and the exact paper range
  $1 \le r \le |m| - 1$
  (`jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor_of_le_pred`).
-/

@[expose] public section

namespace Papers.arxiv_2306_12613

open Matrix
open scoped Matrix Matrix.Norms.Operator ComplexConjugate

/-! ### 1. Homogeneous and inhomogeneous linear pencils -/

section LinearPencilHomogSemiring

variable {ι κ m n R : Type*} [Fintype ι] [Semiring R]

/-- The homogeneous multiparameter linear pencil $A_*(z') = \sum_{i \in \iota} z'_i A_i$ associated
to an indexed family `A : ι → Matrix m m R` and scalar weights `z' : ι → R`. -/
def linearPencilHomog (A : ι → Matrix m m R) (z' : ι → R) : Matrix m m R :=
  ∑ i, z' i • A i

/-- Definitional expansion of `linearPencilHomog`. -/
theorem linearPencilHomog_def (A : ι → Matrix m m R) (z' : ι → R) :
    linearPencilHomog A z' = ∑ i, z' i • A i := rfl

@[simp, grind =]
theorem linearPencilHomog_apply (A : ι → Matrix m m R) (z' : ι → R) (r c : m) :
    linearPencilHomog A z' r c = ∑ i, z' i * A i r c := by
  rw [linearPencilHomog_def, Matrix.sum_apply]; simp

@[simp, grind =]
theorem linearPencilHomog_zero_right (A : ι → Matrix m m R) : linearPencilHomog A 0 = 0 := by
  simp [linearPencilHomog_def]

@[simp, grind =]
theorem linearPencilHomog_zero_left (z' : ι → R) :
    linearPencilHomog (0 : ι → Matrix m m R) z' = 0 := by
  simp [linearPencilHomog_def]

@[simp, grind =]
theorem linearPencilHomog_single [DecidableEq ι] (A : ι → Matrix m m R) (i : ι) (c : R) :
    linearPencilHomog A (Pi.single i c) = c • A i := by
  rw [linearPencilHomog_def, Fintype.sum_eq_single i] <;> simp +contextual

@[simp, grind =]
theorem linearPencilHomog_add_right (A : ι → Matrix m m R) (z₁ z₂ : ι → R) :
    linearPencilHomog A (z₁ + z₂) = linearPencilHomog A z₁ + linearPencilHomog A z₂ := by
  simp [linearPencilHomog_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =]
theorem linearPencilHomog_add_left (A B : ι → Matrix m m R) (z' : ι → R) :
    linearPencilHomog (A + B) z' = linearPencilHomog A z' + linearPencilHomog B z' := by
  simp [linearPencilHomog_def, smul_add, Finset.sum_add_distrib]

/-- `linearPencilHomog` commutes with simultaneous row and column reindexing. -/
theorem linearPencilHomog_reindex (A : ι → Matrix m m R) (e : m ≃ n) (z' : ι → R) :
    linearPencilHomog (fun i ↦ (A i).reindex e e) z' = (linearPencilHomog A z').reindex e e := by
  ext r c : 1; simp [linearPencilHomog_apply]

@[simp]
theorem linearPencilHomog_submatrix (A : ι → Matrix m m R) (r_map c_map : n → m) (z' : ι → R) :
    linearPencilHomog (fun i ↦ (A i).submatrix r_map c_map) z' =
      (linearPencilHomog A z').submatrix r_map c_map := by
  ext r c : 1; simp [linearPencilHomog_apply]

@[simp, grind =]
theorem linearPencilHomog_comp_equiv [Fintype κ] (A : ι → Matrix m m R) (σ : κ ≃ ι)
    (z' : κ → R) :
    linearPencilHomog (A ∘ σ) z' = linearPencilHomog A (z' ∘ σ.symm) := by
  rw [linearPencilHomog_def, linearPencilHomog_def, ← Equiv.sum_comp σ]; simp

end LinearPencilHomogSemiring

section LinearPencilHomogCommSemiring

variable {ι m n R : Type*} [Fintype ι] [CommSemiring R]

@[simp, grind =]
theorem linearPencilHomog_smul_right (A : ι → Matrix m m R) (c : R) (z' : ι → R) :
    linearPencilHomog A (c • z') = c • linearPencilHomog A z' := by
  simp [linearPencilHomog_def, mul_smul, Finset.smul_sum]

@[simp, grind =]
theorem linearPencilHomog_smul_left (c : R) (A : ι → Matrix m m R) (z' : ι → R) :
    linearPencilHomog (c • A) z' = c • linearPencilHomog A z' := by
  rw [linearPencilHomog_def, linearPencilHomog_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.smul_apply, smul_comm]

@[simp]
theorem linearPencilHomog_transpose (A : ι → Matrix m m R) (z' : ι → R) :
    linearPencilHomog (fun i ↦ (A i)ᵀ) z' = (linearPencilHomog A z')ᵀ := by
  ext r c : 1; simp [linearPencilHomog_apply]

/-- Bimultiplication naturality of `linearPencilHomog` for outer factors `P : Matrix n m R`
and `Q : Matrix m n R`. -/
theorem linearPencilHomog_conj [Fintype m] (P : Matrix n m R) (A : ι → Matrix m m R)
    (Q : Matrix m n R) (z' : ι → R) :
    linearPencilHomog (fun i ↦ P * A i * Q) z' = P * linearPencilHomog A z' * Q := by
  rw [linearPencilHomog_def, linearPencilHomog_def, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem linearPencilHomog_conj_units [Fintype m] [DecidableEq m] (U : (Matrix m m R)ˣ)
    (A : ι → Matrix m m R) (z' : ι → R) :
    linearPencilHomog (fun i ↦ U.val * A i * U⁻¹.val) z' =
      U.val * linearPencilHomog A z' * U⁻¹.val :=
  linearPencilHomog_conj U.val A U⁻¹.val z'

end LinearPencilHomogCommSemiring

section LinearPencilHomogRing

variable {ι m R : Type*} [Fintype ι] [Ring R]

@[simp, grind =]
theorem linearPencilHomog_neg_right (A : ι → Matrix m m R) (z' : ι → R) :
    linearPencilHomog A (-z') = -linearPencilHomog A z' := by simp [linearPencilHomog_def]

@[simp, grind =]
theorem linearPencilHomog_neg_left (A : ι → Matrix m m R) (z' : ι → R) :
    linearPencilHomog (-A) z' = -linearPencilHomog A z' := by simp [linearPencilHomog_def]

end LinearPencilHomogRing

section UnivLinearPencil

variable {ι m R : Type*} [Fintype ι] [CommSemiring R]

/-- The universal homogeneous linear pencil $\sum_{i \in \iota} X_i A_i$ with entries in
`MvPolynomial ι R`. -/
noncomputable def univLinearPencilHomog (A : ι → Matrix m m R) :
    Matrix m m (MvPolynomial ι R) :=
  ∑ i, (MvPolynomial.X i : MvPolynomial ι R) • (A i).map MvPolynomial.C

/-- Definitional expansion of `univLinearPencilHomog`. -/
theorem univLinearPencilHomog_def (A : ι → Matrix m m R) :
    univLinearPencilHomog A =
      ∑ i, (MvPolynomial.X i : MvPolynomial ι R) • (A i).map MvPolynomial.C := rfl

@[simp, grind =]
theorem univLinearPencilHomog_apply (A : ι → Matrix m m R) (r c : m) :
    univLinearPencilHomog A r c = ∑ i, MvPolynomial.X i * MvPolynomial.C (A i r c) := by
  rw [univLinearPencilHomog_def, Matrix.sum_apply]; simp

@[simp, grind =]
theorem map_eval_univLinearPencilHomog (A : ι → Matrix m m R) (z' : ι → R) :
    (univLinearPencilHomog A).map (MvPolynomial.eval z') = linearPencilHomog A z' := by
  ext r c : 1; simp [map_sum]

/-- The inhomogeneous multiparameter linear pencil
$A(z) = X_{\mathrm{none}} I + \sum_{i \in \iota} X_{\mathrm{some}\, i} A_i$ with entries in
`MvPolynomial (Option ι) R`, where `none` represents $z_0$ and `some i` represents $z_i$. -/
noncomputable def linearPencil [DecidableEq m] (A : ι → Matrix m m R) :
    Matrix m m (MvPolynomial (Option ι) R) :=
  (MvPolynomial.X none : MvPolynomial (Option ι) R) • 1 +
    ∑ i, (MvPolynomial.X (some i) : MvPolynomial (Option ι) R) • (A i).map MvPolynomial.C

/-- Definitional expansion of `linearPencil`. -/
theorem linearPencil_def [DecidableEq m] (A : ι → Matrix m m R) :
    linearPencil A =
      (MvPolynomial.X none : MvPolynomial (Option ι) R) • 1 +
        ∑ i, (MvPolynomial.X (some i) : MvPolynomial (Option ι) R) • (A i).map MvPolynomial.C :=
  rfl

@[simp, grind =]
theorem linearPencil_apply [DecidableEq m] (A : ι → Matrix m m R) (r c : m) :
    linearPencil A r c =
      (if r = c then MvPolynomial.X none else 0) +
        ∑ i, MvPolynomial.X (some i) * MvPolynomial.C (A i r c) := by
  rw [linearPencil_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply]
  simp

/-- Decomposition of `linearPencil A` into `X none • 1` plus `univLinearPencilHomog A`
renamed along `Option.some`. -/
theorem linearPencil_eq_add_map_rename [DecidableEq m] (A : ι → Matrix m m R) :
    linearPencil A =
      (MvPolynomial.X none : MvPolynomial (Option ι) R) • 1 +
        (univLinearPencilHomog A).map (MvPolynomial.rename some) := by
  ext r c : 1
  by_cases hrc : r = c <;> simp [hrc, map_sum]

@[simp, grind =]
theorem map_eval_linearPencil [DecidableEq m] (A : ι → Matrix m m R) (z₀ : R) (z' : ι → R) :
    (linearPencil A).map (MvPolynomial.eval (Option.elim' z₀ z')) =
      z₀ • 1 + linearPencilHomog A z' := by
  ext r c : 1
  by_cases hrc : r = c <;> simp [hrc, map_sum]

@[simp]
theorem map_eval_option_elim_linearPencil [DecidableEq m] (A : ι → Matrix m m R) (z₀ : R)
    (z' : ι → R) :
    (linearPencil A).map (MvPolynomial.eval (fun o ↦ Option.elim o z₀ z')) =
      z₀ • 1 + linearPencilHomog A z' := by
  rw [show (fun o ↦ Option.elim o z₀ z') = Option.elim' z₀ z' from
    funext fun o ↦ (Option.elim'_eq_elim z₀ z' o).symm]
  exact map_eval_linearPencil A z₀ z'

end UnivLinearPencil

/-! ### 2. Multivariable characteristic polynomial `jointCharpoly` and its API -/

section JointCharpoly

private lemma totalDegree_linearPencil_entry_le {ι m R : Type*} [Fintype ι] [DecidableEq m]
    [CommRing R] [Nontrivial R] (A : ι → Matrix m m R) (r c : m) :
    (linearPencil A r c).totalDegree ≤ 1 := by
  rw [linearPencil_apply]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · split_ifs
    · exact (MvPolynomial.totalDegree_X none).le
    · simp
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]

variable {ι κ m n R : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [CommRing R]

/-- The multivariable characteristic polynomial $Q_A(z) = \det(z_0 I + \sum_{i \in \iota} z_i A_i)$
of a finite family `A : ι → Matrix m m R` of square matrices, defined as `(linearPencil A).det` in
`MvPolynomial (Option ι) R`. -/
noncomputable def jointCharpoly (A : ι → Matrix m m R) : MvPolynomial (Option ι) R :=
  (linearPencil A).det

/-- Definitional expansion of `jointCharpoly`. -/
theorem jointCharpoly_def (A : ι → Matrix m m R) :
    jointCharpoly A = (linearPencil A).det := rfl

@[simp, grind =]
theorem eval_jointCharpoly (A : ι → Matrix m m R) (z₀ : R) (z' : ι → R) :
    MvPolynomial.eval (Option.elim' z₀ z') (jointCharpoly A) =
      (z₀ • 1 + linearPencilHomog A z').det := by
  rw [jointCharpoly_def, RingHom.map_det, RingHom.mapMatrix_apply, map_eval_linearPencil]

@[simp]
theorem eval_option_elim_jointCharpoly (A : ι → Matrix m m R) (z₀ : R) (z' : ι → R) :
    MvPolynomial.eval (fun o ↦ Option.elim o z₀ z') (jointCharpoly A) =
      (z₀ • 1 + linearPencilHomog A z').det := by
  rw [show (fun o ↦ Option.elim o z₀ z') = Option.elim' z₀ z' from
    funext fun o ↦ (Option.elim'_eq_elim z₀ z' o).symm]
  exact eval_jointCharpoly A z₀ z'

/-- Evaluating `jointCharpoly A` at an arbitrary point `z : Option ι → R` yields
`(z none • 1 + ∑ i, z (some i) • A i).det`. -/
theorem eval_jointCharpoly_option (A : ι → Matrix m m R) (z : Option ι → R) :
    MvPolynomial.eval z (jointCharpoly A) = (z none • 1 + ∑ i, z (some i) • A i).det := by
  conv_lhs => rw [← Option.elim'_none_some z]
  rw [eval_jointCharpoly, linearPencilHomog_def]
  rfl

/-- Over an infinite integral domain `R`, two matrix families have the same multivariable
characteristic polynomial if and only if their linear pencils have equal determinants at every
scalar evaluation `(z₀, z')`. -/
theorem jointCharpoly_eq_iff_forall_eval [IsDomain R] [Infinite R] (A B : ι → Matrix m m R) :
    jointCharpoly A = jointCharpoly B ↔
      ∀ (z₀ : R) (z' : ι → R),
        (z₀ • 1 + linearPencilHomog A z').det = (z₀ • 1 + linearPencilHomog B z').det := by
  rw [MvPolynomial.funext_iff]
  refine ⟨fun h z₀ z' ↦ by simpa using h (Option.elim' z₀ z'), fun h z ↦ ?_⟩
  conv_lhs => rw [← Option.elim'_none_some z]
  conv_rhs => rw [← Option.elim'_none_some z]
  simp only [eval_jointCharpoly]
  exact h (z none) (z ∘ some)

@[simp]
theorem jointCharpoly_comp_equiv [Fintype κ] (A : ι → Matrix m m R) (σ : κ ≃ ι) :
    jointCharpoly (A ∘ σ) = MvPolynomial.rename (Option.map σ.symm) (jointCharpoly A) := by
  rw [jointCharpoly_def, jointCharpoly_def]
  let φ : MvPolynomial (Option ι) R →+* MvPolynomial (Option κ) R :=
    (MvPolynomial.rename (Option.map σ.symm)).toRingHom
  change (linearPencil (A ∘ σ)).det = φ (linearPencil A).det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext r c : 1
  rw [map_apply, linearPencil_apply, linearPencil_apply]
  simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add,
    apply_ite (MvPolynomial.rename (Option.map σ.symm)), MvPolynomial.rename_X, Option.map_none,
    map_zero, map_sum, map_mul, Option.map_some, MvPolynomial.rename_C, Function.comp_apply]
  congr 1
  rw [← Equiv.sum_comp σ]; simp

/-- Renaming the `Option ι` variables of `jointCharpoly A` along `Option.map e` corresponds
to precomposing the family `A` with `e.symm`. -/
theorem rename_option_map_jointCharpoly [Fintype κ] (A : ι → Matrix m m R) (e : ι ≃ κ) :
    MvPolynomial.rename (Option.map e) (jointCharpoly A) = jointCharpoly (A ∘ e.symm) := by
  rw [jointCharpoly_comp_equiv, Equiv.symm_symm]

/-- `jointCharpoly` is invariant under simultaneous row and column reindexing. -/
theorem jointCharpoly_reindex [Fintype n] [DecidableEq n] (A : ι → Matrix m m R) (e : m ≃ n) :
    jointCharpoly (fun i ↦ (A i).reindex e e) = jointCharpoly A := by
  have hp : linearPencil (fun i ↦ (A i).reindex e e) = (linearPencil A).reindex e e := by
    ext r c : 1; simp [Equiv.eq_symm_apply]
  rw [jointCharpoly_def, jointCharpoly_def, hp, det_reindex_self]

@[simp]
theorem jointCharpoly_submatrix_equiv [Fintype n] [DecidableEq n] (A : ι → Matrix m m R)
    (e : n ≃ m) : jointCharpoly (fun i ↦ (A i).submatrix e e) = jointCharpoly A :=
  jointCharpoly_reindex A e.symm

@[simp]
theorem jointCharpoly_transpose (A : ι → Matrix m m R) :
    jointCharpoly (fun i ↦ (A i)ᵀ) = jointCharpoly A := by
  have hp : linearPencil (fun i ↦ (A i)ᵀ) = (linearPencil A)ᵀ := by
    ext r c : 1; simp [eq_comm]
  rw [jointCharpoly_def, jointCharpoly_def, hp, det_transpose]

/-- `jointCharpoly` is invariant under simultaneous conjugation by an invertible matrix
`U : (Matrix m m R)ˣ`. -/
theorem jointCharpoly_conj_units (A : ι → Matrix m m R) (U : (Matrix m m R)ˣ) :
    jointCharpoly (fun i ↦ U.val * A i * U⁻¹.val) = jointCharpoly A := by
  let UC : Matrix m m (MvPolynomial (Option ι) R) := U.val.map MvPolynomial.C
  let UinvC : Matrix m m (MvPolynomial (Option ι) R) := U⁻¹.val.map MvPolynomial.C
  have hmul : UC * UinvC = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact Matrix.map_one MvPolynomial.C (map_zero _) (map_one _)
  have hp : linearPencil (fun i ↦ U.val * A i * U⁻¹.val) = UC * linearPencil A * UinvC := by
    rw [linearPencil_def, linearPencil_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hmul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [jointCharpoly_def, jointCharpoly_def, hp, det_mul, det_mul,
    mul_right_comm UC.det (linearPencil A).det UinvC.det, ← det_mul, hmul, det_one, one_mul]

/-- Simultaneously unitarily similar matrix families over any commutative star-ring have identical
multivariable characteristic polynomials. -/
theorem jointCharpoly_eq_of_areUnitarilySimilarFamily [StarRing R]
    {A B : ι → Matrix m m R} (h : AreUnitarilySimilarFamily A B) :
    jointCharpoly A = jointCharpoly B := by
  obtain ⟨U, hU, hUB⟩ := (areUnitarilySimilarFamily_def A B).mp h
  let u : (Matrix m m R)ˣ :=
    ⟨U, Uᴴ, Unitary.mul_star_self_of_mem hU, Unitary.star_mul_self_of_mem hU⟩
  rw [show B = fun i ↦ u.val * A i * u⁻¹.val from funext fun i ↦ (hUB i).symm,
    jointCharpoly_conj_units]

/-- Upper block-triangular multiplicativity of `jointCharpoly`: for families with vanishing
lower-left block, `jointCharpoly` factors as `jointCharpoly A₁ * jointCharpoly A₂`. -/
theorem jointCharpoly_fromBlocks_zero_right [Fintype n] [DecidableEq n]
    (A₁ : ι → Matrix m m R) (B : ι → Matrix m n R) (A₂ : ι → Matrix n n R) :
    jointCharpoly (fun i ↦ fromBlocks (A₁ i) (B i) 0 (A₂ i)) =
      jointCharpoly A₁ * jointCharpoly A₂ := by
  have hp : linearPencil (fun i ↦ fromBlocks (A₁ i) (B i) 0 (A₂ i)) =
      fromBlocks (linearPencil A₁)
        (∑ i, (MvPolynomial.X (some i) : MvPolynomial (Option ι) R) • (B i).map MvPolynomial.C)
        0 (linearPencil A₂) := by
    ext (r | r) (c | c) : 1
    · simp
    · rw [linearPencil_apply, fromBlocks_apply₁₂, Matrix.sum_apply]; simp
    · simp
    · simp
  rw [jointCharpoly_def, jointCharpoly_def, jointCharpoly_def, hp, det_fromBlocks_zero₂₁]

/-- Lower block-triangular multiplicativity of `jointCharpoly`: for families with vanishing
upper-right block, `jointCharpoly` factors as `jointCharpoly A₁ * jointCharpoly A₂`. -/
theorem jointCharpoly_fromBlocks_zero_left [Fintype n] [DecidableEq n]
    (A₁ : ι → Matrix m m R) (C : ι → Matrix n m R) (A₂ : ι → Matrix n n R) :
    jointCharpoly (fun i ↦ fromBlocks (A₁ i) 0 (C i) (A₂ i)) =
      jointCharpoly A₁ * jointCharpoly A₂ := by
  have hp : linearPencil (fun i ↦ fromBlocks (A₁ i) 0 (C i) (A₂ i)) =
      fromBlocks (linearPencil A₁) 0
        (∑ i, (MvPolynomial.X (some i) : MvPolynomial (Option ι) R) • (C i).map MvPolynomial.C)
        (linearPencil A₂) := by
    ext (r | r) (c | c) : 1
    · simp
    · simp
    · rw [linearPencil_apply, fromBlocks_apply₂₁, Matrix.sum_apply]; simp
    · simp
  rw [jointCharpoly_def, jointCharpoly_def, jointCharpoly_def, hp, det_fromBlocks_zero₁₂]

@[simp]
theorem jointCharpoly_fromBlocks_zero [Fintype n] [DecidableEq n]
    (A₁ : ι → Matrix m m R) (A₂ : ι → Matrix n n R) :
    jointCharpoly (fun i ↦ fromBlocks (A₁ i) 0 0 (A₂ i)) =
      jointCharpoly A₁ * jointCharpoly A₂ :=
  jointCharpoly_fromBlocks_zero_right A₁ 0 A₂

/-- Under `MvPolynomial.optionEquivLeft R ι`, the linear pencil `linearPencil A` maps entrywise to
the characteristic matrix `(-univLinearPencilHomog A).charmatrix`. -/
theorem map_optionEquivLeft_linearPencil (A : ι → Matrix m m R) :
    (linearPencil A).map (MvPolynomial.optionEquivLeft R ι) =
      (-univLinearPencilHomog A).charmatrix := by
  ext r c : 1
  by_cases hrc : r = c <;> simp [hrc, charmatrix, sub_eq_add_neg, map_sum, map_mul]

/-- Under `MvPolynomial.optionEquivLeft R ι`, `jointCharpoly A` corresponds to the univariate
characteristic polynomial `(-univLinearPencilHomog A).charpoly` over `MvPolynomial ι R`. -/
theorem optionEquivLeft_jointCharpoly (A : ι → Matrix m m R) :
    MvPolynomial.optionEquivLeft R ι (jointCharpoly A) =
      (-univLinearPencilHomog A).charpoly := by
  rw [jointCharpoly_def, charpoly, ← map_optionEquivLeft_linearPencil]
  exact RingHom.map_det (MvPolynomial.optionEquivLeft R ι).toRingHom (linearPencil A)

@[simp, grind =]
theorem degreeOf_none_jointCharpoly [Nontrivial R] (A : ι → Matrix m m R) :
    (jointCharpoly A).degreeOf none = Fintype.card m := by
  rw [← MvPolynomial.natDegree_optionEquivLeft R, optionEquivLeft_jointCharpoly,
    charpoly_natDegree_eq_dim]

/-- Over any nontrivial commutative ring `R`, the total degree of `jointCharpoly A` equals
the matrix size `Fintype.card m`. -/
@[simp, grind =]
theorem totalDegree_jointCharpoly [Nontrivial R] (A : ι → Matrix m m R) :
    (jointCharpoly A).totalDegree = Fintype.card m := by
  refine le_antisymm ?_ ?_
  · rw [jointCharpoly_def, det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
    have hprod : (∏ x : m, linearPencil A (σ x) x).totalDegree ≤ Fintype.card m := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc
        ∑ x : m, (linearPencil A (σ x) x).totalDegree ≤ ∑ _ : m, 1 :=
          Finset.sum_le_sum fun x _ ↦ totalDegree_linearPencil_entry_le A (σ x) x
        _ = Fintype.card m := by simp
    have hneg (p : MvPolynomial (Option ι) R) : (-p).totalDegree = p.totalDegree := by
      simp [MvPolynomial.totalDegree]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rwa [hs, one_smul]
    · rwa [hs, Units.neg_smul, one_smul, hneg]
  · exact degreeOf_none_jointCharpoly A ▸ MvPolynomial.degreeOf_le_totalDegree _ none

/-- **Affine scaling and identity-shift formula for `jointCharpoly`.** Replacing each matrix
`A i` by `a • A i + b • 1` applies the `R`-algebra endomorphism sending
`X none ↦ X none + ∑ i, C b * X (some i)` and `X (some i) ↦ C a * X (some i)`. -/
theorem jointCharpoly_smul_add_one (A : ι → Matrix m m R) (a b : R) :
    jointCharpoly (fun i ↦ a • A i + b • 1) =
      MvPolynomial.aeval
        (Option.elim' (MvPolynomial.X none + ∑ i, MvPolynomial.C b * MvPolynomial.X (some i))
          (fun i ↦ MvPolynomial.C a * MvPolynomial.X (some i)))
        (jointCharpoly A) := by
  let φ : MvPolynomial (Option ι) R →ₐ[R] MvPolynomial (Option ι) R :=
    MvPolynomial.aeval
      (Option.elim' (MvPolynomial.X none + ∑ i, MvPolynomial.C b * MvPolynomial.X (some i))
        (fun i ↦ MvPolynomial.C a * MvPolynomial.X (some i)))
  change (linearPencil (fun i ↦ a • A i + b • 1)).det = φ.toRingHom (linearPencil A).det
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext r c : 1
  by_cases hrc : r = c
  · subst hrc
    simp only [linearPencil_apply, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, mul_one, map_add, mul_add, Finset.sum_add_distrib,
      map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, MvPolynomial.aeval_X,
      Option.elim'_none, map_sum, map_mul, Option.elim'_some, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq]
    have hsum : (∑ i, MvPolynomial.X (some i) * (MvPolynomial.C a * MvPolynomial.C (A i r r))) =
        ∑ i, MvPolynomial.C a * MvPolynomial.X (some i) * MvPolynomial.C (A i r r) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_b : (∑ i : ι, MvPolynomial.X (some i) * MvPolynomial.C b) =
        ∑ i : ι, MvPolynomial.C b * MvPolynomial.X (some i) :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum, hsum_b]
    abel
  · simp only [linearPencil_apply, hrc, ↓reduceIte, zero_add, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_ne hrc, mul_zero, add_zero, map_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ, map_sum, map_mul, MvPolynomial.aeval_X,
      Option.elim'_some, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When `a` is a unit in `R`, the affine transformation `A i ↦ a • A i + b • 1` preserves and
reflects equality of `jointCharpoly`. -/
theorem jointCharpoly_smul_add_one_eq_iff {A B : ι → Matrix m m R} {a : R} (ha : IsUnit a)
    (b : R) :
    jointCharpoly (fun i ↦ a • A i + b • 1) = jointCharpoly (fun i ↦ a • B i + b • 1) ↔
      jointCharpoly A = jointCharpoly B := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [jointCharpoly_smul_add_one, jointCharpoly_smul_add_one, h]⟩
  rw [jointCharpoly_smul_add_one, jointCharpoly_smul_add_one] at h
  let ainv : R := ↑ha.unit⁻¹
  have hainv : a * ainv = 1 := by
    change (ha.unit : R) * ↑ha.unit⁻¹ = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let φ : MvPolynomial (Option ι) R →ₐ[R] MvPolynomial (Option ι) R :=
    MvPolynomial.aeval
      (Option.elim' (MvPolynomial.X none + ∑ i, MvPolynomial.C b * MvPolynomial.X (some i))
        (fun i ↦ MvPolynomial.C a * MvPolynomial.X (some i)))
  let ψ : MvPolynomial (Option ι) R →ₐ[R] MvPolynomial (Option ι) R :=
    MvPolynomial.aeval
      (Option.elim' (MvPolynomial.X none - ∑ i, MvPolynomial.C (b * ainv) * MvPolynomial.X (some i))
        (fun i ↦ MvPolynomial.C ainv * MvPolynomial.X (some i)))
  have hcomp : ψ.comp φ = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i)
    · simp only [AlgHom.coe_comp, Function.comp_apply, φ, ψ, MvPolynomial.aeval_X,
        Option.elim'_none, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Option.elim'_some, AlgHom.id_apply, ← mul_assoc]
      have hb : (∑ x : ι, MvPolynomial.C b * MvPolynomial.C ainv * MvPolynomial.X (some x)) =
          ∑ x : ι, MvPolynomial.C (b * ainv) * MvPolynomial.X (some x) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.C_mul]
      rw [hb]; abel
    · simp only [AlgHom.coe_comp, Function.comp_apply, φ, ψ, MvPolynomial.aeval_X,
        Option.elim'_some, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        AlgHom.id_apply, ← mul_assoc]
      rw [← MvPolynomial.C_mul, hainv, map_one, one_mul]
  have hψ := congrArg ψ h
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp, AlgHom.id_apply, AlgHom.id_apply] at hψ

/-- Involution-to-projection equivalence: when `2` is a unit in `R`, `2 • A i - 1` and `2 • B i - 1`
have the same `jointCharpoly` if and only if `A` and `B` have the same `jointCharpoly`. -/
theorem jointCharpoly_two_smul_sub_one_eq_iff {A B : ι → Matrix m m R} (h2 : IsUnit (2 : R)) :
    jointCharpoly (fun i ↦ (2 : R) • A i - 1) = jointCharpoly (fun i ↦ (2 : R) • B i - 1) ↔
      jointCharpoly A = jointCharpoly B := by
  have heq (M : ι → Matrix m m R) :
      (fun i ↦ (2 : R) • M i - 1) = fun i ↦ (2 : R) • M i + (-1 : R) • 1 := by
    ext i r c : 2; simp [sub_eq_add_neg]
  rw [heq A, heq B]
  exact jointCharpoly_smul_add_one_eq_iff h2 (-1)

/-- Complement pencil formula: `jointCharpoly (fun i ↦ 1 - A i)` is obtained from `jointCharpoly A`
by sending `X none ↦ X none + ∑ i, X (some i)` and `X (some i) ↦ -X (some i)`. -/
theorem jointCharpoly_one_sub (A : ι → Matrix m m R) :
    jointCharpoly (fun i ↦ 1 - A i) =
      MvPolynomial.aeval
        (Option.elim' (MvPolynomial.X none + ∑ i, MvPolynomial.X (some i))
          (fun i ↦ -MvPolynomial.X (some i)))
        (jointCharpoly A) := by
  have heq : (fun i ↦ 1 - A i) = fun i ↦ (-1 : R) • A i + (1 : R) • 1 := by
    ext i r c : 2; simp [sub_eq_add_neg, add_comm]
  rw [heq, jointCharpoly_smul_add_one]
  congr 2
  ext (_ | i) <;> simp

@[simp]
theorem jointCharpoly_one_sub_eq_iff (A B : ι → Matrix m m R) :
    jointCharpoly (fun i ↦ 1 - A i) = jointCharpoly (fun i ↦ 1 - B i) ↔
      jointCharpoly A = jointCharpoly B := by
  have heq (M : ι → Matrix m m R) :
      (fun i ↦ 1 - M i) = fun i ↦ (-1 : R) • M i + (1 : R) • 1 := by
    ext i r c : 2; simp [sub_eq_add_neg, add_comm]
  rw [heq A, heq B]
  exact jointCharpoly_smul_add_one_eq_iff isUnit_one.neg 1

end JointCharpoly

/-! ### 3. Introductory algebraic observations (common invariant subspaces & linear factors) -/

section IntroObservations

/-- Over a field `K`, if `jointCharpoly A` is irreducible, then the endomorphisms `(A i).toLin'`
admit no proper nonzero common invariant subspace `W : Submodule K (m → K)`. -/
theorem eq_bot_or_eq_top_of_irreducible_jointCharpoly {ι m K : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] [Field K] {A : ι → Matrix m m K} (hirr : Irreducible (jointCharpoly A))
    (W : Submodule K (m → K)) (hW : ∀ i, ∀ x ∈ W, (A i).toLin' x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  let r₁ := Module.finrank K W
  let r₂ := Module.finrank K W'
  let b₁ : Module.Basis (Fin r₁) K W := Module.finBasis K W
  let b₂ : Module.Basis (Fin r₂) K W' := Module.finBasis K W'
  let E : (W × W') ≃ₗ[K] (m → K) := Submodule.prodEquivOfIsCompl W W' hW'
  let b : Module.Basis (Fin r₁ ⊕ Fin r₂) K (m → K) := (b₁.prod b₂).map E
  let bStd : Module.Basis m K (m → K) := Pi.basisFun K m
  let e : (Fin r₁ ⊕ Fin r₂) ≃ m := b.indexEquiv bStd
  let b' : Module.Basis (Fin r₁ ⊕ Fin r₂) K (m → K) := bStd.reindex e.symm
  let U : (Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) K)ˣ :=
    ⟨b.toMatrix b', b'.toMatrix b, b.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b⟩
  let M : ι → Matrix (Fin r₁ ⊕ Fin r₂) (Fin r₁ ⊕ Fin r₂) K :=
    fun i ↦ LinearMap.toMatrix b b (A i).toLin'
  have hM_conj (i : ι) : M i = U.val * (A i).reindex e.symm e.symm * U⁻¹.val := by
    have h1 : LinearMap.toMatrix b' b' (A i).toLin' = (A i).reindex e.symm e.symm := by
      ext r c : 1
      simp [b', bStd, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    rw [← h1]
    exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b' b b'
      (A i).toLin').symm
  have hM_zero (i : ι) (k : Fin r₂) (j : Fin r₁) : M i (Sum.inr k) (Sum.inl j) = 0 := by
    have hbj : b (Sum.inl j) = (b₁ j : m → K) := by simp [b, E, Module.Basis.prod_apply]
    have hmem : (A i).toLin' (b (Sum.inl j)) ∈ W := hbj ▸ hW i (b₁ j) (b₁ j).2
    let w : W := ⟨(A i).toLin' (b (Sum.inl j)), hmem⟩
    have hE : E.symm ((A i).toLin' (b (Sum.inl j))) = (w, (0 : W')) :=
      E.injective (by rw [LinearEquiv.apply_symm_apply]; simp [E, w])
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, Module.Basis.map_repr, LinearEquiv.trans_apply, hE]
    simp [Module.Basis.prod_repr_inr]
  let A₁ : ι → Matrix (Fin r₁) (Fin r₁) K := fun i r c ↦ M i (Sum.inl r) (Sum.inl c)
  let B : ι → Matrix (Fin r₁) (Fin r₂) K := fun i r c ↦ M i (Sum.inl r) (Sum.inr c)
  let A₂ : ι → Matrix (Fin r₂) (Fin r₂) K := fun i r c ↦ M i (Sum.inr r) (Sum.inr c)
  have hM_blocks : M = fun i ↦ fromBlocks (A₁ i) (B i) 0 (A₂ i) := by
    ext i (r | r) (c | c) : 2
    · rfl
    · rfl
    · exact hM_zero i r c
    · rfl
  have hfact : jointCharpoly A = jointCharpoly A₁ * jointCharpoly A₂ := by
    calc
      jointCharpoly A = jointCharpoly (fun i ↦ (A i).reindex e.symm e.symm) :=
        (jointCharpoly_reindex A e.symm).symm
      _ = jointCharpoly (fun i ↦ U.val * (A i).reindex e.symm e.symm * U⁻¹.val) :=
        (jointCharpoly_conj_units _ U).symm
      _ = jointCharpoly M := by rw [← funext hM_conj]
      _ = jointCharpoly A₁ * jointCharpoly A₂ := by
        rw [hM_blocks, jointCharpoly_fromBlocks_zero_right]
  have hdeg_zero {n : ℕ} {D : ι → Matrix (Fin n) (Fin n) K}
      (hu : IsUnit (jointCharpoly D)) : n = 0 := by
    have hu' : IsUnit ((-univLinearPencilHomog D).charpoly) := by
      rw [← optionEquivLeft_jointCharpoly]
      exact hu.map (MvPolynomial.optionEquivLeft K ι).toRingHom.toMonoidHom
    obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu'
    have hq0 : q ≠ 0 := by rintro rfl; simp at hq
    have hdeg := (-univLinearPencilHomog D).charpoly_monic.natDegree_mul' hq0
    rw [hq, Polynomial.natDegree_one, charpoly_natDegree_eq_dim, Fintype.card_fin] at hdeg
    omega
  rcases hirr.isUnit_or_isUnit hfact with hu₁ | hu₂
  · exact Or.inl (Submodule.finrank_eq_zero.mp (hdeg_zero hu₁))
  · have hW'0 : W' = ⊥ := Submodule.finrank_eq_zero.mp (hdeg_zero hu₂)
    exact Or.inr (eq_top_of_isCompl_bot (hW'0 ▸ hW'))

/-- Over an integral domain `R`, if the linear form
$X_{\mathrm{none}} + \sum_i \mu_i X_{\mathrm{some}\, i}$ divides `jointCharpoly A`, then $\mu_j$ is
an eigenvalue of `(A j).toLin'` for every index `j`. -/
theorem hasEigenvalue_of_linear_dvd_jointCharpoly {ι m R : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] [CommRing R] [IsDomain R] {A : ι → Matrix m m R} {μ : ι → R}
    (h : (MvPolynomial.X none + ∑ i, MvPolynomial.C (μ i) * MvPolynomial.X (some i)) ∣
      jointCharpoly A)
    (j : ι) :
    Module.End.HasEigenvalue (A j).toLin' (μ j) := by
  classical
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin', Polynomial.IsRoot.def,
    eval_charpoly]
  obtain ⟨P, hP⟩ := h
  have heval := congrArg (MvPolynomial.eval (Option.elim' (-μ j) (Pi.single j 1))) hP
  have hlin : MvPolynomial.eval (Option.elim' (-μ j) (Pi.single j 1))
      (MvPolynomial.X none + ∑ i, MvPolynomial.C (μ i) * MvPolynomial.X (some i)) = 0 := by
    rw [map_add, MvPolynomial.eval_X, Option.elim'_none, map_sum, Fintype.sum_eq_single j]
    · simp
    · intro i hij; simp [hij]
  rw [eval_jointCharpoly, linearPencilHomog_single, one_smul, map_mul, hlin, zero_mul] at heval
  have hmat : Matrix.scalar m (μ j) - A j = (-1 : R) • ((-μ j) • 1 + A j) := by
    ext r c : 1
    by_cases hrc : r = c <;> simp [hrc]; ring
  rw [hmat, det_smul, heval, mul_zero]

end IntroObservations

/-! ### 4. Plemelj–Smithies expansion and spectral invariance of linear pencils -/

section PlemeljAndSpectrum

variable {ι m R : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [CommRing R]

/-- Over a commutative `ℚ`-algebra `R`, evaluating `jointCharpoly A` at `(z₀, z')` expands in
powers of `z₀` with coefficients `(linearPencilHomog A z').plemeljCoeff r`. -/
theorem eval_jointCharpoly_eq_sum_plemeljCoeff [Algebra ℚ R] (A : ι → Matrix m m R)
    (z₀ : R) (z' : ι → R) :
    MvPolynomial.eval (Option.elim' z₀ z') (jointCharpoly A) =
      ∑ r ∈ Finset.range (Fintype.card m + 1),
        z₀ ^ (Fintype.card m - r) * (linearPencilHomog A z').plemeljCoeff r := by
  rw [eval_jointCharpoly, det_smul_one_add_eq_sum_plemeljCoeff]

private lemma charpoly_eq_sign_mul_aeval_neg_X_charpoly_neg {S : Type*} [CommRing S]
    (M : Matrix m m S) :
    M.charpoly =
      (-1) ^ Fintype.card m * Polynomial.aeval (-Polynomial.X : Polynomial S) (-M).charpoly := by
  let ψ : Polynomial S →+* Polynomial S :=
    (Polynomial.aeval (-Polynomial.X : Polynomial S)).toRingHom
  have hcm : ((-M).charmatrix).map ψ = (-1 : Polynomial S) • M.charmatrix := by
    ext r c : 1
    by_cases hrc : r = c <;> simp [ψ, hrc, charmatrix]; ring
  have hψ : ψ (-M).charpoly = (-1 : Polynomial S) ^ Fintype.card m * M.charpoly := by
    rw [charpoly, RingHom.map_det, RingHom.mapMatrix_apply, hcm, det_smul, ← charpoly]
  change M.charpoly = (-1) ^ Fintype.card m * ψ (-M).charpoly
  rw [hψ, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- Equality of multivariable characteristic polynomials implies equality of the univariate
characteristic polynomials `(linearPencilHomog A z').charpoly = (linearPencilHomog B z').charpoly`
for every scalar weight vector `z' : ι → R`. -/
theorem charpoly_linearPencilHomog_eq_of_jointCharpoly_eq {A B : ι → Matrix m m R}
    (hQ : jointCharpoly A = jointCharpoly B) (z' : ι → R) :
    (linearPencilHomog A z').charpoly = (linearPencilHomog B z').charpoly := by
  have huniv : (-univLinearPencilHomog A).charpoly = (-univLinearPencilHomog B).charpoly := by
    rw [← optionEquivLeft_jointCharpoly, ← optionEquivLeft_jointCharpoly, hQ]
  have heval := congrArg (Polynomial.map (MvPolynomial.eval z')) huniv
  have hmap_neg (D : ι → Matrix m m R) :
      (-univLinearPencilHomog D).map (MvPolynomial.eval z') = -linearPencilHomog D z' := by
    rw [← RingHom.mapMatrix_apply, map_neg, RingHom.mapMatrix_apply, map_eval_univLinearPencilHomog]
  rw [← charpoly_map, ← charpoly_map, hmap_neg A, hmap_neg B] at heval
  rw [charpoly_eq_sign_mul_aeval_neg_X_charpoly_neg (linearPencilHomog A z'),
    charpoly_eq_sign_mul_aeval_neg_X_charpoly_neg (linearPencilHomog B z'), heval]

/-- Over an integral domain `R` (in particular over `ℂ`, where `charpoly` splits completely),
`jointCharpoly A = jointCharpoly B` implies that `linearPencilHomog A z'` and
`linearPencilHomog B z'` have the same multiset of characteristic roots counting multiplicity for
every `z' : ι → R`. -/
theorem roots_charpoly_linearPencilHomog_eq_of_jointCharpoly_eq [IsDomain R]
    {A B : ι → Matrix m m R} (hQ : jointCharpoly A = jointCharpoly B) (z' : ι → R) :
    (linearPencilHomog A z').charpoly.roots = (linearPencilHomog B z').charpoly.roots := by
  rw [charpoly_linearPencilHomog_eq_of_jointCharpoly_eq hQ z']

/-- Equality of multivariable characteristic polynomials implies equality of classical spectra
`spectrum R (A j) = spectrum R (B j)` at every index `j : ι`. -/
theorem spectrum_eq_of_jointCharpoly_eq {A B : ι → Matrix m m R}
    (hQ : jointCharpoly A = jointCharpoly B) (j : ι) :
    spectrum R (A j) = spectrum R (B j) := by
  classical
  have hcp : (A j).charpoly = (B j).charpoly := by
    simpa using charpoly_linearPencilHomog_eq_of_jointCharpoly_eq hQ (Pi.single j 1)
  ext μ
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one]
  have hdet (M : Matrix m m R) : (μ • 1 - M).det = M.charpoly.eval μ := by
    rw [eval_charpoly]
    congr 1
    ext r c : 1
    by_cases hrc : r = c <;> simp [hrc]
  rw [hdet (A j), hdet (B j), hcp]

end PlemeljAndSpectrum

/-! ### 5. Homogeneous coefficient polynomials `jointCharpolyCoeff` and low-order traces -/

section JointCharpolyCoeff

variable {ι m R : Type*} [Fintype ι] [Fintype m] [CommRing R]

private lemma trace_univLinearPencilHomog (A : ι → Matrix m m R) :
    (univLinearPencilHomog A).trace = ∑ j, (A j).trace • MvPolynomial.X j := by
  rw [univLinearPencilHomog_def, trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [trace_smul, smul_eq_mul, MvPolynomial.smul_eq_C_mul, mul_comm]
  congr 1
  simp [trace, map_sum]

variable [DecidableEq m]

/-- The `r`-th homogeneous coefficient polynomial $q_r \in R[X_i]_{i \in \iota}$ in the expansion
$Q_A(z) = \sum_{r = 0}^{|m|} z_0^{|m| - r} q_r(z')$, defined integrally over any commutative ring
`R` as `(-1) ^ r * (univLinearPencilHomog A).charpolyRev.coeff r`. -/
noncomputable def jointCharpolyCoeff (A : ι → Matrix m m R) (r : ℕ) : MvPolynomial ι R :=
  (-1) ^ r * (univLinearPencilHomog A).charpolyRev.coeff r

/-- Definitional expansion of `jointCharpolyCoeff`. -/
theorem jointCharpolyCoeff_def (A : ι → Matrix m m R) (r : ℕ) :
    jointCharpolyCoeff A r = (-1) ^ r * (univLinearPencilHomog A).charpolyRev.coeff r := rfl

@[simp, grind =]
theorem jointCharpolyCoeff_zero (A : ι → Matrix m m R) : jointCharpolyCoeff A 0 = 1 := by
  rw [jointCharpolyCoeff_def, pow_zero, coeff_charpolyRev_zero, one_mul]

/-- Above the matrix size `Fintype.card m`, `jointCharpolyCoeff A r` vanishes identically. -/
theorem jointCharpolyCoeff_eq_zero_of_card_lt (A : ι → Matrix m m R) {r : ℕ}
    (hr : Fintype.card m < r) :
    jointCharpolyCoeff A r = 0 := by
  rw [jointCharpolyCoeff_def, coeff_charpolyRev_eq_zero _ hr, mul_zero]

@[simp, grind =]
theorem jointCharpolyCoeff_card (A : ι → Matrix m m R) :
    jointCharpolyCoeff A (Fintype.card m) = (univLinearPencilHomog A).det := by
  rw [jointCharpolyCoeff_def, coeff_charpolyRev_card, ← mul_assoc, ← mul_pow, neg_mul_neg,
    one_mul, one_pow, one_mul]

@[simp, grind =]
theorem eval_jointCharpolyCoeff (A : ι → Matrix m m R) (r : ℕ) (z' : ι → R) :
    MvPolynomial.eval z' (jointCharpolyCoeff A r) =
      (-1) ^ r * (linearPencilHomog A z').charpolyRev.coeff r := by
  rw [jointCharpolyCoeff_def, map_mul, map_pow, map_neg, map_one, ← Polynomial.coeff_map,
    ← charpolyRev_map, map_eval_univLinearPencilHomog]

/-- Over a commutative `ℚ`-algebra `R`, `jointCharpolyCoeff A r` coincides with the divided
Plemelj–Smithies trace determinant `(univLinearPencilHomog A).plemeljCoeff r`. -/
@[simp, grind =]
theorem jointCharpolyCoeff_eq_plemeljCoeff [Algebra ℚ R] (A : ι → Matrix m m R) (r : ℕ) :
    jointCharpolyCoeff A r = (univLinearPencilHomog A).plemeljCoeff r :=
  ((univLinearPencilHomog A).plemeljCoeff_eq_sign_coeff_charpolyRev r).symm

/-- For `r ≤ Fintype.card m`, `jointCharpolyCoeff A r` is the degree-`(Fintype.card m - r)`
coefficient of `MvPolynomial.optionEquivLeft R ι (jointCharpoly A)`. -/
theorem coeff_optionEquivLeft_jointCharpoly (A : ι → Matrix m m R) {r : ℕ}
    (hr : r ≤ Fintype.card m) :
    (MvPolynomial.optionEquivLeft R ι (jointCharpoly A)).coeff (Fintype.card m - r) =
      jointCharpolyCoeff A r := by
  nontriviality R
  rw [optionEquivLeft_jointCharpoly, jointCharpolyCoeff_def]
  have hrev : (-univLinearPencilHomog A).charpoly.coeff (Fintype.card m - r) =
      (-univLinearPencilHomog A).charpolyRev.coeff r := by
    rw [charpolyRev_eq_reflect, Polynomial.coeff_reflect, Polynomial.revAt_le hr]
  rw [hrev, coeff_charpolyRev, coeff_charpolyRev]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsub : (-univLinearPencilHomog A).submatrix (Subtype.val : s → m) (Subtype.val : s → m) =
      -((univLinearPencilHomog A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := rfl
  rw [hsub, det_neg, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]

/-- Expansion of `jointCharpoly A` in powers of $z_0 = X_{\mathrm{none}}$ with coefficients
`MvPolynomial.rename some (jointCharpolyCoeff A r)`. -/
theorem jointCharpoly_eq_sum_jointCharpolyCoeff (A : ι → Matrix m m R) :
    jointCharpoly A =
      ∑ r ∈ Finset.range (Fintype.card m + 1),
        MvPolynomial.X none ^ (Fintype.card m - r) *
          MvPolynomial.rename some (jointCharpolyCoeff A r) := by
  nontriviality R
  apply (MvPolynomial.optionEquivLeft R ι).injective
  have hdeg : (MvPolynomial.optionEquivLeft R ι (jointCharpoly A)).natDegree <
      Fintype.card m + 1 := by
    rw [optionEquivLeft_jointCharpoly, charpoly_natDegree_eq_dim]
    exact Nat.lt_succ_self _
  have hren (p : MvPolynomial ι R) :
      MvPolynomial.optionEquivLeft R ι (MvPolynomial.rename some p) = Polynomial.C p := by
    induction p using MvPolynomial.induction_on' with
    | add _ _ hp hq => simp [hp, hq]
    | monomial s c =>
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.rename_C, map_mul,
        MvPolynomial.optionEquivLeft_C, map_finsuppProd, map_finsuppProd, Polynomial.C_mul]
      simp
  rw [Polynomial.as_sum_range' _ (Fintype.card m + 1) hdeg, ← Finset.sum_range_reflect, map_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ Fintype.card m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.add_sub_cancel, ← Polynomial.C_mul_X_pow_eq_monomial,
    coeff_optionEquivLeft_jointCharpoly A hr_le, map_mul, map_pow,
    MvPolynomial.optionEquivLeft_X_none, hren, mul_comm]

/-- Equality of multivariable characteristic polynomials implies equality of every homogeneous
coefficient polynomial `jointCharpolyCoeff A r = jointCharpolyCoeff B r`. -/
theorem jointCharpolyCoeff_eq_of_jointCharpoly_eq {A B : ι → Matrix m m R}
    (hQ : jointCharpoly A = jointCharpoly B) (r : ℕ) :
    jointCharpolyCoeff A r = jointCharpolyCoeff B r := by
  rcases le_or_gt r (Fintype.card m) with hr | hr
  · rw [← coeff_optionEquivLeft_jointCharpoly A hr, ← coeff_optionEquivLeft_jointCharpoly B hr, hQ]
  · rw [jointCharpolyCoeff_eq_zero_of_card_lt A hr, jointCharpolyCoeff_eq_zero_of_card_lt B hr]

/-- Explicit linear formula for the first coefficient polynomial:
$q_1(X) = \sum_{j \in \iota} (\mathrm{tr}\, A_j) X_j$ over any commutative ring `R`. -/
theorem jointCharpolyCoeff_one (A : ι → Matrix m m R) :
    jointCharpolyCoeff A 1 = ∑ j, (A j).trace • MvPolynomial.X j := by
  have h1 := det_plemeljMatrix (univLinearPencilHomog A) 1
  rw [det_plemeljMatrix_one, Nat.factorial_one, Nat.cast_one, one_mul,
    ← jointCharpolyCoeff_def] at h1
  rw [← h1, trace_univLinearPencilHomog]

@[simp, grind =]
theorem coeff_single_jointCharpolyCoeff_one (A : ι → Matrix m m R) (j : ι) :
    (jointCharpolyCoeff A 1).coeff (Finsupp.single j 1) = (A j).trace := by
  classical
  rw [jointCharpolyCoeff_one, MvPolynomial.coeff_sum, Fintype.sum_eq_single j]
  · simp [MvPolynomial.coeff_X]
  · intro i hij
    have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := fun h ↦
      hij (Finsupp.single_left_injective one_ne_zero h)
    simp [MvPolynomial.coeff_X, hne]

/-- Equality of multivariable characteristic polynomials implies `(A j).trace = (B j).trace` for
every index `j : ι` over any commutative ring `R`. -/
theorem trace_eq_of_jointCharpoly_eq {A B : ι → Matrix m m R}
    (hQ : jointCharpoly A = jointCharpoly B) (j : ι) :
    (A j).trace = (B j).trace := by
  rw [← coeff_single_jointCharpolyCoeff_one A j, ← coeff_single_jointCharpolyCoeff_one B j,
    jointCharpolyCoeff_eq_of_jointCharpoly_eq hQ 1]

/-- Integral quadratic formula for the second coefficient polynomial over any commutative ring `R`:
$2 q_2(X) = \sum_{i, j \in \iota}
  (\mathrm{tr}\, A_i \cdot \mathrm{tr}\, A_j - \mathrm{tr}(A_i A_j)) X_i X_j$. -/
theorem two_smul_jointCharpolyCoeff_two (A : ι → Matrix m m R) :
    2 • jointCharpolyCoeff A 2 =
      ∑ i, ∑ j, ((A i).trace * (A j).trace - (A i * A j).trace) •
        (MvPolynomial.X i * MvPolynomial.X j) := by
  have h2 := det_plemeljMatrix (univLinearPencilHomog A) 2
  rw [det_plemeljMatrix_two, Nat.factorial_two, Nat.cast_two, ← jointCharpolyCoeff_def,
    two_mul, ← two_nsmul] at h2
  rw [← h2, trace_univLinearPencilHomog, sq, sq, Finset.sum_mul]
  have htr_sq : (univLinearPencilHomog A * univLinearPencilHomog A).trace =
      ∑ i, ∑ j, (A i * A j).trace • (MvPolynomial.X i * MvPolynomial.X j) := by
    rw [univLinearPencilHomog_def, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let Cι : R →+* MvPolynomial ι R := MvPolynomial.C
    have hmap : (A i).map Cι * (A j).map Cι = (A i * A j).map Cι := Matrix.map_mul.symm
    have htrC : ((A i * A j).map Cι).trace = Cι (A i * A j).trace := by
      simp only [Cι, trace, diag_apply, map_apply, map_sum]
    change ((MvPolynomial.X i : MvPolynomial ι R) • (A i).map Cι *
        (MvPolynomial.X j : MvPolynomial ι R) • (A j).map Cι).trace = _
    rw [smul_mul_smul, hmap, trace_smul, htrC, smul_eq_mul, MvPolynomial.smul_eq_C_mul, mul_comm]
  rw [htr_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_mul]
  ring

/-- Divided quadratic formula for the second coefficient polynomial over any commutative
`ℚ`-algebra `R`:
$q_2(X) = \frac{1}{2} \sum_{i, j \in \iota}
  (\mathrm{tr}\, A_i \cdot \mathrm{tr}\, A_j - \mathrm{tr}(A_i A_j)) X_i X_j$. -/
theorem jointCharpolyCoeff_two [Algebra ℚ R] (A : ι → Matrix m m R) :
    jointCharpolyCoeff A 2 =
      (2 : ℚ)⁻¹ • ∑ i, ∑ j, ((A i).trace * (A j).trace - (A i * A j).trace) •
        (MvPolynomial.X i * MvPolynomial.X j) := by
  have h := congrArg ((2 : ℚ)⁻¹ • ·) (two_smul_jointCharpolyCoeff_two A)
  have hcancel : (2 : ℚ)⁻¹ • (2 • jointCharpolyCoeff A 2) = jointCharpolyCoeff A 2 := by
    rw [two_nsmul, smul_add, ← add_smul]; norm_num
  rwa [hcancel] at h

/-- Off-diagonal monomial coefficient of `jointCharpolyCoeff A 2`: for `i ≠ j` over a commutative
`ℚ`-algebra `R`, the coefficient of $X_i X_j$ in $q_2(X)$ equals
`(A i).trace * (A j).trace - (A i * A j).trace`. -/
theorem coeff_single_add_single_jointCharpolyCoeff_two [Algebra ℚ R]
    (A : ι → Matrix m m R) {i j : ι} (hij : i ≠ j) :
    (jointCharpolyCoeff A 2).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      (A i).trace * (A j).trace - (A i * A j).trace := by
  classical
  have hpair (a b : ι) :
      Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1 ↔
        (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have ha : ((Finsupp.single a 1 + Finsupp.single b 1 : ι →₀ ℕ) a) ≠ 0 := by simp
      rw [h, Finsupp.add_apply] at ha
      by_cases hai : a = i
      · subst hai
        exact Or.inl ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel h)⟩
      · have haj : a = j := by
          by_contra haj
          simp [Ne.symm hai, Ne.symm haj] at ha
        subst haj
        rw [add_comm (Finsupp.single i 1)] at h
        exact Or.inr ⟨rfl, Finsupp.single_left_injective one_ne_zero (add_left_cancel h)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _
  rw [jointCharpolyCoeff_two, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  have hsum :
      (∑ a : ι, ∑ b : ι,
        ((A a).trace * (A b).trace - (A a * A b).trace) •
          (if Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 1 + Finsupp.single j 1
            then (1 : R) else 0)) =
        2 • ((A i).trace * (A j).trace - (A i * A j).trace) := by
    rw [Fintype.sum_eq_add i j hij]
    · simp only [hpair, true_and, hij, hij.symm, false_and, or_false, false_or]
      have hi : (∑ b : ι, ((A i).trace * (A b).trace - (A i * A b).trace) •
          if b = j then (1 : R) else 0) = (A i).trace * (A j).trace - (A i * A j).trace := by
        rw [Fintype.sum_eq_single j] <;> simp +contextual
      have hj : (∑ b : ι, ((A j).trace * (A b).trace - (A j * A b).trace) •
          if b = i then (1 : R) else 0) = (A i).trace * (A j).trace - (A i * A j).trace := by
        rw [Fintype.sum_eq_single i]
        · simp [mul_comm (A j).trace, trace_mul_comm (A j) (A i)]
        · intro b hbi; simp [hbi]
      rw [hi, hj, two_nsmul]
    · rintro a ⟨hai, haj⟩
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hfalse : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i)) := by tauto
      have hne : Finsupp.single a 1 + Finsupp.single b 1 ≠
          Finsupp.single i 1 + Finsupp.single j 1 := (hpair a b).not.mpr hfalse
      simp [hne]
  rw [hsum, two_nsmul, smul_add, ← add_smul]
  norm_num

/-- Diagonal monomial coefficient of `jointCharpolyCoeff A 2`: over a commutative `ℚ`-algebra `R`,
the coefficient of $X_i^2$ in $q_2(X)$ equals `(2 : ℚ)⁻¹ • ((A i).trace ^ 2 - (A i ^ 2).trace)`. -/
theorem coeff_single_two_jointCharpolyCoeff_two [Algebra ℚ R]
    (A : ι → Matrix m m R) (i : ι) :
    (jointCharpolyCoeff A 2).coeff (Finsupp.single i 2) =
      (2 : ℚ)⁻¹ • ((A i).trace ^ 2 - (A i ^ 2).trace) := by
  classical
  have hdiag (a b : ι) :
      Finsupp.single a 1 + Finsupp.single b 1 = Finsupp.single i 2 ↔ a = i ∧ b = i := by
    refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, ← Finsupp.single_add]⟩
    have ha : ((Finsupp.single a 1 + Finsupp.single b 1 : ι →₀ ℕ) a) ≠ 0 := by simp
    have hb : ((Finsupp.single a 1 + Finsupp.single b 1 : ι →₀ ℕ) b) ≠ 0 := by simp
    rw [h] at ha hb
    refine ⟨by by_contra h'; simp [Ne.symm h'] at ha,
      by by_contra h'; simp [Ne.symm h'] at hb⟩
  rw [jointCharpolyCoeff_two, MvPolynomial.coeff_smul, MvPolynomial.coeff_sum]
  congr 1
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, hdiag]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single i]
    · simp [sq]
    · intro b hbi; simp [hbi]
  · intro a hai
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hai]

/-- Over a commutative `ℚ`-algebra `R`, equality of multivariable characteristic polynomials implies
`(A i * A j).trace = (B i * B j).trace` for every pair of indices `i, j : ι`. -/
theorem trace_mul_eq_of_jointCharpoly_eq [Algebra ℚ R] {A B : ι → Matrix m m R}
    (hQ : jointCharpoly A = jointCharpoly B) (i j : ι) :
    (A i * A j).trace = (B i * B j).trace := by
  have htr_i := trace_eq_of_jointCharpoly_eq hQ i
  have htr_j := trace_eq_of_jointCharpoly_eq hQ j
  have hq2 := jointCharpolyCoeff_eq_of_jointCharpoly_eq hQ 2
  by_cases hij : i = j
  · subst hij
    have hc := congrArg (fun p ↦ p.coeff (Finsupp.single i 2)) hq2
    rw [coeff_single_two_jointCharpolyCoeff_two, coeff_single_two_jointCharpolyCoeff_two,
      htr_i] at hc
    have hc2 := congrArg ((2 : ℚ) • ·) hc
    simp only [smul_smul] at hc2
    norm_num at hc2
    simpa [sq] using hc2
  · have hc := congrArg (fun p ↦ p.coeff (Finsupp.single i 1 + Finsupp.single j 1)) hq2
    rw [coeff_single_add_single_jointCharpolyCoeff_two A hij,
      coeff_single_add_single_jointCharpolyCoeff_two B hij, htr_i, htr_j] at hc
    exact sub_right_inj.mp hc

end JointCharpolyCoeff

/-! ### 6. Cofactor differential identities and partial-derivative generating formulas -/

section CofactorLaplace

variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- Row Laplace cofactor expansion: $\sum_{j} M_{ij} C_{ij} = \det M$ for every row `i : m`. -/
theorem sum_mul_cofactor_eq_det (M : Matrix m m R) (i : m) :
    ∑ j, M i j * M.cofactor i j = M.det := by
  simpa [Matrix.mul_apply] using congrArg (fun N ↦ N i i) (mul_cofactor_transpose M)

/-- Column Laplace cofactor expansion: $\sum_{i} C_{ij} M_{ij} = \det M$ for every column
`j : m`. -/
theorem sum_cofactor_mul_eq_det (M : Matrix m m R) (j : m) :
    ∑ i, M.cofactor i j * M i j = M.det := by
  simpa [Matrix.mul_apply] using congrArg (fun N ↦ N j j) (cofactor_transpose_mul M)

end CofactorLaplace

section CofactorDifferential

variable {m 𝕜 : Type*} [Fintype m] [DecidableEq m] [NontriviallyNormedField 𝕜]

/-- Fréchet differential of the matrix determinant in cofactor-transpose trace form:
`fderiv 𝕜 det M H = (M.cofactorᵀ * H).trace`, valid at singular as well as invertible matrices. -/
theorem fderiv_det_eq_trace_cofactor_transpose_mul (M H : Matrix m m 𝕜) :
    fderiv 𝕜 det M H = (M.cofactorᵀ * H).trace := by
  rw [fderiv_det_apply_adjugate, cofactor_transpose_eq_adjugate]

/-- Entrywise coordinate expansion of the Fréchet differential of `Matrix.det`:
`fderiv 𝕜 det M H = ∑ i, ∑ j, M.cofactor i j * H i j`. -/
theorem fderiv_det_eq_sum_cofactor_mul (M H : Matrix m m 𝕜) :
    fderiv 𝕜 det M H = ∑ i, ∑ j, M.cofactor i j * H i j := by
  rw [fderiv_det_eq_trace_cofactor_transpose_mul, trace]
  simp only [diag_apply]
  change (∑ j, ∑ i, M.cofactor i j * H i j) = _
  exact Finset.sum_comm

/-- Directional derivative of `Matrix.det` along a single matrix entry perturbation
`t ↦ (M + t • Matrix.single i j 1).det` at `0` equals `M.cofactor i j`. -/
theorem hasDerivAt_det_add_smul_single (M : Matrix m m 𝕜) (i j : m) :
    HasDerivAt (fun t : 𝕜 ↦ (M + t • Matrix.single i j (1 : 𝕜)).det) (M.cofactor i j) 0 := by
  have hline : HasDerivAt (fun t : 𝕜 ↦ M + t • Matrix.single i j (1 : 𝕜))
      (Matrix.single i j (1 : 𝕜)) 0 := by
    have h1 := ((hasDerivAt_id (0 : 𝕜)).smul_const (Matrix.single i j (1 : 𝕜))).const_add M
    rwa [one_smul] at h1
  have hcomp : HasDerivAt (fun t : 𝕜 ↦ (M + t • Matrix.single i j (1 : 𝕜)).det)
      (fderiv 𝕜 det M (Matrix.single i j (1 : 𝕜))) 0 :=
    (differentiable_det M).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hval : fderiv 𝕜 det M (Matrix.single i j (1 : 𝕜)) = M.cofactor i j := by
    rw [fderiv_det_eq_sum_cofactor_mul, Fintype.sum_eq_single i]
    · rw [Fintype.sum_eq_single j]
      · simp
      · intro c hcj; simp [hcj.symm]
    · intro r hri
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hri.symm]
  rwa [hval] at hcomp

/-- Entrywise partial derivative of `Matrix.det` with respect to entry `(i, j)`: varying the
`(i, j)` coordinate of `M` has derivative `M.cofactor i j` at `M i j`. -/
theorem hasDerivAt_det_update_entry (M : Matrix m m 𝕜) (i j : m) :
    HasDerivAt (fun x : 𝕜 ↦ (M.updateRow i (Function.update (M i) j x)).det)
      (M.cofactor i j) (M i j) := by
  have heq : (fun x : 𝕜 ↦ (M.updateRow i (Function.update (M i) j x)).det) =
      fun x : 𝕜 ↦ (M + (x - M i j) • Matrix.single i j (1 : 𝕜)).det := by
    funext x
    congr 1
    ext r c : 1
    by_cases hri : r = i
    · subst hri
      by_cases hcj : c = j <;> simp [hcj, Ne.symm]
    · simp [hri, Ne.symm hri]
  rw [heq]
  have hsub : HasDerivAt (fun x : 𝕜 ↦ x - M i j) 1 (M i j) :=
    (hasDerivAt_id (M i j)).sub_const (M i j)
  have hcomp :=
    (hasDerivAt_det_add_smul_single M i j).comp_of_eq (M i j) hsub (sub_self (M i j)).symm
  rw [mul_one] at hcomp
  exact hcomp

/-- Jacobi's invertible determinant derivative formula: at any matrix `M` with `IsUnit M.det`,
`fderiv 𝕜 det M H = M.det * (M⁻¹ * H).trace`. -/
theorem fderiv_det_eq_det_mul_trace_inv_mul {M : Matrix m m 𝕜} (hM : IsUnit M.det)
    (H : Matrix m m 𝕜) :
    fderiv 𝕜 det M H = M.det * (M⁻¹ * H).trace :=
  fderiv_det_apply hM H

end CofactorDifferential

section CofactorGeneratingFunction

private lemma optionEquivLeft_pderiv_none {ι R : Type*} [CommRing R]
    (f : MvPolynomial (Option ι) R) :
    MvPolynomial.optionEquivLeft R ι (MvPolynomial.pderiv none f) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft R ι f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial s c =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.optionEquivLeft_monomial,
      MvPolynomial.optionEquivLeft_monomial, Polynomial.derivative_monomial]
    have hsome : (s - Finsupp.single none 1).some = s.some := by
      ext i; simp [Finsupp.some_apply]
    have hnone : ((s - Finsupp.single none 1 : Option ι →₀ ℕ) none) = s none - 1 := by simp
    rw [hsome, hnone]
    rcases Nat.eq_zero_or_pos (s none) with hs0 | _
    · simp [hs0]
    · congr 1
      rw [← map_natCast MvPolynomial.C, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial,
        add_zero]

private lemma optionEquivLeft_iterate_pderiv_none {ι R : Type*} [CommRing R] (k : ℕ)
    (f : MvPolynomial (Option ι) R) :
    MvPolynomial.optionEquivLeft R ι ((MvPolynomial.pderiv none)^[k] f) =
      Polynomial.derivative^[k] (MvPolynomial.optionEquivLeft R ι f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', optionEquivLeft_pderiv_none, ih]

private lemma aeval_option_elim_zero_X_eq_coeff_zero {ι R : Type*} [CommRing R]
    (f : MvPolynomial (Option ι) R) :
    MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X) f =
      (MvPolynomial.optionEquivLeft R ι f).coeff 0 := by
  let ev0 : Polynomial (MvPolynomial ι R) →ₐ[R] MvPolynomial ι R :=
    Polynomial.aevalTower (AlgHom.id R (MvPolynomial ι R)) 0
  have hev0 (p : Polynomial (MvPolynomial ι R)) : ev0 p = p.coeff 0 := by
    induction p using Polynomial.induction_on' with
    | add _ _ hp hq => simp [ev0, hp, hq]
    | monomial n a => rcases n with _ | n <;> simp [ev0, ← Polynomial.C_mul_X_pow_eq_monomial]
  rw [← hev0]
  change MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X) f =
    (ev0.comp (MvPolynomial.optionEquivLeft R ι).toAlgHom) f
  congr 2
  apply MvPolynomial.algHom_ext
  rintro (_ | i) <;> simp [ev0]

variable {ι m R : Type*} [Fintype ι] [Fintype m] [DecidableEq m] [CommRing R]

/-- Formal partial derivative of `jointCharpoly A` with respect to $z_0 = X_{\mathrm{none}}$ equals
the trace of the cofactor matrix `(linearPencil A).cofactor.trace` over any commutative ring `R`. -/
theorem pderiv_none_jointCharpoly (A : ι → Matrix m m R) :
    MvPolynomial.pderiv none (jointCharpoly A) = (linearPencil A).cofactor.trace := by
  apply (MvPolynomial.optionEquivLeft R ι).injective
  rw [optionEquivLeft_pderiv_none, optionEquivLeft_jointCharpoly,
    derivative_charpoly_eq_trace_adjugate_charmatrix, ← map_optionEquivLeft_linearPencil]
  let φ : MvPolynomial (Option ι) R →+* Polynomial (MvPolynomial ι R) :=
    (MvPolynomial.optionEquivLeft R ι).toRingHom
  have hadj : ((linearPencil A).map φ).adjugate = ((linearPencil A).adjugate).map φ := by
    rw [← RingHom.mapMatrix_apply, ← φ.map_adjugate, RingHom.mapMatrix_apply]
  change ((linearPencil A).map φ).adjugate.trace = φ (linearPencil A).cofactor.trace
  rw [← trace_transpose (linearPencil A).cofactor, cofactor_transpose_eq_adjugate, hadj]
  simp [φ, trace, map_sum]

/-- Integral generating-function formula for `jointCharpolyCoeff` over any commutative ring `R`:
for `1 ≤ r` and `r ≤ Fintype.card m`, `r! • q_{|m| - r}(X)` equals the result of applying
`(MvPolynomial.pderiv none)^[r - 1]` to `(linearPencil A).cofactor.trace` and setting
$X_{\mathrm{none}} = 0$. -/
theorem factorial_smul_jointCharpolyCoeff_sub (A : ι → Matrix m m R) {r : ℕ}
    (hr1 : 1 ≤ r) (hrm : r ≤ Fintype.card m) :
    r.factorial • jointCharpolyCoeff A (Fintype.card m - r) =
      MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X)
        ((MvPolynomial.pderiv none)^[r - 1] (linearPencil A).cofactor.trace) := by
  have hiter : (MvPolynomial.pderiv none)^[r - 1] (linearPencil A).cofactor.trace =
      (MvPolynomial.pderiv none)^[r] (jointCharpoly A) := by
    rw [← pderiv_none_jointCharpoly, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hr1]
  have hcoeff : (MvPolynomial.optionEquivLeft R ι (jointCharpoly A)).coeff r =
      jointCharpolyCoeff A (Fintype.card m - r) := by
    have h := coeff_optionEquivLeft_jointCharpoly A (Nat.sub_le (Fintype.card m) r)
    rwa [Nat.sub_sub_self hrm] at h
  rw [hiter, aeval_option_elim_zero_X_eq_coeff_zero, optionEquivLeft_iterate_pderiv_none,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, hcoeff]

/-- **Cofactor generating-function formula for `jointCharpolyCoeff`.** Over any commutative
`ℚ`-algebra `R`, for `1 ≤ r` and `r ≤ Fintype.card m`,
$q_{|m| - r}(X) = \frac{1}{r!}
  \left.\frac{\partial^{r - 1}}{\partial z_0^{r - 1}} \mathrm{tr}\, C_A(z)\right|_{z_0 = 0}$. -/
theorem jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor [Algebra ℚ R]
    (A : ι → Matrix m m R) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ Fintype.card m) :
    jointCharpolyCoeff A (Fintype.card m - r) =
      (r.factorial : ℚ)⁻¹ • MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X)
        ((MvPolynomial.pderiv none)^[r - 1] (linearPencil A).cofactor.trace) := by
  rw [← factorial_smul_jointCharpolyCoeff_sub A hr1 hrm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), one_smul]

/-- Specialization of `jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor` to the
range `1 ≤ r ≤ Fintype.card m - 1` covering the non-constant coefficients
$q_1, \dots, q_{|m| - 1}$. -/
theorem jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor_of_le_pred [Algebra ℚ R]
    (A : ι → Matrix m m R) {r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ Fintype.card m - 1) :
    jointCharpolyCoeff A (Fintype.card m - r) =
      (r.factorial : ℚ)⁻¹ • MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X)
        ((MvPolynomial.pderiv none)^[r - 1] (linearPencil A).cofactor.trace) :=
  jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor A hr1 (hrm.trans (Nat.sub_le _ 1))

end CofactorGeneratingFunction

/-! ### 7. Non-vacuity witness: non-commuting $2 \times 2$ complex projections -/

section Witness

/-- Concrete pair of non-commuting $2 \times 2$ orthogonal projection matrices over `ℂ` in generic
position: $P_0 = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and
$P_1 = \frac{1}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
noncomputable def noncommutingProjPair : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => of fun r c ↦ match r, c with
    | 0, 0 => 1 | 0, 1 => 0
    | 1, 0 => 0 | 1, 1 => 0
  | 1 => of fun _ _ ↦ (2⁻¹ : ℂ)

/-- **Joint non-vacuity witness** on `noncommutingProjPair`: both matrices are self-adjoint
idempotent projections over `ℂ`, they do not commute, their multivariable characteristic polynomial
is $Q_P(z) = z_0^2 + z_0 (z_1 + z_2) + \frac{1}{2} z_1 z_2$, its homogeneous coefficients are
$q_1 = X_0 + X_1$ and $q_2 = \frac{1}{2} X_0 X_1$, its formal $z_0$-derivative equals
`(linearPencil P).cofactor.trace = 2 X_none + X_0 + X_1`, and the iterated cofactor generating
formula recovers both $q_1$ ($r = 1$) and $q_0 = 1$ ($r = 2$). -/
theorem noncommutingProjPair_witness :
    let P := noncommutingProjPair
    (∀ i, P i * P i = P i ∧ (P i)ᴴ = P i) ∧
      P 0 * P 1 ≠ P 1 * P 0 ∧
      jointCharpoly P =
        MvPolynomial.X none ^ 2 +
          MvPolynomial.X none * (MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) +
          MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X (some 0) * MvPolynomial.X (some 1) ∧
      jointCharpolyCoeff P 1 = MvPolynomial.X 0 + MvPolynomial.X 1 ∧
      jointCharpolyCoeff P 2 = MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1 ∧
      (linearPencil P).cofactor.trace =
        2 * MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1) ∧
      MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X) ((linearPencil P).cofactor.trace) =
        jointCharpolyCoeff P 1 ∧
      (2 : ℚ)⁻¹ • MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X)
        (MvPolynomial.pderiv none (linearPencil P).cofactor.trace) =
        jointCharpolyCoeff P 0 := by
  intro P
  have hproj : ∀ i, P i * P i = P i ∧ (P i)ᴴ = P i := by
    intro i
    fin_cases i <;> dsimp only <;> constructor
    · ext r c : 1
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;> norm_num [P, noncommutingProjPair]
    · ext r c : 1
      fin_cases r <;> fin_cases c <;> simp [P, noncommutingProjPair]
    · ext r c : 1
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases r <;> fin_cases c <;> norm_num [P, noncommutingProjPair]
    · ext r c : 1
      fin_cases r <;> fin_cases c <;> simp [P, noncommutingProjPair]
  have hnc : P 0 * P 1 ≠ P 1 * P 0 := by
    intro h
    have h01 := congrArg (fun M ↦ M 0 1) h
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    norm_num [P, noncommutingProjPair] at h01
  have htr0 : (P 0).trace = 1 := by
    rw [trace, Fin.sum_univ_two]; norm_num [P, noncommutingProjPair]
  have htr1 : (P 1).trace = 1 := by
    rw [trace, Fin.sum_univ_two]; norm_num [P, noncommutingProjPair]
  have htr01 : (P 0 * P 1).trace = (2⁻¹ : ℂ) := by
    rw [trace, Fin.sum_univ_two, diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [P, noncommutingProjPair]
  have hq1 : jointCharpolyCoeff P 1 = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    rw [jointCharpolyCoeff_one, Fin.sum_univ_two, htr0, htr1, one_smul, one_smul]
  have hq2 : jointCharpolyCoeff P 2 =
      MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1 := by
    have h2 := two_smul_jointCharpolyCoeff_two P
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h2
    have h00 : (P 0 * P 0).trace = 1 := by rw [(hproj 0).1, htr0]
    have h11 : (P 1 * P 1).trace = 1 := by rw [(hproj 1).1, htr1]
    have h10 : (P 1 * P 0).trace = (2⁻¹ : ℂ) := by rw [trace_mul_comm, htr01]
    rw [htr0, htr1, h00, h11, htr01, h10] at h2
    simp only [mul_one, sub_self, zero_smul, zero_add, add_zero] at h2
    have hsub2 : (1 - (2⁻¹ : ℂ)) = 2⁻¹ := by norm_num
    rw [hsub2, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul] at h2
    have heq2 : (2 : ℕ) • jointCharpolyCoeff P 2 =
        (2 : ℕ) • (MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X 0 * MvPolynomial.X 1) := by
      rw [h2, two_nsmul]; ring
    have hc := congrArg ((2 : ℚ)⁻¹ • ·) heq2
    have hcancel (q : MvPolynomial (Fin 2) ℂ) : (2 : ℚ)⁻¹ • ((2 : ℕ) • q) = q := by
      rw [two_nsmul, smul_add, ← add_smul]; norm_num
    rwa [hcancel, hcancel] at hc
  have hQ : jointCharpoly P =
      MvPolynomial.X none ^ 2 +
        MvPolynomial.X none * (MvPolynomial.X (some 0) + MvPolynomial.X (some 1)) +
        MvPolynomial.C (2⁻¹ : ℂ) * MvPolynomial.X (some 0) * MvPolynomial.X (some 1) := by
    rw [jointCharpoly_eq_sum_jointCharpolyCoeff P, Fintype.card_fin, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, jointCharpolyCoeff_zero, hq1, hq2]
    simp only [Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, map_one, map_add, map_mul,
      MvPolynomial.rename_X, MvPolynomial.rename_C]
    ring
  have hcof : (linearPencil P).cofactor.trace =
      2 * MvPolynomial.X none + MvPolynomial.X (some 0) + MvPolynomial.X (some 1) := by
    rw [← pderiv_none_jointCharpoly, hQ]
    have hnone0 : (some (0 : Fin 2) : Option (Fin 2)) ≠ none := Option.some_ne_none _
    have hnone1 : (some (1 : Fin 2) : Option (Fin 2)) ≠ none := Option.some_ne_none _
    simp only [map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hnone0,
      MvPolynomial.pderiv_X_of_ne hnone1, MvPolynomial.pderiv_C]
    ring
  have hgen1 : MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X)
      ((linearPencil P).cofactor.trace) = jointCharpolyCoeff P 1 := by
    have h := jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor P
      (r := 1) le_rfl (by decide)
    simpa [Fintype.card_fin] using h.symm
  have hgen2 : (2 : ℚ)⁻¹ • MvPolynomial.aeval (Option.elim' 0 MvPolynomial.X)
      (MvPolynomial.pderiv none (linearPencil P).cofactor.trace) = jointCharpolyCoeff P 0 := by
    have h := jointCharpolyCoeff_sub_eq_iterated_pderiv_trace_cofactor P
      (r := 2) (by decide) (by decide)
    simpa [Fintype.card_fin, Nat.factorial_two] using h.symm
  exact ⟨hproj, hnc, hQ, hq1, hq2, hcof, hgen1, hgen2⟩

end Witness

end Papers.arxiv_2306_12613
