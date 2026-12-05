module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Giorgi, Federico Zullo, "Nonlinear
   and nonlocal models of heat conduction in continuum thermodynamics", arXiv:2312.09892 (v1),
   https://arxiv.org/abs/2312.09892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Three-Dimensional Tensor Algebra, Differential Operators, and Representation Lemma

Shared canonical carriers, vector and tensor algebra, the orthogonal Representation Lemma
(`\eqref{eq:BNG}`), and classical three-dimensional differential operators for Claudio Giorgi and
Federico Zullo's *Nonlinear and nonlocal models of heat conduction in continuum thermodynamics*
(`arXiv:2312.09892v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_09892.Vec3`, `Papers.arxiv_2312_09892.Mat3`,
  `Papers.arxiv_2312_09892.IsSymmNonSingular`: three-dimensional Euclidean vectors, real
  second-order tensors, and symmetric non-singular tensors ($\mathrm{Sym}^*$).
* `Papers.arxiv_2312_09892.vecOuter`, `Papers.arxiv_2312_09892.frobeniusInner`,
  `Papers.arxiv_2312_09892.frobeniusNorm`, `Papers.arxiv_2312_09892.greenLagrangeStrain`,
  `Papers.arxiv_2312_09892.secondPiolaStress`, `Papers.arxiv_2312_09892.piolaPullback`:
  rank-one tensor product $\mathbf{u} \otimes \mathbf{v}$, Frobenius inner product and norm,
  Green--Lagrange strain, second Piola--Kirchhoff stress, and Piola vector pullback.
* `Papers.arxiv_2312_09892.representation_lemma`,
  `Papers.arxiv_2312_09892.representation_lemma_vec3`,
  `Papers.arxiv_2312_09892.representation_lemma_mat3`: orthogonal projection decomposition
  $\mathbf{Z} = g \mathbf{N} + (\mathbf{1} - \mathbf{N} \otimes \mathbf{N}) \mathbf{G}$.
* `Papers.arxiv_2312_09892.partialScalar3`, `Papers.arxiv_2312_09892.gradScalar3`,
  `Papers.arxiv_2312_09892.divVec3`, `Papers.arxiv_2312_09892.divMat3`,
  `Papers.arxiv_2312_09892.vecGrad3`, `Papers.arxiv_2312_09892.laplacianScalar3`,
  `Papers.arxiv_2312_09892.laplacianVec3`, `Papers.arxiv_2312_09892.vecConvectiveGrad3`,
  `Papers.arxiv_2312_09892.crossVec3`, `Papers.arxiv_2312_09892.curlVec3`,
  `Papers.arxiv_2312_09892.materialTimeDeriv`: classical differential operators in three
  dimensions together with chain, product, sum, and Schwarz-commutation rules.

## Source correspondence

* `main.tex` (`arXiv:2312.09892v1`):
  * Section 2 (`main.tex:386-404, 512-515`): material/spatial differential operators, strain,
    Piola stress, and Piola vector pullbacks.
  * Section 3.1 (`main.tex:579-586`): Representation Lemma `\eqref{eq:BNG}`.
  * Section 5.1 (`main.tex:797, 827`): $\mathrm{Sym}^+$ (`Matrix.PosDef`) and $\mathrm{Sym}^*$
    (`IsSymmNonSingular`).
-/

public section

namespace Papers.arxiv_2312_09892

open MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

/-! ### Three-Dimensional Vectors, Second-Order Tensors, and Basic Operations -/

/-- Three-dimensional Euclidean space $\mathbb{R}^3$ equipped with the standard $\ell^2$ inner
product and norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Real $3 \times 3$ matrices representing second-order tensors on $\mathbb{R}^3$. -/
abbrev Mat3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Action of a second-order tensor $\mathbf{A} \in \mathbb{R}^{3 \times 3}$ on a Euclidean vector
$\mathbf{u} \in \mathbb{R}^3$, defined via Mathlib's `Matrix.toEuclideanLin`. -/
noncomputable def matAct (A : Mat3) (u : Vec3) : Vec3 :=
  Matrix.toEuclideanLin A u

lemma matAct_def (A : Mat3) (u : Vec3) : matAct A u = Matrix.toEuclideanLin A u := by rfl

@[simp, grind =]
lemma matAct_apply (A : Mat3) (u : Vec3) (i : Fin 3) :
    matAct A u i = ∑ j : Fin 3, A i j * u j := by
  change (WithLp.toLp 2 (A *ᵥ u.ofLp)) i = _
  simp [Matrix.mulVec, dotProduct]

@[simp]
lemma matAct_zero_left (u : Vec3) : matAct 0 u = 0 := by
  ext i; simp

@[simp]
lemma matAct_zero_right (A : Mat3) : matAct A 0 = 0 := by
  ext i; simp

@[simp]
lemma matAct_one (u : Vec3) : matAct 1 u = u := by
  ext i; simp [Matrix.one_apply]

lemma matAct_add_left (A B : Mat3) (u : Vec3) :
    matAct (A + B) u = matAct A u + matAct B u := by
  ext i; simp [add_mul, Finset.sum_add_distrib]

lemma matAct_sub_left (A B : Mat3) (u : Vec3) :
    matAct (A - B) u = matAct A u - matAct B u := by
  ext i; simp [sub_mul, Finset.sum_sub_distrib]

lemma matAct_add_right (A : Mat3) (u v : Vec3) :
    matAct A (u + v) = matAct A u + matAct A v := by
  ext i; simp [mul_add, Finset.sum_add_distrib]

lemma matAct_sub_right (A : Mat3) (u v : Vec3) :
    matAct A (u - v) = matAct A u - matAct A v := by
  ext i; simp [mul_sub, Finset.sum_sub_distrib]

lemma matAct_neg_right (A : Mat3) (u : Vec3) :
    matAct A (-u) = -matAct A u := by
  ext i; simp

lemma matAct_smul_left (c : ℝ) (A : Mat3) (u : Vec3) :
    matAct (c • A) u = c • matAct A u := by
  ext i; simp [Finset.mul_sum, mul_assoc]

lemma matAct_smul_right (A : Mat3) (c : ℝ) (u : Vec3) :
    matAct A (c • u) = c • matAct A u := by
  ext i
  simp only [matAct_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma matAct_mul (A B : Mat3) (u : Vec3) :
    matAct (A * B) u = matAct A (matAct B u) := by
  ext i
  simp only [matAct_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma inner_matAct_left (A : Mat3) (u v : Vec3) :
    ⟪matAct A u, v⟫_ℝ = ⟪u, matAct Aᵀ v⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, matAct_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

lemma inner_matAct_symm {A : Mat3} (hA : A.IsSymm) (u v : Vec3) :
    ⟪matAct A u, v⟫_ℝ = ⟪u, matAct A v⟫_ℝ := by
  rw [inner_matAct_left, hA.eq]

lemma inner_Vec3_eq_dotProduct (u v : Vec3) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

lemma posSemidef_iff_inner_matAct {A : Mat3} :
    A.PosSemidef ↔ A.IsSymm ∧ ∀ u : Vec3, 0 ≤ ⟪u, matAct A u⟫_ℝ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine and_congr Iff.rfl ⟨fun h u ↦ ?_, fun h x ↦ ?_⟩
  · have hdot : ⟪u, matAct A u⟫_ℝ = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
      rw [inner_Vec3_eq_dotProduct, star_trivial]
      rfl
    rw [hdot]
    exact h u.ofLp
  · let u : Vec3 := WithLp.toLp 2 x
    have hdot : star x ⬝ᵥ (A *ᵥ x) = ⟪u, matAct A u⟫_ℝ := by
      rw [inner_Vec3_eq_dotProduct, star_trivial]
      rfl
    rw [hdot]
    exact h u

lemma posDef_iff_inner_matAct {A : Mat3} :
    A.PosDef ↔ A.IsSymm ∧ ∀ u : Vec3, u ≠ 0 → 0 < ⟪u, matAct A u⟫_ℝ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine and_congr Iff.rfl ⟨fun h u hu ↦ ?_, fun h x hx ↦ ?_⟩
  · have hu' : u.ofLp ≠ 0 := fun h0 ↦ hu ((WithLp.ofLp_eq_zero 2).mp h0)
    have hdot : ⟪u, matAct A u⟫_ℝ = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
      rw [inner_Vec3_eq_dotProduct, star_trivial]
      rfl
    rw [hdot]
    exact h hu'
  · let u : Vec3 := WithLp.toLp 2 x
    have hu : u ≠ 0 := fun h0 ↦ hx (by simpa [u] using congrArg WithLp.ofLp h0)
    have hdot : star x ⬝ᵥ (A *ᵥ x) = ⟪u, matAct A u⟫_ℝ := by
      rw [inner_Vec3_eq_dotProduct, star_trivial]
      rfl
    rw [hdot]
    exact h u hu

/-- Symmetric non-singular second-order tensors ($\mathbf{M} \in \mathrm{Sym}^*$), characterized by
$\mathbf{M}^T = \mathbf{M}$ and invertibility ($\det \mathbf{M} \neq 0$). -/
def IsSymmNonSingular (M : Mat3) : Prop :=
  M.IsSymm ∧ IsUnit M

lemma isSymmNonSingular_def (M : Mat3) :
    IsSymmNonSingular M = (M.IsSymm ∧ IsUnit M) := by rfl

@[simp, grind =]
lemma isSymmNonSingular_iff {M : Mat3} :
    IsSymmNonSingular M ↔ M.IsSymm ∧ M.det ≠ 0 := by
  rw [IsSymmNonSingular, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma IsSymmNonSingular.isSymm {M : Mat3} (hM : IsSymmNonSingular M) : M.IsSymm := hM.1

lemma IsSymmNonSingular.isUnit {M : Mat3} (hM : IsSymmNonSingular M) : IsUnit M := hM.2

lemma IsSymmNonSingular.det_ne_zero {M : Mat3} (hM : IsSymmNonSingular M) : M.det ≠ 0 :=
  (isSymmNonSingular_iff.mp hM).2

lemma IsSymmNonSingular.mul_inv_cancel {M : Mat3} (hM : IsSymmNonSingular M) :
    M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.2)

lemma IsSymmNonSingular.inv_mul_cancel {M : Mat3} (hM : IsSymmNonSingular M) :
    M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.2)

lemma IsSymmNonSingular.inv {M : Mat3} (hM : IsSymmNonSingular M) :
    IsSymmNonSingular M⁻¹ := by
  rw [isSymmNonSingular_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.isSymm.eq]
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hM.det_ne_zero

lemma posDef_isSymmNonSingular {M : Mat3} (hM : M.PosDef) : IsSymmNonSingular M :=
  ⟨Matrix.isHermitian_iff_isSymm.mp hM.isHermitian, hM.isUnit⟩

lemma posDef_inv {M : Mat3} (hM : M.PosDef) : M⁻¹.PosDef := by
  have hsymm : M⁻¹.IsSymm := (posDef_isSymmNonSingular hM).inv.isSymm
  rw [posDef_iff_inner_matAct]
  refine ⟨hsymm, fun u hu ↦ ?_⟩
  have hMu : matAct M⁻¹ u ≠ 0 := by
    intro h0
    have := congrArg (matAct M) h0
    rw [← matAct_mul, (posDef_isSymmNonSingular hM).mul_inv_cancel, matAct_one,
      matAct_zero_right] at this
    exact hu this
  have hpos := (posDef_iff_inner_matAct.mp hM).2 (matAct M⁻¹ u) hMu
  rwa [← matAct_mul, (posDef_isSymmNonSingular hM).mul_inv_cancel, matAct_one, real_inner_comm]
    at hpos

/-- Rank-one tensor product $(\mathbf{u} \otimes \mathbf{v})_{ij} = u_i v_j$ of two vectors in
$\mathbb{R}^3$. -/
def vecOuter (u v : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ u i * v j

lemma vecOuter_def (u v : Vec3) : vecOuter u v = Matrix.of fun i j ↦ u i * v j := by rfl

@[simp, grind =]
lemma vecOuter_apply (u v : Vec3) (i j : Fin 3) :
    vecOuter u v i j = u i * v j := by rfl

@[simp]
lemma matAct_vecOuter (u v w : Vec3) :
    matAct (vecOuter u v) w = ⟪v, w⟫_ℝ • u := by
  ext i
  simp only [matAct_apply, vecOuter_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp]
lemma vecOuter_transpose (u v : Vec3) :
    (vecOuter u v)ᵀ = vecOuter v u := by
  ext i j
  simp [Matrix.transpose_apply, mul_comm]

lemma vecOuter_mul_right (u v : Vec3) (A : Mat3) :
    vecOuter u v * A = vecOuter u (matAct Aᵀ v) := by
  ext i j
  simp only [Matrix.mul_apply, vecOuter_apply, matAct_apply, Matrix.transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

lemma vecOuter_mul_left (A : Mat3) (u v : Vec3) :
    A * vecOuter u v = vecOuter (matAct A u) v := by
  ext i j
  simp only [Matrix.mul_apply, vecOuter_apply, matAct_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Frobenius inner product $\mathbf{A} \cdot \mathbf{B} = \mathrm{tr}(\mathbf{A}^T \mathbf{B}) =
\sum_{i,j} A_{ij} B_{ij}$ on $3 \times 3$ matrices. -/
def frobeniusInner (A B : Mat3) : ℝ :=
  (Aᵀ * B).trace

lemma frobeniusInner_def (A B : Mat3) : frobeniusInner A B = (Aᵀ * B).trace := by rfl

lemma frobeniusInner_eq_sum (A B : Mat3) :
    frobeniusInner A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := by
  simp only [frobeniusInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact Finset.sum_comm

lemma frobeniusInner_comm (A B : Mat3) :
    frobeniusInner A B = frobeniusInner B A := by
  simp_rw [frobeniusInner_eq_sum, mul_comm]

@[simp]
lemma frobeniusInner_zero_left (B : Mat3) : frobeniusInner 0 B = 0 := by
  simp [frobeniusInner_def]

@[simp]
lemma frobeniusInner_zero_right (A : Mat3) : frobeniusInner A 0 = 0 := by
  simp [frobeniusInner_def]

lemma frobeniusInner_add_left (A₁ A₂ B : Mat3) :
    frobeniusInner (A₁ + A₂) B = frobeniusInner A₁ B + frobeniusInner A₂ B := by
  simp [frobeniusInner_def, Matrix.transpose_add, add_mul, Matrix.trace_add]

lemma frobeniusInner_sub_left (A₁ A₂ B : Mat3) :
    frobeniusInner (A₁ - A₂) B = frobeniusInner A₁ B - frobeniusInner A₂ B := by
  simp [frobeniusInner_def, Matrix.transpose_sub, sub_mul, Matrix.trace_sub]

lemma frobeniusInner_add_right (A B₁ B₂ : Mat3) :
    frobeniusInner A (B₁ + B₂) = frobeniusInner A B₁ + frobeniusInner A B₂ := by
  simp [frobeniusInner_def, mul_add, Matrix.trace_add]

lemma frobeniusInner_smul_left (c : ℝ) (A B : Mat3) :
    frobeniusInner (c • A) B = c * frobeniusInner A B := by
  simp [frobeniusInner_def]

lemma frobeniusInner_smul_right (c : ℝ) (A B : Mat3) :
    frobeniusInner A (c • B) = c * frobeniusInner A B := by
  simp [frobeniusInner_def]

lemma frobeniusInner_self_nonneg (A : Mat3) : 0 ≤ frobeniusInner A A := by
  rw [frobeniusInner_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

lemma frobeniusInner_self_eq_zero_iff {A : Mat3} :
    frobeniusInner A A = 0 ↔ A = 0 := by
  rw [frobeniusInner_eq_sum]
  constructor
  · intro h
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∑ j : Fin 3, A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)).mp h
    ext i j
    have h2 : A i j * A i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (A i k)).mp
        (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp h2
  · rintro rfl
    simp

/-- Euclidean norm $|\mathbf{A}| = \sqrt{\mathbf{A} \cdot \mathbf{A}}$ of a second-order tensor. -/
noncomputable def frobeniusNorm (A : Mat3) : ℝ :=
  Real.sqrt (frobeniusInner A A)

lemma frobeniusNorm_def (A : Mat3) : frobeniusNorm A = Real.sqrt (frobeniusInner A A) := by rfl

@[simp]
lemma frobeniusNorm_sq (A : Mat3) :
    frobeniusNorm A ^ 2 = frobeniusInner A A :=
  Real.sq_sqrt (frobeniusInner_self_nonneg A)

lemma frobeniusNorm_pos_of_ne_zero {A : Mat3} (hA : A ≠ 0) :
    0 < frobeniusNorm A := by
  rw [frobeniusNorm_def, Real.sqrt_pos]
  exact lt_of_le_of_ne (frobeniusInner_self_nonneg A)
    (Ne.symm (frobeniusInner_self_eq_zero_iff.not.mpr hA))

/-- Green--Lagrange strain tensor $\mathbf{E} = \tfrac{1}{2}(\mathbf{F}^T \mathbf{F} - \mathbf{1})$
associated with a deformation gradient $\mathbf{F}$. -/
noncomputable def greenLagrangeStrain (F : Mat3) : Mat3 :=
  (2 : ℝ)⁻¹ • (Fᵀ * F - 1)

lemma greenLagrangeStrain_def (F : Mat3) :
    greenLagrangeStrain F = (2 : ℝ)⁻¹ • (Fᵀ * F - 1) := by rfl

lemma greenLagrangeStrain_isSymm (F : Mat3) :
    (greenLagrangeStrain F).IsSymm := by
  rw [greenLagrangeStrain_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one]

/-- Second Piola--Kirchhoff stress tensor $\mathbf{T}_{\mathrm{RR}} = J \mathbf{F}^{-1} \mathbf{T}
\mathbf{F}^{-T}$ in the reference configuration. -/
noncomputable def secondPiolaStress (F T : Mat3) : Mat3 :=
  F.det • (F⁻¹ * T * (F⁻¹)ᵀ)

lemma secondPiolaStress_def (F T : Mat3) :
    secondPiolaStress F T = F.det • (F⁻¹ * T * (F⁻¹)ᵀ) := by rfl

/-- Piola pullback $\mathbf{q}_{\mathrm{R}} = J \mathbf{F}^{-1} \mathbf{q}$ mapping a spatial
vector field (such as heat flux $\mathbf{q}$ or extra entropy flux $\mathbf{k}$) to the reference
configuration. -/
noncomputable def piolaPullback (F : Mat3) (q : Vec3) : Vec3 :=
  F.det • matAct F⁻¹ q

lemma piolaPullback_def (F : Mat3) (q : Vec3) :
    piolaPullback F q = F.det • matAct F⁻¹ q := by rfl

@[simp]
lemma piolaPullback_apply (F : Mat3) (q : Vec3) (i : Fin 3) :
    piolaPullback F q i = F.det * ∑ j : Fin 3, F⁻¹ i j * q j := by
  simp [piolaPullback_def]

/-! ### Representation Lemma (`\eqref{eq:BNG}`) -/

/-- Orthogonal projection complement $(\mathbf{1} - \mathbf{N} \otimes \mathbf{N}) \mathbf{G} =
\mathbf{G} - \langle \mathbf{N}, \mathbf{G} \rangle \mathbf{N}$ on a real inner product space. -/
def orthogProjCompl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N G : E) : E :=
  G - ⟪N, G⟫_ℝ • N

lemma orthogProjCompl_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N G : E) :
    orthogProjCompl N G = G - ⟪N, G⟫_ℝ • N := by rfl

@[simp]
lemma orthogProjCompl_zero_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : E) : orthogProjCompl N 0 = 0 := by
  simp [orthogProjCompl_def]

lemma orthogProjCompl_vec3_eq (N G : Vec3) :
    orthogProjCompl N G = matAct (1 - vecOuter N N) G := by
  rw [orthogProjCompl_def, matAct_sub_left, matAct_one, matAct_vecOuter]

private lemma representation_lemma_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N Z : E} {g : ℝ} (hNN : ⟪N, N⟫_ℝ = 1) :
    (⟪Z, N⟫_ℝ = g ↔ ∃ G : E, Z = g • N + orthogProjCompl N G) ∧
      (∀ G : E, ⟪g • N + orthogProjCompl N G, N⟫_ℝ = g) ∧
      (⟪Z, N⟫_ℝ = g → Z = g • N + orthogProjCompl N Z) := by
  have hproj : ∀ G : E, ⟪g • N + orthogProjCompl N G, N⟫_ℝ = g := by
    intro G
    rw [orthogProjCompl_def, inner_add_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hNN, mul_one, real_inner_comm G N]
    ring
  have hself : ⟪Z, N⟫_ℝ = g → Z = g • N + orthogProjCompl N Z := by
    intro hg
    have hNZ : ⟪N, Z⟫_ℝ = g := by rw [real_inner_comm, hg]
    rw [orthogProjCompl_def, hNZ]
    abel
  refine ⟨⟨fun hg ↦ ⟨Z, hself hg⟩, ?_⟩, hproj, hself⟩
  rintro ⟨G, rfl⟩
  exact hproj G

/-- **Representation Lemma** (`main.tex:579-586`, `\eqref{eq:BNG}`): in any real inner product
space, if $\mathbf{A} \neq 0$ and $\mathbf{N} = \mathbf{A} / \|\mathbf{A}\|$, then a vector
$\mathbf{Z}$ satisfies $\langle \mathbf{Z}, \mathbf{N} \rangle = g$ if and only if there exists
$\mathbf{G}$ such that $\mathbf{Z} = g \mathbf{N} + (\mathbf{1} - \mathbf{N} \otimes \mathbf{N})
\mathbf{G}$. -/
theorem representation_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A Z : E} {g : ℝ} (hA : A ≠ 0) :
    let N := ‖A‖⁻¹ • A
    (⟪Z, N⟫_ℝ = g ↔ ∃ G : E, Z = g • N + orthogProjCompl N G) ∧
      (∀ G : E, ⟪g • N + orthogProjCompl N G, N⟫_ℝ = g) ∧
      (⟪Z, N⟫_ℝ = g → Z = g • N + orthogProjCompl N Z) := by
  have hnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have hNN : ⟪‖A‖⁻¹ • A, ‖A‖⁻¹ • A⟫_ℝ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm]
  exact representation_lemma_unit hNN

/-- Vector specialization of the Representation Lemma on $\mathbb{R}^3$ (`\eqref{eq:BNG}`),
written directly with the matrix operator $\mathbf{1} - \mathbf{N} \otimes \mathbf{N}$. -/
theorem representation_lemma_vec3 {A Z : Vec3} {g : ℝ} (hA : A ≠ 0) :
    let N := ‖A‖⁻¹ • A
    (⟪Z, N⟫_ℝ = g ↔ ∃ G : Vec3, Z = g • N + matAct (1 - vecOuter N N) G) ∧
      (∀ G : Vec3, ⟪g • N + matAct (1 - vecOuter N N) G, N⟫_ℝ = g) ∧
      (⟪Z, N⟫_ℝ = g → Z = g • N + matAct (1 - vecOuter N N) Z) := by
  have h := representation_lemma (A := A) (Z := Z) (g := g) hA
  simpa only [← orthogProjCompl_vec3_eq] using h

private lemma representation_lemma_mat3_unit {N Z : Mat3} {g : ℝ}
    (hNN : frobeniusInner N N = 1) :
    (frobeniusInner Z N = g ↔
        ∃ G : Mat3, Z = g • N + (G - frobeniusInner N G • N)) ∧
      (∀ G : Mat3, frobeniusInner (g • N + (G - frobeniusInner N G • N)) N = g) ∧
      (frobeniusInner Z N = g → Z = g • N + (Z - frobeniusInner N Z • N)) := by
  have hproj : ∀ G : Mat3, frobeniusInner (g • N + (G - frobeniusInner N G • N)) N = g := by
    intro G
    rw [frobeniusInner_add_left, frobeniusInner_sub_left, frobeniusInner_smul_left,
      frobeniusInner_smul_left, hNN, mul_one, frobeniusInner_comm G N]
    ring
  have hself : frobeniusInner Z N = g → Z = g • N + (Z - frobeniusInner N Z • N) := by
    intro hg
    rw [frobeniusInner_comm N Z, hg]
    abel
  refine ⟨⟨fun hg ↦ ⟨Z, hself hg⟩, ?_⟩, hproj, hself⟩
  rintro ⟨G, rfl⟩
  exact hproj G

/-- Tensor specialization of the Representation Lemma on $\mathbb{R}^{3 \times 3}$ equipped with
the Frobenius inner product (`main.tex:580-594`). -/
theorem representation_lemma_mat3 {A Z : Mat3} {g : ℝ} (hA : A ≠ 0) :
    let N := (frobeniusNorm A)⁻¹ • A
    (frobeniusInner Z N = g ↔
        ∃ G : Mat3, Z = g • N + (G - frobeniusInner N G • N)) ∧
      (∀ G : Mat3, frobeniusInner (g • N + (G - frobeniusInner N G • N)) N = g) ∧
      (frobeniusInner Z N = g → Z = g • N + (Z - frobeniusInner N Z • N)) := by
  have hnorm : frobeniusNorm A ≠ 0 := ne_of_gt (frobeniusNorm_pos_of_ne_zero hA)
  have hNN : frobeniusInner ((frobeniusNorm A)⁻¹ • A) ((frobeniusNorm A)⁻¹ • A) = 1 := by
    rw [frobeniusInner_smul_left, frobeniusInner_smul_right, ← frobeniusNorm_sq]
    field_simp [hnorm]
  exact representation_lemma_mat3_unit hNN

/-! ### Classical Differential Operators in Three Dimensions -/

/-- Directional partial derivative $\partial_{x_j} f(x)$ of a scalar field on $\mathbb{R}^3$. -/
noncomputable def partialScalar3 (j : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

lemma partialScalar3_def (j : Fin 3) (f : Vec3 → ℝ) (x : Vec3) :
    partialScalar3 j f x = fderiv ℝ f x (EuclideanSpace.single j 1) := by rfl

/-- Gradient $\nabla f(x) \in \mathbb{R}^3$ of a scalar field on $\mathbb{R}^3$, defined via
Mathlib's canonical `gradient`. -/
noncomputable def gradScalar3 (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  gradient f x

lemma gradScalar3_def (f : Vec3 → ℝ) (x : Vec3) : gradScalar3 f x = gradient f x := by rfl

@[simp, grind =]
lemma gradScalar3_apply (f : Vec3 → ℝ) (x : Vec3) (j : Fin 3) :
    gradScalar3 f x j = partialScalar3 j f x := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := f) (x := x) (y := EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right] at h
  change (gradient f x) j = fderiv ℝ f x (EuclideanSpace.single j 1)
  simpa using h

lemma inner_gradScalar3_left (f : Vec3 → ℝ) (x v : Vec3) :
    ⟪gradScalar3 f x, v⟫_ℝ = fderiv ℝ f x v :=
  inner_gradient_left

/-- Classical divergence $\nabla \cdot \mathbf{w}(x) = \sum_{j=0}^2 \partial_{x_j} w_j(x)$ of a
three-dimensional vector field, coinciding with `MeasureTheory.fderivDivergence`. -/
noncomputable def divVec3 (w : Vec3 → Vec3) (x : Vec3) : ℝ :=
  MeasureTheory.fderivDivergence w x

lemma divVec3_def (w : Vec3 → Vec3) (x : Vec3) :
    divVec3 w x = MeasureTheory.fderivDivergence w x := by rfl

@[simp, grind =]
lemma divVec3_apply (w : Vec3 → Vec3) (x : Vec3) :
    divVec3 w x = ∑ j : Fin 3, partialScalar3 j (fun y ↦ w y j) x := by
  rw [divVec3_def, MeasureTheory.fderivDivergence_apply]
  rfl

/-- Row-wise divergence $(\nabla \cdot \mathbf{T})_i = \sum_{j=0}^2 \partial_{x_j} T_{ij}$ of a
second-order tensor field $\mathbf{T} : \mathbb{R}^3 \to \mathbb{R}^{3 \times 3}$, matching both
the Cauchy momentum balance $\nabla \cdot \mathbf{T}$ (`\eqref{eq:1motion}`) and the flux-tensor
divergence $\nabla_{\mathrm{R}} \cdot \mathbf{Q}_{\mathrm{R}}$ (`Remark 6.1`). -/
noncomputable def divMat3 (T : Vec3 → Mat3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, partialScalar3 j (fun y ↦ T y i j) x

lemma divMat3_def (T : Vec3 → Mat3) (x : Vec3) :
    divMat3 T x = WithLp.toLp 2 fun i ↦ ∑ j : Fin 3, partialScalar3 j (fun y ↦ T y i j) x := by
  rfl

@[simp, grind =]
lemma divMat3_apply (T : Vec3 → Mat3) (x : Vec3) (i : Fin 3) :
    divMat3 T x i = ∑ j : Fin 3, partialScalar3 j (fun y ↦ T y i j) x := by rfl

/-- Vector gradient (Jacobian matrix) $(\nabla \mathbf{w})_{ij} = \partial_{x_j} w_i$ of a vector
field $\mathbf{w} : \mathbb{R}^3 \to \mathbb{R}^3$, matching $F_{iK} = \partial_{X_K} \chi_i$
(`main.tex:390`). -/
noncomputable def vecGrad3 (w : Vec3 → Vec3) (x : Vec3) : Mat3 :=
  Matrix.of fun i j ↦ partialScalar3 j (fun y ↦ w y i) x

lemma vecGrad3_def (w : Vec3 → Vec3) (x : Vec3) :
    vecGrad3 w x = Matrix.of fun i j ↦ partialScalar3 j (fun y ↦ w y i) x := by rfl

@[simp, grind =]
lemma vecGrad3_apply (w : Vec3 → Vec3) (x : Vec3) (i j : Fin 3) :
    vecGrad3 w x i j = partialScalar3 j (fun y ↦ w y i) x := by rfl

lemma trace_vecGrad3_eq_divVec3 (w : Vec3 → Vec3) (x : Vec3) :
    (vecGrad3 w x).trace = divVec3 w x := by
  simp [Matrix.trace, Matrix.diag]

/-- Scalar Laplacian $\nabla^2 f(x) = \nabla \cdot (\nabla f)(x) =
\sum_{j=0}^2 \partial_{x_j}^2 f(x)$ on $\mathbb{R}^3$. -/
noncomputable def laplacianScalar3 (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  divVec3 (gradScalar3 f) x

lemma laplacianScalar3_def (f : Vec3 → ℝ) (x : Vec3) :
    laplacianScalar3 f x = divVec3 (gradScalar3 f) x := by rfl

@[simp, grind =]
lemma laplacianScalar3_apply (f : Vec3 → ℝ) (x : Vec3) :
    laplacianScalar3 f x = ∑ j : Fin 3, partialScalar3 j (partialScalar3 j f) x := by
  simp [laplacianScalar3_def]

/-- Componentwise vector Laplacian $(\nabla^2 \mathbf{q})_i = \nabla^2 q_i =
(\nabla \cdot \nabla \mathbf{q})_i$ (`main.tex:1513`). -/
noncomputable def laplacianVec3 (q : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  divMat3 (vecGrad3 q) x

lemma laplacianVec3_def (q : Vec3 → Vec3) (x : Vec3) :
    laplacianVec3 q x = divMat3 (vecGrad3 q) x := by rfl

@[simp, grind =]
lemma laplacianVec3_apply (q : Vec3 → Vec3) (x : Vec3) (i : Fin 3) :
    laplacianVec3 q x i = laplacianScalar3 (fun y ↦ q y i) x := by
  simp [laplacianVec3_def, laplacianScalar3_apply]

/-- Contraction $(\mathbf{q} \nabla_{\mathrm{R}} \mathbf{q})_j = \sum_{i=0}^2 q_i \partial_{X_j}
q_i = ((\nabla_{\mathrm{R}} \mathbf{q})^T \mathbf{q})_j$ used in the Guyer--Krumhansl extra
entropy flux (`main.tex:1507, 1567, 1609`). -/
noncomputable def vecConvectiveGrad3 (q : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  matAct (vecGrad3 q x)ᵀ (q x)

lemma vecConvectiveGrad3_def (q : Vec3 → Vec3) (x : Vec3) :
    vecConvectiveGrad3 q x = matAct (vecGrad3 q x)ᵀ (q x) := by rfl

@[simp, grind =]
lemma vecConvectiveGrad3_apply (q : Vec3 → Vec3) (x : Vec3) (j : Fin 3) :
    vecConvectiveGrad3 q x j = ∑ i : Fin 3, q x i * partialScalar3 j (fun y ↦ q y i) x := by
  simp only [vecConvectiveGrad3_def, matAct_apply, Matrix.transpose_apply, vecGrad3_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Real three-dimensional cross product $\mathbf{u} \times \mathbf{v}$ on `Vec3`. -/
def crossVec3 (u v : Vec3) : Vec3 :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

lemma crossVec3_def (u v : Vec3) : crossVec3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by rfl

@[simp] lemma crossVec3_apply_zero (u v : Vec3) :
    crossVec3 u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp] lemma crossVec3_apply_one (u v : Vec3) :
    crossVec3 u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp] lemma crossVec3_apply_two (u v : Vec3) :
    crossVec3 u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Classical curl $\nabla \times \mathbf{w}$ of a real vector field on $\mathbb{R}^3$. -/
noncomputable def curlVec3 (w : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  WithLp.toLp 2
    ![partialScalar3 1 (fun y ↦ w y 2) x - partialScalar3 2 (fun y ↦ w y 1) x,
      partialScalar3 2 (fun y ↦ w y 0) x - partialScalar3 0 (fun y ↦ w y 2) x,
      partialScalar3 0 (fun y ↦ w y 1) x - partialScalar3 1 (fun y ↦ w y 0) x]

lemma curlVec3_def (w : Vec3 → Vec3) (x : Vec3) :
    curlVec3 w x =
      WithLp.toLp 2
        ![partialScalar3 1 (fun y ↦ w y 2) x - partialScalar3 2 (fun y ↦ w y 1) x,
          partialScalar3 2 (fun y ↦ w y 0) x - partialScalar3 0 (fun y ↦ w y 2) x,
          partialScalar3 0 (fun y ↦ w y 1) x - partialScalar3 1 (fun y ↦ w y 0) x] := by rfl

@[simp] lemma curlVec3_apply_zero (w : Vec3 → Vec3) (x : Vec3) :
    curlVec3 w x 0 = partialScalar3 1 (fun y ↦ w y 2) x - partialScalar3 2 (fun y ↦ w y 1) x := by
  rfl

@[simp] lemma curlVec3_apply_one (w : Vec3 → Vec3) (x : Vec3) :
    curlVec3 w x 1 = partialScalar3 2 (fun y ↦ w y 0) x - partialScalar3 0 (fun y ↦ w y 2) x := by
  rfl

@[simp] lemma curlVec3_apply_two (w : Vec3 → Vec3) (x : Vec3) :
    curlVec3 w x 2 = partialScalar3 0 (fun y ↦ w y 1) x - partialScalar3 1 (fun y ↦ w y 0) x := by
  rfl

/-- Material time derivative $\dot{g}(\mathbf{x}, t) = \partial_t g(\mathbf{x}, t) +
(\mathbf{v}(\mathbf{x}, t) \cdot \nabla) g(\mathbf{x}, t)$ of an Eulerian field (`main.tex:399`). -/
noncomputable def materialTimeDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Vec3 → ℝ → Vec3) (g : Vec3 → ℝ → E) (x : Vec3) (t : ℝ) : E :=
  deriv (fun s ↦ g x s) t + fderiv ℝ (fun y ↦ g y t) x (v x t)

lemma materialTimeDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Vec3 → ℝ → Vec3) (g : Vec3 → ℝ → E) (x : Vec3) (t : ℝ) :
    materialTimeDeriv v g x t =
      deriv (fun s ↦ g x s) t + fderiv ℝ (fun y ↦ g y t) x (v x t) := by rfl

/-! ### Reusable Calculus Lemmas for `partialScalar3` -/

lemma hasFDerivAt_coord3 (i : Fin 3) (x : Vec3) :
    HasFDerivAt (fun y : Vec3 ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

lemma differentiableAt_coord3 (i : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y : Vec3 ↦ y i) x :=
  (hasFDerivAt_coord3 i x).differentiableAt

lemma partialScalar3_coord (i j : Fin 3) (x : Vec3) :
    partialScalar3 j (fun y : Vec3 ↦ y i) x = if i = j then 1 else 0 := by
  rw [partialScalar3_def, (hasFDerivAt_coord3 i x).fderiv]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.proj]

lemma fderiv_eq_sum_partialScalar3 (f : Vec3 → ℝ) (x u : Vec3) :
    fderiv ℝ f x u = ∑ k : Fin 3, partialScalar3 k f x * u k := by
  have hu : u = ∑ k : Fin 3, u k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm, partialScalar3_def]

lemma partialScalar3_comp_vec3 {g : Vec3 → ℝ} {φ : Vec3 → Vec3} {X : Vec3}
    (hg : DifferentiableAt ℝ g (φ X)) (hφ : DifferentiableAt ℝ φ X) (K : Fin 3) :
    partialScalar3 K (fun Y ↦ g (φ Y)) X =
      ∑ i : Fin 3, partialScalar3 i g (φ X) * vecGrad3 φ X i K := by
  have hcomp : fderiv ℝ (g ∘ φ) X = (fderiv ℝ g (φ X)).comp (fderiv ℝ φ X) :=
    fderiv_comp X hg hφ
  rw [partialScalar3_def]
  change fderiv ℝ (g ∘ φ) X (EuclideanSpace.single K 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply, fderiv_eq_sum_partialScalar3 g (φ X)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hp : HasFDerivAt (fun Y ↦ φ Y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ φ X)) X :=
    (hasFDerivAt_coord3 i (φ X)).comp X hφ.hasFDerivAt
  rw [vecGrad3_apply, partialScalar3_def, hp.fderiv, ContinuousLinearMap.comp_apply]
  rfl

lemma partialScalar3_const (j : Fin 3) (c : ℝ) (x : Vec3) :
    partialScalar3 j (fun _ ↦ c) x = 0 := by
  simp [partialScalar3_def]

lemma partialScalar3_add {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialScalar3 j (fun y ↦ f y + g y) x = partialScalar3 j f x + partialScalar3 j g x := by
  have h : HasFDerivAt (fun y ↦ f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  rw [partialScalar3_def, h.fderiv, add_apply, ← partialScalar3_def, ← partialScalar3_def]

lemma partialScalar3_sub {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialScalar3 j (fun y ↦ f y - g y) x = partialScalar3 j f x - partialScalar3 j g x := by
  have h : HasFDerivAt (fun y ↦ f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  rw [partialScalar3_def, h.fderiv, sub_apply, ← partialScalar3_def, ← partialScalar3_def]

lemma partialScalar3_smul (j : Fin 3) (c : ℝ) {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    partialScalar3 j (fun y ↦ c * f y) x = c * partialScalar3 j f x := by
  have hc : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x := hf.hasFDerivAt.const_mul c
  rw [partialScalar3_def, hc.fderiv, smul_apply, smul_eq_mul, ← partialScalar3_def]

lemma partialScalar3_mul {f g : Vec3 → ℝ} {x : Vec3} (j : Fin 3)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialScalar3 j (fun y ↦ f y * g y) x =
      partialScalar3 j f x * g x + f x * partialScalar3 j g x := by
  have h : HasFDerivAt (fun y ↦ f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [partialScalar3_def, h.fderiv, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, ← partialScalar3_def, ← partialScalar3_def]
  ring

lemma partialScalar3_sum {ι : Type*} (s : Finset ι) {f : ι → Vec3 → ℝ} {x : Vec3}
    (j : Fin 3) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    partialScalar3 j (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, partialScalar3 j (f i) x := by
  have h := HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt (x := x)
  have hfun : (∑ i ∈ s, f i) = fun y ↦ ∑ i ∈ s, f i y := by
    ext y; simp
  rw [← hfun] at *
  rw [partialScalar3_def, h.fderiv, sum_apply]
  rfl

lemma partialScalar3_comm {f : Vec3 → ℝ} {x : Vec3} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialScalar3 i (partialScalar3 j f) x = partialScalar3 j (partialScalar3 i f) x := by
  have eval_deriv : ∀ a b : Fin 3,
      partialScalar3 a (partialScalar3 b f) x =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    rw [partialScalar3_def]
    have hfun : partialScalar3 b f = fun z ↦ fderiv ℝ f z (EuclideanSpace.single b 1) := by
      ext z; exact partialScalar3_def b f z
    rw [hfun, (hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single b 1)).fderiv]
    rfl
  rw [eval_deriv i j, eval_deriv j i]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Mixed space-time partial derivative symmetry $\partial_{X_K}(\partial_t g) =
\partial_t(\partial_{X_K} g)$ at a $C^2$ space-time point `(X, t)`. -/
lemma partialScalar3_deriv_comm {g : Vec3 → ℝ → ℝ} {X : Vec3} {t : ℝ}
    (hg : ContDiffAt ℝ 2 (fun p : Vec3 × ℝ ↦ g p.1 p.2) (X, t)) (K : Fin 3) :
    partialScalar3 K (fun Y ↦ deriv (fun s ↦ g Y s) t) X =
      deriv (fun s ↦ partialScalar3 K (fun Y ↦ g Y s) X) t := by
  let G : Vec3 × ℝ → ℝ := fun p ↦ g p.1 p.2
  have hG : ContDiffAt ℝ 2 G (X, t) := hg
  let eK : Vec3 × ℝ := (EuclideanSpace.single K 1, 0)
  let et : Vec3 × ℝ := (0, 1)
  have hev_t : (fun Y ↦ deriv (fun s ↦ g Y s) t) =ᶠ[nhds X] fun Y ↦ fderiv ℝ G (Y, t) et := by
    have hopen : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ G p :=
      (hG.eventually (by simp)).mp
        (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
    have hX : ∀ᶠ Y in nhds X, DifferentiableAt ℝ G (Y, t) :=
      (continuousAt_id.prodMk continuousAt_const).eventually hopen
    filter_upwards [hX] with Y hY
    have h1 : HasDerivAt (fun s ↦ g Y s) (fderiv ℝ G (Y, t) et) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ (Y, s)) et t :=
        (hasDerivAt_const t Y).prodMk (hasDerivAt_id t)
      exact hY.hasFDerivAt.comp_hasDerivAt t hp
    exact h1.deriv
  have hev_K : (fun s ↦ partialScalar3 K (fun Y ↦ g Y s) X) =ᶠ[nhds t]
      fun s ↦ fderiv ℝ G (X, s) eK := by
    have hopen : ∀ᶠ p in nhds (X, t), DifferentiableAt ℝ G p :=
      (hG.eventually (by simp)).mp
        (Filter.Eventually.of_forall fun p hp ↦ hp.differentiableAt (by simp))
    have ht : ∀ᶠ s in nhds t, DifferentiableAt ℝ G (X, s) :=
      (continuousAt_const.prodMk continuousAt_id).eventually hopen
    filter_upwards [ht] with s hs
    have h1 : HasFDerivAt (G ∘ fun Y : Vec3 ↦ (Y, s))
        ((fderiv ℝ G (X, s)).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) X :=
      HasFDerivAt.comp X hs.hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) X s)
    change fderiv ℝ (G ∘ fun Y : Vec3 ↦ (Y, s)) X (EuclideanSpace.single K 1) = _
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [partialScalar3_def, hev_t.fderiv_eq, hev_K.deriv_eq]
  have hdK : HasFDerivAt ((fun p : Vec3 × ℝ ↦ fderiv ℝ G p et) ∘ fun Y : Vec3 ↦ (Y, t))
      (((fderiv ℝ (fderiv ℝ G) (X, t)).flip et).comp (ContinuousLinearMap.inl ℝ Vec3 ℝ)) X := by
    have h2 := hG.hasFDerivAt_fderiv_apply le_rfl et
    exact HasFDerivAt.comp X h2 (hasFDerivAt_prodMk_left (𝕜 := ℝ) X t)
  have hdt : HasDerivAt (fun s ↦ fderiv ℝ G (X, s) eK)
      (fderiv ℝ (fderiv ℝ G) (X, t) et eK) t := by
    have h2 := hG.hasFDerivAt_fderiv_apply le_rfl eK
    have hp : HasDerivAt (fun s : ℝ ↦ (X, s)) et t :=
      (hasDerivAt_const t X).prodMk (hasDerivAt_id t)
    exact h2.comp_hasDerivAt t hp
  change fderiv ℝ ((fun p : Vec3 × ℝ ↦ fderiv ℝ G p et) ∘ fun Y : Vec3 ↦ (Y, t)) X
    (EuclideanSpace.single K 1) = _
  rw [hdK.fderiv, hdt.deriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.inl_apply]
  exact (hG.isSymmSndFDerivAt (by simp)).eq eK et

end Papers.arxiv_2312_09892
