module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "Linear Fractional
   Self-Maps of the Unit Ball in $\mathbb{C}^N$", arXiv:2310.00787,
   https://arxiv.org/abs/2310.00787v1, DOI: https://doi.org/10.4153/S0008439523000887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Dimensional Linear Fractional Maps and Martín's Unit-Disc Criterion

This module develops linear fractional maps on $\mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`), their
$(n + 1) \times (n + 1)$ homogeneous block matrices, Martín's unit-disc self-map criterion, and the
two-variable example from Michael R. Pilla, *Linear Fractional Self-Maps of the Unit Ball in
$\mathbb{C}^N$* (`arXiv:2310.00787`).

## Main declarations

* `finSumUnitEquiv`: canonical equivalence `Fin n ⊕ Unit ≃ Fin (n + 1)`.
* `LinearFractionalMap`: $\phi(z) = \frac{Az + B}{\langle z, C\rangle + D}$ on
  `EuclideanSpace ℂ (Fin n)`, with `denom`, `num`, `domain`, `apply`, `matrix`, `matrixFin`,
  `ofMatrix`, `ofMatrixFin`, `id`, `comp`, and `inv`.
* `LinearFractionalMap.matrix_comp`, `LinearFractionalMap.apply_comp`,
  `LinearFractionalMap.apply_inv_left`, `LinearFractionalMap.apply_inv_right`,
  `LinearFractionalMap.injOn_domain_iff_isUnit_matrix`: matrix functoriality and domain
  injectivity criterion.
* `LinearFractionalMap.poleFree_closedBall_iff`, `LinearFractionalMap.poleFree_ball_iff`:
  pole-free criteria on closed and open unit balls.
* `LinearFractionalMap.ofScalar`, `unitDiscLfmPoleFree_iff`, `martin_selfMap_unitDisc_iff`,
  `martin_selfMap_unitDisc_poleFree_iff`, `martin_selfMap_unitDisc_ofScalar_iff`,
  `martin_selfMap_unitDisc_lfm_iff`: one-dimensional LFMs and Martín's unit-disc self-map
  criterion.
* `examplePhi`, `examplePhi_closedBall_subset_domain`, `isUnit_examplePhi_matrix`,
  `examplePhi_apply_zero`, `examplePhi_apply_e0`: concrete non-degenerate two-dimensional LFM
  witness.

## Source correspondence

* `main.tex` (`arXiv:2310.00787`):
  * Section 2, 1D LFMs and Martín's theorem: `LinearFractionalMap.ofScalar`,
    `LinearFractionalMap.det_matrixFin_ofScalar`, `LinearFractionalMap.isUnit_matrix_ofScalar_iff`,
    `unitDiscLfmPoleFree_iff`, `martin_selfMap_unitDisc_iff`,
    `martin_selfMap_unitDisc_poleFree_iff`, `martin_selfMap_unitDisc_ofScalar_iff`,
    `martin_selfMap_unitDisc_lfm_iff`, `LinearFractionalMap.selfMap_ball_fin_one_iff`.
  * Section 2, : `LinearFractionalMap`, `LinearFractionalMap.domain`,
    `LinearFractionalMap.apply`, `LinearFractionalMap.matrix`, `LinearFractionalMap.matrixFin`,
    `LinearFractionalMap.matrix_comp`, `LinearFractionalMap.apply_comp`,
    `LinearFractionalMap.apply_inv_left`, `LinearFractionalMap.apply_inv_right`,
    `LinearFractionalMap.injOn_domain_iff_isUnit_matrix`,
    `LinearFractionalMap.poleFree_closedBall_iff`, `LinearFractionalMap.poleFree_ball_iff`.
  * Section 6, concluding example: `examplePhi`, `examplePhi_closedBall_subset_domain`,
    `isUnit_examplePhi_matrix`, `examplePhi_apply_zero`, `examplePhi_apply_e0`.

## Formalization Notes

* Following , avoiding poles on $\mathbb{B}^n$ is equivalent to $\|C\| \le \|D\|$ with
  $D \ne 0$ when $C = 0$ (`LinearFractionalMap.poleFree_ball_iff`, `unitDiscLfmPoleFree_iff`),
  whereas $\|C\| < \|D\|$ characterizes pole-freeness on $\overline{\mathbb{B}^n}$
  (`LinearFractionalMap.poleFree_closedBall_iff`) and holds automatically for invertible self-maps
  of $\mathbb{D}$ (`martin_selfMap_unitDisc_iff`).
* Domain injectivity implies invertibility of $m_\phi$ once `φ.C ≠ 0 ∨ φ.D ≠ 0`
  (`LinearFractionalMap.injOn_domain_iff_isUnit_matrix`).
-/

@[expose] public section

namespace Papers.arxiv_2310_00787

open scoped Matrix

noncomputable section

/-- Canonical equivalence `Fin n ⊕ Unit ≃ Fin (n + 1)` mapping `Sum.inl i` to `i.castSucc` and
`Sum.inr ()` to `Fin.last n`. -/
def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by
    rcases x with i | ⟨⟩
    · exact Fin.lastCases_castSucc i
    · exact Fin.lastCases_last
  right_inv k := Fin.lastCases (by simp) (fun i ↦ by simp) k

@[simp]
theorem finSumUnitEquiv_apply_inl {n : ℕ} (i : Fin n) :
    finSumUnitEquiv n (Sum.inl i) = i.castSucc := rfl

@[simp]
theorem finSumUnitEquiv_apply_inr (n : ℕ) (u : Unit) :
    finSumUnitEquiv n (Sum.inr u) = Fin.last n := rfl

@[simp]
theorem finSumUnitEquiv_symm_castSucc {n : ℕ} (i : Fin n) :
    (finSumUnitEquiv n).symm i.castSucc = Sum.inl i := by simp [finSumUnitEquiv]

@[simp]
theorem finSumUnitEquiv_symm_last (n : ℕ) :
    (finSumUnitEquiv n).symm (Fin.last n) = Sum.inr () := by simp [finSumUnitEquiv]

/-- A linear fractional map $\phi(z) = \frac{Az + B}{\langle z, C\rangle + D}$ on
`EuclideanSpace ℂ (Fin n)`, where `inner ℂ C z = ∑ i, starRingEnd ℂ (C i) * z i = C^* z`. -/
@[ext]
structure LinearFractionalMap (n : ℕ) where
  /-- Linear $n \times n$ matrix coefficient in the numerator $Az + B$. -/
  A : Matrix (Fin n) (Fin n) ℂ
  /-- Constant translation vector in the numerator $Az + B$. -/
  B : EuclideanSpace ℂ (Fin n)
  /-- Covector parameter in the denominator $\langle z, C\rangle + D = C^* z + D$. -/
  C : EuclideanSpace ℂ (Fin n)
  /-- Scalar constant term in the denominator $\langle z, C\rangle + D$. -/
  D : ℂ

namespace LinearFractionalMap

section

variable {n : ℕ}

/-- Affine scalar denominator $\langle z, C\rangle + D = C^* z + D$ of `φ` at `z`. -/
def denom (φ : LinearFractionalMap n) (z : EuclideanSpace ℂ (Fin n)) : ℂ := inner ℂ φ.C z + φ.D

/-- Unfolded function definition of `LinearFractionalMap.denom`. -/
theorem denom_def (φ : LinearFractionalMap n) : φ.denom = fun z ↦ inner ℂ φ.C z + φ.D := rfl

@[simp] theorem denom_apply (φ : LinearFractionalMap n) (z : EuclideanSpace ℂ (Fin n)) :
    φ.denom z = inner ℂ φ.C z + φ.D := rfl

/-- Affine vector numerator $Az + B$ of `φ` at `z`. -/
def num (φ : LinearFractionalMap n) (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (φ.A *ᵥ z.ofLp) + φ.B

/-- Unfolded function definition of `LinearFractionalMap.num`. -/
theorem num_def (φ : LinearFractionalMap n) :
    φ.num = fun z ↦ WithLp.toLp 2 (φ.A *ᵥ z.ofLp) + φ.B := rfl

@[simp] theorem num_apply (φ : LinearFractionalMap n) (z : EuclideanSpace ℂ (Fin n)) :
    φ.num z = WithLp.toLp 2 (φ.A *ᵥ z.ofLp) + φ.B := rfl

/-- Natural domain `{z | φ.denom z ≠ 0}` on which the denominator of `φ` is nonvanishing. -/
def domain (φ : LinearFractionalMap n) : Set (EuclideanSpace ℂ (Fin n)) := {z | φ.denom z ≠ 0}

/-- Unfolded set definition of `LinearFractionalMap.domain`. -/
theorem domain_def (φ : LinearFractionalMap n) : φ.domain = {z | φ.denom z ≠ 0} := rfl

@[simp] theorem mem_domain_iff {φ : LinearFractionalMap n} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ φ.domain ↔ φ.denom z ≠ 0 := Iff.rfl

/-- The natural domain of any linear fractional map in $\mathbb{C}^n$ is open. -/
theorem isOpen_domain (φ : LinearFractionalMap n) : IsOpen φ.domain :=
  isOpen_ne_fun ((continuous_const.inner continuous_id).add continuous_const) continuous_const

/-- The domain of `φ` is nonempty if and only if `φ.C ≠ 0 ∨ φ.D ≠ 0`. -/
theorem domain_nonempty_iff (φ : LinearFractionalMap n) :
    φ.domain.Nonempty ↔ φ.C ≠ 0 ∨ φ.D ≠ 0 := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra h_both; push Not at h_both; exact hz (by simp [h_both.1, h_both.2])
  · by_cases hD : φ.D ≠ 0
    · exact ⟨0, by simpa using hD⟩
    · push Not at hD
      have hC : φ.C ≠ 0 := h.resolve_right (not_not.mpr hD)
      refine ⟨φ.C, ?_⟩
      rw [mem_domain_iff, denom_apply, hD, add_zero, inner_self_eq_norm_sq_to_K]
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hC))

/-- Pointwise evaluation $(\langle z, C\rangle + D)^{-1} (Az + B)$ of `φ` at `z`. -/
def apply (φ : LinearFractionalMap n) (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  (φ.denom z)⁻¹ • φ.num z

/-- Pointwise formula for `LinearFractionalMap.apply`. -/
theorem apply_def (φ : LinearFractionalMap n) (z : EuclideanSpace ℂ (Fin n)) :
    φ.apply z = (φ.denom z)⁻¹ • φ.num z := rfl

@[simp] theorem apply_zero (φ : LinearFractionalMap n) : φ.apply 0 = φ.D⁻¹ • φ.B := by
  simp [apply_def]

/-- Associated block matrix $m_\phi = \begin{pmatrix} A & B \\ C^* & D \end{pmatrix}$ indexed by
`Fin n ⊕ Unit`. -/
def matrix (φ : LinearFractionalMap n) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ :=
  Matrix.fromBlocks φ.A (Matrix.replicateCol Unit φ.B.ofLp)
    (Matrix.replicateRow Unit (star φ.C.ofLp)) (Matrix.of fun _ _ ↦ φ.D)

/-- Unfolded block-matrix formula for `LinearFractionalMap.matrix`. -/
theorem matrix_def (φ : LinearFractionalMap n) :
    φ.matrix = Matrix.fromBlocks φ.A (Matrix.replicateCol Unit φ.B.ofLp)
      (Matrix.replicateRow Unit (star φ.C.ofLp)) (Matrix.of fun _ _ ↦ φ.D) := rfl

/-- Associated $(n + 1) \times (n + 1)$ matrix indexed by `Fin (n + 1)` via `finSumUnitEquiv n`. -/
def matrixFin (φ : LinearFractionalMap n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.reindex (finSumUnitEquiv n) (finSumUnitEquiv n) φ.matrix

/-- Unfolded definition of `LinearFractionalMap.matrixFin`. -/
theorem matrixFin_def (φ : LinearFractionalMap n) :
    φ.matrixFin = Matrix.reindex (finSumUnitEquiv n) (finSumUnitEquiv n) φ.matrix := rfl

@[simp] theorem matrixFin_castSucc_castSucc (φ : LinearFractionalMap n) (i j : Fin n) :
    φ.matrixFin i.castSucc j.castSucc = φ.A i j := by simp [matrixFin_def, matrix_def]

@[simp] theorem matrixFin_castSucc_last (φ : LinearFractionalMap n) (i : Fin n) :
    φ.matrixFin i.castSucc (Fin.last n) = φ.B i := by simp [matrixFin_def, matrix_def]

@[simp] theorem matrixFin_last_castSucc (φ : LinearFractionalMap n) (j : Fin n) :
    φ.matrixFin (Fin.last n) j.castSucc = starRingEnd ℂ (φ.C j) := by
  simp [matrixFin_def, matrix_def]

@[simp] theorem matrixFin_last_last (φ : LinearFractionalMap n) :
    φ.matrixFin (Fin.last n) (Fin.last n) = φ.D := by simp [matrixFin_def, matrix_def]

/-- Reconstructs a linear fractional map on $\mathbb{C}^n$ from its `Fin n ⊕ Unit` block matrix. -/
def ofMatrix (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ) : LinearFractionalMap n where
  A := fun i j ↦ M (Sum.inl i) (Sum.inl j)
  B := WithLp.toLp 2 (fun i ↦ M (Sum.inl i) (Sum.inr ()))
  C := WithLp.toLp 2 (fun i ↦ star (M (Sum.inr ()) (Sum.inl i)))
  D := M (Sum.inr ()) (Sum.inr ())

/-- Unfolded definition of `LinearFractionalMap.ofMatrix`. -/
theorem ofMatrix_def (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ) :
    ofMatrix M =
      { A := fun i j ↦ M (Sum.inl i) (Sum.inl j)
        B := WithLp.toLp 2 (fun i ↦ M (Sum.inl i) (Sum.inr ()))
        C := WithLp.toLp 2 (fun i ↦ star (M (Sum.inr ()) (Sum.inl i)))
        D := M (Sum.inr ()) (Sum.inr ()) } := rfl

@[simp] theorem matrix_ofMatrix (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℂ) :
    (ofMatrix M).matrix = M := by
  ext i j; rcases i with i | ⟨⟩
  · rcases j with j | ⟨⟩ <;> rfl
  · rcases j with j | ⟨⟩
    · exact star_star (M (Sum.inr ()) (Sum.inl j))
    · rfl

@[simp] theorem ofMatrix_matrix (φ : LinearFractionalMap n) : ofMatrix φ.matrix = φ := by
  ext <;> simp [matrix_def, ofMatrix_def]

/-- Reconstructs a linear fractional map on $\mathbb{C}^n$ from an $(n + 1) \times (n + 1)$ matrix
indexed by `Fin (n + 1)`. -/
def ofMatrixFin (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : LinearFractionalMap n :=
  ofMatrix (Matrix.reindex (finSumUnitEquiv n).symm (finSumUnitEquiv n).symm M)

/-- Unfolded definition of `LinearFractionalMap.ofMatrixFin`. -/
theorem ofMatrixFin_def (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ofMatrixFin M = ofMatrix (Matrix.reindex (finSumUnitEquiv n).symm (finSumUnitEquiv n).symm M) :=
  rfl

@[simp] theorem matrixFin_ofMatrixFin (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (ofMatrixFin M).matrixFin = M := by simp [matrixFin_def, ofMatrixFin_def]

@[simp]
theorem ofMatrixFin_matrixFin (φ : LinearFractionalMap n) : ofMatrixFin φ.matrixFin = φ := by
  simp [matrixFin_def, ofMatrixFin_def]

@[simp]
theorem det_matrixFin (φ : LinearFractionalMap n) : φ.matrixFin.det = φ.matrix.det :=
  Matrix.det_reindex_self (finSumUnitEquiv n) φ.matrix

@[simp]
theorem isUnit_matrixFin_iff (φ : LinearFractionalMap n) :
    IsUnit φ.matrixFin ↔ IsUnit φ.matrix := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, det_matrixFin]

private def homogVec (z : EuclideanSpace ℂ (Fin n)) : Fin n ⊕ Unit → ℂ :=
  Sum.elim z.ofLp (fun _ ↦ 1)

private lemma matrix_mulVec_sumElim (φ : LinearFractionalMap n)
    (u : EuclideanSpace ℂ (Fin n)) (t : ℂ) :
    φ.matrix *ᵥ Sum.elim u.ofLp (fun _ ↦ t) =
      Sum.elim (φ.A *ᵥ u.ofLp + t • φ.B.ofLp) (fun _ ↦ inner ℂ φ.C u + t * φ.D) := by
  ext (i | ⟨⟩)
  · simp [matrix_def, Matrix.mulVec, dotProduct, mul_comm t]
  · simp [matrix_def, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

private lemma matrix_mulVec_homogVec (φ : LinearFractionalMap n) (z : EuclideanSpace ℂ (Fin n)) :
    φ.matrix *ᵥ homogVec z = Sum.elim (φ.num z).ofLp (fun _ ↦ φ.denom z) := by
  simpa [homogVec, num_apply, denom_apply] using matrix_mulVec_sumElim φ z 1

private lemma matrix_mulVec_homogVec_of_mem_domain {φ : LinearFractionalMap n}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ φ.domain) :
    φ.matrix *ᵥ homogVec z = φ.denom z • homogVec (φ.apply z) := by
  rw [mem_domain_iff] at hz; rw [matrix_mulVec_homogVec]; ext (i | u)
  · simp only [homogVec, apply_def, Sum.elim_inl, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hz]
  · simp [homogVec]

end

/-- Identity linear fractional map $z \mapsto z$ on `EuclideanSpace ℂ (Fin n)`. -/
def id (n : ℕ) : LinearFractionalMap n := { A := 1, B := 0, C := 0, D := 1 }

/-- Unfolded definition of `LinearFractionalMap.id`. -/
theorem id_def (n : ℕ) : LinearFractionalMap.id n = { A := 1, B := 0, C := 0, D := 1 } := rfl

section

variable {n : ℕ}

@[simp] theorem matrix_id : (LinearFractionalMap.id n).matrix = 1 := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [matrix_def, id_def, Matrix.one_apply]

@[simp] theorem matrixFin_id : (LinearFractionalMap.id n).matrixFin = 1 := by
  change Matrix.reindexAlgEquiv ℂ ℂ (finSumUnitEquiv n) (LinearFractionalMap.id n).matrix = 1
  rw [matrix_id, map_one]

/-- The denominator of `LinearFractionalMap.id n` is identically `1`. -/
theorem denom_id (z : EuclideanSpace ℂ (Fin n)) : (LinearFractionalMap.id n).denom z = 1 := by
  simp [id_def]

/-- The numerator of `LinearFractionalMap.id n` at `z` is `z`. -/
theorem num_id (z : EuclideanSpace ℂ (Fin n)) : (LinearFractionalMap.id n).num z = z := by
  simp [id_def]

@[simp] theorem domain_id : (LinearFractionalMap.id n).domain = Set.univ := by ext z; simp [id_def]

@[simp]
theorem apply_id (z : EuclideanSpace ℂ (Fin n)) : (LinearFractionalMap.id n).apply z = z := by
  simp [apply_def, id_def]

/-- Formal composition of two linear fractional maps on $\mathbb{C}^n$, corresponding to matrix
multiplication of their associated $(n + 1) \times (n + 1)$ homogeneous matrices. -/
def comp (φ ψ : LinearFractionalMap n) : LinearFractionalMap n := ofMatrix (φ.matrix * ψ.matrix)

/-- Unfolded definition of `LinearFractionalMap.comp`. -/
theorem comp_def (φ ψ : LinearFractionalMap n) : φ.comp ψ = ofMatrix (φ.matrix * ψ.matrix) := rfl

@[simp]
theorem matrix_comp (φ ψ : LinearFractionalMap n) : (φ.comp ψ).matrix = φ.matrix * ψ.matrix :=
  matrix_ofMatrix (φ.matrix * ψ.matrix)

@[simp] theorem matrixFin_comp (φ ψ : LinearFractionalMap n) :
    (φ.comp ψ).matrixFin = φ.matrixFin * ψ.matrixFin := by
  change Matrix.reindexAlgEquiv ℂ ℂ (finSumUnitEquiv n) (φ.comp ψ).matrix =
    Matrix.reindexAlgEquiv ℂ ℂ (finSumUnitEquiv n) φ.matrix *
      Matrix.reindexAlgEquiv ℂ ℂ (finSumUnitEquiv n) ψ.matrix
  rw [matrix_comp, map_mul]

/-- Denominator identity for `φ.comp ψ` at an arbitrary vector `z`. -/
theorem denom_comp (φ ψ : LinearFractionalMap n) (z : EuclideanSpace ℂ (Fin n)) :
    (φ.comp ψ).denom z = inner ℂ φ.C (ψ.num z) + φ.D * ψ.denom z := by
  have h := congr_fun (matrix_mulVec_homogVec (φ.comp ψ) z) (Sum.inr ())
  rw [matrix_comp, ← Matrix.mulVec_mulVec, matrix_mulVec_homogVec] at h
  have h' := congr_fun (matrix_mulVec_sumElim φ (ψ.num z) (ψ.denom z)) (Sum.inr ())
  dsimp only [Sum.elim_inr] at h h'
  rw [← h, h', mul_comm (ψ.denom z) φ.D]

/-- On `ψ.domain`, the denominator of `φ.comp ψ` factors as `φ.denom (ψ.apply z) * ψ.denom z`. -/
theorem denom_comp_of_mem_domain {φ ψ : LinearFractionalMap n} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ψ.domain) :
    (φ.comp ψ).denom z = φ.denom (ψ.apply z) * ψ.denom z := by
  have h := congr_fun (matrix_mulVec_homogVec (φ.comp ψ) z) (Sum.inr ())
  rw [matrix_comp, ← Matrix.mulVec_mulVec, matrix_mulVec_homogVec_of_mem_domain hz,
    Matrix.mulVec_smul, matrix_mulVec_homogVec] at h
  dsimp only [Sum.elim_inr, Pi.smul_apply] at h
  rw [← h, smul_eq_mul, mul_comm]

/-- Whenever `z ∈ ψ.domain` and `ψ.apply z ∈ φ.domain`, the composite `φ.comp ψ` is defined at `z`
and agrees with `φ.apply (ψ.apply z)`. -/
theorem apply_comp {φ ψ : LinearFractionalMap n} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ψ.domain) (hφz : ψ.apply z ∈ φ.domain) :
    z ∈ (φ.comp ψ).domain ∧ (φ.comp ψ).apply z = φ.apply (ψ.apply z) := by
  have hden : (φ.comp ψ).denom z = φ.denom (ψ.apply z) * ψ.denom z := denom_comp_of_mem_domain hz
  have hcomp_mem : z ∈ (φ.comp ψ).domain := by rw [mem_domain_iff, hden]; exact mul_ne_zero hφz hz
  refine ⟨hcomp_mem, ?_⟩
  have hvec : (φ.comp ψ).matrix *ᵥ homogVec z =
      (φ.comp ψ).denom z • homogVec (φ.apply (ψ.apply z)) := by
    rw [matrix_comp, ← Matrix.mulVec_mulVec, matrix_mulVec_homogVec_of_mem_domain hz,
      Matrix.mulVec_smul, matrix_mulVec_homogVec_of_mem_domain hφz, smul_smul, hden,
      mul_comm (ψ.denom z)]
  rw [matrix_mulVec_homogVec_of_mem_domain hcomp_mem] at hvec
  ext i; exact congr_fun (smul_right_injective _ hcomp_mem hvec) (Sum.inl i)

/-- Formal inverse of a linear fractional map on $\mathbb{C}^n$, constructed from `φ.matrix⁻¹`. -/
def inv (φ : LinearFractionalMap n) : LinearFractionalMap n := ofMatrix φ.matrix⁻¹

/-- Unfolded definition of `LinearFractionalMap.inv`. -/
theorem inv_def (φ : LinearFractionalMap n) : φ.inv = ofMatrix φ.matrix⁻¹ := rfl

@[simp] theorem matrix_inv (φ : LinearFractionalMap n) : φ.inv.matrix = φ.matrix⁻¹ :=
  matrix_ofMatrix φ.matrix⁻¹

/-- When `φ.matrix` is invertible, `φ.inv.matrix = φ.matrix⁻¹` satisfies both inverse laws. -/
theorem matrix_inv_of_isUnit {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix) :
    φ.inv.matrix = φ.matrix⁻¹ ∧ φ.matrix * φ.inv.matrix = 1 ∧ φ.inv.matrix * φ.matrix = 1 := by
  have hdet : IsUnit φ.matrix.det := (Matrix.isUnit_iff_isUnit_det φ.matrix).mp hφ
  exact ⟨matrix_inv φ, by rw [matrix_inv, Matrix.mul_nonsing_inv _ hdet],
    by rw [matrix_inv, Matrix.nonsing_inv_mul _ hdet]⟩

/-- Right-inverse composition law `φ.comp φ.inv = id` for an invertible associated matrix. -/
theorem comp_inv_of_isUnit {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix) :
    φ.comp φ.inv = LinearFractionalMap.id n := by
  rw [← ofMatrix_matrix (φ.comp φ.inv), matrix_comp, (matrix_inv_of_isUnit hφ).2.1,
    ← matrix_id, ofMatrix_matrix]

/-- Left-inverse composition law `φ.inv.comp φ = id` for an invertible associated matrix. -/
theorem inv_comp_of_isUnit {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix) :
    φ.inv.comp φ = LinearFractionalMap.id n := by
  rw [← ofMatrix_matrix (φ.inv.comp φ), matrix_comp, (matrix_inv_of_isUnit hφ).2.2,
    ← matrix_id, ofMatrix_matrix]

private lemma apply_left_inv_of_mul_eq_one {φ ψ : LinearFractionalMap n}
    {z : EuclideanSpace ℂ (Fin n)} (hmul_one : ψ.matrix * φ.matrix = 1) (hz : z ∈ φ.domain) :
    φ.apply z ∈ ψ.domain ∧ ψ.apply (φ.apply z) = z := by
  have hmul : ψ.matrix *ᵥ (φ.matrix *ᵥ homogVec z) = homogVec z := by
    rw [Matrix.mulVec_mulVec, hmul_one, Matrix.one_mulVec]
  rw [matrix_mulVec_homogVec_of_mem_domain hz, Matrix.mulVec_smul, matrix_mulVec_homogVec] at hmul
  have hden_prod : φ.denom z * ψ.denom (φ.apply z) = 1 := by
    simpa [homogVec] using congr_fun hmul (Sum.inr ())
  refine ⟨right_ne_zero_of_mul_eq_one hden_prod, ?_⟩
  ext i
  have hi := congr_fun hmul (Sum.inl i)
  dsimp only [homogVec, Sum.elim_inl, Pi.smul_apply] at hi
  rw [eq_inv_of_mul_eq_one_left hden_prod, smul_eq_mul] at hi
  rw [apply_def, PiLp.smul_apply, smul_eq_mul]; exact hi

/-- Left-inverse evaluation: if `φ.matrix` is invertible and `z ∈ φ.domain`, then
`φ.apply z ∈ φ.inv.domain` and `φ.inv.apply (φ.apply z) = z`. -/
theorem apply_inv_left {φ : LinearFractionalMap n} {z : EuclideanSpace ℂ (Fin n)}
    (hφ : IsUnit φ.matrix) (hz : z ∈ φ.domain) :
    φ.apply z ∈ φ.inv.domain ∧ φ.inv.apply (φ.apply z) = z :=
  apply_left_inv_of_mul_eq_one (matrix_inv_of_isUnit hφ).2.2 hz

/-- Right-inverse evaluation: if `φ.matrix` is invertible and `w ∈ φ.inv.domain`, then
`φ.inv.apply w ∈ φ.domain` and `φ.apply (φ.inv.apply w) = w`. -/
theorem apply_inv_right {φ : LinearFractionalMap n} {w : EuclideanSpace ℂ (Fin n)}
    (hφ : IsUnit φ.matrix) (hw : w ∈ φ.inv.domain) :
    φ.inv.apply w ∈ φ.domain ∧ φ.apply (φ.inv.apply w) = w :=
  apply_left_inv_of_mul_eq_one (matrix_inv_of_isUnit hφ).2.1 hw

/-- Every linear fractional map whose associated $(n + 1) \times (n + 1)$ matrix is invertible is
injective on its domain. -/
theorem injOn_domain_of_isUnit_matrix {φ : LinearFractionalMap n} (hφ : IsUnit φ.matrix) :
    Set.InjOn φ.apply φ.domain := fun _ hz₁ _ hz₂ heq ↦ by
  rw [← (apply_inv_left hφ hz₁).2, heq, (apply_inv_left hφ hz₂).2]

private lemma num_add_vec (φ : LinearFractionalMap n) (z y : EuclideanSpace ℂ (Fin n)) :
    φ.num (z + y) = φ.num z + WithLp.toLp 2 (φ.A *ᵥ y.ofLp) := by
  ext i; have h_add : (z + y).ofLp = z.ofLp + y.ofLp := rfl
  simp only [num_apply, h_add, Matrix.mulVec_add, PiLp.add_apply, Pi.add_apply]; ring

private lemma denom_add_vec (φ : LinearFractionalMap n) (z y : EuclideanSpace ℂ (Fin n)) :
    φ.denom (z + y) = φ.denom z + inner ℂ φ.C y := by
  rw [denom_apply, denom_apply, inner_add_right]; ring

/-- A linear fractional map with non-identically-zero denominator (`φ.C ≠ 0 ∨ φ.D ≠ 0`, i.e.
nonempty domain) is injective on its domain if and only if its associated $(n + 1) \times (n + 1)$
matrix is invertible. -/
theorem injOn_domain_iff_isUnit_matrix {n : ℕ} {φ : LinearFractionalMap n}
    (h_nonempty : φ.C ≠ 0 ∨ φ.D ≠ 0) :
    Set.InjOn φ.apply φ.domain ↔ IsUnit φ.matrix := by
  refine ⟨?_, injOn_domain_of_isUnit_matrix⟩
  intro hinj
  by_contra hnot_unit
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at hnot_unit
  rcases hnot_unit with ⟨v, hv_ne, hv_ker⟩
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ v (Sum.inl i))
  let t : ℂ := v (Sum.inr ())
  have hv_eq : v = Sum.elim u.ofLp (fun _ ↦ t) := by ext (i | ⟨⟩) <;> rfl
  rw [hv_eq, matrix_mulVec_sumElim] at hv_ker
  have hu_top : WithLp.toLp 2 (φ.A *ᵥ u.ofLp) + t • φ.B = 0 := by
    ext i; simpa using congr_fun hv_ker (Sum.inl i)
  have hu_bot : inner ℂ φ.C u + t * φ.D = 0 := by simpa using congr_fun hv_ker (Sum.inr ())
  rcases (domain_nonempty_iff φ).mpr h_nonempty with ⟨z₀, hz₀⟩
  by_cases ht : t = 0
  · have hu_ne : u ≠ 0 := fun hu0 ↦ hv_ne (by rw [hv_eq, hu0, ht]; ext (i | ⟨⟩) <;> rfl)
    have hA_u : WithLp.toLp 2 (φ.A *ᵥ u.ofLp) = 0 := by simpa [ht] using hu_top
    have hC_u : inner ℂ φ.C u = 0 := by simpa [ht] using hu_bot
    have hden_eq : φ.denom (z₀ + u) = φ.denom z₀ := by rw [denom_add_vec, hC_u, add_zero]
    have hnum_eq : φ.num (z₀ + u) = φ.num z₀ := by rw [num_add_vec, hA_u, add_zero]
    have hz₁_mem : z₀ + u ∈ φ.domain := by rwa [mem_domain_iff, hden_eq]
    have happly_eq : φ.apply (z₀ + u) = φ.apply z₀ := by rw [apply_def, apply_def, hden_eq, hnum_eq]
    exact hu_ne (add_left_cancel (by simpa using hinj hz₁_mem hz₀ happly_eq : z₀ + u = z₀ + 0))
  · let w : EuclideanSpace ℂ (Fin n) := t⁻¹ • u
    have hw_num : φ.num w = 0 := by
      have hsmul : t⁻¹ • (WithLp.toLp 2 (φ.A *ᵥ u.ofLp) + t • φ.B) = t⁻¹ • 0 :=
        congr_arg (fun x : EuclideanSpace ℂ (Fin n) ↦ t⁻¹ • x) hu_top
      have hlin : t⁻¹ • WithLp.toLp 2 (φ.A *ᵥ u.ofLp) = WithLp.toLp 2 (φ.A *ᵥ w.ofLp) := by
        ext i; simp [w, Matrix.mulVec_smul]
      rw [smul_add, hlin, smul_smul, inv_mul_cancel₀ ht, one_smul, smul_zero] at hsmul
      simpa [num_apply] using hsmul
    have hw_den : φ.denom w = 0 := by
      rw [denom_apply, inner_smul_right]
      have hmul : t⁻¹ * (inner ℂ φ.C u + t * φ.D) = t⁻¹ * 0 :=
        congr_arg (fun x : ℂ ↦ t⁻¹ * x) hu_bot
      rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ ht, one_mul, mul_zero] at hmul
    let y : EuclideanSpace ℂ (Fin n) := z₀ - w
    have hz₀_w : z₀ = w + y := (add_sub_cancel w z₀).symm
    have hden_z₀ : φ.denom z₀ = inner ℂ φ.C y := by rw [hz₀_w, denom_add_vec, hw_den, zero_add]
    have hden_z₂ : φ.denom (w + (2 : ℂ) • y) = 2 * φ.denom z₀ := by
      rw [denom_add_vec, hw_den, zero_add, inner_smul_right, hden_z₀]
    have hnum_z₂ : φ.num (w + (2 : ℂ) • y) = (2 : ℂ) • φ.num z₀ := by
      rw [num_add_vec, hw_num, zero_add, hz₀_w, num_add_vec, hw_num, zero_add]
      ext i; simp [Matrix.mulVec_smul]
    have hz₂_mem : w + (2 : ℂ) • y ∈ φ.domain := by
      rw [mem_domain_iff, hden_z₂]; exact mul_ne_zero two_ne_zero hz₀
    have happly_eq : φ.apply (w + (2 : ℂ) • y) = φ.apply z₀ := by
      rw [apply_def, apply_def, hden_z₂, hnum_z₂, mul_inv, mul_comm (2 : ℂ)⁻¹, ← smul_smul,
        inv_smul_smul₀ two_ne_zero]
    have h2y : (2 : ℂ) • y = (1 : ℂ) • y := add_left_cancel
      (by simpa [one_smul] using (hinj hz₂_mem hz₀ happly_eq).trans hz₀_w :
        w + (2 : ℂ) • y = w + (1 : ℂ) • y)
    have hy_zero : y = 0 := (smul_eq_zero.mp
      (by rw [sub_smul, h2y, sub_self] : ((2 : ℂ) - 1) • y = 0)).resolve_left (by norm_num)
    exact hz₀ (by rw [hden_z₀, hy_zero, inner_zero_right])

private lemma denom_zero_witness {n : ℕ} {φ : LinearFractionalMap n} (hC : φ.C ≠ 0) :
    ‖-(φ.D / (‖φ.C‖ : ℂ) ^ 2) • φ.C‖ = ‖φ.D‖ / ‖φ.C‖ ∧
      φ.denom (-(φ.D / (‖φ.C‖ : ℂ) ^ 2) • φ.C) = 0 := by
  have hC_pos : 0 < ‖φ.C‖ := norm_pos_iff.mpr hC
  have hC_ne : ((‖φ.C‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_pos.ne'
  refine ⟨?_, ?_⟩
  · simp only [norm_neg, norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    field_simp [hC_pos.ne']
  · rw [denom_apply]; simp [inner_smul_right, inner_self_eq_norm_sq_to_K, hC_ne]

/-- The closed unit ball in $\mathbb{C}^n$ is contained in `φ.domain` if and only if
`‖φ.C‖ < ‖φ.D‖`. -/
theorem poleFree_closedBall_iff {n : ℕ} (φ : LinearFractionalMap n) :
    Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ φ.domain ↔ ‖φ.C‖ < ‖φ.D‖ := by
  constructor
  · intro hsub
    have hD_pos : 0 < ‖φ.D‖ :=
      norm_pos_iff.mpr (by simpa using hsub (Metric.mem_closedBall_self zero_le_one))
    by_cases hC : φ.C = 0
    · simpa [hC] using hD_pos
    · by_contra hle
      push Not at hle
      rcases denom_zero_witness (φ := φ) hC with ⟨hnorm, hzero⟩
      refine hsub ?_ hzero
      rw [Metric.mem_closedBall, dist_zero_right, hnorm]
      exact (div_le_one (norm_pos_iff.mpr hC)).mpr hle
  · intro hlt z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [mem_domain_iff, denom_apply]
    intro hzero
    have hle : ‖φ.D‖ ≤ ‖φ.C‖ * ‖z‖ := by
      rw [eq_neg_of_add_eq_zero_right hzero, norm_neg]; exact norm_inner_le_norm φ.C z
    nlinarith [norm_nonneg φ.C]

/-- The open unit ball in $\mathbb{C}^n$ is contained in `φ.domain` if and only if
`‖φ.C‖ ≤ ‖φ.D‖` and `φ.C = 0 → φ.D ≠ 0`. -/
theorem poleFree_ball_iff (φ : LinearFractionalMap n) :
    Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 ⊆ φ.domain ↔
      ‖φ.C‖ ≤ ‖φ.D‖ ∧ (φ.C = 0 → φ.D ≠ 0) := by
  constructor
  · intro hsub
    have hD_ne : φ.D ≠ 0 := by simpa using hsub (Metric.mem_ball_self zero_lt_one)
    refine ⟨?_, fun _ ↦ hD_ne⟩
    by_cases hC : φ.C = 0
    · simp [hC]
    · by_contra hlt
      push Not at hlt
      rcases denom_zero_witness (φ := φ) hC with ⟨hnorm, hzero⟩
      refine hsub ?_ hzero
      rw [Metric.mem_ball, dist_zero_right, hnorm]
      exact (div_lt_one (norm_pos_iff.mpr hC)).mpr hlt
  · rintro ⟨hle, hC0⟩ z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [mem_domain_iff, denom_apply]
    by_cases hC : φ.C = 0
    · simpa [hC] using hC0 hC
    · intro hzero
      have hbd : ‖φ.D‖ ≤ ‖φ.C‖ * ‖z‖ := by
        rw [eq_neg_of_add_eq_zero_right hzero, norm_neg]; exact norm_inner_le_norm φ.C z
      nlinarith [norm_pos_iff.mpr hC]

end

section

variable (a b c d : ℂ)

/-- Embeds a scalar one-dimensional linear fractional map $z \mapsto \frac{az + b}{cz + d}$ as a
`LinearFractionalMap 1`, conjugating `c` so `denom z = c * z 0 + d` and `matrixFin` has entries
$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
def ofScalar : LinearFractionalMap 1 :=
  { A := Matrix.of fun _ _ ↦ a
    B := WithLp.toLp 2 (fun _ ↦ b)
    C := WithLp.toLp 2 (fun _ ↦ starRingEnd ℂ c)
    D := d }

/-- Unfolded definition of `LinearFractionalMap.ofScalar`. -/
theorem ofScalar_def :
    ofScalar a b c d =
      { A := Matrix.of fun _ _ ↦ a, B := WithLp.toLp 2 (fun _ ↦ b),
        C := WithLp.toLp 2 (fun _ ↦ starRingEnd ℂ c), D := d } := rfl

/-- Denominator formula `(ofScalar a b c d).denom z = c * z 0 + d`. -/
theorem denom_ofScalar (z : EuclideanSpace ℂ (Fin 1)) :
    (ofScalar a b c d).denom z = c * z 0 + d := by simp [ofScalar_def, PiLp.inner_apply, mul_comm]

/-- Numerator coordinate formula `(ofScalar a b c d).num z i = a * z 0 + b`. -/
theorem num_ofScalar_apply (z : EuclideanSpace ℂ (Fin 1)) (i : Fin 1) :
    (ofScalar a b c d).num z i = a * z 0 + b := by
  fin_cases i; simp [num_apply, ofScalar_def, Matrix.mulVec, dotProduct]

/-- Coordinate evaluation of `ofScalar a b c d` on `EuclideanSpace ℂ (Fin 1)`. -/
theorem ofScalar_apply (z : EuclideanSpace ℂ (Fin 1)) (i : Fin 1) :
    (ofScalar a b c d).apply z i = (a * z 0 + b) / (c * z 0 + d) := by
  rw [apply_def, PiLp.smul_apply, denom_ofScalar, num_ofScalar_apply, smul_eq_mul, div_eq_inv_mul]

/-- Domain membership criterion for `ofScalar a b c d`. -/
theorem mem_domain_ofScalar_iff (z : EuclideanSpace ℂ (Fin 1)) :
    z ∈ (ofScalar a b c d).domain ↔ c * z 0 + d ≠ 0 := by rw [mem_domain_iff, denom_ofScalar]

/-- Explicit entry formula for the $2 \times 2$ matrix `(ofScalar a b c d).matrixFin`. -/
theorem matrixFin_ofScalar_apply (i j : Fin 2) :
    (ofScalar a b c d).matrixFin i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := by
  fin_cases i <;> fin_cases j <;> dsimp
  · simpa [ofScalar_def] using matrixFin_castSucc_castSucc (ofScalar a b c d) 0 0
  · simpa [ofScalar_def] using matrixFin_castSucc_last (ofScalar a b c d) 0
  · simpa [ofScalar_def] using matrixFin_last_castSucc (ofScalar a b c d) 0
  · simpa [ofScalar_def] using matrixFin_last_last (ofScalar a b c d)

@[simp] theorem matrixFin_ofScalar_zero_zero : (ofScalar a b c d).matrixFin 0 0 = a := by
  rw [matrixFin_ofScalar_apply]; simp

@[simp] theorem matrixFin_ofScalar_zero_one : (ofScalar a b c d).matrixFin 0 1 = b := by
  rw [matrixFin_ofScalar_apply]; simp

@[simp] theorem matrixFin_ofScalar_one_zero : (ofScalar a b c d).matrixFin 1 0 = c := by
  rw [matrixFin_ofScalar_apply]; simp

@[simp] theorem matrixFin_ofScalar_one_one : (ofScalar a b c d).matrixFin 1 1 = d := by
  rw [matrixFin_ofScalar_apply]; simp

/-- The determinant of `(ofScalar a b c d).matrixFin` is `a * d - b * c`. -/
theorem det_matrixFin_ofScalar : (ofScalar a b c d).matrixFin.det = a * d - b * c := by
  rw [Matrix.det_fin_two]; simp

/-- The determinant of `(ofScalar a b c d).matrix` is `a * d - b * c`. -/
@[simp] theorem det_matrix_ofScalar : (ofScalar a b c d).matrix.det = a * d - b * c := by
  rw [← det_matrixFin, det_matrixFin_ofScalar]

/-- The associated matrix of `ofScalar a b c d` is invertible if and only if `a * d - b * c ≠ 0`. -/
@[simp]
theorem isUnit_matrix_ofScalar_iff : IsUnit (ofScalar a b c d).matrix ↔ a * d - b * c ≠ 0 := by
  rw [← isUnit_matrixFin_iff, Matrix.isUnit_iff_isUnit_det, det_matrixFin_ofScalar,
    isUnit_iff_ne_zero]

end

end LinearFractionalMap

section MartinUnitDisc

private lemma euclideanFinOne_norm (z : EuclideanSpace ℂ (Fin 1)) : ‖z‖ = ‖z 0‖ := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

private def toFinOne (w : ℂ) : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ ↦ w)

private lemma finOne_mem_ball_iff {z : EuclideanSpace ℂ (Fin 1)} :
    z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 ↔ z 0 ∈ Metric.ball (0 : ℂ) 1 := by
  simp [Metric.mem_ball, dist_zero_right, euclideanFinOne_norm]

private lemma toFinOne_mem_ball_iff {w : ℂ} :
    toFinOne w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 ↔ w ∈ Metric.ball (0 : ℂ) 1 :=
  finOne_mem_ball_iff

/-- The affine denominator `c * z + d` has no zeros on the open unit disc `Metric.ball 0 1` in `ℂ`
if and only if `‖c‖ ≤ ‖d‖` and `c = 0 → d ≠ 0`. -/
theorem unitDiscLfmPoleFree_iff (c d : ℂ) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, c * z + d ≠ 0) ↔ ‖c‖ ≤ ‖d‖ ∧ (c = 0 → d ≠ 0) := by
  have h_lfm := (LinearFractionalMap.ofScalar 0 0 c d).poleFree_ball_iff
  have hC_norm : ‖(LinearFractionalMap.ofScalar 0 0 c d).C‖ = ‖c‖ := by
    rw [euclideanFinOne_norm]; simp [LinearFractionalMap.ofScalar_def]
  have hC_zero : (LinearFractionalMap.ofScalar 0 0 c d).C = 0 ↔ c = 0 := by
    refine ⟨fun h ↦ ?_, fun hc ↦ ?_⟩
    · have h0 : (LinearFractionalMap.ofScalar 0 0 c d).C 0 = 0 := by rw [h]; rfl
      simpa [LinearFractionalMap.ofScalar_def] using h0
    · ext i; fin_cases i; simp [LinearFractionalMap.ofScalar_def, hc]
  rw [hC_norm, hC_zero] at h_lfm
  change _ ↔ ‖c‖ ≤ ‖d‖ ∧ (c = 0 → d ≠ 0) at h_lfm
  rw [← h_lfm]
  exact ⟨fun h z hz ↦ (LinearFractionalMap.mem_domain_ofScalar_iff 0 0 c d z).mpr
    (h (z 0) (finOne_mem_ball_iff.mp hz)),
    fun h w hw ↦ (LinearFractionalMap.mem_domain_ofScalar_iff 0 0 c d (toFinOne w)).mp
      (h (toFinOne_mem_ball_iff.mpr hw))⟩

private lemma discAutomorphism_norm_sq_sub (c d z : ℂ) :
    ‖c * z + d‖ ^ 2 - ‖starRingEnd ℂ d * z + starRingEnd ℂ c‖ ^ 2 =
      (‖d‖ ^ 2 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma ofReal_norm_sq_sub (c d : ℂ) :
    ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) = d * starRingEnd ℂ d - c * starRingEnd ℂ c := by
  rw [Complex.ofReal_sub, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]

private lemma lfm_eq_center_add_automorphism {a b c d z : ℂ} (hcd : ‖c‖ < ‖d‖)
    (hcz : c * z + d ≠ 0) :
    (a * z + b) / (c * z + d) =
      (b * starRingEnd ℂ d - a * starRingEnd ℂ c) / ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) +
        ((a * d - b * c) / ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)) *
          ((starRingEnd ℂ d * z + starRingEnd ℂ c) / (c * z + d)) := by
  have hΔ_pos : 0 < ‖d‖ ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg d]
  have hΔ_ne : ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  rw [div_mul_div_comm, div_add_div _ _ hΔ_ne (mul_ne_zero hΔ_ne hcz),
    div_eq_div_iff hcz (mul_ne_zero hΔ_ne (mul_ne_zero hΔ_ne hcz)), ofReal_norm_sq_sub]
  ring

private lemma discAutomorphism_mapsTo_ball {c d z : ℂ} (hcd : ‖c‖ < ‖d‖)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c * z + d ≠ 0 ∧ (starRingEnd ℂ d * z + starRingEnd ℂ c) / (c * z + d) ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz ⊢
  have hΔ_pos : 0 < ‖d‖ ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg d]
  have hcz_pos : 0 < ‖c * z + d‖ := by
    have htri := norm_sub_norm_le d (-(c * z))
    have hcz_le : ‖-(c * z)‖ ≤ ‖c‖ := by
      rw [norm_neg, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg c) hz.le
    have heq : c * z + d = d - -(c * z) := by ring
    rw [← heq] at htri; linarith
  refine ⟨norm_pos_iff.mp hcz_pos, ?_⟩
  rw [norm_div, div_lt_one hcz_pos]
  have hid := discAutomorphism_norm_sq_sub c d z
  have hrhs : 0 < (‖d‖ ^ 2 - ‖c‖ ^ 2) * (1 - ‖z‖ ^ 2) :=
    mul_pos hΔ_pos (by nlinarith [norm_nonneg z])
  nlinarith [norm_nonneg (starRingEnd ℂ d * z + starRingEnd ℂ c), hcz_pos]

private lemma exists_discAutomorphism_preimage {c d w : ℂ} (hcd : ‖c‖ < ‖d‖)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ z ∈ Metric.ball (0 : ℂ) 1, c * z + d ≠ 0 ∧
      (starRingEnd ℂ d * z + starRingEnd ℂ c) / (c * z + d) = w := by
  have hΔ_pos : 0 < ‖d‖ ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg d]
  have hΔ_ne : ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
  have hcd' : ‖-c‖ < ‖starRingEnd ℂ d‖ := by simpa
  rcases discAutomorphism_mapsTo_ball hcd' hw with ⟨hden_ne, hz_ball⟩
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_neg, ← sub_eq_add_neg] at hz_ball
  have hcz : c * ((d * w - starRingEnd ℂ c) / (-c * w + starRingEnd ℂ d)) + d =
      ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) / (-c * w + starRingEnd ℂ d) := by
    rw [mul_div_assoc', div_add' _ _ _ hden_ne, ofReal_norm_sq_sub]; congr 1; ring
  refine ⟨(d * w - starRingEnd ℂ c) / (-c * w + starRingEnd ℂ d), hz_ball, ?_, ?_⟩
  · rw [hcz]; exact div_ne_zero hΔ_ne hden_ne
  · have hnum : starRingEnd ℂ d * ((d * w - starRingEnd ℂ c) / (-c * w + starRingEnd ℂ d)) +
          starRingEnd ℂ c =
        (w * ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)) / (-c * w + starRingEnd ℂ d) := by
      rw [mul_div_assoc', div_add' _ _ _ hden_ne, ofReal_norm_sq_sub]; congr 1; ring
    rw [hnum, hcz, div_div_div_cancel_right₀ hden_ne, mul_div_cancel_right₀ w hΔ_ne]

private lemma exists_ball_witness_of_one_lt_norm_add {w₀ η : ℂ} (hη : η ≠ 0)
    (hgt : 1 < ‖w₀‖ + ‖η‖) :
    ∃ w ∈ Metric.ball (0 : ℂ) 1, 1 < ‖w₀ + η * w‖ := by
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have hr_exists : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 1 < ‖w₀‖ + r * ‖η‖ := by
    by_cases hw1 : 1 ≤ ‖w₀‖
    · exact ⟨1 / 2, by norm_num, by norm_num, by linarith⟩
    · push Not at hw1
      refine ⟨((1 - ‖w₀‖) / ‖η‖ + 1) / 2, by linarith [div_pos (sub_pos.mpr hw1) hη_pos],
        by linarith [(div_lt_one hη_pos).mpr (by linarith : 1 - ‖w₀‖ < ‖η‖)], ?_⟩
      nlinarith [div_mul_cancel₀ (1 - ‖w₀‖) hη_pos.ne']
  rcases hr_exists with ⟨r, hr_pos, hr_lt_one, hr_gt⟩
  have hu_exists : ∃ u : ℂ, ‖u‖ = 1 ∧ w₀ = (‖w₀‖ : ℂ) * u := by
    by_cases hw0 : w₀ = 0
    · exact ⟨1, norm_one, by simp [hw0]⟩
    · have hwn_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw0
      refine ⟨w₀ / (‖w₀‖ : ℂ), ?_,
        (mul_div_cancel₀ w₀ (Complex.ofReal_ne_zero.mpr hwn_pos.ne')).symm⟩
      rw [norm_div, Complex.norm_of_nonneg hwn_pos.le, div_self hwn_pos.ne']
  rcases hu_exists with ⟨u, hu_norm, hw₀_u⟩
  refine ⟨(r : ℂ) * ((‖η‖ : ℂ) / η) * u, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, norm_div,
      Complex.norm_of_nonneg hr_pos.le, Complex.norm_of_nonneg hη_pos.le, div_self hη_pos.ne',
      hu_norm, mul_one, mul_one]; exact hr_lt_one
  · have hcomb : w₀ + η * ((r : ℂ) * ((‖η‖ : ℂ) / η) * u) = ((‖w₀‖ + r * ‖η‖ : ℝ) : ℂ) * u := by
      nth_rw 1 [hw₀_u]; rw [Complex.ofReal_add, Complex.ofReal_mul]; field_simp [hη]
    rw [hcomb, norm_mul, Complex.norm_of_nonneg (by positivity), hu_norm, mul_one]; exact hr_gt

private lemma norm_lt_of_mapsTo_unitDisc {a b c d : ℂ} (had : a * d - b * c ≠ 0)
    (hmap : Set.MapsTo (fun z : ℂ ↦ (a * z + b) / (c * z + d))
      (Metric.ball 0 1) (Metric.ball 0 1)) :
    ‖c‖ < ‖d‖ := by
  by_contra hle; push Not at hle
  have hc_ne : c ≠ 0 := fun hc0 ↦
    had (by simp [hc0, norm_le_zero_iff.mp (by simpa [hc0] using hle : ‖d‖ ≤ 0)])
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  let z₀ : ℂ := -d / c
  have hz₀_norm : ‖z₀‖ ≤ 1 := by
    simp only [z₀, norm_div, norm_neg]; exact (div_le_one hc_pos).mpr hle
  have hcz₀ : c * z₀ + d = 0 := by dsimp [z₀]; field_simp [hc_ne]; ring
  let u : ℂ := a * z₀ + b
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr <| by
    rw [show u = -(a * d - b * c) / c by dsimp [u, z₀]; field_simp [hc_ne]; ring]
    exact div_ne_zero (neg_ne_zero.mpr had) hc_ne
  have hv_exists : ∃ v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, 0 < t → t < 1 → ‖z₀ + (t : ℂ) * v‖ < 1 := by
    by_cases hz : z₀ = 0
    · refine ⟨1, one_ne_zero, fun t ht0 ht1 ↦ ?_⟩
      rw [hz, zero_add, mul_one, Complex.norm_of_nonneg ht0.le]; exact ht1
    · refine ⟨-z₀, neg_ne_zero.mpr hz, fun t _ ht1 ↦ ?_⟩
      rw [show z₀ + (t : ℂ) * (-z₀) = ((1 - t : ℝ) : ℂ) * z₀ by
        rw [Complex.ofReal_sub, Complex.ofReal_one]; ring,
        norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr ht1.le)]
      linarith [mul_le_of_le_one_right (sub_nonneg.mpr ht1.le) hz₀_norm]
  rcases hv_exists with ⟨v, hv_ne, hz_in_ball⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let K : ℝ := (‖a‖ + ‖c‖ + 1) * ‖v‖
  have hK_pos : 0 < K := mul_pos (by positivity) hv_pos
  let t : ℝ := min (1 / 2) (‖u‖ / (2 * K))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hu_pos (mul_pos two_pos hK_pos))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z : ℂ := z₀ + (t : ℂ) * v
  have hden_eq : c * z + d = (t : ℂ) * (c * v) := by
    rw [show c * z + d = (c * z₀ + d) + (t : ℂ) * (c * v) by dsimp [z]; ring, hcz₀, zero_add]
  have hden_pos : 0 < ‖c * z + d‖ := by
    rw [hden_eq, norm_mul, norm_mul, Complex.norm_of_nonneg ht_pos.le]
    exact mul_pos ht_pos (mul_pos hc_pos hv_pos)
  have htK_le : t * K ≤ ‖u‖ / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (‖u‖ / (2 * K))) hK_pos.le
    rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hK_pos.ne'] at h
  have hgt : ‖c * z + d‖ < ‖a * z + b‖ := by
    have hnum_eq : a * z + b = u + (t : ℂ) * (a * v) := by dsimp [z, u]; ring
    have htri : ‖u‖ - ‖(t : ℂ) * (a * v)‖ ≤ ‖a * z + b‖ := by
      simpa [hnum_eq, sub_neg_eq_add] using norm_sub_norm_le u (-(t : ℂ) * (a * v))
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg ht_pos.le] at htri
    have htc : ‖c * z + d‖ = t * (‖c‖ * ‖v‖) := by
      rw [hden_eq, norm_mul, norm_mul, Complex.norm_of_nonneg ht_pos.le]
    have h_lt_K : t * (‖a‖ * ‖v‖) + t * (‖c‖ * ‖v‖) < t * K := by dsimp [K]; nlinarith
    linarith
  have himg := hmap (by rw [Metric.mem_ball, dist_zero_right]; exact hz_in_ball t ht_pos ht_lt_one)
  rw [Metric.mem_ball, dist_zero_right, norm_div, div_lt_one hden_pos] at himg
  exact not_lt_of_ge himg.le hgt

/-- **Martín's Unit-Disc Self-Map Theorem**: an invertible complex linear fractional map
$z \mapsto \frac{az + b}{cz + d}$ (`a * d - b * c ≠ 0`) maps the open unit disc `Metric.ball 0 1`
into itself if and only if
`‖b * starRingEnd ℂ d - a * starRingEnd ℂ c‖ + ‖a * d - b * c‖ ≤ ‖d‖ ^ 2 - ‖c‖ ^ 2`. -/
theorem martin_selfMap_unitDisc_iff {a b c d : ℂ} (had : a * d - b * c ≠ 0) :
    Set.MapsTo (fun z : ℂ ↦ (a * z + b) / (c * z + d)) (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ‖b * starRingEnd ℂ d - a * starRingEnd ℂ c‖ + ‖a * d - b * c‖ ≤ ‖d‖ ^ 2 - ‖c‖ ^ 2 := by
  constructor
  · intro hmap
    have hcd : ‖c‖ < ‖d‖ := norm_lt_of_mapsTo_unitDisc had hmap
    have hΔ_pos : 0 < ‖d‖ ^ 2 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c, norm_nonneg d]
    have hΔ_ne : ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ_pos.ne'
    by_contra hnot_le; push Not at hnot_le
    have hgt : 1 < ‖(b * starRingEnd ℂ d - a * starRingEnd ℂ c) /
          ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)‖ +
        ‖(a * d - b * c) / ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [norm_div, norm_div, Complex.norm_of_nonneg hΔ_pos.le, ← add_div, one_lt_div hΔ_pos]
      exact hnot_le
    rcases exists_ball_witness_of_one_lt_norm_add (div_ne_zero had hΔ_ne) hgt with
      ⟨w, hw_mem, hw_gt⟩
    rcases exists_discAutomorphism_preimage hcd hw_mem with ⟨z, hz_mem, hcz_ne, hψ_z⟩
    have himg := hmap hz_mem; dsimp only at himg
    rw [Metric.mem_ball, dist_zero_right, lfm_eq_center_add_automorphism hcd hcz_ne, hψ_z] at himg
    exact not_lt_of_ge himg.le hw_gt
  · intro hineq z hz
    have had_pos : 0 < ‖a * d - b * c‖ := norm_pos_iff.mpr had
    have hΔ_pos : 0 < ‖d‖ ^ 2 - ‖c‖ ^ 2 := by
      linarith [norm_nonneg (b * starRingEnd ℂ d - a * starRingEnd ℂ c)]
    have hcd : ‖c‖ < ‖d‖ := by nlinarith [norm_nonneg c, norm_nonneg d]
    rcases discAutomorphism_mapsTo_ball hcd hz with ⟨hcz_ne, hψ_ball⟩
    rw [Metric.mem_ball, dist_zero_right] at hψ_ball ⊢
    dsimp only
    rw [lfm_eq_center_add_automorphism hcd hcz_ne]
    have htri := norm_add_le
      ((b * starRingEnd ℂ d - a * starRingEnd ℂ c) / ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ))
      (((a * d - b * c) / ((‖d‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ)) *
        ((starRingEnd ℂ d * z + starRingEnd ℂ c) / (c * z + d)))
    rw [norm_mul, norm_div, norm_div, Complex.norm_of_nonneg hΔ_pos.le] at htri
    have hmul_lt := mul_lt_mul_of_pos_left hψ_ball (div_pos had_pos hΔ_pos)
    have hsum_le : ‖b * starRingEnd ℂ d - a * starRingEnd ℂ c‖ / (‖d‖ ^ 2 - ‖c‖ ^ 2) +
        ‖a * d - b * c‖ / (‖d‖ ^ 2 - ‖c‖ ^ 2) ≤ 1 := by
      rw [← add_div]; exact (div_le_one hΔ_pos).mpr hineq
    linarith

/-- Combined pole-free and self-map form of Martín's theorem on the open unit disc in `ℂ`. -/
theorem martin_selfMap_unitDisc_poleFree_iff {a b c d : ℂ} (had : a * d - b * c ≠ 0) :
    ((∀ z ∈ Metric.ball (0 : ℂ) 1, c * z + d ≠ 0) ∧
        Set.MapsTo (fun z : ℂ ↦ (a * z + b) / (c * z + d))
          (Metric.ball 0 1) (Metric.ball 0 1)) ↔
      ‖b * starRingEnd ℂ d - a * starRingEnd ℂ c‖ + ‖a * d - b * c‖ ≤ ‖d‖ ^ 2 - ‖c‖ ^ 2 := by
  rw [← martin_selfMap_unitDisc_iff had]
  refine ⟨And.right, fun hmap ↦ ⟨?_, hmap⟩⟩
  have hlt : ‖c‖ < ‖d‖ := norm_lt_of_mapsTo_unitDisc had hmap
  exact (unitDiscLfmPoleFree_iff c d).mpr
    ⟨hlt.le, fun _ ↦ norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) hlt)⟩

/-- Self-map characterization for `LinearFractionalMap.ofScalar a b c d` on the open unit ball of
`EuclideanSpace ℂ (Fin 1)`. -/
theorem martin_selfMap_unitDisc_ofScalar_iff {a b c d : ℂ} (had : a * d - b * c ≠ 0) :
    Set.MapsTo (LinearFractionalMap.ofScalar a b c d).apply (Metric.ball 0 1) (Metric.ball 0 1) ↔
      ‖b * starRingEnd ℂ d - a * starRingEnd ℂ c‖ + ‖a * d - b * c‖ ≤ ‖d‖ ^ 2 - ‖c‖ ^ 2 := by
  rw [← martin_selfMap_unitDisc_iff had]
  refine ⟨fun hmap w hw ↦ ?_, fun hmap z hz ↦ ?_⟩
  · have himg := hmap (toFinOne_mem_ball_iff.mpr hw)
    rwa [finOne_mem_ball_iff, LinearFractionalMap.ofScalar_apply] at himg
  · rw [finOne_mem_ball_iff, LinearFractionalMap.ofScalar_apply]
    exact hmap (finOne_mem_ball_iff.mp hz)

/-- Specialization of Martín's unit-disc self-map criterion (including pole-freeness) to
`LinearFractionalMap.ofScalar` on `EuclideanSpace ℂ (Fin 1)`. -/
theorem martin_selfMap_unitDisc_lfm_iff {a b c d : ℂ} (had : a * d - b * c ≠ 0) :
    (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 ⊆
          (LinearFractionalMap.ofScalar a b c d).domain ∧
        Set.MapsTo (LinearFractionalMap.ofScalar a b c d).apply
          (Metric.ball 0 1) (Metric.ball 0 1)) ↔
      ‖b * starRingEnd ℂ d - a * starRingEnd ℂ c‖ + ‖a * d - b * c‖ ≤ ‖d‖ ^ 2 - ‖c‖ ^ 2 := by
  rw [← martin_selfMap_unitDisc_poleFree_iff had]
  refine and_congr ?_ ((martin_selfMap_unitDisc_ofScalar_iff had).trans
    (martin_selfMap_unitDisc_iff had).symm)
  exact ⟨fun hdom w hw ↦ (LinearFractionalMap.mem_domain_ofScalar_iff a b c d (toFinOne w)).mp
    (hdom (toFinOne_mem_ball_iff.mpr hw)),
    fun hpole z hz ↦ (LinearFractionalMap.mem_domain_ofScalar_iff a b c d z).mpr
      (hpole (z 0) (finOne_mem_ball_iff.mp hz))⟩

/-- Coordinate-free formulation of Martín's unit-disc self-map criterion for an arbitrary invertible
one-dimensional `φ : LinearFractionalMap 1`. -/
theorem LinearFractionalMap.selfMap_ball_fin_one_iff {φ : LinearFractionalMap 1}
    (hφ : IsUnit φ.matrix) :
    (Metric.ball (0 : EuclideanSpace ℂ (Fin 1)) 1 ⊆ φ.domain ∧
        Set.MapsTo φ.apply (Metric.ball 0 1) (Metric.ball 0 1)) ↔
      ‖φ.B 0 * starRingEnd ℂ φ.D - φ.A 0 0 * φ.C 0‖ +
          ‖φ.A 0 0 * φ.D - φ.B 0 * starRingEnd ℂ (φ.C 0)‖ ≤
        ‖φ.D‖ ^ 2 - ‖φ.C 0‖ ^ 2 := by
  have h_eq : φ = LinearFractionalMap.ofScalar (φ.A 0 0) (φ.B 0) (starRingEnd ℂ (φ.C 0)) φ.D := by
    ext i j
    · fin_cases i; fin_cases j; rfl
    · fin_cases i; rfl
    · fin_cases i; simp [LinearFractionalMap.ofScalar_def]
    · rfl
  have had : φ.A 0 0 * φ.D - φ.B 0 * starRingEnd ℂ (φ.C 0) ≠ 0 :=
    (LinearFractionalMap.isUnit_matrix_ofScalar_iff _ _ _ _).mp (h_eq ▸ hφ)
  have hm := martin_selfMap_unitDisc_lfm_iff had
  rw [← h_eq] at hm
  simpa using hm

end MartinUnitDisc

section ConcreteExample

/-- Concrete non-degenerate linear fractional map on $\mathbb{C}^2$ from the concluding example of
the paper: $\phi(z_1, z_2) = \bigl(\frac{z_1 + 1}{-z_1 + 3}, \frac{2 z_2}{-z_1 + 3}\bigr)$. -/
def examplePhi : LinearFractionalMap 2 :=
  { A := Matrix.diagonal ![1, 2], B := WithLp.toLp 2 ![1, 0], C := WithLp.toLp 2 ![-1, 0], D := 3 }

/-- Unfolded record definition of `examplePhi`. -/
theorem examplePhi_def :
    examplePhi =
      { A := Matrix.diagonal ![1, 2], B := WithLp.toLp 2 ![1, 0],
        C := WithLp.toLp 2 ![-1, 0], D := 3 } := rfl

/-- Denominator formula `examplePhi.denom z = -z 0 + 3` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem examplePhi_denom (z : EuclideanSpace ℂ (Fin 2)) : examplePhi.denom z = -z 0 + 3 := by
  simp [examplePhi, PiLp.inner_apply, Fin.sum_univ_two]

/-- First coordinate of `examplePhi.apply z`. -/
theorem examplePhi_apply_fst (z : EuclideanSpace ℂ (Fin 2)) :
    examplePhi.apply z 0 = (z 0 + 1) / (-z 0 + 3) := by
  rw [LinearFractionalMap.apply_def, PiLp.smul_apply, examplePhi_denom]
  simp [examplePhi, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]

/-- Second coordinate of `examplePhi.apply z`. -/
theorem examplePhi_apply_snd (z : EuclideanSpace ℂ (Fin 2)) :
    examplePhi.apply z 1 = (2 * z 1) / (-z 0 + 3) := by
  rw [LinearFractionalMap.apply_def, PiLp.smul_apply, examplePhi_denom]
  simp [examplePhi, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_inv_mul]

/-- The closed unit ball in $\mathbb{C}^2$ is contained in `examplePhi.domain`. -/
theorem examplePhi_closedBall_subset_domain :
    Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1 ⊆ examplePhi.domain := by
  rw [examplePhi.poleFree_closedBall_iff]
  have hC : ‖examplePhi.C‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [examplePhi]
  have hD : ‖examplePhi.D‖ = 3 := by simp [examplePhi]
  rw [hC, hD]; norm_num

/-- The open unit ball in $\mathbb{C}^2$ is contained in `examplePhi.domain`. -/
theorem examplePhi_ball_subset_domain :
    Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 ⊆ examplePhi.domain :=
  Metric.ball_subset_closedBall.trans examplePhi_closedBall_subset_domain

/-- The associated $3 \times 3$ matrix of `examplePhi` has determinant $8$. -/
theorem examplePhi_det_matrixFin : examplePhi.matrixFin.det = 8 := by
  rw [Matrix.det_fin_three, show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
    show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, show (2 : Fin 3) = Fin.last 2 from rfl]
  simp only [LinearFractionalMap.matrixFin_castSucc_castSucc,
    LinearFractionalMap.matrixFin_castSucc_last, LinearFractionalMap.matrixFin_last_castSucc,
    LinearFractionalMap.matrixFin_last_last]
  simp [examplePhi]; norm_num

/-- The associated matrix of `examplePhi` is invertible. -/
theorem isUnit_examplePhi_matrix : IsUnit examplePhi.matrix := by
  rw [← examplePhi.isUnit_matrixFin_iff, Matrix.isUnit_iff_isUnit_det, examplePhi_det_matrixFin,
    isUnit_iff_ne_zero]; norm_num

/-- Evaluation of `examplePhi` at the origin $0 \in \mathbb{B}^2$, yielding $(1/3, 0)$. -/
theorem examplePhi_apply_zero : examplePhi.apply 0 = WithLp.toLp 2 ![1 / 3, 0] := by
  ext i; fin_cases i <;> dsimp
  · simpa using examplePhi_apply_fst 0
  · simpa using examplePhi_apply_snd 0

/-- Evaluation of `examplePhi` at $(1, 0) \in \partial\mathbb{B}^2$, exhibiting the boundary fixed
point $(1, 0)$. -/
theorem examplePhi_apply_e0 :
    examplePhi.apply (WithLp.toLp 2 ![1, 0]) = WithLp.toLp 2 ![1, 0] := by
  ext i; fin_cases i <;> dsimp
  · rw [examplePhi_apply_fst]; norm_num
  · rw [examplePhi_apply_snd]; norm_num

end ConcreteExample

end

end Papers.arxiv_2310_00787
