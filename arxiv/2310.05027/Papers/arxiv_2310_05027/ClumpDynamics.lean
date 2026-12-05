module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Ostanin, Vasileios Angelidakis, Timo
   Plath, Sahar Pourandi, Anthony Thornton, Thomas Weinhart, "Rigid Clumps in the MercuryDPM
   Particle Dynamics Code", arXiv:2310.05027, https://arxiv.org/abs/2310.05027. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.InertiaTensor
public import Papers.arxiv_2310_05027.ClumpPebbles

/-!
# Principal Directions, Rotational Equations of Motion, and Energy Decomposition of Rigid Clumps

Formalization of the principal-axis diagonalization (Section 3.4, equations `(24)`--`(27)`),
Euler rotational equations of motion (Section 3.5, equation `(28)`), PFC 4.0 leap-frog
predictor-corrector time integration (Section 3.6, equation `(29)`), and energy routines with
König's decomposition (Section 3.9) in Ostanin, Angelidakis, Plath, Pourandi, Thornton, and
Weinhart, *Rigid Clumps in the MercuryDPM Particle Dynamics Code* (`arXiv:2310.05027v1`):

1. **Principal directions and alignment rotation (`(24)`--`(27)`)**:
   - `IsRightHandedEigenbasis`: right-handed orthonormal eigenvector frame `(e 0, e 1, e 2)` of an
     inertia tensor `I` (`(24)`).
   - `pdAlignMatrix`: row-wise alignment matrix `Q i j = e i j` (`(27)`), proven to lie in
     `Matrix.specialOrthogonalGroup (Fin 3) ℝ`, map `e i` to the standard basis vector
     `Pi.single i 1` (`(25)`), and diagonalize `I` via `Q * I * Qᵀ = Matrix.diagonal lam`.
   - `exists_specialOrthogonal_diagonalize_pebbleClumpInertiaMatrix` and
     `exists_rightHandedEigenbasis_pebbleClumpInertiaMatrix`: existence of an `SO(3)` principal-axis
     alignment for any finite pebble clump's inertia tensor.
   - `erratum_eq26_transpose_counterexample`: explicit counterexample demonstrating that `(26)`
     (`I := Qᵀ * I * Q`) fails to diagonalize `I` when `Q` is defined row-wise as in `(27)`.
2. **Euler rotational equations and PFC 4.0 leap-frog iteration (`(28)`--`(29)`)**:
   - `signedInertiaMat` and `eulerGyroVec`: exact equivalence
     `eulerGyroVec I ω = ω ⨯₃ ((signedInertiaMat I) *ᵥ ω)` and equivalence between `(29)` and the
     vector Euler equation `(signedInertiaMat I) *ᵥ ω_dot + ω ⨯₃ ((signedInertiaMat I) *ᵥ ω) = M`.
   - `pfcEulerStep` and `pfcEulerIterate`: midpoint fixed-point characterization, Lipschitz
     contractivity on bounded balls for small timesteps `dt`, and geometric convergence
     `‖pfcEulerIterate J M dt ω₀ n - ω_star‖ ≤ q ^ n * ‖ω₀ - ω_star‖`.
3. **Energy routines and König's theorem (Section 3.9)**:
   - `clumpTransKineticEnergy`, `clumpRotKineticEnergy`, `clumpGravPotentialEnergy`, and König's
     kinetic-energy decomposition for both discrete point systems and composite pebble clumps
     (`konig_kineticEnergy_pointSystem`, `konig_kineticEnergy_pebbleClump`).

## Main declarations

- **Principal directions & alignment**: `IsRightHandedEigenbasis`, `isRightHandedEigenbasis_def`,
  `isRightHandedEigenbasis_iff`, `pdAlignMatrix`, `pdAlignMatrix_def`, `pdAlignMatrix_apply`,
  `pdAlignMatrix_mul_transpose`, `pdAlignMatrix_mem_orthogonalGroup`, `pdAlignMatrix_det`,
  `pdAlignMatrix_mem_specialOrthogonalGroup`, `pdAlignMatrix_mulVec_eigenvec`,
  `pdAlignMatrix_conj_diagonal`, `isSymm_pebbleClumpInertiaMatrix`,
  `exists_specialOrthogonal_diagonalize_pebbleClumpInertiaMatrix`,
  `exists_rightHandedEigenbasis_pebbleClumpInertiaMatrix`,
  `erratum_eq26_transpose_counterexample`.
- **Euler equations & PFC 4.0 iteration**: `signedInertiaMat`, `signedInertiaMat_def`,
  `signedInertiaMat_apply`, `eulerGyroVec`, `eulerGyroVec_def`, `eulerGyroVec_eq_cross`,
  `eulerEq_iff_cross`, `pfcEulerStep`, `pfcEulerStep_def`, `pfcEulerStep_eq_midpoint`,
  `pfcEulerStep_eq_self_iff`, `pfcEulerIterate`, `pfcEulerIterate_def`, `pfcEulerIterate_zero`,
  `pfcEulerIterate_succ`, `matrixMaxAbs`, `pfcEulerStep_lipschitz_on_ball`,
  `pfcEulerIterate_geometric_convergence`.
- **Energy & König's theorem**: `clumpTransKineticEnergy`, `clumpTransKineticEnergy_def`,
  `clumpTransKineticEnergy_apply`, `clumpRotKineticEnergy`, `clumpRotKineticEnergy_def`,
  `clumpRotKineticEnergy_apply`, `clumpGravPotentialEnergy`, `clumpGravPotentialEnergy_def`,
  `clumpGravPotentialEnergy_apply`, `konig_kineticEnergy_pointSystem`,
  `konig_kineticEnergy_pebbleClump`.

## Source correspondence

From `paper_arxiv.tex` (`arXiv:2310.05027v1`):
- **Section 3.4, Equations `(24)`--`(27)`** (Computing the clump's PDs): `IsRightHandedEigenbasis`,
  `pdAlignMatrix`, `pdAlignMatrix_mem_specialOrthogonalGroup`, `pdAlignMatrix_mulVec_eigenvec`,
  `pdAlignMatrix_conj_diagonal`,
  `exists_specialOrthogonal_diagonalize_pebbleClumpInertiaMatrix`,
  `exists_rightHandedEigenbasis_pebbleClumpInertiaMatrix`.
- **Section 3.5, Equation `(28)`** (Equations of motion of a rigid clump): `signedInertiaMat`,
  `eulerGyroVec`, `eulerGyroVec_eq_cross`, `eulerEq_iff_cross`.
- **Section 3.6, Equation `(29)`** (Time integration of the EoM of a rigid clump): `pfcEulerStep`,
  `pfcEulerIterate`, `pfcEulerStep_eq_self_iff`, `pfcEulerStep_lipschitz_on_ball`,
  `pfcEulerIterate_geometric_convergence`.
- **Section 3.9** (Modifications of energy computing routines): `clumpTransKineticEnergy`,
  `clumpRotKineticEnergy`, `clumpGravPotentialEnergy`, `konig_kineticEnergy_pointSystem`,
  `konig_kineticEnergy_pebbleClump`.

## Formalization Notes

- **Section 3.4, Equation `(26)` (transposed similarity conjugation)**: In `paper_arxiv.tex` line
  412 (`(26)`), after defining the alignment rotation matrix `Q` row-wise in `(27)` (`Q i j = e i j`
  so that `Q *ᵥ e i = Pi.single i 1` in `(25)`), the source writes `I := Qᵀ * I * Q`. For any
  non-symmetric `Q ∈ SO(3)`, `Q * I * Qᵀ` is the diagonal matrix of principal moments while
  `Qᵀ * I * Q` is generally non-diagonal (`erratum_eq26_transpose_counterexample`).
-/

public section

namespace Papers.arxiv_2310_05027

open scoped Matrix RealInnerProductSpace

/-! ### 1. Principal directions and alignment rotation (Section 3.4) -/

section PrincipalDirections

/-- Predicate stating that `(e 0, e 1, e 2)` is a right-handed orthonormal eigenbasis of `I`
with eigenvalues `lam 0, lam 1, lam 2` (`(24)`). -/
@[expose] def IsRightHandedEigenbasis (I : Matrix (Fin 3) (Fin 3) ℝ)
    (e : Fin 3 → Fin 3 → ℝ) (lam : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, I *ᵥ e i = lam i • e i) ∧
  (∀ i j : Fin 3, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
  (e 0 ⨯₃ e 1) ⬝ᵥ e 2 = 1

/-- Definitional unfolding of `IsRightHandedEigenbasis`. -/
theorem isRightHandedEigenbasis_def (I : Matrix (Fin 3) (Fin 3) ℝ)
    (e : Fin 3 → Fin 3 → ℝ) (lam : Fin 3 → ℝ) :
    IsRightHandedEigenbasis I e lam =
      ((∀ i : Fin 3, I *ᵥ e i = lam i • e i) ∧
       (∀ i j : Fin 3, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
       (e 0 ⨯₃ e 1) ⬝ᵥ e 2 = 1) := rfl

/-- Equivalence unfolding of `IsRightHandedEigenbasis`. -/
@[simp, grind =]
theorem isRightHandedEigenbasis_iff {I : Matrix (Fin 3) (Fin 3) ℝ}
    {e : Fin 3 → Fin 3 → ℝ} {lam : Fin 3 → ℝ} :
    IsRightHandedEigenbasis I e lam ↔
      (∀ i : Fin 3, I *ᵥ e i = lam i • e i) ∧
      (∀ i j : Fin 3, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      (e 0 ⨯₃ e 1) ⬝ᵥ e 2 = 1 := Iff.rfl

/-- Principal-direction alignment rotation matrix `Q` whose rows are the principal directions
`e 0, e 1, e 2`, i.e., `Q i j = n j ⬝ᵥ e i = e i j` (`(27)`). -/
@[expose] def pdAlignMatrix (e : Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ e i j

/-- Definitional unfolding of `pdAlignMatrix`. -/
theorem pdAlignMatrix_def (e : Fin 3 → Fin 3 → ℝ) :
    pdAlignMatrix e = Matrix.of fun i j ↦ e i j := rfl

/-- Entry `(i, j)` of `pdAlignMatrix e`. -/
@[simp, grind =]
theorem pdAlignMatrix_apply (e : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    pdAlignMatrix e i j = e i j := rfl

/-- Row orthonormality implies `pdAlignMatrix e * (pdAlignMatrix e)ᵀ = 1`. -/
theorem pdAlignMatrix_mul_transpose {I : Matrix (Fin 3) (Fin 3) ℝ}
    {e : Fin 3 → Fin 3 → ℝ} {lam : Fin 3 → ℝ} (he : IsRightHandedEigenbasis I e lam) :
    pdAlignMatrix e * (pdAlignMatrix e)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pdAlignMatrix_apply, Matrix.one_apply]
  exact he.2.1 i j

/-- `pdAlignMatrix e` lies in the orthogonal group `O(3)`. -/
theorem pdAlignMatrix_mem_orthogonalGroup {I : Matrix (Fin 3) (Fin 3) ℝ}
    {e : Fin 3 → Fin 3 → ℝ} {lam : Fin 3 → ℝ} (he : IsRightHandedEigenbasis I e lam) :
    pdAlignMatrix e ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  (Matrix.mem_orthogonalGroup_iff _ _).mpr (pdAlignMatrix_mul_transpose he)

/-- Right-handedness `(e 0 ⨯₃ e 1) ⬝ᵥ e 2 = 1` implies `(pdAlignMatrix e).det = 1`. -/
theorem pdAlignMatrix_det {I : Matrix (Fin 3) (Fin 3) ℝ}
    {e : Fin 3 → Fin 3 → ℝ} {lam : Fin 3 → ℝ} (he : IsRightHandedEigenbasis I e lam) :
    (pdAlignMatrix e).det = 1 := by
  have htriple : (e 0 ⨯₃ e 1) ⬝ᵥ e 2 = 1 := he.2.2
  rw [Matrix.det_fin_three]
  simp only [pdAlignMatrix_apply]
  simp [crossProduct, dotProduct, Fin.sum_univ_three] at htriple
  linarith

/-- `pdAlignMatrix e` belongs to the special orthogonal group `SO(3)`. -/
theorem pdAlignMatrix_mem_specialOrthogonalGroup {I : Matrix (Fin 3) (Fin 3) ℝ}
    {e : Fin 3 → Fin 3 → ℝ} {lam : Fin 3 → ℝ} (he : IsRightHandedEigenbasis I e lam) :
    pdAlignMatrix e ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨pdAlignMatrix_mem_orthogonalGroup he, pdAlignMatrix_det he⟩

/-- Multiplying `pdAlignMatrix e` by the `i`-th principal direction `e i` aligns it with the
`i`-th global Cartesian axis `Pi.single i 1` (`(25)`). -/
theorem pdAlignMatrix_mulVec_eigenvec {I : Matrix (Fin 3) (Fin 3) ℝ}
    {e : Fin 3 → Fin 3 → ℝ} {lam : Fin 3 → ℝ} (he : IsRightHandedEigenbasis I e lam) (i : Fin 3) :
    (pdAlignMatrix e) *ᵥ e i = Pi.single i 1 := by
  ext k
  simp only [Matrix.mulVec, pdAlignMatrix_apply, Pi.single_apply]
  exact he.2.1 k i

/-- Similarity transformation `Q * I * Qᵀ` diagonalizes `I` onto `Matrix.diagonal lam`. -/
theorem pdAlignMatrix_conj_diagonal {I : Matrix (Fin 3) (Fin 3) ℝ}
    {e : Fin 3 → Fin 3 → ℝ} {lam : Fin 3 → ℝ} (he : IsRightHandedEigenbasis I e lam) :
    (pdAlignMatrix e) * I * (pdAlignMatrix e)ᵀ = Matrix.diagonal lam := by
  ext i j
  have hcol : ∑ k : Fin 3, (∑ l : Fin 3, e i l * I l k) * e j k = e i ⬝ᵥ (I *ᵥ e j) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pdAlignMatrix_apply, Matrix.diagonal_apply]
  rw [hcol, he.1 j, dotProduct_smul, smul_eq_mul, he.2.1 i j]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- The clump inertia tensor `pebbleClumpInertiaMatrix C` is symmetric. -/
theorem isSymm_pebbleClumpInertiaMatrix {ι : Type*} [Fintype ι] (C : PebbleClump ι) :
    (pebbleClumpInertiaMatrix C).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, pebbleClumpInertiaMatrix_apply, pebbleLocalInertia_apply,
    Dynamics.pointInertiaMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hab : a = b
  · subst hab; ring
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba, mul_comm]

/-- For every finite pebble clump `C`, there exists a rotation `Q ∈ SO(3)` such that
`Q * pebbleClumpInertiaMatrix C * Qᵀ = Matrix.diagonal ![I₀, I₁, I₂]` with `I₀ ≤ I₁ ≤ I₂`. -/
theorem exists_specialOrthogonal_diagonalize_pebbleClumpInertiaMatrix {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) :
    ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∃ I₀ I₁ I₂ : ℝ,
      I₀ ≤ I₁ ∧ I₁ ≤ I₂ ∧
      Q * pebbleClumpInertiaMatrix C * Qᵀ = Matrix.diagonal ![I₀, I₁, I₂] := by
  have hH : (pebbleClumpInertiaMatrix C).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_pebbleClumpInertiaMatrix C
  obtain ⟨R, hR, I₀, I₁, I₂, h01, h12, hdiag⟩ :=
    Dynamics.exists_specialOrthogonal_diagonal_sorted hH
  have hRt : Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff] at hR ⊢
    refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ?_, by rw [Matrix.det_transpose, hR.2]⟩
    rw [Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  refine ⟨Rᵀ, hRt, I₀, I₁, I₂, h01, h12, ?_⟩
  simpa only [Matrix.transpose_transpose] using hdiag

/-- Existence of a right-handed orthonormal eigenbasis for `pebbleClumpInertiaMatrix C`. -/
theorem exists_rightHandedEigenbasis_pebbleClumpInertiaMatrix {ι : Type*} [Fintype ι]
    (C : PebbleClump ι) :
    ∃ (e : Fin 3 → Fin 3 → ℝ) (lam : Fin 3 → ℝ),
      IsRightHandedEigenbasis (pebbleClumpInertiaMatrix C) e lam := by
  obtain ⟨Q, hQ, I₀, I₁, I₂, _, _, hdiag⟩ :=
    exists_specialOrthogonal_diagonalize_pebbleClumpInertiaMatrix C
  let e : Fin 3 → Fin 3 → ℝ := fun i j ↦ Q i j
  let lam : Fin 3 → ℝ := ![I₀, I₁, I₂]
  have hQ_orth : Q * Qᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff _ _).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1
  have hQ_det : Q.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).2
  refine ⟨e, lam, ?_, ?_, ?_⟩
  · intro i
    have hmul : pebbleClumpInertiaMatrix C * Qᵀ = Qᵀ * Matrix.diagonal lam := by
      calc
        pebbleClumpInertiaMatrix C * Qᵀ
          = (Qᵀ * Q) * pebbleClumpInertiaMatrix C * Qᵀ := by
              rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp
                (Matrix.mem_specialOrthogonalGroup_iff.mp hQ).1, Matrix.one_mul]
        _ = Qᵀ * (Q * pebbleClumpInertiaMatrix C * Qᵀ) := by simp [Matrix.mul_assoc]
        _ = Qᵀ * Matrix.diagonal lam := by rw [hdiag]
    ext a
    have h_ai := congrFun (congrFun hmul a) i
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply] at h_ai
    simpa [Matrix.mulVec, dotProduct, e, lam, mul_comm] using h_ai
  · intro i j
    have hij := congrFun (congrFun hQ_orth i) j
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, e] using hij
  · rw [Matrix.det_fin_three] at hQ_det
    simp [crossProduct, dotProduct, Fin.sum_univ_three, e]
    linarith

/-- Erratum witness for Section 3.4 `(26)`: for the symmetric inertia tensor
`I = ![![41, -12, 0], ![-12, 34, 0], ![0, 0, 50]]` and its right-handed eigenbasis
`e = ![![3/5, 4/5, 0], ![-4/5, 3/5, 0], ![0, 0, 1]]` with principal moments `(25, 50, 50)`,
the alignment matrix `Q = pdAlignMatrix e ∈ SO(3)` diagonalizes `I` via `Q * I * Qᵀ`, whereas
`(26)`'s `Qᵀ * I * Q` has `(0, 1)`-entry `168 / 25 ≠ 0` and is not diagonal. -/
theorem erratum_eq26_transpose_counterexample :
    let I : Matrix (Fin 3) (Fin 3) ℝ := ![![41, -12, 0], ![-12, 34, 0], ![0, 0, 50]]
    let e : Fin 3 → Fin 3 → ℝ := ![![3 / 5, 4 / 5, 0], ![-4 / 5, 3 / 5, 0], ![0, 0, 1]]
    let lam : Fin 3 → ℝ := ![25, 50, 50]
    let Q := pdAlignMatrix e
    IsRightHandedEigenbasis I e lam ∧
      Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      Q * I * Qᵀ = Matrix.diagonal lam ∧
      (Qᵀ * I * Q) 0 1 = 168 / 25 ∧
      (Qᵀ * I * Q) 0 1 ≠ 0 := by
  intro I e lam Q
  have he : IsRightHandedEigenbasis I e lam := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> ext a <;> fin_cases a <;>
        simp [I, e, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [e, dotProduct, Fin.sum_univ_three] <;> norm_num
    · simp [e, crossProduct, dotProduct, Fin.sum_univ_three]
      norm_num
  have hQ_SO : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    pdAlignMatrix_mem_specialOrthogonalGroup he
  have hdiag : Q * I * Qᵀ = Matrix.diagonal lam := pdAlignMatrix_conj_diagonal he
  have h01 : (Qᵀ * I * Q) 0 1 = 168 / 25 := by
    simp_rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Fin.sum_univ_three, Q, pdAlignMatrix_def, I, e,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  exact ⟨he, hQ_SO, hdiag, h01, by rw [h01]; norm_num⟩

end PrincipalDirections

/-! ### 2. Euler rotational equations and PFC 4.0 leap-frog iteration (Sections 3.5--3.6) -/

section EulerEquationsAndPFC

/-- Signed inertia matrix from `(29)` (`I i i` on the diagonal and `-I i j` off the diagonal,
matching the paper's positive product-of-inertia convention). -/
@[expose] def signedInertiaMat (I : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦ if a = b then I a a else -I a b

/-- Definitional unfolding of `signedInertiaMat`. -/
theorem signedInertiaMat_def (I : Matrix (Fin 3) (Fin 3) ℝ) :
    signedInertiaMat I = Matrix.of fun a b ↦ if a = b then I a a else -I a b := rfl

/-- Entry `(a, b)` of `signedInertiaMat I`. -/
@[simp, grind =]
theorem signedInertiaMat_apply (I : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin 3) :
    signedInertiaMat I a b = if a = b then I a a else -I a b := rfl

/-- Explicit three-component gyroscopic torque vector `W` from `(29)`. -/
@[expose] def eulerGyroVec (I : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(I 2 2 - I 1 1) * ω 1 * ω 2 + I 1 2 * ω 2 * ω 2 - I 2 1 * ω 1 * ω 1 -
      I 2 0 * ω 0 * ω 1 + I 1 0 * ω 0 * ω 2,
    (I 0 0 - I 2 2) * ω 2 * ω 0 + I 2 0 * ω 0 * ω 0 - I 0 2 * ω 2 * ω 2 -
      I 0 1 * ω 1 * ω 2 + I 2 1 * ω 1 * ω 0,
    (I 1 1 - I 0 0) * ω 0 * ω 1 + I 0 1 * ω 1 * ω 1 - I 1 0 * ω 0 * ω 0 -
      I 1 2 * ω 2 * ω 0 + I 0 2 * ω 2 * ω 1]

/-- Definitional unfolding of `eulerGyroVec`. -/
theorem eulerGyroVec_def (I : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    eulerGyroVec I ω =
      ![(I 2 2 - I 1 1) * ω 1 * ω 2 + I 1 2 * ω 2 * ω 2 - I 2 1 * ω 1 * ω 1 -
          I 2 0 * ω 0 * ω 1 + I 1 0 * ω 0 * ω 2,
        (I 0 0 - I 2 2) * ω 2 * ω 0 + I 2 0 * ω 0 * ω 0 - I 0 2 * ω 2 * ω 2 -
          I 0 1 * ω 1 * ω 2 + I 2 1 * ω 1 * ω 0,
        (I 1 1 - I 0 0) * ω 0 * ω 1 + I 0 1 * ω 1 * ω 1 - I 1 0 * ω 0 * ω 0 -
          I 1 2 * ω 2 * ω 0 + I 0 2 * ω 2 * ω 1] := rfl

/-- Exact algebraic identity `eulerGyroVec I ω = ω ⨯₃ ((signedInertiaMat I) *ᵥ ω)`. -/
theorem eulerGyroVec_eq_cross (I : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    eulerGyroVec I ω = ω ⨯₃ ((signedInertiaMat I) *ᵥ ω) := by
  ext a
  fin_cases a <;>
    simp [eulerGyroVec_def, signedInertiaMat_apply, crossProduct, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    ring

/-- Matrix Euler equation `(29)` `M - eulerGyroVec I ω = (signedInertiaMat I) *ᵥ ω_dot` is
equivalent to the vector Euler equation
`(signedInertiaMat I) *ᵥ ω_dot + ω ⨯₃ ((signedInertiaMat I) *ᵥ ω) = M`. -/
theorem eulerEq_iff_cross (I : Matrix (Fin 3) (Fin 3) ℝ) (M ω ω_dot : Fin 3 → ℝ) :
    M - eulerGyroVec I ω = (signedInertiaMat I) *ᵥ ω_dot ↔
      (signedInertiaMat I) *ᵥ ω_dot + ω ⨯₃ ((signedInertiaMat I) *ᵥ ω) = M := by
  rw [eulerGyroVec_eq_cross, sub_eq_iff_eq_add', eq_comm, add_comm]

/-- Single PFC 4.0 leap-frog predictor-corrector step solving `(29)` for the mid-interval
angular velocity `ω(t + Δt / 2)` from initial angular velocity `ω₀` and iterate `ω`. -/
@[expose] noncomputable def pfcEulerStep (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) (dt : ℝ)
    (ω₀ ω : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let ω_dot := J⁻¹ *ᵥ (M - eulerGyroVec J ω)
  let ω_new := ω₀ + dt • ω_dot
  (1 / 2 : ℝ) • (ω₀ + ω_new)

/-- Definitional unfolding of `pfcEulerStep`. -/
theorem pfcEulerStep_def (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) (dt : ℝ)
    (ω₀ ω : Fin 3 → ℝ) :
    pfcEulerStep J M dt ω₀ ω =
      let ω_dot := J⁻¹ *ᵥ (M - eulerGyroVec J ω)
      let ω_new := ω₀ + dt • ω_dot
      (1 / 2 : ℝ) • (ω₀ + ω_new) := rfl

/-- Simplified midpoint update formula `pfcEulerStep J M dt ω₀ ω =
ω₀ + (dt / 2) • (J⁻¹ *ᵥ (M - eulerGyroVec J ω))`. -/
theorem pfcEulerStep_eq_midpoint (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) (dt : ℝ)
    (ω₀ ω : Fin 3 → ℝ) :
    pfcEulerStep J M dt ω₀ ω = ω₀ + (dt / 2) • (J⁻¹ *ᵥ (M - eulerGyroVec J ω)) := by
  ext a
  simp only [pfcEulerStep_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Midpoint fixed-point characterization of `pfcEulerStep`: `ω` is a fixed point of
`pfcEulerStep J M dt ω₀` if and only if `ω = ω₀ + (dt / 2) • (J⁻¹ *ᵥ (M - eulerGyroVec J ω))`. -/
theorem pfcEulerStep_eq_self_iff (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) (dt : ℝ)
    (ω₀ ω : Fin 3 → ℝ) :
    pfcEulerStep J M dt ω₀ ω = ω ↔
      ω = ω₀ + (dt / 2) • (J⁻¹ *ᵥ (M - eulerGyroVec J ω)) := by
  rw [pfcEulerStep_eq_midpoint, eq_comm]

/-- `n`-step iterate `ω^{[n]}` of the PFC 4.0 predictor-corrector loop starting from `ω₀`. -/
@[expose] noncomputable def pfcEulerIterate (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ)
    (dt : ℝ) (ω₀ : Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => ω₀
  | n + 1 => pfcEulerStep J M dt ω₀ (pfcEulerIterate J M dt ω₀ n)

/-- Definitional unfolding of `pfcEulerIterate`. -/
theorem pfcEulerIterate_def (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) (dt : ℝ)
    (ω₀ : Fin 3 → ℝ) :
    pfcEulerIterate J M dt ω₀ = fun n ↦ match n with
      | 0 => ω₀
      | k + 1 => pfcEulerStep J M dt ω₀ (pfcEulerIterate J M dt ω₀ k) := by
  ext n; cases n <;> rfl

/-- Base iterate `pfcEulerIterate J M dt ω₀ 0 = ω₀`. -/
@[simp, grind =]
theorem pfcEulerIterate_zero (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) (dt : ℝ)
    (ω₀ : Fin 3 → ℝ) :
    pfcEulerIterate J M dt ω₀ 0 = ω₀ := rfl

/-- Recursive step `pfcEulerIterate J M dt ω₀ (n + 1)`. -/
@[simp, grind =]
theorem pfcEulerIterate_succ (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) (dt : ℝ)
    (ω₀ : Fin 3 → ℝ) (n : ℕ) :
    pfcEulerIterate J M dt ω₀ (n + 1) =
      pfcEulerStep J M dt ω₀ (pfcEulerIterate J M dt ω₀ n) := rfl

/-- Entrywise `ℓ¹` norm `∑ i, ∑ j, |A i j|` of a `3 × 3` real matrix. -/
@[expose] def matrixMaxAbs (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, |A i j|

/-- Definitional unfolding of `matrixMaxAbs`. -/
theorem matrixMaxAbs_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixMaxAbs A = ∑ i : Fin 3, ∑ j : Fin 3, |A i j| := rfl

private lemma matrixMaxAbs_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ matrixMaxAbs A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma abs_entry_le_matrixMaxAbs (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    |A i j| ≤ matrixMaxAbs A := by
  have hj : |A i j| ≤ ∑ k : Fin 3, |A i k| :=
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (A i k)) (Finset.mem_univ j)
  have hi : ∑ k : Fin 3, |A i k| ≤ matrixMaxAbs A :=
    Finset.single_le_sum (f := fun r : Fin 3 ↦ ∑ k : Fin 3, |A r k|)
      (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  exact hj.trans hi

private lemma norm_mulVec_le_matrixMaxAbs (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    ‖A *ᵥ v‖ ≤ matrixMaxAbs A * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matrixMaxAbs_nonneg A) (norm_nonneg v))]
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  have hrow : ∑ j : Fin 3, |A i j| ≤ matrixMaxAbs A :=
    Finset.single_le_sum (f := fun r : Fin 3 ↦ ∑ k : Fin 3, |A r k|)
      (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  calc
    |∑ j : Fin 3, A i j * v j| ≤ ∑ j : Fin 3, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 3, |A i j| * ‖v j‖ := by simp [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin 3, |A i j| * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin 3, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixMaxAbs A * ‖v‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg v)

private lemma abs_quad_diff_le {R : ℝ} {ω₁ ω₂ : Fin 3 → ℝ}
    (h1 : ‖ω₁‖ ≤ R) (h2 : ‖ω₂‖ ≤ R) (p q : Fin 3) :
    |ω₁ p * ω₁ q - ω₂ p * ω₂ q| ≤ 2 * R * ‖ω₁ - ω₂‖ := by
  have h1q : |ω₁ q| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm ω₁ q).trans h1
  have h2p : |ω₂ p| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm ω₂ p).trans h2
  have hdp : |ω₁ p - ω₂ p| ≤ ‖ω₁ - ω₂‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm (ω₁ - ω₂) p
  have hdq : |ω₁ q - ω₂ q| ≤ ‖ω₁ - ω₂‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm (ω₁ - ω₂) q
  have hid : ω₁ p * ω₁ q - ω₂ p * ω₂ q = (ω₁ p - ω₂ p) * ω₁ q + ω₂ p * (ω₁ q - ω₂ q) := by ring
  calc
    |ω₁ p * ω₁ q - ω₂ p * ω₂ q|
      ≤ |(ω₁ p - ω₂ p) * ω₁ q| + |ω₂ p * (ω₁ q - ω₂ q)| := by rw [hid]; exact abs_add_le _ _
    _ = |ω₁ p - ω₂ p| * |ω₁ q| + |ω₂ p| * |ω₁ q - ω₂ q| := by simp [abs_mul]
    _ ≤ ‖ω₁ - ω₂‖ * R + R * ‖ω₁ - ω₂‖ :=
        add_le_add (mul_le_mul hdp h1q (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul h2p hdq (abs_nonneg _) ((abs_nonneg (ω₂ p)).trans h2p))
    _ = 2 * R * ‖ω₁ - ω₂‖ := by ring

private lemma norm_eulerGyroVec_sub_le (J : Matrix (Fin 3) (Fin 3) ℝ) {R : ℝ}
    {ω₁ ω₂ : Fin 3 → ℝ} (h1 : ‖ω₁‖ ≤ R) (h2 : ‖ω₂‖ ≤ R) :
    ‖eulerGyroVec J ω₁ - eulerGyroVec J ω₂‖ ≤ 12 * matrixMaxAbs J * R * ‖ω₁ - ω₂‖ := by
  have hR : 0 ≤ R := (norm_nonneg ω₁).trans h1
  rw [pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (matrixMaxAbs_nonneg J)) hR)
      (norm_nonneg _))]
  intro a
  rw [Real.norm_eq_abs, Pi.sub_apply]
  have hterm : ∀ (r s p q : Fin 3),
      |J r s * (ω₁ p * ω₁ q - ω₂ p * ω₂ q)| ≤ 2 * matrixMaxAbs J * R * ‖ω₁ - ω₂‖ := fun r s p q ↦ by
    rw [abs_mul]
    calc
      |J r s| * |ω₁ p * ω₁ q - ω₂ p * ω₂ q|
        ≤ matrixMaxAbs J * (2 * R * ‖ω₁ - ω₂‖) :=
          mul_le_mul (abs_entry_le_matrixMaxAbs J r s) (abs_quad_diff_le h1 h2 p q)
            (abs_nonneg _) (matrixMaxAbs_nonneg J)
      _ = 2 * matrixMaxAbs J * R * ‖ω₁ - ω₂‖ := by ring
  fin_cases a <;>
    simp only [eulerGyroVec_def]
  · have hid : ((J 2 2 - J 1 1) * ω₁ 1 * ω₁ 2 + J 1 2 * ω₁ 2 * ω₁ 2 - J 2 1 * ω₁ 1 * ω₁ 1 -
        J 2 0 * ω₁ 0 * ω₁ 1 + J 1 0 * ω₁ 0 * ω₁ 2) -
      ((J 2 2 - J 1 1) * ω₂ 1 * ω₂ 2 + J 1 2 * ω₂ 2 * ω₂ 2 - J 2 1 * ω₂ 1 * ω₂ 1 -
        J 2 0 * ω₂ 0 * ω₂ 1 + J 1 0 * ω₂ 0 * ω₂ 2) =
      J 2 2 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) - J 1 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) +
      J 1 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2) - J 2 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1) -
      J 2 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) + J 1 0 * (ω₁ 0 * ω₁ 2 - ω₂ 0 * ω₂ 2) := by ring
    change |((J 2 2 - J 1 1) * ω₁ 1 * ω₁ 2 + J 1 2 * ω₁ 2 * ω₁ 2 - J 2 1 * ω₁ 1 * ω₁ 1 -
        J 2 0 * ω₁ 0 * ω₁ 1 + J 1 0 * ω₁ 0 * ω₁ 2) -
      ((J 2 2 - J 1 1) * ω₂ 1 * ω₂ 2 + J 1 2 * ω₂ 2 * ω₂ 2 - J 2 1 * ω₂ 1 * ω₂ 1 -
        J 2 0 * ω₂ 0 * ω₂ 1 + J 1 0 * ω₂ 0 * ω₂ 2)| ≤ _
    rw [hid]
    have h1' := abs_add_le (J 2 2 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) -
        J 1 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) + J 1 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2) -
        J 2 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1) - J 2 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1))
      (J 1 0 * (ω₁ 0 * ω₁ 2 - ω₂ 0 * ω₂ 2))
    have h2' := abs_sub (J 2 2 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) -
        J 1 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) + J 1 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2) -
        J 2 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1))
      (J 2 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1))
    have h3' := abs_sub (J 2 2 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) -
        J 1 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) + J 1 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2))
      (J 2 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1))
    have h4' := abs_add_le (J 2 2 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) -
        J 1 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2))
      (J 1 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2))
    have h5' := abs_sub (J 2 2 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2))
      (J 1 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2))
    linarith [hterm 2 2 1 2, hterm 1 1 1 2, hterm 1 2 2 2, hterm 2 1 1 1, hterm 2 0 0 1,
      hterm 1 0 0 2]
  · have hid : ((J 0 0 - J 2 2) * ω₁ 2 * ω₁ 0 + J 2 0 * ω₁ 0 * ω₁ 0 - J 0 2 * ω₁ 2 * ω₁ 2 -
        J 0 1 * ω₁ 1 * ω₁ 2 + J 2 1 * ω₁ 1 * ω₁ 0) -
      ((J 0 0 - J 2 2) * ω₂ 2 * ω₂ 0 + J 2 0 * ω₂ 0 * ω₂ 0 - J 0 2 * ω₂ 2 * ω₂ 2 -
        J 0 1 * ω₂ 1 * ω₂ 2 + J 2 1 * ω₂ 1 * ω₂ 0) =
      J 0 0 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) - J 2 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) +
      J 2 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0) - J 0 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2) -
      J 0 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2) + J 2 1 * (ω₁ 1 * ω₁ 0 - ω₂ 1 * ω₂ 0) := by ring
    change |((J 0 0 - J 2 2) * ω₁ 2 * ω₁ 0 + J 2 0 * ω₁ 0 * ω₁ 0 - J 0 2 * ω₁ 2 * ω₁ 2 -
        J 0 1 * ω₁ 1 * ω₁ 2 + J 2 1 * ω₁ 1 * ω₁ 0) -
      ((J 0 0 - J 2 2) * ω₂ 2 * ω₂ 0 + J 2 0 * ω₂ 0 * ω₂ 0 - J 0 2 * ω₂ 2 * ω₂ 2 -
        J 0 1 * ω₂ 1 * ω₂ 2 + J 2 1 * ω₂ 1 * ω₂ 0)| ≤ _
    rw [hid]
    have h1' := abs_add_le (J 0 0 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) -
        J 2 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) + J 2 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0) -
        J 0 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2) - J 0 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2))
      (J 2 1 * (ω₁ 1 * ω₁ 0 - ω₂ 1 * ω₂ 0))
    have h2' := abs_sub (J 0 0 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) -
        J 2 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) + J 2 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0) -
        J 0 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2))
      (J 0 1 * (ω₁ 1 * ω₁ 2 - ω₂ 1 * ω₂ 2))
    have h3' := abs_sub (J 0 0 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) -
        J 2 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) + J 2 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0))
      (J 0 2 * (ω₁ 2 * ω₁ 2 - ω₂ 2 * ω₂ 2))
    have h4' := abs_add_le (J 0 0 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) -
        J 2 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0))
      (J 2 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0))
    have h5' := abs_sub (J 0 0 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0))
      (J 2 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0))
    linarith [hterm 0 0 2 0, hterm 2 2 2 0, hterm 2 0 0 0, hterm 0 2 2 2, hterm 0 1 1 2,
      hterm 2 1 1 0]
  · have hid : ((J 1 1 - J 0 0) * ω₁ 0 * ω₁ 1 + J 0 1 * ω₁ 1 * ω₁ 1 - J 1 0 * ω₁ 0 * ω₁ 0 -
        J 1 2 * ω₁ 2 * ω₁ 0 + J 0 2 * ω₁ 2 * ω₁ 1) -
      ((J 1 1 - J 0 0) * ω₂ 0 * ω₂ 1 + J 0 1 * ω₂ 1 * ω₂ 1 - J 1 0 * ω₂ 0 * ω₂ 0 -
        J 1 2 * ω₂ 2 * ω₂ 0 + J 0 2 * ω₂ 2 * ω₂ 1) =
      J 1 1 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) - J 0 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) +
      J 0 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1) - J 1 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0) -
      J 1 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0) + J 0 2 * (ω₁ 2 * ω₁ 1 - ω₂ 2 * ω₂ 1) := by ring
    change |((J 1 1 - J 0 0) * ω₁ 0 * ω₁ 1 + J 0 1 * ω₁ 1 * ω₁ 1 - J 1 0 * ω₁ 0 * ω₁ 0 -
        J 1 2 * ω₁ 2 * ω₁ 0 + J 0 2 * ω₁ 2 * ω₁ 1) -
      ((J 1 1 - J 0 0) * ω₂ 0 * ω₂ 1 + J 0 1 * ω₂ 1 * ω₂ 1 - J 1 0 * ω₂ 0 * ω₂ 0 -
        J 1 2 * ω₂ 2 * ω₂ 0 + J 0 2 * ω₂ 2 * ω₂ 1)| ≤ _
    rw [hid]
    have h1' := abs_add_le (J 1 1 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) -
        J 0 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) + J 0 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1) -
        J 1 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0) - J 1 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0))
      (J 0 2 * (ω₁ 2 * ω₁ 1 - ω₂ 2 * ω₂ 1))
    have h2' := abs_sub (J 1 1 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) -
        J 0 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) + J 0 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1) -
        J 1 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0))
      (J 1 2 * (ω₁ 2 * ω₁ 0 - ω₂ 2 * ω₂ 0))
    have h3' := abs_sub (J 1 1 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) -
        J 0 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) + J 0 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1))
      (J 1 0 * (ω₁ 0 * ω₁ 0 - ω₂ 0 * ω₂ 0))
    have h4' := abs_add_le (J 1 1 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1) -
        J 0 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1))
      (J 0 1 * (ω₁ 1 * ω₁ 1 - ω₂ 1 * ω₂ 1))
    have h5' := abs_sub (J 1 1 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1))
      (J 0 0 * (ω₁ 0 * ω₁ 1 - ω₂ 0 * ω₂ 1))
    linarith [hterm 1 1 0 1, hterm 0 0 0 1, hterm 0 1 1 1, hterm 1 0 0 0, hterm 1 2 2 0,
      hterm 0 2 2 1]

/-- Local Lipschitz bound for `pfcEulerStep J M dt ω₀` on the closed ball `{ω | ‖ω‖ ≤ R}`. -/
theorem pfcEulerStep_lipschitz_on_ball (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ) (dt : ℝ)
    (ω₀ : Fin 3 → ℝ) {R : ℝ} {ω₁ ω₂ : Fin 3 → ℝ} (h1 : ‖ω₁‖ ≤ R) (h2 : ‖ω₂‖ ≤ R) :
    ‖pfcEulerStep J M dt ω₀ ω₁ - pfcEulerStep J M dt ω₀ ω₂‖ ≤
      6 * |dt| * matrixMaxAbs J⁻¹ * matrixMaxAbs J * R * ‖ω₁ - ω₂‖ := by
  have hdiff : pfcEulerStep J M dt ω₀ ω₁ - pfcEulerStep J M dt ω₀ ω₂ =
      (-(dt / 2)) • (J⁻¹ *ᵥ (eulerGyroVec J ω₁ - eulerGyroVec J ω₂)) := by
    ext a
    simp only [pfcEulerStep_eq_midpoint, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, Nat.abs_ofNat]
  calc
    |dt| / 2 * ‖J⁻¹ *ᵥ (eulerGyroVec J ω₁ - eulerGyroVec J ω₂)‖
      ≤ |dt| / 2 * (matrixMaxAbs J⁻¹ * ‖eulerGyroVec J ω₁ - eulerGyroVec J ω₂‖) :=
        mul_le_mul_of_nonneg_left (norm_mulVec_le_matrixMaxAbs J⁻¹ _) (by positivity)
    _ ≤ |dt| / 2 * (matrixMaxAbs J⁻¹ * (12 * matrixMaxAbs J * R * ‖ω₁ - ω₂‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_eulerGyroVec_sub_le J h1 h2) (matrixMaxAbs_nonneg J⁻¹))
          (by positivity)
    _ = 6 * |dt| * matrixMaxAbs J⁻¹ * matrixMaxAbs J * R * ‖ω₁ - ω₂‖ := by ring

/-- Geometric convergence of the PFC 4.0 predictor-corrector iteration: whenever `ω_star` is a
midpoint fixed point (`pfcEulerStep J M dt ω₀ ω_star = ω_star`) and `dt` is small enough that
`6 * |dt| * matrixMaxAbs J⁻¹ * matrixMaxAbs J * (‖ω_star‖ + ‖ω₀ - ω_star‖) ≤ q` with `0 ≤ q ≤ 1`,
the `n`-th iterate satisfies `‖pfcEulerIterate J M dt ω₀ n - ω_star‖ ≤ q ^ n * ‖ω₀ - ω_star‖`. -/
theorem pfcEulerIterate_geometric_convergence (J : Matrix (Fin 3) (Fin 3) ℝ) (M : Fin 3 → ℝ)
    (dt : ℝ) (ω₀ ω_star : Fin 3 → ℝ) (hfix : pfcEulerStep J M dt ω₀ ω_star = ω_star)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hcontr : 6 * |dt| * matrixMaxAbs J⁻¹ * matrixMaxAbs J *
      (‖ω_star‖ + ‖ω₀ - ω_star‖) ≤ q) (n : ℕ) :
    ‖pfcEulerIterate J M dt ω₀ n - ω_star‖ ≤ q ^ n * ‖ω₀ - ω_star‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    let R := ‖ω_star‖ + ‖ω₀ - ω_star‖
    have hqn : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    have hk_ball : ‖pfcEulerIterate J M dt ω₀ k‖ ≤ R := by
      have htri : ‖pfcEulerIterate J M dt ω₀ k‖ ≤
          ‖ω_star‖ + ‖pfcEulerIterate J M dt ω₀ k - ω_star‖ := by
        simpa [sub_add_cancel] using norm_add_le ω_star (pfcEulerIterate J M dt ω₀ k - ω_star)
      have hmul : q ^ k * ‖ω₀ - ω_star‖ ≤ 1 * ‖ω₀ - ω_star‖ :=
        mul_le_mul_of_nonneg_right hqn (norm_nonneg _)
      linarith
    have hstar_ball : ‖ω_star‖ ≤ R := le_add_of_nonneg_right (norm_nonneg _)
    conv_lhs => rw [pfcEulerIterate_succ, ← hfix]
    calc
      ‖pfcEulerStep J M dt ω₀ (pfcEulerIterate J M dt ω₀ k) -
          pfcEulerStep J M dt ω₀ ω_star‖
        ≤ 6 * |dt| * matrixMaxAbs J⁻¹ * matrixMaxAbs J * R *
            ‖pfcEulerIterate J M dt ω₀ k - ω_star‖ :=
          pfcEulerStep_lipschitz_on_ball J M dt ω₀ hk_ball hstar_ball
      _ ≤ q * ‖pfcEulerIterate J M dt ω₀ k - ω_star‖ :=
          mul_le_mul_of_nonneg_right hcontr (norm_nonneg _)
      _ ≤ q * (q ^ k * ‖ω₀ - ω_star‖) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (k + 1) * ‖ω₀ - ω_star‖ := by rw [pow_succ', mul_assoc]

end EulerEquationsAndPFC

/-! ### 3. Energy routines and König's kinetic-energy decomposition (Section 3.9) -/

section EnergyAndKonig

/-- Translational kinetic energy $\frac{1}{2} M (v_c \cdot v_c)$ of a rigid clump of mass `M`
and center-of-mass velocity `v_c`. -/
@[expose] noncomputable def clumpTransKineticEnergy (M : ℝ) (v_c : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * M * (v_c ⬝ᵥ v_c)

/-- Definitional unfolding of `clumpTransKineticEnergy`. -/
theorem clumpTransKineticEnergy_def (M : ℝ) (v_c : Fin 3 → ℝ) :
    clumpTransKineticEnergy M v_c = (1 / 2 : ℝ) * M * (v_c ⬝ᵥ v_c) := rfl

/-- Evaluation of `clumpTransKineticEnergy`. -/
@[simp, grind =]
theorem clumpTransKineticEnergy_apply (M : ℝ) (v_c : Fin 3 → ℝ) :
    clumpTransKineticEnergy M v_c = (1 / 2 : ℝ) * M * (v_c ⬝ᵥ v_c) := rfl

/-- Rotational kinetic energy $\frac{1}{2} \omega \cdot (\mathbf{I}\omega)$ of a rigid clump
with inertia tensor `I` and angular velocity `ω`. -/
@[expose] noncomputable def clumpRotKineticEnergy (I : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    ℝ :=
  (1 / 2 : ℝ) * (ω ⬝ᵥ (I *ᵥ ω))

/-- Definitional unfolding of `clumpRotKineticEnergy`. -/
theorem clumpRotKineticEnergy_def (I : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    clumpRotKineticEnergy I ω = (1 / 2 : ℝ) * (ω ⬝ᵥ (I *ᵥ ω)) := rfl

/-- Evaluation of `clumpRotKineticEnergy`. -/
@[simp, grind =]
theorem clumpRotKineticEnergy_apply (I : Matrix (Fin 3) (Fin 3) ℝ) (ω : Fin 3 → ℝ) :
    clumpRotKineticEnergy I ω = (1 / 2 : ℝ) * (ω ⬝ᵥ (I *ᵥ ω)) := rfl

/-- Gravitational potential energy $-M (g \cdot x_c)$ of a rigid clump of mass `M` at center
of mass `x_c` in uniform gravitational field `g`. -/
@[expose] def clumpGravPotentialEnergy (M : ℝ) (g x_c : Fin 3 → ℝ) : ℝ :=
  -M * (g ⬝ᵥ x_c)

/-- Definitional unfolding of `clumpGravPotentialEnergy`. -/
theorem clumpGravPotentialEnergy_def (M : ℝ) (g x_c : Fin 3 → ℝ) :
    clumpGravPotentialEnergy M g x_c = -M * (g ⬝ᵥ x_c) := rfl

/-- Evaluation of `clumpGravPotentialEnergy`. -/
@[simp, grind =]
theorem clumpGravPotentialEnergy_apply (M : ℝ) (g x_c : Fin 3 → ℝ) :
    clumpGravPotentialEnergy M g x_c = -M * (g ⬝ᵥ x_c) := rfl

/-- König's kinetic-energy decomposition for a finite system of particles moving rigidly as
`v j = v_c + ω ⨯₃ (x j - x_c)` about its center of mass `x_c` (`∑ j, m j • (x j - x_c) = 0`). -/
theorem konig_kineticEnergy_pointSystem {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (x : ι → Fin 3 → ℝ) (x_c v_c ω : Fin 3 → ℝ)
    (hcom : ∑ j : ι, m j • (x j - x_c) = 0) :
    let v : ι → Fin 3 → ℝ := fun j ↦ v_c + ω ⨯₃ (x j - x_c)
    (∑ j : ι, (1 / 2 : ℝ) * m j * (v j ⬝ᵥ v j)) =
      clumpTransKineticEnergy (∑ j : ι, m j) v_c +
        clumpRotKineticEnergy (Dynamics.inertiaTensor m (fun j ↦ x j - x_c)) ω := by
  intro v
  have hterm : ∀ j : ι, (1 / 2 : ℝ) * m j * (v j ⬝ᵥ v j) =
      (1 / 2 : ℝ) * m j * (v_c ⬝ᵥ v_c) +
        m j * (v_c ⬝ᵥ (ω ⨯₃ (x j - x_c))) +
        (1 / 2 : ℝ) * (m j * ((ω ⨯₃ (x j - x_c)) ⬝ᵥ (ω ⨯₃ (x j - x_c)))) := fun j ↦ by
    simp only [v, dotProduct, crossProduct, LinearMap.mk₂_apply, Pi.add_apply, Pi.sub_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have htrans : (∑ j : ι, (1 / 2 : ℝ) * m j * (v_c ⬝ᵥ v_c)) =
      clumpTransKineticEnergy (∑ j : ι, m j) v_c := by
    rw [clumpTransKineticEnergy_def, Finset.mul_sum, Finset.sum_mul]
  have hcross_zero : (∑ j : ι, m j * (v_c ⬝ᵥ (ω ⨯₃ (x j - x_c)))) = 0 := by
    have hbal0 := congrFun hcom 0
    have hbal1 := congrFun hcom 1
    have hbal2 := congrFun hcom 2
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
      at hbal0 hbal1 hbal2
    have hlin : ∀ j : ι, m j * (v_c ⬝ᵥ (ω ⨯₃ (x j - x_c))) =
        (v_c 0 * ω 1 - v_c 1 * ω 0) * (m j * (x j 2 - x_c 2)) +
        (v_c 1 * ω 2 - v_c 2 * ω 1) * (m j * (x j 0 - x_c 0)) +
        (v_c 2 * ω 0 - v_c 0 * ω 2) * (m j * (x j 1 - x_c 1)) := fun j ↦ by
      simp only [dotProduct, crossProduct, LinearMap.mk₂_apply, Pi.sub_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hbal0, hbal1, hbal2]
    ring
  have hrot : (∑ j : ι, (1 / 2 : ℝ) * (m j * ((ω ⨯₃ (x j - x_c)) ⬝ᵥ (ω ⨯₃ (x j - x_c))))) =
      clumpRotKineticEnergy (Dynamics.inertiaTensor m (fun j ↦ x j - x_c)) ω := by
    rw [← Finset.mul_sum, ← Dynamics.dotProduct_inertiaTensor_mulVec, clumpRotKineticEnergy_def]
  rw [htrans, hcross_zero, add_zero, hrot]

/-- König's kinetic-energy decomposition for a composite rigid clump `C : PebbleClump ι` of
spherical pebbles with `pebbleClumpMass C ≠ 0`, decomposing the sum of pebble translational and
spin kinetic energies into translational and rotational clump kinetic energy. -/
theorem konig_kineticEnergy_pebbleClump {ι : Type*} [Fintype ι] (C : PebbleClump ι)
    (hM : pebbleClumpMass C ≠ 0) (v_c ω : Fin 3 → ℝ) :
    let v : ι → Fin 3 → ℝ := fun j ↦ v_c + ω ⨯₃ (pebbleShiftedCenter C j).ofLp
    let I_spin : ι → Matrix (Fin 3) (Fin 3) ℝ := fun j ↦
      ((2 / 5 : ℝ) * pebbleMass C j * C.radius j ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (∑ j : ι, ((1 / 2 : ℝ) * pebbleMass C j * (v j ⬝ᵥ v j) +
        clumpRotKineticEnergy (I_spin j) ω)) =
      clumpTransKineticEnergy (pebbleClumpMass C) v_c +
        clumpRotKineticEnergy (pebbleClumpInertiaMatrix C) ω := by
  intro v I_spin
  have hbal : ∑ j : ι, pebbleMass C j • ((C.center j).ofLp - (pebbleClumpCOM C).ofLp) = 0 := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pebbleClumpCOM_apply,
      pebbleClumpFirstMoment_apply, pebbleClumpMass_def]
    have hmul_inv : (∑ j : ι, pebbleMass C j) * (∑ j : ι, pebbleMass C j)⁻¹ = 1 :=
      mul_inv_cancel₀ hM
    rw [← mul_assoc, hmul_inv, one_mul, sub_self]
  have hpt := konig_kineticEnergy_pointSystem (fun j ↦ pebbleMass C j)
    (fun j ↦ (C.center j).ofLp) (pebbleClumpCOM C).ofLp v_c ω hbal
  dsimp only at hpt
  have hshift_eq : ∀ j : ι, (C.center j).ofLp - (pebbleClumpCOM C).ofLp =
      (pebbleShiftedCenter C j).ofLp := fun j ↦ by
    ext a; simp [pebbleShiftedCenter_apply]
  simp_rw [hshift_eq] at hpt
  rw [Finset.sum_add_distrib, hpt, ← pebbleClumpMass_def, add_assoc]
  congr 1
  simp only [I_spin, pebbleMass_apply, clumpRotKineticEnergy_def, pebbleClumpInertiaMatrix_def,
    pebbleLocalInertia_eq_ball_plus_point, Dynamics.inertiaTensor_def,
    Dynamics.pointInertiaMatrix_def, Matrix.sum_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end EnergyAndKonig

end Papers.arxiv_2310_05027
