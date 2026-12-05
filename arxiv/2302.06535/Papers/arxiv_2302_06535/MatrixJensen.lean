module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hudson, Xingjie Helen Li, "Dynamical
   properties of coarse-grained linear SDEs", arXiv:2302.06535v1,
   https://arxiv.org/abs/2302.06535. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Papers.arxiv_2302_06535.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Convex.Jensen
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Matrix Forms of Jensen's Inequality for Coarse-Grained Linear SDEs

Spectral functional calculus identifications, operator-convex and scalar-projection Loewner
matrix Jensen inequalities, Peierls-Bogoliubov trace Jensen inequalities, spectral-order
eigenvalue Jensen inequalities, and an explicit tridiagonal counterexample for symmetric positive
definite matrices over `ℝ` under standard Lean axioms.

## Main declarations

- `isHermitian_conj`, `isHermitian_cfc`, `isSymm_cfc`, `cfc_diagonal`,
  `cfc_conj_of_mul_transpose_eq_one`, `cfc_conj_orthogonal`, `cfc_orthogonal_diagonal`,
  `cfc_eq_eigenvectorUnitary`, `cfc_fromBlocks_zero`, `cfc_conj_eq_of_invariant_rows`,
  `cfc_mulVec_eigenvectorBasis`, `trace_cfc_eq_sum_eigenvalues`, `posSemidef_cfc_of_posDef`,
  `posDef_cfc_of_posDef`, `cfc_pow_nat`, `cfc_inv_of_posDef`.
- `IsPosDefOperatorConvexOn`, `IsPosDefOperatorConvexOn.map_add_le`,
  `IsPosDefOperatorConvexOn.midpoint_le`, `IsPosDefOperatorConvexOn.convexOn_Ioi`,
  `isPosDefOperatorConvexOn_inv`, `isPosDefOperatorConvexOn_sq`,
  `cfc_conj_le_of_isPosDefOperatorConvexOn`, `cfc_sqrt_conj_le_of_isPosDefOperatorConvexOn`.
- `cfc_apply_rayleigh_le`, `cfc_conj_rayleigh_le`, `cfc_conj_le_of_subsingleton`,
  `cfc_sqrt_conj_le_of_subsingleton`, `trace_cfc_conj_le_of_convexOn`.
- `posDef_eigenvaluesInc_pos`, `eigenvaluesInc_cfc_of_monotoneOn`,
  `eigenvaluesInc_cfc_of_antitoneOn`, `eigenvaluesInc_cfc_conj_le_of_monotoneOn_convexOn`,
  `eigenvaluesInc_cfc_conj_le_of_antitoneOn_convexOn`.
- `tridiagCounterexampleA`, `coordProj23`, `posDef_tridiagCounterexampleA`,
  `coordProj23_mul_transpose_self`, `isOrthogonalComplementRows_coordProj23`,
  `coordProj23_conj_apply`, `strictMonoOn_pow_three`, `convexOn_pow_three`,
  `not_loewner_jensen_pow_three`, `not_posDef_jensen_pow_three`,
  `not_isPosDefOperatorConvexOn_pow_three`, `exists_th_jensen_standing_witness`,
  `not_th_jensen_orthonormal`, `not_th_jensen_normalized`.

## Source correspondence

Corresponds to `LinearCG_MMS_accepted.tex`:
- Section 4.5, Theorem 3: orthogonal diagonal formula
  (`cfc_orthogonal_diagonal`), Hansen-Pedersen (2003) Theorem 2.1 operator-convex Loewner
  inequalities (`cfc_conj_le_of_isPosDefOperatorConvexOn`,
  `cfc_sqrt_conj_le_of_isPosDefOperatorConvexOn`), scalar `n = 1` Loewner inequalities
  (`cfc_conj_le_of_subsingleton`, `cfc_sqrt_conj_le_of_subsingleton`), Peierls-Bogoliubov trace
  inequality (`trace_cfc_conj_le_of_convexOn`), and Antezana-Massey-Stojanoff (2007)
  Proposition 5.2(1) spectral-order eigenvalue inequalities
  (`eigenvaluesInc_cfc_conj_le_of_monotoneOn_convexOn`,
  `eigenvaluesInc_cfc_conj_le_of_antitoneOn_convexOn`).
- Section 6.2, `\eqref{eq:10D_system}` (`N = 3`): `tridiagCounterexampleA`, `coordProj23`,
  `posDef_tridiagCounterexampleA`, `coordProj23_mul_transpose_self`.

## Formalization Notes

Theorem 3 (`\label{th:Jensen}`, lines 509-533) asserts `f(Φ A Φ*) ≤ Φ f(A) Φ*` in the Loewner
order for arbitrary monotone convex `f : (0, +∞) → ℝ`, citing Proposition 5.2(1) of
Antezana-Massey-Stojanoff (2007), which gives the spectral eigenvalue order (`eigenvaluesInc`).
For `n ≥ 2`, the Loewner inequality holds for operator-convex `f` (Hansen-Pedersen 2003,
Theorem 2.1) and fails for `f(x) = x^3` on `tridiagCounterexampleA` and `coordProj23`
(`not_loewner_jensen_pow_three`). See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_06535

open Matrix
open scoped MatrixOrder InnerProductSpace

/-! ### 1. Spectral Functional Calculus on Symmetric and Positive Definite Matrices -/

section SpectralCalculus

private lemma isSymm_of_isHermitian {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M.IsSymm := by
  rw [Matrix.IsSymm]
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM

private lemma isHermitian_of_isSymm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.eq

private lemma posDef_isUnit_det' {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : M.PosDef) : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit

private lemma eigenvectorUnitary_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ) * (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2

private lemma transpose_eigenvectorUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix ι ι ℝ) = 1 := by
  simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2

private lemma spectral_theorem_real {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
    hA.spectral_theorem

/-- Congruence `Φ * A * Φᵀ` preserves `Matrix.IsHermitian` over `ℝ`. -/
theorem isHermitian_conj {ι κ : Type*} [Fintype ι] (Φ : Matrix κ ι ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) : (Φ * A * Φᵀ).IsHermitian :=
  isHermitian_of_isSymm (isSymm_conj Φ (isSymm_of_isHermitian hA))

/-- Continuous functional calculus `cfc f A` of any real square matrix is Hermitian. -/
theorem isHermitian_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (A : Matrix ι ι ℝ) : (cfc f A).IsHermitian := cfc_predicate f A

/-- Continuous functional calculus `cfc f A` of any real square matrix is symmetric. -/
theorem isSymm_cfc {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (A : Matrix ι ι ℝ) : (cfc f A).IsSymm := isSymm_of_isHermitian (isHermitian_cfc f A)

/-- Continuous functional calculus on a real diagonal matrix acts entrywise on the diagonal. -/
theorem cfc_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (Matrix.diagonal d) = Matrix.diagonal (f ∘ d) := by
  set D : Matrix ι ι ℝ := Matrix.diagonal d
  have hD : IsSelfAdjoint D := isHermitian_of_isSymm (Matrix.isSymm_diagonal d)
  have hmem : ∀ i : ι, d i ∈ spectrum ℝ D := fun i ↦ by rw [spectrum_diagonal]; exact ⟨i, rfl⟩
  let φ : C(spectrum ℝ D, ℝ) →⋆ₐ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun g ↦ Matrix.diagonal fun i ↦ g ⟨d i, hmem i⟩
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp [Matrix.diagonal_mul_diagonal]
      map_zero' := by simp
      map_add' := fun g₁ g₂ ↦ by simp [Matrix.diagonal_add]
      commutes' := fun r ↦ by
        ext i j; by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one]
      map_star' := fun g ↦ by simp [star_eq_conjTranspose] }
  have hφ_cont : Continuous φ := by
    change Continuous fun g : C(spectrum ℝ D, ℝ) ↦ Matrix.diagonal fun i ↦ g ⟨d i, hmem i⟩
    fun_prop
  have hf_cont : ContinuousOn f (spectrum ℝ D) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  rw [cfc_apply f D hD hf_cont, cfcHom_eq_of_continuous_of_map_id hD φ hφ_cont rfl]; rfl

/-- Two-sided orthogonal conjugation `U * A * Uᵀ` (`U * Uᵀ = 1`, `Uᵀ * U = 1`) commutes with
`cfc f` on Hermitian matrices. -/
theorem cfc_conj_of_mul_transpose_eq_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {U : Matrix κ ι ℝ} (hU₁ : U * Uᵀ = 1) (hU₂ : Uᵀ * U = 1)
    (f : ℝ → ℝ) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    cfc f (U * A * Uᵀ) = U * cfc f A * Uᵀ := by
  let φ : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix κ κ ℝ :=
    { toFun := fun X ↦ U * X * Uᵀ
      map_one' := by rw [Matrix.mul_one, hU₁]
      map_mul' := fun X Y ↦ by
        calc U * (X * Y) * Uᵀ = U * X * (Uᵀ * U) * Y * Uᵀ := by
              rw [hU₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (U * X * Uᵀ) * (U * Y * Uᵀ) := by simp only [Matrix.mul_assoc]
      map_zero' := by simp
      map_add' := fun X Y ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, hU₁]
      map_star' := fun X ↦ by simp [star_eq_conjTranspose, Matrix.transpose_mul, Matrix.mul_assoc] }
  have hφ_cont : Continuous φ :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hf_cont : ContinuousOn f (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]; fun_prop
  exact (φ.map_cfc f A hf_cont hφ_cont hA (isHermitian_conj U hA)).symm

/-- Square orthogonal conjugation `Q * A * Qᵀ` (`Q * Qᵀ = 1`) commutes with `cfc f` on
Hermitian matrices. -/
theorem cfc_conj_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q * Qᵀ = 1) (f : ℝ → ℝ) {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    cfc f (Q * A * Qᵀ) = Q * cfc f A * Qᵀ :=
  cfc_conj_of_mul_transpose_eq_one hQ (mul_eq_one_comm.mp hQ) f hA

/-- Spectral functional calculus formula `cfc f (Q * diagonal d * Qᵀ) = Q * diagonal (f ∘ d) * Qᵀ`
for any orthogonal matrix `Q` (`Q * Qᵀ = 1`) and real diagonal entries `d`. -/
theorem cfc_orthogonal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}
    (hQ : Q * Qᵀ = 1) (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (Q * Matrix.diagonal d * Qᵀ) = Q * Matrix.diagonal (f ∘ d) * Qᵀ := by
  rw [cfc_conj_orthogonal hQ f (isHermitian_of_isSymm (Matrix.isSymm_diagonal d)), cfc_diagonal]

/-- Spectral diagonalization of `cfc f A` via `hA.eigenvectorUnitary`. -/
theorem cfc_eq_eigenvectorUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℝ) * Matrix.diagonal (f ∘ hA.eigenvalues) *
      (hA.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
  simpa [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    Function.comp_def] using hA.cfc_eq f

/-- Continuous functional calculus distributes across block-diagonal Hermitian matrices. -/
theorem cfc_fromBlocks_zero {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] (f : ℝ → ℝ) {M₁ : Matrix κ κ ℝ} {M₂ : Matrix μ μ ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    cfc f (Matrix.fromBlocks M₁ 0 0 M₂) = Matrix.fromBlocks (cfc f M₁) 0 0 (cfc f M₂) := by
  let U₁ : Matrix κ κ ℝ := hM₁.eigenvectorUnitary
  let U₂ : Matrix μ μ ℝ := hM₂.eigenvectorUnitary
  let U : Matrix (κ ⊕ μ) (κ ⊕ μ) ℝ := Matrix.fromBlocks U₁ 0 0 U₂
  have hU : U * Uᵀ = 1 := by
    dsimp only [U, U₁, U₂]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    simp [eigenvectorUnitary_mul_transpose hM₁, eigenvectorUnitary_mul_transpose hM₂,
      Matrix.fromBlocks_one]
  have hblk : Matrix.fromBlocks M₁ 0 0 M₂ =
      U * Matrix.diagonal (Sum.elim hM₁.eigenvalues hM₂.eigenvalues) * Uᵀ := by
    rw [← Matrix.fromBlocks_diagonal]
    dsimp only [U, U₁, U₂]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1; exacts [spectral_theorem_real hM₁, spectral_theorem_real hM₂]
  have hcomp : f ∘ Sum.elim hM₁.eigenvalues hM₂.eigenvalues =
      Sum.elim (f ∘ hM₁.eigenvalues) (f ∘ hM₂.eigenvalues) := by ext (i | j) <;> rfl
  rw [hblk, cfc_orthogonal_diagonal hU, hcomp, ← Matrix.fromBlocks_diagonal]
  dsimp only [U, U₁, U₂]
  simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · exact (cfc_eq_eigenvectorUnitary f hM₁).symm
  · exact (cfc_eq_eigenvectorUnitary f hM₂).symm

/-- When the row space of an orthonormal-row matrix `Φ` is `A`-invariant
(`Φ * A = (Φ * A * Φᵀ) * Φ`), coarse-graining commutes exactly with `cfc f`. -/
theorem cfc_conj_eq_of_invariant_rows {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hA : A.IsHermitian) (hΦ : Φ * Φᵀ = 1) (hinv : Φ * A = (Φ * A * Φᵀ) * Φ) (f : ℝ → ℝ) :
    cfc f (Φ * A * Φᵀ) = Φ * cfc f A * Φᵀ := by
  obtain ⟨Ψ, hΦΨ⟩ := exists_orthogonalComplementRows_fintype hΦ
  obtain ⟨_, hΨ, hΦΨ₀, _⟩ := isOrthogonalComplementRows_iff.mp hΦΨ
  let U := Matrix.fromRows Φ Ψ
  have hα : cgCoupling A Φ Ψ = 0 := by
    rw [cgCoupling_def, hinv, Matrix.mul_assoc, hΦΨ₀, Matrix.mul_zero]
  have hdecomp : U * A * Uᵀ = Matrix.fromBlocks (Φ * A * Φᵀ) 0 0 (Ψ * A * Ψᵀ) := by
    simpa [U, cgDirectDrift_def, cgOrthDrift_def, hα] using
      fromRows_mul_mul_transpose_fromRows Φ Ψ (isSymm_of_isHermitian hA)
  have hcfcU : U * cfc f A * Uᵀ =
      Matrix.fromBlocks (cfc f (Φ * A * Φᵀ)) 0 0 (cfc f (Ψ * A * Ψᵀ)) := by
    rw [← cfc_conj_of_mul_transpose_eq_one (fromRows_mul_transpose_fromRows hΦΨ)
        (transpose_fromRows_mul_fromRows hΦΨ) f hA, hdecomp,
      cfc_fromBlocks_zero f (isHermitian_conj Φ hA) (isHermitian_conj Ψ hA)]
  let E₁ : Matrix κ (κ ⊕ Fin (Fintype.card ι - Fintype.card κ)) ℝ := Matrix.fromCols 1 0
  have hE₁U : E₁ * U = Φ := by simp [E₁, U, Matrix.fromCols_mul_fromRows]
  calc cfc f (Φ * A * Φᵀ)
      = E₁ * Matrix.fromBlocks (cfc f (Φ * A * Φᵀ)) 0 0 (cfc f (Ψ * A * Ψᵀ)) * E₁ᵀ := by
        simp [E₁, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromBlocks,
          Matrix.fromCols_mul_fromRows]
    _ = (E₁ * U) * cfc f A * (E₁ * U)ᵀ := by
        rw [← hcfcU, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Φ * cfc f A * Φᵀ := by rw [hE₁U]

/-- Action of `cfc f A` on the eigenvectors `hA.eigenvectorBasis j` of a Hermitian matrix `A`. -/
theorem cfc_mulVec_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (j : ι) :
    cfc f A *ᵥ ⇑(hA.eigenvectorBasis j) = f (hA.eigenvalues j) • ⇑(hA.eigenvectorBasis j) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hA.star_eigenvectorUnitary_mulVec j]
  simp only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq, Matrix.diagonal_mulVec_single,
    mul_one]
  have hsingle : Pi.single j (f (hA.eigenvalues j)) =
      f (hA.eigenvalues j) • Pi.single j (1 : ℝ) := by
    ext i; by_cases hij : i = j <;> simp [hij]
  rw [hsingle, Matrix.mulVec_smul, hA.eigenvectorUnitary_mulVec j]

/-- Trace of `cfc f A` equals the sum of `f` evaluated at the eigenvalues of `A`. -/
theorem trace_cfc_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (cfc f A).trace = ∑ j : ι, f (hA.eigenvalues j) := by
  rw [cfc_eq_eigenvectorUnitary f hA, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    transpose_eigenvectorUnitary_mul hA, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

/-- If `A` is positive definite and `f` is nonnegative on `(0, +∞)`, then `cfc f A` is positive
semidefinite. -/
theorem posSemidef_cfc_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) :
    (cfc f A).PosSemidef := by
  rw [cfc_eq_eigenvectorUnitary f hA.isHermitian]
  exact posSemidef_conj _ (Matrix.PosSemidef.diagonal fun i ↦ hf _ (hA.eigenvalues_pos i))

/-- If `A` is positive definite and `f` is strictly positive on `(0, +∞)`, then `cfc f A` is
positive definite. -/
theorem posDef_cfc_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < f x) :
    (cfc f A).PosDef := by
  rw [cfc_eq_eigenvectorUnitary f hA.isHermitian]
  exact posDef_conj_of_mul_transpose_eq_one (eigenvectorUnitary_mul_transpose hA.isHermitian)
    (Matrix.PosDef.diagonal fun i ↦ hf _ (hA.eigenvalues_pos i))

/-- Continuous functional calculus of `x ↦ x ^ k` on a Hermitian matrix equals `A ^ k`. -/
theorem cfc_pow_nat {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (k : ℕ) : cfc (fun x : ℝ ↦ x ^ k) A = A ^ k :=
  cfc_pow_id A k hA

/-- Continuous functional calculus of `x ↦ x⁻¹` on a positive definite matrix equals `A⁻¹`. -/
theorem cfc_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : cfc (fun x : ℝ ↦ x⁻¹) A = A⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [cfc_eq_eigenvectorUnitary _ hA.isHermitian]
  conv_lhs => arg 2; rw [spectral_theorem_real hA.isHermitian]
  have hdiag : Matrix.diagonal ((fun x : ℝ ↦ x⁻¹) ∘ hA.isHermitian.eigenvalues) *
      Matrix.diagonal hA.isHermitian.eigenvalues = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; exact inv_mul_cancel₀ (hA.eigenvalues_pos i).ne'
  calc _ = (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ) *
          (Matrix.diagonal ((fun x : ℝ ↦ x⁻¹) ∘ hA.isHermitian.eigenvalues) *
            ((hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *
              (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)) *
            Matrix.diagonal hA.isHermitian.eigenvalues) *
          (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [transpose_eigenvectorUnitary_mul hA.isHermitian, Matrix.mul_one, hdiag,
          Matrix.mul_one, eigenvectorUnitary_mul_transpose hA.isHermitian]

end SpectralCalculus

/-! ### 2. Operator-Convex Loewner Matrix Jensen Inequality (Hansen-Pedersen) -/

section OperatorConvexJensen

/-- Operator convexity of `f : ℝ → ℝ` on the cone of real symmetric positive definite matrices of
every finite dimension `k`. -/
def IsPosDefOperatorConvexOn (f : ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) ⦃X Y : Matrix (Fin k) (Fin k) ℝ⦄, X.PosDef → Y.PosDef →
    ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      cfc f ((1 - t) • X + t • Y) ≤ (1 - t) • cfc f X + t • cfc f Y

/-- Definitional expansion of `IsPosDefOperatorConvexOn`. -/
theorem isPosDefOperatorConvexOn_def (f : ℝ → ℝ) :
    IsPosDefOperatorConvexOn f =
      (∀ (k : ℕ) ⦃X Y : Matrix (Fin k) (Fin k) ℝ⦄, X.PosDef → Y.PosDef →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          cfc f ((1 - t) • X + t • Y) ≤ (1 - t) • cfc f X + t • cfc f Y) := by rfl

/-- Characterization of `IsPosDefOperatorConvexOn`. -/
@[simp] theorem isPosDefOperatorConvexOn_iff {f : ℝ → ℝ} :
    IsPosDefOperatorConvexOn f ↔
      ∀ (k : ℕ) ⦃X Y : Matrix (Fin k) (Fin k) ℝ⦄, X.PosDef → Y.PosDef →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          cfc f ((1 - t) • X + t • Y) ≤ (1 - t) • cfc f X + t • cfc f Y := Iff.rfl

private lemma posDef_convex_comb {κ : Type*} {X Y : Matrix κ κ ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((1 - t) • X + t • Y).PosDef := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simpa using hX
  · exact (hY.smul ht0).posSemidef_add (hX.posSemidef.smul (sub_nonneg.mpr ht.2))

/-- Universe-polymorphic elimination of `IsPosDefOperatorConvexOn` over any finite index type
`κ`. -/
theorem IsPosDefOperatorConvexOn.map_add_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : ℝ → ℝ} (hf : IsPosDefOperatorConvexOn f) {X Y : Matrix κ κ ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cfc f ((1 - t) • X + t • Y) ≤ (1 - t) • cfc f X + t • cfc f Y := by
  let e := Fintype.equivFin κ
  let P : Matrix (Fin (Fintype.card κ)) κ ℝ := (1 : Matrix κ κ ℝ).submatrix e.symm (Equiv.refl κ)
  have hP₁ : P * Pᵀ = 1 := by
    dsimp only [P]; rw [Matrix.transpose_submatrix, Matrix.transpose_one,
      Matrix.submatrix_mul_equiv, Matrix.one_mul]
    ext i j; simp [Matrix.one_apply, e.symm.injective.eq_iff]
  have hP₂ : Pᵀ * P = 1 := by
    dsimp only [P]; rw [Matrix.transpose_submatrix, Matrix.transpose_one,
      Matrix.submatrix_mul_equiv, Matrix.one_mul]
    ext; rfl
  have hcomb : P * ((1 - t) • X + t • Y) * Pᵀ =
      (1 - t) • (P * X * Pᵀ) + t • (P * Y * Pᵀ) := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hfin := isPosDefOperatorConvexOn_iff.mp hf (Fintype.card κ)
    (posDef_conj_of_mul_transpose_eq_one hP₁ hX) (posDef_conj_of_mul_transpose_eq_one hP₁ hY) ht
  rw [← hcomb, cfc_conj_of_mul_transpose_eq_one hP₁ hP₂ f
      (posDef_convex_comb hX hY ht).isHermitian,
    cfc_conj_of_mul_transpose_eq_one hP₁ hP₂ f hX.isHermitian,
    cfc_conj_of_mul_transpose_eq_one hP₁ hP₂ f hY.isHermitian] at hfin
  have hconj := posSemidef_conj Pᵀ (Matrix.le_iff.mp hfin)
  rw [Matrix.transpose_transpose] at hconj
  have hsimp : ∀ M : Matrix κ κ ℝ, Pᵀ * (P * M * Pᵀ) * P = M := fun M ↦ by
    calc Pᵀ * (P * M * Pᵀ) * P = (Pᵀ * P) * M * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hP₂, Matrix.one_mul, Matrix.mul_one]
  refine Matrix.le_iff.mpr ?_
  simpa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, hsimp] using hconj

/-- Midpoint operator-convexity inequality on symmetric positive definite matrices. -/
theorem IsPosDefOperatorConvexOn.midpoint_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {f : ℝ → ℝ} (hf : IsPosDefOperatorConvexOn f) {X Y : Matrix κ κ ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) :
    cfc f ((1 / 2 : ℝ) • (X + Y)) ≤ (1 / 2 : ℝ) • (cfc f X + cfc f Y) := by
  have h := hf.map_add_le hX hY (t := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simpa only [hsub, smul_add] using h

/-- Every operator-convex function on symmetric positive definite matrices is scalar convex on
`(0, +∞)`. -/
theorem IsPosDefOperatorConvexOn.convexOn_Ioi {f : ℝ → ℝ} (hf : IsPosDefOperatorConvexOn f) :
    ConvexOn ℝ (Set.Ioi 0) f := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ x
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ ↦ y
  have hmat := isPosDefOperatorConvexOn_iff.mp hf 1
    (Matrix.PosDef.diagonal fun _ ↦ hx) (Matrix.PosDef.diagonal fun _ ↦ hy) ⟨hb, by linarith⟩
  have hcomb : (1 - b) • X + b • Y = Matrix.diagonal fun _ ↦ (1 - b) * x + b * y := by
    ext i j; fin_cases i; fin_cases j; simp [X, Y]
  rw [hcomb, cfc_diagonal, cfc_diagonal, cfc_diagonal] at hmat
  have h0 := (Matrix.le_iff.mp hmat).dotProduct_mulVec_nonneg (fun _ ↦ (1 : ℝ))
  simpa [Function.comp_def, dotProduct, Matrix.mulVec, smul_eq_mul, sub_nonneg] using h0

/-- Matrix inversion `x ↦ x⁻¹` is operator convex on positive definite matrices. -/
theorem isPosDefOperatorConvexOn_inv : IsPosDefOperatorConvexOn (fun x : ℝ ↦ x⁻¹) := by
  refine isPosDefOperatorConvexOn_iff.mpr fun k X Y hX hY t ht ↦ ?_
  rw [cfc_inv_of_posDef (posDef_convex_comb hX hY ht), cfc_inv_of_posDef hX,
    cfc_inv_of_posDef hY]
  exact Matrix.PosDef.inv_one_sub_smul_add_smul_le hX hY ht

/-- The quadratic function `x ↦ x ^ 2` is operator convex on positive definite matrices. -/
theorem isPosDefOperatorConvexOn_sq : IsPosDefOperatorConvexOn (fun x : ℝ ↦ x ^ 2) := by
  refine isPosDefOperatorConvexOn_iff.mpr fun k X Y hX hY t ht ↦ ?_
  rw [cfc_pow_nat (posDef_convex_comb hX hY ht).isHermitian 2, cfc_pow_nat hX.isHermitian 2,
    cfc_pow_nat hY.isHermitian 2]
  have hdiff : (1 - t) • X ^ 2 + t • Y ^ 2 - ((1 - t) • X + t • Y) ^ 2 =
      (t * (1 - t)) • ((X - Y) * (X - Y)ᵀ) := by
    rw [Matrix.transpose_sub, (isSymm_of_isHermitian hX.isHermitian).eq,
      (isSymm_of_isHermitian hY.isHermitian).eq, sq, sq, sq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [Matrix.le_iff, hdiff]
  have hpsd : ((X - Y) * (X - Y)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (X - Y)
  exact hpsd.smul (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))

private lemma le_of_fromBlocks_zero_le {κ μ : Type*} [Finite κ] [Finite μ]
    {M₁ N₁ : Matrix κ κ ℝ} {M₂ N₂ : Matrix μ μ ℝ}
    (h : Matrix.fromBlocks M₁ 0 0 M₂ ≤ Matrix.fromBlocks N₁ 0 0 N₂) : M₁ ≤ N₁ := by
  cases nonempty_fintype κ; cases nonempty_fintype μ; classical
  let E₁ : Matrix κ (κ ⊕ μ) ℝ := Matrix.fromCols 1 0
  have hpsd := posSemidef_conj E₁ (Matrix.le_iff.mp h)
  refine Matrix.le_iff.mpr ?_
  simpa [E₁, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_fromCols,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows] using hpsd

/-- Hansen-Pedersen Loewner-order matrix Jensen inequality for orthonormal-row coarse-graining maps:
if `f` is operator convex on positive definite matrices, `A` is symmetric positive definite, and
`Φ * Φᵀ = 1`, then `cfc f (Φ * A * Φᵀ) ≤ Φ * cfc f A * Φᵀ`. -/
theorem cfc_conj_le_of_isPosDefOperatorConvexOn {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {f : ℝ → ℝ} (hf : IsPosDefOperatorConvexOn f)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    cfc f (Φ * A * Φᵀ) ≤ Φ * cfc f A * Φᵀ := by
  obtain ⟨Ψ, hΦΨ⟩ := exists_orthogonalComplementRows_fintype hΦ
  let μ := Fin (Fintype.card ι - Fintype.card κ)
  let U : Matrix (κ ⊕ μ) ι ℝ := Matrix.fromRows Φ Ψ
  have hU₁ : U * Uᵀ = 1 := fromRows_mul_transpose_fromRows hΦΨ
  have hU₂ : Uᵀ * U = 1 := transpose_fromRows_mul_fromRows hΦΨ
  let J : Matrix (κ ⊕ μ) (κ ⊕ μ) ℝ := Matrix.fromBlocks 1 0 0 (-1)
  have hJt : Jᵀ = J := by simp [J, Matrix.fromBlocks_transpose]
  have hJJ : J * Jᵀ = 1 := by
    rw [hJt]; simp [J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hpinch : ∀ M : Matrix ι ι ℝ,
      (1 / 2 : ℝ) • (U * M * Uᵀ + J * (U * M * Uᵀ) * Jᵀ) =
        Matrix.fromBlocks (Φ * M * Φᵀ) 0 0 (Ψ * M * Ψᵀ) := fun M ↦ by
    have hU_M : U * M * Uᵀ =
        Matrix.fromBlocks (Φ * M * Φᵀ) (Φ * M * Ψᵀ) (Ψ * M * Φᵀ) (Ψ * M * Ψᵀ) := by
      rw [Matrix.fromRows_mul, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
    rw [hJt, hU_M]
    ext (i | i) (j | j) <;> simp [J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add] <;> ring
  have hW : (U * A * Uᵀ).PosDef := posDef_conj_of_mul_transpose_eq_one hU₁ hA
  have hmid := hf.midpoint_le hW (posDef_conj_of_mul_transpose_eq_one hJJ hW)
  rw [hpinch A, cfc_fromBlocks_zero f (isHermitian_conj Φ hA.isHermitian)
      (isHermitian_conj Ψ hA.isHermitian),
    cfc_conj_orthogonal hJJ f hW.isHermitian,
    cfc_conj_of_mul_transpose_eq_one hU₁ hU₂ f hA.isHermitian, hpinch (cfc f A)] at hmid
  exact le_of_fromBlocks_zero_le hmid

private lemma sqrt_conj_le_of_normalized_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {f : ℝ → ℝ} {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    (hΦ : (Φ * Φᵀ).PosDef)
    (hnorm : cfc f (cgNormalize Φ * A * (cgNormalize Φ)ᵀ) ≤
      cgNormalize Φ * cfc f A * (cgNormalize Φ)ᵀ) :
    (CFC.sqrt (Φ * Φᵀ))ᵀ *
        cfc f ((CFC.sqrt (Φ * Φᵀ))⁻¹ * Φ * A * Φᵀ * ((CFC.sqrt (Φ * Φᵀ))ᵀ)⁻¹) *
        CFC.sqrt (Φ * Φᵀ) ≤
      Φ * cfc f A * Φᵀ := by
  set S := Φ * Φᵀ; set R := CFC.sqrt S
  have hRpd : R.PosDef :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).posDef_iff_isUnit.mpr
      (hΦ.isStrictlyPositive.isUnit_cfcSqrt S)
  have hRunit : IsUnit R.det := posDef_isUnit_det' hRpd
  have hRsymm : Rᵀ = R := (isSymm_of_isHermitian hRpd.isHermitian).eq
  have harg : (CFC.sqrt (Φ * Φᵀ))⁻¹ * Φ * A * Φᵀ * ((CFC.sqrt (Φ * Φᵀ))ᵀ)⁻¹ =
      cgNormalize Φ * A * (cgNormalize Φ)ᵀ := by
    rw [cgNormalize_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
  have hrhs : Rᵀ * (cgNormalize Φ * cfc f A * (cgNormalize Φ)ᵀ) * R = Φ * cfc f A * Φᵀ := by
    rw [cgNormalize_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hRsymm]
    calc R * (R⁻¹ * Φ * cfc f A * (Φᵀ * R⁻¹)) * R
        = (R * R⁻¹) * (Φ * cfc f A * Φᵀ) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
      _ = Φ * cfc f A * Φᵀ := by
        rw [Matrix.mul_nonsing_inv R hRunit, Matrix.nonsing_inv_mul R hRunit,
          Matrix.one_mul, Matrix.mul_one]
  rw [harg, ← hrhs]
  have hpsd := posSemidef_conj Rᵀ (Matrix.le_iff.mp hnorm)
  rw [Matrix.transpose_transpose] at hpsd
  exact Matrix.le_iff.mpr (by simpa only [Matrix.mul_sub, Matrix.sub_mul] using hpsd)

/-- Normalized Hansen-Pedersen Loewner-order matrix Jensen inequality for full-row-rank `Φ`:
with `Σ = CFC.sqrt (Φ * Φᵀ)`, if `f` is operator convex on positive definite matrices, `A` is
positive definite, and `Φ * Φᵀ` is positive definite, then
`Σᵀ * cfc f (Σ⁻¹ * Φ * A * Φᵀ * (Σᵀ)⁻¹) * Σ ≤ Φ * cfc f A * Φᵀ`. -/
theorem cfc_sqrt_conj_le_of_isPosDefOperatorConvexOn {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {f : ℝ → ℝ} (hf : IsPosDefOperatorConvexOn f)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : (Φ * Φᵀ).PosDef) :
    (CFC.sqrt (Φ * Φᵀ))ᵀ *
        cfc f ((CFC.sqrt (Φ * Φᵀ))⁻¹ * Φ * A * Φᵀ * ((CFC.sqrt (Φ * Φᵀ))ᵀ)⁻¹) *
        CFC.sqrt (Φ * Φᵀ) ≤
      Φ * cfc f A * Φᵀ :=
  sqrt_conj_le_of_normalized_le hΦ
    (cfc_conj_le_of_isPosDefOperatorConvexOn hf hA (cgNormalize_mul_transpose_self hΦ))

end OperatorConvexJensen

/-! ### 3. Rayleigh-Quotient, Scalar Coarse-Graining, and Trace Jensen Inequalities -/

section RayleighScalarTraceJensen

private lemma dotProduct_mulVec_eq_sum_of_eigenvectorBasis {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A M : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ : ι → ℝ}
    (hM : ∀ j : ι, M *ᵥ ⇑(hA.eigenvectorBasis j) = μ j • ⇑(hA.eigenvectorBasis j))
    (x : ι → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = ∑ j : ι, (hA.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 * μ j := by
  let b := hA.eigenvectorBasis; let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hMb : ∀ j : ι, M.toEuclideanLin (b j) = μ j • b j := fun j ↦ by
    ext i; simpa [Matrix.toLpLin_apply] using congrFun (hM j) i
  have hMv : M.toEuclideanLin v = ∑ j : ι, (b.repr v j * μ j) • b j := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, hMb j, smul_smul]
  have hinner : ⟪v, M.toEuclideanLin v⟫_ℝ = x ⬝ᵥ (M *ᵥ x) := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [← hinner, hMv, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, real_inner_comm, b.repr_apply_apply]; ring

/-- Scalar Rayleigh-quotient Jensen inequality: for positive definite `A`, convex `f` on `(0, +∞)`,
and any unit vector `x` (`x ⬝ᵥ x = 1`), `x ⬝ᵥ (A *ᵥ x) > 0` and
`f (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (cfc f A *ᵥ x)`. -/
theorem cfc_apply_rayleigh_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) {x : ι → ℝ}
    (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (A *ᵥ x) ∈ Set.Ioi (0 : ℝ) ∧ f (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (cfc f A *ᵥ x) := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hx; norm_num at hx
  have hpos : 0 < x ⬝ᵥ (A *ᵥ x) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hx_ne
  refine ⟨Set.mem_Ioi.mpr hpos, ?_⟩
  let b := hA.isHermitian.eigenvectorBasis; let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let w : ι → ℝ := fun j ↦ (b.repr v j) ^ 2
  have hw1 : ∑ j ∈ Finset.univ, w j = 1 := by
    have hnorm : ⟪b.repr v, b.repr v⟫_ℝ = ⟪v, v⟫_ℝ := b.repr.inner_map_map v v
    have hvv : ⟪v, v⟫_ℝ = x ⬝ᵥ x := by rw [PiLp.inner_apply]; simp [v, dotProduct, sq]
    have hrr : ⟪b.repr v, b.repr v⟫_ℝ = ∑ j : ι, w j := by rw [PiLp.inner_apply]; simp [w, sq]
    linarith
  have hjensen := hf.map_sum_le (fun j _ ↦ sq_nonneg _) hw1 fun j _ ↦ hA.eigenvalues_pos j
  rw [dotProduct_mulVec_eq_sum_of_eigenvectorBasis hA.isHermitian
      hA.isHermitian.mulVec_eigenvectorBasis x,
    dotProduct_mulVec_eq_sum_of_eigenvectorBasis hA.isHermitian
      (cfc_mulVec_eigenvectorBasis f hA.isHermitian) x]
  simpa only [w, smul_eq_mul] using hjensen

/-- Coarse-grained Rayleigh-quotient Jensen inequality: for positive definite `A`, `Φ * Φᵀ = 1`,
convex `f` on `(0, +∞)`, and any unit vector `u : κ → ℝ`, `u ⬝ᵥ ((Φ * A * Φᵀ) *ᵥ u) > 0` and
`f (u ⬝ᵥ ((Φ * A * Φᵀ) *ᵥ u)) ≤ u ⬝ᵥ ((Φ * cfc f A * Φᵀ) *ᵥ u)`. -/
theorem cfc_conj_rayleigh_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) {u : κ → ℝ} (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ ((Φ * A * Φᵀ) *ᵥ u) ∈ Set.Ioi (0 : ℝ) ∧
      f (u ⬝ᵥ ((Φ * A * Φᵀ) *ᵥ u)) ≤ u ⬝ᵥ ((Φ * cfc f A * Φᵀ) *ᵥ u) := by
  let x : ι → ℝ := Φᵀ *ᵥ u
  have hquad : ∀ M : Matrix ι ι ℝ, x ⬝ᵥ (M *ᵥ x) = u ⬝ᵥ ((Φ * M * Φᵀ) *ᵥ u) := fun M ↦ by
    calc (Φᵀ *ᵥ u) ⬝ᵥ (M *ᵥ (Φᵀ *ᵥ u))
        = (u ᵥ* Φ) ⬝ᵥ (M *ᵥ (Φᵀ *ᵥ u)) := by conv_lhs => arg 1; rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (Φ *ᵥ (M *ᵥ (Φᵀ *ᵥ u))) := (Matrix.dotProduct_mulVec u Φ _).symm
      _ = u ⬝ᵥ ((Φ * M * Φᵀ) *ᵥ u) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hx : x ⬝ᵥ x = 1 := by
    calc x ⬝ᵥ x = x ⬝ᵥ (1 *ᵥ x) := by rw [Matrix.one_mulVec]
      _ = u ⬝ᵥ ((Φ * 1 * Φᵀ) *ᵥ u) := hquad 1
      _ = 1 := by rw [Matrix.mul_one, hΦ, Matrix.one_mulVec, hu]
  simpa only [hquad A, hquad (cfc f A)] using cfc_apply_rayleigh_le hA hf hx

/-- Scalar coarse-graining (`[Subsingleton κ]`) Loewner-order matrix Jensen inequality: for any
scalar convex function `f` on `(0, +∞)`, symmetric positive definite `A`, and `Φ * Φᵀ = 1`,
`cfc f (Φ * A * Φᵀ) ≤ Φ * cfc f A * Φᵀ` holds without requiring operator convexity. -/
theorem cfc_conj_le_of_subsingleton {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Subsingleton κ] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    cfc f (Φ * A * Φᵀ) ≤ Φ * cfc f A * Φᵀ := by
  by_cases hne : Nonempty κ
  · obtain ⟨k₀⟩ := hne
    have huniv : (Finset.univ : Finset κ) = {k₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ k₀, fun k _ ↦ Subsingleton.elim k k₀⟩
    let u : κ → ℝ := fun _ ↦ 1
    have hu : u ⬝ᵥ u = 1 := by simp [u, dotProduct, huniv]
    have hquad_entry : ∀ M : Matrix κ κ ℝ, u ⬝ᵥ (M *ᵥ u) = M k₀ k₀ := fun M ↦ by
      simp [u, dotProduct, Matrix.mulVec, huniv]
    have hray := (cfc_conj_rayleigh_le hA hΦ hf hu).2
    rw [hquad_entry, hquad_entry] at hray
    have hdiag_eq : Φ * A * Φᵀ = Matrix.diagonal (fun _ : κ ↦ (Φ * A * Φᵀ) k₀ k₀) := by
      ext i j; rw [Subsingleton.elim i k₀, Subsingleton.elim j k₀]; simp
    have hcfc_entry : cfc f (Φ * A * Φᵀ) =
        Matrix.diagonal (fun _ : κ ↦ f ((Φ * A * Φᵀ) k₀ k₀)) := by
      conv_lhs => rw [hdiag_eq]
      rw [cfc_diagonal]; rfl
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_conj Φ (isHermitian_cfc f A)).sub (isHermitian_cfc f (Φ * A * Φᵀ))) fun v ↦ ?_
    rw [star_trivial]
    have hv : v ⬝ᵥ ((Φ * cfc f A * Φᵀ - cfc f (Φ * A * Φᵀ)) *ᵥ v) =
        (v k₀) ^ 2 * ((Φ * cfc f A * Φᵀ) k₀ k₀ - f ((Φ * A * Φᵀ) k₀ k₀)) := by
      rw [hcfc_entry]; simp [dotProduct, Matrix.mulVec, huniv, sq]; ring
    rw [hv]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hray)
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    exact Subsingleton.elim (cfc f (Φ * A * Φᵀ)) (Φ * cfc f A * Φᵀ) ▸ le_rfl

/-- Normalized scalar coarse-graining (`[Subsingleton κ]`) Loewner-order matrix Jensen inequality
with `Σ = CFC.sqrt (Φ * Φᵀ)` for arbitrary scalar convex `f` on `(0, +∞)`. -/
theorem cfc_sqrt_conj_le_of_subsingleton {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Subsingleton κ] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : (Φ * Φᵀ).PosDef) :
    (CFC.sqrt (Φ * Φᵀ))ᵀ *
        cfc f ((CFC.sqrt (Φ * Φᵀ))⁻¹ * Φ * A * Φᵀ * ((CFC.sqrt (Φ * Φᵀ))ᵀ)⁻¹) *
        CFC.sqrt (Φ * Φᵀ) ≤
      Φ * cfc f A * Φᵀ :=
  sqrt_conj_le_of_normalized_le hΦ
    (cfc_conj_le_of_subsingleton hf hA (cgNormalize_mul_transpose_self hΦ))

/-- Peierls-Bogoliubov trace matrix Jensen inequality: for any scalar convex `f` on `(0, +∞)`,
symmetric positive definite `A`, and `Φ * Φᵀ = 1`,
`(cfc f (Φ * A * Φᵀ)).trace ≤ (Φ * cfc f A * Φᵀ).trace`. -/
theorem trace_cfc_conj_le_of_convexOn {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) {A : Matrix ι ι ℝ}
    {Φ : Matrix κ ι ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) :
    (cfc f (Φ * A * Φᵀ)).trace ≤ (Φ * cfc f A * Φᵀ).trace := by
  let M := Φ * A * Φᵀ; let N := Φ * cfc f A * Φᵀ
  have hM : M.PosDef := posDef_conj_of_mul_transpose_eq_one hΦ hA
  let b := hM.isHermitian.eigenvectorBasis
  let U : Matrix κ κ ℝ := hM.isHermitian.eigenvectorUnitary
  have hunit : ∀ k : κ, (b k).ofLp ⬝ᵥ (b k).ofLp = 1 := fun k ↦ by
    calc (b k).ofLp ⬝ᵥ (b k).ofLp = ⟪b k, b k⟫_ℝ := by rw [PiLp.inner_apply]; simp [dotProduct, sq]
      _ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
  have hterm : ∀ k : κ, f (hM.isHermitian.eigenvalues k) ≤ (b k).ofLp ⬝ᵥ (N *ᵥ (b k).ofLp) :=
    fun k ↦ by
      rw [show hM.isHermitian.eigenvalues k = (b k).ofLp ⬝ᵥ (M *ᵥ (b k).ofLp) from
        by simpa [b] using hM.isHermitian.eigenvalues_eq k]
      exact (cfc_conj_rayleigh_le hA hΦ hf (hunit k)).2
  have hsum_N : ∑ k : κ, (b k).ofLp ⬝ᵥ (N *ᵥ (b k).ofLp) = N.trace := by
    have hentry : ∀ k : κ, (b k).ofLp ⬝ᵥ (N *ᵥ (b k).ofLp) = (Uᵀ * N * U) k k := fun k ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, U,
        hM.isHermitian.eigenvectorUnitary_apply, b, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    calc ∑ k : κ, (b k).ofLp ⬝ᵥ (N *ᵥ (b k).ofLp) = (Uᵀ * N * U).trace := by
          simp [Matrix.trace, hentry]
      _ = (U * Uᵀ * N).trace := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      _ = N.trace := by rw [eigenvectorUnitary_mul_transpose hM.isHermitian, Matrix.one_mul]
  rw [trace_cfc_eq_sum_eigenvalues f hM.isHermitian, ← hsum_N]
  exact Finset.sum_le_sum fun k _ ↦ hterm k

end RayleighScalarTraceJensen

/-! ### 4. Antezana-Massey-Stojanoff Spectral-Order Matrix Jensen Inequalities -/

section SpectralOrderJensen

/-- Every ascending eigenvalue `eigenvaluesInc k` of a positive definite matrix is strictly
positive. -/
theorem posDef_eigenvaluesInc_pos {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℝ}
    (hM : M.PosDef) (k : Fin (Fintype.card κ)) : 0 < hM.isHermitian.eigenvaluesInc k := by
  let σ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card κ))
  rw [Matrix.IsHermitian.eigenvaluesInc_def, ← hM.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hM.eigenvalues_pos (σ k.rev)

/-- For a positive definite matrix `M` and `f` monotone on `(0, +∞)`, the ascending eigenvalues of
`cfc f M` satisfy `(isHermitian_cfc f M).eigenvaluesInc k = f (hM.isHermitian.eigenvaluesInc k)`. -/
theorem eigenvaluesInc_cfc_of_monotoneOn {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.PosDef) {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ioi 0))
    (k : Fin (Fintype.card κ)) :
    (isHermitian_cfc f M).eigenvaluesInc k = f (hM.isHermitian.eigenvaluesInc k) := by
  let σ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card κ))
  let w := hM.isHermitian.eigenvectorBasis.reindex σ.symm
  let μ : Fin (Fintype.card κ) → ℝ := fun r ↦ f (hM.isHermitian.eigenvalues₀ r)
  have hμ : Antitone μ := fun r₁ r₂ hr ↦ hf
    (by simpa [Matrix.IsHermitian.eigenvaluesInc_def] using posDef_eigenvaluesInc_pos hM r₂.rev)
    (by simpa [Matrix.IsHermitian.eigenvaluesInc_def] using posDef_eigenvaluesInc_pos hM r₁.rev)
    (hM.isHermitian.eigenvalues₀_antitone hr)
  have hw : ∀ r, (cfc f M).toEuclideanLin (w r) = μ r • w r := fun r ↦ by
    ext i; simpa [w, μ, σ, hM.isHermitian.eigenvalues_apply_equivOfCardEq, Matrix.toLpLin_apply]
      using congrFun (cfc_mulVec_eigenvectorBasis f hM.isHermitian (σ r)) i
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_cfc f M))
    finrank_euclideanSpace w hμ hw
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀, μ] using
    congrFun heq k.rev

/-- For a positive definite matrix `M` and `g` antitone on `(0, +∞)`, the ascending eigenvalues of
`cfc g M` satisfy
`(isHermitian_cfc g M).eigenvaluesInc k = g (hM.isHermitian.eigenvaluesInc k.rev)`. -/
theorem eigenvaluesInc_cfc_of_antitoneOn {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.PosDef) {g : ℝ → ℝ} (hg : AntitoneOn g (Set.Ioi 0))
    (k : Fin (Fintype.card κ)) :
    (isHermitian_cfc g M).eigenvaluesInc k = g (hM.isHermitian.eigenvaluesInc k.rev) := by
  let σ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card κ))
  let w := (hM.isHermitian.eigenvectorBasis.reindex σ.symm).reindex Fin.revPerm
  let μ : Fin (Fintype.card κ) → ℝ := fun r ↦ g (hM.isHermitian.eigenvaluesInc r)
  have hμ : Antitone μ := fun r₁ r₂ hr ↦ hg (posDef_eigenvaluesInc_pos hM r₁)
    (posDef_eigenvaluesInc_pos hM r₂) (hM.isHermitian.eigenvaluesInc_mono hr)
  have hw : ∀ r, (cfc g M).toEuclideanLin (w r) = μ r • w r := fun r ↦ by
    ext i; simpa [w, μ, σ, Matrix.IsHermitian.eigenvaluesInc_def,
      hM.isHermitian.eigenvalues_apply_equivOfCardEq, Matrix.toLpLin_apply]
      using congrFun (cfc_mulVec_eigenvectorBasis g hM.isHermitian (σ r.rev)) i
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_cfc g M))
    finrank_euclideanSpace w hμ hw
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀, μ] using
    congrFun heq k.rev

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℝ) (u : EuclideanSpace ℝ κ) :
    ⟪M.toEuclideanLin u, u⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct]

private lemma dotProduct_ofLp_eq_one_of_norm_eq_one {κ : Type*} [Fintype κ]
    {u : EuclideanSpace ℝ κ} (hu : ‖u‖ = 1) : u.ofLp ⬝ᵥ u.ofLp = 1 := by
  calc u.ofLp ⬝ᵥ u.ofLp = ⟪u, u⟫_ℝ := by rw [PiLp.inner_apply]; simp [dotProduct, sq]
    _ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]

/-- Spectral-order matrix Jensen inequality for monotone convex functions: if `A` is positive
definite, `Φ * Φᵀ = 1`, and `f` is monotone and convex on `(0, +∞)`, then every ascending
eigenvalue of `cfc f (Φ * A * Φᵀ)` is bounded above by the corresponding ascending eigenvalue of
`Φ * cfc f A * Φᵀ`. -/
theorem eigenvaluesInc_cfc_conj_le_of_monotoneOn_convexOn {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    {f : ℝ → ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hf_mono : MonotoneOn f (Set.Ioi 0))
    (hf_conv : ConvexOn ℝ (Set.Ioi 0) f) (k : Fin (Fintype.card κ)) :
    (isHermitian_cfc f (Φ * A * Φᵀ)).eigenvaluesInc k ≤
      (isHermitian_conj Φ (isHermitian_cfc f A)).eigenvaluesInc k := by
  let M := Φ * A * Φᵀ; let N := Φ * cfc f A * Φᵀ
  have hM : M.PosDef := posDef_conj_of_mul_transpose_eq_one hΦ hA
  have hN : N.IsHermitian := isHermitian_conj Φ (isHermitian_cfc f A)
  obtain ⟨V, hVdim, hVlow⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
    ).exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k.rev
  obtain ⟨u, huV, hu1, hule⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hN
    ).exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k.rev V hVdim
  obtain ⟨huM_pos, hray⟩ :=
    cfc_conj_rayleigh_le hA hΦ hf_conv (dotProduct_ofLp_eq_one_of_norm_eq_one hu1)
  have hlow : hM.isHermitian.eigenvaluesInc k ≤ u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
    simpa only [RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct_mulVec,
      Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀] using hVlow u huV hu1
  have hhigh : u.ofLp ⬝ᵥ (N *ᵥ u.ofLp) ≤ hN.eigenvaluesInc k := by
    simpa only [RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct_mulVec,
      Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀] using hule
  rw [eigenvaluesInc_cfc_of_monotoneOn hM hf_mono k]
  exact (hf_mono (posDef_eigenvaluesInc_pos hM k) huM_pos hlow).trans (hray.trans hhigh)

/-- Spectral-order matrix Jensen inequality for antitone convex functions: if `A` is positive
definite, `Φ * Φᵀ = 1`, and `g` is antitone and convex on `(0, +∞)`, then every ascending
eigenvalue of `cfc g (Φ * A * Φᵀ)` is bounded above by the corresponding ascending eigenvalue of
`Φ * cfc g A * Φᵀ`. -/
theorem eigenvaluesInc_cfc_conj_le_of_antitoneOn_convexOn {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {Φ : Matrix κ ι ℝ}
    {g : ℝ → ℝ} (hA : A.PosDef) (hΦ : Φ * Φᵀ = 1) (hg_anti : AntitoneOn g (Set.Ioi 0))
    (hg_conv : ConvexOn ℝ (Set.Ioi 0) g) (k : Fin (Fintype.card κ)) :
    (isHermitian_cfc g (Φ * A * Φᵀ)).eigenvaluesInc k ≤
      (isHermitian_conj Φ (isHermitian_cfc g A)).eigenvaluesInc k := by
  let M := Φ * A * Φᵀ; let N := Φ * cfc g A * Φᵀ
  have hM : M.PosDef := posDef_conj_of_mul_transpose_eq_one hΦ hA
  have hN : N.IsHermitian := isHermitian_conj Φ (isHermitian_cfc g A)
  obtain ⟨V, hVdim, hVlow⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian.neg
    ).exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k.rev
  obtain ⟨u, huV, hu1, hule⟩ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hN
    ).exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k.rev V hVdim
  obtain ⟨huM_pos, hray⟩ :=
    cfc_conj_rayleigh_le hA hΦ hg_conv (dotProduct_ofLp_eq_one_of_norm_eq_one hu1)
  have hupM : u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) ≤ hM.isHermitian.eigenvaluesInc k.rev := by
    have hneg : hM.isHermitian.neg.eigenvalues₀ k.rev ≤ RCLike.re ⟪(-M).toEuclideanLin u, u⟫_ℝ :=
      hVlow u huV hu1
    have heig : hM.isHermitian.neg.eigenvalues₀ k.rev = -hM.isHermitian.eigenvaluesInc k.rev := by
      rw [← Matrix.IsHermitian.eigenvaluesInc_def, hM.isHermitian.eigenvaluesInc_neg]
    have hinn : RCLike.re ⟪(-M).toEuclideanLin u, u⟫_ℝ = -(u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) := by
      rw [RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct_mulVec (-M) u,
        Matrix.neg_mulVec, dotProduct_neg]
    linarith
  have hhigh : u.ofLp ⬝ᵥ (N *ᵥ u.ofLp) ≤ hN.eigenvaluesInc k := by
    simpa only [RCLike.re_to_real, inner_toEuclideanLin_eq_dotProduct_mulVec,
      Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀] using hule
  rw [eigenvaluesInc_cfc_of_antitoneOn hM hg_anti k]
  exact (hg_anti huM_pos (posDef_eigenvaluesInc_pos hM k.rev) hupM).trans (hray.trans hhigh)

end SpectralOrderJensen

/-! ### 5. Explicit Tridiagonal Counterexample to Loewner-Order Matrix Jensen -/

section Counterexample

/-- Explicit `3 × 3` symmetric positive definite tridiagonal drift matrix
`[[2, 1, 0], [1, 2, 1], [0, 1, 2]]`. -/
def tridiagCounterexampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = j then (2 : ℝ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0

/-- Definitional expansion of `tridiagCounterexampleA`. -/
theorem tridiagCounterexampleA_def :
    tridiagCounterexampleA = Matrix.of fun i j : Fin 3 ↦
      if i = j then (2 : ℝ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `tridiagCounterexampleA`. -/
@[simp] theorem tridiagCounterexampleA_apply (i j : Fin 3) :
    tridiagCounterexampleA i j =
      if i = j then (2 : ℝ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by rfl

/-- Coordinate projection `[[1, 0, 0], [0, 1, 0]]` onto the first two of three coordinates. -/
def coordProj23 : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.1 = j.1 then (1 : ℝ) else 0

/-- Definitional expansion of `coordProj23`. -/
theorem coordProj23_def :
    coordProj23 = Matrix.of fun (i : Fin 2) (j : Fin 3) ↦ if i.1 = j.1 then (1 : ℝ) else 0 := by
  rfl

/-- Entrywise evaluation of `coordProj23`. -/
@[simp] theorem coordProj23_apply (i : Fin 2) (j : Fin 3) :
    coordProj23 i j = if i.1 = j.1 then (1 : ℝ) else 0 := by rfl

/-- Symmetry of `tridiagCounterexampleA`. -/
theorem isSymm_tridiagCounterexampleA : tridiagCounterexampleA.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Hermiticity of `tridiagCounterexampleA`. -/
theorem isHermitian_tridiagCounterexampleA : tridiagCounterexampleA.IsHermitian :=
  isHermitian_of_isSymm isSymm_tridiagCounterexampleA

/-- Positive definiteness of `tridiagCounterexampleA`. -/
theorem posDef_tridiagCounterexampleA : tridiagCounterexampleA.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos isHermitian_tridiagCounterexampleA fun x hx ↦ ?_
  rw [star_trivial]
  have hquad : x ⬝ᵥ (tridiagCounterexampleA *ᵥ x) =
      (x 0) ^ 2 + (x 0 + x 1) ^ 2 + (x 1 + x 2) ^ 2 + (x 2) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  rw [hquad]; by_contra hle; push Not at hle
  have hx0 : x 0 = 0 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
  have hx2 : x 2 = 0 := by
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2), sq_nonneg (x 2)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 1 + x 2)]
  apply hx; ext i; fin_cases i <;> assumption

/-- Orthonormality of the rows of `coordProj23` (`coordProj23 * coordProj23ᵀ = 1`). -/
theorem coordProj23_mul_transpose_self : coordProj23 * coordProj23ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Congruence `coordProj23 * M * coordProj23ᵀ` extracts the leading `2 × 2` principal submatrix
of any `3 × 3` matrix `M`. -/
theorem coordProj23_conj_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 2) :
    (coordProj23 * M * coordProj23ᵀ) i j =
      M (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Strict monotonicity of the cubic power `x ↦ x ^ 3` on `(0, +∞)`. -/
theorem strictMonoOn_pow_three : StrictMonoOn (fun x : ℝ ↦ x ^ 3) (Set.Ioi 0) :=
  fun x hx y _ hxy ↦ pow_lt_pow_left₀ hxy (le_of_lt hx) (by decide)

/-- Scalar convexity of the cubic power `x ↦ x ^ 3` on `(0, +∞)`. -/
theorem convexOn_pow_three : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ x ^ 3) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hdiff : a * x ^ 3 + b * y ^ 3 - (a * x + b * y) ^ 3 =
      a * b * (x - y) ^ 2 * ((2 * a + b) * x + (a + 2 * b) * y) := by
    calc a * x ^ 3 + b * y ^ 3 - (a * x + b * y) ^ 3
        = a * (a + b) ^ 2 * x ^ 3 + b * (a + b) ^ 2 * y ^ 3 - (a * x + b * y) ^ 3 := by
          rw [hab, one_pow, mul_one, mul_one]
      _ = a * b * (x - y) ^ 2 * ((2 * a + b) * x + (a + 2 * b) * y) := by ring
  have hpos : 0 ≤ (2 * a + b) * x + (a + 2 * b) * y := by
    have : 0 < x := hx; have : 0 < y := hy; nlinarith
  have hge : 0 ≤ a * x ^ 3 + b * y ^ 3 - (a * x + b * y) ^ 3 :=
    hdiff ▸ mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) hpos
  simp only [smul_eq_mul]; linarith

/-- Explicit counterexample showing that the strictly monotone convex function `x ↦ x ^ 3` on
`(0, +∞)` violates the Loewner-order matrix Jensen inequality on `tridiagCounterexampleA` and
`coordProj23`. -/
theorem not_loewner_jensen_pow_three :
    ¬ (cfc (fun x : ℝ ↦ x ^ 3) (coordProj23 * tridiagCounterexampleA * coordProj23ᵀ) ≤
        coordProj23 * cfc (fun x : ℝ ↦ x ^ 3) tridiagCounterexampleA * coordProj23ᵀ) := by
  intro hle
  rw [cfc_pow_nat (isHermitian_conj coordProj23 isHermitian_tridiagCounterexampleA) 3,
    cfc_pow_nat isHermitian_tridiagCounterexampleA 3] at hle
  let v : Fin 2 → ℝ := ![4, -1]
  have hv := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
  rw [star_trivial] at hv
  have hval : v ⬝ᵥ ((coordProj23 * tridiagCounterexampleA ^ 3 * coordProj23ᵀ -
      (coordProj23 * tridiagCounterexampleA * coordProj23ᵀ) ^ 3) *ᵥ v) = -2 := by
    simp [v, pow_succ, pow_zero, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  linarith

/-- The strictly monotone scalar-convex cubic function `x ↦ x ^ 3` on `(0, +∞)` is not operator
convex on symmetric positive definite matrices. -/
theorem not_isPosDefOperatorConvexOn_pow_three :
    ¬ IsPosDefOperatorConvexOn (fun x : ℝ ↦ x ^ 3) := fun hf ↦
  not_loewner_jensen_pow_three
    (cfc_conj_le_of_isPosDefOperatorConvexOn hf posDef_tridiagCounterexampleA
      coordProj23_mul_transpose_self)

/-- `!![0, 0, 1]` is an orthonormal-row orthogonal complement to `coordProj23`. -/
theorem isOrthogonalComplementRows_coordProj23 :
    IsOrthogonalComplementRows coordProj23 !![0, 0, (1 : ℝ)] := by
  refine isOrthogonalComplementRows_iff.mpr ⟨coordProj23_mul_transpose_self, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [coordProj23_def, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [coordProj23_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one]

/-- The Loewner difference `Φ * cfc f A * Φᵀ - cfc f (Φ * A * Φᵀ)` is also not strictly positive
definite on `tridiagCounterexampleA`, `coordProj23`, and `f(x) = x ^ 3`. -/
theorem not_posDef_jensen_pow_three :
    ¬ (coordProj23 * cfc (fun x : ℝ ↦ x ^ 3) tridiagCounterexampleA * coordProj23ᵀ -
        cfc (fun x : ℝ ↦ x ^ 3) (coordProj23 * tridiagCounterexampleA * coordProj23ᵀ)).PosDef :=
  fun h ↦ not_loewner_jensen_pow_three (Matrix.le_iff.mpr h.posSemidef)

/-- Standing-hypothesis non-vacuity witness for Theorem 3 (`th:Jensen`): all Section 2 and
Theorem 3 hypotheses hold jointly on `(β = 1, n = 2, N = 3, tridiagCounterexampleA, coordProj23,
!![0, 0, 1], x ↦ x ^ 3)`. -/
theorem exists_th_jensen_standing_witness :
    ∃ (β : ℝ) (n N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
      (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ) (f : ℝ → ℝ),
      0 < β ∧ 0 < n ∧ n < N ∧ A.PosDef ∧ IsOrthogonalComplementRows Φ Ψ ∧
        (Φ * Φᵀ).PosDef ∧ MonotoneOn f (Set.Ioi 0) ∧ ConvexOn ℝ (Set.Ioi 0) f :=
  ⟨1, 2, 3, tridiagCounterexampleA, coordProj23, !![0, 0, (1 : ℝ)], fun x : ℝ ↦ x ^ 3,
    zero_lt_one, by decide, by decide, posDef_tridiagCounterexampleA,
    isOrthogonalComplementRows_coordProj23,
    coordProj23_mul_transpose_self ▸ Matrix.PosDef.one,
    strictMonoOn_pow_three.monotoneOn, convexOn_pow_three⟩

/-- Literal disproof of Theorem 3 (`th:Jensen`, orthonormal-row Loewner statement, lines 515–518)
under all Section 2 and Theorem 3 hypotheses. -/
theorem not_th_jensen_orthonormal :
    ¬ (∀ (n N : ℕ), 0 < n → n < N →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ) (f : ℝ → ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ →
        MonotoneOn f (Set.Ioi 0) → ConvexOn ℝ (Set.Ioi 0) f →
        cfc f (Φ * A * Φᵀ) ≤ Φ * cfc f A * Φᵀ) := fun h ↦
  not_loewner_jensen_pow_three <| h 2 3 (by decide) (by decide)
    tridiagCounterexampleA coordProj23 !![0, 0, (1 : ℝ)] (fun x : ℝ ↦ x ^ 3)
    posDef_tridiagCounterexampleA isOrthogonalComplementRows_coordProj23
    strictMonoOn_pow_three.monotoneOn convexOn_pow_three

/-- Literal disproof of Theorem 3 (`th:Jensen`, normalized general-`Φ` Loewner statement,
lines 519–522) under all Section 2 and Theorem 3 hypotheses. -/
theorem not_th_jensen_normalized :
    ¬ (∀ (n N : ℕ), 0 < n → n < N →
      ∀ (A : Matrix (Fin N) (Fin N) ℝ) (Φ : Matrix (Fin n) (Fin N) ℝ)
        (Ψ : Matrix (Fin (N - n)) (Fin N) ℝ) (f : ℝ → ℝ),
        A.PosDef → IsOrthogonalComplementRows Φ Ψ → (Φ * Φᵀ).PosDef →
        MonotoneOn f (Set.Ioi 0) → ConvexOn ℝ (Set.Ioi 0) f →
        (CFC.sqrt (Φ * Φᵀ))ᵀ *
            cfc f ((CFC.sqrt (Φ * Φᵀ))⁻¹ * Φ * A * Φᵀ * ((CFC.sqrt (Φ * Φᵀ))ᵀ)⁻¹) *
            CFC.sqrt (Φ * Φᵀ) ≤
          Φ * cfc f A * Φᵀ) := by
  intro h
  have h1 := h 2 3 (by decide) (by decide) tridiagCounterexampleA coordProj23 !![0, 0, (1 : ℝ)]
    (fun x : ℝ ↦ x ^ 3) posDef_tridiagCounterexampleA isOrthogonalComplementRows_coordProj23
    (coordProj23_mul_transpose_self ▸ Matrix.PosDef.one)
    strictMonoOn_pow_three.monotoneOn convexOn_pow_three
  have h1inv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [coordProj23_mul_transpose_self, CFC.sqrt_one, Matrix.transpose_one, h1inv] at h1
  simp only [Matrix.one_mul, Matrix.mul_one] at h1
  exact not_loewner_jensen_pow_three h1

end Counterexample

end Papers.arxiv_2302_06535
