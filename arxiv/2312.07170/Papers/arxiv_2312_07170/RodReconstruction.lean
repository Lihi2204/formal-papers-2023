module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirco Ciallella, Stephane Clain, Elena Gaburro, Mario Ricchiuto, "Very high order treatment of
embedded curved boundaries in compressible flows: ADER discontinuous Galerkin with a space-time
Reconstruction for Off-site data", arXiv:2312.07170, https://arxiv.org/abs/2312.07170. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2312_07170.EulerModel

/-!
# Spatial and Space-Time ROD Boundary Reconstruction and Space-Time $L^2$-Projection

Formalizes Sections 5.1, 5.2, and 5.3.1 (together with the system-dimension remarks from Section 6)
of Ciallella, Clain, Gaburro, and Ricchiuto (arXiv:2312.07170):

1. **Spatial ROD polynomial basis, cardinality, and inverse-distance weights**
   (`spatialPolyVec`, `card_principalLattice_two`, `rodWeight`): shifted planar monomial basis of
   total degree at most `M`, explicit `M = 1, 2, 3` basis vectors, dimension formula
   `(M + 1) * (M + 2) / 2`, positivity and upper bound `0 < rodWeight D δ γ ≤ 1`, unit value at
   `D = 0`, and strict antitonicity in distance `D ≥ 0` for `δ > 0, γ > 0`.
2. **Spatial ROD weighted least squares, Robin saddle-point system, and erratum repair**
   (`spatialRodNormalMatrix`, `spatialRodRhs`, `spatialRodCost`, `spatialRodCostPaperSq`,
   `robinConstraintRow`): positive semidefiniteness and definiteness of the weighted normal matrix
   `𝒜`, exact equivalence between minimizing `spatialRodCost`, `Matrix.IsLeastSquaresSol` of the
   `√(w q)`-weighted residual, and `𝒜 *ᵥ η = b`; a concrete counterexample showing that the
   squared-weight formula `spatialRodCostPaperSq` (`[w_q P_M η - w_q ū_q]^2`) is incompatible
   with linear-in-`w_q` normal equations, plus the exact `w_q^2` repair; and for Robin constraints
   `C *ᵥ η = ϱ`, nonsingularity `IsUnit (stabilizedSaddleMatrix 𝒜 C 0) ↔ C.HasFullRowRank`,
   unique KKT solvability, saddle-point equivalence, global constrained optimality, and the exact
   `9 × 9` (`M = 2, p = 3`) and `14 × 14` (`M = 3, p = 4`) system dimensions.
3. **Space-time ROD simplified optimization, Schur projection, and mode/constraint reduction**
   (`spaceTimeRodCost`, `spaceTimeRodProj`, `spaceTimeRodMultiplier`): unconditional invertibility
   equivalence `IsUnit (stabilizedSaddleMatrix 1 C 0) ↔ C.HasFullRowRank`, closed-form Schur
   projection satisfying `\eqref{eq:systemLSconstrained2}`, Pythagorean unique global constrained
   optimality, idempotence on feasible vectors, and exact binomial mode/constraint inequalities
   showing the space-time reduction over repeated spatial reconstructions.
4. **Space-time $L^2$-projection for slip-wall variable transformation** (`spaceTimeGramMatrix`,
   `spaceTimeL2ProjRhs`): symmetry and positive definiteness of the space-time Gram matrix on
   `K × [t₀, t₁]` (via `FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero`), unique solvability
   of `\eqref{eq:proj}`, $L^2$-orthogonality of the projection residual, and exact reproduction of
   elements in the span.
5. **Non-vacuity concrete $P_1$ space-time ROD witness**: explicit `Q = 4`, `p = 1` linear
   constraint witness verifying `C.HasFullRowRank`, nonsingularity of
   `stabilizedSaddleMatrix 1 C 0`, constraint satisfaction, and strict optimality over a perturbed
   feasible candidate.

## Main declarations

* Basis & weights: `spatialPolyVec`, `spatialPolyEval`, `card_principalLattice_two`, `rodWeight`,
  `rodWeight_pos`, `rodWeight_le_one`, `rodWeight_zero`, `strictAntiOn_rodWeight`.
* Spatial ROD & erratum: `spatialRodNormalMatrix`, `spatialRodRhs`, `spatialRodCost`,
  `spatialRodCostPaperSq`, `spatialRodNormalMatrix_posSemidef`, `spatialRodNormalMatrix_posDef`,
  `isMin_spatialRodCost_iff_normal_mulVec`, `isLeastSquaresSol_spatialRod_iff_normal_mulVec`,
  `exists_spatialRodCostPaperSq_counterexample`, `isMin_spatialRodCostPaperSq_iff_sq_weights`.
* Robin KKT saddle-point: `robinConstraintRow`, `robinConstraintRow_dirichlet`,
  `robinConstraintRow_neumann`, `isUnit_spatialRodSaddle_iff`,
  `existsUnique_spatialRodSaddle_mulVec`, `isSaddlePoint_spatialRodLagrangian_iff`,
  `spatialRodCost_sub_saddle_eq`, `isMin_spatialRodCost_of_saddle`, `spatialRodSaddleDim_two`,
  `spatialRodSaddleDim_three`.
* Space-time ROD & reduction: `spaceTimeRodCost`, `isUnit_spaceTimeRodSaddle_iff`,
  `spaceTimeRodMultiplier`, `spaceTimeRodProj`, `spaceTimeRodProj_constraint`,
  `spaceTimeRodSaddle_mulVec_proj`, `spaceTimeRodCost_pythagorean`,
  `isMin_spaceTimeRodCost_iff`, `spaceTimeRodProj_eq_self_of_constraint`,
  `three_mul_choose_three_eq`, `choose_three_lt_mul_choose_two`, `choose_two_lt_sq_succ`.
* Space-time $L^2$-projection & witness: `spaceTimeGramMatrix`, `spaceTimeL2ProjRhs`,
  `isSymm_spaceTimeGramMatrix`, `posDef_spaceTimeGramMatrix`, `existsUnique_spaceTimeL2Proj`,
  `spaceTimeL2Proj_orthogonal`, `spaceTimeL2Proj_reproduces`, `exists_p1_spaceTimeRod_witness`.

## Source correspondence

Paper: `ms.tex` (Ciallella–Clain–Gaburro–Ricchiuto, 2023).
* Section 5.1 (lines 681–709, 823–908) and Section 6 (lines 1504–1505): Sections 1–3.
* Section 5.2 (lines 911–970) and line 270: Section 4.
* Section 5.3.1, `\eqref{eq:proj}`, `\eqref{eq:slipvariables}` (lines 977–1004): Section 5.

## Formalization Notes

* In `\eqref{eq:systemLSconstrained}` setup (lines 832 and 877), the weighted least-squares cost
  functional is printed with `w_q` inside the square (`[w_q P_M η - w_q \bar{U}_q]^2`), whereas
  the normal matrix `𝒜` and right-hand side `b` (lines 843–845 and 889) use linear weights `w_q`.
  We verify both via a concrete `M = 0, Q = 2` counterexample and the exact `w_q^2` / outside-`w_q`
  equivalences.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2312_07170

open Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Spatial ROD Polynomial Basis, Dimension, and Distance Weights -/

section BasisAndWeights

/-- Shifted planar monomial basis function $\mathcal{P}_M(\mathbf{x} - \mathbf{m})_\alpha
= (x_0 - m_0)^{\alpha_0} (x_1 - m_1)^{\alpha_1}$ indexed by
`α : MvPolynomial.PrincipalLattice 2 M` (lines 691–694). -/
def spatialPolyVec (M : ℕ) (x m : EuclideanSpace ℝ (Fin 2))
    (α : MvPolynomial.PrincipalLattice 2 M) : ℝ :=
  (x 0 - m 0) ^ (α.1 0) * (x 1 - m 1) ^ (α.1 1)

theorem spatialPolyVec_def (M : ℕ) (x m : EuclideanSpace ℝ (Fin 2))
    (α : MvPolynomial.PrincipalLattice 2 M) :
    spatialPolyVec M x m α = (x 0 - m 0) ^ (α.1 0) * (x 1 - m 1) ^ (α.1 1) := rfl

@[simp, grind =]
theorem spatialPolyVec_apply (M : ℕ) (x m : EuclideanSpace ℝ (Fin 2))
    (α : MvPolynomial.PrincipalLattice 2 M) :
    spatialPolyVec M x m α = (x 0 - m 0) ^ (α.1 0) * (x 1 - m 1) ^ (α.1 1) := rfl

/-- Evaluation of the spatial ROD polynomial $\varphi(\mathbf{x}, \eta, \mathbf{m})
= \sum_{\alpha} \mathcal{P}_M(\mathbf{x} - \mathbf{m})_\alpha \eta_\alpha$ (lines 691–693). -/
def spatialPolyEval (M : ℕ) (x m : EuclideanSpace ℝ (Fin 2))
    (η : MvPolynomial.PrincipalLattice 2 M → ℝ) : ℝ :=
  ∑ α : MvPolynomial.PrincipalLattice 2 M, spatialPolyVec M x m α * η α

theorem spatialPolyEval_def (M : ℕ) (x m : EuclideanSpace ℝ (Fin 2))
    (η : MvPolynomial.PrincipalLattice 2 M → ℝ) :
    spatialPolyEval M x m η =
      ∑ α : MvPolynomial.PrincipalLattice 2 M, spatialPolyVec M x m α * η α := rfl

/-- Exact 2D polynomial basis cardinality $N = (M + 1)(M + 2) / 2$ (line 709). -/
theorem card_principalLattice_two (M : ℕ) :
    Fintype.card (MvPolynomial.PrincipalLattice 2 M) = (M + 1) * (M + 2) / 2 := by
  rw [MvPolynomial.card_principalLattice, add_comm 2 M, Nat.choose_symm_add,
    Nat.choose_two_right]
  have h1 : M + 2 - 1 = M + 1 := by omega
  rw [h1, mul_comm]

/-- Explicit shifted degree-1 basis vector $[1, x_1, x_2]$ matching line 702. -/
def spatialPolyVecDeg1 (x m : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ :=
  ![1, x 0 - m 0, x 1 - m 1]

/-- Explicit shifted degree-2 basis vector $[1, x_1, x_2, x_1^2, x_1 x_2, x_2^2]$ matching
line 703. -/
def spatialPolyVecDeg2 (x m : EuclideanSpace ℝ (Fin 2)) : Fin 6 → ℝ :=
  ![1, x 0 - m 0, x 1 - m 1, (x 0 - m 0) ^ 2, (x 0 - m 0) * (x 1 - m 1), (x 1 - m 1) ^ 2]

/-- Explicit shifted degree-3 basis vector matching line 704. -/
def spatialPolyVecDeg3 (x m : EuclideanSpace ℝ (Fin 2)) : Fin 10 → ℝ :=
  ![1, x 0 - m 0, x 1 - m 1, (x 0 - m 0) ^ 2, (x 0 - m 0) * (x 1 - m 1), (x 1 - m 1) ^ 2,
    (x 0 - m 0) ^ 3, (x 0 - m 0) ^ 2 * (x 1 - m 1), (x 0 - m 0) * (x 1 - m 1) ^ 2,
    (x 1 - m 1) ^ 3]

/-- Agreement between `spatialPolyVecDeg1` and `spatialPolyVec 1`. -/
theorem spatialPolyVecDeg1_eq_spatialPolyVec (x m : EuclideanSpace ℝ (Fin 2)) :
    spatialPolyVecDeg1 x m =
      ![spatialPolyVec 1 x m ⟨![0, 0], by simp⟩,
        spatialPolyVec 1 x m ⟨![1, 0], by simp⟩,
        spatialPolyVec 1 x m ⟨![0, 1], by simp⟩] := by
  ext i; fin_cases i <;> simp [spatialPolyVecDeg1]

/-- Agreement between `spatialPolyVecDeg2` and `spatialPolyVec 2`. -/
theorem spatialPolyVecDeg2_eq_spatialPolyVec (x m : EuclideanSpace ℝ (Fin 2)) :
    spatialPolyVecDeg2 x m =
      ![spatialPolyVec 2 x m ⟨![0, 0], by simp⟩,
        spatialPolyVec 2 x m ⟨![1, 0], by simp⟩,
        spatialPolyVec 2 x m ⟨![0, 1], by simp⟩,
        spatialPolyVec 2 x m ⟨![2, 0], by simp⟩,
        spatialPolyVec 2 x m ⟨![1, 1], by simp⟩,
        spatialPolyVec 2 x m ⟨![0, 2], by simp⟩] := by
  ext i; fin_cases i <;> simp [spatialPolyVecDeg2]

/-- Agreement between `spatialPolyVecDeg3` and `spatialPolyVec 3`. -/
theorem spatialPolyVecDeg3_eq_spatialPolyVec (x m : EuclideanSpace ℝ (Fin 2)) :
    spatialPolyVecDeg3 x m =
      ![spatialPolyVec 3 x m ⟨![0, 0], by simp⟩,
        spatialPolyVec 3 x m ⟨![1, 0], by simp⟩,
        spatialPolyVec 3 x m ⟨![0, 1], by simp⟩,
        spatialPolyVec 3 x m ⟨![2, 0], by simp⟩,
        spatialPolyVec 3 x m ⟨![1, 1], by simp⟩,
        spatialPolyVec 3 x m ⟨![0, 2], by simp⟩,
        spatialPolyVec 3 x m ⟨![3, 0], by simp⟩,
        spatialPolyVec 3 x m ⟨![2, 1], by simp⟩,
        spatialPolyVec 3 x m ⟨![1, 2], by simp⟩,
        spatialPolyVec 3 x m ⟨![0, 3], by simp⟩] := by
  ext i; fin_cases i <;> simp [spatialPolyVecDeg3]

/-- ROD inverse-distance weight $w(D, \delta, \gamma) = ((\delta D)^\gamma + 1)^{-1}$
(line 851). -/
def rodWeight (D δ γ : ℝ) : ℝ :=
  ((δ * D) ^ γ + 1)⁻¹

theorem rodWeight_def (D δ γ : ℝ) : rodWeight D δ γ = ((δ * D) ^ γ + 1)⁻¹ := rfl

@[simp, grind =]
theorem rodWeight_apply (D δ γ : ℝ) : rodWeight D δ γ = ((δ * D) ^ γ + 1)⁻¹ := rfl

/-- For `0 ≤ D` and `0 ≤ δ`, the ROD distance weight is strictly positive. -/
theorem rodWeight_pos {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ) (γ : ℝ) :
    0 < rodWeight D δ γ := by
  rw [rodWeight_def]
  exact inv_pos.mpr (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (mul_nonneg hδ hD) γ) zero_lt_one)

/-- For `0 ≤ D` and `0 ≤ δ`, the ROD distance weight is bounded above by `1`. -/
theorem rodWeight_le_one {D δ : ℝ} (hD : 0 ≤ D) (hδ : 0 ≤ δ) (γ : ℝ) :
    rodWeight D δ γ ≤ 1 := by
  rw [rodWeight_def]
  exact inv_le_one_of_one_le₀
    (le_add_of_nonneg_left (Real.rpow_nonneg (mul_nonneg hδ hD) γ))

/-- At zero distance `D = 0`, `rodWeight 0 δ γ = 1` whenever `γ ≠ 0`. -/
theorem rodWeight_zero (δ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) : rodWeight 0 δ γ = 1 := by
  rw [rodWeight_def, mul_zero, Real.zero_rpow hγ, zero_add, inv_one]

/-- When `δ > 0` and `γ > 0`, `D ↦ rodWeight D δ γ` is strictly decreasing on `[0, ∞)`. -/
theorem strictAntiOn_rodWeight {δ γ : ℝ} (hδ : 0 < δ) (hγ : 0 < γ) :
    StrictAntiOn (fun D ↦ rodWeight D δ γ) (Set.Ici 0) := by
  intro D₁ hD₁ D₂ _ hlt
  dsimp only
  rw [rodWeight_def, rodWeight_def]
  have hmul1 : 0 ≤ δ * D₁ := mul_nonneg hδ.le hD₁
  have hmul_lt : δ * D₁ < δ * D₂ := mul_lt_mul_of_pos_left hlt hδ
  have hpow_lt : (δ * D₁) ^ γ < (δ * D₂) ^ γ := Real.rpow_lt_rpow hmul1 hmul_lt hγ
  have hden1 : 0 < (δ * D₁) ^ γ + 1 :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg hmul1 γ) zero_lt_one
  exact inv_strictAnti₀ hden1 (by linarith)

end BasisAndWeights

/-! ### 2. Spatial ROD Weighted Least Squares and Erratum Disproof/Repair -/

section SpatialRodLeastSquares

/-- Spatial ROD weighted normal matrix
$\mathcal{A} = \sum_q w_q \mathcal{P}_M(\mathbf{x}_q - \mathbf{m})^T
\mathcal{P}_M(\mathbf{x}_q - \mathbf{m})$ (line 843). -/
def spatialRodNormalMatrix {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ) (w : Fin Q → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ∑ q : Fin Q, w q • Matrix.vecMulVec (P q) (P q)

/-- Spatial ROD weighted right-hand side
$b = \sum_q w_q \bar{\mathcal{U}}_q \mathcal{P}_M(\mathbf{x}_q - \mathbf{m})^T$ (line 845). -/
def spatialRodRhs {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ) (w uBar : Fin Q → ℝ) : Fin N → ℝ :=
  ∑ q : Fin Q, (w q * uBar q) • P q

/-- Properly weighted spatial ROD least-squares cost functional
$\frac{1}{2} \sum_q w_q (P_q \cdot \eta - \bar{\mathcal{U}}_q)^2$ corresponding to
$\mathcal{A} \eta = b$ in lines 843–845. -/
def spatialRodCost {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ) (w uBar : Fin Q → ℝ)
    (η : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ q : Fin Q, w q * (P.mulVec η q - uBar q) ^ 2

/-- Literal cost functional printed at lines 832 and 877:
$\hat{\mathcal{J}}_{\mathrm{paper}}(\eta) = \frac{1}{2} \sum_q
[w_q \mathcal{P}_M(\mathbf{x}_q - \mathbf{m}) \eta - w_q \bar{\mathcal{U}}_q]^2$. -/
def spatialRodCostPaperSq {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ) (w uBar : Fin Q → ℝ)
    (η : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ q : Fin Q, (w q * (P.mulVec η q - uBar q)) ^ 2

section
variable {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ) (w uBar : Fin Q → ℝ) (η : Fin N → ℝ)

theorem spatialRodNormalMatrix_def :
    spatialRodNormalMatrix P w = ∑ q : Fin Q, w q • Matrix.vecMulVec (P q) (P q) := rfl

theorem spatialRodRhs_def :
    spatialRodRhs P w uBar = ∑ q : Fin Q, (w q * uBar q) • P q := rfl

theorem spatialRodCost_def :
    spatialRodCost P w uBar η =
      (1 / 2 : ℝ) * ∑ q : Fin Q, w q * (P.mulVec η q - uBar q) ^ 2 := rfl

theorem spatialRodCostPaperSq_def :
    spatialRodCostPaperSq P w uBar η =
      (1 / 2 : ℝ) * ∑ q : Fin Q, (w q * (P.mulVec η q - uBar q)) ^ 2 := rfl

@[simp, grind =]
theorem spatialRodCost_apply :
    spatialRodCost P w uBar η =
      (1 / 2 : ℝ) * ∑ q : Fin Q, w q * (P.mulVec η q - uBar q) ^ 2 := rfl

@[simp, grind =]
theorem spatialRodCostPaperSq_apply :
    spatialRodCostPaperSq P w uBar η =
      (1 / 2 : ℝ) * ∑ q : Fin Q, (w q * (P.mulVec η q - uBar q)) ^ 2 := rfl

end

private lemma spatialRodNormalMatrix_eq_transpose_mul_diagonal {Q N : ℕ}
    (P : Matrix (Fin Q) (Fin N) ℝ) (w : Fin Q → ℝ) :
    spatialRodNormalMatrix P w = Pᵀ * diagonal w * P := by
  ext i j
  simp only [spatialRodNormalMatrix_def, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    diagonal_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hinner : ∑ x : Fin Q, P x i * (if x = q then w x else 0) = P q i * w q := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hinner]
  ring

private lemma spatialRodRhs_eq_transpose_mulVec_diagonal {Q N : ℕ}
    (P : Matrix (Fin Q) (Fin N) ℝ) (w uBar : Fin Q → ℝ) :
    spatialRodRhs P w uBar = Pᵀ *ᵥ (diagonal w *ᵥ uBar) := by
  ext i
  simp only [spatialRodRhs_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mulVec, dotProduct, transpose_apply, diagonal_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hinner : ∑ x : Fin Q, (if q = x then w q else 0) * uBar x = w q * uBar q := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hinner]
  ring

/-- Symmetry of the spatial ROD weighted normal matrix `𝒜`. -/
theorem isSymm_spatialRodNormalMatrix {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ) (w : Fin Q → ℝ) :
    (spatialRodNormalMatrix P w).IsSymm := by
  rw [Matrix.IsSymm, spatialRodNormalMatrix_eq_transpose_mul_diagonal,
    transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]

/-- `spatialRodNormalMatrix P w *ᵥ η` evaluated via `dotProduct` against `v`. -/
theorem dotProduct_spatialRodNormalMatrix_mulVec {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    (w : Fin Q → ℝ) (v η : Fin N → ℝ) :
    v ⬝ᵥ spatialRodNormalMatrix P w *ᵥ η = ∑ q : Fin Q, w q * (P.mulVec v q * P.mulVec η q) := by
  rw [spatialRodNormalMatrix_eq_transpose_mul_diagonal, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec]
  have hvt : v ᵥ* Pᵀ = P *ᵥ v := by rw [← mulVec_transpose, transpose_transpose]
  rw [hvt]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- `v ⬝ᵥ spatialRodRhs P w uBar` equals the weighted residual-data pairing. -/
theorem dotProduct_spatialRodRhs {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    (w uBar : Fin Q → ℝ) (v : Fin N → ℝ) :
    v ⬝ᵥ spatialRodRhs P w uBar = ∑ q : Fin Q, w q * (P.mulVec v q * uBar q) := by
  rw [spatialRodRhs_def, dotProduct_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, mulVec, dotProduct_comm v (P q)]
  ring

/-- When all quadrature weights are nonnegative, `spatialRodNormalMatrix P w` is positive
semidefinite. -/
theorem spatialRodNormalMatrix_posSemidef {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) :
    (spatialRodNormalMatrix P w).PosSemidef := by
  rw [spatialRodNormalMatrix_def]
  exact Matrix.posSemidef_sum_smul_vecMulVec Finset.univ w (fun q ↦ P q) fun q _ ↦ hw q

/-- When all quadrature weights are strictly positive and `P.mulVec` is injective,
`spatialRodNormalMatrix P w` is positive definite (and hence invertible). -/
theorem spatialRodNormalMatrix_posDef {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 < w q) (hP : Function.Injective P.mulVec) :
    (spatialRodNormalMatrix P w).PosDef := by
  rw [spatialRodNormalMatrix_eq_transpose_mul_diagonal]
  have hD : (diagonal w).PosDef := PosDef.diagonal hw
  simpa only [conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hP

/-- When all weights are strictly positive and `P.mulVec` is injective, `spatialRodNormalMatrix P w`
is a unit (`IsUnit`). -/
theorem isUnit_spatialRodNormalMatrix {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 < w q) (hP : Function.Injective P.mulVec) :
    IsUnit (spatialRodNormalMatrix P w) :=
  (spatialRodNormalMatrix_posDef P hw hP).isUnit

/-- Quadratic variation identity for `spatialRodCost`:
`J(η + d) - J(η) = d ⬝ᵥ (𝒜 *ᵥ η - b) + (1 / 2) * d ⬝ᵥ 𝒜 *ᵥ d`. -/
theorem spatialRodCost_add {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    (w uBar : Fin Q → ℝ) (η d : Fin N → ℝ) :
    spatialRodCost P w uBar (η + d) - spatialRodCost P w uBar η =
      d ⬝ᵥ (spatialRodNormalMatrix P w *ᵥ η - spatialRodRhs P w uBar) +
        (1 / 2 : ℝ) * (d ⬝ᵥ spatialRodNormalMatrix P w *ᵥ d) := by
  rw [spatialRodCost_def, spatialRodCost_def, dotProduct_sub,
    dotProduct_spatialRodNormalMatrix_mulVec, dotProduct_spatialRodNormalMatrix_mulVec,
    dotProduct_spatialRodRhs]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hcomb : ∑ q : Fin Q, w q * (P.mulVec d q * P.mulVec η q) -
      ∑ q : Fin Q, w q * (P.mulVec d q * uBar q) +
      (1 / 2 : ℝ) * ∑ q : Fin Q, w q * (P.mulVec d q * P.mulVec d q) =
      ∑ q : Fin Q, ((1 / 2 : ℝ) * (w q * (P.mulVec (η + d) q - uBar q) ^ 2 -
        w q * (P.mulVec η q - uBar q) ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hadd : P.mulVec (η + d) q = P.mulVec η q + P.mulVec d q := by
      rw [mulVec_add, Pi.add_apply]
    rw [hadd]
    ring
  exact hcomb.symm

/-- Exact equivalence between unconstrained global minimization of `spatialRodCost`
(when `∀ q, 0 ≤ w q`) and the normal equation
`spatialRodNormalMatrix P w *ᵥ η = spatialRodRhs P w uBar`. -/
theorem isMin_spatialRodCost_iff_normal_mulVec {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) (uBar : Fin Q → ℝ) (η : Fin N → ℝ) :
    (∀ ξ : Fin N → ℝ, spatialRodCost P w uBar η ≤ spatialRodCost P w uBar ξ) ↔
      spatialRodNormalMatrix P w *ᵥ η = spatialRodRhs P w uBar := by
  set r : Fin N → ℝ := spatialRodNormalMatrix P w *ᵥ η - spatialRodRhs P w uBar
  constructor
  · intro hmin
    have hquad : ∀ d : Fin N → ℝ,
        0 ≤ d ⬝ᵥ r + (1 / 2 : ℝ) * (d ⬝ᵥ spatialRodNormalMatrix P w *ᵥ d) := fun d ↦ by
      have hdiff := spatialRodCost_add P w uBar η d
      linarith [hmin (η + d)]
    have hr0 : r = 0 := by
      by_contra hrne
      let c : ℝ := r ⬝ᵥ spatialRodNormalMatrix P w *ᵥ r
      have hc : 0 ≤ c := by
        simpa only [star_trivial] using
          (spatialRodNormalMatrix_posSemidef P hw).dotProduct_mulVec_nonneg r
      have hrr : 0 < r ⬝ᵥ r := by
        by_contra hle
        have hdot0 : r ⬝ᵥ r = 0 :=
          le_antisymm (le_of_not_gt hle) (Fintype.sum_nonneg fun i ↦ mul_self_nonneg (r i))
        have hstar : star r ⬝ᵥ r = 0 := by simpa using hdot0
        exact hrne (dotProduct_star_self_eq_zero.mp hstar)
      let t : ℝ := -(2 * (r ⬝ᵥ r)) / (c + 1)
      have hval := hquad (t • r)
      have ht1 : (t • r) ⬝ᵥ r = t * (r ⬝ᵥ r) := by rw [smul_dotProduct, smul_eq_mul]
      have ht2 : (t • r) ⬝ᵥ spatialRodNormalMatrix P w *ᵥ (t • r) = t ^ 2 * c := by
        rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [c]; ring
      rw [ht1, ht2] at hval
      have hden : 0 < c + 1 := by linarith
      have hneg : t * (r ⬝ᵥ r) + (1 / 2 : ℝ) * (t ^ 2 * c) =
          -(2 * (r ⬝ᵥ r) ^ 2 / (c + 1) ^ 2) := by
        dsimp only [t]
        field_simp [hden.ne']
        ring
      rw [hneg] at hval
      have hsqpos : 0 < 2 * (r ⬝ᵥ r) ^ 2 / (c + 1) ^ 2 := by positivity
      linarith
    exact sub_eq_zero.mp hr0
  · intro hnorm ξ
    have hdiff := spatialRodCost_add P w uBar η (ξ - η)
    have hadd : η + (ξ - η) = ξ := add_sub_cancel η ξ
    have hr0 : r = 0 := sub_eq_zero.mpr hnorm
    rw [hadd] at hdiff
    change spatialRodCost P w uBar ξ - spatialRodCost P w uBar η =
      (ξ - η) ⬝ᵥ r + (1 / 2 : ℝ) * ((ξ - η) ⬝ᵥ spatialRodNormalMatrix P w *ᵥ (ξ - η)) at hdiff
    rw [hr0, dotProduct_zero, zero_add] at hdiff
    have hpsd : 0 ≤ (ξ - η) ⬝ᵥ spatialRodNormalMatrix P w *ᵥ (ξ - η) := by
      simpa only [star_trivial] using
        (spatialRodNormalMatrix_posSemidef P hw).dotProduct_mulVec_nonneg (ξ - η)
    linarith

/-- Equivalence between `Matrix.IsLeastSquaresSol` of the `√(w q)`-weighted system
`(diagonal (fun q ↦ √(w q)) * P, √w * uBar)` and the weighted spatial ROD normal equation
`𝒜 *ᵥ η = b` when `∀ q, 0 ≤ w q`. -/
theorem isLeastSquaresSol_spatialRod_iff_normal_mulVec {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q) (uBar : Fin Q → ℝ) (η : Fin N → ℝ) :
    let sw : Fin Q → ℝ := fun q ↦ Real.sqrt (w q)
    let A_w : Matrix (Fin Q) (Fin N) ℝ := diagonal sw * P
    let b_w : EuclideanSpace ℝ (Fin Q) := WithLp.toLp 2 fun q ↦ sw q * uBar q
    A_w.IsLeastSquaresSol b_w (WithLp.toLp 2 η) ↔
      spatialRodNormalMatrix P w *ᵥ η = spatialRodRhs P w uBar := by
  intro sw A_w b_w
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
  have hdiag_sq : diagonal sw * diagonal sw = diagonal w := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext q
    exact Real.mul_self_sqrt (hw q)
  have h1 : A_wᵀ * A_w = spatialRodNormalMatrix P w := by
    rw [spatialRodNormalMatrix_eq_transpose_mul_diagonal]
    dsimp only [A_w]
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal sw) (diagonal sw) P, hdiag_sq, ← Matrix.mul_assoc]
  have h2 : A_wᵀ *ᵥ b_w.ofLp = spatialRodRhs P w uBar := by
    rw [spatialRodRhs_eq_transpose_mulVec_diagonal]
    dsimp only [A_w, b_w]
    rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec]
    have hvec : diagonal sw *ᵥ (fun q ↦ sw q * uBar q) = diagonal w *ᵥ uBar := by
      ext q
      rw [mulVec_diagonal, mulVec_diagonal]
      calc sw q * (sw q * uBar q) = (sw q * sw q) * uBar q := by ring
        _ = w q * uBar q := by rw [Real.mul_self_sqrt (hw q)]
    rw [hvec]
  change (A_wᴴ * A_w) *ᵥ η = A_wᴴ *ᵥ b_w.ofLp ↔
    spatialRodNormalMatrix P w *ᵥ η = spatialRodRhs P w uBar
  rw [conjTranspose_eq_transpose_of_trivial, h1, h2]

/-- **Erratum disproof (lines 832/877 vs 843–845/889)**: for `M = 0` (`N = 1`), `Q = 2`,
weights `w 0 = rodWeight 0 1 1 = 1` and `w 1 = rodWeight 1 1 1 = 1 / 2`, `P = ![1, 1]`, and
`uBar = ![0, 1]`, the unique solution `η_A = 1 / 3` of `spatialRodNormalMatrix P w *ᵥ η =
spatialRodRhs P w uBar` strictly fails to minimize the squared-weight functional
`spatialRodCostPaperSq` (`spatialRodCostPaperSq ... ![1 / 5] < spatialRodCostPaperSq ... ![1 / 3]`).
-/
theorem exists_spatialRodCostPaperSq_counterexample :
    ∃ (P : Matrix (Fin 2) (Fin 1) ℝ) (w uBar : Fin 2 → ℝ) (η_A η_sq : Fin 1 → ℝ),
      w 0 = rodWeight 0 1 1 ∧ w 1 = rodWeight 1 1 1 ∧
      spatialRodNormalMatrix P w *ᵥ η_A = spatialRodRhs P w uBar ∧
      spatialRodCostPaperSq P w uBar η_sq < spatialRodCostPaperSq P w uBar η_A := by
  let P : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let w : Fin 2 → ℝ := ![rodWeight 0 1 1, rodWeight 1 1 1]
  let uBar : Fin 2 → ℝ := ![0, 1]
  let η_A : Fin 1 → ℝ := ![1 / 3]
  let η_sq : Fin 1 → ℝ := ![1 / 5]
  have hw0 : w 0 = 1 := by simp [w]
  have hw1 : w 1 = 1 / 2 := by simp [w]; norm_num
  have hnorm : spatialRodNormalMatrix P w *ᵥ η_A = spatialRodRhs P w uBar := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [spatialRodNormalMatrix_eq_transpose_mul_diagonal,
      spatialRodRhs_eq_transpose_mulVec_diagonal]
    simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, diagonal_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, P, uBar, η_A, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1]
    norm_num
  have hstrict : spatialRodCostPaperSq P w uBar η_sq < spatialRodCostPaperSq P w uBar η_A := by
    simp only [spatialRodCostPaperSq_def, Fin.sum_univ_two, mulVec, dotProduct, Fin.sum_univ_one,
      P, uBar, η_sq, η_A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hw0, hw1]
    norm_num
  exact ⟨P, w, uBar, η_A, η_sq, rfl, rfl, hnorm, hstrict⟩

/-- **Erratum repair**: minimizing the squared-weight functional `spatialRodCostPaperSq P w uBar`
is exactly equivalent to solving the normal system with squared weights `fun q ↦ w q ^ 2`. -/
theorem isMin_spatialRodCostPaperSq_iff_sq_weights {Q N : ℕ} (P : Matrix (Fin Q) (Fin N) ℝ)
    (w uBar : Fin Q → ℝ) (η : Fin N → ℝ) :
    (∀ ξ : Fin N → ℝ, spatialRodCostPaperSq P w uBar η ≤ spatialRodCostPaperSq P w uBar ξ) ↔
      spatialRodNormalMatrix P (fun q ↦ w q ^ 2) *ᵥ η =
        spatialRodRhs P (fun q ↦ w q ^ 2) uBar := by
  have hcost : ∀ ξ : Fin N → ℝ,
      spatialRodCostPaperSq P w uBar ξ =
        spatialRodCost P (fun q ↦ w q ^ 2) uBar ξ := fun ξ ↦ by
    simp only [spatialRodCostPaperSq_def, spatialRodCost_def]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hcost]
  exact isMin_spatialRodCost_iff_normal_mulVec P (fun q ↦ sq_nonneg (w q)) uBar η

end SpatialRodLeastSquares

/-! ### 3. Robin Boundary Constraints and Spatial ROD Saddle-Point Theorem -/

section RobinSaddlePoint

/-- General Robin boundary constraint row
`α * φ(x_Γ - m) + β * ⟪∇ φ(x_Γ - m), n⟫_ℝ` evaluated on each shifted monomial basis element
`\mathcal{P}_M` (lines 864–867). -/
def robinConstraintRow (M : ℕ) (xΓ m n : EuclideanSpace ℝ (Fin 2)) (α β : ℝ) :
    MvPolynomial.PrincipalLattice 2 M → ℝ :=
  fun k ↦ α * spatialPolyVec M xΓ m k +
    β * ⟪gradient (fun y ↦ spatialPolyVec M y m k) xΓ, n⟫_ℝ

theorem robinConstraintRow_def (M : ℕ) (xΓ m n : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (k : MvPolynomial.PrincipalLattice 2 M) :
    robinConstraintRow M xΓ m n α β k =
      α * spatialPolyVec M xΓ m k +
        β * ⟪gradient (fun y ↦ spatialPolyVec M y m k) xΓ, n⟫_ℝ := rfl

/-- Explicit partial-derivative formula for `⟪gradient (fun y ↦ spatialPolyVec M y m k) x, n⟫_ℝ`,
yielding the coordinate gradient of each shifted planar monomial. -/
theorem inner_gradient_spatialPolyVec (M : ℕ) (x m n : EuclideanSpace ℝ (Fin 2))
    (k : MvPolynomial.PrincipalLattice 2 M) :
    ⟪gradient (fun y ↦ spatialPolyVec M y m k) x, n⟫_ℝ =
      ((k.1 0 : ℝ) * (x 0 - m 0) ^ (k.1 0 - 1) * (x 1 - m 1) ^ (k.1 1)) * n 0 +
        ((x 0 - m 0) ^ (k.1 0) * ((k.1 1 : ℝ) * (x 1 - m 1) ^ (k.1 1 - 1))) * n 1 := by
  let g0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0 - m 0) ^ (k.1 0)
  let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 1 - m 1) ^ (k.1 1)
  have hcoord0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - m 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).hasFDerivAt.sub_const (m 0)
  have hcoord1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - m 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).hasFDerivAt.sub_const (m 1)
  have hg0 : HasFDerivAt g0
      (((k.1 0 : ℝ) * (x 0 - m 0) ^ (k.1 0 - 1)) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)) x := by
    have hpow := (hasDerivAt_pow (k.1 0) (x 0 - m 0)).comp_hasFDerivAt x hcoord0
    simpa only [g0, Function.comp_def, smul_eq_mul] using hpow
  have hg1 : HasFDerivAt g1
      (((k.1 1 : ℝ) * (x 1 - m 1) ^ (k.1 1 - 1)) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)) x := by
    have hpow := (hasDerivAt_pow (k.1 1) (x 1 - m 1)).comp_hasFDerivAt x hcoord1
    simpa only [g1, Function.comp_def, smul_eq_mul] using hpow
  have hmul : HasFDerivAt (fun y ↦ spatialPolyVec M y m k)
      (g0 x • (((k.1 1 : ℝ) * (x 1 - m 1) ^ (k.1 1 - 1)) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)) +
        g1 x • (((k.1 0 : ℝ) * (x 0 - m 0) ^ (k.1 0 - 1)) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
            (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap))) x :=
    hg0.mul hg1
  rw [inner_gradient_left, hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe, PiLp.coe_continuousLinearEquiv,
    smul_eq_mul, g0, g1]
  ring

/-- Dirichlet specialization (`β = 0`) of `robinConstraintRow` (line 870). -/
@[simp, grind =]
theorem robinConstraintRow_dirichlet (M : ℕ) (xΓ m n : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (k : MvPolynomial.PrincipalLattice 2 M) :
    robinConstraintRow M xΓ m n α 0 k = α * spatialPolyVec M xΓ m k := by
  rw [robinConstraintRow_def, zero_mul, add_zero]

/-- Neumann specialization (`α = 0`) of `robinConstraintRow` (line 870). -/
@[simp, grind =]
theorem robinConstraintRow_neumann (M : ℕ) (xΓ m n : EuclideanSpace ℝ (Fin 2)) (β : ℝ)
    (k : MvPolynomial.PrincipalLattice 2 M) :
    robinConstraintRow M xΓ m n 0 β k =
      β * ⟪gradient (fun y ↦ spatialPolyVec M y m k) xΓ, n⟫_ℝ := by
  rw [robinConstraintRow_def, zero_mul, zero_add]

section SpatialSaddleSystem

/-- Exact invertibility equivalence for the spatial ROD saddle-point matrix
`\eqref{eq:systemLSconstrained}` (`stabilizedSaddleMatrix 𝒜 C 0`) when `𝒜` is positive definite. -/
theorem isUnit_spatialRodSaddle_iff {N p : ℕ} {𝒜 : Matrix (Fin N) (Fin N) ℝ}
    (h𝒜 : 𝒜.PosDef) (C : Matrix (Fin p) (Fin N) ℝ) :
    IsUnit (Matrix.stabilizedSaddleMatrix 𝒜 C 0) ↔ C.HasFullRowRank :=
  Matrix.isUnit_stabilizedSaddleMatrix_zero_iff h𝒜

/-- Unique KKT solvability of `\eqref{eq:systemLSconstrained}` when `𝒜` is positive definite
and `C` has full row rank. -/
theorem existsUnique_spatialRodSaddle_mulVec {N p : ℕ} {𝒜 : Matrix (Fin N) (Fin N) ℝ}
    (h𝒜 : 𝒜.PosDef) {C : Matrix (Fin p) (Fin N) ℝ} (hC : C.HasFullRowRank)
    (b : Fin N → ℝ) (ϱ : Fin p → ℝ) :
    ∃! z : Fin N ⊕ Fin p → ℝ,
      Matrix.stabilizedSaddleMatrix 𝒜 C 0 *ᵥ z = Sum.elim b ϱ := by
  classical
  obtain ⟨U, hU⟩ := (isUnit_spatialRodSaddle_iff h𝒜 C).mpr hC
  refine ⟨(↑U⁻¹ : Matrix (Fin N ⊕ Fin p) (Fin N ⊕ Fin p) ℝ) *ᵥ Sum.elim b ϱ, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [← hU, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hz, ← hU, mulVec_mulVec, Units.inv_mul, one_mulVec]

private noncomputable def rodBilinForm {N : ℕ} (𝒜 : Matrix (Fin N) (Fin N) ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) →ₗ[ℝ] ℝ :=
  Matrix.toLinearMap₂' ℝ 𝒜

private noncomputable def rodConstraintBilin {N p : ℕ} (C : Matrix (Fin p) (Fin N) ℝ) :
    (Fin p → ℝ) →ₗ[ℝ] (Fin N → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun lam ↦
      { toFun := fun η ↦ lam ⬝ᵥ C *ᵥ η
        map_add' := fun η₁ η₂ ↦ by rw [mulVec_add, dotProduct_add]
        map_smul' := fun c η ↦ by rw [mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl }
    map_add' := fun l₁ l₂ ↦ by ext η; simp [add_dotProduct]
    map_smul' := fun c l ↦ by ext η; simp [smul_dotProduct, smul_eq_mul] }

private noncomputable def rodLinearForm {N : ℕ} (b : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun η ↦ η ⬝ᵥ b
    map_add' := fun η₁ η₂ ↦ add_dotProduct η₁ η₂ b
    map_smul' := fun c η ↦ by rw [smul_dotProduct, smul_eq_mul]; rfl }

private lemma spatialRodLagrangian_eq_stabilizedLagrangian {Q N p : ℕ}
    (P : Matrix (Fin Q) (Fin N) ℝ) (w uBar : Fin Q → ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (ϱ : Fin p → ℝ) (η : Fin N → ℝ) (lam : Fin p → ℝ) :
    spatialRodCost P w uBar η + lam ⬝ᵥ (C *ᵥ η - ϱ) =
      SaddlePoint.stabilizedLagrangian
        (rodBilinForm (spatialRodNormalMatrix P w))
        (rodConstraintBilin C)
        (0 : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) →ₗ[ℝ] ℝ)
        (rodLinearForm (spatialRodRhs P w uBar))
        (rodLinearForm ϱ)
        η lam +
        (1 / 2 : ℝ) * ∑ q : Fin Q, w q * uBar q ^ 2 := by
  simp only [SaddlePoint.stabilizedLagrangian_def, LinearMap.zero_apply, mul_zero, sub_zero,
    rodBilinForm, Matrix.toLinearMap₂'_apply', rodConstraintBilin, LinearMap.coe_mk,
    AddHom.coe_mk, rodLinearForm, spatialRodCost_def]
  rw [dotProduct_spatialRodNormalMatrix_mulVec, dotProduct_spatialRodRhs, dotProduct_sub]
  have hsum :
      (1 / 2 : ℝ) * ∑ q : Fin Q, w q * (P.mulVec η q - uBar q) ^ 2 =
        (1 / 2 : ℝ) * ∑ q : Fin Q, w q * (P.mulVec η q * P.mulVec η q) -
          ∑ q : Fin Q, w q * (P.mulVec η q * uBar q) +
          (1 / 2 : ℝ) * ∑ q : Fin Q, w q * uBar q ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hsum]
  ring

/-- **Global saddle-point equivalence for the spatial ROD Lagrangian**: when `∀ q, 0 ≤ w q`,
`(η, lam)` is a global saddle point of `spatialRodCost P w uBar η + lam ⬝ᵥ (C *ᵥ η - ϱ)` if and
only if `Sum.elim η lam` solves `\eqref{eq:systemLSconstrained}`. -/
theorem isSaddlePoint_spatialRodLagrangian_iff {Q N p : ℕ}
    (P : Matrix (Fin Q) (Fin N) ℝ) {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q)
    (uBar : Fin Q → ℝ) (C : Matrix (Fin p) (Fin N) ℝ) (ϱ : Fin p → ℝ)
    (η : Fin N → ℝ) (lam : Fin p → ℝ) :
    (∀ (ξ : Fin N → ℝ) (μ : Fin p → ℝ),
      spatialRodCost P w uBar η + μ ⬝ᵥ (C *ᵥ η - ϱ) ≤
        spatialRodCost P w uBar η + lam ⬝ᵥ (C *ᵥ η - ϱ) ∧
      spatialRodCost P w uBar η + lam ⬝ᵥ (C *ᵥ η - ϱ) ≤
        spatialRodCost P w uBar ξ + lam ⬝ᵥ (C *ᵥ ξ - ϱ)) ↔
      Matrix.stabilizedSaddleMatrix (spatialRodNormalMatrix P w) C 0 *ᵥ Sum.elim η lam =
        Sum.elim (spatialRodRhs P w uBar) ϱ := by
  let a := rodBilinForm (spatialRodNormalMatrix P w)
  let bL := rodConstraintBilin C
  let s : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) →ₗ[ℝ] ℝ := 0
  let f := rodLinearForm (spatialRodRhs P w uBar)
  let g := rodLinearForm ϱ
  have ha_symm : ∀ x y : Fin N → ℝ, a x y = a y x := fun x y ↦ by
    simp only [a, rodBilinForm, Matrix.toLinearMap₂'_apply']
    rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_spatialRodNormalMatrix P w).eq,
      dotProduct_comm]
  have ha_psd : ∀ v : Fin N → ℝ, 0 ≤ a v v := fun v ↦ by
    simp only [a, rodBilinForm, Matrix.toLinearMap₂'_apply']
    simpa only [star_trivial] using
      (spatialRodNormalMatrix_posSemidef P hw).dotProduct_mulVec_nonneg v
  have hs_symm : ∀ x y : Fin p → ℝ, s x y = s y x := fun _ _ ↦ rfl
  have hs_psd : ∀ q : Fin p → ℝ, 0 ≤ s q q := fun _ ↦ le_rfl
  have hshift :
      (∀ (ξ : Fin N → ℝ) (μ : Fin p → ℝ),
        spatialRodCost P w uBar η + μ ⬝ᵥ (C *ᵥ η - ϱ) ≤
          spatialRodCost P w uBar η + lam ⬝ᵥ (C *ᵥ η - ϱ) ∧
        spatialRodCost P w uBar η + lam ⬝ᵥ (C *ᵥ η - ϱ) ≤
          spatialRodCost P w uBar ξ + lam ⬝ᵥ (C *ᵥ ξ - ϱ)) ↔
        ∀ (ξ : Fin N → ℝ) (μ : Fin p → ℝ),
          SaddlePoint.stabilizedLagrangian a bL s f g η μ ≤
            SaddlePoint.stabilizedLagrangian a bL s f g η lam ∧
          SaddlePoint.stabilizedLagrangian a bL s f g η lam ≤
            SaddlePoint.stabilizedLagrangian a bL s f g ξ lam := by
    simp_rw [spatialRodLagrangian_eq_stabilizedLagrangian]
    exact ⟨fun h ξ μ ↦ ⟨by linarith [(h ξ μ).1], by linarith [(h ξ μ).2]⟩,
      fun h ξ μ ↦ ⟨by linarith [(h ξ μ).1], by linarith [(h ξ μ).2]⟩⟩
  rw [hshift, SaddlePoint.isSaddlePoint_stabilizedLagrangian_iff ha_symm ha_psd hs_symm hs_psd]
  rw [Matrix.stabilizedSaddleMatrix_mulVec_sumElim, zero_mulVec, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    congr 1
    · ext i
      have hi := h1 (Pi.single i 1)
      simp only [a, rodBilinForm, Matrix.toLinearMap₂'_apply', bL, rodConstraintBilin,
        LinearMap.coe_mk, AddHom.coe_mk, f, rodLinearForm] at hi
      rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_spatialRodNormalMatrix P w).eq,
        dotProduct_single, mul_one, single_dotProduct, one_mul] at hi
      rw [dotProduct_mulVec] at hi
      have hCsingle : lam ᵥ* C ⬝ᵥ Pi.single i 1 = (Cᵀ *ᵥ lam) i := by
        rw [← mulVec_transpose, dotProduct_single, mul_one]
      rw [hCsingle] at hi
      simpa only [Pi.add_apply] using hi
    · ext j
      have hj := h2 (Pi.single j 1)
      simp only [bL, rodConstraintBilin, LinearMap.coe_mk, AddHom.coe_mk, s,
        LinearMap.zero_apply, sub_zero, g, rodLinearForm, single_dotProduct, one_mul] at hj
      exact hj
  · intro h
    have hfst : spatialRodNormalMatrix P w *ᵥ η + Cᵀ *ᵥ lam = spatialRodRhs P w uBar := by
      ext i; exact congrFun h (Sum.inl i)
    have hsnd : C *ᵥ η = ϱ := by
      ext j; exact congrFun h (Sum.inr j)
    refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · simp only [a, rodBilinForm, Matrix.toLinearMap₂'_apply', bL, rodConstraintBilin,
        LinearMap.coe_mk, AddHom.coe_mk, f, rodLinearForm]
      have hdot : v ⬝ᵥ (spatialRodNormalMatrix P w *ᵥ η + Cᵀ *ᵥ lam) =
          v ⬝ᵥ spatialRodRhs P w uBar := congrArg (v ⬝ᵥ ·) hfst
      rw [dotProduct_add] at hdot
      have h1 : v ⬝ᵥ spatialRodNormalMatrix P w *ᵥ η = η ⬝ᵥ spatialRodNormalMatrix P w *ᵥ v := by
        rw [dotProduct_mulVec, ← mulVec_transpose, (isSymm_spatialRodNormalMatrix P w).eq,
          dotProduct_comm]
      have h2 : v ⬝ᵥ Cᵀ *ᵥ lam = lam ⬝ᵥ C *ᵥ v := by
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
      rw [h1, h2] at hdot
      exact hdot
    · simp only [bL, rodConstraintBilin, LinearMap.coe_mk, AddHom.coe_mk, s,
        LinearMap.zero_apply, sub_zero, g, rodLinearForm]
      rw [hsnd]

/-- Exact quadratic excess identity for constrained spatial ROD minimization: if `Sum.elim ηHat lam`
solves `\eqref{eq:systemLSconstrained}` and `ξ` is feasible (`C *ᵥ ξ = ϱ`), then
`spatialRodCost P w uBar ξ - spatialRodCost P w uBar ηHat` equals
`(1 / 2) * (ξ - ηHat) ⬝ᵥ 𝒜 *ᵥ (ξ - ηHat)`. -/
theorem spatialRodCost_sub_saddle_eq {Q N p : ℕ}
    (P : Matrix (Fin Q) (Fin N) ℝ) (w uBar : Fin Q → ℝ)
    (C : Matrix (Fin p) (Fin N) ℝ) (ϱ : Fin p → ℝ)
    {ηHat ξ : Fin N → ℝ} {lam : Fin p → ℝ}
    (hsaddle : Matrix.stabilizedSaddleMatrix (spatialRodNormalMatrix P w) C 0 *ᵥ Sum.elim ηHat lam =
      Sum.elim (spatialRodRhs P w uBar) ϱ)
    (hξ : C *ᵥ ξ = ϱ) :
    spatialRodCost P w uBar ξ - spatialRodCost P w uBar ηHat =
      (1 / 2 : ℝ) * ((ξ - ηHat) ⬝ᵥ spatialRodNormalMatrix P w *ᵥ (ξ - ηHat)) := by
  rw [Matrix.stabilizedSaddleMatrix_mulVec_sumElim, zero_mulVec, sub_zero] at hsaddle
  have h1 : spatialRodNormalMatrix P w *ᵥ ηHat + Cᵀ *ᵥ lam = spatialRodRhs P w uBar := by
    ext i; exact congrFun hsaddle (Sum.inl i)
  have h2 : C *ᵥ ηHat = ϱ := by
    ext j; exact congrFun hsaddle (Sum.inr j)
  have hfeas : C *ᵥ (ξ - ηHat) = 0 := by rw [mulVec_sub, hξ, h2, sub_self]
  have hres : (ξ - ηHat) ⬝ᵥ (spatialRodNormalMatrix P w *ᵥ ηHat - spatialRodRhs P w uBar) = 0 := by
    have hsub : spatialRodNormalMatrix P w *ᵥ ηHat - spatialRodRhs P w uBar = -(Cᵀ *ᵥ lam) := by
      ext i
      have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
      linarith
    rw [hsub, dotProduct_neg, dotProduct_comm (ξ - ηHat) (Cᵀ *ᵥ lam),
      dotProduct_comm (Cᵀ *ᵥ lam) (ξ - ηHat), dotProduct_mulVec, vecMul_transpose,
      hfeas, zero_dotProduct, neg_zero]
  have hadd := spatialRodCost_add P w uBar ηHat (ξ - ηHat)
  rw [add_sub_cancel, hres, zero_add] at hadd
  exact hadd

/-- **Global constrained optimality of the spatial ROD saddle-point solution**: when `∀ q, 0 ≤ w q`,
any solution `(ηHat, lam)` of `\eqref{eq:systemLSconstrained}` globally minimizes `spatialRodCost`
over `{ξ | C *ᵥ ξ = ϱ}`, and uniquely so when `spatialRodNormalMatrix P w` is positive definite. -/
theorem isMin_spatialRodCost_of_saddle {Q N p : ℕ}
    (P : Matrix (Fin Q) (Fin N) ℝ) {w : Fin Q → ℝ} (hw : ∀ q : Fin Q, 0 ≤ w q)
    (uBar : Fin Q → ℝ) (C : Matrix (Fin p) (Fin N) ℝ) (ϱ : Fin p → ℝ)
    {ηHat : Fin N → ℝ} {lam : Fin p → ℝ}
    (hsaddle : Matrix.stabilizedSaddleMatrix (spatialRodNormalMatrix P w) C 0 *ᵥ Sum.elim ηHat lam =
      Sum.elim (spatialRodRhs P w uBar) ϱ) :
    (∀ ξ : Fin N → ℝ, C *ᵥ ξ = ϱ →
      spatialRodCost P w uBar ηHat ≤ spatialRodCost P w uBar ξ) ∧
    ((spatialRodNormalMatrix P w).PosDef → ∀ ξ : Fin N → ℝ, C *ᵥ ξ = ϱ →
      spatialRodCost P w uBar ξ = spatialRodCost P w uBar ηHat → ξ = ηHat) := by
  refine ⟨fun ξ hξ ↦ ?_, fun h𝒜 ξ hξ heq ↦ ?_⟩
  · have hdiff := spatialRodCost_sub_saddle_eq P w uBar C ϱ hsaddle hξ
    have hpsd : 0 ≤ (ξ - ηHat) ⬝ᵥ spatialRodNormalMatrix P w *ᵥ (ξ - ηHat) := by
      simpa only [star_trivial] using
        (spatialRodNormalMatrix_posSemidef P hw).dotProduct_mulVec_nonneg (ξ - ηHat)
    linarith
  · have hdiff := spatialRodCost_sub_saddle_eq P w uBar C ϱ hsaddle hξ
    rw [heq, sub_self] at hdiff
    by_contra hne
    have hpos : 0 < (ξ - ηHat) ⬝ᵥ spatialRodNormalMatrix P w *ᵥ (ξ - ηHat) := by
      simpa only [star_trivial] using h𝒜.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith

/-- Saddle-point system size `9 × 9` for spatial $\mathcal{P}_2$ (`N = 6`) with `p = 3` boundary
constraints (Section 6, line 1504). -/
theorem spatialRodSaddleDim_two :
    Fintype.card (MvPolynomial.PrincipalLattice 2 2 ⊕ Fin 3) = 9 := by
  rw [Fintype.card_sum, card_principalLattice_two, Fintype.card_fin]

/-- Saddle-point system size `14 × 14` for spatial $\mathcal{P}_3$ (`N = 10`) with `p = 4` boundary
constraints (Section 6, line 1505). -/
theorem spatialRodSaddleDim_three :
    Fintype.card (MvPolynomial.PrincipalLattice 2 3 ⊕ Fin 4) = 14 := by
  rw [Fintype.card_sum, card_principalLattice_two, Fintype.card_fin]

end SpatialSaddleSystem

end RobinSaddlePoint

/-! ### 4. Space-Time ROD Simplified Optimization and Mode/Constraint Reduction -/

section SpaceTimeRod

/-- Space-time ROD simplified quadratic cost functional
$\hat{\mathcal{J}}(\eta) = \frac{1}{2} \|\eta - \hat{q}\|_2^2$ (line 930). -/
def spaceTimeRodCost {Q : ℕ} (qHat η : Fin Q → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin Q, (η l - qHat l) ^ 2

theorem spaceTimeRodCost_def {Q : ℕ} (qHat η : Fin Q → ℝ) :
    spaceTimeRodCost qHat η = (1 / 2 : ℝ) * ∑ l : Fin Q, (η l - qHat l) ^ 2 := rfl

@[simp, grind =]
theorem spaceTimeRodCost_apply {Q : ℕ} (qHat η : Fin Q → ℝ) :
    spaceTimeRodCost qHat η = (1 / 2 : ℝ) * ∑ l : Fin Q, (η l - qHat l) ^ 2 := rfl

/-- Unconditional invertibility equivalence for the space-time ROD saddle-point matrix
`\eqref{eq:systemLSconstrained2}` (`stabilizedSaddleMatrix 1 C 0`). -/
theorem isUnit_spaceTimeRodSaddle_iff {Q p : ℕ} (C : Matrix (Fin p) (Fin Q) ℝ) :
    IsUnit (Matrix.stabilizedSaddleMatrix (1 : Matrix (Fin Q) (Fin Q) ℝ) C 0) ↔
      C.HasFullRowRank :=
  Matrix.isUnit_stabilizedSaddleMatrix_zero_iff PosDef.one

/-- Closed-form Schur-complement Lagrange multiplier
$\hat{\lambda} = (C C^T)^{-1} (C \hat{q} - \varrho)$ for `\eqref{eq:systemLSconstrained2}`. -/
def spaceTimeRodMultiplier {Q p : ℕ} (C : Matrix (Fin p) (Fin Q) ℝ)
    (qHat : Fin Q → ℝ) (ϱ : Fin p → ℝ) : Fin p → ℝ :=
  (C * Cᵀ)⁻¹ *ᵥ (C *ᵥ qHat - ϱ)

/-- Closed-form Schur-complement projection
$\hat{\eta} = \hat{q} - C^T (C C^T)^{-1} (C \hat{q} - \varrho)$ solving
`\eqref{eq:systemLSconstrained2}`. -/
def spaceTimeRodProj {Q p : ℕ} (C : Matrix (Fin p) (Fin Q) ℝ)
    (qHat : Fin Q → ℝ) (ϱ : Fin p → ℝ) : Fin Q → ℝ :=
  qHat - Cᵀ *ᵥ spaceTimeRodMultiplier C qHat ϱ

theorem spaceTimeRodMultiplier_def {Q p : ℕ} (C : Matrix (Fin p) (Fin Q) ℝ)
    (qHat : Fin Q → ℝ) (ϱ : Fin p → ℝ) :
    spaceTimeRodMultiplier C qHat ϱ = (C * Cᵀ)⁻¹ *ᵥ (C *ᵥ qHat - ϱ) := rfl

theorem spaceTimeRodProj_def {Q p : ℕ} (C : Matrix (Fin p) (Fin Q) ℝ)
    (qHat : Fin Q → ℝ) (ϱ : Fin p → ℝ) :
    spaceTimeRodProj C qHat ϱ = qHat - Cᵀ *ᵥ spaceTimeRodMultiplier C qHat ϱ := rfl

/-- When `C.HasFullRowRank`, `spaceTimeRodProj C qHat ϱ` satisfies the constraint
`C *ᵥ ηHat = ϱ`. -/
theorem spaceTimeRodProj_constraint {Q p : ℕ} {C : Matrix (Fin p) (Fin Q) ℝ}
    (hC : C.HasFullRowRank) (qHat : Fin Q → ℝ) (ϱ : Fin p → ℝ) :
    C *ᵥ spaceTimeRodProj C qHat ϱ = ϱ := by
  have hunit : IsUnit (C * Cᵀ) := hC.posDef_mul_transpose.isUnit
  have hmul : (C * Cᵀ) * (C * Cᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((C * Cᵀ).isUnit_iff_isUnit_det.mp hunit)
  rw [spaceTimeRodProj_def, spaceTimeRodMultiplier_def, mulVec_sub, mulVec_mulVec,
    mulVec_mulVec, hmul, one_mulVec]
  abel

/-- When `C.HasFullRowRank`, the Schur-complement pair `(spaceTimeRodProj, spaceTimeRodMultiplier)`
solves the space-time ROD saddle-point system `\eqref{eq:systemLSconstrained2}`. -/
theorem spaceTimeRodSaddle_mulVec_proj {Q p : ℕ} {C : Matrix (Fin p) (Fin Q) ℝ}
    (hC : C.HasFullRowRank) (qHat : Fin Q → ℝ) (ϱ : Fin p → ℝ) :
    Matrix.stabilizedSaddleMatrix (1 : Matrix (Fin Q) (Fin Q) ℝ) C 0 *ᵥ
        Sum.elim (spaceTimeRodProj C qHat ϱ) (spaceTimeRodMultiplier C qHat ϱ) =
      Sum.elim qHat ϱ := by
  rw [Matrix.stabilizedSaddleMatrix_mulVec_sumElim, one_mulVec, zero_mulVec, sub_zero,
    spaceTimeRodProj_constraint hC]
  congr 1
  rw [spaceTimeRodProj_def, sub_add_cancel]

/-- Exact Pythagorean identity for constrained space-time ROD projection: for any feasible `η`
(`C *ᵥ η = ϱ`), `∑ l, (η l - qHat l) ^ 2 = ∑ l, (ηHat l - qHat l) ^ 2 + ∑ l, (η l - ηHat l) ^ 2`.
-/
theorem spaceTimeRodCost_pythagorean {Q p : ℕ} {C : Matrix (Fin p) (Fin Q) ℝ}
    (hC : C.HasFullRowRank) (qHat : Fin Q → ℝ) (ϱ : Fin p → ℝ)
    {η : Fin Q → ℝ} (hη : C *ᵥ η = ϱ) :
    let ηHat := spaceTimeRodProj C qHat ϱ
    ∑ l : Fin Q, (η l - qHat l) ^ 2 =
      ∑ l : Fin Q, (ηHat l - qHat l) ^ 2 + ∑ l : Fin Q, (η l - ηHat l) ^ 2 := by
  intro ηHat
  let lam := spaceTimeRodMultiplier C qHat ϱ
  have hdiff : ηHat - qHat = -(Cᵀ *ᵥ lam) := by
    dsimp only [ηHat, lam]
    rw [spaceTimeRodProj_def]
    abel
  have hfeas : C *ᵥ (η - ηHat) = 0 := by
    rw [mulVec_sub, hη, spaceTimeRodProj_constraint hC, sub_self]
  have horth : (η - ηHat) ⬝ᵥ (ηHat - qHat) = 0 := by
    rw [hdiff, dotProduct_neg, dotProduct_comm (η - ηHat) (Cᵀ *ᵥ lam),
      dotProduct_comm (Cᵀ *ᵥ lam) (η - ηHat), dotProduct_mulVec, vecMul_transpose,
      hfeas, zero_dotProduct, neg_zero]
  have hsum : ∑ l : Fin Q, (η l - qHat l) ^ 2 =
      ∑ l : Fin Q, (ηHat l - qHat l) ^ 2 + ∑ l : Fin Q, (η l - ηHat l) ^ 2 +
        2 * ((η - ηHat) ⬝ᵥ (ηHat - qHat)) := by
    simp only [dotProduct, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsum, horth, mul_zero, add_zero]

/-- Unique global constrained optimality of `spaceTimeRodProj C qHat ϱ` over `{η | C *ᵥ η = ϱ}`.
-/
theorem isMin_spaceTimeRodCost_iff {Q p : ℕ} {C : Matrix (Fin p) (Fin Q) ℝ}
    (hC : C.HasFullRowRank) (qHat : Fin Q → ℝ) (ϱ : Fin p → ℝ) :
    let ηHat := spaceTimeRodProj C qHat ϱ
    (∀ η : Fin Q → ℝ, C *ᵥ η = ϱ → spaceTimeRodCost qHat ηHat ≤ spaceTimeRodCost qHat η) ∧
    (∀ η : Fin Q → ℝ, C *ᵥ η = ϱ → spaceTimeRodCost qHat η = spaceTimeRodCost qHat ηHat →
      η = ηHat) := by
  intro ηHat
  refine ⟨fun η hη ↦ ?_, fun η hη heq ↦ ?_⟩
  · have hpy := spaceTimeRodCost_pythagorean hC qHat ϱ hη
    dsimp only at hpy
    have hnn : 0 ≤ ∑ l : Fin Q, (η l - ηHat l) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [spaceTimeRodCost_def, spaceTimeRodCost_def, hpy]
    linarith
  · have hpy := spaceTimeRodCost_pythagorean hC qHat ϱ hη
    dsimp only at hpy
    rw [spaceTimeRodCost_def, spaceTimeRodCost_def] at heq
    have hzero : ∑ l : Fin Q, (η l - ηHat l) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hzero
    ext l
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hzero l (Finset.mem_univ l)))

/-- Idempotence on feasible vectors: if `C *ᵥ qHat = ϱ`, then
`spaceTimeRodProj C qHat ϱ = qHat`. -/
theorem spaceTimeRodProj_eq_self_of_constraint {Q p : ℕ} (C : Matrix (Fin p) (Fin Q) ℝ)
    {qHat : Fin Q → ℝ} {ϱ : Fin p → ℝ} (hfeas : C *ᵥ qHat = ϱ) :
    spaceTimeRodProj C qHat ϱ = qHat := by
  rw [spaceTimeRodProj_def, spaceTimeRodMultiplier_def, hfeas, sub_self, mulVec_zero, mulVec_zero,
    sub_zero]

/-- Exact binomial identity `3 * (M + 3).choose 3 = (M + 3) * (M + 2).choose 2` connecting
space-time polynomial dimension to 2D spatial polynomial dimension (line 398, line 968). -/
theorem three_mul_choose_three_eq (M : ℕ) :
    3 * (M + 3).choose 3 = (M + 3) * (M + 2).choose 2 := by
  have h := Nat.add_one_mul_choose_eq (M + 2) 2
  simpa only [show M + 2 + 1 = M + 3 by omega, show (2 : ℕ) + 1 = 3 by norm_num, mul_comm] using
    h.symm

/-- **Mode reduction comparison (lines 270, 968)**: for `M ≥ 1`, a single space-time ROD
reconstruction uses strictly fewer modes than `M + 1` independent spatial reconstructions
(`(M + 3).choose 3 < (M + 1) * (M + 2).choose 2`: `4 < 6`, `10 < 18`, `20 < 40`, ...). -/
theorem choose_three_lt_mul_choose_two {M : ℕ} (hM : 1 ≤ M) :
    (M + 3).choose 3 < (M + 1) * (M + 2).choose 2 := by
  have hpos : 0 < (M + 2).choose 2 := Nat.choose_pos (by omega)
  have heq := three_mul_choose_three_eq M
  have hlt : M + 3 < 3 * (M + 1) := by omega
  nlinarith

/-- **Constraint reduction comparison (line 969)**: for `M ≥ 1`, the number of spatial modes
`(M + 2).choose 2` is strictly less than `(M + 1) ^ 2` (`3 < 4`, `6 < 9`, `10 < 16`, ...). -/
theorem choose_two_lt_sq_succ {M : ℕ} (hM : 1 ≤ M) :
    (M + 2).choose 2 < (M + 1) ^ 2 := by
  rw [Nat.choose_two_right]
  have h1 : M + 2 - 1 = M + 1 := by omega
  rw [h1]
  have hmul : (M + 2) * (M + 1) < 2 * (M + 1) ^ 2 := by nlinarith
  omega

end SpaceTimeRod

/-! ### 5. Space-Time $L^2$-Projection for Slip-Wall Variable Transformation (Section 5.3.1) -/

section SpaceTimeL2Projection

/-- Space-time Lebesgue product measure `volume.prod volume` on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
abbrev spaceTimeVolume : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ)

/-- Space-time $L^2$ Gram matrix on `K × [t₀, t₁]` for a finite family
`θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ` (line 991). -/
def spaceTimeGramMatrix {Q : ℕ} (θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) : Matrix (Fin Q) (Fin Q) ℝ :=
  Matrix.of fun i j ↦ ∫ z in K ×ˢ Set.Icc t₀ t₁, θ i z * θ j z ∂spaceTimeVolume

/-- Space-time $L^2$-projection right-hand side vector for a scalar target field `V` on
`K × [t₀, t₁]` (line 991). -/
def spaceTimeL2ProjRhs {Q : ℕ} (θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ)
    (V : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) : Fin Q → ℝ :=
  fun i ↦ ∫ z in K ×ˢ Set.Icc t₀ t₁, θ i z * V z ∂spaceTimeVolume

theorem spaceTimeGramMatrix_def {Q : ℕ} (θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) :
    spaceTimeGramMatrix θ K t₀ t₁ =
      Matrix.of fun i j ↦ ∫ z in K ×ˢ Set.Icc t₀ t₁, θ i z * θ j z ∂spaceTimeVolume := rfl

@[simp, grind =]
theorem spaceTimeGramMatrix_apply {Q : ℕ} (θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) (i j : Fin Q) :
    spaceTimeGramMatrix θ K t₀ t₁ i j =
      ∫ z in K ×ˢ Set.Icc t₀ t₁, θ i z * θ j z ∂spaceTimeVolume := rfl

theorem spaceTimeL2ProjRhs_def {Q : ℕ} (θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ)
    (V : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    spaceTimeL2ProjRhs θ K t₀ t₁ V =
      fun i ↦ ∫ z in K ×ˢ Set.Icc t₀ t₁, θ i z * V z ∂spaceTimeVolume := rfl

@[simp, grind =]
theorem spaceTimeL2ProjRhs_apply {Q : ℕ} (θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ)
    (V : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (i : Fin Q) :
    spaceTimeL2ProjRhs θ K t₀ t₁ V i =
      ∫ z in K ×ˢ Set.Icc t₀ t₁, θ i z * V z ∂spaceTimeVolume := rfl

/-- Symmetry of `spaceTimeGramMatrix θ K t₀ t₁`. -/
theorem isSymm_spaceTimeGramMatrix {Q : ℕ} (θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 2))) (t₀ t₁ : ℝ) :
    (spaceTimeGramMatrix θ K t₀ t₁).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, spaceTimeGramMatrix_apply]
  congr 1; ext z; ring

private lemma poly_prod_continuous_of_mem {M : ℕ}
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M) :
    Continuous f :=
  (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hf).1.continuous

private lemma integrableOn_sum_fin {Q : ℕ} (f : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ)
    {D : Set (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hf : ∀ i : Fin Q, IntegrableOn (f i) D spaceTimeVolume) :
    IntegrableOn (fun z ↦ ∑ i : Fin Q, f i z) D spaceTimeVolume := by
  change Integrable (fun z ↦ ∑ i : Fin Q, f i z) (spaceTimeVolume.restrict D)
  exact integrable_finsetSum Finset.univ fun i _ ↦ hf i

private lemma setIntegral_spaceTime_quadForm {Q : ℕ}
    {θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K)
    {t₀ t₁ : ℝ}
    (hθ_cont : ∀ i : Fin Q, Continuous (θ i)) (c : Fin Q → ℝ) :
    star c ⬝ᵥ spaceTimeGramMatrix θ K t₀ t₁ *ᵥ c =
      ∫ z in K ×ˢ Set.Icc t₀ t₁, (∑ i : Fin Q, c i * θ i z) ^ 2 ∂spaceTimeVolume := by
  let D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := K ×ˢ Set.Icc t₀ t₁
  have hD_comp : IsCompact D := hK_comp.prod isCompact_Icc
  have hint : ∀ i j : Fin Q,
      IntegrableOn (fun z ↦ c i * θ i z * (c j * θ j z)) D spaceTimeVolume :=
    fun i j ↦ (((continuous_const.mul (hθ_cont i)).mul
      (continuous_const.mul (hθ_cont j))).continuousOn).integrableOn_compact hD_comp
  have hexp : (fun z ↦ (∑ i : Fin Q, c i * θ i z) ^ 2) =
      fun z ↦ ∑ i : Fin Q, ∑ j : Fin Q, (c i * θ i z) * (c j * θ j z) := by
    ext z
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hint_i : ∀ i : Fin Q,
      IntegrableOn (fun z ↦ ∑ j : Fin Q, (c i * θ i z) * (c j * θ j z)) D spaceTimeVolume :=
    fun i ↦ integrableOn_sum_fin _ (hint i)
  rw [hexp, integral_finsetSum _ fun i _ ↦ hint_i i]
  simp only [star_trivial, dotProduct, mulVec, spaceTimeGramMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : (fun z ↦ c i * θ i z * (c j * θ j z)) =
      fun z ↦ (c i * c j) * (θ i z * θ j z) := by
    ext z; ring
  rw [hconst, integral_const_mul]
  ring

/-- **Positive definiteness of the space-time $L^2$ Gram matrix (`\eqref{eq:proj}`)**: for any
compact cell `K` with nonempty interior, time step `t₀ < t₁`, and linearly independent family
`θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ` inside `Module.polyFunSubmodule _ M`,
`spaceTimeGramMatrix θ K t₀ t₁` is positive definite (and hence invertible). -/
theorem posDef_spaceTimeGramMatrix {Q M : ℕ}
    {θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hθ_mem : ∀ i : Fin Q, θ i ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M)
    (hθ_li : LinearIndependent ℝ θ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    (spaceTimeGramMatrix θ K t₀ t₁).PosDef := by
  let D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := K ×ˢ Set.Icc t₀ t₁
  have hD_comp : IsCompact D := hK_comp.prod isCompact_Icc
  have hD_int : (interior D).Nonempty := by
    rw [interior_prod_eq, interior_Icc]
    exact hK_int.prod ⟨(t₀ + t₁) / 2, by linarith, by linarith⟩
  have hθ_cont : ∀ i : Fin Q, Continuous (θ i) := fun i ↦ poly_prod_continuous_of_mem (hθ_mem i)
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_spaceTimeGramMatrix θ K t₀ t₁)) fun c hc ↦ ?_
  rw [setIntegral_spaceTime_quadForm hK_comp hθ_cont c]
  let f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ ∑ i : Fin Q, c i * θ i z
  have hf_mem : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M := by
    have hsum : f = ∑ i : Fin Q, c i • θ i := by
      ext z; simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (c i) (hθ_mem i)
  have hf_cont : Continuous f := poly_prod_continuous_of_mem hf_mem
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hc
    ext i
    have hlin : (∑ j : Fin Q, c j • θ j) = 0 := by
      ext z
      simpa only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        congrFun hf0 z
    exact Fintype.linearIndependent_iff.mp hθ_li c hlin i
  have hex_int : ∃ z₀ ∈ interior D, f z₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hInt : (interior (interior D)).Nonempty := by rwa [interior_interior]
    exact hf_ne (FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hInt hf_mem hall)
  obtain ⟨z₀, hz₀_int, hz₀_ne⟩ := hex_int
  let U : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := interior D ∩ {z | (f z₀) ^ 2 / 2 < (f z) ^ 2}
  have hU_open : IsOpen U := isOpen_interior.inter (isOpen_lt continuous_const (hf_cont.pow 2))
  have hz₀_U : z₀ ∈ U := ⟨hz₀_int, half_lt_self (sq_pos_of_ne_zero hz₀_ne)⟩
  have hU_sub : U ⊆ D := Set.inter_subset_left.trans interior_subset
  have hU_pos : 0 < spaceTimeVolume U := hU_open.measure_pos spaceTimeVolume ⟨z₀, hz₀_U⟩
  have hD_fin : spaceTimeVolume D ≠ ⊤ := hD_comp.measure_lt_top.ne
  have hU_fin : spaceTimeVolume U ≠ ⊤ := ne_top_of_le_ne_top hD_fin (measure_mono hU_sub)
  have hU_real_pos : 0 < spaceTimeVolume.real U := ENNReal.toReal_pos hU_pos.ne' hU_fin
  have hc₀_pos : 0 < (f z₀) ^ 2 / 2 := half_pos (sq_pos_of_ne_zero hz₀_ne)
  have hint_sq : IntegrableOn (fun z ↦ (f z) ^ 2) D spaceTimeVolume :=
    (hf_cont.pow 2).continuousOn.integrableOn_compact hD_comp
  have h1 :
      ((f z₀) ^ 2 / 2) * spaceTimeVolume.real U ≤
        ∫ z in U, (f z) ^ 2 ∂spaceTimeVolume := by
    have hconst : ((f z₀) ^ 2 / 2) * spaceTimeVolume.real U =
        ∫ _ in U, (f z₀) ^ 2 / 2 ∂spaceTimeVolume := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const hU_fin) (hint_sq.mono_set hU_sub)
      hU_open.measurableSet fun z hz ↦ le_of_lt hz.2
  have h2 : ∫ z in U, (f z) ^ 2 ∂spaceTimeVolume ≤ ∫ z in D, (f z) ^ 2 ∂spaceTimeVolume :=
    setIntegral_mono_set hint_sq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hU_sub.eventuallySubset
  exact lt_of_lt_of_le (mul_pos hc₀_pos hU_real_pos) (h1.trans h2)

/-- Unique solvability of the space-time $L^2$-projection system `\eqref{eq:proj}`. -/
theorem existsUnique_spaceTimeL2Proj {Q M : ℕ}
    {θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hθ_mem : ∀ i : Fin Q, θ i ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M)
    (hθ_li : LinearIndependent ℝ θ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (V : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) :
    ∃! vHat : Fin Q → ℝ,
      spaceTimeGramMatrix θ K t₀ t₁ *ᵥ vHat = spaceTimeL2ProjRhs θ K t₀ t₁ V := by
  classical
  have hG : (spaceTimeGramMatrix θ K t₀ t₁).PosDef :=
    posDef_spaceTimeGramMatrix hθ_mem hθ_li hK_comp hK_int ht
  obtain ⟨U, hU⟩ := hG.isUnit
  refine ⟨(↑U⁻¹ : Matrix (Fin Q) (Fin Q) ℝ) *ᵥ spaceTimeL2ProjRhs θ K t₀ t₁ V, ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [← hU, mulVec_mulVec, Units.mul_inv, one_mulVec]
  · rw [← hv, ← hU, mulVec_mulVec, Units.inv_mul, one_mulVec]

/-- Space-time $L^2$-orthogonality of the projection residual: if `vHat` solves `\eqref{eq:proj}`
and `V` is integrable with each `θ i` against `K × [t₀, t₁]`, then
`∫ z in K ×ˢ Icc t₀ t₁, θ i z * (∑ l, θ l z * vHat l - V z) = 0` for every `i`. -/
theorem spaceTimeL2Proj_orthogonal {Q M : ℕ}
    {θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hθ_mem : ∀ i : Fin Q, θ i ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K)
    {t₀ t₁ : ℝ} {V : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hV_int : ∀ i : Fin Q,
      IntegrableOn (fun z ↦ θ i z * V z) (K ×ˢ Set.Icc t₀ t₁) spaceTimeVolume)
    {vHat : Fin Q → ℝ}
    (hv : spaceTimeGramMatrix θ K t₀ t₁ *ᵥ vHat = spaceTimeL2ProjRhs θ K t₀ t₁ V) (i : Fin Q) :
    ∫ z in K ×ˢ Set.Icc t₀ t₁,
      θ i z * (∑ l : Fin Q, θ l z * vHat l - V z) ∂spaceTimeVolume = 0 := by
  let D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := K ×ˢ Set.Icc t₀ t₁
  have hD_comp : IsCompact D := hK_comp.prod isCompact_Icc
  have hθ_cont : ∀ j : Fin Q, Continuous (θ j) := fun j ↦ poly_prod_continuous_of_mem (hθ_mem j)
  have hint_ij : ∀ l : Fin Q,
      IntegrableOn (fun z ↦ θ i z * (θ l z * vHat l)) D spaceTimeVolume :=
    fun l ↦ (((hθ_cont i).mul ((hθ_cont l).mul continuous_const)).continuousOn
      ).integrableOn_compact hD_comp
  have hint_sum :
      IntegrableOn (fun z ↦ θ i z * ∑ l : Fin Q, θ l z * vHat l) D spaceTimeVolume := by
    have hfun : (fun z ↦ θ i z * ∑ l : Fin Q, θ l z * vHat l) =
        fun z ↦ ∑ l : Fin Q, θ i z * (θ l z * vHat l) := by
      ext z; rw [Finset.mul_sum]
    rw [hfun]
    exact integrableOn_sum_fin _ hint_ij
  have hsplit : (fun z ↦ θ i z * (∑ l : Fin Q, θ l z * vHat l - V z)) =
      fun z ↦ θ i z * (∑ l : Fin Q, θ l z * vHat l) - θ i z * V z := by
    ext z; ring
  rw [hsplit, integral_sub hint_sum (hV_int i)]
  have hrow := congrFun hv i
  rw [mulVec, dotProduct, spaceTimeL2ProjRhs_apply] at hrow
  have hsum_int : ∫ z in D, θ i z * ∑ l : Fin Q, θ l z * vHat l ∂spaceTimeVolume =
      ∑ l : Fin Q, spaceTimeGramMatrix θ K t₀ t₁ i l * vHat l := by
    have hfun : (fun z ↦ θ i z * ∑ l : Fin Q, θ l z * vHat l) =
        fun z ↦ ∑ l : Fin Q, (θ i z * θ l z) * vHat l := by
      ext z
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_l : ∀ l : Fin Q,
        IntegrableOn (fun z ↦ (θ i z * θ l z) * vHat l) D spaceTimeVolume :=
      fun l ↦ ((((hθ_cont i).mul (hθ_cont l)).mul continuous_const).continuousOn
        ).integrableOn_compact hD_comp
    rw [hfun, integral_finsetSum _ fun l _ ↦ hint_l l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_mul_const, spaceTimeGramMatrix_apply]
  rw [hsum_int, hrow, sub_self]

/-- Exact polynomial reproduction for `\eqref{eq:proj}` and `\eqref{eq:slipvariables}`: if `V z =
∑ l, θ l z * c l`, then `vHat = c` is the unique solution of `\eqref{eq:proj}`. -/
theorem spaceTimeL2Proj_reproduces {Q M : ℕ}
    {θ : Fin Q → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ}
    (hθ_mem : ∀ i : Fin Q, θ i ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2) × ℝ) M)
    (hθ_li : LinearIndependent ℝ θ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (c : Fin Q → ℝ) :
    let V : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ ∑ l : Fin Q, θ l z * c l
    ∀ vHat : Fin Q → ℝ,
      spaceTimeGramMatrix θ K t₀ t₁ *ᵥ vHat = spaceTimeL2ProjRhs θ K t₀ t₁ V ↔ vHat = c := by
  intro V vHat
  let D : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := K ×ˢ Set.Icc t₀ t₁
  have hD_comp : IsCompact D := hK_comp.prod isCompact_Icc
  have hθ_cont : ∀ j : Fin Q, Continuous (θ j) := fun j ↦ poly_prod_continuous_of_mem (hθ_mem j)
  have hV_rhs : spaceTimeGramMatrix θ K t₀ t₁ *ᵥ c = spaceTimeL2ProjRhs θ K t₀ t₁ V := by
    ext i
    rw [mulVec, dotProduct, spaceTimeL2ProjRhs_apply]
    have hfun : (fun z ↦ θ i z * V z) = fun z ↦ ∑ l : Fin Q, (θ i z * θ l z) * c l := by
      ext z
      dsimp only [V]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hint_l : ∀ l : Fin Q,
        IntegrableOn (fun z ↦ (θ i z * θ l z) * c l) D spaceTimeVolume :=
      fun l ↦ ((((hθ_cont i).mul (hθ_cont l)).mul continuous_const).continuousOn
        ).integrableOn_compact hD_comp
    rw [hfun, integral_finsetSum _ fun l _ ↦ hint_l l]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_mul_const, spaceTimeGramMatrix_apply]
  have hG : (spaceTimeGramMatrix θ K t₀ t₁).PosDef :=
    posDef_spaceTimeGramMatrix hθ_mem hθ_li hK_comp hK_int ht
  constructor
  · intro hv
    exact hG.mulVec_injective (hv.trans hV_rhs.symm)
  · intro hv
    rw [hv, hV_rhs]

end SpaceTimeL2Projection

/-! ### 6. Non-Vacuity Concrete $P_1$ Space-Time ROD Witness -/

section Witness

/-- Concrete `P_1` space-time ROD non-vacuity witness (`Q = 4`, `p = 1`): with boundary constraint
matrix `C = [[1, 1, 0, 0]]`, target `ϱ = ![2]`, predictor `qHat = ![1, 0, 1, 1]`, and perturbed
feasible candidate `η_alt = ![2, 0, 1, 1]`, `C.HasFullRowRank` holds, `stabilizedSaddleMatrix 1 C 0`
is invertible, `ηHat = ![3 / 2, 1 / 2, 1, 1]` satisfies `\eqref{eq:systemLSconstrained2}` and
`C *ᵥ ηHat = ϱ`, and `ηHat` strictly outperforms `η_alt`. -/
theorem exists_p1_spaceTimeRod_witness :
    ∃ (C : Matrix (Fin 1) (Fin 4) ℝ) (qHat η_alt : Fin 4 → ℝ) (ϱ : Fin 1 → ℝ),
      C.HasFullRowRank ∧
      IsUnit (Matrix.stabilizedSaddleMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) C 0) ∧
      C *ᵥ spaceTimeRodProj C qHat ϱ = ϱ ∧
      C *ᵥ η_alt = ϱ ∧
      Matrix.stabilizedSaddleMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) C 0 *ᵥ
          Sum.elim (spaceTimeRodProj C qHat ϱ) (spaceTimeRodMultiplier C qHat ϱ) =
        Sum.elim qHat ϱ ∧
      spaceTimeRodCost qHat (spaceTimeRodProj C qHat ϱ) < spaceTimeRodCost qHat η_alt := by
  let C : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 1, 0, 0]]
  let qHat : Fin 4 → ℝ := ![1, 0, 1, 1]
  let η_alt : Fin 4 → ℝ := ![2, 0, 1, 1]
  let ϱ : Fin 1 → ℝ := ![2]
  have hC : C.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0, 0, 0], ?_⟩
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    change (C *ᵥ ![y 0, 0, 0, 0]) 0 = y 0
    simp [C, mulVec, dotProduct, Fin.sum_univ_four]
  have hUnit : IsUnit (Matrix.stabilizedSaddleMatrix (1 : Matrix (Fin 4) (Fin 4) ℝ) C 0) :=
    (isUnit_spaceTimeRodSaddle_iff C).mpr hC
  have hAlt : C *ᵥ η_alt = ϱ := by
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp [C, η_alt, ϱ, mulVec, dotProduct, Fin.sum_univ_four]
  have hCCt : C * Cᵀ = Matrix.of ![![2]] := by
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    simp [C, Matrix.mul_apply, Fin.sum_univ_four]
    norm_num
  have hinv : (C * Cᵀ)⁻¹ = Matrix.of ![![1 / 2]] := by
    apply Matrix.inv_eq_left_inv
    rw [hCCt]
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    simp [Matrix.mul_apply]
  have hmult : spaceTimeRodMultiplier C qHat ϱ = ![-1 / 2] := by
    rw [spaceTimeRodMultiplier_def, hinv]
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp [C, qHat, ϱ, mulVec, dotProduct]
    norm_num
  have hproj : spaceTimeRodProj C qHat ϱ = ![3 / 2, 1 / 2, 1, 1] := by
    rw [spaceTimeRodProj_def, hmult]
    ext i
    fin_cases i <;> simp [C, qHat] <;> norm_num
  have hstrict : spaceTimeRodCost qHat (spaceTimeRodProj C qHat ϱ) <
      spaceTimeRodCost qHat η_alt := by
    rw [hproj]
    simp only [spaceTimeRodCost_def, Fin.sum_univ_four, qHat, η_alt]
    norm_num
  exact ⟨C, qHat, η_alt, ϱ, hC, hUnit, spaceTimeRodProj_constraint hC qHat ϱ, hAlt,
    spaceTimeRodSaddle_mulVec_proj hC qHat ϱ, hstrict⟩

end Witness

end Papers.arxiv_2312_07170
