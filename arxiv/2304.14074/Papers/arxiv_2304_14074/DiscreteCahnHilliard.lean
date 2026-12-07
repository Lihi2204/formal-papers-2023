module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Garai, Bankim C. Mandal, "Linear
   and Nonlinear Parareal Methods for the Cahn-Hilliard Equation", arXiv:2304.14074,
   https://arxiv.org/abs/2304.14074v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete 1D Cahn-Hilliard Spatial Operators and Amplification Matrices

This module formalizes the finite-difference spatial discretization and linearized/nonlinear
time-stepping operators for the 1D Cahn-Hilliard equation with homogeneous Dirichlet boundary
conditions from Section 2.1 and Section 3 of Gobinda Garai and Bankim C. Mandal, "Linear and
Nonlinear Parareal Methods for the Cahn-Hilliard Equation" (`arXiv:2304.14074v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_14074.discreteLaplacian`,
  `Papers.arxiv_2304_14074.laplacianEig`: the 1D Dirichlet discrete Laplacian
  `D_h = -(1 / h²) T_{Nx - 2}` (Eq. (3.2), `Parareal_for_CH.tex:132–141`), its exact negative
  eigenvalues `λ_p < 0`, symmetry, negative definiteness, invertibility, DST-I spectral
  diagonalization, and strict antitonicity / injectivity of the spectrum.
* `Papers.arxiv_2304_14074.gFun`,
  `Papers.arxiv_2304_14074.polyDenomMatrix`,
  `Papers.arxiv_2304_14074.coarseAmplification`,
  `Papers.arxiv_2304_14074.fineStepAmplification`,
  `Papers.arxiv_2304_14074.fineAmplification`: the amplification factors `g_i(y)`,
  denominator polynomials `I - i ΔT D_h + ε² ΔT D_h²`, coarse amplification operators `P_i`, and
  fine amplification operators `P_{J_i}`, with positive definiteness, symmetry, DST-I
  diagonalization, and strict `ℓ²` operator-norm contraction bounds.
* `Papers.arxiv_2304_14074.entryCube`,
  `Papers.arxiv_2304_14074.unlinApprox2Mat`,
  `Papers.arxiv_2304_14074.unlinApprox2Step`,
  `Papers.arxiv_2304_14074.unlinApprox3Step`,
  `Papers.arxiv_2304_14074.unlinApprox3LitMat`: the pointwise cubic nonlinearity, the
  unlinearized IMEX step operator (Eq. (2.4), `Parareal_for_CH.tex:108–110`), and the second
  linear-splitting step (Eq. (2.5), `Parareal_for_CH.tex:112–114`) together with singularity
  witnesses for the literal equation missing `D_h`.
* `Papers.arxiv_2304_14074.exists_unique_nonlinApprox1Step`,
  `Papers.arxiv_2304_14074.nonlinApprox1Step`,
  `Papers.arxiv_2304_14074.nonlinApprox1FineOp`: the uniquely determined nonlinear Eyre-type
  scheme (Eq. (2.3), `Parareal_for_CH.tex:104–106`), its existence/uniqueness, and global
  Lipschitz continuity.
* `Papers.arxiv_2304_14074.coOpNpa2Lit`,
  `Papers.arxiv_2304_14074.coOpNpa2`: the Newton-linearized NPA-II coarse propagator
  (Eq. (3.19), `Parareal_for_CH.tex:514–516`; literal source formula without `ε²` and corrected
  formula `P_3^m`).

## Source correspondence

* `Parareal_for_CH.tex` (`arXiv:2304.14074v1`):
  * Section 2.1, Eq. (2.3) (`Parareal_for_CH.tex:104–106`): `exists_unique_nonlinApprox1Step`,
    `nonlinApprox1Step`, `nonlinApprox1Step_spec`, `eq_nonlinApprox1Step_of_eq`,
    `nonlinApprox1Step_lipschitz`, `nonlinApprox1FineOp`, `nonlinApprox1FineOp_lipschitz`
  * Section 2.1, Eq. (2.4) (`Parareal_for_CH.tex:108–110`): `unlinApprox2Mat`,
    `isUnit_unlinApprox2Mat`, `unlinApprox2Step`, `unlinApprox2Step_spec`
  * Section 2.1, Eq. (2.5) (`Parareal_for_CH.tex:112–114`): `unlinApprox3Step`,
    `unlinApprox3Step_spec`, `unlinApprox3Step_linearized`, `unlinApprox3LitMat`,
    `not_isUnit_unlinApprox3LitMat`, `not_isUnit_unlinApprox3LitMat_fin2`
  * Section 3, Eq. (3.2) (`Parareal_for_CH.tex:132–141`, lines 159–164): `discreteLaplacian`,
    `laplacianEig`, `isSymm_discreteLaplacian`, `neg_discreteLaplacian_posDef`,
    `isUnit_discreteLaplacian`, `discreteLaplacian_eq_dstOneMatrix_mul_diagonal`,
    `laplacianEig_neg`, `laplacianEig_strictAnti`, `laplacianEig_injective`,
    `mulVec_discreteLaplacian_discreteSineMode`
  * Section 3, Eqs. (3.3a)–(3.4b) (`Parareal_for_CH.tex:146–166`): `gFun`, `polyDenomMatrix`,
    `coarseAmplification`, `fineStepAmplification`, `fineAmplification`,
    `l2_opNorm_coarseAmplification_pos`, `l2_opNorm_coarseAmplification_lt_one`,
    `l2_opNorm_fine_sub_coarse_lt_one`
  * Section 3, Eqs. (3.17)–(3.19) (`Parareal_for_CH.tex:506–516`): `coOpNpa2Lit`, `coOpNpa2`,
    `coOpNpa2Lit_eq_coOpNpa2_one`, `l2_opNorm_coOpNpa2_le_one`, `l2_opNorm_coOpNpa2_lt_one`

## Formalization Notes

1. In Eq. (2.5) (Section 2.1, `Parareal_for_CH.tex:113`), the last term `+ 2 \Delta t u_j^{n+1}`
   omits the discrete Laplacian `D_h` needed for the Cahn–Hilliard gradient flow (`+ 2 \Delta t D_h
   u_j^{n+1}`); the literal LHS matrix `unlinApprox3LitMat` fails invertibility on genuine grids
   such as `Nx = 4, h = 1, Δt = 4 / 7, ε = 1 / 2` (`not_isUnit_unlinApprox3LitMat_fin2`) and
   `Nx = 3, h = 1, Δt = 1, ε = 1 / 2` (`not_isUnit_unlinApprox3LitMat`), whereas the repaired
   operator `unlinApprox3Step` is unconditionally invertible and recovers
   `coarseAmplification ... 2`.
2. In Eq. (3.19) (Section 3, `Parareal_for_CH.tex:515`), the factor `\varepsilon^2` on
   `\Delta T D_h^2` is omitted in print (`coOpNpa2Lit`), whereas Eq. (3.18)
   (`Parareal_for_CH.tex:511`) and `P_3` retain `\varepsilon^2` (`coOpNpa2`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2304_14074

/-! ### 1. Discrete 1D Dirichlet Laplacian `D_h` -/

section DiscreteLaplacian

/-- The `(Nx - 2) × (Nx - 2)` discrete 1D Dirichlet Laplacian `D_h = (1 / h²) tridiag(1, -2, 1)`,
defined as `-Matrix.dirichletLaplacian1D (Nx - 2) h`. -/
noncomputable def discreteLaplacian (Nx : ℕ) (h : ℝ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  -(Matrix.dirichletLaplacian1D (Nx - 2) h)

/-- Definitional unfolding of `discreteLaplacian`. -/
theorem discreteLaplacian_def (Nx : ℕ) (h : ℝ) :
    discreteLaplacian Nx h = -(Matrix.dirichletLaplacian1D (Nx - 2) h) := by
  rfl

/-- Entrywise stencil formula for `discreteLaplacian`, matching `(1 / h²) tridiag(1, -2, 1)`. -/
@[simp, grind =]
theorem discreteLaplacian_apply (Nx : ℕ) (h : ℝ) (i j : Fin (Nx - 2)) :
    discreteLaplacian Nx h i j =
      (1 / h ^ 2) *
        (if i.1 = j.1 then -2
         else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
         else 0) := by
  rw [discreteLaplacian_def, Matrix.neg_apply, Matrix.dirichletLaplacian1D_apply,
    Matrix.poissonTridiag_apply]
  split_ifs <;> ring

/-- `discreteLaplacian Nx h` is symmetric. -/
theorem isSymm_discreteLaplacian (Nx : ℕ) (h : ℝ) : (discreteLaplacian Nx h).IsSymm :=
  (Matrix.isSymm_dirichletLaplacian1D (Nx - 2) h).neg

/-- `-discreteLaplacian Nx h` is symmetric positive definite whenever `h ≠ 0`. -/
theorem neg_discreteLaplacian_posDef (Nx : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (-discreteLaplacian Nx h).PosDef := by
  rw [discreteLaplacian_def, neg_neg]
  exact Matrix.posDef_dirichletLaplacian1D (Nx - 2) hh

/-- `discreteLaplacian Nx h` is invertible (`IsUnit`) whenever `h ≠ 0`. -/
theorem isUnit_discreteLaplacian (Nx : ℕ) {h : ℝ} (hh : h ≠ 0) :
    IsUnit (discreteLaplacian Nx h) := by
  have hneg : IsUnit (-discreteLaplacian Nx h) := (neg_discreteLaplacian_posDef Nx hh).isUnit
  simpa using hneg.neg

/-- The `p`-th eigenvalue `λ_p = (2 / h²) * (cos(((p + 1) π) / (Nx - 1)) - 1)` of
`discreteLaplacian Nx h` for `p : Fin (Nx - 2)`. -/
noncomputable def laplacianEig (Nx : ℕ) (h : ℝ) (p : Fin (Nx - 2)) : ℝ :=
  (2 / h ^ 2) * (Real.cos (((p.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1)) - 1)

/-- Definitional unfolding of `laplacianEig`. -/
theorem laplacianEig_def (Nx : ℕ) (h : ℝ) (p : Fin (Nx - 2)) :
    laplacianEig Nx h p =
      (2 / h ^ 2) * (Real.cos (((p.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1)) - 1) := by
  rfl

/-- `laplacianEig Nx h p` equals `-(1 / h²) * Matrix.poissonTridiagEig (Nx - 2) p`. -/
theorem laplacianEig_eq_neg_div_sq_mul_poissonTridiagEig (Nx : ℕ) (h : ℝ) (p : Fin (Nx - 2)) :
    laplacianEig Nx h p = -((1 / h ^ 2) * Matrix.poissonTridiagEig (Nx - 2) p) := by
  have hNx : 3 ≤ Nx := by have hp := p.isLt; omega
  have hNx_cast : ((Nx - 2 : ℕ) : ℝ) + 1 = (Nx : ℝ) - 1 := by
    have h2 : (2 : ℕ) ≤ Nx := by omega
    rw [Nat.cast_sub h2]
    norm_num
    ring
  rw [laplacianEig_def, Matrix.poissonTridiagEig_eq_two_sub_two_cos, hNx_cast]
  ring

private lemma dstOneMatrix_mul_diagonal_mul_eq (m : ℕ) (d₁ d₂ : Fin m → ℝ) :
    (Matrix.dstOneMatrix m * Matrix.diagonal d₁ * Matrix.dstOneMatrix m) *
        (Matrix.dstOneMatrix m * Matrix.diagonal d₂ * Matrix.dstOneMatrix m) =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun p ↦ d₁ p * d₂ p) * Matrix.dstOneMatrix m := by
  calc (Matrix.dstOneMatrix m * Matrix.diagonal d₁ * Matrix.dstOneMatrix m) *
          (Matrix.dstOneMatrix m * Matrix.diagonal d₂ * Matrix.dstOneMatrix m)
      = Matrix.dstOneMatrix m * Matrix.diagonal d₁ *
          (Matrix.dstOneMatrix m * Matrix.dstOneMatrix m) *
          Matrix.diagonal d₂ * Matrix.dstOneMatrix m := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.dstOneMatrix m * (Matrix.diagonal d₁ * Matrix.diagonal d₂) *
          Matrix.dstOneMatrix m := by
        rw [Matrix.dstOneMatrix_mul_self, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Matrix.dstOneMatrix m * Matrix.diagonal (fun p ↦ d₁ p * d₂ p) *
          Matrix.dstOneMatrix m := by
        rw [Matrix.diagonal_mul_diagonal]

private lemma dstOneMatrix_mul_diagonal_add (m : ℕ) (d₁ d₂ : Fin m → ℝ) :
    Matrix.dstOneMatrix m * Matrix.diagonal d₁ * Matrix.dstOneMatrix m +
        Matrix.dstOneMatrix m * Matrix.diagonal d₂ * Matrix.dstOneMatrix m =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun p ↦ d₁ p + d₂ p) * Matrix.dstOneMatrix m := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]

private lemma dstOneMatrix_mul_diagonal_sub (m : ℕ) (d₁ d₂ : Fin m → ℝ) :
    Matrix.dstOneMatrix m * Matrix.diagonal d₁ * Matrix.dstOneMatrix m -
        Matrix.dstOneMatrix m * Matrix.diagonal d₂ * Matrix.dstOneMatrix m =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun p ↦ d₁ p - d₂ p) * Matrix.dstOneMatrix m := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]

private lemma smul_dstOneMatrix_mul_diagonal (m : ℕ) (c : ℝ) (d : Fin m → ℝ) :
    c • (Matrix.dstOneMatrix m * Matrix.diagonal d * Matrix.dstOneMatrix m) =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun p ↦ c * d p) * Matrix.dstOneMatrix m := by
  rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]
  rfl

private lemma dstOneMatrix_mul_diagonal_one (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * Matrix.dstOneMatrix m := by
  rw [Matrix.diagonal_one, Matrix.mul_one, Matrix.dstOneMatrix_mul_self]

private lemma dstOneMatrix_mul_diagonal_congr {m : ℕ} {d₁ d₂ : Fin m → ℝ} (h : d₁ = d₂) :
    Matrix.dstOneMatrix m * Matrix.diagonal d₁ * Matrix.dstOneMatrix m =
      Matrix.dstOneMatrix m * Matrix.diagonal d₂ * Matrix.dstOneMatrix m := by
  rw [h]

private lemma inv_dstOneMatrix_mul_diagonal (m : ℕ) {d : Fin m → ℝ} (hd : ∀ p, d p ≠ 0) :
    (Matrix.dstOneMatrix m * Matrix.diagonal d * Matrix.dstOneMatrix m)⁻¹ =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun p ↦ (d p)⁻¹) * Matrix.dstOneMatrix m := by
  apply Matrix.inv_eq_right_inv
  rw [dstOneMatrix_mul_diagonal_mul_eq]
  have h1 : (fun p ↦ d p * (d p)⁻¹) = fun _ ↦ (1 : ℝ) :=
    funext fun p ↦ mul_inv_cancel₀ (hd p)
  rw [h1, ← dstOneMatrix_mul_diagonal_one]

/-- **Exact DST-I spectral diagonalization of `discreteLaplacian`**:
`D_h = Q_{Nx - 2} * diagonal (laplacianEig Nx h) * Q_{Nx - 2}`. -/
theorem discreteLaplacian_eq_dstOneMatrix_mul_diagonal (Nx : ℕ) (h : ℝ) :
    discreteLaplacian Nx h =
      Matrix.dstOneMatrix (Nx - 2) * Matrix.diagonal (laplacianEig Nx h) *
        Matrix.dstOneMatrix (Nx - 2) := by
  have h_neg_diag :
      -Matrix.diagonal (fun k ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig (Nx - 2) k) =
        Matrix.diagonal (laplacianEig Nx h) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, laplacianEig_eq_neg_div_sq_mul_poissonTridiagEig]
  rw [discreteLaplacian_def, Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal,
    ← Matrix.neg_mul, ← Matrix.mul_neg, h_neg_diag]

/-- Every eigenvalue `laplacianEig Nx h p` is strictly negative when `h ≠ 0`. -/
theorem laplacianEig_neg (Nx : ℕ) {h : ℝ} (hh : h ≠ 0) (p : Fin (Nx - 2)) :
    laplacianEig Nx h p < 0 := by
  rw [laplacianEig_eq_neg_div_sq_mul_poissonTridiagEig]
  have hpe := Matrix.poissonTridiagEig_pos (Nx - 2) p
  have hh2 : (0 : ℝ) < 1 / h ^ 2 := by positivity
  linarith [mul_pos hh2 hpe]

private lemma laplacianEig_angle_bounds {Nx : ℕ} (p : Fin (Nx - 2)) :
    0 ≤ ((p.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1) ∧
      ((p.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1) ≤ Real.pi := by
  have hp := p.isLt
  have hNx_pos : (0 : ℝ) < (Nx : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast (by omega : 3 ≤ Nx)
    linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hNx_pos]
  have hle : (p.1 : ℝ) + 1 ≤ (Nx : ℝ) - 1 := by
    have hnat : p.1 + 1 + 1 ≤ Nx := by omega
    have hreal : (p.1 : ℝ) + 1 + 1 ≤ (Nx : ℝ) := by exact_mod_cast hnat
    linarith
  nlinarith [Real.pi_pos]

/-- `laplacianEig Nx h` is strictly decreasing in the mode index `p` whenever `h ≠ 0`. -/
theorem laplacianEig_strictAnti (Nx : ℕ) {h : ℝ} (hh : h ≠ 0) :
    StrictAnti (laplacianEig Nx h) := by
  intro p q hpq
  rw [laplacianEig_def, laplacianEig_def]
  have hNx_pos : (0 : ℝ) < (Nx : ℝ) - 1 := by
    have hq := q.isLt
    have : (3 : ℝ) ≤ (Nx : ℝ) := by exact_mod_cast (by omega : 3 ≤ Nx)
    linarith
  have hθ_lt :
      ((p.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1) <
        ((q.1 + 1 : ℝ) * Real.pi) / ((Nx : ℝ) - 1) := by
    refine div_lt_div_of_pos_right ?_ hNx_pos
    have hpq' : (p.1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hpq
    nlinarith [Real.pi_pos]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi
    (laplacianEig_angle_bounds p).1 (laplacianEig_angle_bounds q).2 hθ_lt
  have h2h : (0 : ℝ) < 2 / h ^ 2 := by positivity
  nlinarith

/-- All eigenvalues `laplacianEig Nx h p` are distinct whenever `h ≠ 0`. -/
theorem laplacianEig_injective (Nx : ℕ) {h : ℝ} (hh : h ≠ 0) :
    Function.Injective (laplacianEig Nx h) :=
  (laplacianEig_strictAnti Nx hh).injective

/-- Every discrete sine mode is an eigenvector of `discreteLaplacian Nx h` with eigenvalue
`laplacianEig Nx h p`. -/
theorem mulVec_discreteLaplacian_discreteSineMode (Nx : ℕ) (h : ℝ) (p : Fin (Nx - 2)) :
    discreteLaplacian Nx h *ᵥ Matrix.discreteSineMode (Nx - 2) p =
      laplacianEig Nx h p • Matrix.discreteSineMode (Nx - 2) p := by
  rw [discreteLaplacian_def, Matrix.dirichletLaplacian1D_def, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_poissonTridiag_discreteSineMode, smul_smul, ← neg_smul,
    ← Matrix.poissonTridiagEig_def, ← laplacianEig_eq_neg_div_sq_mul_poissonTridiagEig]

end DiscreteLaplacian

/-! ### 2. Linearized Amplification Operators (`P_i` and `P_{J_i}`) -/

section Amplification

/-- Spectral amplification symbol
`g_i(y) = (1 + i ΔT y) / (1 + i ΔT y + ε² ΔT y²)`. -/
noncomputable def gFun (ΔT ε : ℝ) (i : ℕ) (y : ℝ) : ℝ :=
  (1 + (i : ℝ) * ΔT * y) / (1 + (i : ℝ) * ΔT * y + ε ^ 2 * ΔT * y ^ 2)

/-- Definitional unfolding of `gFun`. -/
theorem gFun_def (ΔT ε : ℝ) (i : ℕ) (y : ℝ) :
    gFun ΔT ε i y =
      (1 + (i : ℝ) * ΔT * y) / (1 + (i : ℝ) * ΔT * y + ε ^ 2 * ΔT * y ^ 2) := by
  rfl

/-- Positivity of `gFun ΔT ε i y` for `0 ≤ ΔT` and `0 ≤ y`. -/
theorem gFun_pos {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (ε : ℝ) (i : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 < gFun ΔT ε i y := by
  rw [gFun_def]
  have hnum : 0 < 1 + (i : ℝ) * ΔT * y := by positivity
  have hden : 0 < 1 + (i : ℝ) * ΔT * y + ε ^ 2 * ΔT * y ^ 2 := by positivity
  exact div_pos hnum hden

/-- Strict upper bound `gFun ΔT ε i y < 1` for `0 < ΔT`, `0 < ε`, and `0 < y`. -/
theorem gFun_lt_one {ΔT ε : ℝ} (hΔT : 0 < ΔT) (hε : 0 < ε) (i : ℕ) {y : ℝ} (hy : 0 < y) :
    gFun ΔT ε i y < 1 := by
  rw [gFun_def]
  have hden : 0 < 1 + (i : ℝ) * ΔT * y + ε ^ 2 * ΔT * y ^ 2 := by positivity
  rw [div_lt_one hden]
  have hquad : 0 < ε ^ 2 * ΔT * y ^ 2 := by positivity
  linarith

/-- Denominator polynomial matrix `I - i ΔT D_h + ε² ΔT D_h²` in `P_i`. -/
noncomputable def polyDenomMatrix (Nx : ℕ) (h ΔT ε : ℝ) (i : ℕ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  1 - ((i : ℝ) * ΔT) • discreteLaplacian Nx h + (ε ^ 2 * ΔT) • (discreteLaplacian Nx h ^ 2)

/-- Definitional unfolding of `polyDenomMatrix`. -/
theorem polyDenomMatrix_def (Nx : ℕ) (h ΔT ε : ℝ) (i : ℕ) :
    polyDenomMatrix Nx h ΔT ε i =
      1 - ((i : ℝ) * ΔT) • discreteLaplacian Nx h +
        (ε ^ 2 * ΔT) • (discreteLaplacian Nx h ^ 2) := by
  rfl

private lemma isSymm_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (k : ℕ) :
    (A ^ k).IsSymm := by
  induction k with
  | zero => simp [Matrix.isSymm_one]
  | succ r ihr =>
    rw [pow_succ, Matrix.IsSymm, Matrix.transpose_mul, ihr.eq, hA.eq, ← pow_succ, pow_succ']

/-- `polyDenomMatrix Nx h ΔT ε i` is symmetric. -/
theorem isSymm_polyDenomMatrix (Nx : ℕ) (h ΔT ε : ℝ) (i : ℕ) :
    (polyDenomMatrix Nx h ΔT ε i).IsSymm :=
  (Matrix.isSymm_one.sub ((isSymm_discreteLaplacian Nx h).smul _)).add
    ((isSymm_pow (isSymm_discreteLaplacian Nx h) 2).smul _)

/-- Exact DST-I spectral diagonalization of `polyDenomMatrix Nx h ΔT ε i`. -/
theorem polyDenomMatrix_eq_dstOneMatrix_mul_diagonal (Nx : ℕ) (h ΔT ε : ℝ) (i : ℕ) :
    polyDenomMatrix Nx h ΔT ε i =
      Matrix.dstOneMatrix (Nx - 2) *
        Matrix.diagonal (fun p ↦
          1 + (i : ℝ) * ΔT * (-laplacianEig Nx h p) +
            ε ^ 2 * ΔT * (-laplacianEig Nx h p) ^ 2) *
        Matrix.dstOneMatrix (Nx - 2) := by
  have hD := discreteLaplacian_eq_dstOneMatrix_mul_diagonal Nx h
  have hD2 : discreteLaplacian Nx h ^ 2 =
      Matrix.dstOneMatrix (Nx - 2) * Matrix.diagonal (fun p ↦ (laplacianEig Nx h p) ^ 2) *
        Matrix.dstOneMatrix (Nx - 2) := by
    rw [sq, hD, dstOneMatrix_mul_diagonal_mul_eq]
    exact dstOneMatrix_mul_diagonal_congr (funext fun p ↦ (sq _).symm)
  rw [polyDenomMatrix_def, hD2, hD]
  conv_lhs => rw [dstOneMatrix_mul_diagonal_one (Nx - 2)]
  rw [smul_dstOneMatrix_mul_diagonal, smul_dstOneMatrix_mul_diagonal,
    dstOneMatrix_mul_diagonal_sub, dstOneMatrix_mul_diagonal_add]
  exact dstOneMatrix_mul_diagonal_congr (funext fun p ↦ by ring)

/-- `polyDenomMatrix Nx h ΔT ε i` is symmetric positive definite whenever `0 ≤ ΔT`. -/
theorem posDef_polyDenomMatrix (Nx : ℕ) (h : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (ε : ℝ) (i : ℕ) :
    (polyDenomMatrix Nx h ΔT ε i).PosDef := by
  have hL_psd : (Matrix.dirichletLaplacian1D (Nx - 2) h).PosSemidef := by
    rw [Matrix.dirichletLaplacian1D_def]
    exact (Matrix.posDef_poissonTridiag (Nx - 2)).posSemidef.smul (by positivity)
  let L := Matrix.dirichletLaplacian1D (Nx - 2) h
  have hL2_psd : (L ^ 2).PosSemidef := hL_psd.pow 2
  have h_eq : polyDenomMatrix Nx h ΔT ε i =
      1 + ((i : ℝ) * ΔT) • L + (ε ^ 2 * ΔT) • (L ^ 2) := by
    rw [polyDenomMatrix_def, discreteLaplacian_def]
    change 1 - ((i : ℝ) * ΔT) • (-L) + (ε ^ 2 * ΔT) • ((-L) ^ 2) = _
    rw [smul_neg, sub_neg_eq_add, neg_sq]
  rw [h_eq]
  exact (Matrix.PosDef.one.add_posSemidef (hL_psd.smul (by positivity))).add_posSemidef
    (hL2_psd.smul (by positivity))

/-- `polyDenomMatrix Nx h ΔT ε i` is invertible (`IsUnit`) whenever `0 ≤ ΔT`. -/
theorem isUnit_polyDenomMatrix (Nx : ℕ) (h : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) (ε : ℝ) (i : ℕ) :
    IsUnit (polyDenomMatrix Nx h ΔT ε i) :=
  (posDef_polyDenomMatrix Nx h hΔT ε i).isUnit

/-- Coarse amplification matrix
`P_i = (I - i ΔT D_h + ε² ΔT D_h²)⁻¹ (I - i ΔT D_h)`. -/
noncomputable def coarseAmplification (Nx : ℕ) (h ΔT ε : ℝ) (i : ℕ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  (polyDenomMatrix Nx h ΔT ε i)⁻¹ * (1 - ((i : ℝ) * ΔT) • discreteLaplacian Nx h)

/-- Definitional unfolding of `coarseAmplification`. -/
theorem coarseAmplification_def (Nx : ℕ) (h ΔT ε : ℝ) (i : ℕ) :
    coarseAmplification Nx h ΔT ε i =
      (polyDenomMatrix Nx h ΔT ε i)⁻¹ * (1 - ((i : ℝ) * ΔT) • discreteLaplacian Nx h) := by
  rfl

private lemma one_sub_smul_discreteLaplacian_eq_diag (Nx : ℕ) (h ΔT : ℝ) (i : ℕ) :
    1 - ((i : ℝ) * ΔT) • discreteLaplacian Nx h =
      Matrix.dstOneMatrix (Nx - 2) *
        Matrix.diagonal (fun p ↦ 1 + (i : ℝ) * ΔT * (-laplacianEig Nx h p)) *
        Matrix.dstOneMatrix (Nx - 2) := by
  rw [discreteLaplacian_eq_dstOneMatrix_mul_diagonal, smul_dstOneMatrix_mul_diagonal]
  conv_lhs => rw [dstOneMatrix_mul_diagonal_one (Nx - 2)]
  rw [dstOneMatrix_mul_diagonal_sub]
  exact dstOneMatrix_mul_diagonal_congr (funext fun p ↦ by ring)

private lemma neg_laplacianEig_nonneg (Nx : ℕ) (h : ℝ) (p : Fin (Nx - 2)) :
    0 ≤ -laplacianEig Nx h p := by
  rw [laplacianEig_eq_neg_div_sq_mul_poissonTridiagEig, neg_neg]
  exact mul_nonneg (by positivity) (Matrix.poissonTridiagEig_pos (Nx - 2) p).le

/-- **Exact DST-I spectral diagonalization of `coarseAmplification`**:
`P_i = Q_{Nx - 2} * diagonal (fun p ↦ g_i(-λ_p)) * Q_{Nx - 2}` whenever `0 ≤ ΔT`. -/
theorem coarseAmplification_eq_dstOneMatrix_mul_diagonal (Nx : ℕ) (h : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT)
    (ε : ℝ) (i : ℕ) :
    coarseAmplification Nx h ΔT ε i =
      Matrix.dstOneMatrix (Nx - 2) *
        Matrix.diagonal (fun p ↦ gFun ΔT ε i (-laplacianEig Nx h p)) *
        Matrix.dstOneMatrix (Nx - 2) := by
  have hd_ne : ∀ p : Fin (Nx - 2),
      1 + (i : ℝ) * ΔT * (-laplacianEig Nx h p) +
        ε ^ 2 * ΔT * (-laplacianEig Nx h p) ^ 2 ≠ 0 := fun p ↦ by
    have hy := neg_laplacianEig_nonneg Nx h p
    positivity
  rw [coarseAmplification_def, polyDenomMatrix_eq_dstOneMatrix_mul_diagonal,
    inv_dstOneMatrix_mul_diagonal _ hd_ne, one_sub_smul_discreteLaplacian_eq_diag,
    dstOneMatrix_mul_diagonal_mul_eq]
  exact dstOneMatrix_mul_diagonal_congr (funext fun p ↦ by rw [gFun_def, inv_mul_eq_div])

/-- `coarseAmplification Nx h ΔT ε i` is symmetric. -/
theorem isSymm_coarseAmplification (Nx : ℕ) (h ΔT ε : ℝ) (i : ℕ) :
    (coarseAmplification Nx h ΔT ε i).IsSymm := by
  let A := polyDenomMatrix Nx h ΔT ε i
  let B := 1 - ((i : ℝ) * ΔT) • discreteLaplacian Nx h
  change (A⁻¹ * B).IsSymm
  have hA : A.IsSymm := isSymm_polyDenomMatrix Nx h ΔT ε i
  have hB : B.IsSymm := Matrix.isSymm_one.sub ((isSymm_discreteLaplacian Nx h).smul _)
  have hcomm : A * B = B * A := by
    change polyDenomMatrix Nx h ΔT ε i * B = B * polyDenomMatrix Nx h ΔT ε i
    rw [polyDenomMatrix_eq_dstOneMatrix_mul_diagonal]
    dsimp [B]
    rw [one_sub_smul_discreteLaplacian_eq_diag, dstOneMatrix_mul_diagonal_mul_eq,
      dstOneMatrix_mul_diagonal_mul_eq]
    exact dstOneMatrix_mul_diagonal_congr (funext fun p ↦ by ring)
  by_cases hunit : IsUnit A.det
  · have hA_inv : A⁻¹.IsSymm := hA.inv
    have hcomm_inv : A⁻¹ * B = B * A⁻¹ := by
      calc A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
        _ = A⁻¹ * (B * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
        _ = (A⁻¹ * A) * (B * A⁻¹) := by rw [← hcomm]; simp only [Matrix.mul_assoc]
        _ = B * A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    rw [Matrix.IsSymm, Matrix.transpose_mul, hB.eq, hA_inv.eq, hcomm_inv]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hunit, Matrix.zero_mul]
    exact Matrix.isSymm_zero

/-- Single fine-step amplification matrix with step size `ΔT / J`. -/
noncomputable def fineStepAmplification (Nx : ℕ) (h ΔT ε : ℝ) (J i : ℕ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  coarseAmplification Nx h (ΔT / (J : ℝ)) ε i

/-- Definitional unfolding of `fineStepAmplification`. -/
theorem fineStepAmplification_def (Nx : ℕ) (h ΔT ε : ℝ) (J i : ℕ) :
    fineStepAmplification Nx h ΔT ε J i = coarseAmplification Nx h (ΔT / (J : ℝ)) ε i := by
  rfl

/-- Fine amplification matrix `P_{J_i}` over `J` sub-steps of size `ΔT / J`. -/
noncomputable def fineAmplification (Nx : ℕ) (h ΔT ε : ℝ) (J i : ℕ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  (fineStepAmplification Nx h ΔT ε J i) ^ J

/-- Definitional unfolding of `fineAmplification`. -/
theorem fineAmplification_def (Nx : ℕ) (h ΔT ε : ℝ) (J i : ℕ) :
    fineAmplification Nx h ΔT ε J i = (fineStepAmplification Nx h ΔT ε J i) ^ J := by
  rfl

private lemma dstOneMatrix_mul_diagonal_pow (m : ℕ) (d : Fin m → ℝ) (k : ℕ) :
    (Matrix.dstOneMatrix m * Matrix.diagonal d * Matrix.dstOneMatrix m) ^ k =
      Matrix.dstOneMatrix m * Matrix.diagonal (fun p ↦ d p ^ k) * Matrix.dstOneMatrix m := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact dstOneMatrix_mul_diagonal_one m
  | succ k ih =>
    rw [pow_succ, ih, dstOneMatrix_mul_diagonal_mul_eq]
    exact dstOneMatrix_mul_diagonal_congr (funext fun p ↦ (pow_succ (d p) k).symm)

/-- **Exact DST-I spectral diagonalization of `fineAmplification`**:
`P_{J_i} = Q_{Nx - 2} * diagonal (fun p ↦ g_i(ΔT/J; -λ_p)^J) * Q_{Nx - 2}` for `0 ≤ ΔT`. -/
theorem fineAmplification_eq_dstOneMatrix_mul_diagonal (Nx : ℕ) (h : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT)
    (ε : ℝ) (J i : ℕ) :
    fineAmplification Nx h ΔT ε J i =
      Matrix.dstOneMatrix (Nx - 2) *
        Matrix.diagonal (fun p ↦ (gFun (ΔT / (J : ℝ)) ε i (-laplacianEig Nx h p)) ^ J) *
        Matrix.dstOneMatrix (Nx - 2) := by
  rw [fineAmplification_def, fineStepAmplification_def,
    coarseAmplification_eq_dstOneMatrix_mul_diagonal Nx h (by positivity) ε i,
    dstOneMatrix_mul_diagonal_pow]

/-- `fineAmplification Nx h ΔT ε J i` is symmetric. -/
theorem isSymm_fineAmplification (Nx : ℕ) (h ΔT ε : ℝ) (J i : ℕ) :
    (fineAmplification Nx h ΔT ε J i).IsSymm := by
  rw [fineAmplification_def, fineStepAmplification_def]
  exact isSymm_pow (isSymm_coarseAmplification Nx h (ΔT / (J : ℝ)) ε i) J

/-- `fineAmplification Nx h ΔT ε J i₁ - coarseAmplification Nx h ΔT ε i₂` is symmetric. -/
theorem isSymm_fineAmplification_sub_coarseAmplification (Nx : ℕ) (h ΔT ε : ℝ) (J i₁ i₂ : ℕ) :
    (fineAmplification Nx h ΔT ε J i₁ - coarseAmplification Nx h ΔT ε i₂).IsSymm :=
  (isSymm_fineAmplification Nx h ΔT ε J i₁).sub (isSymm_coarseAmplification Nx h ΔT ε i₂)

/-- `fineAmplification Nx h ΔT ε J i - coarseAmplification Nx h ΔT ε i` is symmetric. -/
theorem isSymm_fine_sub_coarse (Nx : ℕ) (h ΔT ε : ℝ) (J i : ℕ) :
    (fineAmplification Nx h ΔT ε J i - coarseAmplification Nx h ΔT ε i).IsSymm :=
  isSymm_fineAmplification_sub_coarseAmplification Nx h ΔT ε J i i

/-- Euclidean operator norm of `Q_m * diagonal d * Q_m` equals `‖d‖`. -/
theorem l2_opNorm_dstOneMatrix_mul_diagonal (m : ℕ) (d : Fin m → ℝ) :
    ‖Matrix.dstOneMatrix m * Matrix.diagonal d * Matrix.dstOneMatrix m‖ = ‖d‖ := by
  have hQ : Matrix.dstOneMatrix m ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp [Matrix.star_eq_conjTranspose, (Matrix.isSymm_dstOneMatrix m).eq]
  let U : Matrix.unitaryGroup (Fin m) ℝ := ⟨Matrix.dstOneMatrix m, hQ⟩
  change ‖(U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
    (U : Matrix (Fin m) (Fin m) ℝ)‖ = ‖d‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]

/-- Strictly positive `ℓ²` operator norm `0 < ‖P_i‖` for `3 ≤ Nx`, `h ≠ 0`, and `0 < ΔT`. -/
theorem l2_opNorm_coarseAmplification_pos {Nx : ℕ} (hNx : 3 ≤ Nx) {h ΔT : ℝ}
    (hh : h ≠ 0) (hΔT : 0 < ΔT) (ε : ℝ) (i : ℕ) :
    0 < ‖coarseAmplification Nx h ΔT ε i‖ := by
  rw [coarseAmplification_eq_dstOneMatrix_mul_diagonal Nx h hΔT.le ε i,
    l2_opNorm_dstOneMatrix_mul_diagonal]
  let p0 : Fin (Nx - 2) := ⟨0, by omega⟩
  have hy0 : 0 < -laplacianEig Nx h p0 := neg_pos.mpr (laplacianEig_neg Nx hh p0)
  have hg0 : 0 < gFun ΔT ε i (-laplacianEig Nx h p0) := gFun_pos hΔT.le ε i hy0.le
  have hnorm0 : 0 < ‖gFun ΔT ε i (-laplacianEig Nx h p0)‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos hg0] using hg0
  exact hnorm0.trans_le (norm_le_pi_norm (fun p ↦ gFun ΔT ε i (-laplacianEig Nx h p)) p0)

/-- Strict contraction bound `‖P_i‖ < 1` for `h ≠ 0`, `0 < ΔT`, and `0 < ε`. -/
theorem l2_opNorm_coarseAmplification_lt_one (Nx : ℕ) {h ΔT ε : ℝ}
    (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε) (i : ℕ) :
    ‖coarseAmplification Nx h ΔT ε i‖ < 1 := by
  rw [coarseAmplification_eq_dstOneMatrix_mul_diagonal Nx h hΔT.le ε i,
    l2_opNorm_dstOneMatrix_mul_diagonal, pi_norm_lt_iff zero_lt_one]
  intro p
  have hy : 0 < -laplacianEig Nx h p := neg_pos.mpr (laplacianEig_neg Nx hh p)
  have hg_pos : 0 < gFun ΔT ε i (-laplacianEig Nx h p) := gFun_pos hΔT.le ε i hy.le
  have hg_lt : gFun ΔT ε i (-laplacianEig Nx h p) < 1 := gFun_lt_one hΔT hε i hy
  rw [Real.norm_eq_abs, abs_of_pos hg_pos]
  exact hg_lt

/-- Strict contraction bound `‖P_{J_i₁} - P_{i₂}‖ < 1` for `h ≠ 0`, `0 < ΔT`,
`0 < ε`, and `1 ≤ J`. -/
theorem l2_opNorm_fineAmplification_sub_coarseAmplification_lt_one (Nx : ℕ)
    {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) (i₁ i₂ : ℕ) :
    ‖fineAmplification Nx h ΔT ε J i₁ - coarseAmplification Nx h ΔT ε i₂‖ < 1 := by
  rw [fineAmplification_eq_dstOneMatrix_mul_diagonal Nx h hΔT.le ε J i₁,
    coarseAmplification_eq_dstOneMatrix_mul_diagonal Nx h hΔT.le ε i₂,
    dstOneMatrix_mul_diagonal_sub, l2_opNorm_dstOneMatrix_mul_diagonal, pi_norm_lt_iff zero_lt_one]
  intro p
  have hy : 0 < -laplacianEig Nx h p := neg_pos.mpr (laplacianEig_neg Nx hh p)
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hdt : 0 < ΔT / (J : ℝ) := div_pos hΔT hJpos
  have hf_pos : 0 < (gFun (ΔT / (J : ℝ)) ε i₁ (-laplacianEig Nx h p)) ^ J :=
    pow_pos (gFun_pos hdt.le ε i₁ hy.le) J
  have hf_lt : (gFun (ΔT / (J : ℝ)) ε i₁ (-laplacianEig Nx h p)) ^ J < 1 :=
    pow_lt_one₀ (gFun_pos hdt.le ε i₁ hy.le).le (gFun_lt_one hdt hε i₁ hy) (by omega)
  have hc_pos : 0 < gFun ΔT ε i₂ (-laplacianEig Nx h p) := gFun_pos hΔT.le ε i₂ hy.le
  have hc_lt : gFun ΔT ε i₂ (-laplacianEig Nx h p) < 1 := gFun_lt_one hΔT hε i₂ hy
  rw [Real.norm_eq_abs, abs_lt]
  constructor <;> linarith

/-- Strict contraction bound `‖P_{J_i} - P_i‖ < 1` for `h ≠ 0`, `0 < ΔT`, `0 < ε`,
and `1 ≤ J`. -/
theorem l2_opNorm_fine_sub_coarse_lt_one (Nx : ℕ) {h ΔT ε : ℝ}
    (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) (i : ℕ) :
    ‖fineAmplification Nx h ΔT ε J i - coarseAmplification Nx h ΔT ε i‖ < 1 :=
  l2_opNorm_fineAmplification_sub_coarseAmplification_lt_one Nx hh hΔT hε hJ i i

end Amplification

/-! ### 3. Unlinearized, Nonlinear, and NPA-II Operators -/

section NonlinearOperators

/-- Entrywise cube `v ↦ v^{\circ 3}` on `EuclideanSpace ℝ (Fin m)`. -/
def entryCube {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ (v j) ^ 3)

/-- Definitional unfolding of `entryCube`. -/
theorem entryCube_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    entryCube v = WithLp.toLp 2 (fun j ↦ (v j) ^ 3) := by
  rfl

/-- Component formula for `entryCube`. -/
@[simp, grind =]
theorem entryCube_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    entryCube v j = (v j) ^ 3 := by
  rfl

/-- System matrix `I - Δt D_h diag(u^2) + ε² Δt D_h²` for the unlinearized IMEX scheme. -/
noncomputable def unlinApprox2Mat (Nx : ℕ) (h Δt ε : ℝ) (u : Fin (Nx - 2) → ℝ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  1 - Δt • (discreteLaplacian Nx h * Matrix.diagonal (fun j ↦ (u j) ^ 2)) +
    (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2)

/-- Definitional unfolding of `unlinApprox2Mat`. -/
theorem unlinApprox2Mat_def (Nx : ℕ) (h Δt ε : ℝ) (u : Fin (Nx - 2) → ℝ) :
    unlinApprox2Mat Nx h Δt ε u =
      1 - Δt • (discreteLaplacian Nx h * Matrix.diagonal (fun j ↦ (u j) ^ 2)) +
        (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2) := by
  rfl

/-- `unlinApprox2Mat Nx h Δt ε u` is invertible whenever `h ≠ 0` and `0 < Δt`. -/
theorem isUnit_unlinApprox2Mat (Nx : ℕ) {h Δt : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (ε : ℝ) (u : Fin (Nx - 2) → ℝ) :
    IsUnit (unlinApprox2Mat Nx h Δt ε u) := by
  let L := Matrix.dirichletLaplacian1D (Nx - 2) h
  let D := Matrix.diagonal (fun j : Fin (Nx - 2) ↦ (u j) ^ 2)
  have hL_pd : L.PosDef := Matrix.posDef_dirichletLaplacian1D (Nx - 2) hh
  have hL_unit : IsUnit L := hL_pd.isUnit
  have hL_mul_inv : L * L⁻¹ = 1 :=
    Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL_unit)
  let A := L⁻¹ + Δt • D + (ε ^ 2 * Δt) • L
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal (fun j ↦ sq_nonneg (u j))
  have hA_pd : A.PosDef :=
    (hL_pd.inv.add_posSemidef (hD_psd.smul hΔt.le)).add_posSemidef
      (hL_pd.posSemidef.smul (by positivity))
  have hfac : L * A = unlinApprox2Mat Nx h Δt ε u := by
    dsimp [A, D]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hL_mul_inv,
      unlinApprox2Mat_def, discreteLaplacian_def]
    change 1 + Δt • (L * Matrix.diagonal (fun j ↦ (u j) ^ 2)) + (ε ^ 2 * Δt) • (L * L) =
      1 - Δt • (-L * Matrix.diagonal (fun j ↦ (u j) ^ 2)) + (ε ^ 2 * Δt) • ((-L) ^ 2)
    rw [Matrix.neg_mul, smul_neg, sub_neg_eq_add, neg_sq]
    simp only [sq]
  rw [← hfac]
  exact hL_unit.mul hA_pd.isUnit

/-- Single-step map `uⁿ ↦ uⁿ⁺¹` for the unlinearized IMEX scheme. -/
noncomputable def unlinApprox2Step (Nx : ℕ) (h Δt ε : ℝ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  (unlinApprox2Mat Nx h Δt ε u.ofLp)⁻¹.toEuclideanLin
    ((1 - Δt • discreteLaplacian Nx h).toEuclideanLin u)

/-- Definitional unfolding of `unlinApprox2Step`. -/
theorem unlinApprox2Step_def (Nx : ℕ) (h Δt ε : ℝ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    unlinApprox2Step Nx h Δt ε u =
      (unlinApprox2Mat Nx h Δt ε u.ofLp)⁻¹.toEuclideanLin
        ((1 - Δt • discreteLaplacian Nx h).toEuclideanLin u) := by
  rfl

/-- `v = unlinApprox2Step Nx h Δt ε u` satisfies the linear IMEX difference equation when
`h ≠ 0` and `0 < Δt`. -/
theorem unlinApprox2Step_spec (Nx : ℕ) {h Δt : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let v := unlinApprox2Step Nx h Δt ε u
    v - u =
      Δt • (discreteLaplacian Nx h).toEuclideanLin (WithLp.toLp 2 (fun j ↦ (u j) ^ 2 * v j)) -
        Δt • (discreteLaplacian Nx h).toEuclideanLin u -
        (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin v := by
  intro v
  have hunit := isUnit_unlinApprox2Mat Nx hh hΔt ε u.ofLp
  have hdet : IsUnit (unlinApprox2Mat Nx h Δt ε u.ofLp).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (unlinApprox2Mat Nx h Δt ε u.ofLp).toEuclideanLin v =
      (1 - Δt • discreteLaplacian Nx h).toEuclideanLin u := by
    dsimp [v]
    rw [unlinApprox2Step_def]
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hdiag : (Matrix.diagonal (fun j ↦ (u j) ^ 2)).toEuclideanLin v =
      WithLp.toLp 2 (fun j ↦ (u j) ^ 2 * v j) := by
    apply WithLp.ofLp_injective 2
    ext j
    simp [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hmul' := congr_arg WithLp.ofLp hmul
  rw [unlinApprox2Mat_def] at hmul'
  simp only [Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hmul'
  have hdiag' := congr_arg WithLp.ofLp hdiag
  simp only [Matrix.toLpLin_apply] at hdiag'
  have hmulVec_mul :
      (discreteLaplacian Nx h * Matrix.diagonal (fun j ↦ (u j) ^ 2)) *ᵥ v.ofLp =
        discreteLaplacian Nx h *ᵥ (WithLp.toLp 2 (fun j ↦ (u j) ^ 2 * v j)).ofLp := by
    rw [← Matrix.mulVec_mulVec, hdiag']
  rw [hmulVec_mul] at hmul'
  apply WithLp.ofLp_injective 2
  ext j
  have hj := congr_fun hmul' j
  simp only [PiLp.sub_apply, PiLp.smul_apply, Matrix.toLpLin_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hj ⊢
  linarith

/-- Single-step map `uⁿ ↦ uⁿ⁺¹` for the repaired second linear convex-concave splitting scheme
(`+ 2 Δt D_h u^{n+1}` replacing the printed `+ 2 Δt u^{n+1}`), whose system matrix is
`polyDenomMatrix Nx h Δt ε 2`. -/
noncomputable def unlinApprox3Step (Nx : ℕ) (h Δt ε : ℝ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  (polyDenomMatrix Nx h Δt ε 2)⁻¹.toEuclideanLin
    ((1 - (3 * Δt) • discreteLaplacian Nx h).toEuclideanLin u +
      Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube u))

/-- Definitional unfolding of `unlinApprox3Step`. -/
theorem unlinApprox3Step_def (Nx : ℕ) (h Δt ε : ℝ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    unlinApprox3Step Nx h Δt ε u =
      (polyDenomMatrix Nx h Δt ε 2)⁻¹.toEuclideanLin
        ((1 - (3 * Δt) • discreteLaplacian Nx h).toEuclideanLin u +
          Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube u)) := by
  rfl

/-- `v = unlinApprox3Step Nx h Δt ε u` satisfies the repaired convex-concave IMEX difference
equation with `+ 2 Δt D_h v` whenever `0 ≤ Δt`. -/
theorem unlinApprox3Step_spec (Nx : ℕ) (h : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let v := unlinApprox3Step Nx h Δt ε u
    v - u =
      Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube u) -
        (3 * Δt) • (discreteLaplacian Nx h).toEuclideanLin u -
        (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin v +
        (2 * Δt) • (discreteLaplacian Nx h).toEuclideanLin v := by
  intro v
  have hunit := isUnit_polyDenomMatrix Nx h hΔt ε 2
  have hdet : IsUnit (polyDenomMatrix Nx h Δt ε 2).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul : (polyDenomMatrix Nx h Δt ε 2).toEuclideanLin v =
      (1 - (3 * Δt) • discreteLaplacian Nx h).toEuclideanLin u +
        Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube u) := by
    dsimp [v]
    rw [unlinApprox3Step_def]
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hmul' := congr_arg WithLp.ofLp hmul
  rw [polyDenomMatrix_def] at hmul'
  simp only [Nat.cast_ofNat, Matrix.toLpLin_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul'
  apply WithLp.ofLp_injective 2
  ext j
  have hj := congr_fun hmul' j
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.toLpLin_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
  linarith

/-- When `entryCube u = u` (the away-from-interface approximation `(uⁿ)^3 ≈ uⁿ`),
`unlinApprox3Step Nx h Δt ε u` reduces to the linearized propagator
`(coarseAmplification Nx h Δt ε 2).toEuclideanLin u`. -/
theorem unlinApprox3Step_linearized (Nx : ℕ) (h Δt ε : ℝ)
    {u : EuclideanSpace ℝ (Fin (Nx - 2))} (hu : entryCube u = u) :
    unlinApprox3Step Nx h Δt ε u = (coarseAmplification Nx h Δt ε 2).toEuclideanLin u := by
  rw [unlinApprox3Step_def, hu, coarseAmplification_def]
  have hrhs : (1 - (3 * Δt) • discreteLaplacian Nx h).toEuclideanLin u +
        Δt • (discreteLaplacian Nx h).toEuclideanLin u =
      (1 - (((2 : ℕ) : ℝ) * Δt) • discreteLaplacian Nx h).toEuclideanLin u := by
    apply WithLp.ofLp_injective 2
    ext j
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hrhs]
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply]

/-- Literal printed LHS matrix `(1 - 2 Δt) I + ε² Δt D_h²` obtained from the source equation
with `+ 2 Δt u^{n+1}` (omitting `D_h`). -/
noncomputable def unlinApprox3LitMat (Nx : ℕ) (h Δt ε : ℝ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  (1 - 2 * Δt) • (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) +
    (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2)

/-- Definitional unfolding of `unlinApprox3LitMat`. -/
theorem unlinApprox3LitMat_def (Nx : ℕ) (h Δt ε : ℝ) :
    unlinApprox3LitMat Nx h Δt ε =
      (1 - 2 * Δt) • (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) +
        (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2) := by
  rfl

/-- Counterexample showing that the literal LHS matrix `unlinApprox3LitMat` (missing `D_h` on
`+ 2 Δt u^{n+1}`) vanishes and is non-invertible at `Nx = 3`, `h = 1`, `Δt = 1`, `ε = 1 / 2`. -/
theorem not_isUnit_unlinApprox3LitMat : ¬ IsUnit (unlinApprox3LitMat 3 1 1 (1 / 2)) := by
  have hzero : unlinApprox3LitMat 3 1 1 (1 / 2) = 0 := by
    ext i j
    obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 0 := Fin.ext (by omega)
    have hd : discreteLaplacian 3 1 0 0 = -2 := by
      rw [discreteLaplacian_apply]
      norm_num
    have hd2 : (discreteLaplacian 3 1 ^ 2) 0 0 = 4 := by
      rw [sq, Matrix.mul_apply, Fin.sum_univ_one, hd]
      norm_num
    simp only [unlinApprox3LitMat_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, hd2, Matrix.zero_apply]
    norm_num
  rw [hzero]
  exact not_isUnit_zero

/-- Multi-node (`Nx = 4`, `2 × 2` tridiagonal) counterexample showing that the literal LHS matrix
`unlinApprox3LitMat 4 1 (4 / 7) (1 / 2)` has nontrivial kernel vector `![1, 1]` and is not
invertible (`0 < ε = 1 / 2 < 1`, `0 < Δt = 4 / 7`, `0 < h = 1`). -/
theorem not_isUnit_unlinApprox3LitMat_fin2 :
    ¬ IsUnit (unlinApprox3LitMat 4 1 (4 / 7) (1 / 2)) := by
  intro hunit
  have hdet : IsUnit (unlinApprox3LitMat 4 1 (4 / 7) (1 / 2)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let u : Fin (4 - 2) → ℝ := ![1, 1]
  have hDu : discreteLaplacian 4 1 *ᵥ u = ![-1, -1] := by
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, discreteLaplacian_apply] <;> norm_num
  have hD2u : (discreteLaplacian 4 1 ^ 2) *ᵥ u = u := by
    rw [sq, ← Matrix.mulVec_mulVec, hDu]
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two, discreteLaplacian_apply] <;> norm_num
  have hker : unlinApprox3LitMat 4 1 (4 / 7) (1 / 2) *ᵥ u = 0 := by
    rw [unlinApprox3LitMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hD2u]
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [u] <;> norm_num
  have hu0 : u 0 = 0 := by
    have hinv := congr_arg (unlinApprox3LitMat 4 1 (4 / 7) (1 / 2))⁻¹.mulVec hker
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec] at hinv
    exact congr_fun hinv 0
  norm_num [u] at hu0

private lemma nonlinMat_eq_dstOneMatrix (Nx : ℕ) {h : ℝ} (hh : h ≠ 0) (Δt ε : ℝ) :
    let L := Matrix.dirichletLaplacian1D (Nx - 2) h
    let μ := fun p : Fin (Nx - 2) ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig (Nx - 2) p
    let γ := fun p : Fin (Nx - 2) ↦ (μ p)⁻¹ + ε ^ 2 * Δt * μ p
    L⁻¹ + (ε ^ 2 * Δt) • L =
      Matrix.dstOneMatrix (Nx - 2) * Matrix.diagonal γ * Matrix.dstOneMatrix (Nx - 2) := by
  intro L μ γ
  have hL_diag : L =
      Matrix.dstOneMatrix (Nx - 2) * Matrix.diagonal μ * Matrix.dstOneMatrix (Nx - 2) :=
    Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal (Nx - 2) h
  have hμ_ne : ∀ p : Fin (Nx - 2), μ p ≠ 0 := fun p ↦ by
    dsimp [μ]
    exact mul_ne_zero (by positivity) (Matrix.poissonTridiagEig_pos (Nx - 2) p).ne'
  rw [hL_diag, inv_dstOneMatrix_mul_diagonal _ hμ_ne, smul_dstOneMatrix_mul_diagonal,
    dstOneMatrix_mul_diagonal_add]

private lemma inner_nonlinMat_lower (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) (w : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let L := Matrix.dirichletLaplacian1D (Nx - 2) h
    let M := L⁻¹ + (ε ^ 2 * Δt) • L
    (2 * ε * Real.sqrt Δt) * ‖w‖ ^ 2 ≤ ⟪M.toEuclideanLin w, w⟫ := by
  intro L M
  let μ := fun p : Fin (Nx - 2) ↦ (1 / h ^ 2) * Matrix.poissonTridiagEig (Nx - 2) p
  let γ := fun p : Fin (Nx - 2) ↦ (μ p)⁻¹ + ε ^ 2 * Δt * μ p
  let Q := Matrix.dstOneMatrix (Nx - 2)
  have hM_eq : M = Qᴴ * Matrix.diagonal γ * Q := by
    have hQs : Qᴴ = Q := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_dstOneMatrix _).eq]
    rw [hQs]
    exact nonlinMat_eq_dstOneMatrix Nx hh Δt ε
  let z := Q.toEuclideanLin w
  have h_inner : ⟪M.toEuclideanLin w, w⟫ = ∑ p : Fin (Nx - 2), ‖z p‖ ^ 2 * γ p := by
    rw [hM_eq, real_inner_comm, ← Matrix.inner_toEuclideanLin_toEuclideanLin, real_inner_comm]
    simpa [z, RCLike.re_to_real] using
      (Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) γ z)
  have hz_norm : ∑ p : Fin (Nx - 2), ‖z p‖ ^ 2 = ‖w‖ ^ 2 := by
    have hQQ : Qᴴ * Q = (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_dstOneMatrix _).eq,
        Matrix.dstOneMatrix_mul_self]
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Q 1 w
    rw [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hQQ,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2] at h1
    simpa [z] using h1
  have hγ_lb : ∀ p : Fin (Nx - 2), 2 * ε * Real.sqrt Δt ≤ γ p := fun p ↦ by
    have hμp : 0 < μ p := mul_pos (by positivity) (Matrix.poissonTridiagEig_pos (Nx - 2) p)
    have hsμ : 0 < Real.sqrt (μ p) := Real.sqrt_pos.mpr hμp
    have h_inv : (Real.sqrt (μ p))⁻¹ ^ 2 = (μ p)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hμp.le]
    have h_prod : (1 / Real.sqrt (μ p)) * (ε * Real.sqrt Δt * Real.sqrt (μ p)) =
        ε * Real.sqrt Δt := by
      have hsμ_ne : Real.sqrt (μ p) ≠ 0 := hsμ.ne'
      field_simp
    have hdiff : 0 ≤ (1 / Real.sqrt (μ p) - ε * Real.sqrt Δt * Real.sqrt (μ p)) ^ 2 :=
      sq_nonneg _
    have hid : γ p - 2 * ε * Real.sqrt Δt =
        (1 / Real.sqrt (μ p) - ε * Real.sqrt Δt * Real.sqrt (μ p)) ^ 2 := by
      dsimp [γ]
      calc (μ p)⁻¹ + ε ^ 2 * Δt * μ p - 2 * ε * Real.sqrt Δt
          = (1 / Real.sqrt (μ p)) ^ 2 + (ε * Real.sqrt Δt * Real.sqrt (μ p)) ^ 2 -
              2 * ((1 / Real.sqrt (μ p)) * (ε * Real.sqrt Δt * Real.sqrt (μ p))) := by
            rw [h_prod, one_div, h_inv, mul_pow, mul_pow, Real.sq_sqrt hΔt.le,
              Real.sq_sqrt hμp.le]
            ring
        _ = (1 / Real.sqrt (μ p) - ε * Real.sqrt Δt * Real.sqrt (μ p)) ^ 2 := by ring
    linarith
  rw [h_inner, ← hz_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  calc (2 * ε * Real.sqrt Δt) * ‖z p‖ ^ 2
      = ‖z p‖ ^ 2 * (2 * ε * Real.sqrt Δt) := mul_comm _ _
    _ ≤ ‖z p‖ ^ 2 * γ p := mul_le_mul_of_nonneg_left (hγ_lb p) (sq_nonneg _)

private lemma inner_entryCube_sub_nonneg {m : ℕ} (v₁ v₂ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ ⟪entryCube v₁ - entryCube v₂, v₁ - v₂⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, PiLp.sub_apply, entryCube_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hid : ((v₁ j) ^ 3 - (v₂ j) ^ 3) * (v₁ j - v₂ j) =
      (1 / 2 : ℝ) * (v₁ j - v₂ j) ^ 2 * ((v₁ j) ^ 2 + (v₂ j) ^ 2 + (v₁ j + v₂ j) ^ 2) := by
    ring
  rw [hid]
  positivity

private lemma nonlin_eq_iff (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0)
    (u v : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let L := Matrix.dirichletLaplacian1D (Nx - 2) h
    let M := L⁻¹ + (ε ^ 2 * Δt) • L
    let B := L⁻¹ + Δt • (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ)
    (v - u =
      Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube v) -
        Δt • (discreteLaplacian Nx h).toEuclideanLin u -
        (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin v) ↔
      M.toEuclideanLin v + Δt • entryCube v = B.toEuclideanLin u := by
  intro L M B
  have hL_pd : L.PosDef := Matrix.posDef_dirichletLaplacian1D (Nx - 2) hh
  have hL_det : IsUnit L.det := (Matrix.isUnit_iff_isUnit_det L).mp hL_pd.isUnit
  have hL_inv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hL_det
  have hLM : L * M = 1 + (ε ^ 2 * Δt) • L ^ 2 := by
    dsimp [M]
    rw [Matrix.mul_add, hL_inv, Matrix.mul_smul, ← sq]
  have hLB : L * B = 1 + Δt • L := by
    dsimp [B]
    rw [Matrix.mul_add, hL_inv, Matrix.mul_smul, Matrix.mul_one]
  have hL_inj : Function.Injective L.toEuclideanLin := fun x y hxy ↦ by
    apply WithLp.ofLp_injective 2
    exact hL_pd.mulVec_injective (congr_arg WithLp.ofLp hxy)
  have h_lhs :
      L.toEuclideanLin (M.toEuclideanLin v + Δt • entryCube v) =
        v + (ε ^ 2 * Δt) • (L ^ 2).toEuclideanLin v +
          Δt • L.toEuclideanLin (entryCube v) := by
    apply WithLp.ofLp_injective 2
    simp only [map_add, map_smul, WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, hLM, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have h_rhs : L.toEuclideanLin (B.toEuclideanLin u) = u + Δt • L.toEuclideanLin u := by
    apply WithLp.ofLp_injective 2
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.toLpLin_apply,
      Matrix.mulVec_mulVec, hLB, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hD : discreteLaplacian Nx h = -L := rfl
  have h_rew :
      (v - u =
        Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube v) -
          Δt • (discreteLaplacian Nx h).toEuclideanLin u -
          (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin v) ↔
        L.toEuclideanLin (M.toEuclideanLin v + Δt • entryCube v) =
          L.toEuclideanLin (B.toEuclideanLin u) := by
    rw [hD, neg_sq, h_lhs, h_rhs]
    simp only [map_neg, LinearMap.neg_apply, smul_neg, sub_neg_eq_add]
    constructor <;> intro heq <;>
      [rw [← sub_eq_zero] at heq ⊢; rw [← sub_eq_zero] at heq ⊢] <;>
      [calc v + (ε ^ 2 * Δt) • (L ^ 2).toEuclideanLin v +
            Δt • L.toEuclideanLin (entryCube v) - (u + Δt • L.toEuclideanLin u)
          = (v - u) - (- (Δt • L.toEuclideanLin (entryCube v)) +
              Δt • L.toEuclideanLin u - (ε ^ 2 * Δt) • (L ^ 2).toEuclideanLin v) := by module
        _ = 0 := heq;
      calc (v - u) - (- (Δt • L.toEuclideanLin (entryCube v)) +
            Δt • L.toEuclideanLin u - (ε ^ 2 * Δt) • (L ^ 2).toEuclideanLin v)
          = v + (ε ^ 2 * Δt) • (L ^ 2).toEuclideanLin v +
              Δt • L.toEuclideanLin (entryCube v) - (u + Δt • L.toEuclideanLin u) := by module
        _ = 0 := heq]
  exact h_rew.trans ⟨fun h ↦ hL_inj h, fun h ↦ congr_arg L.toEuclideanLin h⟩

private lemma nonlin_strong_monotone (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) (v₁ v₂ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let L := Matrix.dirichletLaplacian1D (Nx - 2) h
    let M := L⁻¹ + (ε ^ 2 * Δt) • L
    let F := fun v : EuclideanSpace ℝ (Fin (Nx - 2)) ↦ M.toEuclideanLin v + Δt • entryCube v
    (2 * ε * Real.sqrt Δt) * ‖v₁ - v₂‖ ^ 2 ≤ ⟪F v₁ - F v₂, v₁ - v₂⟫ := by
  intro L M F
  have hdiff : F v₁ - F v₂ = M.toEuclideanLin (v₁ - v₂) + Δt • (entryCube v₁ - entryCube v₂) := by
    dsimp [F]
    rw [map_sub, smul_sub]
    abel
  rw [hdiff, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
  have h1 := inner_nonlinMat_lower Nx hh hΔt hε (v₁ - v₂)
  have h2 := mul_nonneg hΔt.le (inner_entryCube_sub_nonneg v₁ v₂)
  linarith

private lemma exists_nonlin_sol (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) (b : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let L := Matrix.dirichletLaplacian1D (Nx - 2) h
    let M := L⁻¹ + (ε ^ 2 * Δt) • L
    ∃ v : EuclideanSpace ℝ (Fin (Nx - 2)), M.toEuclideanLin v + Δt • entryCube v = b := by
  intro L M
  have hL_symm : L.IsSymm := Matrix.isSymm_dirichletLaplacian1D (Nx - 2) h
  have hM_symm : M.IsSymm := hL_symm.inv.add (hL_symm.smul _)
  have hM_adj : ∀ x y : EuclideanSpace ℝ (Fin (Nx - 2)),
      ⟪M.toEuclideanLin x, y⟫ = ⟪x, M.toEuclideanLin y⟫ := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hM_symm.eq]
  let Φ : EuclideanSpace ℝ (Fin (Nx - 2)) → ℝ := fun v ↦
    (1 / 2 : ℝ) * ⟪M.toEuclideanLin v, v⟫ + (Δt / 4) * (∑ j : Fin (Nx - 2), (v j) ^ 4) - ⟪b, v⟫
  have hΦ_cont : Continuous Φ := by
    have hlin : Continuous (M.toEuclideanLin :
        EuclideanSpace ℝ (Fin (Nx - 2)) → EuclideanSpace ℝ (Fin (Nx - 2))) :=
      LinearMap.continuous_of_finiteDimensional M.toEuclideanLin
    have hcoord : ∀ j : Fin (Nx - 2),
        Continuous (fun v : EuclideanSpace ℝ (Fin (Nx - 2)) ↦ (v j) ^ 4) := fun j ↦
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).pow 4)
    have hsum : Continuous (fun v : EuclideanSpace ℝ (Fin (Nx - 2)) ↦
        ∑ j : Fin (Nx - 2), (v j) ^ 4) := continuous_finsetSum _ fun j _ ↦ hcoord j
    dsimp [Φ]
    fun_prop
  let c : ℝ := 2 * ε * Real.sqrt Δt
  have hc_pos : 0 < c := by positivity
  let R : ℝ := 2 * ‖b‖ / c + 1
  have hR_pos : 0 < R := by positivity
  have hΦ_zero : Φ 0 = 0 := by simp [Φ]
  have hΦ_outside : ∀ v : EuclideanSpace ℝ (Fin (Nx - 2)), R ≤ ‖v‖ → 0 < Φ v := fun v hv ↦ by
    have hquad : (c / 2) * ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪M.toEuclideanLin v, v⟫ := by
      have := inner_nonlinMat_lower Nx hh hΔt hε v
      linarith
    have hquart : 0 ≤ (Δt / 4) * (∑ j : Fin (Nx - 2), (v j) ^ 4) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun j _ ↦ (pow_nonneg (sq_nonneg _) 2).trans_eq (by ring))
    have hlin_b : ⟪b, v⟫ ≤ ‖b‖ * ‖v‖ := real_inner_le_norm b v
    have hbound : (c / 2) * ‖v‖ ^ 2 - ‖b‖ * ‖v‖ ≤ Φ v := by
      dsimp [Φ]; linarith
    have hmargin : 0 < ‖v‖ * ((c / 2) * ‖v‖ - ‖b‖) := by
      have hv_pos : 0 < ‖v‖ := hR_pos.trans_le hv
      have hc_half : c / 2 ≤ (c / 2) * ‖v‖ - ‖b‖ := by
        have hmul : (c / 2) * R ≤ (c / 2) * ‖v‖ := mul_le_mul_of_nonneg_left hv (by positivity)
        have hR_eq : (c / 2) * R - ‖b‖ = c / 2 := by
          dsimp [R]; field_simp; ring
        linarith
      exact mul_pos hv_pos (by linarith)
    linarith [show ‖v‖ * ((c / 2) * ‖v‖ - ‖b‖) = (c / 2) * ‖v‖ ^ 2 - ‖b‖ * ‖v‖ by ring]
  have hK_compact : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Nx - 2))) R) :=
    isCompact_closedBall 0 R
  have hK_ne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Nx - 2))) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨vstar, _, hvstar_min⟩ := hK_compact.exists_isMinOn hK_ne hΦ_cont.continuousOn
  have hvstar_global : ∀ v : EuclideanSpace ℝ (Fin (Nx - 2)), Φ vstar ≤ Φ v := fun v ↦ by
    by_cases hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Nx - 2))) R
    · exact hvstar_min hv
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
      have h0_mem : (0 : EuclideanSpace ℝ (Fin (Nx - 2))) ∈ Metric.closedBall 0 R :=
        Metric.mem_closedBall_self hR_pos.le
      have h0 : Φ vstar ≤ Φ 0 := hvstar_min h0_mem
      rw [hΦ_zero] at h0
      exact h0.trans (hΦ_outside v hv.le).le
  refine ⟨vstar, ?_⟩
  let r := M.toEuclideanLin vstar + Δt • entryCube vstar - b
  by_contra hne
  have hr_pos : 0 < ‖r‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hvar : ∀ t : ℝ,
      Φ (vstar + t • r) - Φ vstar =
        t * ‖r‖ ^ 2 + t ^ 2 * ((1 / 2 : ℝ) * ⟪M.toEuclideanLin r, r⟫ +
          (Δt / 4) * ∑ j : Fin (Nx - 2),
            (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * t * (vstar j) * (r j) ^ 3 +
              t ^ 2 * (r j) ^ 4)) := fun t ↦ by
    have hM_exp : (1 / 2 : ℝ) * ⟪M.toEuclideanLin (vstar + t • r), vstar + t • r⟫ -
        (1 / 2 : ℝ) * ⟪M.toEuclideanLin vstar, vstar⟫ =
        t * ⟪M.toEuclideanLin vstar, r⟫ + t ^ 2 * ((1 / 2 : ℝ) * ⟪M.toEuclideanLin r, r⟫) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        hM_adj r vstar, real_inner_comm r (M.toEuclideanLin vstar)]
      ring
    have hb_exp : -⟪b, vstar + t • r⟫ - (-⟪b, vstar⟫) = t * (-⟪b, r⟫) := by
      rw [inner_add_right, inner_smul_right]; ring
    have hq_exp : (Δt / 4) * (∑ j : Fin (Nx - 2), ((vstar + t • r) j) ^ 4) -
        (Δt / 4) * (∑ j : Fin (Nx - 2), (vstar j) ^ 4) =
        t * (Δt * ⟪entryCube vstar, r⟫) +
          t ^ 2 * ((Δt / 4) * ∑ j : Fin (Nx - 2),
            (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * t * (vstar j) * (r j) ^ 3 +
              t ^ 2 * (r j) ^ 4)) := by
      have hterm : ∀ j : Fin (Nx - 2),
          ((vstar + t • r) j) ^ 4 - (vstar j) ^ 4 =
            (4 * t) * ((vstar j) ^ 3 * r j) +
              t ^ 2 * (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * t * (vstar j) * (r j) ^ 3 +
                t ^ 2 * (r j) ^ 4) := fun j ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hdot : ∑ j : Fin (Nx - 2), (vstar j) ^ 3 * r j = ⟪entryCube vstar, r⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial, entryCube_apply]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hdot]
      ring
    have hr_sq : ‖r‖ ^ 2 = ⟪M.toEuclideanLin vstar, r⟫ + Δt * ⟪entryCube vstar, r⟫ - ⟪b, r⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp [r]
      rw [inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
    have hphi_sub : Φ (vstar + t • r) - Φ vstar =
        ((1 / 2 : ℝ) * ⟪M.toEuclideanLin (vstar + t • r), vstar + t • r⟫ -
          (1 / 2 : ℝ) * ⟪M.toEuclideanLin vstar, vstar⟫) +
        ((Δt / 4) * (∑ j : Fin (Nx - 2), ((vstar + t • r) j) ^ 4) -
          (Δt / 4) * (∑ j : Fin (Nx - 2), (vstar j) ^ 4)) +
        (-⟪b, vstar + t • r⟫ - (-⟪b, vstar⟫)) := by
      dsimp [Φ]; ring
    rw [hphi_sub, hM_exp, hq_exp, hb_exp, hr_sq]
    ring
  let C : ℝ :=
    |(1 / 2 : ℝ) * ⟪M.toEuclideanLin r, r⟫| +
      (Δt / 4) * ∑ j : Fin (Nx - 2),
        (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * |vstar j| * |r j| ^ 3 + (r j) ^ 4) + 1
  have hC_pos : 0 < C := by
    have hsum_nn : 0 ≤ ∑ j : Fin (Nx - 2),
        (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * |vstar j| * |r j| ^ 3 + (r j) ^ 4) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    have hdt_nn : 0 ≤ (Δt / 4) * ∑ j : Fin (Nx - 2),
        (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * |vstar j| * |r j| ^ 3 + (r j) ^ 4) :=
      mul_nonneg (by positivity) hsum_nn
    dsimp [C]
    linarith [abs_nonneg ((1 / 2 : ℝ) * ⟪M.toEuclideanLin r, r⟫)]
  let t : ℝ := -min 1 (‖r‖ ^ 2 / (2 * C))
  have ht_neg : t < 0 := by
    have hmin_pos : 0 < min 1 (‖r‖ ^ 2 / (2 * C)) := lt_min one_pos (by positivity)
    linarith
  have ht_abs : |t| ≤ 1 := by
    dsimp [t]
    rw [abs_neg, abs_of_pos (lt_min one_pos (by positivity))]
    exact min_le_left _ _
  have ht_bound : t ^ 2 * C ≤ -t * (‖r‖ ^ 2 / 2) := by
    have hle : -t ≤ ‖r‖ ^ 2 / (2 * C) := by
      dsimp [t]; rw [neg_neg]; exact min_le_right _ _
    calc t ^ 2 * C = (-t * C) * (-t) := by ring
      _ ≤ (-t * C) * (‖r‖ ^ 2 / (2 * C)) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (by linarith) hC_pos.le)
      _ = -t * (‖r‖ ^ 2 / 2) := by field_simp
  have hquad_le :
      (1 / 2 : ℝ) * ⟪M.toEuclideanLin r, r⟫ +
        (Δt / 4) * ∑ j : Fin (Nx - 2),
          (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * t * (vstar j) * (r j) ^ 3 +
            t ^ 2 * (r j) ^ 4) ≤ C := by
    have h1 := le_abs_self ((1 / 2 : ℝ) * ⟪M.toEuclideanLin r, r⟫)
    have hsum : ∑ j : Fin (Nx - 2),
        (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * t * (vstar j) * (r j) ^ 3 + t ^ 2 * (r j) ^ 4) ≤
        ∑ j : Fin (Nx - 2),
          (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * |vstar j| * |r j| ^ 3 + (r j) ^ 4) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht_abs]
      have h4 : 4 * t * (vstar j) * (r j) ^ 3 ≤ 4 * |vstar j| * |r j| ^ 3 := by
        calc 4 * t * (vstar j) * (r j) ^ 3
            ≤ |4 * t * (vstar j) * (r j) ^ 3| := le_abs_self _
          _ = 4 * |t| * |vstar j| * |r j| ^ 3 := by
              rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          _ ≤ 4 * 1 * |vstar j| * |r j| ^ 3 := by gcongr
          _ = 4 * |vstar j| * |r j| ^ 3 := by ring
      have hr4 : t ^ 2 * (r j) ^ 4 ≤ (r j) ^ 4 :=
        mul_le_of_le_one_left ((pow_nonneg (sq_nonneg _) 2).trans_eq (by ring)) ht2
      linarith
    dsimp [C]
    nlinarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ Δt / 4)]
  have hneg : Φ (vstar + t • r) - Φ vstar < 0 := by
    rw [hvar t]
    have h1 : t ^ 2 * ((1 / 2 : ℝ) * ⟪M.toEuclideanLin r, r⟫ +
        (Δt / 4) * ∑ j : Fin (Nx - 2),
          (6 * (vstar j) ^ 2 * (r j) ^ 2 + 4 * t * (vstar j) * (r j) ^ 3 +
            t ^ 2 * (r j) ^ 4)) ≤ t ^ 2 * C :=
      mul_le_mul_of_nonneg_left hquad_le (sq_nonneg t)
    linarith [mul_neg_of_neg_of_pos ht_neg hr_pos]
  linarith [hvstar_global (vstar + t • r)]

/-- Existence and uniqueness of the solution `v` to the nonlinear Eyre-type step equation
when `h ≠ 0`, `0 < Δt`, and `0 < ε`. -/
theorem exists_unique_nonlinApprox1Step (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    ∃! v : EuclideanSpace ℝ (Fin (Nx - 2)),
      v - u =
        Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube v) -
          Δt • (discreteLaplacian Nx h).toEuclideanLin u -
          (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin v := by
  let L := Matrix.dirichletLaplacian1D (Nx - 2) h
  let B := L⁻¹ + Δt • (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ)
  obtain ⟨v, hv⟩ := exists_nonlin_sol Nx hh hΔt hε (B.toEuclideanLin u)
  refine ⟨v, (nonlin_eq_iff Nx hh u v).mpr hv, fun w hw ↦ ?_⟩
  have hw' := (nonlin_eq_iff Nx hh u w).mp hw
  have hmono := nonlin_strong_monotone Nx hh hΔt hε w v
  dsimp at hmono
  rw [hw', hv, sub_self, inner_zero_left] at hmono
  have hc : 0 < 2 * ε * Real.sqrt Δt := by positivity
  have hsq : ‖w - v‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 : ‖w - v‖ = 0 := by
    nlinarith [norm_nonneg (w - v), sq_nonneg ‖w - v‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Single-step map `uⁿ ↦ uⁿ⁺¹` solving the nonlinear Eyre-type scheme.
Returns the unique solution when `h ≠ 0`, `0 < Δt`, and `0 < ε`, and `0` otherwise. -/
noncomputable def nonlinApprox1Step (Nx : ℕ) (h Δt ε : ℝ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  if hcond : h ≠ 0 ∧ 0 < Δt ∧ 0 < ε then
    Classical.choose (exists_unique_nonlinApprox1Step Nx hcond.1 hcond.2.1 hcond.2.2 u)
  else 0

/-- Definitional unfolding of `nonlinApprox1Step`. -/
theorem nonlinApprox1Step_def (Nx : ℕ) (h Δt ε : ℝ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    nonlinApprox1Step Nx h Δt ε u =
      if hcond : h ≠ 0 ∧ 0 < Δt ∧ 0 < ε then
        Classical.choose (exists_unique_nonlinApprox1Step Nx hcond.1 hcond.2.1 hcond.2.2 u)
      else 0 := by
  rfl

/-- `v = nonlinApprox1Step Nx h Δt ε u` satisfies the nonlinear Eyre-type difference equation
when `h ≠ 0`, `0 < Δt`, and `0 < ε`. -/
theorem nonlinApprox1Step_spec (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    let v := nonlinApprox1Step Nx h Δt ε u
    v - u =
      Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube v) -
        Δt • (discreteLaplacian Nx h).toEuclideanLin u -
        (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin v := by
  have hcond : h ≠ 0 ∧ 0 < Δt ∧ 0 < ε := ⟨hh, hΔt, hε⟩
  rw [nonlinApprox1Step_def]
  split_ifs
  exact (Classical.choose_spec
    (exists_unique_nonlinApprox1Step Nx hcond.1 hcond.2.1 hcond.2.2 u)).1

/-- Uniqueness for the nonlinear Eyre-type scheme: any `v` satisfying the scheme equation
equals `nonlinApprox1Step Nx h Δt ε u`. -/
theorem eq_nonlinApprox1Step_of_eq (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) {u v : EuclideanSpace ℝ (Fin (Nx - 2))}
    (hv :
      v - u =
        Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube v) -
          Δt • (discreteLaplacian Nx h).toEuclideanLin u -
          (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin v) :
    v = nonlinApprox1Step Nx h Δt ε u := by
  have hcond : h ≠ 0 ∧ 0 < Δt ∧ 0 < ε := ⟨hh, hΔt, hε⟩
  rw [nonlinApprox1Step_def]
  split_ifs
  exact (Classical.choose_spec
    (exists_unique_nonlinApprox1Step Nx hcond.1 hcond.2.1 hcond.2.2 u)).2 v hv

/-- Global Lipschitz continuity of `nonlinApprox1Step Nx h Δt ε` on `EuclideanSpace` when
`h ≠ 0`, `0 < Δt`, and `0 < ε`. -/
theorem nonlinApprox1Step_lipschitz (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) :
    ∃ K ≥ 0, ∀ u₁ u₂ : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖nonlinApprox1Step Nx h Δt ε u₁ - nonlinApprox1Step Nx h Δt ε u₂‖ ≤ K * ‖u₁ - u₂‖ := by
  let L := Matrix.dirichletLaplacian1D (Nx - 2) h
  let B := L⁻¹ + Δt • (1 : Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ)
  let c := 2 * ε * Real.sqrt Δt
  have hc_pos : 0 < c := by positivity
  refine ⟨‖B‖ / c, by positivity, fun u₁ u₂ ↦ ?_⟩
  let v₁ := nonlinApprox1Step Nx h Δt ε u₁
  let v₂ := nonlinApprox1Step Nx h Δt ε u₂
  by_cases hveq : v₁ = v₂
  · rw [show nonlinApprox1Step Nx h Δt ε u₁ - nonlinApprox1Step Nx h Δt ε u₂ = 0 from
      sub_eq_zero.mpr hveq, norm_zero]
    exact mul_nonneg (by positivity) (norm_nonneg _)
  · have hv1 := (nonlin_eq_iff Nx hh u₁ v₁).mp (nonlinApprox1Step_spec Nx hh hΔt hε u₁)
    have hv2 := (nonlin_eq_iff Nx hh u₂ v₂).mp (nonlinApprox1Step_spec Nx hh hΔt hε u₂)
    have hmono := nonlin_strong_monotone Nx hh hΔt hε v₁ v₂
    dsimp at hmono
    rw [hv1, hv2, ← map_sub] at hmono
    have hcs : ⟪B.toEuclideanLin (u₁ - u₂), v₁ - v₂⟫ ≤
        ‖B.toEuclideanLin (u₁ - u₂)‖ * ‖v₁ - v₂‖ :=
      real_inner_le_norm _ _
    have hop : ‖B.toEuclideanLin (u₁ - u₂)‖ ≤ ‖B‖ * ‖u₁ - u₂‖ :=
      Matrix.l2_opNorm_mulVec B (u₁ - u₂)
    have hv_pos : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hveq)
    have hmul : c * ‖v₁ - v₂‖ ^ 2 ≤ (‖B‖ * ‖u₁ - u₂‖) * ‖v₁ - v₂‖ :=
      hmono.trans (hcs.trans (mul_le_mul_of_nonneg_right hop hv_pos.le))
    have hle : c * ‖v₁ - v₂‖ ≤ ‖B‖ * ‖u₁ - u₂‖ := by
      have h1 : (c * ‖v₁ - v₂‖) * ‖v₁ - v₂‖ ≤ (‖B‖ * ‖u₁ - u₂‖) * ‖v₁ - v₂‖ := by
        linarith [show c * ‖v₁ - v₂‖ ^ 2 = (c * ‖v₁ - v₂‖) * ‖v₁ - v₂‖ by ring]
      exact le_of_mul_le_mul_right h1 hv_pos
    calc ‖v₁ - v₂‖ = (c * ‖v₁ - v₂‖) / c := by field_simp
      _ ≤ (‖B‖ * ‖u₁ - u₂‖) / c := div_le_div_of_nonneg_right hle hc_pos.le
      _ = (‖B‖ / c) * ‖u₁ - u₂‖ := by ring

/-- Fine propagator for the nonlinear Eyre-type scheme, iterating `J` sub-steps of size
`ΔT / J`. -/
noncomputable def nonlinApprox1FineOp (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  (nonlinApprox1Step Nx h (ΔT / (J : ℝ)) ε)^[J] u

/-- Definitional unfolding of `nonlinApprox1FineOp`. -/
theorem nonlinApprox1FineOp_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    nonlinApprox1FineOp Nx h ΔT ε J u = (nonlinApprox1Step Nx h (ΔT / (J : ℝ)) ε)^[J] u := by
  rfl

/-- Global Lipschitz continuity of `nonlinApprox1FineOp Nx h ΔT ε J` when `h ≠ 0`, `0 < ΔT`,
`0 < ε`, and `1 ≤ J`. -/
theorem nonlinApprox1FineOp_lipschitz (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    (hε : 0 < ε) {J : ℕ} (hJ : 1 ≤ J) :
    ∃ K ≥ 0, ∀ u₁ u₂ : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖nonlinApprox1FineOp Nx h ΔT ε J u₁ - nonlinApprox1FineOp Nx h ΔT ε J u₂‖ ≤
        K * ‖u₁ - u₂‖ := by
  let δ : ℝ := ΔT / (J : ℝ)
  have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hdt : 0 < δ := div_pos hΔT hJpos
  obtain ⟨K, hK_nn, hK⟩ := nonlinApprox1Step_lipschitz Nx hh hdt hε
  refine ⟨K ^ J, pow_nonneg hK_nn _, fun u₁ u₂ ↦ ?_⟩
  simp only [nonlinApprox1FineOp_def]
  change ‖(nonlinApprox1Step Nx h δ ε)^[J] u₁ -
    (nonlinApprox1Step Nx h δ ε)^[J] u₂‖ ≤ K ^ J * ‖u₁ - u₂‖
  have hiter : ∀ r : ℕ, ‖(nonlinApprox1Step Nx h δ ε)^[r] u₁ -
      (nonlinApprox1Step Nx h δ ε)^[r] u₂‖ ≤ K ^ r * ‖u₁ - u₂‖ := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
      calc ‖nonlinApprox1Step Nx h δ ε ((nonlinApprox1Step Nx h δ ε)^[r] u₁) -
            nonlinApprox1Step Nx h δ ε ((nonlinApprox1Step Nx h δ ε)^[r] u₂)‖
          ≤ K * ‖(nonlinApprox1Step Nx h δ ε)^[r] u₁ -
              (nonlinApprox1Step Nx h δ ε)^[r] u₂‖ := hK _ _
        _ ≤ K * (K ^ r * ‖u₁ - u₂‖) := mul_le_mul_of_nonneg_left ihr hK_nn
        _ = (K * K ^ r) * ‖u₁ - u₂‖ := by ring
  exact hiter J

/-- Literal printed NPA-II coarse amplification matrix (omitting `ε²`):
`[(I + ΔT D_h² - 3 ΔT D_h)⁻¹ (I - 3 ΔT D_h)]^m`. -/
noncomputable def coOpNpa2Lit (Nx : ℕ) (h ΔT : ℝ) (m : ℕ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  ((1 + ΔT • discreteLaplacian Nx h ^ 2 - (3 * ΔT) • discreteLaplacian Nx h)⁻¹ *
    (1 - (3 * ΔT) • discreteLaplacian Nx h)) ^ m

/-- Definitional unfolding of `coOpNpa2Lit`. -/
theorem coOpNpa2Lit_def (Nx : ℕ) (h ΔT : ℝ) (m : ℕ) :
    coOpNpa2Lit Nx h ΔT m =
      ((1 + ΔT • discreteLaplacian Nx h ^ 2 - (3 * ΔT) • discreteLaplacian Nx h)⁻¹ *
        (1 - (3 * ΔT) • discreteLaplacian Nx h)) ^ m := by
  rfl

/-- Corrected NPA-II coarse amplification matrix `P_3^m` retaining `ε²`. -/
noncomputable def coOpNpa2 (Nx : ℕ) (h ΔT ε : ℝ) (m : ℕ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  (coarseAmplification Nx h ΔT ε 3) ^ m

/-- Definitional unfolding of `coOpNpa2`. -/
theorem coOpNpa2_def (Nx : ℕ) (h ΔT ε : ℝ) (m : ℕ) :
    coOpNpa2 Nx h ΔT ε m = (coarseAmplification Nx h ΔT ε 3) ^ m := by
  rfl

/-- `coOpNpa2Lit Nx h ΔT m` coincides with `coOpNpa2 Nx h ΔT 1 m`. -/
theorem coOpNpa2Lit_eq_coOpNpa2_one (Nx : ℕ) (h ΔT : ℝ) (m : ℕ) :
    coOpNpa2Lit Nx h ΔT m = coOpNpa2 Nx h ΔT 1 m := by
  rw [coOpNpa2Lit_def, coOpNpa2_def, coarseAmplification_def, polyDenomMatrix_def]
  have h1 : 1 + ΔT • discreteLaplacian Nx h ^ 2 - (3 * ΔT) • discreteLaplacian Nx h =
      1 - (((3 : ℕ) : ℝ) * ΔT) • discreteLaplacian Nx h +
        ((1 : ℝ) ^ 2 * ΔT) • discreteLaplacian Nx h ^ 2 := by
    norm_num
    abel
  have h2 : 1 - (3 * ΔT) • discreteLaplacian Nx h =
      1 - (((3 : ℕ) : ℝ) * ΔT) • discreteLaplacian Nx h := by
    norm_num
  rw [h1, h2]

/-- Nonexpansiveness bound `‖coOpNpa2 Nx h ΔT ε m‖ ≤ 1` for `h ≠ 0`, `0 < ΔT`, `0 < ε`,
and all `m : ℕ`. -/
theorem l2_opNorm_coOpNpa2_le_one (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0)
    (hΔT : 0 < ΔT) (hε : 0 < ε) (m : ℕ) :
    ‖coOpNpa2 Nx h ΔT ε m‖ ≤ 1 := by
  rw [coOpNpa2_def]
  have hP3 : ‖coarseAmplification Nx h ΔT ε 3‖ < 1 :=
    l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 3
  induction m with
  | zero =>
    rw [pow_zero, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp
  | succ k ih =>
    rw [pow_succ]
    calc ‖coarseAmplification Nx h ΔT ε 3 ^ k * coarseAmplification Nx h ΔT ε 3‖
        ≤ ‖coarseAmplification Nx h ΔT ε 3 ^ k‖ * ‖coarseAmplification Nx h ΔT ε 3‖ :=
          norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul ih hP3.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Strict contraction bound `‖coOpNpa2 Nx h ΔT ε m‖ < 1` for `h ≠ 0`, `0 < ΔT`, `0 < ε`,
and `1 ≤ m`. -/
theorem l2_opNorm_coOpNpa2_lt_one (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0)
    (hΔT : 0 < ΔT) (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ‖coOpNpa2 Nx h ΔT ε m‖ < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [coOpNpa2_def, pow_succ]
  have h1 : ‖coarseAmplification Nx h ΔT ε 3 ^ k‖ ≤ 1 := by
    simpa [coOpNpa2_def] using l2_opNorm_coOpNpa2_le_one Nx hh hΔT hε k
  have h2 : ‖coarseAmplification Nx h ΔT ε 3‖ < 1 :=
    l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 3
  calc ‖coarseAmplification Nx h ΔT ε 3 ^ k * coarseAmplification Nx h ΔT ε 3‖
      ≤ ‖coarseAmplification Nx h ΔT ε 3 ^ k‖ * ‖coarseAmplification Nx h ΔT ε 3‖ :=
        norm_mul_le _ _
    _ ≤ 1 * ‖coarseAmplification Nx h ΔT ε 3‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖coarseAmplification Nx h ΔT ε 3‖ := one_mul _
    _ < 1 := h2

end NonlinearOperators

end Papers.arxiv_2304_14074
