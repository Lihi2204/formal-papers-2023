module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal R Karam, Bassam Bamieh, "Implicit
   Boundary Conditions in Partial Differential Equations Discretizations: Identifying Spurious
   Modes and Model Reduction", arXiv:2306.15802, https://arxiv.org/abs/2306.15802, DOI:
   https://doi.org/10.1016/j.jcp.2023.112743. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_15802.FiniteDAE
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Truncated Observability Reduction and Eigenmode Quality Criteria

This module formalizes the finite-horizon observability reduction procedure and the two
eigenmode quality measures of Karam and Bamieh (`arXiv:2306.15802`, Section 3 and
Section 3.2):

1. **Truncated observability reduction**: choosing a basis matrix $M$ with
   $\mathrm{Im}(M) = \ker(\mathcal{O}_k)$ enforces $C A^j M = 0$ for all $j < k$, and for
   $k \ge n$ recovers exact $A$-invariance $A M = M (M_L A M)$.
2. **Boundary derivative test**: when only the explicit boundary condition $\mathrm{Im}(M) =
   \ker(C)$ ($k = 1$) is enforced, a reconstructed trajectory $z(t) = M y(t)$ satisfies
   $C z(t) = 0$ identically, has ODE defect $\dot{z}(t) - A z(t) = -(I - M M_L) A M y(t)$,
   and has boundary derivative residual $s = C A M \tilde{v}$ on a candidate eigenvector
   $\tilde{v}$ of $A_1 = M_L A M$.
3. **Grassmann distance angle criterion**: comparing the real 2-planes spanned by the real and
   imaginary parts of $M \tilde{v}$ and $A M \tilde{v}$ via canonical principal angles
   `Submodule.principalAngles` and Grassmann distance
   $\theta = (\sum_k \theta_k^2)^{1/2}$.

## Main declarations

- `Papers.arxiv_2306_15802.algFirst_satisfies_truncated_constraints`,
  `Papers.arxiv_2306_15802.algFirst_mul_eq_zero_of_one_le`,
  `Papers.arxiv_2306_15802.algFirst_invariant_of_card_le`:
  enforced truncated constraints $C A^j M = 0$ for $j < k$ and exact invariance for $k \ge n$.
- `Papers.arxiv_2306_15802.reconstructed_bc_eq_zero`,
  `Papers.arxiv_2306_15802.reconstructed_ode_defect`,
  `Papers.arxiv_2306_15802.reconstructed_meanSquare_ode_defect`,
  `Papers.arxiv_2306_15802.reconstructed_meanSquare_bc_deriv_defect`:
  boundary satisfaction, ODE defect, and time-averaged square violations for $z(t) = M y(t)$.
- `Papers.arxiv_2306_15802.complexifyMatrix`,
  `Papers.arxiv_2306_15802.boundaryDerivativeResidual`,
  `Papers.arxiv_2306_15802.boundaryDerivativeViolation`,
  `Papers.arxiv_2306_15802.boundaryDerivativeQuality`,
  `Papers.arxiv_2306_15802.boundaryDerivativeResidual_eq_zero_of_isEigenpair`,
  `Papers.arxiv_2306_15802.isEigenpair_lift_iff_boundaryDerivativeResidual_eq_zero`:
  the boundary derivative residual $\|C A M \tilde{v}\|_2$ and exactness characterization.
- `Papers.arxiv_2306_15802.complexVecRealSpan`,
  `Papers.arxiv_2306_15802.complexFamilyRealSpan`,
  `Papers.arxiv_2306_15802.complexVecRealSpan_mulVec_le_of_isEigenpair`,
  `Papers.arxiv_2306_15802.grassmannDistance`,
  `Papers.arxiv_2306_15802.principalCosines_eq_cosPrincipalAngles_of_orthonormal`,
  `Papers.arxiv_2306_15802.angleCriterion`,
  `Papers.arxiv_2306_15802.angleCriterion_eq_zero_of_isEigenpair`,
  `Papers.arxiv_2306_15802.norm_mulVec_eq_zero_iff`:
  real 2-planes, Grassmann distance on `Submodule.principalAngles`, orthonormal overlap cosine
  bridge, and the angle criterion for nonzero and zero eigenvalues.

## Source correspondence

Corresponds to `JCP_revision_final.tex`, Section 3
(Algorithm 1, lines 741--770) and Section 3.2 (lines 954--1255, including Algorithm 2 and
Algorithm 3), under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15802

open Matrix NormedSpace

/-! ### Truncated observability reduction -/

section TruncatedReduction

/-- Any matrix `M` whose column space equals `ker O_k` satisfies `(C * A ^ j) * M = 0` for all
`j < k`. -/
theorem algFirst_satisfies_truncated_constraints {n q r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) (k : ℕ)
    (M : Matrix (Fin n) (Fin r) ℝ)
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker (truncatedObsMatrix A C k).mulVecLin) :
    ∀ j < k, (C * A ^ j) * M = 0 := by
  intro j hj; ext i l
  have hmem : M *ᵥ Pi.single l (1 : ℝ) ∈ LinearMap.ker (truncatedObsMatrix A C k).mulVecLin :=
    hM_range ▸ ⟨Pi.single l 1, rfl⟩
  rw [ker_truncatedObsMatrix_eq_unobservableSubmoduleUpTo,
    Matrix.mem_unobservableSubmoduleUpTo_iff] at hmem
  have h0 : ((C * A ^ j * M) *ᵥ Pi.single l (1 : ℝ)) i = 0 := by
    rw [← Matrix.mulVec_mulVec]; exact congrFun (hmem j hj) i
  simpa [Matrix.mulVec_single] using h0

/-- For `1 ≤ k`, any matrix `M` with `range M = ker O_k` satisfies the explicit boundary
constraint `C * M = 0`. -/
theorem algFirst_mul_eq_zero_of_one_le {n q r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k)
    (M : Matrix (Fin n) (Fin r) ℝ)
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker (truncatedObsMatrix A C k).mulVecLin) :
    C * M = 0 := by
  simpa using algFirst_satisfies_truncated_constraints A C k M hM_range 0
    (Nat.pos_of_ne_zero (by omega))

/-- When `n ≤ k`, `ker O_k = ker O_n` is `A`-invariant, so `A * M = M * (M_L * A * M)` for any
basis matrix `M` of `ker O_k` and left inverse `M_L` of `M`. -/
theorem algFirst_invariant_of_card_le {n q r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) {k : ℕ} (hnk : n ≤ k)
    (M : Matrix (Fin n) (Fin r) ℝ) (M_L : Matrix (Fin r) (Fin n) ℝ)
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker (truncatedObsMatrix A C k).mulVecLin)
    (hML : M_L * M = 1) :
    A * M = M * compressedOperator A M M_L := by
  have hker : LinearMap.range M.mulVecLin = LinearMap.ker (truncatedObsMatrix A C n).mulVecLin :=
    hM_range.trans (ker_truncatedObsMatrix_eq_of_le A C hnk)
  have hinv := (ker_truncatedObsMatrix_card_isLargestInvariant A C).2.1
  ext i j
  have hcol : M *ᵥ Pi.single j (1 : ℝ) ∈ LinearMap.ker (truncatedObsMatrix A C n).mulVecLin :=
    hker ▸ ⟨Pi.single j 1, rfl⟩
  have hAcol : A *ᵥ (M *ᵥ Pi.single j (1 : ℝ)) ∈
      LinearMap.ker (truncatedObsMatrix A C n).mulVecLin :=
    hinv ⟨M *ᵥ Pi.single j 1, hcol, rfl⟩
  rw [← hker] at hAcol
  rcases hAcol with ⟨u, hu⟩
  change M *ᵥ u = A *ᵥ (M *ᵥ Pi.single j 1) at hu
  have hu_eq : u = compressedOperator A M M_L *ᵥ Pi.single j (1 : ℝ) := by
    have hmul := congrArg (fun v ↦ M_L *ᵥ v) hu
    rw [Matrix.mulVec_mulVec, hML, Matrix.one_mulVec] at hmul
    rw [hmul, compressedOperator_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hvec : (A * M) *ᵥ Pi.single j (1 : ℝ) =
      (M * compressedOperator A M M_L) *ᵥ Pi.single j (1 : ℝ) := by
    rw [← Matrix.mulVec_mulVec, ← hu, hu_eq, Matrix.mulVec_mulVec]
  simpa [Matrix.mulVec_single] using congrFun hvec i

end TruncatedReduction

/-! ### Reconstructed trajectory defect and boundary derivative test -/

section BoundaryDerivativeTest

private lemma mul_eq_zero_of_range_eq_ker {n q r : ℕ}
    {C : Matrix (Fin q) (Fin n) ℝ} {M : Matrix (Fin n) (Fin r) ℝ}
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker C.mulVecLin) : C * M = 0 := by
  ext i j
  have hmem : M *ᵥ Pi.single j (1 : ℝ) ∈ LinearMap.ker C.mulVecLin :=
    hM_range ▸ ⟨Pi.single j 1, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at hmem
  simpa [Matrix.mulVec_single] using congrFun hmem i

private lemma hasDerivAt_mulVec_of_real {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ B *ᵥ f s) (B *ᵥ f') t :=
  (LinearMap.toContinuousLinearMap B.mulVecLin).hasFDerivAt.comp_hasDerivAt t hf

/-- When `range M = ker C`, the trajectory `z(t) = M exp(t A₁) y₀` reconstructed from the
compressed system `A₁ = M_L A M` satisfies the explicit boundary condition `C z(t) = 0` for all
`t`. -/
theorem reconstructed_bc_eq_zero {n q r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r) ℝ) (M_L : Matrix (Fin r) (Fin n) ℝ)
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker C.mulVecLin)
    (y₀ : Fin r → ℝ) (t : ℝ) :
    C *ᵥ (M *ᵥ (NormedSpace.exp (t • compressedOperator A M M_L) *ᵥ y₀)) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_eq_zero_of_range_eq_ker hM_range, Matrix.zero_mulVec]

/-- The reconstructed trajectory `z(t) = M exp(t A₁) y₀` satisfies
`dz/dt - A z(t) = -((I - M M_L) A M) y(t)`, and solves `dz/dt = A z(t)` at time `t` if and only if
`A z(t) ∈ range M`. -/
theorem reconstructed_ode_defect {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin r) ℝ) (M_L : Matrix (Fin r) (Fin n) ℝ)
    (hML : M_L * M = 1) (y₀ : Fin r → ℝ) :
    let A₁ := compressedOperator A M M_L
    let y : ℝ → Fin r → ℝ := fun t ↦ NormedSpace.exp (t • A₁) *ᵥ y₀
    let z : ℝ → Fin n → ℝ := fun t ↦ M *ᵥ y t
    (∀ t : ℝ, deriv z t - A *ᵥ z t = -(((1 - M * M_L) * A * M) *ᵥ y t)) ∧
    (∀ t : ℝ, deriv z t = A *ᵥ z t ↔ A *ᵥ z t ∈ LinearMap.range M.mulVecLin) := by
  intro A₁ y z
  have hdz : ∀ t : ℝ, deriv z t = (M * A₁) *ᵥ y t := fun t ↦ by
    rw [(hasDerivAt_mulVec_of_real M (hasDerivAt_exp_mulVec A₁ y₀ t)).deriv, Matrix.mulVec_mulVec]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hdz t, show A *ᵥ z t = (A * M) *ᵥ y t by simp [z, Matrix.mulVec_mulVec],
      ← Matrix.sub_mulVec, ← Matrix.neg_mulVec]
    congr 1; simp only [A₁, compressedOperator_def, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, neg_sub]
  · rw [hdz t, show (M * A₁) *ᵥ y t = (M * M_L) *ᵥ (A *ᵥ z t) by
      simp [z, A₁, compressedOperator_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]]
    refine ⟨fun h ↦ ⟨M_L *ᵥ (A *ᵥ z t), ?_⟩, ?_⟩
    · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]; exact h
    · rintro ⟨u, hu⟩; change M *ᵥ u = A *ᵥ z t at hu
      rw [← hu, Matrix.mulVec_mulVec, Matrix.mul_assoc, hML, Matrix.mul_one]

/-- Time-averaged mean-square ODE defect over `[0, T]` for `z(t) = M y(t)` in the Euclidean
`PiLp 2` norm. -/
theorem reconstructed_meanSquare_ode_defect {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin n) (Fin r) ℝ) (M_L : Matrix (Fin r) (Fin n) ℝ)
    (y₀ : Fin r → ℝ) (T : ℝ) :
    let A₁ := compressedOperator A M M_L
    let y : ℝ → Fin r → ℝ := fun t ↦ NormedSpace.exp (t • A₁) *ᵥ y₀
    let z : ℝ → Fin n → ℝ := fun t ↦ M *ᵥ y t
    (1 / T) * ∫ t in (0 : ℝ)..T, ‖WithLp.toLp 2 (A *ᵥ z t - M *ᵥ deriv y t)‖ ^ 2 =
      (1 / T) * ∫ t in (0 : ℝ)..T, ‖WithLp.toLp 2 (((1 - M * M_L) * A * M) *ᵥ y t)‖ ^ 2 := by
  intro A₁ y z; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [(hasDerivAt_exp_mulVec A₁ y₀ t).deriv,
    show A *ᵥ z t = (A * M) *ᵥ y t by simp [z, Matrix.mulVec_mulVec],
    show M *ᵥ (A₁ *ᵥ y t) = (M * M_L * A * M) *ᵥ y t by
      simp [A₁, compressedOperator_def, Matrix.mulVec_mulVec, Matrix.mul_assoc],
    ← Matrix.sub_mulVec]
  congr 2; simp [Matrix.sub_mul, Matrix.mul_assoc]

/-- Time-averaged mean-square first implicit boundary condition defect over `[0, T]` in the
Euclidean `PiLp 2` norm. -/
theorem reconstructed_meanSquare_bc_deriv_defect {n q r : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r) ℝ) (M_L : Matrix (Fin r) (Fin n) ℝ)
    (y₀ : Fin r → ℝ) (T : ℝ) :
    let A₁ := compressedOperator A M M_L
    let y : ℝ → Fin r → ℝ := fun t ↦ NormedSpace.exp (t • A₁) *ᵥ y₀
    let z : ℝ → Fin n → ℝ := fun t ↦ M *ᵥ y t
    (1 / T) * ∫ t in (0 : ℝ)..T, ‖WithLp.toLp 2 (C *ᵥ (A *ᵥ z t))‖ ^ 2 =
      (1 / T) * ∫ t in (0 : ℝ)..T, ‖WithLp.toLp 2 ((C * A * M) *ᵥ y t)‖ ^ 2 := by
  intro A₁ y z; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show C *ᵥ (A *ᵥ z t) = (C * A * M) *ᵥ y t by simp [z, Matrix.mulVec_mulVec, Matrix.mul_assoc]]

/-- Embed a real matrix entrywise into `ℂ`. -/
@[expose] def complexifyMatrix {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℂ :=
  B.map Complex.ofReal

/-- Definitional unfolding of `complexifyMatrix`. -/
theorem complexifyMatrix_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    complexifyMatrix B = B.map Complex.ofReal := rfl

/-- Entrywise evaluation of `complexifyMatrix`. -/
@[simp, grind =]
theorem complexifyMatrix_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    complexifyMatrix B i j = (B i j : ℂ) := rfl

private theorem complexifyMatrix_mul {m k n : ℕ}
    (B₁ : Matrix (Fin m) (Fin k) ℝ) (B₂ : Matrix (Fin k) (Fin n) ℝ) :
    complexifyMatrix (B₁ * B₂) = complexifyMatrix B₁ * complexifyMatrix B₂ := by
  ext i j; simp [complexifyMatrix, Matrix.mul_apply]

private theorem complexifyMatrix_one {n : ℕ} :
    complexifyMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private theorem complexifyMatrix_zero {m n : ℕ} :
    complexifyMatrix (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext i j; simp

section Residual

variable {n q r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ)
  (M : Matrix (Fin n) (Fin r) ℝ) (v : Fin r → ℂ)

/-- The first implicit constraint residual `s = C A M v` for a complex candidate eigenvector `v`
of the compressed operator `A₁ = M_L A M`. -/
@[expose] def boundaryDerivativeResidual : Fin q → ℂ := (complexifyMatrix (C * A * M)) *ᵥ v

/-- Definitional unfolding of `boundaryDerivativeResidual`. -/
theorem boundaryDerivativeResidual_def :
    boundaryDerivativeResidual A C M v = (complexifyMatrix (C * A * M)) *ᵥ v := rfl

/-- The Euclidean `PiLp 2` norm `‖C A M v‖₂` quantifying violation of the first implicit
boundary constraint. -/
@[expose] noncomputable def boundaryDerivativeViolation : ℝ :=
  ‖WithLp.toLp 2 (boundaryDerivativeResidual A C M v)‖

/-- Definitional unfolding of `boundaryDerivativeViolation`. -/
theorem boundaryDerivativeViolation_def :
    boundaryDerivativeViolation A C M v = ‖WithLp.toLp 2 (boundaryDerivativeResidual A C M v)‖ :=
  rfl

/-- Nonnegativity of `boundaryDerivativeViolation`. -/
theorem boundaryDerivativeViolation_nonneg : 0 ≤ boundaryDerivativeViolation A C M v :=
  norm_nonneg _

/-- The boundary derivative mode quality measure `1 / ‖C A M v‖₂`. -/
@[expose] noncomputable def boundaryDerivativeQuality : ℝ :=
  (boundaryDerivativeViolation A C M v)⁻¹

/-- Definitional unfolding of `boundaryDerivativeQuality`. -/
theorem boundaryDerivativeQuality_def :
    boundaryDerivativeQuality A C M v = (boundaryDerivativeViolation A C M v)⁻¹ := rfl

end Residual

/-- If `C * M = 0` and `M *ᵥ v` is an eigenvector of `A`, then the boundary derivative residual
`C A M v` and its norm vanish. -/
theorem boundaryDerivativeResidual_eq_zero_of_isEigenpair {n q r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin q) (Fin n) ℝ} {M : Matrix (Fin n) (Fin r) ℝ}
    {v : Fin r → ℂ} {lam : ℂ} (hCM : C * M = 0)
    (heig : (complexifyMatrix A) *ᵥ ((complexifyMatrix M) *ᵥ v) =
      lam • ((complexifyMatrix M) *ᵥ v)) :
    boundaryDerivativeResidual A C M v = 0 ∧ boundaryDerivativeViolation A C M v = 0 := by
  have hres : boundaryDerivativeResidual A C M v = 0 := by
    rw [boundaryDerivativeResidual_def, complexifyMatrix_mul, complexifyMatrix_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← complexifyMatrix_mul, hCM, complexifyMatrix_zero,
      Matrix.zero_mulVec, smul_zero]
  refine ⟨hres, ?_⟩
  rw [boundaryDerivativeViolation_def, hres]; simp

private lemma complexifyMatrix_mulVec_eq_zero_iff {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℂ) :
    (complexifyMatrix B) *ᵥ u = 0 ↔
      B *ᵥ (fun i ↦ (u i).re) = 0 ∧ B *ᵥ (fun i ↦ (u i).im) = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hre, him⟩ ↦ ?_⟩
  · ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re (congrFun h i)
  · ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.im (congrFun h i)
  · ext i; apply Complex.ext
    · simpa [Matrix.mulVec, dotProduct] using congrFun hre i
    · simpa [Matrix.mulVec, dotProduct] using congrFun him i

/-- For an eigenpair `(lam, v)` of the compressed operator `A₁ = M_L A M` with
`range M = ker C` and `M_L * M = 1`, the lifted mode `M *ᵥ v` is an eigenpair of `A` if and only
if the boundary derivative residual `C A M v` vanishes. -/
theorem isEigenpair_lift_iff_boundaryDerivativeResidual_eq_zero {n q r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin q) (Fin n) ℝ}
    {M : Matrix (Fin n) (Fin r) ℝ} {M_L : Matrix (Fin r) (Fin n) ℝ}
    (hM_range : LinearMap.range M.mulVecLin = LinearMap.ker C.mulVecLin)
    (hML : M_L * M = 1) {v : Fin r → ℂ} {lam : ℂ}
    (hv : (complexifyMatrix (compressedOperator A M M_L)) *ᵥ v = lam • v) :
    (complexifyMatrix A) *ᵥ ((complexifyMatrix M) *ᵥ v) =
      lam • ((complexifyMatrix M) *ᵥ v) ↔
      boundaryDerivativeResidual A C M v = 0 := by
  have hCM := mul_eq_zero_of_range_eq_ker hM_range
  refine ⟨fun h ↦ (boundaryDerivativeResidual_eq_zero_of_isEigenpair hCM h).1, fun hres ↦ ?_⟩
  let w : Fin n → ℂ :=
    (complexifyMatrix A) *ᵥ ((complexifyMatrix M) *ᵥ v) - lam • ((complexifyMatrix M) *ᵥ v)
  have hMLw : (complexifyMatrix M_L) *ᵥ w = 0 := by
    have hv' : (complexifyMatrix M_L) *ᵥ ((complexifyMatrix A) *ᵥ ((complexifyMatrix M) *ᵥ v)) =
        lam • v := by
      rw [compressedOperator_def, complexifyMatrix_mul, complexifyMatrix_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv; exact hv
    have hMLM : (complexifyMatrix M_L) *ᵥ (lam • ((complexifyMatrix M) *ᵥ v)) = lam • v := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← complexifyMatrix_mul, hML,
        complexifyMatrix_one, Matrix.one_mulVec]
    dsimp [w]; rw [Matrix.mulVec_sub, hv', hMLM, sub_self]
  have hCw : (complexifyMatrix C) *ᵥ w = 0 := by
    have h1 :
        (complexifyMatrix C) *ᵥ ((complexifyMatrix A) *ᵥ ((complexifyMatrix M) *ᵥ v)) = 0 := by
      rw [boundaryDerivativeResidual_def, complexifyMatrix_mul, complexifyMatrix_mul,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hres; exact hres
    have h2 : (complexifyMatrix C) *ᵥ (lam • ((complexifyMatrix M) *ᵥ v)) = 0 := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← complexifyMatrix_mul, hCM,
        complexifyMatrix_zero, Matrix.zero_mulVec, smul_zero]
    dsimp [w]; rw [Matrix.mulVec_sub, h1, h2, sub_self]
  obtain ⟨hCuRe, hCuIm⟩ := (complexifyMatrix_mulVec_eq_zero_iff C w).mp hCw
  obtain ⟨hMLuRe, hMLuIm⟩ := (complexifyMatrix_mulVec_eq_zero_iff M_L w).mp hMLw
  rcases (hM_range ▸ hCuRe : (fun i ↦ (w i).re) ∈ LinearMap.range M.mulVecLin) with ⟨a, ha⟩
  rcases (hM_range ▸ hCuIm : (fun i ↦ (w i).im) ∈ LinearMap.range M.mulVecLin) with ⟨b, hb⟩
  change M *ᵥ a = fun i ↦ (w i).re at ha
  change M *ᵥ b = fun i ↦ (w i).im at hb
  have ha0 : a = 0 := by rw [← Matrix.one_mulVec a, ← hML, ← Matrix.mulVec_mulVec, ha, hMLuRe]
  have hb0 : b = 0 := by rw [← Matrix.one_mulVec b, ← hML, ← Matrix.mulVec_mulVec, hb, hMLuIm]
  have hw0 : w = 0 := by
    ext i; apply Complex.ext
    · exact congrFun (ha ▸ ha0 ▸ Matrix.mulVec_zero M) i
    · exact congrFun (hb ▸ hb0 ▸ Matrix.mulVec_zero M) i
  exact sub_eq_zero.mp hw0

end BoundaryDerivativeTest

/-! ### Real 2-planes, principal angles, and Grassmann distance angle criterion -/

section GrassmannAngleCriterion

/-- The real subspace of `ℝ^N` spanned by the real and imaginary parts of `u ∈ ℂ^N`. -/
@[expose] def complexVecRealSpan {N : ℕ} (u : Fin N → ℂ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ {WithLp.toLp 2 (fun i ↦ (u i).re), WithLp.toLp 2 (fun i ↦ (u i).im)}

/-- Definitional unfolding of `complexVecRealSpan`. -/
theorem complexVecRealSpan_def {N : ℕ} (u : Fin N → ℂ) :
    complexVecRealSpan u =
      Submodule.span ℝ {WithLp.toLp 2 (fun i ↦ (u i).re), WithLp.toLp 2 (fun i ↦ (u i).im)} := rfl

/-- The real subspace of `ℝ^N` spanned by the real and imaginary parts of a finite family of
vectors in `ℂ^N`. -/
@[expose] def complexFamilyRealSpan {α N : ℕ} (us : Fin α → Fin N → ℂ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ
    (Set.range (fun k : Fin α ↦ WithLp.toLp 2 (fun i ↦ (us k i).re)) ∪
     Set.range (fun k : Fin α ↦ WithLp.toLp 2 (fun i ↦ (us k i).im)))

/-- Definitional unfolding of `complexFamilyRealSpan`. -/
theorem complexFamilyRealSpan_def {α N : ℕ} (us : Fin α → Fin N → ℂ) :
    complexFamilyRealSpan us =
      Submodule.span ℝ
        (Set.range (fun k : Fin α ↦ WithLp.toLp 2 (fun i ↦ (us k i).re)) ∪
         Set.range (fun k : Fin α ↦ WithLp.toLp 2 (fun i ↦ (us k i).im))) := rfl

private lemma complexVecRealSpan_smul_le {N : ℕ} (c : ℂ) (w : Fin N → ℂ) :
    complexVecRealSpan (c • w) ≤ complexVecRealSpan w := by
  rw [complexVecRealSpan_def, Submodule.span_le]
  let xRe : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ (w i).re)
  let xIm : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ (w i).im)
  have hxRe : xRe ∈ complexVecRealSpan w := Submodule.subset_span (by simp [xRe])
  have hxIm : xIm ∈ complexVecRealSpan w := Submodule.subset_span (by simp [xIm])
  rintro x (rfl | hmem)
  · have heq : WithLp.toLp 2 (fun i ↦ ((c • w) i).re) = c.re • xRe - c.im • xIm := by
      ext i; simp [xRe, xIm, Complex.mul_re]
    rw [heq]; exact Submodule.sub_mem _ (Submodule.smul_mem _ c.re hxRe)
      (Submodule.smul_mem _ c.im hxIm)
  · rw [Set.mem_singleton_iff] at hmem; subst hmem
    have heq : WithLp.toLp 2 (fun i ↦ ((c • w) i).im) = c.im • xRe + c.re • xIm := by
      ext i; simp [xRe, xIm, Complex.mul_im]; ring
    rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ c.im hxRe)
      (Submodule.smul_mem _ c.re hxIm)

/-- If `(complexifyMatrix A) *ᵥ w = lam • w` for a real matrix `A`, then the real span of the
real and imaginary parts of `A w` is contained in that of `w`, with equality whenever
`lam ≠ 0`. -/
theorem complexVecRealSpan_mulVec_le_of_isEigenpair {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) {w : Fin N → ℂ} {lam : ℂ}
    (heig : (complexifyMatrix A) *ᵥ w = lam • w) :
    complexVecRealSpan ((complexifyMatrix A) *ᵥ w) ≤ complexVecRealSpan w ∧
      (lam ≠ 0 → complexVecRealSpan ((complexifyMatrix A) *ᵥ w) = complexVecRealSpan w) := by
  have hle : complexVecRealSpan ((complexifyMatrix A) *ᵥ w) ≤ complexVecRealSpan w := by
    rw [heig]; exact complexVecRealSpan_smul_le lam w
  refine ⟨hle, fun hlam ↦ le_antisymm hle ?_⟩
  have hinv : w = lam⁻¹ • ((complexifyMatrix A) *ᵥ w) := by rw [heig, inv_smul_smul₀ hlam]
  conv_lhs => rw [hinv]
  exact complexVecRealSpan_smul_le lam⁻¹ ((complexifyMatrix A) *ᵥ w)

section PrincipalAnglesAndGrassmann

variable {N : ℕ}

/-- The Grassmann distance `((U₁.principalAngles U₂).sum fun _ θ ↦ θ ^ 2) ^ (1 / 2)` between two
subspaces `U₁` and `U₂` of `EuclideanSpace ℝ (Fin N)`, built directly on
`Submodule.principalAngles`. -/
@[expose] noncomputable def grassmannDistance (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    ℝ :=
  Real.sqrt ((U₁.principalAngles U₂).sum fun _ θ ↦ θ ^ 2)

/-- Definitional unfolding of `grassmannDistance`. -/
theorem grassmannDistance_def (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    grassmannDistance U₁ U₂ = Real.sqrt ((U₁.principalAngles U₂).sum fun _ θ ↦ θ ^ 2) :=
  rfl

/-- When `Module.finrank ℝ U₁ ≤ d`, the Grassmann distance is the square root of the sum of the
first `d` squared principal angles. -/
theorem grassmannDistance_eq_sqrt_sum_range (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {d : ℕ} (hd : Module.finrank ℝ U₁ ≤ d) :
    grassmannDistance U₁ U₂ =
      Real.sqrt (∑ k ∈ Finset.range d, (U₁.principalAngles U₂ k) ^ 2) := by
  dsimp [grassmannDistance]; congr 1
  refine Finsupp.sum_of_support_subset _ (fun k hk ↦ Finset.mem_range.mpr ?_) _ fun _ _ ↦ by simp
  by_contra hlt
  exact Finsupp.mem_support_iff.mp hk
    (U₁.principalAngles_of_finrank_le U₂ (hd.trans (not_lt.mp hlt)))

/-- Nonnegativity of `grassmannDistance`. -/
theorem grassmannDistance_nonneg (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    0 ≤ grassmannDistance U₁ U₂ := Real.sqrt_nonneg _

/-- Upper bound `grassmannDistance U₁ U₂ ≤ (π / 2) * √d` whenever `Module.finrank ℝ U₁ ≤ d`. -/
theorem grassmannDistance_le_pi_div_two_mul_sqrt (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    {d : ℕ} (hd : Module.finrank ℝ U₁ ≤ d) :
    grassmannDistance U₁ U₂ ≤ Real.pi / 2 * Real.sqrt d := by
  rw [grassmannDistance_eq_sqrt_sum_range U₁ U₂ hd]
  have hsum : ∑ k ∈ Finset.range d, (U₁.principalAngles U₂ k) ^ 2 ≤ (Real.pi / 2) ^ 2 * d := by
    calc ∑ k ∈ Finset.range d, (U₁.principalAngles U₂ k) ^ 2
        ≤ ∑ _k ∈ Finset.range d, (Real.pi / 2) ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (U₁.principalAngles_nonneg U₂ k)
            (U₁.principalAngles_le_pi_div_two U₂ k) 2
      _ = (Real.pi / 2) ^ 2 * d := by simp [mul_comm]
  calc Real.sqrt (∑ k ∈ Finset.range d, (U₁.principalAngles U₂ k) ^ 2)
      ≤ Real.sqrt ((Real.pi / 2) ^ 2 * d) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt ((Real.pi / 2) ^ 2) * Real.sqrt d := Real.sqrt_mul (sq_nonneg _) _
    _ = Real.pi / 2 * Real.sqrt d := by rw [Real.sqrt_sq (by positivity)]

/-- For subspaces of dimension at most `2` (such as real spans of single complex vectors), the
Grassmann distance is bounded above by `(π / 2) * √2`. -/
theorem grassmannDistance_le_pi_div_two_mul_sqrt_two
    (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hd : Module.finrank ℝ U₁ ≤ 2) :
    grassmannDistance U₁ U₂ ≤ Real.pi / 2 * Real.sqrt 2 := by
  simpa using grassmannDistance_le_pi_div_two_mul_sqrt U₁ U₂ hd

/-- Symmetry of the Grassmann distance for subspaces of equal dimension:
`d_G(U₁, U₂) = d_G(U₂, U₁)`. -/
theorem grassmannDistance_symm (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (h : Module.finrank ℝ U₁ = Module.finrank ℝ U₂) :
    grassmannDistance U₁ U₂ = grassmannDistance U₂ U₁ := by
  dsimp [grassmannDistance]; rw [U₁.principalAngles_comm U₂ h]

/-- Self-distance vanishes: `d_G(U₁, U₁) = 0`. -/
@[simp]
theorem grassmannDistance_self (U₁ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    grassmannDistance U₁ U₁ = 0 := by
  simp [grassmannDistance]

/-- Two subspaces of `EuclideanSpace ℝ (Fin N)` have Grassmann distance `0` if and only if
`U₁ ≤ U₂`. -/
theorem grassmannDistance_eq_zero_iff_le (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    grassmannDistance U₁ U₂ = 0 ↔ U₁ ≤ U₂ := by
  have hnonneg : 0 ≤ (U₁.principalAngles U₂).sum fun _ θ ↦ θ ^ 2 :=
    Finsupp.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [grassmannDistance_def, Real.sqrt_eq_zero hnonneg]
  change (∑ k ∈ (U₁.principalAngles U₂).support, (U₁.principalAngles U₂ k) ^ 2) = 0 ↔ U₁ ≤ U₂
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ (U₁.principalAngles_eq_zero_iff U₂).mp ?_, fun hle k _ ↦ ?_⟩
  · ext k
    by_cases hk : k ∈ (U₁.principalAngles U₂).support
    · exact sq_eq_zero_iff.mp (h k hk)
    · exact Finsupp.notMem_support_iff.mp hk
  · rw [(U₁.principalAngles_eq_zero_iff U₂).mpr hle]; simp

/-- Two subspaces of equal dimension in `EuclideanSpace ℝ (Fin N)` have Grassmann distance `0` if
and only if they are equal. -/
theorem grassmannDistance_eq_zero_iff (U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (h : Module.finrank ℝ U₁ = Module.finrank ℝ U₂) :
    grassmannDistance U₁ U₂ = 0 ↔ U₁ = U₂ := by
  rw [grassmannDistance_eq_zero_iff_le]
  exact ⟨fun hle ↦ Submodule.eq_of_le_of_finrank_eq hle h, fun heq ↦ heq ▸ le_rfl⟩

/-- Orthonormal-basis overlap representation: for any finite orthonormal families spanning `U₁` and
`U₂`, the principal cosines `U₁.principalCosines U₂` equal `TauCeti.cosPrincipalAngles hu hv`,
the singular values of their overlap operator. -/
theorem principalCosines_eq_cosPrincipalAngles_of_orthonormal {d : ℕ}
    {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    {u v : Fin d → EuclideanSpace ℝ (Fin N)} (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hU₁ : Submodule.span ℝ (Set.range u) = U₁)
    (hU₂ : Submodule.span ℝ (Set.range v) = U₂) :
    U₁.principalCosines U₂ = TauCeti.cosPrincipalAngles hu hv :=
  hu.principalCosines_eq_cosPrincipalAngles hv hU₁ hU₂

end PrincipalAnglesAndGrassmann

/-- The Grassmann distance angle criterion between the real subspaces spanned by `M *ᵥ v` and
`A * M *ᵥ v`. -/
@[expose] noncomputable def angleCriterion {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r) ℝ) (v : Fin r → ℂ) : ℝ :=
  grassmannDistance
    (complexVecRealSpan ((complexifyMatrix M) *ᵥ v))
    (complexVecRealSpan ((complexifyMatrix (A * M)) *ᵥ v))

/-- Definitional unfolding of `angleCriterion`. -/
theorem angleCriterion_def {n r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin r) ℝ) (v : Fin r → ℂ) :
    angleCriterion A M v =
      grassmannDistance
        (complexVecRealSpan ((complexifyMatrix M) *ᵥ v))
        (complexVecRealSpan ((complexifyMatrix (A * M)) *ᵥ v)) :=
  rfl

/-- If `M *ᵥ v` is an eigenvector of `A` with nonzero eigenvalue `lam`, then its Grassmann
distance angle criterion vanishes. -/
theorem angleCriterion_eq_zero_of_isEigenpair {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin n) (Fin r) ℝ} {v : Fin r → ℂ} {lam : ℂ}
    (heig : (complexifyMatrix A) *ᵥ ((complexifyMatrix M) *ᵥ v) =
      lam • ((complexifyMatrix M) *ᵥ v))
    (hlam : lam ≠ 0) :
    angleCriterion A M v = 0 := by
  have hspan_eq : complexVecRealSpan ((complexifyMatrix (A * M)) *ᵥ v) =
      complexVecRealSpan ((complexifyMatrix M) *ᵥ v) := by
    rw [complexifyMatrix_mul, ← Matrix.mulVec_mulVec]
    exact (complexVecRealSpan_mulVec_le_of_isEigenpair A heig).2 hlam
  rw [angleCriterion_def, hspan_eq, grassmannDistance_self]

/-- Zero-eigenvalue diagnostic: the Euclidean `PiLp 2` norm of `(complexifyMatrix A) *ᵥ w`
vanishes if and only if `(complexifyMatrix A) *ᵥ w = 0`. -/
theorem norm_mulVec_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    ‖WithLp.toLp 2 ((complexifyMatrix A) *ᵥ w)‖ = 0 ↔ (complexifyMatrix A) *ᵥ w = 0 := by
  rw [norm_eq_zero, WithLp.toLp_eq_zero]

/-- For a nonzero lifted mode `M *ᵥ v` satisfying `A (M v) = lam (M v)`, `lam = 0` holds if and
only if the Euclidean `PiLp 2` norm `‖A M v‖₂` vanishes. -/
theorem isZeroEigenpair_iff_norm_mulVec_eq_zero {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {M : Matrix (Fin n) (Fin r) ℝ} {v : Fin r → ℂ} {lam : ℂ}
    (hw : (complexifyMatrix M) *ᵥ v ≠ 0)
    (heig : (complexifyMatrix A) *ᵥ ((complexifyMatrix M) *ᵥ v) =
      lam • ((complexifyMatrix M) *ᵥ v)) :
    lam = 0 ↔ ‖WithLp.toLp 2 ((complexifyMatrix (A * M)) *ᵥ v)‖ = 0 := by
  rw [complexifyMatrix_mul, ← Matrix.mulVec_mulVec, norm_mulVec_eq_zero_iff, heig, smul_eq_zero]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right hw⟩

end GrassmannAngleCriterion

end Papers.arxiv_2306_15802
