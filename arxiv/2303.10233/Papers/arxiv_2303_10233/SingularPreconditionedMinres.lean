module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Pestana, David J. Silvester, "Fast
   solution of incompressible flow problems with two-level pressure approximation",
   arXiv:2303.10233, https://arxiv.org/abs/2303.10233, DOI:
   https://doi.org/10.1007/s00211-024-01420-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Filter.Extr

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singular Preconditioned MINRES and Augmented Preconditioner Solves

This module formalizes the preconditioned MINRES algorithm and the analysis of singular positive
semidefinite preconditioners with a one-dimensional common nullspace from Pestana and Silvester
(`arXiv:2303.10233`, Algorithm 3 and Section 2.2):

1. Consistency and canonical orthogonal solutions of `P *ᵥ z = r` when `P` is positive semidefinite
   with `ker P = span {w}`, together with invariance and positivity of the preconditioner energy
   inner product `z ⬝ᵥ r`.
2. Step-by-step formalization of Algorithm 3 (`MinresIterate`, `minresInit`, `minresStep`,
   `minresIter`) with arbitrary nullspace perturbations `ζ : ℕ → ℝ` at every preconditioner solve,
   inductive consistency of all preconditioner solves `P *ᵥ z^{(j)} = v^{(j)}`, exact invariance
   of all Lanczos vectors `v^{(j)}` and scalars `γ_j, δ_j, α_0, α_1, α_2, α_3, c_j, s_j, η_j`,
   nullspace-only perturbation of `w^{(j)}` and `x^{(j)}`, and exact residual invariance.
3. Equivalence of `P *ᵥ z = r` with unconstrained minimization of the quadratic form
   `1 / 2 * z ⬝ᵥ (P *ᵥ z) - z ⬝ᵥ r`, equivalence of the orthogonal solution with constrained
   minimization subject to `w ⬝ᵥ z = 0`, nonsingularity and characterization of the augmented
   Lagrange-multiplier system, and block decoupling showing that only the singular block needs to
   be augmented.

All proofs use standard Lean axioms only.

## Main declarations

- `mem_range_mulVecLin_iff_orth`, `existsUnique_orth_precond_sol`, `orthPrecondSol`,
  `precond_sol_eq_orth_add_smul`, `dotProduct_precond_sol_eq_orth`
- `MinresIterate`, `minresInit`, `minresStep`, `minresIter`, `minresZNorm`, `minresDelta`,
  `minresAlpha0`, `minresAlpha1`, `minresAlpha2`, `minresAlpha3`, `minresX`
- `consistent_rhs_orth`, `minres_orth_and_consistent`, `minres_invariance_scalars_and_lanczos`,
  `minres_invariance_alphas`, `minres_residual_invariant`
- `precondQuadForm`, `isMinOn_precondQuadForm_univ_iff`, `isMinOn_precondQuadForm_orth_iff`,
  `existsUnique_isMinOn_precondQuadForm_orth`
- `augmentedPrecondMatrix`, `isUnit_augmentedPrecondMatrix`, `augmentedPrecondMatrix_mulVec_iff`,
  `augmentedPrecondMatrix_mulVec_iff_isMinOn`, `augmentedPrecondMatrix_block_decouple`

## Source correspondence

Corresponds to `two_level_pressure.tex` (`arXiv:2303.10233`):
- Algorithm 3: `MinresIterate`, `minresInit`, `minresStep`, `minresIter`,
  `minresX`.
- Section 2.2: `mem_range_mulVecLin_iff_orth`,
  `precond_sol_eq_orth_add_smul`, `consistent_rhs_orth`, `minres_orth_and_consistent`,
  `minres_invariance_scalars_and_lanczos`, `minres_residual_invariant`,
  `isMinOn_precondQuadForm_orth_iff`, `isUnit_augmentedPrecondMatrix`,
  `augmentedPrecondMatrix_mulVec_iff`, `augmentedPrecondMatrix_block_decouple`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2303_10233

public section

open scoped Matrix

/-! ### Part 1: Singular positive semidefinite preconditioner solves -/

section SingularPreconditioner

variable {n : Type*} [Fintype n]

private lemma mulVec_eq_zero_of_ker_eq_span {P : Matrix n n ℝ} {w : n → ℝ}
    (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w}) :
    P *ᵥ w = 0 := by
  have hw_mem : w ∈ LinearMap.ker P.mulVecLin := by
    rw [hkerP]
    exact Submodule.subset_span (Set.mem_singleton w)
  simpa [LinearMap.mem_ker] using hw_mem

private lemma dotProduct_self_ne_zero {w : n → ℝ} (hw : w ≠ 0) :
    w ⬝ᵥ w ≠ 0 :=
  mt dotProduct_self_eq_zero.mp hw

private lemma dotProduct_self_nonneg (v : n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_mulVec_of_isSymm_of_mulVec_zero {M : Matrix n n ℝ} {w x : n → ℝ}
    (hM : M.IsSymm) (hMw : M *ᵥ w = 0) :
    w ⬝ᵥ (M *ᵥ x) = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, hMw, zero_dotProduct]

private lemma mulVec_dotProduct_of_isSymm_of_mulVec_zero {M : Matrix n n ℝ} {w x : n → ℝ}
    (hM : M.IsSymm) (hMw : M *ᵥ w = 0) :
    (M *ᵥ x) ⬝ᵥ w = 0 := by
  rw [dotProduct_comm, dotProduct_mulVec_of_isSymm_of_mulVec_zero hM hMw]

/-- For a positive semidefinite matrix `P` whose kernel is spanned by a nonzero vector `w`, a
right-hand side `r` lies in the range of `P` if and only if `w ⬝ᵥ r = 0`. -/
theorem mem_range_mulVecLin_iff_orth {P : Matrix n n ℝ} {w r : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) :
    r ∈ LinearMap.range P.mulVecLin ↔ w ⬝ᵥ r = 0 := by
  let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ w ⬝ᵥ x
      map_add' := dotProduct_add w
      map_smul' := fun c x ↦ by simp [dotProduct_smul] }
  have hPw : P *ᵥ w = 0 := mulVec_eq_zero_of_ker_eq_span hkerP
  have hle : LinearMap.range P.mulVecLin ≤ LinearMap.ker φ := by
    rintro _ ⟨z, rfl⟩
    change w ⬝ᵥ (P *ᵥ z) = 0
    exact dotProduct_mulVec_of_isSymm_of_mulVec_zero hP.isHermitian.isSymm hPw
  have hφ_surj : Function.Surjective φ := by
    intro a
    refine ⟨(a / (w ⬝ᵥ w)) • w, ?_⟩
    change w ⬝ᵥ ((a / (w ⬝ᵥ w)) • w) = a
    rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (dotProduct_self_ne_zero hw)]
  have hrange_φ : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
  have hfin_φ : Module.finrank ℝ (LinearMap.range φ) = 1 := by
    rw [hrange_φ, finrank_top, Module.finrank_self]
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrn_P := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
  have hker_dim : Module.finrank ℝ (LinearMap.ker P.mulVecLin) = 1 := by
    rw [hkerP, finrank_span_singleton hw]
  have hfin_eq :
      Module.finrank ℝ (LinearMap.range P.mulVecLin) = Module.finrank ℝ (LinearMap.ker φ) := by
    omega
  have hsub_eq : LinearMap.range P.mulVecLin = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  rw [hsub_eq]
  rfl

/-- Under `P` positive semidefinite with `ker P = span {w}` (`w ≠ 0`), any right-hand side `r`
orthogonal to `w` admits a unique solution `z` of `P *ᵥ z = r` that is orthogonal to `w`. -/
theorem existsUnique_orth_precond_sol {P : Matrix n n ℝ} {w r : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hr : w ⬝ᵥ r = 0) :
    ∃! z : n → ℝ, P *ᵥ z = r ∧ w ⬝ᵥ z = 0 := by
  have hPw : P *ᵥ w = 0 := mulVec_eq_zero_of_ker_eq_span hkerP
  have hww : w ⬝ᵥ w ≠ 0 := dotProduct_self_ne_zero hw
  obtain ⟨z₀, hz₀⟩ := (mem_range_mulVecLin_iff_orth hP hkerP hw).mpr hr
  change P *ᵥ z₀ = r at hz₀
  refine ⟨z₀ - ((w ⬝ᵥ z₀) / (w ⬝ᵥ w)) • w, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hPw, smul_zero, sub_zero, hz₀]
  · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hww, sub_self]
  · rintro z' ⟨hz'P, hz'w⟩
    have hdiff_ker :
        z' - (z₀ - ((w ⬝ᵥ z₀) / (w ⬝ᵥ w)) • w) ∈ LinearMap.ker P.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hz'P, Matrix.mulVec_sub,
        Matrix.mulVec_smul, hPw, smul_zero, sub_zero, hz₀, sub_self]
    rw [hkerP, Submodule.mem_span_singleton] at hdiff_ker
    obtain ⟨c, hc⟩ := hdiff_ker
    have hcw : c * (w ⬝ᵥ w) = 0 := by
      have hdot : w ⬝ᵥ (c • w) = w ⬝ᵥ (z' - (z₀ - ((w ⬝ᵥ z₀) / (w ⬝ᵥ w)) • w)) := by
        rw [hc]
      rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, hz'w, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, div_mul_cancel₀ _ hww, sub_self, sub_self] at hdot
      exact hdot
    have hc0 : c = 0 := (mul_eq_zero.mp hcw).resolve_right hww
    rw [hc0, zero_smul] at hc
    exact sub_eq_zero.mp hc.symm

/-- Canonical solution of `P *ᵥ z = r` orthogonal to `w`, defaulting to `0` when no such solution
exists. -/
noncomputable def orthPrecondSol (P : Matrix n n ℝ) (w r : n → ℝ) : n → ℝ :=
  @dite _ (∃ z : n → ℝ, P *ᵥ z = r ∧ w ⬝ᵥ z = 0) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Definitional unfolding of `orthPrecondSol`. -/
theorem orthPrecondSol_def (P : Matrix n n ℝ) (w r : n → ℝ) :
    orthPrecondSol P w r =
      @dite _ (∃ z : n → ℝ, P *ᵥ z = r ∧ w ⬝ᵥ z = 0) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by
  rfl

/-- If no solution of `P *ᵥ z = r` orthogonal to `w` exists, `orthPrecondSol P w r` defaults
to `0`. -/
theorem orthPrecondSol_of_not_exists {P : Matrix n n ℝ} {w r : n → ℝ}
    (h : ¬ ∃ z : n → ℝ, P *ᵥ z = r ∧ w ⬝ᵥ z = 0) :
    orthPrecondSol P w r = 0 := by
  rw [orthPrecondSol_def, dite_eq_right_of_eq_false (eq_false h)]

/-- For `w ⬝ᵥ r = 0`, `orthPrecondSol P w r` solves `P *ᵥ z = r` and is orthogonal to `w`. -/
theorem orthPrecondSol_spec {P : Matrix n n ℝ} {w r : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hr : w ⬝ᵥ r = 0) :
    P *ᵥ orthPrecondSol P w r = r ∧ w ⬝ᵥ orthPrecondSol P w r = 0 := by
  have hex : ∃ z : n → ℝ, P *ᵥ z = r ∧ w ⬝ᵥ z = 0 :=
    (existsUnique_orth_precond_sol hP hkerP hw hr).exists
  rw [orthPrecondSol_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- `orthPrecondSol P w r` satisfies `P *ᵥ orthPrecondSol P w r = r` when `w ⬝ᵥ r = 0`. -/
theorem orthPrecondSol_mulVec {P : Matrix n n ℝ} {w r : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hr : w ⬝ᵥ r = 0) :
    P *ᵥ orthPrecondSol P w r = r :=
  (orthPrecondSol_spec hP hkerP hw hr).1

/-- `orthPrecondSol P w r` is orthogonal to `w` when `w ⬝ᵥ r = 0`. -/
theorem dotProduct_orthPrecondSol {P : Matrix n n ℝ} {w r : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hr : w ⬝ᵥ r = 0) :
    w ⬝ᵥ orthPrecondSol P w r = 0 :=
  (orthPrecondSol_spec hP hkerP hw hr).2

/-- Any solution of `P *ᵥ z = r` orthogonal to `w` equals `orthPrecondSol P w r`. -/
theorem orthPrecondSol_unique {P : Matrix n n ℝ} {w r z : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hzP : P *ᵥ z = r) (hzw : w ⬝ᵥ z = 0) :
    z = orthPrecondSol P w r := by
  have hr : w ⬝ᵥ r = 0 :=
    (mem_range_mulVecLin_iff_orth hP hkerP hw).mp ⟨z, hzP⟩
  exact (existsUnique_orth_precond_sol hP hkerP hw hr).unique
    ⟨hzP, hzw⟩ (orthPrecondSol_spec hP hkerP hw hr)

/-- The canonical orthogonal solution for the zero right-hand side is `0`. -/
theorem orthPrecondSol_zero {P : Matrix n n ℝ} {w : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) :
    orthPrecondSol P w 0 = 0 :=
  (orthPrecondSol_unique hP hkerP hw (Matrix.mulVec_zero P) (dotProduct_zero w)).symm

/-- Every solution `z` of a consistent singular preconditioner system `P *ᵥ z = r` decomposes
uniquely as `orthPrecondSol P w r + ζ • w`. -/
theorem precond_sol_eq_orth_add_smul {P : Matrix n n ℝ} {w r z : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hz : P *ᵥ z = r) :
    ∃! ζ : ℝ, z = orthPrecondSol P w r + ζ • w := by
  have hr : w ⬝ᵥ r = 0 :=
    (mem_range_mulVecLin_iff_orth hP hkerP hw).mp ⟨z, hz⟩
  have hdiff : z - orthPrecondSol P w r ∈ LinearMap.ker P.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hz,
      orthPrecondSol_mulVec hP hkerP hw hr, sub_self]
  rw [hkerP, Submodule.mem_span_singleton] at hdiff
  obtain ⟨ζ, hζ⟩ := hdiff
  refine ⟨ζ, (eq_add_of_sub_eq' hζ.symm), ?_⟩
  intro ζ' hζ'
  have hsub : (ζ' - ζ) • w = 0 := by
    rw [sub_smul]
    have h1 : orthPrecondSol P w r + ζ' • w = orthPrecondSol P w r + ζ • w := by
      rw [← hζ', ← eq_add_of_sub_eq' hζ.symm]
    exact sub_eq_zero.mpr (add_left_cancel h1)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw)

/-- For any solution `z` of `P *ᵥ z = r`, the preconditioner inner product `z ⬝ᵥ r` is independent
of the nullspace component along `w`. -/
theorem dotProduct_precond_sol_eq_orth {P : Matrix n n ℝ} {w r z : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hz : P *ᵥ z = r) :
    z ⬝ᵥ r = orthPrecondSol P w r ⬝ᵥ r := by
  have hr : w ⬝ᵥ r = 0 :=
    (mem_range_mulVecLin_iff_orth hP hkerP hw).mp ⟨z, hz⟩
  obtain ⟨ζ, hζ, _⟩ := precond_sol_eq_orth_add_smul hP hkerP hw hz
  rw [hζ, add_dotProduct, smul_dotProduct, smul_eq_mul, hr, mul_zero, add_zero]

/-- For positive semidefinite `P`, any solution `z` of `P *ᵥ z = r` satisfies `0 ≤ z ⬝ᵥ r`. -/
theorem dotProduct_precond_sol_nonneg {P : Matrix n n ℝ} {r z : n → ℝ}
    (hP : P.PosSemidef) (hz : P *ᵥ z = r) :
    0 ≤ z ⬝ᵥ r := by
  rw [← hz]
  simpa using hP.dotProduct_mulVec_nonneg z

/-- For positive semidefinite `P` and `P *ᵥ z = r`, the inner product `z ⬝ᵥ r` vanishes if and
only if `r = 0`. -/
theorem dotProduct_precond_sol_eq_zero_iff {P : Matrix n n ℝ} {r z : n → ℝ}
    (hP : P.PosSemidef) (hz : P *ᵥ z = r) :
    z ⬝ᵥ r = 0 ↔ r = 0 := by
  rw [← hz]
  simpa using hP.dotProduct_mulVec_zero_iff (x := z)

end SingularPreconditioner

/-! ### Part 2: Algorithm 3 (preconditioned MINRES) and nullspace-perturbation invariance -/

section MinresAlgorithm

/-- Loop variables maintained across iterations of the preconditioned MINRES algorithm
(Algorithm 3). At step index `k : ℕ` (representing the start of loop iteration `j = k + 1`),
`vPrev`, `vCurr` hold `v^{(j-1)}`, `v^{(j)}`; `zRawCurr` holds the unnormalized preconditioner
solution `z^{(j)}`; `wPrev`, `wCurr` hold `w^{(j-1)}`, `w^{(j)}`; `xPrev` holds `x^{(j-1)}`;
and `γPrev, γCurr, cPrev, cCurr, sPrev, sCurr, ηCurr` hold the corresponding scalars. -/
structure MinresIterate (n : Type*) where
  /-- Previous Lanczos residual vector `v^{(j-1)}`. -/
  vPrev : n → ℝ
  /-- Current Lanczos residual vector `v^{(j)}`. -/
  vCurr : n → ℝ
  /-- Current unnormalized preconditioner solution `z^{(j)}` of `P *ᵥ z^{(j)} = v^{(j)}`. -/
  zRawCurr : n → ℝ
  /-- Previous search direction `w^{(j-1)}`. -/
  wPrev : n → ℝ
  /-- Current search direction `w^{(j)}`. -/
  wCurr : n → ℝ
  /-- Previous solution iterate `x^{(j-1)}`. -/
  xPrev : n → ℝ
  /-- Previous normalization scalar `γ_{j-1}`. -/
  γPrev : ℝ
  /-- Current normalization scalar `γ_j`. -/
  γCurr : ℝ
  /-- Previous Givens cosine `c_{j-1}`. -/
  cPrev : ℝ
  /-- Current Givens cosine `c_j`. -/
  cCurr : ℝ
  /-- Previous Givens sine `s_{j-1}`. -/
  sPrev : ℝ
  /-- Current Givens sine `s_j`. -/
  sCurr : ℝ
  /-- Current residual-norm scalar `η_j`. -/
  ηCurr : ℝ

variable {n : Type*} [Fintype n]

/-- Initialization of Algorithm 3 before loop iteration `j = 1`, where the initial preconditioner
solve `P *ᵥ z^{(1)} = v^{(1)}` includes nullspace perturbation `ζ 1 • w`. -/
noncomputable def minresInit (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    MinresIterate n :=
  let v₁ := b - A *ᵥ x₀
  let z₁ := orthPrecondSol P w v₁ + ζ 1 • w
  let γ₁ := Real.sqrt (z₁ ⬝ᵥ v₁)
  { vPrev := 0
    vCurr := v₁
    zRawCurr := z₁
    wPrev := 0
    wCurr := 0
    xPrev := x₀
    γPrev := 0
    γCurr := γ₁
    cPrev := 1
    cCurr := 1
    sPrev := 0
    sCurr := 0
    ηCurr := γ₁ }

/-- Definitional unfolding of `minresInit`. -/
theorem minresInit_def (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    minresInit A P w b x₀ ζ =
      let v₁ := b - A *ᵥ x₀
      let z₁ := orthPrecondSol P w v₁ + ζ 1 • w
      let γ₁ := Real.sqrt (z₁ ⬝ᵥ v₁)
      { vPrev := 0, vCurr := v₁, zRawCurr := z₁, wPrev := 0, wCurr := 0, xPrev := x₀,
        γPrev := 0, γCurr := γ₁, cPrev := 1, cCurr := 1, sPrev := 0, sCurr := 0, ηCurr := γ₁ } := by
  rfl

/-- The initial previous Lanczos vector `v^{(0)}` is `0`. -/
@[simp]
theorem minresInit_vPrev (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).vPrev = 0 := by
  rfl

/-- The initial Lanczos vector `v^{(1)}` is `b - A *ᵥ x₀`. -/
@[simp]
theorem minresInit_vCurr (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).vCurr = b - A *ᵥ x₀ := by
  rfl

/-- The initial unnormalized preconditioner solution `z^{(1)}`. -/
@[simp]
theorem minresInit_zRawCurr (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).zRawCurr = orthPrecondSol P w (b - A *ᵥ x₀) + ζ 1 • w := by
  rfl

/-- The initial previous search direction `w^{(0)}` is `0`. -/
@[simp]
theorem minresInit_wPrev (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).wPrev = 0 := by
  rfl

/-- The initial current search direction `w^{(1)}` is `0`. -/
@[simp]
theorem minresInit_wCurr (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).wCurr = 0 := by
  rfl

/-- The initial solution iterate `x^{(0)}` is `x₀`. -/
@[simp]
theorem minresInit_xPrev (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).xPrev = x₀ := by
  rfl

/-- The initial previous normalization scalar `γ_0` is `0`. -/
@[simp]
theorem minresInit_γPrev (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).γPrev = 0 := by
  rfl

/-- The initial normalization scalar `γ_1 = √(z^{(1)} ⬝ᵥ v^{(1)})`. -/
@[simp]
theorem minresInit_γCurr (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).γCurr =
      Real.sqrt ((orthPrecondSol P w (b - A *ᵥ x₀) + ζ 1 • w) ⬝ᵥ (b - A *ᵥ x₀)) := by
  rfl

/-- The initial previous Givens cosine `c_0` is `1`. -/
@[simp]
theorem minresInit_cPrev (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).cPrev = 1 := by
  rfl

/-- The initial current Givens cosine `c_1` is `1`. -/
@[simp]
theorem minresInit_cCurr (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).cCurr = 1 := by
  rfl

/-- The initial previous Givens sine `s_0` is `0`. -/
@[simp]
theorem minresInit_sPrev (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).sPrev = 0 := by
  rfl

/-- The initial current Givens sine `s_1` is `0`. -/
@[simp]
theorem minresInit_sCurr (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).sCurr = 0 := by
  rfl

/-- The initial residual-norm scalar `η_1 = γ_1`. -/
@[simp]
theorem minresInit_ηCurr (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    (minresInit A P w b x₀ ζ).ηCurr =
      Real.sqrt ((orthPrecondSol P w (b - A *ᵥ x₀) + ζ 1 • w) ⬝ᵥ (b - A *ᵥ x₀)) := by
  rfl

/-- One iteration of Algorithm 3 advancing from loop index `j = k + 1` to `j + 1 = k + 2`,
where the preconditioner solve `P *ᵥ z^{(j+1)} = v^{(j+1)}` includes nullspace perturbation
`ζ (k + 2) • w`. -/
noncomputable def minresStep (A P : Matrix n n ℝ) (w : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ)
    (it : MinresIterate n) : MinresIterate n :=
  let zNorm := it.γCurr⁻¹ • it.zRawCurr
  let δ := (A *ᵥ zNorm) ⬝ᵥ zNorm
  let vNext := A *ᵥ zNorm - (δ / it.γCurr) • it.vCurr - (it.γCurr / it.γPrev) • it.vPrev
  let zRawNext := orthPrecondSol P w vNext + ζ (k + 2) • w
  let γNext := Real.sqrt (zRawNext ⬝ᵥ vNext)
  let α₀ := it.cCurr * δ - it.cPrev * it.sCurr * it.γCurr
  let α₁ := Real.sqrt (α₀ ^ 2 + γNext ^ 2)
  let α₂ := it.sCurr * δ + it.cPrev * it.cCurr * it.γCurr
  let α₃ := it.sPrev * it.γCurr
  let cNext := α₀ / α₁
  let sNext := γNext / α₁
  let wNext := α₁⁻¹ • (zNorm - α₃ • it.wPrev - α₂ • it.wCurr)
  let xCurr := it.xPrev + (cNext * it.ηCurr) • wNext
  let ηNext := -sNext * it.ηCurr
  { vPrev := it.vCurr
    vCurr := vNext
    zRawCurr := zRawNext
    wPrev := it.wCurr
    wCurr := wNext
    xPrev := xCurr
    γPrev := it.γCurr
    γCurr := γNext
    cPrev := it.cCurr
    cCurr := cNext
    sPrev := it.sCurr
    sCurr := sNext
    ηCurr := ηNext }

/-- Definitional unfolding of `minresStep`. -/
theorem minresStep_def (A P : Matrix n n ℝ) (w : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ)
    (it : MinresIterate n) :
    minresStep A P w ζ k it =
      let zNorm := it.γCurr⁻¹ • it.zRawCurr
      let δ := (A *ᵥ zNorm) ⬝ᵥ zNorm
      let vNext := A *ᵥ zNorm - (δ / it.γCurr) • it.vCurr - (it.γCurr / it.γPrev) • it.vPrev
      let zRawNext := orthPrecondSol P w vNext + ζ (k + 2) • w
      let γNext := Real.sqrt (zRawNext ⬝ᵥ vNext)
      let α₀ := it.cCurr * δ - it.cPrev * it.sCurr * it.γCurr
      let α₁ := Real.sqrt (α₀ ^ 2 + γNext ^ 2)
      let α₂ := it.sCurr * δ + it.cPrev * it.cCurr * it.γCurr
      let α₃ := it.sPrev * it.γCurr
      let cNext := α₀ / α₁
      let sNext := γNext / α₁
      let wNext := α₁⁻¹ • (zNorm - α₃ • it.wPrev - α₂ • it.wCurr)
      let xCurr := it.xPrev + (cNext * it.ηCurr) • wNext
      let ηNext := -sNext * it.ηCurr
      { vPrev := it.vCurr, vCurr := vNext, zRawCurr := zRawNext, wPrev := it.wCurr, wCurr := wNext,
        xPrev := xCurr, γPrev := it.γCurr, γCurr := γNext, cPrev := it.cCurr, cCurr := cNext,
        sPrev := it.sCurr, sCurr := sNext, ηCurr := ηNext } := by
  rfl

/-- Sequence of Algorithm 3 loop iterates with nullspace perturbations `ζ : ℕ → ℝ`. -/
noncomputable def minresIter (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    ℕ → MinresIterate n
  | 0 => minresInit A P w b x₀ ζ
  | k + 1 => minresStep A P w ζ k (minresIter A P w b x₀ ζ k)

/-- Base case of `minresIter` at `k = 0`. -/
@[simp]
theorem minresIter_zero (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    minresIter A P w b x₀ ζ 0 = minresInit A P w b x₀ ζ := by
  rfl

/-- Successor step of `minresIter` at `k + 1`. -/
@[simp]
theorem minresIter_succ (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    minresIter A P w b x₀ ζ (k + 1) =
      minresStep A P w ζ k (minresIter A P w b x₀ ζ k) := by
  rfl

/-- Normalized preconditioner vector `z^{(j)} / γ_j` computed at step `k` (`j = k + 1`). -/
noncomputable def minresZNorm (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    n → ℝ :=
  (minresIter A P w b x₀ ζ k).γCurr⁻¹ • (minresIter A P w b x₀ ζ k).zRawCurr

/-- Definitional unfolding of `minresZNorm`. -/
theorem minresZNorm_def (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    minresZNorm A P w b x₀ ζ k =
      (minresIter A P w b x₀ ζ k).γCurr⁻¹ • (minresIter A P w b x₀ ζ k).zRawCurr := by
  rfl

/-- Lanczos diagonal scalar `δ_j = ⟨A z^{(j)}, z^{(j)}⟩` at step `k` (`j = k + 1`). -/
noncomputable def minresDelta (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) : ℝ :=
  (A *ᵥ minresZNorm A P w b x₀ ζ k) ⬝ᵥ minresZNorm A P w b x₀ ζ k

/-- Definitional unfolding of `minresDelta`. -/
theorem minresDelta_def (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    minresDelta A P w b x₀ ζ k =
      (A *ᵥ minresZNorm A P w b x₀ ζ k) ⬝ᵥ minresZNorm A P w b x₀ ζ k := by
  rfl

/-- Givens auxiliary scalar `α₀ = c_j δ_j - c_{j-1} s_j γ_j` at step `k` (`j = k + 1`). -/
noncomputable def minresAlpha0 (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) : ℝ :=
  let it := minresIter A P w b x₀ ζ k
  it.cCurr * minresDelta A P w b x₀ ζ k - it.cPrev * it.sCurr * it.γCurr

/-- Definitional unfolding of `minresAlpha0`. -/
theorem minresAlpha0_def (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    minresAlpha0 A P w b x₀ ζ k =
      let it := minresIter A P w b x₀ ζ k
      it.cCurr * minresDelta A P w b x₀ ζ k - it.cPrev * it.sCurr * it.γCurr := by
  rfl

/-- Givens auxiliary scalar `α₁ = √(α₀² + γ_{j+1}²)` at step `k` (`j = k + 1`). -/
noncomputable def minresAlpha1 (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (minresAlpha0 A P w b x₀ ζ k ^ 2 + (minresIter A P w b x₀ ζ (k + 1)).γCurr ^ 2)

/-- Definitional unfolding of `minresAlpha1`. -/
theorem minresAlpha1_def (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    minresAlpha1 A P w b x₀ ζ k =
      Real.sqrt
        (minresAlpha0 A P w b x₀ ζ k ^ 2 + (minresIter A P w b x₀ ζ (k + 1)).γCurr ^ 2) := by
  rfl

/-- Givens auxiliary scalar `α₂ = s_j δ_j + c_{j-1} c_j γ_j` at step `k` (`j = k + 1`). -/
noncomputable def minresAlpha2 (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) : ℝ :=
  let it := minresIter A P w b x₀ ζ k
  it.sCurr * minresDelta A P w b x₀ ζ k + it.cPrev * it.cCurr * it.γCurr

/-- Definitional unfolding of `minresAlpha2`. -/
theorem minresAlpha2_def (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    minresAlpha2 A P w b x₀ ζ k =
      let it := minresIter A P w b x₀ ζ k
      it.sCurr * minresDelta A P w b x₀ ζ k + it.cPrev * it.cCurr * it.γCurr := by
  rfl

/-- Givens auxiliary scalar `α₃ = s_{j-1} γ_j` at step `k` (`j = k + 1`). -/
noncomputable def minresAlpha3 (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) : ℝ :=
  let it := minresIter A P w b x₀ ζ k
  it.sPrev * it.γCurr

/-- Definitional unfolding of `minresAlpha3`. -/
theorem minresAlpha3_def (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    minresAlpha3 A P w b x₀ ζ k =
      (minresIter A P w b x₀ ζ k).sPrev * (minresIter A P w b x₀ ζ k).γCurr := by
  rfl

/-- Solution iterate `x^{(k)}` after `k` steps of Algorithm 3 (`x^{(0)} = x₀`). -/
noncomputable def minresX (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) : n → ℝ :=
  (minresIter A P w b x₀ ζ k).xPrev

/-- Definitional unfolding of `minresX`. -/
theorem minresX_def (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) (k : ℕ) :
    minresX A P w b x₀ ζ k = (minresIter A P w b x₀ ζ k).xPrev := by
  rfl

/-- The zeroth MINRES solution iterate `x^{(0)}` is the initial guess `x₀`. -/
@[simp]
theorem minresX_zero (A P : Matrix n n ℝ) (w b x₀ : n → ℝ) (ζ : ℕ → ℝ) :
    minresX A P w b x₀ ζ 0 = x₀ := by
  rfl

/-- If `A` is symmetric, `A *ᵥ w = 0`, and `A *ᵥ x = b` is consistent, then both `b` and the
initial residual `b - A *ᵥ x₀` are orthogonal to `w`. -/
theorem consistent_rhs_orth {A : Matrix n n ℝ} {w b : n → ℝ} (x₀ : n → ℝ)
    (hA : A.IsSymm) (hAw : A *ᵥ w = 0) (hcons : ∃ x_sol, A *ᵥ x_sol = b) :
    w ⬝ᵥ b = 0 ∧ w ⬝ᵥ (b - A *ᵥ x₀) = 0 := by
  obtain ⟨x_sol, hx_sol⟩ := hcons
  have hwb : w ⬝ᵥ b = 0 := by
    rw [← hx_sol]
    exact dotProduct_mulVec_of_isSymm_of_mulVec_zero hA hAw
  refine ⟨hwb, ?_⟩
  rw [dotProduct_sub, hwb, dotProduct_mulVec_of_isSymm_of_mulVec_zero hA hAw, sub_self]

/-- By induction on the iteration count `k`, every Lanczos vector `v^{(j)}` in Algorithm 3 is
orthogonal to the common nullspace vector `w`, and every singular preconditioner solve
`P *ᵥ z^{(j)} = v^{(j)}` is consistent. -/
theorem minres_orth_and_consistent {A P : Matrix n n ℝ} {w b : n → ℝ} (x₀ : n → ℝ)
    (hA : A.IsSymm) (hAw : A *ᵥ w = 0) (hP : P.PosSemidef)
    (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w}) (hw : w ≠ 0)
    (hcons : ∃ x_sol, A *ᵥ x_sol = b) (ζ : ℕ → ℝ) (k : ℕ) :
    w ⬝ᵥ (minresIter A P w b x₀ ζ k).vPrev = 0 ∧
      w ⬝ᵥ (minresIter A P w b x₀ ζ k).vCurr = 0 ∧
      P *ᵥ (minresIter A P w b x₀ ζ k).zRawCurr = (minresIter A P w b x₀ ζ k).vCurr := by
  have hPw : P *ᵥ w = 0 := mulVec_eq_zero_of_ker_eq_span hkerP
  induction k with
  | zero =>
    have hv₁ : w ⬝ᵥ (b - A *ᵥ x₀) = 0 := (consistent_rhs_orth x₀ hA hAw hcons).2
    refine ⟨by simp, by simpa using hv₁, ?_⟩
    simp only [minresIter_zero, minresInit_zRawCurr, minresInit_vCurr]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hPw, smul_zero, add_zero,
      orthPrecondSol_mulVec hP hkerP hw hv₁]
  | succ k ih =>
    rcases ih with ⟨hvPrev, hvCurr, _⟩
    set it := minresIter A P w b x₀ ζ k
    set zNorm := it.γCurr⁻¹ • it.zRawCurr
    set δ := (A *ᵥ zNorm) ⬝ᵥ zNorm
    set vNext := A *ᵥ zNorm - (δ / it.γCurr) • it.vCurr - (it.γCurr / it.γPrev) • it.vPrev
    have hvNext : w ⬝ᵥ vNext = 0 := by
      simp only [vNext, dotProduct_sub, dotProduct_smul, smul_eq_mul, hvCurr, hvPrev,
        dotProduct_mulVec_of_isSymm_of_mulVec_zero hA hAw, mul_zero, sub_self]
    refine ⟨?_, ?_, ?_⟩
    · simpa [minresIter_succ, minresStep_def] using hvCurr
    · simpa [minresIter_succ, minresStep_def, zNorm, δ, vNext] using hvNext
    · simp only [minresIter_succ, minresStep_def]
      change P *ᵥ (orthPrecondSol P w vNext + ζ (k + 2) • w) = vNext
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hPw, smul_zero, add_zero,
        orthPrecondSol_mulVec hP hkerP hw hvNext]

private lemma minres_invariance_core {A P : Matrix n n ℝ} {w b : n → ℝ} (x₀ : n → ℝ)
    (hA : A.IsSymm) (hAw : A *ᵥ w = 0) (hP : P.PosSemidef)
    (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w}) (hw : w ≠ 0)
    (hcons : ∃ x_sol, A *ᵥ x_sol = b) (ζ : ℕ → ℝ) (k : ℕ) :
    let S := minresIter A P w b x₀ ζ k
    let S₀ := minresIter A P w b x₀ 0 k
    S.vPrev = S₀.vPrev ∧
      S.vCurr = S₀.vCurr ∧
      S.γPrev = S₀.γPrev ∧
      S.γCurr = S₀.γCurr ∧
      S.cPrev = S₀.cPrev ∧
      S.cCurr = S₀.cCurr ∧
      S.sPrev = S₀.sPrev ∧
      S.sCurr = S₀.sCurr ∧
      S.ηCurr = S₀.ηCurr ∧
      S.zRawCurr = S₀.zRawCurr + ζ (k + 1) • w ∧
      S.wPrev - S₀.wPrev ∈ Submodule.span ℝ {w} ∧
      S.wCurr - S₀.wCurr ∈ Submodule.span ℝ {w} ∧
      S.xPrev - S₀.xPrev ∈ Submodule.span ℝ {w} := by
  induction k with
  | zero =>
    have hv₁ : w ⬝ᵥ (b - A *ᵥ x₀) = 0 := (consistent_rhs_orth x₀ hA hAw hcons).2
    have hγ :
        Real.sqrt ((orthPrecondSol P w (b - A *ᵥ x₀) + ζ 1 • w) ⬝ᵥ (b - A *ᵥ x₀)) =
          Real.sqrt (orthPrecondSol P w (b - A *ᵥ x₀) ⬝ᵥ (b - A *ᵥ x₀)) := by
      congr 1
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hv₁, mul_zero, add_zero]
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [minresIter_zero, minresInit_γCurr] using hγ
    · simpa [minresIter_zero, minresInit_ηCurr] using hγ
    · simp [minresIter_zero, minresInit_zRawCurr]
    · simp
    · simp
    · simp
  | succ k ih =>
    rcases ih with ⟨hvP, hvC, hγP, hγC, hcP, hcC, hsP, hsC, hηC, hzRaw, hwP, hwC, hxP⟩
    set S := minresIter A P w b x₀ ζ k
    set S₀ := minresIter A P w b x₀ 0 k
    set zNorm := S.γCurr⁻¹ • S.zRawCurr
    set zNorm₀ := S₀.γCurr⁻¹ • S₀.zRawCurr
    set δ := (A *ᵥ zNorm) ⬝ᵥ zNorm
    set δ₀ := (A *ᵥ zNorm₀) ⬝ᵥ zNorm₀
    set vNext := A *ᵥ zNorm - (δ / S.γCurr) • S.vCurr - (S.γCurr / S.γPrev) • S.vPrev
    set vNext₀ := A *ᵥ zNorm₀ - (δ₀ / S₀.γCurr) • S₀.vCurr - (S₀.γCurr / S₀.γPrev) • S₀.vPrev
    have hzNorm_eq : zNorm = zNorm₀ + (S₀.γCurr⁻¹ * ζ (k + 1)) • w := by
      simp only [zNorm, zNorm₀, hγC, hzRaw, smul_add, smul_smul]
    have hAz : A *ᵥ zNorm = A *ᵥ zNorm₀ := by
      rw [hzNorm_eq, Matrix.mulVec_add, Matrix.mulVec_smul A (S₀.γCurr⁻¹ * ζ (k + 1)) w,
        hAw, smul_zero, add_zero]
    have hδ : δ = δ₀ := by
      change (A *ᵥ zNorm) ⬝ᵥ zNorm = (A *ᵥ zNorm₀) ⬝ᵥ zNorm₀
      rw [hAz, hzNorm_eq, dotProduct_add, dotProduct_smul (S₀.γCurr⁻¹ * ζ (k + 1)), smul_eq_mul,
        mulVec_dotProduct_of_isSymm_of_mulVec_zero hA hAw, mul_zero, add_zero]
    have hvNext_eq : vNext = vNext₀ := by
      simp only [vNext, vNext₀, hAz, hδ, hγC, hγP, hvC, hvP]
    have hvNext_orth : w ⬝ᵥ vNext₀ = 0 := by
      have h0 := (minres_orth_and_consistent x₀ hA hAw hP hkerP hw hcons 0 (k + 1)).2.1
      simpa [minresIter_succ, minresStep_def, S₀, zNorm₀, δ₀, vNext₀] using h0
    have hzRawNext_eq :
        orthPrecondSol P w vNext + ζ (k + 2) • w =
          (orthPrecondSol P w vNext₀ + (0 : ℕ → ℝ) (k + 2) • w) + ζ (k + 2) • w := by
      simp [hvNext_eq]
    have hγNext_eq :
        Real.sqrt ((orthPrecondSol P w vNext + ζ (k + 2) • w) ⬝ᵥ vNext) =
          Real.sqrt ((orthPrecondSol P w vNext₀ + (0 : ℕ → ℝ) (k + 2) • w) ⬝ᵥ vNext₀) := by
      congr 1
      rw [hvNext_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hvNext_orth, mul_zero,
        add_zero]
      simp
    set γNext := Real.sqrt ((orthPrecondSol P w vNext + ζ (k + 2) • w) ⬝ᵥ vNext)
    set γNext₀ :=
      Real.sqrt ((orthPrecondSol P w vNext₀ + (0 : ℕ → ℝ) (k + 2) • w) ⬝ᵥ vNext₀)
    set α₀ := S.cCurr * δ - S.cPrev * S.sCurr * S.γCurr
    set α₀₀ := S₀.cCurr * δ₀ - S₀.cPrev * S₀.sCurr * S₀.γCurr
    set α₁ := Real.sqrt (α₀ ^ 2 + γNext ^ 2)
    set α₁₀ := Real.sqrt (α₀₀ ^ 2 + γNext₀ ^ 2)
    set α₂ := S.sCurr * δ + S.cPrev * S.cCurr * S.γCurr
    set α₂₀ := S₀.sCurr * δ₀ + S₀.cPrev * S₀.cCurr * S₀.γCurr
    set α₃ := S.sPrev * S.γCurr
    set α₃₀ := S₀.sPrev * S₀.γCurr
    have hα₀ : α₀ = α₀₀ := by simp only [α₀, α₀₀, hcC, hδ, hcP, hsC, hγC]
    have hα₁ : α₁ = α₁₀ := by simp only [α₁, α₁₀, hα₀, hγNext_eq]
    have hα₂ : α₂ = α₂₀ := by simp only [α₂, α₂₀, hsC, hδ, hcP, hcC, hγC]
    have hα₃ : α₃ = α₃₀ := by simp only [α₃, α₃₀, hsP, hγC]
    have hcNext : α₀ / α₁ = α₀₀ / α₁₀ := by rw [hα₀, hα₁]
    have hsNext : γNext / α₁ = γNext₀ / α₁₀ := by rw [hγNext_eq, hα₁]
    have hηNext : -(γNext / α₁) * S.ηCurr = -(γNext₀ / α₁₀) * S₀.ηCurr := by
      rw [hsNext, hηC]
    have hwNext_mem :
        α₁⁻¹ • (zNorm - α₃ • S.wPrev - α₂ • S.wCurr) -
            α₁₀⁻¹ • (zNorm₀ - α₃₀ • S₀.wPrev - α₂₀ • S₀.wCurr) ∈
          Submodule.span ℝ {w} := by
      have hsub_eq :
          α₁⁻¹ • (zNorm - α₃ • S.wPrev - α₂ • S.wCurr) -
              α₁₀⁻¹ • (zNorm₀ - α₃₀ • S₀.wPrev - α₂₀ • S₀.wCurr) =
            α₁₀⁻¹ • ((zNorm - zNorm₀) - α₃₀ • (S.wPrev - S₀.wPrev) -
              α₂₀ • (S.wCurr - S₀.wCurr)) := by
        rw [hα₁, hα₃, hα₂]
        ext i
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub_eq]
      have hzDiff : zNorm - zNorm₀ ∈ Submodule.span ℝ {w} := by
        rw [hzNorm_eq, add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (Submodule.sub_mem _ hzDiff (Submodule.smul_mem _ _ hwP))
          (Submodule.smul_mem _ _ hwC))
    have hxCurr_mem :
        (S.xPrev + (α₀ / α₁ * S.ηCurr) •
              (α₁⁻¹ • (zNorm - α₃ • S.wPrev - α₂ • S.wCurr))) -
            (S₀.xPrev + (α₀₀ / α₁₀ * S₀.ηCurr) •
              (α₁₀⁻¹ • (zNorm₀ - α₃₀ • S₀.wPrev - α₂₀ • S₀.wCurr))) ∈
          Submodule.span ℝ {w} := by
      have hsub_eq :
          (S.xPrev + (α₀ / α₁ * S.ηCurr) •
                (α₁⁻¹ • (zNorm - α₃ • S.wPrev - α₂ • S.wCurr))) -
              (S₀.xPrev + (α₀₀ / α₁₀ * S₀.ηCurr) •
                (α₁₀⁻¹ • (zNorm₀ - α₃₀ • S₀.wPrev - α₂₀ • S₀.wCurr))) =
            (S.xPrev - S₀.xPrev) +
              (α₀₀ / α₁₀ * S₀.ηCurr) •
                (α₁⁻¹ • (zNorm - α₃ • S.wPrev - α₂ • S.wCurr) -
                  α₁₀⁻¹ • (zNorm₀ - α₃₀ • S₀.wPrev - α₂₀ • S₀.wCurr)) := by
        rw [hcNext, hηC]
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub_eq]
      exact Submodule.add_mem _ hxP (Submodule.smul_mem _ _ hwNext_mem)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hvC
    · exact hvNext_eq
    · exact hγC
    · exact hγNext_eq
    · exact hcC
    · exact hcNext
    · exact hsC
    · exact hsNext
    · exact hηNext
    · exact hzRawNext_eq
    · exact hwC
    · exact hwNext_mem
    · exact hxCurr_mem

/-- Exact-arithmetic invariance of Algorithm 3 under arbitrary nullspace perturbations `ζ : ℕ → ℝ`
at every preconditioner solve: all Lanczos vectors `v^{(j)}` and scalars `γ_j, δ_j, c_j, s_j, η_j`
are identical to those of the canonical orthogonal run (`ζ = 0`), while `z^{(j)}` shifts by
`ζ (k + 1) • w` and `w^{(j)}, x^{(j)}` differ only by elements of `span {w}`. -/
theorem minres_invariance_scalars_and_lanczos {A P : Matrix n n ℝ} {w b : n → ℝ} (x₀ : n → ℝ)
    (hA : A.IsSymm) (hAw : A *ᵥ w = 0) (hP : P.PosSemidef)
    (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w}) (hw : w ≠ 0)
    (hcons : ∃ x_sol, A *ᵥ x_sol = b) (ζ : ℕ → ℝ) (k : ℕ) :
    let S := minresIter A P w b x₀ ζ k
    let S₀ := minresIter A P w b x₀ 0 k
    S.vPrev = S₀.vPrev ∧
      S.vCurr = S₀.vCurr ∧
      S.γPrev = S₀.γPrev ∧
      S.γCurr = S₀.γCurr ∧
      S.cPrev = S₀.cPrev ∧
      S.cCurr = S₀.cCurr ∧
      S.sPrev = S₀.sPrev ∧
      S.sCurr = S₀.sCurr ∧
      S.ηCurr = S₀.ηCurr ∧
      minresDelta A P w b x₀ ζ k = minresDelta A P w b x₀ 0 k ∧
      S.zRawCurr = S₀.zRawCurr + ζ (k + 1) • w ∧
      S.wPrev - S₀.wPrev ∈ Submodule.span ℝ {w} ∧
      S.wCurr - S₀.wCurr ∈ Submodule.span ℝ {w} ∧
      S.xPrev - S₀.xPrev ∈ Submodule.span ℝ {w} := by
  have hcore := minres_invariance_core x₀ hA hAw hP hkerP hw hcons ζ k
  rcases hcore with ⟨hvP, hvC, hγP, hγC, hcP, hcC, hsP, hsC, hηC, hzRaw, hwP, hwC, hxP⟩
  have hzNorm :
      minresZNorm A P w b x₀ ζ k =
        minresZNorm A P w b x₀ 0 k +
          ((minresIter A P w b x₀ 0 k).γCurr⁻¹ * ζ (k + 1)) • w := by
    simp only [minresZNorm_def, hγC, hzRaw, smul_add, smul_smul]
  have hδ : minresDelta A P w b x₀ ζ k = minresDelta A P w b x₀ 0 k := by
    simp only [minresDelta_def]
    rw [hzNorm, Matrix.mulVec_add,
      Matrix.mulVec_smul A ((minresIter A P w b x₀ 0 k).γCurr⁻¹ * ζ (k + 1)) w,
      hAw, smul_zero, add_zero, dotProduct_add,
      dotProduct_smul ((minresIter A P w b x₀ 0 k).γCurr⁻¹ * ζ (k + 1)), smul_eq_mul,
      mulVec_dotProduct_of_isSymm_of_mulVec_zero hA hAw, mul_zero, add_zero]
  exact ⟨hvP, hvC, hγP, hγC, hcP, hcC, hsP, hsC, hηC, hδ, hzRaw, hwP, hwC, hxP⟩

/-- All Givens auxiliary scalars `α₀, α₁, α₂, α₃` at step `k` are invariant under arbitrary
nullspace perturbations `ζ : ℕ → ℝ`. -/
theorem minres_invariance_alphas {A P : Matrix n n ℝ} {w b : n → ℝ} (x₀ : n → ℝ)
    (hA : A.IsSymm) (hAw : A *ᵥ w = 0) (hP : P.PosSemidef)
    (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w}) (hw : w ≠ 0)
    (hcons : ∃ x_sol, A *ᵥ x_sol = b) (ζ : ℕ → ℝ) (k : ℕ) :
    minresAlpha0 A P w b x₀ ζ k = minresAlpha0 A P w b x₀ 0 k ∧
      minresAlpha1 A P w b x₀ ζ k = minresAlpha1 A P w b x₀ 0 k ∧
      minresAlpha2 A P w b x₀ ζ k = minresAlpha2 A P w b x₀ 0 k ∧
      minresAlpha3 A P w b x₀ ζ k = minresAlpha3 A P w b x₀ 0 k := by
  have hk := minres_invariance_scalars_and_lanczos x₀ hA hAw hP hkerP hw hcons ζ k
  have hk1 := minres_invariance_scalars_and_lanczos x₀ hA hAw hP hkerP hw hcons ζ (k + 1)
  rcases hk with ⟨_, _, _, hγC, hcP, hcC, hsP, hsC, _, hδ, _, _, _, _⟩
  rcases hk1 with ⟨_, _, _, hγNext, _, _, _, _, _, _, _, _, _, _⟩
  have hα₀ : minresAlpha0 A P w b x₀ ζ k = minresAlpha0 A P w b x₀ 0 k := by
    simp only [minresAlpha0_def, hcC, hδ, hcP, hsC, hγC]
  refine ⟨hα₀, ?_, ?_, ?_⟩
  · simp only [minresAlpha1_def, hα₀, hγNext]
  · simp only [minresAlpha2_def, hsC, hδ, hcP, hcC, hγC]
  · simp only [minresAlpha3_def, hsP, hγC]

/-- Exact invariance of `A *ᵥ x^{(k)}` and the residual `b - A *ᵥ x^{(k)}` under arbitrary
nullspace perturbations `ζ : ℕ → ℝ` in Algorithm 3. -/
theorem minres_residual_invariant {A P : Matrix n n ℝ} {w b : n → ℝ} (x₀ : n → ℝ)
    (hA : A.IsSymm) (hAw : A *ᵥ w = 0) (hP : P.PosSemidef)
    (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w}) (hw : w ≠ 0)
    (hcons : ∃ x_sol, A *ᵥ x_sol = b) (ζ : ℕ → ℝ) (k : ℕ) :
    A *ᵥ minresX A P w b x₀ ζ k = A *ᵥ minresX A P w b x₀ 0 k ∧
      b - A *ᵥ minresX A P w b x₀ ζ k = b - A *ᵥ minresX A P w b x₀ 0 k := by
  have hx := (minres_invariance_core x₀ hA hAw hP hkerP hw hcons ζ k).2.2.2.2.2.2.2.2.2.2.2.2
  rw [Submodule.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  have hAx : A *ᵥ minresX A P w b x₀ ζ k = A *ᵥ minresX A P w b x₀ 0 k := by
    simp only [minresX_def]
    have hsub :
        A *ᵥ (minresIter A P w b x₀ ζ k).xPrev - A *ᵥ (minresIter A P w b x₀ 0 k).xPrev = 0 := by
      rw [← Matrix.mulVec_sub, ← hc, Matrix.mulVec_smul, hAw, smul_zero]
    exact sub_eq_zero.mp hsub
  exact ⟨hAx, by rw [hAx]⟩

end MinresAlgorithm

/-! ### Part 3: Constrained quadratic minimization and augmented Lagrange-multiplier system -/

section AugmentedSystemDef

variable {n : Type*}

/-- Augmented Lagrange-multiplier saddle-point matrix `[[P, w], [wᵀ, 0]]` enforcing the
orthogonality constraint `w ⬝ᵥ z = 0`. -/
def augmentedPrecondMatrix (P : Matrix n n ℝ) (w : n → ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  Matrix.fromBlocks P (Matrix.of fun i _ ↦ w i) (Matrix.of fun _ j ↦ w j) 0

/-- Definitional unfolding of `augmentedPrecondMatrix`. -/
theorem augmentedPrecondMatrix_def (P : Matrix n n ℝ) (w : n → ℝ) :
    augmentedPrecondMatrix P w =
      Matrix.fromBlocks P (Matrix.of fun i _ ↦ w i) (Matrix.of fun _ j ↦ w j) 0 := by
  rfl

/-- Top-left block entry of `augmentedPrecondMatrix P w`. -/
@[simp]
theorem augmentedPrecondMatrix_apply_inl_inl (P : Matrix n n ℝ) (w : n → ℝ) (i j : n) :
    augmentedPrecondMatrix P w (Sum.inl i) (Sum.inl j) = P i j := by
  rfl

/-- Top-right column entry of `augmentedPrecondMatrix P w`. -/
@[simp]
theorem augmentedPrecondMatrix_apply_inl_inr (P : Matrix n n ℝ) (w : n → ℝ) (i : n) (u : Unit) :
    augmentedPrecondMatrix P w (Sum.inl i) (Sum.inr u) = w i := by
  rfl

/-- Bottom-left row entry of `augmentedPrecondMatrix P w`. -/
@[simp]
theorem augmentedPrecondMatrix_apply_inr_inl (P : Matrix n n ℝ) (w : n → ℝ) (u : Unit) (j : n) :
    augmentedPrecondMatrix P w (Sum.inr u) (Sum.inl j) = w j := by
  rfl

/-- Bottom-right scalar entry of `augmentedPrecondMatrix P w` is `0`. -/
@[simp]
theorem augmentedPrecondMatrix_apply_inr_inr (P : Matrix n n ℝ) (w : n → ℝ) (u v : Unit) :
    augmentedPrecondMatrix P w (Sum.inr u) (Sum.inr v) = 0 := by
  rfl

/-- If `P` is symmetric, then `augmentedPrecondMatrix P w` is symmetric. -/
theorem augmentedPrecondMatrix_isSymm {P : Matrix n n ℝ} (w : n → ℝ) (hP : P.IsSymm) :
    (augmentedPrecondMatrix P w).IsSymm := by
  rw [Matrix.IsSymm, augmentedPrecondMatrix_def, Matrix.fromBlocks_transpose, hP.eq]
  ext (i | u) (j | v) <;> rfl

/-- When `P = blockDiag(M, M_S)` and `w = [0; k]`, the augmented matrix `[[P, w], [wᵀ, 0]]` has
the `3 × 3` block-diagonal form `blockDiag(M, [[M_S, k], [kᵀ, 0]])`. -/
theorem augmentedPrecondMatrix_block_eq_fromBlocks3 {ι_u ι_p : Type*}
    (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ) (k : ι_p → ℝ) :
    augmentedPrecondMatrix (Matrix.fromBlocks M 0 0 M_S) (Sum.elim 0 k) =
      Matrix.fromBlocks3 M 0 0
        0 M_S (Matrix.of fun i _ ↦ k i)
        0 (Matrix.of fun _ j ↦ k j) 0 := by
  ext ((i | i) | u) ((j | j) | v) <;> simp

end AugmentedSystemDef

section AugmentedSystem

variable {n : Type*} [Fintype n]

/-- The quadratic functional `z ↦ (1 / 2) * zᵀ P z - zᵀ r` associated with the linear system
`P *ᵥ z = r`. -/
noncomputable def precondQuadForm (P : Matrix n n ℝ) (r z : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z)) - z ⬝ᵥ r

/-- Definitional unfolding of `precondQuadForm`. -/
theorem precondQuadForm_def (P : Matrix n n ℝ) (r z : n → ℝ) :
    precondQuadForm P r z = (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z)) - z ⬝ᵥ r := by
  rfl

private lemma precondQuadForm_add {P : Matrix n n ℝ} (hPsymm : P.IsSymm) (r z h : n → ℝ) :
    precondQuadForm P r (z + h) =
      precondQuadForm P r z + h ⬝ᵥ (P *ᵥ z - r) + (1 / 2 : ℝ) * (h ⬝ᵥ (P *ᵥ h)) := by
  have hcross : z ⬝ᵥ (P *ᵥ h) = h ⬝ᵥ (P *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPsymm.eq, dotProduct_comm]
  simp only [precondQuadForm_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_sub, hcross]
  ring

private lemma eq_zero_of_quad_variation_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hvar : ∀ t : ℝ, 0 ≤ t * a + (1 / 2 : ℝ) * t ^ 2 * b) :
    a = 0 := by
  by_contra ha_ne
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_ne)
  have hden_pos : 0 < b + 1 := by linarith
  have hspec := hvar (-(a / (b + 1)))
  have hcalc :
      -(a / (b + 1)) * a + (1 / 2 : ℝ) * (-(a / (b + 1))) ^ 2 * b =
        -(a ^ 2 * (b + 2)) / (2 * (b + 1) ^ 2) := by
    have hden_ne : b + 1 ≠ 0 := ne_of_gt hden_pos
    field_simp [hden_ne]
    ring
  rw [hcalc] at hspec
  have hnum_pos : 0 < a ^ 2 * (b + 2) := by positivity
  have hden2_pos : 0 < 2 * (b + 1) ^ 2 := by positivity
  have hneg : -(a ^ 2 * (b + 2)) / (2 * (b + 1) ^ 2) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden2_pos
  linarith

/-- For a positive semidefinite matrix `P`, global minimizers of `precondQuadForm P r` are
precisely the solutions of `P *ᵥ z = r`. -/
theorem isMinOn_precondQuadForm_univ_iff {P : Matrix n n ℝ} {r z : n → ℝ}
    (hP : P.PosSemidef) :
    IsMinOn (precondQuadForm P r) Set.univ z ↔ P *ᵥ z = r := by
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  rw [isMinOn_iff]
  constructor
  · intro hmin
    set g := P *ᵥ z - r
    have hvar : ∀ t : ℝ, 0 ≤ t * (g ⬝ᵥ g) + (1 / 2 : ℝ) * t ^ 2 * (g ⬝ᵥ (P *ᵥ g)) := by
      intro t
      have hle := hmin (z + t • g) (Set.mem_univ _)
      rw [precondQuadForm_add hPsymm r z (t • g)] at hle
      have hlin : (t • g) ⬝ᵥ g = t * (g ⬝ᵥ g) := by
        rw [smul_dotProduct, smul_eq_mul]
      have hquad : (t • g) ⬝ᵥ (P *ᵥ (t • g)) = t ^ 2 * (g ⬝ᵥ (P *ᵥ g)) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hlin, hquad] at hle
      linarith
    have hgg : g ⬝ᵥ g = 0 :=
      eq_zero_of_quad_variation_nonneg (dotProduct_self_nonneg g)
        (by simpa using hP.dotProduct_mulVec_nonneg g) hvar
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hgg)
  · intro hz y _
    have hy : y = z + (y - z) := by abel
    rw [hy, precondQuadForm_add hPsymm r z (y - z), hz, sub_self, dotProduct_zero, add_zero]
    have hnn : 0 ≤ (y - z) ⬝ᵥ (P *ᵥ (y - z)) := by
      simpa using hP.dotProduct_mulVec_nonneg (y - z)
    linarith

/-- For positive semidefinite `P` with `P *ᵥ w = 0` and `w ⬝ᵥ r = 0`, constrained minimizers of
`precondQuadForm P r` over `{y | w ⬝ᵥ y = 0}` are precisely the solutions of `P *ᵥ z = r`
orthogonal to `w`. -/
theorem isMinOn_precondQuadForm_orth_iff {P : Matrix n n ℝ} {w r z : n → ℝ}
    (hP : P.PosSemidef) (hPw : P *ᵥ w = 0) (hr : w ⬝ᵥ r = 0) :
    (w ⬝ᵥ z = 0 ∧ IsMinOn (precondQuadForm P r) {y | w ⬝ᵥ y = 0} z) ↔
      P *ᵥ z = r ∧ w ⬝ᵥ z = 0 := by
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  constructor
  · rintro ⟨hwz, hmin⟩
    rw [isMinOn_iff] at hmin
    set g := P *ᵥ z - r
    have hwg : w ⬝ᵥ g = 0 := by
      simp only [g, dotProduct_sub, dotProduct_mulVec_of_isSymm_of_mulVec_zero hPsymm hPw, hr,
        sub_self]
    have hvar : ∀ t : ℝ, 0 ≤ t * (g ⬝ᵥ g) + (1 / 2 : ℝ) * t ^ 2 * (g ⬝ᵥ (P *ᵥ g)) := by
      intro t
      have hmem : z + t • g ∈ {y | w ⬝ᵥ y = 0} := by
        change w ⬝ᵥ (z + t • g) = 0
        rw [dotProduct_add, hwz, dotProduct_smul, smul_eq_mul, hwg, mul_zero, add_zero]
      have hle := hmin (z + t • g) hmem
      rw [precondQuadForm_add hPsymm r z (t • g)] at hle
      have hlin : (t • g) ⬝ᵥ g = t * (g ⬝ᵥ g) := by
        rw [smul_dotProduct, smul_eq_mul]
      have hquad : (t • g) ⬝ᵥ (P *ᵥ (t • g)) = t ^ 2 * (g ⬝ᵥ (P *ᵥ g)) := by
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hlin, hquad] at hle
      linarith
    have hgg : g ⬝ᵥ g = 0 :=
      eq_zero_of_quad_variation_nonneg (dotProduct_self_nonneg g)
        (by simpa using hP.dotProduct_mulVec_nonneg g) hvar
    exact ⟨sub_eq_zero.mp (dotProduct_self_eq_zero.mp hgg), hwz⟩
  · rintro ⟨hz, hwz⟩
    refine ⟨hwz, ?_⟩
    have huniv : IsMinOn (precondQuadForm P r) Set.univ z :=
      (isMinOn_precondQuadForm_univ_iff hP).mpr hz
    rw [isMinOn_iff] at huniv ⊢
    intro y _
    exact huniv y (Set.mem_univ y)

/-- Action of `augmentedPrecondMatrix P w` on a block vector `Sum.elim z (fun _ ↦ lam)`. -/
@[simp]
theorem augmentedPrecondMatrix_mulVec_elim (P : Matrix n n ℝ) (w z : n → ℝ) (lam : ℝ) :
    augmentedPrecondMatrix P w *ᵥ Sum.elim z (fun _ ↦ lam) =
      Sum.elim (P *ᵥ z + lam • w) (fun _ ↦ w ⬝ᵥ z) := by
  rw [augmentedPrecondMatrix_def, Matrix.fromBlocks_mulVec]
  congr 1
  · ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  · ext u
    simp [Matrix.mulVec, dotProduct]

/-- If `P` is positive semidefinite with `ker P = span {w}` and `w ≠ 0`, then the augmented
preconditioner matrix `[[P, w], [wᵀ, 0]]` is nonsingular. -/
theorem isUnit_augmentedPrecondMatrix [DecidableEq n] {P : Matrix n n ℝ} {w : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) :
    IsUnit (augmentedPrecondMatrix P w) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hker : LinearMap.ker (augmentedPrecondMatrix P w).mulVecLin = ⊥ := by
    rw [Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    set z : n → ℝ := fun i ↦ v (Sum.inl i)
    set lam : ℝ := v (Sum.inr ())
    have hv_eq : v = Sum.elim z (fun _ ↦ lam) := by
      ext (i | ⟨⟩) <;> rfl
    rw [hv_eq, augmentedPrecondMatrix_mulVec_elim] at hv
    have h1 : P *ᵥ z + lam • w = 0 := by
      ext i
      simpa using congrFun hv (Sum.inl i)
    have h2 : w ⬝ᵥ z = 0 := by
      simpa using congrFun hv (Sum.inr ())
    have hPw : P *ᵥ w = 0 := mulVec_eq_zero_of_ker_eq_span hkerP
    have hww : w ⬝ᵥ w ≠ 0 := dotProduct_self_ne_zero hw
    have hlam : lam = 0 := by
      have hdot : w ⬝ᵥ (P *ᵥ z + lam • w) = 0 := by rw [h1, dotProduct_zero]
      rw [dotProduct_add, dotProduct_mulVec_of_isSymm_of_mulVec_zero hP.isHermitian.isSymm hPw,
        zero_add, dotProduct_smul, smul_eq_mul] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hww
    rw [hlam, zero_smul, add_zero] at h1
    have hz : z = 0 := by
      have hz_orth := orthPrecondSol_unique hP hkerP hw h1 h2
      rw [hz_orth, orthPrecondSol_zero hP hkerP hw]
    rw [hv_eq, hz, hlam]
    ext (i | ⟨⟩) <;> rfl
  exact LinearMap.ker_eq_bot.mp hker

/-- For `w ⬝ᵥ r = 0`, solving the augmented Lagrange-multiplier system uniquely yields the
canonical orthogonal preconditioner solution `orthPrecondSol P w r` with Lagrange multiplier
`lam = 0`. -/
theorem augmentedPrecondMatrix_mulVec_iff {P : Matrix n n ℝ} {w r z : n → ℝ} {lam : ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hr : w ⬝ᵥ r = 0) :
    augmentedPrecondMatrix P w *ᵥ Sum.elim z (fun _ ↦ lam) = Sum.elim r 0 ↔
      z = orthPrecondSol P w r ∧ lam = 0 := by
  have hPw : P *ᵥ w = 0 := mulVec_eq_zero_of_ker_eq_span hkerP
  have hww : w ⬝ᵥ w ≠ 0 := dotProduct_self_ne_zero hw
  rw [augmentedPrecondMatrix_mulVec_elim]
  constructor
  · intro h
    have h1 : P *ᵥ z + lam • w = r := by
      ext i
      simpa using congrFun h (Sum.inl i)
    have h2 : w ⬝ᵥ z = 0 := by
      simpa using congrFun h (Sum.inr ())
    have hlam : lam = 0 := by
      have hdot : w ⬝ᵥ (P *ᵥ z + lam • w) = w ⬝ᵥ r := by rw [h1]
      rw [dotProduct_add, dotProduct_mulVec_of_isSymm_of_mulVec_zero hP.isHermitian.isSymm hPw,
        zero_add, dotProduct_smul, smul_eq_mul, hr] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right hww
    rw [hlam, zero_smul, add_zero] at h1
    exact ⟨orthPrecondSol_unique hP hkerP hw h1 h2, hlam⟩
  · rintro ⟨rfl, rfl⟩
    have hspec := orthPrecondSol_spec hP hkerP hw hr
    ext (i | ⟨⟩)
    · simp [hspec.1]
    · simp [hspec.2]

/-- Solving the augmented system for `w ⬝ᵥ r = 0` is equivalent to finding the constrained
minimizer of `precondQuadForm P r` over `{y | w ⬝ᵥ y = 0}` together with `lam = 0`. -/
theorem augmentedPrecondMatrix_mulVec_iff_isMinOn {P : Matrix n n ℝ} {w r z : n → ℝ} {lam : ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hr : w ⬝ᵥ r = 0) :
    augmentedPrecondMatrix P w *ᵥ Sum.elim z (fun _ ↦ lam) = Sum.elim r 0 ↔
      (w ⬝ᵥ z = 0 ∧ IsMinOn (precondQuadForm P r) {y | w ⬝ᵥ y = 0} z) ∧ lam = 0 := by
  rw [augmentedPrecondMatrix_mulVec_iff hP hkerP hw hr,
    isMinOn_precondQuadForm_orth_iff hP (mulVec_eq_zero_of_ker_eq_span hkerP) hr]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨orthPrecondSol_spec hP hkerP hw hr, rfl⟩
  · rintro ⟨⟨hzP, hzw⟩, rfl⟩
    exact ⟨orthPrecondSol_unique hP hkerP hw hzP hzw, rfl⟩

/-- When `P` is positive semidefinite with `ker P = span {w}` (`w ≠ 0`) and `w ⬝ᵥ r = 0`, the
constrained optimization problem of minimizing `precondQuadForm P r` subject to `w ⬝ᵥ y = 0`
admits a unique minimizer, namely `orthPrecondSol P w r`. -/
theorem existsUnique_isMinOn_precondQuadForm_orth {P : Matrix n n ℝ} {w r : n → ℝ}
    (hP : P.PosSemidef) (hkerP : LinearMap.ker P.mulVecLin = Submodule.span ℝ {w})
    (hw : w ≠ 0) (hr : w ⬝ᵥ r = 0) :
    ∃! z : n → ℝ, w ⬝ᵥ z = 0 ∧ IsMinOn (precondQuadForm P r) {y | w ⬝ᵥ y = 0} z := by
  have hPw : P *ᵥ w = 0 := mulVec_eq_zero_of_ker_eq_span hkerP
  refine ⟨orthPrecondSol P w r, ?_, ?_⟩
  · exact (isMinOn_precondQuadForm_orth_iff hP hPw hr).mpr (orthPrecondSol_spec hP hkerP hw hr)
  · intro z hz
    have ⟨hzP, hzw⟩ := (isMinOn_precondQuadForm_orth_iff hP hPw hr).mp hz
    exact orthPrecondSol_unique hP hkerP hw hzP hzw

/-- Block decoupling of the augmented preconditioner solve for `P = blockDiag(M, M_S)` and
`w = [0; k]`: the velocity solve `M *ᵥ z_u = r_u` is completely unchanged, and only the singular
pressure block `M_S` requires augmentation with `k`. -/
theorem augmentedPrecondMatrix_block_decouple {ι_u ι_p : Type*} [Fintype ι_u] [Fintype ι_p]
    (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ) (k : ι_p → ℝ)
    (z_u r_u : ι_u → ℝ) (z_p r_p : ι_p → ℝ) (lam : ℝ) :
    augmentedPrecondMatrix (Matrix.fromBlocks M 0 0 M_S) (Sum.elim 0 k) *ᵥ
        Matrix.vec3 z_u z_p (fun _ ↦ lam) = Matrix.vec3 r_u r_p 0 ↔
      M *ᵥ z_u = r_u ∧
        augmentedPrecondMatrix M_S k *ᵥ Sum.elim z_p (fun _ ↦ lam) = Sum.elim r_p 0 := by
  rw [augmentedPrecondMatrix_block_eq_fromBlocks3, Matrix.fromBlocks3_mulVec_vec3,
    Matrix.vec3_ext_iff, augmentedPrecondMatrix_mulVec_elim]
  have h1 : (Matrix.of fun i (_ : Unit) ↦ k i) *ᵥ (fun _ : Unit ↦ lam) = lam • k := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have h2 : (Matrix.of fun (_ : Unit) j ↦ k j) *ᵥ z_p = fun _ ↦ k ⬝ᵥ z_p := by
    ext u
    simp [Matrix.mulVec, dotProduct]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, h1, h2]
  constructor
  · rintro ⟨hu, hp, hlam⟩
    refine ⟨hu, ?_⟩
    ext (i | ⟨⟩)
    · simpa using congrFun hp i
    · simpa using congrFun hlam ()
  · rintro ⟨hu, hp⟩
    refine ⟨hu, ?_, ?_⟩
    · ext i
      simpa using congrFun hp (Sum.inl i)
    · ext ⟨⟩
      simpa using congrFun hp (Sum.inr ())

end AugmentedSystem

end

end Papers.arxiv_2303_10233
