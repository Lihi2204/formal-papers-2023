module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Fused Zero-Norms Regularization and PGiPN

Shared mathematical objects, stationarity notions, subdifferential/normal-cone helpers, matrix
constructions, and the PGiPN algorithmic sequence specification for Wu–Pan–Yang
(`arXiv:2312.15718v1`).

## Main declarations

- `Papers.arxiv_2312_15718.matMulLin`, `Papers.arxiv_2312_15718.gradMap`,
  `Papers.arxiv_2312_15718.hessMat`, `Papers.arxiv_2312_15718.minEig`,
  `Papers.arxiv_2312_15718.posPartMat`, `Papers.arxiv_2312_15718.stackBI`,
  `Papers.arxiv_2312_15718.fusedDiffMat`.
- `Papers.arxiv_2312_15718.boxSet`, `Papers.arxiv_2312_15718.regFun`,
  `Papers.arxiv_2312_15718.objFun`, `Papers.arxiv_2312_15718.objReal`,
  `Papers.arxiv_2312_15718.suppFinset`, `Papers.arxiv_2312_15718.minNzAbs`.
- `Papers.arxiv_2312_15718.proxMap`, `Papers.arxiv_2312_15718.IsStationary`,
  `Papers.arxiv_2312_15718.IsLStationary`, `Papers.arxiv_2312_15718.PiMap`.
- `Papers.arxiv_2312_15718.ThetaFun`, `Papers.arxiv_2312_15718.KKTResidual`,
  `Papers.arxiv_2312_15718.SubpKKTResidual`, `Papers.arxiv_2312_15718.SwitchCond`,
  `Papers.arxiv_2312_15718.PGiPNParam`, `Papers.arxiv_2312_15718.IsPGiPNStep`,
  `Papers.arxiv_2312_15718.IsPGiPNSeq`, `Papers.arxiv_2312_15718.hessApprox1`,
  `Papers.arxiv_2312_15718.hessApprox2`, `Papers.arxiv_2312_15718.hessApprox3`.

## Source correspondence

Formalizes the definitions and standing notation of Sections 1, 2, 3, and 4 of `main.tex`
(`arXiv:2312.15718v1`): `\eqref{model}`, `\eqref{pg}`, Definition `\ref{def1-Spoint}`,
`\eqref{Pi-map}`, `\eqref{subp}`, `\eqref{con-Gk}`, `\eqref{inexact-cond1}`,
`\eqref{inexact-cond2}`, `\eqref{rnm_liu}`–`\eqref{rnm_old}`, Algorithm `\ref{hybrid}`, and
`\eqref{def-rk}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream statement notes.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_15718

/-! ### Linear Maps, Gradients, Hessians, and Matrix Operators -/

section LinearAlgebraHelpers

/-- Continuous linear map `EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)` induced by a
real `p × n` matrix `B`. -/
noncomputable def matMulLin {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (Matrix.toEuclideanLin B).toContinuousLinearMap

/-- Definitional unfolding of `matMulLin`. -/
theorem matMulLin_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) :
    matMulLin B = (Matrix.toEuclideanLin B).toContinuousLinearMap := by rfl

/-- Evaluation formula for `matMulLin`. -/
@[simp]
theorem matMulLin_apply {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    matMulLin B x = WithLp.toLp 2 (B.mulVec x.ofLp) := by rfl

/-- Coordinate evaluation formula for `matMulLin`. -/
theorem matMulLin_apply_coord {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin p) :
    (matMulLin B x) i = ∑ j : Fin n, B i j * x j := by
  simp [matMulLin_apply, Matrix.mulVec, dotProduct]

/-- The Riesz gradient vector `∇ f (x) ∈ H` of a real-valued function `f : H → ℝ` on a real
inner product space `H`. -/
noncomputable def gradMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (x : H) : H :=
  (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x)

/-- Definitional unfolding of `gradMap`. -/
theorem gradMap_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (x : H) :
    gradMap f x = (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x) := by rfl

/-- Inner product pairing with `gradMap f x` equals the Fréchet derivative `fderiv ℝ f x`. -/
@[simp]
theorem inner_gradMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) (x v : H) :
    ⟪gradMap f x, v⟫_ℝ = fderiv ℝ f x v := by
  rw [gradMap_def]
  change (InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x)) v = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- When `f` is differentiable at `x`, `gradMap f x` represents `fderiv ℝ f x` via `innerSL ℝ`. -/
theorem hasFDerivAt_gradMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {x : H} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradMap f x)) x := by
  have heq : innerSL ℝ (gradMap f x) = fderiv ℝ f x := by
    ext v; simp [inner_gradMap]
  rw [heq]; exact hf.hasFDerivAt

/-- Matrix representation of the Hessian `∇² f (x)` for `f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
noncomputable def hessMat {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ (gradMap f) x : _ →ₗ[ℝ] _)

/-- Definitional unfolding of `hessMat`. -/
theorem hessMat_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hessMat f x = Matrix.toEuclideanLin.symm (fderiv ℝ (gradMap f) x : _ →ₗ[ℝ] _) := by rfl

/-- Action of `hessMat f x` equals applying `fderiv ℝ (gradMap f) x`. -/
@[simp]
theorem toEuclideanLin_hessMat {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (hessMat f x) = (fderiv ℝ (gradMap f) x : _ →ₗ[ℝ] _) := by
  rw [hessMat_def, LinearEquiv.apply_symm_apply]

/-- Minimum real eigenvalue `λ_min(M)` of a real `m × m` matrix `M` (for `m > 0`), equal to
`Matrix.IsHermitian.minEigenvalue` when `M` is symmetric and `0` otherwise. -/
noncomputable def minEig {m : ℕ} [NeZero m] (M : Matrix (Fin m) (Fin m) ℝ) : ℝ := by
  classical exact if h : M.IsSymm then
    (Matrix.isHermitian_iff_isSymm.mpr h).minEigenvalue
  else 0

/-- Definitional unfolding of `minEig`. -/
theorem minEig_def {m : ℕ} [NeZero m] (M : Matrix (Fin m) (Fin m) ℝ) :
    minEig M =
      (by classical exact if h : M.IsSymm then
        (Matrix.isHermitian_iff_isSymm.mpr h).minEigenvalue else 0) := by rfl

/-- On symmetric matrices, `minEig M` coincides with `Matrix.IsHermitian.minEigenvalue`. -/
@[simp]
theorem minEig_of_isSymm {m : ℕ} [NeZero m] {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm) :
    minEig M = (Matrix.isHermitian_iff_isSymm.mpr hM).minEigenvalue := by
  classical simp [minEig_def, hM]

/-- The positive semidefinite projection `[M]_+` of a real symmetric matrix `M`, defined via the
continuous functional calculus `cfc (fun t ↦ max t 0) M`. -/
noncomputable def posPartMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  cfc (fun t : ℝ ↦ max t 0) M

/-- Definitional unfolding of `posPartMat`. -/
theorem posPartMat_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    posPartMat M = cfc (fun t : ℝ ↦ max t 0) M := by rfl

/-- The vertical block matrix `[B; I] ∈ ℝ^{(p+n) × n}`. -/
def stackBI {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) : Matrix (Fin (p + n)) (Fin n) ℝ :=
  Matrix.submatrix (Matrix.of (Sum.elim B (1 : Matrix (Fin n) (Fin n) ℝ)))
    finSumFinEquiv.symm id

/-- Definitional unfolding of `stackBI`. -/
theorem stackBI_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) :
    stackBI B =
      Matrix.submatrix (Matrix.of (Sum.elim B (1 : Matrix (Fin n) (Fin n) ℝ)))
        finSumFinEquiv.symm id := by rfl

/-- First `p` rows of `stackBI B` coincide with `B`. -/
@[simp]
theorem stackBI_castAdd {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) (j : Fin n) :
    stackBI B (Fin.castAdd n i) j = B i j := by
  rw [stackBI_def, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, Matrix.of_apply]
  rfl

/-- Last `n` rows of `stackBI B` coincide with the identity matrix `1`. -/
@[simp]
theorem stackBI_natAdd {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (i j : Fin n) :
    stackBI B (Fin.natAdd p i) j = if i = j then 1 else 0 := by
  rw [stackBI_def, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd, Matrix.of_apply]
  exact Matrix.one_apply

/-- The first-order discrete difference matrix `B̂ ∈ ℝ^{(n-1) × n}` with `B̂_{i,i} = 1` and
`B̂_{i,i+1} = -1`. -/
def fusedDiffMat (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun (i : Fin (n - 1)) (j : Fin n) ↦
    if (i : ℕ) = (j : ℕ) then 1 else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0

/-- Definitional unfolding of `fusedDiffMat`. -/
theorem fusedDiffMat_def (n : ℕ) :
    fusedDiffMat n = Matrix.of fun (i : Fin (n - 1)) (j : Fin n) ↦
      if (i : ℕ) = (j : ℕ) then 1 else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0 := by rfl

/-- Entrywise evaluation of `fusedDiffMat`. -/
@[simp]
theorem fusedDiffMat_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    fusedDiffMat n i j =
      if (i : ℕ) = (j : ℕ) then 1 else if (i : ℕ) + 1 = (j : ℕ) then -1 else 0 := by
  rw [fusedDiffMat_def]; rfl

/-- Coordinatewise action of `fusedDiffMat n` on `x : EuclideanSpace ℝ (Fin n)`. -/
theorem matMulLin_fusedDiffMat_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) :
    (matMulLin (fusedDiffMat n) x) i =
      x ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ -
        x ⟨i + 1, by omega⟩ := by
  have hi0 : (i : ℕ) < n := by omega
  have hi1 : (i : ℕ) + 1 < n := by omega
  let j0 : Fin n := ⟨i, hi0⟩
  let j1 : Fin n := ⟨i + 1, hi1⟩
  have hne : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  rw [matMulLin_apply_coord]
  have hcongr : ∀ j : Fin n, fusedDiffMat n i j * x j =
      (if j = j0 then x j0 else 0) + (if j = j1 then -x j1 else 0) := fun j ↦ by
    by_cases h0 : j = j0
    · subst h0; simp [j0, j1]
    · by_cases h1 : j = j1
      · subst h1; simp [j0, j1]
      · have hne0 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ h0 (Fin.ext h.symm)
        have hne1 : (i : ℕ) + 1 ≠ (j : ℕ) := fun h ↦ h1 (Fin.ext h.symm)
        simp [hne0, hne1, h0, h1]
  simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end LinearAlgebraHelpers

/-! ### Problem Functions, Box Constraint, Support, and Proximal Mapping -/

section ProblemDefinitions

/-- The box constraint set `Ω = {x ∈ ℝⁿ | ∀ i, l i ≤ x i ∧ x i ≤ u i}`. -/
def boxSet {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}

/-- Definitional unfolding of `boxSet`. -/
theorem boxSet_def {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) :
    boxSet l u = {x | ∀ i, l i ≤ x i ∧ x i ≤ u i} := by rfl

/-- Membership characterization for `boxSet`. -/
@[simp]
theorem mem_boxSet_iff {n : ℕ} {l u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxSet l u ↔ ∀ i, l i ≤ x i ∧ x i ≤ u i := by rw [boxSet_def]; rfl

/-- `boxSet l u` is a convex polyhedron. -/
theorem isConvexPolyhedron_boxSet {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) :
    TauCeti.IsConvexPolyhedron (boxSet l u) := by
  simpa [boxSet_def] using TauCeti.isConvexPolyhedron_box l u

/-- `boxSet l u` is closed. -/
theorem isClosed_boxSet {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : IsClosed (boxSet l u) :=
  (isConvexPolyhedron_boxSet l u).isClosed

/-- `boxSet l u` is convex. -/
theorem convex_boxSet {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : Convex ℝ (boxSet l u) :=
  (isConvexPolyhedron_boxSet l u).convex

/-- `boxSet l u` is compact. -/
theorem isCompact_boxSet {n : ℕ} (l u : EuclideanSpace ℝ (Fin n)) : IsCompact (boxSet l u) := by
  let R : ℝ := Real.sqrt (∑ i : Fin n, (max |l i| |u i|) ^ 2)
  have hsub : boxSet l u ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi := mem_boxSet_iff.mp hx i
    have hax : |x i| ≤ max |l i| |u i| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (l i), le_max_left |l i| |u i|],
        by linarith [le_abs_self (u i), le_max_right |l i| |u i|]⟩
    simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (x i)]) hax
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
    (isClosed_boxSet l u) hsub

/-- The extended-real structured `ℓ₀` regularizer `g(x) = λ₁ ‖Bx‖₀ + λ₂ ‖x‖₀ + δ_Ω(x)`. -/
noncomputable def regFun {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam1 * (EuclideanSpace.l0Norm (matMulLin B x) : ℝ) +
    lam2 * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (boxSet l u) x

/-- Definitional unfolding of `regFun`. -/
theorem regFun_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) :
    regFun B lam1 lam2 l u x =
      ((lam1 * (EuclideanSpace.l0Norm (matMulLin B x) : ℝ) +
        lam2 * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (boxSet l u) x := by rfl

/-- Finite real formula for `regFun` inside `boxSet l u`. -/
@[simp]
theorem regFun_of_mem {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ)
    {l u x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxSet l u) :
    regFun B lam1 lam2 l u x =
      ((lam1 * (EuclideanSpace.l0Norm (matMulLin B x) : ℝ) +
        lam2 * (EuclideanSpace.l0Norm x : ℝ) : ℝ) : EReal) := by
  simp [regFun_def, hx]

/-- Outside `boxSet l u`, `regFun` equals `⊤`. -/
@[simp]
theorem regFun_of_notMem {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ)
    {l u x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ boxSet l u) :
    regFun B lam1 lam2 l u x = ⊤ := by
  rw [regFun_def, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]

/-- `regFun` never attains `⊥`. -/
@[simp]
theorem regFun_ne_bot {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) : regFun B lam1 lam2 l u x ≠ ⊥ := by
  by_cases hx : x ∈ boxSet l u
  · rw [regFun_of_mem B lam1 lam2 hx]; exact EReal.coe_ne_bot _
  · rw [regFun_of_notMem B lam1 lam2 hx]; exact top_ne_bot

/-- The extended-real objective function `F(x) = f(x) + g(x)`. -/
noncomputable def objFun {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (f x : EReal) + regFun B lam1 lam2 l u x

/-- Definitional unfolding of `objFun`. -/
theorem objFun_def {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u x : EuclideanSpace ℝ (Fin n)) :
    objFun f B lam1 lam2 l u x = (f x : EReal) + regFun B lam1 lam2 l u x := by rfl

/-- The real-valued expression `f(x) + λ₁ ‖Bx‖₀ + λ₂ ‖x‖₀` coinciding with `objFun` on `Ω`. -/
noncomputable def objReal {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + lam1 * (EuclideanSpace.l0Norm (matMulLin B x) : ℝ) +
    lam2 * (EuclideanSpace.l0Norm x : ℝ)

/-- Definitional unfolding of `objReal`. -/
theorem objReal_def {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    objReal f B lam1 lam2 x = f x + lam1 * (EuclideanSpace.l0Norm (matMulLin B x) : ℝ) +
      lam2 * (EuclideanSpace.l0Norm x : ℝ) := by rfl

/-- On `boxSet l u`, `objFun` coerces from `objReal`. -/
@[simp]
theorem objFun_of_mem {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) {l u x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boxSet l u) :
    objFun f B lam1 lam2 l u x = (objReal f B lam1 lam2 x : EReal) := by
  rw [objFun_def, regFun_of_mem B lam1 lam2 hx, objReal_def, ← EReal.coe_add]
  congr 1; ring

/-- Outside `boxSet l u`, `objFun` equals `⊤`. -/
@[simp]
theorem objFun_of_notMem {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) {l u x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ boxSet l u) :
    objFun f B lam1 lam2 l u x = ⊤ := by
  simp [objFun_def, hx]

/-- `objFun` never attains `⊥`. -/
@[simp]
theorem objFun_ne_bot {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u x : EuclideanSpace ℝ (Fin n)) :
    objFun f B lam1 lam2 l u x ≠ ⊥ := by
  by_cases hx : x ∈ boxSet l u <;> simp [hx]

/-- Support index finset `supp(x) = {i | x i ≠ 0}` of a Euclidean vector. -/
noncomputable def suppFinset {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i ↦ x i ≠ 0

/-- Definitional unfolding of `suppFinset`. -/
theorem suppFinset_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    suppFinset x = (by classical exact Finset.univ.filter fun i ↦ x i ≠ 0) := by rfl

/-- Membership characterization for `suppFinset`. -/
@[simp]
theorem mem_suppFinset_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ suppFinset x ↔ x i ≠ 0 := by
  classical simp [suppFinset_def]

/-- Cardinality of `suppFinset x` equals `EuclideanSpace.l0Norm x`. -/
@[simp]
theorem card_suppFinset {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    (suppFinset x).card = EuclideanSpace.l0Norm x := by
  classical rw [suppFinset_def, EuclideanSpace.l0Norm_def]

/-- Minimum nonzero absolute coordinate `|x|_min := min_{i ∈ supp(x)} |x_i|` in `WithTop ℝ`,
returning `⊤` when `x = 0` (`supp(x) = ∅`). -/
noncomputable def minNzAbs {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : WithTop ℝ := by
  classical
  exact if h : (suppFinset x).Nonempty then
    ((suppFinset x).inf' h (fun i ↦ |x i|) : ℝ)
  else ⊤

/-- Definitional unfolding of `minNzAbs`. -/
theorem minNzAbs_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    minNzAbs x =
      (by classical exact if h : (suppFinset x).Nonempty then
        ((suppFinset x).inf' h (fun i ↦ |x i|) : ℝ) else ⊤) := by rfl

/-- Lower bound characterization for `minNzAbs`: `(ν : WithTop ℝ) ≤ minNzAbs x` holds if and
only if every nonzero coordinate satisfies `ν ≤ |x i|`. -/
theorem coe_le_minNzAbs_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} {ν : ℝ} :
    (ν : WithTop ℝ) ≤ minNzAbs x ↔ ∀ i, x i ≠ 0 → ν ≤ |x i| := by
  classical
  rw [minNzAbs_def]
  by_cases h : (suppFinset x).Nonempty
  · rw [dite_eq_left h, WithTop.coe_le_coe, Finset.le_inf'_iff]
    simp only [mem_suppFinset_iff]
  · rw [dite_eq_right h]
    exact ⟨fun _ i hxi ↦ False.elim (h ⟨i, mem_suppFinset_iff.mpr hxi⟩), fun _ ↦ le_top⟩

/-- For nonzero `x`, `minNzAbs x` is attained at some coordinate in `suppFinset x`. -/
theorem exists_abs_eq_minNzAbs {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ∃ i ∈ suppFinset x, ((|x i| : ℝ) : WithTop ℝ) = minNzAbs x := by
  classical
  have hne : (suppFinset x).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    apply hx
    ext i
    by_contra hi
    have hmem : i ∈ suppFinset x := mem_suppFinset_iff.mpr hi
    rw [hem] at hmem
    simp at hmem
  obtain ⟨i, hi, heq⟩ := (suppFinset x).exists_mem_eq_inf' hne (fun j ↦ |x j|)
  refine ⟨i, hi, ?_⟩
  rw [minNzAbs_def, dite_eq_left hne, WithTop.coe_eq_coe]
  exact heq.symm

/-- Proximal mapping `prox_{μ h}(z) = argmin_x { (1 / (2μ)) ‖x - z‖² + h(x) }` for `μ > 0`,
defined via `TauCeti.moreauYosidaResolvent`. -/
noncomputable def proxMap {H : Type*} [PseudoEMetricSpace H] (h : H → EReal) (μ : ℝ)
    (z : H) : Set H :=
  TauCeti.moreauYosidaResolvent h μ.toNNReal z

/-- Definitional unfolding of `proxMap`. -/
theorem proxMap_def {H : Type*} [PseudoEMetricSpace H] (h : H → EReal) (μ : ℝ) (z : H) :
    proxMap h μ z = TauCeti.moreauYosidaResolvent h μ.toNNReal z := by rfl

/-- Variational minimizer characterization of `proxMap h μ z` on a normed space for `μ > 0`. -/
theorem mem_proxMap_iff {H : Type*} [NormedAddCommGroup H] {h : H → EReal} {μ : ℝ}
    (hμ : 0 < μ) {z x : H} :
    x ∈ proxMap h μ z ↔
      ∀ y : H, h x + ((‖x - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) ≤
        h y + ((‖y - z‖ ^ 2 / (2 * μ) : ℝ) : EReal) := by
  rw [proxMap_def, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  have hpos : 0 < μ.toNNReal := by simpa [Real.toNNReal_pos] using hμ
  refine forall_congr' fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hpos z x,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hpos z y, dist_comm z x, dist_comm z y,
    dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hμ.le]

/-- A vector `x` is a limiting stationary point of `Ψ : H → EReal` if `0 ∈ ∂Ψ(x)`. -/
def IsStationary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Ψ : H → EReal)
    (x : H) : Prop :=
  (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff Ψ x

/-- Definitional unfolding of `IsStationary`. -/
theorem isStationary_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Ψ : H → EReal) (x : H) :
    IsStationary Ψ x = ((0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff Ψ x) := by rfl

/-- Characterization of `IsStationary`. -/
@[simp]
theorem isStationary_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Ψ : H → EReal} {x : H} :
    IsStationary Ψ x ↔ (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff Ψ x := by
  rw [isStationary_def]

/-- A vector `x` is an `L`-stationary point of `ψ + φ` if there exists `μ > 0` such that
`x ∈ prox_{μ⁻¹ φ}(x - μ⁻¹ ∇ψ(x))`. -/
def IsLStationary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ψ : H → ℝ) (φ : H → EReal) (x : H) : Prop :=
  ∃ μ > (0 : ℝ), x ∈ proxMap φ μ⁻¹ (x - μ⁻¹ • gradMap ψ x)

/-- Definitional unfolding of `IsLStationary`. -/
theorem isLStationary_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ψ : H → ℝ) (φ : H → EReal) (x : H) :
    IsLStationary ψ φ x =
      (∃ μ > (0 : ℝ), x ∈ proxMap φ μ⁻¹ (x - μ⁻¹ • gradMap ψ x)) := by rfl

/-- Characterization of `IsLStationary`. -/
@[simp]
theorem isLStationary_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ψ : H → ℝ} {φ : H → EReal} {x : H} :
    IsLStationary ψ φ x ↔
      ∃ μ > (0 : ℝ), x ∈ proxMap φ μ⁻¹ (x - μ⁻¹ • gradMap ψ x) := by
  rw [isLStationary_def]

/-- The support-restricted polyhedral multifunction `Π(z)` defined in `\eqref{Pi-map}`
(`main.tex:141-145`). -/
def PiMap {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ) (l u z : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ boxSet l u | suppFinset x ⊆ suppFinset z ∧
    suppFinset (matMulLin B x) ⊆ suppFinset (matMulLin B z)}

/-- Definitional unfolding of `PiMap`. -/
theorem PiMap_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u z : EuclideanSpace ℝ (Fin n)) :
    PiMap B l u z = {x ∈ boxSet l u | suppFinset x ⊆ suppFinset z ∧
      suppFinset (matMulLin B x) ⊆ suppFinset (matMulLin B z)} := by rfl

/-- Membership characterization for `PiMap`. -/
@[simp]
theorem mem_PiMap_iff {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u z x : EuclideanSpace ℝ (Fin n)} :
    x ∈ PiMap B l u z ↔
      x ∈ boxSet l u ∧ suppFinset x ⊆ suppFinset z ∧
        suppFinset (matMulLin B x) ⊆ suppFinset (matMulLin B z) := by
  rw [PiMap_def]; rfl

/-- Every vector belongs to its own support-restricted polyhedron `PiMap B l u z` when
`z ∈ boxSet l u`. -/
theorem self_mem_PiMap {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ boxSet l u) :
    z ∈ PiMap B l u z :=
  ⟨hz, Finset.Subset.rfl, Finset.Subset.rfl⟩

/-- `PiMap B l u z` is monotone under taking `x ∈ PiMap B l u z`. -/
theorem PiMap_subset_of_mem {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u z x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ PiMap B l u z) :
    PiMap B l u x ⊆ PiMap B l u z :=
  fun _ hy ↦ ⟨(mem_PiMap_iff.mp hy).1, (mem_PiMap_iff.mp hy).2.1.trans (mem_PiMap_iff.mp hx).2.1,
    (mem_PiMap_iff.mp hy).2.2.trans (mem_PiMap_iff.mp hx).2.2⟩

/-- `PiMap B l u z` is closed. -/
theorem isClosed_PiMap {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u z : EuclideanSpace ℝ (Fin n)) : IsClosed (PiMap B l u z) := by
  have heq : PiMap B l u z =
      boxSet l u ∩ (⋂ i ∈ (suppFinset z)ᶜ, {x : EuclideanSpace ℝ (Fin n) | x i = 0}) ∩
        (⋂ j ∈ (suppFinset (matMulLin B z))ᶜ,
          {x : EuclideanSpace ℝ (Fin n) | (matMulLin B x) j = 0}) := by
    ext x
    simp only [mem_PiMap_iff, mem_inter_iff, mem_iInter, Finset.mem_compl, mem_suppFinset_iff,
      mem_ofPred_eq, Finset.subset_iff, not_imp_not]
    tauto
  rw [heq]
  refine ((isClosed_boxSet l u).inter (isClosed_biInter fun i _ ↦ ?_)).inter
    (isClosed_biInter fun j _ ↦ ?_)
  · exact isClosed_eq (EuclideanSpace.proj i).continuous continuous_const
  · exact isClosed_eq
      ((EuclideanSpace.proj j).continuous.comp (matMulLin B).continuous) continuous_const

/-- `PiMap B l u z` is convex. -/
theorem convex_PiMap {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (l u z : EuclideanSpace ℝ (Fin n)) : Convex ℝ (PiMap B l u z) := by
  intro x hx y hy a b ha hb hab
  rw [mem_PiMap_iff] at hx hy ⊢
  refine ⟨convex_boxSet l u hx.1 hy.1 ha hb hab, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · contrapose hi
    simp only [mem_suppFinset_iff, not_not] at hi ⊢
    have hx0 : x i = 0 := by
      by_contra hxi
      exact (mem_suppFinset_iff.mp (hx.2.1 (mem_suppFinset_iff.mpr hxi))) hi
    have hy0 : y i = 0 := by
      by_contra hyi
      exact (mem_suppFinset_iff.mp (hy.2.1 (mem_suppFinset_iff.mpr hyi))) hi
    simp [PiLp.add_apply, PiLp.smul_apply, hx0, hy0]
  · contrapose hj
    simp only [mem_suppFinset_iff, not_not] at hj ⊢
    have hBx0 : (matMulLin B x) j = 0 := by
      by_contra hxi
      exact (mem_suppFinset_iff.mp (hx.2.2 (mem_suppFinset_iff.mpr hxi))) hj
    have hBy0 : (matMulLin B y) j = 0 := by
      by_contra hyi
      exact (mem_suppFinset_iff.mp (hy.2.2 (mem_suppFinset_iff.mpr hyi))) hj
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      hBx0, hBy0, smul_zero, smul_zero, add_zero]

end ProblemDefinitions

/-! ### Newton Subproblem, Residual Mappings, and Algorithm 2 (PGiPN) -/

section AlgorithmDefinitions

/-- Switch condition `\eqref{switch-condition}` (`main.tex:136`): `supp(x) = supp(xBar)` and
`supp(B x) = supp(B xBar)`. -/
def SwitchCond {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  suppFinset x = suppFinset xBar ∧ suppFinset (matMulLin B x) = suppFinset (matMulLin B xBar)

/-- Definitional unfolding of `SwitchCond`. -/
theorem switchCond_def {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℝ)
    (x xBar : EuclideanSpace ℝ (Fin n)) :
    SwitchCond B x xBar =
      (suppFinset x = suppFinset xBar ∧
        suppFinset (matMulLin B x) = suppFinset (matMulLin B xBar)) := by rfl

/-- Characterization of `SwitchCond`. -/
@[simp]
theorem switchCond_iff {p n : ℕ} {B : Matrix (Fin p) (Fin n) ℝ}
    {x xBar : EuclideanSpace ℝ (Fin n)} :
    SwitchCond B x xBar ↔
      suppFinset x = suppFinset xBar ∧
        suppFinset (matMulLin B x) = suppFinset (matMulLin B xBar) := by
  rw [switchCond_def]

/-- Second-order subproblem objective `Θ_k(x)` from `\eqref{subp}` (`main.tex:153-156`). -/
noncomputable def ThetaFun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiSet : Set (EuclideanSpace ℝ (Fin n))) (xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((f xk + ⟪gradMap f xk, x - xk⟫_ℝ +
    (1 / 2 : ℝ) * ⟪x - xk, (Matrix.toEuclideanLin Gk) (x - xk)⟫_ℝ : ℝ) : EReal) +
    VariationalAnalysis.charIndicator PiSet x

/-- Definitional unfolding of `ThetaFun`. -/
theorem thetaFun_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiSet : Set (EuclideanSpace ℝ (Fin n))) (xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ThetaFun f PiSet xk Gk x =
      ((f xk + ⟪gradMap f xk, x - xk⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - xk, (Matrix.toEuclideanLin Gk) (x - xk)⟫_ℝ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator PiSet x := by rfl

/-- On `PiSet`, `ThetaFun` evaluates to the real quadratic approximation. -/
@[simp]
theorem thetaFun_of_mem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {PiSet : Set (EuclideanSpace ℝ (Fin n))} (xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ PiSet) :
    ThetaFun f PiSet xk Gk x =
      ((f xk + ⟪gradMap f xk, x - xk⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - xk, (Matrix.toEuclideanLin Gk) (x - xk)⟫_ℝ : ℝ) : EReal) := by
  simp [thetaFun_def, hx]

/-- Outside `PiSet`, `ThetaFun` equals `⊤`. -/
@[simp]
theorem thetaFun_of_notMem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {PiSet : Set (EuclideanSpace ℝ (Fin n))} (xk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ PiSet) :
    ThetaFun f PiSet xk Gk x = ⊤ := by
  rw [thetaFun_def, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]

/-- KKT residual mapping `r_k(x) = μ̄_k (x - proj_{Π_k}(x - μ̄_k⁻¹ ∇f(x)))` of `\eqref{def-rk}`
(`main.tex:611-613`). -/
noncomputable def KKTResidual {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiSet : Set (EuclideanSpace ℝ (Fin n))) (μBar : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  μBar • (x - Optimization.metricProj PiSet (x - μBar⁻¹ • gradMap f x))

/-- Definitional unfolding of `KKTResidual`. -/
theorem KKTResidual_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiSet : Set (EuclideanSpace ℝ (Fin n))) (μBar : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    KKTResidual f PiSet μBar x =
      μBar • (x - Optimization.metricProj PiSet (x - μBar⁻¹ • gradMap f x)) := by rfl

/-- Subproblem KKT residual mapping
`R_k(y) = μ̄_k (y - proj_{Π_k}(y - μ̄_k⁻¹ (G_k(y - x_k) + ∇f(x_k))))` of Lemma 4.1. -/
noncomputable def SubpKKTResidual {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiSet : Set (EuclideanSpace ℝ (Fin n))) (μBar : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Gk : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  μBar • (y - Optimization.metricProj PiSet
    (y - μBar⁻¹ • ((Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk)))

/-- Definitional unfolding of `SubpKKTResidual`. -/
theorem SubpKKTResidual_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiSet : Set (EuclideanSpace ℝ (Fin n))) (μBar : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (Gk : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    SubpKKTResidual f PiSet μBar xk Gk y =
      μBar • (y - Optimization.metricProj PiSet
        (y - μBar⁻¹ • ((Matrix.toEuclideanLin Gk) (y - xk) + gradMap f xk))) := by rfl

/-- Symmetric positive-semidefinite regularization `G_k ⪰ c I`, meaning `(G_k - c I).PosSemidef`. -/
def MatrixGeScalarId {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) : Prop :=
  (G - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef

/-- Definitional unfolding of `MatrixGeScalarId`. -/
theorem matrixGeScalarId_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    MatrixGeScalarId G c = (G - c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by rfl

/-- Matrix order `G₁ ⪰ G₂` (`(G₁ - G₂).PosSemidef`). -/
def MatrixGe {n : ℕ} (G₁ G₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (G₁ - G₂).PosSemidef

/-- Definitional unfolding of `MatrixGe`. -/
theorem matrixGe_def {n : ℕ} (G₁ G₂ : Matrix (Fin n) (Fin n) ℝ) :
    MatrixGe G₁ G₂ = (G₁ - G₂).PosSemidef := by rfl

/-- Regularized Hessian choice `G_k^1` from `\eqref{rnm_liu}` (`main.tex:553`) for
`f(x) = h(Ax - b)`. -/
noncomputable def hessApprox1 {m n : ℕ} [NeZero m]
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (b₁ b₂ σ μBar : ℝ) (xk xBark : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  hessMat f xk +
    (b₂ * max (-minEig (hessMat h (matMulLin A xk - b))) 0) • (Aᵀ * A) +
    (b₁ * (‖μBar • (xk - xBark)‖ ^ σ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `hessApprox1`. -/
theorem hessApprox1_def {m n : ℕ} [NeZero m]
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (b₁ b₂ σ μBar : ℝ) (xk xBark : EuclideanSpace ℝ (Fin n)) :
    hessApprox1 h A b f b₁ b₂ σ μBar xk xBark =
      hessMat f xk +
        (b₂ * max (-minEig (hessMat h (matMulLin A xk - b))) 0) • (Aᵀ * A) +
        (b₁ * (‖μBar • (xk - xBark)‖ ^ σ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Regularized Hessian choice `G_k^2` from `\eqref{rnm_new}` (`main.tex:557`) for
`f(x) = h(Ax - b)`. -/
noncomputable def hessApprox2 {m n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (b₁ σ μBar : ℝ)
    (xk xBark : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * posPartMat (hessMat h (matMulLin A xk - b)) * A +
    (b₁ * (‖μBar • (xk - xBark)‖ ^ σ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `hessApprox2`. -/
theorem hessApprox2_def {m n : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (b₁ σ μBar : ℝ)
    (xk xBark : EuclideanSpace ℝ (Fin n)) :
    hessApprox2 h A b b₁ σ μBar xk xBark =
      Aᵀ * posPartMat (hessMat h (matMulLin A xk - b)) * A +
        (b₁ * (‖μBar • (xk - xBark)‖ ^ σ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Regularized Hessian choice `G_k^3` from `\eqref{rnm_old}` (`main.tex:562`) for general `f`. -/
noncomputable def hessApprox3 {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (b₁ b₂ σ μBar : ℝ)
    (xk xBark : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  hessMat f xk +
    (b₂ * max (-minEig (hessMat f xk)) 0 + b₁ * (‖μBar • (xk - xBark)‖ ^ σ)) •
      (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `hessApprox3`. -/
theorem hessApprox3_def {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (b₁ b₂ σ μBar : ℝ)
    (xk xBark : EuclideanSpace ℝ (Fin n)) :
    hessApprox3 f b₁ b₂ σ μBar xk xBark =
      hessMat f xk +
        (b₂ * max (-minEig (hessMat f xk)) 0 + b₁ * (‖μBar • (xk - xBark)‖ ^ σ)) •
          (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Parameter validity predicate for Algorithm 2 (`PGiPN`). -/
def PGiPNParam (ε μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ) : Prop :=
  0 ≤ ε ∧ 0 < μMin ∧ μMin < μMax ∧ 1 < τ ∧ 0 < α ∧ 0 < b₁ ∧ 1 ≤ b₂ ∧
    0 < ϱ ∧ ϱ < 1 / 2 ∧ 0 < σ ∧ σ < 1 / 2 ∧ σ < ς ∧ ς ≤ 1 ∧ 0 < β ∧ β < 1

/-- Definitional unfolding of `PGiPNParam`. -/
theorem PGiPNParam_def (ε μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ) :
    PGiPNParam ε μMin μMax τ α b₁ b₂ ϱ σ ς β =
      (0 ≤ ε ∧ 0 < μMin ∧ μMin < μMax ∧ 1 < τ ∧ 0 < α ∧ 0 < b₁ ∧ 1 ≤ b₂ ∧
        0 < ϱ ∧ ϱ < 1 / 2 ∧ 0 < σ ∧ σ < 1 / 2 ∧ σ < ς ∧ ς ≤ 1 ∧ 0 < β ∧ β < 1) := by rfl

/-- Characterization of `PGiPNParam`. -/
@[simp]
theorem PGiPNParam_iff {ε μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} :
    PGiPNParam ε μMin μMax τ α b₁ b₂ ϱ σ ς β ↔
      0 ≤ ε ∧ 0 < μMin ∧ μMin < μMax ∧ 1 < τ ∧ 0 < α ∧ 0 < b₁ ∧ 1 ≤ b₂ ∧
        0 < ϱ ∧ ϱ < 1 / 2 ∧ 0 < σ ∧ σ < 1 / 2 ∧ σ < ς ∧ ς ≤ 1 ∧ 0 < β ∧ β < 1 := by
  rw [PGiPNParam_def]

/-- Step (1a) of Algorithm 2: `μ_k ∈ [μ_min, μ_max]` and `m_k` is the smallest nonnegative integer
such that the sufficient-decrease proximal gradient condition `\eqref{ls-PG}` (`main.tex:577-580`)
holds at `x̄^k`. -/
def IsPGLineSearchStep {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (μMin μMax τ α μk : ℝ) (mk : ℕ) (xk xBark : EuclideanSpace ℝ (Fin n)) : Prop :=
  let g := regFun B lam1 lam2 l u
  let F := objFun f B lam1 lam2 l u
  μk ∈ Set.Icc μMin μMax ∧
    xBark ∈ proxMap g (μk * τ ^ mk)⁻¹ (xk - (μk * τ ^ mk)⁻¹ • gradMap f xk) ∧
    F xBark ≤ F xk - (((α / 2) * ‖xk - xBark‖ ^ 2 : ℝ) : EReal) ∧
    ∀ m' < mk, ¬ ∃ z ∈ proxMap g (μk * τ ^ m')⁻¹ (xk - (μk * τ ^ m')⁻¹ • gradMap f xk),
      F z ≤ F xk - (((α / 2) * ‖xk - z‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `IsPGLineSearchStep`. -/
theorem isPGLineSearchStep_def {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (μMin μMax τ α μk : ℝ) (mk : ℕ) (xk xBark : EuclideanSpace ℝ (Fin n)) :
    IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α μk mk xk xBark =
      (μk ∈ Set.Icc μMin μMax ∧
        xBark ∈ proxMap (regFun B lam1 lam2 l u) (μk * τ ^ mk)⁻¹
          (xk - (μk * τ ^ mk)⁻¹ • gradMap f xk) ∧
        objFun f B lam1 lam2 l u xBark ≤
          objFun f B lam1 lam2 l u xk - (((α / 2) * ‖xk - xBark‖ ^ 2 : ℝ) : EReal) ∧
        ∀ m' < mk, ¬ ∃ z ∈ proxMap (regFun B lam1 lam2 l u) (μk * τ ^ m')⁻¹
          (xk - (μk * τ ^ m')⁻¹ • gradMap f xk),
          objFun f B lam1 lam2 l u z ≤
            objFun f B lam1 lam2 l u xk - (((α / 2) * ‖xk - z‖ ^ 2 : ℝ) : EReal)) := by rfl

/-- Step (2a) of Algorithm 2: `G_k ⪰ b₁ ‖μ̄_k (x^k - x̄^k)‖^σ I` and `y^k` satisfies
`\eqref{inexact-cond1}`–`\eqref{inexact-cond2}` (`main.tex:164-166`). -/
def IsInexactNewtonCond {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (b₁ σ ς μBar : ℝ) (xk xBark yk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  let PiSet := PiMap B l u xk
  let Θk := ThetaFun f PiSet xk Gk
  MatrixGeScalarId Gk (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) ∧
    Θk yk - Θk xk ≤ 0 ∧
    ∃ ζ ∈ VariationalAnalysis.innerLimitingSubdiff Θk yk,
      ‖ζ‖ ≤ (min μBar⁻¹ 1 / 2) * min ‖μBar • (xk - xBark)‖ (‖μBar • (xk - xBark)‖ ^ (1 + ς))

/-- Definitional unfolding of `IsInexactNewtonCond`. -/
theorem isInexactNewtonCond_def {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (b₁ σ ς μBar : ℝ) (xk xBark yk : EuclideanSpace ℝ (Fin n))
    (Gk : Matrix (Fin n) (Fin n) ℝ) :
    IsInexactNewtonCond f B l u b₁ σ ς μBar xk xBark yk Gk =
      (MatrixGeScalarId Gk (b₁ * ‖μBar • (xk - xBark)‖ ^ σ) ∧
        ThetaFun f (PiMap B l u xk) xk Gk yk - ThetaFun f (PiMap B l u xk) xk Gk xk ≤ 0 ∧
        ∃ ζ ∈ VariationalAnalysis.innerLimitingSubdiff (ThetaFun f (PiMap B l u xk) xk Gk) yk,
          ‖ζ‖ ≤ (min μBar⁻¹ 1 / 2) *
            min ‖μBar • (xk - xBark)‖ (‖μBar • (xk - xBark)‖ ^ (1 + ς))) := by rfl

/-- Step (2b) of Algorithm 2: `d^k = y^k - x^k` and `t_k` is the smallest nonnegative integer
satisfying the Armijo line-search condition `\eqref{ls-NT}` (`main.tex:593-595`). -/
def IsNewtonLineSearchStep {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ϱ β : ℝ) (tk : ℕ) (xk yk dk : EuclideanSpace ℝ (Fin n)) : Prop :=
  dk = yk - xk ∧
    f (xk + (β ^ tk) • dk) ≤ f xk + ϱ * (β ^ tk) * ⟪gradMap f xk, dk⟫_ℝ ∧
    ∀ t' < tk, ¬ (f (xk + (β ^ t') • dk) ≤ f xk + ϱ * (β ^ t') * ⟪gradMap f xk, dk⟫_ℝ)

/-- Definitional unfolding of `IsNewtonLineSearchStep`. -/
theorem isNewtonLineSearchStep_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ϱ β : ℝ) (tk : ℕ) (xk yk dk : EuclideanSpace ℝ (Fin n)) :
    IsNewtonLineSearchStep f ϱ β tk xk yk dk =
      (dk = yk - xk ∧
        f (xk + (β ^ tk) • dk) ≤ f xk + ϱ * (β ^ tk) * ⟪gradMap f xk, dk⟫_ℝ ∧
        ∀ t' < tk, ¬ (f (xk + (β ^ t') • dk) ≤
          f xk + ϱ * (β ^ t') * ⟪gradMap f xk, dk⟫_ℝ)) := by rfl

/-- Full non-terminating PGiPN iteration sequence (`x^k ≠ x̄^k` for all `k`, as assumed in
Section 5 of `main.tex` under `ε = 0`, where stopping in finite steps already yields an
`L`-stationary point). -/
def IsPGiPNSeq {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ)
    (x xBar y d : ℕ → EuclideanSpace ℝ (Fin n))
    (μ μBar αSeq : ℕ → ℝ) (m t : ℕ → ℕ) (G : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  PGiPNParam 0 μMin μMax τ α b₁ b₂ ϱ σ ς β ∧
    x 0 ∈ boxSet l u ∧
    ∀ k : ℕ,
      IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α (μ k) (m k) (x k) (xBar k) ∧
      μBar k = μ k * τ ^ m k ∧
      x k ≠ xBar k ∧
      (SwitchCond B (x k) (xBar k) →
        IsInexactNewtonCond f B l u b₁ σ ς (μBar k) (x k) (xBar k) (y k) (G k) ∧
        IsNewtonLineSearchStep f ϱ β (t k) (x k) (y k) (d k) ∧
        αSeq k = β ^ t k ∧
        x (k + 1) = x k + αSeq k • d k) ∧
      (¬ SwitchCond B (x k) (xBar k) → x (k + 1) = xBar k)

/-- Definitional unfolding of `IsPGiPNSeq`. -/
theorem isPGiPNSeq_def {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ)
    (x xBar y d : ℕ → EuclideanSpace ℝ (Fin n))
    (μ μBar αSeq : ℕ → ℝ) (m t : ℕ → ℕ) (G : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β x xBar y d μ μBar αSeq m t G =
      (PGiPNParam 0 μMin μMax τ α b₁ b₂ ϱ σ ς β ∧
        x 0 ∈ boxSet l u ∧
        ∀ k : ℕ,
          IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α (μ k) (m k) (x k) (xBar k) ∧
          μBar k = μ k * τ ^ m k ∧
          x k ≠ xBar k ∧
          (SwitchCond B (x k) (xBar k) →
            IsInexactNewtonCond f B l u b₁ σ ς (μBar k) (x k) (xBar k) (y k) (G k) ∧
            IsNewtonLineSearchStep f ϱ β (t k) (x k) (y k) (d k) ∧
            αSeq k = β ^ t k ∧
            x (k + 1) = x k + αSeq k • d k) ∧
          (¬ SwitchCond B (x k) (xBar k) → x (k + 1) = xBar k)) := by rfl

end AlgorithmDefinitions

end Papers.arxiv_2312_15718
