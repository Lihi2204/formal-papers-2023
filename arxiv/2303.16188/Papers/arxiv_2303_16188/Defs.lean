module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse

/-!
# Preliminaries, Problem Assumptions, and Hessian Bounds

This module formalizes Section 2 (Preliminaries) and the local gradient norm (Newton decrement)
from Section 4 of Chengchang Liu, Cheng Chen, and Luo Luo, *Symmetric Rank-$k$ Methods*,
`arXiv:2303.16188v7`.

## Main declarations

- **Hessian matrix, weighted norms, and Newton decrement**:
  - `Papers.arxiv_2303_16188.hessianMatrix`: the $d \times d$ Hessian matrix $\nabla^2 f(x)$ of
    $f : \mathbb{R}^d \to \mathbb{R}$ on `EuclideanSpace ℝ (Fin d)`, together with symmetry
    (`isSymm_hessianMatrix`, `isHermitian_hessianMatrix`) and gradient Fréchet derivative
    (`hasFDerivAt_gradient_hessianMatrix`).
  - `Papers.arxiv_2303_16188.weightedNorm`, `Papers.arxiv_2303_16188.localNorm`,
    `Papers.arxiv_2303_16188.newtonDecrement`: weighted norm $\|v\|_A = (v^\top A v)^{1/2}$,
    local Hessian norm $\|v\|_z = \|v\|_{\nabla^2 f(z)}$, and Newton decrement
    $\lambda(x) = \sqrt{\nabla f(x)^\top (\nabla^2 f(x))^{-1} \nabla f(x)}$.
- **Greedy coordinate selector**:
  - `Papers.arxiv_2303_16188.greedyCoordIndex`, `Papers.arxiv_2303_16188.greedyCoordMatrix`:
    the $d \times k$ coordinate selection matrix $E_k(A) = [e_{i_1}; \dots; e_{i_k}]$ selecting
    the indices of the $k$ largest diagonal entries of $A$, with column-orthonormality for
    $k \le d$ (`transpose_mul_greedyCoordMatrix`) and invertibility at $k = d$
    (`isUnit_greedyCoordMatrix_self`).
- **Divergence measures**:
  - `Papers.arxiv_2303_16188.srkMeasure`: $\tau_A(G) = \mathrm{tr}(G - A)$.
  - `Papers.arxiv_2303_16188.bfgsMeasure`: $\sigma_A(G) = \mathrm{tr}(A^{-1}(G - A))$.
- **Assumptions and Section 2 propositions**:
  - `Papers.arxiv_2303_16188.IsLSmooth` (Assumption 2.1),
    `Papers.arxiv_2303_16188.IsMuStronglyConvex` (Assumption 2.2),
    `Papers.arxiv_2303_16188.condNumber` ($\varkappa = L / \mu$),
    `Papers.arxiv_2303_16188.IsStronglySelfConcordant` (Assumption 2.4),
    `Papers.arxiv_2303_16188.IsLipschitzHessian`.
  - `Papers.arxiv_2303_16188.hessianMatrix_ge_smul_one` and
    `Papers.arxiv_2303_16188.hessianMatrix_bounds` (Proposition 2.3:
    $\mu I_d \preceq \nabla^2 f(x) \preceq L I_d$).
  - `Papers.arxiv_2303_16188.isStronglySelfConcordant_of_lipschitzHessian` (Proposition 2.5:
    $L_2$-Lipschitz Hessian implies $M$-strong self-concordance with $M = L_2 / \mu^{3/2}$).

## Source correspondence

- Section 2 (`symmetric-rank-k-preprint.tex`, lines 453–520):
  - Notation and $E_k(A)$ (lines 455–466): `hessianMatrix`, `weightedNorm`,
    `localNorm`, `greedyCoordIndex`, `greedyCoordMatrix`.
  - Assumption 2.1 (`\label{ass:smooth}`, lines 469–473): `IsLSmooth`.
  - Assumption 2.2 (`\label{ass:strongconvex}`, lines 474–488): `IsMuStronglyConvex`, `condNumber`.
  - Proposition 2.3 (lines 490–496): `hessianMatrix_bounds`.
  - Assumption 2.4 (`\label{ass:strongself}`, lines 498–510): `IsStronglySelfConcordant`.
  - Proposition 2.5 (lines 514–520): `isStronglySelfConcordant_of_lipschitzHessian`.
- Section 3 (`symmetric-rank-k-preprint.tex`, lines 569–574): `srkMeasure`.
- Section 4 (`symmetric-rank-k-preprint.tex`, lines 768–771): `newtonDecrement`.
- Section 5 (`symmetric-rank-k-preprint.tex`, lines 995–1000): `bfgsMeasure`.
-/

public section

noncomputable section

open Matrix InnerProductSpace Filter Topology
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2303_16188

/-! ### 1. Hessian Matrix and Gradient Fréchet Derivative -/

/-- The `d × d` Hessian matrix `∇²f(x)` of `f : EuclideanSpace ℝ (Fin d) → ℝ` at `x`, with
`(i, j)`-entry `fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)`. -/
def hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix f x = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) := by
  rw [hessianMatrix]

@[simp]
theorem hessianMatrix_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) := by
  simp [hessianMatrix]

private lemma euclidean_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

/-- Bilinear representation of the second Fréchet derivative via `hessianMatrix`:
`fderiv ℝ (fderiv ℝ f) x u v = v.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ u.ofLp)`. -/
theorem fderiv_fderiv_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ f) x u v = v.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ u.ofLp) := by
  let L := fderiv ℝ (fderiv ℝ f) x
  change L u v = _
  conv_lhs => rw [euclidean_eq_sum_single u, euclidean_eq_sum_single v]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, mulVec, dotProduct,
    hessianMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (v.ofLp i * ·) ?_
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Inner-product representation of `toEuclideanCLM (hessianMatrix f x)` against the second
Fréchet derivative. -/
theorem inner_toEuclideanCLM_hessianMatrix {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u) v =
      fderiv ℝ (fderiv ℝ f) x u v := by
  rw [fderiv_fderiv_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- Symmetry of `hessianMatrix f x` whenever `f` is differentiable everywhere and `fderiv ℝ f` is
differentiable at `x`. -/
theorem isSymm_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : Differentiable ℝ f)
    (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) :
    (hessianMatrix f x).IsSymm := by
  ext i j
  simp only [transpose_apply, hessianMatrix_apply]
  exact second_derivative_symmetric (fun y ↦ (hf y).hasFDerivAt) h2f.hasFDerivAt _ _

/-- Hermitianness of `hessianMatrix f x` (symmetry over `ℝ`) for twice-differentiable `f`. -/
theorem isHermitian_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : Differentiable ℝ f)
    (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) :
    (hessianMatrix f x).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix hf h2f)

/-- The Fréchet derivative of `gradient f` at `x` is `toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x)`
whenever `fderiv ℝ f` is differentiable at `x`. -/
theorem hasFDerivAt_gradient_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) :
    HasFDerivAt (gradient f) (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  let D : StrongDual ℝ E →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearMap
  have hgrad_eq : gradient f = D ∘ fderiv ℝ f := rfl
  have hcomp : HasFDerivAt (gradient f) (D.comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    rw [hgrad_eq]
    exact D.hasFDerivAt.comp x h2f.hasFDerivAt
  convert hcomp using 1
  ext u : 1
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_toEuclideanCLM_hessianMatrix]
  change fderiv ℝ (fderiv ℝ f) x u v = inner ℝ ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x u)) v
  rw [toDual_symm_apply]

/-! ### 2. Weighted Norms, Local Norms, Newton Decrement, and Divergence Measures -/

/-- Weighted vector norm `‖v‖_A = √(vᵀ A v)` on `EuclideanSpace ℝ (Fin d)` associated with a
`d × d` real matrix `A`. -/
def weightedNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  √(v.ofLp ⬝ᵥ (A *ᵥ v.ofLp))

/-- Definitional unfolding of `weightedNorm`. -/
theorem weightedNorm_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm A v = √(v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) := by
  rw [weightedNorm]

@[simp]
theorem weightedNorm_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ weightedNorm A v := by
  rw [weightedNorm]
  exact Real.sqrt_nonneg _

@[simp]
theorem weightedNorm_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    weightedNorm A 0 = 0 := by
  simp [weightedNorm]

@[simp]
theorem weightedNorm_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm A (-v) = weightedNorm A v := by
  simp [weightedNorm, mulVec_neg, dotProduct_neg]

theorem weightedNorm_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm A (c • v) = |c| * weightedNorm A v := by
  have heq : (c • v).ofLp ⬝ᵥ (A *ᵥ (c • v).ofLp) =
      c ^ 2 * (v.ofLp ⬝ᵥ (A *ᵥ v.ofLp)) := by
    change (c • v.ofLp) ⬝ᵥ (A *ᵥ (c • v.ofLp)) = _
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [weightedNorm, weightedNorm, heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp]
theorem weightedNorm_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm (1 : Matrix (Fin d) (Fin d) ℝ) v = ‖v‖ := by
  have hsq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [weightedNorm, one_mulVec, hsq, Real.sqrt_sq (norm_nonneg v)]

theorem sq_weightedNorm_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm A v ^ 2 = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [weightedNorm]
  exact Real.sq_sqrt (by simpa using hA.dotProduct_mulVec_nonneg v.ofLp)

/-- Representation of `weightedNorm A v` via the positive-semidefinite square root `CFC.sqrt A`:
`weightedNorm A v = ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) v‖`. -/
theorem weightedNorm_eq_norm_sqrt {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm A v = ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) v‖ := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  have hS_symm : Sᵀ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm.eq
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hsq : ‖toEuclideanCLM (𝕜 := ℝ) S v‖ ^ 2 = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ofLp_toEuclideanCLM, star_trivial]
    rw [dotProduct_mulVec, ← mulVec_transpose, hS_symm, mulVec_mulVec, hSS, dotProduct_comm]
  rw [weightedNorm, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for `weightedNorm A` when `A` is positive semidefinite. -/
theorem weightedNorm_add_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm A (u + v) ≤ weightedNorm A u + weightedNorm A v := by
  simp only [weightedNorm_eq_norm_sqrt hA, map_add]
  exact norm_add_le _ _

/-- Loewner monotonicity of `weightedNorm`: if `A ≤ B`, then
`weightedNorm A v ≤ weightedNorm B v`. -/
theorem weightedNorm_mono {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hAB : A ≤ B) (v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm A v ≤ weightedNorm B v := by
  rw [weightedNorm, weightedNorm]
  refine Real.sqrt_le_sqrt ?_
  have hdiff : 0 ≤ v.ofLp ⬝ᵥ ((B - A) *ᵥ v.ofLp) := by
    simpa using (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg v.ofLp
  rw [sub_mulVec, dotProduct_sub] at hdiff
  linarith

theorem weightedNorm_smul_matrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (v : EuclideanSpace ℝ (Fin d)) :
    weightedNorm (c • A) v = √c * weightedNorm A v := by
  rw [weightedNorm, weightedNorm, smul_mulVec, dotProduct_smul, smul_eq_mul, Real.sqrt_mul hc]

/-- Local Hessian norm `‖v‖_z = ‖v‖_{∇²f(z)}` at a reference point `z`. -/
def localNorm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  weightedNorm (hessianMatrix f z) v

theorem localNorm_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) :
    localNorm f z v = weightedNorm (hessianMatrix f z) v := by
  rw [localNorm]

@[simp]
theorem localNorm_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ localNorm f z v := by
  rw [localNorm]
  exact weightedNorm_nonneg _ _

@[simp]
theorem localNorm_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    localNorm f z 0 = 0 := by
  rw [localNorm, weightedNorm_zero]

@[simp]
theorem localNorm_neg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z v : EuclideanSpace ℝ (Fin d)) :
    localNorm f z (-v) = localNorm f z v := by
  rw [localNorm, localNorm, weightedNorm_neg]

theorem localNorm_sub_comm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z x y : EuclideanSpace ℝ (Fin d)) :
    localNorm f z (x - y) = localNorm f z (y - x) := by
  rw [← neg_sub, localNorm_neg]

/-- Local gradient norm (Newton decrement) `λ(x) = √(∇f(x)ᵀ (∇²f(x))⁻¹ ∇f(x))`. -/
def newtonDecrement {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  weightedNorm (hessianMatrix f x)⁻¹ (gradient f x)

theorem newtonDecrement_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonDecrement f x = weightedNorm (hessianMatrix f x)⁻¹ (gradient f x) := by
  rw [newtonDecrement]

@[simp]
theorem newtonDecrement_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ newtonDecrement f x := by
  rw [newtonDecrement]
  exact weightedNorm_nonneg _ _

/-- The `SR-k` trace approximation measure `τ_A(G) = tr(G - A)`. -/
def srkMeasure {d : ℕ} (A G : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (G - A).trace

theorem srkMeasure_def {d : ℕ} (A G : Matrix (Fin d) (Fin d) ℝ) :
    srkMeasure A G = (G - A).trace := by
  rw [srkMeasure]

@[simp]
theorem srkMeasure_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    srkMeasure A A = 0 := by simp [srkMeasure]

/-- The block BFGS/DFP relative trace measure `σ_A(G) = tr(A⁻¹ * (G - A))`. -/
def bfgsMeasure {d : ℕ} (A G : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (A⁻¹ * (G - A)).trace

theorem bfgsMeasure_def {d : ℕ} (A G : Matrix (Fin d) (Fin d) ℝ) :
    bfgsMeasure A G = (A⁻¹ * (G - A)).trace := by
  rw [bfgsMeasure]

@[simp]
theorem bfgsMeasure_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    bfgsMeasure A A = 0 := by simp [bfgsMeasure]

/-! ### 3. Greedy Coordinate Selection Matrix `E_k(A)` -/

/-- Index `i_j : Fin d` of the `(j + 1)`-st largest diagonal entry of `A : Matrix (Fin d) (Fin d) ℝ`
(ordered by `Tuple.sortDesc A.diag`). -/
def greedyCoordIndex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) : Fin d :=
  Tuple.sortDesc A.diag j

theorem antitone_diag_greedyCoordIndex {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Antitone (fun j : Fin d ↦ A (greedyCoordIndex A j) (greedyCoordIndex A j)) :=
  Tuple.antitone_sortDesc A.diag

/-- Greedy coordinate selection matrix `E_k(A) = [e_{i_1}; ...; e_{i_k}] ∈ ℝ^{d × k}`
(`symmetric-rank-k-preprint.tex:461,466`), whose `j`-th column is the standard basis vector
for the `(j + 1)`-st largest diagonal entry of `A` whenever `j < d` (and `0` if `d ≤ j`). -/
def greedyCoordMatrix {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if h : j.val < d then
      if i = greedyCoordIndex A ⟨j.val, h⟩ then 1 else 0
    else 0

theorem greedyCoordMatrix_def {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    greedyCoordMatrix k A = Matrix.of fun i j ↦
      if h : j.val < d then
        if i = greedyCoordIndex A ⟨j.val, h⟩ then 1 else 0
      else 0 := by
  rw [greedyCoordMatrix]

theorem greedyCoordMatrix_apply_of_le {d k : ℕ} (hkd : k ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (j : Fin k) :
    greedyCoordMatrix k A i j =
      if i = greedyCoordIndex A (Fin.castLE hkd j) then 1 else 0 := by
  have hj : j.val < d := lt_of_lt_of_le j.isLt hkd
  simp [greedyCoordMatrix, hj, Fin.castLE]

/-- For `k ≤ d`, `E_k(A)` is column-orthonormal: `(E_k(A))ᵀ * E_k(A) = 1`. -/
theorem transpose_mul_greedyCoordMatrix {d k : ℕ} (hkd : k ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    (greedyCoordMatrix k A)ᵀ * greedyCoordMatrix k A = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [transpose_apply, greedyCoordMatrix_apply_of_le hkd]
  by_cases hab : a = b
  · subst hab
    simp
  · have hinj : greedyCoordIndex A (Fin.castLE hkd a) ≠
        greedyCoordIndex A (Fin.castLE hkd b) := by
      intro heq
      have hcast : Fin.castLE hkd a = Fin.castLE hkd b :=
        (Tuple.sortDesc A.diag).injective heq
      exact hab (Fin.castLE_injective hkd hcast)
    rw [Matrix.one_apply_ne hab]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i = greedyCoordIndex A (Fin.castLE hkd a)
    · subst hia
      simp [hinj]
    · simp [hia]

/-- At full block size `k = d`, `E_d(A)` is a permutation matrix and hence invertible (`IsUnit`). -/
theorem isUnit_greedyCoordMatrix_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (greedyCoordMatrix d A) := by
  have hortho : (greedyCoordMatrix d A)ᵀ * greedyCoordMatrix d A = 1 :=
    transpose_mul_greedyCoordMatrix le_rfl A
  have hdet : (greedyCoordMatrix d A).det * (greedyCoordMatrix d A).det = 1 := by
    have h1 := congrArg Matrix.det hortho
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
  intro h0
  rw [h0, mul_zero] at hdet
  exact zero_ne_one hdet

/-- Diagonal compression trace of `E_k(R)` for `k ≤ d`:
`((E_k(R))ᵀ * R * E_k(R)).trace` equals the sum of the `k` largest diagonal entries of `R`. -/
theorem trace_transpose_mul_greedyCoordMatrix_eq {d k : ℕ} (hkd : k ≤ d)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    ((greedyCoordMatrix k R)ᵀ * R * greedyCoordMatrix k R).trace =
      ∑ j : Fin k, R (greedyCoordIndex R (Fin.castLE hkd j))
        (greedyCoordIndex R (Fin.castLE hkd j)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply,
    greedyCoordMatrix_apply_of_le hkd]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- **Greedy coordinate trace bound (Lemma 3.4(b)).**
For any `k ≤ d` and any matrix `R : Matrix (Fin d) (Fin d) ℝ`, setting `U = greedyCoordMatrix k R`
gives `((k : ℝ) / (d : ℝ)) * R.trace ≤ (Uᵀ * R * U).trace`. -/
theorem trace_transpose_mul_greedyCoordMatrix_ge {d k : ℕ} (hkd : k ≤ d)
    (R : Matrix (Fin d) (Fin d) ℝ) :
    ((k : ℝ) / (d : ℝ)) * R.trace ≤
      ((greedyCoordMatrix k R)ᵀ * R * greedyCoordMatrix k R).trace := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [trace_transpose_mul_greedyCoordMatrix_eq hkd]
    simp
  have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hkd
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  rw [trace_transpose_mul_greedyCoordMatrix_eq hkd, div_mul_eq_mul_div,
    div_le_iff₀ hd_real_pos]
  let r : Fin d → ℝ := fun idx ↦ R (greedyCoordIndex R idx) (greedyCoordIndex R idx)
  have hant : Antitone r := antitone_diag_greedyCoordIndex R
  have htr_eq : R.trace = ∑ idx : Fin d, r idx := by
    simp only [Matrix.trace, Matrix.diag_apply, r, greedyCoordIndex]
    exact (Equiv.sum_comp (Tuple.sortDesc R.diag) (fun i ↦ R i i)).symm
  rw [htr_eq]
  have hcast_sum : ∑ j : Fin k, r (Fin.castLE hkd j) =
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin d ↦ idx.val < k), r idx := by
    refine Finset.sum_bij (fun (j : Fin k) _ ↦ Fin.castLE hkd j) ?_ ?_ ?_ ?_
    · intro j _
      simp [Fin.castLE]
    · intro j₁ _ j₂ _ h
      exact Fin.castLE_injective hkd h
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      exact ⟨⟨idx.val, hidx⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  rw [hcast_sum]
  let S_hi := Finset.univ.filter (fun idx : Fin d ↦ idx.val < k)
  let S_lo := Finset.univ.filter (fun idx : Fin d ↦ ¬ idx.val < k)
  have hdisj : Disjoint S_hi S_lo :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : S_hi ∪ S_lo = Finset.univ := by
    ext idx
    simp only [S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact em _
  have hcard_hi : S_hi.card = k := by
    have hbij : S_hi.card = Fintype.card (Fin k) := by
      refine Finset.card_bij (fun idx hidx ↦ ⟨idx.val, (Finset.mem_filter.mp hidx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) ?_
      intro j _
      exact ⟨Fin.castLE hkd j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    simpa using hbij
  have hcard_lo : S_lo.card = d - k := by
    have htot := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_hi] at htot
    omega
  let pivot : Fin d := ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hk_pos zero_lt_one) hkd⟩
  have hhi_ge : ∀ idx ∈ S_hi, r pivot ≤ r idx := by
    intro idx hidx
    have hlt : idx.val < k := (Finset.mem_filter.mp hidx).2
    exact hant (Fin.mk_le_mk.mpr (by omega))
  have hlo_le : ∀ idx ∈ S_lo, r idx ≤ r pivot := by
    intro idx hidx
    have hge : ¬ idx.val < k := (Finset.mem_filter.mp hidx).2
    exact hant (Fin.mk_le_mk.mpr (by omega))
  have hsum_hi_ge : (k : ℝ) * r pivot ≤ ∑ idx ∈ S_hi, r idx := by
    calc (k : ℝ) * r pivot
        = ∑ _idx ∈ S_hi, r pivot := by simp [hcard_hi]
      _ ≤ ∑ idx ∈ S_hi, r idx := Finset.sum_le_sum hhi_ge
  have hsum_lo_le : ∑ idx ∈ S_lo, r idx ≤ ((d - k : ℕ) : ℝ) * r pivot := by
    calc ∑ idx ∈ S_lo, r idx
        ≤ ∑ _idx ∈ S_lo, r pivot := Finset.sum_le_sum hlo_le
      _ = ((d - k : ℕ) : ℝ) * r pivot := by simp [hcard_lo]
  have hsplit : ∑ idx : Fin d, r idx = (∑ idx ∈ S_hi, r idx) + ∑ idx ∈ S_lo, r idx := by
    rw [← hunion, Finset.sum_union hdisj]
  have hd_split : (d : ℝ) = (k : ℝ) + ((d - k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hkd).symm
  rw [hsplit, hd_split]
  nlinarith

/-! ### 4. Problem Assumptions and Section 2 Propositions -/

/-- **Assumption 2.1.** `f : EuclideanSpace ℝ (Fin d) → ℝ` is `L`-smooth:
`f` is differentiable, `0 ≤ L`, and `‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖` for all `x, y`. -/
def IsLSmooth {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  Differentiable ℝ f ∧ 0 ≤ L ∧
    ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

theorem isLSmooth_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} :
    IsLSmooth f L ↔ Differentiable ℝ f ∧ 0 ≤ L ∧
      ∀ x y : EuclideanSpace ℝ (Fin d), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

theorem IsLSmooth.differentiable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (h : IsLSmooth f L) : Differentiable ℝ f := h.1

theorem IsLSmooth.nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (h : IsLSmooth f L) : 0 ≤ L := h.2.1

theorem IsLSmooth.norm_gradient_sub_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    (h : IsLSmooth f L) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := h.2.2 x y

/-- **Assumption 2.2.** `f : EuclideanSpace ℝ (Fin d) → ℝ` is
`μ`-strongly convex with `0 < μ` (`StrongConvexOn Set.univ μ f`, matching the `μ / 2 * ‖x - y‖²`
normalization of `symmetric-rank-k-preprint.tex:478`). -/
def IsMuStronglyConvex {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ StrongConvexOn Set.univ μ f

theorem isMuStronglyConvex_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ} :
    IsMuStronglyConvex f μ ↔ 0 < μ ∧ StrongConvexOn Set.univ μ f :=
  Iff.rfl

theorem IsMuStronglyConvex.pos {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (h : IsMuStronglyConvex f μ) : 0 < μ := h.1

theorem IsMuStronglyConvex.strongConvexOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (h : IsMuStronglyConvex f μ) : StrongConvexOn Set.univ μ f := h.2

/-- Condition number `ϰ = L / μ` (`symmetric-rank-k-preprint.tex:488`). -/
def condNumber (L μ : ℝ) : ℝ := L / μ

theorem condNumber_def (L μ : ℝ) : condNumber L μ = L / μ := by
  rw [condNumber]

/-- **Assumption 2.4.** `f : EuclideanSpace ℝ (Fin d) → ℝ` is
`M`-strongly self-concordant: `0 ≤ M` and
`∇²f(y) - ∇²f(x) ≤ (M * ‖y - x‖_z) • ∇²f(w)` in the Loewner order for all `x, y, w, z`. -/
def IsStronglySelfConcordant {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ x y w z : EuclideanSpace ℝ (Fin d),
    hessianMatrix f y - hessianMatrix f x ≤
      (M * localNorm f z (y - x)) • hessianMatrix f w

theorem isStronglySelfConcordant_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} :
    IsStronglySelfConcordant f M ↔
      0 ≤ M ∧ ∀ x y w z : EuclideanSpace ℝ (Fin d),
        hessianMatrix f y - hessianMatrix f x ≤
          (M * localNorm f z (y - x)) • hessianMatrix f w :=
  Iff.rfl

theorem IsStronglySelfConcordant.nonneg {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (h : IsStronglySelfConcordant f M) : 0 ≤ M := h.1

theorem IsStronglySelfConcordant.hessian_sub_le {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (h : IsStronglySelfConcordant f M) (x y w z : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix f y - hessianMatrix f x ≤
      (M * localNorm f z (y - x)) • hessianMatrix f w := h.2 x y w z

/-- `L₂`-Lipschitz Hessian (`symmetric-rank-k-preprint.tex:515–518`): `0 ≤ L₂` and
`‖hessianMatrix f x - hessianMatrix f y‖ ≤ L₂ * ‖x - y‖` in the spectral (`L²` operator) norm. -/
def IsLipschitzHessian {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L₂ : ℝ) : Prop :=
  0 ≤ L₂ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
    ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L₂ * ‖x - y‖

theorem isLipschitzHessian_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L₂ : ℝ} :
    IsLipschitzHessian f L₂ ↔
      0 ≤ L₂ ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L₂ * ‖x - y‖ :=
  Iff.rfl

/-- First-order monotonicity inequality for differentiable `μ`-strongly convex functions:
`μ * ‖y - x‖ ^ 2 ≤ inner ℝ (gradient f y - gradient f x) (y - x)`. -/
theorem inner_gradient_sub_ge_of_stronglyConvex {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : ℝ} (hf : Differentiable ℝ f) (hμ : IsMuStronglyConvex f μ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    μ * ‖y - x‖ ^ 2 ≤ inner ℝ (gradient f y - gradient f x) (y - x) := by
  have hlower (a b : EuclideanSpace ℝ (Fin d)) :
      inner ℝ (gradient f a) (b - a) + μ / 2 * ‖b - a‖ ^ 2 ≤ f b - f a := by
    have hconv := hμ.strongConvexOn.2 (Set.mem_univ b) (Set.mem_univ a)
    let φ : ℝ → ℝ := fun t ↦ (f (a + t • (b - a)) - f a) / t + (1 - t) * (μ / 2) * ‖b - a‖ ^ 2
    have hle_fb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t ≤ f b - f a := by
      intro t ⟨ht0, ht1⟩
      have h1t : 0 ≤ 1 - t := by linarith
      have hcomb : t • b + (1 - t) • a = a + t • (b - a) := by
        ext i
        simp
        ring
      have hineq := hconv ht0.le h1t (by ring)
      rw [hcomb] at hineq
      dsimp only [φ, smul_eq_mul] at hineq ⊢
      have hnum : f (a + t • (b - a)) - f a ≤
          (f b - f a - (1 - t) * (μ / 2) * ‖b - a‖ ^ 2) * t := by nlinarith
      have hdiv : (f (a + t • (b - a)) - f a) / t ≤
          f b - f a - (1 - t) * (μ / 2) * ‖b - a‖ ^ 2 := (div_le_iff₀ ht0).mpr hnum
      linarith
    have hhas : HasDerivAt (fun t : ℝ ↦ f (a + t • (b - a)))
        (inner ℝ (gradient f a) (b - a)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b - a)).const_add a
      have hfa : HasFDerivAt f (fderiv ℝ f a) (a + (0 : ℝ) • (b - a)) := by
        simpa using (hf a).hasFDerivAt
      have hd := hfa.comp_hasDerivAt (0 : ℝ) hlin
      have hgrad_inner : fderiv ℝ f a (b - a) = inner ℝ (gradient f a) (b - a) := by
        change fderiv ℝ f a (b - a) =
          inner ℝ ((toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f a)) (b - a)
        rw [toDual_symm_apply]
      rwa [hgrad_inner] at hd
    have hslope : Tendsto (fun t : ℝ ↦ (f (a + t • (b - a)) - f a) / t) (𝓝[>] 0)
        (𝓝 (inner ℝ (gradient f a) (b - a))) := by
      have hd := hhas.tendsto_slope_zero_right
      simpa [smul_eq_mul, inv_mul_eq_div] using hd
    have hrem : Tendsto (fun t : ℝ ↦ (1 - t) * (μ / 2) * ‖b - a‖ ^ 2) (𝓝[>] 0)
        (𝓝 (μ / 2 * ‖b - a‖ ^ 2)) := by
      have hc : Continuous (fun t : ℝ ↦ (1 - t) * (μ / 2) * ‖b - a‖ ^ 2) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hφ_tend : Tendsto φ (𝓝[>] 0)
        (𝓝 (inner ℝ (gradient f a) (b - a) + μ / 2 * ‖b - a‖ ^ 2)) := hslope.add hrem
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t ≤ f b - f a := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact hle_fb t ht
    exact le_of_tendsto hφ_tend hev
  have h1 := hlower x y
  have h2 := hlower y x
  have hnorm_symm : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
  rw [hnorm_symm] at h2
  have hinner_add : inner ℝ (gradient f y - gradient f x) (y - x) =
      -inner ℝ (gradient f x) (y - x) - inner ℝ (gradient f y) (x - y) := by
    rw [inner_sub_left, ← neg_sub y x, inner_neg_right]
    ring
  linarith

/-- Lower Loewner bound `μ • 1 ≤ ∇²f(x)` for any differentiable `μ`-strongly convex function whose
second Fréchet derivative exists at `x`. -/
theorem hessianMatrix_ge_smul_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : Differentiable ℝ f) (hμ : IsMuStronglyConvex f μ)
    (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) :
    μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix f x := by
  rw [Matrix.le_iff]
  have hherm : (hessianMatrix f x - μ • 1).IsHermitian :=
    (isHermitian_hessianMatrix hf h2f).sub (by simp [Matrix.IsHermitian])
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  simp only [star_trivial]
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hhas : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • u))
      (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hg : HasFDerivAt (gradient f) (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x))
        (x + (0 : ℝ) • u) := by
      simpa using hasFDerivAt_gradient_hessianMatrix h2f
    exact hg.comp_hasDerivAt (0 : ℝ) hlin
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient f (x + t • u) - gradient f x)) (𝓝[>] 0)
      (𝓝 (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u)) := by
    simpa only [zero_add, zero_smul, add_zero] using hhas.tendsto_slope_zero_right
  have htend : Tendsto (fun t : ℝ ↦ inner ℝ (t⁻¹ • (gradient f (x + t • u) - gradient f x)) u)
      (𝓝[>] 0) (𝓝 (inner ℝ (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u) u)) :=
    hslope.inner tendsto_const_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      μ * ‖u‖ ^ 2 ≤ inner ℝ (t⁻¹ • (gradient f (x + t • u) - gradient f x)) u := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmono := inner_gradient_sub_ge_of_stronglyConvex hf hμ x (x + t • u)
    have hsub : x + t • u - x = t • u := add_sub_cancel_left x (t • u)
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.le, mul_pow, inner_smul_right] at hmono
    rw [inner_smul_left]
    simp only [conj_trivial]
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hdiv : μ * ‖u‖ ^ 2 ≤
        (t * inner ℝ (gradient f (x + t • u) - gradient f x) u) / t ^ 2 := by
      rw [le_div_iff₀ ht2]
      linarith
    calc μ * ‖u‖ ^ 2
        ≤ (t * inner ℝ (gradient f (x + t • u) - gradient f x) u) / t ^ 2 := hdiv
      _ = t⁻¹ * inner ℝ (gradient f (x + t • u) - gradient f x) u := by
          field_simp [ht.ne']
  have hlim : μ * ‖u‖ ^ 2 ≤ inner ℝ (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u) u :=
    ge_of_tendsto htend hev
  have hu_norm : ‖u‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [u]
  have hu_hess : inner ℝ (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u) u =
      v ⬝ᵥ (hessianMatrix f x *ᵥ v) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [u]
  rw [hu_norm, hu_hess] at hlim
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

/-- Positive definiteness of `hessianMatrix f x` under `IsMuStronglyConvex f μ`. -/
theorem posDef_hessianMatrix {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : Differentiable ℝ f) (hμ : IsMuStronglyConvex f μ)
    (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) :
    (hessianMatrix f x).PosDef := by
  have hge := hessianMatrix_ge_smul_one hf hμ h2f
  have hmu_pd : (μ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hμ.pos
  simpa only [add_sub_cancel] using hmu_pd.add_posSemidef (Matrix.le_iff.mp hge)

/-- Upper Loewner bound `∇²f(x) ≤ L • 1` for an `L`-smooth function whose second Fréchet
derivative exists at `x`. -/
theorem hessianMatrix_le_smul_one {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hL : IsLSmooth f L)
    (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) :
    hessianMatrix f x ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [Matrix.le_iff]
  have hherm : (L • (1 : Matrix (Fin d) (Fin d) ℝ) - hessianMatrix f x).IsHermitian :=
    (by simp [Matrix.IsHermitian] : (L • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian).sub
      (isHermitian_hessianMatrix hL.differentiable h2f)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  simp only [star_trivial]
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hhas : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • u))
      (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
    have hg : HasFDerivAt (gradient f) (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x))
        (x + (0 : ℝ) • u) := by
      simpa using hasFDerivAt_gradient_hessianMatrix h2f
    exact hg.comp_hasDerivAt (0 : ℝ) hlin
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient f (x + t • u) - gradient f x)) (𝓝[>] 0)
      (𝓝 (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u)) := by
    simpa only [zero_add, zero_smul, add_zero] using hhas.tendsto_slope_zero_right
  have htend : Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient f (x + t • u) - gradient f x)‖)
      (𝓝[>] 0) (𝓝 ‖toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u‖) :=
    hslope.norm
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖t⁻¹ • (gradient f (x + t • u) - gradient f x)‖ ≤ L * ‖u‖ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht]
    have hlip := hL.norm_gradient_sub_le (x + t • u) x
    have hsub : x + t • u - x = t • u := add_sub_cancel_left x (t • u)
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    linarith
  have hnorm_le : ‖toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u‖ ≤ L * ‖u‖ :=
    le_of_tendsto htend hev
  have hcs : v ⬝ᵥ (hessianMatrix f x *ᵥ v) ≤ L * ‖u‖ ^ 2 := by
    have h1 : v ⬝ᵥ (hessianMatrix f x *ᵥ v) =
        inner ℝ u (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [u, ofLp_toEuclideanCLM, star_trivial]
      exact dotProduct_comm _ _
    rw [h1]
    calc inner ℝ u (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u)
        ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (L * ‖u‖) := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg u)
      _ = L * ‖u‖ ^ 2 := by ring
  have hu_norm : ‖u‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [u]
  rw [hu_norm] at hcs
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

/-- **Proposition 2.3 (`symmetric-rank-k-preprint.tex`, lines 490–496).** Under Assumptions 2.1
(`IsLSmooth f L`) and 2.2 (`IsMuStronglyConvex f μ`), if `fderiv ℝ f` is differentiable at `x`,
then `μ • 1 ≤ hessianMatrix f x ∧ hessianMatrix f x ≤ L • 1`. -/
theorem hessianMatrix_bounds {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hL : IsLSmooth f L) (hμ : IsMuStronglyConvex f μ)
    (h2f : DifferentiableAt ℝ (fderiv ℝ f) x) :
    μ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ hessianMatrix f x ∧
      hessianMatrix f x ≤ L • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨hessianMatrix_ge_smul_one hL.differentiable hμ h2f, hessianMatrix_le_smul_one hL h2f⟩

/-- For positive dimension `0 < d`, `IsLSmooth f L` and `IsMuStronglyConvex f μ` imply `μ ≤ L` and
`1 ≤ condNumber L μ`. -/
theorem one_le_condNumber {d : ℕ} (hd : 0 < d) {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ : ℝ}
    (hL : IsLSmooth f L) (hμ : IsMuStronglyConvex f μ) :
    μ ≤ L ∧ 1 ≤ condNumber L μ := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hlow := inner_gradient_sub_ge_of_stronglyConvex hL.differentiable hμ 0 e₀
  have hupp := hL.norm_gradient_sub_le e₀ 0
  rw [sub_zero, he₀] at hlow hupp
  have hcs : inner ℝ (gradient f e₀ - gradient f 0) e₀ ≤
      ‖gradient f e₀ - gradient f 0‖ * ‖e₀‖ := real_inner_le_norm _ _
  rw [he₀] at hcs
  have hμL : μ ≤ L := by linarith
  exact ⟨hμL, by rw [condNumber]; exact (one_le_div hμ.pos).mpr hμL⟩

/-- **Proposition 2.5 (`symmetric-rank-k-preprint.tex`, lines 514–520).** If
`f : EuclideanSpace ℝ (Fin d) → ℝ` is twice differentiable, satisfies Assumption 2.2
(`IsMuStronglyConvex f μ`), and has `L₂`-Lipschitz Hessian (`IsLipschitzHessian f L₂`), then `f`
is `M`-strongly self-concordant with `M = L₂ / μ ^ (3 / 2 : ℝ)`. -/
theorem isStronglySelfConcordant_of_lipschitzHessian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ L₂ : ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hμ : IsMuStronglyConvex f μ) (hLip : IsLipschitzHessian f L₂) :
    IsStronglySelfConcordant f (L₂ / μ ^ (3 / 2 : ℝ)) := by
  have hμ_pos : 0 < μ := hμ.pos
  have hμ32_pos : 0 < μ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hμ_pos _
  have hμ32_eq : μ ^ (3 / 2 : ℝ) = μ * √μ := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hμ_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  refine ⟨div_nonneg hLip.1 hμ32_pos.le, fun x y w z ↦ ?_⟩
  let M : ℝ := L₂ / μ ^ (3 / 2 : ℝ)
  let c : ℝ := M * localNorm f z (y - x)
  rw [Matrix.le_iff]
  have hherm : (c • hessianMatrix f w - (hessianMatrix f y - hessianMatrix f x)).IsHermitian :=
    ((isHermitian_hessianMatrix hf (h2f w)).smul (IsSelfAdjoint.all c)).sub
      ((isHermitian_hessianMatrix hf (h2f y)).sub (isHermitian_hessianMatrix hf (h2f x)))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v ↦ ?_
  simp only [star_trivial]
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hge_z := hessianMatrix_ge_smul_one hf hμ (h2f z)
  have hge_w := hessianMatrix_ge_smul_one hf hμ (h2f w)
  have hnorm_yx : √μ * ‖y - x‖ ≤ localNorm f z (y - x) := by
    calc √μ * ‖y - x‖
        = weightedNorm (μ • 1) (y - x) := by
          rw [weightedNorm_smul_matrix hμ_pos.le, weightedNorm_one]
      _ ≤ localNorm f z (y - x) := by
          rw [localNorm]
          exact weightedNorm_mono hge_z (y - x)
  have hnorm_u_w : μ * ‖u‖ ^ 2 ≤ v ⬝ᵥ (hessianMatrix f w *ᵥ v) := by
    have hdiff := (Matrix.le_iff.mp hge_w).dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul] at hdiff
    have hu_sq : ‖u‖ ^ 2 = v ⬝ᵥ v := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [u]
    rw [← hu_sq] at hdiff
    linarith
  have hquad_le : v ⬝ᵥ ((hessianMatrix f y - hessianMatrix f x) *ᵥ v) ≤
      L₂ * ‖y - x‖ * ‖u‖ ^ 2 := by
    have hinner : v ⬝ᵥ ((hessianMatrix f y - hessianMatrix f x) *ᵥ v) =
        inner ℝ u (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f y - hessianMatrix f x) u) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [u, ofLp_toEuclideanCLM, star_trivial]
      exact dotProduct_comm _ _
    have hop : ‖toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f y - hessianMatrix f x) u‖ ≤
        ‖hessianMatrix f y - hessianMatrix f x‖ * ‖u‖ := by
      rw [Matrix.cstar_norm_def]
      exact ContinuousLinearMap.le_opNorm _ u
    rw [hinner]
    calc inner ℝ u (toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f y - hessianMatrix f x) u)
        ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f y - hessianMatrix f x) u‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖hessianMatrix f y - hessianMatrix f x‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hop (norm_nonneg u)
      _ = ‖hessianMatrix f y - hessianMatrix f x‖ * ‖u‖ ^ 2 := by ring
      _ ≤ (L₂ * ‖y - x‖) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hLip.2 y x) (sq_nonneg ‖u‖)
  have hsqrt_pos : 0 < √μ := Real.sqrt_pos.mpr hμ_pos
  have hyx_le : ‖y - x‖ ≤ localNorm f z (y - x) / √μ :=
    (le_div_iff₀' hsqrt_pos).mpr hnorm_yx
  have hu_le : ‖u‖ ^ 2 ≤ (v ⬝ᵥ (hessianMatrix f w *ᵥ v)) / μ :=
    (le_div_iff₀' hμ_pos).mpr hnorm_u_w
  have hprod_le : L₂ * ‖y - x‖ * ‖u‖ ^ 2 ≤ c * (v ⬝ᵥ (hessianMatrix f w *ᵥ v)) := by
    have h1 : L₂ * ‖y - x‖ ≤ L₂ * (localNorm f z (y - x) / √μ) :=
      mul_le_mul_of_nonneg_left hyx_le hLip.1
    have h2 : L₂ * ‖y - x‖ * ‖u‖ ^ 2 ≤
        (L₂ * (localNorm f z (y - x) / √μ)) * ((v ⬝ᵥ (hessianMatrix f w *ᵥ v)) / μ) :=
      mul_le_mul h1 hu_le (sq_nonneg ‖u‖)
        (mul_nonneg hLip.1 (div_nonneg (localNorm_nonneg _ _ _) hsqrt_pos.le))
    have h3 : (L₂ * (localNorm f z (y - x) / √μ)) * ((v ⬝ᵥ (hessianMatrix f w *ᵥ v)) / μ) =
        c * (v ⬝ᵥ (hessianMatrix f w *ᵥ v)) := by
      dsimp only [c, M]
      rw [hμ32_eq]
      field_simp [hμ_pos.ne', hsqrt_pos.ne']
    linarith
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  dsimp only [c, M] at hprod_le
  linarith

/-- Global Lipschitz continuity of `hessianMatrix f` derived automatically from twice
differentiability and `IsStronglySelfConcordant f M` (requiring no extra hypothesis). -/
theorem lipschitz_hessianMatrix_of_stronglySelfConcordant {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hSC : IsStronglySelfConcordant f M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖hessianMatrix f x - hessianMatrix f y‖ ≤ K * ‖x - y‖ := by
  let H₀ := hessianMatrix f 0
  have hH₀_nn : 0 ≤ ‖H₀‖ := norm_nonneg H₀
  let K : ℝ := M * √‖H₀‖ * ‖H₀‖
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg hSC.nonneg (Real.sqrt_nonneg _)) hH₀_nn
  refine ⟨K, hK_nn, fun x y ↦ ?_⟩
  let D := hessianMatrix f x - hessianMatrix f y
  have hD_herm : D.IsHermitian :=
    (isHermitian_hessianMatrix hf (h2f x)).sub (isHermitian_hessianMatrix hf (h2f y))
  have hloc_le : localNorm f 0 (x - y) ≤ √‖H₀‖ * ‖x - y‖ := by
    rw [localNorm, weightedNorm]
    have hdot : (x - y).ofLp ⬝ᵥ (H₀ *ᵥ (x - y).ofLp) ≤ ‖H₀‖ * ‖x - y‖ ^ 2 := by
      have hinner : (x - y).ofLp ⬝ᵥ (H₀ *ᵥ (x - y).ofLp) =
          inner ℝ (x - y) (toEuclideanCLM (𝕜 := ℝ) H₀ (x - y)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [ofLp_toEuclideanCLM, star_trivial]
        exact dotProduct_comm _ _
      rw [hinner]
      have hop : ‖toEuclideanCLM (𝕜 := ℝ) H₀ (x - y)‖ ≤ ‖H₀‖ * ‖x - y‖ := by
        rw [Matrix.cstar_norm_def]
        exact ContinuousLinearMap.le_opNorm _ (x - y)
      calc inner ℝ (x - y) (toEuclideanCLM (𝕜 := ℝ) H₀ (x - y))
          ≤ ‖x - y‖ * ‖toEuclideanCLM (𝕜 := ℝ) H₀ (x - y)‖ := real_inner_le_norm _ _
        _ ≤ ‖x - y‖ * (‖H₀‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
        _ = ‖H₀‖ * ‖x - y‖ ^ 2 := by ring
    calc √((x - y).ofLp ⬝ᵥ (H₀ *ᵥ (x - y).ofLp))
        ≤ √(‖H₀‖ * ‖x - y‖ ^ 2) := Real.sqrt_le_sqrt hdot
      _ = √‖H₀‖ * ‖x - y‖ := by
          rw [Real.sqrt_mul hH₀_nn, Real.sqrt_sq (norm_nonneg _)]
  have hquad_abs (u : EuclideanSpace ℝ (Fin d)) :
      |inner ℝ u (toEuclideanCLM (𝕜 := ℝ) D u)| ≤ K * ‖x - y‖ * ‖u‖ ^ 2 := by
    let α := M * localNorm f 0 (x - y)
    have hα_nonneg : 0 ≤ α := mul_nonneg hSC.nonneg (localNorm_nonneg _ _ _)
    have hupper := hSC.hessian_sub_le y x 0 0
    have hlower := hSC.hessian_sub_le x y 0 0
    rw [localNorm_sub_comm f 0 y x] at hlower
    have hu_H₀ : |u.ofLp ⬝ᵥ (H₀ *ᵥ u.ofLp)| ≤ ‖H₀‖ * ‖u‖ ^ 2 := by
      have hinner : u.ofLp ⬝ᵥ (H₀ *ᵥ u.ofLp) =
          inner ℝ u (toEuclideanCLM (𝕜 := ℝ) H₀ u) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [ofLp_toEuclideanCLM, star_trivial]
        exact dotProduct_comm _ _
      rw [hinner]
      have hop : ‖toEuclideanCLM (𝕜 := ℝ) H₀ u‖ ≤ ‖H₀‖ * ‖u‖ := by
        rw [Matrix.cstar_norm_def]
        exact ContinuousLinearMap.le_opNorm _ u
      calc |inner ℝ u (toEuclideanCLM (𝕜 := ℝ) H₀ u)|
          ≤ ‖u‖ * ‖toEuclideanCLM (𝕜 := ℝ) H₀ u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖H₀‖ * ‖u‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg u)
        _ = ‖H₀‖ * ‖u‖ ^ 2 := by ring
    have h1 := (Matrix.le_iff.mp hupper).dotProduct_mulVec_nonneg u.ofLp
    have h2 := (Matrix.le_iff.mp hlower).dotProduct_mulVec_nonneg u.ofLp
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      smul_eq_mul] at h1 h2
    have hD_quad : inner ℝ u (toEuclideanCLM (𝕜 := ℝ) D u) = u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [ofLp_toEuclideanCLM, star_trivial]
      exact dotProduct_comm _ _
    have habs_le_α : |u.ofLp ⬝ᵥ (D *ᵥ u.ofLp)| ≤ α * (‖H₀‖ * ‖u‖ ^ 2) := by
      have hd_eq : u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) =
          u.ofLp ⬝ᵥ (hessianMatrix f x *ᵥ u.ofLp) -
            u.ofLp ⬝ᵥ (hessianMatrix f y *ᵥ u.ofLp) := by
        dsimp [D]
        rw [sub_mulVec, dotProduct_sub]
      have hH₀_le : u.ofLp ⬝ᵥ (H₀ *ᵥ u.ofLp) ≤ ‖H₀‖ * ‖u‖ ^ 2 :=
        (le_abs_self _).trans hu_H₀
      rw [abs_le]
      dsimp only [α, H₀] at h1 h2 hH₀_le ⊢
      constructor
      · nlinarith
      · nlinarith
    rw [hD_quad]
    calc |u.ofLp ⬝ᵥ (D *ᵥ u.ofLp)|
        ≤ (M * localNorm f 0 (x - y)) * (‖H₀‖ * ‖u‖ ^ 2) := habs_le_α
      _ ≤ (M * (√‖H₀‖ * ‖x - y‖)) * (‖H₀‖ * ‖u‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hloc_le hSC.nonneg) (mul_nonneg hH₀_nn (sq_nonneg _))
      _ = K * ‖x - y‖ * ‖u‖ ^ 2 := by dsimp [K]; ring
  rw [Matrix.cstar_norm_def]
  let T := toEuclideanCLM (𝕜 := ℝ) D
  have hT_symm : ∀ u v, inner ℝ (T u) v = inner ℝ u (T v) := by
    intro u v
    simp only [T, EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanCLM, star_trivial]
    rw [dotProduct_mulVec, ← mulVec_transpose, hD_herm.isSymm.eq, dotProduct_comm]
  refine ContinuousLinearMap.opNorm_le_bound T (mul_nonneg hK_nn (norm_nonneg _))
    fun u ↦ ?_
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]
    exact mul_nonneg (mul_nonneg hK_nn (norm_nonneg _)) (norm_nonneg _)
  · have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
    by_cases hu0 : u = 0
    · subst hu0
      simp
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let w := (‖u‖ / ‖T u‖) • T u
    have hw_norm : ‖w‖ = ‖u‖ := by
      simp only [w, norm_smul, Real.norm_of_nonneg (div_nonneg hu_pos.le hTu_pos.le)]
      exact div_mul_cancel₀ ‖u‖ hTu_pos.ne'
    have hpol : 4 * (‖u‖ * ‖T u‖) =
        inner ℝ (u + w) (T (u + w)) - inner ℝ (u - w) (T (u - w)) := by
      have h1 : inner ℝ (u + w) (T (u + w)) =
          inner ℝ u (T u) + inner ℝ u (T w) + inner ℝ w (T u) + inner ℝ w (T w) := by
        simp only [map_add, inner_add_left, inner_add_right]
        ring
      have h2 : inner ℝ (u - w) (T (u - w)) =
          inner ℝ u (T u) - inner ℝ u (T w) - inner ℝ w (T u) + inner ℝ w (T w) := by
        simp only [map_sub, inner_sub_left, inner_sub_right]
        ring
      have hsym : inner ℝ u (T w) = inner ℝ w (T u) := by
        rw [← hT_symm u w, real_inner_comm]
      have hwTu : inner ℝ w (T u) = ‖u‖ * ‖T u‖ := by
        simp only [w, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [hTu_pos.ne']
      linarith
    have hsum_norm : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 4 * ‖u‖ ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ u w
      rw [hw_norm] at hp
      linarith
    have hb1 := le_abs_self (inner ℝ (u + w) (T (u + w))) |>.trans (hquad_abs (u + w))
    have hb2 := neg_le_abs (inner ℝ (u - w) (T (u - w))) |>.trans (hquad_abs (u - w))
    have h4 : 4 * (‖u‖ * ‖T u‖) ≤ 4 * (K * ‖x - y‖ * ‖u‖ ^ 2) := by
      calc 4 * (‖u‖ * ‖T u‖)
          = inner ℝ (u + w) (T (u + w)) - inner ℝ (u - w) (T (u - w)) := hpol
        _ ≤ K * ‖x - y‖ * ‖u + w‖ ^ 2 + K * ‖x - y‖ * ‖u - w‖ ^ 2 := by linarith
        _ = K * ‖x - y‖ * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by ring
        _ = 4 * (K * ‖x - y‖ * ‖u‖ ^ 2) := by rw [hsum_norm]; ring
    nlinarith

/-- Continuity of `x ↦ hessianMatrix f x` derived automatically from twice differentiability and
`IsStronglySelfConcordant f M`. -/
theorem continuous_hessianMatrix_of_stronglySelfConcordant {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hf : Differentiable ℝ f) (h2f : Differentiable ℝ (fderiv ℝ f))
    (hSC : IsStronglySelfConcordant f M) :
    Continuous (hessianMatrix f) := by
  obtain ⟨K, hK, hLip⟩ := lipschitz_hessianMatrix_of_stronglySelfConcordant hf h2f hSC
  refine (LipschitzWith.of_dist_le_mul (f := hessianMatrix f) (K := ⟨K, hK⟩)
    fun x y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact hLip x y

end Papers.arxiv_2303_16188
