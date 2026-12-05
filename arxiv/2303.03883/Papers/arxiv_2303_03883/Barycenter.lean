module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan,
"A note on the Bures-Wasserstein metric", arXiv:2303.03883 (v1),
https://arxiv.org/abs/2303.03883v1. Original paper copyright (c) 2023 Shravan Mohan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2303_03883/README.md.
-/

public import Papers.arxiv_2303_03883.Defs
public import Papers.arxiv_2303_03883.SemidefiniteRelaxation

import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.FixedPoint

/-!
# Weighted Bures–Wasserstein Barycenters via Semidefinite Programming and Fixed-Point Equations

This module formalizes the weighted Bures–Wasserstein (BW) barycenter optimization problem, its
exact multi-block semidefinite programming (SDP) formulation, boundary optimality of the auxiliary
coupling blocks, and the relationship with the matrix fixed-point equation, corresponding to
Section II (Algorithm 2 and the `"BW barycenter"` subsection) and Section III (Table 1, Use Case 2)
of Shravan Mohan, *"A note on the Bures-Wasserstein metric"* (`arXiv:2303.03883v1`).

Given nonnegative weights `w : ι → ℝ` and positive-semidefinite matrices `A : ι → Matrix n n ℝ`,
the weighted Bures–Wasserstein barycenter minimizes
$$f(X) = \sum_{i \in \iota} w_i \, \rho^2(A_i, X)$$
over positive-(semi)definite matrices $X$ (or over a convex constraint set $C$ of
positive-semidefinite matrices). Introducing auxiliary blocks $K_i$ subject to the block linear
matrix inequalities $\begin{bmatrix} X & K_i^\top \\ K_i & I \end{bmatrix} \succeq 0$ reformulates
the problem as the linear semidefinite program minimizing
$$\sum_{i \in \iota} w_i \left(\mathrm{Tr}(A_i) + \mathrm{Tr}(X)
  - 2\,\mathrm{Tr}\!\left(\sqrt{A_i}\, K_i\right)\right).$$
At any positive-definite optimum $X_0$, each auxiliary block $K_0(i)$ with $w_i > 0$ and
$A_i \succ 0$ lies on the boundary $K_0(i)^\top K_0(i) = X_0$. When at least one positively
weighted input matrix $A_{i_0}$ is positive definite, the barycenter $X_{\mathrm{opt}} \succ 0$
exists, is unique among all positive-semidefinite matrices, and is uniquely characterized by the
normalized fixed-point equation with weights $w_i / \sum_j w_j$.

## Main declarations

- **Multi-block SDP feasible set and convexity**:
  `Papers.arxiv_2303_03883.buresBarycenterSDPFeasible`,
  `Papers.arxiv_2303_03883.buresBarycenterSDPFeasible_def`,
  `Papers.arxiv_2303_03883.mem_buresBarycenterSDPFeasible_iff`,
  `Papers.arxiv_2303_03883.convex_buresBarycenterSDPFeasible`,
  `Papers.arxiv_2303_03883.posSemidef_of_mem_buresBarycenterSDPFeasible`.
- **Weighted BW barycenter cost, SDP objective, and exact equivalence**:
  `Papers.arxiv_2303_03883.buresBarycenterCost`,
  `Papers.arxiv_2303_03883.buresBarycenterCost_def`,
  `Papers.arxiv_2303_03883.buresBarycenterSDPCost`,
  `Papers.arxiv_2303_03883.buresBarycenterSDPCost_def`,
  `Papers.arxiv_2303_03883.convexOn_buresBarycenterSDPCost`,
  `Papers.arxiv_2303_03883.buresBarycenterCost_le_buresBarycenterSDPCost`,
  `Papers.arxiv_2303_03883.isLeast_buresBarycenterSDPCost_fiber`,
  `Papers.arxiv_2303_03883.convexOn_buresBarycenterCost`,
  `Papers.arxiv_2303_03883.isMinOn_buresBarycenterCost_iff_exists_sdp`,
  `Papers.arxiv_2303_03883.buresBarycenterSDPCost_eq_of_isMinOn`,
  `Papers.arxiv_2303_03883.isMinOn_buresBarycenterCost_posSemidef_iff_exists_sdp`,
  `Papers.arxiv_2303_03883.isMinOn_buresBarycenterCost_posDef_iff_exists_sdp`,
  `Papers.arxiv_2303_03883.boundary_of_isMinOn_buresBarycenterSDPCost`,
  `Papers.arxiv_2303_03883.boundary_of_isMinOn_buresBarycenterSDPCost_unconstrained`.
- **Fixed-point characterization, existence, and uniqueness**:
  `Papers.arxiv_2303_03883.posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff`,
  `Papers.arxiv_2303_03883.existsUnique_posDef_buresBarycenter_and_fixedPoint`,
  `Papers.arxiv_2303_03883.fst_eq_of_isMinOn_buresBarycenterSDPCost`,
  `Papers.arxiv_2303_03883.existsUnique_posDef_buresBarycenter_eq263_of_sum_eq_one`.
- **Weight-normalization scaling law and Table 1 analysis**:
  `Papers.arxiv_2303_03883.posDef_unnormalized_eq263_iff_smul_sq`,
  `Papers.arxiv_2303_03883.unnormalized_eq263_ne_buresBarycenter_of_sum_ne_one`,
  `Papers.arxiv_2303_03883.table1Weights`,
  `Papers.arxiv_2303_03883.table1Weights_def`,
  `Papers.arxiv_2303_03883.table1Weights_pos`,
  `Papers.arxiv_2303_03883.sum_table1Weights`,
  `Papers.arxiv_2303_03883.sum_table1Weights_ne_one`,
  `Papers.arxiv_2303_03883.table1_weights_unnormalized_eq263_ne_sdp_barycenter_of_posDef`,
  `Papers.arxiv_2303_03883.table1_weights_unnormalized_eq263_ne_sdp_barycenter`.

## Source correspondence

- `bare_jrnl.tex` (`arXiv:2303.03883v1`):
  - Lines 131–140 and 265–272 (Algorithm 2 and multi-block SDP formulation of the weighted BW
    barycenter, with optional convex constraints on $X$):
    `Papers.arxiv_2303_03883.buresBarycenterCost`,
    `Papers.arxiv_2303_03883.buresBarycenterSDPFeasible`,
    `Papers.arxiv_2303_03883.buresBarycenterSDPCost`,
    `Papers.arxiv_2303_03883.convex_buresBarycenterSDPFeasible`,
    `Papers.arxiv_2303_03883.convexOn_buresBarycenterSDPCost`,
    `Papers.arxiv_2303_03883.isLeast_buresBarycenterSDPCost_fiber`,
    `Papers.arxiv_2303_03883.isMinOn_buresBarycenterCost_iff_exists_sdp`,
    `Papers.arxiv_2303_03883.isMinOn_buresBarycenterCost_posSemidef_iff_exists_sdp`,
    `Papers.arxiv_2303_03883.isMinOn_buresBarycenterCost_posDef_iff_exists_sdp`.
  - Line 273 (boundary optimality $K_i^\top K_i = X$ of each SDP block constraint):
    `Papers.arxiv_2303_03883.boundary_of_isMinOn_buresBarycenterSDPCost`,
    `Papers.arxiv_2303_03883.boundary_of_isMinOn_buresBarycenterSDPCost_unconstrained`.
  - Lines 261–265 (fixed-point characterization and equivalence with the BW barycenter):
    `Papers.arxiv_2303_03883.posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff`,
    `Papers.arxiv_2303_03883.existsUnique_posDef_buresBarycenter_and_fixedPoint`,
    `Papers.arxiv_2303_03883.existsUnique_posDef_buresBarycenter_eq263_of_sum_eq_one`.
  - Lines 178–226 and 297 (Table 1 Use Case 2 parameters and comparison between SDP and fixed-point
    solutions):
    `Papers.arxiv_2303_03883.posDef_unnormalized_eq263_iff_smul_sq`,
    `Papers.arxiv_2303_03883.unnormalized_eq263_ne_buresBarycenter_of_sum_ne_one`,
    `Papers.arxiv_2303_03883.table1Weights`,
    `Papers.arxiv_2303_03883.table1_weights_unnormalized_eq263_ne_sdp_barycenter_of_posDef`,
    `Papers.arxiv_2303_03883.table1_weights_unnormalized_eq263_ne_sdp_barycenter`.

## Formalization Notes

- **Weight normalization in the fixed-point equation** (`arXiv:2303.03883v1`,
  `bare_jrnl.tex`, line 263 vs. lines 178, 267, and 297):
  Equation (263) writes the fixed-point equation
  $$X = \sqrt{X^{-1}}\left(\sum_{i=1}^N w_i \sqrt{\sqrt{X} A_i \sqrt{X}}\right)^2 \sqrt{X^{-1}}$$
  without dividing $w_i$ by $W = \sum_{j=1}^N w_j$, whereas the SDP objective in equations (134)
  and (267) is homogeneous in $w$, and Table 1 (line 178) uses the unnormalized weight vector
  $w = [0.8766, 0.6682, 1.0852, 1.1009, 0.524]$ with $W = 4.2549 \neq 1$ while reporting agreement
  between $X_{\mathrm{opt}}$ and $X_{\mathrm{fp}}$. Because the right-hand side of equation (263)
  is homogeneous of degree $1$ in $w$ after unwrapping the outer congruence (and degree $1/2$ in
  $X$ inside the square), the unique positive-definite solution of the literal unnormalized
  equation (263) is $W^2 X_{\mathrm{opt}}$, which equals the unique BW barycenter $X_{\mathrm{opt}}$
  if and only if $W = 1$ (in nonempty dimension); for the Table 1 weights, the literal equation
  scales $X_{\mathrm{opt}}$ by $(42549 / 10000)^2 \approx 18.1042$. Normalizing $w_i$ by $W$ in
  equation (263) yields $X_{\mathrm{fp}} = X_{\mathrm{opt}}$ for all nonnegative weights with
  positive sum.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_03883

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MatrixOrder

/-! ### Private Helpers -/

section Helpers

section SqrtHelpers

attribute [local instance] Classical.decEq

variable {n : Type*} [Fintype n]

private lemma cfc_sqrt_transpose_self (S : Matrix n n ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq

private lemma cfc_sqrt_smul_posSemidef {c : ℝ} (hc : 0 ≤ c) {B : Matrix n n ℝ}
    (hB : B.PosSemidef) : CFC.sqrt (c • B) = Real.sqrt c • CFC.sqrt B := by
  have hS : (Real.sqrt c • CFC.sqrt B).PosSemidef :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).smul (Real.sqrt_nonneg c)
  refine CFC.sqrt_unique ?_ hS.nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
    CFC.sqrt_mul_sqrt_self B hB.nonneg]

private lemma posSemidef_sqrt_sandwich (X : Matrix n n ℝ) {B : Matrix n n ℝ}
    (hB : B.PosSemidef) : (CFC.sqrt X * B * CFC.sqrt X).PosSemidef := by
  have hconj : (CFC.sqrt X)ᴴ = CFC.sqrt X := by
    rw [conjTranspose_eq_transpose_of_trivial, cfc_sqrt_transpose_self]
  simpa only [hconj] using hB.conjTranspose_mul_mul_same (CFC.sqrt X)

end SqrtHelpers

private lemma det_cfc_sqrt_ne_zero_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) : (CFC.sqrt S).det ≠ 0 := by
  intro h0
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hpos : 0 < S.det := hS.det_pos
  rw [← hsq, det_mul, h0, mul_zero] at hpos
  exact lt_irrefl 0 hpos

end Helpers

/-! ### 1. Multi-Block SDP Feasible Set and Convexity -/

section FeasibleSet

/-- Multi-block semidefinite programming feasible set for the Bures–Wasserstein barycenter problem,
consisting of pairs `(X, K)` where each auxiliary block `K i` belongs to
`scaledContractionBlockSet X` (i.e., `fromBlocks X (K i)ᵀ (K i) 1` is positive
semidefinite). -/
def buresBarycenterSDPFeasible (n ι : Type*) [DecidableEq n] :
    Set (Matrix n n ℝ × (ι → Matrix n n ℝ)) :=
  {p | ∀ i, p.2 i ∈ scaledContractionBlockSet p.1}

/-- Definitional expansion of `buresBarycenterSDPFeasible`. -/
theorem buresBarycenterSDPFeasible_def (n ι : Type*) [DecidableEq n] :
    buresBarycenterSDPFeasible n ι = {p | ∀ i, p.2 i ∈ scaledContractionBlockSet p.1} := rfl

variable {n ι : Type*} [DecidableEq n]

/-- Membership characterization of `buresBarycenterSDPFeasible`. -/
@[simp, grind =]
theorem mem_buresBarycenterSDPFeasible_iff {p : Matrix n n ℝ × (ι → Matrix n n ℝ)} :
    p ∈ buresBarycenterSDPFeasible n ι ↔ ∀ i, p.2 i ∈ scaledContractionBlockSet p.1 := Iff.rfl

/-- Joint convexity of the multi-block SDP feasible set `buresBarycenterSDPFeasible n ι`. -/
theorem convex_buresBarycenterSDPFeasible : Convex ℝ (buresBarycenterSDPFeasible n ι) := by
  intro p hp q hq a b ha hb hab
  rw [mem_buresBarycenterSDPFeasible_iff] at hp hq ⊢
  intro i
  rw [mem_scaledContractionBlockSet_iff]
  exact convex_fromBlocks_posSemidef_pair
    (x := (p.1, p.2 i)) (mem_scaledContractionBlockSet_iff.mp (hp i))
    (y := (q.1, q.2 i)) (mem_scaledContractionBlockSet_iff.mp (hq i)) ha hb hab

/-- When the index type `ι` is nonempty, every feasible pair `p ∈ buresBarycenterSDPFeasible n ι`
has a positive-semidefinite first component `p.1`. -/
theorem posSemidef_of_mem_buresBarycenterSDPFeasible [Nonempty ι]
    {p : Matrix n n ℝ × (ι → Matrix n n ℝ)} (hp : p ∈ buresBarycenterSDPFeasible n ι) :
    p.1.PosSemidef := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact posSemidef_of_mem_scaledContractionBlockSet
    (mem_buresBarycenterSDPFeasible_iff.mp hp i₀)

end FeasibleSet

/-! ### 2. Weighted Barycenter Cost, SDP Objective, Equivalence, and Boundary Optimality -/

section CostAndSDPEquivalence

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- Weighted Bures–Wasserstein barycenter cost functional
`∑ i, w i * buresWassersteinSq (A i) X` of a candidate matrix `X` with respect to weights
`w : ι → ℝ` and target matrices `A : ι → Matrix n n ℝ`. -/
def buresBarycenterCost (w : ι → ℝ) (A : ι → Matrix n n ℝ) (X : Matrix n n ℝ) : ℝ :=
  ∑ i, w i * buresWassersteinSq (A i) X

/-- Definitional expansion of `buresBarycenterCost`. -/
theorem buresBarycenterCost_def (w : ι → ℝ) (A : ι → Matrix n n ℝ) (X : Matrix n n ℝ) :
    buresBarycenterCost w A X = ∑ i, w i * buresWassersteinSq (A i) X := rfl

/-- Linear semidefinite programming objective
`∑ i, w i * ((A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2 i).trace)` for the weighted
Bures–Wasserstein barycenter problem on pairs `p = (X, K)`. -/
def buresBarycenterSDPCost (w : ι → ℝ) (A : ι → Matrix n n ℝ)
    (p : Matrix n n ℝ × (ι → Matrix n n ℝ)) : ℝ :=
  ∑ i, w i * ((A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2 i).trace)

/-- Definitional expansion of `buresBarycenterSDPCost`. -/
theorem buresBarycenterSDPCost_def (w : ι → ℝ) (A : ι → Matrix n n ℝ)
    (p : Matrix n n ℝ × (ι → Matrix n n ℝ)) :
    buresBarycenterSDPCost w A p =
      ∑ i, w i * ((A i).trace + p.1.trace - 2 * (CFC.sqrt (A i) * p.2 i).trace) := rfl

private lemma buresBarycenterSDPCost_affine_comb (w : ι → ℝ) (A : ι → Matrix n n ℝ)
    (p q : Matrix n n ℝ × (ι → Matrix n n ℝ)) {a b : ℝ} (hab : a + b = 1) :
    buresBarycenterSDPCost w A (a • p + b • q) =
      a * buresBarycenterSDPCost w A p + b * buresBarycenterSDPCost w A q := by
  rw [buresBarycenterSDPCost_def, buresBarycenterSDPCost_def, buresBarycenterSDPCost_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (a • p + b • q).1.trace = a * p.1.trace + b * q.1.trace := by
    simp [trace_add, trace_smul]
  have h2 : (CFC.sqrt (A i) * (a • p + b • q).2 i).trace =
      a * (CFC.sqrt (A i) * p.2 i).trace + b * (CFC.sqrt (A i) * q.2 i).trace := by
    change (CFC.sqrt (A i) * (a • p.2 i + b • q.2 i)).trace = _
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      smul_eq_mul, smul_eq_mul]
  have hA_tr : (A i).trace = (a + b) * (A i).trace := by rw [hab, one_mul]
  rw [h1, h2]
  nth_rewrite 1 [hA_tr]
  ring

/-- Convexity of the affine SDP objective `buresBarycenterSDPCost w A` on
`buresBarycenterSDPFeasible n ι`. -/
theorem convexOn_buresBarycenterSDPCost (w : ι → ℝ) (A : ι → Matrix n n ℝ) :
    ConvexOn ℝ (buresBarycenterSDPFeasible n ι) (buresBarycenterSDPCost w A) := by
  refine ⟨convex_buresBarycenterSDPFeasible, ?_⟩
  intro p _ q _ a b _ _ hab
  simp only [smul_eq_mul, buresBarycenterSDPCost_affine_comb w A p q hab, le_refl]

/-- **Multi-block SDP lower bound**: for nonnegative weights `w` and positive-semidefinite matrices
`A i`, every feasible pair `p ∈ buresBarycenterSDPFeasible n ι` satisfies
`buresBarycenterCost w A p.1 ≤ buresBarycenterSDPCost w A p`. -/
theorem buresBarycenterCost_le_buresBarycenterSDPCost {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    {p : Matrix n n ℝ × (ι → Matrix n n ℝ)} (hp : p ∈ buresBarycenterSDPFeasible n ι) :
    buresBarycenterCost w A p.1 ≤ buresBarycenterSDPCost w A p := by
  rw [buresBarycenterCost_def, buresBarycenterSDPCost_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [buresWassersteinSq_eq_gaussianWassersteinSq]
  exact bures_sdp_lower_bound (hA i) (mem_buresBarycenterSDPFeasible_iff.mp hp i)

/-- **Partial minimization over auxiliary coupling blocks**: for nonnegative weights `w`,
positive-semidefinite matrices `A i`, and any fixed positive-semidefinite `X`, the minimum of
`K ↦ buresBarycenterSDPCost w A (X, K)` over `{K | (X, K) ∈ buresBarycenterSDPFeasible n ι}` is
`buresBarycenterCost w A X`. -/
theorem isLeast_buresBarycenterSDPCost_fiber {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef) {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    IsLeast
      ((fun K : ι → Matrix n n ℝ ↦ buresBarycenterSDPCost w A (X, K)) ''
        {K | (X, K) ∈ buresBarycenterSDPFeasible n ι})
      (buresBarycenterCost w A X) := by
  have hex : ∀ i, ∃ U ∈ scaledContractionBlockSet X,
      (A i).trace + X.trace - 2 * (CFC.sqrt (A i) * U).trace = buresWassersteinSq (A i) X := by
    intro i
    rw [buresWassersteinSq_eq_gaussianWassersteinSq]
    exact (isLeast_bures_sdp_gaussianWassersteinSq (hA i) hX).1
  choose K hK_mem hK_eq using hex
  refine ⟨⟨K, mem_buresBarycenterSDPFeasible_iff.mpr hK_mem, ?_⟩, ?_⟩
  · dsimp only
    rw [buresBarycenterSDPCost_def, buresBarycenterCost_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hK_eq i]
  · rintro _ ⟨K', hK', rfl⟩
    exact buresBarycenterCost_le_buresBarycenterSDPCost hw hA hK'

/-- Convexity of the weighted Bures–Wasserstein barycenter cost `buresBarycenterCost w A`
on the positive-semidefinite cone `{X | X.PosSemidef}` for nonnegative weights `w` and
positive-semidefinite targets `A i`. -/
theorem convexOn_buresBarycenterCost {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef) :
    ConvexOn ℝ {X : Matrix n n ℝ | X.PosSemidef} (buresBarycenterCost w A) := by
  refine ⟨?_, ?_⟩
  · intro X₁ hX₁ X₂ hX₂ a b ha hb _
    exact (hX₁.smul ha).add (hX₂.smul hb)
  · intro X₁ hX₁ X₂ hX₂ a b ha hb hab
    obtain ⟨K₁, hK₁_mem, hK₁_eq⟩ := (isLeast_buresBarycenterSDPCost_fiber hw hA hX₁).1
    obtain ⟨K₂, hK₂_mem, hK₂_eq⟩ := (isLeast_buresBarycenterSDPCost_fiber hw hA hX₂).1
    dsimp only at hK₁_eq hK₂_eq
    have hfeas : a • (X₁, K₁) + b • (X₂, K₂) ∈ buresBarycenterSDPFeasible n ι :=
      convex_buresBarycenterSDPFeasible hK₁_mem hK₂_mem ha hb hab
    calc buresBarycenterCost w A (a • X₁ + b • X₂)
        = buresBarycenterCost w A (a • (X₁, K₁) + b • (X₂, K₂)).1 := rfl
      _ ≤ buresBarycenterSDPCost w A (a • (X₁, K₁) + b • (X₂, K₂)) :=
          buresBarycenterCost_le_buresBarycenterSDPCost hw hA hfeas
      _ = a • buresBarycenterCost w A X₁ + b • buresBarycenterCost w A X₂ := by
          rw [buresBarycenterSDPCost_affine_comb w A (X₁, K₁) (X₂, K₂) hab, hK₁_eq, hK₂_eq,
            smul_eq_mul, smul_eq_mul]

/-- **Constrained equivalence between the BW barycenter problem and the multi-block SDP**: for
nonnegative weights `w`, positive-semidefinite matrices `A i`, and any constraint set `C` of
positive-semidefinite matrices, `X₀ ∈ C` minimizes `buresBarycenterCost w A` on `C` if and only if
there exists `K₀` such that `(X₀, K₀)` minimizes `buresBarycenterSDPCost w A` on
`{p ∈ buresBarycenterSDPFeasible n ι | p.1 ∈ C}`. -/
theorem isMinOn_buresBarycenterCost_iff_exists_sdp {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    {C : Set (Matrix n n ℝ)} (hC : ∀ X ∈ C, X.PosSemidef) {X₀ : Matrix n n ℝ} :
    X₀ ∈ C ∧ IsMinOn (buresBarycenterCost w A) C X₀ ↔
      ∃ K₀ : ι → Matrix n n ℝ,
        (X₀, K₀) ∈ {p ∈ buresBarycenterSDPFeasible n ι | p.1 ∈ C} ∧
          IsMinOn (buresBarycenterSDPCost w A)
            {p ∈ buresBarycenterSDPFeasible n ι | p.1 ∈ C} (X₀, K₀) := by
  constructor
  · rintro ⟨hX₀, hmin⟩
    obtain ⟨K₀, hK₀_mem, hK₀_eq⟩ := (isLeast_buresBarycenterSDPCost_fiber hw hA (hC X₀ hX₀)).1
    dsimp only at hK₀_eq
    refine ⟨K₀, ⟨hK₀_mem, hX₀⟩, fun p ⟨hp_feas, hp_C⟩ ↦ ?_⟩
    change buresBarycenterSDPCost w A (X₀, K₀) ≤ buresBarycenterSDPCost w A p
    calc buresBarycenterSDPCost w A (X₀, K₀)
        = buresBarycenterCost w A X₀ := hK₀_eq
      _ ≤ buresBarycenterCost w A p.1 := isMinOn_iff.mp hmin p.1 hp_C
      _ ≤ buresBarycenterSDPCost w A p :=
          buresBarycenterCost_le_buresBarycenterSDPCost hw hA hp_feas
  · rintro ⟨K₀, ⟨hK₀_feas, hX₀⟩, hmin⟩
    refine ⟨hX₀, isMinOn_iff.mpr fun X hX ↦ ?_⟩
    obtain ⟨K, hK_mem, hK_eq⟩ := (isLeast_buresBarycenterSDPCost_fiber hw hA (hC X hX)).1
    dsimp only at hK_eq
    calc buresBarycenterCost w A X₀
        ≤ buresBarycenterSDPCost w A (X₀, K₀) :=
          buresBarycenterCost_le_buresBarycenterSDPCost hw hA hK₀_feas
      _ ≤ buresBarycenterSDPCost w A (X, K) := isMinOn_iff.mp hmin (X, K) ⟨hK_mem, hX⟩
      _ = buresBarycenterCost w A X := hK_eq

/-- At any constrained optimal solution `(X₀, K₀)` of `buresBarycenterSDPCost w A` with
`X₀.PosSemidef`, the SDP objective value coincides with `buresBarycenterCost w A X₀`. -/
theorem buresBarycenterSDPCost_eq_of_isMinOn {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    {C : Set (Matrix n n ℝ)} {X₀ : Matrix n n ℝ} {K₀ : ι → Matrix n n ℝ}
    (hfeas : (X₀, K₀) ∈ buresBarycenterSDPFeasible n ι) (hX₀C : X₀ ∈ C) (hX₀ : X₀.PosSemidef)
    (hmin : IsMinOn (buresBarycenterSDPCost w A)
      {p ∈ buresBarycenterSDPFeasible n ι | p.1 ∈ C} (X₀, K₀)) :
    buresBarycenterSDPCost w A (X₀, K₀) = buresBarycenterCost w A X₀ := by
  obtain ⟨K, hK_mem, hK_eq⟩ := (isLeast_buresBarycenterSDPCost_fiber hw hA hX₀).1
  dsimp only at hK_eq
  have h1 : buresBarycenterCost w A X₀ ≤ buresBarycenterSDPCost w A (X₀, K₀) :=
    buresBarycenterCost_le_buresBarycenterSDPCost hw hA hfeas
  have h2 : buresBarycenterSDPCost w A (X₀, K₀) ≤ buresBarycenterSDPCost w A (X₀, K) :=
    isMinOn_iff.mp hmin (X₀, K) ⟨hK_mem, hX₀C⟩
  linarith

/-- **Unconstrained SDP equivalence over the positive-semidefinite cone**: when `[Nonempty ι]`,
`X₀` is positive semidefinite and minimizes `buresBarycenterCost w A` over `{X | X.PosSemidef}`
if and only if there exists `K₀` such that `(X₀, K₀)` minimizes `buresBarycenterSDPCost w A` over
`buresBarycenterSDPFeasible n ι`. -/
theorem isMinOn_buresBarycenterCost_posSemidef_iff_exists_sdp [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    {X₀ : Matrix n n ℝ} :
    X₀.PosSemidef ∧ IsMinOn (buresBarycenterCost w A) {X | X.PosSemidef} X₀ ↔
      ∃ K₀ : ι → Matrix n n ℝ,
        (X₀, K₀) ∈ buresBarycenterSDPFeasible n ι ∧
          IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) (X₀, K₀) := by
  have hset : {p ∈ buresBarycenterSDPFeasible n ι | p.1 ∈ {X : Matrix n n ℝ | X.PosSemidef}} =
      buresBarycenterSDPFeasible n ι :=
    Set.ext fun p ↦ ⟨fun hp ↦ hp.1,
      fun hp ↦ ⟨hp, posSemidef_of_mem_buresBarycenterSDPFeasible hp⟩⟩
  refine (isMinOn_buresBarycenterCost_iff_exists_sdp hw hA (C := {X | X.PosSemidef})
    (fun _ hX ↦ hX) (X₀ := X₀)).trans ?_
  rw [hset]

/-- **Positive-definite SDP equivalence**: `X₀` is positive definite and minimizes
`buresBarycenterCost w A` over `{X | X.PosDef}` if and only if there exists `K₀` such that
`(X₀, K₀)` minimizes `buresBarycenterSDPCost w A` over
`{p ∈ buresBarycenterSDPFeasible n ι | p.1.PosDef}`. -/
theorem isMinOn_buresBarycenterCost_posDef_iff_exists_sdp {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef) {X₀ : Matrix n n ℝ} :
    X₀.PosDef ∧ IsMinOn (buresBarycenterCost w A) {X | X.PosDef} X₀ ↔
      ∃ K₀ : ι → Matrix n n ℝ,
        (X₀, K₀) ∈ {p ∈ buresBarycenterSDPFeasible n ι | p.1.PosDef} ∧
          IsMinOn (buresBarycenterSDPCost w A)
            {p ∈ buresBarycenterSDPFeasible n ι | p.1.PosDef} (X₀, K₀) :=
  isMinOn_buresBarycenterCost_iff_exists_sdp hw hA (C := {X | X.PosDef})
    (fun _ hX ↦ hX.posSemidef) (X₀ := X₀)

/-- **Boundary optimality of the auxiliary SDP blocks (constrained form)**: if `(X₀, K₀)` minimizes
`buresBarycenterSDPCost w A` on `{p ∈ buresBarycenterSDPFeasible n ι | p.1 ∈ C}` with `X₀ ∈ C` and
`X₀.PosDef`, then for every index `i` with `0 < w i` and `(A i).PosDef`, the `i`-th auxiliary block
lies on the LMI boundary `(K₀ i)ᵀ * K₀ i = X₀`. -/
theorem boundary_of_isMinOn_buresBarycenterSDPCost {w : ι → ℝ} {A : ι → Matrix n n ℝ}
    {C : Set (Matrix n n ℝ)} {X₀ : Matrix n n ℝ} {K₀ : ι → Matrix n n ℝ}
    (hfeas : (X₀, K₀) ∈ buresBarycenterSDPFeasible n ι) (hX₀C : X₀ ∈ C) (hX₀ : X₀.PosDef)
    (hmin : IsMinOn (buresBarycenterSDPCost w A)
      {p ∈ buresBarycenterSDPFeasible n ι | p.1 ∈ C} (X₀, K₀))
    {i : ι} (hwi : 0 < w i) (hAi : (A i).PosDef) :
    (K₀ i)ᵀ * K₀ i = X₀ := by
  classical
  have hmax : IsMaxOn (fun U ↦ (CFC.sqrt (A i) * U).trace)
      (scaledContractionBlockSet X₀) (K₀ i) := by
    intro U hU
    change (CFC.sqrt (A i) * U).trace ≤ (CFC.sqrt (A i) * K₀ i).trace
    let K' : ι → Matrix n n ℝ := Function.update K₀ i U
    have hK'_feas : (X₀, K') ∈ buresBarycenterSDPFeasible n ι := by
      rw [mem_buresBarycenterSDPFeasible_iff]
      intro j
      rcases eq_or_ne j i with rfl | hji
      · simpa only [K', Function.update_self] using hU
      · simpa only [K', Function.update_of_ne hji] using
          mem_buresBarycenterSDPFeasible_iff.mp hfeas j
    have hle : buresBarycenterSDPCost w A (X₀, K₀) ≤ buresBarycenterSDPCost w A (X₀, K') :=
      hmin ⟨hK'_feas, hX₀C⟩
    rw [buresBarycenterSDPCost_def, buresBarycenterSDPCost_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hle
    have hrest : ∑ j ∈ Finset.univ.erase i,
        w j * ((A j).trace + X₀.trace - 2 * (CFC.sqrt (A j) * K' j).trace) =
      ∑ j ∈ Finset.univ.erase i,
        w j * ((A j).trace + X₀.trace - 2 * (CFC.sqrt (A j) * K₀ j).trace) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_erase] at hj
      simp only [K', Function.update_of_ne hj.1]
    rw [hrest] at hle
    have hterm : w i * ((A i).trace + X₀.trace - 2 * (CFC.sqrt (A i) * K₀ i).trace) ≤
        w i * ((A i).trace + X₀.trace - 2 * (CFC.sqrt (A i) * U).trace) := by
      simpa only [K', Function.update_self] using add_le_add_iff_right _ |>.mp hle
    have hcancel := le_of_mul_le_mul_left hterm hwi
    linarith
  exact transpose_mul_self_eq_of_isMaxOn_scaledContractionBlockSet hX₀
    (det_cfc_sqrt_ne_zero_of_posDef hAi)
    (mem_buresBarycenterSDPFeasible_iff.mp hfeas i) hmax

/-- **Boundary optimality of the auxiliary SDP blocks (unconstrained form)**: if `(X₀, K₀)`
minimizes `buresBarycenterSDPCost w A` on `buresBarycenterSDPFeasible n ι` with `X₀.PosDef`, then
`(K₀ i)ᵀ * K₀ i = X₀` for every `i` with `0 < w i` and `(A i).PosDef`. -/
theorem boundary_of_isMinOn_buresBarycenterSDPCost_unconstrained {w : ι → ℝ} {A : ι → Matrix n n ℝ}
    {X₀ : Matrix n n ℝ} {K₀ : ι → Matrix n n ℝ}
    (hfeas : (X₀, K₀) ∈ buresBarycenterSDPFeasible n ι) (hX₀ : X₀.PosDef)
    (hmin : IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) (X₀, K₀))
    {i : ι} (hwi : 0 < w i) (hAi : (A i).PosDef) :
    (K₀ i)ᵀ * K₀ i = X₀ := by
  have hset : {p ∈ buresBarycenterSDPFeasible n ι | p.1 ∈ (Set.univ : Set (Matrix n n ℝ))} =
      buresBarycenterSDPFeasible n ι :=
    Set.ext fun p ↦ and_iff_left (Set.mem_univ p.1)
  exact boundary_of_isMinOn_buresBarycenterSDPCost (C := Set.univ) hfeas (Set.mem_univ X₀) hX₀
    (by rwa [hset]) hwi hAi

end CostAndSDPEquivalence

/-! ### 3. Fixed-Point Characterization, Existence, and Global Uniqueness -/

section FixedPointAndUniqueness

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **Algebraic equivalence of the squared-congruence and first-order Bures fixed-point
equations**: for any positive-definite `X`, nonnegative scalar weights `v : ι → ℝ`, and matrices
`A : ι → Matrix n n ℝ`, `X` satisfies
`X = CFC.sqrt X⁻¹ * (∑ i, v i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 * CFC.sqrt X⁻¹`
if and only if `X = ∑ i, v i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)`. -/
theorem posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff {X : Matrix n n ℝ} (hX : X.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (A : ι → Matrix n n ℝ) :
    X = CFC.sqrt X⁻¹ * (∑ i, v i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 *
          CFC.sqrt X⁻¹ ↔
      X = ∑ i, v i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X) := by
  set R : Matrix n n ℝ := CFC.sqrt X
  set M : Matrix n n ℝ := ∑ i, v i • CFC.sqrt (R * A i * R)
  have hRR : R * R = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hR_inv_eq : CFC.sqrt X⁻¹ = R⁻¹ := (hX.posSemidef.inv_sqrt).symm
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr (det_cfc_sqrt_ne_zero_of_posDef hX)
  have hRR_inv : R * R⁻¹ = 1 := mul_nonsing_inv R hR_unit
  have hR_invR : R⁻¹ * R = 1 := nonsing_inv_mul R hR_unit
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ smul_nonneg (hv i) (CFC.sqrt_nonneg _)
  rw [hR_inv_eq, sq]
  constructor
  · intro hEq
    have hMsq : M * M = X * X := by
      calc M * M
          = (R * R⁻¹) * (M * M) * (R⁻¹ * R) := by
            rw [hRR_inv, hR_invR, Matrix.one_mul, Matrix.mul_one]
        _ = R * (R⁻¹ * (M * M) * R⁻¹) * R := by simp only [Matrix.mul_assoc]
        _ = R * X * R := by rw [← hEq]
        _ = X * X := by rw [← hRR]; simp only [Matrix.mul_assoc]
    have hsqrtX : CFC.sqrt (X * X) = X := CFC.sqrt_unique rfl hX.posSemidef.nonneg
    have hsqrtM : CFC.sqrt (M * M) = M := CFC.sqrt_unique rfl hM_nonneg
    rw [← hsqrtX, ← hMsq, hsqrtM]
  · intro hXM
    rw [← hXM, ← hRR]
    symm
    calc R⁻¹ * ((R * R) * (R * R)) * R⁻¹
        = (R⁻¹ * R) * (R * R) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = R * R := by rw [hR_invR, hRR_inv, Matrix.one_mul, Matrix.mul_one]

private lemma sum_pos_of_nonneg_of_pos {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {i₀ : ι} (hwi₀ : 0 < w i₀) : 0 < ∑ j, w j :=
  lt_of_lt_of_le hwi₀ (Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i₀))

private lemma wasserstein_cost_gaussianWassersteinLaw_eq (wn : ι → ℝ≥0)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef) {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :
    (∑ i, (wn i : ℝ≥0∞) *
      TauCeti.wassersteinEDist 2
        ((TauCeti.Probability.gaussianWassersteinLaw 0 Y :
          ProbabilityMeasure (EuclideanSpace ℝ n)) : Measure (EuclideanSpace ℝ n))
        ((TauCeti.Probability.gaussianWassersteinLaw 0 (A i) :
          ProbabilityMeasure (EuclideanSpace ℝ n)) : Measure (EuclideanSpace ℝ n)) ^
        (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal (∑ i, (wn i : ℝ) * buresWassersteinSq (A i) Y) := by
  have hsum_nn : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ (wn i : ℝ) * buresWassersteinSq (A i) Y :=
    fun i _ ↦ mul_nonneg (wn i).coe_nonneg (buresWassersteinSq_nonneg (hA i) hY)
  rw [ENNReal.ofReal_sum_of_nonneg hsum_nn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.gaussianWassersteinLaw_coe,
    TauCeti.Probability.gaussianWassersteinLaw_coe, ENNReal.toReal_ofNat,
    MeasureTheory.wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef hY (hA i) 0 0,
    gaussianWassersteinSq_comm hY (hA i) 0 0, ← buresWassersteinSq_eq_gaussianWassersteinSq,
    ENNReal.ofReal_mul (wn i).coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Existence, uniqueness, and normalized fixed-point characterization of the weighted BW
barycenter**: suppose `∀ i, 0 ≤ w i`, `∀ i, (A i).PosSemidef`, and `∃ i₀, 0 < w i₀ ∧ (A i₀).PosDef`.
Then there exists a positive-definite matrix `X_opt` that simultaneously is:
1. the unique positive-definite solution of the normalized fixed-point equation (with weights
   `w i / ∑ j, w j`);
2. the unique positive-semidefinite global minimizer of `buresBarycenterCost w A` on
   `{Y | Y.PosSemidef}`;
3. the unique positive-definite minimizer of `buresBarycenterCost w A` on `{Y | Y.PosDef}`; and
4. attained by a feasible SDP pair `(X_opt, K_opt) ∈ buresBarycenterSDPFeasible n ι`, with
   `p.1 = X_opt` for every minimizer `p` of `buresBarycenterSDPCost w A` on
   `buresBarycenterSDPFeasible n ι`. -/
theorem existsUnique_posDef_buresBarycenter_and_fixedPoint {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hpos : ∃ i₀, 0 < w i₀ ∧ (A i₀).PosDef) :
    ∃ X_opt : Matrix n n ℝ,
      X_opt.PosDef ∧
        (∀ X : Matrix n n ℝ,
          (X.PosDef ∧ X = CFC.sqrt X⁻¹ *
            (∑ i, (w i / ∑ j, w j) • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 *
              CFC.sqrt X⁻¹) ↔ X = X_opt) ∧
        (∀ X : Matrix n n ℝ,
          (X.PosSemidef ∧ IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} X) ↔ X = X_opt) ∧
        (∀ X : Matrix n n ℝ,
          (X.PosDef ∧ IsMinOn (buresBarycenterCost w A) {Y | Y.PosDef} X) ↔ X = X_opt) ∧
        (∃ K_opt : ι → Matrix n n ℝ,
          (X_opt, K_opt) ∈ buresBarycenterSDPFeasible n ι ∧
            IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) (X_opt, K_opt)) ∧
        (∀ p ∈ buresBarycenterSDPFeasible n ι,
          IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) p →
            p.1 = X_opt) := by
  obtain ⟨i₀, hwi₀, hAi₀⟩ := hpos
  have : Nonempty ι := ⟨i₀⟩
  set W : ℝ := ∑ j, w j
  have hW : 0 < W := sum_pos_of_nonneg_of_pos hw hwi₀
  let wn : ι → ℝ≥0 := fun i ↦ ⟨w i / W, div_nonneg (hw i) hW.le⟩
  have hwn_coe (i : ι) : (wn i : ℝ) = w i / W := rfl
  have hwn_nonneg (i : ι) : 0 ≤ w i / W := div_nonneg (hw i) hW.le
  have hwn_sum : ∑ i, wn i = 1 := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, hwn_coe, ← Finset.sum_div]
    exact div_self hW.ne'
  have hwn_i₀ : wn i₀ ≠ 0 := by
    intro h0
    have h0' : (wn i₀ : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hwn_coe] at h0'
    exact (div_pos hwi₀ hW).ne' h0'
  obtain ⟨X_opt, ⟨hX_opt, hfix⟩, huniq_fix⟩ :=
    TauCeti.existsUnique_posDef_eq_sum_smul_sqrt_sqrt_mul_mul_sqrt hwn_sum hA hwn_i₀ hAi₀
  have hcost_scale (Y : Matrix n n ℝ) :
      ∑ i, (wn i : ℝ) * buresWassersteinSq (A i) Y = W⁻¹ * buresBarycenterCost w A Y := by
    rw [buresBarycenterCost_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hwn_coe, div_eq_mul_inv]
    ring
  have hcost_nonneg {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :
      0 ≤ W⁻¹ * buresBarycenterCost w A Y := by
    rw [← hcost_scale]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (wn i).coe_nonneg (buresWassersteinSq_nonneg (hA i) hY)
  let μ : ι → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ n) :=
    fun i ↦ TauCeti.Probability.gaussianWassersteinLaw 0 (A i)
  have hfrechet_opt : TauCeti.IsFrechetBarycenter 2 (∑ i, wn i • Measure.dirac (μ i))
      (TauCeti.Probability.gaussianWassersteinLaw 0 X_opt) := by
    simpa only [smul_zero, Finset.sum_const_zero] using
      TauCeti.Probability.isFrechetBarycenter_sum_smul_dirac_multivariateGaussian
        hwn_sum (fun _ : ι ↦ (0 : EuclideanSpace ℝ n)) hA hX_opt hfix
  have hfrechet_uniq : TauCeti.frechetBarycenters 2 (∑ i, wn i • Measure.dirac (μ i)) =
      {TauCeti.Probability.gaussianWassersteinLaw 0 X_opt} := by
    simpa only [smul_zero, Finset.sum_const_zero] using
      TauCeti.Probability.frechetBarycenters_sum_smul_dirac_multivariateGaussian
        hwn_sum (fun _ : ι ↦ (0 : EuclideanSpace ℝ n)) hA hwn_i₀ hAi₀ hX_opt hfix
  have hmin_wspace :=
    (TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn (p := 2)
      ENNReal.ofNat_ne_top μ (TauCeti.Probability.gaussianWassersteinLaw 0 X_opt)).mp hfrechet_opt
  have hmin_psd_opt : IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} X_opt := by
    refine isMinOn_iff.mpr fun Y hY ↦ ?_
    have hle_enn : ENNReal.ofReal (W⁻¹ * buresBarycenterCost w A X_opt) ≤
        ENNReal.ofReal (W⁻¹ * buresBarycenterCost w A Y) := by
      have hz := isMinOn_iff.mp hmin_wspace
        (TauCeti.Probability.gaussianWassersteinLaw 0 Y) (Set.mem_univ _)
      dsimp only [μ] at hz
      rwa [wasserstein_cost_gaussianWassersteinLaw_eq wn hA hX_opt.posSemidef,
        wasserstein_cost_gaussianWassersteinLaw_eq wn hA hY, hcost_scale, hcost_scale] at hz
    have hle_inv := (ENNReal.ofReal_le_ofReal_iff (hcost_nonneg hY)).mp hle_enn
    have hmul := mul_le_mul_of_nonneg_left hle_inv hW.le
    rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul, one_mul] at hmul
  have heq_of_cost_le {X : Matrix n n ℝ} (hX : X.PosSemidef)
      (hle : buresBarycenterCost w A X ≤ buresBarycenterCost w A X_opt) : X = X_opt := by
    have hfrechet_X : TauCeti.IsFrechetBarycenter 2 (∑ i, wn i • Measure.dirac (μ i))
        (TauCeti.Probability.gaussianWassersteinLaw 0 X) := by
      rw [TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn (p := 2)
        ENNReal.ofNat_ne_top]
      refine isMinOn_iff.mpr fun z hz ↦ ?_
      calc (∑ i, (wn i : ℝ≥0∞) * TauCeti.wassersteinEDist 2
              ((TauCeti.Probability.gaussianWassersteinLaw 0 X :
                ProbabilityMeasure (EuclideanSpace ℝ n)) : Measure (EuclideanSpace ℝ n))
              ((μ i : ProbabilityMeasure (EuclideanSpace ℝ n)) :
                Measure (EuclideanSpace ℝ n)) ^ (2 : ℝ≥0∞).toReal)
          = ENNReal.ofReal (W⁻¹ * buresBarycenterCost w A X) := by
            rw [wasserstein_cost_gaussianWassersteinLaw_eq wn hA hX, hcost_scale]
        _ ≤ ENNReal.ofReal (W⁻¹ * buresBarycenterCost w A X_opt) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hW.le))
        _ = (∑ i, (wn i : ℝ≥0∞) * TauCeti.wassersteinEDist 2
              ((TauCeti.Probability.gaussianWassersteinLaw 0 X_opt :
                ProbabilityMeasure (EuclideanSpace ℝ n)) : Measure (EuclideanSpace ℝ n))
              ((μ i : ProbabilityMeasure (EuclideanSpace ℝ n)) :
                Measure (EuclideanSpace ℝ n)) ^ (2 : ℝ≥0∞).toReal) := by
            rw [wasserstein_cost_gaussianWassersteinLaw_eq wn hA hX_opt.posSemidef, hcost_scale]
        _ ≤ _ := isMinOn_iff.mp hmin_wspace z hz
    have hmem : TauCeti.Probability.gaussianWassersteinLaw 0 X ∈
        TauCeti.frechetBarycenters 2 (∑ i, wn i • Measure.dirac (μ i)) :=
      TauCeti.mem_frechetBarycenters.mpr hfrechet_X
    rw [hfrechet_uniq, Set.mem_singleton_iff] at hmem
    have hcov := congrArg
      (fun ν : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ n) ↦
        TauCeti.covMatrix ((ν.toProbabilityMeasure : ProbabilityMeasure (EuclideanSpace ℝ n)) :
          Measure (EuclideanSpace ℝ n))) hmem
    simpa only [TauCeti.Probability.gaussianWassersteinLaw_coe,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hX,
      TauCeti.Probability.covMatrix_multivariateGaussian _ hX_opt.posSemidef] using hcov
  have hiff_fix (X : Matrix n n ℝ) :
      (X.PosDef ∧ X = CFC.sqrt X⁻¹ *
        (∑ i, (w i / W) • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 * CFC.sqrt X⁻¹) ↔
        X = X_opt := by
    constructor
    · rintro ⟨hX, hEq⟩
      have hEq' := (posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff hX hwn_nonneg A).mp hEq
      exact huniq_fix X ⟨hX, by simpa only [hwn_coe] using hEq'⟩
    · rintro rfl
      refine ⟨hX_opt, (posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff hX_opt hwn_nonneg A).mpr ?_⟩
      simpa only [hwn_coe] using hfix
  have hiff_psd (X : Matrix n n ℝ) :
      (X.PosSemidef ∧ IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} X) ↔ X = X_opt := by
    refine ⟨fun ⟨hX, hminX⟩ ↦ heq_of_cost_le hX (isMinOn_iff.mp hminX X_opt hX_opt.posSemidef), ?_⟩
    rintro rfl
    exact ⟨hX_opt.posSemidef, hmin_psd_opt⟩
  have hiff_pd (X : Matrix n n ℝ) :
      (X.PosDef ∧ IsMinOn (buresBarycenterCost w A) {Y | Y.PosDef} X) ↔ X = X_opt := by
    refine ⟨fun ⟨hX, hminX⟩ ↦ heq_of_cost_le hX.posSemidef (isMinOn_iff.mp hminX X_opt hX_opt), ?_⟩
    rintro rfl
    exact ⟨hX_opt, isMinOn_iff.mpr fun Y hY ↦ isMinOn_iff.mp hmin_psd_opt Y hY.posSemidef⟩
  have hsdp_opt : ∃ K_opt : ι → Matrix n n ℝ,
      (X_opt, K_opt) ∈ buresBarycenterSDPFeasible n ι ∧
        IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) (X_opt, K_opt) :=
    (isMinOn_buresBarycenterCost_posSemidef_iff_exists_sdp hw hA).mp
      ⟨hX_opt.posSemidef, hmin_psd_opt⟩
  have hsdp_fst : ∀ p ∈ buresBarycenterSDPFeasible n ι,
      IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) p → p.1 = X_opt := by
    intro p hp hmin_p
    have hp_min : p.1.PosSemidef ∧ IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} p.1 :=
      (isMinOn_buresBarycenterCost_posSemidef_iff_exists_sdp hw hA).mpr
        ⟨p.2, hp, by simpa only [Prod.mk.eta] using hmin_p⟩
    exact (hiff_psd p.1).mp hp_min
  exact ⟨X_opt, hX_opt, hiff_fix, hiff_psd, hiff_pd, hsdp_opt, hsdp_fst⟩

/-- Every optimal solution `p` of the multi-block barycenter SDP shares the same positive-definite
first component `p.1` when `∀ i, 0 ≤ w i`, `∀ i, (A i).PosSemidef`, and
`∃ i₀, 0 < w i₀ ∧ (A i₀).PosDef`. -/
theorem fst_eq_of_isMinOn_buresBarycenterSDPCost {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hpos : ∃ i₀, 0 < w i₀ ∧ (A i₀).PosDef)
    {p q : Matrix n n ℝ × (ι → Matrix n n ℝ)}
    (hp : p ∈ buresBarycenterSDPFeasible n ι)
    (hp_min : IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) p)
    (hq : q ∈ buresBarycenterSDPFeasible n ι)
    (hq_min : IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) q) :
    p.1 = q.1 := by
  obtain ⟨X_opt, _, _, _, _, _, hsdp_fst⟩ :=
    existsUnique_posDef_buresBarycenter_and_fixedPoint hw hA hpos
  rw [hsdp_fst p hp hp_min, hsdp_fst q hq hq_min]

/-- **Direct specialization to unit-sum weights (`∑ i, w i = 1`)**: when `∑ i, w i = 1`, equation
(263) holds directly without an extra normalization factor, and its unique positive-definite
solution `X_opt` is the unique positive-semidefinite minimizer of `buresBarycenterCost w A` and the
unique first component of every optimal solution of `buresBarycenterSDPCost w A`. -/
theorem existsUnique_posDef_buresBarycenter_eq263_of_sum_eq_one {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hpos : ∃ i₀, 0 < w i₀ ∧ (A i₀).PosDef) :
    ∃! X_opt : Matrix n n ℝ,
      X_opt.PosDef ∧
        X_opt = CFC.sqrt X_opt⁻¹ *
          (∑ i, w i • CFC.sqrt (CFC.sqrt X_opt * A i * CFC.sqrt X_opt)) ^ 2 *
            CFC.sqrt X_opt⁻¹ ∧
        IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} X_opt := by
  obtain ⟨X_opt, hX_opt, hiff_fix, hiff_psd, _, _, _⟩ :=
    existsUnique_posDef_buresBarycenter_and_fixedPoint hw hA hpos
  simp only [hsum, div_one] at hiff_fix
  refine ⟨X_opt, ⟨hX_opt, ((hiff_fix X_opt).mpr rfl).2, ((hiff_psd X_opt).mpr rfl).2⟩, ?_⟩
  rintro X ⟨hX, hEq, _⟩
  exact (hiff_fix X).mp ⟨hX, hEq⟩

end FixedPointAndUniqueness

/-! ### 4. Scaling Law of the Unnormalized Fixed-Point Equation and Table 1 Analysis -/

section UnnormalizedScalingAndTable1

section GeneralScaling

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]

/-- **Exact quadratic weight-scaling law for the literal unnormalized fixed-point equation (263)**:
suppose `∀ i, 0 ≤ w i`, `∀ i, (A i).PosSemidef`, and `X_opt` is positive definite and minimizes
`buresBarycenterCost w A` on `{Y | Y.PosSemidef}` (with `∃ i₀, 0 < w i₀ ∧ (A i₀).PosDef`). Then a
matrix `X` is positive definite and solves the unnormalized equation
`X = CFC.sqrt X⁻¹ * (∑ i, w i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 * CFC.sqrt X⁻¹`
if and only if `X = (∑ i, w i) ^ 2 • X_opt`. Moreover, when `[Nonempty n]`, `(∑ i, w i) ^ 2 • X_opt`
equals `X_opt` if and only if `∑ i, w i = 1`. -/
theorem posDef_unnormalized_eq263_iff_smul_sq {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hpos : ∃ i₀, 0 < w i₀ ∧ (A i₀).PosDef)
    {X_opt : Matrix n n ℝ} (hX_opt : X_opt.PosDef)
    (hmin_opt : IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} X_opt) :
    (∀ X : Matrix n n ℝ,
      (X.PosDef ∧ X = CFC.sqrt X⁻¹ *
        (∑ i, w i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 * CFC.sqrt X⁻¹) ↔
        X = (∑ i, w i) ^ 2 • X_opt) ∧
      ([Nonempty n] → ((∑ i, w i) ^ 2 • X_opt = X_opt ↔ ∑ i, w i = 1)) := by
  have ⟨i₀, hwi₀, _⟩ := hpos
  set W : ℝ := ∑ i, w i
  have hW : 0 < W := sum_pos_of_nonneg_of_pos hw hwi₀
  have hWsq_pos : 0 < W ^ 2 := sq_pos_of_pos hW
  obtain ⟨X₀, _, hiff_fix, hiff_psd, _, _, _⟩ :=
    existsUnique_posDef_buresBarycenter_and_fixedPoint hw hA hpos
  have hX₀_eq : X_opt = X₀ := (hiff_psd X_opt).mp ⟨hX_opt.posSemidef, hmin_opt⟩
  subst X₀
  have hwn_nonneg (i : ι) : 0 ≤ w i / W := div_nonneg (hw i) hW.le
  have hscale_sum {Y : Matrix n n ℝ} (hY : Y.PosDef) :
      ∑ i, w i • CFC.sqrt (CFC.sqrt (W ^ 2 • Y) * A i * CFC.sqrt (W ^ 2 • Y)) =
        W ^ 2 • ∑ i, (w i / W) • CFC.sqrt (CFC.sqrt Y * A i * CFC.sqrt Y) := by
    have hsqrtY : CFC.sqrt (W ^ 2 • Y) = W • CFC.sqrt Y := by
      rw [cfc_sqrt_smul_posSemidef hWsq_pos.le hY.posSemidef, Real.sqrt_sq hW.le]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsand : CFC.sqrt (W ^ 2 • Y) * A i * CFC.sqrt (W ^ 2 • Y) =
        W ^ 2 • (CFC.sqrt Y * A i * CFC.sqrt Y) := by
      rw [hsqrtY, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
    rw [hsand, cfc_sqrt_smul_posSemidef hWsq_pos.le (posSemidef_sqrt_sandwich Y (hA i)),
      Real.sqrt_sq hW.le, smul_smul, smul_smul]
    congr 1
    field_simp [hW.ne']
  refine ⟨fun X ↦ ?_, ?_⟩
  · constructor
    · rintro ⟨hX, hEq⟩
      have hEq1 := (posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff hX hw A).mp hEq
      set Y : Matrix n n ℝ := (W ^ 2)⁻¹ • X
      have hY : Y.PosDef := hX.smul (inv_pos.mpr hWsq_pos)
      have hXY : W ^ 2 • Y = X := smul_inv_smul₀ hWsq_pos.ne' X
      rw [← hXY, hscale_sum hY] at hEq1
      have hY_fix : Y = ∑ i, (w i / W) • CFC.sqrt (CFC.sqrt Y * A i * CFC.sqrt Y) :=
        (inv_smul_smul₀ hWsq_pos.ne' Y).symm.trans
          ((congrArg ((W ^ 2)⁻¹ • ·) hEq1).trans (inv_smul_smul₀ hWsq_pos.ne' _))
      have hY_eq263 := (posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff hY hwn_nonneg A).mpr hY_fix
      have hY_opt : Y = X_opt := (hiff_fix Y).mp ⟨hY, hY_eq263⟩
      rw [← hXY, hY_opt]
    · rintro rfl
      have hX_pd : (W ^ 2 • X_opt).PosDef := hX_opt.smul hWsq_pos
      refine ⟨hX_pd, (posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff hX_pd hw A).mpr ?_⟩
      have hopt_fix := (posDef_eq_sqrt_inv_sq_mul_sqrt_inv_iff hX_opt hwn_nonneg A).mp
        ((hiff_fix X_opt).mpr rfl).2
      rw [hscale_sum hX_opt, ← hopt_fix]
  · intro hne
    obtain ⟨k⟩ := hne
    constructor
    · intro hsmul
      have hentry : (W ^ 2 • X_opt) k k = X_opt k k := congrArg (fun M ↦ M k k) hsmul
      simp only [Matrix.smul_apply, smul_eq_mul] at hentry
      have hWsq_one : W ^ 2 = 1 :=
        mul_right_cancel₀ hX_opt.diag_pos.ne' (hentry.trans (one_mul _).symm)
      nlinarith [hW]
    · intro hW1
      rw [hW1, one_pow, one_smul]

/-- **Strict discrepancy when `∑ i, w i ≠ 1`**: in nonempty dimension `[Nonempty n]`, whenever
`∑ i, w i ≠ 1`, the unique positive-definite solution `X_fp` of the literal unnormalized fixed-point
equation (263) and the unique positive-semidefinite Bures–Wasserstein barycenter `X_opt` satisfy
`X_fp = (∑ i, w i) ^ 2 • X_opt`, `X_fp ≠ X_opt`,
`buresBarycenterCost w A X_opt < buresBarycenterCost w A X_fp`, and `X_fp` is never the first
component of an optimal solution of the SDP `buresBarycenterSDPCost w A`. -/
theorem unnormalized_eq263_ne_buresBarycenter_of_sum_ne_one [Nonempty n]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hsum_ne : ∑ i, w i ≠ 1)
    {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).PosSemidef)
    (hpos : ∃ i₀, 0 < w i₀ ∧ (A i₀).PosDef) :
    ∃ X_opt X_fp : Matrix n n ℝ,
      X_opt.PosDef ∧ X_fp.PosDef ∧
        (∀ X : Matrix n n ℝ,
          (X.PosSemidef ∧ IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} X) ↔ X = X_opt) ∧
        (∀ X : Matrix n n ℝ,
          (X.PosDef ∧ X = CFC.sqrt X⁻¹ *
            (∑ i, w i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 * CFC.sqrt X⁻¹) ↔
            X = X_fp) ∧
        X_fp = (∑ i, w i) ^ 2 • X_opt ∧
        X_fp ≠ X_opt ∧
        buresBarycenterCost w A X_opt < buresBarycenterCost w A X_fp ∧
        (∀ p ∈ buresBarycenterSDPFeasible n ι,
          IsMinOn (buresBarycenterSDPCost w A) (buresBarycenterSDPFeasible n ι) p →
            p.1 ≠ X_fp) := by
  obtain ⟨X_opt, hX_opt, _, hiff_psd, _, _, hsdp_fst⟩ :=
    existsUnique_posDef_buresBarycenter_and_fixedPoint hw hA hpos
  have hmin_opt : IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} X_opt :=
    ((hiff_psd X_opt).mpr rfl).2
  obtain ⟨hiff_unnorm, hsmul_iff⟩ :=
    posDef_unnormalized_eq263_iff_smul_sq hw hA hpos hX_opt hmin_opt
  set X_fp : Matrix n n ℝ := (∑ i, w i) ^ 2 • X_opt
  have hX_fp_pd : X_fp.PosDef := ((hiff_unnorm X_fp).mpr rfl).1
  have hne : X_fp ≠ X_opt := fun heq ↦ hsum_ne (hsmul_iff.mp heq)
  have hlt : buresBarycenterCost w A X_opt < buresBarycenterCost w A X_fp := by
    refine lt_of_le_of_ne (isMinOn_iff.mp hmin_opt X_fp hX_fp_pd.posSemidef) ?_
    intro hcost_eq
    have hmin_fp : IsMinOn (buresBarycenterCost w A) {Y | Y.PosSemidef} X_fp :=
      isMinOn_iff.mpr fun Y hY ↦ hcost_eq ▸ isMinOn_iff.mp hmin_opt Y hY
    exact hne ((hiff_psd X_fp).mp ⟨hX_fp_pd.posSemidef, hmin_fp⟩)
  refine ⟨X_opt, X_fp, hX_opt, hX_fp_pd, hiff_psd, hiff_unnorm, rfl, hne, hlt, ?_⟩
  intro p hp hp_min hp_eq
  exact hne (hp_eq.symm.trans (hsdp_fst p hp hp_min))

end GeneralScaling

/-- The five-element weight vector `w = [0.8766, 0.6682, 1.0852, 1.1009, 0.524]` from Table 1
(Use Case 2, `"BW barycenter"`) of `arXiv:2303.03883v1`. -/
def table1Weights : Fin 5 → ℝ :=
  ![8766 / 10000, 6682 / 10000, 10852 / 10000, 11009 / 10000, 524 / 1000]

/-- Definitional expansion of `table1Weights`. -/
theorem table1Weights_def :
    table1Weights =
      ![8766 / 10000, 6682 / 10000, 10852 / 10000, 11009 / 10000, 524 / 1000] := rfl

/-- Every entry of `table1Weights` is strictly positive. -/
theorem table1Weights_pos (i : Fin 5) : 0 < table1Weights i := by
  rw [table1Weights_def]
  fin_cases i <;> norm_num

/-- The sum of `table1Weights` is `42549 / 10000` (`= 4.2549`). -/
theorem sum_table1Weights : ∑ i, table1Weights i = 42549 / 10000 := by
  rw [table1Weights_def, Fin.sum_univ_five]
  norm_num

/-- The Table 1 weight vector is unnormalized (`∑ i, table1Weights i ≠ 1`). -/
theorem sum_table1Weights_ne_one : ∑ i, table1Weights i ≠ 1 := by
  rw [sum_table1Weights]
  norm_num

/-- **Table 1 weight analysis for arbitrary `5 × 5` positive-definite matrices**: for any five
positive-definite `5 × 5` matrices `A : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ`, the unique
positive-definite solution `X_fp` of the literal unnormalized equation (263) with `table1Weights`
equals `(42549 / 10000) ^ 2 • X_opt` and differs strictly from the unique SDP / Bures–Wasserstein
barycenter `X_opt`, whereas normalizing `table1Weights` by `42549 / 10000` recovers `X_opt`. -/
theorem table1_weights_unnormalized_eq263_ne_sdp_barycenter_of_posDef
    {A : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ} (hA : ∀ i, (A i).PosDef) :
    ∃ X_opt X_fp : Matrix (Fin 5) (Fin 5) ℝ,
      X_opt.PosDef ∧ X_fp.PosDef ∧
        (∀ X : Matrix (Fin 5) (Fin 5) ℝ,
          (X.PosSemidef ∧ IsMinOn (buresBarycenterCost table1Weights A) {Y | Y.PosSemidef} X) ↔
            X = X_opt) ∧
        (∀ X : Matrix (Fin 5) (Fin 5) ℝ,
          (X.PosDef ∧ X = CFC.sqrt X⁻¹ *
            (∑ i, (table1Weights i / (42549 / 10000)) •
              CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 * CFC.sqrt X⁻¹) ↔
            X = X_opt) ∧
        (∀ X : Matrix (Fin 5) (Fin 5) ℝ,
          (X.PosDef ∧ X = CFC.sqrt X⁻¹ *
            (∑ i, table1Weights i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 *
              CFC.sqrt X⁻¹) ↔
            X = X_fp) ∧
        X_fp = (42549 / 10000 : ℝ) ^ 2 • X_opt ∧
        X_fp ≠ X_opt ∧
        buresBarycenterCost table1Weights A X_opt < buresBarycenterCost table1Weights A X_fp ∧
        (∀ p ∈ buresBarycenterSDPFeasible (Fin 5) (Fin 5),
          IsMinOn (buresBarycenterSDPCost table1Weights A)
            (buresBarycenterSDPFeasible (Fin 5) (Fin 5)) p → p.1 = X_opt ∧ p.1 ≠ X_fp) := by
  have hw : ∀ i, 0 ≤ table1Weights i := fun i ↦ (table1Weights_pos i).le
  have hA_psd : ∀ i, (A i).PosSemidef := fun i ↦ (hA i).posSemidef
  have hpos : ∃ i₀, 0 < table1Weights i₀ ∧ (A i₀).PosDef := ⟨0, table1Weights_pos 0, hA 0⟩
  obtain ⟨X_opt, hX_opt, hiff_fix_norm, hiff_psd, _, _, hsdp_fst⟩ :=
    existsUnique_posDef_buresBarycenter_and_fixedPoint hw hA_psd hpos
  obtain ⟨X_opt', X_fp, _, hX_fp, hiff_psd', hiff_unnorm, hfp_eq, hne, hlt, hsdp_ne⟩ :=
    unnormalized_eq263_ne_buresBarycenter_of_sum_ne_one hw sum_table1Weights_ne_one hA_psd hpos
  have hopt_eq : X_opt' = X_opt :=
    (hiff_psd X_opt').mp ((hiff_psd' X_opt').mpr rfl)
  subst X_opt'
  rw [sum_table1Weights] at hiff_fix_norm hfp_eq
  refine ⟨X_opt, X_fp, hX_opt, hX_fp, hiff_psd, hiff_fix_norm, hiff_unnorm, hfp_eq, hne, hlt, ?_⟩
  intro p hp hp_min
  exact ⟨hsdp_fst p hp hp_min, hsdp_ne p hp hp_min⟩

/-- **Unconditional `5 × 5` positive-definite counterexample for the unnormalized fixed-point
equation (263) with Table 1 weights**: there exist five pairwise distinct positive-definite `5 × 5`
real matrices `A` for which `∑ i, table1Weights i = 42549 / 10000 ≠ 1` and the unique
positive-definite solution `X_fp` of unnormalized equation (263) satisfies
`X_fp = (42549 / 10000) ^ 2 • X_opt ≠ X_opt`, whereas the normalized fixed-point equation and the
multi-block SDP both uniquely yield `X_opt`. -/
theorem table1_weights_unnormalized_eq263_ne_sdp_barycenter :
    (∑ i, table1Weights i = 42549 / 10000 ∧ ∑ i, table1Weights i ≠ 1) ∧
      ∃ A : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ,
        (∀ i, (A i).PosDef) ∧ Function.Injective A ∧
        ∃ X_opt X_fp : Matrix (Fin 5) (Fin 5) ℝ,
          X_opt.PosDef ∧ X_fp.PosDef ∧
            (∀ X : Matrix (Fin 5) (Fin 5) ℝ,
              (X.PosSemidef ∧ IsMinOn (buresBarycenterCost table1Weights A) {Y | Y.PosSemidef} X) ↔
                X = X_opt) ∧
            (∀ X : Matrix (Fin 5) (Fin 5) ℝ,
              (X.PosDef ∧ X = CFC.sqrt X⁻¹ *
                (∑ i, (table1Weights i / (42549 / 10000)) •
                  CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 * CFC.sqrt X⁻¹) ↔
                X = X_opt) ∧
            (∀ X : Matrix (Fin 5) (Fin 5) ℝ,
              (X.PosDef ∧ X = CFC.sqrt X⁻¹ *
                (∑ i, table1Weights i • CFC.sqrt (CFC.sqrt X * A i * CFC.sqrt X)) ^ 2 *
                  CFC.sqrt X⁻¹) ↔
                X = X_fp) ∧
            X_fp = (42549 / 10000 : ℝ) ^ 2 • X_opt ∧
            X_fp ≠ X_opt ∧
            buresBarycenterCost table1Weights A X_opt <
              buresBarycenterCost table1Weights A X_fp := by
  let A : Fin 5 → Matrix (Fin 5) (Fin 5) ℝ :=
    fun i ↦ diagonal fun j ↦ ((i.val : ℝ) + (j.val : ℝ) + 1) ^ 2
  have hA : ∀ i, (A i).PosDef := fun i ↦
    PosDef.diagonal fun j ↦ by positivity
  have hinj : Function.Injective A := by
    intro i₁ i₂ heq
    have h00 : A i₁ 0 0 = A i₂ 0 0 := congrFun (congrFun heq 0) 0
    simp only [A, diagonal_apply_eq, Fin.val_zero, Nat.cast_zero, add_zero] at h00
    have hlin : (i₁.val : ℝ) + 1 = (i₂.val : ℝ) + 1 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp h00
    exact Fin.ext (Nat.cast_injective (add_right_cancel hlin))
  obtain ⟨X_opt, X_fp, hX_opt, hX_fp, hpsd, hnorm, hunnorm, hfp_eq, hne, hlt, _⟩ :=
    table1_weights_unnormalized_eq263_ne_sdp_barycenter_of_posDef hA
  exact ⟨⟨sum_table1Weights, sum_table1Weights_ne_one⟩, A, hA, hinj,
    X_opt, X_fp, hX_opt, hX_fp, hpsd, hnorm, hunnorm, hfp_eq, hne, hlt⟩

end UnnormalizedScalingAndTable1

end Papers.arxiv_2303_03883

end

end
