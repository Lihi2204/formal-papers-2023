module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoyong Gu and Junfeng Yang, "Tight Convergence Rate in Subgradient Norm of the Proximal Point
Algorithm", arXiv:2301.03175 (v1), https://arxiv.org/abs/2301.03175v1. Original paper copyright (c)
2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_03175/README.md.
-/

public import Papers.arxiv_2301_03175.ConvexInterpolation
public import Papers.arxiv_2301_03175.SumOfSquares
public import TauCeti.Analysis.Matrix.GramFactorization

import TauCeti.Data.EReal.Operations

/-!
# Performance Estimation Framework, Gram SDP Reformulation, and Variable-Metric Bijection

This module formalizes the performance estimation problem (PEP) methodology and semidefinite
programming (SDP) reformulations of Guoyong Gu and Junfeng Yang, *Tight Convergence Rate in
Subgradient Norm of the Proximal Point Algorithm* (`arXiv:2301.03175v1`), building on the finite
$\mathcal{F}_{0,\infty}$ nonsmooth convex interpolation results in
`Papers.arxiv_2301_03175.ConvexInterpolation` (`ConvexInterpolation.lean`) and the
sum-of-squares bounds in `Papers.arxiv_2301_03175.SumOfSquares` (`SumOfSquares.lean`). It covers
the exact equivalence between the infinite-dimensional proximal point performance estimation
problem and the finite-dimensional quadratic performance estimation problem, the rank-constrained
and rank-dropped Gram-matrix SDP reformulations with zero relaxation gap, the analytical primal
optimal trajectory and active constraint equalities, and the $B^{-1/2}$ bijection to the
$B$-weighted quadratic PEP.

All declarations live in `namespace Papers.arxiv_2301_03175` and all proofs use only standard
Lean axioms.

## Main declarations & source correspondence

Read against `main.tex` (`arXiv:2301.03175v1`, Sections 2, 3.1, 4):

* ** and  equivalence** (Section 2.1, Equation (2.1), lines
  263–380; using $\mathcal{F}_{0,\infty}$ interpolation from `ConvexInterpolation.lean`):
  `Papers.arxiv_2301_03175.IsPEPFeasible`, `Papers.arxiv_2301_03175.IsQuadPEPFeasible`,
  `Papers.arxiv_2301_03175.isQuadPEPFeasible_of_isPEPFeasible`,
  `Papers.arxiv_2301_03175.exists_isPEPFeasible_of_isQuadPEPFeasible`,
  `Papers.arxiv_2301_03175.exists_isPEPFeasible_norm_sq_eq_iff`,
  `Papers.arxiv_2301_03175.quadPEP_objective_le`.
* **Gram-matrix and primal SDP reformulation** (Section 2.1, lines 381–420):
  `Papers.arxiv_2301_03175.iterateMatrix`, `Papers.arxiv_2301_03175.IsGramSDPFeasible`,
  `Papers.arxiv_2301_03175.gramSDPObjective`,
  `Papers.arxiv_2301_03175.exists_isQuadPEPFeasible_iff_exists_isGramSDPFeasible_rank_le`,
  `Papers.arxiv_2301_03175.isGramSDPFeasible_bound`,
  `Papers.arxiv_2301_03175.exists_isGramSDPFeasible_rank_le_one_eq`,
  `Papers.arxiv_2301_03175.isGreatest_gramSDPObjective`,
  `Papers.arxiv_2301_03175.isGreatest_quadPEP_objective`,
  `Papers.arxiv_2301_03175.isGreatest_pep_objective`.
* **Analytical primal optimal trajectory $(P, F)$ and constraint activeness** (Section 3.1, lines
  477–496): `Papers.arxiv_2301_03175.primalOptX`, `Papers.arxiv_2301_03175.primalOptF`,
  `Papers.arxiv_2301_03175.primalOptX_subgradient_eq`,
  `Papers.arxiv_2301_03175.norm_primalOptX_zero_sq`,
  `Papers.arxiv_2301_03175.primalOptF_self`,
  `Papers.arxiv_2301_03175.primalOptF_add_inner_neg_eq_zero`,
  `Papers.arxiv_2301_03175.primalOptF_add_inner_sub_eq`,
  `Papers.arxiv_2301_03175.isQuadPEPFeasible_primalOpt`,
  `Papers.arxiv_2301_03175.primalOpt_objective_eq`,
  `Papers.arxiv_2301_03175.lagrangianA3_primalOptX_eq_zero`.
* ** $B$-weighted quadratic PEP bijection** (Section 4, Equation (4.3),
  lines 716–742): `Papers.arxiv_2301_03175.IsGenQuadPEPFeasible`,
  `Papers.arxiv_2301_03175.isGenQuadPEPFeasible_inv_sqrt_iff`,
  `Papers.arxiv_2301_03175.isQuadPEPFeasible_sqrt_iff`,
  `Papers.arxiv_2301_03175.genQuadPEP_objective_eq_quadPEP_objective`,
  `Papers.arxiv_2301_03175.genQuadPEP_objective_le`,
  `Papers.arxiv_2301_03175.exists_isGenQuadPEPFeasible_objective_eq_iff`,
  `Papers.arxiv_2301_03175.isGreatest_genQuadPEP_objective`,
  `Papers.arxiv_2301_03175.isGenQuadPEPFeasible_of_isPPASeq`.

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_03175

open Set Optimization.ProxMoreau
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

/-! ### Exact Equivalence Between `(PEP)` and Quadratic PEP -/

section PEPEquivalence

private lemma one_toEuclideanLin_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by simp [Matrix.toEuclideanLin]

private lemma norm_inv_smul_sq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a : ℝ) (v : H) : ‖a⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 / a ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_mul_inv, mul_comm]

private lemma shift_prox_interpolation_ineqs {n N : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i ∈ Finset.Icc 1 N, 0 < α i) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hprox : ∀ i ∈ Finset.Icc 1 N, x i ∈ scaledWeightedProxSet B f (α i) (x (i - 1)))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f Set.univ xStar) :
    let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ x i - xStar
    let fVal : ℕ → ℝ := fun i ↦ (f (x i)).toReal - (f xStar).toReal
    (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
      (∀ i ∈ Finset.Icc 1 N,
        fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (x' (i - 1) - x' i), -x' i⟫_ℝ ≤ 0) ∧
      (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
        fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (x' (i - 1) - x' i), x' j - x' i⟫_ℝ ≤ fVal j) := by
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ x i - xStar
  let g : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ (α i)⁻¹ • B.toEuclideanLin (x' (i - 1) - x' i)
  let fVal : ℕ → ℝ := fun i ↦ (f (x i)).toReal - (f xStar).toReal
  let f' : EuclideanSpace ℝ (Fin n) → EReal := shiftAtMin f xStar
  have hStar := apply_ne_bot_and_ne_top_of_isMinOn hf.isProper hxStar
  have hf' : IsClosedProperConvex f' := isClosedProperConvex_shiftAtMin hf xStar
  refine isConvexInterpolable_zero_cons_iff.mp ?_
  rw [isConvexInterpolable_iff]
  refine ⟨f', hf', Fin.cases ?_ fun a ↦ ?_⟩
  · rw [zeroAugmentedPts_zero]
    exact ⟨by simpa only [EReal.coe_zero, f'] using shiftAtMin_zero_of_ne hStar.1 hStar.2,
      zero_mem_subdifferential_of_isMinOn _ hf'.isProper (isMinOn_shiftAtMin_zero hxStar)⟩
  · rw [zeroAugmentedPts_succ]
    have hi : a.1 + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmem := (mem_scaledWeightedProxSet_iff_mem_subdifferential hB hf.isProper
      hf.convex_epigraph (hα (a.1 + 1) hi)).mp (hprox (a.1 + 1) hi)
    have hbot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ _) hmem
    have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ _) hmem
    have hdiff : x' (a.1 + 1 - 1) - x' (a.1 + 1) = x (a.1 + 1 - 1) - x (a.1 + 1) := by
      dsimp only [x']; abel
    refine ⟨?_, ?_⟩
    · dsimp only [f', x', fVal]
      rw [shiftAtMin_def, sub_add_cancel, EReal.coe_sub]
      congr 1; exact (EReal.coe_toReal htop hbot).symm
    · dsimp only [f', x', g]
      rw [mem_subdifferential_shiftAtMin_iff, sub_add_cancel, hdiff]; exact hmem

/-- Feasibility predicate for the Euclidean proximal point performance estimation problem: `f` is
closed, proper, and convex on `EuclideanSpace ℝ (Fin n)`, `xStar` globally minimizes `f` with
`‖x 0 - xStar‖ ≤ R`, each `x i` (`1 ≤ i ≤ N`) is a Euclidean proximal step from `x (i - 1)` with
step size `α i`, and `gN = (α N)⁻¹ • (x (N - 1) - x N) ∈ ∂f(x N)`. -/
def IsPEPFeasible (n : ℕ) (α : ℕ → ℝ) (N : ℕ) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EReal) (xStar : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (gN : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsClosedProperConvex f ∧ ‖x 0 - xStar‖ ≤ R ∧ IsMinOn f Set.univ xStar ∧
    (∀ i ∈ Finset.Icc 1 N, x i ∈ scaledWeightedProxSet 1 f (α i) (x (i - 1))) ∧
    gN = (α N)⁻¹ • (x (N - 1) - x N) ∧
    gN ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (x N)

theorem isPEPFeasible_def (n : ℕ) (α : ℕ → ℝ) (N : ℕ) (R : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EReal) (xStar gN : EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsPEPFeasible n α N R f xStar x gN =
      (IsClosedProperConvex f ∧ ‖x 0 - xStar‖ ≤ R ∧ IsMinOn f Set.univ xStar ∧
        (∀ i ∈ Finset.Icc 1 N, x i ∈ scaledWeightedProxSet 1 f (α i) (x (i - 1))) ∧
        gN = (α N)⁻¹ • (x (N - 1) - x N) ∧
        gN ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (x N)) := by rfl

@[simp, grind =] theorem isPEPFeasible_iff {n N : ℕ} {α : ℕ → ℝ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {xStar gN : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsPEPFeasible n α N R f xStar x gN ↔
      IsClosedProperConvex f ∧ ‖x 0 - xStar‖ ≤ R ∧ IsMinOn f Set.univ xStar ∧
        (∀ i ∈ Finset.Icc 1 N, x i ∈ scaledWeightedProxSet 1 f (α i) (x (i - 1))) ∧
        gN = (α N)⁻¹ • (x (N - 1) - x N) ∧
        gN ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (x N) := by
  rw [isPEPFeasible_def]

/-- Feasibility predicate for the finite-dimensional quadratic performance estimation problem on
`EuclideanSpace ℝ (Fin n)`: `‖x 0‖ ^ 2 ≤ R ^ 2`, `0 ≤ fVal i` (`1 ≤ i ≤ N`),
`fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0` (`1 ≤ i ≤ N`), and
`fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j` (`1 ≤ i, j ≤ N`, `i ≠ j`). -/
def IsQuadPEPFeasible (n : ℕ) (α : ℕ → ℝ) (N : ℕ) (R : ℝ)
    (fVal : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖x 0‖ ^ 2 ≤ R ^ 2 ∧ (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
    (∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0) ∧
    (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j)

theorem isQuadPEPFeasible_def (n : ℕ) (α : ℕ → ℝ) (N : ℕ) (R : ℝ)
    (fVal : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsQuadPEPFeasible n α N R fVal x = (‖x 0‖ ^ 2 ≤ R ^ 2 ∧ (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
      (∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0) ∧
      (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
        fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j)) := by rfl

@[simp, grind =] theorem isQuadPEPFeasible_iff {n N : ℕ} {α : ℕ → ℝ} {R : ℝ}
    {fVal : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsQuadPEPFeasible n α N R fVal x ↔ ‖x 0‖ ^ 2 ≤ R ^ 2 ∧ (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
      (∀ i ∈ Finset.Icc 1 N, fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ ≤ 0) ∧
      (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
        fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ ≤ fVal j) := by
  rw [isQuadPEPFeasible_def]

private lemma isQuadPEPFeasible_smul {n N : ℕ} {α : ℕ → ℝ} {R : ℝ} {fVal : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (s : ℝ) (hQuad : IsQuadPEPFeasible n α N R fVal x) :
    IsQuadPEPFeasible n α N (s * R) (fun i ↦ s ^ 2 * fVal i) (fun i ↦ s • x i) ∧
      ‖(s • x (N - 1)) - (s • x N)‖ ^ 2 / (α N) ^ 2 =
        s ^ 2 * (‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2) := by
  rw [isQuadPEPFeasible_iff] at hQuad
  obtain ⟨hx0, hf_nonneg, hOpt, hInterp⟩ := hQuad
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  refine ⟨?_, by rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc]⟩
  rw [isQuadPEPFeasible_iff]
  refine ⟨?_, fun i hi ↦ mul_nonneg hs2 (hf_nonneg i hi), fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left hx0 hs2
  · have hlin : s ^ 2 * fVal i + ⟪(α i)⁻¹ • (s • x (i - 1) - s • x i), -(s • x i)⟫_ℝ =
        s ^ 2 * (fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ) := by
      rw [← smul_sub, smul_comm, ← smul_neg, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hlin]; exact mul_nonpos_of_nonneg_of_nonpos hs2 (hOpt i hi)
  · have hlin : s ^ 2 * fVal i + ⟪(α i)⁻¹ • (s • x (i - 1) - s • x i), s • x j - s • x i⟫_ℝ =
        s ^ 2 * (fVal i + ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ) := by
      rw [← smul_sub, ← smul_sub, smul_comm, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hlin]; exact mul_le_mul_of_nonneg_left (hInterp i hi j hj hij) hs2

/-- **Forward reduction from `IsPEPFeasible` to `IsQuadPEPFeasible`.** Recentering any feasible
tuple `(f, xStar, x, gN)` by `x' i = x i - xStar` and `fVal i = (f (x i)).toReal - (f xStar).toReal`
produces a feasible quadratic PEP tuple preserving the squared final subgradient norm. -/
theorem isQuadPEPFeasible_of_isPEPFeasible {n N : ℕ} {α : ℕ → ℝ} {R : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EReal} {xStar gN : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hα : ∀ i ∈ Finset.Icc 1 N, 0 < α i)
    (hPEP : IsPEPFeasible n α N R f xStar x gN) :
    let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ x i - xStar
    let fVal : ℕ → ℝ := fun i ↦ (f (x i)).toReal - (f xStar).toReal
    IsQuadPEPFeasible n α N R fVal x' ∧
      ‖(α N)⁻¹ • (x' (N - 1) - x' N)‖ ^ 2 = ‖gN‖ ^ 2 ∧
      ‖x' (N - 1) - x' N‖ ^ 2 / (α N) ^ 2 = ‖gN‖ ^ 2 := by
  rw [isPEPFeasible_iff] at hPEP
  obtain ⟨hf, hx0, hxStar, hprox, hgN_eq, _⟩ := hPEP
  obtain ⟨hf_nonneg, hOpt, hInterp⟩ :=
    shift_prox_interpolation_ineqs Matrix.PosDef.one hf hα hprox hxStar
  simp only [one_toEuclideanLin_apply] at hOpt hInterp
  have hsubN : (x (N - 1) - xStar) - (x N - xStar) = x (N - 1) - x N := by abel
  refine ⟨?_, by rw [hsubN, hgN_eq], by rw [hsubN, hgN_eq, norm_inv_smul_sq]⟩
  rw [isQuadPEPFeasible_iff]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) hx0 2, hf_nonneg, hOpt, hInterp⟩

/-- **Backward reconstruction of `IsPEPFeasible` from `IsQuadPEPFeasible`.** For `1 ≤ N`, positive
step sizes on `[1, N]`, and `0 ≤ R`, any feasible quadratic PEP tuple `(fVal, x)` is interpolated
by a closed proper convex functional `f` with `xStar = 0`, `f 0 = 0`, `f (x i) = fVal i` on
`[1, N]`, and squared final subgradient norm `‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2`. -/
theorem exists_isPEPFeasible_of_isQuadPEPFeasible {n N : ℕ} {α : ℕ → ℝ} {R : ℝ}
    {fVal : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} (hN : 1 ≤ N)
    (hα : ∀ i ∈ Finset.Icc 1 N, 0 < α i) (hR : 0 ≤ R) (hQuad : IsQuadPEPFeasible n α N R fVal x) :
    ∃ f : EuclideanSpace ℝ (Fin n) → EReal,
      f 0 = 0 ∧ (∀ i ∈ Finset.Icc 1 N, f (x i) = (fVal i : EReal)) ∧
      IsPEPFeasible n α N R f 0 x ((α N)⁻¹ • (x (N - 1) - x N)) ∧
      ‖(α N)⁻¹ • (x (N - 1) - x N)‖ ^ 2 = ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 := by
  rw [isQuadPEPFeasible_iff] at hQuad
  obtain ⟨hx0_sq, hf_nonneg, hOpt, hInterp⟩ := hQuad
  let g : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ (α i)⁻¹ • (x (i - 1) - x i)
  have hinterp : IsConvexInterpolable (zeroAugmentedPts N x g fVal) :=
    isConvexInterpolable_zero_cons_iff.mpr ⟨hf_nonneg, hOpt, hInterp⟩
  rw [isConvexInterpolable_iff] at hinterp
  obtain ⟨f, hf, hpts⟩ := hinterp
  have h0 := hpts 0; rw [zeroAugmentedPts_zero] at h0
  have hi_spec (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
      f (x i) = (fVal i : EReal) ∧
        g i ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f (x i) := by
    obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
    simpa only [zeroAugmentedPts_succ, Nat.sub_add_cancel hi1] using
      hpts (Fin.succ ⟨i - 1, by omega⟩)
  refine ⟨f, by simpa only [EReal.coe_zero] using h0.1, fun i hi ↦ (hi_spec i hi).1, ?_,
    norm_inv_smul_sq (α N) (x (N - 1) - x N)⟩
  rw [isPEPFeasible_iff]
  refine ⟨hf, by rw [sub_zero]; exact (abs_le_of_sq_le_sq' hx0_sq hR).2,
    (TauCeti.zero_mem_subdifferential_iff_isMinOn _ hf.isProper 0).mp h0.2, fun i hi ↦ ?_,
    rfl, (hi_spec N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).2⟩
  rw [mem_scaledWeightedProxSet_iff_mem_subdifferential Matrix.PosDef.one
    hf.isProper hf.convex_epigraph (hα i hi), one_toEuclideanLin_apply]
  exact (hi_spec i hi).2

/-- **Objective-value equivalence between `(PEP)` and `(quad-PEP)`.** For `1 ≤ N`, positive step
sizes on `[1, N]`, `0 ≤ R`, and `0 ≤ v`, `v` is attained as `‖gN‖` by a feasible `(PEP)` tuple if
and only if `v ^ 2` is attained as `‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2` by a feasible `(quad-PEP)`
tuple. -/
theorem exists_isPEPFeasible_norm_sq_eq_iff {n N : ℕ} {α : ℕ → ℝ} {R v : ℝ}
    (hN : 1 ≤ N) (hα : ∀ i ∈ Finset.Icc 1 N, 0 < α i) (hR : 0 ≤ R) (hv : 0 ≤ v) :
    (∃ f xStar x gN, IsPEPFeasible n α N R f xStar x gN ∧ ‖gN‖ = v) ↔
    (∃ fVal x, IsQuadPEPFeasible n α N R fVal x ∧ ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 = v ^ 2) := by
  refine ⟨fun ⟨_, _, _, _, hPEP, hv'⟩ ↦ ?_, fun ⟨_, x, hQuad, hobj⟩ ↦ ?_⟩
  · obtain ⟨hQuad, _, hobj⟩ := isQuadPEPFeasible_of_isPEPFeasible hα hPEP
    exact ⟨_, _, hQuad, hv' ▸ hobj⟩
  · obtain ⟨f, _, _, hPEP, hnorm_sq⟩ := exists_isPEPFeasible_of_isQuadPEPFeasible hN hα hR hQuad
    exact ⟨f, 0, x, (α N)⁻¹ • (x (N - 1) - x N), hPEP,
      (sq_eq_sq₀ (norm_nonneg _) hv).mp (hnorm_sq.trans hobj)⟩

/-- **Upper bound `(R / stepSum α 1 N) ^ 2` on the `(quad-PEP)` objective.** Every feasible tuple
`(fVal, x)` of `IsQuadPEPFeasible n α N R` satisfies
`‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 ≤ (R / stepSum α 1 N) ^ 2` for `1 ≤ N` and positive step sizes
on `[1, N]`. -/
theorem quadPEP_objective_le {n N : ℕ} {α : ℕ → ℝ} {R : ℝ}
    {fVal : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} (hN : 1 ≤ N)
    (hα : ∀ i ∈ Finset.Icc 1 N, 0 < α i) (hQuad : IsQuadPEPFeasible n α N R fVal x) :
    ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 ≤ (R / stepSum α 1 N) ^ 2 := by
  rcases eq_or_ne R 0 with rfl | hR_ne
  · rw [isQuadPEPFeasible_iff] at hQuad; obtain ⟨hx0, hf_nonneg, hOpt, _⟩ := hQuad
    have hx_zero (k : ℕ) (hk : k ≤ N) : x k = 0 := by
      induction k with
      | zero =>
        have h0 : ‖x 0‖ ^ 2 ≤ 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using hx0
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x 0)])
      | succ k ih =>
        have hk1 : k + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hk⟩
        have hopt_k := hOpt (k + 1) hk1
        rw [Nat.add_sub_cancel, ih (Nat.le_of_succ_le hk), zero_sub, smul_neg, inner_neg_left,
          inner_neg_right, neg_neg, real_inner_smul_left, real_inner_self_eq_norm_sq] at hopt_k
        have hsq : ‖x (k + 1)‖ ^ 2 ≤ 0 := by
          nlinarith [inv_pos.mpr (hα (k + 1) hk1), hf_nonneg (k + 1) hk1]
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (x (k + 1))])
    rw [hx_zero (N - 1) (by omega), hx_zero N le_rfl, sub_self, norm_zero]; simp
  · have hR2_pos : 0 < R ^ 2 := sq_pos_of_ne_zero hR_ne
    obtain ⟨hUnit, hscale⟩ := isQuadPEPFeasible_smul R⁻¹ hQuad
    rw [inv_mul_cancel₀ hR_ne, isQuadPEPFeasible_iff, one_pow] at hUnit
    obtain ⟨hxS0, hfS, hOptS, hInterpS⟩ := hUnit
    have hbound := unit_radius_subgradient_norm_sq_le (fVal := fun i ↦ R⁻¹ ^ 2 * fVal i)
      (x := fun i ↦ R⁻¹ • x i) hN hα hxS0 (hfS N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)) hOptS hInterpS
    rw [norm_inv_smul_sq, hscale, inv_pow] at hbound
    have hmul := mul_le_mul_of_nonneg_left hbound hR2_pos.le
    rw [mul_inv_cancel_left₀ hR2_pos.ne'] at hmul
    simpa only [div_pow, mul_one_div] using hmul
end PEPEquivalence

/-! ### Gram-Matrix Rank-Constrained and Primal SDP Reformulations -/

section GramSDP

/-- Matrix `P = [x 0, x 1, ..., x N] ∈ ℝ^{n × (N + 1)}` gathering the first `N + 1` iterates as
columns. -/
def iterateMatrix {n : ℕ} (N : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin (N + 1)) ℝ := Matrix.of fun r c ↦ x c.1 r

theorem iterateMatrix_def {n : ℕ} (N : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    iterateMatrix N x = Matrix.of fun r c ↦ x c.1 r := by rfl

@[simp, grind =]
theorem iterateMatrix_apply {n : ℕ} (N : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (r : Fin n) (c : Fin (N + 1)) : iterateMatrix N x r c = x c.1 r := by rfl

private lemma inner_withLp_eq_conjTranspose_mul_self {n m : ℕ}
    (P : Matrix (Fin n) (Fin m) ℝ) (p q : Fin m) :
    ⟪(WithLp.toLp 2 fun r ↦ P r p : EuclideanSpace ℝ (Fin n)),
      WithLp.toLp 2 fun r ↦ P r q⟫_ℝ = (Pᴴ * P) p q := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma inner_eq_iterateMatrix_gram {n N : ℕ} (x : ℕ → EuclideanSpace ℝ (Fin n))
    (p q : Fin (N + 1)) :
    ⟪x p.1, x q.1⟫_ℝ = ((iterateMatrix N x)ᴴ * iterateMatrix N x) p q := by
  have hp : x p.1 = WithLp.toLp 2 fun r ↦ iterateMatrix N x r p := rfl
  have hq : x q.1 = WithLp.toLp 2 fun r ↦ iterateMatrix N x r q := rfl
  rw [hp, hq, inner_withLp_eq_conjTranspose_mul_self]

/-- Feasibility predicate for the primal Gram-matrix semidefinite program (SDP) over
`fVal : Fin N → ℝ` and `G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ` (with the rank constraint
dropped): `G.PosSemidef`, `G 0 0 ≤ R ^ 2`, `0 ≤ fVal i`, and the linear entry inequalities
representing the optimality and pairwise interpolation conditions of `(quad-PEP)`. -/
def IsGramSDPFeasible (α : ℕ → ℝ) (N : ℕ) (R : ℝ) (fVal : Fin N → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  G.PosSemidef ∧ G 0 0 ≤ R ^ 2 ∧ (∀ i : Fin N, 0 ≤ fVal i) ∧
    (∀ i : Fin N, fVal i + (α (i.1 + 1))⁻¹ * (G i.succ i.succ - G i.castSucc i.succ) ≤ 0) ∧
    (∀ i j : Fin N, i ≠ j →
      fVal i + (α (i.1 + 1))⁻¹ *
        (G i.castSucc j.succ - G i.castSucc i.succ - G i.succ j.succ + G i.succ i.succ) ≤ fVal j)

theorem isGramSDPFeasible_def (α : ℕ → ℝ) (N : ℕ) (R : ℝ) (fVal : Fin N → ℝ)
    (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsGramSDPFeasible α N R fVal G = (G.PosSemidef ∧ G 0 0 ≤ R ^ 2 ∧ (∀ i : Fin N, 0 ≤ fVal i) ∧
      (∀ i : Fin N, fVal i + (α (i.1 + 1))⁻¹ * (G i.succ i.succ - G i.castSucc i.succ) ≤ 0) ∧
      (∀ i j : Fin N, i ≠ j → fVal i + (α (i.1 + 1))⁻¹ *
        (G i.castSucc j.succ - G i.castSucc i.succ - G i.succ j.succ + G i.succ i.succ) ≤
          fVal j)) := by rfl

@[simp, grind =] theorem isGramSDPFeasible_iff {α : ℕ → ℝ} {N : ℕ} {R : ℝ} {fVal : Fin N → ℝ}
    {G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} :
    IsGramSDPFeasible α N R fVal G ↔ G.PosSemidef ∧ G 0 0 ≤ R ^ 2 ∧ (∀ i : Fin N, 0 ≤ fVal i) ∧
      (∀ i : Fin N, fVal i + (α (i.1 + 1))⁻¹ * (G i.succ i.succ - G i.castSucc i.succ) ≤ 0) ∧
      (∀ i j : Fin N, i ≠ j → fVal i + (α (i.1 + 1))⁻¹ *
        (G i.castSucc j.succ - G i.castSucc i.succ - G i.succ j.succ + G i.succ i.succ) ≤
          fVal j) := by rw [isGramSDPFeasible_def]

/-- Linear SDP objective `(G_{N-1,N-1} - 2 G_{N-1,N} + G_{N,N}) / α_N^2` corresponding to
`‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2` when `G` is the Gram matrix of `x 0, ..., x N`. -/
def gramSDPObjective (α : ℕ → ℝ) (N : ℕ) (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  (G ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ - 2 * G ⟨N - 1, by omega⟩ ⟨N, Nat.lt_succ_self N⟩ +
    G ⟨N, Nat.lt_succ_self N⟩ ⟨N, Nat.lt_succ_self N⟩) / (α N) ^ 2

theorem gramSDPObjective_def (α : ℕ → ℝ) (N : ℕ) (G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    gramSDPObjective α N G = (G ⟨N - 1, by omega⟩ ⟨N - 1, by omega⟩ -
      2 * G ⟨N - 1, by omega⟩ ⟨N, Nat.lt_succ_self N⟩ +
      G ⟨N, Nat.lt_succ_self N⟩ ⟨N, Nat.lt_succ_self N⟩) / (α N) ^ 2 := by rfl

private lemma isGramSDPFeasible_of_isQuadPEPFeasible {n N : ℕ} {α : ℕ → ℝ} {R : ℝ}
    {fVal : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} (hQuad : IsQuadPEPFeasible n α N R fVal x) :
    let G := (iterateMatrix N x)ᴴ * iterateMatrix N x
    IsGramSDPFeasible α N R (fun i ↦ fVal (i.1 + 1)) G ∧
      G.rank ≤ n ∧ gramSDPObjective α N G = ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 := by
  rw [isQuadPEPFeasible_iff] at hQuad
  obtain ⟨hx0, hf_nonneg, hOpt, hInterp⟩ := hQuad
  let P := iterateMatrix N x; let G := Pᴴ * P
  change IsGramSDPFeasible α N R (fun i ↦ fVal (i.1 + 1)) G ∧
    G.rank ≤ n ∧ gramSDPObjective α N G = ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2
  have hG (p q : Fin (N + 1)) : G p q = ⟪x p.1, x q.1⟫_ℝ := (inner_eq_iterateMatrix_gram x p q).symm
  have hpsd_rank : G.PosSemidef ∧ G.rank ≤ Fintype.card (Fin n) :=
    Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self.mpr ⟨P, rfl⟩
  rw [Fintype.card_fin] at hpsd_rank
  refine ⟨?_, hpsd_rank.2, ?_⟩
  · rw [isGramSDPFeasible_iff]
    refine ⟨hpsd_rank.1, ?_, fun i ↦ hf_nonneg (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hG 0 0, Fin.val_zero, real_inner_self_eq_norm_sq]; exact hx0
    · have h := hOpt (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hG, hG, Fin.val_succ, Fin.val_castSucc]
      rw [Nat.add_sub_cancel, real_inner_smul_left, inner_neg_right, inner_sub_left] at h
      exact le_of_eq_of_le (by ring) h
    · have h := hInterp (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (j.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun heq ↦ hij (Fin.ext (by omega)))
      rw [hG, hG, hG, hG, Fin.val_succ, Fin.val_succ, Fin.val_castSucc]
      rw [Nat.add_sub_cancel, real_inner_smul_left, inner_sub_left, inner_sub_right,
        inner_sub_right] at h
      exact le_of_eq_of_le (by ring) h
  · rw [gramSDPObjective_def, hG, hG, hG, norm_sub_sq_real, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]

private lemma exists_isQuadPEPFeasible_of_isGramSDPFeasible_rank_le {n N : ℕ} {α : ℕ → ℝ} {R : ℝ}
    {fVal : Fin N → ℝ} {G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hSDP : IsGramSDPFeasible α N R fVal G) (hrank : G.rank ≤ n) :
    ∃ fValNat x, IsQuadPEPFeasible n α N R fValNat x ∧
      ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 = gramSDPObjective α N G := by
  rw [isGramSDPFeasible_iff] at hSDP
  obtain ⟨hpsd, hG00, hf_nonneg, hOpt, hInterp⟩ := hSDP
  have hcard : G.rank ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hrank
  obtain ⟨P, rfl⟩ := Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self.mp ⟨hpsd, hcard⟩
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k < N + 1 then WithLp.toLp 2 (fun r ↦ P r ⟨k, hk⟩) else 0
  let fValNat : ℕ → ℝ := fun k ↦ if hk : 1 ≤ k ∧ k ≤ N then fVal ⟨k - 1, by omega⟩ else 0
  have hx_inner (p q : Fin (N + 1)) : (Pᴴ * P) p q = ⟪x p.1, x q.1⟫_ℝ := by
    dsimp only [x]; simp only [p.2, q.2, ↓reduceDIte]
    exact (inner_withLp_eq_conjTranspose_mul_self P p q).symm
  refine ⟨fValNat, x, ?_, ?_⟩
  · rw [isQuadPEPFeasible_iff]
    refine ⟨?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk l hl hkl ↦ ?_⟩
    · rw [hx_inner 0 0, Fin.val_zero, real_inner_self_eq_norm_sq] at hG00; exact hG00
    · obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      dsimp only [fValNat]; simp only [hk1, hkN, and_self, ↓reduceDIte]; exact hf_nonneg _
    · obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      have h := hOpt ⟨k - 1, by omega⟩
      rw [hx_inner, hx_inner, Fin.val_succ, Fin.val_castSucc, Nat.sub_add_cancel hk1] at h
      dsimp only [fValNat]; simp only [hk1, hkN, and_self, ↓reduceDIte]
      rw [real_inner_smul_left, inner_neg_right, inner_sub_left]; exact le_of_eq_of_le (by ring) h
    · obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk; obtain ⟨hl1, hlN⟩ := Finset.mem_Icc.mp hl
      have h := hInterp ⟨k - 1, by omega⟩ ⟨l - 1, by omega⟩ fun heq ↦
        hkl (by have := congrArg Fin.val heq; dsimp at this; omega)
      rw [hx_inner, hx_inner, hx_inner, hx_inner, Fin.val_succ, Fin.val_succ, Fin.val_castSucc,
        Nat.sub_add_cancel hk1, Nat.sub_add_cancel hl1] at h
      dsimp only [fValNat]; simp only [hk1, hkN, hl1, hlN, and_self, ↓reduceDIte]
      rw [real_inner_smul_left, inner_sub_left, inner_sub_right, inner_sub_right]
      exact le_of_eq_of_le (by ring) h
  · rw [gramSDPObjective_def, hx_inner, hx_inner, hx_inner, norm_sub_sq_real,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **Exact equivalence between `(quad-PEP)` in `ℝ^n` and the rank-constrained Gram SDP.**
An objective value `q` is achieved by a feasible `(quad-PEP)` tuple in `EuclideanSpace ℝ (Fin n)`
if and only if `q` is achieved by a feasible `(fVal, G)` of `IsGramSDPFeasible` satisfying
`G.rank ≤ n`. -/
theorem exists_isQuadPEPFeasible_iff_exists_isGramSDPFeasible_rank_le
    {n N : ℕ} {α : ℕ → ℝ} {R q : ℝ} :
    (∃ fVal x, IsQuadPEPFeasible n α N R fVal x ∧ ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 = q) ↔
    (∃ fVal G, IsGramSDPFeasible α N R fVal G ∧ G.rank ≤ n ∧ gramSDPObjective α N G = q) := by
  refine ⟨fun ⟨_, _, hQuad, hq⟩ ↦ ?_, fun ⟨_, _, hSDP, hrank, hq⟩ ↦
    hq ▸ exists_isQuadPEPFeasible_of_isGramSDPFeasible_rank_le hSDP hrank⟩
  obtain ⟨hSDP, hrank, hobj⟩ := isGramSDPFeasible_of_isQuadPEPFeasible hQuad
  exact ⟨_, _, hSDP, hrank, hobj.trans hq⟩

/-- **Tight primal SDP upper bound with the rank constraint dropped.** For `1 ≤ N` and positive
step sizes on `[1, N]`, every `(fVal, G)` satisfying `IsGramSDPFeasible α N R fVal G` (of arbitrary
rank) obeys `gramSDPObjective α N G ≤ (R / stepSum α 1 N) ^ 2`. -/
theorem isGramSDPFeasible_bound {N : ℕ} {α : ℕ → ℝ} {R : ℝ} {fVal : Fin N → ℝ}
    {G : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hN : 1 ≤ N) (hα : ∀ i ∈ Finset.Icc 1 N, 0 < α i) (hSDP : IsGramSDPFeasible α N R fVal G) :
    gramSDPObjective α N G ≤ (R / stepSum α 1 N) ^ 2 := by
  have hrank : G.rank ≤ N + 1 := by simpa only [Fintype.card_fin] using G.rank_le_card_width
  obtain ⟨_, _, hQuad, hobj⟩ := exists_isQuadPEPFeasible_of_isGramSDPFeasible_rank_le hSDP hrank
  rw [← hobj]; exact quadPEP_objective_le hN hα hQuad

end GramSDP

/-! ### Analytical Primal Optimal Trajectory `(P, F)` and Zero SDP Relaxation -/

section PrimalOptimalTrajectory

/-- Analytical primal optimal iterate trajectory
`x_i = -(stepSum α (i + 1) N / stepSum α 1 N) • u` along a direction `u`. -/
def primalOptX {n : ℕ} (α : ℕ → ℝ) (N : ℕ) (u : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    EuclideanSpace ℝ (Fin n) := (-(stepSum α (i + 1) N / stepSum α 1 N)) • u

theorem primalOptX_def {n : ℕ} (α : ℕ → ℝ) (N : ℕ) (u : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    primalOptX α N u i = (-(stepSum α (i + 1) N / stepSum α 1 N)) • u := by rfl

@[simp, grind =]
theorem primalOptX_self {n : ℕ} (α : ℕ → ℝ) (N : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    primalOptX α N u N = 0 := by
  rw [primalOptX_def, stepSum_of_gt (Nat.lt_succ_self N), zero_div, neg_zero, zero_smul]

/-- Analytical primal optimal function-value sequence
`f_i = stepSum α (i + 1) N / (stepSum α 1 N) ^ 2`. -/
def primalOptF (α : ℕ → ℝ) (N : ℕ) (i : ℕ) : ℝ := stepSum α (i + 1) N / (stepSum α 1 N) ^ 2

theorem primalOptF_def (α : ℕ → ℝ) (N : ℕ) (i : ℕ) :
    primalOptF α N i = stepSum α (i + 1) N / (stepSum α 1 N) ^ 2 := by rfl

@[simp, grind =] theorem primalOptF_self (α : ℕ → ℝ) (N : ℕ) : primalOptF α N N = 0 := by
  rw [primalOptF_def, stepSum_of_gt (Nat.lt_succ_self N), zero_div]

/-- Constant step subgradient `(α i)⁻¹ • (x_{i-1} - x_i) = -(1 / stepSum α 1 N) • u` along
`primalOptX` for `1 ≤ i ≤ N`. -/
theorem primalOptX_subgradient_eq {n N : ℕ} {α : ℕ → ℝ} (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k)
    (u : EuclideanSpace ℝ (Fin n)) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    (α i)⁻¹ • (primalOptX α N u (i - 1) - primalOptX α N u i) = (-(1 / stepSum α 1 N)) • u := by
  obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
  have hαi : α i ≠ 0 := (hα i hi).ne'
  have hs1N : stepSum α 1 N ≠ 0 := (stepSum_pos (hi1.trans hiN) hα).ne'
  rw [primalOptX_def, primalOptX_def, Nat.sub_add_cancel hi1, ← sub_smul, smul_smul]
  congr 1; rw [stepSum_eq_add_stepSum_succ hiN]; field_simp; ring

/-- Active initial-radius constraint `‖primalOptX α N u 0‖ ^ 2 = 1` for a unit vector `u`. -/
theorem norm_primalOptX_zero_sq {n N : ℕ} {α : ℕ → ℝ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ‖primalOptX α N u 0‖ ^ 2 = 1 := by
  rw [primalOptX_def, zero_add, div_self (stepSum_pos hN hα).ne', neg_one_smul, norm_neg, hu,
    one_pow]

/-- Exact equality on the optimality subgradient constraints along `(primalOptF, primalOptX)` when
`‖u‖ = 1`. -/
theorem primalOptF_add_inner_neg_eq_zero {n N : ℕ} {α : ℕ → ℝ}
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) :
    primalOptF α N i +
      ⟪(α i)⁻¹ • (primalOptX α N u (i - 1) - primalOptX α N u i), -primalOptX α N u i⟫_ℝ = 0 := by
  obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
  have hs1N : stepSum α 1 N ≠ 0 := (stepSum_pos (hi1.trans hiN) hα).ne'
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [primalOptX_subgradient_eq hα u hi, primalOptF_def, primalOptX_def, ← neg_smul, neg_neg,
    real_inner_smul_left, real_inner_smul_right, huu]; field_simp; ring

/-- Exact equality on all pairwise interpolation constraints along `(primalOptF, primalOptX)` when
`‖u‖ = 1`. -/
theorem primalOptF_add_inner_sub_eq {n N : ℕ} {α : ℕ → ℝ}
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 N) (j : ℕ) :
    primalOptF α N i + ⟪(α i)⁻¹ • (primalOptX α N u (i - 1) - primalOptX α N u i),
      primalOptX α N u j - primalOptX α N u i⟫_ℝ = primalOptF α N j := by
  obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
  have hs1N : stepSum α 1 N ≠ 0 := (stepSum_pos (hi1.trans hiN) hα).ne'
  have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  rw [primalOptX_subgradient_eq hα u hi, primalOptF_def, primalOptF_def, primalOptX_def,
    primalOptX_def, ← sub_smul, real_inner_smul_left, real_inner_smul_right, huu]; field_simp; ring

/-- Feasibility of `(primalOptF α N, primalOptX α N u)` for the unit-radius `(quad-PEP)` when
`‖u‖ = 1`. -/
theorem isQuadPEPFeasible_primalOpt {n N : ℕ} {α : ℕ → ℝ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    IsQuadPEPFeasible n α N 1 (primalOptF α N) (primalOptX α N u) := by
  rw [isQuadPEPFeasible_iff]
  refine ⟨by rw [norm_primalOptX_zero_sq hN hα hu, one_pow], fun i _ ↦ ?_,
    fun i hi ↦ (primalOptF_add_inner_neg_eq_zero hα hu hi).le,
    fun i hi j _ _ ↦ (primalOptF_add_inner_sub_eq hα hu hi j).le⟩
  rw [primalOptF_def]
  have hnum : 0 ≤ stepSum α (i + 1) N :=
    stepSum_nonneg fun k hk ↦ (hα k (by simp only [Finset.mem_Icc] at hk ⊢; omega)).le
  positivity

/-- Exact attainment `1 / (stepSum α 1 N) ^ 2` of the unit-radius `(quad-PEP)` objective by
`primalOptX α N u` when `‖u‖ = 1`. -/
theorem primalOpt_objective_eq {n N : ℕ} {α : ℕ → ℝ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ‖primalOptX α N u (N - 1) - primalOptX α N u N‖ ^ 2 / (α N) ^ 2 = 1 / (stepSum α 1 N) ^ 2 := by
  rw [← norm_inv_smul_sq, primalOptX_subgradient_eq hα u (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩),
    norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, neg_sq, div_pow, one_pow]

/-- Vanishing `lagrangianA3 α N (primalOptX α N u) = 0` of the sum-of-squares residual along the
analytical primal optimal trajectory when `‖u‖ = 1`. -/
theorem lagrangianA3_primalOptX_eq_zero {n N : ℕ} {α : ℕ → ℝ} (hN : 1 ≤ N)
    (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    lagrangianA3 α N (primalOptX α N u) = 0 := by
  have hfeas := isQuadPEPFeasible_primalOpt hN hα hu
  rw [isQuadPEPFeasible_iff, one_pow] at hfeas
  obtain ⟨hx0, hf_nonneg, hOpt, hInterp⟩ := hfeas
  have hb := norm_sub_div_sq_le_inv_stepSum_sq_sub_lagrangianA3 hN hα hx0
    (hf_nonneg N (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)) hOpt hInterp
  rw [norm_inv_smul_sq, primalOpt_objective_eq hN hα hu] at hb
  linarith [lagrangianA3_nonneg hN hα (primalOptX α N u)]

/-- **Rank-one Gram SDP attainment.** For `1 ≤ N`, positive step sizes on `[1, N]`, and any `R`,
there exists `(fVal, G)` satisfying `IsGramSDPFeasible α N R` with `G.rank ≤ 1` and objective
`(R / stepSum α 1 N) ^ 2`. -/
theorem exists_isGramSDPFeasible_rank_le_one_eq {N : ℕ} {α : ℕ → ℝ} (R : ℝ)
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    ∃ fVal G, IsGramSDPFeasible α N R fVal G ∧
      G.rank ≤ 1 ∧ gramSDPObjective α N G = (R / stepSum α 1 N) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  obtain ⟨hQuadR, hobjR⟩ := isQuadPEPFeasible_smul R (isQuadPEPFeasible_primalOpt hN hα hu)
  rw [mul_one] at hQuadR; rw [primalOpt_objective_eq hN hα hu, mul_one_div] at hobjR
  conv_rhs at hobjR => rw [← div_pow]
  exact exists_isQuadPEPFeasible_iff_exists_isGramSDPFeasible_rank_le.mp ⟨_, _, hQuadR, hobjR⟩

/-- **Exact optimal value of the rank-dropped primal Gram SDP.** For `1 ≤ N` and positive step sizes
on `[1, N]`, `(R / stepSum α 1 N) ^ 2` is the greatest objective value achieved by
`IsGramSDPFeasible α N R`. -/
theorem isGreatest_gramSDPObjective {N : ℕ} {α : ℕ → ℝ} (R : ℝ)
    (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    IsGreatest {q : ℝ | ∃ fVal G, IsGramSDPFeasible α N R fVal G ∧ gramSDPObjective α N G = q}
      ((R / stepSum α 1 N) ^ 2) := by
  refine ⟨?_, fun _ ⟨_, _, hSDP, hq⟩ ↦ hq ▸ isGramSDPFeasible_bound hN hα hSDP⟩
  obtain ⟨fVal, G, hSDP, _, hobj⟩ := exists_isGramSDPFeasible_rank_le_one_eq R hN hα
  exact ⟨fVal, G, hSDP, hobj⟩

/-- **Zero SDP relaxation gap in every positive dimension `n ≥ 1`.** For `1 ≤ n`, `1 ≤ N`, and
positive step sizes on `[1, N]`, `(R / stepSum α 1 N) ^ 2` is the greatest objective value achieved
by `IsQuadPEPFeasible n α N R`, matching the rank-dropped primal SDP optimal value. -/
theorem isGreatest_quadPEP_objective {n N : ℕ} {α : ℕ → ℝ} (R : ℝ)
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    IsGreatest
      {q : ℝ | ∃ fVal x, IsQuadPEPFeasible n α N R fVal x ∧ ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 = q}
      ((R / stepSum α 1 N) ^ 2) := by
  refine ⟨?_, fun _ ⟨_, _, hQuad, hq⟩ ↦ hq ▸ quadPEP_objective_le hN hα hQuad⟩
  obtain ⟨fVal, G, hSDP, hrank1, hobj⟩ := exists_isGramSDPFeasible_rank_le_one_eq R hN hα
  exact exists_isQuadPEPFeasible_iff_exists_isGramSDPFeasible_rank_le.mpr
    ⟨fVal, G, hSDP, hrank1.trans hn, hobj⟩

/-- **Exact optimal value of `(PEP)` in every positive dimension `n ≥ 1`.** For `1 ≤ n`, `1 ≤ N`,
positive step sizes on `[1, N]`, and `0 ≤ R`, `R / stepSum α 1 N` is the greatest final subgradient
norm `‖gN‖` achieved by `IsPEPFeasible n α N R`. -/
theorem isGreatest_pep_objective {n N : ℕ} {α : ℕ → ℝ} {R : ℝ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) (hR : 0 ≤ R) :
    IsGreatest {v : ℝ | ∃ f xStar x gN, IsPEPFeasible n α N R f xStar x gN ∧ ‖gN‖ = v}
      (R / stepSum α 1 N) := by
  have hval_nonneg : 0 ≤ R / stepSum α 1 N := div_nonneg hR (stepSum_pos hN hα).le
  obtain ⟨hmem_quad, hmax_quad⟩ := isGreatest_quadPEP_objective R hn hN hα
  refine ⟨(exists_isPEPFeasible_norm_sq_eq_iff hN hα hR hval_nonneg).mpr hmem_quad, ?_⟩
  rintro _ ⟨f, xStar, x, gN, hPEP, rfl⟩
  obtain ⟨hQuad, _, hobj⟩ := isQuadPEPFeasible_of_isPEPFeasible hα hPEP
  exact (abs_le_of_sq_le_sq' (hobj ▸ hmax_quad ⟨_, _, hQuad, rfl⟩) hval_nonneg).2

end PrimalOptimalTrajectory

/-! ### $B$-Weighted Quadratic PEP Bijection -/

section WeightedQuadPEP

/-- Feasibility predicate for the $B$-weighted quadratic performance estimation problem on
`EuclideanSpace ℝ (Fin n)`: `Matrix.weightedNorm B (xTilde 0) ^ 2 ≤ R ^ 2`, `0 ≤ fVal i`
(`1 ≤ i ≤ N`), `fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), -xTilde i⟫_ℝ ≤ 0`
(`1 ≤ i ≤ N`), and
`fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), xTilde j - xTilde i⟫_ℝ ≤ fVal j`
(`1 ≤ i, j ≤ N`, `i ≠ j`). -/
def IsGenQuadPEPFeasible {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (α : ℕ → ℝ) (N : ℕ) (R : ℝ)
    (fVal : ℕ → ℝ) (xTilde : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Matrix.weightedNorm B (xTilde 0) ^ 2 ≤ R ^ 2 ∧ (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
    (∀ i ∈ Finset.Icc 1 N,
      fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), -xTilde i⟫_ℝ ≤ 0) ∧
    (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j →
      fVal i +
        ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), xTilde j - xTilde i⟫_ℝ ≤ fVal j)

theorem isGenQuadPEPFeasible_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (α : ℕ → ℝ) (N : ℕ)
    (R : ℝ) (fVal : ℕ → ℝ) (xTilde : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsGenQuadPEPFeasible B α N R fVal xTilde =
      (Matrix.weightedNorm B (xTilde 0) ^ 2 ≤ R ^ 2 ∧ (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
        (∀ i ∈ Finset.Icc 1 N,
          fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), -xTilde i⟫_ℝ ≤ 0) ∧
        (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j → fVal i +
          ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), xTilde j - xTilde i⟫_ℝ ≤
            fVal j)) := by rfl

@[simp, grind =] theorem isGenQuadPEPFeasible_iff {n N : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {R : ℝ} {fVal : ℕ → ℝ} {xTilde : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsGenQuadPEPFeasible B α N R fVal xTilde ↔
      Matrix.weightedNorm B (xTilde 0) ^ 2 ≤ R ^ 2 ∧ (∀ i ∈ Finset.Icc 1 N, 0 ≤ fVal i) ∧
        (∀ i ∈ Finset.Icc 1 N,
          fVal i + ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), -xTilde i⟫_ℝ ≤ 0) ∧
        (∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i ≠ j → fVal i +
          ⟪(α i)⁻¹ • B.toEuclideanLin (xTilde (i - 1) - xTilde i), xTilde j - xTilde i⟫_ℝ ≤
            fVal j) := by rw [isGenQuadPEPFeasible_def]

/-- **Bijection between Euclidean `(quad-PEP)` and $B$-weighted `(ge-quad-PEP)` via $B^{-1/2}$.**
For positive-definite `B`, `(fVal, x)` satisfies `IsQuadPEPFeasible n α N R fVal x` if and only if
`(fVal, fun i ↦ (CFC.sqrt B)⁻¹.toEuclideanLin (x i))` satisfies
`IsGenQuadPEPFeasible B α N R fVal _`. -/
theorem isGenQuadPEPFeasible_inv_sqrt_iff {n N : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {α : ℕ → ℝ} {R : ℝ} {fVal : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsQuadPEPFeasible n α N R fVal x ↔
      IsGenQuadPEPFeasible B α N R fVal (fun i ↦ (CFC.sqrt B)⁻¹.toEuclideanLin (x i)) := by
  rw [isQuadPEPFeasible_iff, isGenQuadPEPFeasible_iff]
  have hnorm : Matrix.weightedNorm B ((CFC.sqrt B)⁻¹.toEuclideanLin (x 0)) = ‖x 0‖ := by
    rw [weightedNorm_eq_norm_sqrt hB.posSemidef, sqrt_toEuclideanLin_inv_sqrt hB]
  have hopt_eq (i : ℕ) :
      ⟪(α i)⁻¹ • B.toEuclideanLin
          ((CFC.sqrt B)⁻¹.toEuclideanLin (x (i - 1)) - (CFC.sqrt B)⁻¹.toEuclideanLin (x i)),
        -(CFC.sqrt B)⁻¹.toEuclideanLin (x i)⟫_ℝ = ⟪(α i)⁻¹ • (x (i - 1) - x i), -x i⟫_ℝ := by
    rw [← map_sub, ← map_neg, real_inner_smul_left, real_inner_smul_left,
      inner_toEuclideanLin_inv_sqrt hB]
  have hinterp_eq (i j : ℕ) :
      ⟪(α i)⁻¹ • B.toEuclideanLin
          ((CFC.sqrt B)⁻¹.toEuclideanLin (x (i - 1)) - (CFC.sqrt B)⁻¹.toEuclideanLin (x i)),
        (CFC.sqrt B)⁻¹.toEuclideanLin (x j) - (CFC.sqrt B)⁻¹.toEuclideanLin (x i)⟫_ℝ =
      ⟪(α i)⁻¹ • (x (i - 1) - x i), x j - x i⟫_ℝ := by
    rw [← map_sub, ← map_sub, real_inner_smul_left, real_inner_smul_left,
      inner_toEuclideanLin_inv_sqrt hB]
  simp only [hnorm, hopt_eq, hinterp_eq]

/-- **Inverse $B^{1/2}$ bijection from `(ge-quad-PEP)` back to `(quad-PEP)`.** For `B.PosDef`,
`(fVal, xTilde)` satisfies `IsGenQuadPEPFeasible B α N R fVal xTilde` if and only if
`(fVal, fun i ↦ (CFC.sqrt B).toEuclideanLin (xTilde i))` satisfies `IsQuadPEPFeasible n α N R`. -/
theorem isQuadPEPFeasible_sqrt_iff {n N : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {α : ℕ → ℝ} {R : ℝ} {fVal : ℕ → ℝ} {xTilde : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsGenQuadPEPFeasible B α N R fVal xTilde ↔
      IsQuadPEPFeasible n α N R fVal (fun i ↦ (CFC.sqrt B).toEuclideanLin (xTilde i)) := by
  rw [isGenQuadPEPFeasible_inv_sqrt_iff hB]
  have hid : (fun i ↦ (CFC.sqrt B)⁻¹.toEuclideanLin ((CFC.sqrt B).toEuclideanLin (xTilde i))) =
      xTilde := funext fun i ↦ inv_sqrt_toEuclideanLin_sqrt hB (xTilde i)
  rw [hid]

/-- **Objective-value preservation under the $B^{-1/2}$ change of variables.** For `B.PosDef`, the
dual $B^{-1}$-weighted squared final subgradient norm of `xTilde i = B^{-1/2} (x i)` equals the
standard Euclidean `(quad-PEP)` objective `‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2`. -/
theorem genQuadPEP_objective_eq_quadPEP_objective {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (α : ℕ → ℝ) (N : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm B⁻¹ ((α N)⁻¹ • B.toEuclideanLin
      ((CFC.sqrt B)⁻¹.toEuclideanLin (x (N - 1)) -
        (CFC.sqrt B)⁻¹.toEuclideanLin (x N))) ^ 2 = ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 := by
  rw [← map_sub, Matrix.weightedNorm_smul, mul_pow, sq_abs,
    weightedNorm_inv_toEuclideanLin hB, weightedNorm_eq_norm_sqrt hB.posSemidef,
    sqrt_toEuclideanLin_inv_sqrt hB, inv_pow, div_eq_mul_inv, mul_comm]

/-- **Exact objective-value attainment equivalence between `(quad-PEP)` and `(ge-quad-PEP)`.** -/
theorem exists_isGenQuadPEPFeasible_objective_eq_iff {n N : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {α : ℕ → ℝ} {R q : ℝ} :
    (∃ fVal xTilde, IsGenQuadPEPFeasible B α N R fVal xTilde ∧
      Matrix.weightedNorm B⁻¹ ((α N)⁻¹ • B.toEuclideanLin (xTilde (N - 1) - xTilde N)) ^ 2 = q) ↔
    (∃ fVal x, IsQuadPEPFeasible n α N R fVal x ∧ ‖x (N - 1) - x N‖ ^ 2 / (α N) ^ 2 = q) := by
  refine ⟨fun ⟨fVal, xTilde, hGen, hq⟩ ↦ ?_, fun ⟨fVal, x, hQuad, hq⟩ ↦
    ⟨fVal, fun i ↦ (CFC.sqrt B)⁻¹.toEuclideanLin (x i),
      (isGenQuadPEPFeasible_inv_sqrt_iff hB).mp hQuad,
      (genQuadPEP_objective_eq_quadPEP_objective hB α N x).trans hq⟩⟩
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun i ↦ (CFC.sqrt B).toEuclideanLin (xTilde i)
  have hxTilde : xTilde = fun i ↦ (CFC.sqrt B)⁻¹.toEuclideanLin (x i) :=
    funext fun i ↦ (inv_sqrt_toEuclideanLin_sqrt hB (xTilde i)).symm
  exact ⟨fVal, x, (isQuadPEPFeasible_sqrt_iff hB).mp hGen,
    by rw [← hq, hxTilde, genQuadPEP_objective_eq_quadPEP_objective hB α N x]⟩

/-- **Upper bound `(R / stepSum α 1 N) ^ 2` on the $B$-weighted `(ge-quad-PEP)` objective.** For
`B.PosDef`, `1 ≤ N`, and positive step sizes on `[1, N]`, every feasible `(fVal, xTilde)` of
`IsGenQuadPEPFeasible B α N R` obeys `Matrix.weightedNorm B⁻¹ _ ^ 2 ≤ (R / stepSum α 1 N) ^ 2`. -/
theorem genQuadPEP_objective_le {n N : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {α : ℕ → ℝ} {R : ℝ} {fVal : ℕ → ℝ} {xTilde : ℕ → EuclideanSpace ℝ (Fin n)} (hN : 1 ≤ N)
    (hα : ∀ i ∈ Finset.Icc 1 N, 0 < α i) (hGen : IsGenQuadPEPFeasible B α N R fVal xTilde) :
    Matrix.weightedNorm B⁻¹ ((α N)⁻¹ • B.toEuclideanLin (xTilde (N - 1) - xTilde N)) ^ 2 ≤
      (R / stepSum α 1 N) ^ 2 := by
  obtain ⟨_, _, hQuad, hobj⟩ :=
    (exists_isGenQuadPEPFeasible_objective_eq_iff hB).mp ⟨fVal, xTilde, hGen, rfl⟩
  exact hobj ▸ quadPEP_objective_le hN hα hQuad

/-- **Exact optimal value `(R / stepSum α 1 N) ^ 2` of `(ge-quad-PEP)` for `n ≥ 1`.** -/
theorem isGreatest_genQuadPEP_objective {n N : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {α : ℕ → ℝ} (R : ℝ) (hn : 1 ≤ n) (hN : 1 ≤ N) (hα : ∀ k ∈ Finset.Icc 1 N, 0 < α k) :
    IsGreatest {q : ℝ | ∃ fVal xTilde, IsGenQuadPEPFeasible B α N R fVal xTilde ∧
      Matrix.weightedNorm B⁻¹ ((α N)⁻¹ • B.toEuclideanLin (xTilde (N - 1) - xTilde N)) ^ 2 = q}
      ((R / stepSum α 1 N) ^ 2) := by
  obtain ⟨hmem, hmax⟩ := isGreatest_quadPEP_objective R hn hN hα
  exact ⟨(exists_isGenQuadPEPFeasible_objective_eq_iff hB).mpr hmem,
    fun _ hq ↦ hmax ((exists_isGenQuadPEPFeasible_objective_eq_iff hB).mp hq)⟩

/-- **Reduction of any $B$-weighted PPA trajectory to `IsGenQuadPEPFeasible`.** Recentering `x`
(`IsPPASeq B f α x`) at a global minimizer `xStar` yields a feasible solution at every `N`. -/
theorem isGenQuadPEPFeasible_of_isPPASeq {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EReal} (hf : IsClosedProperConvex f)
    {α : ℕ → ℝ} (hα : ∀ i, 1 ≤ i → 0 < α i) {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : IsPPASeq B f α x) {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsMinOn f Set.univ xStar)
    {R : ℝ} (hx0 : Matrix.weightedNorm B (x 0 - xStar) ≤ R) (N : ℕ) :
    IsGenQuadPEPFeasible B α N R (fun i ↦ (f (x i)).toReal - (f xStar).toReal)
      (fun i ↦ x i - xStar) := by
  rw [isPPASeq_iff] at hx
  obtain ⟨hf_nonneg, hOpt, hInterp⟩ := shift_prox_interpolation_ineqs hB hf
    (fun i hi ↦ hα i (Finset.mem_Icc.mp hi).1) (fun i hi ↦ hx i (Finset.mem_Icc.mp hi).1) hxStar
  exact isGenQuadPEPFeasible_iff.mpr
    ⟨pow_le_pow_left₀ (Matrix.weightedNorm_nonneg B _) hx0 2, hf_nonneg, hOpt, hInterp⟩

end WeightedQuadPEP

end Papers.arxiv_2301_03175

end

end
