module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Liu, Xiaoqing Ou, Jiawei Chen, "A New
   Penalty Dual-Primal Augmented Lagrangian Method and Its Extensions", arXiv:2305.03922 (v1),
   https://arxiv.org/abs/2305.03922. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2305_03922.SingleBlockALM

/-!
# Basis Pursuit Application, Soft-Thresholding PDP-ALM, and Single-Block Benchmarks

This module formalizes the Basis Pursuit ($\ell_1$ minimization under linear equality constraints)
application of the single-block penalty dual-primal augmented Lagrangian method (PDP-ALM), its
proximal reformulation and closed-form coordinatewise soft-thresholding iteration, its global
convergence and $O(1/t)$ ergodic variational convergence rate, and concrete non-degenerate
underdetermined equality and active inequality benchmarks under standard Lean axioms for
`arXiv:2305.03922v1`:

- **Radial shrinkage representation of soft thresholding**: scalar and coordinatewise Euclidean
  identities rewriting `Real.softThreshold` and `EuclideanSpace.softThreshold` as
  $S_\delta(r) = \max(1 - \delta / |r|, 0) \cdot r$ for all $r \in \mathbb{R}$ and $\delta \ge 0$.
- **Basis Pursuit variational theory**: convexity and lower semicontinuity
  (`lowerSemicontinuousOn_l1Norm`) of `EuclideanSpace.l1Norm`, feasible affine subspace
  `bpFeasibleSet`, optimality predicate
  `IsBasisPursuitSolution`, coercive Weierstrass attainment `exists_isBasisPursuitSolution`,
  saddle-point primal optimality `isBasisPursuitSolution_of_mem_viSolutionSet`, and exact
  coordinatewise KKT subdifferential characterization `mem_bp_viSolutionSet_iff_kkt`.
- **Proximal reformulation and closed-form soft-thresholding PDP-ALM**: explicit updates
  `bpDualUpdate`, `bpPrimalCenter`, `bpPrimalUpdate`, `bpStep`, and `bpIter`; three-way proximal
  subproblem equivalence `isMinOn_bp_pdpPrimalObj_iff` and uniqueness
  `bp_pdpPrimalObj_unique_minimizer`; exact trajectory and iterate identification
  `isEqPDPALMTraj_bpIter` and `bpIter_eq_pdpEqIter` with `SingleBlockALM`; and global convergence
  `bpIter_tendsto_solution` together with the worst-case $O(1/t)$ ergodic rate
  `bpIter_ergodic_rate`.
- **Non-degenerate intended-domain benchmarks**: concrete underdetermined (`m = 1 < 2 = n`) Basis
  Pursuit witness `exists_underdetermined_bp_benchmark` with exact spectral norm
  $\|A^\top A\| = 5 < 6 = \tau$ and unique sparse solution $x^* = (0, 1)$, and active boundary
  inequality-constrained (`A x \ge b`) witness `exists_active_ineq_pdp_benchmark` with strictly
  positive multiplier $\lambda^* > 0$.

## Main declarations

- `Papers.arxiv_2305_03922.softThreshold_eq_posPart_one_sub_div_abs_mul`,
  `Papers.arxiv_2305_03922.euclidean_softThreshold_eq_posPart_one_sub_div_abs_mul`.
- `Papers.arxiv_2305_03922.convexOn_univ_l1Norm`,
  `Papers.arxiv_2305_03922.lowerSemicontinuousOn_univ_l1Norm`,
  `Papers.arxiv_2305_03922.lowerSemicontinuousOn_l1Norm`,
  `Papers.arxiv_2305_03922.bpFeasibleSet`,
  `Papers.arxiv_2305_03922.IsBasisPursuitSolution`,
  `Papers.arxiv_2305_03922.exists_isBasisPursuitSolution`,
  `Papers.arxiv_2305_03922.exists_isBasisPursuitSolution_of_surjective`,
  `Papers.arxiv_2305_03922.isBasisPursuitSolution_of_mem_viSolutionSet`,
  `Papers.arxiv_2305_03922.mem_bp_viSolutionSet_iff_kkt`.
- `Papers.arxiv_2305_03922.bpDualUpdate`, `Papers.arxiv_2305_03922.bpPrimalCenter`,
  `Papers.arxiv_2305_03922.bpPrimalUpdate`, `Papers.arxiv_2305_03922.bpStep`,
  `Papers.arxiv_2305_03922.bpIter`, `Papers.arxiv_2305_03922.isMinOn_bp_pdpPrimalObj_iff`,
  `Papers.arxiv_2305_03922.bp_pdpPrimalObj_unique_minimizer`,
  `Papers.arxiv_2305_03922.isEqPDPALMTraj_bpIter`,
  `Papers.arxiv_2305_03922.bpIter_eq_pdpEqIter`,
  `Papers.arxiv_2305_03922.bpIter_tendsto_solution`,
  `Papers.arxiv_2305_03922.bpIter_ergodic_rate`.
- `Papers.arxiv_2305_03922.exists_underdetermined_bp_benchmark`,
  `Papers.arxiv_2305_03922.exists_active_ineq_pdp_benchmark`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`):
- Section 6, Basis Pursuit problem (`\label{6.1}`, lines 946–952): `convexOn_univ_l1Norm`,
  `lowerSemicontinuousOn_univ_l1Norm`, `bpFeasibleSet`, `IsBasisPursuitSolution`,
  `exists_isBasisPursuitSolution`, `exists_isBasisPursuitSolution_of_surjective`,
  `isBasisPursuitSolution_of_mem_viSolutionSet`, `mem_bp_viSolutionSet_iff_kkt`,
  `exists_underdetermined_bp_benchmark`.
- Section 6, proximal PDP-ALM reformulation and closed-form soft-thresholding iteration
  (`\label{p6.2}`, lines 953–978): `bpDualUpdate`, `bpPrimalCenter`, `bpPrimalUpdate`, `bpStep`,
  `bpIter`, `isMinOn_bp_pdpPrimalObj_iff`, `bp_pdpPrimalObj_unique_minimizer`,
  `isEqPDPALMTraj_bpIter`, `bpIter_eq_pdpEqIter`, `bpIter_tendsto_solution`, `bpIter_ergodic_rate`.
- Section 6, radial shrinkage soft-thresholding formula (`\label{p6.3}`, lines 979–983):
  `softThreshold_eq_posPart_one_sub_div_abs_mul`,
  `euclidean_softThreshold_apply_eq_posPart_one_sub_div_abs_mul`,
  `euclidean_softThreshold_eq_posPart_one_sub_div_abs_mul`, `bpPrimalUpdate_apply_eq_posPart`.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_03922

/-! ### 1. Radial Shrinkage Representation of Scalar and Euclidean Soft Thresholding -/

section SoftThresholdRadial

/-- Scalar radial shrinkage identity for soft thresholding: for $0 \le \delta$ and every
$r \in \mathbb{R}$ (including $r = 0$), $S_\delta(r) = \max(1 - \delta / |r|, 0) \cdot r$. -/
theorem softThreshold_eq_posPart_one_sub_div_abs_mul {δ : ℝ} (hδ : 0 ≤ δ) (r : ℝ) :
    Real.softThreshold δ r = max (1 - δ / |r|) 0 * r := by
  have hpos : ∀ s : ℝ, 0 < s → Real.softThreshold δ s = max (1 - δ / |s|) 0 * s := by
    intro s hs
    rw [abs_of_pos hs]
    rcases le_or_gt s δ with hle | hgt
    · have hdiv : 1 ≤ δ / s := (one_le_div hs).mpr hle
      rw [Real.softThreshold_of_abs_le (by rwa [abs_of_pos hs]),
        max_eq_right (by linarith), zero_mul]
    · have hdiv : δ / s < 1 := (div_lt_one hs).mpr hgt
      rw [Real.softThreshold_of_ge hδ hgt.le, max_eq_left (by linarith),
        sub_mul, one_mul, div_mul_cancel₀ _ hs.ne']
  rcases lt_trichotomy r 0 with hneg | rfl | hpos_r
  · have h := hpos (-r) (neg_pos.mpr hneg)
    rw [Real.softThreshold_neg, abs_neg, mul_neg] at h
    linarith
  · rw [Real.softThreshold_zero_right_of_nonneg hδ, mul_zero]
  · exact hpos r hpos_r

/-- Active-branch radial shrinkage formula: when $0 \le \delta < |r|$,
$S_\delta(r) = (1 - \delta / |r|) \cdot r$ with positive shrinkage factor $0 < 1 - \delta / |r|$. -/
theorem softThreshold_eq_one_sub_div_abs_mul_of_lt_abs {δ r : ℝ} (hδ : 0 ≤ δ) (hlt : δ < |r|) :
    0 < 1 - δ / |r| ∧ Real.softThreshold δ r = (1 - δ / |r|) * r := by
  have habs_pos : 0 < |r| := lt_of_le_of_lt hδ hlt
  have hdiv_lt : δ / |r| < 1 := (div_lt_one habs_pos).mpr hlt
  have hfac_pos : 0 < 1 - δ / |r| := sub_pos.mpr hdiv_lt
  refine ⟨hfac_pos, ?_⟩
  rw [softThreshold_eq_posPart_one_sub_div_abs_mul hδ r, max_eq_left hfac_pos.le]

/-- Coordinatewise radial shrinkage formula for `EuclideanSpace.softThreshold` on
`EuclideanSpace ℝ (Fin n)` when $0 \le \delta$. -/
theorem euclidean_softThreshold_apply_eq_posPart_one_sub_div_abs_mul {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (t : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (EuclideanSpace.softThreshold δ t) i = max (1 - δ / |t i|) 0 * t i := by
  rw [EuclideanSpace.softThreshold_apply, softThreshold_eq_posPart_one_sub_div_abs_mul hδ]

/-- Vector radial shrinkage identity for `EuclideanSpace.softThreshold` on
`EuclideanSpace ℝ (Fin n)`: for $0 \le \delta$,
$S_\delta(t) = (\max(1 - \delta / |t_i|, 0) \cdot t_i)_{i=1}^n$. -/
theorem euclidean_softThreshold_eq_posPart_one_sub_div_abs_mul {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (t : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.softThreshold δ t =
      WithLp.toLp 2 (fun i ↦ max (1 - δ / |t i|) 0 * t i) := by
  ext i
  exact euclidean_softThreshold_apply_eq_posPart_one_sub_div_abs_mul hδ t i

end SoftThresholdRadial

/-! ### 2. Basis Pursuit Problem, Coercive Attainment, and Saddle-Point Optimality -/

section BasisPursuitProblem

/-- Convexity of `EuclideanSpace.l1Norm` on `Set.univ : Set (EuclideanSpace ℝ (Fin n))`. -/
theorem convexOn_univ_l1Norm {n : ℕ} :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) EuclideanSpace.l1Norm := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc EuclideanSpace.l1Norm (a • x + b • y)
      ≤ EuclideanSpace.l1Norm (a • x) + EuclideanSpace.l1Norm (b • y) :=
        EuclideanSpace.l1Norm_add_le _ _
    _ = a • EuclideanSpace.l1Norm x + b • EuclideanSpace.l1Norm y := by
        rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul,
          abs_of_nonneg ha, abs_of_nonneg hb]
        rfl

/-- Convexity of `EuclideanSpace.l1Norm` on any convex subset `X` of
`EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_l1Norm {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X) :
    ConvexOn ℝ X EuclideanSpace.l1Norm :=
  convexOn_univ_l1Norm.subset (subset_univ X) hX

/-- Lower semicontinuity of `EuclideanSpace.l1Norm` on
`Set.univ : Set (EuclideanSpace ℝ (Fin n))`. -/
theorem lowerSemicontinuousOn_univ_l1Norm {n : ℕ} :
    LowerSemicontinuousOn (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) Set.univ :=
  EuclideanSpace.continuous_l1Norm.continuousOn.lowerSemicontinuousOn

/-- Lower semicontinuity of `EuclideanSpace.l1Norm` on any subset `X` of
`EuclideanSpace ℝ (Fin n)`. -/
theorem lowerSemicontinuousOn_l1Norm {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    LowerSemicontinuousOn EuclideanSpace.l1Norm X :=
  EuclideanSpace.continuous_l1Norm.continuousOn.lowerSemicontinuousOn

/-- Affine feasible set `{x ∈ ℝⁿ | A x = b}` of the Basis Pursuit problem, defined as
`eqFeasibleSet Set.univ A b`. -/
def bpFeasibleSet {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin n)) :=
  eqFeasibleSet Set.univ A b

/-- Definitional unfolding of `bpFeasibleSet`. -/
theorem bpFeasibleSet_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    bpFeasibleSet A b = eqFeasibleSet Set.univ A b :=
  rfl

/-- Membership characterization `x ∈ bpFeasibleSet A b ↔ Matrix.toEuclideanLin A x = b`. -/
@[simp, grind =]
theorem mem_bpFeasibleSet_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ bpFeasibleSet A b ↔ Matrix.toEuclideanLin A x = b := by
  simp [bpFeasibleSet_def]

/-- Matrix-vector membership characterization `x ∈ bpFeasibleSet A b ↔ A *ᵥ x = b`. -/
theorem mem_bpFeasibleSet_iff_mulVec {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ bpFeasibleSet A b ↔ A.mulVec x.ofLp = b.ofLp := by
  rw [mem_bpFeasibleSet_iff]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩

/-- The origin belongs to `bpFeasibleSet A b` if and only if `b = 0`. -/
theorem zero_mem_bpFeasibleSet_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ bpFeasibleSet A b ↔ b = 0 := by
  rw [mem_bpFeasibleSet_iff, map_zero, eq_comm]

/-- Closedness of the affine feasible set `bpFeasibleSet A b`. -/
theorem isClosed_bpFeasibleSet {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    IsClosed (bpFeasibleSet A b) := by
  have heq : bpFeasibleSet A b =
      (Matrix.toEuclideanLin A).toContinuousLinearMap ⁻¹' {b} := by
    ext x
    simp [mem_bpFeasibleSet_iff]
  rw [heq]
  exact isClosed_singleton.preimage ((Matrix.toEuclideanLin A).toContinuousLinearMap).continuous

/-- Convexity of the affine feasible set `bpFeasibleSet A b`. -/
theorem convex_bpFeasibleSet {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ (bpFeasibleSet A b) := by
  intro x hx y hy u v hu hv huv
  rw [mem_bpFeasibleSet_iff] at hx hy ⊢
  rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, huv, one_smul]

/-- Surjectivity of `A.mulVec` guarantees nonemptiness of `bpFeasibleSet A b` for every
right-hand side `b`. -/
theorem bpFeasibleSet_nonempty_of_surjective {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Surjective A.mulVec) (b : EuclideanSpace ℝ (Fin m)) :
    (bpFeasibleSet A b).Nonempty := by
  obtain ⟨v, hv⟩ := hA b.ofLp
  exact ⟨WithLp.toLp 2 v, mem_bpFeasibleSet_iff_mulVec.mpr hv⟩

/-- Global optimality predicate for the Basis Pursuit problem
$\min \{ \|x\|_1 \mid A x = b, x \in \mathbb{R}^n \}$. -/
def IsBasisPursuitSolution {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xStar ∈ bpFeasibleSet A b ∧ IsMinOn EuclideanSpace.l1Norm (bpFeasibleSet A b) xStar

/-- Definitional unfolding of `IsBasisPursuitSolution`. -/
theorem isBasisPursuitSolution_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsBasisPursuitSolution A b xStar =
      (xStar ∈ bpFeasibleSet A b ∧ IsMinOn EuclideanSpace.l1Norm (bpFeasibleSet A b) xStar) :=
  rfl

/-- Logical characterization of `IsBasisPursuitSolution`. -/
@[simp, grind =]
theorem isBasisPursuitSolution_iff {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)} :
    IsBasisPursuitSolution A b xStar ↔
      xStar ∈ bpFeasibleSet A b ∧ IsMinOn EuclideanSpace.l1Norm (bpFeasibleSet A b) xStar :=
  Iff.rfl

/-- Primal feasibility of any Basis Pursuit solution. -/
theorem IsBasisPursuitSolution.mem_bpFeasibleSet {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsBasisPursuitSolution A b xStar) :
    xStar ∈ bpFeasibleSet A b :=
  h.1

/-- Linear constraint satisfaction `A x* = b` for any Basis Pursuit solution `x*`. -/
theorem IsBasisPursuitSolution.toEuclideanLin_eq {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    (h : IsBasisPursuitSolution A b xStar) :
    Matrix.toEuclideanLin A xStar = b :=
  mem_bpFeasibleSet_iff.mp h.1

/-- Objective minimality `‖x*‖₁ ≤ ‖x‖₁` across all feasible `x ∈ bpFeasibleSet A b`. -/
theorem IsBasisPursuitSolution.l1Norm_le {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar x : EuclideanSpace ℝ (Fin n)}
    (h : IsBasisPursuitSolution A b xStar) (hx : x ∈ bpFeasibleSet A b) :
    EuclideanSpace.l1Norm xStar ≤ EuclideanSpace.l1Norm x :=
  h.2 hx

/-- Any two Basis Pursuit solutions share the same optimal $\ell_1$ norm. -/
theorem IsBasisPursuitSolution.l1Norm_eq {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsBasisPursuitSolution A b x₁) (h₂ : IsBasisPursuitSolution A b x₂) :
    EuclideanSpace.l1Norm x₁ = EuclideanSpace.l1Norm x₂ :=
  le_antisymm (h₁.l1Norm_le h₂.1) (h₂.l1Norm_le h₁.1)

/-- Convexity of the set of Basis Pursuit solutions `{x* | IsBasisPursuitSolution A b x*}`. -/
theorem convex_setOf_isBasisPursuitSolution {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    Convex ℝ {xStar : EuclideanSpace ℝ (Fin n) | IsBasisPursuitSolution A b xStar} := by
  intro x₁ hx₁ x₂ hx₂ u v hu hv huv
  refine ⟨convex_bpFeasibleSet A b hx₁.1 hx₂.1 hu hv huv, fun y hy ↦ ?_⟩
  have hconv := convexOn_univ_l1Norm.2 (mem_univ x₁) (mem_univ x₂) hu hv huv
  have hle₁ : EuclideanSpace.l1Norm x₁ ≤ EuclideanSpace.l1Norm y := hx₁.l1Norm_le hy
  have hle₂ : EuclideanSpace.l1Norm x₂ ≤ EuclideanSpace.l1Norm y := hx₂.l1Norm_le hy
  change EuclideanSpace.l1Norm (u • x₁ + v • x₂) ≤ EuclideanSpace.l1Norm y
  have hcomb : u • EuclideanSpace.l1Norm x₁ + v • EuclideanSpace.l1Norm x₂ ≤
      EuclideanSpace.l1Norm y := by
    calc u • EuclideanSpace.l1Norm x₁ + v • EuclideanSpace.l1Norm x₂
        = u * EuclideanSpace.l1Norm x₁ + v * EuclideanSpace.l1Norm x₂ := rfl
      _ ≤ u * EuclideanSpace.l1Norm y + v * EuclideanSpace.l1Norm y :=
          add_le_add (mul_le_mul_of_nonneg_left hle₁ hu) (mul_le_mul_of_nonneg_left hle₂ hv)
      _ = (u + v) * EuclideanSpace.l1Norm y := by ring
      _ = EuclideanSpace.l1Norm y := by rw [huv, one_mul]
  exact hconv.trans hcomb

/-- Coercive Weierstrass attainment for Basis Pursuit: whenever `bpFeasibleSet A b` is nonempty,
there exists a global $\ell_1$ minimizer `xStar` satisfying `IsBasisPursuitSolution A b xStar`. -/
theorem exists_isBasisPursuitSolution {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hfeas : (bpFeasibleSet A b).Nonempty) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), IsBasisPursuitSolution A b xStar := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  set R : ℝ := EuclideanSpace.l1Norm x₀
  set K : Set (EuclideanSpace ℝ (Fin n)) := bpFeasibleSet A b ∩ Metric.closedBall 0 R
  have hx₀_K : x₀ ∈ K := by
    refine ⟨hx₀, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact EuclideanSpace.norm_le_l1Norm x₀
  have hK_closed : IsClosed K := (isClosed_bpFeasibleSet A b).inter Metric.isClosed_closedBall
  have hK_compact : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
      hK_closed inter_subset_right
  obtain ⟨xStar, hxStar_K, hxStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩ EuclideanSpace.continuous_l1Norm.continuousOn
  refine ⟨xStar, hxStar_K.1, fun x hx ↦ ?_⟩
  change EuclideanSpace.l1Norm xStar ≤ EuclideanSpace.l1Norm x
  by_cases hball : ‖x‖ ≤ R
  · have hx_K : x ∈ K := by
      refine ⟨hx, ?_⟩
      rwa [Metric.mem_closedBall, dist_zero_right]
    exact hxStar_min hx_K
  · push Not at hball
    have hle₀ : EuclideanSpace.l1Norm xStar ≤ R := hxStar_min hx₀_K
    have hnorm_le : ‖x‖ ≤ EuclideanSpace.l1Norm x := EuclideanSpace.norm_le_l1Norm x
    linarith

/-- Whenever `A.mulVec` is surjective (in particular for full-row-rank underdetermined matrices),
the Basis Pursuit problem admits an optimal solution for every `b`. -/
theorem exists_isBasisPursuitSolution_of_surjective {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Surjective A.mulVec) (b : EuclideanSpace ℝ (Fin m)) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), IsBasisPursuitSolution A b xStar :=
  exists_isBasisPursuitSolution (bpFeasibleSet_nonempty_of_surjective hA b)

/-- Every Lagrangian saddle point of `EuclideanSpace.l1Norm` over `Set.univ × eqDualCone m` yields
a primal Basis Pursuit solution. -/
theorem isBasisPursuitSolution_of_isSaddlePoint {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {xStar : EuclideanSpace ℝ (Fin n)}
    {lamStar : EuclideanSpace ℝ (Fin m)}
    (hsaddle : IsSaddlePoint EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b xStar lamStar) :
    IsBasisPursuitSolution A b xStar :=
  hsaddle.eqFeasible_and_isMinOn

/-- Every variational inequality saddle point
`ωStar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b` has primal component
`ωStar.fst` solving the Basis Pursuit problem. -/
theorem isBasisPursuitSolution_of_mem_viSolutionSet {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ωStar : PrimalDual n m}
    (hωStar : ωStar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b) :
    IsBasisPursuitSolution A b ωStar.fst :=
  (mem_viSolutionSet_iff_isSaddlePoint.mp hωStar).eqFeasible_and_isMinOn

/-- Exact coordinatewise KKT subdifferential characterization of Basis Pursuit saddle points:
`ωStar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b` if and only if
`A ωStar.fst = b` and, for every coordinate `i`, `|(Aᵀ ωStar.snd) i| ≤ 1` and
`(Aᵀ ωStar.snd) i * ωStar.fst i = |ωStar.fst i|`. -/
theorem mem_bp_viSolutionSet_iff_kkt {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ωStar : PrimalDual n m} :
    ωStar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b ↔
      Matrix.toEuclideanLin A ωStar.fst = b ∧
        ∀ i : Fin n,
          |(Matrix.toEuclideanLin Aᵀ ωStar.snd) i| ≤ 1 ∧
            (Matrix.toEuclideanLin Aᵀ ωStar.snd) i * ωStar.fst i = |ωStar.fst i| := by
  classical
  set g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Aᵀ ωStar.snd
  constructor
  · intro hω
    have hbp := isBasisPursuitSolution_of_mem_viSolutionSet hω
    have hfeas : Matrix.toEuclideanLin A ωStar.fst = b := hbp.toEuclideanLin_eq
    obtain ⟨-, -, hprimal, -⟩ :=
      isSaddlePoint_iff_decoupled_vi.mp (mem_viSolutionSet_iff_isSaddlePoint.mp hω)
    refine ⟨hfeas, fun i ↦ ?_⟩
    have hcoord : ∀ t : ℝ, g i * (t - ωStar.fst i) ≤ |t| - |ωStar.fst i| := by
      intro t
      let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update ωStar.fst.ofLp i t)
      have hp := hprimal x trivial
      rw [inner_neg_right, EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def,
        ← Finset.sum_sub_distrib, PiLp.inner_apply] at hp
      have hsum_l1 : (∑ j : Fin n, (|x j| - |ωStar.fst j|)) = |t| - |ωStar.fst i| := by
        rw [Fintype.sum_eq_single i]
        · simp [x]
        · intro j hj
          have hxj : x j = ωStar.fst j := by simp [x, hj]
          rw [hxj, sub_self]
      have hsum_in : (∑ j : Fin n, @inner ℝ ℝ _ ((x - ωStar.fst) j) (g j)) =
          g i * (t - ωStar.fst i) := by
        rw [Fintype.sum_eq_single i]
        · simp [x, RCLike.inner_apply]
        · intro j hj
          have hxj : x j = ωStar.fst j := by simp [x, hj]
          simp [hxj]
      change 0 ≤ (∑ j : Fin n, (|x j| - |ωStar.fst j|)) +
        -(∑ j : Fin n, @inner ℝ ℝ _ ((x - ωStar.fst) j) (g j)) at hp
      rw [hsum_l1, hsum_in] at hp
      linarith
    have hupper : g i ≤ 1 := by
      have h1 := hcoord (ωStar.fst i + 1)
      have htri : |ωStar.fst i + 1| ≤ |ωStar.fst i| + 1 := by
        simpa using abs_add_le (ωStar.fst i) 1
      linarith
    have hlower : -1 ≤ g i := by
      have h1 := hcoord (ωStar.fst i - 1)
      have htri : |ωStar.fst i - 1| ≤ |ωStar.fst i| + 1 := by
        simpa using abs_sub (ωStar.fst i) 1
      linarith
    have habs_le : |g i| ≤ 1 := abs_le.mpr ⟨hlower, hupper⟩
    have hge_abs : |ωStar.fst i| ≤ g i * ωStar.fst i := by
      have h0 := hcoord 0
      rw [abs_zero] at h0
      linarith
    have hle_abs : g i * ωStar.fst i ≤ |ωStar.fst i| := by
      calc g i * ωStar.fst i
          ≤ |g i * ωStar.fst i| := le_abs_self _
        _ = |g i| * |ωStar.fst i| := abs_mul _ _
        _ ≤ 1 * |ωStar.fst i| := mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)
        _ = |ωStar.fst i| := one_mul _
    exact ⟨habs_le, le_antisymm hle_abs hge_abs⟩
  · rintro ⟨hfeas, hkkt⟩
    rw [mem_viSolutionSet_iff_isSaddlePoint, isSaddlePoint_iff_decoupled_vi]
    refine ⟨trivial, mem_eqDualCone _, fun x _ ↦ ?_, fun lam _ ↦ ?_⟩
    · rw [inner_neg_right, EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def,
        ← Finset.sum_sub_distrib, PiLp.inner_apply]
      have hle : (∑ i : Fin n, @inner ℝ ℝ _ ((x - ωStar.fst) i) (g i)) ≤
          ∑ i : Fin n, (|x i| - |ωStar.fst i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨habs_i, heq_i⟩ := hkkt i
        simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
        have hxi : g i * x i ≤ |x i| := by
          calc g i * x i
              ≤ |g i * x i| := le_abs_self _
            _ = |g i| * |x i| := abs_mul _ _
            _ ≤ 1 * |x i| := mul_le_mul_of_nonneg_right habs_i (abs_nonneg _)
            _ = |x i| := one_mul _
        linarith
      linarith
    · rw [hfeas, sub_self, inner_zero_right]

/-- Strict dual certificate support confinement: if `ωStar` is a Basis Pursuit saddle point whose
dual certificate satisfies `|(Aᵀ ωStar.snd) i| < 1` at coordinate `i`, then *every* Basis Pursuit
minimizer `y` satisfies `y i = 0`. -/
theorem eq_zero_of_isBasisPursuitSolution_of_abs_lt_one {n m : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {ωStar : PrimalDual n m}
    (hωStar : ωStar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b)
    {y : EuclideanSpace ℝ (Fin n)} (hy : IsBasisPursuitSolution A b y)
    {i : Fin n} (hi : |(Matrix.toEuclideanLin Aᵀ ωStar.snd) i| < 1) :
    y i = 0 := by
  obtain ⟨hfeasStar, hkkt⟩ := mem_bp_viSolutionSet_iff_kkt.mp hωStar
  have hbpStar : IsBasisPursuitSolution A b ωStar.fst :=
    isBasisPursuitSolution_of_mem_viSolutionSet hωStar
  have hl1_eq : EuclideanSpace.l1Norm y = EuclideanSpace.l1Norm ωStar.fst :=
    hy.l1Norm_eq hbpStar
  set g : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Aᵀ ωStar.snd
  have hinner_eq : ⟪y, g⟫_ℝ = ⟪ωStar.fst, g⟫_ℝ := by
    rw [← inner_toEuclideanLin_transpose, ← inner_toEuclideanLin_transpose,
      hy.toEuclideanLin_eq, hfeasStar]
  have hω_sum : ⟪ωStar.fst, g⟫_ℝ = EuclideanSpace.l1Norm ωStar.fst := by
    rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [RCLike.inner_apply] using (hkkt j).2
  have hgap_zero : ∑ j : Fin n, (|y j| - g j * y j) = 0 := by
    rw [Finset.sum_sub_distrib, ← EuclideanSpace.l1Norm_def]
    have hy_in : (∑ j : Fin n, g j * y j) = ⟪y, g⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]
    rw [hy_in, hinner_eq, hω_sum, hl1_eq, sub_self]
  have hterm_nn : ∀ j : Fin n, 0 ≤ |y j| - g j * y j := fun j ↦ by
    have hle : g j * y j ≤ |y j| := by
      calc g j * y j
          ≤ |g j * y j| := le_abs_self _
        _ = |g j| * |y j| := abs_mul _ _
        _ ≤ 1 * |y j| := mul_le_mul_of_nonneg_right (hkkt j).1 (abs_nonneg _)
        _ = |y j| := one_mul _
    linarith
  have hi_zero : |y i| - g i * y i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hgap_zero i (Finset.mem_univ i)
  by_contra hyi
  have habs_pos : 0 < |y i| := abs_pos.mpr hyi
  have hstrict : g i * y i < |y i| := by
    calc g i * y i
        ≤ |g i * y i| := le_abs_self _
      _ = |g i| * |y i| := abs_mul _ _
      _ < 1 * |y i| := mul_lt_mul_of_pos_right hi habs_pos
      _ = |y i| := one_mul _
  linarith

end BasisPursuitProblem

/-! ### 3. Proximal Reformulation and Closed-Form Soft-Thresholding PDP-ALM Iteration -/

section SoftThresholdingPDPALM

/-- Closed-form Basis Pursuit dual update $\lambda^{k+1} = \lambda^k - \beta (A x^k - b)$. -/
noncomputable def bpDualUpdate {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  pdpEqDualUpdate A b β lam x

/-- Definitional unfolding of `bpDualUpdate`. -/
theorem bpDualUpdate_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    bpDualUpdate A b β lam x = pdpEqDualUpdate A b β lam x :=
  rfl

/-- Explicit affine formula for `bpDualUpdate`. -/
theorem bpDualUpdate_eq_sub {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    bpDualUpdate A b β lam x = lam - β • (Matrix.toEuclideanLin A x - b) :=
  rfl

/-- Coordinate evaluation of `bpDualUpdate`. -/
@[simp, grind =]
theorem bpDualUpdate_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β : ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    (bpDualUpdate A b β lam x) j = lam j - β * ((Matrix.toEuclideanLin A x) j - b j) :=
  rfl

/-- Proximal center vector $x^k + \tau^{-1} A^\top (2 \lambda^{k+1} - \lambda^k)$ for the decoupled
Basis Pursuit primal update. -/
noncomputable def bpPrimalCenter {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  x + τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)

/-- Definitional unfolding of `bpPrimalCenter`. -/
theorem bpPrimalCenter_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    bpPrimalCenter A τ x lam lamNext =
      x + τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam) :=
  rfl

/-- Coordinate evaluation of `bpPrimalCenter`. -/
@[simp, grind =]
theorem bpPrimalCenter_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (bpPrimalCenter A τ x lam lamNext) i =
      x i + τ⁻¹ * (Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lam)) i :=
  rfl

/-- Difference identity rewriting $x - x^k - \tau^{-1} A^\top (2 \lambda^{k+1} - \lambda^k)$ as
$x - \mathrm{bpPrimalCenter}$. -/
theorem sub_bpPrimalCenter_eq {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    x - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk) =
      x - bpPrimalCenter A τ xk lamk lamNext := by
  rw [bpPrimalCenter_def, sub_sub]

/-- Closed-form Basis Pursuit primal update
$x^{k+1} = S_{1/\tau}(x^k + \tau^{-1} A^\top (2 \lambda^{k+1} - \lambda^k))$. -/
noncomputable def bpPrimalUpdate {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.softThreshold τ⁻¹ (bpPrimalCenter A τ x lam lamNext)

/-- Definitional unfolding of `bpPrimalUpdate`. -/
theorem bpPrimalUpdate_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    bpPrimalUpdate A τ x lam lamNext =
      EuclideanSpace.softThreshold τ⁻¹ (bpPrimalCenter A τ x lam lamNext) :=
  rfl

/-- Coordinatewise scalar soft-thresholding formula for `bpPrimalUpdate`. -/
@[simp, grind =]
theorem bpPrimalUpdate_apply {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam lamNext : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (bpPrimalUpdate A τ x lam lamNext) i =
      Real.softThreshold τ⁻¹ ((bpPrimalCenter A τ x lam lamNext) i) :=
  rfl

/-- Coordinatewise radial shrinkage formula for `bpPrimalUpdate` when $0 \le \tau$. -/
theorem bpPrimalUpdate_apply_eq_posPart {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin n))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    (bpPrimalUpdate A τ x lam lamNext) i =
      max (1 - τ⁻¹ / |(bpPrimalCenter A τ x lam lamNext) i|) 0 *
        (bpPrimalCenter A τ x lam lamNext) i := by
  rw [bpPrimalUpdate_apply,
    softThreshold_eq_posPart_one_sub_div_abs_mul (inv_nonneg.mpr hτ)]

/-- Single-step operator of the explicit soft-thresholding PDP-ALM for Basis Pursuit. -/
noncomputable def bpStep {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β τ : ℝ) (ω : PrimalDual n m) : PrimalDual n m :=
  let lamNext := bpDualUpdate A b β ω.snd ω.fst
  mkPrimalDual (bpPrimalUpdate A τ ω.fst ω.snd lamNext) lamNext

/-- Definitional unfolding of `bpStep`. -/
theorem bpStep_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β τ : ℝ) (ω : PrimalDual n m) :
    bpStep A b β τ ω =
      mkPrimalDual
        (bpPrimalUpdate A τ ω.fst ω.snd (bpDualUpdate A b β ω.snd ω.fst))
        (bpDualUpdate A b β ω.snd ω.fst) :=
  rfl

/-- Primal component of `bpStep`. -/
@[simp, grind =]
theorem fst_bpStep {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β τ : ℝ) (ω : PrimalDual n m) :
    (bpStep A b β τ ω).fst =
      bpPrimalUpdate A τ ω.fst ω.snd (bpDualUpdate A b β ω.snd ω.fst) :=
  rfl

/-- Dual component of `bpStep`. -/
@[simp, grind =]
theorem snd_bpStep {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β τ : ℝ) (ω : PrimalDual n m) :
    (bpStep A b β τ ω).snd = bpDualUpdate A b β ω.snd ω.fst :=
  rfl

/-- Closed-form Basis Pursuit PDP-ALM iterate sequence generated from initial pair `ω₀`. -/
noncomputable def bpIter {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β τ : ℝ) (ω₀ : PrimalDual n m) : ℕ → PrimalDual n m
  | 0 => ω₀
  | k + 1 => bpStep A b β τ (bpIter A b β τ ω₀ k)

/-- Initial iterate of `bpIter`. -/
@[simp, grind =]
theorem bpIter_zero {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β τ : ℝ) (ω₀ : PrimalDual n m) :
    bpIter A b β τ ω₀ 0 = ω₀ :=
  rfl

/-- Recursive step of `bpIter`. -/
@[simp, grind =]
theorem bpIter_succ {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β τ : ℝ) (ω₀ : PrimalDual n m) (k : ℕ) :
    bpIter A b β τ ω₀ (k + 1) = bpStep A b β τ (bpIter A b β τ ω₀ k) :=
  rfl

/-- Exact minimization equivalence for the rescaled Euclidean $\ell_1$-proximal subproblem when
$0 < \tau$: `xStar` minimizes
$x \mapsto \|x\|_1 + (\tau / 2) \|x - x^k - \tau^{-1} A^\top (2 \lambda^{k+1} - \lambda^k)\|_2^2$
over `Set.univ` if and only if `xStar = bpPrimalUpdate A τ xk lamk lamNext`. -/
theorem isMinOn_bpProxObj_iff_eq_bpPrimalUpdate {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {τ : ℝ} (hτ_pos : 0 < τ)
    (xk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fun x ↦ EuclideanSpace.l1Norm x + (τ / 2) *
      ‖x - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)‖ ^ 2)
      Set.univ xStar ↔
      xStar = bpPrimalUpdate A τ xk lamk lamNext := by
  set c := bpPrimalCenter A τ xk lamk lamNext
  have hscale : ∀ x : EuclideanSpace ℝ (Fin n),
      EuclideanSpace.l1Norm x + (τ / 2) *
          ‖x - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)‖ ^ 2 =
        τ * ((1 / 2) * ‖c - x‖ ^ 2 + τ⁻¹ * (∑ j : Fin n, |x j|)) := by
    intro x
    rw [sub_bpPrimalCenter_eq, norm_sub_rev x c, ← EuclideanSpace.l1Norm_def]
    field_simp [hτ_pos.ne']
    ring
  rw [isMinOn_univ_iff, bpPrimalUpdate_def,
    ← EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (inv_nonneg.mpr hτ_pos.le) c xStar]
  refine forall_congr' fun x ↦ ?_
  rw [hscale xStar, hscale x, mul_le_mul_iff_right₀ hτ_pos]

/-- Three-way Basis Pursuit primal subproblem equivalence under $0 < \beta$ and
$\beta \|A^\top A\| < \tau$:
1. Minimizing `pdpPrimalObj EuclideanSpace.l1Norm A b (pdpProxMatrixOne A β τ) β xk lamk lamNext`
   over `Set.univ` is equivalent to minimizing the decoupled Euclidean proximal objective
   $x \mapsto \|x\|_1 + (\tau / 2) \|x - x^k - \tau^{-1} A^\top (2 \lambda^{k+1} - \lambda^k)\|_2^2$
   over `Set.univ`;
2. Minimizing that proximal objective over `Set.univ` holds if and only if
   `xStar = bpPrimalUpdate A τ xk lamk lamNext`. -/
theorem isMinOn_bp_pdpPrimalObj_iff {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ)
    (xk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (IsMinOn (pdpPrimalObj EuclideanSpace.l1Norm A b (pdpProxMatrixOne A β τ) β
        xk lamk lamNext) Set.univ xStar ↔
      IsMinOn (fun x ↦ EuclideanSpace.l1Norm x + (τ / 2) *
        ‖x - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)‖ ^ 2)
        Set.univ xStar) ∧
    (IsMinOn (fun x ↦ EuclideanSpace.l1Norm x + (τ / 2) *
        ‖x - xk - τ⁻¹ • Matrix.toEuclideanLin Aᵀ ((2 : ℝ) • lamNext - lamk)‖ ^ 2)
        Set.univ xStar ↔
      xStar = bpPrimalUpdate A τ xk lamk lamNext) := by
  have hτ_pos : 0 < τ := lt_of_le_of_lt (mul_nonneg hβ.le (norm_nonneg _)) hτ
  exact ⟨isMinOn_pdpPrimalObj_proxOne_iff EuclideanSpace.l1Norm Set.univ A b hβ hτ
      xk lamk lamNext xStar,
    isMinOn_bpProxObj_iff_eq_bpPrimalUpdate A hτ_pos xk lamk lamNext xStar⟩

/-- Unique global minimizer characterization of `bpPrimalUpdate` for the Basis Pursuit
`pdpPrimalObj` subproblem with `Q = pdpProxMatrixOne A β τ` when $0 < \beta$ and
$\beta \|A^\top A\| < \tau$. -/
theorem bp_pdpPrimalObj_unique_minimizer {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ)
    (xk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (pdpPrimalObj EuclideanSpace.l1Norm A b (pdpProxMatrixOne A β τ) β
        xk lamk lamNext) Set.univ (bpPrimalUpdate A τ xk lamk lamNext) ∧
      ∀ xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (pdpPrimalObj EuclideanSpace.l1Norm A b (pdpProxMatrixOne A β τ) β
          xk lamk lamNext) Set.univ xStar →
          xStar = bpPrimalUpdate A τ xk lamk lamNext := by
  refine ⟨?_, fun xStar hmin ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := isMinOn_bp_pdpPrimalObj_iff A b hβ hτ xk lamk lamNext
      (bpPrimalUpdate A τ xk lamk lamNext)
    exact h1.mpr (h2.mpr rfl)
  · obtain ⟨h1, h2⟩ := isMinOn_bp_pdpPrimalObj_iff A b hβ hτ xk lamk lamNext xStar
    exact h2.mp (h1.mp hmin)

/-- Identification of `bpPrimalUpdate` with the abstract primal minimizer operator `pdpPrimalStep`
for `θ = EuclideanSpace.l1Norm`, `X = Set.univ`, and `Q = pdpProxMatrixOne A β τ`. -/
theorem bpPrimalUpdate_eq_pdpPrimalStep {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ)
    (xk : EuclideanSpace ℝ (Fin n)) (lamk lamNext : EuclideanSpace ℝ (Fin m)) :
    bpPrimalUpdate A τ xk lamk lamNext =
      pdpPrimalStep Set.univ univ_nonempty isClosed_univ EuclideanSpace.l1Norm
        convexOn_univ_l1Norm lowerSemicontinuousOn_univ_l1Norm A b
        (pdpProxMatrixOne A β τ) β hβ (posDef_pdpProxMatrixOne A hβ hτ) xk lamk lamNext := by
  symm
  rw [pdpPrimalStep_eq_iff]
  exact ⟨trivial, (bp_pdpPrimalObj_unique_minimizer A b hβ hτ xk lamk lamNext).1⟩

/-- Every explicit soft-thresholding step `bpStep` satisfies `IsEqPDPALMStep` with
`θ = EuclideanSpace.l1Norm`, `X = Set.univ`, and `Q = pdpProxMatrixOne A β τ`. -/
theorem isEqPDPALMStep_bpStep {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ) (ω : PrimalDual n m) :
    IsEqPDPALMStep EuclideanSpace.l1Norm Set.univ A b (pdpProxMatrixOne A β τ) β
      ω (bpStep A b β τ ω) :=
  ⟨rfl, trivial, (bp_pdpPrimalObj_unique_minimizer A b hβ hτ ω.fst ω.snd _).1⟩

/-- Every closed-form Basis Pursuit iterate sequence `bpIter` is a valid trajectory
`IsEqPDPALMTraj` of the single-block equality-constrained PDP-ALM with
`Q = pdpProxMatrixOne A β τ`. -/
theorem isEqPDPALMTraj_bpIter {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ) (ω₀ : PrimalDual n m) :
    IsEqPDPALMTraj EuclideanSpace.l1Norm Set.univ A b (pdpProxMatrixOne A β τ) β
      (bpIter A b β τ ω₀) :=
  fun k ↦ isEqPDPALMStep_bpStep A b hβ hτ (bpIter A b β τ ω₀ k)

/-- Exact step-operator equality between `bpStep` and `pdpEqStep`. -/
theorem bpStep_eq_pdpEqStep {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ) (ω : PrimalDual n m) :
    bpStep A b β τ ω =
      pdpEqStep Set.univ univ_nonempty isClosed_univ EuclideanSpace.l1Norm
        convexOn_univ_l1Norm lowerSemicontinuousOn_univ_l1Norm A b
        (pdpProxMatrixOne A β τ) β hβ (posDef_pdpProxMatrixOne A hβ hτ) ω := by
  rw [bpStep_def, pdpEqStep_def, bpDualUpdate_def,
    bpPrimalUpdate_eq_pdpPrimalStep A b hβ hτ ω.fst ω.snd (pdpEqDualUpdate A b β ω.snd ω.fst)]

/-- Exact sequence equality identifying the closed-form soft-thresholding sequence `bpIter` with
`pdpEqIter` on `Set.univ` for `θ = EuclideanSpace.l1Norm` and `Q = pdpProxMatrixOne A β τ`. -/
theorem bpIter_eq_pdpEqIter {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ) (ω₀ : PrimalDual n m) :
    bpIter A b β τ ω₀ =
      pdpEqIter Set.univ univ_nonempty isClosed_univ EuclideanSpace.l1Norm
        convexOn_univ_l1Norm lowerSemicontinuousOn_univ_l1Norm A b
        (pdpProxMatrixOne A β τ) β hβ (posDef_pdpProxMatrixOne A hβ hτ) ω₀ := by
  ext k : 1
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [bpIter_succ, pdpEqIter_succ, ih, bpStep_eq_pdpEqStep A b hβ hτ]

/-- Simplified block representation of the metric matrix
`pdpMetricMatrix A (pdpProxMatrixOne A β τ) β = [[τ I, -Aᵀ], [-A, β⁻¹ I]]`. -/
theorem pdpMetricMatrix_proxOne_eq {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (β τ : ℝ) :
    pdpMetricMatrix A (pdpProxMatrixOne A β τ) β =
      Matrix.fromBlocks (τ • (1 : Matrix (Fin n) (Fin n) ℝ)) (-Aᵀ) (-A)
        (β⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  rw [pdpMetricMatrix_def, pdpProxMatrixOne_def, add_sub_cancel]

/-- Strict `H`-weighted Fejér contraction for the closed-form Basis Pursuit sequence `bpIter`
with respect to any saddle point `ωStar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ
(eqDualCone m) A b`. -/
theorem bpIter_fejer_contraction {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ)
    {ωStar : PrimalDual n m}
    (hωStar : ωStar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b)
    (ω₀ : PrimalDual n m) (k : ℕ) :
    quadForm (pdpMetricMatrix A (pdpProxMatrixOne A β τ) β)
        (primalDualEquiv n m (bpIter A b β τ ω₀ (k + 1) - ωStar)).ofLp ≤
      quadForm (pdpMetricMatrix A (pdpProxMatrixOne A β τ) β)
          (primalDualEquiv n m (bpIter A b β τ ω₀ k - ωStar)).ofLp -
        quadForm (pdpMetricMatrix A (pdpProxMatrixOne A β τ) β)
          (primalDualEquiv n m (bpIter A b β τ ω₀ k - bpIter A b β τ ω₀ (k + 1))).ofLp :=
  pdpEq_fejer_contraction convexOn_univ_l1Norm hβ (posDef_pdpProxMatrixOne A hβ hτ)
    (isEqPDPALMTraj_bpIter A b hβ hτ ω₀) hωStar k

/-- `H`-weighted quasi-Fejér monotonicity of the closed-form Basis Pursuit sequence `bpIter`. -/
theorem bpIter_isMetricQuasiFejer {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ) (ω₀ : PrimalDual n m) :
    IsMetricQuasiFejer (pdpMetricMatrix A (pdpProxMatrixOne A β τ) β)
      (primalDualEquiv n m '' viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b)
      (fun k ↦ primalDualEquiv n m (bpIter A b β τ ω₀ k)) :=
  pdpEq_isMetricQuasiFejer convexOn_univ_l1Norm hβ (posDef_pdpProxMatrixOne A hβ hτ)
    (isEqPDPALMTraj_bpIter A b hβ hτ ω₀)

/-- Global iterate convergence of the closed-form soft-thresholding Basis Pursuit sequence `bpIter`
when $0 < \beta$, $\beta \|A^\top A\| < \tau$, and the saddle-point solution set is nonempty:
`bpIter A b β τ ω₀` converges to a saddle point `ωBar` whose primal part `ωBar.fst` is an optimal
Basis Pursuit solution. -/
theorem bpIter_tendsto_solution {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ)
    (hsol : (viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b).Nonempty)
    (ω₀ : PrimalDual n m) :
    ∃ ωBar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b,
      IsBasisPursuitSolution A b ωBar.fst ∧
      Tendsto (bpIter A b β τ ω₀) atTop (𝓝 ωBar) := by
  obtain ⟨ωBar, hωBar, hlim⟩ := pdpEq_tendsto_viSolutionSet isClosed_univ
    convexOn_univ_l1Norm lowerSemicontinuousOn_univ_l1Norm hβ
    (posDef_pdpProxMatrixOne A hβ hτ) hsol (isEqPDPALMTraj_bpIter A b hβ hτ ω₀)
  exact ⟨ωBar, hωBar, isBasisPursuitSolution_of_mem_viSolutionSet hωBar, hlim⟩

/-- When the Basis Pursuit problem admits a unique primal minimizer `xStar` and a nonempty
saddle-point set, the primal iterates `(bpIter A b β τ ω₀ k).fst` converge directly to `xStar`
from every initial pair `ω₀`. -/
theorem bpIter_fst_tendsto_unique_solution {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ)
    (hsol : (viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone m) A b).Nonempty)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (huniq : ∀ y : EuclideanSpace ℝ (Fin n), IsBasisPursuitSolution A b y → y = xStar)
    (ω₀ : PrimalDual n m) :
    Tendsto (fun k ↦ (bpIter A b β τ ω₀ k).fst) atTop (𝓝 xStar) := by
  obtain ⟨ωBar, -, hbpBar, hlim⟩ := bpIter_tendsto_solution A b hβ hτ hsol ω₀
  have hfst_eq : ωBar.fst = xStar := huniq ωBar.fst hbpBar
  rw [← hfst_eq]
  exact ((WithLp.fstL 2 ℝ _ _).continuous.tendsto ωBar).comp hlim

/-- Worst-case $O(1/t)$ ergodic variational convergence rate for the closed-form soft-thresholding
Basis Pursuit sequence `bpIter` when $0 < \beta$ and $\beta \|A^\top A\| < \tau$. -/
theorem bpIter_ergodic_rate {n m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {β τ : ℝ} (hβ : 0 < β) (hτ : β * ‖Aᵀ * A‖ < τ)
    (ω₀ : PrimalDual n m) (t : ℕ) :
    ADMM.ergodicAvg (bpIter A b β τ ω₀) (t + 1) ∈ omegaSet Set.univ (eqDualCone m) ∧
      ∀ ωRef ∈ omegaSet Set.univ (eqDualCone m),
        EuclideanSpace.l1Norm (ADMM.ergodicAvg (bpIter A b β τ ω₀) (t + 1)).fst -
            EuclideanSpace.l1Norm ωRef.fst +
          ⟪ADMM.ergodicAvg (bpIter A b β τ ω₀) (t + 1) - ωRef,
            saddleOperator A b ωRef⟫_ℝ ≤
          (1 / (2 * ((t : ℝ) + 1))) *
            quadForm (pdpMetricMatrix A (pdpProxMatrixOne A β τ) β)
              (primalDualEquiv n m (ωRef - ω₀)).ofLp :=
  pdpEq_ergodic_rate convexOn_univ_l1Norm hβ (posDef_pdpProxMatrixOne A hβ hτ)
    (isEqPDPALMTraj_bpIter A b hβ hτ ω₀) t

end SoftThresholdingPDPALM

/-! ### 4. Non-Degenerate Intended-Domain Benchmarks and Joint Non-Vacuity -/

section Benchmarks

/-- Concrete underdetermined $1 \times 2$ full-row-rank sensing matrix $A = [1 \;\; 2]$. -/
private def bpBenchmarkMatrix : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 2

private lemma mulVec_bpBenchmarkMatrix_zero (v : Fin 2 → ℝ) :
    (bpBenchmarkMatrix.mulVec v) 0 = v 0 + 2 * v 1 := by
  simp [bpBenchmarkMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma transpose_mulVec_bpBenchmarkMatrix (w : Fin 1 → ℝ) :
    (bpBenchmarkMatrixᵀ.mulVec w) 0 = w 0 ∧ (bpBenchmarkMatrixᵀ.mulVec w) 1 = 2 * w 0 := by
  simp [bpBenchmarkMatrix, Matrix.mulVec, dotProduct]

private lemma surjective_bpBenchmarkMatrix : Function.Surjective bpBenchmarkMatrix.mulVec := by
  intro y
  refine ⟨fun j ↦ if j.val = 0 then y 0 else 0, ?_⟩
  ext i
  rw [Subsingleton.elim i 0, mulVec_bpBenchmarkMatrix_zero]
  simp

private lemma opNorm_bpBenchmarkMatrix_eq : ‖bpBenchmarkMatrix‖ = Real.sqrt 5 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 5) fun u ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 5) (norm_nonneg u))).mp ?_
    have hlhs : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
        bpBenchmarkMatrix) u‖ ^ 2 = (u 0 + 2 * u 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      change ((bpBenchmarkMatrix.mulVec u.ofLp) 0) ^ 2 = (u 0 + 2 * u 1) ^ 2
      rw [mulVec_bpBenchmarkMatrix_zero]
    have hrhs : (Real.sqrt 5 * ‖u‖) ^ 2 = 5 * ((u 0) ^ 2 + (u 1) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg (2 * u 0 - u 1)]
  · let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j ↦ if j.val = 0 then (1 : ℝ) else 2)
    have hu_sq : ‖u‖ ^ 2 = 5 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      norm_num [u]
    have hu_norm : ‖u‖ = Real.sqrt 5 := by
      rw [← hu_sq, Real.sqrt_sq (norm_nonneg u)]
    have hAu_sq : ‖Matrix.toEuclideanLin bpBenchmarkMatrix u‖ ^ 2 = 5 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      change ((bpBenchmarkMatrix.mulVec u.ofLp) 0) ^ 2 = 5 ^ 2
      rw [mulVec_bpBenchmarkMatrix_zero]
      norm_num [u]
    have hAu_norm : ‖Matrix.toEuclideanLin bpBenchmarkMatrix u‖ = 5 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hAu_sq
    have hmul := bpBenchmarkMatrix.l2_opNorm_mulVec u
    change ‖Matrix.toEuclideanLin bpBenchmarkMatrix u‖ ≤ ‖bpBenchmarkMatrix‖ * ‖u‖ at hmul
    rw [hAu_norm, hu_norm] at hmul
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hfive : (5 : ℝ) = Real.sqrt 5 * Real.sqrt 5 := (Real.mul_self_sqrt (by norm_num)).symm
    nlinarith

private lemma opNorm_gram_bpBenchmarkMatrix_eq :
    ‖bpBenchmarkMatrixᵀ * bpBenchmarkMatrix‖ = 5 := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self,
    opNorm_bpBenchmarkMatrix_eq, Real.mul_self_sqrt (by norm_num)]

/-- Non-degenerate underdetermined (`m = 1 < 2 = n`) Basis Pursuit benchmark:
for $A = [1 \;\; 2]$, $b = (2) \ne 0$, $\beta = 1$, and $\tau = 6$, one has
$\|A^\top A\| = 5$, $\beta \|A^\top A\| < \tau$, positive definite proximal matrix
`pdpProxMatrixOne A β τ`, unique sparse Basis Pursuit solution $x^* = (0, 1)$
($\|x^*\|_0 = 1$, $\|x^*\|_1 = 1$), and dual multiplier $\lambda^* = (1/2)$ with
$(x^*, \lambda^*) \in \mathrm{viSolutionSet}$, simultaneously inhabiting every hypothesis of
`bpIter_tendsto_solution` and converging from every initial iterate `ω₀` to a saddle point with
primal limit $x^*$. -/
theorem exists_underdetermined_bp_benchmark :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 2
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2 : ℝ))
    let β : ℝ := 1
    let τ : ℝ := 6
    let xStar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun j ↦ if j.val = 0 then (0 : ℝ) else 1)
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
    (1 : ℕ) < 2 ∧
      Function.Surjective A.mulVec ∧
      b ≠ 0 ∧
      xStar ≠ 0 ∧
      EuclideanSpace.l0Norm xStar = 1 ∧
      0 < β ∧
      ‖Aᵀ * A‖ = 5 ∧
      β * ‖Aᵀ * A‖ < τ ∧
      (pdpProxMatrixOne A β τ).PosDef ∧
      mkPrimalDual xStar lamStar ∈
        viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone 1) A b ∧
      (∀ y : EuclideanSpace ℝ (Fin 2), IsBasisPursuitSolution A b y ↔ y = xStar) ∧
      bpStep A b β τ (mkPrimalDual xStar lamStar) = mkPrimalDual xStar lamStar ∧
      ∀ ω₀ : PrimalDual 2 1,
        ∃ ωBar ∈ viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone 1) A b,
          ωBar.fst = xStar ∧ Tendsto (bpIter A b β τ ω₀) atTop (𝓝 ωBar) := by
  intro A b β τ xStar lamStar
  have hA_eq : A = bpBenchmarkMatrix := rfl
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 : b 0 = 0 := by rw [hb0]; rfl
    change (2 : ℝ) = 0 at h0
    norm_num at h0
  have hxStar_ne : xStar ≠ 0 := by
    intro hx0
    have h1 : xStar 1 = 0 := by rw [hx0]; rfl
    change (if (1 : Fin 2).val = 0 then (0 : ℝ) else 1) = 0 at h1
    norm_num at h1
  have hl0 : EuclideanSpace.l0Norm xStar = 1 := by
    have hx_single : xStar = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext j
      fin_cases j <;> simp [xStar]
    rw [hx_single]
    exact EuclideanSpace.l0Norm_single_of_ne_zero 1 one_ne_zero
  have hβ_pos : 0 < β := by norm_num [β]
  have hgram : ‖Aᵀ * A‖ = 5 := by rw [hA_eq]; exact opNorm_gram_bpBenchmarkMatrix_eq
  have hτ_gt : β * ‖Aᵀ * A‖ < τ := by rw [hgram]; norm_num [β, τ]
  have hQ_pos : (pdpProxMatrixOne A β τ).PosDef := posDef_pdpProxMatrixOne A hβ_pos hτ_gt
  have hfeas : Matrix.toEuclideanLin A xStar = b := by
    ext i
    rw [Subsingleton.elim i 0]
    change (bpBenchmarkMatrix.mulVec xStar.ofLp) 0 = b 0
    rw [mulVec_bpBenchmarkMatrix_zero]
    norm_num [xStar, b]
  have hg_vals : (Matrix.toEuclideanLin Aᵀ lamStar) 0 = 1 / 2 ∧
      (Matrix.toEuclideanLin Aᵀ lamStar) 1 = 1 := by
    obtain ⟨h0, h1⟩ := transpose_mulVec_bpBenchmarkMatrix lamStar.ofLp
    exact ⟨by simpa [A, bpBenchmarkMatrix, lamStar] using h0,
      by simpa [A, bpBenchmarkMatrix, lamStar] using h1⟩
  have hvi : mkPrimalDual xStar lamStar ∈
      viSolutionSet EuclideanSpace.l1Norm Set.univ (eqDualCone 1) A b := by
    rw [mem_bp_viSolutionSet_iff_kkt]
    refine ⟨hfeas, fun j ↦ ?_⟩
    fin_cases j
    · dsimp only
      rw [Fin.zero_eta, fst_mkPrimalDual, snd_mkPrimalDual, hg_vals.1]
      norm_num [xStar]
    · dsimp only
      rw [Fin.mk_one, fst_mkPrimalDual, snd_mkPrimalDual, hg_vals.2]
      norm_num [xStar]
  have huniq : ∀ y : EuclideanSpace ℝ (Fin 2), IsBasisPursuitSolution A b y ↔ y = xStar := by
    intro y
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ isBasisPursuitSolution_of_mem_viSolutionSet hvi⟩
    have hy0 : y 0 = 0 := by
      refine eq_zero_of_isBasisPursuitSolution_of_abs_lt_one hvi hy (i := 0) ?_
      rw [snd_mkPrimalDual, hg_vals.1]
      norm_num
    have hy_feas : (bpBenchmarkMatrix.mulVec y.ofLp) 0 = 2 := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hy.toEuclideanLin_eq
      exact h
    rw [mulVec_bpBenchmarkMatrix_zero] at hy_feas
    have hy0' : y.ofLp 0 = 0 := hy0
    have hy1 : y 1 = 1 := by linarith
    ext j
    fin_cases j
    · simpa [xStar] using hy0
    · simpa [xStar] using hy1
  have hfixed : bpStep A b β τ (mkPrimalDual xStar lamStar) = mkPrimalDual xStar lamStar := by
    have hd : bpDualUpdate A b β lamStar xStar = lamStar := by
      rw [bpDualUpdate_eq_sub, hfeas, sub_self, smul_zero, sub_zero]
    rw [bpStep_def, fst_mkPrimalDual, snd_mkPrimalDual, hd]
    have htwo : (2 : ℝ) • lamStar - lamStar = lamStar := by rw [two_smul, add_sub_cancel_right]
    have hp : bpPrimalUpdate A τ xStar lamStar lamStar = xStar := by
      ext j
      rw [bpPrimalUpdate_apply, bpPrimalCenter_apply, htwo]
      fin_cases j
      · dsimp only
        rw [Fin.zero_eta, hg_vals.1]
        have hx0 : xStar 0 = 0 := by simp [xStar]
        rw [hx0, Real.softThreshold_of_abs_le (by norm_num [τ])]
      · dsimp only
        rw [Fin.mk_one, hg_vals.2]
        have hx1 : xStar 1 = 1 := by simp [xStar]
        rw [hx1, Real.softThreshold_of_ge (by norm_num [τ]) (by norm_num [τ])]
        norm_num [τ]
    rw [hp]
  refine ⟨by decide, by rw [hA_eq]; exact surjective_bpBenchmarkMatrix, hb_ne, hxStar_ne, hl0,
    hβ_pos, hgram, hτ_gt, hQ_pos, hvi, huniq, hfixed, fun ω₀ ↦ ?_⟩
  obtain ⟨ωBar, hωBar, hbpBar, hlim⟩ :=
    bpIter_tendsto_solution A b hβ_pos hτ_gt ⟨mkPrimalDual xStar lamStar, hvi⟩ ω₀
  exact ⟨ωBar, hωBar, (huniq ωBar.fst).mp hbpBar, hlim⟩

/-- Active inequality-constrained (`A x ≥ b`) non-degenerate single-block PDP-ALM benchmark:
for $m = 1 < 2 = n$, $X = \mathbb{R}^2$, $\theta(x) = \frac{1}{2}\|x\|_2^2$, $A = [1 \;\; 2]$,
$b = (5) \ne 0$, $\beta = 1$, $\tau = 6$, and $Q = \tau I - \beta A^\top A$, the unconstrained
minimizer $0$ is infeasible ($0 \notin \mathrm{ineqFeasibleSet}$), the unique variational
inequality saddle point is $(x^*, \lambda^*) = ((1, 2), (1))$ with active boundary constraint
$A x^* = b$ and strictly positive multiplier $\lambda^*_0 = 1 > 0$, all hypotheses of
`pdpIter_ineqDualCone_tendsto_viSolutionSet` hold simultaneously, and for every initial iterate
`ω₀` the projected single-block sequence `pdpIter` converges directly to $(x^*, \lambda^*)$. -/
theorem exists_active_ineq_pdp_benchmark :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.val = 0 then (1 : ℝ) else 2
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (5 : ℝ))
    let β : ℝ := 1
    let τ : ℝ := 6
    let Q : Matrix (Fin 2) (Fin 2) ℝ := pdpProxMatrixOne A β τ
    let xStar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun j ↦ if j.val = 0 then (1 : ℝ) else 2)
    let lamStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    ∃ (hθ : ConvexOn ℝ X θ) (hθ_lsc : LowerSemicontinuousOn θ X)
      (hβ : 0 < β) (hQ : Q.PosDef),
      (1 : ℕ) < 2 ∧
      b ≠ 0 ∧
      xStar ≠ 0 ∧
      0 < lamStar.ofLp 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∉ ineqFeasibleSet X A b ∧
      Matrix.toEuclideanLin A xStar = b ∧
      viSolutionSet θ X (ineqDualCone 1) A b = {mkPrimalDual xStar lamStar} ∧
      ∀ ω₀ : PrimalDual 2 1,
        Tendsto (pdpIter X univ_nonempty isClosed_univ (ineqDualCone 1) (ineqDualCone_nonempty 1)
          (isClosed_ineqDualCone 1) (convex_ineqDualCone 1) θ hθ hθ_lsc A b Q β hβ hQ ω₀)
          atTop (𝓝 (mkPrimalDual xStar lamStar)) := by
  intro X θ A b β τ Q xStar lamStar
  have hA_eq : A = bpBenchmarkMatrix := rfl
  have hθ_eq : θ = quadRegTerm 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
    ext x
    simp [θ, quadRegTerm_def]
  have hId_pos : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := posDef_pdpIdentity 2
  have hθ : ConvexOn ℝ X θ := by
    rw [hθ_eq]
    exact convexOn_quadRegTerm convex_univ 0 0 hId_pos.posSemidef 0
  have hθ_lsc : LowerSemicontinuousOn θ X := by
    rw [hθ_eq]
    exact (differentiable_quadRegTerm 0 0 1 0).continuous.continuousOn.lowerSemicontinuousOn
  have hβ : 0 < β := by norm_num [β]
  have hτ_gt : β * ‖Aᵀ * A‖ < τ := by
    rw [hA_eq, opNorm_gram_bpBenchmarkMatrix_eq]
    norm_num [β, τ]
  have hQ : Q.PosDef := posDef_pdpProxMatrixOne A hβ hτ_gt
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 : b 0 = 0 := by rw [hb0]; rfl
    change (5 : ℝ) = 0 at h0
    norm_num at h0
  have hxStar_ne : xStar ≠ 0 := by
    intro hx0
    have h0 : xStar 0 = 0 := by rw [hx0]; rfl
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hlam_pos : 0 < lamStar.ofLp 0 := by norm_num [lamStar]
  have hzero_infeas : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ineqFeasibleSet X A b := by
    intro h0
    have hle := h0.2 0
    rw [map_zero] at hle
    change (5 : ℝ) ≤ 0 at hle
    norm_num at hle
  have hAxStar : Matrix.toEuclideanLin A xStar = b := by
    ext i
    fin_cases i
    change (bpBenchmarkMatrix.mulVec xStar.ofLp) 0 = b 0
    rw [mulVec_bpBenchmarkMatrix_zero]
    norm_num [xStar, b]
  have hA_adj_lamStar : Matrix.toEuclideanLin Aᵀ lamStar = xStar := by
    obtain ⟨h0, h1⟩ := transpose_mulVec_bpBenchmarkMatrix lamStar.ofLp
    ext j
    fin_cases j
    · simpa [A, bpBenchmarkMatrix, lamStar, xStar] using h0
    · simpa [A, bpBenchmarkMatrix, lamStar, xStar] using h1
  have hsol_singleton :
      viSolutionSet θ X (ineqDualCone 1) A b = {mkPrimalDual xStar lamStar} := by
    ext ωBar
    rw [Set.mem_singleton_iff]
    constructor
    · intro hωBar
      have hsaddle := mem_viSolutionSet_iff_isSaddlePoint.mp hωBar
      obtain ⟨hfeasBar, -, hminBar⟩ := hsaddle.ineqFeasible_and_isMinOn
      have hxStar_feas : xStar ∈ ineqFeasibleSet X A b := by
        refine ⟨trivial, fun i ↦ ?_⟩
        fin_cases i
        rw [hAxStar]
      have hθ_le : θ ωBar.fst ≤ θ xStar := hminBar hxStar_feas
      have hfeas_ineq : 5 ≤ ωBar.fst 0 + 2 * ωBar.fst 1 := by
        have h0 := hfeasBar.2 0
        change (5 : ℝ) ≤ (bpBenchmarkMatrix.mulVec ωBar.fst.ofLp) 0 at h0
        rwa [mulVec_bpBenchmarkMatrix_zero] at h0
      have hθ_val : θ ωBar.fst = (1 / 2) * ((ωBar.fst 0) ^ 2 + (ωBar.fst 1) ^ 2) := by
        dsimp only [θ]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hθ_star : θ xStar = 5 / 2 := by
        dsimp only [θ]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num [xStar]
      rw [hθ_val, hθ_star] at hθ_le
      have hsq_zero : (ωBar.fst 0 - 1) ^ 2 + (ωBar.fst 1 - 2) ^ 2 ≤ 0 := by nlinarith
      have hy0 : ωBar.fst 0 = 1 := by
        nlinarith [sq_nonneg (ωBar.fst 0 - 1), sq_nonneg (ωBar.fst 1 - 2)]
      have hy1 : ωBar.fst 1 = 2 := by
        nlinarith [sq_nonneg (ωBar.fst 0 - 1), sq_nonneg (ωBar.fst 1 - 2)]
      have hfst_eq : ωBar.fst = xStar := by
        ext j
        fin_cases j
        · simpa [xStar] using hy0
        · simpa [xStar] using hy1
      obtain ⟨-, -, hprimalBar, -⟩ := isSaddlePoint_iff_decoupled_vi.mp hsaddle
      let gBar : EuclideanSpace ℝ (Fin 2) := Matrix.toEuclideanLin Aᵀ ωBar.snd
      have hp := hprimalBar gBar trivial
      rw [hfst_eq, inner_neg_right] at hp
      have hgBar_vals : gBar 0 = ωBar.snd 0 ∧ gBar 1 = 2 * ωBar.snd 0 := by
        obtain ⟨h0, h1⟩ := transpose_mulVec_bpBenchmarkMatrix ωBar.snd.ofLp
        exact ⟨h0, h1⟩
      have hp_coord : 0 ≤ (1 / 2) * ((gBar 0) ^ 2 + (gBar 1) ^ 2) - 5 / 2 -
          ((gBar 0 - 1) * gBar 0 + (gBar 1 - 2) * gBar 1) := by
        have h1 : θ gBar = (1 / 2) * ((gBar 0) ^ 2 + (gBar 1) ^ 2) := by
          dsimp only [θ]
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h2 : ⟪gBar - xStar, gBar⟫_ℝ = (gBar 0 - 1) * gBar 0 + (gBar 1 - 2) * gBar 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [xStar, RCLike.inner_apply, mul_comm]
        rw [h1, hθ_star, h2] at hp
        linarith
      rw [hgBar_vals.1, hgBar_vals.2] at hp_coord
      have hl_sq : (ωBar.snd 0 - 1) ^ 2 ≤ 0 := by nlinarith
      have hl0 : ωBar.snd 0 = 1 := by nlinarith [sq_nonneg (ωBar.snd 0 - 1)]
      have hsnd_eq : ωBar.snd = lamStar := by
        ext i
        fin_cases i
        simpa [lamStar] using hl0
      rw [← mkPrimalDual_fst_snd ωBar, hfst_eq, hsnd_eq]
    · rintro rfl
      rw [mem_viSolutionSet_iff_isSaddlePoint, isSaddlePoint_iff_decoupled_vi]
      refine ⟨trivial, fun i ↦ ?_, fun x _ ↦ ?_, fun lam _ ↦ ?_⟩
      · fin_cases i
        norm_num [lamStar]
      · simp only [fst_mkPrimalDual, snd_mkPrimalDual, hA_adj_lamStar, inner_neg_right]
        dsimp only [θ]
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
        have hx0 : xStar 0 = 1 := by simp [xStar]
        have hx1 : xStar 1 = 2 := by simp [xStar]
        rw [hx0, hx1]
        nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 2)]
      · simp only [fst_mkPrimalDual, snd_mkPrimalDual, hAxStar, sub_self, inner_zero_right,
          le_rfl]
  have hsol_ne : (viSolutionSet θ X (ineqDualCone 1) A b).Nonempty := by
    rw [hsol_singleton]
    exact singleton_nonempty _
  refine ⟨hθ, hθ_lsc, hβ, hQ, by decide, hb_ne, hxStar_ne, hlam_pos, hzero_infeas, hAxStar,
    hsol_singleton, fun ω₀ ↦ ?_⟩
  obtain ⟨ωLim, hωLim_mem, -, hLim⟩ := pdpIter_ineqDualCone_tendsto_viSolutionSet X
    univ_nonempty isClosed_univ θ hθ hθ_lsc A b Q β hβ hQ hsol_ne ω₀
  rw [hsol_singleton, Set.mem_singleton_iff] at hωLim_mem
  rwa [hωLim_mem] at hLim

end Benchmarks

end Papers.arxiv_2305_03922
