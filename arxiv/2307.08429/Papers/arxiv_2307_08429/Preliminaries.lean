module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Prudente, D. R. Souza, "Global
   convergence of a BFGS-type algorithm for nonconvex multiobjective optimization problems",
   arXiv:2307.08429, https://arxiv.org/abs/2307.08429, DOI:
   https://doi.org/10.1007/s10589-024-00571-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.SteepestDescent

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries and Modified BFGS Algorithm Definitions

This module formalizes under standard Lean axioms the multiobjective optimality preliminaries,
the quasi-Newton and steepest-descent subproblems, and the modified BFGS algorithm definitions and
per-step invariants from Sections 2 and 3 of L. F. Prudente and D. R. Souza, *Global convergence
of a BFGS-type algorithm for nonconvex multiobjective optimization problems* (`arXiv:2307.08429v2`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_08429`:

- **Directional derivatives, descent directions, and Pareto criticality**: `maxDirDeriv`,
  `IsDescentDirection`, `disjoint_neg_posOrthant_range_fderiv_iff_isParetoCritical`,
  `isDescentDirection_of_maxDirDeriv_lt_zero`, `forall_maxDirDeriv_nonneg_iff_isParetoCritical`,
  `not_isParetoCritical_iff_exists_maxDirDeriv_lt_zero`.
- **Criticality, optimality, and convexity**:
  `isWeaklyEfficient_univ_of_convex_of_isParetoCritical`,
  `isEfficient_univ_of_strictConvex_of_isParetoCritical`, `criticality_optimality_convexity`.
- **Quasi-Newton subproblem, epigraph quadratic program, and KKT system**:
  `exists_pos_forall_mul_norm_sq_le_dotProduct_mulVec`, `quasiNewtonSubObj`,
  `existsUnique_isMinOn_quasiNewtonSubObj`, `quasiNewtonDir`, `quasiNewtonVal`,
  `quasiNewtonEpigraph`, `IsQuasiNewtonKKTMultiplier`, `exists_isQuasiNewtonKKTMultiplier`,
  `quasiNewtonDir_ofLp_eq_neg_inv_mulVec`, `quasiNewtonVal_eq_neg_half_quad`,
  `quasiNewtonVal_le_half_maxDirDeriv`.
- **Pareto characterization of quasi-Newton and steepest-descent directions**:
  `isParetoCritical_iff_quasiNewtonDir_eq_zero_and_val_eq_zero`,
  `not_isParetoCritical_quasiNewton_bounds`, `quasiNewton_pareto_characterization`,
  `steepestDescentDirAt`, `norm_steepestDescentDir_sub_sq_le`, `continuous_steepestDescentDir`,
  `steepestDescentDirAt_properties`.
- **Modified BFGS algorithm definitions and per-step invariants**:
  `levelSet`, `IsMultiobjectiveWolfeStep`, `mbfgsEta`, `mbfgsRegParam`, `mbfgsGamma`,
  `inner_mbfgsGamma_ge`, `inner_mbfgsGamma_pos`, `IsMBFGSSequence` (allowing
  `ϑ k ∈ Set.Icc ϑMin ϑMax` for `0 < ϑMin ≤ ϑMax` with strict open-interval bridge
  `IsMBFGSSequence.of_mem_Ioo`), `IsMBFGSSequence.posDef_B`, `IsMBFGSSequence.obj_strictAnti`,
  `IsMBFGSSequence.secant_eq`.

## Source correspondence

Anchored to `BFGS-Global.tex` (`arXiv:2307.08429v2`):

- `\label{sec:pre}`, `\label{dderiv}`:
  `maxDirDeriv`, `IsDescentDirection`, `neg_posOrthant_eq`,
  `disjoint_neg_posOrthant_range_fderiv_iff_isParetoCritical`,
  `isDescentDirection_of_maxDirDeriv_lt_zero`,
  `forall_maxDirDeriv_nonneg_iff_isParetoCritical`,
  `not_isParetoCritical_iff_exists_maxDirDeriv_lt_zero`.
- `\label{eq:convex}`, `\label{Theo3.1-Bennar-Fliege}`:
  `isWeaklyEfficient_univ_of_convex_of_isParetoCritical`,
  `isEfficient_univ_of_strictConvex_of_isParetoCritical`,
  `criticality_optimality_convexity`.
- `\label{probnewton}`, `\label{lambdaN}`:
  `quasiNewtonSubObj`, `existsUnique_isMinOn_quasiNewtonSubObj`, `quasiNewtonDir`,
  `quasiNewtonVal`, `quasiNewtonEpigraph`, `isMinOn_fst_quasiNewtonEpigraph_iff`,
  `quasiNewtonSubObj_one_eq_steepestDescentSubObj`, `quasiNewtonDir_one_eq_steepestDescentDir`,
  `IsQuasiNewtonKKTMultiplier`, `exists_isQuasiNewtonKKTMultiplier`, `posDef_sum_smul`,
  `quasiNewtonDir_ofLp_eq_neg_inv_mulVec`, `quasiNewtonVal_eq_neg_half_quad`,
  `quasiNewtonVal_le_half_maxDirDeriv`.
- `\label{l:pareto}`: `quasiNewtonDir_eq_zero_iff_isParetoCritical`,
  `quasiNewtonVal_eq_zero_iff_isParetoCritical`,
  `isParetoCritical_iff_quasiNewtonDir_eq_zero_and_val_eq_zero`,
  `not_isParetoCritical_quasiNewton_bounds`, `quasiNewton_pareto_characterization`.
- `\label{directionsd}`, `\label{l:vtheta}`: `steepestDescentDirAt`,
  `quasiNewtonDir_one_eq_steepestDescentDirAt`, `norm_steepestDescentDir_sub_sq_le`,
  `continuous_steepestDescentDir`, `isParetoCritical_iff_steepestDescentDirAt_eq_zero`,
  `not_isParetoCritical_steepestDescentDirAt_bounds`, `continuous_steepestDescentDirAt`,
  `exists_stdSimplexSet_steepestDescentDirAt`, `norm_steepestDescentDirAt_le_norm_sum_smul`,
  `abs_norm_steepestDescentDirAt_sub_le`, `steepestDescentDirAt_properties`.
- `\label{sec:algorithm}`, `\label{teo:well}`:
  `levelSet`, `IsMultiobjectiveWolfeStep`, `mbfgsEta`, `mbfgsRegParam`, `mbfgsGamma`,
  `inner_mbfgsGamma_ge`, `inner_mbfgsGamma_pos`, `IsMBFGSSequence`,
  `IsMBFGSSequence.of_mem_Ioo`, `IsMBFGSSequence.posDef_B`, `IsMBFGSSequence.secant_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08429

open Multiobjective Filter Matrix Topology
open PaperLib.Optimization.FirstOrder
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### Directional derivatives, descent directions, and Pareto criticality -/

section DirectionalDerivatives

/-- Maximum directional derivative `\mathcal{D}(x, d) = \max_j \langle \nabla F_j(x), d \rangle`
of `F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ` at `x` in direction `d`. -/
noncomputable def maxDirDeriv {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ

theorem maxDirDeriv_def {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    maxDirDeriv F x d =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ := rfl

@[simp, grind =]
theorem maxDirDeriv_apply {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    maxDirDeriv F x d =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ := rfl

/-- Every coordinate directional derivative is bounded above by `maxDirDeriv F x d`. -/
theorem inner_gradient_le_maxDirDeriv {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x d : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ ≤ maxDirDeriv F x d :=
  Finset.le_sup' (fun i ↦ ⟪gradient (fun y ↦ F y i) x, d⟫_ℝ) (Finset.mem_univ j)

theorem maxDirDeriv_le_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x d : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    maxDirDeriv F x d ≤ c ↔ ∀ j, ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ ≤ c := by
  simp only [maxDirDeriv_apply, Finset.sup'_le_iff, Finset.mem_univ, forall_const]

theorem maxDirDeriv_lt_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x d : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    maxDirDeriv F x d < c ↔ ∀ j, ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ < c := by
  simp only [maxDirDeriv_apply, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]

theorem maxDirDeriv_zero_right {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    maxDirDeriv F x 0 = 0 := by simp [maxDirDeriv_apply]

/-- Positive homogeneity of `maxDirDeriv` in the direction argument for nonnegative scalars. -/
theorem maxDirDeriv_smul_of_nonneg {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x d : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 ≤ c) :
    maxDirDeriv F x (c • d) = c * maxDirDeriv F x d := by
  apply le_antisymm
  · rw [maxDirDeriv_le_iff]
    intro j
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_gradient_le_maxDirDeriv F x d j) hc
  · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin m ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ)
    rw [maxDirDeriv_apply, hj₀, ← inner_smul_right]
    exact inner_gradient_le_maxDirDeriv F x (c • d) j₀

/-- `d` is a descent direction for `F` at `x` if there exists `ε > 0` such that `F (x + α • d)`
strongly dominates `F x` for every step size `α ∈ (0, ε]`. -/
def IsDescentDirection {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > 0, ∀ α ∈ Set.Ioc (0 : ℝ) ε, StronglyDominates (F (x + α • d)) (F x)

theorem isDescentDirection_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) :
    IsDescentDirection F x d =
      (∃ ε > 0, ∀ α ∈ Set.Ioc (0 : ℝ) ε, StronglyDominates (F (x + α • d)) (F x)) := rfl

@[simp, grind =]
theorem isDescentDirection_iff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} :
    IsDescentDirection F x d ↔
      ∃ ε > 0, ∀ α ∈ Set.Ioc (0 : ℝ) ε, StronglyDominates (F (x + α • d)) (F x) := Iff.rfl

/-- Negating the strictly positive orthant in `Fin m → ℝ` yields the strictly negative orthant. -/
theorem neg_posOrthant_eq (m : ℕ) :
    Neg.neg '' {y : Fin m → ℝ | ∀ j, 0 < y j} = {y : Fin m → ℝ | ∀ j, y j < 0} := by
  ext y
  exact ⟨fun ⟨z, hz, hy⟩ j ↦ hy ▸ neg_neg_of_pos (hz j),
    fun hy ↦ ⟨-y, fun j ↦ neg_pos.mpr (hy j), neg_neg y⟩⟩

/-- Jacobian-image characterization of Pareto criticality: for differentiable `F` at `xStar`,
the strictly negative orthant is disjoint from `Set.range (fderiv ℝ F xStar)` if and only if
`xStar` is Pareto critical for `F`. -/
theorem disjoint_neg_posOrthant_range_fderiv_iff_isParetoCritical {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hdiff : DifferentiableAt ℝ F xStar) :
    Disjoint {y : Fin m → ℝ | ∀ j, y j < 0} (Set.range (fderiv ℝ F xStar)) ↔
      IsParetoCritical F xStar := by
  have hcoord : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) xStar := differentiableAt_pi.mp hdiff
  have hfderiv : ∀ d j, fderiv ℝ F xStar d j = fderiv ℝ (fun y ↦ F y j) xStar d := fun d j ↦ by
    rw [show F = fun y i ↦ F y i from rfl, fderiv_pi hcoord]; rfl
  have hdisj : Disjoint {y : Fin m → ℝ | ∀ j, y j < 0} (Set.range (fderiv ℝ F xStar)) ↔
      ¬ ∃ d ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        ∀ j, fderiv ℝ (fun y ↦ F y j) xStar d < 0 := by
    rw [Set.disjoint_left]
    exact ⟨fun h ⟨d, _, hd⟩ ↦ @h (fderiv ℝ F xStar d) (fun j ↦ by rw [hfderiv]; exact hd j)
      ⟨d, rfl⟩, fun h _ hy ⟨d, hd⟩ ↦
        h ⟨d, Set.mem_univ d, fun j ↦ by rw [← hfderiv, hd]; exact hy j⟩⟩
  have hconv : ∀ j : Fin m, ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun d ↦ fderiv ℝ (fun y ↦ F y j) xStar d) := fun j ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [map_add, map_smul, smul_eq_mul, le_rfl]⟩
  rw [hdisj, not_exists_lt_iff_exists_nonneg_sum_one_nonneg convex_univ hconv,
    isParetoCritical_iff]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hge; ext d
    simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul]
    have h1 := hge d (Set.mem_univ d); have h2 := hge (-d) (Set.mem_univ (-d))
    simp only [map_neg, mul_neg, Finset.sum_neg_distrib] at h2; linarith
  · intro hzero d _
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L d) hzero
    simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul] at happ; linarith

/-- Any direction `d` with strictly negative maximum directional derivative `maxDirDeriv F x d < 0`
at a point `x` where every coordinate of `F` is differentiable is a descent direction for `F`. -/
theorem isDescentDirection_of_maxDirDeriv_lt_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) x) (hD : maxDirDeriv F x d < 0) :
    IsDescentDirection F x d := by
  have hlt := maxDirDeriv_lt_iff.mp hD
  have hev_j : ∀ j, ∀ᶠ α : ℝ in 𝓝[>] 0, F (x + α • d) j < F x j := fun j ↦ by
    have hpath : HasDerivAt (fun α : ℝ ↦ x + α • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hf0 : HasFDerivAt (fun y ↦ F y j)
        (innerSL ℝ (gradient (fun y ↦ F y j) x)) (x + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using
        hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff j).hasGradientAt
    have hderiv : HasDerivAt (fun α : ℝ ↦ F (x + α • d) j) ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ 0 := by
      simpa only [Function.comp_def, innerSL_apply_apply] using hf0.comp_hasDerivAt 0 hpath
    have hmem : ∀ᶠ α : ℝ in 𝓝[>] 0, α⁻¹ * (F (x + α • d) j - F x j) < 0 := by
      simpa [smul_eq_mul] using hderiv.tendsto_slope_zero_right.eventually (Iio_mem_nhds (hlt j))
    filter_upwards [hmem, self_mem_nhdsWithin] with α hα hα_pos
    simp only [Set.mem_Ioi] at hα_pos
    nlinarith [inv_pos.mpr hα_pos, mul_inv_cancel₀ hα_pos.ne']
  obtain ⟨ε₀, hε₀_pos, hIoo⟩ :=
    (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (Filter.eventually_all.mpr hev_j)
  exact ⟨ε₀ / 2, half_pos hε₀_pos, fun α hα ↦
    stronglyDominates_iff.mpr (hIoo ⟨hα.1, hα.2.trans_lt (half_lt_self hε₀_pos)⟩)⟩

/-- `x` is Pareto critical for `F` iff `0 ≤ maxDirDeriv F x d` for every direction `d`. -/
theorem forall_maxDirDeriv_nonneg_iff_isParetoCritical {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    (∀ d, 0 ≤ maxDirDeriv F x d) ↔ IsParetoCritical F x := by
  have hequiv : (∀ d, 0 ≤ maxDirDeriv F x d) ↔
      ¬ ∃ d ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))),
        ∀ j, ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ < 0 :=
    ⟨fun h ⟨d, _, hd⟩ ↦ not_lt_of_ge (h d) (maxDirDeriv_lt_iff.mpr hd), fun h d ↦ by
      by_contra hlt; exact h ⟨d, Set.mem_univ d, maxDirDeriv_lt_iff.mp (not_le.mp hlt)⟩⟩
  have hconv : ∀ j : Fin m, ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))
      (fun d ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ) := fun j ↦
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by
      simp only [inner_add_right, inner_smul_right, smul_eq_mul, le_rfl]⟩
  rw [hequiv, not_exists_lt_iff_exists_nonneg_sum_one_nonneg convex_univ hconv,
    isParetoCritical_iff_gradient]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsum_inner : ∀ d : EuclideanSpace ℝ (Fin n),
      (∑ j, w j * ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ) =
        ⟪∑ j, w j • gradient (fun y ↦ F y j) x, d⟫_ℝ := fun d ↦ by
    rw [sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left _ _ _).symm
  constructor
  · intro hge
    set v := ∑ j, w j • gradient (fun y ↦ F y j) x
    have hv := hge (-v) (Set.mem_univ (-v))
    rw [hsum_inner, inner_neg_right, real_inner_self_eq_norm_sq] at hv
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  · intro hzero d _
    rw [hsum_inner, hzero, inner_zero_left]

/-- Non-criticality characterization: `x` is not Pareto critical for `F` if and only if there
exists a direction `d` with `maxDirDeriv F x d < 0`. -/
theorem not_isParetoCritical_iff_exists_maxDirDeriv_lt_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    ¬ IsParetoCritical F x ↔ ∃ d, maxDirDeriv F x d < 0 := by
  rw [← forall_maxDirDeriv_nonneg_iff_isParetoCritical]; push Not; rfl

end DirectionalDerivatives

/-! ### Criticality, optimality, and convexity -/

section CriticalityAndConvexity

private lemma exists_pos_of_sum_eq_one {m : ℕ} {w : Fin m → ℝ}
    (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) : ∃ j₀, 0 < w j₀ := by
  by_contra hall; push Not at hall
  have hzero : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ ↦ le_antisymm (hall j) (hw_nn j)
  linarith

private lemma sum_mul_inner_eq_zero {n m : ℕ} {w : Fin m → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin n)} (hw : ∑ j, w j • g j = 0)
    (v : EuclideanSpace ℝ (Fin n)) : ∑ j, w j * ⟪g j, v⟫_ℝ = 0 := by
  calc ∑ j, w j * ⟪g j, v⟫_ℝ = ⟪∑ j, w j • g j, v⟫_ℝ := by
        rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm
    _ = 0 := by rw [hw, inner_zero_left]

/-- If every coordinate of `F` is differentiable at `xStar` and convex on `Set.univ`, then Pareto
criticality of `xStar` implies global weak Pareto efficiency of `xStar`. -/
theorem isWeaklyEfficient_univ_of_convex_of_isParetoCritical {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) xStar)
    (hconv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ F y j)) (hcrit : IsParetoCritical F xStar) :
    IsWeaklyEfficient Set.univ F xStar := by
  obtain ⟨w, hw_nn, hw_sum, hw_grad⟩ := isParetoCritical_iff_gradient.mp hcrit
  refine isWeaklyEfficient_of_isMinOn_weightedObj (Set.mem_univ xStar) hw_nn
    (exists_pos_of_sum_eq_one hw_nn hw_sum) fun x _ ↦ ?_
  change weightedObj w F xStar ≤ weightedObj w F x
  rw [weightedObj_apply, weightedObj_apply]
  have hsum_le : ∑ j, w j * (F xStar j + ⟪gradient (fun y ↦ F y j) xStar, x - xStar⟫_ℝ) ≤
      ∑ j, w j * F x j := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    ((hconv j).add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff j).hasGradientAt) x) (hw_nn j)
  have h0 := sum_mul_inner_eq_zero hw_grad (x - xStar)
  simp only [mul_add, Finset.sum_add_distrib] at hsum_le; linarith

/-- If every coordinate of `F` is differentiable at `xStar` and strictly convex on `Set.univ`,
then Pareto criticality of `xStar` implies global Pareto efficiency of `xStar`. -/
theorem isEfficient_univ_of_strictConvex_of_isParetoCritical {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) xStar)
    (hstrict : ∀ j, StrictConvexOn ℝ Set.univ (fun y ↦ F y j)) (hcrit : IsParetoCritical F xStar) :
    IsEfficient Set.univ F xStar := by
  obtain ⟨w, hw_nn, hw_sum, hw_grad⟩ := isParetoCritical_iff_gradient.mp hcrit
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_eq_one hw_nn hw_sum
  refine isEfficient_of_strictMinOn_weightedObj (Set.mem_univ xStar) hw_nn fun x _ hx ↦ ?_
  rw [weightedObj_apply, weightedObj_apply]
  have htan_lt : ∀ j, F xStar j + ⟪gradient (fun y ↦ F y j) xStar, x - xStar⟫_ℝ < F x j :=
    fun j ↦ by
    let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • x
    have hle := (hstrict j).convexOn.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff j).hasGradientAt) mid
    have hmid_sub : mid - xStar = (1 / 2 : ℝ) • (x - xStar) := by
      dsimp only [mid]; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hmid_sub, inner_smul_right] at hle
    have hsc := (hstrict j).2 (Set.mem_univ xStar) (Set.mem_univ x) hx.symm
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at hsc; linarith
  have hsum_lt : ∑ j, w j * (F xStar j + ⟪gradient (fun y ↦ F y j) xStar, x - xStar⟫_ℝ) <
      ∑ j, w j * F x j :=
    Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (htan_lt j).le (hw_nn j))
      ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (htan_lt j₀) hj₀⟩
  have h0 := sum_mul_inner_eq_zero hw_grad (x - xStar)
  simp only [mul_add, Finset.sum_add_distrib] at hsum_lt; linarith

/-- Relationship among local weak Pareto optimality, Pareto criticality, and global (weak) Pareto
optimality under componentwise convexity or strict convexity when `F` is differentiable at
`xStar`. -/
theorem criticality_optimality_convexity {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ j, DifferentiableAt ℝ (fun y ↦ F y j) xStar) :
    (IsLocallyWeaklyEfficient Set.univ F xStar → IsParetoCritical F xStar) ∧
      ((∀ j, ConvexOn ℝ Set.univ (fun y ↦ F y j)) → IsParetoCritical F xStar →
        IsWeaklyEfficient Set.univ F xStar) ∧
      ((∀ j, StrictConvexOn ℝ Set.univ (fun y ↦ F y j)) → IsParetoCritical F xStar →
        IsEfficient Set.univ F xStar) :=
  ⟨fun hloc ↦ hloc.isParetoCritical hdiff,
    isWeaklyEfficient_univ_of_convex_of_isParetoCritical hdiff,
    isEfficient_univ_of_strictConvex_of_isParetoCritical hdiff⟩

end CriticalityAndConvexity

/-! ### Quasi-Newton direction subproblem, epigraph quadratic program, and KKT system -/

section QuasiNewtonSubproblem

private lemma dotProduct_ofLp_self {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    d.ofLp ⬝ᵥ d.ofLp = ‖d‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma inner_eq_ofLp_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma dotProduct_mulVec_convex_comb {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    (a • u + b • v) ⬝ᵥ (A *ᵥ (a • u + b • v)) =
      a * (u ⬝ᵥ (A *ᵥ u)) + b * (v ⬝ᵥ (A *ᵥ v)) - a * b * ((u - v) ⬝ᵥ (A *ᵥ (u - v))) := by
  rw [show b = 1 - a by linarith]
  simp only [mulVec_add, mulVec_smul, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Uniform spectral coercivity of a finite family of positive definite matrices: there exists
`μ > 0` such that `μ * ‖d‖ ^ 2 ≤ d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp)` for all `j` and `d`. -/
theorem exists_pos_forall_mul_norm_sq_le_dotProduct_mulVec {n m : ℕ} [NeZero m]
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (hB : ∀ j, (B j).PosDef) :
    ∃ μ > 0, ∀ j (d : EuclideanSpace ℝ (Fin n)), μ * ‖d‖ ^ 2 ≤ d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun _ d ↦ by rw [Subsingleton.elim d 0]; simp⟩
  · let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, hn⟩ (1 : ℝ))
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by rw [← dotProduct_ofLp_self]; simp [e₀]
      nlinarith [norm_nonneg e₀]
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      ⟨e₀, by simpa using he₀_norm⟩
    have hex_j : ∀ j, ∃ μj > 0, ∀ d : EuclideanSpace ℝ (Fin n),
        μj * ‖d‖ ^ 2 ≤ d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp) := fun j ↦ by
      have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp ⬝ᵥ (B j *ᵥ u.ofLp)) := by
        simp only [dotProduct, mulVec]; fun_prop
      obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hsphere_ne
          hcont.continuousOn
      have huStar_norm : ‖uStar‖ = 1 := by simpa using huStar_mem
      have huStar_ne : uStar.ofLp ≠ 0 := fun h0 ↦ by
        have : uStar = 0 := WithLp.ofLp_injective 2 h0
        simp [this] at huStar_norm
      refine ⟨uStar.ofLp ⬝ᵥ (B j *ᵥ uStar.ofLp),
        by simpa only [star_trivial] using (hB j).dotProduct_mulVec_pos huStar_ne, fun d ↦ ?_⟩
      by_cases hd : d = 0
      · simp [hd]
      · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
        let u : EuclideanSpace ℝ (Fin n) := ‖d‖⁻¹ • d
        have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
            inv_mul_cancel₀ hd_pos.ne']
        have hle : uStar.ofLp ⬝ᵥ (B j *ᵥ uStar.ofLp) ≤ u.ofLp ⬝ᵥ (B j *ᵥ u.ofLp) :=
          huStar_min hu_mem
        have hscale : u.ofLp ⬝ᵥ (B j *ᵥ u.ofLp) = (‖d‖ ^ 2)⁻¹ * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp)) := by
          change (‖d‖⁻¹ • d.ofLp) ⬝ᵥ (B j *ᵥ (‖d‖⁻¹ • d.ofLp)) = _
          rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← inv_pow]
          ring
        rw [hscale] at hle
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖d‖)
        rwa [inv_mul_eq_div, div_mul_cancel₀ _ (pow_ne_zero 2 hd_pos.ne')] at hmul
    choose μj hμj_pos hμj_le using hex_j
    exact ⟨Finset.univ.inf' Finset.univ_nonempty μj,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hμj_pos j,
      fun j d ↦ (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j))
        (sq_nonneg ‖d‖)).trans (hμj_le j d)⟩

/-- Objective function `\max_j (\langle \nabla F_j(x), d \rangle + \frac{1}{2} d^\top B_j d)`
of the multiobjective quasi-Newton search-direction subproblem at `x`. -/
noncomputable def quasiNewtonSubObj {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦
    ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp))

theorem quasiNewtonSubObj_def {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonSubObj F B x d = Finset.univ.sup' Finset.univ_nonempty fun j ↦
      ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp)) := rfl

@[simp, grind =]
theorem quasiNewtonSubObj_apply {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonSubObj F B x d = Finset.univ.sup' Finset.univ_nonempty fun j ↦
      ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp)) := rfl

theorem quasiNewtonSubObj_zero_right {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonSubObj F B x 0 = 0 := by simp [quasiNewtonSubObj_apply]

/-- When every `B j` is positive definite, `quasiNewtonSubObj F B x` is strongly convex on
`Set.univ`. -/
theorem exists_strongConvexOn_quasiNewtonSubObj {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (hB : ∀ j, (B j).PosDef) :
    ∃ μ > 0, StrongConvexOn Set.univ μ (quasiNewtonSubObj F B x) := by
  obtain ⟨μ, hμ_pos, hcoerc⟩ := exists_pos_forall_mul_norm_sq_le_dotProduct_mulVec hB
  refine ⟨μ, hμ_pos, convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  rw [quasiNewtonSubObj_apply, Finset.sup'_le_iff]; intro j _
  have hquad := dotProduct_mulVec_convex_comb (B j) u.ofLp v.ofLp hab
  have hlow : μ * ‖u - v‖ ^ 2 ≤ (u.ofLp - v.ofLp) ⬝ᵥ (B j *ᵥ (u.ofLp - v.ofLp)) :=
    hcoerc j (u - v)
  have hu_le := Finset.le_sup' (f := fun i : Fin m ↦ ⟪gradient (fun y ↦ F y i) x, u⟫_ℝ +
    (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (B i *ᵥ u.ofLp))) (Finset.mem_univ j)
  have hv_le := Finset.le_sup' (f := fun i : Fin m ↦ ⟪gradient (fun y ↦ F y i) x, v⟫_ℝ +
    (1 / 2 : ℝ) * (v.ofLp ⬝ᵥ (B i *ᵥ v.ofLp))) (Finset.mem_univ j)
  rw [← quasiNewtonSubObj_apply] at hu_le hv_le
  change ⟪gradient (fun y ↦ F y j) x, a • u + b • v⟫_ℝ +
      (1 / 2 : ℝ) * ((a • u.ofLp + b • v.ofLp) ⬝ᵥ (B j *ᵥ (a • u.ofLp + b • v.ofLp))) ≤
    a * quasiNewtonSubObj F B x u + b * quasiNewtonSubObj F B x v - a * b * (μ / 2 * ‖u - v‖ ^ 2)
  rw [inner_add_right, inner_smul_right, inner_smul_right, hquad]
  nlinarith [mul_nonneg ha hb]

/-- Existence and uniqueness of the global minimizer of `quasiNewtonSubObj F B x` when every
`B j` is positive definite. -/
theorem existsUnique_isMinOn_quasiNewtonSubObj {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (hB : ∀ j, (B j).PosDef) :
    ∃! d : EuclideanSpace ℝ (Fin n), IsMinOn (quasiNewtonSubObj F B x) Set.univ d := by
  obtain ⟨μ, hμ, hsc⟩ := exists_strongConvexOn_quasiNewtonSubObj F x hB
  exact existsUnique_isMinOn_of_strongConvexOn hμ hsc

/-- Quasi-Newton search direction `d(x)`, defined as the unique global minimizer of
`quasiNewtonSubObj F B x` when every `B j` is positive definite (and `0` otherwise). -/
noncomputable def quasiNewtonDir {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical
  exact if hB : ∀ j, (B j).PosDef then
    Classical.choose (existsUnique_isMinOn_quasiNewtonSubObj F x hB)
  else 0

theorem quasiNewtonDir_of_posDef {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hB : ∀ j, (B j).PosDef) :
    quasiNewtonDir F B x = Classical.choose (existsUnique_isMinOn_quasiNewtonSubObj F x hB) := by
  classical simp [quasiNewtonDir, hB]

theorem quasiNewtonDir_of_not_posDef {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hB : ¬ ∀ j, (B j).PosDef) : quasiNewtonDir F B x = 0 := by
  classical simp [quasiNewtonDir, hB]

/-- Optimal value `\theta(x) = \mathrm{quasiNewtonSubObj}\ F\ B\ x\ (d(x))` of the quasi-Newton
search-direction subproblem at `x`. -/
noncomputable def quasiNewtonVal {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quasiNewtonSubObj F B x (quasiNewtonDir F B x)

theorem quasiNewtonVal_def {n m : ℕ} [NeZero m] (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonVal F B x = quasiNewtonSubObj F B x (quasiNewtonDir F B x) := rfl

/-- `quasiNewtonDir F B x` globally minimizes `quasiNewtonSubObj F B x` when every `B j` is
positive definite. -/
theorem isMinOn_quasiNewtonSubObj {n m : ℕ} [NeZero m] {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ j, (B j).PosDef) :
    IsMinOn (quasiNewtonSubObj F B x) Set.univ (quasiNewtonDir F B x) := by
  rw [quasiNewtonDir_of_posDef F x hB]
  exact (Classical.choose_spec (existsUnique_isMinOn_quasiNewtonSubObj F x hB)).1

/-- Uniqueness of the global minimizer `quasiNewtonDir F B x` when every `B j` is positive
definite. -/
theorem quasiNewtonDir_unique {n m : ℕ} [NeZero m] {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ j, (B j).PosDef) (hmin : IsMinOn (quasiNewtonSubObj F B x) Set.univ d) :
    d = quasiNewtonDir F B x := by
  rw [quasiNewtonDir_of_posDef F x hB]
  exact (Classical.choose_spec (existsUnique_isMinOn_quasiNewtonSubObj F x hB)).2 d hmin

/-- Characterization of global minimizers of `quasiNewtonSubObj F B x` as `quasiNewtonDir F B x`. -/
theorem isMinOn_quasiNewtonSubObj_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hB : ∀ j, (B j).PosDef) :
    IsMinOn (quasiNewtonSubObj F B x) Set.univ d ↔ d = quasiNewtonDir F B x :=
  ⟨quasiNewtonDir_unique hB, fun hd ↦ hd ▸ isMinOn_quasiNewtonSubObj hB⟩

/-- For positive definite `B j`, the optimal subproblem value `quasiNewtonVal F B x` is
nonpositive. -/
theorem quasiNewtonVal_nonpos {n m : ℕ} [NeZero m] {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hB : ∀ j, (B j).PosDef) : quasiNewtonVal F B x ≤ 0 := by
  simpa [quasiNewtonVal_def] using (isMinOn_quasiNewtonSubObj hB) (Set.mem_univ (0 : _))

/-- Epigraph feasible set `{(t, d) | ∀ j, ⟪∇F_j(x), d⟫ + (1 / 2) dᵀ B_j d ≤ t}` of the convex
quadratic optimization reformulation of the quasi-Newton subproblem. -/
def quasiNewtonEpigraph {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (ℝ × EuclideanSpace ℝ (Fin n)) :=
  {p | ∀ j, ⟪gradient (fun y ↦ F y j) x, p.2⟫_ℝ +
    (1 / 2 : ℝ) * (p.2.ofLp ⬝ᵥ (B j *ᵥ p.2.ofLp)) ≤ p.1}

theorem quasiNewtonEpigraph_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonEpigraph F B x = {p | ∀ j, ⟪gradient (fun y ↦ F y j) x, p.2⟫_ℝ +
      (1 / 2 : ℝ) * (p.2.ofLp ⬝ᵥ (B j *ᵥ p.2.ofLp)) ≤ p.1} := rfl

@[simp, grind =]
theorem mem_quasiNewtonEpigraph_iff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {p : ℝ × EuclideanSpace ℝ (Fin n)} : p ∈ quasiNewtonEpigraph F B x ↔
      ∀ j, ⟪gradient (fun y ↦ F y j) x, p.2⟫_ℝ +
        (1 / 2 : ℝ) * (p.2.ofLp ⬝ᵥ (B j *ᵥ p.2.ofLp)) ≤ p.1 := Iff.rfl

theorem mem_quasiNewtonEpigraph_iff_quasiNewtonSubObj_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : ℝ × EuclideanSpace ℝ (Fin n)} :
    p ∈ quasiNewtonEpigraph F B x ↔ quasiNewtonSubObj F B x p.2 ≤ p.1 := by
  simp only [mem_quasiNewtonEpigraph_iff, quasiNewtonSubObj_apply, Finset.sup'_le_iff,
    Finset.mem_univ, forall_const]

/-- Equivalence of the quasi-Newton minimax subproblem with the epigraph convex quadratic program:
`(quasiNewtonVal F B x, quasiNewtonDir F B x)` is the unique feasible minimizer of `(t, d) ↦ t` on
`quasiNewtonEpigraph F B x`. -/
theorem isMinOn_fst_quasiNewtonEpigraph_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {p : ℝ × EuclideanSpace ℝ (Fin n)}
    (hB : ∀ j, (B j).PosDef) :
    (p ∈ quasiNewtonEpigraph F B x ∧ IsMinOn Prod.fst (quasiNewtonEpigraph F B x) p) ↔
      p = (quasiNewtonVal F B x, quasiNewtonDir F B x) := by
  have hopt_mem : (quasiNewtonVal F B x, quasiNewtonDir F B x) ∈ quasiNewtonEpigraph F B x :=
    mem_quasiNewtonEpigraph_iff_quasiNewtonSubObj_le.mpr (le_of_eq (quasiNewtonVal_def F B x).symm)
  constructor
  · rintro ⟨hp_mem, hp_min⟩
    have hp_ge : quasiNewtonSubObj F B x p.2 ≤ p.1 :=
      mem_quasiNewtonEpigraph_iff_quasiNewtonSubObj_le.mp hp_mem
    have hp_le : p.1 ≤ quasiNewtonVal F B x := hp_min hopt_mem
    have hval_le : quasiNewtonVal F B x ≤ quasiNewtonSubObj F B x p.2 :=
      isMinOn_quasiNewtonSubObj hB (Set.mem_univ p.2)
    have ht_eq : p.1 = quasiNewtonVal F B x := le_antisymm hp_le (hval_le.trans hp_ge)
    have hd_min : IsMinOn (quasiNewtonSubObj F B x) Set.univ p.2 := fun d hd ↦
      (hp_ge.trans hp_le).trans (isMinOn_quasiNewtonSubObj hB hd)
    exact Prod.ext ht_eq (quasiNewtonDir_unique hB hd_min)
  · rintro rfl
    exact ⟨hopt_mem, fun q hq ↦ (isMinOn_quasiNewtonSubObj hB (Set.mem_univ q.2)).trans
      (mem_quasiNewtonEpigraph_iff_quasiNewtonSubObj_le.mp hq)⟩

/-- At `B j = 1` for all `j`, `quasiNewtonSubObj` coincides with `steepestDescentSubObj`. -/
theorem quasiNewtonSubObj_one_eq_steepestDescentSubObj {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonSubObj F (fun _ ↦ 1) x d =
      steepestDescentSubObj (fun j ↦ gradient (fun y ↦ F y j) x) d := by
  rw [quasiNewtonSubObj_apply, steepestDescentSubObj_apply,
    Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by rw [one_mulVec, dotProduct_ofLp_self]]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun j _ ↦ add_le_add_left (inner_gradient_le_maxDirDeriv F x d j) _
  · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin m ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ)
    rw [hj₀]
    exact Finset.le_sup' (f := fun j : Fin m ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ +
      (1 / 2 : ℝ) * ‖d‖ ^ 2) (Finset.mem_univ j₀)

/-- At `B j = 1` for all `j`, `quasiNewtonDir` coincides with `steepestDescentDir`. -/
theorem quasiNewtonDir_one_eq_steepestDescentDir {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonDir F (fun _ ↦ 1) x =
      steepestDescentDir (fun j ↦ gradient (fun y ↦ F y j) x) := by
  have h1 : ∀ _ : Fin m, (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := fun _ ↦ Matrix.PosDef.one
  have hmin := isMinOn_quasiNewtonSubObj (F := F) (x := x) h1
  rw [funext (quasiNewtonSubObj_one_eq_steepestDescentSubObj F x)] at hmin
  exact steepestDescentDir_unique hmin

/-- Karush–Kuhn–Tucker multiplier predicate for `lam : Fin m → ℝ` at `x` in the quasi-Newton
direction subproblem: `lam` lies in `stdSimplexSet m`, satisfies first-order stationarity, and
satisfies complementarity with every quadratic constraint. -/
def IsQuasiNewtonKKTMultiplier {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) : Prop :=
  lam ∈ stdSimplexSet m ∧
    (∑ j, lam j • B j) *ᵥ (quasiNewtonDir F B x).ofLp =
      -(∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp) ∧
    ∀ j, lam j * (⟪gradient (fun y ↦ F y j) x, quasiNewtonDir F B x⟫_ℝ +
      (1 / 2 : ℝ) * ((quasiNewtonDir F B x).ofLp ⬝ᵥ (B j *ᵥ (quasiNewtonDir F B x).ofLp)) -
      quasiNewtonVal F B x) = 0

theorem isQuasiNewtonKKTMultiplier_def {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    IsQuasiNewtonKKTMultiplier F B x lam =
      (lam ∈ stdSimplexSet m ∧
        (∑ j, lam j • B j) *ᵥ (quasiNewtonDir F B x).ofLp =
          -(∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp) ∧
        ∀ j, lam j * (⟪gradient (fun y ↦ F y j) x, quasiNewtonDir F B x⟫_ℝ +
          (1 / 2 : ℝ) * ((quasiNewtonDir F B x).ofLp ⬝ᵥ (B j *ᵥ (quasiNewtonDir F B x).ofLp)) -
          quasiNewtonVal F B x) = 0) := rfl

@[simp, grind =]
theorem isQuasiNewtonKKTMultiplier_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} :
    IsQuasiNewtonKKTMultiplier F B x lam ↔
      lam ∈ stdSimplexSet m ∧
        (∑ j, lam j • B j) *ᵥ (quasiNewtonDir F B x).ofLp =
          -(∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp) ∧
        ∀ j, lam j * (⟪gradient (fun y ↦ F y j) x, quasiNewtonDir F B x⟫_ℝ +
          (1 / 2 : ℝ) * ((quasiNewtonDir F B x).ofLp ⬝ᵥ (B j *ᵥ (quasiNewtonDir F B x).ofLp)) -
          quasiNewtonVal F B x) = 0 := Iff.rfl

/-- Any simplex-weighted convex combination `∑ j, lam j • B j` of positive definite matrices is
positive definite. -/
theorem posDef_sum_smul {n m : ℕ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {lam : Fin m → ℝ}
    (hB : ∀ j, (B j).PosDef) (hlam : lam ∈ stdSimplexSet m) :
    (∑ j, lam j • B j).PosDef := by
  obtain ⟨hlam_nn, hlam_sum⟩ := mem_stdSimplexSet_iff.mp hlam
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_eq_one hlam_nn hlam_sum
  have hsym : (∑ j, lam j • B j).IsSymm := by
    rw [IsSymm, transpose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [transpose_smul, (hB j).isHermitian.isSymm.eq]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
  rw [star_trivial, sum_mulVec, dotProduct_sum]
  have hpos_all : ∀ j, 0 ≤ v ⬝ᵥ ((lam j • B j) *ᵥ v) := fun j ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (hlam_nn j)
      (by simpa only [star_trivial] using (hB j).posSemidef.dotProduct_mulVec_nonneg v)
  have hpos_j₀ : 0 < v ⬝ᵥ ((lam j₀ • B j₀) *ᵥ v) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hj₀ (by simpa only [star_trivial] using (hB j₀).dotProduct_mulVec_pos hv)
  exact hpos_j₀.trans_le (Finset.single_le_sum (fun j _ ↦ hpos_all j) (Finset.mem_univ j₀))

/-- Existence of a Karush–Kuhn–Tucker multiplier `lam ∈ stdSimplexSet m` for the quasi-Newton
subproblem whenever every `B j` is positive definite. -/
theorem exists_isQuasiNewtonKKTMultiplier {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (hB : ∀ j, (B j).PosDef) :
    ∃ lam : Fin m → ℝ, IsQuasiNewtonKKTMultiplier F B x lam := by
  let dStar := quasiNewtonDir F B x; let θ := quasiNewtonVal F B x
  let h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ := fun j d ↦
    ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp)) - θ
  have hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j) := fun j ↦ by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [h]; simp only [smul_eq_mul]
    have hquad := dotProduct_mulVec_convex_comb (B j) u.ofLp v.ofLp hab
    have hpsd : 0 ≤ (u.ofLp - v.ofLp) ⬝ᵥ (B j *ᵥ (u.ofLp - v.ofLp)) := by
      simpa only [star_trivial] using (hB j).posSemidef.dotProduct_mulVec_nonneg (u.ofLp - v.ofLp)
    have hθ : (a + b) * θ = θ := by rw [hab, one_mul]
    change ⟪gradient (fun y ↦ F y j) x, a • u + b • v⟫_ℝ +
        (1 / 2 : ℝ) * ((a • u.ofLp + b • v.ofLp) ⬝ᵥ (B j *ᵥ (a • u.ofLp + b • v.ofLp))) - θ ≤ _
    rw [inner_add_right, inner_smul_right, inner_smul_right, hquad]; nlinarith [mul_nonneg ha hb]
  have hinfeas : ¬ ∃ d ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin n))), ∀ j, h j d < 0 := by
    rintro ⟨d, -, hd⟩
    exact not_lt_of_ge (isMinOn_quasiNewtonSubObj hB (Set.mem_univ d))
      ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ sub_neg.mp (hd j))
  obtain ⟨lam, hlam_nn, hlam_sum, hlam_ge⟩ :=
    exists_nonneg_sum_one_forall_nonneg_of_forall_not_lt convex_univ hh_conv hinfeas
  have hd_nonpos : ∀ j, h j dStar ≤ 0 := fun j ↦ sub_nonpos.mpr
    (Finset.le_sup' (f := fun i ↦ ⟪gradient (fun y ↦ F y i) x, dStar⟫_ℝ +
      (1 / 2 : ℝ) * (dStar.ofLp ⬝ᵥ (B i *ᵥ dStar.ofLp))) (Finset.mem_univ j))
  have hcomp : ∀ j, lam j * h j dStar = 0 := by
    have h0 := hlam_ge dStar (Set.mem_univ dStar)
    have hneg_sum : ∑ j, -(lam j * h j dStar) = 0 := le_antisymm
      (by rw [Finset.sum_neg_distrib]; linarith)
      (Finset.sum_nonneg fun j _ ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (hd_nonpos j)))
    intro j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hlam_nn i) (hd_nonpos i))).mp hneg_sum j
        (Finset.mem_univ j)
    linarith
  refine ⟨lam, mem_stdSimplexSet_iff.mpr ⟨hlam_nn, hlam_sum⟩, ?_, hcomp⟩
  let u : Fin n → ℝ :=
    (∑ j, lam j • B j) *ᵥ dStar.ofLp + ∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp
  suffices hu : u = 0 by exact eq_neg_of_add_eq_zero_left hu
  have hquad_ge : ∀ t : ℝ,
      0 ≤ -t * (u ⬝ᵥ u) + (1 / 2 : ℝ) * t ^ 2 * (u ⬝ᵥ ((∑ j, lam j • B j) *ᵥ u)) := fun t ↦ by
    let dt : EuclideanSpace ℝ (Fin n) := dStar + (-t) • WithLp.toLp 2 u
    have hge_t := hlam_ge dt (Set.mem_univ dt)
    have hsum_dStar : ∑ j, lam j * h j dStar = 0 := Finset.sum_eq_zero fun j _ ↦ hcomp j
    have hdiff_j : ∀ j, h j dt - h j dStar =
        (-t) * (((gradient (fun y ↦ F y j) x).ofLp + B j *ᵥ dStar.ofLp) ⬝ᵥ u) +
          (1 / 2 : ℝ) * t ^ 2 * (u ⬝ᵥ (B j *ᵥ u)) := fun j ↦ by
      have hsym1 : dStar.ofLp ⬝ᵥ (B j *ᵥ u) = u ⬝ᵥ (B j *ᵥ dStar.ofLp) := by
        rw [dotProduct_comm, ← (hB j).isHermitian.isSymm.dotProduct_mulVec_comm, dotProduct_comm]
      have hsym2 : (B j *ᵥ dStar.ofLp) ⬝ᵥ u = u ⬝ᵥ (B j *ᵥ dStar.ofLp) := dotProduct_comm _ _
      dsimp only [h, dt]
      rw [inner_add_right, inner_smul_right, inner_eq_ofLp_dotProduct _ (WithLp.toLp 2 u)]
      change (⟪gradient (fun y ↦ F y j) x, dStar⟫_ℝ +
          (-t) * ((gradient (fun y ↦ F y j) x).ofLp ⬝ᵥ u)) +
        (1 / 2 : ℝ) * ((dStar.ofLp + (-t) • u) ⬝ᵥ (B j *ᵥ (dStar.ofLp + (-t) • u))) - θ -
        (⟪gradient (fun y ↦ F y j) x, dStar⟫_ℝ +
          (1 / 2 : ℝ) * (dStar.ofLp ⬝ᵥ (B j *ᵥ dStar.ofLp)) - θ) = _
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hsym1, hsym2]; ring
    have hlin : (∑ j, lam j *
        (((gradient (fun y ↦ F y j) x).ofLp + B j *ᵥ dStar.ofLp) ⬝ᵥ u)) = u ⬝ᵥ u := by
      change _ = ((∑ j, lam j • B j) *ᵥ dStar.ofLp +
        ∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp) ⬝ᵥ u
      rw [sum_mulVec, add_dotProduct, sum_dotProduct, sum_dotProduct, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_mulVec, smul_dotProduct, smul_dotProduct, add_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
    have hq : (∑ j, lam j * (u ⬝ᵥ (B j *ᵥ u))) = u ⬝ᵥ ((∑ j, lam j • B j) *ᵥ u) := by
      rw [sum_mulVec, dotProduct_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hexpand : ∑ j, lam j * h j dt =
        -t * (u ⬝ᵥ u) + (1 / 2 : ℝ) * t ^ 2 * (u ⬝ᵥ ((∑ j, lam j • B j) *ᵥ u)) := by
      rw [show ∑ j, lam j * h j dt = ∑ j, lam j * (h j dt - h j dStar) by
        simp only [mul_sub, Finset.sum_sub_distrib, hsum_dStar, sub_zero]]
      rw [← hlin, ← hq]; simp only [hdiff_j, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [hexpand] at hge_t
  by_contra hu_ne
  have ha_pos : 0 < u ⬝ᵥ u := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := u)).mpr hu_ne
  let b : ℝ := (1 / 2 : ℝ) * (u ⬝ᵥ ((∑ j, lam j • B j) *ᵥ u))
  rcases le_or_gt b 0 with hb | hb
  · have h1 := hquad_ge 1; dsimp only [b] at hb; linarith
  · have h2 := hquad_ge ((u ⬝ᵥ u) / (2 * b))
    have hcalc : -((u ⬝ᵥ u) / (2 * b)) * (u ⬝ᵥ u) +
        (1 / 2 : ℝ) * ((u ⬝ᵥ u) / (2 * b)) ^ 2 * (u ⬝ᵥ ((∑ j, lam j • B j) *ᵥ u)) =
        -(u ⬝ᵥ u) ^ 2 / (4 * b) := by
      have hb_eq : (1 / 2 : ℝ) * (u ⬝ᵥ ((∑ j, lam j • B j) *ᵥ u)) = b := rfl
      have hrew : (1 / 2 : ℝ) * ((u ⬝ᵥ u) / (2 * b)) ^ 2 * (u ⬝ᵥ ((∑ j, lam j • B j) *ᵥ u)) =
          ((u ⬝ᵥ u) / (2 * b)) ^ 2 * b := by rw [← hb_eq]; ring
      rw [hrew]; field_simp [hb.ne']; ring
    rw [hcalc] at h2
    have hneg : -(u ⬝ᵥ u) ^ 2 / (4 * b) < 0 := by
      rw [neg_div]; exact neg_neg_of_pos (div_pos (sq_pos_of_pos ha_pos) (by positivity))
    linarith

private lemma dotProduct_sum_smul_kkt {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    (hstat : (∑ j, lam j • B j) *ᵥ (quasiNewtonDir F B x).ofLp =
      -(∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp)) :
    (quasiNewtonDir F B x).ofLp ⬝ᵥ ((∑ j, lam j • B j) *ᵥ (quasiNewtonDir F B x).ofLp) =
      -(∑ j, lam j * ⟪gradient (fun y ↦ F y j) x, quasiNewtonDir F B x⟫_ℝ) := by
  rw [hstat, dotProduct_neg, dotProduct_sum]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [dotProduct_smul, smul_eq_mul, inner_eq_ofLp_dotProduct, dotProduct_comm]

/-- Explicit primal-dual formula for the quasi-Newton search direction `d(x)`:
`(quasiNewtonDir F B x).ofLp = -((∑ j, lam j • B j)⁻¹ *ᵥ ∑ j, lam j • ∇F_j(x))`. -/
theorem quasiNewtonDir_ofLp_eq_neg_inv_mulVec {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    (hB : ∀ j, (B j).PosDef) (hKKT : IsQuasiNewtonKKTMultiplier F B x lam) :
    (quasiNewtonDir F B x).ofLp =
      -((∑ j, lam j • B j)⁻¹ *ᵥ (∑ j, lam j • (gradient (fun y ↦ F y j) x).ofLp)) := by
  have hM : (∑ j, lam j • B j).PosDef := posDef_sum_smul hB hKKT.1
  have hdet : IsUnit (∑ j, lam j • B j).det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hstat := congrArg ((∑ j, lam j • B j)⁻¹ *ᵥ ·) hKKT.2.1
  rwa [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_neg] at hstat

/-- Explicit primal-dual quadratic formula for the optimal quasi-Newton value `\theta(x)`:
`quasiNewtonVal F B x = -(1 / 2) * (d(x)ᵀ (∑ j, lam j • B j) d(x))`. -/
theorem quasiNewtonVal_eq_neg_half_quad {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    (hKKT : IsQuasiNewtonKKTMultiplier F B x lam) :
    quasiNewtonVal F B x = -(1 / 2 : ℝ) *
      ((quasiNewtonDir F B x).ofLp ⬝ᵥ ((∑ j, lam j • B j) *ᵥ (quasiNewtonDir F B x).ofLp)) := by
  obtain ⟨hlam, hstat, hcomp⟩ := isQuasiNewtonKKTMultiplier_iff.mp hKKT
  obtain ⟨-, hlam_sum⟩ := mem_stdSimplexSet_iff.mp hlam
  set d := quasiNewtonDir F B x
  have hsum0 : ∑ j, lam j * (⟪gradient (fun y ↦ F y j) x, d⟫_ℝ +
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp)) - quasiNewtonVal F B x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ hcomp j
  have hquad := dotProduct_sum_smul_kkt hstat
  have hB_quad : ∑ j, lam j * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp)) =
      d.ofLp ⬝ᵥ ((∑ j, lam j • B j) *ᵥ d.ofLp) := by
    rw [sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hexp : ∑ j, lam j * (⟪gradient (fun y ↦ F y j) x, d⟫_ℝ +
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp)) - quasiNewtonVal F B x) =
      (∑ j, lam j * ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ) +
        (1 / 2 : ℝ) * (∑ j, lam j * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp))) -
        (∑ j, lam j) * quasiNewtonVal F B x := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.mul_sum]
    congr 1; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hB_quad, hlam_sum, one_mul] at hsum0
  linarith

/-- Upper bound `quasiNewtonVal F B x ≤ (1 / 2) * maxDirDeriv F x (quasiNewtonDir F B x)` whenever
every `B j` is positive definite. -/
theorem quasiNewtonVal_le_half_maxDirDeriv {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ j, (B j).PosDef) :
    quasiNewtonVal F B x ≤ (1 / 2 : ℝ) * maxDirDeriv F x (quasiNewtonDir F B x) := by
  obtain ⟨lam, hKKT⟩ := exists_isQuasiNewtonKKTMultiplier F x hB
  have hval := quasiNewtonVal_eq_neg_half_quad hKKT
  obtain ⟨hlam, hstat, -⟩ := isQuasiNewtonKKTMultiplier_iff.mp hKKT
  obtain ⟨hlam_nn, hlam_sum⟩ := mem_stdSimplexSet_iff.mp hlam
  set d := quasiNewtonDir F B x
  have hle_max : ∑ j, lam j * ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ ≤ maxDirDeriv F x d := by
    calc ∑ j, lam j * ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ
        ≤ ∑ j, lam j * maxDirDeriv F x d := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (inner_gradient_le_maxDirDeriv F x d j) (hlam_nn j)
      _ = (∑ j, lam j) * maxDirDeriv F x d := (Finset.sum_mul ..).symm
      _ = maxDirDeriv F x d := by rw [hlam_sum, one_mul]
  rw [dotProduct_sum_smul_kkt hstat] at hval; linarith

end QuasiNewtonSubproblem

/-! ### Pareto characterization of quasi-Newton and steepest-descent directions -/

section ParetoAndSteepestDescent

/-- When every `B j` is positive definite, `quasiNewtonDir F B x = 0` if and only if `x` is Pareto
critical for `F`. -/
theorem quasiNewtonDir_eq_zero_iff_isParetoCritical {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ j, (B j).PosDef) :
    quasiNewtonDir F B x = 0 ↔ IsParetoCritical F x := by
  constructor
  · intro hd0
    obtain ⟨lam, hKKT⟩ := exists_isQuasiNewtonKKTMultiplier F x hB
    obtain ⟨hlam, hstat, -⟩ := isQuasiNewtonKKTMultiplier_iff.mp hKKT
    obtain ⟨hlam_nn, hlam_sum⟩ := mem_stdSimplexSet_iff.mp hlam
    rw [hd0, WithLp.ofLp_zero, mulVec_zero, eq_comm, neg_eq_zero] at hstat
    exact isParetoCritical_iff_gradient.mpr
      ⟨lam, hlam_nn, hlam_sum, WithLp.ofLp_injective 2 (by simpa using hstat)⟩
  · intro hcrit; symm
    refine quasiNewtonDir_unique hB (isMinOn_iff.mpr fun d _ ↦ ?_)
    rw [quasiNewtonSubObj_zero_right]
    have hD_nn := forall_maxDirDeriv_nonneg_iff_isParetoCritical.mpr hcrit d
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin m ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ)
    have hpsd : 0 ≤ d.ofLp ⬝ᵥ (B j₀ *ᵥ d.ofLp) := by
      simpa only [star_trivial] using (hB j₀).posSemidef.dotProduct_mulVec_nonneg d.ofLp
    have hle := Finset.le_sup' (f := fun j : Fin m ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ +
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp))) (Finset.mem_univ j₀)
    rw [← maxDirDeriv_apply] at hj₀; rw [← quasiNewtonSubObj_apply] at hle; linarith

/-- When every `B j` is positive definite, `quasiNewtonVal F B x = 0` if and only if `x` is Pareto
critical for `F`. -/
theorem quasiNewtonVal_eq_zero_iff_isParetoCritical {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ j, (B j).PosDef) :
    quasiNewtonVal F B x = 0 ↔ IsParetoCritical F x := by
  rw [← quasiNewtonDir_eq_zero_iff_isParetoCritical hB]
  exact ⟨fun hval0 ↦ (quasiNewtonDir_unique hB (isMinOn_iff.mpr fun d hd ↦ by
    rw [quasiNewtonSubObj_zero_right, ← hval0]; exact isMinOn_quasiNewtonSubObj hB hd)).symm,
    fun hd0 ↦ by rw [quasiNewtonVal_def, hd0, quasiNewtonSubObj_zero_right]⟩

/-- When every `B j` is positive definite, `x` is Pareto critical for `F` if and only if both
`quasiNewtonDir F B x = 0` and `quasiNewtonVal F B x = 0`. -/
theorem isParetoCritical_iff_quasiNewtonDir_eq_zero_and_val_eq_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ j, (B j).PosDef) :
    IsParetoCritical F x ↔ quasiNewtonDir F B x = 0 ∧ quasiNewtonVal F B x = 0 :=
  ⟨fun h ↦ ⟨(quasiNewtonDir_eq_zero_iff_isParetoCritical hB).mpr h,
      (quasiNewtonVal_eq_zero_iff_isParetoCritical hB).mpr h⟩,
    fun h ↦ (quasiNewtonDir_eq_zero_iff_isParetoCritical hB).mp h.1⟩

/-- At any non-Pareto-critical point `x` with positive definite `B j`, `quasiNewtonDir F B x ≠ 0`
and `maxDirDeriv F x (quasiNewtonDir F B x) < quasiNewtonVal F B x < 0`. -/
theorem not_isParetoCritical_quasiNewton_bounds {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ j, (B j).PosDef) (hnot : ¬ IsParetoCritical F x) :
    quasiNewtonDir F B x ≠ 0 ∧ maxDirDeriv F x (quasiNewtonDir F B x) < quasiNewtonVal F B x ∧
      quasiNewtonVal F B x < 0 := by
  have hd_ne : quasiNewtonDir F B x ≠ 0 :=
    mt (quasiNewtonDir_eq_zero_iff_isParetoCritical hB).mp hnot
  have hval_neg : quasiNewtonVal F B x < 0 := lt_of_le_of_ne (quasiNewtonVal_nonpos hB)
    (mt (quasiNewtonVal_eq_zero_iff_isParetoCritical hB).mp hnot)
  refine ⟨hd_ne, ?_, hval_neg⟩
  set d := quasiNewtonDir F B x
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j : Fin m ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ)
  have hd_ofLp : d.ofLp ≠ 0 := fun h0 ↦ hd_ne (WithLp.ofLp_injective 2 h0)
  have hpos : 0 < d.ofLp ⬝ᵥ (B j₀ *ᵥ d.ofLp) := by
    simpa only [star_trivial] using (hB j₀).dotProduct_mulVec_pos hd_ofLp
  have hle : ⟪gradient (fun y ↦ F y j₀) x, d⟫_ℝ + (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j₀ *ᵥ d.ofLp)) ≤
      quasiNewtonVal F B x := by
    rw [quasiNewtonVal_def, quasiNewtonSubObj_apply]
    exact Finset.le_sup' (f := fun j : Fin m ↦ ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ +
      (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (B j *ᵥ d.ofLp))) (Finset.mem_univ j₀)
  rw [← maxDirDeriv_apply] at hj₀
  linarith

/-- Combined Pareto criticality and strict-descent characterization for `quasiNewtonDir` and
`quasiNewtonVal` when every `B j` is positive definite. -/
theorem quasiNewton_pareto_characterization {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hB : ∀ j, (B j).PosDef) :
    (IsParetoCritical F x ↔ quasiNewtonDir F B x = 0 ∧ quasiNewtonVal F B x = 0) ∧
      (¬ IsParetoCritical F x →
        quasiNewtonDir F B x ≠ 0 ∧
        maxDirDeriv F x (quasiNewtonDir F B x) < quasiNewtonVal F B x ∧
        quasiNewtonVal F B x < 0) :=
  ⟨isParetoCritical_iff_quasiNewtonDir_eq_zero_and_val_eq_zero hB,
    not_isParetoCritical_quasiNewton_bounds hB⟩

/-- Multiobjective steepest-descent direction `d_{SD}(x)` of `F` at `x`, specializing
`Multiobjective.steepestDescentDir` to the coordinate gradients of `F`. -/
noncomputable def steepestDescentDirAt {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  steepestDescentDir (fun j ↦ gradient (fun y ↦ F y j) x)

theorem steepestDescentDirAt_def {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    steepestDescentDirAt F x = steepestDescentDir (fun j ↦ gradient (fun y ↦ F y j) x) := rfl

/-- At `B j = 1` for all `j`, `quasiNewtonDir F (fun _ ↦ 1) x` equals `steepestDescentDirAt F x`. -/
theorem quasiNewtonDir_one_eq_steepestDescentDirAt {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quasiNewtonDir F (fun _ ↦ 1) x = steepestDescentDirAt F x :=
  quasiNewtonDir_one_eq_steepestDescentDir F x

/-- Svaiter's quadratic stability bound for `Multiobjective.steepestDescentDir`:
`‖steepestDescentDir g - steepestDescentDir h‖ ^ 2 ≤
  (‖steepestDescentDir g‖ + ‖steepestDescentDir h‖) * ‖g - h‖`. -/
theorem norm_steepestDescentDir_sub_sq_le {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι] (g h : ι → E) :
    ‖steepestDescentDir g - steepestDescentDir h‖ ^ 2 ≤
      (‖steepestDescentDir g‖ + ‖steepestDescentDir h‖) * ‖g - h‖ := by
  have hone_side : ∀ a b : ι → E,
      ‖steepestDescentDir b‖ ^ 2 - ⟪steepestDescentDir a, steepestDescentDir b⟫_ℝ ≤
        ‖steepestDescentDir b‖ * ‖a - b‖ := fun a b ↦ by
    obtain ⟨α, hα_nn, hα_sum, hsum_a, -⟩ := exists_simplex_steepestDescentDir a
    have hmem_b : ∑ i, α i • b i ∈ convexHull ℝ (Set.range b) :=
      mem_convexHull_range_iff_simplex.mpr ⟨α, hα_nn, hα_sum, rfl⟩
    have hvar := inner_le_neg_norm_sq_of_mem_convexHull b hmem_b
    have hsplit : ∑ i, α i • b i = -steepestDescentDir a - ∑ i, α i • (a i - b i) := by
      rw [hsum_a, neg_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← smul_sub, sub_sub_cancel]
    rw [hsplit, inner_sub_left, inner_neg_left] at hvar
    have hnorm_diff : ‖∑ i, α i • (a i - b i)‖ ≤ ‖a - b‖ := by
      calc ‖∑ i, α i • (a i - b i)‖ ≤ ∑ i, ‖α i • (a i - b i)‖ := norm_sum_le _ _
        _ = ∑ i, α i * ‖a i - b i‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hα_nn i)]
        _ ≤ ∑ i, α i * ‖a - b‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (norm_le_pi_norm (a - b) i) (hα_nn i)
        _ = (∑ i, α i) * ‖a - b‖ := (Finset.sum_mul ..).symm
        _ = ‖a - b‖ := by rw [hα_sum, one_mul]
    have hcs : ⟪∑ i, α i • (a i - b i), steepestDescentDir b⟫_ℝ ≤
        ‖steepestDescentDir b‖ * ‖a - b‖ := by
      calc ⟪∑ i, α i • (a i - b i), steepestDescentDir b⟫_ℝ
          ≤ ‖∑ i, α i • (a i - b i)‖ * ‖steepestDescentDir b‖ := real_inner_le_norm _ _
        _ ≤ ‖a - b‖ * ‖steepestDescentDir b‖ :=
          mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _)
        _ = ‖steepestDescentDir b‖ * ‖a - b‖ := mul_comm _ _
    linarith
  have h1 := hone_side g h
  have h2 := hone_side h g
  rw [norm_sub_rev h g, real_inner_comm (steepestDescentDir g) (steepestDescentDir h)] at h2
  rw [norm_sub_sq_real]
  linarith

/-- Continuity of `Multiobjective.steepestDescentDir` as a function of the gradient family. -/
theorem continuous_steepestDescentDir {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] [Nonempty ι] :
    Continuous (steepestDescentDir : (ι → E) → E) := by
  rw [continuous_iff_continuousAt]; intro g; rw [Metric.continuousAt_iff]; intro ε hε
  let M : ℝ := 2 * ‖steepestDescentDir g‖ + 2
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε ^ 2 / M), lt_min zero_lt_one (div_pos (sq_pos_of_pos hε) hM_pos),
    fun {h} hh ↦ ?_⟩
  rw [dist_eq_norm] at hh ⊢
  have hlt1 : ‖h - g‖ < 1 := hh.trans_le (min_le_left _ _)
  have hlt2 : ‖h - g‖ < ε ^ 2 / M := hh.trans_le (min_le_right _ _)
  have hnorm_h : ‖steepestDescentDir h‖ ≤ ‖steepestDescentDir g‖ + ‖h - g‖ := by
    have hlip := lipschitzWith_norm_steepestDescentDir.dist_le_mul h g
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hlip
    linarith [(abs_le.mp hlip).2]
  have hsq := norm_steepestDescentDir_sub_sq_le h g
  have hsum_lt : ‖steepestDescentDir h‖ + ‖steepestDescentDir g‖ < M := by dsimp [M]; linarith
  have hM_lt : M * ‖h - g‖ < ε ^ 2 := by
    have := mul_lt_mul_of_pos_left hlt2 hM_pos
    rwa [mul_div_cancel₀ _ hM_pos.ne'] at this
  have hsq_lt : ‖steepestDescentDir h - steepestDescentDir g‖ ^ 2 < ε ^ 2 :=
    hsq.trans_lt ((mul_le_mul_of_nonneg_right hsum_lt.le (norm_nonneg _)).trans_lt hM_lt)
  nlinarith [norm_nonneg (steepestDescentDir h - steepestDescentDir g)]

/-- `x` is Pareto critical for `F` if and only if `steepestDescentDirAt F x = 0`. -/
theorem isParetoCritical_iff_steepestDescentDirAt_eq_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    IsParetoCritical F x ↔ steepestDescentDirAt F x = 0 := by
  rw [isParetoCritical_iff_mem_convexHull_gradient, steepestDescentDirAt_def,
    steepestDescentDir_eq_zero_iff]

/-- Exact directional derivative along `steepestDescentDirAt F x`:
`maxDirDeriv F x (steepestDescentDirAt F x) = -‖steepestDescentDirAt F x‖ ^ 2`. -/
theorem maxDirDeriv_steepestDescentDirAt {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    maxDirDeriv F x (steepestDescentDirAt F x) = -‖steepestDescentDirAt F x‖ ^ 2 :=
  sup'_inner_steepestDescentDir (fun j ↦ gradient (fun y ↦ F y j) x)

/-- At any non-Pareto-critical point `x`, `steepestDescentDirAt F x ≠ 0` and
`maxDirDeriv F x (steepestDescentDirAt F x) < -(1 / 2) * ‖steepestDescentDirAt F x‖ ^ 2 < 0`. -/
theorem not_isParetoCritical_steepestDescentDirAt_bounds {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ IsParetoCritical F x) :
    steepestDescentDirAt F x ≠ 0 ∧
      maxDirDeriv F x (steepestDescentDirAt F x) < -(1 / 2 : ℝ) * ‖steepestDescentDirAt F x‖ ^ 2 ∧
      -(1 / 2 : ℝ) * ‖steepestDescentDirAt F x‖ ^ 2 < 0 := by
  have hd_ne : steepestDescentDirAt F x ≠ 0 :=
    mt isParetoCritical_iff_steepestDescentDirAt_eq_zero.mpr hnot
  have hpos : 0 < ‖steepestDescentDirAt F x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  rw [maxDirDeriv_steepestDescentDirAt]
  exact ⟨hd_ne, by linarith, by linarith⟩

/-- If `F` is continuously differentiable (`ContDiff ℝ 1 F`), then `steepestDescentDirAt F` is
continuous. -/
theorem continuous_steepestDescentDirAt {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hF : ContDiff ℝ 1 F) :
    Continuous (steepestDescentDirAt F) := by
  have hcont_grad : ∀ j : Fin m, Continuous (gradient (fun y ↦ F y j)) := fun j ↦ by
    have hFj : ContDiff ℝ 1 (fun y ↦ F y j) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff).comp hF
    have hfd : Continuous (fderiv ℝ (fun y ↦ F y j)) := hFj.continuous_fderiv one_ne_zero
    have heq : gradient (fun y ↦ F y j) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
          fderiv ℝ (fun y ↦ F y j) := by ext y; simp [← toDual_gradient]
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfd
  exact continuous_steepestDescentDir.comp (continuous_pi hcont_grad)

/-- Simplex representation and minimum-norm optimality of `-steepestDescentDirAt F x` in the
convex hull of coordinate gradients at `x`. -/
theorem exists_stdSimplexSet_steepestDescentDirAt {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    -steepestDescentDirAt F x ∈ convexHull ℝ (Set.range fun j ↦ gradient (fun y ↦ F y j) x) ∧
      (∃ lam ∈ stdSimplexSet m,
        steepestDescentDirAt F x = -(∑ j, lam j • gradient (fun y ↦ F y j) x)) ∧
      ∀ u ∈ convexHull ℝ (Set.range fun j ↦ gradient (fun y ↦ F y j) x),
        ‖steepestDescentDirAt F x‖ ≤ ‖u‖ := by
  rw [steepestDescentDirAt_def]
  obtain ⟨lam, hlam_nn, hlam_sum, hdir, hmin⟩ :=
    exists_simplex_steepestDescentDir (fun j ↦ gradient (fun y ↦ F y j) x)
  exact ⟨neg_steepestDescentDir_mem_convexHull _,
    ⟨lam, mem_stdSimplexSet_iff.mpr ⟨hlam_nn, hlam_sum⟩, hdir⟩, hmin⟩

/-- For every simplex weight vector `μ ∈ stdSimplexSet m`,
`‖steepestDescentDirAt F x‖ ≤ ‖∑ i, μ i • gradient (fun y ↦ F y i) x‖`. -/
theorem norm_steepestDescentDirAt_le_norm_sum_smul {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    {μ : Fin m → ℝ} (hμ : μ ∈ stdSimplexSet m) :
    ‖steepestDescentDirAt F x‖ ≤ ‖∑ i, μ i • gradient (fun y ↦ F y i) x‖ := by
  obtain ⟨hμ_nn, hμ_sum⟩ := mem_stdSimplexSet_iff.mp hμ
  exact norm_steepestDescentDir_le (fun i ↦ gradient (fun y ↦ F y i) x)
    (mem_convexHull_range_iff_simplex.mpr ⟨μ, hμ_nn, hμ_sum, rfl⟩)

/-- If every coordinate gradient of `F` is `L`-Lipschitz on `U`, then
`x ↦ ‖steepestDescentDirAt F x‖` is `L`-Lipschitz on `U`. -/
theorem abs_norm_steepestDescentDirAt_sub_le {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hLip : ∀ x ∈ U, ∀ y ∈ U, ∀ j,
      ‖gradient (fun z ↦ F z j) x - gradient (fun z ↦ F z j) y‖ ≤ L * ‖x - y‖)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    |‖steepestDescentDirAt F x‖ - ‖steepestDescentDirAt F y‖| ≤ L * ‖x - y‖ := by
  have h1 := lipschitzWith_norm_steepestDescentDir.dist_le_mul
    (fun j ↦ gradient (fun z ↦ F z j) x) (fun j ↦ gradient (fun z ↦ F z j) y)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at h1
  have hC_nn : 0 ≤ L * ‖x - y‖ := (norm_nonneg _).trans (hLip x hx y hy ⟨0, NeZero.pos m⟩)
  have h2 : ‖(fun j ↦ gradient (fun z ↦ F z j) x) - (fun j ↦ gradient (fun z ↦ F z j) y)‖ ≤
      L * ‖x - y‖ :=
    (pi_norm_le_iff_of_nonneg hC_nn).mpr fun j ↦ hLip x hx y hy j
  exact h1.trans h2

/-- Combined summary of the five properties of `steepestDescentDirAt F`: Pareto-criticality
equivalence, strict-descent bounds, continuity under `ContDiff ℝ 1 F`, minimal-norm convex-hull
characterization, and Lipschitz continuity of `x ↦ ‖steepestDescentDirAt F x‖`. -/
theorem steepestDescentDirAt_properties {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hF : ContDiff ℝ 1 F) :
    (∀ x, IsParetoCritical F x ↔ steepestDescentDirAt F x = 0) ∧
      (∀ x, ¬ IsParetoCritical F x →
        steepestDescentDirAt F x ≠ 0 ∧
        maxDirDeriv F x (steepestDescentDirAt F x) <
          -(1 / 2 : ℝ) * ‖steepestDescentDirAt F x‖ ^ 2 ∧
        -(1 / 2 : ℝ) * ‖steepestDescentDirAt F x‖ ^ 2 < 0) ∧
      Continuous (steepestDescentDirAt F) ∧
      (∀ x, -steepestDescentDirAt F x ∈
          convexHull ℝ (Set.range fun j ↦ gradient (fun y ↦ F y j) x) ∧
        ∀ u ∈ convexHull ℝ (Set.range fun j ↦ gradient (fun y ↦ F y j) x),
          ‖steepestDescentDirAt F x‖ ≤ ‖u‖) ∧
      (∀ (U : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ),
        (∀ x ∈ U, ∀ y ∈ U, ∀ j,
          ‖gradient (fun z ↦ F z j) x - gradient (fun z ↦ F z j) y‖ ≤ L * ‖x - y‖) →
        ∀ x ∈ U, ∀ y ∈ U,
          |‖steepestDescentDirAt F x‖ - ‖steepestDescentDirAt F y‖| ≤ L * ‖x - y‖) :=
  ⟨fun _ ↦ isParetoCritical_iff_steepestDescentDirAt_eq_zero,
    fun _ ↦ not_isParetoCritical_steepestDescentDirAt_bounds,
    continuous_steepestDescentDirAt hF,
    fun x ↦ ⟨(exists_stdSimplexSet_steepestDescentDirAt F x).1,
      (exists_stdSimplexSet_steepestDescentDirAt F x).2.2⟩,
    fun _ _ hLip _ hx _ hy ↦ abs_norm_steepestDescentDirAt_sub_le hLip hx hy⟩

end ParetoAndSteepestDescent

/-! ### Modified BFGS algorithm definitions and per-step invariants -/

section MBFGSAlgorithm

/-- Initial sublevel set `\mathcal{L} = \{x \in \mathbb{R}^n \mid F(x) \le F(x^0)\}` of `F`. -/
def levelSet {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | F x ≤ F x₀}

theorem levelSet_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : levelSet F x₀ = {x | F x ≤ F x₀} := rfl

@[simp, grind =]
theorem mem_levelSet_iff {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} : x ∈ levelSet F x₀ ↔ F x ≤ F x₀ := Iff.rfl

/-- Multiobjective standard Wolfe line-search conditions at `x` along `d` with step `α > 0`,
Armijo parameter `ρ`, and curvature parameter `σ`. -/
def IsMultiobjectiveWolfeStep {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (ρ σ : ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  0 < α ∧ (∀ j, F (x + α • d) j ≤ F x j + ρ * α * maxDirDeriv F x d) ∧
    σ * maxDirDeriv F x d ≤ maxDirDeriv F (x + α • d) d

theorem isMultiobjectiveWolfeStep_def {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (ρ σ : ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    IsMultiobjectiveWolfeStep F ρ σ x d α =
      (0 < α ∧ (∀ j, F (x + α • d) j ≤ F x j + ρ * α * maxDirDeriv F x d) ∧
        σ * maxDirDeriv F x d ≤ maxDirDeriv F (x + α • d) d) := rfl

@[simp, grind =]
theorem isMultiobjectiveWolfeStep_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ : ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ} :
    IsMultiobjectiveWolfeStep F ρ σ x d α ↔
      0 < α ∧ (∀ j, F (x + α • d) j ≤ F x j + ρ * α * maxDirDeriv F x d) ∧
        σ * maxDirDeriv F x d ≤ maxDirDeriv F (x + α • d) d := Iff.rfl

/-- Normalized directional secant quotient
`\eta_j^k = \langle \nabla F_j(x^{k+1}) - \nabla F_j(x^k), s^k \rangle / \|s^k\|^2`
for objective `j` with `s^k = x^{k+1} - x^k`. -/
noncomputable def mbfgsEta {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (j : Fin m) : ℝ :=
  ⟪gradient (fun y ↦ F y j) xNext - gradient (fun y ↦ F y j) x, xNext - x⟫_ℝ / ‖xNext - x‖ ^ 2

theorem mbfgsEta_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (j : Fin m) : mbfgsEta F x xNext j =
      ⟪gradient (fun y ↦ F y j) xNext - gradient (fun y ↦ F y j) x, xNext - x⟫_ℝ /
        ‖xNext - x‖ ^ 2 := rfl

@[simp, grind =]
theorem mbfgsEta_apply {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (j : Fin m) : mbfgsEta F x xNext j =
      ⟪gradient (fun y ↦ F y j) xNext - gradient (fun y ↦ F y j) x, xNext - x⟫_ℝ /
        ‖xNext - x‖ ^ 2 := rfl

/-- Curvature-safeguarding regularization scalar
`r_j^k = \max\{-\eta_j^k, 0\} + \vartheta_k \|\sum_i \mu_i^k \nabla F_i(x^k)\|`
for objective `j`. -/
noncomputable def mbfgsRegParam {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ) (ϑ : ℝ) (j : Fin m) : ℝ :=
  max (-mbfgsEta F x xNext j) 0 + ϑ * ‖∑ i, μ i • gradient (fun y ↦ F y i) x‖

theorem mbfgsRegParam_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ) (ϑ : ℝ) (j : Fin m) :
    mbfgsRegParam F x xNext μ ϑ j =
      max (-mbfgsEta F x xNext j) 0 + ϑ * ‖∑ i, μ i • gradient (fun y ↦ F y i) x‖ := rfl

@[simp, grind =]
theorem mbfgsRegParam_apply {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ) (ϑ : ℝ) (j : Fin m) :
    mbfgsRegParam F x xNext μ ϑ j =
      max (-mbfgsEta F x xNext j) 0 + ϑ * ‖∑ i, μ i • gradient (fun y ↦ F y i) x‖ := rfl

/-- Modified secant vector
`\gamma_j^k = (\nabla F_j(x^{k+1}) - \nabla F_j(x^k)) + r_j^k (x^{k+1} - x^k)` for objective `j`. -/
noncomputable def mbfgsGamma {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ) (ϑ : ℝ) (j : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  (gradient (fun y ↦ F y j) xNext - gradient (fun y ↦ F y j) x) +
    mbfgsRegParam F x xNext μ ϑ j • (xNext - x)

theorem mbfgsGamma_def {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ) (ϑ : ℝ) (j : Fin m) :
    mbfgsGamma F x xNext μ ϑ j = (gradient (fun y ↦ F y j) xNext - gradient (fun y ↦ F y j) x) +
      mbfgsRegParam F x xNext μ ϑ j • (xNext - x) := rfl

@[simp, grind =]
theorem mbfgsGamma_apply {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin n)) (μ : Fin m → ℝ) (ϑ : ℝ) (j : Fin m) :
    mbfgsGamma F x xNext μ ϑ j = (gradient (fun y ↦ F y j) xNext - gradient (fun y ↦ F y j) x) +
      mbfgsRegParam F x xNext μ ϑ j • (xNext - x) := rfl

/-- Safeguarded curvature lower bound for the modified BFGS vector `mbfgsGamma`:
`ϑMin * ‖steepestDescentDirAt F x‖ * ‖xNext - x‖ ^ 2 ≤ ⟪mbfgsGamma F x xNext μ ϑ j, xNext - x⟫_ℝ`
whenever `μ ∈ stdSimplexSet m`, `0 ≤ ϑMin`, and `ϑMin ≤ ϑ`. -/
theorem inner_mbfgsGamma_ge {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x xNext : EuclideanSpace ℝ (Fin n)} {μ : Fin m → ℝ} {ϑMin ϑ : ℝ}
    (hμ : μ ∈ stdSimplexSet m) (hϑMin : 0 ≤ ϑMin) (hϑ : ϑMin ≤ ϑ) (j : Fin m) :
    ϑMin * ‖steepestDescentDirAt F x‖ * ‖xNext - x‖ ^ 2 ≤
      ⟪mbfgsGamma F x xNext μ ϑ j, xNext - x⟫_ℝ := by
  have hstep1 : ϑMin * ‖steepestDescentDirAt F x‖ ≤
      ϑ * ‖∑ i, μ i • gradient (fun y ↦ F y i) x‖ :=
    mul_le_mul hϑ (norm_steepestDescentDirAt_le_norm_sum_smul F x hμ) (norm_nonneg _)
      (hϑMin.trans hϑ)
  have hstep2 : ϑ * ‖∑ i, μ i • gradient (fun y ↦ F y i) x‖ * ‖xNext - x‖ ^ 2 ≤
      ⟪mbfgsGamma F x xNext μ ϑ j, xNext - x⟫_ℝ := by
    by_cases hs : xNext - x = 0
    · simp [hs]
    · have hsq_pos : 0 < ‖xNext - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
      rw [mbfgsGamma_def, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hy_eq : ⟪gradient (fun y ↦ F y j) xNext - gradient (fun y ↦ F y j) x, xNext - x⟫_ℝ =
          mbfgsEta F x xNext j * ‖xNext - x‖ ^ 2 := by
        rw [mbfgsEta_def, div_mul_cancel₀ _ hsq_pos.ne']
      rw [hy_eq, mbfgsRegParam_def]
      have hmax : 0 ≤ mbfgsEta F x xNext j + max (-mbfgsEta F x xNext j) 0 := by
        linarith [le_max_left (-mbfgsEta F x xNext j) 0]
      nlinarith
  exact (mul_le_mul_of_nonneg_right hstep1 (sq_nonneg _)).trans hstep2

/-- Strict positivity of the safeguarded curvature `⟪mbfgsGamma F x xNext μ ϑ j, xNext - x⟫_ℝ > 0`
whenever `x` is not Pareto critical, `xNext ≠ x`, `μ ∈ stdSimplexSet m`, and `0 < ϑMin ≤ ϑ`. -/
theorem inner_mbfgsGamma_pos {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x xNext : EuclideanSpace ℝ (Fin n)} {μ : Fin m → ℝ} {ϑMin ϑ : ℝ}
    (hnot : ¬ IsParetoCritical F x) (hx : xNext ≠ x) (hμ : μ ∈ stdSimplexSet m)
    (hϑMin : 0 < ϑMin) (hϑ : ϑMin ≤ ϑ) (j : Fin m) :
    0 < ⟪mbfgsGamma F x xNext μ ϑ j, xNext - x⟫_ℝ := by
  have hd_pos : 0 < ‖steepestDescentDirAt F x‖ :=
    norm_pos_iff.mpr (not_isParetoCritical_steepestDescentDirAt_bounds hnot).1
  have hs_pos : 0 < ‖xNext - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  exact (mul_pos (mul_pos hϑMin hd_pos) hs_pos).trans_le (inner_mbfgsGamma_ge hμ hϑMin.le hϑ j)

/-- Infinite execution trace predicate for the modified multiobjective BFGS algorithm with
multiobjective Wolfe line search and regularized BFGS updates. -/
def IsMBFGSSequence {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (ρ σ ϑMin ϑMax : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (α : ℕ → ℝ) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ) : Prop :=
  ρ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ σ ∈ Set.Ioo ρ 1 ∧ 0 < ϑMin ∧ ϑMin ≤ ϑMax ∧
    (∀ j, (B 0 j).PosDef) ∧ (∀ k, ¬ IsParetoCritical F (x k)) ∧
    (∀ k, IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) (α k)) ∧
    (∀ k, IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 → α k = 1) ∧
    (∀ k, x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k)) ∧
    (∀ k, μ k ∈ stdSimplexSet m) ∧ (∀ k, ϑ k ∈ Set.Icc ϑMin ϑMax) ∧
    (∀ k j, B (k + 1) j = Optimization.bfgsUpdate (B k j) (x (k + 1) - x k).ofLp
      (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp)

theorem isMBFGSSequence_def {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (ρ σ ϑMin ϑMax : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
    (α : ℕ → ℝ) (μ : ℕ → Fin m → ℝ) (ϑ : ℕ → ℝ) :
    IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ =
      (ρ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ σ ∈ Set.Ioo ρ 1 ∧ 0 < ϑMin ∧ ϑMin ≤ ϑMax ∧
        (∀ j, (B 0 j).PosDef) ∧ (∀ k, ¬ IsParetoCritical F (x k)) ∧
        (∀ k, IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) (α k)) ∧
        (∀ k, IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 → α k = 1) ∧
        (∀ k, x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k)) ∧
        (∀ k, μ k ∈ stdSimplexSet m) ∧ (∀ k, ϑ k ∈ Set.Icc ϑMin ϑMax) ∧
        (∀ k j, B (k + 1) j = Optimization.bfgsUpdate (B k j) (x (k + 1) - x k).ofLp
          (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp)) := rfl

@[simp, grind =]
theorem isMBFGSSequence_iff {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} :
    IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ ↔
      ρ ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ σ ∈ Set.Ioo ρ 1 ∧ 0 < ϑMin ∧ ϑMin ≤ ϑMax ∧
        (∀ j, (B 0 j).PosDef) ∧ (∀ k, ¬ IsParetoCritical F (x k)) ∧
        (∀ k, IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) (α k)) ∧
        (∀ k, IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 → α k = 1) ∧
        (∀ k, x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k)) ∧
        (∀ k, μ k ∈ stdSimplexSet m) ∧ (∀ k, ϑ k ∈ Set.Icc ϑMin ϑMax) ∧
        (∀ k j, B (k + 1) j = Optimization.bfgsUpdate (B k j) (x (k + 1) - x k).ofLp
          (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp) := Iff.rfl

namespace IsMBFGSSequence

section ProjectionsAndInvariants

variable {n m : ℕ} [NeZero m] {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
  {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}

/-- Constructor for `IsMBFGSSequence` when the regularization parameters satisfy strict open
interval membership `ϑ k ∈ Set.Ioo ϑMin ϑMax`. -/
theorem of_mem_Ioo
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hσ : σ ∈ Set.Ioo ρ 1) (hϑMin : 0 < ϑMin)
    (hB0 : ∀ j, (B 0 j).PosDef) (hnot : ∀ k, ¬ IsParetoCritical F (x k))
    (hwolfe : ∀ k, IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) (α k))
    (hunit : ∀ k, IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 → α k = 1)
    (hx : ∀ k, x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k))
    (hμ : ∀ k, μ k ∈ stdSimplexSet m) (hϑ : ∀ k, ϑ k ∈ Set.Ioo ϑMin ϑMax)
    (hB : ∀ k j, B (k + 1) j = Optimization.bfgsUpdate (B k j) (x (k + 1) - x k).ofLp
      (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp) :
    IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ :=
  ⟨hρ, hσ, hϑMin, (hϑ 0).1.le.trans (hϑ 0).2.le, hB0, hnot, hwolfe, hunit, hx, hμ,
    fun k ↦ Set.Ioo_subset_Icc_self (hϑ k), hB⟩

theorem ρ_mem (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2) := h.1
theorem σ_mem (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) : σ ∈ Set.Ioo ρ 1 := h.2.1
theorem ϑMin_pos (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) : 0 < ϑMin := h.2.2.1
theorem ϑMin_le_ϑMax (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) : ϑMin ≤ ϑMax := h.2.2.2.1
theorem posDef_B_zero (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (j : Fin m) :
    (B 0 j).PosDef := h.2.2.2.2.1 j
theorem not_isParetoCritical (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    ¬ IsParetoCritical F (x k) := h.2.2.2.2.2.1 k
theorem wolfeStep (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) (α k) :=
  h.2.2.2.2.2.2.1 k
theorem unit_step (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 → α k = 1 :=
  h.2.2.2.2.2.2.2.1 k
theorem x_succ (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k) := h.2.2.2.2.2.2.2.2.1 k
theorem μ_mem (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    μ k ∈ stdSimplexSet m := h.2.2.2.2.2.2.2.2.2.1 k
theorem ϑ_mem (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    ϑ k ∈ Set.Icc ϑMin ϑMax := h.2.2.2.2.2.2.2.2.2.2.1 k
theorem B_succ (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) (j : Fin m) :
    B (k + 1) j = Optimization.bfgsUpdate (B k j) (x (k + 1) - x k).ofLp
      (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp := h.2.2.2.2.2.2.2.2.2.2.2 k j

/-- Step displacement identity `x (k + 1) - x k = α k • quasiNewtonDir F (B k) (x k)`. -/
theorem step_eq (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    x (k + 1) - x k = α k • quasiNewtonDir F (B k) (x k) := sub_eq_of_eq_add' (h.x_succ k)

/-- Hereditary positive definiteness `(B k j).PosDef` for all iterations `k` and objectives `j`,
establishing well-definedness of the modified BFGS updates across all iterations. -/
theorem posDef_B (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) :
    ∀ k j, (B k j).PosDef := by
  intro k
  induction k with
  | zero => exact h.posDef_B_zero
  | succ k ih =>
    intro j
    have hd_ne : quasiNewtonDir F (B k) (x k) ≠ 0 :=
      (not_isParetoCritical_quasiNewton_bounds ih (h.not_isParetoCritical k)).1
    have hs_ne : x (k + 1) - x k ≠ 0 := by
      rw [h.step_eq k]; exact smul_ne_zero (h.wolfeStep k).1.ne' hd_ne
    have hs_ofLp : (x (k + 1) - x k).ofLp ≠ 0 := fun h0 ↦ hs_ne (WithLp.ofLp_injective 2 h0)
    have hcurv : 0 < (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp ⬝ᵥ
        (x (k + 1) - x k).ofLp := by
      rw [← inner_eq_ofLp_dotProduct]
      exact inner_mbfgsGamma_pos (h.not_isParetoCritical k)
        (sub_ne_zero.mp hs_ne) (h.μ_mem k) h.ϑMin_pos (h.ϑ_mem k).1 j
    rw [h.B_succ k j]
    exact Optimization.posDef_bfgsUpdate (ih j) hs_ofLp hcurv

/-- Every search direction `quasiNewtonDir F (B k) (x k)` along an MBFGS sequence is nonzero. -/
theorem dir_ne_zero (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    quasiNewtonDir F (B k) (x k) ≠ 0 :=
  (not_isParetoCritical_quasiNewton_bounds (h.posDef_B k) (h.not_isParetoCritical k)).1

/-- Every step vector `x (k + 1) - x k` along an MBFGS sequence is nonzero. -/
theorem step_ne_zero (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    x (k + 1) - x k ≠ 0 := by
  rw [h.step_eq k]; exact smul_ne_zero (h.wolfeStep k).1.ne' (h.dir_ne_zero k)

/-- Every search direction along an MBFGS sequence satisfies
`maxDirDeriv F (x k) (quasiNewtonDir F (B k) (x k)) < 0`. -/
theorem maxDirDeriv_lt_zero (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    maxDirDeriv F (x k) (quasiNewtonDir F (B k) (x k)) < 0 := by
  have hb := not_isParetoCritical_quasiNewton_bounds (h.posDef_B k) (h.not_isParetoCritical k)
  exact hb.2.1.trans hb.2.2

/-- Strict monotonicity of every coordinate objective `k ↦ F (x k) j` along an MBFGS sequence. -/
theorem obj_strictAnti (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (j : Fin m) :
    StrictAnti fun k ↦ F (x k) j := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have harmijo := (h.wolfeStep k).2.1 j; rw [← h.x_succ k] at harmijo
  have hdec := mul_neg_of_pos_of_neg (mul_pos h.ρ_mem.1 (h.wolfeStep k).1) (h.maxDirDeriv_lt_zero k)
  linarith

/-- Every iterate `x k` of an MBFGS sequence remains in the initial sublevel set
`levelSet F (x 0)`. -/
theorem mem_levelSet (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) :
    x k ∈ levelSet F (x 0) :=
  mem_levelSet_iff.mpr fun j ↦ (h.obj_strictAnti j).antitone (Nat.zero_le k)

/-- Per-step safeguarded curvature bound along an MBFGS sequence. -/
theorem inner_mbfgsGamma_ge (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) (j : Fin m) :
    ϑMin * ‖steepestDescentDirAt F (x k)‖ * ‖x (k + 1) - x k‖ ^ 2 ≤
      ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ :=
  Papers.arxiv_2307_08429.inner_mbfgsGamma_ge (h.μ_mem k) h.ϑMin_pos.le (h.ϑ_mem k).1 j

/-- Strict positivity of the safeguarded curvature along an MBFGS sequence. -/
theorem inner_mbfgsGamma_pos (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) (j : Fin m) :
    0 < ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ :=
  Papers.arxiv_2307_08429.inner_mbfgsGamma_pos (h.not_isParetoCritical k)
    (sub_ne_zero.mp (h.step_ne_zero k)) (h.μ_mem k) h.ϑMin_pos (h.ϑ_mem k).1 j

/-- Modified secant equation `B (k + 1) j *ᵥ (x (k + 1) - x k).ofLp = (mbfgsGamma ...).ofLp`
along an MBFGS sequence. -/
theorem secant_eq (h : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) (j : Fin m) :
    B (k + 1) j *ᵥ (x (k + 1) - x k).ofLp =
      (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp := by
  have hs_ofLp : (x (k + 1) - x k).ofLp ≠ 0 :=
    fun h0 ↦ h.step_ne_zero k (WithLp.ofLp_injective 2 h0)
  have hBs_pos : 0 < (x (k + 1) - x k).ofLp ⬝ᵥ (B k j *ᵥ (x (k + 1) - x k).ofLp) := by
    simpa only [star_trivial] using (h.posDef_B k j).dotProduct_mulVec_pos hs_ofLp
  have hcurv : (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp ⬝ᵥ
      (x (k + 1) - x k).ofLp ≠ 0 := by
    rw [← inner_eq_ofLp_dotProduct]; exact (h.inner_mbfgsGamma_pos k j).ne'
  rw [h.B_succ k j]; exact Optimization.bfgsUpdate_mulVec hBs_pos.ne' hcurv

end ProjectionsAndInvariants
end IsMBFGSSequence
end MBFGSAlgorithm
end Papers.arxiv_2307_08429
