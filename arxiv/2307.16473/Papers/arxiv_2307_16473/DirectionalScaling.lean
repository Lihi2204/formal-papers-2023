module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Ohsaki, Saku Aoyagi, Kazuki Hayashi,
   "Multiobjective optimization approach to shape and topology optimization of plane trusses
   with various aspect ratios", arXiv:2307.16473, https://arxiv.org/abs/2307.16473v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16473.ComplianceAndEnergy
public import PaperLib.Optimization.Multiobjective.ProperEfficiency

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional Coordinate Scaling and Smoothed Weighted-Sum NLP Objective

FDM equilibrium coordinate recovery (`fdmX`, `fdmY`), exact `(Real.sqrt μx, Real.sqrt μy)`
coordinate-scaling equivalence for bi-objective compliance minimization, Pareto and Geoffrion
proper efficiency of scaled minimizers, uniform `Real.sqrt c` error bounds for the smoothed
nonlinear-programming weighted sum, and counterexamples to two source statement discrepancies.

## Main declarations

- `Papers.arxiv_2307_16473.fdmX`, `Papers.arxiv_2307_16473.fdmY`,
  `Papers.arxiv_2307_16473.fdmX_scale`, `Papers.arxiv_2307_16473.fdmY_scale`,
  `Papers.arxiv_2307_16473.fdmBiObj`,
  `Papers.arxiv_2307_16473.weightedSum_fdmCompliance_eq_scaled`,
  `Papers.arxiv_2307_16473.isMinOn_weightedSum_fdm_iff_isMinOn_scaled`,
  `Papers.arxiv_2307_16473.isEfficient_fdmBiObj_of_isMinOn_scaled`,
  `Papers.arxiv_2307_16473.isGeoffrionProperlyEfficient_fdmBiObj_of_isMinOn_scaled`: exact
  equivalence between minimizing `μx * F_x + μy * F_y` on the unscaled ground structure and
  minimizing total compliance after scaling support coordinates by `(Real.sqrt μx, Real.sqrt μy)`,
  yielding Pareto efficiency and Geoffrion proper efficiency.
- `Papers.arxiv_2307_16473.smoothedWeightedObj`,
  `Papers.arxiv_2307_16473.smoothedWeightedObj_zero`,
  `Papers.arxiv_2307_16473.smoothedWeightedObj_sub_nonneg`,
  `Papers.arxiv_2307_16473.smoothedWeightedObj_sub_le`: smoothed weighted-sum objective and
  uniform `Real.sqrt c` approximation error bound.
- `Papers.arxiv_2307_16473.errata_smoothedWeightedObj_strict_gt`,
  `Papers.arxiv_2307_16473.errata_aspectRatio_scaling_factor`: explicit counterexamples
  documenting two statement discrepancies in the source preprint.

## Source correspondence

Formalizes Section 3 (label `ff` and coordinate-scaling equivalence) and the aspect-ratio
scaling parametrization in Section 4 of `FDM.tex`
(`arXiv:2307.16473`).

## Formalization Notes

1. **Smoothed objective equality vs. `Real.sqrt c` approximation (label `ff`)**: the source
   writes an exact equality between `μx * F_x + μy * F_y` and the smoothed sum replacing `|q_i|`
   with `Real.sqrt (q_i ^ 2 + c)` for `c > 0`. On any truss with positive weights and a
   nonzero-length member (witnessed on the grounded two-bar V-truss in
   `errata_smoothedWeightedObj_strict_gt`), the smoothed sum is strictly larger for all `c > 0`,
   with nonnegative excess bounded above by `Real.sqrt c` times the weighted geometric factor
   (`smoothedWeightedObj_sub_nonneg`, `smoothedWeightedObj_sub_le`).
2. **Coordinate scaling factors vs. weight coefficients (Section 4)**: after stating that the
   `x`- and `y`-directions are scaled by `Real.sqrt μx` and `Real.sqrt μy` with aspect ratio
   `r = Real.sqrt (μx / μy)`, the prose writes that `H` and `W` are scaled to `μx * W` and
   `μy * H`. As shown in `errata_aspectRatio_scaling_factor` (for `μx = 4`, `μy = 1`, `W = H = 1`),
   `(μx * W) / (μy * H) = 4 ≠ 2 = Real.sqrt (μx / μy)`, whereas scaling by
   `(Real.sqrt μx, Real.sqrt μy)` gives `(Real.sqrt μx * W) / (Real.sqrt μy * H) = 2`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

/-! ### 1. FDM Equilibrium Compliance and Scaling Equivalence -/

section FDMScaling

variable {V_free V_fix E : Type*} [Fintype V_free] [Fintype V_fix] [Fintype E]
  [DecidableEq V_free] [DecidableEq V_fix] [DecidableEq E]

/-- Full nodal `x`-coordinate vector `Sum.elim (freeCoords T q x_fix) x_fix` induced by fixed
support coordinates `x_fix` and force densities `q`. -/
noncomputable def fdmX (T : TrussTopology V_free V_fix E) (x_fix : V_fix → ℝ)
    (q : E → ℝ) : V_free ⊕ V_fix → ℝ :=
  Sum.elim (freeCoords T q x_fix) x_fix

/-- Definitional equation for `fdmX`. -/
theorem fdmX_def (T : TrussTopology V_free V_fix E) (x_fix : V_fix → ℝ) (q : E → ℝ) :
    fdmX T x_fix q = Sum.elim (freeCoords T q x_fix) x_fix := rfl

/-- Evaluation of `fdmX` on free and fixed nodes. -/
@[simp, grind =]
theorem fdmX_apply (T : TrussTopology V_free V_fix E) (x_fix : V_fix → ℝ) (q : E → ℝ)
    (v : V_free ⊕ V_fix) :
    fdmX T x_fix q v = Sum.elim (freeCoords T q x_fix) x_fix v := rfl

/-- Full nodal `y`-coordinate vector `Sum.elim (freeCoords T q y_fix) y_fix` induced by fixed
support coordinates `y_fix` and force densities `q`. -/
noncomputable def fdmY (T : TrussTopology V_free V_fix E) (y_fix : V_fix → ℝ)
    (q : E → ℝ) : V_free ⊕ V_fix → ℝ :=
  Sum.elim (freeCoords T q y_fix) y_fix

/-- Definitional equation for `fdmY`. -/
theorem fdmY_def (T : TrussTopology V_free V_fix E) (y_fix : V_fix → ℝ) (q : E → ℝ) :
    fdmY T y_fix q = Sum.elim (freeCoords T q y_fix) y_fix := rfl

/-- Evaluation of `fdmY` on free and fixed nodes. -/
@[simp, grind =]
theorem fdmY_apply (T : TrussTopology V_free V_fix E) (y_fix : V_fix → ℝ) (q : E → ℝ)
    (v : V_free ⊕ V_fix) :
    fdmY T y_fix q v = Sum.elim (freeCoords T q y_fix) y_fix v := rfl

private lemma fdmX_smul (T : TrussTopology V_free V_fix E) (x_fix : V_fix → ℝ)
    (q : E → ℝ) (α : ℝ) :
    fdmX T (fun w ↦ α * x_fix w) q = fun v ↦ α * fdmX T x_fix q v := by
  ext (v | w)
  · simp only [fdmX_apply, Sum.elim_inl]
    exact congrFun (freeCoords_scale T q x_fix α) v
  · simp only [fdmX_apply, Sum.elim_inr]

private lemma fdmY_smul (T : TrussTopology V_free V_fix E) (y_fix : V_fix → ℝ)
    (q : E → ℝ) (β : ℝ) :
    fdmY T (fun w ↦ β * y_fix w) q = fun v ↦ β * fdmY T y_fix q v := by
  ext (v | w)
  · simp only [fdmY_apply, Sum.elim_inl]
    exact congrFun (freeCoords_scale T q y_fix β) v
  · simp only [fdmY_apply, Sum.elim_inr]

/-- Scaling fixed `x`-coordinates by `Real.sqrt μx` scales the full equilibrium vector
`fdmX T x_fix q` by `Real.sqrt μx`. -/
theorem fdmX_scale (T : TrussTopology V_free V_fix E) (x_fix : V_fix → ℝ) (q : E → ℝ)
    {μx : ℝ} (hμx : 0 ≤ μx) :
    fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q = fun v ↦ Real.sqrt μx * fdmX T x_fix q v := by
  rcases hμx.eq_or_lt with rfl | _
  · exact fdmX_smul T x_fix q (Real.sqrt 0)
  · exact fdmX_smul T x_fix q (Real.sqrt μx)

/-- Scaling fixed `y`-coordinates by `Real.sqrt μy` scales the full equilibrium vector
`fdmY T y_fix q` by `Real.sqrt μy`. -/
theorem fdmY_scale (T : TrussTopology V_free V_fix E) (y_fix : V_fix → ℝ) (q : E → ℝ)
    {μy : ℝ} (hμy : 0 ≤ μy) :
    fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q = fun v ↦ Real.sqrt μy * fdmY T y_fix q v := by
  rcases hμy.eq_or_lt with rfl | _
  · exact fdmY_smul T y_fix q (Real.sqrt 0)
  · exact fdmY_smul T y_fix q (Real.sqrt μy)

/-- Scaling all member force densities by a nonzero factor `c` leaves `fdmX T x_fix q` unchanged.
-/
theorem fdmX_smul_q (T : TrussTopology V_free V_fix E) (x_fix : V_fix → ℝ) (q : E → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    fdmX T x_fix (c • q) = fdmX T x_fix q := by
  ext (v | w)
  · simp only [fdmX_apply, Sum.elim_inl]
    exact congrFun (freeCoords_smul_q T q x_fix hc) v
  · simp only [fdmX_apply, Sum.elim_inr]

/-- Scaling all member force densities by a nonzero factor `c` leaves `fdmY T y_fix q` unchanged.
-/
theorem fdmY_smul_q (T : TrussTopology V_free V_fix E) (y_fix : V_fix → ℝ) (q : E → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    fdmY T y_fix (c • q) = fdmY T y_fix q := by
  ext (v | w)
  · simp only [fdmY_apply, Sum.elim_inl]
    exact congrFun (freeCoords_smul_q T q y_fix hc) v
  · simp only [fdmY_apply, Sum.elim_inr]

/-- For nonnegative weights `μx, μy ≥ 0`, the weighted sum of FDM directional compliances equals
the FDM total compliance of the ground structure whose fixed support coordinates are scaled by
`(Real.sqrt μx, Real.sqrt μy)`. -/
theorem weightedSum_fdmCompliance_eq_scaled (T : TrussTopology V_free V_fix E)
    (x_fix y_fix : V_fix → ℝ) (q : E → ℝ) {μx μy : ℝ} (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) :
    μx * complianceObjX T (fdmX T x_fix q) q + μy * complianceObjY T (fdmY T y_fix q) q =
      complianceObj T (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
        (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q := by
  rw [weightedSum_complianceObj_eq_scaled T (fdmX T x_fix q) (fdmY T y_fix q) q hμx hμy,
    fdmX_scale T x_fix q hμx, fdmY_scale T y_fix q hμy]

/-- Bi-objective FDM compliance map `q ↦ ![F_x(q), F_y(q)] : Fin 2 → ℝ`. -/
noncomputable def fdmBiObj (T : TrussTopology V_free V_fix E)
    (x_fix y_fix : V_fix → ℝ) (q : E → ℝ) : Fin 2 → ℝ :=
  ![complianceObjX T (fdmX T x_fix q) q, complianceObjY T (fdmY T y_fix q) q]

/-- Definitional equation for `fdmBiObj`. -/
theorem fdmBiObj_def (T : TrussTopology V_free V_fix E)
    (x_fix y_fix : V_fix → ℝ) (q : E → ℝ) :
    fdmBiObj T x_fix y_fix q =
      ![complianceObjX T (fdmX T x_fix q) q, complianceObjY T (fdmY T y_fix q) q] := rfl

/-- Evaluation of `fdmBiObj` as the two-component vector of directional compliances. -/
@[simp, grind =]
theorem fdmBiObj_apply (T : TrussTopology V_free V_fix E)
    (x_fix y_fix : V_fix → ℝ) (q : E → ℝ) :
    fdmBiObj T x_fix y_fix q =
      ![complianceObjX T (fdmX T x_fix q) q, complianceObjY T (fdmY T y_fix q) q] := rfl

private lemma weightedObj_fdmBiObj_eq_scaled (T : TrussTopology V_free V_fix E)
    (x_fix y_fix : V_fix → ℝ) {μx μy : ℝ} (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) (q : E → ℝ) :
    Multiobjective.weightedObj ![μx, μy] (fdmBiObj T x_fix y_fix) q =
      complianceObj T (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
        (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q := by
  simp only [Multiobjective.weightedObj_fin_two, fdmBiObj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact weightedSum_fdmCompliance_eq_scaled T x_fix y_fix q hμx hμy

/-- Minimizing the weighted sum `Multiobjective.weightedObj ![μx, μy] (fdmBiObj T x_fix y_fix)` on
`S` is equivalent to minimizing total FDM compliance on the `(Real.sqrt μx, Real.sqrt μy)`-scaled
ground structure. -/
theorem isMinOn_weightedSum_fdm_iff_isMinOn_scaled (T : TrussTopology V_free V_fix E)
    (x_fix y_fix : V_fix → ℝ) {μx μy : ℝ} (hμx : 0 ≤ μx) (hμy : 0 ≤ μy)
    (S : Set (E → ℝ)) (qStar : E → ℝ) :
    IsMinOn (Multiobjective.weightedObj ![μx, μy] (fdmBiObj T x_fix y_fix)) S qStar ↔
      IsMinOn (fun q ↦ complianceObj T (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
        (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q) S qStar := by
  simp only [isMinOn_iff, weightedObj_fdmBiObj_eq_scaled T x_fix y_fix hμx hμy]

/-- Every feasible minimizer `qStar ∈ S` of total FDM compliance for a `(Real.sqrt μx,
Real.sqrt μy)`-scaled ground structure with `μx, μy > 0` is Pareto efficient for the unscaled
bi-objective compliance problem `fdmBiObj T x_fix y_fix`. -/
theorem isEfficient_fdmBiObj_of_isMinOn_scaled (T : TrussTopology V_free V_fix E)
    (x_fix y_fix : V_fix → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hmin : IsMinOn (fun q ↦ complianceObj T (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
      (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q) S qStar) :
    Multiobjective.IsEfficient S (fdmBiObj T x_fix y_fix) qStar := by
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![μx, μy]) hqStar
    (fun i ↦ by fin_cases i <;> simp [hμx, hμy]) ?_
  exact (isMinOn_weightedSum_fdm_iff_isMinOn_scaled T x_fix y_fix hμx.le hμy.le S qStar).mpr
    hmin

/-- Every feasible minimizer `qStar ∈ S` of total FDM compliance for a `(Real.sqrt μx,
Real.sqrt μy)`-scaled ground structure with `μx, μy > 0` is Geoffrion properly efficient for
the unscaled bi-objective compliance problem `fdmBiObj T x_fix y_fix`. -/
theorem isGeoffrionProperlyEfficient_fdmBiObj_of_isMinOn_scaled (T : TrussTopology V_free V_fix E)
    (x_fix y_fix : V_fix → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hmin : IsMinOn (fun q ↦ complianceObj T (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
      (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q) S qStar) :
    Multiobjective.IsGeoffrionProperlyEfficient S (fdmBiObj T x_fix y_fix) qStar := by
  refine Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj (w := ![μx, μy]) hqStar
    (fun i ↦ by fin_cases i <;> simp [hμx, hμy]) ?_
  exact (isMinOn_weightedSum_fdm_iff_isMinOn_scaled T x_fix y_fix hμx.le hμy.le S qStar).mpr
    hmin

end FDMScaling

/-! ### 2. Smoothed Weighted-Sum NLP Objective and Uniform Approximation Bound -/

section SmoothedNLP

variable {V_free V_fix E : Type*} [Fintype E]

/-- Smoothed weighted-sum nonlinear-programming objective replacing `|q e|` by
`Real.sqrt ((q e) ^ 2 + c)`. -/
noncomputable def smoothedWeightedObj (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (μx μy c : ℝ) : ℝ :=
  ∑ e : E, (T.refStress / T.youngModulus) *
    (μx * (memberDx T x e) ^ 2 + μy * (memberDy T y e) ^ 2) * Real.sqrt ((q e) ^ 2 + c)

/-- Definitional equation for `smoothedWeightedObj`. -/
theorem smoothedWeightedObj_def (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (μx μy c : ℝ) :
    smoothedWeightedObj T x y q μx μy c =
      ∑ e : E, (T.refStress / T.youngModulus) *
        (μx * (memberDx T x e) ^ 2 + μy * (memberDy T y e) ^ 2) * Real.sqrt ((q e) ^ 2 + c) := rfl

/-- Evaluation of `smoothedWeightedObj` as a sum over truss members. -/
@[simp, grind =]
theorem smoothedWeightedObj_apply (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (μx μy c : ℝ) :
    smoothedWeightedObj T x y q μx μy c =
      ∑ e : E, (T.refStress / T.youngModulus) *
        (μx * (memberDx T x e) ^ 2 + μy * (memberDy T y e) ^ 2) * Real.sqrt ((q e) ^ 2 + c) := rfl

/-- At smoothing parameter `c = 0`, `smoothedWeightedObj` coincides identically with the exact
weighted sum `μx * complianceObjX T x q + μy * complianceObjY T y q`. -/
theorem smoothedWeightedObj_zero (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (μx μy : ℝ) :
    smoothedWeightedObj T x y q μx μy 0 =
      μx * complianceObjX T x q + μy * complianceObjY T y q := by
  rw [smoothedWeightedObj_apply, complianceObjX_apply, complianceObjY_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [add_zero, Real.sqrt_sq_eq_abs]
  ring

private lemma sqrt_sq_add_sub_abs_nonneg (t : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ Real.sqrt (t ^ 2 + c) - |t| := by
  rw [sub_nonneg, ← Real.sqrt_sq_eq_abs t]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right hc)

private lemma sqrt_sq_add_sub_abs_le (t : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (t ^ 2 + c) - |t| ≤ Real.sqrt c := by
  rw [sub_le_iff_le_add']
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hprod : 0 ≤ 2 * |t| * Real.sqrt c := by positivity
  nlinarith [sq_abs t, Real.sq_sqrt hc]

private lemma smoothedWeightedObj_sub_eq (T : TrussTopology V_free V_fix E)
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) (μx μy c : ℝ) :
    smoothedWeightedObj T x y q μx μy c -
        (μx * complianceObjX T x q + μy * complianceObjY T y q) =
      ∑ e : E, (T.refStress / T.youngModulus) *
        (μx * (memberDx T x e) ^ 2 + μy * (memberDy T y e) ^ 2) *
        (Real.sqrt ((q e) ^ 2 + c) - |q e|) := by
  rw [← smoothedWeightedObj_zero T x y q μx μy, smoothedWeightedObj_apply,
    smoothedWeightedObj_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [add_zero, Real.sqrt_sq_eq_abs]
  ring

/-- For physical truss parameters and `μx, μy, c ≥ 0`, the smoothed objective
`smoothedWeightedObj T x y q μx μy c` is never smaller than the exact weighted sum
`μx * complianceObjX T x q + μy * complianceObjY T y q`. -/
theorem smoothedWeightedObj_sub_nonneg {T : TrussTopology V_free V_fix E}
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) {μx μy c : ℝ}
    (hT : T.IsPhysical) (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) (hc : 0 ≤ c) :
    0 ≤ smoothedWeightedObj T x y q μx μy c -
      (μx * complianceObjX T x q + μy * complianceObjY T y q) := by
  rw [TrussTopology.isPhysical_iff] at hT
  rw [smoothedWeightedObj_sub_eq]
  refine Finset.sum_nonneg fun e _ ↦ mul_nonneg ?_ (sqrt_sq_add_sub_abs_nonneg (q e) hc)
  have hE : 0 ≤ T.youngModulus := hT.1.le
  have hσ : 0 ≤ T.refStress := hT.2.le
  positivity

/-- Uniform `Real.sqrt c` approximation error bound for the smoothed NLP objective: for physical
truss parameters and `μx, μy, c ≥ 0`, the excess of `smoothedWeightedObj T x y q μx μy c` over
`μx * complianceObjX T x q + μy * complianceObjY T y q` is bounded above by `Real.sqrt c` times the
weighted geometric factor. -/
theorem smoothedWeightedObj_sub_le {T : TrussTopology V_free V_fix E}
    (x y : V_free ⊕ V_fix → ℝ) (q : E → ℝ) {μx μy c : ℝ}
    (hT : T.IsPhysical) (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) (hc : 0 ≤ c) :
    smoothedWeightedObj T x y q μx μy c -
        (μx * complianceObjX T x q + μy * complianceObjY T y q) ≤
      Real.sqrt c * ∑ e : E, (T.refStress / T.youngModulus) *
        (μx * (memberDx T x e) ^ 2 + μy * (memberDy T y e) ^ 2) := by
  rw [TrussTopology.isPhysical_iff] at hT
  rw [smoothedWeightedObj_sub_eq, mul_comm (Real.sqrt c), Finset.sum_mul]
  refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
    (sqrt_sq_add_sub_abs_le (q e) hc) ?_
  have hE : 0 ≤ T.youngModulus := hT.1.le
  have hσ : 0 ≤ T.refStress := hT.2.le
  positivity

private lemma smoothedWeightedObj_gt_of_pos {T : TrussTopology V_free V_fix E}
    {x y : V_free ⊕ V_fix → ℝ} {q : E → ℝ} {μx μy c : ℝ}
    (hT : T.IsPhysical) (hμx : 0 ≤ μx) (hμy : 0 ≤ μy) (hc : 0 < c)
    (hgeom : ∃ e₀ : E, 0 < μx * (memberDx T x e₀) ^ 2 + μy * (memberDy T y e₀) ^ 2) :
    μx * complianceObjX T x q + μy * complianceObjY T y q <
      smoothedWeightedObj T x y q μx μy c := by
  rw [← sub_pos, smoothedWeightedObj_sub_eq]
  obtain ⟨e₀, he₀⟩ := hgeom
  rw [TrussTopology.isPhysical_iff] at hT
  have hE : 0 < T.youngModulus := hT.1
  have hσ : 0 < T.refStress := hT.2
  refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · exact mul_nonneg (by positivity) (sqrt_sq_add_sub_abs_nonneg (q e) hc.le)
  · have hsqrt : |q e₀| < Real.sqrt ((q e₀) ^ 2 + c) := by
      rw [← Real.sqrt_sq_eq_abs (q e₀)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ hc)
    exact mul_pos (mul_pos (div_pos hσ hE) he₀) (sub_pos.mpr hsqrt)

end SmoothedNLP

/-! ### 3. Counterexamples to Source Discrepancies -/

section ErrataCounterexamples

/-- Concrete counterexample to the exact-equality claim for the smoothed objective: on the
grounded two-bar V-truss with equilibrium coordinates `fdmX T x_fix q` and `fdmY T y_fix q`,
for any `c > 0`, `μx > 0`, and `μy > 0`, the smoothed NLP objective `smoothedWeightedObj` is
strictly greater than `μx * complianceObjX T x q + μy * complianceObjY T y q`. -/
theorem errata_smoothedWeightedObj_strict_gt {c μx μy : ℝ}
    (hc : 0 < c) (hμx : 0 < μx) (hμy : 0 < μy) :
    let T : TrussTopology Unit (Fin 2) (Fin 2) :=
      { startNode := fun _ ↦ Sum.inl ()
        endNode := fun e ↦ Sum.inr e
        youngModulus := 210
        refStress := 1 }
    let x_fix : Fin 2 → ℝ := ![0, 2]
    let y_fix : Fin 2 → ℝ := ![0, 0]
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let x := fdmX T x_fix q
    let y := fdmY T y_fix q
    μx * complianceObjX T x q + μy * complianceObjY T y q <
      smoothedWeightedObj T x y q μx μy c := by
  intro T x_fix y_fix q x y
  have hw := twoMemberVTruss_grounded_witness x_fix
  have hT : T.IsPhysical := hw.1
  have hxfree : freeCoords T q x_fix () = 1 := by
    rw [hw.2.2.2.2.2]
    norm_num [x_fix]
  refine smoothedWeightedObj_gt_of_pos hT hμx.le hμy.le hc ⟨0, ?_⟩
  have hdx : memberDx T x 0 = -1 := by
    simp [x, memberDx_apply, fdmX_apply, T, x_fix, hxfree]
  rw [hdx]
  positivity

/-- Concrete witness for the coordinate-scaling discrepancy in Section 4: for `μx = 4`, `μy = 1`,
`W = 1`, and `H = 1`, the aspect ratio parameter is `Real.sqrt (μx / μy) = 2`, whereas scaling
`W` and `H` by `(μx, μy)` gives `(μx * W) / (μy * H) = 4 ≠ 2`, while scaling by
`(Real.sqrt μx, Real.sqrt μy)` gives `(Real.sqrt μx * W) / (Real.sqrt μy * H) = 2`. -/
theorem errata_aspectRatio_scaling_factor :
    let μx : ℝ := 4
    let μy : ℝ := 1
    let W : ℝ := 1
    let H : ℝ := 1
    Real.sqrt (μx / μy) = 2 ∧
      (μx * W) / (μy * H) = 4 ∧
      (Real.sqrt μx * W) / (Real.sqrt μy * H) = 2 ∧
      (μx * W) / (μy * H) ≠ Real.sqrt (μx / μy) ∧
      (Real.sqrt μx * W) / (Real.sqrt μy * H) = Real.sqrt (μx / μy) := by
  intro μx μy W H
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr : Real.sqrt (μx / μy) = 2 := by
    dsimp [μx, μy]
    rw [div_one, hsqrt4]
  have hbad : (μx * W) / (μy * H) = 4 := by
    dsimp [μx, μy, W, H]
    norm_num
  have hgood : (Real.sqrt μx * W) / (Real.sqrt μy * H) = 2 := by
    dsimp [μx, μy, W, H]
    rw [hsqrt4, Real.sqrt_one]
    norm_num
  refine ⟨hr, hbad, hgood, ?_, hgood.trans hr.symm⟩
  rw [hbad, hr]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2307_16473
