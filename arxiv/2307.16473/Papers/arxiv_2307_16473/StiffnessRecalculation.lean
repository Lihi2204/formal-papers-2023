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

public import Papers.arxiv_2307_16473.StiffnessMatrix
public import Papers.arxiv_2307_16473.DirectionalScaling
public import PaperLib.Optimization.Multiobjective.LocalCriticality

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Force-Density Recalculation, Michell Bound, Scale Invariance, and Bi-Objective Problem

Formalization of the four-step force-density recalculation procedure, nodal equilibrium of
recalculated forces, Clapeyron/Michell compliance bounds, directional external work vs. strain
energy components, degree-0 positive scale invariance, box-constrained bi-objective problem, and
weighted-sum Pareto/Geoffrion efficiency from Section 3 (labels `p2`, `ff`) and Section 4 of
`FDM.tex` (`arXiv:2307.16473`).

## Main declarations

- `Papers.arxiv_2307_16473.recalcDisp`, `Papers.arxiv_2307_16473.recalcAxialForce`,
  `Papers.arxiv_2307_16473.recalcForceDensity`,
  `Papers.arxiv_2307_16473.compatMatrix_transpose_mulVec_recalcAxialForce`,
  `Papers.arxiv_2307_16473.elasticCompliance_eq_sum_recalcForceDensity`,
  `Papers.arxiv_2307_16473.elasticCompliance_eq_complianceObj_of_selfConsistent`,
  `Papers.arxiv_2307_16473.complianceObj_recalc_sq_le`: Step 4 stiffness-equation solution,
  recalculated axial forces and force densities `q̃ = Ñ / L`, equilibrium identity, external
  elastic compliance work–energy identity, self-consistent compliance equality, and Michell
  Cauchy–Schwarz compliance inequality.
- `Papers.arxiv_2307_16473.externalWorkX`, `Papers.arxiv_2307_16473.externalWorkY`,
  `Papers.arxiv_2307_16473.externalWorkX_add_externalWorkY`,
  `Papers.arxiv_2307_16473.externalWorkX_eq_zero_of_verticalLoad`: directional external load
  work components.
- `Papers.arxiv_2307_16473.recalcDisp_smul_q`,
  `Papers.arxiv_2307_16473.recalcAxialForce_smul_q`,
  `Papers.arxiv_2307_16473.recalcForceDensity_smul_q`,
  `Papers.arxiv_2307_16473.recalcForceDensity_fdm_smul_q`: degree-0 positive scale invariance.
- `Papers.arxiv_2307_16473.boxConstraintSet`, `Papers.arxiv_2307_16473.convex_boxConstraintSet`,
  `Papers.arxiv_2307_16473.initialPopBox`,
  `Papers.arxiv_2307_16473.initialPopBox_subset_boxConstraintSet`,
  `Papers.arxiv_2307_16473.recalcBiObj`,
  `Papers.arxiv_2307_16473.isEfficient_recalcBiObj_of_weightedMin`,
  `Papers.arxiv_2307_16473.isGeoffrionProperlyEfficient_recalcBiObj_of_weightedMin`,
  `Papers.arxiv_2307_16473.mem_paretoSet_recalcBiObj_of_weightedMin`,
  `Papers.arxiv_2307_16473.mem_paretoFront_recalcBiObj_of_weightedMin`: convex box constraints,
  GA initial population box, bi-objective recalculated compliance problem, and Pareto/Geoffrion
  efficiency of positive weighted-sum minimizers.

## Source correspondence

Formalizes Section 3 (Step 4 recalculation, label `p2`, and weighted-sum scalarization `ff`) and
the bound constraints in Section 4 of `FDM.tex` (`arXiv:2307.16473`).

## Formalization Notes

See `Papers.arxiv_2307_16473.DeterminateScalingAndWitnesses`
(`errata_recalc_div_area_ne_forceDensity`) for the counterexample to writing `q̃_i = Ñ_i / A_i`
instead of `Ñ_i / L_i` in Step 4.
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

open Matrix

/-! ### 1. Recalculated Displacements, Axial Forces, Force Densities, and Michell Bound -/

section Recalculation

variable {V_free V_load V_supp E : Type*} [Fintype V_free] [Fintype V_load] [Fintype E]
  [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]

/-- Recalculated kinematic nodal displacement vector `K⁻¹ *ᵥ load` solving the linear-elastic
truss stiffness equation under external load `load`. -/
noncomputable def recalcDisp (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) : (V_free ⊕ V_load) × Fin 2 → ℝ :=
  (stiffnessMatrix T x y q)⁻¹ *ᵥ load

/-- Definitional equation for `recalcDisp`. -/
theorem recalcDisp_def (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    recalcDisp T x y q load = (stiffnessMatrix T x y q)⁻¹ *ᵥ load := rfl

/-- Componentwise evaluation of `recalcDisp`. -/
@[simp, grind =]
theorem recalcDisp_apply (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (i : (V_free ⊕ V_load) × Fin 2) :
    recalcDisp T x y q load i = ((stiffnessMatrix T x y q)⁻¹ *ᵥ load) i := rfl

/-- When `stiffnessMatrix T x y q` is invertible, `recalcDisp T x y q load` solves the global
stiffness equation `stiffnessMatrix T x y q *ᵥ u = load`. -/
theorem stiffnessMatrix_mulVec_recalcDisp {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (hK : IsUnit (stiffnessMatrix T x y q)) :
    stiffnessMatrix T x y q *ᵥ recalcDisp T x y q load = load := by
  rw [recalcDisp_def, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (stiffnessMatrix T x y q)).mp hK),
    one_mulVec]

/-- Uniqueness of kinematic displacement solution: when `stiffnessMatrix T x y q` is invertible,
any `u` solving `stiffnessMatrix T x y q *ᵥ u = load` equals `recalcDisp T x y q load`. -/
theorem recalcDisp_eq_of_stiffnessMatrix_mulVec {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    {load u : (V_free ⊕ V_load) × Fin 2 → ℝ}
    (hK : IsUnit (stiffnessMatrix T x y q)) (hu : stiffnessMatrix T x y q *ᵥ u = load) :
    recalcDisp T x y q load = u := by
  rw [recalcDisp_def, ← hu, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (stiffnessMatrix T x y q)).mp hK),
    one_mulVec]

/-- Recalculated member axial force `axialStiffness T x y q e * (compatMatrix T x y *ᵥ u) e`
from linear-elastic stiffness analysis. -/
noncomputable def recalcAxialForce (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (e : E) : ℝ :=
  axialStiffness T x y q e * (compatMatrix T x y *ᵥ recalcDisp T x y q load) e

/-- Definitional equation for `recalcAxialForce`. -/
theorem recalcAxialForce_def (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (e : E) :
    recalcAxialForce T x y q load e =
      axialStiffness T x y q e * (compatMatrix T x y *ᵥ recalcDisp T x y q load) e := rfl

/-- Evaluation of `recalcAxialForce`. -/
@[simp, grind =]
theorem recalcAxialForce_apply (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (e : E) :
    recalcAxialForce T x y q load e =
      axialStiffness T x y q e * (compatMatrix T x y *ᵥ recalcDisp T x y q load) e := rfl

/-- When `stiffnessMatrix T x y q` is invertible, the recalculated axial forces satisfy static
equilibrium `(compatMatrix T x y)ᵀ *ᵥ recalcAxialForce T x y q load = load` at all free and
loaded nodes. -/
theorem compatMatrix_transpose_mulVec_recalcAxialForce
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (hK : IsUnit (stiffnessMatrix T x y q)) :
    (compatMatrix T x y)ᵀ *ᵥ recalcAxialForce T x y q load = load := by
  have hvec : recalcAxialForce T x y q load =
      fun e ↦ axialStiffness T x y q e * (compatMatrix T x y *ᵥ recalcDisp T x y q load) e := rfl
  rw [hvec, ← stiffnessMatrix_mulVec_eq_compat_mulVec]
  exact stiffnessMatrix_mulVec_recalcDisp load hK

/-- Updated force density `recalcAxialForce T x y q load e / memberLength T x y e` obtained
from the four-step stiffness recalculation procedure. -/
noncomputable def recalcForceDensity (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (e : E) : ℝ :=
  recalcAxialForce T x y q load e / memberLength T x y e

/-- Definitional equation for `recalcForceDensity`. -/
theorem recalcForceDensity_def (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (e : E) :
    recalcForceDensity T x y q load e =
      recalcAxialForce T x y q load e / memberLength T x y e := rfl

/-- Evaluation of `recalcForceDensity` as recalculated axial force divided by member length. -/
@[simp, grind =]
theorem recalcForceDensity_apply (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (e : E) :
    recalcForceDensity T x y q load e =
      recalcAxialForce T x y q load e / memberLength T x y e := rfl

/-- Multiplying `recalcForceDensity` by nonzero member length recovers `recalcAxialForce`. -/
theorem recalcForceDensity_mul_length {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {e : E} (hL : memberLength T x y e ≠ 0) :
    recalcForceDensity T x y q load e * memberLength T x y e =
      recalcAxialForce T x y q load e := by
  rw [recalcForceDensity_apply, div_mul_cancel₀ _ hL]

/-- Work–energy identity expressing external elastic compliance `load ⬝ᵥ recalcDisp T x y q load`
in terms of the recalculated force densities `recalcForceDensity T x y q load`. -/
theorem elasticCompliance_eq_sum_recalcForceDensity
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ)
    (hT : T.IsPhysical) (hK : IsUnit (stiffnessMatrix T x y q))
    (hL : ∀ e, 0 < memberLength T x y e) :
    load ⬝ᵥ recalcDisp T x y q load =
      ∑ e : E, T.refStress * memberLengthSq T x y e *
        (recalcForceDensity T x y q load e) ^ 2 / (T.youngModulus * |q e|) := by
  rw [TrussTopology.isPhysical_iff] at hT
  have hwork : load ⬝ᵥ recalcDisp T x y q load =
      recalcDisp T x y q load ⬝ᵥ (stiffnessMatrix T x y q *ᵥ recalcDisp T x y q load) := by
    rw [dotProduct_comm, stiffnessMatrix_mulVec_recalcDisp load hK]
  rw [hwork, dotProduct_stiffnessMatrix_mulVec]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hLe := hL e
  have hLne := hLe.ne'
  rw [axialStiffness_eq_of_length_pos q hLe, recalcForceDensity_apply, recalcAxialForce_apply,
    axialStiffness_eq_of_length_pos q hLe, ← memberLength_sq T x y e]
  by_cases hqe : q e = 0
  · simp [hqe]
  · have hqabs := abs_ne_zero.mpr hqe
    have hE := hT.1.ne'
    have hσ := hT.2.ne'
    field_simp [hLne, hqabs, hE, hσ]

/-- At a self-consistent force-density state `recalcForceDensity T x y q load = q`, external elastic
compliance `load ⬝ᵥ recalcDisp T x y q load` coincides with `complianceObj T x y q`. -/
theorem elasticCompliance_eq_complianceObj_of_selfConsistent
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ)
    (hT : T.IsPhysical) (hK : IsUnit (stiffnessMatrix T x y q))
    (hL : ∀ e, 0 < memberLength T x y e)
    (hself : recalcForceDensity T x y q load = q) :
    load ⬝ᵥ recalcDisp T x y q load = complianceObj T x y q := by
  rw [elasticCompliance_eq_sum_recalcForceDensity load hT hK hL, hself, complianceObj_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hqe : q e = 0
  · simp [hqe]
  · have hqabs : |q e| ≠ 0 := abs_ne_zero.mpr hqe
    rw [← sq_abs (q e)]
    field_simp [hqabs]

/-- Michell Cauchy–Schwarz compliance inequality: the squared compliance of the recalculated
force densities is bounded above by the initial compliance times the external elastic compliance
`load ⬝ᵥ recalcDisp T x y q load`. -/
theorem complianceObj_recalc_sq_le {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (hT : T.IsPhysical)
    (hK : IsUnit (stiffnessMatrix T x y q)) (hL : ∀ e, 0 < memberLength T x y e) :
    (complianceObj T x y (recalcForceDensity T x y q load)) ^ 2 ≤
      complianceObj T x y q * (load ⬝ᵥ recalcDisp T x y q load) := by
  rw [TrussTopology.isPhysical_iff] at hT
  have hE : 0 < T.youngModulus := hT.1
  have hσ : 0 < T.refStress := hT.2
  let qtilde := recalcForceDensity T x y q load
  let a : E → ℝ := fun e ↦
    Real.sqrt (T.refStress * memberLengthSq T x y e * |q e| / T.youngModulus)
  let b : E → ℝ := fun e ↦
    Real.sqrt (T.refStress * memberLengthSq T x y e * (qtilde e) ^ 2 / (T.youngModulus * |q e|))
  have ha_sq : ∑ e : E, a e ^ 2 = complianceObj T x y q := by
    rw [complianceObj_apply]
    refine Finset.sum_congr rfl fun e _ ↦ Real.sq_sqrt ?_
    have hsq_nn := memberLengthSq_nonneg T x y e
    positivity
  have hb_sq : ∑ e : E, b e ^ 2 = load ⬝ᵥ recalcDisp T x y q load := by
    rw [elasticCompliance_eq_sum_recalcForceDensity load hT hK hL]
    refine Finset.sum_congr rfl fun e _ ↦ Real.sq_sqrt ?_
    have hsq_nn := memberLengthSq_nonneg T x y e
    positivity
  have hab : ∑ e : E, a e * b e = complianceObj T x y qtilde := by
    rw [complianceObj_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsq_nn := memberLengthSq_nonneg T x y e
    rw [← Real.sqrt_mul (by positivity)]
    by_cases hqe : q e = 0
    · have hqt0 : qtilde e = 0 := by
        simp [qtilde, recalcForceDensity_apply, recalcAxialForce_apply, hqe]
      simp [hqe, hqt0]
    · have hqabs := abs_ne_zero.mpr hqe
      have hprod :
          (T.refStress * memberLengthSq T x y e * |q e| / T.youngModulus) *
            (T.refStress * memberLengthSq T x y e * (qtilde e) ^ 2 / (T.youngModulus * |q e|)) =
          (T.refStress * memberLengthSq T x y e * |qtilde e| / T.youngModulus) ^ 2 := by
        rw [← sq_abs (qtilde e)]
        field_simp [hqabs, hE.ne', hσ.ne']
      rw [hprod, Real.sqrt_sq (by positivity)]
  simpa only [hab, ha_sq, hb_sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

end Recalculation

/-! ### 2. Directional External Work Decomposition -/

section ExternalWork

variable {V_free V_load : Type*} [Fintype V_free] [Fintype V_load]

/-- Horizontal (`x`-directional) external load work `∑ vk, load (vk, 0) * u (vk, 0)`. -/
def externalWorkX (load u : (V_free ⊕ V_load) × Fin 2 → ℝ) : ℝ :=
  ∑ vk : V_free ⊕ V_load, load (vk, 0) * u (vk, 0)

/-- Definitional equation for `externalWorkX`. -/
theorem externalWorkX_def (load u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    externalWorkX load u = ∑ vk : V_free ⊕ V_load, load (vk, 0) * u (vk, 0) := rfl

/-- Evaluation of `externalWorkX` as a sum over kinematic nodes. -/
@[simp, grind =]
theorem externalWorkX_apply (load u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    externalWorkX load u = ∑ vk : V_free ⊕ V_load, load (vk, 0) * u (vk, 0) := rfl

/-- Vertical (`y`-directional) external load work `∑ vk, load (vk, 1) * u (vk, 1)`. -/
def externalWorkY (load u : (V_free ⊕ V_load) × Fin 2 → ℝ) : ℝ :=
  ∑ vk : V_free ⊕ V_load, load (vk, 1) * u (vk, 1)

/-- Definitional equation for `externalWorkY`. -/
theorem externalWorkY_def (load u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    externalWorkY load u = ∑ vk : V_free ⊕ V_load, load (vk, 1) * u (vk, 1) := rfl

/-- Evaluation of `externalWorkY` as a sum over kinematic nodes. -/
@[simp, grind =]
theorem externalWorkY_apply (load u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    externalWorkY load u = ∑ vk : V_free ⊕ V_load, load (vk, 1) * u (vk, 1) := rfl

/-- Total external compliance `load ⬝ᵥ u` splits as `externalWorkX load u + externalWorkY load u`.
-/
theorem externalWorkX_add_externalWorkY (load u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    externalWorkX load u + externalWorkY load u = load ⬝ᵥ u := by
  rw [dotProduct, Fintype.sum_prod_type_right, Fin.sum_univ_two, externalWorkX_apply,
    externalWorkY_apply]

/-- When no horizontal load is applied (`∀ vk, load (vk, 0) = 0`), the horizontal external work
`externalWorkX load u` vanishes identically. -/
theorem externalWorkX_eq_zero_of_verticalLoad {load : (V_free ⊕ V_load) × Fin 2 → ℝ}
    (hload : ∀ vk, load (vk, 0) = 0) (u : (V_free ⊕ V_load) × Fin 2 → ℝ) :
    externalWorkX load u = 0 := by
  rw [externalWorkX_apply]
  refine Finset.sum_eq_zero fun vk _ ↦ ?_
  rw [hload vk, zero_mul]

end ExternalWork

/-! ### 3. Degree-0 Positive Scale Invariance -/

section ScaleInvariance

variable {V_free V_load V_supp E : Type*} [Fintype V_free] [Fintype V_load] [Fintype E]
  [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]

private lemma inv_smul_matrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · let _ : Invertible c := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul A c hA
  · have hcA : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]
      rintro ⟨_, hdet⟩
      exact hA hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

/-- Scaling force densities by `c > 0` scales `recalcDisp` by `c⁻¹`. -/
theorem recalcDisp_smul_q (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) :
    recalcDisp T x y (c • q) load = c⁻¹ • recalcDisp T x y q load := by
  rw [recalcDisp_def, recalcDisp_def, stiffnessMatrix_smul_q T x y q hc.le,
    inv_smul_matrix_eq (stiffnessMatrix T x y q) hc.ne', Matrix.smul_mulVec]

/-- Recalculated member axial forces `recalcAxialForce` are positively homogeneous of degree `0`
under `q ↦ c • q` (`c > 0`). -/
theorem recalcAxialForce_smul_q (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) :
    recalcAxialForce T x y (c • q) load = recalcAxialForce T x y q load := by
  ext e
  rw [recalcAxialForce_apply, recalcAxialForce_apply, axialStiffness_smul_q T x y q hc.le e,
    recalcDisp_smul_q T x y q load hc, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  calc (c * axialStiffness T x y q e) * (c⁻¹ * (compatMatrix T x y *ᵥ recalcDisp T x y q load) e)
      = (c * c⁻¹) *
          (axialStiffness T x y q e * (compatMatrix T x y *ᵥ recalcDisp T x y q load) e) := by
        ring
    _ = axialStiffness T x y q e * (compatMatrix T x y *ᵥ recalcDisp T x y q load) e := by
        rw [mul_inv_cancel₀ hc.ne', one_mul]

/-- Recalculated member force densities `recalcForceDensity` are positively homogeneous of
degree `0` under `q ↦ c • q` (`c > 0`). -/
theorem recalcForceDensity_smul_q (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (q : E → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) :
    recalcForceDensity T x y (c • q) load = recalcForceDensity T x y q load := by
  ext e
  rw [recalcForceDensity_apply, recalcForceDensity_apply, recalcAxialForce_smul_q T x y q load hc]

/-- Combined FDM and stiffness recalculation invariance: scaling `q ↦ c • q` (`c > 0`) leaves
both the FDM nodal coordinates `(fdmX, fdmY)` and the recalculated force densities unchanged. -/
theorem recalcForceDensity_fdm_smul_q [Fintype V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E) (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (q : E → ℝ) (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {c : ℝ} (hc : 0 < c) :
    recalcForceDensity T (fdmX T x_fix (c • q)) (fdmY T y_fix (c • q)) (c • q) load =
      recalcForceDensity T (fdmX T x_fix q) (fdmY T y_fix q) q load := by
  rw [fdmX_smul_q T x_fix q hc.ne', fdmY_smul_q T y_fix q hc.ne',
    recalcForceDensity_smul_q T (fdmX T x_fix q) (fdmY T y_fix q) q load hc]

end ScaleInvariance

/-! ### 4. Bi-Objective Optimization Problem with Recalculated Force Densities -/

section BiObjectiveOptimization

/-- Box constraint set `{q | ∀ e, qL e ≤ q e ∧ q e ≤ qU e}` on member force densities. -/
def boxConstraintSet {E : Type*} (qL qU : E → ℝ) : Set (E → ℝ) :=
  {q | ∀ e, qL e ≤ q e ∧ q e ≤ qU e}

/-- Definitional equation for `boxConstraintSet`. -/
theorem boxConstraintSet_def {E : Type*} (qL qU : E → ℝ) :
    boxConstraintSet qL qU = {q | ∀ e, qL e ≤ q e ∧ q e ≤ qU e} := rfl

/-- Membership characterization for `boxConstraintSet`. -/
@[simp, grind =]
theorem mem_boxConstraintSet_iff {E : Type*} {qL qU q : E → ℝ} :
    q ∈ boxConstraintSet qL qU ↔ ∀ e, qL e ≤ q e ∧ q e ≤ qU e := Iff.rfl

/-- The box constraint set `boxConstraintSet qL qU` is convex. -/
theorem convex_boxConstraintSet {E : Type*} (qL qU : E → ℝ) :
    Convex ℝ (boxConstraintSet qL qU) := by
  rintro q₁ hq₁ q₂ hq₂ a b ha hb hab e
  obtain ⟨hL1, hU1⟩ := hq₁ e
  obtain ⟨hL2, hU2⟩ := hq₂ e
  refine ⟨?_, ?_⟩
  · calc qL e = (a + b) * qL e := by rw [hab, one_mul]
      _ = a * qL e + b * qL e := by ring
      _ ≤ a * q₁ e + b * q₂ e :=
        add_le_add (mul_le_mul_of_nonneg_left hL1 ha) (mul_le_mul_of_nonneg_left hL2 hb)
  · calc a * q₁ e + b * q₂ e ≤ a * qU e + b * qU e :=
        add_le_add (mul_le_mul_of_nonneg_left hU1 ha) (mul_le_mul_of_nonneg_left hU2 hb)
      _ = (a + b) * qU e := by ring
      _ = qU e := by rw [hab, one_mul]

/-- Initial GA population box `{q | ∀ e, q₀ e - radius ≤ q e ∧ q e ≤ q₀ e + radius}` centered at
the uniform-cross-section ground-structure force densities `q₀`. -/
def initialPopBox {E : Type*} (q₀ : E → ℝ) (radius : ℝ) : Set (E → ℝ) :=
  boxConstraintSet (fun e ↦ q₀ e - radius) (fun e ↦ q₀ e + radius)

/-- Definitional equation for `initialPopBox`. -/
theorem initialPopBox_def {E : Type*} (q₀ : E → ℝ) (radius : ℝ) :
    initialPopBox q₀ radius =
      boxConstraintSet (fun e ↦ q₀ e - radius) (fun e ↦ q₀ e + radius) := rfl

/-- Membership characterization for `initialPopBox`. -/
@[simp, grind =]
theorem mem_initialPopBox_iff {E : Type*} {q₀ q : E → ℝ} {radius : ℝ} :
    q ∈ initialPopBox q₀ radius ↔ ∀ e, q₀ e - radius ≤ q e ∧ q e ≤ q₀ e + radius := Iff.rfl

/-- Any member of `initialPopBox q₀ radius` lies inside `boxConstraintSet qL qU` whenever
`qL e ≤ q₀ e - radius` and `q₀ e + radius ≤ qU e` for all `e`. -/
theorem initialPopBox_subset_boxConstraintSet {E : Type*} {q₀ qL qU : E → ℝ} {radius : ℝ}
    (hL : ∀ e, qL e ≤ q₀ e - radius) (hU : ∀ e, q₀ e + radius ≤ qU e) :
    initialPopBox q₀ radius ⊆ boxConstraintSet qL qU := by
  intro q hq e
  obtain ⟨h1, h2⟩ := (mem_initialPopBox_iff.mp hq) e
  exact mem_boxConstraintSet_iff.mpr (fun e' ↦
    ⟨(hL e').trans (hq e').1, (hq e').2.trans (hU e')⟩) e

variable {V_free V_load V_supp E : Type*} [Fintype V_free] [Fintype V_load] [Fintype V_supp]
  [Fintype E] [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]

/-- Bi-objective compliance map `q ↦ ![F_x(q̃(q)), F_y(q̃(q))] : Fin 2 → ℝ` evaluated at the
FDM equilibrium nodal coordinates and recalculated member force densities `q̃(q)`. -/
noncomputable def recalcBiObj (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (q : E → ℝ) : Fin 2 → ℝ :=
  ![complianceObjX T (fdmX T x_fix q)
      (recalcForceDensity T (fdmX T x_fix q) (fdmY T y_fix q) q load),
    complianceObjY T (fdmY T y_fix q)
      (recalcForceDensity T (fdmX T x_fix q) (fdmY T y_fix q) q load)]

/-- Definitional equation for `recalcBiObj`. -/
theorem recalcBiObj_def (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (q : E → ℝ) :
    recalcBiObj T x_fix y_fix load q =
      ![complianceObjX T (fdmX T x_fix q)
          (recalcForceDensity T (fdmX T x_fix q) (fdmY T y_fix q) q load),
        complianceObjY T (fdmY T y_fix q)
          (recalcForceDensity T (fdmX T x_fix q) (fdmY T y_fix q) q load)] := rfl

/-- Evaluation of `recalcBiObj` as the pair of directional compliances at recalculated force
densities. -/
@[simp, grind =]
theorem recalcBiObj_apply (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (q : E → ℝ) :
    recalcBiObj T x_fix y_fix load q =
      ![complianceObjX T (fdmX T x_fix q)
          (recalcForceDensity T (fdmX T x_fix q) (fdmY T y_fix q) q load),
        complianceObjY T (fdmY T y_fix q)
          (recalcForceDensity T (fdmX T x_fix q) (fdmY T y_fix q) q load)] := rfl

/-- Positive homogeneity of degree `0` for `recalcBiObj` under `q ↦ c • q` (`c > 0`). -/
theorem recalcBiObj_smul_q (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) (q : E → ℝ) {c : ℝ} (hc : 0 < c) :
    recalcBiObj T x_fix y_fix load (c • q) = recalcBiObj T x_fix y_fix load q := by
  rw [recalcBiObj_apply, recalcBiObj_apply, recalcForceDensity_fdm_smul_q T x_fix y_fix q load hc,
    fdmX_smul_q T x_fix q hc.ne', fdmY_smul_q T y_fix q hc.ne']

/-- Every feasible minimizer `qStar ∈ S` of the positive weighted sum
`Multiobjective.weightedObj ![μx, μy] (recalcBiObj T x_fix y_fix load)` is Pareto efficient. -/
theorem isEfficient_recalcBiObj_of_weightedMin
    (T : TrussTopology V_free (V_load ⊕ V_supp) E) (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hmin : IsMinOn (Multiobjective.weightedObj ![μx, μy]
      (recalcBiObj T x_fix y_fix load)) S qStar) :
    Multiobjective.IsEfficient S (recalcBiObj T x_fix y_fix load) qStar :=
  Multiobjective.isEfficient_of_isMinOn_weightedObj (w := ![μx, μy]) hqStar
    (fun i ↦ by fin_cases i <;> simp [hμx, hμy]) hmin

/-- Every feasible minimizer `qStar ∈ S` of the positive weighted sum
`Multiobjective.weightedObj ![μx, μy] (recalcBiObj T x_fix y_fix load)` is Geoffrion properly
efficient. -/
theorem isGeoffrionProperlyEfficient_recalcBiObj_of_weightedMin
    (T : TrussTopology V_free (V_load ⊕ V_supp) E) (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hmin : IsMinOn (Multiobjective.weightedObj ![μx, μy]
      (recalcBiObj T x_fix y_fix load)) S qStar) :
    Multiobjective.IsGeoffrionProperlyEfficient S (recalcBiObj T x_fix y_fix load) qStar :=
  Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj (w := ![μx, μy]) hqStar
    (fun i ↦ by fin_cases i <;> simp [hμx, hμy]) hmin

/-- Every feasible minimizer `qStar ∈ S` of the positive weighted sum belongs to
`Multiobjective.paretoSet S (recalcBiObj T x_fix y_fix load)`. -/
theorem mem_paretoSet_recalcBiObj_of_weightedMin
    (T : TrussTopology V_free (V_load ⊕ V_supp) E) (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hmin : IsMinOn (Multiobjective.weightedObj ![μx, μy]
      (recalcBiObj T x_fix y_fix load)) S qStar) :
    qStar ∈ Multiobjective.paretoSet S (recalcBiObj T x_fix y_fix load) :=
  Multiobjective.mem_paretoSet_iff.mpr
    (isEfficient_recalcBiObj_of_weightedMin T x_fix y_fix load hμx hμy hqStar hmin)

/-- Every feasible minimizer `qStar ∈ S` of the positive weighted sum maps to a point in
`Multiobjective.paretoFront S (recalcBiObj T x_fix y_fix load)`. -/
theorem mem_paretoFront_recalcBiObj_of_weightedMin
    (T : TrussTopology V_free (V_load ⊕ V_supp) E) (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hmin : IsMinOn (Multiobjective.weightedObj ![μx, μy]
      (recalcBiObj T x_fix y_fix load)) S qStar) :
    recalcBiObj T x_fix y_fix load qStar ∈
      Multiobjective.paretoFront S (recalcBiObj T x_fix y_fix load) :=
  Multiobjective.mem_paretoFront_iff.mpr
    ⟨qStar, isEfficient_recalcBiObj_of_weightedMin T x_fix y_fix load hμx hμy hqStar hmin, rfl⟩

end BiObjectiveOptimization

end Papers.arxiv_2307_16473
