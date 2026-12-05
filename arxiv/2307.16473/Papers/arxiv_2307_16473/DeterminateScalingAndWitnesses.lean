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

public import Papers.arxiv_2307_16473.StiffnessRecalculation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statically Determinate Coordinate Scaling and Indeterminate Counterexamples

Formalization of the `(Real.sqrt μx, Real.sqrt μy)` coordinate-scaling theorems for recalculated
force densities on statically determinate trusses, minimizer and Pareto/Geoffrion efficiency
equivalences for `recalcBiObj`, and explicit counterexamples on statically indeterminate trusses,
zero-$x$-load horizontal strain energy, and Step 4 area-vs-length division from Section 3 of
`FDM.tex` (`arXiv:2307.16473`).

## Main declarations

- `Papers.arxiv_2307_16473.recalcForceDensity_staticallyDeterminate_vertical_scale`,
  `Papers.arxiv_2307_16473.weightedSum_recalcCompliance_eq_staticallyDeterminate_scaled`,
  `Papers.arxiv_2307_16473.isMinOn_weightedSum_recalc_iff_isMinOn_scaled`,
  `Papers.arxiv_2307_16473.isEfficient_recalcBiObj_of_isMinOn_scaled`,
  `Papers.arxiv_2307_16473.isGeoffrionProperlyEfficient_recalcBiObj_of_isMinOn_scaled`: exact
  `(Real.sqrt μx, Real.sqrt μy)` scaling equivalence for statically determinate trusses subjected
  to vertical loads, proving Pareto and Geoffrion proper efficiency of scaled compliance
  minimizers.
- `Papers.arxiv_2307_16473.recalcForceDensity_selfConsistent_scale`: preservation of
  self-consistent force-density states under simultaneous coordinate and load scaling on
  statically determinate trusses.
- `Papers.arxiv_2307_16473.externalWorkX_zero_and_complianceObjX_pos_witness`: grounded two-bar
  V-truss witness where horizontal external work vanishes under vertical load while horizontal
  recalculated strain energy is strictly positive.
- `Papers.arxiv_2307_16473.threeBarIndeterminate_scaling_witness`,
  `Papers.arxiv_2307_16473.not_recalcForceDensity_selfConsistent_scale_indeterminate`: concrete
  3-bar statically indeterminate counterexamples showing static determinacy cannot be omitted.
- `Papers.arxiv_2307_16473.errata_recalc_div_area_ne_forceDensity`: concrete 2-bar V-truss
  counterexample to `q̃_i = Ñ_i / A_i` in Step 4.

## Source correspondence

Formalizes Section 3 (coordinate-scaling equivalence between problems `obj` and `ff`, directional
strain energy vs. external load work, and Step 4 recalculation) of
`FDM.tex` (`arXiv:2307.16473`).

## Formalization Notes

1. **Updated force density formula (Section 3, Step 4)**: the source writes
   `q̃_i = Ñ_i / A_i`, dividing recalculated axial force by cross-sectional area `A_i` rather
   than member length `L_i`. On a grounded, kinematically stable two-bar V-truss with `E = 210`,
   `refStress = 2`, and `q = 1` (`errata_recalc_div_area_ne_forceDensity`), `recalcForceDensity`
   (`Ñ_e / L_e`) equals `1 = q_e`, whereas `Ñ_e / A_e = refStress = 2 ≠ 1`.
2. **Coordinate-scaling invariance on statically indeterminate trusses (Section 3)**: scaling
   coordinates by `(Real.sqrt μx, Real.sqrt μy)` fails to preserve recalculated force densities and
   weighted compliances on statically indeterminate trusses both under fixed vertical loads
   (`threeBarIndeterminate_scaling_witness`, where `255 / 47 ≠ 39 / 7`) and even when starting
   from a self-consistent state `recalcForceDensity T x y q load = q` with scaled loads
   (`not_recalcForceDensity_selfConsistent_scale_indeterminate`, where `11 / 20 ≠ 1`), whereas
   both hold under static determinacy (`recalcForceDensity_staticallyDeterminate_vertical_scale`,
   `recalcForceDensity_selfConsistent_scale`).
-/

@[expose] public section

namespace Papers.arxiv_2307_16473

open Matrix

/-! ### 1. Statically Determinate and Self-Consistent Scaling Theorems -/

section StaticallyDeterminateScaling

variable {V_free V_load V_supp E : Type*}

private lemma memberLength_scale_pos
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) {e : E} (hL : 0 < memberLength T x y e) :
    0 < memberLength T (fun v ↦ α * x v) (fun v ↦ β * y v) e := by
  rw [memberLength_apply, Real.sqrt_pos, memberLengthSq_scale]
  have hsq : 0 < memberDx T x e ^ 2 + memberDy T y e ^ 2 := by
    rw [← memberLengthSq_apply, ← memberLength_sq]
    exact sq_pos_of_pos hL
  rcases lt_or_ge 0 (memberDx T x e ^ 2) with hdx | hdx
  · have hdy : 0 ≤ α ^ 2 * memberDx T x e ^ 2 + β ^ 2 * memberDy T y e ^ 2 := by positivity
    nlinarith [sq_pos_of_pos hα]
  · have hdx0 : memberDx T x e ^ 2 = 0 := le_antisymm hdx (sq_nonneg _)
    have hdy : 0 < memberDy T y e ^ 2 := by linarith
    nlinarith [sq_pos_of_pos hβ, sq_nonneg (α * memberDx T x e)]

private lemma compatMatrix_transpose_mulVec_scale [Fintype E]
    [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ) (f : E → ℝ) (α β : ℝ)
    (hL : ∀ e, memberLength T x y e ≠ 0)
    (hL' : ∀ e, memberLength T (fun v ↦ α * x v) (fun v ↦ β * y v) e ≠ 0)
    (vk : V_free ⊕ V_load) (d : Fin 2) :
    ((compatMatrix T (fun v ↦ α * x v) (fun v ↦ β * y v))ᵀ *ᵥ
      (fun e ↦ f e * memberLength T (fun v ↦ α * x v) (fun v ↦ β * y v) e)) (vk, d) =
      (if d = 0 then α else β) *
        ((compatMatrix T x y)ᵀ *ᵥ (fun e ↦ f e * memberLength T x y e)) (vk, d) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, compatMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hLe := hL e
  have hLe' := hL' e
  fin_cases d
  · simp only [Fin.zero_eta, ↓reduceIte, memberDirCos_zero, memberDx_scale]
    field_simp [hLe, hLe']
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, memberDirCos_one, memberDy_scale]
    field_simp [hLe, hLe']

variable [Fintype V_free] [Fintype V_load] [Fintype E]
  [DecidableEq V_free] [DecidableEq V_load] [DecidableEq V_supp] [DecidableEq E]

private lemma compatMatrix_transpose_mulVec_recalc
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ)
    (hK : IsUnit (stiffnessMatrix T x y q)) (hL : ∀ e, memberLength T x y e ≠ 0) :
    (compatMatrix T x y)ᵀ *ᵥ
      (fun e ↦ recalcForceDensity T x y q load e * memberLength T x y e) = load := by
  have hN : recalcAxialForce T x y q load =
      fun e ↦ recalcForceDensity T x y q load e * memberLength T x y e := by
    ext e
    exact (recalcForceDensity_mul_length load (hL e)).symm
  rw [← hN]
  exact compatMatrix_transpose_mulVec_recalcAxialForce load hK

/-- **Statically determinate vertical-load scaling theorem**: on a statically determinate truss
(`Function.Injective (compatMatrix T x y)ᵀ.mulVec`) subjected only to vertical nodal loads
(`∀ vk, load (vk, 0) = 0`), scaling nodal coordinates by `(Real.sqrt μx, Real.sqrt μy)` with
`μx, μy > 0` scales the recalculated force densities by `(Real.sqrt μy)⁻¹`, independently of the
auxiliary force-density vectors `q` and `q'`. -/
theorem recalcForceDensity_staticallyDeterminate_vertical_scale
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q q' : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    (hInj : Function.Injective (compatMatrix T x y)ᵀ.mulVec)
    (hK : IsUnit (stiffnessMatrix T x y q))
    (hK' : IsUnit (stiffnessMatrix T
      (fun v ↦ Real.sqrt μx * x v) (fun v ↦ Real.sqrt μy * y v) q'))
    (hL : ∀ e, 0 < memberLength T x y e) (hload : ∀ vk, load (vk, 0) = 0) (e : E) :
    recalcForceDensity T
        (fun v ↦ Real.sqrt μx * x v) (fun v ↦ Real.sqrt μy * y v) q' load e =
      (Real.sqrt μy)⁻¹ * recalcForceDensity T x y q load e := by
  let sx := Real.sqrt μx
  let sy := Real.sqrt μy
  have hsx : 0 < sx := Real.sqrt_pos.mpr hμx
  have hsy : 0 < sy := Real.sqrt_pos.mpr hμy
  have hLne : ∀ e', memberLength T x y e' ≠ 0 := fun e' ↦ (hL e').ne'
  have hL'ne : ∀ e', memberLength T (fun v ↦ sx * x v) (fun v ↦ sy * y v) e' ≠ 0 :=
    fun e' ↦ (memberLength_scale_pos hsx hsy (hL e')).ne'
  let qt := recalcForceDensity T x y q load
  let qt' := recalcForceDensity T (fun v ↦ sx * x v) (fun v ↦ sy * y v) q' load
  have heq_unscaled := compatMatrix_transpose_mulVec_recalc load hK hLne
  have heq_scaled := compatMatrix_transpose_mulVec_recalc load hK' hL'ne
  have hcand : (compatMatrix T x y)ᵀ *ᵥ (fun e' ↦ (sy * qt' e') * memberLength T x y e') =
      (compatMatrix T x y)ᵀ *ᵥ (fun e' ↦ qt e' * memberLength T x y e') := by
    rw [heq_unscaled]
    ext ⟨vk, d⟩
    have hmul : (fun e' ↦ (sy * qt' e') * memberLength T x y e') =
        sy • (fun e' ↦ qt' e' * memberLength T x y e') := by
      ext e'
      simp [smul_eq_mul, mul_assoc]
    rw [hmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hrow := congrFun heq_scaled (vk, d)
    rw [compatMatrix_transpose_mulVec_scale T x y qt' sx sy hLne hL'ne vk d] at hrow
    fin_cases d
    · simp only [Fin.zero_eta, ↓reduceIte, hload vk] at hrow ⊢
      rw [(mul_eq_zero.mp hrow).resolve_left hsx.ne', mul_zero]
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte] at hrow ⊢
      exact hrow
  have hsy_qt := mul_right_cancel₀ (hLne e) (congrFun (hInj hcand) e)
  calc qt' e = sy⁻¹ * (sy * qt' e) := by rw [← mul_assoc, inv_mul_cancel₀ hsy.ne', one_mul]
    _ = (Real.sqrt μy)⁻¹ * qt e := by rw [hsy_qt]

/-- **Weighted-sum compliance equivalence for statically determinate vertical-load scaling**:
under the hypotheses of `recalcForceDensity_staticallyDeterminate_vertical_scale`, the total
recalculated compliance on the `(Real.sqrt μx, Real.sqrt μy)`-scaled truss equals
`(Real.sqrt μy)⁻¹ * (μx * complianceObjX T x q̃ + μy * complianceObjY T y q̃)`. -/
theorem weightedSum_recalcCompliance_eq_staticallyDeterminate_scaled
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q q' : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    (hInj : Function.Injective (compatMatrix T x y)ᵀ.mulVec)
    (hK : IsUnit (stiffnessMatrix T x y q))
    (hK' : IsUnit (stiffnessMatrix T
      (fun v ↦ Real.sqrt μx * x v) (fun v ↦ Real.sqrt μy * y v) q'))
    (hL : ∀ e, 0 < memberLength T x y e) (hload : ∀ vk, load (vk, 0) = 0) :
    complianceObj T (fun v ↦ Real.sqrt μx * x v) (fun v ↦ Real.sqrt μy * y v)
        (recalcForceDensity T
          (fun v ↦ Real.sqrt μx * x v) (fun v ↦ Real.sqrt μy * y v) q' load) =
      (Real.sqrt μy)⁻¹ *
        (μx * complianceObjX T x (recalcForceDensity T x y q load) +
          μy * complianceObjY T y (recalcForceDensity T x y q load)) := by
  have hsy : 0 ≤ (Real.sqrt μy)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg μy)
  rw [complianceObj_apply, complianceObjX_apply, complianceObjY_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [recalcForceDensity_staticallyDeterminate_vertical_scale
    load hμx hμy hInj hK hK' hL hload e, abs_mul, abs_of_nonneg hsy, memberLengthSq_scale,
    Real.sq_sqrt hμx.le, Real.sq_sqrt hμy.le]
  ring

private lemma scaledRecalcCompliance_eq_mul_weightedObj [Fintype V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {q : E → ℝ}
    (hInj : Function.Injective (compatMatrix T (fdmX T x_fix q) (fdmY T y_fix q))ᵀ.mulVec)
    (hK : IsUnit (stiffnessMatrix T (fdmX T x_fix q) (fdmY T y_fix q) q))
    (hK' : IsUnit (stiffnessMatrix T
      (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
      (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q))
    (hL : ∀ e, 0 < memberLength T (fdmX T x_fix q) (fdmY T y_fix q) e)
    (hload : ∀ vk, load (vk, 0) = 0) :
    complianceObj T
        (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
        (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q)
        (recalcForceDensity T
          (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
          (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q load) =
      (Real.sqrt μy)⁻¹ *
        Multiobjective.weightedObj ![μx, μy] (recalcBiObj T x_fix y_fix load) q := by
  have hx : fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q =
      fun v ↦ Real.sqrt μx * fdmX T x_fix q v :=
    fdmX_scale T x_fix q hμx.le
  have hy : fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q =
      fun v ↦ Real.sqrt μy * fdmY T y_fix q v :=
    fdmY_scale T y_fix q hμy.le
  rw [hx, hy] at hK' ⊢
  simp only [Multiobjective.weightedObj_fin_two, recalcBiObj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact weightedSum_recalcCompliance_eq_staticallyDeterminate_scaled
    load hμx hμy hInj hK hK' hL hload

/-- Minimizing `Multiobjective.weightedObj ![μx, μy] (recalcBiObj T x_fix y_fix load)` over a
statically determinate feasible domain `S` subjected to vertical loads is equivalent to minimizing
total recalculated compliance on the `(Real.sqrt μx, Real.sqrt μy)`-scaled ground structure. -/
theorem isMinOn_weightedSum_recalc_iff_isMinOn_scaled [Fintype V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hInj : ∀ q ∈ S,
      Function.Injective (compatMatrix T (fdmX T x_fix q) (fdmY T y_fix q))ᵀ.mulVec)
    (hK : ∀ q ∈ S, IsUnit (stiffnessMatrix T (fdmX T x_fix q) (fdmY T y_fix q) q))
    (hK' : ∀ q ∈ S, IsUnit (stiffnessMatrix T
      (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
      (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q))
    (hL : ∀ q ∈ S, ∀ e, 0 < memberLength T (fdmX T x_fix q) (fdmY T y_fix q) e)
    (hload : ∀ vk, load (vk, 0) = 0) :
    IsMinOn (Multiobjective.weightedObj ![μx, μy] (recalcBiObj T x_fix y_fix load)) S qStar ↔
      IsMinOn (fun q ↦ complianceObj T
        (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
        (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q)
        (recalcForceDensity T
          (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
          (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q load)) S qStar := by
  have hsy_pos : 0 < (Real.sqrt μy)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hμy)
  simp only [isMinOn_iff]
  constructor
  · intro hmin q hq
    rw [scaledRecalcCompliance_eq_mul_weightedObj T x_fix y_fix load hμx hμy
        (hInj qStar hqStar) (hK qStar hqStar) (hK' qStar hqStar) (hL qStar hqStar) hload,
      scaledRecalcCompliance_eq_mul_weightedObj T x_fix y_fix load hμx hμy
        (hInj q hq) (hK q hq) (hK' q hq) (hL q hq) hload]
    exact mul_le_mul_of_nonneg_left (hmin q hq) hsy_pos.le
  · intro hmin q hq
    have hle := hmin q hq
    rw [scaledRecalcCompliance_eq_mul_weightedObj T x_fix y_fix load hμx hμy
        (hInj qStar hqStar) (hK qStar hqStar) (hK' qStar hqStar) (hL qStar hqStar) hload,
      scaledRecalcCompliance_eq_mul_weightedObj T x_fix y_fix load hμx hμy
        (hInj q hq) (hK q hq) (hK' q hq) (hL q hq) hload] at hle
    exact (mul_le_mul_iff_right₀ hsy_pos).mp hle

/-- On a statically determinate feasible domain `S` under vertical loads, every minimizer
`qStar ∈ S` of the total recalculated compliance on the `(Real.sqrt μx, Real.sqrt μy)`-scaled
ground structure (`μx, μy > 0`) is Pareto efficient for `recalcBiObj T x_fix y_fix load`. -/
theorem isEfficient_recalcBiObj_of_isMinOn_scaled [Fintype V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hInj : ∀ q ∈ S,
      Function.Injective (compatMatrix T (fdmX T x_fix q) (fdmY T y_fix q))ᵀ.mulVec)
    (hK : ∀ q ∈ S, IsUnit (stiffnessMatrix T (fdmX T x_fix q) (fdmY T y_fix q) q))
    (hK' : ∀ q ∈ S, IsUnit (stiffnessMatrix T
      (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
      (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q))
    (hL : ∀ q ∈ S, ∀ e, 0 < memberLength T (fdmX T x_fix q) (fdmY T y_fix q) e)
    (hload : ∀ vk, load (vk, 0) = 0)
    (hmin : IsMinOn (fun q ↦ complianceObj T
      (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
      (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q)
      (recalcForceDensity T
        (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
        (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q load)) S qStar) :
    Multiobjective.IsEfficient S (recalcBiObj T x_fix y_fix load) qStar :=
  isEfficient_recalcBiObj_of_weightedMin T x_fix y_fix load hμx hμy hqStar
    ((isMinOn_weightedSum_recalc_iff_isMinOn_scaled T x_fix y_fix load hμx hμy hqStar
      hInj hK hK' hL hload).mpr hmin)

/-- On a statically determinate feasible domain `S` under vertical loads, every minimizer
`qStar ∈ S` of the total recalculated compliance on the `(Real.sqrt μx, Real.sqrt μy)`-scaled
ground structure (`μx, μy > 0`) is Geoffrion properly efficient for `recalcBiObj T x_fix y_fix
load`. -/
theorem isGeoffrionProperlyEfficient_recalcBiObj_of_isMinOn_scaled [Fintype V_supp]
    (T : TrussTopology V_free (V_load ⊕ V_supp) E)
    (x_fix y_fix : V_load ⊕ V_supp → ℝ)
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    {S : Set (E → ℝ)} {qStar : E → ℝ} (hqStar : qStar ∈ S)
    (hInj : ∀ q ∈ S,
      Function.Injective (compatMatrix T (fdmX T x_fix q) (fdmY T y_fix q))ᵀ.mulVec)
    (hK : ∀ q ∈ S, IsUnit (stiffnessMatrix T (fdmX T x_fix q) (fdmY T y_fix q) q))
    (hK' : ∀ q ∈ S, IsUnit (stiffnessMatrix T
      (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
      (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q))
    (hL : ∀ q ∈ S, ∀ e, 0 < memberLength T (fdmX T x_fix q) (fdmY T y_fix q) e)
    (hload : ∀ vk, load (vk, 0) = 0)
    (hmin : IsMinOn (fun q ↦ complianceObj T
      (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
      (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q)
      (recalcForceDensity T
        (fdmX T (fun w ↦ Real.sqrt μx * x_fix w) q)
        (fdmY T (fun w ↦ Real.sqrt μy * y_fix w) q) q load)) S qStar) :
    Multiobjective.IsGeoffrionProperlyEfficient S (recalcBiObj T x_fix y_fix load) qStar :=
  isGeoffrionProperlyEfficient_recalcBiObj_of_weightedMin T x_fix y_fix load hμx hμy hqStar
    ((isMinOn_weightedSum_recalc_iff_isMinOn_scaled T x_fix y_fix load hμx hμy hqStar
      hInj hK hK' hL hload).mpr hmin)

/-- **Self-consistent coordinate and load scaling theorem**: on a statically determinate truss
(`Function.Injective (compatMatrix T x y)ᵀ.mulVec`) at a self-consistent force-density state
`recalcForceDensity T x y q load = q`, scaling coordinates by `(Real.sqrt μx, Real.sqrt μy)` and
nodal loads by `(Real.sqrt μx, Real.sqrt μy)` preserves self-consistency
(`recalcForceDensity T x' y' q load' = q`) and yields
`complianceObj T x' y' (recalcForceDensity T x' y' q load') = μx * complianceObjX T x q +
μy * complianceObjY T y q`. -/
theorem recalcForceDensity_selfConsistent_scale
    {T : TrussTopology V_free (V_load ⊕ V_supp) E}
    {x y : V_free ⊕ (V_load ⊕ V_supp) → ℝ} {q : E → ℝ}
    (load : (V_free ⊕ V_load) × Fin 2 → ℝ) {μx μy : ℝ} (hμx : 0 < μx) (hμy : 0 < μy)
    (hInj : Function.Injective (compatMatrix T x y)ᵀ.mulVec)
    (hself : recalcForceDensity T x y q load = q)
    (hK : IsUnit (stiffnessMatrix T x y q))
    (hK' : IsUnit (stiffnessMatrix T
      (fun v ↦ Real.sqrt μx * x v) (fun v ↦ Real.sqrt μy * y v) q))
    (hL : ∀ e, 0 < memberLength T x y e) :
    let x' : V_free ⊕ (V_load ⊕ V_supp) → ℝ := fun v ↦ Real.sqrt μx * x v
    let y' : V_free ⊕ (V_load ⊕ V_supp) → ℝ := fun v ↦ Real.sqrt μy * y v
    let load' : (V_free ⊕ V_load) × Fin 2 → ℝ :=
      fun (vk, d) ↦ if d = 0 then Real.sqrt μx * load (vk, 0) else Real.sqrt μy * load (vk, 1)
    recalcForceDensity T x' y' q load' = q ∧
      complianceObj T x' y' (recalcForceDensity T x' y' q load') =
        μx * complianceObjX T x q + μy * complianceObjY T y q := by
  intro x' y' load'
  let sx := Real.sqrt μx
  let sy := Real.sqrt μy
  have hsx : 0 < sx := Real.sqrt_pos.mpr hμx
  have hsy : 0 < sy := Real.sqrt_pos.mpr hμy
  have hLne : ∀ e, memberLength T x y e ≠ 0 := fun e ↦ (hL e).ne'
  have hL'ne : ∀ e, memberLength T x' y' e ≠ 0 :=
    fun e ↦ (memberLength_scale_pos hsx hsy (hL e)).ne'
  have heq := compatMatrix_transpose_mulVec_recalc load hK hLne
  rw [hself] at heq
  let qt' := recalcForceDensity T x' y' q load'
  have heq' := compatMatrix_transpose_mulVec_recalc load' hK' hL'ne
  have heq_unscaled : (compatMatrix T x y)ᵀ *ᵥ (fun e ↦ qt' e * memberLength T x y e) =
      (compatMatrix T x y)ᵀ *ᵥ (fun e ↦ q e * memberLength T x y e) := by
    rw [heq]
    ext ⟨vk, d⟩
    have hrow := congrFun heq' (vk, d)
    rw [compatMatrix_transpose_mulVec_scale T x y qt' sx sy hLne hL'ne vk d] at hrow
    fin_cases d
    · exact mul_left_cancel₀ hsx.ne' hrow
    · exact mul_left_cancel₀ hsy.ne' hrow
  have hrecalc_eq : qt' = q :=
    funext fun e ↦ mul_right_cancel₀ (hLne e) (congrFun (hInj heq_unscaled) e)
  refine ⟨hrecalc_eq, ?_⟩
  change complianceObj T x' y' qt' = μx * complianceObjX T x q + μy * complianceObjY T y q
  rw [hrecalc_eq]
  exact (weightedSum_complianceObj_eq_scaled T x y q hμx.le hμy.le).symm

end StaticallyDeterminateScaling

/-! ### 2. Concrete Witnesses and Source Discrepancy Counterexamples -/

section Witnesses

private lemma sumElim_scale {W S : Type*} (c : ℝ) (f : W → ℝ) (g : S → ℝ) :
    (fun v : Empty ⊕ (W ⊕ S) ↦ c * Sum.elim Empty.elim (Sum.elim f g) v) =
      Sum.elim Empty.elim (Sum.elim (fun w ↦ c * f w) (fun s ↦ c * g s)) := by
  ext (v | ⟨w | s⟩) <;> [exact v.elim; rfl; rfl]

private lemma threeBar_compat_inj
    (T : TrussTopology Empty (Unit ⊕ Fin 3) (Fin 3))
    (hstart : ∀ e, T.startNode e = Sum.inr (Sum.inl ()))
    (hend : ∀ e, T.endNode e = Sum.inr (Sum.inr e))
    {x y : Empty ⊕ (Unit ⊕ Fin 3) → ℝ}
    (hL0 : 0 < memberLength T x y 0) (hL1 : 0 < memberLength T x y 1)
    (hdx0 : memberDx T x 0 ≠ 0) (hdy0 : memberDy T y 0 = 0) (hdy1 : memberDy T y 1 ≠ 0) :
    Function.Injective (compatMatrix T x y).mulVec := by
  intro u₁ u₂ hu
  have hBu0 := congrFun hu 0
  have hBu1 := congrFun hu 1
  simp only [compatMatrix_mulVec_apply, hstart, hend, extendDisp_inr_inr, extendDisp_inr_inl,
    zero_sub, memberDirCos_zero, memberDirCos_one, hdy0, zero_div, zero_mul, add_zero] at hBu0
  simp only [compatMatrix_mulVec_apply, hstart, hend, extendDisp_inr_inr, extendDisp_inr_inl,
    zero_sub, memberDirCos_zero, memberDirCos_one] at hBu1
  have hx_eq := neg_inj.mp (mul_left_cancel₀ (div_ne_zero hdx0 hL0.ne') hBu0)
  rw [hx_eq] at hBu1
  have hy_eq := neg_inj.mp (mul_left_cancel₀ (div_ne_zero hdy1 hL1.ne') (add_left_cancel hBu1))
  ext ⟨v | ⟨⟩, d⟩
  · exact v.elim
  · fin_cases d <;> assumption

private lemma threeBar_star_recalc
    (T : TrussTopology Empty (Unit ⊕ Fin 3) (Fin 3))
    (hstart : ∀ e, T.startNode e = Sum.inr (Sum.inl ()))
    (hend : ∀ e, T.endNode e = Sum.inr (Sum.inr e))
    (hE : T.youngModulus = 1) (hσ : T.refStress = 1)
    {x y : Empty ⊕ (Unit ⊕ Fin 3) → ℝ} {q qt : Fin 3 → ℝ}
    {u₀ load : (Empty ⊕ Unit) × Fin 2 → ℝ}
    (hq : ∀ e, 0 < q e) (hLsq : ∀ e, 0 < memberLengthSq T x y e)
    (hinj : Function.Injective (compatMatrix T x y).mulVec)
    (hqt : ∀ e, qt e * memberLengthSq T x y e =
      -q e * (memberDx T x e * u₀ (Sum.inr (), 0) + memberDy T y e * u₀ (Sum.inr (), 1)))
    (hload0 : -∑ e : Fin 3, qt e * memberDx T x e = load (Sum.inr (), 0))
    (hload1 : -∑ e : Fin 3, qt e * memberDy T y e = load (Sum.inr (), 1)) :
    (stiffnessMatrix T x y q).PosDef ∧ recalcForceDensity T x y q load = qt := by
  have hL : ∀ e, 0 < memberLength T x y e := fun e ↦ Real.sqrt_pos.mpr (hLsq e)
  have hphys : T.IsPhysical := (TrussTopology.isPhysical_iff T).mpr ⟨by linarith, by linarith⟩
  have hpos := posDef_stiffnessMatrix hphys (fun e ↦ (hq e).ne') hL hinj
  have hN : ∀ e, axialStiffness T x y q e * (compatMatrix T x y *ᵥ u₀) e =
      qt e * memberLength T x y e := fun e ↦ by
    have hLe := (hL e).ne'
    rw [axialStiffness_eq_of_length_pos q (hL e), hE, hσ, one_mul, div_one,
      abs_of_pos (hq e), compatMatrix_mulVec_apply, hstart e, hend e, extendDisp_inr_inr,
      extendDisp_inr_inr, extendDisp_inr_inl, extendDisp_inr_inl, zero_sub, zero_sub,
      memberDirCos_zero, memberDirCos_one]
    have hnum :
        q e * (memberDx T x e / memberLength T x y e * -u₀ (Sum.inr (), 0) +
          memberDy T y e / memberLength T x y e * -u₀ (Sum.inr (), 1)) =
        (qt e * memberLength T x y e ^ 2) / memberLength T x y e := by
      rw [memberLength_sq, hqt e]
      ring
    rw [hnum]
    field_simp [hLe]
  have hKu : stiffnessMatrix T x y q *ᵥ u₀ = load := by
    rw [stiffnessMatrix_mulVec_eq_compat_mulVec]
    ext ⟨v | v, d⟩
    · exact v.elim
    · obtain rfl : v = () := rfl
      have hne : ∀ e : Fin 3,
          (Sum.inr (Sum.inr e) : Empty ⊕ (Unit ⊕ Fin 3)) ≠ Sum.inr (Sum.inl ()) := fun _ ↦ by
        simp
      have hcomp0 : ∀ e : Fin 3,
          (compatMatrix T x y)ᵀ (Sum.inr (), 0) e = -(memberDx T x e / memberLength T x y e) := by
        intro e
        rw [Matrix.transpose_apply, compatMatrix_apply, hstart, hend, memberDirCos_zero]
        simp only [kinToNode_inr, hne e, ↓reduceIte]
        ring
      have hcomp1 : ∀ e : Fin 3,
          (compatMatrix T x y)ᵀ (Sum.inr (), 1) e = -(memberDy T y e / memberLength T x y e) := by
        intro e
        rw [Matrix.transpose_apply, compatMatrix_apply, hstart, hend, memberDirCos_one]
        simp only [kinToNode_inr, hne e, ↓reduceIte]
        ring
      fin_cases d
      · simp only [Fin.zero_eta]
        rw [← hload0, ← Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hcomp0 e, hN e, neg_mul, mul_comm (qt e), ← mul_assoc,
          div_mul_cancel₀ _ (hL e).ne', mul_comm]
      · simp only [Fin.mk_one]
        rw [← hload1, ← Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hcomp1 e, hN e, neg_mul, mul_comm (qt e), ← mul_assoc,
          div_mul_cancel₀ _ (hL e).ne', mul_comm]
  have hu := recalcDisp_eq_of_stiffnessMatrix_mulVec hpos.isUnit hKu
  refine ⟨hpos, funext fun e ↦ ?_⟩
  rw [recalcForceDensity_apply, recalcAxialForce_apply, hu, hN e,
    mul_div_cancel_right₀ _ (hL e).ne']

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **Three-bar statically indeterminate scaling counterexample**: on a symmetric three-bar
statically indeterminate truss with `q = ![1, 1, 2]` and vertical unit downward load, both the
unscaled (`(1, 0)` and supports `(0, 0), (0, 1), (0, -1)`) and `(2, 1)`-scaled (`μx = 4, μy = 1`)
stiffness matrices are positive definite, with exact recalculated force densities
`![1/7, 3/7, -(4/7)]` and `![5/47, 21/47, -(26/47)]`, and unequal scaled vs. weighted-sum
compliances `255 / 47 ≠ 39 / 7`. -/
theorem threeBarIndeterminate_scaling_witness :
    let T : TrussTopology Empty (Unit ⊕ Fin 3) (Fin 3) :=
      { startNode := fun _ ↦ Sum.inr (Sum.inl ())
        endNode := fun e ↦ Sum.inr (Sum.inr e)
        youngModulus := 1, refStress := 1 }
    let x : Empty ⊕ (Unit ⊕ Fin 3) → ℝ :=
      Sum.elim Empty.elim (Sum.elim (fun _ ↦ 1) ![0, 0, 0])
    let y : Empty ⊕ (Unit ⊕ Fin 3) → ℝ :=
      Sum.elim Empty.elim (Sum.elim (fun _ ↦ 0) ![0, 1, -1])
    let q : Fin 3 → ℝ := ![1, 1, 2]
    let load : (Empty ⊕ Unit) × Fin 2 → ℝ := fun (_, d) ↦ if d = 1 then -1 else 0
    let μx : ℝ := 4
    let μy : ℝ := 1
    let x' : Empty ⊕ (Unit ⊕ Fin 3) → ℝ := fun v ↦ Real.sqrt μx * x v
    let y' : Empty ⊕ (Unit ⊕ Fin 3) → ℝ := fun v ↦ Real.sqrt μy * y v
    let qtilde := recalcForceDensity T x y q load
    let qtilde' := recalcForceDensity T x' y' q load
    (stiffnessMatrix T x y q).PosDef ∧
      (stiffnessMatrix T x' y' q).PosDef ∧
      qtilde = ![1 / 7, 3 / 7, -(4 / 7)] ∧
      qtilde' = ![5 / 47, 21 / 47, -(26 / 47)] ∧
      complianceObj T x' y' qtilde' = 255 / 47 ∧
      (Real.sqrt μy)⁻¹ * (μx * complianceObjX T x qtilde + μy * complianceObjY T y qtilde) =
        39 / 7 ∧
      complianceObj T x' y' qtilde' ≠
        (Real.sqrt μy)⁻¹ * (μx * complianceObjX T x qtilde + μy * complianceObjY T y qtilde) := by
  intro T x y q load μx μy x' y' qtilde qtilde'
  have hx' : x' = Sum.elim Empty.elim (Sum.elim (fun _ ↦ 2) ![0, 0, 0]) := by
    dsimp [x', x, μx]; rw [sqrt_four, sumElim_scale]; congr 2
    · ext _; norm_num
    · ext e; fin_cases e <;> simp
  have hy' : y' = y := by
    dsimp [y', y, μy]; rw [Real.sqrt_one, sumElim_scale]; congr 2 <;> ext e <;> simp
  have hLsq : ∀ e : Fin 3, 0 < memberLengthSq T x y e := fun e ↦ by
    fin_cases e <;>
      simp only [memberLengthSq_apply, memberDx_apply, memberDy_apply, T, x, y] <;> norm_num
  have hLsq' : ∀ e : Fin 3, 0 < memberLengthSq T x' y' e := fun e ↦ by
    fin_cases e <;>
      simp only [memberLengthSq_apply, memberDx_apply, memberDy_apply, T, hx', hy', y] <;>
      norm_num
  have hinj : Function.Injective (compatMatrix T x y).mulVec :=
    threeBar_compat_inj T (fun _ ↦ rfl) (fun _ ↦ rfl)
      (Real.sqrt_pos.mpr (hLsq 0)) (Real.sqrt_pos.mpr (hLsq 1))
      (by simp [T, x]) (by simp [T, y]) (by simp [T, y])
  have hinj' : Function.Injective (compatMatrix T x' y').mulVec :=
    threeBar_compat_inj T (fun _ ↦ rfl) (fun _ ↦ rfl)
      (Real.sqrt_pos.mpr (hLsq' 0)) (Real.sqrt_pos.mpr (hLsq' 1))
      (by simp [T, hx']) (by simp [T, hy', y]) (by simp [T, hy', y])
  have hq : ∀ e : Fin 3, 0 < q e := fun e ↦ by fin_cases e <;> norm_num [q]
  let u₀ : (Empty ⊕ Unit) × Fin 2 → ℝ := fun (_, d) ↦ if d = 0 then 1 / 7 else -(5 / 7)
  let qt₀ : Fin 3 → ℝ := ![1 / 7, 3 / 7, -(4 / 7)]
  have hunscaled := threeBar_star_recalc T (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl hq hLsq hinj
    (u₀ := u₀) (load := load) (qt := qt₀)
    (fun e ↦ by fin_cases e <;> simp [memberLengthSq_apply, T, x, y, q, qt₀, u₀] <;> norm_num)
    (by simp [Fin.sum_univ_three, qt₀, T, x, load]; norm_num)
    (by simp [Fin.sum_univ_three, qt₀, T, y, load]; norm_num)
  let u'₀ : (Empty ⊕ Unit) × Fin 2 → ℝ := fun (_, d) ↦ if d = 0 then 10 / 47 else -(85 / 47)
  let qt'₀ : Fin 3 → ℝ := ![5 / 47, 21 / 47, -(26 / 47)]
  have hscaled := threeBar_star_recalc T (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl hq hLsq' hinj'
    (u₀ := u'₀) (load := load) (qt := qt'₀)
    (fun e ↦ by
      fin_cases e <;> simp [memberLengthSq_apply, T, hx', hy', y, q, qt'₀, u'₀] <;> norm_num)
    (by simp [Fin.sum_univ_three, qt'₀, T, hx', load]; norm_num)
    (by simp [Fin.sum_univ_three, qt'₀, T, hy', y, load]; norm_num)
  have hqt : qtilde = qt₀ := hunscaled.2
  have hqt' : qtilde' = qt'₀ := hscaled.2
  have hcomp' : complianceObj T x' y' qtilde' = 255 / 47 := by
    rw [complianceObj_apply, Fin.sum_univ_three, hqt']
    simp [memberLengthSq_apply, T, hx', hy', y, qt'₀]; norm_num
  have hweighted :
      (Real.sqrt μy)⁻¹ * (μx * complianceObjX T x qtilde + μy * complianceObjY T y qtilde) =
        39 / 7 := by
    rw [complianceObjX_apply, complianceObjY_apply, Fin.sum_univ_three, Fin.sum_univ_three, hqt]
    simp [T, x, y, μx, μy, qt₀]; norm_num
  refine ⟨hunscaled.1, hscaled.1, hqt, hqt', hcomp', hweighted, ?_⟩
  rw [hcomp', hweighted]; norm_num

/-- **Counterexample showing static determinacy is necessary for self-consistent scaling**:
on a kinematically stable three-bar statically indeterminate truss with `q = ![1, 1, 1]` and
self-consistent initial force densities `recalcForceDensity T x y q load = q`, scaling coordinates
and loads by `(Real.sqrt μx, Real.sqrt μy) = (2, 1)` yields `recalcForceDensity T x' y' q load' 0
= 11 / 20 ≠ 1 = q 0`. -/
theorem not_recalcForceDensity_selfConsistent_scale_indeterminate :
    let T : TrussTopology Empty (Unit ⊕ Fin 3) (Fin 3) :=
      { startNode := fun _ ↦ Sum.inr (Sum.inl ())
        endNode := fun e ↦ Sum.inr (Sum.inr e)
        youngModulus := 1, refStress := 1 }
    let x : Empty ⊕ (Unit ⊕ Fin 3) → ℝ :=
      Sum.elim Empty.elim (Sum.elim (fun _ ↦ 0) ![-1, 0, 1 / 2])
    let y : Empty ⊕ (Unit ⊕ Fin 3) → ℝ :=
      Sum.elim Empty.elim (Sum.elim (fun _ ↦ 0) ![0, -2, -(1 / 2)])
    let q : Fin 3 → ℝ := fun _ ↦ 1
    let load : (Empty ⊕ Unit) × Fin 2 → ℝ := fun (_, d) ↦ if d = 0 then 1 / 2 else 5 / 2
    let μx : ℝ := 4
    let μy : ℝ := 1
    let x' : Empty ⊕ (Unit ⊕ Fin 3) → ℝ := fun v ↦ Real.sqrt μx * x v
    let y' : Empty ⊕ (Unit ⊕ Fin 3) → ℝ := fun v ↦ Real.sqrt μy * y v
    let load' : (Empty ⊕ Unit) × Fin 2 → ℝ :=
      fun (vk, d) ↦ if d = 0 then Real.sqrt μx * load (vk, 0) else Real.sqrt μy * load (vk, 1)
    IsUnit (stiffnessMatrix T x y q) ∧
      IsUnit (stiffnessMatrix T x' y' q) ∧
      recalcForceDensity T x y q load = q ∧
      recalcForceDensity T x' y' q load' ≠ q := by
  intro T x y q load μx μy x' y' load'
  have hx' : x' = Sum.elim Empty.elim (Sum.elim (fun _ ↦ 0) ![-2, 0, 1]) := by
    dsimp [x', x, μx]; rw [sqrt_four, sumElim_scale]; congr 2
    · ext _; norm_num
    · ext e; fin_cases e <;> simp
  have hy' : y' = y := by
    dsimp [y', y, μy]
    rw [Real.sqrt_one, sumElim_scale]
    congr 2 <;> ext e <;> simp
  have hLsq : ∀ e : Fin 3, 0 < memberLengthSq T x y e := fun e ↦ by
    fin_cases e <;>
      simp only [memberLengthSq_apply, memberDx_apply, memberDy_apply, T, x, y] <;>
      norm_num
  have hLsq' : ∀ e : Fin 3, 0 < memberLengthSq T x' y' e := fun e ↦ by
    fin_cases e <;>
      simp only [memberLengthSq_apply, memberDx_apply, memberDy_apply, T, hx', hy', y] <;>
      norm_num
  have hinj : Function.Injective (compatMatrix T x y).mulVec :=
    threeBar_compat_inj T (fun _ ↦ rfl) (fun _ ↦ rfl)
      (Real.sqrt_pos.mpr (hLsq 0)) (Real.sqrt_pos.mpr (hLsq 1))
      (by simp [T, x]) (by simp [T, y]) (by simp [T, y])
  have hinj' : Function.Injective (compatMatrix T x' y').mulVec :=
    threeBar_compat_inj T (fun _ ↦ rfl) (fun _ ↦ rfl)
      (Real.sqrt_pos.mpr (hLsq' 0)) (Real.sqrt_pos.mpr (hLsq' 1))
      (by simp [T, hx']) (by simp [T, hy', y]) (by simp [T, hy', y])
  have hq : ∀ e : Fin 3, 0 < q e := fun _ ↦ zero_lt_one
  let u₀ : (Empty ⊕ Unit) × Fin 2 → ℝ := fun (_, d) ↦ if d = 0 then 1 else 2
  have hunscaled := threeBar_star_recalc T (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl hq hLsq hinj
    (u₀ := u₀) (load := load) (qt := q)
    (fun e ↦ by fin_cases e <;> simp [memberLengthSq_apply, T, x, y, q, u₀] <;> norm_num)
    (by simp [Fin.sum_univ_three, T, x, q, load]; norm_num)
    (by simp [Fin.sum_univ_three, T, y, q, load]; norm_num)
  let u'₀ : (Empty ⊕ Unit) × Fin 2 → ℝ := fun (_, d) ↦ if d = 0 then 11 / 10 else 49 / 20
  let qt'₀ : Fin 3 → ℝ := ![11 / 20, 49 / 40, 1 / 10]
  have hscaled := threeBar_star_recalc T (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl hq hLsq' hinj'
    (u₀ := u'₀) (load := load') (qt := qt'₀)
    (fun e ↦ by
      fin_cases e <;> simp [memberLengthSq_apply, T, hx', hy', y, q, qt'₀, u'₀] <;> norm_num)
    (by simp [Fin.sum_univ_three, qt'₀, T, hx', load', load, μx, sqrt_four]; norm_num)
    (by simp [Fin.sum_univ_three, qt'₀, T, hy', y, load', load, μy]; norm_num)
  refine ⟨hunscaled.1.isUnit, hscaled.1.isUnit, hunscaled.2, fun heq ↦ ?_⟩
  have h0 := congrFun (hscaled.2.symm.trans heq) 0
  norm_num [qt'₀, q] at h0

/-- **Erratum 1 and zero-`x`-load witness on a grounded two-bar V-truss**: on a grounded,
kinematically stable two-bar V-truss with `youngModulus = 210`, `refStress = 2`, `q = fun _ ↦ 1`,
and a purely vertical external load `load = fun (_, d) ↦ if d = 1 then 2 else 0`:
1. The recalculated force density `recalcForceDensity` (`Ñ_e / L_e`) equals `1 = q e`, whereas
   dividing the recalculated axial force by cross-sectional area `recalcAxialForce / memberArea`
   (`Ñ_e / A_e`) equals `2 ≠ 1` (Section 3, Step 4 discrepancy).
2. Even though no load is applied in the `x`-direction (`externalWorkX load u = 0`), the
   recalculated horizontal strain-energy component `complianceObjX T x q̃` equals `2 / 105 > 0`,
   strictly differing from `externalWorkX load u` (Section 3 remark). -/
theorem errata_recalc_div_area_ne_forceDensity :
    let T : TrussTopology Empty (Unit ⊕ Fin 2) (Fin 2) :=
      { startNode := fun _ ↦ Sum.inr (Sum.inl ())
        endNode := fun e ↦ Sum.inr (Sum.inr e)
        youngModulus := 210, refStress := 2 }
    let x : Empty ⊕ (Unit ⊕ Fin 2) → ℝ :=
      Sum.elim Empty.elim (Sum.elim (fun _ ↦ 1) ![0, 2])
    let y : Empty ⊕ (Unit ⊕ Fin 2) → ℝ :=
      Sum.elim Empty.elim (Sum.elim (fun _ ↦ 1) ![0, 0])
    let q : Fin 2 → ℝ := fun _ ↦ 1
    let load : (Empty ⊕ Unit) × Fin 2 → ℝ := fun (_, d) ↦ if d = 1 then 2 else 0
    let u := recalcDisp T x y q load
    let qtilde := recalcForceDensity T x y q load
    T.IsPhysical ∧ T.HasDistinctEndpoints ∧ IsGrounded T q ∧
      Function.Injective (compatMatrix T x y).mulVec ∧ (stiffnessMatrix T x y q).PosDef ∧
      (∀ e, qtilde e = 1) ∧
      (∀ e, recalcAxialForce T x y q load e / memberArea T x y q e = 2) ∧
      (∀ e, recalcAxialForce T x y q load e / memberArea T x y q e ≠ qtilde e) ∧
      externalWorkX load u = 0 ∧
      0 < complianceObjX T x qtilde ∧
      complianceObjX T x qtilde ≠ externalWorkX load u := by
  intro T x y q load u qtilde
  have hphys : T.IsPhysical := by simp [T]
  have hdist : T.HasDistinctEndpoints := fun _ ↦ by simp [T]
  have hground : IsGrounded T q := fun v ↦ v.elim
  have hstart : ∀ e : Fin 2, T.startNode e = Sum.inr (Sum.inl ()) := fun _ ↦ rfl
  have hend : ∀ e : Fin 2, T.endNode e = Sum.inr (Sum.inr e) := fun _ ↦ rfl
  have hdx0 : memberDx T x 0 = -1 := by simp [T, x]
  have hdx1 : memberDx T x 1 = 1 := by simp [T, x]; norm_num
  have hdy : ∀ e : Fin 2, memberDy T y e = -1 := fun e ↦ by
    fin_cases e <;> simp [T, y]
  have hL : ∀ e : Fin 2, 0 < memberLength T x y e := fun e ↦ by
    rw [memberLength_apply, Real.sqrt_pos]
    fin_cases e <;>
      simp only [memberLengthSq_apply, memberDx_apply, memberDy_apply, T, x, y] <;>
      norm_num
  have hL_eq : ∀ e : Fin 2, memberLength T x y e = Real.sqrt 2 := fun e ↦ by
    rw [memberLength_apply]
    congr 1
    fin_cases e <;>
      simp only [memberLengthSq_apply, memberDx_apply, memberDy_apply, T, x, y] <;>
      norm_num
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinj : Function.Injective (compatMatrix T x y).mulVec := by
    intro u₁ u₂ hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [compatMatrix_mulVec_apply, hstart, hend, extendDisp_inr_inr, extendDisp_inr_inl,
      zero_sub, memberDirCos_zero, memberDirCos_one, hdx0, hdx1, hdy, hL_eq, div_eq_mul_inv,
      neg_mul, mul_neg, neg_neg] at h0 h1
    have hx_eq := mul_left_cancel₀ (div_ne_zero two_ne_zero hs2)
      (by rw [div_eq_mul_inv]; linarith : (2 / Real.sqrt 2) * u₁ (Sum.inr (), 0) =
        (2 / Real.sqrt 2) * u₂ (Sum.inr (), 0))
    have hy_eq := mul_left_cancel₀ (div_ne_zero two_ne_zero hs2)
      (by rw [div_eq_mul_inv]; linarith : (2 / Real.sqrt 2) * u₁ (Sum.inr (), 1) =
        (2 / Real.sqrt 2) * u₂ (Sum.inr (), 1))
    ext ⟨v | ⟨⟩, d⟩
    · exact v.elim
    · fin_cases d <;> assumption
  have hpos := posDef_stiffnessMatrix hphys (fun _ ↦ one_ne_zero) hL hinj
  let u₀ : (Empty ⊕ Unit) × Fin 2 → ℝ := fun (_, d) ↦ if d = 0 then 0 else 2 / 105
  have hN : ∀ e : Fin 2, axialStiffness T x y q e * (compatMatrix T x y *ᵥ u₀) e = Real.sqrt 2 := by
    intro e
    rw [axialStiffness_eq_of_length_pos q (hL e), compatMatrix_mulVec_apply, hstart e, hend e,
      extendDisp_inr_inr, extendDisp_inr_inr, extendDisp_inr_inl, extendDisp_inr_inl, zero_sub,
      zero_sub, memberDirCos_zero, memberDirCos_one, hdy e, hL_eq e]
    simp only [T, q, u₀, ↓reduceIte, one_ne_zero, abs_one, mul_one]
    calc (210 : ℝ) / 2 * (memberDx T x e / Real.sqrt 2 * -0 + -1 / Real.sqrt 2 * -(2 / 105))
        = (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt 2 := by rw [hs2_sq]; ring
      _ = Real.sqrt 2 := mul_div_cancel_right₀ _ hs2
  have hKu₀ : stiffnessMatrix T x y q *ᵥ u₀ = load := by
    rw [stiffnessMatrix_mulVec_eq_compat_mulVec]
    ext ⟨v | v, d⟩
    · exact v.elim
    · obtain rfl : v = () := rfl
      have hne : ∀ e : Fin 2,
          (Sum.inr (Sum.inr e) : Empty ⊕ (Unit ⊕ Fin 2)) ≠ Sum.inr (Sum.inl ()) := fun _ ↦ by
        simp
      have hcomp0 : ∀ e : Fin 2,
          compatMatrix T x y e (Sum.inr (), 0) = -(memberDx T x e / memberLength T x y e) := by
        intro e
        rw [compatMatrix_apply, hstart, hend, memberDirCos_zero]
        simp only [kinToNode_inr, hne e, ↓reduceIte]
        ring
      have hcomp1 : ∀ e : Fin 2,
          compatMatrix T x y e (Sum.inr (), 1) = -(memberDy T y e / memberLength T x y e) := by
        intro e
        rw [compatMatrix_apply, hstart, hend, memberDirCos_one]
        simp only [kinToNode_inr, hne e, ↓reduceIte]
        ring
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        Matrix.transpose_apply]
      fin_cases d
      · simp only [Fin.zero_eta]
        rw [hcomp0 0, hcomp0 1, hN 0, hN 1, hdx0, hdx1, hL_eq 0, hL_eq 1]
        simp [load]
      · simp only [Fin.mk_one]
        rw [hcomp1 0, hcomp1 1, hN 0, hN 1, hdy 0, hdy 1, hL_eq 0, hL_eq 1]
        simp only [load, ↓reduceIte]
        calc -(-1 / Real.sqrt 2) * Real.sqrt 2 + -(-1 / Real.sqrt 2) * Real.sqrt 2
            = 2 * (Real.sqrt 2 / Real.sqrt 2) := by ring
          _ = 2 := by rw [div_self hs2, mul_one]
  have hu : u = u₀ := recalcDisp_eq_of_stiffnessMatrix_mulVec hpos.isUnit hKu₀
  have hN_eq : ∀ e : Fin 2, recalcAxialForce T x y q load e = Real.sqrt 2 := fun e ↦ by
    rw [recalcAxialForce_apply]
    change axialStiffness T x y q e * (compatMatrix T x y *ᵥ u) e = Real.sqrt 2
    rw [hu, hN e]
  have hqtilde : ∀ e : Fin 2, qtilde e = 1 := fun e ↦ by
    change recalcAxialForce T x y q load e / memberLength T x y e = 1
    rw [hN_eq e, hL_eq e, div_self hs2]
  have harea : ∀ e : Fin 2, recalcAxialForce T x y q load e / memberArea T x y q e = 2 := fun e ↦ by
    rw [hN_eq e, memberArea_apply, hL_eq e]
    simp only [T, q, abs_one, mul_one]
    field_simp [hs2]
  have hworkX : externalWorkX load u = 0 :=
    externalWorkX_eq_zero_of_verticalLoad (fun _ ↦ by simp [load]) u
  have hcompX : complianceObjX T x qtilde = 2 / 105 := by
    rw [complianceObjX_apply, Fin.sum_univ_two, hqtilde 0, hqtilde 1, hdx0, hdx1]
    simp only [T, abs_one]
    norm_num
  have hcompX_pos : 0 < complianceObjX T x qtilde := by
    rw [hcompX]
    norm_num
  refine ⟨hphys, hdist, hground, hinj, hpos, hqtilde, harea, ?_, hworkX, hcompX_pos, ?_⟩
  · intro e
    rw [hqtilde e, harea e]
    norm_num
  · rw [hcompX, hworkX]
    norm_num

end Witnesses

end Papers.arxiv_2307_16473
