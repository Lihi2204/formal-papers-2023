module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Pierre, Guy Vallet, "A mathematical
   model of marine mucilage, the case of the liga on the Basque coast", arXiv:2301.03476 (v1),
   https://arxiv.org/abs/2301.03476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2301_03476.Stability
public import Papers.arxiv_2301_03476.Thresholds

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Sensitivity Linear Variational ODE, Lemma 9, and Main Theorem (`arXiv:2301.03476v1`)

Carathéodory well-posedness of the parameter-sensitivity linear variational ODE `\eqref{ODENabla}`,
the Murat–Trombetti and Fubini weak-gradient identification of $\nabla_A X(\cdot, A)$
(Lemma 9), the combined statement of Theorem 1
(`\label{theo:main-result}`, parts 1–4), and a joint Table 2 intended-domain non-vacuity witness
for Charles Pierre and Guy Vallet, *A mathematical model of marine mucilage, the case of the liga
on the Basque coast* (`arXiv:2301.03476v1`, 2023-01-09, `hal_2023_01.tex`), proved under standard
Lean axioms.

## Source correspondence (`arXiv:2301.03476v1`, `hal_2023_01.tex`)

- **Section 4.3, `\eqref{ODENabla}`** (lines 1434–1452): `SensitivitySpace`, `sensLinOp`,
  `sensForcing`, `sensField`, `IsSensitivityODESolutionOn`, `isCaratheodoryLipschitzOn_sensField`,
  `sensitivitySol`, `isSensitivityODESolutionOn_sensitivitySol`,
  `eqOn_sensitivitySol_of_isSensitivityODESolutionOn`.
- **Section 4.3, Lemma 9** (`\label{lem:differentiabilite}`, lines 1453–1457):
  `existsUnique_sensitivityODESolutionOn`, `gradient_constParamSliceW1inf_ae_eq`,
  `ae_fderiv_constParamSol_eq_sensitivitySol`,
  `ae_ae_fderiv_timeSpaceCyl_constParamSol_eq_sensitivitySol`.
- **Section 4, Theorem 1** (`\label{theo:main-result}`, lines 734–785):
  `theorem_one_parts_1_to_3`, `theorem_one_part_4`, `main_result`.
- **Section 5.1, Table 2** (`\label{tab:medel-param}`, lines 1585–1625, 1790):
  `nonVacuity_table2_main_result`.
-/

public section

namespace Papers.arxiv_2301_03476

open Filter Function intervalIntegral MeasureTheory Metric ODE PaperLib.Analysis Real Set
  TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ## 1. Carathéodory Linear Variational ODE `\eqref{ODENabla}` -/

section SensitivityODE

/-- Operator space $\mathcal{L}(\mathbb{R}^{15}, \mathbb{R}^6)$ for the parameter sensitivity
matrix $\nabla_A X(t, A)$. -/
abbrev SensitivitySpace : Type :=
  EuclideanSpace ℝ (Fin 15) →L[ℝ] EuclideanSpace ℝ (Fin 6)

/-- Linear operator $Y \mapsto D_X F(X(t, A), A) \circ Y$ on `SensitivitySpace`. -/
noncomputable def sensLinOp (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) : SensitivitySpace →L[ℝ] SensitivitySpace :=
  ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 15)) (EuclideanSpace ℝ (Fin 6))
    (EuclideanSpace ℝ (Fin 6))
    (jacobianX M (trajectoryBound T M X₀) (constParamSol X₀ A t) A)

theorem sensLinOp_def (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) :
    sensLinOp X₀ M T A t = ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 15))
      (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))
      (jacobianX M (trajectoryBound T M X₀) (constParamSol X₀ A t) A) := by rfl

@[simp] theorem sensLinOp_apply (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) (Y : SensitivitySpace) :
    sensLinOp X₀ M T A t Y =
      (jacobianX M (trajectoryBound T M X₀) (constParamSol X₀ A t) A).comp Y := by rfl

/-- Inhomogeneous forcing term $D_A F(X(t, A), A) \in \mathcal{L}(\mathbb{R}^{15},
\mathbb{R}^6)$ in `\eqref{ODENabla}`. -/
noncomputable def sensForcing (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) : SensitivitySpace :=
  jacobianA M (trajectoryBound T M X₀) (constParamSol X₀ A t) A

theorem sensForcing_def (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) :
    sensForcing X₀ M T A t =
      jacobianA M (trajectoryBound T M X₀) (constParamSol X₀ A t) A := by rfl

/-- Affine-linear Carathéodory right-hand side
$(t, Y) \mapsto D_X F(X(t, A), A) \circ Y + D_A F(X(t, A), A)$ of `\eqref{ODENabla}`. -/
noncomputable def sensField (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) (Y : SensitivitySpace) : SensitivitySpace :=
  sensLinOp X₀ M T A t Y + sensForcing X₀ M T A t

theorem sensField_def (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) (Y : SensitivitySpace) :
    sensField X₀ M T A t Y = sensLinOp X₀ M T A t Y + sensForcing X₀ M T A t := by rfl

/-- Absolutely continuous solution predicate on `[0, T]` for the sensitivity ODE
$Y'(t) = D_X F(X(t, A), A) \circ Y(t) + D_A F(X(t, A), A)$ with initial datum $Y(0) = Y_0$. -/
def IsSensitivityODESolutionOn (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (Y₀ : SensitivitySpace)
    (Y : ℝ → SensitivitySpace) : Prop :=
  0 ≤ T ∧ Y 0 = Y₀ ∧ AbsolutelyContinuousOnInterval Y 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt Y (sensField X₀ M T A t (Y t)) t

theorem isSensitivityODESolutionOn_def (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (Y₀ : SensitivitySpace) (Y : ℝ → SensitivitySpace) :
    IsSensitivityODESolutionOn X₀ M T A Y₀ Y = (0 ≤ T ∧ Y 0 = Y₀ ∧
      AbsolutelyContinuousOnInterval Y 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt Y (sensField X₀ M T A t (Y t)) t) := by rfl

theorem isSensitivityODESolutionOn_iff {X₀ : EuclideanSpace ℝ (Fin 6)} {M T : ℝ}
    {A : EuclideanSpace ℝ (Fin 15)} {Y₀ : SensitivitySpace} {Y : ℝ → SensitivitySpace} :
    IsSensitivityODESolutionOn X₀ M T A Y₀ Y ↔ 0 ≤ T ∧ Y 0 = Y₀ ∧
      AbsolutelyContinuousOnInterval Y 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt Y (sensField X₀ M T A t (Y t)) t := Iff.rfl

private lemma isFiniteMeasure_Icc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc a b)) :=
  isFiniteMeasure_restrict.2 (Metric.isBounded_Icc a b).measure_lt_top.ne

/-- $L^1$-Carathéodory–Lipschitz property on `[0, T]` for the linear variational vector field
`sensField X₀ M T A` whenever $1 < M$, $0 \le T$, and $A \in \overline{\mathcal{A}}$. -/
theorem isCaratheodoryLipschitzOn_sensField {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {A : EuclideanSpace ℝ (Fin 15)}
    (hA : A ∈ closedParamBox M) :
    ODE.IsCaratheodoryLipschitzOn (sensField X₀ M T A) 0 T (fun t ↦ ‖sensLinOp X₀ M T A t‖) := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := isFiniteMeasure_Icc 0 T
  set K := trajectoryBound T M X₀
  have hK : 1 / M ≤ K := inv_bound_le_trajectoryBound hM T X₀
  obtain ⟨C, hC⟩ := exists_norm_jacobian_le hM hK
  have hX_cont : ContinuousOn (constParamSol X₀ A) (Icc 0 T) :=
    ((isPosPartSolutionGlobal_constParamSol hM hA X₀).on hT).continuousOn
  have hpair_meas : AEMeasurable (fun t ↦ (constParamSol X₀ A t, A))
      (volume.restrict (Icc (0 : ℝ) T)) :=
    (hX_cont.prodMk continuousOn_const).aemeasurable measurableSet_Icc
  have hcomp_cont := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 15))
    (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))).continuous
  have hlin_meas : AEStronglyMeasurable (sensLinOp X₀ M T A) (volume.restrict (Icc 0 T)) :=
    ((hcomp_cont.measurable.comp (measurable_uncurry_jacobianX hM hK)).comp_aemeasurable
      hpair_meas).aestronglyMeasurable
  have hforc_meas : AEStronglyMeasurable (sensForcing X₀ M T A) (volume.restrict (Icc 0 T)) :=
    ((measurable_uncurry_jacobianA hM hK).comp_aemeasurable hpair_meas).aestronglyMeasurable
  have hlin_bound : ∀ t, ‖sensLinOp X₀ M T A t‖ ≤ C := fun t ↦ by
    have h1 := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 15))
      (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))).le_opNorm
      (jacobianX M K (constParamSol X₀ A t) A)
    have h2 : ‖ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 15))
        (EuclideanSpace ℝ (Fin 6)) (EuclideanSpace ℝ (Fin 6))‖ ≤ 1 :=
      ContinuousLinearMap.norm_compL_le _ _ _ _
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using (hC (constParamSol X₀ A t) A).1))
  have hlin_int : IntegrableOn (fun t ↦ ‖sensLinOp X₀ M T A t‖) (Icc 0 T) :=
    (memLp_top_of_bound hlin_meas.norm C (Eventually.of_forall fun t ↦ by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hlin_bound t)).integrable le_top
  have hforc_int : IntegrableOn (sensForcing X₀ M T A) (Icc 0 T) :=
    (memLp_top_of_bound hforc_meas C (Eventually.of_forall fun t ↦
      (hC (constParamSol X₀ A t) A).2)).integrable le_top
  exact ODE.isCaratheodoryLipschitzOn_linear hT hlin_meas hlin_int hforc_int

/-- Canonical Carathéodory solution `t ↦ sensitivitySol X₀ M T A t` of `\eqref{ODENabla}` on
`[0, T]` with initial value `0`, extended by `0` outside valid parameters. -/
noncomputable def sensitivitySol (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) : SensitivitySpace :=
  @dite _ (1 < M ∧ 0 ≤ T ∧ A ∈ closedParamBox M) (Classical.propDecidable _)
    (fun h ↦ (isCaratheodoryLipschitzOn_sensField h.1 h.2.1 X₀ h.2.2).forwardSol 0 t)
    (fun _ ↦ 0)

theorem sensitivitySol_def (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) :
    sensitivitySol X₀ M T A =
      @dite _ (1 < M ∧ 0 ≤ T ∧ A ∈ closedParamBox M) (Classical.propDecidable _)
        (fun h ↦ (isCaratheodoryLipschitzOn_sensField h.1 h.2.1 X₀ h.2.2).forwardSol 0)
        (fun _ ↦ fun _ ↦ 0) := by
  ext t; simp only [sensitivitySol]; split_ifs <;> rfl

/-- Initial condition `sensitivitySol X₀ M T A 0 = 0`. -/
@[simp] theorem sensitivitySol_zero (X₀ : EuclideanSpace ℝ (Fin 6)) (M T : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) : sensitivitySol X₀ M T A 0 = 0 := by
  rw [sensitivitySol]; split_ifs with h
  · exact (isCaratheodoryLipschitzOn_sensField h.1 h.2.1 X₀ h.2.2).forwardSol_initial 0
  · rfl

/-- Continuity of `t ↦ sensitivitySol X₀ M T A t` on `[0, T]`. -/
theorem continuousOn_sensitivitySol {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M) :
    ContinuousOn (sensitivitySol X₀ M T A) (Icc 0 T) := by
  rw [sensitivitySol_def, dite_eq_left ⟨hM, hT, hA⟩]
  exact (isCaratheodoryLipschitzOn_sensField hM hT X₀ hA).continuousOn_forwardSol 0

/-- Picard integral identity for `sensitivitySol` on `[0, T]`. -/
theorem sensitivitySol_eq_integral {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    sensitivitySol X₀ M T A t =
      ∫ s in (0 : ℝ)..t, sensField X₀ M T A s (sensitivitySol X₀ M T A s) := by
  have heq : EqOn (sensitivitySol X₀ M T A)
      ((isCaratheodoryLipschitzOn_sensField hM hT X₀ hA).forwardSol 0) (Icc 0 T) := fun s _ ↦ by
    rw [sensitivitySol_def, dite_eq_left ⟨hM, hT, hA⟩]
  have hpic := (isCaratheodoryLipschitzOn_sensField hM hT X₀ hA).forwardSol_eq_add_intervalIntegral
    0 t ht
  rw [heq ht, hpic, zero_add]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [heq (uIcc_subset_Icc (left_mem_Icc.mpr hT) ht hs)]

/-- `sensitivitySol X₀ M T A` solves the linear variational ODE `\eqref{ODENabla}` on `[0, T]`
with zero initial value. -/
theorem isSensitivityODESolutionOn_sensitivitySol {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M) :
    IsSensitivityODESolutionOn X₀ M T A 0 (sensitivitySol X₀ M T A) := by
  have heq : sensitivitySol X₀ M T A =
      (isCaratheodoryLipschitzOn_sensField hM hT X₀ hA).forwardSol 0 := by
    rw [sensitivitySol_def, dite_eq_left ⟨hM, hT, hA⟩]
  rw [heq]
  exact ⟨hT, (isCaratheodoryLipschitzOn_sensField hM hT X₀ hA).forwardSol_initial 0,
    (isCaratheodoryLipschitzOn_sensField hM hT X₀ hA).absolutelyContinuousOnInterval_forwardSol 0,
    (isCaratheodoryLipschitzOn_sensField hM hT X₀ hA).ae_hasDerivAt_forwardSol 0⟩

/-- Uniqueness on `[0, T]` of absolutely continuous solutions to `\eqref{ODENabla}` with initial
value `0`. -/
theorem eqOn_sensitivitySol_of_isSensitivityODESolutionOn {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    {Y : ℝ → SensitivitySpace} (hY : IsSensitivityODESolutionOn X₀ M T A 0 Y) :
    EqOn Y (sensitivitySol X₀ M T A) (Icc 0 T) := by
  have hcar := isCaratheodoryLipschitzOn_sensField hM hT X₀ hA
  have hY_cont : ContinuousOn Y (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hY.2.2.1.continuousOn
  have hpic := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT (hcar.integrableOn_comp hY_cont)).mp ⟨hY.2.2.1, hY.2.2.2⟩
  have hsub := hcar.eqOn_forwardSol_of_eq_add_intervalIntegral hY_cont
    (fun t ht ↦ by simpa only [hY.2.1] using hpic t ht)
  intro t ht
  rw [sensitivitySol_def, dite_eq_left ⟨hM, hT, hA⟩]
  exact hsub ht

/-- Existence and uniqueness on `[0, T]` for the sensitivity ODE `\eqref{ODENabla}` with zero
initial value for every $A \in \overline{\mathcal{A}}$. -/
theorem existsUnique_sensitivityODESolutionOn {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M) :
    ∃ Y : ℝ → SensitivitySpace, IsSensitivityODESolutionOn X₀ M T A 0 Y ∧
      ∀ Z : ℝ → SensitivitySpace, IsSensitivityODESolutionOn X₀ M T A 0 Z →
        EqOn Z Y (Icc 0 T) :=
  ⟨sensitivitySol X₀ M T A, isSensitivityODESolutionOn_sensitivitySol hM hT X₀ hA,
    fun _ hZ ↦ eqOn_sensitivitySol_of_isSensitivityODESolutionOn hM hT X₀ hA hZ⟩

end SensitivityODE

/-! ## 2. Murat–Trombetti and Fubini Identification -/

section Lemma9Identification

private noncomputable def rowDualL (k : Fin 6) :
    SensitivitySpace →L[ℝ] EuclideanSpace ℝ (Fin 15) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 15))).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 15)) (EuclideanSpace ℝ (Fin 6)) ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) k))

private lemma rowDualL_apply (k : Fin 6) (T : SensitivitySpace) :
    rowDualL k T = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 15))).symm
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp T) := by rfl

private lemma norm_rowDualL_le (k : Fin 6) : ‖rowDualL k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
  rw [one_mul, rowDualL_apply, LinearIsometryEquiv.norm_map]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) k‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa only [one_mul, PiLp.proj_apply, Real.norm_eq_abs] using PiLp.norm_apply_le v k
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg T)).trans (by rw [one_mul])

private noncomputable def colToSensL (k : Fin 6) :
    EuclideanSpace ℝ (Fin 15) →L[ℝ] SensitivitySpace :=
  ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 15))
    (EuclideanSpace ℝ (Fin 6))).flip (EuclideanSpace.single k (1 : ℝ))).comp
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 15))).toContinuousLinearMap

private lemma colToSensL_apply (k : Fin 6) (w : EuclideanSpace ℝ (Fin 15)) :
    colToSensL k w = ContinuousLinearMap.smulRight
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 15)) w)
      (EuclideanSpace.single k (1 : ℝ)) := by rfl

private lemma sum_colToSensL_rowDualL (T : SensitivitySpace) :
    ∑ k : Fin 6, colToSensL k (rowDualL k T) = T := by
  ext v j
  simp only [colToSensL_apply, rowDualL_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]
  change (EuclideanSpace.proj (𝕜 := ℝ) j)
    (∑ k : Fin 6, (T v k) • EuclideanSpace.single k (1 : ℝ)) = T v j
  rw [map_sum]
  simp [PiLp.single_apply]

private lemma rowDualL_sum_colToSensL (k : Fin 6) (w : Fin 6 → EuclideanSpace ℝ (Fin 15)) :
    rowDualL k (∑ j : Fin 6, colToSensL j (w j)) = w k := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 15))).injective
  ext v
  simp only [rowDualL_apply, colToSensL_apply, LinearIsometryEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, map_sum, map_smul, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma ae_Icc_of_ae_Ioo {p : ℝ → Prop} {a b : ℝ}
    (h : ∀ᵐ s ∂volume.restrict (Ioo a b), p s) :
    ∀ᵐ s ∂volume.restrict (Icc a b), p s := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne_a : ∀ᵐ s : ℝ, s ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h, hne_a, hne_b] with s hs hsa hsb hsI
  exact hs ⟨hsI.1.lt_of_ne' hsa, hsI.2.lt_of_ne hsb⟩

/-- For any $1 < M$, $0 \le T$, and $X_0 \in \mathbb{R}^6$, for every $t \in [0, T]$ and
$k : \mathrm{Fin}\ 6$, the `k`-th row weak gradient
`W1p.gradient (constParamSliceW1inf X₀ hM hT t k)` equals the Riesz dual of
`(proj k).comp (sensitivitySol X₀ M T A t)` for almost every $A \in \mathcal{A}$, and for a.e.
$A \in \mathcal{A}$ the parameter-slice Fréchet derivative equals `sensitivitySol X₀ M T A` a.e.
on `(0, T)`. -/
private theorem sensitivitySol_sobolev_bridge {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) :
    (∀ t ∈ Icc 0 T, ∀ k : Fin 6,
      W1p.gradient (constParamSliceW1inf X₀ hM hT t k)
        =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M)]
      fun A ↦ rowDualL k (sensitivitySol X₀ M T A t)) ∧
    (∀ᵐ A ∂(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M),
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (fderiv ℝ (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15)) ↦
          constParamSol X₀ (WithLp.ofLp q).2 (WithLp.ofLp q).1)
          (WithLp.toLp 2 (t, A))).comp (Sobolev.spaceInrL (EuclideanSpace ℝ (Fin 15))) =
        sensitivitySol X₀ M T A t) := by
  let E15 := EuclideanSpace ℝ (Fin 15)
  let E6 := EuclideanSpace ℝ (Fin 6)
  let ECyl := WithLp 2 (ℝ × E15)
  let Q : Opens ECyl := Sobolev.timeSpaceCyl 0 T (paramBox M)
  let K : ℝ := trajectoryBound T M X₀
  have hK : 1 / M ≤ K := inv_bound_le_trajectoryBound hM T X₀
  have hQ_bdd : Bornology.IsBounded (paramBox M : Set E15) := isBounded_paramBox M
  let Ku : ℝ≥0 := constFieldBound T M X₀ + constSolParamLipConst T M X₀
  let Kv : ℝ≥0 := dtConstSolTimeLipConst T M X₀ + dtConstSolParamLipConst T M X₀
  let uXCyl : ECyl → E6 := fun p ↦ constParamSol X₀ (WithLp.ofLp p).2 (WithLp.ofLp p).1
  have huXCyl_lip : LipschitzOnWith Ku uXCyl Q :=
    lipschitzOnWith_constParamSol_timeSpaceCyl hM hT X₀
  have hvCyl_lip : LipschitzOnWith Kv
      (fun p : ECyl ↦ dtConstParamSol X₀ (WithLp.ofLp p).1 (WithLp.ofLp p).2) Q :=
    lipschitzOnWith_dtConstParamSol_timeSpaceCyl hM hT X₀
  let JCyl : ℝ → E15 → SensitivitySpace := fun t A ↦
    (Q : Set ECyl).indicator
      (fun q ↦ (fderiv ℝ uXCyl q).comp (Sobolev.spaceInrL E15)) (WithLp.toLp 2 (t, A))
  have hJCyl_meas : Measurable (Function.uncurry JCyl) := by
    have hm1 : Measurable (fun q : ECyl ↦ (fderiv ℝ uXCyl q).comp (Sobolev.spaceInrL E15)) :=
      (((ContinuousLinearMap.compL ℝ E15 ECyl E6).flip
        (Sobolev.spaceInrL E15)).continuous.measurable).comp (measurable_fderiv ℝ uXCyl)
    exact (hm1.indicator Q.isOpen.measurableSet).comp
      (WithLp.prod_continuous_toLp 2 ℝ E15).measurable
  have hJCyl_bound : ∀ t A, ‖JCyl t A‖ ≤ Ku := fun t A ↦ by
    dsimp only [JCyl]
    by_cases hq : WithLp.toLp 2 (t, A) ∈ (Q : Set ECyl)
    · rw [indicator_of_mem hq]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hfd := norm_fderiv_le_of_lipschitzOn ℝ (Q.isOpen.mem_nhds hq) huXCyl_lip
      exact (mul_le_mul hfd (Sobolev.norm_spaceInrL_le E15) (norm_nonneg _)
        (NNReal.coe_nonneg _)).trans (by rw [mul_one])
    · rw [indicator_of_notMem hq, norm_zero]; exact NNReal.coe_nonneg Ku
  obtain ⟨CJ, hCJ⟩ := exists_norm_jacobian_le hM hK
  let rhsOp : ℝ → E15 → SensitivitySpace := fun t A ↦
    (jacobianX M K (constParamSol X₀ A t) A).comp (JCyl t A) +
      jacobianA M K (constParamSol X₀ A t) A
  let gRow (k : Fin 6) (t : ℝ) (A : E15) : E15 := rowDualL k (rhsOp t A)
  have hrhs_bound : ∀ t A, ‖rhsOp t A‖ ≤ CJ * Ku + CJ := fun t A ↦
    (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hCJ _ _).1 (hJCyl_bound t A) (norm_nonneg _) (NNReal.coe_nonneg _)))
      (hCJ _ _).2)
  have hg_bound (k : Fin 6) : ∀ t ∈ Icc 0 T, ∀ A ∈ (paramBox M : Set E15),
      ‖gRow k t A‖ ≤ (CJ * Ku + CJ : ℝ≥0) := fun t _ A _ ↦
    ((rowDualL k).le_opNorm _).trans ((mul_le_mul (norm_rowDualL_le k) (hrhs_bound t A)
      (norm_nonneg _) zero_le_one).trans (by rw [one_mul]; push_cast; rfl))
  have hu_cont_set : ContinuousOn (fun p : ℝ × E15 ↦ constParamSol X₀ p.2 p.1)
      (Icc 0 T ×ˢ (paramBox M : Set E15)) := by
    have hlip := Sobolev.lipschitzOnWith_uncurry_withLp (E := E15) (F := E6)
      (Kt := constFieldBound T M X₀) (Kx := constSolParamLipConst T M X₀)
      (sT := Icc 0 T) (sE := paramBox M) (u := fun t A ↦ constParamSol X₀ A t)
      fun _ ht s hs A hA _ hB ↦ (dist_triangle _ (constParamSol X₀ A s) _).trans
        (add_le_add (dist_constParamSol_time_le hM hT (paramBox_subset_closedParamBox M hA) X₀
          hs ht) (dist_constParamSol_param_le hM hT (paramBox_subset_closedParamBox M hA)
            (paramBox_subset_closedParamBox M hB) X₀ hs))
    exact hlip.continuousOn.comp (WithLp.prod_continuous_toLp 2 ℝ E15).continuousOn
      fun p hp ↦ ⟨hp.1, hp.2⟩
  have hcomp_m : Measurable (fun q : (E6 →L[ℝ] E6) × SensitivitySpace ↦ q.1.comp q.2) :=
    (((ContinuousLinearMap.compL ℝ E15 E6 E6).continuous.comp continuous_fst).clm_apply
      continuous_snd).measurable
  have hrhs_prod_meas : AEStronglyMeasurable (Function.uncurry rhsOp)
      ((volume.restrict (Icc 0 T)).prod ((volume : Measure E15).restrict (paramBox M))) := by
    rw [Measure.prod_restrict]
    have hpair : AEMeasurable (fun p : ℝ × E15 ↦ (constParamSol X₀ p.2 p.1, p.2))
        (volume.restrict (Icc 0 T ×ˢ (paramBox M : Set E15))) :=
      (hu_cont_set.prodMk continuousOn_snd).aemeasurable
        (measurableSet_Icc.prod (paramBox M).isOpen.measurableSet)
    have hJX : AEMeasurable (fun p : ℝ × E15 ↦ jacobianX M K (constParamSol X₀ p.2 p.1) p.2)
        (volume.restrict (Icc 0 T ×ˢ (paramBox M : Set E15))) :=
      (measurable_uncurry_jacobianX hM hK).comp_aemeasurable hpair
    have hJA : AEMeasurable (fun p : ℝ × E15 ↦ jacobianA M K (constParamSol X₀ p.2 p.1) p.2)
        (volume.restrict (Icc 0 T ×ˢ (paramBox M : Set E15))) :=
      (measurable_uncurry_jacobianA hM hK).comp_aemeasurable hpair
    have hterm1 : AEMeasurable (fun p : ℝ × E15 ↦
        (jacobianX M K (constParamSol X₀ p.2 p.1) p.2).comp (JCyl p.1 p.2))
        (volume.restrict (Icc 0 T ×ˢ (paramBox M : Set E15))) :=
      hcomp_m.comp_aemeasurable (hJX.prodMk hJCyl_meas.aemeasurable)
    exact (hterm1.add hJA).aestronglyMeasurable
  have hg_meas (k : Fin 6) : AEStronglyMeasurable (Function.uncurry (gRow k))
      ((volume.restrict (Icc 0 T)).prod ((volume : Measure E15).restrict (paramBox M))) :=
    (rowDualL k).continuous.comp_aestronglyMeasurable hrhs_prod_meas
  have hrhs_slice_meas : ∀ A ∈ paramBox M, AEStronglyMeasurable (fun t ↦ rhsOp t A)
      (volume.restrict (Icc 0 T)) := fun A hA ↦ by
    have hX_cont : ContinuousOn (constParamSol X₀ A) (Icc 0 T) :=
      ((isPosPartSolutionGlobal_constParamSol hM (paramBox_subset_closedParamBox M hA) X₀).on
        hT).continuousOn
    have hpair : AEMeasurable (fun t : ℝ ↦ (constParamSol X₀ A t, A))
        (volume.restrict (Icc 0 T)) :=
      (hX_cont.prodMk continuousOn_const).aemeasurable measurableSet_Icc
    have hJX := (measurable_uncurry_jacobianX hM hK).comp_aemeasurable hpair
    have hJA := (measurable_uncurry_jacobianA hM hK).comp_aemeasurable hpair
    have hJ : AEMeasurable (fun t ↦ JCyl t A) (volume.restrict (Icc 0 T)) :=
      (hJCyl_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
    exact ((hcomp_m.comp_aemeasurable (hJX.prodMk hJ)).add hJA).aestronglyMeasurable
  have hu_lip (k : Fin 6) : ∀ t ∈ Icc 0 T, LipschitzOnWith (constSolParamLipConst T M X₀)
      (fun A ↦ constParamSol X₀ A t k) (paramBox M) := fun t ht ↦
    ((lipschitzOnWith_constParamSol_param hM hT X₀ ht).mono
      (paramBox_subset_closedParamBox M)).euclidean_coord k
  have hv_lip (k : Fin 6) : ∀ t ∈ Icc 0 T, LipschitzOnWith (dtConstSolParamLipConst T M X₀)
      (fun A ↦ dtConstParamSol X₀ t A k) (paramBox M) := fun t ht ↦
    (LipschitzOnWith.of_dist_le_mul fun _ hA _ hB ↦
      dist_dtConstParamSol_param_le hM hT (paramBox_subset_closedParamBox M hA)
        (paramBox_subset_closedParamBox M hB) X₀ ht).euclidean_coord k
  have hv_cont_set : ContinuousOn (fun p : ℝ × E15 ↦ dtConstParamSol X₀ p.1 p.2)
      (Icc 0 T ×ˢ (paramBox M : Set E15)) := by
    have hlip := Sobolev.lipschitzOnWith_uncurry_withLp (E := E15) (F := E6)
      (Kt := dtConstSolTimeLipConst T M X₀) (Kx := dtConstSolParamLipConst T M X₀)
      (sT := Icc 0 T) (sE := paramBox M) (u := dtConstParamSol X₀)
      fun _ ht s hs A hA _ hB ↦ (dist_triangle _ (dtConstParamSol X₀ s A) _).trans
        (add_le_add (dist_dtConstParamSol_time_le hM hT (paramBox_subset_closedParamBox M hA) X₀
          hs ht) (dist_dtConstParamSol_param_le hM hT (paramBox_subset_closedParamBox M hA)
            (paramBox_subset_closedParamBox M hB) X₀ hs))
    exact hlip.continuousOn.comp (WithLp.prod_continuous_toLp 2 ℝ E15).continuousOn
      fun p hp ↦ ⟨hp.1, hp.2⟩
  have hu_cont (k : Fin 6) : ContinuousOn
      (Function.uncurry fun t (A : E15) ↦ constParamSol X₀ A t k)
      (Icc 0 T ×ˢ (paramBox M : Set E15)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hu_cont_set
  have hv_cont (k : Fin 6) : ContinuousOn
      (Function.uncurry fun t (A : E15) ↦ dtConstParamSol X₀ t A k)
      (Icc 0 T ×ˢ (paramBox M : Set E15)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn hv_cont_set
  have hderiv (k : Fin 6) : ∀ t ∈ Ioo 0 T, ∀ A ∈ (paramBox M : Set E15),
      HasDerivAt (fun s ↦ constParamSol X₀ A s k) (dtConstParamSol X₀ t A k) t :=
    fun t ht A hA ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_constParamSol hM (paramBox_subset_closedParamBox M hA) X₀ hT ht)
  have hinit_fderiv (k : Fin 6) (A : E15) :
      fderiv ℝ (fun B : E15 ↦ constParamSol X₀ B 0 k) A = 0 := by
    rw [show (fun B : E15 ↦ constParamSol X₀ B 0 k) = Function.const E15 (X₀ k) from
      funext fun _ ↦ by simp]
    exact fderiv_const_apply (X₀ k)
  have hpair_lip : LipschitzOnWith (Ku + 1)
      (fun q : ECyl ↦ WithLp.toLp 2 (uXCyl q, Sobolev.spaceProjL E15 q)) Q := by
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [dist_eq_norm, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    have hsub : WithLp.toLp 2 (uXCyl p, Sobolev.spaceProjL E15 p) -
          WithLp.toLp 2 (uXCyl q, Sobolev.spaceProjL E15 q) =
        WithLp.toLp 2 (uXCyl p - uXCyl q, Sobolev.spaceProjL E15 (p - q)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E6 E15).injective (Prod.ext rfl (by
        change Sobolev.spaceProjL E15 p - Sobolev.spaceProjL E15 q = Sobolev.spaceProjL E15 (p - q)
        exact (map_sub (Sobolev.spaceProjL E15) p q).symm))
    have hnorm_le : ∀ (a : E6) (b : E15), ‖WithLp.toLp 2 (a, b)‖ ≤ ‖a‖ + ‖b‖ := fun a b ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]; nlinarith [norm_nonneg a, norm_nonneg b]
    rw [hsub]
    have h1 : ‖uXCyl p - uXCyl q‖ ≤ (Ku : ℝ) * dist p q := by
      rw [← dist_eq_norm]; exact huXCyl_lip.dist_le_mul p hp q hq
    have h2 : ‖Sobolev.spaceProjL E15 (p - q)‖ ≤ dist p q :=
      (((Sobolev.spaceProjL E15).le_opNorm (p - q)).trans (mul_le_mul_of_nonneg_right
        (Sobolev.norm_spaceProjL_le E15) (norm_nonneg _))).trans (by rw [one_mul, dist_eq_norm])
    exact (hnorm_le _ _).trans (add_le_add h1 h2)
  have hg_weak (k : Fin 6) : ∀ᵐ s ∂volume.restrict (Ioo 0 T), ∀ hs : s ∈ Icc 0 T,
      W1p.gradient (W1p.ofLipschitzOnWith (μ := volume) (Ω := paramBox M) (p := ⊤)
        hQ_bdd (hv_lip k s hs)) =ᵐ[(volume : Measure E15).restrict (paramBox M)] gRow k s := by
    refine Sobolev.ae_gradient_ofLipschitzOnWith_eq_of_timeSpaceCyl hQ_bdd (hv_lip k)
      (hvCyl_lip.euclidean_coord k) ?_
    have hmt := ae_fderiv_clampedConstField_comp (Ω := Q) hM hK hpair_lip k
    filter_upwards [hmt, ae_restrict_mem Q.isOpen.measurableSet] with q hfd hq
    have heq_nhds : (fun r : ECyl ↦ dtConstParamSol X₀ (WithLp.ofLp r).1 (WithLp.ofLp r).2 k)
        =ᶠ[𝓝 q] fun r : ECyl ↦ clampedConstField M K
          (WithLp.toLp 2 (uXCyl r, Sobolev.spaceProjL E15 r)) k := by
      filter_upwards [Q.isOpen.mem_nhds hq] with r hr
      have hr' := Sobolev.mem_timeSpaceCyl_iff.mp hr
      rw [dtConstParamSol_eq_clampedConstField hM (paramBox_subset_closedParamBox M hr'.2) X₀
        (Ioo_subset_Icc_self hr'.1)]
      simp only [Sobolev.spaceProjL_apply, uXCyl]; rfl
    have hJCyl_q : JCyl (WithLp.ofLp q).1 (WithLp.ofLp q).2 =
        (fderiv ℝ uXCyl q).comp (Sobolev.spaceInrL E15) := by
      simpa only [JCyl, WithLp.toLp_ofLp] using indicator_of_mem hq
        (fun w ↦ (fderiv ℝ uXCyl w).comp (Sobolev.spaceInrL E15))
    have hfderiv_eq : (fderiv ℝ (fun r : ECyl ↦
        dtConstParamSol X₀ (WithLp.ofLp r).1 (WithLp.ofLp r).2 k) q).comp
        (Sobolev.spaceInrL E15) = (EuclideanSpace.proj (𝕜 := ℝ) k).comp
        (rhsOp (WithLp.ofLp q).1 (WithLp.ofLp q).2) := by
      rw [heq_nhds.fderiv_eq, hfd, ContinuousLinearMap.fderiv]
      have hpi : ∀ w : E15, (Sobolev.spaceProjL E15) ((Sobolev.spaceInrL E15) w) = w :=
        fun w ↦ by simp
      have hproj_q : (Sobolev.spaceProjL E15) q = (WithLp.ofLp q).2 := Sobolev.spaceProjL_apply q
      ext v
      simp only [ContinuousLinearMap.comp_apply, add_apply, rhsOp, hJCyl_q, uXCyl, hproj_q, hpi]
    rw [hfderiv_eq]; rfl
  have hcyl_k (k : Fin 6) :
      (fun p : ECyl ↦ ∫ s in (0 : ℝ)..(WithLp.ofLp p).1, gRow k s (WithLp.ofLp p).2)
        =ᵐ[(volume : Measure ECyl).restrict Q]
      fun p : ECyl ↦ (InnerProductSpace.toDual ℝ E15).symm
        ((fderiv ℝ (fun q : ECyl ↦ uXCyl q k) p).comp (Sobolev.spaceInrL E15)) := by
    have hadd := Sobolev.ae_add_intervalIntegral_eq_spaceFDeriv_timeSpaceCyl hQ_bdd (hu_lip k)
      (hv_lip k) (huXCyl_lip.euclidean_coord k) (hu_cont k) (hv_cont k) (hderiv k)
      (hg_meas k) (hg_bound k) (hg_weak k)
    filter_upwards [hadd] with p hp
    change (InnerProductSpace.toDual ℝ E15).symm
        (fderiv ℝ (fun A ↦ constParamSol X₀ A 0 k) (WithLp.ofLp p).2) +
      ∫ s in (0 : ℝ)..(WithLp.ofLp p).1, gRow k s (WithLp.ofLp p).2 = _ at hp
    simpa only [hinit_fderiv k, map_zero, zero_add] using hp
  let Y (t : ℝ) (A : E15) : SensitivitySpace :=
    ∑ k : Fin 6, colToSensL k (∫ s in (0 : ℝ)..t, gRow k s A)
  have hu_loc : LocallyLipschitzOn (Q : Set ECyl) uXCyl :=
    fun _ _ ↦ ⟨Ku, Q, self_mem_nhdsWithin, huXCyl_lip⟩
  have hu_diff : ∀ᵐ p ∂(volume : Measure ECyl).restrict Q, DifferentiableAt ℝ uXCyl p :=
    (ae_restrict_iff' Q.isOpen.measurableSet).mpr (hu_loc.ae_differentiableAt_of_mem Q.isOpen)
  have hY_eq_JCyl_ae : ∀ᵐ p ∂(volume : Measure ECyl).restrict Q,
      Y (WithLp.ofLp p).1 (WithLp.ofLp p).2 = JCyl (WithLp.ofLp p).1 (WithLp.ofLp p).2 := by
    have hall : ∀ᵐ p ∂(volume : Measure ECyl).restrict Q, ∀ k : Fin 6,
        (∫ s in (0 : ℝ)..(WithLp.ofLp p).1, gRow k s (WithLp.ofLp p).2) =
          (InnerProductSpace.toDual ℝ E15).symm ((fderiv ℝ (fun q ↦ uXCyl q k) p).comp
            (Sobolev.spaceInrL E15)) :=
      Filter.eventually_all.mpr hcyl_k
    filter_upwards [hall, hu_diff, ae_restrict_mem Q.isOpen.measurableSet] with p hp hdu hpQ
    have hJCyl_p : JCyl (WithLp.ofLp p).1 (WithLp.ofLp p).2 =
        (fderiv ℝ uXCyl p).comp (Sobolev.spaceInrL E15) := by
      simpa only [JCyl, WithLp.toLp_ofLp] using indicator_of_mem hpQ
        (fun w ↦ (fderiv ℝ uXCyl w).comp (Sobolev.spaceInrL E15))
    rw [hJCyl_p, ← sum_colToSensL_rowDualL ((fderiv ℝ uXCyl p).comp (Sobolev.spaceInrL E15))]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (colToSensL k) ?_
    rw [hp k, rowDualL_apply]
    congr 1; ext v
    have hfk : fderiv ℝ (fun q ↦ uXCyl q k) p =
        (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ uXCyl p) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hdu.hasFDerivAt).fderiv
    simp [hfk]
  have hY_ae_A : ∀ᵐ A ∂(volume : Measure E15).restrict (paramBox M),
      EqOn (fun t ↦ Y t A) (sensitivitySol X₀ M T A) (Icc 0 T) := by
    have hswap := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        ((WithLp.volume_preserving_toLp ℝ E15).quasiMeasurePreserving.ae
          ((ae_restrict_iff' Q.isOpen.measurableSet).mp hY_eq_JCyl_ae)))
    filter_upwards [ae_restrict_of_ae hswap,
      ae_restrict_mem (paramBox M).isOpen.measurableSet] with A hA_iter hA_mem
    have hA_Ioo : ∀ᵐ s ∂volume.restrict (Ioo 0 T), Y s A = JCyl s A := by
      filter_upwards [ae_restrict_of_ae hA_iter, ae_restrict_mem measurableSet_Ioo]
        with s hs hs_mem
      have hs' := hs (Sobolev.mem_timeSpaceCyl_iff.mpr ⟨hs_mem, hA_mem⟩)
      simpa only [WithLp.ofLp_toLp, Prod.swap_prod_mk] using hs'
    have hA_Icc : ∀ᵐ s ∂volume.restrict (Icc 0 T), Y s A = JCyl s A := ae_Icc_of_ae_Ioo hA_Ioo
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) := isFiniteMeasure_Icc 0 T
    have hrhs_int : IntegrableOn (fun s ↦ rhsOp s A) (Icc 0 T) :=
      (memLp_top_of_bound (hrhs_slice_meas A hA_mem) (CJ * Ku + CJ : ℝ≥0)
        (Eventually.of_forall fun s ↦ hrhs_bound s A)).integrable le_top
    have hg_int (k : Fin 6) : IntegrableOn (fun s ↦ gRow k s A) (Icc 0 T) :=
      (rowDualL k).integrable_comp hrhs_int
    have hY_cont : ContinuousOn (fun t ↦ Y t A) (Icc 0 T) := by
      refine continuousOn_finsetSum Finset.univ fun k _ ↦
        (colToSensL k).continuous.comp_continuousOn ?_
      have hac := (Sobolev.absolutelyContinuousOnInterval_paramIntegral hT
        (hg_int k).aestronglyMeasurable (fun s hs ↦ hg_bound k s hs A hA_mem)).1
      simpa only [uIcc_of_le hT] using hac.continuousOn
    have hY_pic : ∀ t ∈ Icc 0 T, Y t A = 0 + ∫ s in (0 : ℝ)..t, sensField X₀ M T A s (Y s A) := by
      intro t ht
      have hint_g (k : Fin 6) : IntervalIntegrable (fun s ↦ gRow k s A) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hg_int k).mono_set (Icc_subset_Icc_right ht.2))
      have hcomm : Y t A = ∫ s in (0 : ℝ)..t, rhsOp s A := by
        calc Y t A
            = ∑ k : Fin 6, ∫ s in (0 : ℝ)..t, colToSensL k (gRow k s A) :=
                Finset.sum_congr rfl fun k _ ↦
                  ((colToSensL k).intervalIntegral_comp_comm (hint_g k)).symm
          _ = ∫ s in (0 : ℝ)..t, ∑ k : Fin 6, colToSensL k (gRow k s A) :=
                (intervalIntegral.integral_finsetSum fun k _ ↦
                  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
                    ((colToSensL k).integrable_comp
                      ((hg_int k).mono_set (Icc_subset_Icc_right ht.2)))).symm
          _ = ∫ s in (0 : ℝ)..t, rhsOp s A :=
                intervalIntegral.integral_congr fun s _ ↦ sum_colToSensL_rowDualL (rhsOp s A)
      have hcongr_ae : ∫ s in (0 : ℝ)..t, rhsOp s A =
          ∫ s in (0 : ℝ)..t, sensField X₀ M T A s (Y s A) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hsub : uIoc 0 t ⊆ Icc 0 T := by
          rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
        have hIoc := (ae_restrict_iff' measurableSet_uIoc).mp
          (ae_restrict_of_ae_restrict_of_subset hsub hA_Icc)
        filter_upwards [hIoc] with s hs hs_uIoc
        have hs_eq := hs hs_uIoc
        dsimp only [rhsOp]
        rw [← hs_eq]
        rfl
      rw [zero_add, hcomm, hcongr_ae]
    have hEq := (isCaratheodoryLipschitzOn_sensField hM hT X₀
      (paramBox_subset_closedParamBox M hA_mem)).eqOn_forwardSol_of_eq_add_intervalIntegral
      hY_cont hY_pic
    intro t ht
    rw [sensitivitySol_def, dite_eq_left ⟨hM, hT, paramBox_subset_closedParamBox M hA_mem⟩]
    exact hEq ht
  constructor
  · intro t ht k
    have hgrad_int := Sobolev.gradient_ofLipschitzOnWith_ae_eq_add_intervalIntegral (μ := volume)
      (Ω := paramBox M) (p := ⊤) hQ_bdd (hu_lip k) (hv_lip k) (hu_cont k) (hv_cont k)
      (hderiv k) (hg_meas k) (hg_bound k) (hg_weak k) ht
    have hgrad0 := W1p.gradient_ofLipschitzOnWith_ae (μ := volume) (Ω := paramBox M) (p := ⊤)
      hQ_bdd (hu_lip k 0 ⟨le_rfl, ht.1.trans ht.2⟩)
    have hslice_eq : constParamSliceW1inf X₀ hM hT t k =
        W1p.ofLipschitzOnWith (μ := volume) (Ω := paramBox M) (p := ⊤)
          hQ_bdd (hu_lip k t ht) :=
      constParamSliceW1inf_eq_ofLipschitzOnWith hM hT X₀ ht k
    rw [hslice_eq]
    filter_upwards [hgrad_int, hgrad0, hY_ae_A] with A hgrad hg0 hYA
    rw [hgrad, hg0, hinit_fderiv k, map_zero, zero_add, ← hYA ht]
    exact (rowDualL_sum_colToSensL k (fun j ↦ ∫ s in (0 : ℝ)..t, gRow j s A)).symm
  · have hswap := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
        ((WithLp.volume_preserving_toLp ℝ E15).quasiMeasurePreserving.ae
          ((ae_restrict_iff' Q.isOpen.measurableSet).mp hY_eq_JCyl_ae)))
    filter_upwards [hY_ae_A, ae_restrict_of_ae hswap,
      ae_restrict_mem (paramBox M).isOpen.measurableSet] with A hYA hA_iter hA_mem
    filter_upwards [ae_restrict_of_ae hA_iter, ae_restrict_mem measurableSet_Ioo]
      with t ht ht_mem
    have hJCyl_eq : Y t A = JCyl t A := by
      have ht' := ht (Sobolev.mem_timeSpaceCyl_iff.mpr ⟨ht_mem, hA_mem⟩)
      simpa only [WithLp.ofLp_toLp, Prod.swap_prod_mk] using ht'
    have hQ_mem : WithLp.toLp 2 (t, A) ∈ (Q : Set ECyl) :=
      Sobolev.mem_timeSpaceCyl_iff.mpr ⟨ht_mem, hA_mem⟩
    have hJ_val : JCyl t A = (fderiv ℝ uXCyl (WithLp.toLp 2 (t, A))).comp
        (Sobolev.spaceInrL E15) := indicator_of_mem hQ_mem
      (fun w ↦ (fderiv ℝ uXCyl w).comp (Sobolev.spaceInrL E15))
    rw [← hJ_val, ← hJCyl_eq]
    exact hYA (Ioo_subset_Icc_self ht_mem)

/-- Weak-gradient identification for `constParamSliceW1inf`:
for every $t \in [0, T]$ and $k : \mathrm{Fin}\ 6$, the weak gradient of
$A \mapsto X_k(t, A)$ in $W^{1,\infty}(\mathcal{A})$ agrees almost everywhere with the Riesz dual
of the $k$-th row of `sensitivitySol X₀ M T A t`. -/
theorem gradient_constParamSliceW1inf_ae_eq {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 6) :
    W1p.gradient (constParamSliceW1inf X₀ hM hT t k)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M)]
    fun A ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 15))).symm
      ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (sensitivitySol X₀ M T A t)) :=
  (sensitivitySol_sobolev_bridge hM hT X₀).1 t ht k

/-- Pointwise-in-time Fréchet derivative identification for `A ↦ constParamSol X₀ A t`:
for every $t \in [0, T]$, at almost every $A \in \mathcal{A}$, the Fréchet derivative of
$B \mapsto X(t, B)$ at $A$ equals `sensitivitySol X₀ M T A t`. -/
theorem ae_fderiv_constParamSol_eq_sensitivitySol {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ A ∂(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M),
      fderiv ℝ (fun B ↦ constParamSol X₀ B t) A = sensitivitySol X₀ M T A t := by
  let E15 := EuclideanSpace ℝ (Fin 15)
  have hLip : LipschitzOnWith (constSolParamLipConst T M X₀) (fun B ↦ constParamSol X₀ B t)
      (paramBox M) :=
    (lipschitzOnWith_constParamSol_param hM hT X₀ ht).mono (paramBox_subset_closedParamBox M)
  have hloc : LocallyLipschitzOn (paramBox M : Set E15) (fun B ↦ constParamSol X₀ B t) :=
    fun _ _ ↦ ⟨constSolParamLipConst T M X₀, paramBox M, self_mem_nhdsWithin, hLip⟩
  have hdiff : ∀ᵐ A ∂(volume : Measure E15).restrict (paramBox M),
      DifferentiableAt ℝ (fun B ↦ constParamSol X₀ B t) A :=
    (ae_restrict_iff' (paramBox M).isOpen.measurableSet).mpr
      (hloc.ae_differentiableAt_of_mem (paramBox M).isOpen)
  have hcoord (k : Fin 6) : ∀ᵐ A ∂(volume : Measure E15).restrict (paramBox M),
      (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (fun B ↦ constParamSol X₀ B t) A) =
        (EuclideanSpace.proj (𝕜 := ℝ) k).comp (sensitivitySol X₀ M T A t) := by
    have hgrad_ae := W1p.gradient_ofLipschitzOnWith_ae (μ := volume) (Ω := paramBox M) (p := ⊤)
      (isBounded_paramBox M) (hLip.euclidean_coord k)
    have hslice_eq : constParamSliceW1inf X₀ hM hT t k =
        W1p.ofLipschitzOnWith (μ := volume) (Ω := paramBox M) (p := ⊤)
          (isBounded_paramBox M) (hLip.euclidean_coord k) :=
      constParamSliceW1inf_eq_ofLipschitzOnWith hM hT X₀ ht k
    filter_upwards [hdiff, hgrad_ae, gradient_constParamSliceW1inf_ae_eq hM hT X₀ ht k]
      with A hda hga hsa
    rw [hslice_eq] at hsa
    have heq_dual : (InnerProductSpace.toDual ℝ E15).symm
        (fderiv ℝ (fun B ↦ constParamSol X₀ B t k) A) =
        (InnerProductSpace.toDual ℝ E15).symm
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (sensitivitySol X₀ M T A t)) :=
      hga.symm.trans hsa
    have hfd_k := (InnerProductSpace.toDual ℝ E15).symm.injective heq_dual
    have hfk : fderiv ℝ (fun B ↦ constParamSol X₀ B t k) A =
        (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (fun B ↦ constParamSol X₀ B t) A) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp A hda.hasFDerivAt).fderiv
    exact hfk ▸ hfd_k
  filter_upwards [Filter.eventually_all.mpr hcoord] with A hA
  ext v k
  exact ContinuousLinearMap.ext_iff.mp (hA k) v

/-- Iterated cylinder identification for Lemma 9: for almost
every $A \in \mathcal{A}$, the parameter directional Fréchet derivative of
$(t, B) \mapsto X(t, B)$ agrees almost everywhere on $(0, T)$ with the unique Carathéodory
sensitivity ODE solution `sensitivitySol X₀ M T A`. -/
theorem ae_ae_fderiv_timeSpaceCyl_constParamSol_eq_sensitivitySol {M T : ℝ} (hM : 1 < M)
    (hT : 0 ≤ T) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    ∀ᵐ A ∂(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M),
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (fderiv ℝ (fun q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15)) ↦
          constParamSol X₀ (WithLp.ofLp q).2 (WithLp.ofLp q).1)
          (WithLp.toLp 2 (t, A))).comp (Sobolev.spaceInrL (EuclideanSpace ℝ (Fin 15))) =
        sensitivitySol X₀ M T A t :=
  (sensitivitySol_sobolev_bridge hM hT X₀).2

end Lemma9Identification

/-! ## 3. Combined Main Theorem and Table 2 Non-Vacuity -/

section MainTheorem

/-- **Theorem 1, Parts 1–3 (`\label{theo:main-result}`, `hal_2023_01.tex:734–743`).** Under
standing parameter bounds `\eqref{bornes}`–`\eqref{bornes2}` (`P.HasBounds M`) and nonnegative
initial data $X_0 \ge 0$, system `(S)` admits a unique maximal nonnegative solution `mucilageSol`,
which is global on $[0, +\infty)$ and preserves both minimal-quota biological relevance regions
$Q_N \ge Q_{\mathrm{min}}^N$ and $Q_C \ge Q_{\mathrm{min}}^C$. -/
theorem theorem_one_parts_1_to_3 {P : MucilageParameters} {M : ℝ} (hP : P.HasBounds M)
    {X₀ : EuclideanSpace ℝ (Fin 6)} (hX₀ : IsNonnegState X₀) :
    IsMaximalMucilageSolution P X₀ (mucilageSol P X₀) ⊤ ∧
      IsMucilageSolutionGlobal P X₀ (mucilageSol P X₀) ∧
      (∀ Z Tmax, IsMaximalMucilageSolution P X₀ Z Tmax →
        Tmax = ⊤ ∧ EqOn Z (mucilageSol P X₀) (Ici 0)) ∧
      (∀ Z, IsMucilageSolutionGlobal P X₀ Z → EqOn Z (mucilageSol P X₀) (Ici 0)) ∧
      (∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → P.QNMin ≤ mucilageSol P X₀ t₀ idxQN →
        P.QNMin ≤ mucilageSol P X₀ t idxQN) ∧
      (∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → P.QCMin ≤ mucilageSol P X₀ t₀ idxQC →
        P.QCMin ≤ mucilageSol P X₀ t idxQC) := by
  have hglob := isMucilageSolutionGlobal_mucilageSol hP hX₀
  have hmax := isMaximalMucilageSolution_mucilageSol hP hX₀
  have heq : ∀ {Z}, IsMucilageSolutionGlobal P X₀ Z → EqOn Z (mucilageSol P X₀) (Ici 0) :=
    fun hZ _ hs ↦ eqOn_mucilageSol_of_isMucilageSolutionOn hP (hZ.on hs) (right_mem_Icc.mpr hs)
  exact ⟨hmax, hglob,
    fun _ _ hZ ↦ let ⟨htop, hZg⟩ := tmax_eq_top_of_isMaximalMucilageSolution hP hZ
      ⟨htop, heq hZg⟩,
    fun _ hZ ↦ heq hZ,
    fun _ _ ht₀ ht hQN ↦ quotaN_ge_QNMin_global hP hglob ht₀ ht hQN,
    fun _ _ ht₀ ht hQC ↦ quotaC_ge_QCMin_global hP hglob ht₀ ht hQC⟩

/-- **Theorem 1, Part 4 (`\label{theo:main-result}`, `hal_2023_01.tex:744–785`).** For constant
parameters $A \in \overline{\mathcal{A}} = [1/M, M]^{15}$ ($M > 1$), initial datum $X_0 \ge 0$,
and time horizon $T > 0$, the solution map $(t, A) \mapsto X(t, A)$ satisfies:
1. $X_k \in W^{1, \infty}((0, T) \times \mathcal{A})$ for each coordinate `k : Fin 6`,
2. $X \in C^1([0, T], C^0(\overline{\mathcal{A}})^6)$,
3. $X \in \mathrm{Lip}([0, T], W^{1, \infty}(\mathcal{A})^6)$, and
4. the parameter sensitivity $\nabla_A X$ is uniquely given on `[0, T]` by `sensitivitySol`, the
   unique absolutely continuous solution to `\eqref{ODENabla}` with zero initial condition. -/
theorem theorem_one_part_4 {M T : ℝ} (hM : 1 < M) (hT : 0 < T)
    {X₀ : EuclideanSpace ℝ (Fin 6)} (hX₀ : IsNonnegState X₀) :
    (∀ A ∈ closedParamBox M,
      IsMucilageSolutionGlobal (MucilageParameters.ofConst A) X₀ (constParamSol X₀ A)) ∧
    (∀ k : Fin 6, W1p.value (constParamSolW1inf X₀ hM hT.le k)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15)))).restrict
        (Sobolev.timeSpaceCyl 0 T (paramBox M))]
      fun p ↦ constParamSol X₀ (WithLp.ofLp p).2 (WithLp.ofLp p).1 k) ∧
    (ContDiffOn ℝ 1 (constParamSliceC0 X₀ hM) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (constParamSliceC0 X₀ hM)
        (dtConstParamSliceC0 X₀ hM t) (Icc 0 T) t) ∧
    LipschitzOnWith (constFieldBound T M X₀ + dtConstSolParamLipConst T M X₀)
      (constParamSliceW1inf X₀ hM hT.le) (Icc 0 T) ∧
    (∀ A ∈ closedParamBox M, IsSensitivityODESolutionOn X₀ M T A 0 (sensitivitySol X₀ M T A) ∧
      ∀ Z, IsSensitivityODESolutionOn X₀ M T A 0 Z → EqOn Z (sensitivitySol X₀ M T A) (Icc 0 T)) ∧
    (∀ t ∈ Icc 0 T, ∀ k : Fin 6, W1p.gradient (constParamSliceW1inf X₀ hM hT.le t k)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M)]
      fun A ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 15))).symm
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (sensitivitySol X₀ M T A t))) ∧
    (∀ t ∈ Icc 0 T, ∀ᵐ A ∂(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M),
      fderiv ℝ (fun B ↦ constParamSol X₀ B t) A = sensitivitySol X₀ M T A t) :=
  ⟨fun _ hA ↦ isMucilageSolutionGlobal_constParamSol hM hA hX₀,
   fun k ↦ value_constParamSolW1inf_ae X₀ hM hT.le k,
   contDiffOn_constParamSliceC0 hM hT X₀,
   lipschitzOnWith_constParamSliceW1inf hM hT.le X₀,
   fun _ hA ↦ ⟨isSensitivityODESolutionOn_sensitivitySol hM hT.le X₀ hA,
     fun _ hZ ↦ eqOn_sensitivitySol_of_isSensitivityODESolutionOn hM hT.le X₀ hA hZ⟩,
   fun _ ht k ↦ gradient_constParamSliceW1inf_ae_eq hM hT.le X₀ ht k,
   fun _ ht ↦ ae_fderiv_constParamSol_eq_sensitivitySol hM hT.le X₀ ht⟩

/-- **Combined Theorem 1 (`\label{theo:main-result}`, `hal_2023_01.tex:734–785`).** Packages
Parts 1–3 for general time-dependent parameters `P` satisfying `P.HasBounds M` together with Part 4
parameter regularity and sensitivity ODE characterization on `paramBox M` / `closedParamBox M`
for $M > 1$, $T > 0$, and $X_0 \ge 0$. -/
theorem main_result {P : MucilageParameters} {M T : ℝ} (hP : P.HasBounds M) (hT : 0 < T)
    {X₀ : EuclideanSpace ℝ (Fin 6)} (hX₀ : IsNonnegState X₀) :
    (IsMaximalMucilageSolution P X₀ (mucilageSol P X₀) ⊤ ∧
      IsMucilageSolutionGlobal P X₀ (mucilageSol P X₀) ∧
      (∀ Z Tmax, IsMaximalMucilageSolution P X₀ Z Tmax →
        Tmax = ⊤ ∧ EqOn Z (mucilageSol P X₀) (Ici 0)) ∧
      (∀ Z, IsMucilageSolutionGlobal P X₀ Z → EqOn Z (mucilageSol P X₀) (Ici 0)) ∧
      (∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → P.QNMin ≤ mucilageSol P X₀ t₀ idxQN →
        P.QNMin ≤ mucilageSol P X₀ t idxQN) ∧
      (∀ t₀ t, 0 ≤ t₀ → t₀ ≤ t → P.QCMin ≤ mucilageSol P X₀ t₀ idxQC →
        P.QCMin ≤ mucilageSol P X₀ t idxQC)) ∧
    ((∀ A ∈ closedParamBox M,
        IsMucilageSolutionGlobal (MucilageParameters.ofConst A) X₀ (constParamSol X₀ A)) ∧
      (∀ k : Fin 6, W1p.value (constParamSolW1inf X₀ hP.one_lt_bound hT.le k)
        =ᵐ[(volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15)))).restrict
          (Sobolev.timeSpaceCyl 0 T (paramBox M))]
        fun p ↦ constParamSol X₀ (WithLp.ofLp p).2 (WithLp.ofLp p).1 k) ∧
      (ContDiffOn ℝ 1 (constParamSliceC0 X₀ hP.one_lt_bound) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt (constParamSliceC0 X₀ hP.one_lt_bound)
          (dtConstParamSliceC0 X₀ hP.one_lt_bound t) (Icc 0 T) t) ∧
      LipschitzOnWith (constFieldBound T M X₀ + dtConstSolParamLipConst T M X₀)
        (constParamSliceW1inf X₀ hP.one_lt_bound hT.le) (Icc 0 T) ∧
      (∀ A ∈ closedParamBox M,
        IsSensitivityODESolutionOn X₀ M T A 0 (sensitivitySol X₀ M T A) ∧
        ∀ Z, IsSensitivityODESolutionOn X₀ M T A 0 Z → EqOn Z (sensitivitySol X₀ M T A) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ k : Fin 6,
        W1p.gradient (constParamSliceW1inf X₀ hP.one_lt_bound hT.le t k)
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M)]
        fun A ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 15))).symm
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (sensitivitySol X₀ M T A t))) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ A ∂(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M),
        fderiv ℝ (fun B ↦ constParamSol X₀ B t) A = sensitivitySol X₀ M T A t)) :=
  ⟨theorem_one_parts_1_to_3 hP hX₀, theorem_one_part_4 hP.one_lt_bound hT hX₀⟩

/-- **Joint Table 2 non-vacuity witness** (`hal_2023_01.tex`, Table 2 and Section 5.1,
$T = 50$ days, $M = 2001$): the biological parameter vector `table2ParamVec` and initial datum
`table2InitState` satisfy all hypotheses of `main_result`, remain biologically relevant
($Q_N(t) \ge 10$ and $Q_C(t) \ge 0.5$ for all $t \ge 0$), and admit the global trajectory
`constParamSol` and sensitivity solution `sensitivitySol` on `[0, 50]`. -/
theorem nonVacuity_table2_main_result :
    (MucilageParameters.ofConst table2ParamVec).HasBounds 2001 ∧
      table2ParamVec ∈ paramBox 2001 ∧
      IsNonnegState table2InitState ∧
      IsMucilageSolutionGlobal (MucilageParameters.ofConst table2ParamVec)
        table2InitState (constParamSol table2InitState table2ParamVec) ∧
      (∀ t ≥ 0, (10 : ℝ) ≤ constParamSol table2InitState table2ParamVec t idxQN ∧
        (0.5 : ℝ) ≤ constParamSol table2InitState table2ParamVec t idxQC) ∧
      IsSensitivityODESolutionOn table2InitState 2001 50 table2ParamVec 0
        (sensitivitySol table2InitState 2001 50 table2ParamVec) := by
  have hP : (MucilageParameters.ofConst table2ParamVec).HasBounds 2001 := hasBounds_table2ParamVec
  have hmem : table2ParamVec ∈ paramBox 2001 := table2ParamVec_mem_paramBox
  have hclosed : table2ParamVec ∈ closedParamBox 2001 := paramBox_subset_closedParamBox 2001 hmem
  have hnn : IsNonnegState table2InitState := isNonnegState_table2InitState
  have hmain := main_result (T := 50) hP (by norm_num) hnn
  have hsol : IsMucilageSolutionGlobal (MucilageParameters.ofConst table2ParamVec)
      table2InitState (constParamSol table2InitState table2ParamVec) :=
    hmain.2.1 table2ParamVec hclosed
  have hQN0 : (MucilageParameters.ofConst table2ParamVec).QNMin ≤
      constParamSol table2InitState table2ParamVec 0 idxQN := by
    rw [constParamSol_zero, MucilageParameters.ofConst_QNMin, table2ParamVec_def,
      table2InitState_def, idxQN_def]
    norm_num
  have hQC0 : (MucilageParameters.ofConst table2ParamVec).QCMin ≤
      constParamSol table2InitState table2ParamVec 0 idxQC := by
    rw [constParamSol_zero, MucilageParameters.ofConst_QCMin, table2ParamVec_def,
      table2InitState_def, idxQC_def]
    norm_num
  refine ⟨hP, hmem, hnn, hsol, fun t ht ↦ ?_, (hmain.2.2.2.2.2.1 table2ParamVec hclosed).1⟩
  have hQN_t := hmain.1.2.2.2.2.1 0 t le_rfl ht (by rw [← constParamSol_def]; exact hQN0)
  have hQC_t := hmain.1.2.2.2.2.2 0 t le_rfl ht (by rw [← constParamSol_def]; exact hQC0)
  simp only [MucilageParameters.ofConst_QNMin, MucilageParameters.ofConst_QCMin,
    table2ParamVec_def] at hQN_t hQC_t
  rw [constParamSol_def, table2ParamVec_def]
  exact ⟨by simpa using hQN_t, by simpa using hQC_t⟩

end MainTheorem

end Papers.arxiv_2301_03476
