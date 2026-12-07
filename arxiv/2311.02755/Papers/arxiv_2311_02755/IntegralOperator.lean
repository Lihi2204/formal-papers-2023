module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nourredine Houari and Faouzi Haddouchi,
   "Solvability of a sixth-order boundary value problem with multi-point and multi-term
   integral boundary conditions", arXiv:2311.02755 (v2), https://arxiv.org/abs/2311.02755.
   Original paper copyright (c) 2023 Nourredine Houari and Faouzi Haddouchi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2311_02755.LinearBVP
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiOpen
public import Mathlib.Dynamics.FixedPoints.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Sixth-Order Integral Operator, Fixed-Point Equivalence, and Complete Continuity

Sets up the Banach space $C([0, 1], \mathbb{R})$ (`C(Set.Icc (0 : ℝ) 1, ℝ)`) with the restricted
Lebesgue measure `Papers.arxiv_2311_02755.unitIccMeasure`, continuous extension/restriction maps
between `[0, 1]` and `ℝ`, the compact linear Green integral operator
`Papers.arxiv_2311_02755.NonlocalBVP6.greenCLM`, the continuous bounded Nemytskii superposition
operator `Papers.arxiv_2311_02755.nemytskiiOp`, the nonlinear Hammerstein integral operator
`Papers.arxiv_2311_02755.NonlocalBVP6.integralOp` from `\eqref{eqOP}`, the fixed-point
equivalence between authentic $C^6([0, 1])$ solutions of `\eqref{eq001}`–`\eqref{eq002}` and fixed
points of `Papers.arxiv_2311_02755.NonlocalBVP6.integralOp`, and Lemma 3.1
proving complete continuity (`IsCompletelyContinuousMap`).

## Main declarations

- `Papers.arxiv_2311_02755.unitIccMeasure`, `Papers.arxiv_2311_02755.unitIccMeasure_def`,
  `Papers.arxiv_2311_02755.unitIccMeasure_univ`,
  `Papers.arxiv_2311_02755.instIsFiniteMeasureUnitIccMeasure`,
  `Papers.arxiv_2311_02755.instIsOpenPosMeasureUnitIccMeasure`,
  `Papers.arxiv_2311_02755.integral_unitIccMeasure_eq_intervalIntegral`,
  `Papers.arxiv_2311_02755.unitIccMeasure_ae_eq_zero_iff`,
  `Papers.arxiv_2311_02755.continuous_eq_zero_of_ae_eq_zero_unitIcc`: restricted Lebesgue measure
  on `[0, 1]`, open positivity, integral identification, and continuous a.e.-zero definiteness.
- `Papers.arxiv_2311_02755.extendUnitIcc`, `Papers.arxiv_2311_02755.restrictUnitIcc`,
  `Papers.arxiv_2311_02755.continuous_extendUnitIcc`,
  `Papers.arxiv_2311_02755.continuousOn_extendUnitIcc`,
  `Papers.arxiv_2311_02755.extendUnitIcc_restrictUnitIcc`,
  `Papers.arxiv_2311_02755.restrictUnitIcc_extendUnitIcc`,
  `Papers.arxiv_2311_02755.isLinearBVP6Sol_congr`, `Papers.arxiv_2311_02755.isBVP6Sol_congr`:
  extension/restriction maps between `C(Set.Icc (0 : ℝ) 1, ℝ)` and `ℝ → ℝ` and `[0, 1]` solution
  congruence.
- `Papers.arxiv_2311_02755.NonlocalBVP6.greenCLM`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.greenCLM_def`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.greenCLM_apply`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.isCompactOperator_greenCLM`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.norm_greenCLM_le`: compact linear Green integral operator
  on `C(Set.Icc (0 : ℝ) 1, ℝ)` and its norm bound.
- `Papers.arxiv_2311_02755.nemytskiiOp`, `Papers.arxiv_2311_02755.nemytskiiOp_def`,
  `Papers.arxiv_2311_02755.nemytskiiOp_apply`, `Papers.arxiv_2311_02755.continuous_nemytskiiOp`,
  `Papers.arxiv_2311_02755.isBounded_image_nemytskiiOp`: Nemytskii superposition map on
  `C(Set.Icc (0 : ℝ) 1, ℝ)` for `f` continuous on `[0, 1] × ℝ`.
- `Papers.arxiv_2311_02755.NonlocalBVP6.integralOp`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.integralOp_def`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.integralOp_apply`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.integralOp_apply_eqOP`: nonlinear integral operator
  `\eqref{eqOP}`.
- `Papers.arxiv_2311_02755.isBVP6Sol_extendUnitIcc_iff_isFixedPt`,
  `Papers.arxiv_2311_02755.isBVP6Sol_iff_isFixedPt_restrict`,
  `Papers.arxiv_2311_02755.exists_isBVP6Sol_iff_exists_isFixedPt`,
  `Papers.arxiv_2311_02755.exists_nontrivial_isBVP6Sol_iff_exists_ne_zero_isFixedPt`,
  `Papers.arxiv_2311_02755.existsUniqueOn_isBVP6Sol_iff_existsUnique_isFixedPt`: exact
  equivalences between `IsBVP6Sol` and fixed points of `NonlocalBVP6.integralOp` under `P.mu ≠ 0`.
- `Papers.arxiv_2311_02755.isCompletelyContinuousMap_integralOp`: Lemma 3.1,
  complete continuity of `Papers.arxiv_2311_02755.NonlocalBVP6.integralOp`.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2311.02755v2`):
- Section 1, `(H1)` (line 106), and Section 2, Definition 2.1 (lines 113–115):
  `Papers.arxiv_2311_02755.nemytskiiOp`, `IsCompletelyContinuousMap`.
- Section 3, `\eqref{eqOP}` (lines 331–335): `Papers.arxiv_2311_02755.NonlocalBVP6.greenCLM`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.integralOp`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.integralOp_apply_eqOP`.
- Section 3, fixed-point equivalence (line 336):
  `Papers.arxiv_2311_02755.isBVP6Sol_extendUnitIcc_iff_isFixedPt`,
  `Papers.arxiv_2311_02755.isBVP6Sol_iff_isFixedPt_restrict`,
  `Papers.arxiv_2311_02755.exists_isBVP6Sol_iff_exists_isFixedPt`,
  `Papers.arxiv_2311_02755.exists_nontrivial_isBVP6Sol_iff_exists_ne_zero_isFixedPt`,
  `Papers.arxiv_2311_02755.existsUniqueOn_isBVP6Sol_iff_existsUnique_isFixedPt`.
- Section 3, Lemma 3.1 (`\label{lem3.1}`, lines 338–342):
  `Papers.arxiv_2311_02755.isCompletelyContinuousMap_integralOp`.

## Formalization Notes

None for the statements formalized in this file.
-/

public section

namespace Papers.arxiv_2311_02755

open MeasureTheory Set Filter Function
open scoped BigOperators Topology

/-! ### Restricted Lebesgue measure on `[0, 1]` -/

/-- Lebesgue measure restricted via `Measure.comap Subtype.val` to `Set.Icc (0 : ℝ) 1`. -/
noncomputable def unitIccMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  (volume : Measure ℝ).comap Subtype.val

/-- Explicit unfolding formula for `unitIccMeasure`. -/
lemma unitIccMeasure_def :
    unitIccMeasure = (volume : Measure ℝ).comap Subtype.val := by
  rfl

/-- Total mass of `unitIccMeasure` on `Set.Icc (0 : ℝ) 1` is `1`. -/
@[simp]
lemma unitIccMeasure_univ : unitIccMeasure Set.univ = 1 := by
  rw [unitIccMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Subtype.coe_image_univ, Real.volume_Icc]
  norm_num

/-- `unitIccMeasure` is a finite measure on `Set.Icc (0 : ℝ) 1`. -/
instance instIsFiniteMeasureUnitIccMeasure : IsFiniteMeasure unitIccMeasure :=
  ⟨by rw [unitIccMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- Every nonempty open set in `Set.Icc (0 : ℝ) 1` contains a non-degenerate subinterval `[a, b]`
with `a < b` and therefore has strictly positive `unitIccMeasure`. -/
instance instIsOpenPosMeasureUnitIccMeasure : Measure.IsOpenPosMeasure unitIccMeasure := by
  refine ⟨fun U hU ⟨x, hxU⟩ ↦ ?_⟩
  rw [unitIccMeasure_def, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  let a : ℝ := max 0 ((x : ℝ) - ε / 2)
  let b : ℝ := min 1 ((x : ℝ) + ε / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨zero_lt_one, by linarith [x.2.2]⟩, ⟨by linarith [x.2.1], by linarith⟩⟩
  have hsub : Set.Icc a b ⊆ Subtype.val '' U := by
    intro y hy
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
    refine ⟨⟨y, hy01⟩, hball ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1, le_max_right (0 : ℝ) ((x : ℝ) - ε / 2)],
      by linarith [hy.2, min_le_right (1 : ℝ) ((x : ℝ) + ε / 2)]⟩
  have hpos : 0 < volume (Set.Icc a b) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (hpos.trans_le (measure_mono hsub)).ne'

/-- Bochner integration against `unitIccMeasure` coincides with the interval integral over
`0..1`. -/
lemma integral_unitIccMeasure_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ s : Set.Icc (0 : ℝ) 1, f s ∂unitIccMeasure = ∫ s in (0 : ℝ)..1, f s := by
  rw [unitIccMeasure_def, integral_subtype_comap measurableSet_Icc f,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- A continuous function on `Set.Icc (0 : ℝ) 1` vanishes `unitIccMeasure`-a.e. if and only if it
is identically zero. -/
lemma unitIccMeasure_ae_eq_zero_iff (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (v : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccMeasure] 0 ↔ v = 0 := by
  rw [Continuous.ae_eq_iff_eq unitIccMeasure v.continuous continuous_zero,
    ← ContinuousMap.coe_zero, DFunLike.coe_injective.eq_iff]

/-- A continuous function on `Set.Icc (0 : ℝ) 1` that is `unitIccMeasure`-a.e. zero is zero. -/
lemma continuous_eq_zero_of_ae_eq_zero_unitIcc {v : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hv : (v : Set.Icc (0 : ℝ) 1 → ℝ) =ᵐ[unitIccMeasure] 0) : v = 0 :=
  (unitIccMeasure_ae_eq_zero_iff v).mp hv

/-! ### Extension and restriction between `C([0, 1], ℝ)` and `ℝ → ℝ` -/

/-- Canonical continuous extension of `v : C(Set.Icc (0 : ℝ) 1, ℝ)` to `ℝ` via `Set.projIcc`. -/
noncomputable def extendUnitIcc (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) : ℝ :=
  v (Set.projIcc 0 1 zero_le_one t)

/-- Explicit unfolding formula for `extendUnitIcc`. -/
lemma extendUnitIcc_def (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    extendUnitIcc v t = v (Set.projIcc 0 1 zero_le_one t) := by
  rfl

/-- Evaluation of `extendUnitIcc v` at a point `t ∈ Set.Icc (0 : ℝ) 1`. -/
@[simp, grind =]
lemma extendUnitIcc_of_mem (v : C(Set.Icc (0 : ℝ) 1, ℝ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extendUnitIcc v t = v ⟨t, ht⟩ := by
  rw [extendUnitIcc_def, Set.projIcc_of_mem zero_le_one ht]

/-- Evaluation of `extendUnitIcc v` at a subtype element `t : Set.Icc (0 : ℝ) 1`. -/
@[grind =]
lemma extendUnitIcc_coe (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    extendUnitIcc v t = v t := by
  rw [extendUnitIcc_def, Set.projIcc_of_mem zero_le_one t.2]

/-- Evaluation of `extendUnitIcc 0` at `t : ℝ`. -/
@[simp]
lemma extendUnitIcc_zero (t : ℝ) : extendUnitIcc 0 t = 0 := by
  rfl

/-- Global continuity of `extendUnitIcc v` on `ℝ`. -/
lemma continuous_extendUnitIcc (v : C(Set.Icc (0 : ℝ) 1, ℝ)) : Continuous (extendUnitIcc v) :=
  v.continuous.comp continuous_projIcc

/-- Continuity of `extendUnitIcc v` on `Set.Icc (0 : ℝ) 1`. -/
lemma continuousOn_extendUnitIcc (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn (extendUnitIcc v) (Set.Icc 0 1) :=
  (continuous_extendUnitIcc v).continuousOn

/-- Pointwise bound `|extendUnitIcc v t| ≤ ‖v‖` for all `t : ℝ`. -/
lemma abs_extendUnitIcc_le (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : ℝ) :
    |extendUnitIcc v t| ≤ ‖v‖ := by
  rw [extendUnitIcc_def, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm v _

/-- Restriction of a function `u : ℝ → ℝ` continuous on `Set.Icc (0 : ℝ) 1` to
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
def restrictUnitIcc (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc 0 1)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ u t, continuousOn_iff_continuous_domRestrict.mp hu⟩

/-- Explicit unfolding formula for `restrictUnitIcc`. -/
lemma restrictUnitIcc_def (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc 0 1)) :
    restrictUnitIcc u hu = ⟨fun t ↦ u t, continuousOn_iff_continuous_domRestrict.mp hu⟩ := by
  rfl

/-- Pointwise evaluation of `restrictUnitIcc`. -/
@[simp, grind =]
lemma restrictUnitIcc_apply (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc 0 1))
    (t : Set.Icc (0 : ℝ) 1) : restrictUnitIcc u hu t = u t := by
  rfl

/-- Extending a restricted function agrees with the original function on `Set.Icc (0 : ℝ) 1`. -/
lemma extendUnitIcc_restrictUnitIcc (u : ℝ → ℝ) (hu : ContinuousOn u (Set.Icc 0 1)) :
    Set.EqOn (extendUnitIcc (restrictUnitIcc u hu)) u (Set.Icc 0 1) := fun _ ht ↦ by
  rw [extendUnitIcc_of_mem _ ht, restrictUnitIcc_apply]

/-- Restricting the extension of `v : C(Set.Icc (0 : ℝ) 1, ℝ)` recovers `v`. -/
@[simp, grind =]
lemma restrictUnitIcc_extendUnitIcc (v : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hv : ContinuousOn (extendUnitIcc v) (Set.Icc 0 1)) :
    restrictUnitIcc (extendUnitIcc v) hv = v := by
  ext t
  rw [restrictUnitIcc_apply, extendUnitIcc_coe]

/-- Congruence for `IsLinearBVP6Sol` under `Set.EqOn` on `Set.Icc (0 : ℝ) 1` in both the forcing
term and the candidate solution. -/
lemma isLinearBVP6Sol_congr (P : NonlocalBVP6) {h₁ h₂ u₁ u₂ : ℝ → ℝ}
    (hh : Set.EqOn h₁ h₂ (Set.Icc 0 1)) (hu : Set.EqOn u₁ u₂ (Set.Icc 0 1)) :
    IsLinearBVP6Sol P h₁ u₁ ↔ IsLinearBVP6Sol P h₂ u₂ := by
  have himp : ∀ {a b c d : ℝ → ℝ},
      Set.EqOn a b (Set.Icc 0 1) → Set.EqOn c d (Set.Icc 0 1) →
      IsLinearBVP6Sol P a c → IsLinearBVP6Sol P b d := by
    intro a b c d hab hcd hsol
    rw [isLinearBVP6Sol_iff] at hsol ⊢
    rcases hsol with ⟨hcd_c, hode, hzero, htwo, hbc⟩
    refine ⟨hcd_c.congr hcd.symm, fun t ht ↦ ?_, fun j hj ↦ ?_, ?_, ?_⟩
    · have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      rw [← iteratedDerivWithin_congr hcd htI, ← hab htI]
      exact hode t ht
    · rw [← iteratedDerivWithin_congr hcd ⟨le_rfl, zero_le_one⟩]
      exact hzero j hj
    · rw [← iteratedDerivWithin_congr hcd ⟨zero_le_one, le_rfl⟩]
      exact htwo
    · rw [← hcd ⟨le_rfl, zero_le_one⟩, hbc]
      refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      · refine congr_arg _ (intervalIntegral.integral_congr fun s hs ↦ ?_)
        have ha := P.η_mem_Icc (P.leftIdx i)
        have hb := P.η_mem_Icc (P.rightIdx i)
        rw [Set.uIcc_of_le (P.η_left_lt_right i).le] at hs
        exact hcd ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
      · exact congr_arg _ (hcd (P.η_mem_Icc j))
  exact ⟨himp hh hu, himp hh.symm hu.symm⟩

/-- Congruence for `IsBVP6Sol` under equality of nonlinearities on `Set.Icc (0 : ℝ) 1 × Set.univ`
and `Set.EqOn` of solutions on `Set.Icc (0 : ℝ) 1`. -/
lemma isBVP6Sol_congr (P : NonlocalBVP6) {f₁ f₂ : ℝ → ℝ → ℝ} {u₁ u₂ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : ℝ, f₁ t y = f₂ t y)
    (hu : Set.EqOn u₁ u₂ (Set.Icc 0 1)) :
    IsBVP6Sol P f₁ u₁ ↔ IsBVP6Sol P f₂ u₂ := by
  rw [isBVP6Sol_iff, isBVP6Sol_iff]
  exact isLinearBVP6Sol_congr P (fun t ht ↦ by rw [hf t ht (u₁ t), hu ht]) hu

private lemma continuousOn_of_isBVP6Sol {P : NonlocalBVP6} {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hu : IsBVP6Sol P f u) : ContinuousOn u (Set.Icc 0 1) :=
  ((isLinearBVP6Sol_iff _ _ _).mp ((isBVP6Sol_iff _ _ _).mp hu)).1.continuousOn

/-! ### Compact linear Green integral operator -/

namespace NonlocalBVP6

/-- Compact continuous linear integral operator on `C(Set.Icc (0 : ℝ) 1, ℝ)` induced by the
full Green's kernel `P.fullGreenKernel`. -/
noncomputable def greenCLM (P : NonlocalBVP6) :
    C(Set.Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  MeasureTheory.l1ContinuousKernelCLM unitIccMeasure (fun t s ↦ P.fullGreenKernel t s)
    (unitIccMeasure_def.symm ▸ P.isL1ContinuousKernel_fullGreenKernel)

/-- Explicit unfolding formula for `NonlocalBVP6.greenCLM`. -/
lemma greenCLM_def (P : NonlocalBVP6) :
    P.greenCLM =
      MeasureTheory.l1ContinuousKernelCLM unitIccMeasure (fun t s ↦ P.fullGreenKernel t s)
        (unitIccMeasure_def.symm ▸ P.isL1ContinuousKernel_fullGreenKernel) := by
  rfl

/-- Pointwise interval-integral evaluation of `NonlocalBVP6.greenCLM`. -/
@[simp, grind =]
lemma greenCLM_apply (P : NonlocalBVP6) (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    P.greenCLM v t = ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * extendUnitIcc v s := by
  rw [greenCLM_def, l1ContinuousKernelCLM_apply]
  have heq : (fun s : Set.Icc (0 : ℝ) 1 ↦ P.fullGreenKernel t s * v s) =
      fun s : Set.Icc (0 : ℝ) 1 ↦ P.fullGreenKernel t s * extendUnitIcc v s := by
    ext s; rw [extendUnitIcc_coe]
  rw [heq]
  exact integral_unitIccMeasure_eq_intervalIntegral
    fun s ↦ P.fullGreenKernel t s * extendUnitIcc v s

/-- Evaluation of `P.greenCLM v` agrees with `P.linearSol (extendUnitIcc v)` on `[0, 1]`. -/
lemma greenCLM_apply_eq_linearSol (P : NonlocalBVP6) (v : C(Set.Icc (0 : ℝ) 1, ℝ))
    (t : Set.Icc (0 : ℝ) 1) :
    P.greenCLM v t = P.linearSol (extendUnitIcc v) t := by
  rw [greenCLM_apply, P.linearSol_def]

/-- `NonlocalBVP6.greenCLM` is a compact linear operator on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem isCompactOperator_greenCLM (P : NonlocalBVP6) : IsCompactOperator P.greenCLM := by
  rw [greenCLM_def]
  exact isCompactOperator_l1ContinuousKernelCLM unitIccMeasure (fun t s ↦ P.fullGreenKernel t s)
    (unitIccMeasure_def.symm ▸ P.isL1ContinuousKernel_fullGreenKernel)

/-- Explicit operator norm bound for `NonlocalBVP6.greenCLM` in terms of `P.mu`, `P.α`, `P.β`,
`P.η`, and `1 / 1440 = ∫_0^1 G(1, s) ds`. -/
lemma norm_greenCLM_le (P : NonlocalBVP6) :
    ‖P.greenCLM‖ ≤
      (1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
          |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
        (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|) / 1440 := by
  let C : ℝ := 1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
      |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
    (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|
  have hsum_nonneg : 0 ≤ ∑ i : Fin (P.m - 1),
      |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (P.η_left_lt_right i).le)
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hrow : ∀ t : Set.Icc (0 : ℝ) 1,
      ∫ s : Set.Icc (0 : ℝ) 1, |P.fullGreenKernel t s| ∂unitIccMeasure ≤ C / 1440 := by
    intro t
    rw [integral_unitIccMeasure_eq_intervalIntegral (fun s ↦ |P.fullGreenKernel t s|)]
    have hcont1 : IntervalIntegrable (fun s ↦ |P.fullGreenKernel t s|) volume 0 1 :=
      ((P.continuous_fullGreenKernel.comp
        (continuous_const.prodMk continuous_id)).abs.continuousOn).intervalIntegrable_of_Icc
        zero_le_one
    have hcont2 : IntervalIntegrable (fun s ↦ C * greenKernel 1 s) volume 0 1 :=
      (continuous_const.mul (continuous_greenKernel.comp
        (continuous_const.prodMk continuous_id))).continuousOn.intervalIntegrable_of_Icc
        zero_le_one
    calc ∫ s in (0 : ℝ)..1, |P.fullGreenKernel t s|
        ≤ ∫ s in (0 : ℝ)..1, C * greenKernel 1 s :=
          intervalIntegral.integral_mono_on zero_le_one hcont1 hcont2 fun s hs ↦
            P.abs_fullGreenKernel_le t.2 hs
      _ = C * ∫ s in (0 : ℝ)..1, greenKernel 1 s := intervalIntegral.integral_const_mul _ _
      _ = C * (1 / 1440) := by rw [integral_greenKernel_one]
      _ = C / 1440 := by ring
  rw [greenCLM_def]
  exact (norm_l1ContinuousKernelCLM_le _ _ _).trans
    (l1ContinuousKernelNorm_le_of_forall (div_nonneg hC_nonneg (by norm_num)) hrow)

end NonlocalBVP6

/-! ### Nemytskii superposition operator -/

/-- Nemytskii superposition operator sending `v : C(Set.Icc (0 : ℝ) 1, ℝ)` to
`t ↦ f t (v t)` for a nonlinearity `f : ℝ → ℝ → ℝ` continuous on `[0, 1] × ℝ`. -/
def nemytskiiOp (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ f t (v t),
    hf.comp_continuous (continuous_subtype_val.prodMk v.continuous) fun t ↦ ⟨t.2, Set.mem_univ _⟩⟩

/-- Explicit unfolding formula for `nemytskiiOp`. -/
lemma nemytskiiOp_def (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    nemytskiiOp f hf v =
      ⟨fun t ↦ f t (v t),
        hf.comp_continuous (continuous_subtype_val.prodMk v.continuous)
          fun t ↦ ⟨t.2, Set.mem_univ _⟩⟩ := by
  rfl

/-- Pointwise evaluation formula for `nemytskiiOp`. -/
@[simp, grind =]
lemma nemytskiiOp_apply (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    nemytskiiOp f hf v t = f t (v t) := by
  rfl

/-- Continuity of `nemytskiiOp` on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem continuous_nemytskiiOp {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    Continuous (nemytskiiOp f hf) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  let R : ℝ := ‖u₀‖ + 1
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-R) R
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ := Set.prod_mono_right (Set.subset_univ _)
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) K :=
    hK_compact.uniformContinuousOn_of_continuous (hf.mono hK_sub)
  obtain ⟨δ₀, hδ₀, hbd⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun u hu ↦ ?_⟩
  have hdist_le : dist (nemytskiiOp f hf u) (nemytskiiOp f hf u₀) ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (half_pos hε).le]
    intro t
    have hu₀_mem : ((t : ℝ), u₀ t) ∈ K := by
      refine ⟨t.2, abs_le.mp ?_⟩
      simpa [Real.norm_eq_abs] using
        (ContinuousMap.norm_coe_le_norm u₀ t).trans (le_add_of_nonneg_right zero_le_one)
    have htu : dist (u t) (u₀ t) < min δ₀ 1 :=
      (ContinuousMap.dist_apply_le_dist t).trans_lt hu
    have hu_mem : ((t : ℝ), u t) ∈ K := by
      refine ⟨t.2, abs_le.mp ?_⟩
      have h1 : |u t - u₀ t| < 1 := by
        simpa [Real.dist_eq] using htu.trans_le (min_le_right δ₀ 1)
      have h2 : |u₀ t| ≤ ‖u₀‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u₀ t
      calc |u t| = |(u t - u₀ t) + u₀ t| := by ring_nf
        _ ≤ |u t - u₀ t| + |u₀ t| := abs_add_le _ _
        _ ≤ 1 + ‖u₀‖ := add_le_add h1.le h2
        _ = R := add_comm 1 ‖u₀‖
    have hprod_dist : dist ((t : ℝ), u t) ((t : ℝ), u₀ t) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact htu.trans_le (min_le_left δ₀ 1)
    exact (hbd _ hu_mem _ hu₀_mem hprod_dist).le
  exact hdist_le.trans_lt (half_lt_self hε)

/-- `nemytskiiOp` maps bounded subsets of `C(Set.Icc (0 : ℝ) 1, ℝ)` to bounded subsets. -/
theorem isBounded_image_nemytskiiOp {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    {s : Set C(Set.Icc (0 : ℝ) 1, ℝ)} (hs : Bornology.IsBounded s) :
    Bornology.IsBounded (nemytskiiOp f hf '' s) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
  let R₀ : ℝ := max R 0
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-R₀) R₀
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ := Set.prod_mono_right (Set.subset_univ _)
  have himg_compact : IsCompact ((fun p : ℝ × ℝ ↦ f p.1 p.2) '' K) :=
    hK_compact.image_of_continuousOn (hf.mono hK_sub)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp himg_compact.isBounded
  refine isBounded_iff_forall_norm_le.mpr ⟨max M 0, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine (ContinuousMap.norm_le _ (le_max_right M 0)).mpr fun t ↦ ?_
  have hut_mem : ((t : ℝ), u t) ∈ K := by
    refine ⟨t.2, abs_le.mp ?_⟩
    have hnt : |u t| ≤ ‖u‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u t
    exact hnt.trans ((hR u hu).trans (le_max_left R 0))
  exact (hM (f t (u t)) ⟨((t : ℝ), u t), hut_mem, rfl⟩).trans (le_max_left M 0)

/-! ### Nonlinear integral operator, fixed-point equivalence, and complete continuity -/

namespace NonlocalBVP6

/-- Nonlinear Hammerstein integral operator on `C(Set.Icc (0 : ℝ) 1, ℝ)`, defined as the
composition `P.greenCLM ∘ nemytskiiOp f hf`. -/
noncomputable def integralOp (P : NonlocalBVP6) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  P.greenCLM (nemytskiiOp f hf v)

/-- Explicit unfolding formula for `NonlocalBVP6.integralOp`. -/
lemma integralOp_def (P : NonlocalBVP6) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    P.integralOp f hf v = P.greenCLM (nemytskiiOp f hf v) := by
  rfl

/-- Pointwise integral evaluation of `NonlocalBVP6.integralOp` in terms of `P.fullGreenKernel`. -/
@[simp, grind =]
lemma integralOp_apply (P : NonlocalBVP6) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    P.integralOp f hf v t =
      ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * f s (extendUnitIcc v s) := by
  rw [integralOp_def, greenCLM_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  rw [extendUnitIcc_of_mem _ hs, nemytskiiOp_apply, extendUnitIcc_of_mem _ hs]

/-- Expansion of `P.integralOp f hf v t` with the explicit integral
$\int_{\eta_i}^{\eta_{i+1}} G(\tau, s)\,\mathrm{d}\tau$ inside the kernel. -/
lemma integralOp_apply_eqOP (P : NonlocalBVP6) (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    P.integralOp f hf v t =
      ∫ s in (0 : ℝ)..1,
        (greenKernel t s +
          (1 / P.mu) * ∑ i : Fin (P.m - 1),
            P.α i * (∫ τ in P.η (P.leftIdx i)..P.η (P.rightIdx i), greenKernel τ s) +
          (1 / P.mu) * ∑ j : Fin P.m, P.β j * greenKernel (P.η j) s) *
        f s (extendUnitIcc v s) := by
  simp only [integralOp_apply, fullGreenKernel_def, intervalIntegral_greenKernel]

end NonlocalBVP6

/-- Fixed-point equivalence for any function `u : ℝ → ℝ` continuous on `[0, 1]` when
`P.mu ≠ 0`: `u` is an authentic $C^6([0, 1])$ solution of the nonlinear sixth-order nonlocal BVP
if and only if its restriction `restrictUnitIcc u hu` is a fixed point of `P.integralOp f hf`. -/
theorem isBVP6Sol_iff_isFixedPt_restrict (P : NonlocalBVP6) (hμ : P.mu ≠ 0) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 1)) :
    IsBVP6Sol P f u ↔ IsFixedPt (P.integralOp f hf) (restrictUnitIcc u hu) := by
  have hc : ContinuousOn (fun t ↦ f t (u t)) (Set.Icc 0 1) :=
    hf.comp (continuousOn_id.prodMk hu) fun t ht ↦ ⟨ht, Set.mem_univ _⟩
  rw [isBVP6Sol_iff, P.isLinearBVP6Sol_iff_eq hμ hc]
  have hlin : Set.EqOn (P.linearSol fun t ↦ f t (u t))
      (extendUnitIcc (P.integralOp f hf (restrictUnitIcc u hu))) (Set.Icc 0 1) := by
    intro t ht
    rw [P.linearSol_def, extendUnitIcc_of_mem _ ht, NonlocalBVP6.integralOp_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [extendUnitIcc_restrictUnitIcc u hu hs]
  constructor
  · intro heq
    ext t
    rw [restrictUnitIcc_apply, NonlocalBVP6.integralOp_apply]
    have hpt := (heq t.2).trans (hlin t.2)
    rw [extendUnitIcc_of_mem _ t.2, NonlocalBVP6.integralOp_apply] at hpt
    exact hpt.symm
  · intro hfix t ht
    have hpt := congrArg (fun v : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ v ⟨t, ht⟩) hfix.eq
    rw [restrictUnitIcc_apply, NonlocalBVP6.integralOp_apply] at hpt
    have hpt' := (hlin ht).trans (by rw [extendUnitIcc_of_mem _ ht, NonlocalBVP6.integralOp_apply])
    exact hpt.symm.trans hpt'.symm

/-- Fixed-point equivalence for `extendUnitIcc v` when `P.mu ≠ 0`: `extendUnitIcc v` solves the
nonlinear sixth-order nonlocal BVP on `[0, 1]` if and only if `v` is a fixed point of
`P.integralOp f hf`. -/
theorem isBVP6Sol_extendUnitIcc_iff_isFixedPt (P : NonlocalBVP6) (hμ : P.mu ≠ 0) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (v : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsBVP6Sol P f (extendUnitIcc v) ↔ IsFixedPt (P.integralOp f hf) v := by
  simpa only [restrictUnitIcc_extendUnitIcc] using
    isBVP6Sol_iff_isFixedPt_restrict P hμ hf (continuousOn_extendUnitIcc v)

/-- Existence equivalence between `IsBVP6Sol P f` and fixed points of `P.integralOp f hf` when
`P.mu ≠ 0`. -/
theorem exists_isBVP6Sol_iff_exists_isFixedPt (P : NonlocalBVP6) (hμ : P.mu ≠ 0) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    (∃ u, IsBVP6Sol P f u) ↔ ∃ v, IsFixedPt (P.integralOp f hf) v := by
  constructor
  · rintro ⟨u, hu_sol⟩
    have hu := continuousOn_of_isBVP6Sol hu_sol
    exact ⟨restrictUnitIcc u hu, (isBVP6Sol_iff_isFixedPt_restrict P hμ hf hu).mp hu_sol⟩
  · rintro ⟨v, hv⟩
    exact ⟨extendUnitIcc v, (isBVP6Sol_extendUnitIcc_iff_isFixedPt P hμ hf v).mpr hv⟩

/-- Nontrivial solution equivalence: when `P.mu ≠ 0`, the nonlinear BVP has a solution not
identically zero on `[0, 1]` if and only if `P.integralOp f hf` has a nonzero fixed point in
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem exists_nontrivial_isBVP6Sol_iff_exists_ne_zero_isFixedPt (P : NonlocalBVP6) (hμ : P.mu ≠ 0)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    (∃ u, IsBVP6Sol P f u ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1, u t ≠ 0) ↔
      ∃ v, IsFixedPt (P.integralOp f hf) v ∧ v ≠ 0 := by
  constructor
  · rintro ⟨u, hu_sol, t, ht, hut⟩
    have hu := continuousOn_of_isBVP6Sol hu_sol
    refine ⟨restrictUnitIcc u hu, (isBVP6Sol_iff_isFixedPt_restrict P hμ hf hu).mp hu_sol, ?_⟩
    intro h0
    have hpt := congrArg (fun v : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ v ⟨t, ht⟩) h0
    simp only [restrictUnitIcc_apply, ContinuousMap.zero_apply] at hpt
    exact hut hpt
  · rintro ⟨v, hv, hv_ne⟩
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp hv_ne
    exact ⟨extendUnitIcc v, (isBVP6Sol_extendUnitIcc_iff_isFixedPt P hμ hf v).mpr hv,
      t, t.2, by simpa [extendUnitIcc_coe] using ht⟩

/-- Unique-on-`[0, 1]` solution equivalence: when `P.mu ≠ 0`, `IsBVP6Sol P f` admits a solution
unique up to equality on `[0, 1]` if and only if `P.integralOp f hf` has a unique fixed point in
`C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem existsUniqueOn_isBVP6Sol_iff_existsUnique_isFixedPt (P : NonlocalBVP6) (hμ : P.mu ≠ 0)
    {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    (∃ u, IsBVP6Sol P f u ∧ ∀ w, IsBVP6Sol P f w → Set.EqOn w u (Set.Icc 0 1)) ↔
      ∃! v, IsFixedPt (P.integralOp f hf) v := by
  constructor
  · rintro ⟨u, hu_sol, hu_uniq⟩
    have hu := continuousOn_of_isBVP6Sol hu_sol
    refine ⟨restrictUnitIcc u hu, (isBVP6Sol_iff_isFixedPt_restrict P hμ hf hu).mp hu_sol,
      fun w hw ↦ ?_⟩
    have hw_sol : IsBVP6Sol P f (extendUnitIcc w) :=
      (isBVP6Sol_extendUnitIcc_iff_isFixedPt P hμ hf w).mpr hw
    have heq := hu_uniq (extendUnitIcc w) hw_sol
    ext t
    rw [restrictUnitIcc_apply]
    simpa [extendUnitIcc_coe] using heq t.2
  · rintro ⟨v, hv, hv_uniq⟩
    refine ⟨extendUnitIcc v, (isBVP6Sol_extendUnitIcc_iff_isFixedPt P hμ hf v).mpr hv,
      fun w hw_sol ↦ ?_⟩
    have hw := continuousOn_of_isBVP6Sol hw_sol
    have hfix : IsFixedPt (P.integralOp f hf) (restrictUnitIcc w hw) :=
      (isBVP6Sol_iff_isFixedPt_restrict P hμ hf hw).mp hw_sol
    have hweq : restrictUnitIcc w hw = v := hv_uniq _ hfix
    intro t ht
    have hpt := congrArg (fun q : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ q ⟨t, ht⟩) hweq
    simpa [extendUnitIcc_of_mem _ ht] using hpt

/-- For any nonlinearity `f` continuous on `[0, 1] × ℝ`, the integral operator `P.integralOp f hf`
is completely continuous on `C(Set.Icc (0 : ℝ) 1, ℝ)`. -/
theorem isCompletelyContinuousMap_integralOp (P : NonlocalBVP6) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    IsCompletelyContinuousMap (P.integralOp f hf) := by
  rw [isCompletelyContinuousMap_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have hcomp : P.integralOp f hf = P.greenCLM ∘ nemytskiiOp f hf := by
      ext v t; rfl
    rw [hcomp]
    exact P.greenCLM.continuous.comp (continuous_nemytskiiOp hf)
  · obtain ⟨r, hr⟩ := (isBounded_image_nemytskiiOp hf hs).subset_closedBall 0
    have hcomp : IsCompact (closure (P.greenCLM '' Metric.closedBall 0 r)) :=
      P.isCompactOperator_greenCLM.isCompact_closure_image_closedBall r
    refine hcomp.closure_of_subset ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [NonlocalBVP6.integralOp_def]
    exact subset_closure ⟨nemytskiiOp f hf v, hr ⟨v, hv, rfl⟩, rfl⟩

end Papers.arxiv_2311_02755
