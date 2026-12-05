/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Localization and the landscape function for regular Sturm-Liouville operators",
   arXiv:2306.16137, https://arxiv.org/abs/2306.16137. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_16137.Defs

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Separation.InvFunOn

/-!
# Liouville Transformation and Volterra Integral Equation

Formalizes the Liouville coordinate transformation, regularity of the inverse coordinate and
Schrödinger potential, change-of-variables norm bounds, reduction of regular Sturm–Liouville
eigenpairs to Liouville normal form, endpoint normalization, and the associated Volterra integral
equation (`eqn:SV`, `eqn:Volterra`).

## Main declarations

* `liouvilleCoord_zero`, `liouvilleCoord_L`, `liouvilleLength_pos`,
  `hasDerivWithinAt_liouvilleCoord`, `strictMonoOn_liouvilleCoord`, `bijOn_liouvilleCoord`,
  `contDiffOn_three_liouvilleCoord`.
* `liouvilleInv_mem_Icc`, `liouvilleCoord_liouvilleInv`, `liouvilleInv_liouvilleCoord`,
  `liouvilleInv_zero`, `liouvilleInv_length`, `strictMonoOn_liouvilleInv`,
  `bijOn_liouvilleInv`, `continuousOn_liouvilleInv`, `hasDerivWithinAt_liouvilleInv`,
  `contDiffOn_three_liouvilleInv`.
* `liouvilleScale_pos`, `contDiffOn_two_liouvilleScale`, `continuousOn_liouvillePotential`,
  `memLp_liouvillePotential`, `intervalIntegrable_abs_rpow_liouvillePotential`,
  `lpNormReal_liouvillePotential_eq_eLpNorm_toReal`.
* `IsClassicalEigenpair.liouvilleMode`, `IsClassicalEigenpair.const_mul`,
  `derivWithin_liouvilleMode_zero`, `derivWithin_liouvilleMode_zero_ne_zero`,
  `exists_normalized_classicalEigenpair`.
* `integral_sq_eq_integral_liouvilleMode_sq_div_w`,
  `integral_pow_four_eq_integral_liouvilleMode_pow_four_div`,
  `betaCoeff_mul_locCoeff_le`, `locCoeff_le_gammaCoeff_mul`.
* `volterra_eq`, `IsClassicalEigenpair.volterra_eq`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2306.16137`), lines 67–97 and
224–264 (`eqn:Q`, `eqn:v`, `eqn:SV`, `eqn:Volterra`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2306_16137

/-! ### 1. Liouville Coordinate Transformation -/

section LiouvilleCoord

private lemma continuousOn_sqrt_w_div_p {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ContinuousOn (fun s ↦ Real.sqrt (op.w s / op.p s)) (Icc 0 L) :=
  (op.hw_cont.div op.hp_cont fun s hs ↦ (op.hp_pos s hs).ne').sqrt

private lemma sqrt_w_div_p_pos {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    0 < Real.sqrt (op.w x / op.p x) :=
  Real.sqrt_pos.mpr (div_pos (op.hw_pos x hx) (op.hp_pos x hx))

private lemma contDiffOn_two_sqrt_w_div_p {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ContDiffOn ℝ 2 (fun s ↦ Real.sqrt (op.w s / op.p s)) (Icc 0 L) := fun s hs ↦
  ((hw2 s hs).div (hp2 s hs) (op.hp_pos s hs).ne').sqrt
    (div_pos (op.hw_pos s hs) (op.hp_pos s hs)).ne'

private lemma contDiffOn_two_sqrt_p_div_w {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ContDiffOn ℝ 2 (fun s ↦ Real.sqrt (op.p s / op.w s)) (Icc 0 L) := fun s hs ↦
  ((hp2 s hs).div (hw2 s hs) (op.hw_pos s hs).ne').sqrt
    (div_pos (op.hp_pos s hs) (op.hw_pos s hs)).ne'

/-- Value of the Liouville coordinate at `0`. -/
theorem liouvilleCoord_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvilleCoord op 0 = 0 := by
  rw [liouvilleCoord_apply, intervalIntegral.integral_same]

/-- Value of the Liouville coordinate at `L`. -/
theorem liouvilleCoord_L {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvilleCoord op L = liouvilleLength op := by
  rw [liouvilleCoord_apply, liouvilleLength_def]

/-- Derivative of `liouvilleCoord op` within `[0, L]` at `x ∈ [0, L]`. -/
theorem hasDerivWithinAt_liouvilleCoord {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (liouvilleCoord op) (Real.sqrt (op.w x / op.p x)) (Icc 0 L) x := by
  rw [liouvilleCoord_def]
  have hF := continuousOn_sqrt_w_div_p op
  have hfact : Fact (x ∈ Icc 0 L) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hF.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    (hF.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hF x hx)

/-- Continuity of `liouvilleCoord op` on `[0, L]`. -/
theorem continuousOn_liouvilleCoord {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ContinuousOn (liouvilleCoord op) (Icc 0 L) := fun _ hx ↦
  (hasDerivWithinAt_liouvilleCoord op hx).continuousWithinAt

/-- Strict monotonicity of `liouvilleCoord op` on `[0, L]`. -/
theorem strictMonoOn_liouvilleCoord {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    StrictMonoOn (liouvilleCoord op) (Icc 0 L) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x ↦ Real.sqrt (op.w x / op.p x))
    (convex_Icc 0 L) (continuousOn_liouvilleCoord op) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivWithinAt_liouvilleCoord op (Ioo_subset_Icc_self hx)).mono interior_subset
  · intro x hx
    rw [interior_Icc] at hx
    exact sqrt_w_div_p_pos op (Ioo_subset_Icc_self hx)

/-- Strict positivity of the transformed interval length `liouvilleLength op`. -/
theorem liouvilleLength_pos {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    0 < liouvilleLength op := by
  rw [← liouvilleCoord_zero op, ← liouvilleCoord_L op]
  exact strictMonoOn_liouvilleCoord op (left_mem_Icc.mpr op.hab.le)
    (right_mem_Icc.mpr op.hab.le) op.hab

/-- Bijectivity of `liouvilleCoord op` from `[0, L]` onto `[0, liouvilleLength op]`. -/
theorem bijOn_liouvilleCoord {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    BijOn (liouvilleCoord op) (Icc 0 L) (Icc 0 (liouvilleLength op)) := by
  have hmono := (strictMonoOn_liouvilleCoord op).monotoneOn
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, (strictMonoOn_liouvilleCoord op).injOn, ?_⟩
  · simpa only [liouvilleCoord_zero] using hmono (left_mem_Icc.mpr op.hab.le) hx hx.1
  · simpa only [liouvilleCoord_L] using hmono hx (right_mem_Icc.mpr op.hab.le) hx.2
  · have hivt := intermediate_value_Icc op.hab.le (continuousOn_liouvilleCoord op)
    rwa [liouvilleCoord_zero, liouvilleCoord_L] at hivt

/-- `C³([0, L])` regularity of `liouvilleCoord op` when `p, w ∈ C²([0, L])`. -/
theorem contDiffOn_three_liouvilleCoord {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ContDiffOn ℝ 3 (liouvilleCoord op) (Icc 0 L) := by
  have hu := uniqueDiffOn_Icc op.hab
  rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨fun x hx ↦ (hasDerivWithinAt_liouvilleCoord op hx).differentiableWithinAt,
    by simp, ?_⟩
  refine (contDiffOn_two_sqrt_w_div_p op hp2 hw2).congr fun x hx ↦ ?_
  exact (hasDerivWithinAt_liouvilleCoord op hx).derivWithin (hu x hx)

end LiouvilleCoord

/-! ### 2. Inverse Liouville Coordinate -/

section LiouvilleInv

/-- `liouvilleInv op` maps `[0, liouvilleLength op]` into `[0, L]`. -/
theorem liouvilleInv_mem_Icc {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    liouvilleInv op y ∈ Icc 0 L := by
  rw [liouvilleInv_def]
  exact Function.invFunOn_mem ((bijOn_liouvilleCoord op).surjOn hy)

/-- Right-inverse identity `liouvilleCoord op (liouvilleInv op y) = y` on `[0, B]`. -/
theorem liouvilleCoord_liouvilleInv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    liouvilleCoord op (liouvilleInv op y) = y := by
  rw [liouvilleInv_def]
  exact Function.invFunOn_eq ((bijOn_liouvilleCoord op).surjOn hy)

/-- Left-inverse identity `liouvilleInv op (liouvilleCoord op x) = x` on `[0, L]`. -/
theorem liouvilleInv_liouvilleCoord {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    liouvilleInv op (liouvilleCoord op x) = x := by
  rw [liouvilleInv_def]
  exact (bijOn_liouvilleCoord op).injOn.leftInvOn_invFunOn hx

/-- Value of `liouvilleInv op` at `0`. -/
@[simp]
theorem liouvilleInv_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvilleInv op 0 = 0 := by
  conv_lhs => rw [← liouvilleCoord_zero op]
  exact liouvilleInv_liouvilleCoord op (left_mem_Icc.mpr op.hab.le)

/-- Value of `liouvilleInv op` at `liouvilleLength op`. -/
@[simp]
theorem liouvilleInv_length {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    liouvilleInv op (liouvilleLength op) = L := by
  rw [← liouvilleCoord_L op, liouvilleInv_liouvilleCoord op (right_mem_Icc.mpr op.hab.le)]

/-- Strict monotonicity of `liouvilleInv op` on `[0, liouvilleLength op]`. -/
theorem strictMonoOn_liouvilleInv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    StrictMonoOn (liouvilleInv op) (Icc 0 (liouvilleLength op)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_liouvilleCoord op).monotoneOn
  have hc := hmono (liouvilleInv_mem_Icc op hy₂) (liouvilleInv_mem_Icc op hy₁) hle
  rw [liouvilleCoord_liouvilleInv op hy₂, liouvilleCoord_liouvilleInv op hy₁] at hc
  exact (hlt.trans_le hc).false

/-- `liouvilleInv op` maps `(0, liouvilleLength op)` into `(0, L)`. -/
theorem liouvilleInv_mem_Ioo {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Ioo 0 (liouvilleLength op)) :
    liouvilleInv op y ∈ Ioo 0 L := by
  have hB : 0 < liouvilleLength op := liouvilleLength_pos op
  have hs := strictMonoOn_liouvilleInv op
  refine ⟨?_, ?_⟩
  · simpa only [liouvilleInv_zero] using
      hs (left_mem_Icc.mpr hB.le) (Ioo_subset_Icc_self hy) hy.1
  · simpa only [liouvilleInv_length] using
      hs (Ioo_subset_Icc_self hy) (right_mem_Icc.mpr hB.le) hy.2

/-- Bijectivity of `liouvilleInv op` from `[0, liouvilleLength op]` onto `[0, L]`. -/
theorem bijOn_liouvilleInv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    BijOn (liouvilleInv op) (Icc 0 (liouvilleLength op)) (Icc 0 L) := by
  refine ⟨fun _ hy ↦ liouvilleInv_mem_Icc op hy, (strictMonoOn_liouvilleInv op).injOn, ?_⟩
  intro x hx
  exact ⟨liouvilleCoord op x, (bijOn_liouvilleCoord op).mapsTo hx,
    liouvilleInv_liouvilleCoord op hx⟩

/-- Continuity of `liouvilleInv op` on `[0, liouvilleLength op]`. -/
theorem continuousOn_liouvilleInv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ContinuousOn (liouvilleInv op) (Icc 0 (liouvilleLength op)) := by
  rw [liouvilleInv_def, ← (bijOn_liouvilleCoord op).image_eq]
  exact (continuousOn_liouvilleCoord op).continuousOn_invFunOn_image_of_isCompact
    isCompact_Icc Subset.rfl (bijOn_liouvilleCoord op).injOn (by simp)

/-- Derivative of `liouvilleInv op` within `[0, liouvilleLength op]` at `y ∈ [0, B]`. -/
theorem hasDerivWithinAt_liouvilleInv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    HasDerivWithinAt (liouvilleInv op)
      (Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y)))
      (Icc 0 (liouvilleLength op)) y := by
  set B : ℝ := liouvilleLength op
  set x : ℝ := liouvilleInv op y
  have hx : x ∈ Icc 0 L := liouvilleInv_mem_Icc op hy
  set d : ℝ := Real.sqrt (op.w x / op.p x)
  have hd_pos : 0 < d := sqrt_w_div_p_pos op hx
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd_pos.ne')
  have hf'_eq : (f' : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d := by
    ext
    simp [f']
  have hf_fderiv : HasFDerivWithinAt (liouvilleCoord op) (f' : ℝ →L[ℝ] ℝ) (Icc 0 L) x := by
    rw [hf'_eq]
    exact (hasDerivWithinAt_liouvilleCoord op hx).hasFDerivWithinAt
  have hg_tend : Tendsto (liouvilleInv op) (𝓝[Icc 0 B] y) (𝓝[Icc 0 L] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨continuousOn_liouvilleInv op y hy, ?_⟩
    exact eventually_mem_nhdsWithin.mono fun z hz ↦ liouvilleInv_mem_Icc op hz
  have hfg : ∀ᶠ z in 𝓝[Icc 0 B] y, liouvilleCoord op (liouvilleInv op z) = z :=
    eventually_mem_nhdsWithin.mono fun z hz ↦ liouvilleCoord_liouvilleInv op hz
  have hinv_fderiv :
      HasFDerivWithinAt (liouvilleInv op) (f'.symm : ℝ →L[ℝ] ℝ) (Icc 0 B) y :=
    hf_fderiv.of_local_left_inverse hg_tend hy hfg
  have hderiv := hinv_fderiv.hasDerivWithinAt
  have hval : (f'.symm : ℝ →L[ℝ] ℝ) 1 = Real.sqrt (op.p x / op.w x) := by
    have hsymm : (f'.symm : ℝ →L[ℝ] ℝ) 1 = d⁻¹ := by simp [f']
    rw [hsymm]
    dsimp only [d]
    rw [← Real.sqrt_inv, inv_div]
  rwa [hval] at hderiv

/-- `C³([0, liouvilleLength op])` regularity of `liouvilleInv op` when `p, w ∈ C²([0, L])`. -/
theorem contDiffOn_three_liouvilleInv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ContDiffOn ℝ 3 (liouvilleInv op) (Icc 0 (liouvilleLength op)) := by
  set B : ℝ := liouvilleLength op
  have hB : 0 < B := liouvilleLength_pos op
  have hu := uniqueDiffOn_Icc hB
  have hmaps : MapsTo (liouvilleInv op) (Icc 0 B) (Icc 0 L) :=
    fun _ hy ↦ liouvilleInv_mem_Icc op hy
  have hdiff : DifferentiableOn ℝ (liouvilleInv op) (Icc 0 B) := fun y hy ↦
    (hasDerivWithinAt_liouvilleInv op hy).differentiableWithinAt
  have hderiv_eq : EqOn (derivWithin (liouvilleInv op) (Icc 0 B))
      (fun y ↦ Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y))) (Icc 0 B) :=
    fun y hy ↦ (hasDerivWithinAt_liouvilleInv op hy).derivWithin (hu y hy)
  have hg2 : ContDiffOn ℝ 2 (fun x ↦ Real.sqrt (op.p x / op.w x)) (Icc 0 L) :=
    contDiffOn_two_sqrt_p_div_w op hp2 hw2
  have hc1 : ContDiffOn ℝ 1 (liouvilleInv op) (Icc 0 B) := by
    rw [contDiffOn_one_iff_derivWithin hu]
    exact ⟨hdiff, ((hg2.continuousOn.comp (continuousOn_liouvilleInv op) hmaps).congr
      fun y hy ↦ hderiv_eq hy)⟩
  have hc2 : ContDiffOn ℝ 2 (liouvilleInv op) (Icc 0 B) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
    refine ⟨hdiff, by simp, ?_⟩
    exact ((hg2.of_le (by norm_num)).comp hc1 hmaps).congr fun y hy ↦ hderiv_eq hy
  rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hu]
  refine ⟨hdiff, by simp, ?_⟩
  exact (hg2.comp hc2 hmaps).congr fun y hy ↦ hderiv_eq hy

end LiouvilleInv

/-! ### 3. Liouville Scale `f` and Schrödinger Potential `Q` -/

section ScaleAndPotential

/-- Strict positivity of `liouvilleScale op` on `[0, liouvilleLength op]`. -/
theorem liouvilleScale_pos {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    0 < liouvilleScale op y := by
  have hx : liouvilleInv op y ∈ Icc 0 L := liouvilleInv_mem_Icc op hy
  rw [liouvilleScale_apply]
  exact Real.rpow_pos_of_pos (mul_pos (op.hw_pos _ hx) (op.hp_pos _ hx)) _

/-- Continuity of `liouvilleScale op` on `[0, liouvilleLength op]`. -/
theorem continuousOn_liouvilleScale {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ContinuousOn (liouvilleScale op) (Icc 0 (liouvilleLength op)) := by
  rw [liouvilleScale_def]
  have hmaps : MapsTo (liouvilleInv op) (Icc 0 (liouvilleLength op)) (Icc 0 L) :=
    fun _ hy ↦ liouvilleInv_mem_Icc op hy
  have hbase : ContinuousOn (fun x ↦ (op.w x * op.p x) ^ ((1 : ℝ) / 4)) (Icc 0 L) :=
    (op.hw_cont.mul op.hp_cont).rpow continuousOn_const fun x hx ↦
      Or.inl (mul_pos (op.hw_pos x hx) (op.hp_pos x hx)).ne'
  exact hbase.comp (continuousOn_liouvilleInv op) hmaps

/-- `C²([0, liouvilleLength op])` regularity of `liouvilleScale op` when `p, w ∈ C²([0, L])`. -/
theorem contDiffOn_two_liouvilleScale {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ContDiffOn ℝ 2 (liouvilleScale op) (Icc 0 (liouvilleLength op)) := by
  rw [liouvilleScale_def]
  have hbase : ContDiffOn ℝ 2 (fun x ↦ (op.w x * op.p x) ^ ((1 : ℝ) / 4)) (Icc 0 L) :=
    (hw2.mul hp2).rpow_const_of_ne fun x hx ↦ (mul_pos (op.hw_pos x hx) (op.hp_pos x hx)).ne'
  exact hbase.comp ((contDiffOn_three_liouvilleInv op hp2 hw2).of_le (by norm_num))
    fun _ hy ↦ liouvilleInv_mem_Icc op hy

/-- Continuity of `liouvillePotential op` on `[0, liouvilleLength op]` when `p, w ∈ C²([0, L])`.
-/
theorem continuousOn_liouvillePotential {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) :
    ContinuousOn (liouvillePotential op) (Icc 0 (liouvilleLength op)) := by
  rw [liouvillePotential_def]
  have hu := uniqueDiffOn_Icc (liouvilleLength_pos op)
  have hf2 := contDiffOn_two_liouvilleScale op hp2 hw2
  have hf'' : ContinuousOn
      (iteratedDerivWithin 2 (liouvilleScale op) (Icc 0 (liouvilleLength op)))
      (Icc 0 (liouvilleLength op)) :=
    hf2.continuousOn_iteratedDerivWithin (m := 2) le_rfl hu
  have hmaps : MapsTo (liouvilleInv op) (Icc 0 (liouvilleLength op)) (Icc 0 L) :=
    fun _ hy ↦ liouvilleInv_mem_Icc op hy
  have hqw : ContinuousOn (fun x ↦ op.q x / op.w x) (Icc 0 L) :=
    op.hq_cont.div op.hw_cont fun x hx ↦ (op.hw_pos x hx).ne'
  refine (hf''.div hf2.continuousOn fun y hy ↦ (liouvilleScale_pos op hy).ne').add ?_
  exact hqw.comp (continuousOn_liouvilleInv op) hmaps

/-- Membership of `liouvillePotential op` in `L^p(0, B)` for every `p : ℝ≥0∞`. -/
theorem memLp_liouvillePotential_ennreal {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) (p : ℝ≥0∞) :
    MemLp (liouvillePotential op) p (volume.restrict (Ioo 0 (liouvilleLength op))) :=
  (continuousOn_liouvillePotential op hp2 hw2).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p

/-- Membership of `liouvillePotential op` in `L^t(0, B)` for any exponent `t : ℝ`. -/
theorem memLp_liouvillePotential {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L)) (t : ℝ) :
    MemLp (liouvillePotential op) (ENNReal.ofReal t)
      (volume.restrict (Ioo 0 (liouvilleLength op))) :=
  memLp_liouvillePotential_ennreal op hp2 hw2 (ENNReal.ofReal t)

/-- Interval integrability of `|liouvillePotential op y| ^ t` on `[0, B]` for `1 ≤ t`. -/
theorem intervalIntegrable_abs_rpow_liouvillePotential {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {t : ℝ} (ht : 1 ≤ t) :
    IntervalIntegrable (fun y ↦ |liouvillePotential op y| ^ t) volume 0 (liouvilleLength op) := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp0 : ENNReal.ofReal t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht_pos
  have hp_top : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hi := (memLp_liouvillePotential op hp2 hw2 t).integrable_norm_rpow hp0 hp_top
  rw [ENNReal.toReal_ofReal ht_pos.le] at hi
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le (liouvilleLength_pos op).le).mpr ?_
  simpa only [IntegrableOn, Real.norm_eq_abs] using hi

/-- Identification of `lpNormReal t 0 B (liouvillePotential op)` with the real `eLpNorm` for
`1 ≤ t`. -/
theorem lpNormReal_liouvillePotential_eq_eLpNorm_toReal {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {t : ℝ} (ht : 1 ≤ t) :
    lpNormReal t 0 (liouvilleLength op) (liouvillePotential op) =
      (eLpNorm (liouvillePotential op) (ENNReal.ofReal t)
        (volume.restrict (Ioo 0 (liouvilleLength op)))).toReal :=
  lpNormReal_eq_eLpNorm_toReal ht (liouvilleLength_pos op).le
    (memLp_liouvillePotential op hp2 hw2 t)

end ScaleAndPotential

/-! ### 4. Transformed Eigenmodes and Endpoint Normalization -/

section LiouvilleMode

private lemma liouvilleScale_sq_eq {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    liouvilleScale op y ^ 2 =
      Real.sqrt (op.w (liouvilleInv op y) * op.p (liouvilleInv op y)) := by
  have hx := liouvilleInv_mem_Icc op hy
  have hwp : 0 ≤ op.w (liouvilleInv op y) * op.p (liouvilleInv op y) :=
    mul_nonneg (op.hw_pos _ hx).le (op.hp_pos _ hx).le
  rw [liouvilleScale_apply, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hwp, Real.sqrt_eq_rpow]
  norm_num

private lemma liouvilleScale_pow_four_eq {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    liouvilleScale op y ^ 4 =
      op.w (liouvilleInv op y) * op.p (liouvilleInv op y) := by
  have hx := liouvilleInv_mem_Icc op hy
  have hwp : 0 ≤ op.w (liouvilleInv op y) * op.p (liouvilleInv op y) :=
    mul_nonneg (op.hw_pos _ hx).le (op.hp_pos _ hx).le
  rw [liouvilleScale_apply, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hwp]
  norm_num

private lemma sqrt_p_div_w_mul_scale_sq {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y)) *
      liouvilleScale op y ^ 2 = op.p (liouvilleInv op y) := by
  have hx := liouvilleInv_mem_Icc op hy
  have hp : 0 < op.p (liouvilleInv op y) := op.hp_pos _ hx
  have hw : 0 < op.w (liouvilleInv op y) := op.hw_pos _ hx
  rw [liouvilleScale_sq_eq op hy, ← Real.sqrt_mul (div_pos hp hw).le,
    show op.p (liouvilleInv op y) / op.w (liouvilleInv op y) *
      (op.w (liouvilleInv op y) * op.p (liouvilleInv op y)) =
      op.p (liouvilleInv op y) * op.p (liouvilleInv op y) by field_simp [hw.ne'],
    Real.sqrt_mul_self hp.le]

private lemma w_mul_sqrt_p_div_w {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    op.w (liouvilleInv op y) *
      Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y)) =
      liouvilleScale op y ^ 2 := by
  have hx := liouvilleInv_mem_Icc op hy
  have hw : 0 < op.w (liouvilleInv op y) := op.hw_pos _ hx
  rw [liouvilleScale_sq_eq op hy]
  calc op.w (liouvilleInv op y) *
        Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y))
      = Real.sqrt (op.w (liouvilleInv op y) * op.w (liouvilleInv op y)) *
          Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y)) := by
          rw [Real.sqrt_mul_self hw.le]
    _ = Real.sqrt (op.w (liouvilleInv op y) * op.w (liouvilleInv op y) *
          (op.p (liouvilleInv op y) / op.w (liouvilleInv op y))) :=
          (Real.sqrt_mul (mul_nonneg hw.le hw.le) _).symm
    _ = Real.sqrt (op.w (liouvilleInv op y) * op.p (liouvilleInv op y)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hw.ne']

private lemma exists_liouvilleMode_ne_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hne : ∃ x ∈ Icc 0 L, φ x ≠ 0) :
    ∃ y ∈ Icc 0 (liouvilleLength op), liouvilleMode op φ y ≠ 0 := by
  obtain ⟨x, hx, hfx⟩ := hne
  refine ⟨liouvilleCoord op x, (bijOn_liouvilleCoord op).mapsTo hx, ?_⟩
  rw [liouvilleMode_apply, liouvilleInv_liouvilleCoord op hx]
  exact mul_ne_zero hfx (liouvilleScale_pos op ((bijOn_liouvilleCoord op).mapsTo hx)).ne'

/-- Continuity of `liouvilleMode op φ` on `[0, liouvilleLength op]` when `φ` is continuous on
`[0, L]`. -/
theorem continuousOn_liouvilleMode {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 L)) :
    ContinuousOn (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) := by
  rw [liouvilleMode_def]
  exact (hφ.comp (continuousOn_liouvilleInv op) fun _ hy ↦ liouvilleInv_mem_Icc op hy).mul
    (continuousOn_liouvilleScale op)

/-- Left Dirichlet boundary value of `liouvilleMode op φ` when `φ 0 = 0`. -/
theorem liouvilleMode_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) :
    liouvilleMode op φ 0 = 0 := by
  rw [liouvilleMode_apply, liouvilleInv_zero, hφ0, zero_mul]

/-- Right Dirichlet boundary value of `liouvilleMode op φ` when `φ L = 0`. -/
theorem liouvilleMode_length {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hφL : φ L = 0) :
    liouvilleMode op φ (liouvilleLength op) = 0 := by
  rw [liouvilleMode_apply, liouvilleInv_length, hφL, zero_mul]

/-- Scaling a classical Sturm–Liouville eigenpair by a nonzero constant preserves
`IsClassicalEigenpair`. -/
theorem IsClassicalEigenpair.const_mul {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) {c : ℝ} (hc : c ≠ 0) :
    IsClassicalEigenpair op lam (fun x ↦ c * φ x) := by
  rw [isClassicalEigenpair_iff] at hφ ⊢
  obtain ⟨hφ2, hφ0, hφL, ⟨x₀, hx₀, hφx₀⟩, hode⟩ := hφ
  refine ⟨contDiffOn_const.mul hφ2, by simp [hφ0], by simp [hφL],
    ⟨x₀, hx₀, mul_ne_zero hc hφx₀⟩, fun x hx ↦ ?_⟩
  have hc1 := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
    ((hφ2.mono Ioo_subset_Icc_self).of_le (m := (1 : ℕ∞ω) + 1) (by norm_num))
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (hφ2.differentiableOn (by norm_num) x (Ioo_subset_Icc_self hx)).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) x :=
    (hc1.2.2.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hd1 : deriv (fun s ↦ c * φ s) =ᶠ[𝓝 x] fun s ↦ c * deriv φ s := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    have hs_diff : DifferentiableAt ℝ φ s :=
      (hφ2.differentiableOn (by norm_num) s (Ioo_subset_Icc_self hs)).differentiableAt
        (Icc_mem_nhds hs.1 hs.2)
    exact ((hs_diff.hasDerivAt).const_mul c).deriv
  have hd1_eq : deriv (fun s ↦ c * φ s) x = c * deriv φ x :=
    ((hφ_diff.hasDerivAt).const_mul c).deriv
  have hd2_eq : deriv (deriv (fun s ↦ c * φ s)) x = c * deriv (deriv φ) x :=
    (((hφ'_diff.hasDerivAt).const_mul c).congr_of_eventuallyEq hd1).deriv
  rw [hd1_eq, hd2_eq]
  linear_combination c * hode x hx

/-- Liouville transformation reduces any classical `C²` Sturm–Liouville eigenpair `(lam, φ)` to
the Schrödinger eigenproblem `-v'' + Q v = lam v` with Dirichlet conditions `v 0 = v B = 0`. -/
theorem IsClassicalEigenpair.liouvilleMode {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) :
    ContDiffOn ℝ 2 (Papers.arxiv_2306_16137.liouvilleMode op φ)
        (Icc 0 (liouvilleLength op)) ∧
      Papers.arxiv_2306_16137.liouvilleMode op φ 0 = 0 ∧
      Papers.arxiv_2306_16137.liouvilleMode op φ (liouvilleLength op) = 0 ∧
      (∃ y ∈ Icc 0 (liouvilleLength op),
        Papers.arxiv_2306_16137.liouvilleMode op φ y ≠ 0) ∧
      ∀ y ∈ Ioo 0 (liouvilleLength op),
        -deriv (deriv (Papers.arxiv_2306_16137.liouvilleMode op φ)) y +
          liouvillePotential op y * Papers.arxiv_2306_16137.liouvilleMode op φ y =
          lam * Papers.arxiv_2306_16137.liouvilleMode op φ y := by
  rw [isClassicalEigenpair_iff] at hφ
  obtain ⟨hφ2, hφ0, hφL, hne, hode⟩ := hφ
  set B : ℝ := liouvilleLength op
  set v : ℝ → ℝ := Papers.arxiv_2306_16137.liouvilleMode op φ
  set f : ℝ → ℝ := liouvilleScale op
  set inv : ℝ → ℝ := liouvilleInv op
  have hB : 0 < B := liouvilleLength_pos op
  have hinv3 : ContDiffOn ℝ 3 inv (Icc 0 B) := contDiffOn_three_liouvilleInv op hp2 hw2
  have hf2 : ContDiffOn ℝ 2 f (Icc 0 B) := contDiffOn_two_liouvilleScale op hp2 hw2
  have hmaps : MapsTo inv (Icc 0 B) (Icc 0 L) := fun _ hy ↦ liouvilleInv_mem_Icc op hy
  have hv2 : ContDiffOn ℝ 2 v (Icc 0 B) := by
    rw [show v = fun y ↦ φ (inv y) * f y from liouvilleMode_def op φ]
    exact (hφ2.comp (hinv3.of_le (by norm_num)) hmaps).mul hf2
  refine ⟨hv2, liouvilleMode_zero op hφ0, liouvilleMode_length op hφL,
    exists_liouvilleMode_ne_zero op hne, fun y hy ↦ ?_⟩
  have hφ_c1 : ContDiffOn ℝ 1 (deriv φ) (Ioo 0 L) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
      ((hφ2.mono Ioo_subset_Icc_self).of_le (m := (1 : ℕ∞ω) + 1) (by norm_num))).2.2
  have hf_c1 : ContDiffOn ℝ 1 (deriv f) (Ioo 0 B) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp
      ((hf2.mono Ioo_subset_Icc_self).of_le (m := (1 : ℕ∞ω) + 1) (by norm_num))).2.2
  have hp_c1 : ContDiffOn ℝ 1 op.p (Icc 0 L) := hp2.of_le (by norm_num)
  let u₁ : ℝ → ℝ := fun x ↦ op.p x * deriv φ x
  let g₁ : ℝ → ℝ := fun s ↦ u₁ (inv s) / f s + φ (inv s) * deriv f s
  have hderiv_v_eq : EqOn (deriv v) g₁ (Ioo 0 B) := by
    intro s hs
    have hs_icc : s ∈ Icc 0 B := Ioo_subset_Icc_self hs
    have ht_ioo : inv s ∈ Ioo 0 L := liouvilleInv_mem_Ioo op hs
    have ht_icc : inv s ∈ Icc 0 L := Ioo_subset_Icc_self ht_ioo
    have hinv_d : HasDerivAt inv (Real.sqrt (op.p (inv s) / op.w (inv s))) s :=
      (hasDerivWithinAt_liouvilleInv op hs_icc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hφ_d : HasDerivAt φ (deriv φ (inv s)) (inv s) :=
      ((hφ2.differentiableOn (by norm_num) (inv s) ht_icc).differentiableAt
        (Icc_mem_nhds ht_ioo.1 ht_ioo.2)).hasDerivAt
    have hf_d : HasDerivAt f (deriv f s) s :=
      ((hf2.differentiableOn (by norm_num) s hs_icc).differentiableAt
        (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
    have hv_d : HasDerivAt v
        ((deriv φ (inv s) * Real.sqrt (op.p (inv s) / op.w (inv s))) * f s +
          φ (inv s) * deriv f s) s := by
      rw [show v = fun z ↦ φ (inv z) * f z from liouvilleMode_def op φ]
      exact (hφ_d.comp s hinv_d).mul hf_d
    have hfs_ne : f s ≠ 0 := (liouvilleScale_pos op hs_icc).ne'
    have hmul : Real.sqrt (op.p (inv s) / op.w (inv s)) * f s = op.p (inv s) / f s := by
      rw [eq_div_iff hfs_ne, mul_assoc, ← sq, sqrt_p_div_w_mul_scale_sq op hs_icc]
    have hval : (deriv φ (inv s) * Real.sqrt (op.p (inv s) / op.w (inv s))) * f s +
        φ (inv s) * deriv f s = g₁ s := by
      dsimp only [g₁, u₁]
      rw [mul_assoc, hmul]
      ring
    exact (hv_d.congr_deriv hval).deriv
  have hy_icc : y ∈ Icc 0 B := Ioo_subset_Icc_self hy
  have hx_ioo : inv y ∈ Ioo 0 L := liouvilleInv_mem_Ioo op hy
  have hx_icc : inv y ∈ Icc 0 L := Ioo_subset_Icc_self hx_ioo
  set x : ℝ := inv y
  set x' : ℝ := Real.sqrt (op.p x / op.w x)
  have hinv_d : HasDerivAt inv x' y :=
    (hasDerivWithinAt_liouvilleInv op hy_icc).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hφ_d : HasDerivAt φ (deriv φ x) x :=
    ((hφ2.differentiableOn (by norm_num) x hx_icc).differentiableAt
      (Icc_mem_nhds hx_ioo.1 hx_ioo.2)).hasDerivAt
  have hφ'_d : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    ((hφ_c1.differentiableOn one_ne_zero x hx_ioo).differentiableAt
      (isOpen_Ioo.mem_nhds hx_ioo)).hasDerivAt
  have hp_d : HasDerivAt op.p (deriv op.p x) x :=
    ((hp_c1.differentiableOn one_ne_zero x hx_icc).differentiableAt
      (Icc_mem_nhds hx_ioo.1 hx_ioo.2)).hasDerivAt
  have hu₁_d : HasDerivAt u₁ (op.q x * φ x - lam * op.w x * φ x) x :=
    (hp_d.mul hφ'_d).congr_deriv (by linarith [hode x hx_ioo])
  have hf_d : HasDerivAt f (deriv f y) y :=
    ((hf2.differentiableOn (by norm_num) y hy_icc).differentiableAt
      (Icc_mem_nhds hy.1 hy.2)).hasDerivAt
  have hf'_d : HasDerivAt (deriv f) (deriv (deriv f) y) y :=
    ((hf_c1.differentiableOn one_ne_zero y hy).differentiableAt
      (isOpen_Ioo.mem_nhds hy)).hasDerivAt
  have hfy_ne : f y ≠ 0 := (liouvilleScale_pos op hy_icc).ne'
  have hg₁_d : HasDerivAt g₁
      (((op.q x * φ x - lam * op.w x * φ x) * x' * f y - u₁ x * deriv f y) / f y ^ 2 +
        ((deriv φ x * x') * deriv f y + φ x * deriv (deriv f) y)) y :=
    (((hu₁_d.comp y hinv_d).div hf_d hfy_ne).add ((hφ_d.comp y hinv_d).mul hf'_d))
  have hev : deriv v =ᶠ[𝓝 y] g₁ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy) hderiv_v_eq
  have hv''_eq : deriv (deriv v) y =
      ((op.q x * φ x - lam * op.w x * φ x) * x' * f y - u₁ x * deriv f y) / f y ^ 2 +
        ((deriv φ x * x') * deriv f y + φ x * deriv (deriv f) y) :=
    (hg₁_d.congr_of_eventuallyEq hev).deriv
  have hf_at : ContDiffAt ℝ 2 f y := (hf2 y hy_icc).contDiffAt (Icc_mem_nhds hy.1 hy.2)
  have hf''_eq : iteratedDerivWithin 2 f (Icc 0 B) y = deriv (deriv f) y := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hB) hf_at hy_icc,
      iteratedDeriv_succ, iteratedDeriv_one]
  have hx'_sq : x' * f y ^ 2 = op.p x := sqrt_p_div_w_mul_scale_sq op hy_icc
  have hwx' : op.w x * x' = f y ^ 2 := w_mul_sqrt_p_div_w op hy_icc
  have hwx_ne : op.w x ≠ 0 := (op.hw_pos x hx_icc).ne'
  rw [hv''_eq, liouvillePotential_apply]
  dsimp only [v, f, inv]
  rw [liouvilleMode_apply, hf''_eq]
  dsimp only [u₁]
  have hcancel : deriv φ x * x' * deriv f y - op.p x * deriv φ x * deriv f y / f y ^ 2 = 0 := by
    rw [← hx'_sq]
    field_simp [hfy_ne]
    ring
  have hq_term : op.q x * φ x * x' * f y / f y ^ 2 = op.q x / op.w x * (φ x * f y) := by
    calc op.q x * φ x * x' * f y / f y ^ 2
        = (op.q x / op.w x) * (op.w x * x') * (φ x * f y) / f y ^ 2 := by
            field_simp [hwx_ne]
      _ = (op.q x / op.w x) * f y ^ 2 * (φ x * f y) / f y ^ 2 := by rw [hwx']
      _ = op.q x / op.w x * (φ x * f y) := by field_simp [hfy_ne]
  have hlam_term : lam * op.w x * φ x * x' * f y / f y ^ 2 = lam * (φ x * f y) := by
    calc lam * op.w x * φ x * x' * f y / f y ^ 2
        = lam * (op.w x * x') * (φ x * f y) / f y ^ 2 := by ring
      _ = lam * f y ^ 2 * (φ x * f y) / f y ^ 2 := by rw [hwx']
      _ = lam * (φ x * f y) := by field_simp [hfy_ne]
  have hf''_term : deriv (deriv f) y / f y * (φ x * f y) = φ x * deriv (deriv f) y := by
    field_simp [hfy_ne]
  linear_combination -hcancel - hq_term + hlam_term + hf''_term

private lemma hasDerivWithinAt_mul_continuousWithinAt_of_zero {u v : ℝ → ℝ} {u' : ℝ}
    {s : Set ℝ} {a : ℝ} (hu : HasDerivWithinAt u u' s a) (hu0 : u a = 0)
    (hv : ContinuousWithinAt v s a) :
    HasDerivWithinAt (fun x ↦ u x * v x) (u' * v a) s a := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hu ⊢
  have hv' : Tendsto v (𝓝[s \ {a}] a) (𝓝 (v a)) := hv.mono_left (nhdsWithin_mono a sdiff_subset)
  have hprod : Tendsto (fun x ↦ slope u a x * v x) (𝓝[s \ {a}] a) (𝓝 (u' * v a)) :=
    hu.mul hv'
  refine hprod.congr' (eventually_mem_nhdsWithin.mono fun x _ ↦ ?_)
  simp [slope_def_field, hu0]
  ring

/-- Endpoint derivative `v'(0)` of `liouvilleMode op φ` within `[0, liouvilleLength op]` when
`φ 0 = 0` and `φ` is differentiable within `[0, L]` at `0`. -/
theorem derivWithin_liouvilleMode_zero {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hφd : DifferentiableWithinAt ℝ φ (Icc 0 L) 0) (hφ0 : φ 0 = 0) :
    derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0 =
      op.p 0 * derivWithin φ (Icc 0 L) 0 * (op.w 0 * op.p 0) ^ (-(1 : ℝ) / 4) := by
  set B : ℝ := liouvilleLength op
  have hB : 0 < B := liouvilleLength_pos op
  have h0B : (0 : ℝ) ∈ Icc 0 B := left_mem_Icc.mpr hB.le
  have hinv0 := hasDerivWithinAt_liouvilleInv op h0B
  rw [liouvilleInv_zero] at hinv0
  have hφ_d : HasDerivWithinAt φ (derivWithin φ (Icc 0 L) 0) (Icc 0 L) (liouvilleInv op 0) := by
    rw [liouvilleInv_zero]
    exact hφd.hasDerivWithinAt
  have hcomp : HasDerivWithinAt (fun y ↦ φ (liouvilleInv op y))
      (derivWithin φ (Icc 0 L) 0 * Real.sqrt (op.p 0 / op.w 0)) (Icc 0 B) 0 :=
    hφ_d.comp 0 hinv0 fun _ hy ↦ liouvilleInv_mem_Icc op hy
  have hf_cont : ContinuousWithinAt (liouvilleScale op) (Icc 0 B) 0 :=
    continuousOn_liouvilleScale op 0 h0B
  have hmul : HasDerivWithinAt (liouvilleMode op φ)
      (derivWithin φ (Icc 0 L) 0 * Real.sqrt (op.p 0 / op.w 0) * liouvilleScale op 0)
      (Icc 0 B) 0 := by
    rw [liouvilleMode_def]
    exact hasDerivWithinAt_mul_continuousWithinAt_of_zero hcomp
      (by simp only [liouvilleInv_zero, hφ0]) hf_cont
  rw [hmul.derivWithin (uniqueDiffOn_Icc hB 0 h0B), liouvilleScale_apply, liouvilleInv_zero]
  have hp0 : 0 < op.p 0 := op.hp_pos 0 (left_mem_Icc.mpr op.hab.le)
  have hw0 : 0 < op.w 0 := op.hw_pos 0 (left_mem_Icc.mpr op.hab.le)
  have hwp0 : 0 < op.w 0 * op.p 0 := mul_pos hw0 hp0
  have halg : Real.sqrt (op.p 0 / op.w 0) * (op.w 0 * op.p 0) ^ ((1 : ℝ) / 4) =
      op.p 0 * (op.w 0 * op.p 0) ^ (-(1 : ℝ) / 4) := by
    have hpow : (op.w 0 * op.p 0) ^ ((1 : ℝ) / 4) * (op.w 0 * op.p 0) ^ ((1 : ℝ) / 4) =
        Real.sqrt (op.w 0 * op.p 0) := by
      rw [← Real.rpow_add hwp0, Real.sqrt_eq_rpow]
      norm_num
    have hprod : Real.sqrt (op.p 0 / op.w 0) * Real.sqrt (op.w 0 * op.p 0) = op.p 0 := by
      rw [← Real.sqrt_mul (div_pos hp0 hw0).le,
        show op.p 0 / op.w 0 * (op.w 0 * op.p 0) = op.p 0 * op.p 0 by field_simp [hw0.ne'],
        Real.sqrt_mul_self hp0.le]
    have hinv : (op.w 0 * op.p 0) ^ (-(1 : ℝ) / 4) = ((op.w 0 * op.p 0) ^ ((1 : ℝ) / 4))⁻¹ := by
      rw [show -(1 : ℝ) / 4 = -((1 : ℝ) / 4) from by ring, Real.rpow_neg hwp0.le]
    rw [hinv, eq_mul_inv_iff_mul_eq₀ (Real.rpow_pos_of_pos hwp0 _).ne']
    calc Real.sqrt (op.p 0 / op.w 0) * (op.w 0 * op.p 0) ^ ((1 : ℝ) / 4) *
          (op.w 0 * op.p 0) ^ ((1 : ℝ) / 4)
        = Real.sqrt (op.p 0 / op.w 0) *
            ((op.w 0 * op.p 0) ^ ((1 : ℝ) / 4) * (op.w 0 * op.p 0) ^ ((1 : ℝ) / 4)) := by ring
      _ = Real.sqrt (op.p 0 / op.w 0) * Real.sqrt (op.w 0 * op.p 0) := by rw [hpow]
      _ = op.p 0 := hprod
  rw [mul_assoc, halg]
  ring

private lemma derivWithin_zero_ne_zero_of_isClassicalEigenpair {L : ℝ}
    {op : SturmLiouville.RegularOperator 0 L} (hp1 : ContDiffOn ℝ 1 op.p (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) :
    derivWithin φ (Icc 0 L) 0 ≠ 0 := by
  have hφ' := hφ
  rw [isClassicalEigenpair_iff] at hφ'
  obtain ⟨_, hφ0, _, ⟨x₀, hx₀, hφx₀⟩, _⟩ := hφ'
  obtain ⟨u, hu_weak, hu_rep⟩ := hφ.exists_weak hp1
  rw [isWeakEigenpair_iff] at hu_weak
  obtain ⟨u₁, _, hsl⟩ := op.isSturmLiouvilleSolOn_of_weakEigenpair hu_weak.2
  let uHat : ℝ → ℝ :=
    fun x ↦ TauCeti.W1p.intervalRepresentativeL op.hab u.1 (projIcc 0 L op.hab.le x)
  have h_eq : EqOn uHat φ (Icc 0 L) := fun x hx ↦ by
    simpa only [repFn_apply] using hu_rep x hx
  have hu0 : uHat 0 = 0 := by
    rw [h_eq (left_mem_Icc.mpr op.hab.le), hφ0]
  have hu₁_ne : u₁ 0 ≠ 0 := by
    have hq_cont : ContinuousOn (fun x ↦ lam * op.w x - op.q x) (Icc 0 L) :=
      (continuousOn_const.mul op.hw_cont).sub op.hq_cont
    have hne : ∃ t ∈ Icc 0 L, uHat t ≠ 0 := ⟨x₀, hx₀, by rwa [h_eq hx₀]⟩
    exact ODE.quasiDeriv_ne_zero_of_eq_zero op.hp_cont hq_cont hsl hne
      (left_mem_Icc.mpr op.hab.le) hu0
  have h_eq_symm : ∀ x ∈ Icc 0 L, φ x = uHat x := fun x hx ↦ (h_eq hx).symm
  have huHat_d := (hsl.hasDerivWithinAt_left (left_mem_Icc.mpr op.hab.le)).congr
    h_eq_symm (h_eq_symm 0 (left_mem_Icc.mpr op.hab.le))
  rw [huHat_d.derivWithin (uniqueDiffOn_Icc op.hab 0 (left_mem_Icc.mpr op.hab.le))]
  exact div_ne_zero hu₁_ne (op.hp_pos 0 (left_mem_Icc.mpr op.hab.le)).ne'

/-- Nonvanishing of the right endpoint derivative `v'(0)` for any classical eigenpair. -/
theorem derivWithin_liouvilleMode_zero_ne_zero {L : ℝ}
    {op : SturmLiouville.RegularOperator 0 L} (hp1 : ContDiffOn ℝ 1 op.p (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) :
    derivWithin (liouvilleMode op φ) (Icc 0 (liouvilleLength op)) 0 ≠ 0 := by
  have hd_ne := derivWithin_zero_ne_zero_of_isClassicalEigenpair hp1 hφ
  rw [isClassicalEigenpair_iff] at hφ
  have hφd : DifferentiableWithinAt ℝ φ (Icc 0 L) 0 :=
    hφ.1.differentiableOn (by norm_num) 0 (left_mem_Icc.mpr op.hab.le)
  rw [derivWithin_liouvilleMode_zero op hφd hφ.2.1]
  have hp0 : op.p 0 ≠ 0 := (op.hp_pos 0 (left_mem_Icc.mpr op.hab.le)).ne'
  have hw0 : 0 < op.w 0 := op.hw_pos 0 (left_mem_Icc.mpr op.hab.le)
  have hwp : 0 < op.w 0 * op.p 0 := mul_pos hw0 (op.hp_pos 0 (left_mem_Icc.mpr op.hab.le))
  exact mul_ne_zero (mul_ne_zero hp0 hd_ne) (Real.rpow_pos_of_pos hwp _).ne'

/-- Existence of a nonzero scalar multiple `φ'` of `φ` normalized by `p(0) φ'(0) = 1`, so that
the Liouville mode satisfies `v'(0) = (w(0) p(0))^{-1/4}`. -/
theorem exists_normalized_classicalEigenpair {L : ℝ}
    {op : SturmLiouville.RegularOperator 0 L} (hp1 : ContDiffOn ℝ 1 op.p (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ) :
    ∃ φ' : ℝ → ℝ, (∃ c : ℝ, c ≠ 0 ∧ ∀ x, φ' x = c * φ x) ∧
      IsClassicalEigenpair op lam φ' ∧
      op.p 0 * derivWithin φ' (Icc 0 L) 0 = 1 ∧
      derivWithin (liouvilleMode op φ') (Icc 0 (liouvilleLength op)) 0 =
        (op.w 0 * op.p 0) ^ (-(1 : ℝ) / 4) := by
  have hd_ne := derivWithin_zero_ne_zero_of_isClassicalEigenpair hp1 hφ
  have hp0_ne : op.p 0 ≠ 0 := (op.hp_pos 0 (left_mem_Icc.mpr op.hab.le)).ne'
  let c : ℝ := (op.p 0 * derivWithin φ (Icc 0 L) 0)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero hp0_ne hd_ne)
  let φ' : ℝ → ℝ := fun x ↦ c * φ x
  have hφ' : IsClassicalEigenpair op lam φ' := hφ.const_mul hc
  have hφ_icc : ContDiffOn ℝ 2 φ (Icc 0 L) := (isClassicalEigenpair_iff op lam φ).mp hφ |>.1
  have hφ_d0 : DifferentiableWithinAt ℝ φ (Icc 0 L) 0 :=
    hφ_icc.differentiableOn (by norm_num) 0 (left_mem_Icc.mpr op.hab.le)
  have hφ'_d : HasDerivWithinAt φ' (c * derivWithin φ (Icc 0 L) 0) (Icc 0 L) 0 :=
    hφ_d0.hasDerivWithinAt.const_mul c
  have hderiv' : derivWithin φ' (Icc 0 L) 0 = c * derivWithin φ (Icc 0 L) 0 :=
    hφ'_d.derivWithin (uniqueDiffOn_Icc op.hab 0 (left_mem_Icc.mpr op.hab.le))
  have hnorm : op.p 0 * derivWithin φ' (Icc 0 L) 0 = 1 := by
    rw [hderiv']
    dsimp only [c]
    field_simp [hp0_ne, hd_ne]
  have hφ'_icc : ContDiffOn ℝ 2 φ' (Icc 0 L) := (isClassicalEigenpair_iff op lam φ').mp hφ' |>.1
  have hφ'0 : φ' 0 = 0 := (isClassicalEigenpair_iff op lam φ').mp hφ' |>.2.1
  have hv'0 : derivWithin (liouvilleMode op φ') (Icc 0 (liouvilleLength op)) 0 =
      (op.w 0 * op.p 0) ^ (-(1 : ℝ) / 4) := by
    rw [derivWithin_liouvilleMode_zero op
      (hφ'_icc.differentiableOn (by norm_num) 0 (left_mem_Icc.mpr op.hab.le)) hφ'0,
      hnorm, one_mul]
  exact ⟨φ', ⟨c, hc, fun _ ↦ rfl⟩, hφ', hnorm, hv'0⟩

end LiouvilleMode

/-! ### 5. Norm Change of Variables and Weight Distortion Bounds -/

section NormChangeOfVariables

private lemma integral_comp_liouvilleInv {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 L)) :
    ∫ y in (0 : ℝ)..liouvilleLength op,
      g (liouvilleInv op y) * Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y)) =
      ∫ x in (0 : ℝ)..L, g x := by
  set B : ℝ := liouvilleLength op
  have hB : 0 < B := liouvilleLength_pos op
  have hcont_inv : ContinuousOn (liouvilleInv op) [[0, B]] := by
    rw [uIcc_of_le hB.le]
    exact continuousOn_liouvilleInv op
  have hderiv_inv : ∀ y ∈ Ioo (min 0 B) (max 0 B),
      HasDerivWithinAt (liouvilleInv op)
        (Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y))) (Ioi y) y := by
    intro y hy
    rw [min_eq_left hB.le, max_eq_right hB.le] at hy
    exact ((hasDerivWithinAt_liouvilleInv op (Ioo_subset_Icc_self hy)).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)).hasDerivWithinAt
  have hcont_deriv : ContinuousOn
      (fun y ↦ Real.sqrt (op.p (liouvilleInv op y) / op.w (liouvilleInv op y))) [[0, B]] := by
    rw [uIcc_of_le hB.le]
    have hmaps : MapsTo (liouvilleInv op) (Icc 0 B) (Icc 0 L) :=
      fun _ hy ↦ liouvilleInv_mem_Icc op hy
    exact ((op.hp_cont.div op.hw_cont fun x hx ↦ (op.hw_pos x hx).ne').sqrt).comp
      (continuousOn_liouvilleInv op) hmaps
  have hcont_g : ContinuousOn g (liouvilleInv op '' [[0, B]]) := by
    rw [uIcc_of_le hB.le, (bijOn_liouvilleInv op).image_eq]
    exact hg
  have hsub := intervalIntegral.integral_comp_mul_deriv'' hcont_inv hderiv_inv hcont_deriv hcont_g
  rw [liouvilleInv_zero, liouvilleInv_length] at hsub
  exact hsub

/-- Change of variables for the squared `L²` norm under the Liouville transformation. -/
theorem integral_sq_eq_integral_liouvilleMode_sq_div_w {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 L)) :
    ∫ x in (0 : ℝ)..L, φ x ^ 2 =
      ∫ y in (0 : ℝ)..liouvilleLength op,
        liouvilleMode op φ y ^ 2 / op.w (liouvilleInv op y) := by
  have hB := liouvilleLength_pos op
  have hg : ContinuousOn (fun x ↦ φ x ^ 2) (Icc 0 L) := hφ.pow 2
  rw [← integral_comp_liouvilleInv op hg]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hB.le] at hy
  have hx := liouvilleInv_mem_Icc op hy
  have hwx_ne : op.w (liouvilleInv op y) ≠ 0 := (op.hw_pos _ hx).ne'
  rw [liouvilleMode_apply, mul_pow, mul_div_assoc, ← w_mul_sqrt_p_div_w op hy]
  field_simp [hwx_ne]

/-- Change of variables for the fourth-power `L⁴` norm under the Liouville transformation. -/
theorem integral_pow_four_eq_integral_liouvilleMode_pow_four_div {L : ℝ}
    (op : SturmLiouville.RegularOperator 0 L) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 L)) :
    ∫ x in (0 : ℝ)..L, φ x ^ 4 =
      ∫ y in (0 : ℝ)..liouvilleLength op,
        liouvilleMode op φ y ^ 4 /
          (op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) *
            op.w (liouvilleInv op y) ^ ((3 : ℝ) / 2)) := by
  have hB := liouvilleLength_pos op
  have hg : ContinuousOn (fun x ↦ φ x ^ 4) (Icc 0 L) := hφ.pow 4
  rw [← integral_comp_liouvilleInv op hg]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le hB.le] at hy
  have hx := liouvilleInv_mem_Icc op hy
  have hp : 0 < op.p (liouvilleInv op y) := op.hp_pos _ hx
  have hw : 0 < op.w (liouvilleInv op y) := op.hw_pos _ hx
  rw [liouvilleMode_apply, mul_pow, mul_div_assoc, liouvilleScale_pow_four_eq op hy]
  congr 1
  have hp1 : op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) *
      op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) = op.p (liouvilleInv op y) := by
    rw [← Real.rpow_add hp]; norm_num
  have hw3 : op.w (liouvilleInv op y) ^ ((3 : ℝ) / 2) =
      op.w (liouvilleInv op y) * op.w (liouvilleInv op y) ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 from by norm_num, Real.rpow_add hw, Real.rpow_one]
  have hp_ne : op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hw_ne : op.w (liouvilleInv op y) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
  rw [Real.sqrt_eq_rpow, Real.div_rpow hp.le hw.le]
  symm
  calc op.w (liouvilleInv op y) * op.p (liouvilleInv op y) /
        (op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) *
          op.w (liouvilleInv op y) ^ ((3 : ℝ) / 2))
      = op.w (liouvilleInv op y) *
          (op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) *
            op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2)) /
          (op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) *
            (op.w (liouvilleInv op y) * op.w (liouvilleInv op y) ^ ((1 : ℝ) / 2))) := by
          rw [hp1, hw3]
    _ = op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) /
          op.w (liouvilleInv op y) ^ ((1 : ℝ) / 2) := by
          field_simp [hw.ne', hp_ne, hw_ne]

private lemma continuousOn_weight_pos {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ContinuousOn (fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2)) (Icc 0 L) :=
  (op.hp_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hp_pos x hx).ne').mul
    (op.hw_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hw_pos x hx).ne')

private lemma continuousOn_weight_neg {L : ℝ} (op : SturmLiouville.RegularOperator 0 L) :
    ContinuousOn (fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2)) (Icc 0 L) :=
  (op.hp_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hp_pos x hx).ne').mul
    (op.hw_cont.rpow continuousOn_const fun x hx ↦ Or.inl (op.hw_pos x hx).ne')

private lemma integral_div_bounds {B : ℝ} (hB : 0 ≤ B) {u d : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 B)) (hd : ContinuousOn d (Icc 0 B))
    (hd_pos : ∀ y ∈ Icc 0 B, 0 < d y) {k : ℕ} (hk : Even k) {c₁ c₂ : ℝ}
    (hc₁ : ∀ y ∈ Icc 0 B, c₁ ≤ (d y)⁻¹) (hc₂ : ∀ y ∈ Icc 0 B, (d y)⁻¹ ≤ c₂) :
    c₁ * ∫ y in (0 : ℝ)..B, u y ^ k ≤ ∫ y in (0 : ℝ)..B, u y ^ k / d y ∧
      ∫ y in (0 : ℝ)..B, u y ^ k / d y ≤ c₂ * ∫ y in (0 : ℝ)..B, u y ^ k := by
  have hi1 : IntervalIntegrable (fun y ↦ u y ^ k) volume 0 B :=
    (hu.pow k).intervalIntegrable_of_Icc hB
  have hi2 : IntervalIntegrable (fun y ↦ u y ^ k / d y) volume 0 B :=
    ((hu.pow k).div hd fun y hy ↦ (hd_pos y hy).ne').intervalIntegrable_of_Icc hB
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine ⟨intervalIntegral.integral_mono_on hB (hi1.const_mul _) hi2 fun y hy ↦ ?_,
    intervalIntegral.integral_mono_on hB hi2 (hi1.const_mul _) fun y hy ↦ ?_⟩
  · rw [div_eq_inv_mul (u y ^ k)]
    exact mul_le_mul_of_nonneg_right (hc₁ y hy) (hk.pow_nonneg _)
  · rw [div_eq_inv_mul (u y ^ k)]
    exact mul_le_mul_of_nonneg_right (hc₂ y hy) (hk.pow_nonneg _)

private lemma integral_sq_bounds {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 L)) :
    (supNormOn 0 L op.w)⁻¹ * ∫ y in (0 : ℝ)..liouvilleLength op, liouvilleMode op φ y ^ 2 ≤
        ∫ x in (0 : ℝ)..L, φ x ^ 2 ∧
      ∫ x in (0 : ℝ)..L, φ x ^ 2 ≤
        supNormOn 0 L (fun x ↦ (op.w x)⁻¹) *
          ∫ y in (0 : ℝ)..liouvilleLength op, liouvilleMode op φ y ^ 2 := by
  set B : ℝ := liouvilleLength op
  have hmaps : MapsTo (liouvilleInv op) (Icc 0 B) (Icc 0 L) :=
    fun _ hy ↦ liouvilleInv_mem_Icc op hy
  have hcont_w_inv : ContinuousOn (fun x ↦ (op.w x)⁻¹) (Icc 0 L) :=
    op.hw_cont.inv₀ fun x hx ↦ (op.hw_pos x hx).ne'
  rw [integral_sq_eq_integral_liouvilleMode_sq_div_w op hφ]
  refine integral_div_bounds (liouvilleLength_pos op).le (continuousOn_liouvilleMode op hφ)
    (op.hw_cont.comp (continuousOn_liouvilleInv op) hmaps)
    (fun _ hy ↦ op.hw_pos _ (hmaps hy)) (by decide : Even 2) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · dsimp only [Function.comp_def]
    have hwx := op.hw_pos _ (hmaps hy)
    exact inv_anti₀ hwx
      (by simpa only [abs_of_pos hwx] using abs_le_supNormOn op.hw_cont (hmaps hy))
  · dsimp only [Function.comp_def]
    have hwx := inv_pos.mpr (op.hw_pos _ (hmaps hy))
    simpa only [abs_of_pos hwx] using abs_le_supNormOn hcont_w_inv (hmaps hy)

private lemma integral_pow_four_bounds {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 L)) :
    (supNormOn 0 L fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2))⁻¹ *
        ∫ y in (0 : ℝ)..liouvilleLength op, liouvilleMode op φ y ^ 4 ≤
        ∫ x in (0 : ℝ)..L, φ x ^ 4 ∧
      ∫ x in (0 : ℝ)..L, φ x ^ 4 ≤
        supNormOn 0 L (fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2)) *
          ∫ y in (0 : ℝ)..liouvilleLength op, liouvilleMode op φ y ^ 4 := by
  set B : ℝ := liouvilleLength op
  have hmaps : MapsTo (liouvilleInv op) (Icc 0 B) (Icc 0 L) :=
    fun _ hy ↦ liouvilleInv_mem_Icc op hy
  have hd_pos : ∀ y ∈ Icc 0 B, 0 < op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) *
      op.w (liouvilleInv op y) ^ ((3 : ℝ) / 2) := fun y hy ↦
    mul_pos (Real.rpow_pos_of_pos (op.hp_pos _ (hmaps hy)) _)
      (Real.rpow_pos_of_pos (op.hw_pos _ (hmaps hy)) _)
  rw [integral_pow_four_eq_integral_liouvilleMode_pow_four_div op hφ]
  refine integral_div_bounds (liouvilleLength_pos op).le (continuousOn_liouvilleMode op hφ)
    ((continuousOn_weight_pos op).comp (continuousOn_liouvilleInv op) hmaps) hd_pos
    (by decide : Even 4) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · dsimp only [Function.comp_def]
    exact inv_anti₀ (hd_pos y hy) (by
      simpa only [abs_of_pos (hd_pos y hy)] using
        abs_le_supNormOn (continuousOn_weight_pos op) (hmaps hy))
  · dsimp only [Function.comp_def]
    have hx := hmaps hy
    have hinv_eq : (op.p (liouvilleInv op y) ^ ((1 : ℝ) / 2) *
        op.w (liouvilleInv op y) ^ ((3 : ℝ) / 2))⁻¹ =
        op.p (liouvilleInv op y) ^ (-(1 : ℝ) / 2) *
          op.w (liouvilleInv op y) ^ (-(3 : ℝ) / 2) := by
      rw [mul_inv, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) from by ring,
        show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) from by ring,
        Real.rpow_neg (op.hp_pos _ hx).le, Real.rpow_neg (op.hw_pos _ hx).le]
    have hneg_pos : 0 < op.p (liouvilleInv op y) ^ (-(1 : ℝ) / 2) *
        op.w (liouvilleInv op y) ^ (-(3 : ℝ) / 2) :=
      mul_pos (Real.rpow_pos_of_pos (op.hp_pos _ hx) _)
        (Real.rpow_pos_of_pos (op.hw_pos _ hx) _)
    rw [hinv_eq]
    simpa only [abs_of_pos hneg_pos] using abs_le_supNormOn (continuousOn_weight_neg op) hx

/-- Lower distortion bound `β(p, w) * α(liouvilleMode op φ) ≤ α(φ)`. -/
theorem betaCoeff_mul_locCoeff_le {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 L)) :
    betaCoeff op * locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) ≤ locCoeff 0 L φ := by
  set B : ℝ := liouvilleLength op
  have hB : 0 < B := liouvilleLength_pos op
  by_cases hne : ∃ x ∈ Icc 0 L, φ x ≠ 0
  · have hI4φ_pos := integral_pow_four_pos_of_continuousOn op.hab hφ hne
    have hI4v_pos := integral_pow_four_pos_of_continuousOn hB
      (continuousOn_liouvilleMode op hφ) (exists_liouvilleMode_ne_zero op hne)
    have h2 := (integral_sq_bounds op hφ).1
    have h4 := (integral_pow_four_bounds op hφ).2
    have hIv : 0 ≤ ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 2 :=
      intervalIntegral.integral_nonneg hB.le fun _ _ ↦ sq_nonneg _
    have hw_pos := supNormOn_pos op.hab.le op.hw_cont op.hw_pos
    have h2_sq : ((supNormOn 0 L op.w)⁻¹ * ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 2) ^ 2 ≤
        (∫ x in (0 : ℝ)..L, φ x ^ 2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hw_pos.le) hIv) h2 2
    have hpow_neg2 : ((supNormOn 0 L op.w)⁻¹) ^ 2 = (supNormOn 0 L op.w) ^ (-2 : ℤ) := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, inv_pow]
    rw [mul_pow, hpow_neg2] at h2_sq
    have hs_pos : 0 < supNormOn 0 L
        (fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2)) :=
      supNormOn_pos op.hab.le (continuousOn_weight_neg op) fun x hx ↦
        mul_pos (Real.rpow_pos_of_pos (op.hp_pos x hx) _)
          (Real.rpow_pos_of_pos (op.hw_pos x hx) _)
    rw [locCoeff_eq_div hB.le, locCoeff_eq_div op.hab.le, betaCoeff_def]
    calc (supNormOn 0 L op.w) ^ (-2 : ℤ) *
            (supNormOn 0 L fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2))⁻¹ *
            ((∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 2) ^ 2 /
              ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 4)
        = ((supNormOn 0 L op.w) ^ (-2 : ℤ) * (∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 2) ^ 2) /
            ((supNormOn 0 L fun x ↦ op.p x ^ (-(1 : ℝ) / 2) * op.w x ^ (-(3 : ℝ) / 2)) *
              ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 4) := by
            field_simp [hs_pos.ne', hI4v_pos.ne']
      _ ≤ (∫ x in (0 : ℝ)..L, φ x ^ 2) ^ 2 / ∫ x in (0 : ℝ)..L, φ x ^ 4 :=
            div_le_div₀ (sq_nonneg _) h2_sq hI4φ_pos h4
  · push Not at hne
    have hcong : ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 4 = ∫ _ in (0 : ℝ)..B, (0 : ℝ) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hB.le] at hy
        rw [liouvilleMode_apply, hne _ (liouvilleInv_mem_Icc op hy), zero_mul,
          zero_pow (by decide)]
    have hI4v_zero : ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 4 = 0 := by
      rw [hcong, intervalIntegral.integral_zero]
    rw [locCoeff_eq_div hB.le, hI4v_zero, div_zero, mul_zero]
    exact locCoeff_nonneg 0 L φ

/-- Upper distortion bound `α(φ) ≤ γ(p, w) * α(liouvilleMode op φ)`. -/
theorem locCoeff_le_gammaCoeff_mul {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 L)) :
    locCoeff 0 L φ ≤ gammaCoeff op * locCoeff 0 (liouvilleLength op) (liouvilleMode op φ) := by
  set B : ℝ := liouvilleLength op
  have hB : 0 < B := liouvilleLength_pos op
  by_cases hne : ∃ x ∈ Icc 0 L, φ x ≠ 0
  · have hI4v_pos := integral_pow_four_pos_of_continuousOn hB
      (continuousOn_liouvilleMode op hφ) (exists_liouvilleMode_ne_zero op hne)
    have h2 := (integral_sq_bounds op hφ).2
    have h4 := (integral_pow_four_bounds op hφ).1
    have hI2_nonneg : 0 ≤ ∫ x in (0 : ℝ)..L, φ x ^ 2 :=
      intervalIntegral.integral_nonneg op.hab.le fun _ _ ↦ sq_nonneg _
    have h2_sq : (∫ x in (0 : ℝ)..L, φ x ^ 2) ^ 2 ≤
        (supNormOn 0 L fun x ↦ (op.w x)⁻¹) ^ 2 *
          (∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 2) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hI2_nonneg h2 2
    have hs_pos : 0 < supNormOn 0 L
        (fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2)) :=
      supNormOn_pos op.hab.le (continuousOn_weight_pos op) fun x hx ↦
        mul_pos (Real.rpow_pos_of_pos (op.hp_pos x hx) _)
          (Real.rpow_pos_of_pos (op.hw_pos x hx) _)
    have hden_pos : 0 < (supNormOn 0 L
        (fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2)))⁻¹ *
        ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 4 :=
      mul_pos (inv_pos.mpr hs_pos) hI4v_pos
    rw [locCoeff_eq_div op.hab.le, locCoeff_eq_div hB.le, gammaCoeff_def]
    calc (∫ x in (0 : ℝ)..L, φ x ^ 2) ^ 2 / ∫ x in (0 : ℝ)..L, φ x ^ 4
        ≤ ((supNormOn 0 L fun x ↦ (op.w x)⁻¹) ^ 2 *
            (∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 2) ^ 2) /
            ((supNormOn 0 L fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2))⁻¹ *
              ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 4) :=
          div_le_div₀ (by positivity) h2_sq hden_pos h4
      _ = (supNormOn 0 L fun x ↦ (op.w x)⁻¹) ^ 2 *
            (supNormOn 0 L fun x ↦ op.p x ^ ((1 : ℝ) / 2) * op.w x ^ ((3 : ℝ) / 2)) *
            ((∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 2) ^ 2 /
              ∫ y in (0 : ℝ)..B, liouvilleMode op φ y ^ 4) := by
            field_simp [hs_pos.ne', hI4v_pos.ne']
  · push Not at hne
    have hcong : ∫ x in (0 : ℝ)..L, φ x ^ 4 = ∫ _ in (0 : ℝ)..L, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le op.hab.le] at hx
        rw [hne x hx, zero_pow (by decide)]
    have hI4φ_zero : ∫ x in (0 : ℝ)..L, φ x ^ 4 = 0 := by
      rw [hcong, intervalIntegral.integral_zero]
    rw [locCoeff_eq_div op.hab.le, hI4φ_zero, div_zero]
    exact mul_nonneg (gammaCoeff_pos op).le (locCoeff_nonneg 0 B (liouvilleMode op φ))

end NormChangeOfVariables

/-! ### 6. Volterra Integral Equation (`eqn:Volterra`) -/

section VolterraEquation

/-- Volterra integral equation for any `C²([0, B])` solution `v` of `-v'' + Q v = lam v` with
`v(0) = 0` (`0 < lam`). -/
theorem volterra_eq {L : ℝ} (op : SturmLiouville.RegularOperator 0 L)
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} (hlam : 0 < lam) {v : ℝ → ℝ}
    (hv2 : ContDiffOn ℝ 2 v (Icc 0 (liouvilleLength op))) (hv0 : v 0 = 0)
    (hode : ∀ y ∈ Ioo 0 (liouvilleLength op),
      -deriv (deriv v) y + liouvillePotential op y * v y = lam * v y)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    v y - lam ^ (-(1 : ℝ) / 2) * volterraApply op lam v y =
      (derivWithin v (Icc 0 (liouvilleLength op)) 0 / Real.sqrt lam) * modelMode lam y := by
  set B : ℝ := liouvilleLength op
  set μ : ℝ := Real.sqrt lam
  set Q : ℝ → ℝ := liouvillePotential op
  have hB : 0 < B := liouvilleLength_pos op
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam
  have hμ_sq : μ ^ 2 = lam := Real.sq_sqrt hlam.le
  have hu := uniqueDiffOn_Icc hB
  let v₁ : ℝ → ℝ := derivWithin v (Icc 0 B)
  let v₂ : ℝ → ℝ := derivWithin v₁ (Icc 0 B)
  have hv₁_c1 : ContDiffOn ℝ 1 v₁ (Icc 0 B) := hv2.derivWithin hu (by norm_num)
  have hv₂_cont : ContinuousOn v₂ (Icc 0 B) := hv₁_c1.continuousOn_derivWithin hu le_rfl
  have hQ_cont : ContinuousOn Q (Icc 0 B) := continuousOn_liouvillePotential op hp2 hw2
  have hv_cont : ContinuousOn v (Icc 0 B) := hv2.continuousOn
  have hode_Ioo : EqOn (fun z ↦ v₂ z + lam * v z) (fun z ↦ Q z * v z) (Ioo 0 B) := by
    intro z hz
    have hv₁_ev : v₁ =ᶠ[𝓝 z] deriv v := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with s hs
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hv₂_eq : v₂ z = deriv (deriv v) z := by
      dsimp only [v₂]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)]
      exact Filter.EventuallyEq.deriv_eq hv₁_ev
    change v₂ z + lam * v z = Q z * v z
    rw [hv₂_eq]
    linarith [hode z hz]
  have hode_Icc : EqOn (fun z ↦ v₂ z + lam * v z) (fun z ↦ Q z * v z) (Icc 0 B) :=
    hode_Ioo.of_subset_closure (hv₂_cont.add (continuousOn_const.mul hv_cont))
      (hQ_cont.mul hv_cont) Ioo_subset_Icc_self (closure_Ioo hB.ne).ge
  let F : ℝ → ℝ := fun z ↦ Real.sin (μ * (y - z)) * v₁ z + μ * Real.cos (μ * (y - z)) * v z
  have hF_cont : ContinuousOn F (Icc 0 y) := by
    have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
    refine ContinuousOn.add ?_ ?_
    · exact ((Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn).mul (hv₁_c1.continuousOn.mono hsub)
    · exact (continuousOn_const.mul (Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn).mul (hv_cont.mono hsub)
  have hF_deriv : ∀ z ∈ Ioo 0 y,
      HasDerivAt F (Q z * Real.sin (μ * (y - z)) * v z) z := by
    intro z hz
    have hz_icc : z ∈ Icc 0 B := Ioo_subset_Icc_self ⟨hz.1, hz.2.trans_le hy.2⟩
    have hnhds : Icc 0 B ∈ 𝓝 z := Icc_mem_nhds hz.1 (hz.2.trans_le hy.2)
    have hlin : HasDerivAt (fun s ↦ μ * (y - s)) (-μ) z := by
      simpa using ((hasDerivAt_const z y).sub (hasDerivAt_id z)).const_mul μ
    have hsin : HasDerivAt (fun s ↦ Real.sin (μ * (y - s)))
        (Real.cos (μ * (y - z)) * (-μ)) z := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (μ * (y - z))).comp z hlin
    have hcos : HasDerivAt (fun s ↦ Real.cos (μ * (y - s)))
        (-Real.sin (μ * (y - z)) * (-μ)) z := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (μ * (y - z))).comp z hlin
    have hv_d : HasDerivAt v (v₁ z) z :=
      ((hv2.differentiableOn (by norm_num) z hz_icc).hasDerivWithinAt).hasDerivAt hnhds
    have hv₁_d : HasDerivAt v₁ (v₂ z) z :=
      ((hv₁_c1.differentiableOn one_ne_zero z hz_icc).hasDerivWithinAt).hasDerivAt hnhds
    have hF_d := (hsin.mul hv₁_d).add ((hcos.const_mul μ).mul hv_d)
    refine hF_d.congr_deriv ?_
    have hode_z : v₂ z + lam * v z = Q z * v z := hode_Icc hz_icc
    have halg : Real.cos (μ * (y - z)) * (-μ) * v₁ z + Real.sin (μ * (y - z)) * v₂ z +
        (μ * (-Real.sin (μ * (y - z)) * (-μ)) * v z +
          μ * Real.cos (μ * (y - z)) * v₁ z) =
        Real.sin (μ * (y - z)) * (v₂ z + μ ^ 2 * v z) := by ring
    rw [halg, hμ_sq, hode_z]
    ring
  have hint : IntervalIntegrable (fun z ↦ Q z * Real.sin (μ * (y - z)) * v z) volume 0 y := by
    have hsub : Icc 0 y ⊆ Icc 0 B := Icc_subset_Icc_right hy.2
    have hc : ContinuousOn (fun z ↦ Q z * Real.sin (μ * (y - z)) * v z) (Icc 0 y) :=
      ((hQ_cont.mono hsub).mul (Real.continuous_sin.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).continuousOn).mul (hv_cont.mono hsub)
    exact hc.intervalIntegrable_of_Icc hy.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 hF_cont hF_deriv hint
  have hFy : F y = μ * v y := by simp [F]
  have hF0 : F 0 = Real.sin (μ * y) * v₁ 0 := by simp [F, hv0]
  have hvolt : volterraApply op lam v y = μ * v y - modelMode lam y * v₁ 0 := by
    rw [volterraApply_apply]
    change ∫ z in (0 : ℝ)..y, Q z * Real.sin (μ * (y - z)) * v z = _
    rw [hftc, hFy, hF0, modelMode_apply, mul_comm (Real.sin _)]
  have hrpow : lam ^ (-(1 : ℝ) / 2) = μ⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) from by ring, Real.rpow_neg hlam.le,
      ← Real.sqrt_eq_rpow]
  rw [hvolt, hrpow]
  change v y - μ⁻¹ * (μ * v y - modelMode lam y * derivWithin v (Icc 0 B) 0) =
    derivWithin v (Icc 0 B) 0 / μ * modelMode lam y
  field_simp [hμ_pos.ne']
  ring

/-- Volterra integral equation for the Liouville mode `liouvilleMode op φ` of any classical `C²`
eigenpair `(lam, φ)`. -/
theorem IsClassicalEigenpair.volterra_eq {L : ℝ} {op : SturmLiouville.RegularOperator 0 L}
    (hp2 : ContDiffOn ℝ 2 op.p (Icc 0 L)) (hw2 : ContDiffOn ℝ 2 op.w (Icc 0 L))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ : IsClassicalEigenpair op lam φ)
    {y : ℝ} (hy : y ∈ Icc 0 (liouvilleLength op)) :
    Papers.arxiv_2306_16137.liouvilleMode op φ y -
        lam ^ (-(1 : ℝ) / 2) *
          volterraApply op lam (Papers.arxiv_2306_16137.liouvilleMode op φ) y =
      (derivWithin (Papers.arxiv_2306_16137.liouvilleMode op φ)
        (Icc 0 (liouvilleLength op)) 0 / Real.sqrt lam) * modelMode lam y := by
  have hlam : 0 < lam := hφ.pos (hp2.of_le (by norm_num))
  obtain ⟨hv2, hv0, _, _, hode⟩ := hφ.liouvilleMode hp2 hw2
  exact Papers.arxiv_2306_16137.volterra_eq op hp2 hw2 hlam hv2 hv0 hode hy

end VolterraEquation

end Papers.arxiv_2306_16137

end
