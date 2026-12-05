module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joris van de Klundert, Roberto Cominetti,
   Yun Liu, Qingxia Kong, "The interdependence between hospital choice and waiting time -- with
   a case study in urban China", arXiv:2306.16256, https://arxiv.org/abs/2306.16256v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PerspectiveRecession
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extended Delay Functions, Their Inverses, and Antiderivative Potentials

Formalization of the univariate delay-function framework, linear negative extension, global
inverse, convex antiderivative potential, and asymptotic recession limits for
arXiv:2306.16256 (Section 2 and Appendix A), using standard Lean axioms.

## Main declarations

- **Domains and regularity**: `capInterval`, `extDom`, `IsDelayMap` (with `_def`, `_iff`, and
  projections). `IsDelayMap` does not force `0 < θ 0`, accommodating M/M/1 and M/M/s queues.
- **Negative linear extension**: `delayExt`, `continuousOn_delayExt`, `strictMonoOn_delayExt`,
  `tendsto_delayExt_atBot`, `tendsto_delayExt_top`, `tendsto_delayExt_coe`,
  `existsUnique_delayExt_eq`.
- **Global inverse**: `delayInv`, `delayInv_mem_extDom`, `delayExt_delayInv`,
  `delayInv_delayExt`, `delayInv_apply`, `apply_delayInv`, `delayInv_zero`,
  `delayInv_of_le_base`, `delayInv_nonneg_iff`, `delayInv_pos_iff`, `delayInv_lt_coe`,
  `strictMono_delayInv`, `continuous_delayInv`, `tendsto_delayInv_atBot`,
  `tendsto_delayInv_atTop_coe`, `tendsto_delayInv_atTop_top`.
- **Antiderivative potential and recession**: `delayPotential`, `hasDerivAt_delayPotential`,
  `contDiff_one_delayPotential`, `delayPotential_add_mul_sub_lt`,
  `strictConvexOn_univ_delayPotential`, `tendsto_recessionQuotient_delayPotential_neg`,
  `tendsto_recessionQuotient_delayPotential_pos_coe`,
  `tendsto_recessionQuotient_delayPotential_pos_top`, `recessionFun_delayPotential`.
- **Witnesses**: `isDelayMap_top_affine_one`, `delayPotential_top_affine_one`,
  `isDelayMap_coe_one_mm1`, `delayInv_coe_one_mm1`, `not_isDelayMap_coe_one_id`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2306_16256

/-! ### 1. Admissible domains and delay-map regularity -/

section DelayDomain

/-- Admissible arrival-rate domain `[0, xBar)` for a saturation bound `xBar : WithTop ℝ≥0`. -/
def capInterval (xBar : WithTop ℝ≥0) : Set ℝ :=
  match xBar with | ⊤ => Ici 0 | (c : ℝ≥0) => Ico 0 (c : ℝ)

theorem capInterval_def (xBar : WithTop ℝ≥0) :
    capInterval xBar = match xBar with | ⊤ => Ici 0 | (c : ℝ≥0) => Ico 0 (c : ℝ) := by rfl

@[simp, grind =] theorem capInterval_top : capInterval ⊤ = Ici 0 := by rfl

@[grind =]
theorem capInterval_coe (c : ℝ≥0) : capInterval (c : WithTop ℝ≥0) = Ico 0 (c : ℝ) := by rfl

/-- Extended domain `(-∞, xBar)` on which the negative linear extension of `θ` is defined. -/
def extDom (xBar : WithTop ℝ≥0) : Set ℝ :=
  match xBar with | ⊤ => univ | (c : ℝ≥0) => Iio (c : ℝ)

theorem extDom_def (xBar : WithTop ℝ≥0) :
    extDom xBar = match xBar with | ⊤ => univ | (c : ℝ≥0) => Iio (c : ℝ) := by rfl

@[simp, grind =] theorem extDom_top : extDom ⊤ = univ := by rfl

@[grind =]
theorem extDom_coe (c : ℝ≥0) : extDom (c : WithTop ℝ≥0) = Iio (c : ℝ) := by rfl

theorem capInterval_subset_extDom (xBar : WithTop ℝ≥0) : capInterval xBar ⊆ extDom xBar := by
  cases xBar with | top => exact subset_univ _ | coe c => exact Ico_subset_Iio_self

theorem zero_mem_capInterval {xBar : WithTop ℝ≥0} (hx : 0 < xBar) :
    (0 : ℝ) ∈ capInterval xBar := by
  cases xBar with
  | top => exact le_rfl
  | coe c => exact ⟨le_rfl, NNReal.coe_pos.mpr (WithTop.coe_pos.mp hx)⟩

theorem zero_mem_extDom {xBar : WithTop ℝ≥0} (hx : 0 < xBar) : (0 : ℝ) ∈ extDom xBar :=
  capInterval_subset_extDom xBar (zero_mem_capInterval hx)

theorem isOpen_extDom (xBar : WithTop ℝ≥0) : IsOpen (extDom xBar) := by
  cases xBar with | top => exact isOpen_univ | coe c => exact isOpen_Iio

theorem mem_extDom_of_le {xBar : WithTop ℝ≥0} {x y : ℝ} (hle : x ≤ y) (hy : y ∈ extDom xBar) :
    x ∈ extDom xBar := by
  cases xBar with | top => trivial | coe c => exact lt_of_le_of_lt hle hy

theorem nonneg_mem_capInterval_of_mem_extDom {xBar : WithTop ℝ≥0} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ∈ extDom xBar) : x ∈ capInterval xBar := by
  cases xBar with | top => exact hx0 | coe c => exact ⟨hx0, hx⟩

private lemma Icc_zero_subset_capInterval {xBar : WithTop ℝ≥0} {y : ℝ} (hy : y ∈ capInterval xBar) :
    Icc 0 y ⊆ capInterval xBar := fun _ hx ↦
  nonneg_mem_capInterval_of_mem_extDom hx.1
    (mem_extDom_of_le hx.2 (capInterval_subset_extDom xBar hy))

private lemma extDom_eq_Iic_union_capInterval {xBar : WithTop ℝ≥0} (hx : 0 < xBar) :
    extDom xBar = Iic 0 ∪ capInterval xBar := by
  ext x; constructor
  · intro h; rcases le_total x 0 with hx0 | hx0
    · exact Or.inl hx0
    · exact Or.inr (nonneg_mem_capInterval_of_mem_extDom hx0 h)
  · rintro (hx0 | h)
    · exact mem_extDom_of_le hx0 (zero_mem_extDom hx)
    · exact capInterval_subset_extDom xBar h

/-- Regularity predicate for a delay function `θ : ℝ → ℝ` with saturation bound
`xBar : WithTop ℝ≥0`: `0 < xBar`, `θ` is continuous and strictly increasing on `[0, xBar)`, and
`θ x → +∞` as `x → xBar⁻`. -/
def IsDelayMap (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) : Prop :=
  0 < xBar ∧ ContinuousOn θ (capInterval xBar) ∧ StrictMonoOn θ (capInterval xBar) ∧
    match xBar with
    | ⊤ => Tendsto θ atTop atTop
    | (c : ℝ≥0) => Tendsto θ (𝓝[<] (c : ℝ)) atTop

theorem isDelayMap_def (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) :
    IsDelayMap xBar θ ↔
      0 < xBar ∧ ContinuousOn θ (capInterval xBar) ∧ StrictMonoOn θ (capInterval xBar) ∧
        match xBar with
        | ⊤ => Tendsto θ atTop atTop
        | (c : ℝ≥0) => Tendsto θ (𝓝[<] (c : ℝ)) atTop :=
  by rfl

@[simp, grind =]
theorem isDelayMap_iff (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) :
    IsDelayMap xBar θ ↔
      0 < xBar ∧ ContinuousOn θ (capInterval xBar) ∧ StrictMonoOn θ (capInterval xBar) ∧
        match xBar with
        | ⊤ => Tendsto θ atTop atTop
        | (c : ℝ≥0) => Tendsto θ (𝓝[<] (c : ℝ)) atTop :=
  by rfl

theorem isDelayMap_top_iff (θ : ℝ → ℝ) :
    IsDelayMap ⊤ θ ↔ ContinuousOn θ (Ici 0) ∧ StrictMonoOn θ (Ici 0) ∧ Tendsto θ atTop atTop := by
  simp

theorem isDelayMap_coe_iff (c : ℝ≥0) (θ : ℝ → ℝ) :
    IsDelayMap (c : WithTop ℝ≥0) θ ↔
      0 < c ∧ ContinuousOn θ (Ico 0 (c : ℝ)) ∧ StrictMonoOn θ (Ico 0 (c : ℝ)) ∧
        Tendsto θ (𝓝[<] (c : ℝ)) atTop := by
  rw [isDelayMap_def, capInterval_coe]; exact and_congr WithTop.coe_pos Iff.rfl

namespace IsDelayMap

variable {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ}

theorem pos (hθ : IsDelayMap xBar θ) : 0 < xBar := (isDelayMap_iff xBar θ).mp hθ |>.1
theorem continuousOn (hθ : IsDelayMap xBar θ) : ContinuousOn θ (capInterval xBar) :=
  (isDelayMap_iff xBar θ).mp hθ |>.2.1
theorem strictMonoOn (hθ : IsDelayMap xBar θ) : StrictMonoOn θ (capInterval xBar) :=
  (isDelayMap_iff xBar θ).mp hθ |>.2.2.1
theorem monotoneOn (hθ : IsDelayMap xBar θ) : MonotoneOn θ (capInterval xBar) :=
  hθ.strictMonoOn.monotoneOn
theorem zero_mem_capInterval (hθ : IsDelayMap xBar θ) : (0 : ℝ) ∈ capInterval xBar :=
  Papers.arxiv_2306_16256.zero_mem_capInterval hθ.pos
theorem zero_mem_extDom (hθ : IsDelayMap xBar θ) : (0 : ℝ) ∈ extDom xBar :=
  Papers.arxiv_2306_16256.zero_mem_extDom hθ.pos
theorem tendsto_top (hθ : IsDelayMap ⊤ θ) : Tendsto θ atTop atTop :=
  ((isDelayMap_top_iff θ).mp hθ).2.2
theorem tendsto_coe {c : ℝ≥0} (hθ : IsDelayMap (c : WithTop ℝ≥0) θ) :
    Tendsto θ (𝓝[<] (c : ℝ)) atTop := ((isDelayMap_coe_iff c θ).mp hθ).2.2.2

theorem exists_mem_capInterval_eq (hθ : IsDelayMap xBar θ) {w : ℝ} (hw : θ 0 ≤ w) :
    ∃ x ∈ capInterval xBar, θ x = w := by
  cases xBar with
  | top =>
    obtain ⟨R, hRw, hR0⟩ :=
      ((hθ.tendsto_top.eventually (eventually_ge_atTop w)).and
        (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨x, hx, hx_eq⟩ :=
      intermediate_value_Icc hR0 (hθ.continuousOn.mono fun _ h ↦ h.1) ⟨hw, hRw⟩
    exact ⟨x, hx.1, hx_eq⟩
  | coe c =>
    have hc : (0 : ℝ) < c := NNReal.coe_pos.mpr (WithTop.coe_pos.mp hθ.pos)
    obtain ⟨R, hRw, hR⟩ :=
      ((hθ.tendsto_coe.eventually (eventually_ge_atTop w)).and (Ioo_mem_nhdsLT hc)).exists
    have hsub := Icc_zero_subset_capInterval (xBar := (c : WithTop ℝ≥0)) ⟨hR.1.le, hR.2⟩
    obtain ⟨x, hx, hx_eq⟩ :=
      intermediate_value_Icc hR.1.le (hθ.continuousOn.mono hsub) ⟨hw, hRw⟩
    exact ⟨x, hsub hx, hx_eq⟩

end IsDelayMap

end DelayDomain

/-! ### 2. Negative linear extension -/

section DelayExtension

/-- Linear negative extension of `θ : ℝ → ℝ`: `θ x` for `0 ≤ x` and `θ 0 + x` for `x < 0`. -/
def delayExt (θ : ℝ → ℝ) (x : ℝ) : ℝ := if 0 ≤ x then θ x else θ 0 + x

theorem delayExt_def (θ : ℝ → ℝ) (x : ℝ) :
    delayExt θ x = if 0 ≤ x then θ x else θ 0 + x := by rfl

@[simp, grind =]
theorem delayExt_of_nonneg (θ : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) : delayExt θ x = θ x := by
  rw [delayExt_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =]
theorem delayExt_of_neg (θ : ℝ → ℝ) {x : ℝ} (hx : x < 0) : delayExt θ x = θ 0 + x := by
  rw [delayExt_def, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]

@[grind =]
theorem delayExt_zero (θ : ℝ → ℝ) : delayExt θ 0 = θ 0 := by simp

private lemma delayExt_eqOn_Iic (θ : ℝ → ℝ) : EqOn (delayExt θ) (fun x ↦ θ 0 + x) (Iic 0) :=
  fun _ hx ↦ by rcases eq_or_lt_of_le (mem_Iic.mp hx) with rfl | h <;> simp [*]

private lemma delayExt_eqOn_capInterval (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) :
    EqOn (delayExt θ) θ (capInterval xBar) := fun _ hx ↦
  delayExt_of_nonneg θ (by cases xBar with | top => exact hx | coe c => exact hx.1)

/-- Under `IsDelayMap xBar θ`, `delayExt θ` is continuous on the extended domain `extDom xBar`. -/
theorem continuousOn_delayExt {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ) :
    ContinuousOn (delayExt θ) (extDom xBar) := by
  intro x hx
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · refine (((continuousAt_const (y := θ 0)).add continuousAt_id).congr_of_eventuallyEq
      ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hneg] with y hy; exact delayExt_of_neg θ hy
  · rw [extDom_eq_Iic_union_capInterval hθ.pos, continuousWithinAt_union]
    exact ⟨((continuous_const.add continuous_id).continuousOn.congr (delayExt_eqOn_Iic θ)) 0
        (le_rfl : (0 : ℝ) ≤ 0),
      (hθ.continuousOn.congr (delayExt_eqOn_capInterval xBar θ)) 0 hθ.zero_mem_capInterval⟩
  · have hw := (hθ.continuousOn.congr (delayExt_eqOn_capInterval xBar θ)) x
      (nonneg_mem_capInterval_of_mem_extDom hpos.le hx)
    exact (continuousWithinAt_inter (Ioi_mem_nhds hpos)).mp
      (hw.mono fun y hy ↦ nonneg_mem_capInterval_of_mem_extDom hy.2.le hy.1)

/-- Under `IsDelayMap xBar θ`, `delayExt θ` is strictly increasing on `extDom xBar`. -/
theorem strictMonoOn_delayExt {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ) :
    StrictMonoOn (delayExt θ) (extDom xBar) := by
  intro x hx y hy hxy
  rcases le_or_gt 0 x with hx0 | hx0
  · have hy0 : 0 ≤ y := le_trans hx0 hxy.le
    rw [delayExt_of_nonneg θ hx0, delayExt_of_nonneg θ hy0]
    exact hθ.strictMonoOn (nonneg_mem_capInterval_of_mem_extDom hx0 hx)
      (nonneg_mem_capInterval_of_mem_extDom hy0 hy) hxy
  · rw [delayExt_of_neg θ hx0]
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [delayExt_of_nonneg θ hy0]
      linarith [hθ.monotoneOn hθ.zero_mem_capInterval
        (nonneg_mem_capInterval_of_mem_extDom hy0 hy) hy0]
    · rw [delayExt_of_neg θ hy0]; linarith

/-- The negative linear extension diverges to `-∞` as `x → -∞`. -/
theorem tendsto_delayExt_atBot (θ : ℝ → ℝ) : Tendsto (delayExt θ) atBot atBot := by
  have hlin : Tendsto (fun x : ℝ ↦ θ 0 + x) atBot atBot := tendsto_const_nhds.add_atBot tendsto_id
  exact hlin.congr' (eventually_lt_atBot (0 : ℝ) |>.mono fun x hx ↦ (delayExt_of_neg θ hx).symm)

/-- For `xBar = ⊤`, `delayExt θ` diverges to `+∞` as `x → +∞`. -/
theorem tendsto_delayExt_top {θ : ℝ → ℝ} (hθ : IsDelayMap ⊤ θ) :
    Tendsto (delayExt θ) atTop atTop :=
  hθ.tendsto_top.congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hx ↦ (delayExt_of_nonneg θ hx).symm)

/-- For `xBar = (c : ℝ≥0)`, `delayExt θ` diverges to `+∞` as `x → c⁻`. -/
theorem tendsto_delayExt_coe {c : ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap (c : WithTop ℝ≥0) θ) :
    Tendsto (delayExt θ) (𝓝[<] (c : ℝ)) atTop := by
  have hc : (0 : ℝ) < c := NNReal.coe_pos.mpr (WithTop.coe_pos.mp hθ.pos)
  exact hθ.tendsto_coe.congr'
    (Filter.Eventually.mono (Ioo_mem_nhdsLT hc) fun _ hx ↦ (delayExt_of_nonneg θ hx.1.le).symm)

/-- Every real value `w` is attained on `extDom xBar` by `delayExt θ`. -/
theorem exists_delayExt_eq {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ) (w : ℝ) :
    ∃ x ∈ extDom xBar, delayExt θ x = w := by
  rcases le_or_gt w (θ 0) with hw | hw
  · refine ⟨w - θ 0, mem_extDom_of_le (sub_nonpos.mpr hw) hθ.zero_mem_extDom, ?_⟩
    rcases eq_or_lt_of_le hw with rfl | hlt
    · simp
    · rw [delayExt_of_neg θ (sub_neg.mpr hlt)]; ring
  · obtain ⟨x, hx, hxeq⟩ := hθ.exists_mem_capInterval_eq hw.le
    have hx0 : 0 ≤ x := by cases xBar with | top => exact hx | coe c => exact hx.1
    exact ⟨x, capInterval_subset_extDom xBar hx, by rw [delayExt_of_nonneg θ hx0, hxeq]⟩

/-- Every real value `w` is attained at a unique point of `extDom xBar` by `delayExt θ`. -/
theorem existsUnique_delayExt_eq {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ)
    (w : ℝ) : ∃! x, x ∈ extDom xBar ∧ delayExt θ x = w := by
  obtain ⟨x, hx, hxeq⟩ := exists_delayExt_eq hθ w
  exact ⟨x, ⟨hx, hxeq⟩, fun y ⟨hy, hyeq⟩ ↦
    (strictMonoOn_delayExt hθ).injOn hy hx (hyeq.trans hxeq.symm)⟩

end DelayExtension

/-! ### 3. Global extended inverse -/

section DelayInverse

/-- Global inverse of the negative linear extension of `θ : ℝ → ℝ` on `extDom xBar`. -/
def delayInv (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) (w : ℝ) : ℝ :=
  sSup {x : ℝ | x ∈ extDom xBar ∧ delayExt θ x ≤ w}

theorem delayInv_def (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) (w : ℝ) :
    delayInv xBar θ w = sSup {x : ℝ | x ∈ extDom xBar ∧ delayExt θ x ≤ w} := by rfl

section GeneralProps

variable {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ)
include hθ

private lemma sublevel_delayExt_eq_Iic {x₀ w : ℝ} (hx₀ : x₀ ∈ extDom xBar)
    (hEq : delayExt θ x₀ = w) : {x : ℝ | x ∈ extDom xBar ∧ delayExt θ x ≤ w} = Iic x₀ := by
  ext x; simp only [mem_ofPred_eq, mem_Iic]
  exact ⟨fun ⟨hx, hle⟩ ↦ ((strictMonoOn_delayExt hθ).le_iff_le hx hx₀).mp (hEq ▸ hle),
    fun hle ↦ ⟨mem_extDom_of_le hle hx₀,
      hEq ▸ (strictMonoOn_delayExt hθ).monotoneOn (mem_extDom_of_le hle hx₀) hx₀ hle⟩⟩

theorem delayInv_eq_of_eq {x w : ℝ} (hx : x ∈ extDom xBar) (hEq : delayExt θ x = w) :
    delayInv xBar θ w = x := by
  rw [delayInv_def, sublevel_delayExt_eq_Iic hθ hx hEq, csSup_Iic]

theorem delayInv_mem_extDom (w : ℝ) : delayInv xBar θ w ∈ extDom xBar := by
  obtain ⟨x, hx, hEq⟩ := exists_delayExt_eq hθ w; rwa [delayInv_eq_of_eq hθ hx hEq]

theorem delayExt_delayInv (w : ℝ) : delayExt θ (delayInv xBar θ w) = w := by
  obtain ⟨x, hx, hEq⟩ := exists_delayExt_eq hθ w; rwa [delayInv_eq_of_eq hθ hx hEq]

theorem delayInv_delayExt {x : ℝ} (hx : x ∈ extDom xBar) : delayInv xBar θ (delayExt θ x) = x :=
  delayInv_eq_of_eq hθ hx rfl

theorem delayInv_eq_iff (w x : ℝ) :
    delayInv xBar θ w = x ↔ x ∈ extDom xBar ∧ delayExt θ x = w :=
  ⟨fun h ↦ h ▸ ⟨delayInv_mem_extDom hθ w, delayExt_delayInv hθ w⟩,
    fun ⟨hx, hEq⟩ ↦ delayInv_eq_of_eq hθ hx hEq⟩

theorem delayInv_apply {x : ℝ} (hx : x ∈ capInterval xBar) : delayInv xBar θ (θ x) = x := by
  have hx0 : 0 ≤ x := by cases xBar with | top => exact hx | coe c => exact hx.1
  rw [← delayExt_of_nonneg θ hx0]; exact delayInv_delayExt hθ (capInterval_subset_extDom xBar hx)

theorem delayInv_zero : delayInv xBar θ (θ 0) = 0 :=
  delayInv_apply hθ hθ.zero_mem_capInterval

theorem delayInv_of_le_base {w : ℝ} (hw : w ≤ θ 0) : delayInv xBar θ w = w - θ 0 := by
  refine delayInv_eq_of_eq hθ (mem_extDom_of_le (sub_nonpos.mpr hw) hθ.zero_mem_extDom) ?_
  rcases eq_or_lt_of_le hw with rfl | hlt
  · simp
  · rw [delayExt_of_neg θ (sub_neg.mpr hlt)]; ring

theorem strictMono_delayInv : StrictMono (delayInv xBar θ) := by
  intro w₁ w₂ hlt; by_contra hle
  have hmono := (strictMonoOn_delayExt hθ).monotoneOn
    (delayInv_mem_extDom hθ w₂) (delayInv_mem_extDom hθ w₁) (not_lt.mp hle)
  rw [delayExt_delayInv hθ w₂, delayExt_delayInv hθ w₁] at hmono; exact not_le.mpr hlt hmono

theorem delayInv_nonneg_iff (w : ℝ) : 0 ≤ delayInv xBar θ w ↔ θ 0 ≤ w := by
  nth_rw 1 [← delayInv_zero hθ]; exact (strictMono_delayInv hθ).le_iff_le

theorem delayInv_pos_iff (w : ℝ) : 0 < delayInv xBar θ w ↔ θ 0 < w := by
  nth_rw 1 [← delayInv_zero hθ]; exact (strictMono_delayInv hθ).lt_iff_lt

theorem delayInv_mem_capInterval {w : ℝ} (hw : θ 0 ≤ w) :
    delayInv xBar θ w ∈ capInterval xBar :=
  nonneg_mem_capInterval_of_mem_extDom ((delayInv_nonneg_iff hθ w).mpr hw)
    (delayInv_mem_extDom hθ w)

theorem apply_delayInv {w : ℝ} (hw : θ 0 ≤ w) : θ (delayInv xBar θ w) = w := by
  rw [← delayExt_of_nonneg θ ((delayInv_nonneg_iff hθ w).mpr hw), delayExt_delayInv hθ w]

/-- Global continuity of `delayInv xBar θ`. -/
theorem continuous_delayInv : Continuous (delayInv xBar θ) := by
  rw [Metric.continuous_iff]; intro w ε hε
  set x := delayInv xBar θ w; have hx := delayInv_mem_extDom hθ w
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.isOpen_iff.mp (isOpen_extDom xBar) x hx
  set r := min (r₀ / 2) (ε / 2); have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hε)
  have hxp : x + r ∈ extDom xBar := hr₀_ball (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))
  have hxm : x - r ∈ extDom xBar := hr₀_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))
  have hwx : delayExt θ x = w := delayExt_delayInv hθ w
  have hδ₁ : 0 < delayExt θ (x + r) - w :=
    hwx ▸ sub_pos.mpr (strictMonoOn_delayExt hθ hx hxp (by linarith))
  have hδ₂ : 0 < w - delayExt θ (x - r) :=
    hwx ▸ sub_pos.mpr (strictMonoOn_delayExt hθ hxm hx (by linarith))
  set δ := min (delayExt θ (x + r) - w) (w - delayExt θ (x - r))
  refine ⟨δ, lt_min hδ₁ hδ₂, fun w' hw' ↦ ?_⟩
  rw [Real.dist_eq] at hw' ⊢
  have h1 := (abs_lt.mp hw').1; have h2 := (abs_lt.mp hw').2
  have hm1 := min_le_left (delayExt θ (x + r) - w) (w - delayExt θ (x - r))
  have hm2 := min_le_right (delayExt θ (x + r) - w) (w - delayExt θ (x - r))
  have hlow : x - r < delayInv xBar θ w' :=
    (delayInv_delayExt hθ hxm) ▸ strictMono_delayInv hθ (by linarith)
  have hhigh : delayInv xBar θ w' < x + r :=
    (delayInv_delayExt hθ hxp) ▸ strictMono_delayInv hθ (by linarith)
  have hr_lt : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem tendsto_delayInv_atBot : Tendsto (delayInv xBar θ) atBot atBot := by
  have hlin : Tendsto (fun w : ℝ ↦ w - θ 0) atBot atBot := tendsto_id.atBot_add tendsto_const_nhds
  exact hlin.congr' (eventually_le_atBot (θ 0) |>.mono fun w hw ↦ (delayInv_of_le_base hθ hw).symm)

end GeneralProps

section SpecializedProps

variable {θ : ℝ → ℝ}

theorem delayInv_lt_coe {c : ℝ≥0} (hθc : IsDelayMap (c : WithTop ℝ≥0) θ) (w : ℝ) :
    delayInv (c : WithTop ℝ≥0) θ w < (c : ℝ) := delayInv_mem_extDom hθc w

theorem tendsto_delayInv_atTop_coe {c : ℝ≥0} (hθc : IsDelayMap (c : WithTop ℝ≥0) θ) :
    Tendsto (delayInv (c : WithTop ℝ≥0) θ) atTop (𝓝 (c : ℝ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hc : (0 : ℝ) < c := NNReal.coe_pos.mpr (WithTop.coe_pos.mp hθc.pos)
  set x := max (0 : ℝ) ((c : ℝ) - ε / 2)
  have hx : x ∈ extDom (c : WithTop ℝ≥0) := max_lt hc (sub_lt_self _ (half_pos hε))
  refine ⟨delayExt θ x + 1, fun w hw ↦ ?_⟩
  have hxw : x < delayInv (c : WithTop ℝ≥0) θ w :=
    (delayInv_delayExt hθc hx) ▸ strictMono_delayInv hθc (by linarith)
  have hwc : delayInv (c : WithTop ℝ≥0) θ w < (c : ℝ) := delayInv_lt_coe hθc w
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hwc), neg_sub]
  linarith [le_max_right (0 : ℝ) ((c : ℝ) - ε / 2)]

theorem tendsto_delayInv_atTop_top (hθt : IsDelayMap ⊤ θ) :
    Tendsto (delayInv ⊤ θ) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro M
  refine ⟨delayExt θ M, fun w hw ↦ ?_⟩
  have hmono := (strictMono_delayInv hθt).monotone hw
  rwa [delayInv_delayExt hθt (trivial : M ∈ extDom ⊤)] at hmono

end SpecializedProps

end DelayInverse

/-! ### 4. Antiderivative potential, strict convexity, and recession -/

section DelayPotential

/-- Antiderivative potential `H(w) = ∫ z in (θ 0)..w, delayInv xBar θ z`. -/
def delayPotential (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ z in (θ 0)..w, delayInv xBar θ z

theorem delayPotential_def (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) (w : ℝ) :
    delayPotential xBar θ w = ∫ z in (θ 0)..w, delayInv xBar θ z := by rfl

@[simp, grind =]
theorem delayPotential_base (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) :
    delayPotential xBar θ (θ 0) = 0 := by simp [delayPotential_def]

private lemma delayInv_int {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ) (a b : ℝ) :
    IntervalIntegrable (delayInv xBar θ) volume a b :=
  (continuous_delayInv hθ).intervalIntegrable a b

private lemma const_mul_le_int_delayInv {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ)
    {a b : ℝ} (hab : a ≤ b) : (b - a) * delayInv xBar θ a ≤ ∫ z in a..b, delayInv xBar θ z := by
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (delayInv_int hθ a b)
      fun _ hz ↦ (strictMono_delayInv hθ).monotone hz.1

private lemma int_delayInv_le_const_mul {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ)
    {a b : ℝ} (hab : a ≤ b) : ∫ z in a..b, delayInv xBar θ z ≤ (b - a) * delayInv xBar θ b := by
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hab (delayInv_int hθ a b) intervalIntegrable_const
      fun _ hz ↦ (strictMono_delayInv hθ).monotone hz.2

private lemma convex_tangent_combo {a b x y z s c : ℝ} (hab : a + b = 1)
    (hz : z = a * x + b * y) : a * (s + c * (x - z)) + b * (s + c * (y - z)) = s := by
  linear_combination (s - c * z) * hab - c * hz

section PotentialGeneral

variable {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ)
include hθ

theorem delayPotential_sub (u v : ℝ) :
    delayPotential xBar θ v - delayPotential xBar θ u = ∫ z in u..v, delayInv xBar θ z := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (delayInv_int hθ (θ 0) u) (delayInv_int hθ u v)
  rw [delayPotential_def, delayPotential_def]; linarith

theorem hasDerivAt_delayPotential (w : ℝ) :
    HasDerivAt (delayPotential xBar θ) (delayInv xBar θ w) w :=
  ((continuous_delayInv hθ).integral_hasStrictDerivAt (θ 0) w).hasDerivAt

theorem differentiable_delayPotential : Differentiable ℝ (delayPotential xBar θ) :=
  fun w ↦ (hasDerivAt_delayPotential hθ w).differentiableAt

theorem deriv_delayPotential (w : ℝ) : deriv (delayPotential xBar θ) w = delayInv xBar θ w :=
  (hasDerivAt_delayPotential hθ w).deriv

theorem contDiff_one_delayPotential : ContDiff ℝ 1 (delayPotential xBar θ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_delayPotential hθ, ?_⟩
  rw [show deriv (delayPotential xBar θ) = delayInv xBar θ from funext (deriv_delayPotential hθ)]
  exact continuous_delayInv hθ

theorem continuous_delayPotential : Continuous (delayPotential xBar θ) :=
  (contDiff_one_delayPotential hθ).continuous

theorem delayPotential_add_mul_sub_lt {u v : ℝ} (hne : u ≠ v) :
    delayPotential xBar θ u + delayInv xBar θ u * (v - u) < delayPotential xBar θ v := by
  have hsub := delayPotential_sub hθ u v; set m := (u + v) / 2 with hm_def
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (delayInv_int hθ u m) (delayInv_int hθ m v)).symm
    have h1 := const_mul_le_int_delayInv hθ (by dsimp [m]; linarith : u ≤ m)
    have h2 := const_mul_le_int_delayInv hθ (by dsimp [m]; linarith : m ≤ v)
    have hm := mul_lt_mul_of_pos_left (strictMono_delayInv hθ (by dsimp [m]; linarith : u < m))
      (by dsimp [m]; linarith : 0 < v - m)
    linarith
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (delayInv_int hθ v m) (delayInv_int hθ m u)).symm
    have h1 := int_delayInv_le_const_mul hθ (by dsimp [m]; linarith : v ≤ m)
    have h2 := int_delayInv_le_const_mul hθ (by dsimp [m]; linarith : m ≤ u)
    have hm := mul_lt_mul_of_pos_left (strictMono_delayInv hθ (by dsimp [m]; linarith : m < u))
      (by dsimp [m]; linarith : 0 < m - v)
    rw [intervalIntegral.integral_symm] at hsub; linarith

theorem delayPotential_add_mul_sub_le (u v : ℝ) :
    delayPotential xBar θ u + delayInv xBar θ u * (v - u) ≤ delayPotential xBar θ v := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · exact (delayPotential_add_mul_sub_lt hθ hne).le

theorem strictConvexOn_univ_delayPotential : StrictConvexOn ℝ univ (delayPotential xBar θ) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set z := a * x + b * y with hz_def
  have hzx : z ≠ x := fun h ↦ hxy <| mul_left_cancel₀ hb.ne' (by
    dsimp [z] at h; linarith [show (a + b) * x = x by rw [hab, one_mul]])
  have hzy : z ≠ y := fun h ↦ hxy <| (mul_left_cancel₀ ha.ne' (by
    dsimp [z] at h; linarith [show (a + b) * y = y by rw [hab, one_mul]])).symm
  have hcomb := add_lt_add
    (mul_lt_mul_of_pos_left (delayPotential_add_mul_sub_lt hθ hzx) ha)
    (mul_lt_mul_of_pos_left (delayPotential_add_mul_sub_lt hθ hzy) hb)
  linarith [convex_tangent_combo hab hz_def (s := delayPotential xBar θ z) (c := delayInv xBar θ z)]

theorem convexOn_univ_delayPotential : ConvexOn ℝ univ (delayPotential xBar θ) :=
  (strictConvexOn_univ_delayPotential hθ).convexOn

theorem tendsto_recessionQuotient_delayPotential_neg (w₀ : ℝ) {d : ℝ} (hd : d < 0) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (delayPotential xBar θ (w₀ + t * d) - delayPotential xBar θ w₀))
      atTop atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_; have hnd : 0 < -d := neg_pos.mpr hd
  set K : ℝ := (M + 1) / (-d)
  obtain ⟨B, hB⟩ := tendsto_atBot_atBot.mp (tendsto_delayInv_atBot hθ) (-K)
  set B₁ := min w₀ B; set R := (delayPotential xBar θ B₁ - delayPotential xBar θ w₀) - (w₀ - B₁) * K
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * R + (M + 1)) atTop (𝓝 (M + 1)) := by
    simpa using (tendsto_inv_atTop_zero.mul_const R).add_const (M + 1)
  filter_upwards [eventually_ge_atTop (max 1 ((w₀ - B₁) / (-d))),
    hlim.eventually (Ici_mem_nhds (by linarith : M < M + 1))] with t ht hM
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ht)
  have htd : w₀ + t * d ≤ B₁ := by
    have hm := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) ht) hnd.le
    rw [div_mul_cancel₀ _ hnd.ne'] at hm; linarith
  have hsplit : delayPotential xBar θ (w₀ + t * d) - delayPotential xBar θ w₀ =
      (delayPotential xBar θ B₁ - delayPotential xBar θ w₀) -
        ∫ z in (w₀ + t * d)..B₁, delayInv xBar θ z := by
    have h1 := delayPotential_sub hθ B₁ (w₀ + t * d)
    rw [intervalIntegral.integral_symm] at h1; linarith
  have hint : ∫ z in (w₀ + t * d)..B₁, delayInv xBar θ z ≤ (B₁ - (w₀ + t * d)) * (-K) := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on htd (delayInv_int hθ _ _) intervalIntegrable_const
        fun z hz ↦ hB z (le_trans hz.2 (min_le_right _ _))
  have hdiff : R + t * (M + 1) ≤ delayPotential xBar θ (w₀ + t * d) - delayPotential xBar θ w₀ := by
    have hK : (-d) * K = M + 1 := mul_div_cancel₀ _ hnd.ne'
    have hcalc : R + t * (M + 1) =
        (delayPotential xBar θ B₁ - delayPotential xBar θ w₀) - (B₁ - (w₀ + t * d)) * (-K) := by
      rw [← hK]; dsimp [R]; ring
    linarith
  have hquot := mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ht_pos).le
  simp only [mul_add, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul] at hquot
  exact le_trans hM hquot

private lemma delayPotential_recession_lower {w₀ d B a t : ℝ} (ht : 0 < t)
    (hB : ∀ z, B ≤ z → a ≤ delayInv xBar θ z) (htd : max w₀ B ≤ w₀ + t * d) :
    t⁻¹ * ((delayPotential xBar θ (max w₀ B) - delayPotential xBar θ w₀) -
      (max w₀ B - w₀) * a) + a * d ≤
      t⁻¹ * (delayPotential xBar θ (w₀ + t * d) - delayPotential xBar θ w₀) := by
  set B₁ := max w₀ B
  have hsplit : delayPotential xBar θ (w₀ + t * d) - delayPotential xBar θ w₀ =
      (delayPotential xBar θ B₁ - delayPotential xBar θ w₀) +
        ∫ z in B₁..(w₀ + t * d), delayInv xBar θ z := by
    rw [← delayPotential_sub hθ B₁ (w₀ + t * d)]; ring
  have hint : (w₀ + t * d - B₁) * a ≤ ∫ z in B₁..(w₀ + t * d), delayInv xBar θ z := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on htd intervalIntegrable_const (delayInv_int hθ _ _)
        fun z hz ↦ hB z (le_trans (le_max_right _ _) hz.1)
  have hdiff : ((delayPotential xBar θ B₁ - delayPotential xBar θ w₀) - (B₁ - w₀) * a) +
      t * (a * d) ≤ delayPotential xBar θ (w₀ + t * d) - delayPotential xBar θ w₀ := by
    have hcalc : ((delayPotential xBar θ B₁ - delayPotential xBar θ w₀) - (B₁ - w₀) * a) +
        t * (a * d) =
        (delayPotential xBar θ B₁ - delayPotential xBar θ w₀) + (w₀ + t * d - B₁) * a := by ring
    linarith
  simpa [mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne'] using
    mul_le_mul_of_nonneg_left hdiff (inv_pos.mpr ht).le

private lemma convex_epigraph_delayPotential_ereal :
    Convex ℝ {p : ℝ × ℝ | (delayPotential xBar θ p.1 : EReal) ≤ (p.2 : EReal)} := by
  simpa only [mem_univ, true_and, EReal.coe_le_coe_iff] using
    (convexOn_univ_delayPotential hθ).convex_epigraph

private lemma lowerSemicontinuous_delayPotential_ereal :
    LowerSemicontinuous (fun w : ℝ ↦ (delayPotential xBar θ w : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_delayPotential hθ)).lowerSemicontinuous

end PotentialGeneral

section PotentialRecession

private lemma isProper_delayPotential_ereal (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) :
    TauCeti.IsProper (fun w : ℝ ↦ (delayPotential xBar θ w : EReal)) :=
  TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

theorem tendsto_recessionQuotient_delayPotential_zero (xBar : WithTop ℝ≥0) (θ : ℝ → ℝ) (w₀ : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (delayPotential xBar θ (w₀ + t * 0) - delayPotential xBar θ w₀))
      atTop (𝓝 0) := by simp

theorem tendsto_recessionQuotient_delayPotential_pos_coe {c : ℝ≥0} {θ : ℝ → ℝ}
    (hθc : IsDelayMap (c : WithTop ℝ≥0) θ) (w₀ : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto
      (fun t : ℝ ↦ t⁻¹ * (delayPotential (c : WithTop ℝ≥0) θ (w₀ + t * d) -
        delayPotential (c : WithTop ℝ≥0) θ w₀))
      atTop (𝓝 ((c : ℝ) * d)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; set a : ℝ := (c : ℝ) - ε / (2 * d)
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((tendsto_delayInv_atTop_coe hθc).eventually
    (Ioi_mem_nhds (sub_lt_self _ (div_pos hε (mul_pos zero_lt_two hd)))))
  set R := (delayPotential (c : WithTop ℝ≥0) θ (max w₀ B) -
    delayPotential (c : WithTop ℝ≥0) θ w₀) - (max w₀ B - w₀) * a
  have had : a * d = (c : ℝ) * d - ε / 2 := by
    dsimp [a]; rw [sub_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ hd.ne']
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * R + ((c : ℝ) * d - ε / 2))
      atTop (𝓝 ((c : ℝ) * d - ε / 2)) := by
    simpa using (tendsto_inv_atTop_zero.mul_const R).add_const ((c : ℝ) * d - ε / 2)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (max 1 ((max w₀ B - w₀) / d))).and
    (hlim.eventually (Ioi_mem_nhds (by linarith : (c : ℝ) * d - ε < (c : ℝ) * d - ε / 2))))
  refine ⟨T, fun t ht ↦ ?_⟩; obtain ⟨htb, hεl⟩ := hT t ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) htb)
  have htd : max w₀ B ≤ w₀ + t * d := by
    have hm := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) htb) hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at hm; linarith
  have hup_int : ∫ z in w₀..(w₀ + t * d), delayInv (c : WithTop ℝ≥0) θ z ≤ t * ((c : ℝ) * d) := by
    have h : ∫ z in w₀..(w₀ + t * d), delayInv (c : WithTop ℝ≥0) θ z ≤
        ∫ _ in w₀..(w₀ + t * d), (c : ℝ) :=
      intervalIntegral.integral_mono_on
        (le_add_of_nonneg_right (mul_nonneg ht_pos.le hd.le))
        (delayInv_int hθc _ _) intervalIntegrable_const fun z _ ↦ (delayInv_lt_coe hθc z).le
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
    linarith [show (t * d) * (c : ℝ) = t * ((c : ℝ) * d) by ring]
  have hup : t⁻¹ * (delayPotential (c : WithTop ℝ≥0) θ (w₀ + t * d) -
      delayPotential (c : WithTop ℝ≥0) θ w₀) ≤ (c : ℝ) * d := by
    rw [delayPotential_sub hθc]
    simpa [← mul_assoc, inv_mul_cancel₀ ht_pos.ne'] using
      mul_le_mul_of_nonneg_left hup_int (inv_pos.mpr ht_pos).le
  have hlow := delayPotential_recession_lower hθc ht_pos (fun z hz ↦ (hB z hz).le) htd
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

theorem tendsto_recessionQuotient_delayPotential_pos_top {θ : ℝ → ℝ} (hθt : IsDelayMap ⊤ θ)
    (w₀ : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (delayPotential ⊤ θ (w₀ + t * d) - delayPotential ⊤ θ w₀))
      atTop atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_; set K : ℝ := (M + 1) / d
  obtain ⟨B, hB⟩ := tendsto_atTop_atTop.mp (tendsto_delayInv_atTop_top hθt) K
  set R := (delayPotential ⊤ θ (max w₀ B) - delayPotential ⊤ θ w₀) - (max w₀ B - w₀) * K
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * R + (M + 1)) atTop (𝓝 (M + 1)) := by
    simpa using (tendsto_inv_atTop_zero.mul_const R).add_const (M + 1)
  filter_upwards [eventually_ge_atTop (max 1 ((max w₀ B - w₀) / d)),
    hlim.eventually (Ici_mem_nhds (by linarith : M < M + 1))] with t ht hM
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) ht)
  have htd : max w₀ B ≤ w₀ + t * d := by
    have hm := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) ht) hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at hm; linarith
  have hlow := delayPotential_recession_lower hθt ht_pos hB htd
  have hdK : K * d = M + 1 := div_mul_cancel₀ _ hd.ne'
  linarith

theorem tendsto_recessionQuotient_delayPotential_ereal {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ}
    (hθ : IsDelayMap xBar θ) (w₀ d : ℝ) :
    Tendsto
      (fun t : ℝ ↦
        ((t⁻¹ * (delayPotential xBar θ (w₀ + t * d) - delayPotential xBar θ w₀) : ℝ) : EReal))
      atTop (𝓝 (TauCeti.recessionFun (fun w : ℝ ↦ (delayPotential xBar θ w : EReal)) d)) := by
  have htend := TauCeti.tendsto_recessionQuotient_atTop_recessionFun
    (isProper_delayPotential_ereal xBar θ) (convex_epigraph_delayPotential_ereal hθ)
    (lowerSemicontinuous_delayPotential_ereal hθ) (x₀ := w₀) (EReal.coe_ne_top _) d
  exact htend.congr fun t ↦ by simp [EReal.coe_mul, EReal.coe_sub]

theorem recessionFun_delayPotential_neg {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ)
    {d : ℝ} (hd : d < 0) :
    TauCeti.recessionFun (fun w : ℝ ↦ (delayPotential xBar θ w : EReal)) d = ⊤ :=
  tendsto_nhds_unique (tendsto_recessionQuotient_delayPotential_ereal hθ 0 d)
    (EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_recessionQuotient_delayPotential_neg hθ 0 hd))

theorem recessionFun_delayPotential_zero {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ}
    (_hθ : IsDelayMap xBar θ) :
    TauCeti.recessionFun (fun w : ℝ ↦ (delayPotential xBar θ w : EReal)) 0 = 0 :=
  TauCeti.recessionFun_zero (isProper_delayPotential_ereal xBar θ)

theorem recessionFun_delayPotential_pos_coe {c : ℝ≥0} {θ : ℝ → ℝ}
    (hθc : IsDelayMap (c : WithTop ℝ≥0) θ) {d : ℝ} (hd : 0 < d) :
    TauCeti.recessionFun (fun w : ℝ ↦ (delayPotential (c : WithTop ℝ≥0) θ w : EReal)) d =
      (((c : ℝ) * d : ℝ) : EReal) :=
  tendsto_nhds_unique (tendsto_recessionQuotient_delayPotential_ereal hθc 0 d)
    (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (tendsto_recessionQuotient_delayPotential_pos_coe hθc 0 hd))

theorem recessionFun_delayPotential_pos_top {θ : ℝ → ℝ} (hθt : IsDelayMap ⊤ θ) {d : ℝ}
    (hd : 0 < d) :
    TauCeti.recessionFun (fun w : ℝ ↦ (delayPotential ⊤ θ w : EReal)) d = ⊤ :=
  tendsto_nhds_unique (tendsto_recessionQuotient_delayPotential_ereal hθt 0 d)
    (EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_recessionQuotient_delayPotential_pos_top hθt 0 hd))

/-- Extended-real recession function `H^∞(d)` of `delayPotential xBar θ`, matching Appendix A of
the source paper: `+∞` for `d < 0`, `0` for `d = 0`, and `xBar * d` for `d > 0`. -/
theorem recessionFun_delayPotential {xBar : WithTop ℝ≥0} {θ : ℝ → ℝ} (hθ : IsDelayMap xBar θ)
    (d : ℝ) :
    TauCeti.recessionFun (fun w : ℝ ↦ (delayPotential xBar θ w : EReal)) d =
      if d < 0 then ⊤
      else if d = 0 then 0
      else match xBar with | ⊤ => ⊤ | (c : ℝ≥0) => (((c : ℝ) * d : ℝ) : EReal) := by
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · simp [hneg, recessionFun_delayPotential_neg hθ hneg]
  · simp [recessionFun_delayPotential_zero hθ]
  · simp only [not_lt.mpr hpos.le, ↓reduceIte, hpos.ne']
    cases xBar with
    | top => exact recessionFun_delayPotential_pos_top hθ hpos
    | coe c => exact recessionFun_delayPotential_pos_coe hθ hpos

end PotentialRecession

end DelayPotential

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness (`xBar = ⊤`): the affine delay map `x ↦ 1 + x` satisfies `IsDelayMap ⊤`. -/
theorem isDelayMap_top_affine_one : IsDelayMap ⊤ (fun x : ℝ ↦ 1 + x) := by
  rw [isDelayMap_top_iff]
  exact ⟨(continuous_const.add continuous_id).continuousOn, fun _ _ _ _ h ↦ by linarith,
    tendsto_atTop_add_const_left atTop 1 tendsto_id⟩

theorem delayExt_affine_one (x : ℝ) : delayExt (fun y : ℝ ↦ 1 + y) x = 1 + x := by
  rw [delayExt_def]; split_ifs <;> ring

theorem delayInv_top_affine_one (w : ℝ) : delayInv ⊤ (fun x : ℝ ↦ 1 + x) w = w - 1 := by
  refine delayInv_eq_of_eq isDelayMap_top_affine_one (trivial : w - 1 ∈ extDom ⊤) ?_
  rw [delayExt_affine_one]; ring

theorem delayPotential_top_affine_one (w : ℝ) :
    delayPotential ⊤ (fun x : ℝ ↦ 1 + x) w = (w - 1) ^ 2 / 2 := by
  have hderiv : ∀ x ∈ uIcc (1 : ℝ) w,
      HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2 / 2) (delayInv ⊤ (fun y : ℝ ↦ 1 + y) x) x := by
    intro x _; rw [delayInv_top_affine_one]
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2 / 2) ((2 * (x - 1) ^ 1 * 1) / 2) x :=
      (((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2
    convert h1 using 1; ring
  rw [delayPotential_def, show (1 + (0 : ℝ)) = 1 by ring,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_delayInv isDelayMap_top_affine_one).intervalIntegrable _ _)]
  ring

/-- Positive finite-capacity witness (`xBar = 1`): the normalized M/M/1 waiting time
`x ↦ x / (1 - x)` satisfies `IsDelayMap 1`, even though `θ 0 = 0`. -/
theorem isDelayMap_coe_one_mm1 : IsDelayMap (1 : WithTop ℝ≥0) (fun x : ℝ ↦ x / (1 - x)) := by
  rw [← WithTop.coe_one, isDelayMap_coe_iff]
  refine ⟨zero_lt_one, continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      fun x hx ↦ sub_ne_zero.mpr (ne_of_gt hx.2), ?_, ?_⟩
  · intro x hx y hy hxy
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2; have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
    rw [← sub_pos, show y / (1 - y) - x / (1 - x) = (y - x) / ((1 - x) * (1 - y)) by
      field_simp [hx1.ne', hy1.ne']; ring]
    exact div_pos (sub_pos.mpr hxy) (mul_pos hx1 hy1)
  · have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_mem_nhdsWithin.mono fun x hx ↦ sub_pos.mpr hx⟩
      have hlim : ContinuousWithinAt (fun x : ℝ ↦ 1 - x) (Iio 1) 1 :=
        (continuousAt_const.sub continuousAt_id).continuousWithinAt
      simpa using hlim.tendsto
    refine ((tendsto_inv_nhdsGT_zero.comp hsub).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with x (hx : x < 1)
    have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
    dsimp only [Function.comp_apply]; field_simp [hx1]; ring

theorem delayInv_coe_one_mm1 (w : ℝ) :
    delayInv (1 : WithTop ℝ≥0) (fun x : ℝ ↦ x / (1 - x)) w = if 0 ≤ w then w / (1 + w) else w := by
  by_cases hw : 0 ≤ w
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
    have hmem : w / (1 + w) ∈ extDom (1 : WithTop ℝ≥0) := by
      rw [← WithTop.coe_one, extDom_coe]; exact (div_lt_one (by linarith)).mpr (by linarith)
    refine delayInv_eq_of_eq isDelayMap_coe_one_mm1 hmem ?_
    rw [delayExt_of_nonneg _ (div_nonneg hw (by linarith))]
    have hpos : 0 < 1 + w := by linarith
    field_simp [hpos.ne']; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    have hle : w ≤ (0 : ℝ) / (1 - 0) := by simpa using (not_le.mp hw).le
    simpa using delayInv_of_le_base isDelayMap_coe_one_mm1 hle

/-- Sharpness witness: the identity `x ↦ x` is continuous and strictly increasing on `[0, 1)`,
yet fails `IsDelayMap 1` because it stays bounded as `x → 1⁻`. -/
theorem not_isDelayMap_coe_one_id : ¬ IsDelayMap (1 : WithTop ℝ≥0) (fun x : ℝ ↦ x) := by
  intro h; rw [← WithTop.coe_one] at h
  have hbound : ∀ᶠ x : ℝ in 𝓝[<] 1, x ≤ 1 :=
    eventually_mem_nhdsWithin.mono fun _ hx ↦ (mem_Iio.mp hx).le
  obtain ⟨x, hx1, hx2⟩ :=
    (hbound.and (h.tendsto_coe.eventually (eventually_gt_atTop (1 : ℝ)))).exists
  linarith

end Witnesses

end Papers.arxiv_2306_16256

end
