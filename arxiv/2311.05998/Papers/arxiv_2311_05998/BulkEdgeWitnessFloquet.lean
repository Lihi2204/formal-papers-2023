module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05998.BulkEdgeTheorem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Layered Unit-Cell Floquet Extensions for Bulk–Edge Witnesses

This module constructs the piecewise-constant symmetric 3-layer 1-periodic dielectric geometry
(`cellS`, `layerEps`), the shared `κ = π` band gap `(gapLow, gapHigh)`, the single-cell ODE
state evolution and frequency-derivative (`cellState`, `cellStateWDeriv`), the periodic Floquet
extensions (`floquetExt`, `dfloquetExt`), exponential decay/integrability on the half-line, and
the band-edge mirror-parity characterization (`edge_mode_props`) used by `BulkEdgeWitness.lean`.

## Main definitions

* `Papers.arxiv_2311_05998.cellS`, `Papers.arxiv_2311_05998.layerEps`
* `Papers.arxiv_2311_05998.gapLow`, `Papers.arxiv_2311_05998.gapHigh`
* `Papers.arxiv_2311_05998.segStep`, `Papers.arxiv_2311_05998.cellState`,
  `Papers.arxiv_2311_05998.cellStateWDeriv`
* `Papers.arxiv_2311_05998.floquetExt`, `Papers.arxiv_2311_05998.dfloquetExt`

## Main results

* `Papers.arxiv_2311_05998.cellS_sym`, `Papers.arxiv_2311_05998.cellS_fin`,
  `Papers.arxiv_2311_05998.layerEps_sym`, `Papers.arxiv_2311_05998.layerEps_continuousAt_zero`
* `Papers.arxiv_2311_05998.gapLow_lt_gapHigh`,
  `Papers.arxiv_2311_05998.cos_half_mem_of_mem_gap`,
  `Papers.arxiv_2311_05998.sin_half_pos_of_mem_gap`
* `Papers.arxiv_2311_05998.hasDerivAt_floquetExt_w`,
  `Papers.arxiv_2311_05998.dfloquetExt_one_of_eig`,
  `Papers.arxiv_2311_05998.hasDerivAt_floquetExt_x`,
  `Papers.arxiv_2311_05998.hasDerivAt_dfloquetExt_x`
* `Papers.arxiv_2311_05998.floquetExt_right_integrable_pos`,
  `Papers.arxiv_2311_05998.fluxWronskian_floquetExt_tendsto_right`,
  `Papers.arxiv_2311_05998.edge_mode_props`

## References

- K. Alexopoulos and B. Davies, *Topologically protected modes in dispersive materials: the case
  of undamped systems*, `arXiv:2311.05998`, Section 3.5.3.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Layered Unit Cells, Interface Set, and Shared Band Gap -/

/-- Interface set `{k + 1/4, k + 3/4 : k ∈ ℤ}` for the 3-layer unit cell. -/
def cellS : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, x = (k : ℝ) + 1 / 4 ∨ x = (k : ℝ) + 3 / 4}

/-- Reflection `x ↦ 1 - x` preserves the 3-layer interface set `cellS`. -/
theorem cellS_sym (x : ℝ) : 1 - x ∈ cellS ↔ x ∈ cellS := by
  constructor
  · rintro ⟨k, h | h⟩
    · refine ⟨-k, Or.inr ?_⟩; push_cast; linarith
    · refine ⟨-k, Or.inl ?_⟩; push_cast; linarith
  · rintro ⟨k, h | h⟩
    · refine ⟨-k, Or.inr ?_⟩; push_cast; linarith
    · refine ⟨-k, Or.inl ?_⟩; push_cast; linarith

/-- The 3-layer interface set `cellS` has finite intersection with every bounded interval
`(0, b)`. -/
theorem cellS_fin (b : ℝ) (_ : 0 < b) : (cellS ∩ Ioo 0 b).Finite := by
  let N := Nat.ceil b + 1
  let F : Finset ℝ :=
    (Finset.range N).image (fun k : ℕ ↦ (k : ℝ) + 1 / 4) ∪
      (Finset.range N).image (fun k : ℕ ↦ (k : ℝ) + 3 / 4)
  refine F.finite_toSet.subset fun x ⟨⟨k, hk⟩, hx0, hxb⟩ ↦ ?_
  have hk_nonneg : 0 ≤ k := by
    by_contra hlt; push Not at hlt
    have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    rcases hk with rfl | rfl <;> linarith
  have hk_eq : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk_nonneg
  have hk_lt : k.toNat < N := by
    have hlt_b : (k.toNat : ℝ) < b := by rcases hk with rfl | rfl <;> linarith
    exact lt_of_lt_of_le (Nat.lt_ceil.mpr hlt_b) (Nat.le_succ _)
  simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, mem_union, mem_image,
    mem_Iio, F]
  rcases hk with rfl | rfl
  · left; exact ⟨k.toNat, hk_lt, by linarith⟩
  · right; exact ⟨k.toNat, hk_lt, by linarith⟩

/-- Piecewise-constant 1-periodic permittivity profile taking value `ε₁` on `[0, 1/4) ∪ (3/4, 1)`
and `ε₂` on `[1/4, 3/4]`. -/
noncomputable def layerEps (ε₁ ε₂ : ℝ) (x : ℝ) : ℝ :=
  if x - (⌊x⌋ : ℝ) < 1 / 4 ∨ 3 / 4 < x - (⌊x⌋ : ℝ) then ε₁ else ε₂

/-- The 3-layer permittivity `layerEps ε₁ ε₂` is mirror-symmetric on the unit cell. -/
theorem layerEps_sym (ε₁ ε₂ : ℝ) : IsSymmetricCellFn (layerEps ε₁ ε₂) := by
  rw [isSymmetricCellFn_iff]
  intro x
  by_cases hint : x = (⌊x⌋ : ℝ)
  · rw [hint]
    have h1 : (1 - (⌊x⌋ : ℝ)) = ((1 - ⌊x⌋ : ℤ) : ℝ) := by push_cast; ring
    simp only [layerEps, Int.floor_intCast, sub_self, h1]
  · have hlt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm hint)
    have hgt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hfl : ⌊1 - x⌋ = -⌊x⌋ := by
      rw [Int.floor_eq_iff]; constructor <;> push_cast <;> linarith
    simp only [layerEps, hfl, Int.cast_neg]
    have hcond : (1 - x - -↑⌊x⌋ < 1 / 4 ∨ 3 / 4 < 1 - x - -↑⌊x⌋) ↔
        (x - ↑⌊x⌋ < 1 / 4 ∨ 3 / 4 < x - ↑⌊x⌋) := by
      constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
    simp only [hcond]

/-- Negation `x ↦ -x` preserves the 3-layer interface set `cellS`. -/
theorem cellS_neg (x : ℝ) : -x ∈ cellS ↔ x ∈ cellS := by
  have h1 : 1 - (1 - x) = x := by ring
  rw [← cellS_sym (-x), show 1 - -x = x + 1 by ring]
  constructor
  · rintro ⟨k, h | h⟩
    · exact ⟨k - 1, Or.inl (by push_cast; linarith)⟩
    · exact ⟨k - 1, Or.inr (by push_cast; linarith)⟩
  · rintro ⟨k, h | h⟩
    · exact ⟨k + 1, Or.inl (by push_cast; linarith)⟩
    · exact ⟨k + 1, Or.inr (by push_cast; linarith)⟩

/-- The 3-layer permittivity `layerEps ε₁ ε₂` is even. -/
theorem layerEps_neg (ε₁ ε₂ x : ℝ) : layerEps ε₁ ε₂ (-x) = layerEps ε₁ ε₂ x := by
  have hsym := isSymmetricCellFn_iff.mp (layerEps_sym ε₁ ε₂) (1 + x)
  rw [show 1 - (1 + x) = -x by ring] at hsym
  have hper : layerEps ε₁ ε₂ (1 + x) = layerEps ε₁ ε₂ x := by
    have hfl : ⌊1 + x⌋ = ⌊x⌋ + 1 := by
      rw [show (1 : ℝ) + x = x + ((1 : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
    have hdiff : 1 + x - (⌊1 + x⌋ : ℝ) = x - (⌊x⌋ : ℝ) := by
      rw [hfl]; push_cast; ring
    simp only [layerEps, hdiff]
  exact hsym.trans hper

/-- Non-vanishing of `layerEps ε₁ ε₂` when both layer permittivities are nonzero. -/
theorem layerEps_ne_zero {ε₁ ε₂ : ℝ} (h₁ : ε₁ ≠ 0) (h₂ : ε₂ ≠ 0) (x : ℝ) :
    layerEps ε₁ ε₂ x ≠ 0 := by
  unfold layerEps; split_ifs <;> assumption

/-- Uniform bound on `|layerEps ε₁ ε₂ x|`. -/
theorem layerEps_abs_le {ε₁ ε₂ : ℝ} (x : ℝ) :
    |layerEps ε₁ ε₂ x| ≤ max |ε₁| |ε₂| := by
  unfold layerEps; split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Value of `layerEps ε₁ ε₂` at the origin `0`. -/
theorem layerEps_zero (ε₁ ε₂ : ℝ) : layerEps ε₁ ε₂ 0 = ε₁ := by
  simp only [layerEps, Int.floor_zero, Int.cast_zero, sub_zero, ite_eq_left_iff]
  intro h; exact absurd (Or.inl (by norm_num)) h

private theorem layerEps_eq_of_Ioo_one {ε₁ ε₂ x : ℝ} (k : ℤ)
    (hx1 : (k : ℝ) < x) (hx2 : x < (k : ℝ) + 1 / 4) : layerEps ε₁ ε₂ x = ε₁ := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx1.le, by linarith⟩
  simp only [layerEps, hfl, ite_eq_left_iff]
  intro h; exact absurd (Or.inl (by linarith)) h

private theorem layerEps_eq_of_Ioo_two {ε₁ ε₂ x : ℝ} (k : ℤ)
    (hx1 : (k : ℝ) + 1 / 4 < x) (hx2 : x < (k : ℝ) + 3 / 4) : layerEps ε₁ ε₂ x = ε₂ := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  simp only [layerEps, hfl, ite_eq_right_iff]
  rintro (h | h) <;> linarith

private theorem layerEps_eq_of_Ioo_three {ε₁ ε₂ x : ℝ} (k : ℤ)
    (hx1 : (k : ℝ) + 3 / 4 < x) (hx2 : x < (k : ℝ) + 1) : layerEps ε₁ ε₂ x = ε₁ := by
  have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, hx2⟩
  simp only [layerEps, hfl, ite_eq_left_iff]
  intro h; exact absurd (Or.inr (by linarith)) h

private theorem layerEps_eq_at_int (ε₁ ε₂ : ℝ) (k : ℤ) : layerEps ε₁ ε₂ k = ε₁ := by
  simp only [layerEps, Int.floor_intCast, sub_self, ite_eq_left_iff]
  intro h; exact absurd (Or.inl (by norm_num)) h

/-- Continuity of `layerEps ε₁ ε₂` at `0`. -/
theorem layerEps_continuousAt_zero (ε₁ ε₂ : ℝ) : ContinuousAt (layerEps ε₁ ε₂) 0 := by
  refine (continuousAt_const (y := ε₁)).congr (Filter.eventually_of_mem
    (Ioo_mem_nhds (by norm_num : (-1 / 4 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 4)) fun x hx ↦ ?_)
  rcases lt_trichotomy x 0 with h | rfl | h
  · simpa only [Int.cast_neg, Int.cast_one] using
      (layerEps_eq_of_Ioo_three (-1) (by push_cast; linarith [hx.1]) (by push_cast; linarith)).symm
  · exact (layerEps_zero ε₁ ε₂).symm
  · simpa only [Int.cast_zero, zero_add] using
      (layerEps_eq_of_Ioo_one 0 (by simpa using h) (by simpa using hx.2)).symm

/-- Lower band-gap endpoint `2 arccos(2/3)` at `κ = π`. -/
noncomputable def gapLow : ℝ := 2 * Real.arccos (2 / 3)

/-- Definitional expansion of `gapLow`. -/
theorem gapLow_def : gapLow = 2 * Real.arccos (2 / 3) := by unfold gapLow; rfl

/-- Upper band-gap endpoint `2 arccos(1/3)` at `κ = π`. -/
noncomputable def gapHigh : ℝ := 2 * Real.arccos (1 / 3)

/-- Definitional expansion of `gapHigh`. -/
theorem gapHigh_def : gapHigh = 2 * Real.arccos (1 / 3) := by unfold gapHigh; rfl

/-- Strict ordering `gapLow < gapHigh` of the shared band-gap endpoints. -/
theorem gapLow_lt_gapHigh : gapLow < gapHigh := by
  unfold gapLow gapHigh
  have hlt : Real.arccos (2 / 3 : ℝ) < Real.arccos (1 / 3 : ℝ) := by
    by_contra hle; push Not at hle
    have hc := Real.strictAntiOn_cos.antitoneOn
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ hle
    rw [Real.cos_arccos (by norm_num) (by norm_num),
      Real.cos_arccos (by norm_num) (by norm_num)] at hc
    norm_num at hc
  linarith

/-- Positivity of the lower band-gap endpoint `gapLow`. -/
theorem gapLow_pos : 0 < gapLow := by
  unfold gapLow; linarith [Real.arccos_pos.mpr (by norm_num : (2 / 3 : ℝ) < 1)]

private theorem gapHigh_lt_pi : gapHigh < Real.pi := by
  unfold gapHigh; linarith [Real.arccos_lt_pi_div_two.mpr (by norm_num : (0 : ℝ) < 1 / 3)]

/-- Every frequency in the shared band gap `(gapLow, gapHigh)` is positive. -/
theorem mem_gap_pos {w : ℝ} (hw : w ∈ Ioo gapLow gapHigh) : 0 < w :=
  gapLow_pos.trans hw.1

/-- For `w ∈ (gapLow, gapHigh)`, `cos(w / 2)` lies strictly in `(1/3, 2/3)`. -/
theorem cos_half_mem_of_mem_gap {w : ℝ} (hw : w ∈ Ioo gapLow gapHigh) :
    Real.cos (w / 2) ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
  have hlo : Real.arccos (2 / 3 : ℝ) < w / 2 := by unfold gapLow at hw; linarith [hw.1]
  have hhi : w / 2 < Real.arccos (1 / 3 : ℝ) := by unfold gapHigh at hw; linarith [hw.2]
  have h0 : 0 ≤ Real.arccos (2 / 3 : ℝ) := Real.arccos_nonneg _
  have hpi : Real.arccos (1 / 3 : ℝ) ≤ Real.pi := Real.arccos_le_pi _
  have hw_mem : w / 2 ∈ Icc 0 Real.pi := ⟨h0.trans hlo.le, hhi.le.trans hpi⟩
  have c1 := Real.strictAntiOn_cos ⟨h0, Real.arccos_le_pi _⟩ hw_mem hlo
  have c2 := Real.strictAntiOn_cos hw_mem ⟨Real.arccos_nonneg _, hpi⟩ hhi
  rw [Real.cos_arccos (by norm_num) (by norm_num)] at c1 c2
  exact ⟨c2, c1⟩

/-- For `w ∈ [gapLow, gapHigh]`, `sin(w / 2)` is strictly positive. -/
theorem sin_half_pos_of_mem_gap {w : ℝ} (hw : w ∈ Icc gapLow gapHigh) :
    0 < Real.sin (w / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [gapLow_pos, hw.1])
    (by linarith [gapHigh_lt_pi, hw.2, Real.pi_pos])

/-! ### Segment Evolution, Frequency Differentiation, and Periodic Tiling -/

/-- Exact fundamental-matrix evolution over a homogeneous layer of permittivity `ε = c^2` and
length `t` at frequency `w`. -/
noncomputable def segStep (ε c t w : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (c * w * t) * p.1 + (ε * Real.sin (c * w * t) / (c * w)) * p.2,
    -(c * w / ε) * Real.sin (c * w * t) * p.1 + Real.cos (c * w * t) * p.2)

/-- Formula for `segStep ε c t w p`. -/
theorem segStep_apply (ε c t w : ℝ) (p : ℝ × ℝ) :
    segStep ε c t w p =
      (Real.cos (c * w * t) * p.1 + (ε * Real.sin (c * w * t) / (c * w)) * p.2,
        -(c * w / ε) * Real.sin (c * w * t) * p.1 + Real.cos (c * w * t) * p.2) := by
  unfold segStep; rfl

private noncomputable def segStepWDeriv (ε c t w : ℝ) (p dp : ℝ × ℝ) : ℝ × ℝ :=
  let cw := c * w
  let cs := Real.cos (cw * t)
  let sn := Real.sin (cw * t)
  let dm00 := -c * t * sn
  let dm01 := ε * (c * w * t * cs - sn) / (c * w ^ 2)
  let dm10 := -(c / ε) * (sn + cw * t * cs)
  let dm11 := -c * t * sn
  (dm00 * p.1 + dm01 * p.2 + cs * dp.1 + (ε * sn / cw) * dp.2,
    dm10 * p.1 + dm11 * p.2 - (cw / ε) * sn * dp.1 + cs * dp.2)

private theorem segStep_zero (ε c w : ℝ) (p : ℝ × ℝ) : segStep ε c 0 w p = p := by
  ext <;> simp [segStep]

private theorem segStepWDeriv_zero (ε c w : ℝ) (p dp : ℝ × ℝ) :
    segStepWDeriv ε c 0 w p dp = dp := by
  ext <;> simp [segStepWDeriv]

private theorem continuous_segStep_t (ε c w : ℝ) (p : ℝ × ℝ) :
    Continuous (fun s ↦ segStep ε c s w p) := by
  unfold segStep; fun_prop

private theorem continuous_segStepWDeriv_t {ε c w : ℝ} (hc : c ≠ 0) (hw : w ≠ 0) (p dp : ℝ × ℝ) :
    Continuous (fun s ↦ segStepWDeriv ε c s w p dp) := by
  unfold segStepWDeriv
  have hcw : c * w ≠ 0 := mul_ne_zero hc hw
  fun_prop (disch := first | exact hcw | exact mul_ne_zero hc (pow_ne_zero 2 hw))

private theorem hasDerivAt_segStep_t {ε c t w : ℝ} (hcsq : c ^ 2 = ε) (hε : ε ≠ 0)
    (hcw : c * w ≠ 0) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (segStep ε c s w p).1) (ε * (segStep ε c t w p).2) t ∧
      HasDerivAt (fun s ↦ (segStep ε c s w p).2) (-w ^ 2 * (segStep ε c t w p).1) t := by
  have hc : c ≠ 0 := left_ne_zero_of_mul hcw
  have hw : w ≠ 0 := right_ne_zero_of_mul hcw
  have hlin : HasDerivAt (fun s ↦ c * w * s) (c * w) t :=
    ((hasDerivAt_id' t).const_mul (c * w)).congr_deriv (mul_one _)
  refine ⟨((hlin.cos.mul_const p.1).add
      ((hlin.sin.const_mul ε |>.div_const (c * w)).mul_const p.2)).congr_deriv
      (by simp only [segStep]; field_simp [hε, hc, hw]),
    (((hlin.sin.const_mul (-(c * w / ε))).mul_const p.1).add
      (hlin.cos.mul_const p.2)).congr_deriv
      (by simp only [segStep]; field_simp [hε, hc, hw]; rw [← hcsq]; ring)⟩

private theorem hasDerivAt_segStep_w {ε c t w : ℝ} (hc : c ≠ 0) (hw : w ≠ 0) (hε : ε ≠ 0)
    {p : ℝ → ℝ × ℝ} {dp : ℝ × ℝ}
    (hp1 : HasDerivAt (fun y ↦ (p y).1) dp.1 w) (hp2 : HasDerivAt (fun y ↦ (p y).2) dp.2 w) :
    HasDerivAt (fun y ↦ (segStep ε c t y (p y)).1) (segStepWDeriv ε c t w (p w) dp).1 w ∧
      HasDerivAt (fun y ↦ (segStep ε c t y (p y)).2) (segStepWDeriv ε c t w (p w) dp).2 w := by
  have hcw : c * w ≠ 0 := mul_ne_zero hc hw
  have hlin : HasDerivAt (fun y ↦ c * y * t) (c * t) w :=
    (((hasDerivAt_id' w).const_mul c).mul_const t).congr_deriv (by ring)
  have hmul : HasDerivAt (fun y ↦ c * y) c w :=
    ((hasDerivAt_id' w).const_mul c).congr_deriv (mul_one _)
  have h01 := (hlin.sin.const_mul ε).div hmul hcw
  have h10 := ((hmul.div_const ε).neg).mul hlin.sin
  refine ⟨((hlin.cos.mul hp1).add (h01.mul hp2)).congr_deriv ?_,
    ((h10.mul hp1).add (hlin.cos.mul hp2)).congr_deriv ?_⟩
  · simp only [segStepWDeriv, Pi.div_apply]; field_simp [hc, hw]; ring
  · simp only [segStepWDeriv, Pi.mul_apply, Pi.neg_apply]; field_simp [hε, hc, hw]; ring

private theorem hasDerivAt_segStepWDeriv_t {ε c t w : ℝ} (hcsq : c ^ 2 = ε) (hc : c ≠ 0)
    (hw : w ≠ 0) (hε : ε ≠ 0) (p dp : ℝ × ℝ) :
    HasDerivAt (fun s ↦ (segStepWDeriv ε c s w p dp).1)
        (ε * (segStepWDeriv ε c t w p dp).2) t ∧
      HasDerivAt (fun s ↦ (segStepWDeriv ε c s w p dp).2)
        (-2 * w * (segStep ε c t w p).1 - w ^ 2 * (segStepWDeriv ε c t w p dp).1) t := by
  have hlin : HasDerivAt (fun s ↦ c * w * s) (c * w) t :=
    ((hasDerivAt_id' t).const_mul (c * w)).congr_deriv (mul_one _)
  have hdm00 := ((hasDerivAt_id' t).const_mul (-c)).mul hlin.sin
  have hdm01 := (((((hasDerivAt_id' t).const_mul (c * w)).mul hlin.cos).sub hlin.sin).const_mul
    ε).div_const (c * w ^ 2)
  have hdm10 := (hlin.sin.add (((hasDerivAt_id' t).const_mul (c * w)).mul hlin.cos)).const_mul
    (-(c / ε))
  refine ⟨((((hdm00.mul_const p.1).add (hdm01.mul_const p.2)).add (hlin.cos.mul_const dp.1)).add
      ((hlin.sin.const_mul ε |>.div_const (c * w)).mul_const dp.2)).congr_deriv ?_,
    ((((hdm10.mul_const p.1).add (hdm00.mul_const p.2)).sub
      ((hlin.sin.const_mul (c * w / ε)).mul_const dp.1)).add
      (hlin.cos.mul_const dp.2)).congr_deriv ?_⟩
  · simp only [segStepWDeriv]; field_simp [hε, hc, hw]; ring
  · simp only [segStepWDeriv, segStep]; field_simp [hε, hc, hw]; rw [← hcsq]; ring

/-- Evolution of the state `(u, v)` across the 3-layer unit cell `[0, 1]` from initial value `p₀`
at `r = 0`. -/
noncomputable def cellState (ε₁ ε₂ c₁ c₂ w : ℝ) (p₀ : ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  if r < 1 / 4 then segStep ε₁ c₁ r w p₀
  else if r < 3 / 4 then segStep ε₂ c₂ (r - 1 / 4) w (segStep ε₁ c₁ (1 / 4) w p₀)
  else segStep ε₁ c₁ (r - 3 / 4) w (segStep ε₂ c₂ (1 / 2) w (segStep ε₁ c₁ (1 / 4) w p₀))

/-- Frequency derivative `(∂_w u, ∂_w v)` across the 3-layer unit cell `[0, 1]` from initial
state `p₀` and derivative `dp₀`. -/
noncomputable def cellStateWDeriv (ε₁ ε₂ c₁ c₂ w : ℝ) (p₀ dp₀ : ℝ × ℝ)
    (r : ℝ) : ℝ × ℝ :=
  let p₁ := segStep ε₁ c₁ (1 / 4) w p₀; let dp₁ := segStepWDeriv ε₁ c₁ (1 / 4) w p₀ dp₀
  let p₂ := segStep ε₂ c₂ (1 / 2) w p₁; let dp₂ := segStepWDeriv ε₂ c₂ (1 / 2) w p₁ dp₁
  if r < 1 / 4 then segStepWDeriv ε₁ c₁ r w p₀ dp₀
  else if r < 3 / 4 then segStepWDeriv ε₂ c₂ (r - 1 / 4) w p₁ dp₁
  else segStepWDeriv ε₁ c₁ (r - 3 / 4) w p₂ dp₂

private theorem cellState_zero (ε₁ ε₂ c₁ c₂ w : ℝ) (p₀ : ℝ × ℝ) :
    cellState ε₁ ε₂ c₁ c₂ w p₀ 0 = p₀ := by
  simp only [cellState]; rw [ite_eq_left_iff.mpr (by norm_num), segStep_zero]

private theorem cellStateWDeriv_zero (ε₁ ε₂ c₁ c₂ w : ℝ) (p₀ dp₀ : ℝ × ℝ) :
    cellStateWDeriv ε₁ ε₂ c₁ c₂ w p₀ dp₀ 0 = dp₀ := by
  simp only [cellStateWDeriv]; rw [ite_eq_left_iff.mpr (by norm_num), segStepWDeriv_zero]

/-- Unit-cell transfer map `cellState ... 1` as a 3-layer composition of `segStep`. -/
theorem cellState_one (ε₁ ε₂ c₁ c₂ w : ℝ) (p₀ : ℝ × ℝ) :
    cellState ε₁ ε₂ c₁ c₂ w p₀ 1 =
      segStep ε₁ c₁ (1 / 4) w (segStep ε₂ c₂ (1 / 2) w (segStep ε₁ c₁ (1 / 4) w p₀)) := by
  simp only [cellState]
  rw [ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num),
    show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]

private theorem continuous_piecewise3 {f₁ f₂ f₃ : ℝ → ℝ × ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (h12 : f₁ (1 / 4) = f₂ (1 / 4)) (h23 : f₂ (3 / 4) = f₃ (3 / 4)) :
    Continuous (fun r ↦ if r < 1 / 4 then f₁ r else if r < 3 / 4 then f₂ r else f₃ r) := by
  let g := fun r ↦ if r < 1 / 4 then f₁ r else if r < 3 / 4 then f₂ r else f₃ r
  have hc1 : ContinuousOn g (Iic (1 / 4)) := hf₁.continuousOn.congr fun r hr ↦ by
    rcases lt_or_eq_of_le (mem_Iic.mp hr) with h | rfl
    · dsimp only [g]; split_ifs with h1 <;> [rfl; exact absurd h h1]
    · dsimp only [g]; split_ifs; all_goals first | rfl | exact h12.symm | linarith
  have hc2 : ContinuousOn g (Icc (1 / 4) (3 / 4)) := hf₂.continuousOn.congr fun r hr ↦ by
    rcases lt_or_eq_of_le hr.2 with h | rfl
    · dsimp only [g]; split_ifs; all_goals first | rfl | linarith [hr.1]
    · dsimp only [g]; split_ifs; all_goals first | rfl | exact h23.symm | linarith
  have hc3 : ContinuousOn g (Ici (3 / 4)) := hf₃.continuousOn.congr fun r hr ↦ by
    dsimp only [g]; split_ifs; all_goals first | rfl | linarith [mem_Ici.mp hr]
  have heq : Iic (1 / 4 : ℝ) ∪ Icc (1 / 4) (3 / 4) = Iic (3 / 4) := by
    ext r; simp only [mem_union, mem_Iic, mem_Icc]
    refine ⟨by rintro (h | ⟨_, h⟩) <;> linarith, fun h ↦ ?_⟩
    rcases le_or_gt r (1 / 4) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1.le, h⟩
  exact continuousOn_univ.mp <| (Iic_union_Ici (a := (3 / 4 : ℝ))) ▸
    ((heq ▸ hc1.union_of_isClosed hc2 isClosed_Iic isClosed_Icc).union_of_isClosed
      hc3 isClosed_Iic isClosed_Ici)

private theorem continuous_cellState (ε₁ ε₂ c₁ c₂ w : ℝ) (p₀ : ℝ × ℝ) :
    Continuous (cellState ε₁ ε₂ c₁ c₂ w p₀) :=
  continuous_piecewise3 (continuous_segStep_t ε₁ c₁ w p₀)
    ((continuous_segStep_t ε₂ c₂ w _).comp (continuous_id.sub continuous_const))
    ((continuous_segStep_t ε₁ c₁ w _).comp (continuous_id.sub continuous_const))
    (by simp [segStep_zero]) (by simp [segStep_zero]; norm_num)

private theorem continuous_cellStateWDeriv {ε₁ ε₂ c₁ c₂ w : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) (p₀ dp₀ : ℝ × ℝ) :
    Continuous (cellStateWDeriv ε₁ ε₂ c₁ c₂ w p₀ dp₀) :=
  continuous_piecewise3 (continuous_segStepWDeriv_t hc₁ hw p₀ dp₀)
    ((continuous_segStepWDeriv_t hc₂ hw _ _).comp (continuous_id.sub continuous_const))
    ((continuous_segStepWDeriv_t hc₁ hw _ _).comp (continuous_id.sub continuous_const))
    (by simp [segStepWDeriv_zero]) (by simp [segStepWDeriv_zero]; norm_num)

private theorem hasDerivAt_cellState_w {ε₁ ε₂ c₁ c₂ r w : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) {p₀ : ℝ → ℝ × ℝ} {dp₀ : ℝ × ℝ}
    (hp1 : HasDerivAt (fun y ↦ (p₀ y).1) dp₀.1 w)
    (hp2 : HasDerivAt (fun y ↦ (p₀ y).2) dp₀.2 w) :
    HasDerivAt (fun y ↦ (cellState ε₁ ε₂ c₁ c₂ y (p₀ y) r).1)
        (cellStateWDeriv ε₁ ε₂ c₁ c₂ w (p₀ w) dp₀ r).1 w ∧
      HasDerivAt (fun y ↦ (cellState ε₁ ε₂ c₁ c₂ y (p₀ y) r).2)
        (cellStateWDeriv ε₁ ε₂ c₁ c₂ w (p₀ w) dp₀ r).2 w := by
  have h1 := hasDerivAt_segStep_w (t := 1 / 4) hc₁ hw hε₁ hp1 hp2
  have h2 := hasDerivAt_segStep_w (t := 1 / 2) hc₂ hw hε₂ h1.1 h1.2
  simp only [cellState, cellStateWDeriv]
  split_ifs
  · exact hasDerivAt_segStep_w hc₁ hw hε₁ hp1 hp2
  · exact hasDerivAt_segStep_w hc₂ hw hε₂ h1.1 h1.2
  · exact hasDerivAt_segStep_w hc₁ hw hε₁ h2.1 h2.2

private noncomputable def tile (F : ℤ → ℝ → ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  F ⌊x⌋ (x - (⌊x⌋ : ℝ))

private theorem continuous_tile {F : ℤ → ℝ → ℝ × ℝ} (hFc : ∀ k : ℤ, Continuous (F k))
    (hFglue : ∀ k : ℤ, F k 1 = F (k + 1) 0) : Continuous (tile F) := by
  rw [continuous_iff_continuousAt]; intro x
  set k : ℤ := ⌊x⌋
  by_cases hint : x = (k : ℝ)
  · rw [hint]
    have hR : ContinuousWithinAt (tile F) (Ici (k : ℝ)) k :=
      (((hFc k).comp (continuous_id.sub (continuous_const (y := (k : ℝ))))).continuousWithinAt
        ).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ico_mem_nhdsGE (by linarith : (k : ℝ) < k + 1)) fun y hy ↦ by
          have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hy.1, hy.2⟩
          simp only [tile, hfl, Function.comp_apply, Pi.sub_apply, id_eq]) (by simp [tile])
    have hk1 : (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    have hglue : F (k - 1) ((k : ℝ) - ((k - 1 : ℤ) : ℝ)) = tile F k := by
      have heq := hFglue (k - 1); rw [sub_add_cancel] at heq
      simpa only [hk1, tile, Int.floor_intCast, sub_self] using heq
    have hL : ContinuousWithinAt (tile F) (Iic (k : ℝ)) k :=
      (((hFc (k - 1)).comp
        (continuous_id.sub (continuous_const (y := ((k - 1 : ℤ) : ℝ))))).continuousWithinAt
        ).congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (Ioc_mem_nhdsLE (by push_cast; linarith : ((k - 1 : ℤ) : ℝ) < k)) fun y hy ↦ by
          rcases eq_or_lt_of_le hy.2 with rfl | hlt
          · exact hglue.symm
          · have hfl : ⌊y⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨hy.1.le, by push_cast; linarith⟩
            simp only [tile, hfl, Function.comp_apply, Pi.sub_apply, id_eq]) hglue.symm
    exact (hL.union hR).continuousAt (by rw [Iic_union_Ici]; exact univ_mem)
  · refine (((hFc k).comp
        (continuous_id.sub (continuous_const (y := (k : ℝ))))).continuousAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds
        ⟨lt_of_le_of_ne (Int.floor_le x) (Ne.symm hint), Int.lt_floor_add_one x⟩) fun y hy ↦ by
        have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
        simp only [tile, hfl, Function.comp_apply, Pi.sub_apply, id_eq])

private theorem hasDerivAt_tile_comp {f g : ℤ → ℝ → ℝ}
    (hfglue : ∀ k : ℤ, f k 1 = f (k + 1) 0) (hgglue : ∀ k : ℤ, g k 1 = g (k + 1) 0)
    (hd : ∀ k : ℤ, ∀ r ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4}, HasDerivAt (f k) (g k r) r)
    {x : ℝ} (hxS : x ∉ cellS) :
    HasDerivAt (fun y ↦ f ⌊y⌋ (y - (⌊y⌋ : ℝ))) (g ⌊x⌋ (x - (⌊x⌋ : ℝ))) x := by
  set k : ℤ := ⌊x⌋
  rcases eq_or_lt_of_le (Int.floor_le x) with hkx | hkx
  · rw [← hkx]
    have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4} :=
      ⟨⟨le_rfl, zero_le_one⟩, by simp only [mem_insert_iff, mem_singleton_iff]; norm_num⟩
    have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4} :=
      ⟨⟨zero_le_one, le_rfl⟩, by simp only [mem_insert_iff, mem_singleton_iff]; norm_num⟩
    have hR0 : HasDerivAt (fun y ↦ f k (y - (k : ℝ))) (g k 0) (k : ℝ) :=
      ((hd k 0 h0mem).comp_of_eq (k : ℝ) ((hasDerivAt_id' (k : ℝ)).sub_const (k : ℝ))
        (sub_self (k : ℝ)).symm).congr_deriv (mul_one _)
    have hR : HasDerivWithinAt (fun y ↦ f ⌊y⌋ (y - (⌊y⌋ : ℝ))) (g k 0) (Ici (k : ℝ)) k :=
      hR0.hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ico_mem_nhdsGE (by linarith : (k : ℝ) < k + 1)) fun y hy ↦ by
          have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hy.1, hy.2⟩
          simp only [hfl]) (by simp)
    have hk1 : (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 := by push_cast; ring
    have hFg : f (k - 1) 1 = f k 0 := by simpa only [sub_add_cancel] using hfglue (k - 1)
    have hGg : g (k - 1) 1 = g k 0 := by simpa only [sub_add_cancel] using hgglue (k - 1)
    have hL0 : HasDerivAt (fun y ↦ f (k - 1) (y - ((k - 1 : ℤ) : ℝ))) (g k 0) (k : ℝ) :=
      ((hd (k - 1) 1 h1mem).comp_of_eq (k : ℝ)
        ((hasDerivAt_id' (k : ℝ)).sub_const ((k - 1 : ℤ) : ℝ)) hk1.symm).congr_deriv
        (by simp [hGg])
    have hL : HasDerivWithinAt (fun y ↦ f ⌊y⌋ (y - (⌊y⌋ : ℝ))) (g k 0) (Iic (k : ℝ)) k :=
      hL0.hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (Ioc_mem_nhdsLE (by push_cast; linarith : ((k - 1 : ℤ) : ℝ) < k)) fun y hy ↦ by
          rcases eq_or_lt_of_le hy.2 with rfl | hlt
          · simp [hFg]
          · have hfl : ⌊y⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨hy.1.le, by push_cast; linarith⟩
            simp only [hfl])
        (by simp [hFg])
    have hres := (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
    simpa only [k, Int.floor_intCast, sub_self] using hres
  · have hx_lt : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
    have hrmem : x - k ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4} := ⟨⟨by linarith, by linarith⟩, by
      simp only [mem_insert_iff, mem_singleton_iff]
      rintro (h | h)
      · exact hxS ⟨k, Or.inl (by linarith)⟩
      · exact hxS ⟨k, Or.inr (by linarith)⟩⟩
    have hD0 : HasDerivAt (fun y ↦ f k (y - (k : ℝ))) (g k (x - k)) x :=
      ((hd k (x - k) hrmem).comp x ((hasDerivAt_id' x).sub_const (k : ℝ))).congr_deriv (mul_one _)
    exact hD0.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hkx, hx_lt⟩) fun y hy ↦ by
        have hfl : ⌊y⌋ = k := Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
        simp only [hfl])

private theorem hasDerivAt_tile {F G : ℤ → ℝ → ℝ × ℝ}
    (hFglue : ∀ k : ℤ, F k 1 = F (k + 1) 0) (hGglue : ∀ k : ℤ, G k 1 = G (k + 1) 0)
    (hderiv : ∀ k : ℤ, ∀ r ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4},
      HasDerivAt (fun s ↦ (F k s).1) (G k r).1 r ∧ HasDerivAt (fun s ↦ (F k s).2) (G k r).2 r)
    {x : ℝ} (hxS : x ∉ cellS) :
    HasDerivAt (fun y ↦ (tile F y).1) (tile G x).1 x ∧
      HasDerivAt (fun y ↦ (tile F y).2) (tile G x).2 x :=
  ⟨hasDerivAt_tile_comp (fun k ↦ congrArg Prod.fst (hFglue k))
      (fun k ↦ congrArg Prod.fst (hGglue k)) (fun k r hr ↦ (hderiv k r hr).1) hxS,
   hasDerivAt_tile_comp (fun k ↦ congrArg Prod.snd (hFglue k))
      (fun k ↦ congrArg Prod.snd (hGglue k)) (fun k r hr ↦ (hderiv k r hr).2) hxS⟩

private theorem hasDerivAt_piecewise3 {f₁ f₂ f₃ d₁ d₂ d₃ : ℝ → ℝ × ℝ} {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4})
    (h1 : r < 1 / 4 → HasDerivAt (fun s ↦ (f₁ s).1) (d₁ r).1 r ∧
      HasDerivAt (fun s ↦ (f₁ s).2) (d₁ r).2 r)
    (h2 : 1 / 4 < r → r < 3 / 4 → HasDerivAt (fun s ↦ (f₂ s).1) (d₂ r).1 r ∧
      HasDerivAt (fun s ↦ (f₂ s).2) (d₂ r).2 r)
    (h3 : 3 / 4 < r → HasDerivAt (fun s ↦ (f₃ s).1) (d₃ r).1 r ∧
      HasDerivAt (fun s ↦ (f₃ s).2) (d₃ r).2 r) :
    let g := fun s ↦ if s < 1 / 4 then f₁ s else if s < 3 / 4 then f₂ s else f₃ s
    let dg := if r < 1 / 4 then d₁ r else if r < 3 / 4 then d₂ r else d₃ r
    HasDerivAt (fun s ↦ (g s).1) dg.1 r ∧ HasDerivAt (fun s ↦ (g s).2) dg.2 r := by
  intro g dg
  have hne14 : r ≠ 1 / 4 := fun h ↦ hr.2 (Or.inl h)
  have hne34 : r ≠ 3 / 4 := fun h ↦ hr.2 (Or.inr h)
  rcases lt_or_gt_of_ne hne14 with h14 | h14
  · have hfg : g =ᶠ[𝓝 r] f₁ :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds h14) fun s hs ↦ by
        dsimp only [g]; split_ifs; all_goals first | rfl | linarith [mem_Iio.mp hs]
    rw [show dg = d₁ r by dsimp only [dg]; split_ifs with hd <;> [rfl; exact absurd h14 hd]]
    exact ⟨(h1 h14).1.congr_of_eventuallyEq (hfg.mono fun _ hs ↦ congrArg Prod.fst hs),
      (h1 h14).2.congr_of_eventuallyEq (hfg.mono fun _ hs ↦ congrArg Prod.snd hs)⟩
  · rcases lt_or_gt_of_ne hne34 with h34 | h34
    · have hfg : g =ᶠ[𝓝 r] f₂ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨h14, h34⟩) fun s hs ↦ by
          dsimp only [g]; split_ifs; all_goals first | rfl | linarith [hs.1, hs.2]
      rw [show dg = d₂ r by dsimp only [dg]; split_ifs; all_goals first | rfl | linarith]
      exact ⟨(h2 h14 h34).1.congr_of_eventuallyEq (hfg.mono fun _ hs ↦ congrArg Prod.fst hs),
        (h2 h14 h34).2.congr_of_eventuallyEq (hfg.mono fun _ hs ↦ congrArg Prod.snd hs)⟩
    · have hfg : g =ᶠ[𝓝 r] f₃ :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds h34) fun s hs ↦ by
          dsimp only [g]; split_ifs; all_goals first | rfl | linarith [mem_Ioi.mp hs]
      rw [show dg = d₃ r by dsimp only [dg]; split_ifs; all_goals first | rfl | linarith]
      exact ⟨(h3 h34).1.congr_of_eventuallyEq (hfg.mono fun _ hs ↦ congrArg Prod.fst hs),
        (h3 h34).2.congr_of_eventuallyEq (hfg.mono fun _ hs ↦ congrArg Prod.snd hs)⟩

private theorem layerEps_of_Icc (ε₁ ε₂ : ℝ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4}) :
    layerEps ε₁ ε₂ r = if r < 1 / 4 then ε₁ else if r < 3 / 4 then ε₂ else ε₁ := by
  rcases hr with ⟨⟨hr0, hr1⟩, hrne⟩
  split_ifs with h1 h3
  · exact hr0.eq_or_lt.elim (fun h ↦ h ▸ layerEps_zero ε₁ ε₂)
      (fun h ↦ layerEps_eq_of_Ioo_one 0 (by simpa using h) (by simpa using h1))
  · have h1' : 1 / 4 < r := lt_of_le_of_ne (not_lt.mp h1) fun h ↦ hrne (Or.inl h.symm)
    exact layerEps_eq_of_Ioo_two 0 (by simpa using h1') (by simpa using h3)
  · have h3' : 3 / 4 < r := lt_of_le_of_ne (not_lt.mp h3) fun h ↦ hrne (Or.inr h.symm)
    exact hr1.eq_or_lt.elim
      (fun h ↦ h.symm ▸ by simpa only [Int.cast_one] using layerEps_eq_at_int ε₁ ε₂ 1)
      (fun h ↦ layerEps_eq_of_Ioo_three 0 (by simpa using h3') (by simpa using h))

private theorem hasDerivAt_cellState_r {ε₁ ε₂ c₁ c₂ w r : ℝ} (hc₁sq : c₁ ^ 2 = ε₁)
    (hc₂sq : c₂ ^ 2 = ε₂) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) (p₀ : ℝ × ℝ) (hr : r ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4}) :
    HasDerivAt (fun s ↦ (cellState ε₁ ε₂ c₁ c₂ w p₀ s).1)
        (layerEps ε₁ ε₂ r * (cellState ε₁ ε₂ c₁ c₂ w p₀ r).2) r ∧
      HasDerivAt (fun s ↦ (cellState ε₁ ε₂ c₁ c₂ w p₀ s).2)
        (-w ^ 2 * (cellState ε₁ ε₂ c₁ c₂ w p₀ r).1) r := by
  let p₁ := segStep ε₁ c₁ (1 / 4) w p₀; let p₂ := segStep ε₂ c₂ (1 / 2) w p₁
  have hp := hasDerivAt_piecewise3 (f₁ := fun s ↦ segStep ε₁ c₁ s w p₀)
    (f₂ := fun s ↦ segStep ε₂ c₂ (s - 1 / 4) w p₁) (f₃ := fun s ↦ segStep ε₁ c₁ (s - 3 / 4) w p₂)
    (d₁ := fun s ↦ (ε₁ * (segStep ε₁ c₁ s w p₀).2, -w ^ 2 * (segStep ε₁ c₁ s w p₀).1))
    (d₂ := fun s ↦ (ε₂ * (segStep ε₂ c₂ (s - 1 / 4) w p₁).2,
      -w ^ 2 * (segStep ε₂ c₂ (s - 1 / 4) w p₁).1))
    (d₃ := fun s ↦ (ε₁ * (segStep ε₁ c₁ (s - 3 / 4) w p₂).2,
      -w ^ 2 * (segStep ε₁ c₁ (s - 3 / 4) w p₂).1)) hr
    (fun _ ↦ hasDerivAt_segStep_t hc₁sq hε₁ (mul_ne_zero hc₁ hw) p₀)
    (fun _ _ ↦
      let h := hasDerivAt_segStep_t hc₂sq hε₂ (mul_ne_zero hc₂ hw) p₁ (t := r - 1 / 4)
      ⟨((h.1.comp_of_eq r ((hasDerivAt_id' r).sub_const (1 / 4 : ℝ)) rfl).congr_deriv
          (mul_one _)),
       ((h.2.comp_of_eq r ((hasDerivAt_id' r).sub_const (1 / 4 : ℝ)) rfl).congr_deriv
          (mul_one _))⟩)
    (fun _ ↦
      let h := hasDerivAt_segStep_t hc₁sq hε₁ (mul_ne_zero hc₁ hw) p₂ (t := r - 3 / 4)
      ⟨((h.1.comp_of_eq r ((hasDerivAt_id' r).sub_const (3 / 4 : ℝ)) rfl).congr_deriv
          (mul_one _)),
       ((h.2.comp_of_eq r ((hasDerivAt_id' r).sub_const (3 / 4 : ℝ)) rfl).congr_deriv
          (mul_one _))⟩)
  refine ⟨hp.1.congr_deriv ?_, hp.2.congr_deriv ?_⟩
  · rw [layerEps_of_Icc ε₁ ε₂ hr]; simp only [cellState]; split_ifs <;> rfl
  · simp only [cellState]; split_ifs <;> rfl

private theorem hasDerivAt_cellStateWDeriv_r {ε₁ ε₂ c₁ c₂ w r : ℝ} (hc₁sq : c₁ ^ 2 = ε₁)
    (hc₂sq : c₂ ^ 2 = ε₂) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) (p₀ dp₀ : ℝ × ℝ) (hr : r ∈ Icc (0 : ℝ) 1 \ {1 / 4, 3 / 4}) :
    HasDerivAt (fun s ↦ (cellStateWDeriv ε₁ ε₂ c₁ c₂ w p₀ dp₀ s).1)
        (layerEps ε₁ ε₂ r * (cellStateWDeriv ε₁ ε₂ c₁ c₂ w p₀ dp₀ r).2) r ∧
      HasDerivAt (fun s ↦ (cellStateWDeriv ε₁ ε₂ c₁ c₂ w p₀ dp₀ s).2)
        (-2 * w * (cellState ε₁ ε₂ c₁ c₂ w p₀ r).1 -
          w ^ 2 * (cellStateWDeriv ε₁ ε₂ c₁ c₂ w p₀ dp₀ r).1) r := by
  let p₁ := segStep ε₁ c₁ (1 / 4) w p₀; let dp₁ := segStepWDeriv ε₁ c₁ (1 / 4) w p₀ dp₀
  let p₂ := segStep ε₂ c₂ (1 / 2) w p₁; let dp₂ := segStepWDeriv ε₂ c₂ (1 / 2) w p₁ dp₁
  have hp := hasDerivAt_piecewise3 (f₁ := fun s ↦ segStepWDeriv ε₁ c₁ s w p₀ dp₀)
    (f₂ := fun s ↦ segStepWDeriv ε₂ c₂ (s - 1 / 4) w p₁ dp₁)
    (f₃ := fun s ↦ segStepWDeriv ε₁ c₁ (s - 3 / 4) w p₂ dp₂)
    (d₁ := fun s ↦ (ε₁ * (segStepWDeriv ε₁ c₁ s w p₀ dp₀).2,
      -2 * w * (segStep ε₁ c₁ s w p₀).1 - w ^ 2 * (segStepWDeriv ε₁ c₁ s w p₀ dp₀).1))
    (d₂ := fun s ↦ (ε₂ * (segStepWDeriv ε₂ c₂ (s - 1 / 4) w p₁ dp₁).2,
      -2 * w * (segStep ε₂ c₂ (s - 1 / 4) w p₁).1 -
        w ^ 2 * (segStepWDeriv ε₂ c₂ (s - 1 / 4) w p₁ dp₁).1))
    (d₃ := fun s ↦ (ε₁ * (segStepWDeriv ε₁ c₁ (s - 3 / 4) w p₂ dp₂).2,
      -2 * w * (segStep ε₁ c₁ (s - 3 / 4) w p₂).1 -
        w ^ 2 * (segStepWDeriv ε₁ c₁ (s - 3 / 4) w p₂ dp₂).1)) hr
    (fun _ ↦ hasDerivAt_segStepWDeriv_t hc₁sq hc₁ hw hε₁ p₀ dp₀)
    (fun _ _ ↦
      let h := hasDerivAt_segStepWDeriv_t hc₂sq hc₂ hw hε₂ p₁ dp₁ (t := r - 1 / 4)
      ⟨((h.1.comp_of_eq r ((hasDerivAt_id' r).sub_const (1 / 4 : ℝ)) rfl).congr_deriv
          (mul_one _)),
       ((h.2.comp_of_eq r ((hasDerivAt_id' r).sub_const (1 / 4 : ℝ)) rfl).congr_deriv
          (mul_one _))⟩)
    (fun _ ↦
      let h := hasDerivAt_segStepWDeriv_t hc₁sq hc₁ hw hε₁ p₂ dp₂ (t := r - 3 / 4)
      ⟨((h.1.comp_of_eq r ((hasDerivAt_id' r).sub_const (3 / 4 : ℝ)) rfl).congr_deriv
          (mul_one _)),
       ((h.2.comp_of_eq r ((hasDerivAt_id' r).sub_const (3 / 4 : ℝ)) rfl).congr_deriv
          (mul_one _))⟩)
  refine ⟨hp.1.congr_deriv ?_, hp.2.congr_deriv ?_⟩
  · rw [layerEps_of_Icc ε₁ ε₂ hr]; simp only [cellStateWDeriv]; split_ifs <;> rfl
  · simp only [cellState, cellStateWDeriv]; split_ifs <;> rfl

/-- Floquet-Bloch extension `g(w)^⌊x⌋ * cellState(...)(x - ⌊x⌋)` across `ℝ`. -/
noncomputable def floquetExt (ε₁ ε₂ c₁ c₂ : ℝ) (g : ℝ → ℝ) (p₀ : ℝ → ℝ × ℝ)
    (x w : ℝ) : ℝ × ℝ :=
  tile (fun k r ↦ let s := cellState ε₁ ε₂ c₁ c₂ w (p₀ w) r
    (g w ^ k * s.1, g w ^ k * s.2)) x

/-- Frequency derivative `(∂_w u, ∂_w v)` of `floquetExt` across `ℝ`. -/
noncomputable def dfloquetExt (ε₁ ε₂ c₁ c₂ : ℝ) (g dg : ℝ → ℝ)
    (p₀ dp₀ : ℝ → ℝ × ℝ) (x w : ℝ) : ℝ × ℝ :=
  tile (fun k r ↦ let s := cellState ε₁ ε₂ c₁ c₂ w (p₀ w) r
    let ds := cellStateWDeriv ε₁ ε₂ c₁ c₂ w (p₀ w) (dp₀ w) r
    ((k : ℝ) * g w ^ (k - 1) * dg w * s.1 + g w ^ k * ds.1,
      (k : ℝ) * g w ^ (k - 1) * dg w * s.2 + g w ^ k * ds.2)) x

/-- Value of `floquetExt` at `x = 0`. -/
theorem floquetExt_zero (ε₁ ε₂ c₁ c₂ : ℝ) (g : ℝ → ℝ) (p₀ : ℝ → ℝ × ℝ) (w : ℝ) :
    floquetExt ε₁ ε₂ c₁ c₂ g p₀ 0 w = p₀ w := by
  simp [floquetExt, tile, cellState_zero]

private theorem dfloquetExt_zero (ε₁ ε₂ c₁ c₂ : ℝ) (g dg : ℝ → ℝ)
    (p₀ dp₀ : ℝ → ℝ × ℝ) (w : ℝ) :
    dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ 0 w = dp₀ w := by
  simp [dfloquetExt, tile, cellStateWDeriv_zero]

/-- Frequency derivative of `floquetExt` at fixed `x` equals `dfloquetExt`. -/
theorem hasDerivAt_floquetExt_w {ε₁ ε₂ c₁ c₂ x w : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) {g dg : ℝ → ℝ} {p₀ dp₀ : ℝ → ℝ × ℝ}
    (hg_ne : g w ≠ 0) (hg_d : HasDerivAt g (dg w) w)
    (hp1 : HasDerivAt (fun y ↦ (p₀ y).1) (dp₀ w).1 w)
    (hp2 : HasDerivAt (fun y ↦ (p₀ y).2) (dp₀ w).2 w) :
    HasDerivAt (fun y ↦ (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x y).1)
        (dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).1 w ∧
      HasDerivAt (fun y ↦ (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x y).2)
        (dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).2 w := by
  have hz : HasDerivAt (fun y ↦ g y ^ ⌊x⌋) ((⌊x⌋ : ℝ) * g w ^ (⌊x⌋ - 1) * dg w) w :=
    (hasDerivAt_zpow ⌊x⌋ (g w) (Or.inl hg_ne)).comp w hg_d
  have hcs := hasDerivAt_cellState_w (r := x - (⌊x⌋ : ℝ)) hc₁ hc₂ hw hε₁ hε₂ hp1 hp2
  exact ⟨(hz.mul hcs.1).congr_deriv (by simp [dfloquetExt, tile]),
    (hz.mul hcs.2).congr_deriv (by simp [dfloquetExt, tile])⟩

/-- Product rule for `cellStateWDeriv` at `r = 1` when `p₀(y)` is a `g(y)`-eigenvector across
`(gapLow, gapHigh)`. -/
theorem dfloquetExt_one_of_eig {ε₁ ε₂ c₁ c₂ w : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) {g dg : ℝ → ℝ} {p₀ dp₀ : ℝ → ℝ × ℝ}
    (hI : Ioo gapLow gapHigh ∈ 𝓝 w)
    (heig : ∀ y ∈ Ioo gapLow gapHigh,
      cellState ε₁ ε₂ c₁ c₂ y (p₀ y) 1 = (g y * (p₀ y).1, g y * (p₀ y).2))
    (hg_d : HasDerivAt g (dg w) w)
    (hp1 : HasDerivAt (fun y ↦ (p₀ y).1) (dp₀ w).1 w)
    (hp2 : HasDerivAt (fun y ↦ (p₀ y).2) (dp₀ w).2 w) :
    cellStateWDeriv ε₁ ε₂ c₁ c₂ w (p₀ w) (dp₀ w) 1 =
      (dg w * (p₀ w).1 + g w * (dp₀ w).1, dg w * (p₀ w).2 + g w * (dp₀ w).2) := by
  have h1 := hasDerivAt_cellState_w (r := 1) hc₁ hc₂ hw hε₁ hε₂ hp1 hp2
  have h1' : HasDerivAt (fun y ↦ (cellState ε₁ ε₂ c₁ c₂ y (p₀ y) 1).1)
      (dg w * (p₀ w).1 + g w * (dp₀ w).1) w :=
    (hg_d.mul hp1).congr_of_eventuallyEq
      (Filter.eventually_of_mem hI fun y hy ↦ congrArg Prod.fst (heig y hy))
  have h2' : HasDerivAt (fun y ↦ (cellState ε₁ ε₂ c₁ c₂ y (p₀ y) 1).2)
      (dg w * (p₀ w).2 + g w * (dp₀ w).2) w :=
    (hg_d.mul hp2).congr_of_eventuallyEq
      (Filter.eventually_of_mem hI fun y hy ↦ congrArg Prod.snd (heig y hy))
  exact Prod.ext (h1.1.unique h1') (h1.2.unique h2')

/-- Spatial continuity of `floquetExt` when `p₀(w)` is a `g(w)`-eigenvector. -/
theorem continuous_floquetExt_x {ε₁ ε₂ c₁ c₂ w : ℝ} {g : ℝ → ℝ} {p₀ : ℝ → ℝ × ℝ}
    (hg_ne : g w ≠ 0)
    (heig : cellState ε₁ ε₂ c₁ c₂ w (p₀ w) 1 = (g w * (p₀ w).1, g w * (p₀ w).2)) :
    Continuous (fun x ↦ floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w) := by
  refine continuous_tile (fun k ↦ ?_) (fun k ↦ ?_)
  · have hs := continuous_cellState ε₁ ε₂ c₁ c₂ w (p₀ w)
    exact (continuous_const.mul (continuous_fst.comp hs)).prodMk
      (continuous_const.mul (continuous_snd.comp hs))
  · simp only [heig, cellState_zero, zpow_add_one₀ hg_ne]; ext <;> ring

/-- Spatial continuity of `dfloquetExt` when `p₀(w)` and `dp₀(w)` satisfy the eigenvector and
differentiated eigenvector gluing conditions. -/
theorem continuous_dfloquetExt_x {ε₁ ε₂ c₁ c₂ w : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) {g dg : ℝ → ℝ} {p₀ dp₀ : ℝ → ℝ × ℝ} (hg_ne : g w ≠ 0)
    (heig : cellState ε₁ ε₂ c₁ c₂ w (p₀ w) 1 = (g w * (p₀ w).1, g w * (p₀ w).2))
    (hdeig : cellStateWDeriv ε₁ ε₂ c₁ c₂ w (p₀ w) (dp₀ w) 1 =
      (dg w * (p₀ w).1 + g w * (dp₀ w).1, dg w * (p₀ w).2 + g w * (dp₀ w).2)) :
    Continuous (fun x ↦ dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w) := by
  refine continuous_tile (fun k ↦ ?_) (fun k ↦ ?_)
  · have hs := continuous_cellState ε₁ ε₂ c₁ c₂ w (p₀ w)
    have hds := continuous_cellStateWDeriv (ε₁ := ε₁) (ε₂ := ε₂) hc₁ hc₂ hw (p₀ w) (dp₀ w)
    fun_prop
  · have hz1 : g w ^ (k - 1) = g w ^ k * (g w)⁻¹ := zpow_sub_one₀ hg_ne k
    have hz2 : g w ^ (k + 1) = g w ^ k * g w := zpow_add_one₀ hg_ne k
    have hz3 : g w ^ ((k + 1) - 1) = g w ^ k := by rw [add_sub_cancel_right]
    simp only [heig, hdeig, cellState_zero, cellStateWDeriv_zero, Int.cast_add, Int.cast_one, hz3]
    ext <;> (rw [hz1, hz2]; field_simp [hg_ne]; ring)

private theorem layerEps_tile (ε₁ ε₂ x : ℝ) :
    layerEps ε₁ ε₂ x = layerEps ε₁ ε₂ (x - (⌊x⌋ : ℝ)) := by
  have hf : ⌊x - (⌊x⌋ : ℝ)⌋ = 0 := by
    rw [Int.floor_eq_iff]; simp only [Int.cast_zero, zero_add]
    exact ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  simp only [layerEps, hf, Int.cast_zero, sub_zero]

/-- Spatial Helmholtz first-order ODE satisfied by `floquetExt` away from `cellS`. -/
theorem hasDerivAt_floquetExt_x {ε₁ ε₂ c₁ c₂ x w : ℝ} (hc₁sq : c₁ ^ 2 = ε₁)
    (hc₂sq : c₂ ^ 2 = ε₂) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) (hxS : x ∉ cellS) {g : ℝ → ℝ} {p₀ : ℝ → ℝ × ℝ} (hg_ne : g w ≠ 0)
    (heig : cellState ε₁ ε₂ c₁ c₂ w (p₀ w) 1 = (g w * (p₀ w).1, g w * (p₀ w).2)) :
    HasDerivAt (fun y ↦ (floquetExt ε₁ ε₂ c₁ c₂ g p₀ y w).1)
        (layerEps ε₁ ε₂ x * (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).2) x ∧
      HasDerivAt (fun y ↦ (floquetExt ε₁ ε₂ c₁ c₂ g p₀ y w).2)
        (-w ^ 2 * (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).1) x := by
  let F : ℤ → ℝ → ℝ × ℝ := fun k r ↦
    let s := cellState ε₁ ε₂ c₁ c₂ w (p₀ w) r; (g w ^ k * s.1, g w ^ k * s.2)
  let G : ℤ → ℝ → ℝ × ℝ := fun k r ↦
    let s := cellState ε₁ ε₂ c₁ c₂ w (p₀ w) r
    (layerEps ε₁ ε₂ r * (g w ^ k * s.2), -w ^ 2 * (g w ^ k * s.1))
  have ht := hasDerivAt_tile (F := F) (G := G)
    (fun k ↦ by simp only [F, heig, cellState_zero, zpow_add_one₀ hg_ne]; ext <;> ring)
    (fun k ↦ by
      have h1 : layerEps ε₁ ε₂ 1 = ε₁ := by
        simpa only [Int.cast_one] using layerEps_eq_at_int ε₁ ε₂ 1
      simp only [G, heig, cellState_zero, h1, layerEps_zero, zpow_add_one₀ hg_ne]
      ext <;> ring)
    (fun k r hr ↦ by
      have hd := hasDerivAt_cellState_r hc₁sq hc₂sq hε₁ hε₂ hc₁ hc₂ hw (p₀ w) hr
      exact ⟨(hd.1.const_mul (g w ^ k)).congr_deriv (by simp only [G]; ring),
        (hd.2.const_mul (g w ^ k)).congr_deriv (by simp only [G]; ring)⟩)
    hxS
  refine ⟨ht.1.congr_deriv ?_, ht.2.congr_deriv ?_⟩
  · simp only [tile, G, floquetExt]; rw [← layerEps_tile]
  · simp only [tile, G, floquetExt]

/-- Spatial differentiated Helmholtz ODE satisfied by `dfloquetExt` away from `cellS`. -/
theorem hasDerivAt_dfloquetExt_x {ε₁ ε₂ c₁ c₂ x w : ℝ} (hc₁sq : c₁ ^ 2 = ε₁)
    (hc₂sq : c₂ ^ 2 = ε₂) (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hw : w ≠ 0) (hxS : x ∉ cellS) {g dg : ℝ → ℝ} {p₀ dp₀ : ℝ → ℝ × ℝ} (hg_ne : g w ≠ 0)
    (heig : cellState ε₁ ε₂ c₁ c₂ w (p₀ w) 1 = (g w * (p₀ w).1, g w * (p₀ w).2))
    (hdeig : cellStateWDeriv ε₁ ε₂ c₁ c₂ w (p₀ w) (dp₀ w) 1 =
      (dg w * (p₀ w).1 + g w * (dp₀ w).1, dg w * (p₀ w).2 + g w * (dp₀ w).2)) :
    HasDerivAt (fun y ↦ (dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ y w).1)
        (layerEps ε₁ ε₂ x * (dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).2) x ∧
      HasDerivAt (fun y ↦ (dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ y w).2)
        (-2 * w * (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).1 -
          w ^ 2 * (dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).1) x := by
  let F : ℤ → ℝ → ℝ × ℝ := fun k r ↦
    let s := cellState ε₁ ε₂ c₁ c₂ w (p₀ w) r
    let ds := cellStateWDeriv ε₁ ε₂ c₁ c₂ w (p₀ w) (dp₀ w) r
    ((k : ℝ) * g w ^ (k - 1) * dg w * s.1 + g w ^ k * ds.1,
      (k : ℝ) * g w ^ (k - 1) * dg w * s.2 + g w ^ k * ds.2)
  let G : ℤ → ℝ → ℝ × ℝ := fun k r ↦
    let u := g w ^ k * (cellState ε₁ ε₂ c₁ c₂ w (p₀ w) r).1
    let d := F k r
    (layerEps ε₁ ε₂ r * d.2, -2 * w * u - w ^ 2 * d.1)
  have hFglue : ∀ k : ℤ, F k 1 = F (k + 1) 0 := fun k ↦ by
    have hz1 : g w ^ (k - 1) = g w ^ k * (g w)⁻¹ := zpow_sub_one₀ hg_ne k
    have hz2 : g w ^ (k + 1) = g w ^ k * g w := zpow_add_one₀ hg_ne k
    have hz3 : g w ^ ((k + 1) - 1) = g w ^ k := by rw [add_sub_cancel_right]
    simp only [F, heig, hdeig, cellState_zero, cellStateWDeriv_zero, Int.cast_add, Int.cast_one,
      hz3]
    ext <;> (rw [hz1, hz2]; field_simp [hg_ne]; ring)
  have hGglue : ∀ k : ℤ, G k 1 = G (k + 1) 0 := fun k ↦ by
    have h1 : layerEps ε₁ ε₂ 1 = ε₁ := by
      simpa only [Int.cast_one] using layerEps_eq_at_int ε₁ ε₂ 1
    have hu : g w ^ k * (cellState ε₁ ε₂ c₁ c₂ w (p₀ w) 1).1 =
        g w ^ (k + 1) * (cellState ε₁ ε₂ c₁ c₂ w (p₀ w) 0).1 := by
      simp only [heig, cellState_zero, zpow_add_one₀ hg_ne]; ring
    simp only [G, h1, layerEps_zero, hFglue k, hu]
  have ht := hasDerivAt_tile (F := F) (G := G) hFglue hGglue
    (fun k r hr ↦ by
      have hds := hasDerivAt_cellState_r hc₁sq hc₂sq hε₁ hε₂ hc₁ hc₂ hw (p₀ w) hr
      have hdr := hasDerivAt_cellStateWDeriv_r hc₁sq hc₂sq hε₁ hε₂ hc₁ hc₂ hw (p₀ w) (dp₀ w) hr
      exact ⟨((hds.1.const_mul ((k : ℝ) * g w ^ (k - 1) * dg w)).add
        (hdr.1.const_mul (g w ^ k))).congr_deriv (by simp only [G, F]; ring),
        ((hds.2.const_mul ((k : ℝ) * g w ^ (k - 1) * dg w)).add
        (hdr.2.const_mul (g w ^ k))).congr_deriv (by simp only [G, F]; ring)⟩)
    hxS
  refine ⟨ht.1.congr_deriv ?_, ht.2.congr_deriv ?_⟩
  · simp only [tile, G, dfloquetExt, F]; rw [← layerEps_tile]
  · simp only [tile, G, floquetExt, dfloquetExt, F]

/-! ### Exponential Decay, Integrability, and Positivity of Floquet Extensions -/

private theorem pair_bound {f : ℝ → ℝ × ℝ} (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, |(f t).1| ≤ M ∧ |(f t).2| ≤ M := by
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.fst.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.snd.continuousOn
  exact ⟨max (max M₁ M₂) 0, le_max_right _ _, fun t ht ↦
    ⟨(Real.norm_eq_abs _ ▸ hM₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (Real.norm_eq_abs _ ▸ hM₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))⟩⟩

private theorem integrableOn_sq_pos_of_exp {f : ℝ → ℝ} {s : Set ℝ} {C a x₀ : ℝ}
    (hs_open : IsOpen s) (hs_meas : MeasurableSet s) (hf_cont : Continuous f)
    (hexp : IntegrableOn (fun x ↦ C ^ 2 * Real.exp (2 * a * x)) s)
    (hbound : ∀ x ∈ s, |f x| ≤ C * Real.exp (a * x))
    (hx₀ : x₀ ∈ s) (hfx₀ : f x₀ ≠ 0) :
    IntegrableOn (fun x ↦ f x ^ 2) s ∧ 0 < ∫ x in s, f x ^ 2 := by
  have hint : IntegrableOn (fun x ↦ f x ^ 2) s := by
    refine hexp.mono' (hf_cont.pow 2).aestronglyMeasurable ?_
    refine (ae_restrict_mem hs_meas).mono fun x hx ↦ ?_
    rw [Real.norm_eq_abs, abs_pow]
    have h1 := pow_le_pow_left₀ (abs_nonneg (f x)) (hbound x hx) 2
    refine h1.trans_eq ?_; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  refine ⟨hint, (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint).mpr ?_⟩
  exact ((isOpen_ne_fun (hf_cont.pow 2) continuous_const).inter hs_open).measure_pos volume
    ⟨x₀, ⟨by simp [hfx₀], hx₀⟩⟩

/-- Square-integrability and strict positivity of the `L²(0, ∞)` norm for decaying Floquet
extensions (`0 < |g w| < 1`). -/
theorem floquetExt_right_integrable_pos {ε₁ ε₂ c₁ c₂ w : ℝ} {g : ℝ → ℝ}
    {p₀ : ℝ → ℝ × ℝ} (hg_ne : g w ≠ 0) (hg_lt : |g w| < 1)
    (heig : cellState ε₁ ε₂ c₁ c₂ w (p₀ w) 1 = (g w * (p₀ w).1, g w * (p₀ w).2))
    (hu0 : (p₀ w).1 ≠ 0) :
    IntegrableOn (fun x ↦ (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).1 ^ 2) (Ioi 0) ∧
      0 < ∫ x in Ioi (0 : ℝ), (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).1 ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := pair_bound (continuous_cellState ε₁ ε₂ c₁ c₂ w (p₀ w))
  let r := |g w|
  have hr_pos : 0 < r := abs_pos.mpr hg_ne
  have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos hg_lt
  refine integrableOn_sq_pos_of_exp isOpen_Ioi measurableSet_Ioi
    (continuous_fst.comp (continuous_floquetExt_x hg_ne heig))
    ((integrableOn_exp_mul_Ioi (by linarith) 0).const_mul ((M * r⁻¹) ^ 2))
    (fun x hx ↦ ?_) (by norm_num : (1 : ℝ) ∈ Ioi 0) ?_
  · have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hn_eq : (⌊x⌋₊ : ℤ) = ⌊x⌋ := Int.natCast_floor_eq_floor hx0
    have hfrac : x - (⌊x⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
    have hx_lt : x - 1 < (⌊x⌋₊ : ℝ) := by
      rw [← Int.cast_natCast, hn_eq]; linarith [Int.lt_floor_add_one x]
    have hle_exp : r ^ ⌊x⌋₊ ≤ r⁻¹ * Real.exp ((Real.log r) * x) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos]
      refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx_lt.le hlog_neg.le)).trans_eq ?_
      rw [mul_sub, mul_one, Real.exp_sub, Real.exp_log hr_pos, div_eq_inv_mul]
    calc |(floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).1|
        = r ^ ⌊x⌋₊ * |(cellState ε₁ ε₂ c₁ c₂ w (p₀ w) (x - ⌊x⌋)).1| := by
            simp only [floquetExt, tile, abs_mul, ← hn_eq, zpow_natCast, abs_pow]; rfl
      _ ≤ r ^ ⌊x⌋₊ * M := mul_le_mul_of_nonneg_left (hM _ hfrac).1 (pow_nonneg hr_pos.le _)
      _ ≤ (r⁻¹ * Real.exp ((Real.log r) * x)) * M := mul_le_mul_of_nonneg_right hle_exp hM0
      _ = M * r⁻¹ * Real.exp (Real.log r * x) := by ring
  · simp only [floquetExt, tile, show ⌊(1 : ℝ)⌋ = 1 from Int.floor_one, Int.cast_one, sub_self,
      cellState_zero, zpow_one]
    exact mul_ne_zero hg_ne hu0

/-- Decay to `0` at `+∞` of `fluxWronskian` for decaying Floquet extensions (`0 < |g w| < 1`). -/
theorem fluxWronskian_floquetExt_tendsto_right {ε₁ ε₂ c₁ c₂ w : ℝ} (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) (hw : w ≠ 0) {g dg : ℝ → ℝ} {p₀ dp₀ : ℝ → ℝ × ℝ}
    (hg_ne : g w ≠ 0) (hg_lt : |g w| < 1) :
    Tendsto (fluxWronskian
      (fun x ↦ (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).1)
      (fun x ↦ (floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).2)
      (fun x ↦ (dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).1)
      (fun x ↦ (dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).2)) atTop (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := pair_bound (continuous_cellState ε₁ ε₂ c₁ c₂ w (p₀ w))
  obtain ⟨Md, hMd0, hMd⟩ :=
    pair_bound (continuous_cellStateWDeriv (ε₁ := ε₁) (ε₂ := ε₂) hc₁ hc₂ hw (p₀ w) (dp₀ w))
  let r := |g w|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  let K : ℝ := 2 * M * (M * |dg w| * r⁻¹ + Md)
  have hlim_nat : Tendsto (fun m : ℕ ↦ K * ((m : ℝ) * (r ^ 2) ^ m + (r ^ 2) ^ m)) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      ((tendsto_self_mul_const_pow_of_lt_one (sq_nonneg r) hr2_lt).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2_lt)).const_mul K
  have hfl_top : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop :=
    tendsto_atTop.mpr fun N ↦ (eventually_ge_atTop (N : ℝ)).mono fun _ hx ↦ Nat.le_floor hx
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hlim_nat.comp hfl_top))
  refine (eventually_ge_atTop (0 : ℝ)).mono fun x hx0 ↦ ?_
  have hn_eq : (⌊x⌋₊ : ℤ) = ⌊x⌋ := Int.natCast_floor_eq_floor hx0
  have hfrac : x - (⌊x⌋ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have hpow : |g w ^ ⌊x⌋| = r ^ ⌊x⌋₊ := by rw [abs_zpow, ← hn_eq, zpow_natCast]
  have hpow1 : |g w ^ (⌊x⌋ - 1)| = r ^ ⌊x⌋₊ * r⁻¹ := by
    rw [zpow_sub₀ hg_ne, abs_div, hpow, zpow_one, div_eq_mul_inv]
  have hfl : |(⌊x⌋ : ℝ)| = (⌊x⌋₊ : ℝ) := by
    rw [← hn_eq, Int.cast_natCast]; exact abs_of_nonneg (Nat.cast_nonneg _)
  let D := ((⌊x⌋₊ : ℝ) * (M * |dg w| * r⁻¹) + Md) * r ^ ⌊x⌋₊
  have hb_d : ∀ a b : ℝ, |a| ≤ M → |b| ≤ Md →
      |(⌊x⌋ : ℝ) * g w ^ (⌊x⌋ - 1) * dg w * a + g w ^ ⌊x⌋ * b| ≤ D := fun a b ha hb ↦ by
    have h1 : |(⌊x⌋ : ℝ) * g w ^ (⌊x⌋ - 1) * dg w * a| ≤
      (⌊x⌋₊ : ℝ) * (M * |dg w| * r⁻¹) * r ^ ⌊x⌋₊ := by
      simp only [abs_mul, hfl, hpow1]
      exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by ring)
    have h2 : |g w ^ ⌊x⌋ * b| ≤ Md * r ^ ⌊x⌋₊ := by
      rw [abs_mul, hpow, mul_comm Md]; exact mul_le_mul_of_nonneg_left hb (pow_nonneg hr0 _)
    exact (abs_add_le _ _).trans (by dsimp [D]; linarith)
  have hu_b : |(floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).1| ≤ M * r ^ ⌊x⌋₊ := by
    simp only [floquetExt, tile, abs_mul, hpow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ hfrac).1 (pow_nonneg hr0 _)
  have hv_b : |(floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).2| ≤ M * r ^ ⌊x⌋₊ := by
    simp only [floquetExt, tile, abs_mul, hpow, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM _ hfrac).2 (pow_nonneg hr0 _)
  have hphi_b : |(dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).1| ≤ D :=
    hb_d _ _ (hM _ hfrac).1 (hMd _ hfrac).1
  have hpsi_b : |(dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).2| ≤ D :=
    hb_d _ _ (hM _ hfrac).2 (hMd _ hfrac).2
  have hm1 := mul_le_mul hv_b hphi_b (abs_nonneg _) (mul_nonneg hM0 (pow_nonneg hr0 _))
  have hm2 := mul_le_mul hu_b hpsi_b (abs_nonneg _) (mul_nonneg hM0 (pow_nonneg hr0 _))
  have hr2 : r ^ ⌊x⌋₊ * r ^ ⌊x⌋₊ = (r ^ 2) ^ ⌊x⌋₊ := by
    rw [← sq, ← pow_mul, mul_comm ⌊x⌋₊ 2, pow_mul]
  have hn1 : (⌊x⌋₊ : ℝ) * (M * |dg w| * r⁻¹) + Md ≤ (M * |dg w| * r⁻¹ + Md) * ((⌊x⌋₊ : ℝ) + 1) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊,
      mul_nonneg hM0 (mul_nonneg (abs_nonneg (dg w)) (inv_nonneg.mpr hr0))]
  rw [Real.norm_eq_abs, fluxWronskian_apply]
  refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
  calc |(floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).2| * |(dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).1| +
        |(floquetExt ε₁ ε₂ c₁ c₂ g p₀ x w).1| * |(dfloquetExt ε₁ ε₂ c₁ c₂ g dg p₀ dp₀ x w).2|
      ≤ 2 * (M * r ^ ⌊x⌋₊ * D) := by linarith
    _ ≤ 2 * (M * r ^ ⌊x⌋₊ * ((M * |dg w| * r⁻¹ + Md) * ((⌊x⌋₊ : ℝ) + 1) * r ^ ⌊x⌋₊)) := by
          dsimp [D]; gcongr
    _ = K * ((⌊x⌋₊ : ℝ) * (r ^ 2) ^ ⌊x⌋₊ + (r ^ 2) ^ ⌊x⌋₊) := by
          dsimp [K]
          rw [show (r ^ 2) ^ ⌊x⌋₊ = r ^ ⌊x⌋₊ * r ^ ⌊x⌋₊ from hr2.symm]
          ring

/-! ### Band-Edge Flux Eigenmodes and Mirror Parity via Energy Conservation -/

private theorem ode_zero_on_Icc {f g : ℝ → ℝ} {a b ε w : ℝ} (_hab : a ≤ b)
    (hε : 0 < ε) (hw : w ≠ 0) (hf_cont : ContinuousOn f (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hf_d : ∀ x ∈ Ioo a b, HasDerivAt f (ε * g x) x)
    (hg_d : ∀ x ∈ Ioo a b, HasDerivAt g (-w ^ 2 * f x) x)
    (hf_a : f a = 0) (hg_a : g a = 0) :
    ∀ x ∈ Icc a b, f x = 0 ∧ g x = 0 := by
  let E : ℝ → ℝ := fun x ↦ w ^ 2 * f x ^ 2 + ε * g x ^ 2
  have hE_cont : ContinuousOn E (Icc a b) :=
    (continuousOn_const.mul (hf_cont.pow 2)).add (continuousOn_const.mul (hg_cont.pow 2))
  have hE_deriv : ∀ x ∈ Ioo a b, HasDerivAt E 0 x := fun x hx ↦
    (((hf_d x hx).pow 2).const_mul (w ^ 2) |>.add
      (((hg_d x hx).pow 2).const_mul ε)).congr_deriv (by ring)
  have hE_zero : ∀ x ∈ Icc a b, E x = 0 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · simp [E, hf_a, hg_a]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hax
        (hE_cont.mono (Icc_subset_Icc_right hx.2))
        (fun y hy ↦ hE_deriv y ⟨hy.1, hy.2.trans_le hx.2⟩)
      have hEa : E a = 0 := by simp [E, hf_a, hg_a]
      have hdiff : E x - E a = 0 := by
        have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hax.ne')
        exact this
      linarith
  intro x hx
  have hEx := hE_zero x hx
  have h1 : 0 ≤ w ^ 2 * f x ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ ε * g x ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : w ^ 2 * f x ^ 2 = 0)).resolve_left
      (pow_ne_zero 2 hw)),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith : ε * g x ^ 2 = 0)).resolve_left hε.ne')⟩

private theorem not_mem_cellS_Ioo01 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h14 : x ≠ 1 / 4) (h34 : x ≠ 3 / 4) : x ∉ cellS := by
  rintro ⟨k, rfl | rfl⟩
  · have hk1 : 0 ≤ k := not_lt.mp fun hlt ↦ by
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    have hk0 : k ≤ 0 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < 1))
    have hk : k = 0 := by omega
    subst hk; norm_num at h14
  · have hk1 : 0 ≤ k := not_lt.mp fun hlt ↦ by
      have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith
    have hk0 : k ≤ 0 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith : (k : ℝ) < 1))
    have hk : k = 0 := by omega
    subst hk; norm_num at h34

private theorem edge_mode_parity_real {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {w : ℝ}
    (hw : w ≠ 0) {u v : ℝ → ℝ} (hu_c : Continuous u) (hv_c : Continuous v)
    (hu_d : ∀ x : ℝ, x ∉ cellS → HasDerivAt u (layerEps ε₁ ε₂ x * v x) x)
    (hv_d : ∀ x : ℝ, x ∉ cellS → HasDerivAt v (-w ^ 2 * u x) x)
    (hqp : ∀ x : ℝ, u (x + 1) = -u x ∧ v (x + 1) = -v x)
    (sign : ℝ) (h0u : u 1 = sign * u 0) (h0v : (-v 1) = sign * v 0) :
    ∀ x : ℝ, u (1 - x) = sign * u x := by
  let f : ℝ → ℝ := fun x ↦ u (1 - x) - sign * u x
  let g : ℝ → ℝ := fun x ↦ -v (1 - x) - sign * v x
  have hlin : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y) (-1 : ℝ) x := fun x ↦
    ((hasDerivAt_id' x).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hf_c : Continuous f :=
    (hu_c.comp (continuous_const.sub continuous_id)).sub (continuous_const.mul hu_c)
  have hg_c : Continuous g :=
    (hv_c.comp (continuous_const.sub continuous_id)).neg.sub (continuous_const.mul hv_c)
  have hf_d : ∀ x : ℝ, x ∉ cellS → HasDerivAt f (layerEps ε₁ ε₂ x * g x) x := fun x hxS ↦ by
    have hεsym : layerEps ε₁ ε₂ (1 - x) = layerEps ε₁ ε₂ x :=
      isSymmetricCellFn_iff.mp (layerEps_sym ε₁ ε₂) x
    have h1 := (hu_d (1 - x) (fun h ↦ hxS ((cellS_sym x).mp h))).comp x (hlin x)
    exact (h1.sub ((hu_d x hxS).const_mul sign)).congr_deriv
      (by dsimp only [g]; rw [hεsym]; ring)
  have hg_d : ∀ x : ℝ, x ∉ cellS → HasDerivAt g (-w ^ 2 * f x) x := fun x hxS ↦ by
    have h1 := ((hv_d (1 - x) (fun h ↦ hxS ((cellS_sym x).mp h))).comp x (hlin x)).neg
    exact (h1.sub ((hv_d x hxS).const_mul sign)).congr_deriv (by dsimp only [f]; ring)
  have hI1 := ode_zero_on_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4) hε₁ hw hf_c.continuousOn
    hg_c.continuousOn
    (fun x hx ↦ by
      have h := hf_d x (not_mem_cellS_Ioo01 hx.1 (by linarith [hx.2]) hx.2.ne (by linarith [hx.2]))
      rwa [layerEps_eq_of_Ioo_one 0 (by simpa using hx.1) (by simpa using hx.2)] at h)
    (fun x hx ↦ hg_d x (not_mem_cellS_Ioo01 hx.1 (by linarith [hx.2]) hx.2.ne (by linarith [hx.2])))
    (by simp [f, h0u]) (by simp [g, h0v])
  have h14 := hI1 (1 / 4) ⟨by norm_num, le_rfl⟩
  have hI2 := ode_zero_on_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) hε₂ hw hf_c.continuousOn
    hg_c.continuousOn
    (fun x hx ↦ by
      have h := hf_d x (not_mem_cellS_Ioo01 (by linarith [hx.1]) (by linarith [hx.2])
        hx.1.ne' hx.2.ne)
      rwa [layerEps_eq_of_Ioo_two 0 (by simpa using hx.1) (by simpa using hx.2)] at h)
    (fun x hx ↦ hg_d x (not_mem_cellS_Ioo01 (by linarith [hx.1]) (by linarith [hx.2])
      hx.1.ne' hx.2.ne)) h14.1 h14.2
  have h34 := hI2 (3 / 4) ⟨by norm_num, le_rfl⟩
  have hI3 := ode_zero_on_Icc (by norm_num : (3 / 4 : ℝ) ≤ 1) hε₁ hw hf_c.continuousOn
    hg_c.continuousOn
    (fun x hx ↦ by
      have h := hf_d x (not_mem_cellS_Ioo01 (by linarith [hx.1]) hx.2
        (by linarith [hx.1]) hx.1.ne')
      rwa [layerEps_eq_of_Ioo_three 0 (by simpa using hx.1) (by simpa using hx.2)] at h)
    (fun x hx ↦ hg_d x (not_mem_cellS_Ioo01 (by linarith [hx.1]) hx.2 (by linarith [hx.1])
      hx.1.ne')) h34.1 h34.2
  have hI01 : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := fun x hx ↦ by
    rcases le_or_gt x (1 / 4) with h1 | h1
    · exact (hI1 x ⟨hx.1, h1⟩).1
    · rcases le_or_gt x (3 / 4) with h2 | h2
      · exact (hI2 x ⟨h1.le, h2⟩).1
      · exact (hI3 x ⟨h2.le, hx.2⟩).1
  have hqp_int : ∀ k : ℤ, ∀ y : ℝ, u (y + k) = (-1 : ℝ) ^ k * u y := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro y; simp
    | succ n ih =>
      intro y; rw [show y + ((n + 1 : ℤ) : ℝ) = (y + (n : ℤ)) + 1 by push_cast; ring, (hqp _).1,
        ih y, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
    | pred n ih =>
      intro y
      have h := (hqp (y + ((-n - 1 : ℤ) : ℝ))).1
      rw [show y + ((-n - 1 : ℤ) : ℝ) + 1 = y + ((-n : ℤ) : ℝ) by push_cast; ring] at h
      have h' : u (y + ((-n - 1 : ℤ) : ℝ)) = -u (y + ((-n : ℤ) : ℝ)) := by linarith
      rw [h', ih y, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  intro x; set k : ℤ := ⌊x⌋; set r : ℝ := x - k
  have hr : r ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  have hinv : ((-1 : ℝ) ^ k)⁻¹ = (-1 : ℝ) ^ k := by rw [← inv_zpow, inv_neg, inv_one]
  rw [show x = r + k by simp [r], show 1 - (r + k) = (1 - r) + ((-k : ℤ) : ℝ) by push_cast; ring,
    hqp_int (-k) (1 - r), hqp_int k r, zpow_neg, hinv, sub_eq_zero.mp (hI01 r hr)]
  ring

/-- Constructs the `κ = π` flux Bloch eigenmode from a `-1`-eigenvector `p₀` of `cellState ... 1`
and determines its mirror parity and bulk index `-1` (for `p₀ = (1, 0)`) or `+1` (for `p₀ =
  (0, 1)`). -/
theorem edge_mode_props {ε₁ ε₂ c₁ c₂ w : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hc₁sq : c₁ ^ 2 = ε₁) (hc₂sq : c₂ ^ 2 = ε₂) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hw : 0 < w)
    (p₀ : ℝ × ℝ) (hp₀_ne : p₀ ≠ (0, 0))
    (heig : cellState ε₁ ε₂ c₁ c₂ w p₀ 1 = (-p₀.1, -p₀.2)) :
    let uR : ℝ → ℝ := fun x ↦ (floquetExt ε₁ ε₂ c₁ c₂ (fun _ ↦ -1) (fun _ ↦ p₀) x w).1
    let vR : ℝ → ℝ := fun x ↦ (floquetExt ε₁ ε₂ c₁ c₂ (fun _ ↦ -1) (fun _ ↦ p₀) x w).2
    let u : ℝ → ℂ := fun x ↦ (uR x : ℂ)
    let v : ℝ → ℂ := fun x ↦ (vR x : ℂ)
    IsFluxBlochEigenmode 1 (fun x _ ↦ layerEps ε₁ ε₂ x) cellS Real.pi w (w ^ 2 : ℂ) u v ∧
      (p₀ = (1, 0) → IsAntisymmetricCellFn u ∧ bulkIndex u = -1) ∧
      (p₀ = (0, 1) → IsSymmetricCellFn u ∧ bulkIndex u = 1) := by
  intro uR vR u v
  have heig' : cellState ε₁ ε₂ c₁ c₂ w p₀ 1 = ((-1 : ℝ) * p₀.1, (-1 : ℝ) * p₀.2) := by
    simpa only [neg_one_mul] using heig
  have huR_c : Continuous uR := continuous_fst.comp (continuous_floquetExt_x (by norm_num) heig')
  have hvR_c : Continuous vR := continuous_snd.comp (continuous_floquetExt_x (by norm_num) heig')
  have hderiv : ∀ x : ℝ, x ∉ cellS →
      HasDerivAt uR (layerEps ε₁ ε₂ x * vR x) x ∧ HasDerivAt vR (-w ^ 2 * uR x) x :=
    fun x hxS ↦ hasDerivAt_floquetExt_x hc₁sq hc₂sq hε₁.ne' hε₂.ne' hc₁ hc₂ hw.ne' hxS
      (by norm_num) heig'
  have hqpR : ∀ x : ℝ, uR (x + 1) = -uR x ∧ vR (x + 1) = -vR x := fun x ↦ by
    simp only [uR, vR, floquetExt, tile, Int.floor_add_one, Int.cast_add, Int.cast_one,
      show x + 1 - (⌊x⌋ + 1 : ℝ) = x - ⌊x⌋ by ring, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    constructor <;> ring
  have hne : ∃ x : ℝ, u x ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hu_all : ∀ x : ℝ, uR x = 0 := fun x ↦ Complex.ofReal_eq_zero.mp (hzero x)
    have hp1 : p₀.1 = 0 := by simpa [uR, floquetExt_zero] using hu_all 0
    have hv_zero : ∀ x ∈ Ioo (0 : ℝ) (1 / 4), vR x = 0 := fun x hx ↦
      (mul_eq_zero.mp ((hderiv x (not_mem_cellS_Ioo01 hx.1 (by linarith [hx.2]) hx.2.ne
        (by linarith [hx.2]))).1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall hu_all)))).resolve_left (layerEps_ne_zero hε₁.ne' hε₂.ne' x)
    have hv0 : vR 0 = 0 := tendsto_nhds_unique hvR_c.continuousAt.continuousWithinAt
      (tendsto_const_nhds.congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
          fun _ hx ↦ (hv_zero _ hx).symm))
    exact hp₀_ne (Prod.ext hp1 (by simpa [vR, floquetExt_zero] using hv0))
  have hpar := fun sign h0u h0v ↦ edge_mode_parity_real hε₁ hε₂ hw.ne' huR_c hvR_c
    (fun x hxS ↦ (hderiv x hxS).1) (fun x hxS ↦ (hderiv x hxS).2) hqpR sign h0u h0v
  have hmode :
      IsFluxBlochEigenmode 1 (fun x _ ↦ layerEps ε₁ ε₂ x) cellS Real.pi w (w ^ 2 : ℂ) u v := by
    rw [isFluxBlochEigenmode_def]
    refine ⟨one_ne_zero, fun x _ ↦ layerEps_ne_zero hε₁.ne' hε₂.ne' x, hne,
      Complex.continuous_ofReal.comp huR_c, Complex.continuous_ofReal.comp hvR_c,
      fun x hxS ↦ ((hderiv x hxS).1.ofReal_comp).congr_deriv (by push_cast; rfl),
      fun x hxS ↦ ((hderiv x hxS).2.ofReal_comp).congr_deriv (by push_cast; ring), ?_⟩
    rw [isQuasiPeriodic_def]; intro x
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]; exact Complex.exp_pi_mul_I
    rw [hpi]
    exact ⟨by simp only [u, (hqpR x).1, Complex.ofReal_neg]; ring,
      by simp only [v, (hqpR x).2, Complex.ofReal_neg]; ring⟩
  refine ⟨hmode, ?_, ?_⟩
  · rintro rfl
    have hu0 := (hqpR 0).1; have hv0 := (hqpR 0).2
    rw [zero_add] at hu0 hv0; simp only [uR, vR, floquetExt_zero] at hu0 hv0
    have h1 : IsAntisymmetricCellFn u := isAntisymmetricCellFn_iff.mpr fun x ↦ by
      have hx := hpar (-1) (by simpa [uR, floquetExt_zero] using hu0)
        (by simpa [vR, floquetExt_zero] using hv0) x
      simp only [u, hx, neg_one_mul, Complex.ofReal_neg]
    exact ⟨h1, bulkIndex_eq_neg_one_of_antisym hne h1⟩
  · rintro rfl
    have hu0 := (hqpR 0).1; have hv0 := (hqpR 0).2
    rw [zero_add] at hu0 hv0; simp only [uR, vR, floquetExt_zero] at hu0 hv0
    have h1 : IsSymmetricCellFn u := isSymmetricCellFn_iff.mpr fun x ↦ by
      have hx := hpar 1 (by simpa [uR, floquetExt_zero] using hu0)
        (by linarith [hv0, show vR 0 = 1 by simp [vR, floquetExt_zero]]) x
      simp only [u, hx, one_mul]
    exact ⟨h1, bulkIndex_eq_one_of_sym h1⟩

end Papers.arxiv_2311_05998
