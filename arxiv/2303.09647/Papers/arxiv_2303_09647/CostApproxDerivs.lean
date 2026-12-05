module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Ubl, Benjamin D. Robinson, Matthew
   T. Hale, "Anomaly Search Over Many Sequences With Switching Costs", arXiv:2303.09647 (v1),
   https://arxiv.org/abs/2303.09647. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09647.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Algebraic Derivation and Derivatives of the Brownian-Motion Approximate Cost

Algebraic derivation of the Brownian-motion approximate cost `costApprox` (`C(δL, δU)`),
Proposition 1 (`δU^*` optimality via strict monotonicity of `C(δL, ·)`), and first and second
partial derivatives of `C(·, δU)` with respect to `δL`, including component monotonicity and
endpoint limits, for Matthew Ubl, Benjamin D. Robinson, and Matthew T. Hale, *Anomaly Search Over
Many Sequences With Switching Costs* (`arXiv:2303.09647v1`).

## Main declarations

* `Papers.«arxiv-2303.09647».bmBeta_div_one_sub_bmAlpha`, `one_sub_bmBeta_div_bmAlpha`,
  `eq_bmAlpha_bmBeta_iff`, `costApprox_eq_bmApprox`, `costApprox_sub_bl_eq_bmApprox`,
  `bmFalseAlarm_le_iff_deltaUStar_le`: exact inversion of the stage error-rate relations,
  derivation of `costApprox`, and equivalence between the false-alarm constraint and
  `deltaUStar π ε ≤ δU`.
* `Papers.«arxiv-2303.09647».strictMonoOn_costApprox_deltaU`, `one_lt_deltaUStar`,
  `costApprox_deltaUStar_le`, `costApprox_deltaUStar_lt`: strict monotonicity of `C(δL, ·)` on
  `[1, ∞)` and optimality of `deltaUStar π ε` (Proposition 1).
* `Papers.«arxiv-2303.09647».costApproxDeriv1`, `costTerm12Deriv2`, `costTerm3Deriv2`,
  `costApproxDeriv2`, `hasDerivAt_costApprox_deltaL`, `hasDerivAt_costApproxDeriv1`: explicit
  first and second partial derivatives of `C(δL, δU)` with respect to `δL`.
* `Papers.«arxiv-2303.09647».strictAntiOn_costTerm12Deriv2`, `tendsto_costTerm12Deriv2_nhdsGT_zero`,
  `tendsto_costTerm12Deriv2_nhdsLT_one`, `costTerm12Deriv2_gt_limit`, `monotoneOn_costTerm3Deriv2`,
  `strictMonoOn_costTerm3Deriv2`, `tendsto_costTerm3Deriv2_nhdsGT_zero`,
  `bl_mul_lt_tendsto_costTerm3Deriv2`, `tendsto_costTerm3Deriv2_nhdsLT_one`: monotonicity,
  endpoint limits, and sharp lower bounds for the two second-derivative components on `(0, 1)`.

## Source correspondence

* Brownian-motion error-rate inversion, Eqs. (9)–(10), and Problem 2:
  `main.tex` lines 287–329
  (`[label=eqn:switchesalphabeta]`, `[label=eqn:cost]`, `[label=approxprob]`).
* Proposition 1 (`δU^*` optimality): `main.tex` lines 332–335 (`[label=prop1]`).
* First/second partial derivatives and component limits in Proposition 2 proof: `main.tex` lines
  349–352 (`[label=prop2]`).

## Formalization notes

See `Papers/arxiv-2303.09647/README.md` (`## Formalization Notes`) regarding the exact factor
`2` in `lim_{δL → 0⁺} ∂²C₃ / ∂δL² = 2 * bl * (δU - 1) / (1 + π * (δU - 1))`
(`tendsto_costTerm3Deriv2_nhdsGT_zero`, `bl_mul_lt_tendsto_costTerm3Deriv2`) versus the paper
proof's stated `bl * (δU - 1) / (1 + π * (δU - 1))`.
-/

public section

namespace Papers.arxiv_2303_09647

open Filter Set Topology

/-! ### Algebraic derivation of Brownian-motion rates, cost, and error constraint -/

private lemma one_add_pi_mul_pos {π δU : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hδU : 0 ≤ δU) :
    0 < 1 + π * (δU - 1) := by
  nlinarith [hπ.1, hπ.2]

private lemma strictAntiOn_Ioc_of_hasDerivAt_neg {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioo 0 1, f' x < 0) :
    StrictAntiOn f (Set.Ioc 0 1) :=
  strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Ioc 0 1)
    (fun x hx ↦ (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioc] at hx; exact (hf x hx.1).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ioc] at hx; exact hneg x hx)

private lemma strictMonoOn_Ioc_of_hasDerivAt_pos {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Set.Ioo 0 1, 0 < f' x) :
    StrictMonoOn f (Set.Ioc 0 1) :=
  strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ioc 0 1)
    (fun x hx ↦ (hf x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioc] at hx; exact (hf x hx.1).hasDerivWithinAt)
    (fun x hx ↦ by rw [interior_Ioc] at hx; exact hpos x hx)

private lemma pos_on_Ioo_of_strictAntiOn_Ioc {f f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hneg : ∀ x ∈ Set.Ioo 0 1, f' x < 0) (hf1 : f 1 = 0) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    0 < f x := by
  have h := strictAntiOn_Ioc_of_hasDerivAt_neg hf hneg ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2
  linarith

/-- For `δL < 1 < δU`, the approximate false-positive rate `bmAlpha δL δU` lies in `(0, 1)`. -/
theorem bmAlpha_mem_Ioo {δL δU : ℝ} (hδL : δL < 1) (hδU : 1 < δU) :
    bmAlpha δL δU ∈ Set.Ioo 0 1 := by
  rw [bmAlpha_def]
  have hden : 0 < δU - δL := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- For `0 < δL < 1 < δU`, the approximate false-negative rate `bmBeta δL δU` lies in `(0, 1)`. -/
theorem bmBeta_mem_Ioo {δL δU : ℝ} (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 < δU) :
    bmBeta δL δU ∈ Set.Ioo 0 1 := by
  rw [bmBeta_def, ← mul_div_assoc]
  have hden : 0 < δU - δL := by linarith [hδL.2]
  refine ⟨div_pos (mul_pos hδL.1 (by linarith)) hden, (div_lt_one hden).mpr ?_⟩
  nlinarith [hδL.1, hδL.2]

/-- Complement `1 - bmAlpha δL δU = (δU - 1) / (δU - δL)` for `δL ≠ δU`. -/
theorem one_sub_bmAlpha {δL δU : ℝ} (hne : δL ≠ δU) :
    1 - bmAlpha δL δU = (δU - 1) / (δU - δL) := by
  rw [bmAlpha_def]
  have hsub : δU - δL ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp; ring

/-- Complement `1 - bmBeta δL δU = δU * ((1 - δL) / (δU - δL))` for `δL ≠ δU`. -/
theorem one_sub_bmBeta {δL δU : ℝ} (hne : δL ≠ δU) :
    1 - bmBeta δL δU = δU * ((1 - δL) / (δU - δL)) := by
  rw [bmBeta_def]
  have hsub : δU - δL ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp; ring

/-- The approximate rates `bmAlpha` and `bmBeta` satisfy `β / (1 - α) = δL` for `δL < 1 < δU`. -/
theorem bmBeta_div_one_sub_bmAlpha {δL δU : ℝ} (hδL : δL < 1) (hδU : 1 < δU) :
    bmBeta δL δU / (1 - bmAlpha δL δU) = δL := by
  rw [bmBeta_def, one_sub_bmAlpha (by linarith)]
  have hsub : δU - δL ≠ 0 := by linarith
  have hdu1 : δU - 1 ≠ 0 := by linarith
  field_simp

/-- The approximate rates `bmAlpha` and `bmBeta` satisfy `(1 - β) / α = δU` for `δL < 1 < δU`. -/
theorem one_sub_bmBeta_div_bmAlpha {δL δU : ℝ} (hδL : δL < 1) (hδU : 1 < δU) :
    (1 - bmBeta δL δU) / bmAlpha δL δU = δU := by
  rw [one_sub_bmBeta (by linarith), bmAlpha_def]
  have hsub : δU - δL ≠ 0 := by linarith
  have hdl1 : 1 - δL ≠ 0 := by linarith
  field_simp

/-- Exact algebraic equivalence between the threshold-ratio equations `β / (1 - α) = δL`,
`(1 - β) / α = δU` and the closed-form expressions `(bmAlpha δL δU, bmBeta δL δU)`. -/
theorem eq_bmAlpha_bmBeta_iff {α β δL δU : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (hδL : δL < 1) (hδU : 1 < δU) :
    (β / (1 - α) = δL ∧ (1 - β) / α = δU) ↔
      (α = bmAlpha δL δU ∧ β = bmBeta δL δU) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hβ : β = δL * (1 - α) := (div_eq_iff (sub_ne_zero.mpr hα₁.symm)).mp h1
    have h1β : 1 - β = δU * α := (div_eq_iff hα₀).mp h2
    have hα_eq : α = bmAlpha δL δU := by
      rw [bmAlpha_def]
      exact (eq_div_iff (by linarith)).mpr (by linarith)
    refine ⟨hα_eq, ?_⟩
    rw [hβ, hα_eq, one_sub_bmAlpha (by linarith), bmBeta_def]
  · rintro ⟨rfl, rfl⟩
    exact ⟨bmBeta_div_one_sub_bmAlpha hδL hδU, one_sub_bmBeta_div_bmAlpha hδL hδU⟩

/-- Evaluating `expectedStreamsFromRates` at `(bmAlpha δL δU, bmBeta δL δU)` yields
`((δU - δL) / (1 - δL)) / (1 + π * (δU - 1))`. -/
theorem expectedStreamsFromRates_bm {π δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hδL : δL < 1) (hδU : 1 ≤ δU) :
    expectedStreamsFromRates π (bmAlpha δL δU) (bmBeta δL δU) =
      ((δU - δL) / (1 - δL)) / (1 + π * (δU - 1)) := by
  rw [expectedStreamsFromRates_def, one_sub_bmBeta (by linarith), bmAlpha_def]
  have hsub : δU - δL ≠ 0 := by linarith
  have hdl1 : 1 - δL ≠ 0 := by linarith
  have hq : 1 + π * (δU - 1) ≠ 0 := (one_add_pi_mul_pos hπ (by linarith)).ne'
  have hden :
      (1 - π) * ((1 - δL) / (δU - δL)) + π * (δU * ((1 - δL) / (δU - δL))) =
        ((1 - δL) / (δU - δL)) * (1 + π * (δU - 1)) := by ring
  rw [hden]; field_simp

/-- Substituting `(bmAlpha δL δU, bmBeta δL δU)` and `(log δL, log δU)` into the stage stopping
time and expected stream count formulas yields `costApprox π D₀ D₁ bl δL δU` when switching cost
is weighted by `expectedStreamsFromRates`. -/
theorem costApprox_eq_bmApprox {π D₀ D₁ bl δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 ≤ δU) :
    expectedStreamsFromRates π (bmAlpha δL δU) (bmBeta δL δU) *
        bmStageStoppingTimeApprox π D₀ D₁ (bmAlpha δL δU) (bmBeta δL δU)
          (Real.log δL) (Real.log δU) +
      expectedStreamsFromRates π (bmAlpha δL δU) (bmBeta δL δU) * bl =
      costApprox π D₀ D₁ bl δL δU := by
  have hne : δL ≠ δU := by linarith [hδL.2]
  rw [expectedStreamsFromRates_bm hπ hδL.2 hδU, bmStageStoppingTimeApprox_def,
    one_sub_bmAlpha hne, one_sub_bmBeta hne, bmAlpha_def, bmBeta_def, costApprox_def,
    costTerm1_def, costTerm2_def, costTerm3_def]
  have hsub : δU - δL ≠ 0 := by linarith [hδL.2]
  have hdl1 : 1 - δL ≠ 0 := by linarith [hδL.2]
  have hq : 1 + π * (δU - 1) ≠ 0 := (one_add_pi_mul_pos hπ (by linarith)).ne'
  field_simp

/-- Exact constant-shift relation between the expected observation-plus-switching cost using
`expectedStreamsFromRates - 1` switches and `costApprox π D₀ D₁ bl δL δU - bl`. -/
theorem costApprox_sub_bl_eq_bmApprox {π D₀ D₁ bl δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 ≤ δU) :
    expectedStreamsFromRates π (bmAlpha δL δU) (bmBeta δL δU) *
        bmStageStoppingTimeApprox π D₀ D₁ (bmAlpha δL δU) (bmBeta δL δU)
          (Real.log δL) (Real.log δU) +
      (expectedStreamsFromRates π (bmAlpha δL δU) (bmBeta δL δU) - 1) * bl =
      costApprox π D₀ D₁ bl δL δU - bl := by
  linarith [costApprox_eq_bmApprox (D₀ := D₀) (D₁ := D₁) (bl := bl) hπ hδL hδU]

/-- Upper bound `falseAlarmFromRates π α β ≤ (1 - π) / (1 + π * (δU - 1))` whenever
`δU ≤ (1 - β) / α` and `0 < α`. -/
theorem falseAlarmFromRates_le_of_le_div {π α β δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hα : 0 < α) (hδU : 0 ≤ δU) (hdiv : δU ≤ (1 - β) / α) :
    falseAlarmFromRates π α β ≤ (1 - π) / (1 + π * (δU - 1)) := by
  rw [falseAlarmFromRates_def]
  have h1β : δU * α ≤ 1 - β := (le_div_iff₀ hα).mp hdiv
  have hq : 0 < 1 + π * (δU - 1) := one_add_pi_mul_pos hπ hδU
  have hden_ge : α * (1 + π * (δU - 1)) ≤ (1 - π) * α + π * (1 - β) := by nlinarith [hπ.1]
  have hden_pos : 0 < (1 - π) * α + π * (1 - β) := lt_of_lt_of_le (mul_pos hα hq) hden_ge
  rw [div_le_div_iff₀ hden_pos hq]
  nlinarith [hπ.2]

/-- Evaluating `falseAlarmFromRates` at `(bmAlpha δL δU, bmBeta δL δU)` gives
`(1 - π) / (1 + π * (δU - 1))`. -/
theorem falseAlarmFromRates_bm {π δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hδL : δL < 1) (hδU : 1 ≤ δU) :
    falseAlarmFromRates π (bmAlpha δL δU) (bmBeta δL δU) =
      (1 - π) / (1 + π * (δU - 1)) := by
  rw [falseAlarmFromRates_def, one_sub_bmBeta (by linarith), bmAlpha_def]
  have hsub : δU - δL ≠ 0 := by linarith
  have hdl1 : 1 - δL ≠ 0 := by linarith
  have hq : 1 + π * (δU - 1) ≠ 0 := (one_add_pi_mul_pos hπ (by linarith)).ne'
  have hden :
      (1 - π) * ((1 - δL) / (δU - δL)) + π * (δU * ((1 - δL) / (δU - δL))) =
        ((1 - δL) / (δU - δL)) * (1 + π * (δU - 1)) := by ring
  rw [hden]; field_simp

/-- For `π, ε ∈ (0, 1)` and `0 ≤ δU`, the approximate false-alarm bound
`(1 - π) / (1 + π * (δU - 1)) ≤ ε` holds if and only if `deltaUStar π ε ≤ δU`. -/
theorem bmFalseAlarm_le_iff_deltaUStar_le {π ε δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hδU : 0 ≤ δU) :
    (1 - π) / (1 + π * (δU - 1)) ≤ ε ↔ deltaUStar π ε ≤ δU := by
  rw [deltaUStar_def, div_le_iff₀ (one_add_pi_mul_pos hπ hδU), div_mul_div_comm,
    div_le_iff₀ (mul_pos hπ.1 hε.1)]
  constructor <;> intro h <;> nlinarith

/-! ### Monotonicity in `δU` and optimality of `deltaUStar` (Proposition 1) -/

private lemma neg_log_div_one_sub_gt_one {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    1 < -Real.log x / (1 - x) :=
  (one_lt_div (sub_pos.mpr hx.2)).mpr (by linarith [Real.log_lt_sub_one_of_pos hx.1 hx.2.ne])

private lemma neg_mul_log_div_one_sub_lt_one {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    -x * Real.log x / (1 - x) < 1 := by
  have hlt : Real.log x⁻¹ < x⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr hx.1) (inv_ne_one.mpr hx.2.ne)
  rw [Real.log_inv] at hlt
  have h1 := mul_lt_mul_of_pos_left hlt hx.1
  have hne : x ≠ 0 := hx.1.ne'
  have hrew : x * (x⁻¹ - 1) = 1 - x := by field_simp
  exact (div_lt_one (sub_pos.mpr hx.2)).mpr (by linarith)

private lemma hasDerivAt_costApprox_deltaU {π D₀ D₁ bl δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hδL : δL ∈ Set.Ioo 0 1) (hδU : 0 < δU) :
    let q := 1 + π * (δU - 1)
    let A := -Real.log δL / (1 - δL)
    let B := -δL * Real.log δL / (1 - δL)
    HasDerivAt (fun u ↦ costApprox π D₀ D₁ bl δL u)
      (((1 - π) / D₀) * (((A - 1) + (1 - π) * (1 - 1 / δU) + π * Real.log δU) / q ^ 2) +
        (π / D₁) * (((1 - B) + (1 - π) * Real.log δU + π * (δU - 1)) / q ^ 2) +
        (bl * (1 - π + π * δL)) / ((1 - δL) * q ^ 2)) δU := by
  intro q A B
  have hq : q ≠ 0 := (one_add_pi_mul_pos hπ hδU.le).ne'
  have hdl1 : 1 - δL ≠ 0 := (sub_pos.mpr hδL.2).ne'
  have hdu0 : δU ≠ 0 := hδU.ne'
  have hdq : HasDerivAt (fun u ↦ 1 + π * (u - 1)) π δU :=
    ((((hasDerivAt_id' δU).sub_const 1).const_mul π).const_add 1).congr_deriv (by ring)
  have hd_log : HasDerivAt Real.log (1 / δU) δU := by
    simpa [one_div] using Real.hasDerivAt_log hdu0
  have hd_ulog : HasDerivAt (fun u ↦ u * Real.log u) (Real.log δU + 1) δU :=
    ((hasDerivAt_id' δU).fun_mul hd_log).congr_deriv (by field_simp)
  have hd1 :
      HasDerivAt (fun u ↦ costTerm1 π D₀ δL u)
        (((1 - π) / D₀) * (((A - 1) + (1 - π) * (1 - 1 / δU) + π * Real.log δU) / q ^ 2)) δU := by
    have hlin : HasDerivAt (fun u ↦ ((u - 1) / (1 - δL)) * Real.log δL) (-A) δU :=
      ((((hasDerivAt_id' δU).sub_const 1).div_const (1 - δL)).mul_const
        (Real.log δL)).congr_deriv (by dsimp [A]; ring)
    have h := ((hd_log.fun_add hlin).fun_div hdq hq).const_mul ((1 - π) / (-D₀))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by rw [costTerm1_def])
      |>.congr_deriv ?_
    dsimp [q, A]; rw [div_neg]; field_simp; ring
  have hd2 :
      HasDerivAt (fun u ↦ costTerm2 π D₁ δL u)
        ((π / D₁) * (((1 - B) + (1 - π) * Real.log δU + π * (δU - 1)) / q ^ 2)) δU := by
    have hlin : HasDerivAt (fun u ↦ δL * ((u - 1) / (1 - δL)) * Real.log δL) (-B) δU := by
      have hsub : HasDerivAt (fun u ↦ (u - 1) / (1 - δL)) (1 / (1 - δL)) δU := by
        simpa using ((hasDerivAt_id' δU).sub_const 1).div_const (1 - δL)
      exact ((hsub.const_mul δL).mul_const (Real.log δL)).congr_deriv (by dsimp [B]; ring)
    have hd2_num : HasDerivAt
        (fun u ↦ u * Real.log u + δL * ((u - 1) / (1 - δL)) * Real.log δL)
        (Real.log δU + 1 - B) δU :=
      (hd_ulog.fun_add hlin).congr_deriv (by ring)
    refine (hd2_num.fun_div hdq hq).const_mul (π / D₁) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by rw [costTerm2_def]) |>.congr_deriv ?_
    dsimp [q, B]; field_simp; ring
  have hd3 :
      HasDerivAt (fun u ↦ costTerm3 π bl δL u)
        ((bl * (1 - π + π * δL)) / ((1 - δL) * q ^ 2)) δU := by
    have hd3_num : HasDerivAt (fun u ↦ bl * ((u - δL) / (1 - δL))) (bl / (1 - δL)) δU :=
      ((((hasDerivAt_id' δU).sub_const δL).div_const (1 - δL)).const_mul bl).congr_deriv (by ring)
    refine (hd3_num.fun_div hdq hq).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by rw [costTerm3_def]) |>.congr_deriv ?_
    dsimp [q]; field_simp; ring
  exact ((hd1.fun_add hd2).fun_add hd3).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by dsimp; rw [costApprox_def])

/-- For fixed `δL ∈ (0, 1)`, `π ∈ (0, 1)`, `0 < D₀`, `0 < D₁`, and `0 ≤ bl`, the approximate cost
`δU ↦ costApprox π D₀ D₁ bl δL δU` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_costApprox_deltaU {π D₀ D₁ bl δL : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδL : δL ∈ Set.Ioo 0 1) :
    StrictMonoOn (fun δU ↦ costApprox π D₀ D₁ bl δL δU) (Set.Ici 1) := by
  let A : ℝ := -Real.log δL / (1 - δL)
  let B : ℝ := -δL * Real.log δL / (1 - δL)
  let f' : ℝ → ℝ := fun u ↦
    ((1 - π) / D₀) *
        (((A - 1) + (1 - π) * (1 - 1 / u) + π * Real.log u) / (1 + π * (u - 1)) ^ 2) +
      (π / D₁) * (((1 - B) + (1 - π) * Real.log u + π * (u - 1)) / (1 + π * (u - 1)) ^ 2) +
      (bl * (1 - π + π * δL)) / ((1 - δL) * (1 + π * (u - 1)) ^ 2)
  have hderiv : ∀ u : ℝ, 1 ≤ u → HasDerivAt (fun x ↦ costApprox π D₀ D₁ bl δL x) (f' u) u :=
    fun u hu ↦ hasDerivAt_costApprox_deltaU hπ hδL (lt_of_lt_of_le zero_lt_one hu)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 1)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).hasDerivWithinAt) (fun u hu ↦ ?_)
  have hu1 : 1 ≤ u := interior_subset hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hq2 : 0 < (1 + π * (u - 1)) ^ 2 := sq_pos_of_pos (one_add_pi_mul_pos hπ hu_pos.le)
  have hA : 0 < A - 1 := sub_pos.mpr (neg_log_div_one_sub_gt_one hδL)
  have hB : 0 < 1 - B := sub_pos.mpr (neg_mul_log_div_one_sub_lt_one hδL)
  have h1u : 0 ≤ 1 - 1 / u := sub_nonneg.mpr (div_le_one_of_le₀ hu1 hu_pos.le)
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu1
  have ht1 : 0 < ((1 - π) / D₀) *
      (((A - 1) + (1 - π) * (1 - 1 / u) + π * Real.log u) / (1 + π * (u - 1)) ^ 2) :=
    mul_pos (div_pos (sub_pos.mpr hπ.2) hD₀) (div_pos (by nlinarith [hπ.1, hπ.2]) hq2)
  have ht2 : 0 < (π / D₁) *
      (((1 - B) + (1 - π) * Real.log u + π * (u - 1)) / (1 + π * (u - 1)) ^ 2) :=
    mul_pos (div_pos hπ.1 hD₁) (div_pos (by nlinarith [hπ.1, hπ.2]) hq2)
  have ht3 : 0 ≤ (bl * (1 - π + π * δL)) / ((1 - δL) * (1 + π * (u - 1)) ^ 2) :=
    div_nonneg (mul_nonneg hbl (by nlinarith [hπ.1, hπ.2, hδL.1]))
      (mul_nonneg (sub_nonneg.mpr hδL.2.le) hq2.le)
  dsimp [f']; linarith

/-- Monotonicity of `δU ↦ costApprox π D₀ D₁ bl δL δU` on `[1, ∞)`. -/
theorem monotoneOn_costApprox_deltaU {π D₀ D₁ bl δL : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδL : δL ∈ Set.Ioo 0 1) :
    MonotoneOn (fun δU ↦ costApprox π D₀ D₁ bl δL δU) (Set.Ici 1) :=
  (strictMonoOn_costApprox_deltaU hπ hD₀ hD₁ hbl hδL).monotoneOn

/-- Positivity of `deltaUStar π ε` for `π, ε ∈ (0, 1)`. -/
theorem deltaUStar_pos {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    0 < deltaUStar π ε := by
  rw [deltaUStar_def]
  exact mul_pos (div_pos (sub_pos.mpr hπ.2) hπ.1) (div_pos (sub_pos.mpr hε.2) hε.1)

/-- When `ε < 1 - π` with `π, ε ∈ (0, 1)`, the optimal upper threshold satisfies
`1 < deltaUStar π ε`. -/
theorem one_lt_deltaUStar {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hεπ : ε < 1 - π) :
    1 < deltaUStar π ε := by
  rw [deltaUStar_def, div_mul_div_comm, one_lt_div (mul_pos hπ.1 hε.1)]
  nlinarith

/-- When `ε ≤ 1 - π` with `π, ε ∈ (0, 1)`, the optimal upper threshold satisfies
`1 ≤ deltaUStar π ε`. -/
theorem one_le_deltaUStar {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1)
    (hεπ : ε ≤ 1 - π) :
    1 ≤ deltaUStar π ε := by
  rw [deltaUStar_def, div_mul_div_comm, one_le_div (mul_pos hπ.1 hε.1)]
  nlinarith

/-- For `π, ε ∈ (0, 1)`, the log-scale upper threshold `gammaUStar π ε` is negative if and only if
`1 - π < ε`. -/
theorem gammaUStar_neg_iff {π ε : ℝ} (hπ : π ∈ Set.Ioo 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    gammaUStar π ε < 0 ↔ 1 - π < ε := by
  rw [gammaUStar_def, Real.log_neg_iff (deltaUStar_pos hπ hε), deltaUStar_def, div_mul_div_comm,
    div_lt_one (mul_pos hπ.1 hε.1)]
  constructor <;> intro h <;> nlinarith

/-- For any fixed `δL ∈ (0, 1)` and `ε ≤ 1 - π`, `deltaUStar π ε` minimizes
`costApprox π D₀ D₁ bl δL` over `[deltaUStar π ε, ∞)`. -/
theorem costApprox_deltaUStar_le {π D₀ D₁ bl δL ε δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδL : δL ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hεπ : ε ≤ 1 - π) (hδU : deltaUStar π ε ≤ δU) :
    costApprox π D₀ D₁ bl δL (deltaUStar π ε) ≤ costApprox π D₀ D₁ bl δL δU := by
  have h1 : (1 : ℝ) ≤ deltaUStar π ε := one_le_deltaUStar hπ hε hεπ
  exact monotoneOn_costApprox_deltaU hπ hD₀ hD₁ hbl hδL h1 (h1.trans hδU) hδU

/-- Strict optimality of `deltaUStar π ε` over `(deltaUStar π ε, ∞)` when `ε ≤ 1 - π`. -/
theorem costApprox_deltaUStar_lt {π D₀ D₁ bl δL ε δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hbl : 0 ≤ bl) (hδL : δL ∈ Set.Ioo 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hεπ : ε ≤ 1 - π) (hδU : deltaUStar π ε < δU) :
    costApprox π D₀ D₁ bl δL (deltaUStar π ε) < costApprox π D₀ D₁ bl δL δU := by
  have h1 : (1 : ℝ) ≤ deltaUStar π ε := one_le_deltaUStar hπ hε hεπ
  exact strictMonoOn_costApprox_deltaU hπ hD₀ hD₁ hbl hδL h1 (h1.trans hδU.le) hδU

/-! ### First and second partial derivatives in `δL` -/

/-- First partial derivative `∂C / ∂δL` of `costApprox` with respect to `δL`. -/
noncomputable def costApproxDeriv1 (π D₀ D₁ bl δU δL : ℝ) : ℝ :=
  ((δU - 1) / ((1 + π * (δU - 1)) * (1 - δL) ^ 2)) *
    (bl - deltaLStationaryLHS π D₀ D₁ δL)

theorem costApproxDeriv1_def (π D₀ D₁ bl δU δL : ℝ) :
    costApproxDeriv1 π D₀ D₁ bl δU δL =
      ((δU - 1) / ((1 + π * (δU - 1)) * (1 - δL) ^ 2)) *
        (bl - deltaLStationaryLHS π D₀ D₁ δL) := by rfl

/-- Second partial derivative `∂²(C₁ + C₂) / ∂δL²` of the observation-cost terms with respect to
`δL`. -/
noncomputable def costTerm12Deriv2 (π D₀ D₁ δU δL : ℝ) : ℝ :=
  ((δU - 1) / (1 + π * (δU - 1))) *
    (((1 - π) / D₀) * ((1 / δL ^ 2 - 4 / δL + 3 - 2 * Real.log δL) / (1 - δL) ^ 3) +
      (π / D₁) * ((1 / δL - δL + 2 * Real.log δL) / (1 - δL) ^ 3))

theorem costTerm12Deriv2_def (π D₀ D₁ δU δL : ℝ) :
    costTerm12Deriv2 π D₀ D₁ δU δL =
      ((δU - 1) / (1 + π * (δU - 1))) *
        (((1 - π) / D₀) * ((1 / δL ^ 2 - 4 / δL + 3 - 2 * Real.log δL) / (1 - δL) ^ 3) +
          (π / D₁) * ((1 / δL - δL + 2 * Real.log δL) / (1 - δL) ^ 3)) := by rfl

/-- Second partial derivative `∂²C₃ / ∂δL²` of the switching-cost term with respect to `δL`. -/
noncomputable def costTerm3Deriv2 (π bl δU δL : ℝ) : ℝ :=
  (2 * bl * (δU - 1)) / ((1 + π * (δU - 1)) * (1 - δL) ^ 3)

theorem costTerm3Deriv2_def (π bl δU δL : ℝ) :
    costTerm3Deriv2 π bl δU δL =
      (2 * bl * (δU - 1)) / ((1 + π * (δU - 1)) * (1 - δL) ^ 3) := by rfl

/-- Second partial derivative `∂²C / ∂δL² = ∂²(C₁ + C₂) / ∂δL² + ∂²C₃ / ∂δL²` of `costApprox` with
respect to `δL`. -/
noncomputable def costApproxDeriv2 (π D₀ D₁ bl δU δL : ℝ) : ℝ :=
  costTerm12Deriv2 π D₀ D₁ δU δL + costTerm3Deriv2 π bl δU δL

theorem costApproxDeriv2_def (π D₀ D₁ bl δU δL : ℝ) :
    costApproxDeriv2 π D₀ D₁ bl δU δL =
      costTerm12Deriv2 π D₀ D₁ δU δL + costTerm3Deriv2 π bl δU δL := by rfl

private lemma hasDerivAt_deltaLStationaryLHS {π D₀ D₁ x : ℝ} (hx : 0 < x) :
    HasDerivAt (deltaLStationaryLHS π D₀ D₁)
      (-((1 - π) / D₀) * ((1 - x) / x ^ 2) - (π / D₁) * ((1 - x) / x)) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hd_inv : HasDerivAt (fun t ↦ 1 / t) (-1 / x ^ 2) x := by
    simpa [one_div, neg_div] using hasDerivAt_inv hx0
  have hd_log : HasDerivAt Real.log (1 / x) x := by
    simpa [one_div] using Real.hasDerivAt_log hx0
  have hd1 : HasDerivAt (fun t ↦ 1 / t - 1 + Real.log t) (-(1 - x) / x ^ 2) x := by
    refine ((hd_inv.sub_const 1).fun_add hd_log).congr_deriv ?_
    field_simp; ring
  have hd2 : HasDerivAt (fun t ↦ t - 1 - Real.log t) (-(1 - x) / x) x := by
    refine (((hasDerivAt_id' x).sub_const 1).fun_sub hd_log).congr_deriv ?_
    field_simp; ring
  have h := (hd1.const_mul ((1 - π) / D₀)).fun_add (hd2.const_mul (π / D₁))
  exact (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by rw [deltaLStationaryLHS_def]))
    |>.congr_deriv (by ring)

/-- Continuity of `deltaLStationaryLHS π D₀ D₁` on `(0, 1]`. -/
theorem continuousOn_deltaLStationaryLHS (π D₀ D₁ : ℝ) :
    ContinuousOn (deltaLStationaryLHS π D₀ D₁) (Set.Ioc 0 1) :=
  fun _ hx ↦ (hasDerivAt_deltaLStationaryLHS hx.1).continuousAt.continuousWithinAt

/-- Strict decreasing monotonicity of `deltaLStationaryLHS π D₀ D₁` on `(0, 1]`. -/
theorem strictAntiOn_deltaLStationaryLHS {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    StrictAntiOn (deltaLStationaryLHS π D₀ D₁) (Set.Ioc 0 1) := by
  refine strictAntiOn_Ioc_of_hasDerivAt_neg
    (fun x hx ↦ hasDerivAt_deltaLStationaryLHS hx) (fun x hx ↦ ?_)
  have ht1 : 0 < ((1 - π) / D₀) * ((1 - x) / x ^ 2) :=
    mul_pos (div_pos (sub_pos.mpr hπ.2) hD₀) (div_pos (sub_pos.mpr hx.2) (sq_pos_of_pos hx.1))
  have ht2 : 0 < (π / D₁) * ((1 - x) / x) :=
    mul_pos (div_pos hπ.1 hD₁) (div_pos (sub_pos.mpr hx.2) hx.1)
  linarith

/-- Strict positivity of `deltaLStationaryLHS π D₀ D₁ δL` on `(0, 1)`. -/
theorem deltaLStationaryLHS_pos {π D₀ D₁ δL : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδL : δL ∈ Set.Ioo 0 1) :
    0 < deltaLStationaryLHS π D₀ D₁ δL := by
  have h := strictAntiOn_deltaLStationaryLHS hπ hD₀ hD₁
    ⟨hδL.1, hδL.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hδL.2
  rwa [deltaLStationaryLHS_one] at h

/-- Divergence `deltaLStationaryLHS π D₀ D₁ δL → +∞` as `δL → 0⁺`. -/
theorem tendsto_deltaLStationaryLHS_nhdsGT_zero {π D₀ D₁ : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) :
    Tendsto (deltaLStationaryLHS π D₀ D₁) (𝓝[>] 0) atTop := by
  have hc : 0 < (1 - π) / D₀ := div_pos (sub_pos.mpr hπ.2) hD₀
  have hinv : Tendsto (fun x : ℝ ↦ ((1 - π) / D₀) * (x⁻¹ / 2 - Real.log 2)) (𝓝[>] 0) atTop :=
    ((tendsto_inv_nhdsGT_zero.atTop_div_const two_pos).atTop_add tendsto_const_nhds).const_mul_atTop
      hc
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hinv
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  rw [deltaLStationaryLHS_def]
  have hlog2 : Real.log (1 / (2 * x)) ≤ 1 / (2 * x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos zero_lt_one (mul_pos two_pos hx.1))
  rw [one_div, mul_inv, Real.log_mul (inv_ne_zero two_ne_zero) (inv_ne_zero hx.1.ne'),
    Real.log_inv, Real.log_inv] at hlog2
  have hφ1 : x⁻¹ / 2 - Real.log 2 ≤ 1 / x - 1 + Real.log x := by rw [one_div]; linarith
  have hφ2 : 0 ≤ x - 1 - Real.log x := by linarith [Real.log_le_sub_one_of_pos hx.1]
  have ht2 : 0 ≤ (π / D₁) * (x - 1 - Real.log x) := mul_nonneg (div_nonneg hπ.1.le hD₁.le) hφ2
  nlinarith

/-- First derivative of `δL ↦ costApprox π D₀ D₁ bl δL δU` on `(0, 1)`. -/
theorem hasDerivAt_costApprox_deltaL {π D₀ D₁ bl δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 ≤ δU) :
    HasDerivAt (fun x ↦ costApprox π D₀ D₁ bl x δU)
      (costApproxDeriv1 π D₀ D₁ bl δU δL) δL := by
  have hdl0 : δL ≠ 0 := hδL.1.ne'
  have hdl1 : 1 - δL ≠ 0 := (sub_pos.mpr hδL.2).ne'
  have hq : 1 + π * (δU - 1) ≠ 0 := (one_add_pi_mul_pos hπ (by linarith)).ne'
  have hd_sub : HasDerivAt (fun x ↦ 1 - x) (-1) δL := (hasDerivAt_id' δL).const_sub 1
  have hd_log : HasDerivAt Real.log (1 / δL) δL := by
    simpa [one_div] using Real.hasDerivAt_log hdl0
  have hd_g1 : HasDerivAt (fun x ↦ Real.log x / (1 - x))
      ((1 / δL - 1 + Real.log δL) / (1 - δL) ^ 2) δL :=
    (hd_log.fun_div hd_sub hdl1).congr_deriv (by field_simp; ring)
  have hd_xlog : HasDerivAt (fun x ↦ x * Real.log x) (Real.log δL + 1) δL :=
    ((hasDerivAt_id' δL).fun_mul hd_log).congr_deriv (by field_simp)
  have hd_g2 : HasDerivAt (fun x ↦ (x * Real.log x) / (1 - x))
      (-(δL - 1 - Real.log δL) / (1 - δL) ^ 2) δL :=
    (hd_xlog.fun_div hd_sub hdl1).congr_deriv (by field_simp; ring)
  have hd1 : HasDerivAt (fun x ↦ costTerm1 π D₀ x δU)
      (-((δU - 1) / ((1 + π * (δU - 1)) * (1 - δL) ^ 2)) *
        (((1 - π) / D₀) * (1 / δL - 1 + Real.log δL))) δL := by
    have h := (((hd_g1.const_mul (δU - 1)).const_add (Real.log δU)).div_const
      (1 + π * (δU - 1))).const_mul ((1 - π) / (-D₀))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by rw [costTerm1_def]; ring)
      |>.congr_deriv ?_
    rw [div_neg]; field_simp
  have hd2 : HasDerivAt (fun x ↦ costTerm2 π D₁ x δU)
      (-((δU - 1) / ((1 + π * (δU - 1)) * (1 - δL) ^ 2)) *
        ((π / D₁) * (δL - 1 - Real.log δL))) δL := by
    have h := (((hd_g2.const_mul (δU - 1)).const_add (δU * Real.log δU)).div_const
      (1 + π * (δU - 1))).const_mul (π / D₁)
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by rw [costTerm2_def]; ring)
      |>.congr_deriv ?_
    field_simp
  have hd3 : HasDerivAt (fun x ↦ costTerm3 π bl x δU)
      (((δU - 1) / ((1 + π * (δU - 1)) * (1 - δL) ^ 2)) * bl) δL := by
    have h := ((((hasDerivAt_id' δL).const_sub δU).fun_div hd_sub hdl1).const_mul bl).div_const
      (1 + π * (δU - 1))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by rw [costTerm3_def])
      |>.congr_deriv (by field_simp; ring)
  refine ((hd1.fun_add hd2).fun_add hd3).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ by rw [costApprox_def]) |>.congr_deriv ?_
  rw [costApproxDeriv1_def, deltaLStationaryLHS_def]; ring

/-- Right-hand endpoint limit `∂C / ∂δL → -∞` as `δL → 0⁺` for any `bl : ℝ` and `1 < δU`. -/
theorem tendsto_costApproxDeriv1_nhdsGT_zero {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδU : 1 < δU) :
    Tendsto (costApproxDeriv1 π D₀ D₁ bl δU) (𝓝[>] 0) atBot := by
  have hκ : 0 < (δU - 1) / (1 + π * (δU - 1)) :=
    div_pos (sub_pos.mpr hδU) (one_add_pi_mul_pos hπ (by linarith))
  have hpre : Tendsto (fun x : ℝ ↦ (δU - 1) / ((1 + π * (δU - 1)) * (1 - x) ^ 2))
      (𝓝[>] 0) (𝓝 ((δU - 1) / (1 + π * (δU - 1)))) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (δU - 1) / ((1 + π * (δU - 1)) * (1 - x) ^ 2)) 0 :=
      ContinuousAt.div continuousAt_const
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 2))
        (by simpa using (one_add_pi_mul_pos hπ (by linarith)).ne')
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hbot : Tendsto (fun x ↦ bl - deltaLStationaryLHS π D₀ D₁ x) (𝓝[>] 0) atBot :=
    tendsto_const_nhds.add_atBot
      (tendsto_neg_atTop_atBot.comp (tendsto_deltaLStationaryLHS_nhdsGT_zero hπ hD₀ hD₁))
  exact (Tendsto.pos_mul_atBot hκ hpre hbot).congr'
    (Eventually.of_forall fun x ↦ (costApproxDeriv1_def π D₀ D₁ bl δU x).symm)

/-- Left-hand endpoint limit `∂C / ∂δL → +∞` as `δL → 1⁻` whenever `0 < bl` and `1 < δU`. -/
theorem tendsto_costApproxDeriv1_nhdsLT_one {π D₀ D₁ bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 < bl) (hδU : 1 < δU) :
    Tendsto (costApproxDeriv1 π D₀ D₁ bl δU) (𝓝[<] 1) atTop := by
  have hκ : 0 < (δU - 1) / (1 + π * (δU - 1)) :=
    div_pos (sub_pos.mpr hδU) (one_add_pi_mul_pos hπ (by linarith))
  have hq : 1 + π * (δU - 1) ≠ 0 := (one_add_pi_mul_pos hπ (by linarith)).ne'
  have hsub_pos : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := continuousAt_const.sub continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr hx
  have hsq_inv : Tendsto (fun x : ℝ ↦ ((1 - x) ^ 2)⁻¹) (𝓝[<] 1) atTop :=
    (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero).comp
      hsub_pos).congr fun x ↦ by simp [inv_pow]
  have hfac : Tendsto (fun x : ℝ ↦ (δU - 1) / ((1 + π * (δU - 1)) * (1 - x) ^ 2))
      (𝓝[<] 1) atTop :=
    (hsq_inv.const_mul_atTop hκ).congr fun x ↦ by field_simp
  have hphi : Tendsto (fun x ↦ bl - deltaLStationaryLHS π D₀ D₁ x) (𝓝[<] 1) (𝓝 bl) := by
    have hcont := (hasDerivAt_deltaLStationaryLHS (π := π) (D₀ := D₀) (D₁ := D₁)
      zero_lt_one).continuousAt
    have h1 : Tendsto (deltaLStationaryLHS π D₀ D₁) (𝓝[<] 1) (𝓝 0) := by
      simpa [deltaLStationaryLHS_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.sub h1
  exact (Tendsto.atTop_mul_pos hbl hfac hphi).congr'
    (Eventually.of_forall fun x ↦ (costApproxDeriv1_def π D₀ D₁ bl δU x).symm)

/-- Second derivative of `δL ↦ costApprox π D₀ D₁ bl δL δU` on `(0, 1)`. -/
theorem hasDerivAt_costApproxDeriv1 {π D₀ D₁ bl δL δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hδL : δL ∈ Set.Ioo 0 1) (hδU : 1 ≤ δU) :
    HasDerivAt (costApproxDeriv1 π D₀ D₁ bl δU) (costApproxDeriv2 π D₀ D₁ bl δU δL) δL := by
  have hdl0 : δL ≠ 0 := hδL.1.ne'
  have hdl1 : 1 - δL ≠ 0 := (sub_pos.mpr hδL.2).ne'
  have hq : 1 + π * (δU - 1) ≠ 0 := (one_add_pi_mul_pos hπ (by linarith)).ne'
  have hd_sub2 : HasDerivAt (fun x ↦ (1 - x) ^ 2) (-2 * (1 - δL)) δL :=
    ((((hasDerivAt_id' δL).const_sub 1).fun_pow 2)).congr_deriv (by ring)
  have hd_num : HasDerivAt (fun x ↦ bl - deltaLStationaryLHS π D₀ D₁ x)
      (((1 - π) / D₀) * ((1 - δL) / δL ^ 2) + (π / D₁) * ((1 - δL) / δL)) δL :=
    ((hasDerivAt_deltaLStationaryLHS hδL.1).const_sub bl).congr_deriv (by ring)
  have hquot := (hd_num.fun_div hd_sub2 (pow_ne_zero 2 hdl1)).const_mul
    ((δU - 1) / (1 + π * (δU - 1)))
  refine hquot.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · rw [costApproxDeriv1_def]; field_simp
  · rw [costApproxDeriv2_def, costTerm12Deriv2_def, costTerm3Deriv2_def, deltaLStationaryLHS_def]
    field_simp; ring

/-! ### Monotonicity and endpoint limits of the second-derivative components -/

private noncomputable def kernelPsi1 (x : ℝ) : ℝ :=
  (1 / x ^ 2 - 4 / x + 3 - 2 * Real.log x) / (1 - x) ^ 3

private noncomputable def kernelPsi2 (x : ℝ) : ℝ :=
  (1 / x - x + 2 * Real.log x) / (1 - x) ^ 3

private lemma hasDerivAt_kernelNum1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ 1 / t ^ 2 - 4 / t + 3 - 2 * Real.log t) (-2 * (1 - x) ^ 2 / x ^ 3) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hd_inv2 : HasDerivAt (fun t ↦ 1 / t ^ 2) (-2 / x ^ 3) x :=
    ((((hasDerivAt_id' x).fun_pow 2).inv (pow_ne_zero 2 hx0)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by dsimp; rw [one_div])).congr_deriv (by field_simp; ring)
  have hd_inv : HasDerivAt (fun t ↦ 4 / t) (-4 / x ^ 2) x :=
    ((hasDerivAt_inv hx0).const_mul 4).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by ring) |>.congr_deriv (by ring)
  have hd_log : HasDerivAt (fun t ↦ 2 * Real.log t) (2 / x) x :=
    ((Real.hasDerivAt_log hx0).const_mul 2).congr_deriv (by ring)
  refine (((hd_inv2.fun_sub hd_inv).add_const 3).fun_sub hd_log).congr_deriv ?_
  field_simp; ring

private lemma hasDerivAt_kernelNum2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t ↦ 1 / t - t + 2 * Real.log t) (-(1 - x) ^ 2 / x ^ 2) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hd_inv : HasDerivAt (fun t ↦ 1 / t) (-1 / x ^ 2) x := by
    simpa [one_div, neg_div] using hasDerivAt_inv hx0
  have hd_log : HasDerivAt (fun t ↦ 2 * Real.log t) (2 / x) x :=
    ((Real.hasDerivAt_log hx0).const_mul 2).congr_deriv (by ring)
  refine ((hd_inv.fun_sub (hasDerivAt_id' x)).fun_add hd_log).congr_deriv ?_
  field_simp; ring

private lemma strictAntiOn_kernelPsi1 : StrictAntiOn kernelPsi1 (Set.Ioo 0 1) := by
  let M₁ : ℝ → ℝ := fun x ↦ -2 / x ^ 3 + 9 / x ^ 2 - 18 / x + 11 - 6 * Real.log x
  have hdM₁ : ∀ x : ℝ, 0 < x → HasDerivAt M₁ (6 * (1 - x) ^ 3 / x ^ 4) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hd3 : HasDerivAt (fun t ↦ -2 / t ^ 3) (6 / x ^ 4) x :=
      ((((hasDerivAt_id' x).fun_pow 3).inv (pow_ne_zero 3 hx0)).const_mul
        (-2)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv
        (by field_simp; ring)
    have hd2 : HasDerivAt (fun t ↦ 9 / t ^ 2) (-18 / x ^ 3) x :=
      ((((hasDerivAt_id' x).fun_pow 2).inv (pow_ne_zero 2 hx0)).const_mul
        9).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv
        (by field_simp; ring)
    have hd1 : HasDerivAt (fun t ↦ 18 / t) (-18 / x ^ 2) x :=
      ((hasDerivAt_inv hx0).const_mul 18).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by ring) |>.congr_deriv (by ring)
    have hdlog : HasDerivAt (fun t ↦ 6 * Real.log t) (6 / x) x :=
      ((Real.hasDerivAt_log hx0).const_mul 6).congr_deriv (by ring)
    refine ((((hd3.fun_add hd2).fun_sub hd1).add_const 11).fun_sub hdlog).congr_deriv ?_
    field_simp; ring
  have hM₁_mono : StrictMonoOn M₁ (Set.Ioc 0 1) :=
    strictMonoOn_Ioc_of_hasDerivAt_pos hdM₁ fun x hx ↦
      div_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hx.2) 3)) (pow_pos hx.1 4)
  have hM₁_neg : ∀ x ∈ Set.Ioo 0 1, M₁ x < 0 := fun x hx ↦ by
    have hlt := hM₁_mono ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2
    have hM1 : M₁ 1 = 0 := by dsimp [M₁]; norm_num
    linarith
  have hdψ₁ : ∀ x ∈ Set.Ioo 0 1, HasDerivAt kernelPsi1 (M₁ x / (1 - x) ^ 4) x := fun x hx ↦ by
    have hdl1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hx0 : x ≠ 0 := hx.1.ne'
    have hd_den : HasDerivAt (fun t ↦ (1 - t) ^ 3) (-3 * (1 - x) ^ 2) x :=
      ((((hasDerivAt_id' x).const_sub 1).fun_pow 3)).congr_deriv (by ring)
    refine ((hasDerivAt_kernelNum1 hx.1).fun_div hd_den (pow_ne_zero 3 hdl1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    dsimp [M₁]; field_simp; ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x ↦ M₁ x / (1 - x) ^ 4)
    (convex_Ioo 0 1) (fun x hx ↦ (hdψ₁ x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioo] at hx; exact (hdψ₁ x hx).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioo] at hx
      exact div_neg_of_neg_of_pos (hM₁_neg x hx) (pow_pos (sub_pos.mpr hx.2) 4))

private lemma strictAntiOn_kernelPsi2 : StrictAntiOn kernelPsi2 (Set.Ioo 0 1) := by
  let M₂ : ℝ → ℝ := fun x ↦ -1 / x ^ 2 + 6 / x - 3 - 2 * x + 6 * Real.log x
  have hdM₂ : ∀ x : ℝ, 0 < x → HasDerivAt M₂ (2 * (1 - x) ^ 3 / x ^ 3) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hd2 : HasDerivAt (fun t ↦ -1 / t ^ 2) (2 / x ^ 3) x :=
      ((((hasDerivAt_id' x).fun_pow 2).inv (pow_ne_zero 2 hx0)).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp; ring) |>.congr_deriv (by field_simp; ring)
    have hd1 : HasDerivAt (fun t ↦ 6 / t) (-6 / x ^ 2) x :=
      ((hasDerivAt_inv hx0).const_mul 6).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by ring) |>.congr_deriv (by ring)
    have hdlin : HasDerivAt (fun t ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
    have hdlog : HasDerivAt (fun t ↦ 6 * Real.log t) (6 / x) x :=
      ((Real.hasDerivAt_log hx0).const_mul 6).congr_deriv (by ring)
    refine ((((hd2.fun_add hd1).sub_const 3).fun_sub hdlin).fun_add hdlog).congr_deriv ?_
    field_simp; ring
  have hM₂_mono : StrictMonoOn M₂ (Set.Ioc 0 1) :=
    strictMonoOn_Ioc_of_hasDerivAt_pos hdM₂ fun x hx ↦
      div_pos (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hx.2) 3)) (pow_pos hx.1 3)
  have hM₂_neg : ∀ x ∈ Set.Ioo 0 1, M₂ x < 0 := fun x hx ↦ by
    have hlt := hM₂_mono ⟨hx.1, hx.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hx.2
    have hM1 : M₂ 1 = 0 := by dsimp [M₂]; norm_num
    linarith
  have hdψ₂ : ∀ x ∈ Set.Ioo 0 1, HasDerivAt kernelPsi2 (M₂ x / (1 - x) ^ 4) x := fun x hx ↦ by
    have hdl1 : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
    have hx0 : x ≠ 0 := hx.1.ne'
    have hd_den : HasDerivAt (fun t ↦ (1 - t) ^ 3) (-3 * (1 - x) ^ 2) x :=
      ((((hasDerivAt_id' x).const_sub 1).fun_pow 3)).congr_deriv (by ring)
    refine ((hasDerivAt_kernelNum2 hx.1).fun_div hd_den (pow_ne_zero 3 hdl1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    dsimp [M₂]; field_simp; ring
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x ↦ M₂ x / (1 - x) ^ 4)
    (convex_Ioo 0 1) (fun x hx ↦ (hdψ₂ x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ioo] at hx; exact (hdψ₂ x hx).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioo] at hx
      exact div_neg_of_neg_of_pos (hM₂_neg x hx) (pow_pos (sub_pos.mpr hx.2) 4))

private lemma kernelPsi1_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    2 / 3 < kernelPsi1 x ∧ kernelPsi1 x < 2 / (3 * x ^ 3) := by
  let Rlow : ℝ → ℝ := fun t ↦ (1 / t ^ 2 - 4 / t + 3 - 2 * Real.log t) - (2 / 3) * (1 - t) ^ 3
  have hdRlow : ∀ t : ℝ, 0 < t →
      HasDerivAt Rlow (-2 * (1 - t) ^ 2 * (1 - t ^ 3) / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hdp : HasDerivAt (fun u ↦ (2 / 3) * (1 - u) ^ 3) (-2 * (1 - t) ^ 2) t :=
      ((((hasDerivAt_id' t).const_sub 1).fun_pow 3).const_mul (2 / 3)).congr_deriv (by ring)
    exact ((hasDerivAt_kernelNum1 ht).fun_sub hdp).congr_deriv (by field_simp; ring)
  have hlow_pos : 0 < Rlow x := pos_on_Ioo_of_strictAntiOn_Ioc hdRlow
    (fun t ht ↦ div_neg_of_neg_of_pos
      (by nlinarith [sq_pos_of_pos (sub_pos.mpr ht.2),
        sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by norm_num : 3 ≠ 0))])
      (pow_pos ht.1 3))
    (by dsimp [Rlow]; norm_num) hx
  let Rhigh : ℝ → ℝ := fun t ↦ (2 / 3) * (1 / t - 1) ^ 3 -
    (1 / t ^ 2 - 4 / t + 3 - 2 * Real.log t)
  have hdRhigh : ∀ t : ℝ, 0 < t → HasDerivAt Rhigh (-2 * (1 - t) ^ 3 / t ^ 4) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hd_inv : HasDerivAt (fun u ↦ 1 / u - 1) (-1 / t ^ 2) t := by
      simpa [one_div, neg_div] using (hasDerivAt_inv ht0).sub_const 1
    have hdp : HasDerivAt (fun u ↦ (2 / 3) * (1 / u - 1) ^ 3) (-2 * (1 - t) ^ 2 / t ^ 4) t := by
      refine ((hd_inv.fun_pow 3).const_mul (2 / 3)).congr_deriv ?_
      norm_num; field_simp
    exact (hdp.fun_sub (hasDerivAt_kernelNum1 ht)).congr_deriv (by field_simp; ring)
  have hhigh_pos : 0 < Rhigh x := pos_on_Ioo_of_strictAntiOn_Ioc hdRhigh
    (fun t ht ↦ div_neg_of_neg_of_pos (by nlinarith [pow_pos (sub_pos.mpr ht.2) 3])
      (pow_pos ht.1 4))
    (by dsimp [Rhigh]; norm_num) hx
  have hden : 0 < (1 - x) ^ 3 := pow_pos (sub_pos.mpr hx.2) 3
  constructor
  · rw [kernelPsi1, lt_div_iff₀ hden]; dsimp [Rlow] at hlow_pos; linarith
  · rw [kernelPsi1, div_lt_iff₀ hden]; dsimp [Rhigh] at hhigh_pos
    have hx0 : x ≠ 0 := hx.1.ne'
    have heq : (2 / (3 * x ^ 3)) * (1 - x) ^ 3 = (2 / 3) * (1 / x - 1) ^ 3 := by field_simp
    linarith

private lemma kernelPsi2_bounds {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    1 / 3 < kernelPsi2 x ∧ kernelPsi2 x < 1 / (3 * x ^ 2) := by
  let Rlow : ℝ → ℝ := fun t ↦ (1 / t - t + 2 * Real.log t) - (1 / 3) * (1 - t) ^ 3
  have hdRlow : ∀ t : ℝ, 0 < t →
      HasDerivAt Rlow (-(1 - t) ^ 2 * (1 - t ^ 2) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hdp : HasDerivAt (fun u ↦ (1 / 3) * (1 - u) ^ 3) (-(1 - t) ^ 2) t :=
      ((((hasDerivAt_id' t).const_sub 1).fun_pow 3).const_mul (1 / 3)).congr_deriv (by ring)
    exact ((hasDerivAt_kernelNum2 ht).fun_sub hdp).congr_deriv (by field_simp; ring)
  have hlow_pos : 0 < Rlow x := pos_on_Ioo_of_strictAntiOn_Ioc hdRlow
    (fun t ht ↦ div_neg_of_neg_of_pos
      (by nlinarith [sq_pos_of_pos (sub_pos.mpr ht.2),
        sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by norm_num : 2 ≠ 0))])
      (sq_pos_of_pos ht.1))
    (by dsimp [Rlow]; norm_num) hx
  let Rhigh : ℝ → ℝ := fun t ↦ (1 - t) ^ 3 / (3 * t ^ 2) - (1 / t - t + 2 * Real.log t)
  have hdRhigh : ∀ t : ℝ, 0 < t → HasDerivAt Rhigh (-2 * (1 - t) ^ 3 / (3 * t ^ 3)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hdp_num : HasDerivAt (fun u ↦ (1 - u) ^ 3) (-3 * (1 - t) ^ 2) t :=
      (((hasDerivAt_id' t).const_sub 1).fun_pow 3).congr_deriv (by ring)
    have hdp_den : HasDerivAt (fun u ↦ 3 * u ^ 2) (6 * t) t :=
      (((hasDerivAt_id' t).fun_pow 2).const_mul 3).congr_deriv (by ring)
    have hdp := hdp_num.fun_div hdp_den (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))
    exact (hdp.fun_sub (hasDerivAt_kernelNum2 ht)).congr_deriv (by field_simp; ring)
  have hhigh_pos : 0 < Rhigh x := pos_on_Ioo_of_strictAntiOn_Ioc hdRhigh
    (fun t ht ↦ div_neg_of_neg_of_pos (by nlinarith [pow_pos (sub_pos.mpr ht.2) 3])
      (mul_pos (by norm_num) (pow_pos ht.1 3)))
    (by dsimp [Rhigh]; norm_num) hx
  have hden : 0 < (1 - x) ^ 3 := pow_pos (sub_pos.mpr hx.2) 3
  constructor
  · rw [kernelPsi2, lt_div_iff₀ hden]; dsimp [Rlow] at hlow_pos; linarith
  · rw [kernelPsi2, div_lt_iff₀ hden]; dsimp [Rhigh] at hhigh_pos
    have heq : (1 / (3 * x ^ 2)) * (1 - x) ^ 3 = (1 - x) ^ 3 / (3 * x ^ 2) := by ring
    linarith

/-- Strict decreasing monotonicity of `∂²(C₁ + C₂) / ∂δL²` on `(0, 1)`. -/
theorem strictAntiOn_costTerm12Deriv2 {π D₀ D₁ δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδU : 1 < δU) :
    StrictAntiOn (costTerm12Deriv2 π D₀ D₁ δU) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [costTerm12Deriv2_def, costTerm12Deriv2_def]
  have hκ : 0 < (δU - 1) / (1 + π * (δU - 1)) :=
    div_pos (sub_pos.mpr hδU) (one_add_pi_mul_pos hπ (by linarith))
  have h1 : kernelPsi1 y < kernelPsi1 x := strictAntiOn_kernelPsi1 hx hy hxy
  have h2 : kernelPsi2 y < kernelPsi2 x := strictAntiOn_kernelPsi2 hx hy hxy
  dsimp [kernelPsi1, kernelPsi2] at h1 h2
  exact mul_lt_mul_of_pos_left (add_lt_add
    (mul_lt_mul_of_pos_left h1 (div_pos (sub_pos.mpr hπ.2) hD₀))
    (mul_lt_mul_of_pos_left h2 (div_pos hπ.1 hD₁))) hκ

/-- Divergence `∂²(C₁ + C₂) / ∂δL² → +∞` as `δL → 0⁺`. -/
theorem tendsto_costTerm12Deriv2_nhdsGT_zero {π D₀ D₁ δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδU : 1 < δU) :
    Tendsto (costTerm12Deriv2 π D₀ D₁ δU) (𝓝[>] 0) atTop := by
  have hκ : 0 < (δU - 1) / (1 + π * (δU - 1)) :=
    div_pos (sub_pos.mpr hδU) (one_add_pi_mul_pos hπ (by linarith))
  have hc0 : 0 < (1 - π) / D₀ := div_pos (sub_pos.mpr hπ.2) hD₀
  have hc1 : 0 ≤ π / D₁ := div_nonneg hπ.1.le hD₁.le
  have hinv : Tendsto (fun x : ℝ ↦ ((δU - 1) / (1 + π * (δU - 1))) *
      (((1 - π) / D₀) * (x⁻¹ - 3))) (𝓝[>] 0) atTop :=
    ((tendsto_inv_nhdsGT_zero.atTop_add tendsto_const_nhds).const_mul_atTop hc0).const_mul_atTop hκ
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hinv
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
  rw [costTerm12Deriv2_def]
  have hx01 : x ∈ Set.Ioo 0 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hlog : Real.log x < 0 := Real.log_neg hx01.1 hx01.2
  have hinv_gt : 4 < x⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hx.1]; simpa [one_div] using hx.2
  have hnum1 : x⁻¹ - 3 ≤ 1 / x ^ 2 - 4 / x + 3 - 2 * Real.log x := by
    have hsq : x⁻¹ - 3 ≤ x⁻¹ ^ 2 - 4 * x⁻¹ + 3 := by nlinarith
    have heq : 1 / x ^ 2 - 4 / x + 3 = x⁻¹ ^ 2 - 4 * x⁻¹ + 3 := by
      simp [div_eq_mul_inv, inv_pow]
    linarith
  have hden_lt : (1 - x) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [hx01.2]) (by linarith [hx01.1])
  have hden_pos : 0 < (1 - x) ^ 3 := pow_pos (sub_pos.mpr hx01.2) 3
  have hψ1 : x⁻¹ - 3 ≤ (1 / x ^ 2 - 4 / x + 3 - 2 * Real.log x) / (1 - x) ^ 3 :=
    (le_div_self (by linarith) hden_pos hden_lt).trans
      (div_le_div_of_nonneg_right hnum1 hden_pos.le)
  have hψ2 : 0 ≤ (1 / x - x + 2 * Real.log x) / (1 - x) ^ 3 := by
    have hb := (kernelPsi2_bounds hx01).1
    dsimp [kernelPsi2] at hb; linarith
  exact mul_le_mul_of_nonneg_left
    (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hψ1 hc0.le) (mul_nonneg hc1 hψ2)) hκ.le

/-- Left-hand endpoint limit
`lim_{δL → 1⁻} ∂²(C₁ + C₂) / ∂δL² = ((δU - 1) / (1 + π (δU - 1))) ((2/3)(1 - π)/D₀ + (1/3) π/D₁)`.
-/
theorem tendsto_costTerm12Deriv2_nhdsLT_one (π D₀ D₁ δU : ℝ) :
    Tendsto (costTerm12Deriv2 π D₀ D₁ δU) (𝓝[<] 1)
      (𝓝 (((δU - 1) / (1 + π * (δU - 1))) *
        ((2 / 3) * ((1 - π) / D₀) + (1 / 3) * (π / D₁)))) := by
  have hψ1 : Tendsto kernelPsi1 (𝓝[<] 1) (𝓝 (2 / 3)) := by
    have hup : Tendsto (fun x : ℝ ↦ 2 / (3 * x ^ 3)) (𝓝[<] 1) (𝓝 (2 / 3)) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 2 / (3 * x ^ 3)) 1 :=
        continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 3)) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using (kernelPsi1_bounds hx).1.le
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using (kernelPsi1_bounds hx).2.le
  have hψ2 : Tendsto kernelPsi2 (𝓝[<] 1) (𝓝 (1 / 3)) := by
    have hup : Tendsto (fun x : ℝ ↦ 1 / (3 * x ^ 2)) (𝓝[<] 1) (𝓝 (1 / 3)) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 1 / (3 * x ^ 2)) 1 :=
        continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2)) (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using (kernelPsi2_bounds hx).1.le
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using (kernelPsi2_bounds hx).2.le
  have hlin : Tendsto (fun x : ℝ ↦ ((δU - 1) / (1 + π * (δU - 1))) *
      (((1 - π) / D₀) * kernelPsi1 x + (π / D₁) * kernelPsi2 x)) (𝓝[<] 1)
      (𝓝 (((δU - 1) / (1 + π * (δU - 1))) *
        (((1 - π) / D₀) * (2 / 3) + (π / D₁) * (1 / 3)))) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.mul hψ1).add (tendsto_const_nhds.mul hψ2))
  have hlim_eq :
      ((δU - 1) / (1 + π * (δU - 1))) * (((1 - π) / D₀) * (2 / 3) + (π / D₁) * (1 / 3)) =
        ((δU - 1) / (1 + π * (δU - 1))) * ((2 / 3) * ((1 - π) / D₀) + (1 / 3) * (π / D₁)) := by
    ring
  rw [hlim_eq] at hlin
  exact hlin.congr fun x ↦ by rw [costTerm12Deriv2_def]; rfl

/-- Strict lower bound
`((δU - 1) / (1 + π (δU - 1))) ((2/3)(1 - π)/D₀ + (1/3) π/D₁) < ∂²(C₁ + C₂)/∂δL²` for `δL ∈ (0, 1)`.
-/
theorem costTerm12Deriv2_gt_limit {π D₀ D₁ δU δL : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hδU : 1 < δU) (hδL : δL ∈ Set.Ioo 0 1) :
    ((δU - 1) / (1 + π * (δU - 1))) * ((2 / 3) * ((1 - π) / D₀) + (1 / 3) * (π / D₁)) <
      costTerm12Deriv2 π D₀ D₁ δU δL := by
  have hκ : 0 < (δU - 1) / (1 + π * (δU - 1)) :=
    div_pos (sub_pos.mpr hδU) (one_add_pi_mul_pos hπ (by linarith))
  have hc0 : 0 < (1 - π) / D₀ := div_pos (sub_pos.mpr hπ.2) hD₀
  have hc1 : 0 < π / D₁ := div_pos hπ.1 hD₁
  have h1 := (kernelPsi1_bounds hδL).1
  have h2 := (kernelPsi2_bounds hδL).1
  dsimp [kernelPsi1, kernelPsi2] at h1 h2
  rw [costTerm12Deriv2_def]
  exact mul_lt_mul_of_pos_left (add_lt_add (by nlinarith) (by nlinarith)) hκ

/-- Monotonicity of `∂²C₃ / ∂δL²` on `(0, 1)` for `0 ≤ bl` and `1 < δU`. -/
theorem monotoneOn_costTerm3Deriv2 {π bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 ≤ bl) (hδU : 1 < δU) :
    MonotoneOn (costTerm3Deriv2 π bl δU) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [costTerm3Deriv2_def, costTerm3Deriv2_def]
  have hq : 0 < 1 + π * (δU - 1) := one_add_pi_mul_pos hπ (by linarith)
  have hpow : (1 - y) ^ 3 ≤ (1 - x) ^ 3 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hy.2.le) (by linarith) 3
  exact div_le_div_of_nonneg_left (by nlinarith)
    (mul_pos hq (pow_pos (sub_pos.mpr hy.2) 3)) (mul_le_mul_of_nonneg_left hpow hq.le)

/-- Strict monotonicity of `∂²C₃ / ∂δL²` on `(0, 1)` when `0 < bl` and `1 < δU`. -/
theorem strictMonoOn_costTerm3Deriv2 {π bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 < bl) (hδU : 1 < δU) :
    StrictMonoOn (costTerm3Deriv2 π bl δU) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [costTerm3Deriv2_def, costTerm3Deriv2_def]
  have hq : 0 < 1 + π * (δU - 1) := one_add_pi_mul_pos hπ (by linarith)
  have hpow : (1 - y) ^ 3 < (1 - x) ^ 3 :=
    pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hy.2.le) (by norm_num)
  exact div_lt_div_of_pos_left (by nlinarith)
    (mul_pos hq (pow_pos (sub_pos.mpr hy.2) 3)) (mul_lt_mul_of_pos_left hpow hq)

/-- Exact right-hand limit `lim_{δL → 0⁺} ∂²C₃ / ∂δL² = 2 * bl * (δU - 1) / (1 + π * (δU - 1))`. -/
theorem tendsto_costTerm3Deriv2_nhdsGT_zero (π bl δU : ℝ) :
    Tendsto (costTerm3Deriv2 π bl δU) (𝓝[>] 0)
      (𝓝 ((2 * bl * (δU - 1)) / (1 + π * (δU - 1)))) := by
  by_cases hq : 1 + π * (δU - 1) = 0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun x ↦ ?_)
    rw [costTerm3Deriv2_def, hq, zero_mul, div_zero]
  · have hc : ContinuousAt (costTerm3Deriv2 π bl δU) 0 := by
      rw [funext (costTerm3Deriv2_def π bl δU)]
      exact continuousAt_const.div
        (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow 3))
        (by simpa using hq)
    simpa [costTerm3Deriv2_def] using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- For `0 < bl` and `1 < δU`, the paper proof's stated right-hand limit
`bl * (δU - 1) / (1 + π * (δU - 1))` of `∂²C₃ / ∂δL²` at `0⁺` is strictly half of the exact
limit `2 * bl * (δU - 1) / (1 + π * (δU - 1))`. -/
theorem bl_mul_lt_tendsto_costTerm3Deriv2 {π bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 < bl) (hδU : 1 < δU) :
    (bl * (δU - 1)) / (1 + π * (δU - 1)) < (2 * bl * (δU - 1)) / (1 + π * (δU - 1)) :=
  div_lt_div_of_pos_right (by nlinarith) (one_add_pi_mul_pos hπ (by linarith))

/-- Left-hand blowup `∂²C₃ / ∂δL² → +∞` as `δL → 1⁻` when `0 < bl` and `1 < δU`. -/
theorem tendsto_costTerm3Deriv2_nhdsLT_one {π bl δU : ℝ} (hπ : π ∈ Set.Ioo 0 1)
    (hbl : 0 < bl) (hδU : 1 < δU) :
    Tendsto (costTerm3Deriv2 π bl δU) (𝓝[<] 1) atTop := by
  have hq : 1 + π * (δU - 1) ≠ 0 := (one_add_pi_mul_pos hπ (by linarith)).ne'
  have hc : 0 < (2 * bl * (δU - 1)) / (1 + π * (δU - 1)) :=
    div_pos (by nlinarith) (one_add_pi_mul_pos hπ (by linarith))
  have hsub_pos : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := continuousAt_const.sub continuousAt_id
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_pos.mpr hx
  have hcube_inv : Tendsto (fun x : ℝ ↦ ((1 - x) ^ 3)⁻¹) (𝓝[<] 1) atTop :=
    (((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_inv_nhdsGT_zero).comp
      hsub_pos).congr fun x ↦ by simp [inv_pow]
  refine (hcube_inv.const_mul_atTop hc).congr fun x ↦ ?_
  rw [costTerm3Deriv2_def]; field_simp

end Papers.arxiv_2303_09647
