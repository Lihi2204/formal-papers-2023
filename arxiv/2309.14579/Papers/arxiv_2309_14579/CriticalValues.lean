module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Holger R. Dullin, "Bounded
   orbits for 3 bodies in $\mathbb{R}^4$", arXiv:2309.14579, https://arxiv.org/abs/2309.14579,
   DOI: https://doi.org/10.1142/S2972458924500035. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14579.Defs
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Scaled Energy-Momentum Critical Curves at Infinity

Formalization of Section 3 (`CritPtsInfty4D_corrAA.tex:163-214`) and Figure 1 (`hkl.pdf`) of
Alain Albouy and Holger R. Dullin, *Bounded orbits for 3 bodies in $\mathbb{R}^4$*
(`arXiv:2309.14579`), using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2309_14579.scaledMomentum`, `Papers.arxiv_2309_14579.chiParam`,
  `Papers.arxiv_2309_14579.scaledCurveEnergy`, `Papers.arxiv_2309_14579.scaledCurveMomentum`,
  `Papers.arxiv_2309_14579.scaledEnergyFromL`
- `Papers.arxiv_2309_14579.fig1Masses` and exact critical values matching Figure 1 (`hkl.pdf`)
- `Papers.arxiv_2309_14579.chiBranch`,
  `Papers.arxiv_2309_14579.scaledCurveEnergy_chiBranch_eq`,
  `Papers.arxiv_2309_14579.scaledCurveEnergy_chiBranch_mul_sq`
- `Papers.arxiv_2309_14579.criticalCurve_literal_l207_disproof`,
  `Papers.arxiv_2309_14579.criticalCurve_literal_l207_asymptotic_disproof`
- `Papers.arxiv_2309_14579.scaledCurveEnergy_asymptotics`,
  `Papers.arxiv_2309_14579.tendsto_scaledCurveEnergy_chiBranch_mul_sq`,
  `Papers.arxiv_2309_14579.hasDerivWithinAt_scaledCurveEnergy_chiBranch_mul_sq`

## Source correspondence and errata

- Section 3 (`CritPtsInfty4D_corrAA.tex:178-192`): scaled invariants `(h, k)` and parametrization
  by `χ = (1 + l₂ / l₁)⁻¹ ∈ (0, 1)`.
- Section 3 (`CritPtsInfty4D_corrAA.tex:194-200`, Figure 1 `hkl.pdf`): maximum `k = 1/4` at
  `χ = 1/2`, 3D limit `χ → 1`, and mass evaluation `(1/2, 1/3, 1/6)`.
- Section 3 (`CritPtsInfty4D_corrAA.tex:204-212`): branch elimination on `χ ∈ (0, 1/2]` and
  small-`k` expansion. Note that line 207 in `CritPtsInfty4D_corrAA.tex` contains a sign typo
  (`-4 H_{ij}` and `-H_{ij} / k^2` instead of `+4 H_{ij}` and `+H_{ij} / k^2`, since
  `H_{ij} < 0`); this module disproves both literal sign-inverted formulas on `fig1Masses` and
  proves the sharp positive-sign identity, remainder bound, and `O(k)` / `O(k^3)` asymptotics.
-/

public section

namespace Papers.arxiv_2309_14579

open Asymptotics Filter
open scoped Topology

/-! ### 1. Scaled Energy-Momentum Invariants and Parametric Curves -/

/-- Dimensionless angular-momentum ratio `k = l₁ l₂ / (l₁ + l₂)^2`. -/
noncomputable def scaledMomentum (l₁ l₂ : ℝ) : ℝ :=
  l₁ * l₂ / (l₁ + l₂) ^ 2

theorem scaledMomentum_def :
    scaledMomentum = fun l₁ l₂ ↦ l₁ * l₂ / (l₁ + l₂) ^ 2 := by
  unfold scaledMomentum
  rfl

@[simp, grind =]
theorem scaledMomentum_apply (l₁ l₂ : ℝ) :
    scaledMomentum l₁ l₂ = l₁ * l₂ / (l₁ + l₂) ^ 2 := by
  unfold scaledMomentum
  rfl

/-- Parameter `χ = (1 + l₂ / l₁)⁻¹` normalizing the skew-eigenvalue ratio. -/
noncomputable def chiParam (l₁ l₂ : ℝ) : ℝ :=
  (1 + l₂ / l₁)⁻¹

theorem chiParam_def :
    chiParam = fun l₁ l₂ ↦ (1 + l₂ / l₁)⁻¹ := by
  unfold chiParam
  rfl

@[simp, grind =]
theorem chiParam_apply (l₁ l₂ : ℝ) :
    chiParam l₁ l₂ = (1 + l₂ / l₁)⁻¹ := by
  unfold chiParam
  rfl

/-- Scaled critical energy along the parametric curve: `h(χ) = H_{ij} χ⁻²`. -/
noncomputable def scaledCurveEnergy (m : Fin 3 → ℝ) (i j : Fin 3) (χ : ℝ) : ℝ :=
  scaledCriticalEnergy m i j * χ⁻¹ ^ 2

theorem scaledCurveEnergy_def :
    scaledCurveEnergy = fun m i j χ ↦ scaledCriticalEnergy m i j * χ⁻¹ ^ 2 := by
  unfold scaledCurveEnergy
  rfl

theorem scaledCurveEnergy_apply (m : Fin 3 → ℝ) (i j : Fin 3) (χ : ℝ) :
    scaledCurveEnergy m i j χ = scaledCriticalEnergy m i j * χ⁻¹ ^ 2 := by
  unfold scaledCurveEnergy
  rfl

/-- Scaled momentum along the parametric curve: `k(χ) = χ (1 - χ)`. -/
noncomputable def scaledCurveMomentum (χ : ℝ) : ℝ :=
  χ * (1 - χ)

theorem scaledCurveMomentum_def :
    scaledCurveMomentum = fun χ ↦ χ * (1 - χ) := by
  unfold scaledCurveMomentum
  rfl

@[simp, grind =]
theorem scaledCurveMomentum_apply (χ : ℝ) :
    scaledCurveMomentum χ = χ * (1 - χ) := by
  unfold scaledCurveMomentum
  rfl

/-- Scaling-invariant energy expressed in `(l₁, l₂)`: `h = H_{ij} l₁⁻² (l₁ + l₂)^2`. -/
noncomputable def scaledEnergyFromL (m : Fin 3 → ℝ) (i j : Fin 3) (l₁ l₂ : ℝ) : ℝ :=
  scaledCriticalEnergy m i j * l₁⁻¹ ^ 2 * (l₁ + l₂) ^ 2

theorem scaledEnergyFromL_def :
    scaledEnergyFromL = fun m i j l₁ l₂ ↦
      scaledCriticalEnergy m i j * l₁⁻¹ ^ 2 * (l₁ + l₂) ^ 2 := by
  unfold scaledEnergyFromL
  rfl

theorem scaledEnergyFromL_apply (m : Fin 3 → ℝ) (i j : Fin 3) (l₁ l₂ : ℝ) :
    scaledEnergyFromL m i j l₁ l₂ = scaledCriticalEnergy m i j * l₁⁻¹ ^ 2 * (l₁ + l₂) ^ 2 := by
  unfold scaledEnergyFromL
  rfl

/-- For `l₁ > 0` and `l₂ > 0`, the parameter `χ = (1 + l₂ / l₁)⁻¹` lies in `(0, 1)`. -/
theorem chiParam_mem_Ioo {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    chiParam l₁ l₂ ∈ Set.Ioo 0 1 := by
  rw [chiParam_apply]
  have hgt : 1 < 1 + l₂ / l₁ := lt_add_of_pos_right 1 (div_pos hl₂ hl₁)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hgt⟩

/-- Under the ordering `0 < l₁ ≤ l₂`, the parameter `χ` lies in `(0, 1/2]`. -/
theorem chiParam_mem_Ioc {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hle : l₁ ≤ l₂) :
    chiParam l₁ l₂ ∈ Set.Ioc 0 (1 / 2) := by
  rw [chiParam_apply]
  have hge1 : 1 ≤ l₂ / l₁ := (one_le_div hl₁).mpr hle
  have hge2 : 2 ≤ 1 + l₂ / l₁ := by linarith
  refine ⟨inv_pos.mpr (by linarith), ?_⟩
  simpa using inv_anti₀ (by norm_num) hge2

/-- Parametric energy matches `scaledEnergyFromL` when `χ = (1 + l₂ / l₁)⁻¹`. -/
theorem scaledCurveEnergy_chiParam (m : Fin 3 → ℝ) (i j : Fin 3) {l₁ l₂ : ℝ}
    (hl₁ : l₁ ≠ 0) (hadd : l₁ + l₂ ≠ 0) :
    scaledCurveEnergy m i j (chiParam l₁ l₂) = scaledEnergyFromL m i j l₁ l₂ := by
  rw [scaledCurveEnergy_apply, chiParam_apply, scaledEnergyFromL_apply, inv_inv]
  field_simp [hl₁, hadd]

/-- Parametric momentum matches `scaledMomentum` when `χ = (1 + l₂ / l₁)⁻¹`. -/
theorem scaledCurveMomentum_chiParam {l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) (hadd : l₁ + l₂ ≠ 0) :
    scaledCurveMomentum (chiParam l₁ l₂) = scaledMomentum l₁ l₂ := by
  rw [scaledCurveMomentum_apply, chiParam_apply, scaledMomentum_apply]
  field_simp [hl₁, hadd]
  ring

/-- Connection between `asymptoticEnergy` (`H_{ij1}`) and `scaledEnergyFromL`. -/
theorem asymptoticEnergy_mul_add_sq (m : Fin 3 → ℝ) (i j : Fin 3) {l₁ : ℝ} (hl₁ : l₁ ≠ 0)
    (l₂ : ℝ) :
    asymptoticEnergy m i j l₁ * (l₁ + l₂) ^ 2 = scaledEnergyFromL m i j l₁ l₂ := by
  rw [scaledEnergyFromL_apply, ← asymptoticEnergy_mul_sq m i j hl₁]
  field_simp [hl₁]

/-! ### 2. Curve Geometry at `χ = 1/2`, the `χ → 1` Limit, and Figure 1 Values -/

theorem scaledCurveMomentum_half : scaledCurveMomentum (1 / 2) = 1 / 4 := by
  rw [scaledCurveMomentum_apply]
  norm_num

theorem scaledCurveMomentum_le_quarter (χ : ℝ) : scaledCurveMomentum χ ≤ 1 / 4 := by
  rw [scaledCurveMomentum_apply]
  nlinarith [sq_nonneg (χ - 1 / 2)]

theorem scaledCurveMomentum_eq_quarter_iff (χ : ℝ) :
    scaledCurveMomentum χ = 1 / 4 ↔ χ = 1 / 2 := by
  rw [scaledCurveMomentum_apply]
  constructor
  · intro h
    have hsq : (χ - 1 / 2) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    norm_num

theorem hasDerivAt_scaledCurveMomentum (χ : ℝ) :
    HasDerivAt scaledCurveMomentum (1 - 2 * χ) χ := by
  have heq : scaledCurveMomentum = fun x ↦ x * (1 - x) := scaledCurveMomentum_def
  rw [heq]
  have h := (hasDerivAt_id χ).fun_mul ((hasDerivAt_const χ 1).fun_sub (hasDerivAt_id χ))
  exact h.congr_deriv (by dsimp; ring)

theorem hasDerivAt_scaledCurveMomentum_half :
    HasDerivAt scaledCurveMomentum 0 (1 / 2) := by
  simpa using hasDerivAt_scaledCurveMomentum (1 / 2)

private lemma hasDerivAt_inv_real {χ : ℝ} (hχ : χ ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(χ ^ 2)⁻¹) χ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (fun x : ℝ ↦ -(x * χ)⁻¹) χ :=
    ((continuousAt_id.mul continuousAt_const).inv₀ (mul_ne_zero hχ hχ)).neg
  have hval : -(χ * χ)⁻¹ = -(χ ^ 2)⁻¹ := by ring_nf
  have hlim : Tendsto (fun x : ℝ ↦ -(x * χ)⁻¹) (𝓝[≠] χ) (𝓝 (-(χ ^ 2)⁻¹)) :=
    (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hne0 : {x : ℝ | x ≠ 0} ∈ 𝓝[≠] χ :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hχ)
  filter_upwards [self_mem_nhdsWithin, hne0] with x hx_ne hx0
  rw [slope_def_field]
  field_simp [hx0, hχ, sub_ne_zero.mpr hx_ne]
  ring

theorem hasDerivAt_scaledCurveEnergy (m : Fin 3 → ℝ) (i j : Fin 3) {χ : ℝ} (hχ : χ ≠ 0) :
    HasDerivAt (scaledCurveEnergy m i j) (-2 * scaledCriticalEnergy m i j * χ⁻¹ ^ 3) χ := by
  have heq : scaledCurveEnergy m i j = fun x ↦ scaledCriticalEnergy m i j * x⁻¹ ^ 2 := by
    ext x
    exact scaledCurveEnergy_apply m i j x
  rw [heq]
  have hpow : HasDerivAt (fun x : ℝ ↦ x⁻¹ ^ 2) (2 * χ⁻¹ ^ 1 * -(χ ^ 2)⁻¹) χ :=
    (hasDerivAt_inv_real hχ).pow 2
  have hmul := hpow.const_mul (scaledCriticalEnergy m i j)
  convert hmul using 1
  field_simp [hχ]

theorem hasDerivAt_scaledCurveEnergy_half (m : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivAt (scaledCurveEnergy m i j) (-16 * scaledCriticalEnergy m i j) (1 / 2) := by
  convert hasDerivAt_scaledCurveEnergy m i j (χ := 1 / 2) (by norm_num) using 1
  ring

theorem tendsto_scaledCurveEnergy_one (m : Fin 3 → ℝ) (i j : Fin 3) :
    Tendsto (scaledCurveEnergy m i j) (𝓝 1) (𝓝 (scaledCriticalEnergy m i j)) := by
  have hcont : ContinuousAt (scaledCurveEnergy m i j) 1 := by
    have heq : scaledCurveEnergy m i j = fun x ↦ scaledCriticalEnergy m i j * x⁻¹ ^ 2 := by
      ext x
      exact scaledCurveEnergy_apply m i j x
    rw [heq]
    exact continuousAt_const.mul ((continuousAt_inv₀ (by norm_num)).pow 2)
  have hval : scaledCurveEnergy m i j 1 = scaledCriticalEnergy m i j := by
    rw [scaledCurveEnergy_apply]
    norm_num
  simpa [hval] using hcont.tendsto

theorem tendsto_scaledCurveMomentum_one :
    Tendsto scaledCurveMomentum (𝓝 1) (𝓝 0) := by
  have hcont : ContinuousAt scaledCurveMomentum 1 := by
    rw [scaledCurveMomentum_def]
    exact continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
  have hval : scaledCurveMomentum 1 = 0 := by
    rw [scaledCurveMomentum_apply]
    norm_num
  simpa [hval] using hcont.tendsto

/-- Masses `(1/2, 1/3, 1/6)` for the 3-body critical-value evaluation. -/
noncomputable def fig1Masses : Fin 3 → ℝ :=
  ![1 / 2, 1 / 3, 1 / 6]

theorem fig1Masses_def : fig1Masses = ![1 / 2, 1 / 3, 1 / 6] := by
  unfold fig1Masses
  rfl

@[simp, grind =]
theorem fig1Masses_zero : fig1Masses 0 = 1 / 2 := by
  rw [fig1Masses_def]
  rfl

@[simp, grind =]
theorem fig1Masses_one : fig1Masses 1 = 1 / 3 := by
  rw [fig1Masses_def]
  rfl

@[simp, grind =]
theorem fig1Masses_two : fig1Masses 2 = 1 / 6 := by
  rw [fig1Masses_def]
  rfl

theorem fig1Masses_pos : ∀ a : Fin 3, 0 < fig1Masses a := by
  intro a
  fin_cases a <;> simp

theorem scaledCriticalEnergy_fig1Masses_01 :
    scaledCriticalEnergy fig1Masses 0 1 = -1 / 360 := by
  rw [scaledCriticalEnergy_def]
  simp
  norm_num

theorem scaledCriticalEnergy_fig1Masses_02 :
    scaledCriticalEnergy fig1Masses 0 2 = -1 / 2304 := by
  rw [scaledCriticalEnergy_def]
  simp
  norm_num

theorem scaledCriticalEnergy_fig1Masses_12 :
    scaledCriticalEnergy fig1Masses 1 2 = -1 / 5832 := by
  rw [scaledCriticalEnergy_def]
  simp
  norm_num

theorem scaledCurveEnergy_fig1Masses_01_half :
    scaledCurveEnergy fig1Masses 0 1 (1 / 2) = -1 / 90 := by
  rw [scaledCurveEnergy_apply, scaledCriticalEnergy_fig1Masses_01]
  norm_num

theorem scaledCurveEnergy_fig1Masses_02_half :
    scaledCurveEnergy fig1Masses 0 2 (1 / 2) = -1 / 576 := by
  rw [scaledCurveEnergy_apply, scaledCriticalEnergy_fig1Masses_02]
  norm_num

theorem scaledCurveEnergy_fig1Masses_12_half :
    scaledCurveEnergy fig1Masses 1 2 (1 / 2) = -1 / 1458 := by
  rw [scaledCurveEnergy_apply, scaledCriticalEnergy_fig1Masses_12]
  norm_num

/-! ### 3. Branch `χ ∈ (0, 1/2]` Elimination, Sign-Typo Disproof, and Sharp Asymptotics -/

/-- Branch `χ(k) = (1 - √(1 - 4k)) / 2` solving `k = χ (1 - χ)` on `(0, 1/2]`. -/
noncomputable def chiBranch (k : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * k)) / 2

theorem chiBranch_def :
    chiBranch = fun k ↦ (1 - Real.sqrt (1 - 4 * k)) / 2 := by
  unfold chiBranch
  rfl

@[simp, grind =]
theorem chiBranch_apply (k : ℝ) :
    chiBranch k = (1 - Real.sqrt (1 - 4 * k)) / 2 := by
  unfold chiBranch
  rfl

theorem chiBranch_mem_Ioc {k : ℝ} (hk : k ∈ Set.Ioc 0 (1 / 4)) :
    chiBranch k ∈ Set.Ioc 0 (1 / 2) := by
  rw [chiBranch_apply]
  have hs_nonneg : 0 ≤ Real.sqrt (1 - 4 * k) := Real.sqrt_nonneg _
  have hs_lt : Real.sqrt (1 - 4 * k) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [hk.1]
  exact ⟨by linarith, by linarith⟩

theorem scaledCurveMomentum_chiBranch {k : ℝ} (hk : k ≤ 1 / 4) :
    scaledCurveMomentum (chiBranch k) = k := by
  rw [scaledCurveMomentum_apply, chiBranch_apply]
  have hnonneg : 0 ≤ 1 - 4 * k := by linarith
  have hsq : Real.sqrt (1 - 4 * k) ^ 2 = 1 - 4 * k := Real.sq_sqrt hnonneg
  nlinarith

theorem eq_chiBranch_of_mem_Ioc {χ k : ℝ} (hχ : χ ∈ Set.Ioc 0 (1 / 2))
    (hk : scaledCurveMomentum χ = k) : χ = chiBranch k := by
  rw [chiBranch_apply]
  rw [scaledCurveMomentum_apply] at hk
  have hdisc : 1 - 4 * k = (1 - 2 * χ) ^ 2 := by linarith
  have hnonneg : 0 ≤ 1 - 2 * χ := by linarith [hχ.2]
  rw [hdisc, Real.sqrt_sq hnonneg]
  ring

/-- Repaired exact formula for `h(χ(k))` on `k ∈ (0, 1/4]`. -/
theorem scaledCurveEnergy_chiBranch_eq (m : Fin 3 → ℝ) (i j : Fin 3) {k : ℝ}
    (hk : k ∈ Set.Ioc 0 (1 / 4)) :
    scaledCurveEnergy m i j (chiBranch k) =
      4 * scaledCriticalEnergy m i j / (Real.sqrt (1 - 4 * k) - 1) ^ 2 := by
  have hs_lt : Real.sqrt (1 - 4 * k) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [hk.1]
  have hne : Real.sqrt (1 - 4 * k) - 1 ≠ 0 := by linarith
  rw [scaledCurveEnergy_apply, chiBranch_apply]
  have hinv : ((1 - Real.sqrt (1 - 4 * k)) / 2)⁻¹ = -2 / (Real.sqrt (1 - 4 * k) - 1) := by
    field_simp [hne]
    ring
  rw [hinv]
  field_simp [hne]
  ring

/-- Exact formula for `h(χ(k)) * k^2` on `k ∈ (0, 1/4]`. -/
theorem scaledCurveEnergy_chiBranch_mul_sq (m : Fin 3 → ℝ) (i j : Fin 3) {k : ℝ}
    (hk : k ∈ Set.Ioc 0 (1 / 4)) :
    scaledCurveEnergy m i j (chiBranch k) * k ^ 2 =
      scaledCriticalEnergy m i j * (1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2 := by
  have hχ : chiBranch k ∈ Set.Ioc 0 (1 / 2) := chiBranch_mem_Ioc hk
  have hχ_ne : chiBranch k ≠ 0 := hχ.1.ne'
  have hmom : chiBranch k * (1 - chiBranch k) = k := by
    simpa [scaledCurveMomentum_apply] using scaledCurveMomentum_chiBranch hk.2
  have hquot : k / chiBranch k = 1 - chiBranch k := by
    field_simp [hχ_ne]
    linarith
  have hnonneg : 0 ≤ 1 - 4 * k := by linarith [hk.2]
  have hsq : Real.sqrt (1 - 4 * k) ^ 2 = 1 - 4 * k := Real.sq_sqrt hnonneg
  calc
    scaledCurveEnergy m i j (chiBranch k) * k ^ 2
        = scaledCriticalEnergy m i j * (k / chiBranch k) ^ 2 := by
      rw [scaledCurveEnergy_apply]
      ring
    _ = scaledCriticalEnergy m i j * (1 - chiBranch k) ^ 2 := by
      rw [hquot]
    _ = scaledCriticalEnergy m i j * ((1 + Real.sqrt (1 - 4 * k)) / 2) ^ 2 := by
      rw [chiBranch_apply]
      ring
    _ = scaledCriticalEnergy m i j * (1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2 := by
      have hid : ((1 + Real.sqrt (1 - 4 * k)) / 2) ^ 2 =
          (1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2 := by
        nlinarith [hsq]
      rw [hid]
      ring

/-- Disproof of the literal sign-inverted exact critical-curve formula under all standing
positive-mass assumptions, witnessed on `fig1Masses`. -/
theorem criticalCurve_literal_l207_disproof :
    ¬ (∀ (m : Fin 3 → ℝ), (∀ a, 0 < m a) → ∀ (i j : Fin 3) (k : ℝ),
      k ∈ Set.Ioc 0 (1 / 4) →
        scaledCurveEnergy m i j (chiBranch k) =
          -(4 * scaledCriticalEnergy m i j) / (Real.sqrt (1 - 4 * k) - 1) ^ 2) := by
  intro h
  have hval := h fig1Masses fig1Masses_pos 0 1 (1 / 4) ⟨by norm_num, le_rfl⟩
  have hchi : chiBranch (1 / 4) = 1 / 2 := by
    rw [chiBranch_apply]
    norm_num
  have hsq : Real.sqrt (1 - 4 * ((1 : ℝ) / 4)) = 0 := by norm_num
  rw [hchi, scaledCurveEnergy_fig1Masses_01_half, hsq,
    scaledCriticalEnergy_fig1Masses_01] at hval
  norm_num at hval

private lemma sqrt_one_sub_four_mul_sub_poly_bound {k : ℝ} (hk : k ∈ Set.Ioc 0 (1 / 8)) :
    |(1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2 - (1 - 2 * k - k ^ 2)| ≤ 5 * k ^ 3 := by
  set s : ℝ := Real.sqrt (1 - 4 * k)
  have hk0 : 0 < k := hk.1
  have hk8 : k ≤ 1 / 8 := hk.2
  have hs_sq : s ^ 2 = 1 - 4 * k := Real.sq_sqrt (by linarith)
  have hs_lo : 1 / 2 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hpoly_lo : 1 / 2 ≤ 1 - 2 * k - 2 * k ^ 2 := by nlinarith
  have hsum_ge : 1 ≤ s + (1 - 2 * k - 2 * k ^ 2) := by linarith
  have hdiff_mul :
      (s - (1 - 2 * k - 2 * k ^ 2)) * (s + (1 - 2 * k - 2 * k ^ 2)) =
        -(4 * k ^ 3 * (2 + k)) := by
    nlinarith [hs_sq]
  have hdiff_eq :
      s - (1 - 2 * k - 2 * k ^ 2) = -(4 * k ^ 3 * (2 + k)) / (s + (1 - 2 * k - 2 * k ^ 2)) :=
    eq_div_of_mul_eq (by linarith) hdiff_mul
  have hmain_eq :
      (1 - 2 * k + s) / 2 - (1 - 2 * k - k ^ 2) =
        -(2 * k ^ 3 * (2 + k)) / (s + (1 - 2 * k - 2 * k ^ 2)) := by
    have h1 : (1 - 2 * k + s) / 2 - (1 - 2 * k - k ^ 2) =
        (s - (1 - 2 * k - 2 * k ^ 2)) / 2 := by ring
    rw [h1, hdiff_eq]
    ring
  rw [hmain_eq, abs_div, abs_neg, abs_of_nonneg (by positivity),
    abs_of_pos (by linarith : 0 < s + (1 - 2 * k - 2 * k ^ 2))]
  calc
    2 * k ^ 3 * (2 + k) / (s + (1 - 2 * k - 2 * k ^ 2))
        ≤ 2 * k ^ 3 * (2 + k) / 1 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hsum_ge
    _ ≤ 5 * k ^ 3 := by
      have h2k : 2 + k ≤ 5 / 2 := by linarith
      nlinarith [pow_nonneg hk0.le 3]

/-- Explicit polynomial remainder bound for `h(χ(k)) * k^2` on `k ∈ (0, 1/8]`. -/
theorem scaledCurveEnergy_chiBranch_mul_sq_rem_bound (m : Fin 3 → ℝ) (i j : Fin 3) {k : ℝ}
    (hk : k ∈ Set.Ioc 0 (1 / 8)) :
    |scaledCurveEnergy m i j (chiBranch k) * k ^ 2 -
        scaledCriticalEnergy m i j * (1 - 2 * k - k ^ 2)| ≤
      5 * |scaledCriticalEnergy m i j| * k ^ 3 := by
  have hk' : k ∈ Set.Ioc 0 (1 / 4) := ⟨hk.1, hk.2.trans (by norm_num)⟩
  rw [scaledCurveEnergy_chiBranch_mul_sq m i j hk']
  have hfac :
      scaledCriticalEnergy m i j * (1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2 -
          scaledCriticalEnergy m i j * (1 - 2 * k - k ^ 2) =
        scaledCriticalEnergy m i j *
          ((1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2 - (1 - 2 * k - k ^ 2)) := by
    ring
  rw [hfac, abs_mul]
  have hrem := sqrt_one_sub_four_mul_sub_poly_bound hk
  calc
    |scaledCriticalEnergy m i j| *
        |(1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2 - (1 - 2 * k - k ^ 2)|
        ≤ |scaledCriticalEnergy m i j| * (5 * k ^ 3) :=
      mul_le_mul_of_nonneg_left hrem (abs_nonneg _)
    _ = 5 * |scaledCriticalEnergy m i j| * k ^ 3 := by ring

/-- Explicit linear remainder bound for `h(χ(k))` on `k ∈ (0, 1/8]`. -/
theorem scaledCurveEnergy_chiBranch_rem_bound (m : Fin 3 → ℝ) (i j : Fin 3) {k : ℝ}
    (hk : k ∈ Set.Ioc 0 (1 / 8)) :
    |scaledCurveEnergy m i j (chiBranch k) -
        scaledCriticalEnergy m i j / k ^ 2 * (1 - 2 * k - k ^ 2)| ≤
      5 * |scaledCriticalEnergy m i j| * k := by
  have hk_ne : k ≠ 0 := hk.1.ne'
  have hk_sq_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk_ne
  have hmul := scaledCurveEnergy_chiBranch_mul_sq_rem_bound m i j hk
  have hdiv :
      scaledCurveEnergy m i j (chiBranch k) -
          scaledCriticalEnergy m i j / k ^ 2 * (1 - 2 * k - k ^ 2) =
        (scaledCurveEnergy m i j (chiBranch k) * k ^ 2 -
          scaledCriticalEnergy m i j * (1 - 2 * k - k ^ 2)) / k ^ 2 := by
    field_simp [hk_ne]
  rw [hdiv, abs_div, abs_of_pos hk_sq_pos, div_le_iff₀ hk_sq_pos]
  calc
    |scaledCurveEnergy m i j (chiBranch k) * k ^ 2 -
        scaledCriticalEnergy m i j * (1 - 2 * k - k ^ 2)|
        ≤ 5 * |scaledCriticalEnergy m i j| * k ^ 3 := hmul
    _ = 5 * |scaledCriticalEnergy m i j| * k * k ^ 2 := by ring

private lemma Ioc_mem_nhdsWithin_Ioi {b : ℝ} (hb : 0 < b) :
    Set.Ioc 0 b ∈ 𝓝[>] (0 : ℝ) := by
  have hIoo : Set.Ioo (0 : ℝ) b ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds hb)
  exact mem_of_superset hIoo Set.Ioo_subset_Ioc_self

/-- Sharp `O(k^3)` asymptotic for `h(χ(k)) * k^2` as `k → 0⁺`. -/
theorem scaledCurveEnergy_chiBranch_mul_sq_asymptotics (m : Fin 3 → ℝ) (i j : Fin 3) :
    (fun k ↦ scaledCurveEnergy m i j (chiBranch k) * k ^ 2 -
      scaledCriticalEnergy m i j * (1 - 2 * k - k ^ 2)) =O[𝓝[>] 0] (fun k ↦ k ^ 3) := by
  refine IsBigO.of_bound (5 * |scaledCriticalEnergy m i j|) ?_
  filter_upwards [Ioc_mem_nhdsWithin_Ioi (b := 1 / 8) (by norm_num)] with k hk
  have hbound := scaledCurveEnergy_chiBranch_mul_sq_rem_bound m i j hk
  have hk3 : 0 ≤ k ^ 3 := pow_nonneg hk.1.le 3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk3]
  linarith

/-- Sharp `O(|H_{ij}| * k)` asymptotic for `h(χ(k))` as `k → 0⁺`. -/
theorem scaledCurveEnergy_asymptotics_mul (m : Fin 3 → ℝ) (i j : Fin 3) :
    (fun k ↦ scaledCurveEnergy m i j (chiBranch k) -
      scaledCriticalEnergy m i j / k ^ 2 * (1 - 2 * k - k ^ 2)) =O[𝓝[>] 0]
        (fun k ↦ |scaledCriticalEnergy m i j| * k) := by
  refine IsBigO.of_bound 5 ?_
  filter_upwards [Ioc_mem_nhdsWithin_Ioi (b := 1 / 8) (by norm_num)] with k hk
  have hbound := scaledCurveEnergy_chiBranch_rem_bound m i j hk
  have hnonneg : 0 ≤ |scaledCriticalEnergy m i j| * k := mul_nonneg (abs_nonneg _) hk.1.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  linarith

/-- Sharp repaired `O(k)` asymptotic for `h(χ(k))` as `k → 0⁺`. -/
theorem scaledCurveEnergy_asymptotics (m : Fin 3 → ℝ) (i j : Fin 3) :
    (fun k ↦ scaledCurveEnergy m i j (chiBranch k) -
      scaledCriticalEnergy m i j / k ^ 2 * (1 - 2 * k - k ^ 2)) =O[𝓝[>] 0] (fun k ↦ k) := by
  refine IsBigO.of_bound (5 * |scaledCriticalEnergy m i j|) ?_
  filter_upwards [Ioc_mem_nhdsWithin_Ioi (b := 1 / 8) (by norm_num)] with k hk
  have hbound := scaledCurveEnergy_chiBranch_rem_bound m i j hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hk.1.le]
  linarith

/-- Limit `lim_{k → 0⁺} h(χ(k)) * k^2 = H_{ij}`. -/
theorem tendsto_scaledCurveEnergy_chiBranch_mul_sq (m : Fin 3 → ℝ) (i j : Fin 3) :
    Tendsto (fun k ↦ scaledCurveEnergy m i j (chiBranch k) * k ^ 2)
      (𝓝[>] 0) (𝓝 (scaledCriticalEnergy m i j)) := by
  have hcont : ContinuousAt
      (fun k : ℝ ↦ scaledCriticalEnergy m i j * (1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2) 0 :=
    ((continuousAt_const.mul
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).add
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sqrt))).div_const 2)
  have hval :
      scaledCriticalEnergy m i j * (1 - 2 * (0 : ℝ) + Real.sqrt (1 - 4 * 0)) / 2 =
        scaledCriticalEnergy m i j := by
    norm_num
  have hlim : Tendsto
      (fun k : ℝ ↦ scaledCriticalEnergy m i j * (1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2)
      (𝓝[>] 0) (𝓝 (scaledCriticalEnergy m i j)) :=
    (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsWithin_Ioi (b := 1 / 4) (by norm_num)] with k hk
  exact (scaledCurveEnergy_chiBranch_mul_sq m i j hk).symm

/-- Disproof of the literal sign-inverted asymptotic expansion under all standing positive-mass
assumptions, witnessed on `fig1Masses`. -/
theorem criticalCurve_literal_l207_asymptotic_disproof :
    ¬ (∀ (m : Fin 3 → ℝ), (∀ a, 0 < m a) → ∀ (i j : Fin 3),
      (fun k ↦ scaledCurveEnergy m i j (chiBranch k) -
        (-(scaledCriticalEnergy m i j / k ^ 2) * (1 - 2 * k - k ^ 2))) =O[𝓝[>] 0]
          (fun k ↦ k)) := by
  intro h
  have hO := h fig1Masses fig1Masses_pos 0 1
  set H := scaledCriticalEnergy fig1Masses 0 1
  have hH : H = -1 / 360 := scaledCriticalEnergy_fig1Masses_01
  have hO_mul : (fun k : ℝ ↦
      (scaledCurveEnergy fig1Masses 0 1 (chiBranch k) -
        (-(H / k ^ 2) * (1 - 2 * k - k ^ 2))) * k ^ 2) =O[𝓝[>] 0]
      (fun k : ℝ ↦ k * k ^ 2) :=
    hO.mul (isBigO_refl (fun k : ℝ ↦ k ^ 2) (𝓝[>] 0))
  have hlim_zero : Tendsto (fun k : ℝ ↦ k * k ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun k : ℝ ↦ k * k ^ 2) 0 :=
      continuousAt_id.mul (continuousAt_id.pow 2)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod_zero : Tendsto (fun k : ℝ ↦
      (scaledCurveEnergy fig1Masses 0 1 (chiBranch k) -
        (-(H / k ^ 2) * (1 - 2 * k - k ^ 2))) * k ^ 2) (𝓝[>] 0) (𝓝 0) :=
    hO_mul.trans_tendsto hlim_zero
  have hprod_eq :
      (fun k : ℝ ↦ (scaledCurveEnergy fig1Masses 0 1 (chiBranch k) -
        (-(H / k ^ 2) * (1 - 2 * k - k ^ 2))) * k ^ 2) =ᶠ[𝓝[>] 0]
      (fun k : ℝ ↦ scaledCurveEnergy fig1Masses 0 1 (chiBranch k) * k ^ 2 +
        H * (1 - 2 * k - k ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk_ne : k ≠ 0 := ne_of_gt hk
    field_simp [hk_ne]
    ring
  have hlim_poly :
      Tendsto (fun k : ℝ ↦ H * (1 - 2 * k - k ^ 2)) (𝓝[>] 0) (𝓝 H) := by
    have hcont : ContinuousAt (fun k : ℝ ↦ H * (1 - 2 * k - k ^ 2)) 0 :=
      continuousAt_const.mul
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub
          (continuousAt_id.pow 2))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_sum :
      Tendsto (fun k : ℝ ↦ scaledCurveEnergy fig1Masses 0 1 (chiBranch k) * k ^ 2 +
        H * (1 - 2 * k - k ^ 2)) (𝓝[>] 0) (𝓝 (H + H)) :=
    (tendsto_scaledCurveEnergy_chiBranch_mul_sq fig1Masses 0 1).add hlim_poly
  have hlim_two :
      Tendsto (fun k : ℝ ↦ scaledCurveEnergy fig1Masses 0 1 (chiBranch k) * k ^ 2 +
        H * (1 - 2 * k - k ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    hprod_zero.congr' hprod_eq
  have hEq : H + H = 0 := tendsto_nhds_unique hlim_sum hlim_two
  rw [hH] at hEq
  norm_num at hEq

/-- Disproof of the literal `-(H_{ij}/k^2) * (1 - 2k - k^2 + r(k))` remainder claim under all
standing positive-mass assumptions. -/
theorem criticalCurve_literal_l207_remainder_disproof :
    ¬ (∀ (m : Fin 3 → ℝ), (∀ a, 0 < m a) → ∀ (i j : Fin 3),
      ∃ r : ℝ → ℝ, r =O[𝓝[>] 0] (fun k ↦ k ^ 3) ∧
        ∀ᶠ k in 𝓝[>] 0, scaledCurveEnergy m i j (chiBranch k) =
          -(scaledCriticalEnergy m i j / k ^ 2) * (1 - 2 * k - k ^ 2 + r k)) := by
  intro h
  refine criticalCurve_literal_l207_asymptotic_disproof fun m hm i j ↦ ?_
  obtain ⟨r, hr, heq⟩ := h m hm i j
  have hdiff :
      (fun k : ℝ ↦ scaledCurveEnergy m i j (chiBranch k) -
        (-(scaledCriticalEnergy m i j / k ^ 2) * (1 - 2 * k - k ^ 2))) =ᶠ[𝓝[>] 0]
      (fun k : ℝ ↦ r k * (-(scaledCriticalEnergy m i j) / k ^ 2)) := by
    filter_upwards [heq, self_mem_nhdsWithin] with k hkeq hk
    have hk_ne : k ≠ 0 := ne_of_gt hk
    rw [hkeq]
    field_simp [hk_ne]
    ring
  have hmul := hr.mul (isBigO_refl (fun k : ℝ ↦ -(scaledCriticalEnergy m i j) / k ^ 2) (𝓝[>] 0))
  have hO : (fun k : ℝ ↦ k ^ 3 * (-(scaledCriticalEnergy m i j) / k ^ 2)) =O[𝓝[>] 0]
      (fun k ↦ k) := by
    refine IsBigO.of_bound |scaledCriticalEnergy m i j| ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hsimp : k ^ 3 * (-(scaledCriticalEnergy m i j) / k ^ 2) =
        -(scaledCriticalEnergy m i j) * k := by
      field_simp [hk_ne]
    rw [hsimp, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hk]
  exact (hmul.trans hO).congr' hdiff.symm EventuallyEq.rfl

/-- Right-hand derivative of `k ↦ h(χ(k)) * k^2` at `k = 0⁺` equals `-2 H_{ij}`. -/
theorem hasDerivWithinAt_scaledCurveEnergy_chiBranch_mul_sq (m : Fin 3 → ℝ) (i j : Fin 3) :
    HasDerivWithinAt
      (fun k ↦ if k = 0 then scaledCriticalEnergy m i j else
        scaledCurveEnergy m i j (chiBranch k) * k ^ 2)
      (-2 * scaledCriticalEnergy m i j) (Set.Ici 0) 0 := by
  have hlin : HasDerivAt (fun k : ℝ ↦ 1 - 4 * k) (-4) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) 1).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul 4)
    simpa using h
  have hsqrt : HasDerivAt (fun k : ℝ ↦ Real.sqrt (1 - 4 * k)) (-2) 0 := by
    have h := hlin.sqrt (by norm_num)
    convert h using 1
    norm_num
  have hpoly : HasDerivAt (fun k : ℝ ↦ 1 - 2 * k) (-2) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) 1).fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    simpa using h
  have hrhs : HasDerivAt
      (fun k : ℝ ↦ scaledCriticalEnergy m i j * (1 - 2 * k + Real.sqrt (1 - 4 * k)) / 2)
      (-2 * scaledCriticalEnergy m i j) 0 := by
    have h := ((hpoly.add hsqrt).const_mul (scaledCriticalEnergy m i j)).div_const 2
    convert h using 1
    ring
  refine hrhs.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hmem : Set.Ico (0 : ℝ) (1 / 4) ∈ 𝓝[Set.Ici 0] 0 :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num))
    filter_upwards [hmem] with k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp
      ring
    · have hk_ioc : k ∈ Set.Ioc 0 (1 / 4) := ⟨lt_of_le_of_ne hk.1 (Ne.symm hk0), hk.2.le⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        scaledCurveEnergy_chiBranch_mul_sq m i j hk_ioc]
  · simp
    ring

end Papers.arxiv_2309_14579

end
