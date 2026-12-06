module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2306_14000.MellinAlgebra
public import Papers.arxiv_2306_14000.Operator

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Order.Interval

/-!
# Admissible Scaling Functions and Logarithmic Radon--Nikodym Isomorphism

This module develops the admissibility class `IsAdmissibleScale` for generalized
Hausdorff scaling functions `a : ℝ → ℝ`, establishes a differentiable sufficient criterion
`isAdmissibleScale_of_hasDerivAt` together with concrete linear and nonlinear
instances (`u⁻¹`, `2 / u`, and `u⁻¹ + u⁻¹ ^ 3`), and constructs the weight-preserving
Radon--Nikodym logarithmic pushforward and pullback bijection between weighted Hausdorff kernels
`HasHausdorffWeight K a` and the convolution Banach $\star$-algebra `L1ConvStarAlgebra ℝ`.

## Main declarations

* `IsAdmissibleScale`, `IsAdmissibleScale.pos_of_pos`,
  `IsAdmissibleScale.ae_pos_Ioi`,
  `IsAdmissibleScale.ae_ne_zero`,
  `IsAdmissibleScale.ae_odd`,
  `IsAdmissibleScale.image_Ioi`: repaired admissibility predicate for odd
  scaling functions strictly decreasing from `+∞` to `0` on `(0, ∞)` with mutual absolute
  continuity on `(0, ∞)`.
* `scaleInv`, `scaleInv_pos`,
  `a_scaleInv`, `scaleInv_a`,
  `strictAntiOn_scaleInv`, `continuousOn_scaleInv`,
  `measurable_scaleInv`, `hasDerivAt_scaleInv`:
  continuous strictly decreasing inverse of an admissible scaling function on `(0, ∞)` extended by
  `0` on `(-∞, 0]`.
* `isAdmissibleScale_of_hasDerivAt`, `isAdmissibleScale_inv`,
  `isAdmissibleScale_two_div`,
  `isAdmissibleScale_inv_add_inv_cube`: differentiable sufficient criterion via
  one-dimensional change of variables and concrete admissible scale witnesses.
* `logScaleMap`, `expScaleInv`,
  `logScaleMeasure`, `sigmaFinite_logScaleMeasure`,
  `logScaleMeasure_ac_volume`,
  `volume_ac_logScaleMeasure`: logarithmic pushforward map `log ∘ a`, its
  exponential inverse `scaleInv a ha ∘ exp`, and the σ-finite pushforward measure mutually
  absolutely continuous with Lebesgue measure.
* `pushforwardKernelPos`, `pushforwardKernelNeg`,
  `fourierC₀Angle_pushforwardKernelPos`,
  `fourierC₀Angle_pushforwardKernelNeg`,
  `norm_pushforwardKernelPos`, `norm_pushforwardKernelNeg`,
  `pullbackKernel`, `measurable_pullbackKernel`,
  `hasHausdorffWeight_pullbackKernel`,
  `pushforwardKernelPos_pullbackKernel`,
  `pushforwardKernelNeg_pullbackKernel`,
  `pullbackKernel_pushforwardKernel_ae`,
  `HasHausdorffWeight.comp_neg`,
  `pushforwardKernelPos_add`, `pushforwardKernelPos_smul`,
  `pushforwardKernelNeg_add`, `pushforwardKernelNeg_smul`,
  `pullbackKernel_add`, `pullbackKernel_smul`: Radon--Nikodym
  $L^1$ pushforward and pullback maps between `HasHausdorffWeight K a` and pairs `(kPos, kNeg) :
  L1ConvStarAlgebra ℝ × L1ConvStarAlgebra ℝ`, together with additivity and complex homogeneity.

## Source correspondence

* `main.tex` (`arXiv:2306.14000v1`):
  * Section 1 (lines 116–118): `IsAdmissibleScale`,
    `isAdmissibleScale_of_hasDerivAt`, `isAdmissibleScale_inv`,
    `isAdmissibleScale_two_div`,
    `isAdmissibleScale_inv_add_inv_cube`.
  * Section 2 (Eqs. (2.6)–(2.8), lines 173–179 and 216–221):
    `logScaleMap`, `logScaleMeasure`,
    `pushforwardKernelPos`, `pushforwardKernelNeg`,
    `fourierC₀Angle_pushforwardKernelPos`,
    `fourierC₀Angle_pushforwardKernelNeg`,
    `pullbackKernel`, `pushforwardKernelPos_pullbackKernel`,
    `pushforwardKernelNeg_pullbackKernel`.

## Formalization notes

* Statement discrepancies in `main.tex` (`arXiv:2306.14000v1`):
  1. Section 1 (lines 116–118) assumes only that `a` is odd and monotonically decreasing to `0`
     on `(0, ∞)`, without strict monotonicity, continuity, blow-up at `0⁺`, or mutual absolute
     continuity on `(0, ∞)`. `IsAdmissibleScale` makes these properties
     explicit so the logarithmic pushforward measure is mutually absolutely continuous with Lebesgue
     measure.
  2. Section 2 (lines 173–179 and 216–221) writes `|u|^{is}` in `φ_±(s)` and sets
     `K_±(t) = K(± e^{-t}) e^{-t} / |a(e^{-t})|^{1/2}`. For a general admissible scale `a`, the
     Mellin dilation phase is `|a(u)|^{-is}`, and the corresponding $L^1(\mathbb{R})$ kernels
     `pushforwardKernelPos` and `pushforwardKernelNeg` are constructed via the Radon--Nikodym
     derivative of the logarithmic pushforward measure `(log ∘ a)_*(du|_{(0, ∞)})` with respect
     to Lebesgue measure.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2306_14000

/-! ### Admissible Scaling Functions and Continuous Inverse -/

section AdmissibleScale

/-- Predicate characterizing admissible scaling functions `a : ℝ → ℝ` for one-dimensional
generalized Hausdorff operators: `a` is measurable, odd off `0`, continuous and strictly
decreasing from `+∞` to `0` on `(0, ∞)`, and induces a pushforward measure on `(0, ∞)` mutually
absolutely continuous with Lebesgue measure restricted to `(0, ∞)`. -/
structure IsAdmissibleScale (a : ℝ → ℝ) : Prop where
  /-- Measurability of the scaling function `a`. -/
  measurable : Measurable a
  /-- Oddness away from `0`: `a (-u) = -a u` for `u ≠ 0`. -/
  odd : ∀ u : ℝ, u ≠ 0 → a (-u) = -a u
  /-- Strict antitonicity on `(0, ∞)`. -/
  strictAntiOn : StrictAntiOn a (Set.Ioi 0)
  /-- Continuity on `(0, ∞)`. -/
  continuousOn : ContinuousOn a (Set.Ioi 0)
  /-- Singularity at `0⁺`: `a u → +∞` as `u → 0⁺`. -/
  tendsto_zero_right : Tendsto a (𝓝[>] (0 : ℝ)) atTop
  /-- Decay at `+∞`: `a u → 0` as `u → +∞`. -/
  tendsto_atTop : Tendsto a atTop (𝓝 0)
  /-- Forward Lusin-(N) property on `(0, ∞)`. -/
  ac_map : Measure.map a (volume.restrict (Set.Ioi 0)) ≪ volume.restrict (Set.Ioi 0)
  /-- Reverse Lusin-(N) property on `(0, ∞)`. -/
  ac_vol : volume.restrict (Set.Ioi 0) ≪ Measure.map a (volume.restrict (Set.Ioi 0))

private theorem pos_of_pos_core {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (htInf : Tendsto a atTop (𝓝 0)) {u : ℝ} (hu : 0 < u) : 0 < a u := by
  have hy : u + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have hlt : a (u + 1) < a u := hanti hu hy (by linarith)
  have hle : 0 ≤ a (u + 1) := by
    refine le_of_tendsto htInf (eventually_atTop.2 ⟨u + 1, fun z hz ↦ ?_⟩)
    have hz_mem : z ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (lt_of_lt_of_le (by linarith) hz)
    exact hanti.antitoneOn hy hz_mem hz
  exact hle.trans_lt hlt

private theorem image_Ioi_core {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0)) (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop)
    (htInf : Tendsto a atTop (𝓝 0)) : a '' Set.Ioi 0 = Set.Ioi 0 :=
  hcont.image_Ioi_eq_Ioi_of_tendsto (fun _ hu ↦ pos_of_pos_core hanti htInf hu) htInf ht0

private noncomputable def scaleInvCore (a : ℝ → ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (Function.invFunOn a (Set.Ioi (0 : ℝ)))

private theorem scaleInvCore_of_nonpos (a : ℝ → ℝ) {y : ℝ} (hy : y ≤ 0) :
    scaleInvCore a y = 0 :=
  Set.indicator_of_notMem (not_lt.2 hy) _

private theorem scaleInvCore_pos_and_apply {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0)) (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop)
    (htInf : Tendsto a atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    0 < scaleInvCore a y ∧ a (scaleInvCore a y) = y := by
  have himg : a '' Set.Ioi 0 = Set.Ioi 0 := image_Ioi_core hanti hcont ht0 htInf
  have hy_img : y ∈ a '' Set.Ioi 0 := by rw [himg]; exact hy
  rw [scaleInvCore, Set.indicator_of_mem (Set.mem_Ioi.2 hy)]
  exact Function.invFunOn_pos hy_img

private theorem scaleInvCore_apply_a {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (htInf : Tendsto a atTop (𝓝 0)) {u : ℝ} (hu : 0 < u) :
    scaleInvCore a (a u) = u := by
  have hau : 0 < a u := pos_of_pos_core hanti htInf hu
  rw [scaleInvCore, Set.indicator_of_mem hau]
  exact hanti.injOn.leftInvOn_invFunOn hu

private theorem strictAntiOn_scaleInvCore {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0)) (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop)
    (htInf : Tendsto a atTop (𝓝 0)) : StrictAntiOn (scaleInvCore a) (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨hb₁, ha₁⟩ := scaleInvCore_pos_and_apply hanti hcont ht0 htInf hy₁
  obtain ⟨hb₂, ha₂⟩ := scaleInvCore_pos_and_apply hanti hcont ht0 htInf hy₂
  by_contra hle
  rw [not_lt] at hle
  have hge : a (scaleInvCore a y₂) ≤ a (scaleInvCore a y₁) :=
    hanti.antitoneOn hb₁ hb₂ hle
  rw [ha₁, ha₂] at hge
  exact not_lt.2 hge hlt

private theorem scaleInvCore_image_Ioi {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0)) (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop)
    (htInf : Tendsto a atTop (𝓝 0)) : scaleInvCore a '' Set.Ioi 0 = Set.Ioi 0 := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (scaleInvCore_pos_and_apply hanti hcont ht0 htInf hy).1
  · intro hu
    exact ⟨a u, pos_of_pos_core hanti htInf hu, scaleInvCore_apply_a hanti htInf hu⟩

private theorem continuousAt_scaleInvCore {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0)) (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop)
    (htInf : Tendsto a atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (scaleInvCore a) y := by
  have hb_anti := strictAntiOn_scaleInvCore hanti hcont ht0 htInf
  have hneg_mono : StrictMonoOn (fun z : ℝ ↦ -scaleInvCore a z) (Set.Ioi 0) :=
    fun z₁ hz₁ z₂ hz₂ hlt ↦ neg_lt_neg (hb_anti hz₁ hz₂ hlt)
  have hb_img : scaleInvCore a '' Set.Ioi 0 = Set.Ioi 0 :=
    scaleInvCore_image_Ioi hanti hcont ht0 htInf
  have hneg_img : (fun z : ℝ ↦ -scaleInvCore a z) '' Set.Ioi 0 = Set.Iio 0 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact neg_lt_zero.2 (scaleInvCore_pos_and_apply hanti hcont ht0 htInf hz).1
    · intro hx
      have hmx : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.2 hx
      rw [← hb_img] at hmx
      rcases hmx with ⟨z, hz, hzx⟩
      exact ⟨z, hz, by dsimp only; rw [hzx, neg_neg]⟩
  have hneg_cont : ContinuousAt (fun z : ℝ ↦ -scaleInvCore a z) y := by
    refine hneg_mono.continuousAt_of_image_mem_nhds (isOpen_Ioi.mem_nhds hy) ?_
    rw [hneg_img]
    exact isOpen_Iio.mem_nhds
      (neg_lt_zero.2 (scaleInvCore_pos_and_apply hanti hcont ht0 htInf hy).1)
  have hneg_eq : (fun z : ℝ ↦ - -scaleInvCore a z) = scaleInvCore a :=
    funext fun z ↦ neg_neg _
  exact hneg_eq ▸ hneg_cont.neg

private theorem continuousOn_scaleInvCore {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0)) (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop)
    (htInf : Tendsto a atTop (𝓝 0)) : ContinuousOn (scaleInvCore a) (Set.Ioi 0) :=
  fun _ hy ↦ (continuousAt_scaleInvCore hanti hcont ht0 htInf hy).continuousWithinAt

private theorem measurable_scaleInvCore {a : ℝ → ℝ} (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0)) (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop)
    (htInf : Tendsto a atTop (𝓝 0)) : Measurable (scaleInvCore a) := by
  have hpw : (Set.Ioi (0 : ℝ)).piecewise (scaleInvCore a) 0 = scaleInvCore a := by
    ext y
    by_cases hy : y ∈ Set.Ioi (0 : ℝ)
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply,
        scaleInvCore_of_nonpos a (not_lt.1 hy)]
  rw [← hpw]
  exact ContinuousOn.measurable_piecewise
    (continuousOn_scaleInvCore hanti hcont ht0 htInf) continuous_zero.continuousOn
    measurableSet_Ioi

/-- Positivity of an admissible scaling function on `(0, ∞)`. -/
theorem IsAdmissibleScale.pos_of_pos {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {u : ℝ}
    (hu : 0 < u) : 0 < a u :=
  pos_of_pos_core ha.strictAntiOn ha.tendsto_atTop hu

/-- Negativity of an admissible scaling function on `(-∞, 0)`. -/
theorem IsAdmissibleScale.neg_of_neg {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {u : ℝ}
    (hu : u < 0) : a u < 0 := by
  have hpos : 0 < a (-u) := ha.pos_of_pos (neg_pos.2 hu)
  have hodd := ha.odd (-u) (neg_ne_zero.2 hu.ne)
  rw [neg_neg] at hodd
  linarith

/-- Nonvanishing of an admissible scaling function away from `0`. -/
theorem IsAdmissibleScale.ne_zero_of_ne_zero {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {u : ℝ}
    (hu : u ≠ 0) : a u ≠ 0 := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact (ha.neg_of_neg hlt).ne
  · exact (ha.pos_of_pos hgt).ne'

/-- Symmetry of the absolute value `|a (-u)| = |a u|` away from `0`. -/
theorem IsAdmissibleScale.abs_neg {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {u : ℝ}
    (hu : u ≠ 0) : |a (-u)| = |a u| := by
  rw [ha.odd u hu, _root_.abs_neg]

/-- Almost-everywhere positivity of an admissible scaling function on `(0, ∞)`. -/
theorem IsAdmissibleScale.ae_pos_Ioi {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact ha.pos_of_pos hu

/-- Almost-everywhere nonvanishing of an admissible scaling function on `ℝ`. -/
theorem IsAdmissibleScale.ae_ne_zero {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    ∀ᵐ u ∂volume, a u ≠ 0 := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [hne] with u hu
  exact ha.ne_zero_of_ne_zero hu

/-- Almost-everywhere oddness of an admissible scaling function on `ℝ`. -/
theorem IsAdmissibleScale.ae_odd {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    ∀ᵐ u ∂volume, a (-u) = -a u := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [hne] with u hu
  exact ha.odd u hu

/-- An admissible scaling function maps `(0, ∞)` bijectively onto `(0, ∞)`. -/
theorem IsAdmissibleScale.image_Ioi {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    a '' Set.Ioi 0 = Set.Ioi 0 :=
  image_Ioi_core ha.strictAntiOn ha.continuousOn ha.tendsto_zero_right ha.tendsto_atTop

/-- The inverse of an admissible scaling function `a` on `(0, ∞)`, extended by `0` on
`(-∞, 0]`. -/
def scaleInv (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) : ℝ → ℝ :=
  scaleInvCore a

/-- Definitional unfolding of `scaleInv`. -/
theorem scaleInv_def (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) :
    scaleInv a _ha = Set.indicator (Set.Ioi (0 : ℝ)) (Function.invFunOn a (Set.Ioi (0 : ℝ))) :=
  (rfl)

/-- `scaleInv a _ha` vanishes on `(-∞, 0]`. -/
theorem scaleInv_of_nonpos (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) {y : ℝ} (hy : y ≤ 0) :
    scaleInv a _ha y = 0 :=
  scaleInvCore_of_nonpos a hy

/-- `scaleInv a ha` maps `(0, ∞)` into `(0, ∞)`. -/
theorem scaleInv_pos (a : ℝ → ℝ) (ha : IsAdmissibleScale a) {y : ℝ} (hy : 0 < y) :
    0 < scaleInv a ha y :=
  (scaleInvCore_pos_and_apply ha.strictAntiOn ha.continuousOn ha.tendsto_zero_right
    ha.tendsto_atTop hy).1

/-- Right-inverse identity `a (scaleInv a ha y) = y` for `y > 0`. -/
theorem a_scaleInv (a : ℝ → ℝ) (ha : IsAdmissibleScale a) {y : ℝ} (hy : 0 < y) :
    a (scaleInv a ha y) = y :=
  (scaleInvCore_pos_and_apply ha.strictAntiOn ha.continuousOn ha.tendsto_zero_right
    ha.tendsto_atTop hy).2

/-- Left-inverse identity `scaleInv a ha (a u) = u` for `u > 0`. -/
theorem scaleInv_a (a : ℝ → ℝ) (ha : IsAdmissibleScale a) {u : ℝ} (hu : 0 < u) :
    scaleInv a ha (a u) = u :=
  scaleInvCore_apply_a ha.strictAntiOn ha.tendsto_atTop hu

/-- `scaleInv a ha` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_scaleInv (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    StrictAntiOn (scaleInv a ha) (Set.Ioi 0) :=
  strictAntiOn_scaleInvCore ha.strictAntiOn ha.continuousOn ha.tendsto_zero_right
    ha.tendsto_atTop

/-- `scaleInv a ha` is continuous on `(0, ∞)`. -/
theorem continuousOn_scaleInv (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    ContinuousOn (scaleInv a ha) (Set.Ioi 0) :=
  continuousOn_scaleInvCore ha.strictAntiOn ha.continuousOn ha.tendsto_zero_right
    ha.tendsto_atTop

/-- `scaleInv a ha` is continuous at every `y > 0`. -/
theorem continuousAt_scaleInv (a : ℝ → ℝ) (ha : IsAdmissibleScale a) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (scaleInv a ha) y :=
  continuousAt_scaleInvCore ha.strictAntiOn ha.continuousOn ha.tendsto_zero_right
    ha.tendsto_atTop hy

/-- Borel measurability of `scaleInv a ha`. -/
theorem measurable_scaleInv (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    Measurable (scaleInv a ha) :=
  measurable_scaleInvCore ha.strictAntiOn ha.continuousOn ha.tendsto_zero_right
    ha.tendsto_atTop

/-- `scaleInv a ha` maps `(0, ∞)` onto `(0, ∞)`. -/
theorem scaleInv_image_Ioi (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    scaleInv a ha '' Set.Ioi 0 = Set.Ioi 0 :=
  scaleInvCore_image_Ioi ha.strictAntiOn ha.continuousOn ha.tendsto_zero_right
    ha.tendsto_atTop

/-- Derivative of `scaleInv a ha` at `y > 0` when `a` has nonzero derivative `a'` at
`scaleInv a ha y`. -/
theorem hasDerivAt_scaleInv (a : ℝ → ℝ) (ha : IsAdmissibleScale a) {y a' : ℝ} (hy : 0 < y)
    (hderiv : HasDerivAt a a' (scaleInv a ha y)) (ha' : a' ≠ 0) :
    HasDerivAt (scaleInv a ha) a'⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_scaleInv a ha hy) hderiv ha' ?_
  filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
  exact a_scaleInv a ha hz

end AdmissibleScale

/-! ### Differentiable Sufficient Criterion and Concrete Admissible Scales -/

section SufficientCriterionAndExamples

/-- **Differentiable sufficient criterion for `IsAdmissibleScale`**: if `a : ℝ → ℝ` is
measurable, odd off `0`, continuous and strictly decreasing from `+∞` to `0` on `(0, ∞)`, and
has a strictly negative derivative at every point of `(0, ∞)`, then `a` is an admissible
scaling function. -/
theorem isAdmissibleScale_of_hasDerivAt (a : ℝ → ℝ)
    (hmeas : Measurable a)
    (hodd : ∀ u : ℝ, u ≠ 0 → a (-u) = -a u)
    (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0))
    (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop)
    (htInf : Tendsto a atTop (𝓝 0))
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), ∃ a' : ℝ, HasDerivAt a a' u ∧ a' < 0) :
    IsAdmissibleScale a := by
  let b : ℝ → ℝ := scaleInvCore a
  have hb_meas : Measurable b := measurable_scaleInvCore hanti hcont ht0 htInf
  have hb_pos : ∀ y ∈ Set.Ioi (0 : ℝ), b y ∈ Set.Ioi (0 : ℝ) := fun y hy ↦
    (scaleInvCore_pos_and_apply hanti hcont ht0 htInf hy).1
  have hba : ∀ u ∈ Set.Ioi (0 : ℝ), b (a u) = u := fun u hu ↦
    scaleInvCore_apply_a hanti htInf hu
  have himg : a '' Set.Ioi 0 = Set.Ioi 0 := image_Ioi_core hanti hcont ht0 htInf
  have hderiv_spec : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt a (deriv a u) u ∧ deriv a u < 0 := by
    intro u hu
    obtain ⟨a', ha', ha'neg⟩ := hderiv u hu
    rw [ha'.deriv]
    exact ⟨ha', ha'neg⟩
  let w : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |(deriv a (b y))⁻¹|
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((measurable_deriv a).comp hb_meas).inv)
  have hcov : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun u ↦
      ENNReal.ofReal |deriv a u| * w (a u)).map a =
      (volume.restrict (a '' Set.Ioi 0)).withDensity w :=
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi
      (fun u hu ↦ (hderiv_spec u hu).1.hasDerivWithinAt) hanti.injOn
  have hweight_one : (fun u : ℝ ↦ ENNReal.ofReal |deriv a u| * w (a u)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hne : deriv a u ≠ 0 := (hderiv_spec u hu).2.ne
    dsimp only [w, Pi.one_apply]
    rw [hba u hu, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.2 hne), ENNReal.ofReal_one]
  have hmap_eq : Measure.map a (volume.restrict (Set.Ioi 0)) =
      (volume.restrict (Set.Ioi 0)).withDensity w := by
    rw [withDensity_congr_ae hweight_one, withDensity_one, himg] at hcov
    exact hcov
  have hac_map : Measure.map a (volume.restrict (Set.Ioi 0)) ≪ volume.restrict (Set.Ioi 0) := by
    rw [hmap_eq]
    exact withDensity_absolutelyContinuous _ _
  have hw_ne_zero : ∀ᵐ y ∂volume.restrict (Set.Ioi (0 : ℝ)), w y ≠ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hneg : deriv a (b y) < 0 := (hderiv_spec (b y) (hb_pos y hy)).2
    have hpos : 0 < |(deriv a (b y))⁻¹| := abs_pos.2 (inv_ne_zero hneg.ne)
    exact (ENNReal.ofReal_pos.2 hpos).ne'
  have hac_vol : volume.restrict (Set.Ioi 0) ≪ Measure.map a (volume.restrict (Set.Ioi 0)) := by
    rw [hmap_eq]
    exact withDensity_absolutelyContinuous' hw_meas.aemeasurable hw_ne_zero
  exact ⟨hmeas, hodd, hanti, hcont, ht0, htInf, hac_map, hac_vol⟩

/-- The classical reciprocal scale `u ↦ u⁻¹` is an admissible scaling function. -/
theorem isAdmissibleScale_inv : IsAdmissibleScale (fun u : ℝ ↦ u⁻¹) := by
  refine isAdmissibleScale_of_hasDerivAt (fun u : ℝ ↦ u⁻¹) measurable_inv
    (fun u _ ↦ inv_neg) ?_ ?_ tendsto_inv_nhdsGT_zero tendsto_inv_atTop_zero ?_
  · intro x hx y hy hxy
    exact inv_strictAnti₀ hx hxy
  · exact continuousOn_inv₀.mono (fun _ hu ↦ ne_of_gt hu)
  · intro u hu
    refine ⟨-(u ^ 2)⁻¹, hasDerivAt_inv (ne_of_gt hu), ?_⟩
    have hpos : 0 < (u ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_pos hu)
    linarith

/-- The rescaled reciprocal `u ↦ 2 / u` is an admissible scaling function. -/
theorem isAdmissibleScale_two_div : IsAdmissibleScale (fun u : ℝ ↦ 2 / u) := by
  have hfun : (fun u : ℝ ↦ 2 / u) = fun u : ℝ ↦ 2 * u⁻¹ := by
    ext u
    rw [div_eq_mul_inv]
  refine isAdmissibleScale_of_hasDerivAt (fun u : ℝ ↦ 2 / u)
    (measurable_const.div measurable_id) (fun u _ ↦ div_neg (2 : ℝ)) ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    exact div_lt_div_of_pos_left (by positivity) hx hxy
  · exact continuousOn_const.div continuousOn_id (fun _ hu ↦ ne_of_gt hu)
  · rw [hfun]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  · rw [hfun]
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  · intro u hu
    refine ⟨2 * -(u ^ 2)⁻¹, ?_, ?_⟩
    · simpa only [hfun] using (hasDerivAt_inv (ne_of_gt hu)).const_mul (2 : ℝ)
    · have hpos : 0 < (u ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_pos hu)
      linarith

/-- The nonlinear scale `u ↦ u⁻¹ + u⁻¹ ^ 3` is an admissible scaling function. -/
theorem isAdmissibleScale_inv_add_inv_cube :
    IsAdmissibleScale (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) := by
  refine isAdmissibleScale_of_hasDerivAt (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3)
    (measurable_inv.add (measurable_inv.pow_const 3)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u _
    rw [inv_neg]
    ring
  · intro x hx y hy hxy
    have h1 : y⁻¹ < x⁻¹ := inv_strictAnti₀ hx hxy
    have h3 : y⁻¹ ^ 3 < x⁻¹ ^ 3 := pow_lt_pow_left₀ h1 (inv_nonneg.2 hy.le) (by norm_num)
    exact add_lt_add h1 h3
  · have hinv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.Ioi 0) :=
      continuousOn_inv₀.mono (fun _ hu ↦ ne_of_gt hu)
    exact hinv.add (hinv.pow 3)
  · refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact le_add_of_nonneg_right (pow_nonneg (inv_nonneg.2 (le_of_lt hu)) 3)
  · simpa only [pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).add ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3)
  · intro u hu
    have hdu := hasDerivAt_inv (ne_of_gt hu)
    refine ⟨-(u ^ 2)⁻¹ + 3 * u⁻¹ ^ 2 * -(u ^ 2)⁻¹, hdu.add (hdu.pow 3), ?_⟩
    have hpos1 : 0 < (u ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_pos hu)
    have hnonneg : 0 ≤ 3 * u⁻¹ ^ 2 * (u ^ 2)⁻¹ := by positivity
    linarith

end SufficientCriterionAndExamples

/-! ### Logarithmic Pushforward, Radon--Nikodym Bijection, and Algebra Maps -/

section LogPushforward

/-- Logarithmic scale change `logScaleMap a u = Real.log (a u)`. -/
def logScaleMap (a : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.log (a u)

/-- Definitional unfolding of `logScaleMap`. -/
theorem logScaleMap_def (a : ℝ → ℝ) (u : ℝ) :
    logScaleMap a u = Real.log (a u) :=
  (rfl)

/-- Measurability of `logScaleMap a` for an admissible scaling function `a`. -/
theorem measurable_logScaleMap {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    Measurable (logScaleMap a) :=
  Real.measurable_log.comp ha.measurable

/-- Exponential inverse of `logScaleMap a`: `expScaleInv a ha t = scaleInv a ha (Real.exp t)`. -/
def expScaleInv (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (t : ℝ) : ℝ :=
  scaleInv a ha (Real.exp t)

/-- Definitional unfolding of `expScaleInv`. -/
theorem expScaleInv_def (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) (t : ℝ) :
    expScaleInv a _ha t = scaleInv a _ha (Real.exp t) :=
  (rfl)

/-- `expScaleInv a ha` takes strictly positive values everywhere on `ℝ`. -/
theorem expScaleInv_pos {a : ℝ → ℝ} (ha : IsAdmissibleScale a) (t : ℝ) :
    0 < expScaleInv a ha t :=
  scaleInv_pos a ha (Real.exp_pos t)

/-- `a (expScaleInv a ha t) = Real.exp t` for all `t : ℝ`. -/
theorem a_expScaleInv {a : ℝ → ℝ} (ha : IsAdmissibleScale a) (t : ℝ) :
    a (expScaleInv a ha t) = Real.exp t :=
  a_scaleInv a ha (Real.exp_pos t)

/-- Right-inverse identity `logScaleMap a (expScaleInv a ha t) = t` for all `t : ℝ`. -/
theorem logScaleMap_expScaleInv {a : ℝ → ℝ} (ha : IsAdmissibleScale a) (t : ℝ) :
    logScaleMap a (expScaleInv a ha t) = t := by
  rw [logScaleMap_def, a_expScaleInv ha t, Real.log_exp]

/-- Left-inverse identity `expScaleInv a ha (logScaleMap a u) = u` for `u > 0`. -/
theorem expScaleInv_logScaleMap {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {u : ℝ} (hu : 0 < u) :
    expScaleInv a ha (logScaleMap a u) = u := by
  rw [expScaleInv_def, logScaleMap_def, Real.exp_log (ha.pos_of_pos hu), scaleInv_a a ha hu]

/-- `expScaleInv a ha` is strictly decreasing on `ℝ`. -/
theorem strictAnti_expScaleInv {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    StrictAnti (expScaleInv a ha) := fun _ _ hlt ↦
  strictAntiOn_scaleInv a ha (Real.exp_pos _) (Real.exp_pos _) (Real.exp_lt_exp.2 hlt)

/-- Continuity of `expScaleInv a ha` on `ℝ`. -/
theorem continuous_expScaleInv {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    Continuous (expScaleInv a ha) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (continuousAt_scaleInv a ha (Real.exp_pos t)).comp Real.continuous_exp.continuousAt

/-- Measurability of `expScaleInv a ha` on `ℝ`. -/
theorem measurable_expScaleInv {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    Measurable (expScaleInv a ha) :=
  (continuous_expScaleInv ha).measurable

/-- Range of `expScaleInv a ha` equals `(0, ∞)`. -/
theorem range_expScaleInv {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    Set.range (expScaleInv a ha) = Set.Ioi 0 := by
  ext u
  constructor
  · rintro ⟨t, rfl⟩
    exact expScaleInv_pos ha t
  · intro hu
    exact ⟨logScaleMap a u, expScaleInv_logScaleMap ha hu⟩

/-- Pushforward of Lebesgue measure on `(0, ∞)` under `logScaleMap a`. -/
def logScaleMeasure (a : ℝ → ℝ) : Measure ℝ :=
  Measure.map (logScaleMap a) (volume.restrict (Set.Ioi 0))

/-- Definitional unfolding of `logScaleMeasure`. -/
theorem logScaleMeasure_def (a : ℝ → ℝ) :
    logScaleMeasure a = Measure.map (logScaleMap a) (volume.restrict (Set.Ioi 0)) :=
  (rfl)

private theorem preimage_Icc_logScaleMap {a : ℝ → ℝ} (ha : IsAdmissibleScale a) (r₁ r₂ : ℝ) :
    Set.Ioi (0 : ℝ) ∩ logScaleMap a ⁻¹' Set.Icc r₁ r₂ =
      Set.Icc (expScaleInv a ha r₂) (expScaleInv a ha r₁) := by
  ext u
  constructor
  · rintro ⟨hu, h1, h2⟩
    have hau : 0 < a u := ha.pos_of_pos hu
    rw [logScaleMap_def] at h1 h2
    have he1 : Real.exp r₁ ≤ a u := (Real.le_log_iff_exp_le hau).1 h1
    have he2 : a u ≤ Real.exp r₂ := (Real.log_le_iff_le_exp hau).1 h2
    rw [← a_expScaleInv ha r₁] at he1
    rw [← a_expScaleInv ha r₂] at he2
    exact ⟨not_lt.1 fun h ↦ not_le.2 (ha.strictAntiOn hu (expScaleInv_pos ha r₂) h) he2,
      not_lt.1 fun h ↦ not_le.2 (ha.strictAntiOn (expScaleInv_pos ha r₁) hu h) he1⟩
  · rintro ⟨h1, h2⟩
    have hu : 0 < u := (expScaleInv_pos ha r₂).trans_le h1
    have ha1 : a u ≤ Real.exp r₂ := by
      rw [← a_expScaleInv ha r₂]
      exact ha.strictAntiOn.antitoneOn (expScaleInv_pos ha r₂) hu h1
    have ha2 : Real.exp r₁ ≤ a u := by
      rw [← a_expScaleInv ha r₁]
      exact ha.strictAntiOn.antitoneOn hu (expScaleInv_pos ha r₁) h2
    exact ⟨hu, (Real.le_log_iff_exp_le (ha.pos_of_pos hu)).2 ha2,
      (Real.log_le_iff_le_exp (ha.pos_of_pos hu)).2 ha1⟩

/-- The logarithmic pushforward measure `logScaleMeasure a` is σ-finite. -/
theorem sigmaFinite_logScaleMeasure {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    SigmaFinite (logScaleMeasure a) := by
  refine ⟨⟨⟨fun n : ℕ ↦ Set.Icc (-(n : ℝ)) (n : ℝ), fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [logScaleMeasure_def, Measure.map_apply (measurable_logScaleMap ha) measurableSet_Icc,
      Measure.restrict_apply ((measurable_logScaleMap ha) measurableSet_Icc),
      inter_comm, preimage_Icc_logScaleMap ha]
    exact measure_Icc_lt_top
  · rw [Set.iUnion_eq_univ_iff]
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    exact ⟨n, abs_le.1 hn⟩

private theorem map_log_restrict_Ioi :
    Measure.map Real.log (volume.restrict (Set.Ioi (0 : ℝ))) =
      (volume : Measure ℝ).withDensity (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) := by
  have hcov := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) measurableSet_Ioi
    (fun u hu ↦ (Real.hasDerivAt_log (ne_of_gt hu)).hasDerivWithinAt) Real.log_injOn_pos
  have himg : Real.log '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext t
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨Real.exp t, Real.exp_pos t, Real.log_exp t⟩⟩
  have hw : (fun u : ℝ ↦ ENNReal.ofReal |u⁻¹| * ENNReal.ofReal (Real.exp (Real.log u))) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    simp only [Pi.one_apply, abs_of_pos (inv_pos.2 hu'), Real.exp_log hu',
      ← ENNReal.ofReal_mul (inv_nonneg.2 hu'.le), inv_mul_cancel₀ hu'.ne', ENNReal.ofReal_one]
  rwa [withDensity_congr_ae hw, withDensity_one, himg, Measure.restrict_univ] at hcov

/-- `logScaleMeasure a` is absolutely continuous with respect to Lebesgue measure on `ℝ`. -/
theorem logScaleMeasure_ac_volume {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    logScaleMeasure a ≪ (volume : Measure ℝ) := by
  have hmap : logScaleMeasure a =
      (Measure.map a (volume.restrict (Set.Ioi 0))).map Real.log := by
    rw [logScaleMeasure_def, Measure.map_map Real.measurable_log ha.measurable]
    rfl
  rw [hmap]
  refine (ha.ac_map.map Real.measurable_log).trans ?_
  rw [map_log_restrict_Ioi]
  exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure on `ℝ` is absolutely continuous with respect to `logScaleMeasure a`. -/
theorem volume_ac_logScaleMeasure {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    (volume : Measure ℝ) ≪ logScaleMeasure a := by
  have hmap : logScaleMeasure a =
      (Measure.map a (volume.restrict (Set.Ioi 0))).map Real.log := by
    rw [logScaleMeasure_def, Measure.map_map Real.measurable_log ha.measurable]
    rfl
  have hvol_wd : (volume : Measure ℝ) ≪
      (volume : Measure ℝ).withDensity (fun t : ℝ ↦ ENNReal.ofReal (Real.exp t)) :=
    withDensity_absolutelyContinuous' Real.continuous_exp.measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun t ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos t)).ne')
  rw [hmap]
  refine hvol_wd.trans ?_
  rw [← map_log_restrict_Ioi]
  exact ha.ac_vol.map Real.measurable_log

private def logScaleWeight (a : ℝ → ℝ) : ℝ → ℝ≥0∞ :=
  (logScaleMeasure a).rnDeriv (volume : Measure ℝ)

private def invLogScaleWeight (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Set.indicator {s : ℝ | 0 < logScaleWeight a s ∧ logScaleWeight a s < ∞}
    (fun s ↦ ((logScaleWeight a s).toReal)⁻¹) t

private theorem measurable_logScaleWeight (a : ℝ → ℝ) : Measurable (logScaleWeight a) :=
  Measure.measurable_rnDeriv _ _

private theorem measurable_invLogScaleWeight (a : ℝ → ℝ) : Measurable (invLogScaleWeight a) := by
  have hm := measurable_logScaleWeight a
  have hs : MeasurableSet {s : ℝ | 0 < logScaleWeight a s ∧ logScaleWeight a s < ∞} :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  exact (hm.ennreal_toReal.inv).indicator hs

private theorem ae_logScaleWeight_pos_and_lt_top {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    ∀ᵐ t ∂volume, 0 < logScaleWeight a t ∧ logScaleWeight a t < ∞ := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure ha
  exact (Measure.rnDeriv_pos' (volume_ac_logScaleMeasure ha)).and (Measure.rnDeriv_lt_top _ _)

private theorem ae_invLogScaleWeight_mul {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    ∀ᵐ t ∂volume, 0 < (logScaleWeight a t).toReal ∧
      invLogScaleWeight a t = ((logScaleWeight a t).toReal)⁻¹ ∧
      (logScaleWeight a t).toReal * invLogScaleWeight a t = 1 := by
  filter_upwards [ae_logScaleWeight_pos_and_lt_top ha] with t ⟨ht0, htTop⟩
  have hpos : 0 < (logScaleWeight a t).toReal := ENNReal.toReal_pos ht0.ne' htTop.ne
  have ht_mem : t ∈ {s : ℝ | 0 < logScaleWeight a s ∧ logScaleWeight a s < ∞} := ⟨ht0, htTop⟩
  have hind : invLogScaleWeight a t = ((logScaleWeight a t).toReal)⁻¹ := by
    rw [invLogScaleWeight, Set.indicator_of_mem ht_mem]
  exact ⟨hpos, hind, by rw [hind, mul_inv_cancel₀ hpos.ne']⟩

private theorem ae_eq_comp_logScaleMap {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), P (logScaleMap a u) := by
  have h1 : ∀ᵐ t ∂logScaleMeasure a, P t := (logScaleMeasure_ac_volume ha).ae_le hP
  exact ae_of_ae_map (measurable_logScaleMap ha).aemeasurable h1

private theorem ae_eq_comp_expScaleInv {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {P : ℝ → Prop}
    (hP : ∀ᵐ u ∂volume, P u) : ∀ᵐ t ∂volume, P (expScaleInv a ha t) := by
  have hIoi : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), P u := ae_restrict_of_ae hP
  have hmap : Measure.map (expScaleInv a ha) (logScaleMeasure a) =
      volume.restrict (Set.Ioi (0 : ℝ)) := by
    rw [logScaleMeasure_def, Measure.map_map (measurable_expScaleInv ha)
      (measurable_logScaleMap ha)]
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact expScaleInv_logScaleMap ha hu
  have h1 : ∀ᵐ t ∂logScaleMeasure a, P (expScaleInv a ha t) :=
    ae_of_ae_map (measurable_expScaleInv ha).aemeasurable (hmap ▸ hIoi)
  exact (volume_ac_logScaleMeasure ha).ae_le h1

/-- Reflection invariance of `HasHausdorffWeight`: if `K` has the Hausdorff weight condition for
an admissible scaling function `a`, then so does `u ↦ K (-u)`. -/
theorem HasHausdorffWeight.comp_neg {K : ℝ → ℂ} {a : ℝ → ℝ} (hK : HasHausdorffWeight K a)
    (ha : IsAdmissibleScale a) : HasHausdorffWeight (fun u : ℝ ↦ K (-u)) a := by
  rw [hasHausdorffWeight_def] at hK ⊢
  have hcomp : Integrable (fun u : ℝ ↦ K (-u) / ((Real.sqrt |a (-u)| : ℝ) : ℂ)) volume :=
    hK.comp_neg
  refine hcomp.congr ?_
  filter_upwards [ha.ae_odd] with u hu
  rw [hu, _root_.abs_neg]

private def pushforwardFunPos (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ) (t : ℝ) : ℂ :=
  (logScaleWeight a t).toReal •
    (K (expScaleInv a ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ))

private theorem integrable_pushforwardFunPos {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {K : ℝ → ℂ}
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    Integrable (pushforwardFunPos a ha K) volume := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure ha
  have hIoi : Integrable (fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (volume.restrict (Set.Ioi 0)) :=
    ((hasHausdorffWeight_def K a).1 hK_int).restrict
  let F : ℝ → ℂ := fun t ↦ K (expScaleInv a ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ)
  have hF_meas : Measurable F := (hK.comp (measurable_expScaleInv ha)).div
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp Real.continuous_exp.measurable))
  have hF_comp : (F ∘ logScaleMap a) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun u : ℝ ↦ K u / ((Real.sqrt |a u| : ℝ) : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hau : 0 < a u := ha.pos_of_pos hu
    dsimp only [F, Function.comp_apply]
    rw [expScaleInv_logScaleMap ha hu, logScaleMap_def, Real.exp_log hau, abs_of_pos hau]
  have hF_int : Integrable F (logScaleMeasure a) := by
    rw [logScaleMeasure_def, integrable_map_measure hF_meas.aestronglyMeasurable
      (measurable_logScaleMap ha).aemeasurable]
    exact hIoi.congr hF_comp.symm
  exact (integrable_rnDeriv_smul_iff (logScaleMeasure_ac_volume ha)).2 hF_int

/-- Pushforward of the positive half-line part of a Hausdorff kernel `K` into `L1ConvStarAlgebra ℝ`
via the logarithmic change of variables `t = log (a u)` and Radon--Nikodym density. -/
def pushforwardKernelPos (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) : L1ConvStarAlgebra ℝ :=
  L1ConvStarAlgebra.ofIntegrable (pushforwardFunPos a ha K)
    (integrable_pushforwardFunPos ha hK hK_int)

/-- Pushforward of the negative half-line part of a Hausdorff kernel `K` into `L1ConvStarAlgebra ℝ`,
defined by applying `pushforwardKernelPos` to `u ↦ K (-u)`. -/
def pushforwardKernelNeg (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) : L1ConvStarAlgebra ℝ :=
  pushforwardKernelPos a ha (fun u ↦ K (-u)) (hK.comp measurable_neg) (hK_int.comp_neg ha)

/-- Almost-everywhere representative of `pushforwardKernelPos a ha K hK hK_int`. -/
theorem coeFn_pushforwardKernelPos (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    ((pushforwardKernelPos a _ha K hK hK_int).ofConv : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((logScaleMeasure a).rnDeriv volume t).toReal •
        (K (expScaleInv a _ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ)) :=
  L1ConvStarAlgebra.coeFn_ofIntegrable _ _

/-- Almost-everywhere representative of `pushforwardKernelNeg a _ha K hK hK_int`. -/
theorem coeFn_pushforwardKernelNeg (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) (K : ℝ → ℂ)
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    ((pushforwardKernelNeg a _ha K hK hK_int).ofConv : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ ((logScaleMeasure a).rnDeriv volume t).toReal •
        (K (-expScaleInv a _ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ)) :=
  L1ConvStarAlgebra.coeFn_ofIntegrable _ _

private theorem exp_neg_mul_I_logScaleMap {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {u : ℝ} (hu : 0 < u) (s : ℝ) :
    Complex.exp (-(s * logScaleMap a u : ℂ) * Complex.I) =
      ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  have hau : 0 < a u := ha.pos_of_pos hu
  have hau_c : (a u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hau.ne'
  rw [abs_of_pos hau, Complex.cpow_def_of_ne_zero hau_c, logScaleMap_def,
    ← Complex.ofReal_log hau.le]
  congr 1
  ring

/-- Angular Fourier transform of `pushforwardKernelPos` equals the positive half-line Mellin
integral of `K(u) / |a(u)|^{1/2}` against `|a(u)|^{-is}`. -/
theorem fourierC₀Angle_pushforwardKernelPos (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    fourierC₀Angle (pushforwardKernelPos a ha K hK hK_int) s =
      ∫ u in Set.Ioi (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure ha
  rw [pushforwardKernelPos, fourierC₀Angle_ofIntegrable_apply]
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-(s * t : ℂ) * Complex.I) *
    (K (expScaleInv a ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ))
  have hF_meas : Measurable F := by
    have hm_exp : Measurable (fun t : ℝ ↦ Complex.exp (-(s * t : ℂ) * Complex.I)) :=
      (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).neg).mul continuous_const)).measurable
    have hm_K : Measurable (fun t : ℝ ↦ K (expScaleInv a ha t)) :=
      hK.comp (measurable_expScaleInv ha)
    have hm_sq : Measurable (fun t : ℝ ↦ ((Real.sqrt (Real.exp t) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (Real.continuous_sqrt.measurable.comp Real.continuous_exp.measurable)
    exact hm_exp.mul (hm_K.div hm_sq)
  have hrewrite : (fun t : ℝ ↦ Complex.exp (-(s * t : ℂ) * Complex.I) *
      pushforwardFunPos a ha K t) =
      fun t : ℝ ↦ ((logScaleMeasure a).rnDeriv (volume : Measure ℝ) t).toReal • F t := by
    ext t
    dsimp only [pushforwardFunPos, F]
    rw [Algebra.mul_smul_comm]
    rfl
  rw [hrewrite, integral_rnDeriv_smul (logScaleMeasure_ac_volume ha),
    logScaleMeasure_def, integral_map (measurable_logScaleMap ha).aemeasurable
      hF_meas.aestronglyMeasurable]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hau : 0 < a u := ha.pos_of_pos hu
  dsimp only [F]
  rw [expScaleInv_logScaleMap ha hu, logScaleMap_def, Real.exp_log hau, abs_of_pos hau,
    ← logScaleMap_def a u, exp_neg_mul_I_logScaleMap ha hu s, abs_of_pos hau, mul_comm]

private theorem measurePreserving_neg_Iio_Ioi :
    MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict (Set.Iio (0 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
  have hpre : (MeasurableEquiv.neg ℝ : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
    ext x
    simp
  have hcoe : (MeasurableEquiv.neg ℝ : ℝ → ℝ) = fun x : ℝ ↦ -x := rfl
  conv_rhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [← hpre, Measure.restrict_map measurable_neg measurableSet_Ioi, hcoe]

/-- Angular Fourier transform of `pushforwardKernelNeg` equals the negative half-line Mellin
integral of `K(u) / |a(u)|^{1/2}` against `|a(u)|^{-is}`. -/
theorem fourierC₀Angle_pushforwardKernelNeg (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) (s : ℝ) :
    fourierC₀Angle (pushforwardKernelNeg a ha K hK hK_int) s =
      ∫ u in Set.Iio (0 : ℝ),
        (K u / ((Real.sqrt |a u| : ℝ) : ℂ)) * ((|a u| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) := by
  rw [pushforwardKernelNeg, fourierC₀Angle_pushforwardKernelPos]
  rw [← measurePreserving_neg_Iio_Ioi.integral_comp']
  refine setIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_
  change (K (- -u) / ((Real.sqrt |a (-u)| : ℝ) : ℂ)) *
      ((|a (-u)| : ℝ) : ℂ) ^ (-(s : ℂ) * Complex.I) = _
  rw [neg_neg, ha.abs_neg (ne_of_lt hu)]

/-- $L^1$ norm of `pushforwardKernelPos` equals the weighted $L^1$ norm of `K` on `(0, ∞)`. -/
theorem norm_pushforwardKernelPos (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    ‖pushforwardKernelPos a ha K hK hK_int‖ =
      ∫ u in Set.Ioi (0 : ℝ), ‖K u‖ / Real.sqrt |a u| := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure ha
  rw [pushforwardKernelPos, L1ConvStarAlgebra.norm_ofIntegrable]
  have hnorm : (fun t : ℝ ↦ ‖pushforwardFunPos a ha K t‖) =
      fun t : ℝ ↦ ((logScaleMeasure a).rnDeriv (volume : Measure ℝ) t).toReal *
        (‖K (expScaleInv a ha t)‖ / Real.sqrt (Real.exp t)) := by
    ext t
    dsimp only [pushforwardFunPos]
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  have hm : Measurable (fun t : ℝ ↦ ‖K (expScaleInv a ha t)‖ / Real.sqrt (Real.exp t)) :=
    (hK.comp (measurable_expScaleInv ha)).norm.div
      (Real.continuous_sqrt.measurable.comp Real.continuous_exp.measurable)
  rw [hnorm, integral_toReal_rnDeriv_mul (logScaleMeasure_ac_volume ha),
    logScaleMeasure_def,
    integral_map (measurable_logScaleMap ha).aemeasurable hm.aestronglyMeasurable]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hau : 0 < a u := ha.pos_of_pos hu
  rw [expScaleInv_logScaleMap ha hu, logScaleMap_def, Real.exp_log hau, abs_of_pos hau]

/-- $L^1$ norm of `pushforwardKernelNeg` equals the weighted $L^1$ norm of `K` on `(-∞, 0)`. -/
theorem norm_pushforwardKernelNeg (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    ‖pushforwardKernelNeg a ha K hK hK_int‖ =
      ∫ u in Set.Iio (0 : ℝ), ‖K u‖ / Real.sqrt |a u| := by
  rw [pushforwardKernelNeg, norm_pushforwardKernelPos]
  rw [← measurePreserving_neg_Iio_Ioi.integral_comp']
  refine setIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_
  change ‖K (- -u)‖ / Real.sqrt |a (-u)| = _
  rw [neg_neg, ha.abs_neg (ne_of_lt hu)]

private lemma univ_ae_eq_Ioi_union_Iio :
    (Set.univ : Set ℝ) =ᵐ[volume] Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  filter_upwards [hne] with x hx
  simp only [Set.mem_univ, Set.mem_union, Set.mem_Ioi, Set.mem_Iio]
  exact (true_iff _).mpr (lt_or_gt_of_ne hx.symm)

/-- Total weighted $L^1$ norm of `K` splits as `‖pushforwardKernelPos‖ + ‖pushforwardKernelNeg‖`. -/
theorem norm_pushforwardKernelPos_add_neg (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    ‖pushforwardKernelPos a ha K hK hK_int‖ + ‖pushforwardKernelNeg a ha K hK hK_int‖ =
      ∫ u : ℝ, ‖K u‖ / Real.sqrt |a u| := by
  rw [norm_pushforwardKernelPos, norm_pushforwardKernelNeg]
  have hint := hK_int.norm_integrable
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iio (0 : ℝ)) :=
    disjoint_left.2 fun _ h1 h2 ↦ not_lt.2 (le_of_lt h1) h2
  rw [← setIntegral_union hdisj measurableSet_Iio hint.integrableOn hint.integrableOn,
    setIntegral_congr_set (μ := volume) (f := fun u : ℝ ↦ ‖K u‖ / Real.sqrt |a u|)
      univ_ae_eq_Ioi_union_Iio.symm,
    setIntegral_univ]

/-! ### Linearity and Congruence of Pushforward Maps -/

private lemma ofIntegrable_zero_eq :
    L1ConvStarAlgebra.ofIntegrable (0 : ℝ → ℂ) (integrable_zero ℝ ℂ volume) = 0 := by
  ext1
  refine Lp.ext ?_
  filter_upwards [L1ConvStarAlgebra.coeFn_ofIntegrable (0 : ℝ → ℂ) (integrable_zero ℝ ℂ volume),
    Lp.coeFn_zero ℂ 1 (volume : Measure ℝ)] with t h1 h2
  rw [h1, L1ConvStarAlgebra.ofConv_zero, h2]

private lemma ofIntegrable_add_eq {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) :
    L1ConvStarAlgebra.ofIntegrable (f₁ + f₂) (hf₁.add hf₂) =
      L1ConvStarAlgebra.ofIntegrable f₁ hf₁ + L1ConvStarAlgebra.ofIntegrable f₂ hf₂ := by
  ext1
  refine Lp.ext ?_
  filter_upwards [L1ConvStarAlgebra.coeFn_ofIntegrable (f₁ + f₂) (hf₁.add hf₂),
    Lp.coeFn_add (L1ConvStarAlgebra.ofIntegrable f₁ hf₁).ofConv
      (L1ConvStarAlgebra.ofIntegrable f₂ hf₂).ofConv,
    L1ConvStarAlgebra.coeFn_ofIntegrable f₁ hf₁,
    L1ConvStarAlgebra.coeFn_ofIntegrable f₂ hf₂] with t h12 hadd h1 h2
  rw [h12, L1ConvStarAlgebra.ofConv_add, hadd, Pi.add_apply, Pi.add_apply, h1, h2]

private lemma ofIntegrable_smul_eq (c : ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    L1ConvStarAlgebra.ofIntegrable (c • f) (hf.smul c) =
      c • L1ConvStarAlgebra.ofIntegrable f hf := by
  ext1
  refine Lp.ext ?_
  filter_upwards [L1ConvStarAlgebra.coeFn_ofIntegrable (c • f) (hf.smul c),
    Lp.coeFn_smul c (L1ConvStarAlgebra.ofIntegrable f hf).ofConv,
    L1ConvStarAlgebra.coeFn_ofIntegrable f hf] with t hcf hsmul hf1
  rw [hcf, L1ConvStarAlgebra.ofConv_smul, hsmul, Pi.smul_apply, Pi.smul_apply, hf1]

private lemma ofIntegrable_neg_eq {f : ℝ → ℂ} (hf : Integrable f) :
    L1ConvStarAlgebra.ofIntegrable (-f) hf.neg = -L1ConvStarAlgebra.ofIntegrable f hf := by
  ext1
  refine Lp.ext ?_
  filter_upwards [L1ConvStarAlgebra.coeFn_ofIntegrable (-f) hf.neg,
    Lp.coeFn_neg (L1ConvStarAlgebra.ofIntegrable f hf).ofConv,
    L1ConvStarAlgebra.coeFn_ofIntegrable f hf] with t hnf hneg hf1
  rw [hnf, L1ConvStarAlgebra.ofConv_neg, hneg, Pi.neg_apply, Pi.neg_apply, hf1]

private lemma ofIntegrable_sub_eq {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) :
    L1ConvStarAlgebra.ofIntegrable (f₁ - f₂) (hf₁.sub hf₂) =
      L1ConvStarAlgebra.ofIntegrable f₁ hf₁ - L1ConvStarAlgebra.ofIntegrable f₂ hf₂ := by
  ext1
  refine Lp.ext ?_
  filter_upwards [L1ConvStarAlgebra.coeFn_ofIntegrable (f₁ - f₂) (hf₁.sub hf₂),
    Lp.coeFn_sub (L1ConvStarAlgebra.ofIntegrable f₁ hf₁).ofConv
      (L1ConvStarAlgebra.ofIntegrable f₂ hf₂).ofConv,
    L1ConvStarAlgebra.coeFn_ofIntegrable f₁ hf₁,
    L1ConvStarAlgebra.coeFn_ofIntegrable f₂ hf₂] with t h12 hsub h1 h2
  rw [h12, L1ConvStarAlgebra.ofConv_sub, hsub, Pi.sub_apply, Pi.sub_apply, h1, h2]

/-- The zero kernel pushes forward to `0` under `pushforwardKernelPos`. -/
@[simp]
theorem pushforwardKernelPos_zero (a : ℝ → ℝ) (_ha : IsAdmissibleScale a) :
    pushforwardKernelPos a _ha (0 : ℝ → ℂ) measurable_zero (HasHausdorffWeight.zero a) = 0 := by
  rw [pushforwardKernelPos, ← ofIntegrable_zero_eq]
  refine L1ConvStarAlgebra.ofIntegrable_congr_ae _ _ (.of_forall fun t ↦ ?_)
  simp [pushforwardFunPos]

/-- Additivity of `pushforwardKernelPos` in the kernel `K`. -/
theorem pushforwardKernelPos_add {a : ℝ → ℝ} (_ha : IsAdmissibleScale a) {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    pushforwardKernelPos a _ha (K₁ + K₂) (hK₁.add hK₂) (h₁.add h₂) =
      pushforwardKernelPos a _ha K₁ hK₁ h₁ + pushforwardKernelPos a _ha K₂ hK₂ h₂ := by
  rw [pushforwardKernelPos, pushforwardKernelPos, pushforwardKernelPos, ← ofIntegrable_add_eq]
  refine L1ConvStarAlgebra.ofIntegrable_congr_ae _ _ (.of_forall fun t ↦ ?_)
  simp only [pushforwardFunPos, Pi.add_apply, add_div, smul_add]

/-- Complex homogeneity of `pushforwardKernelPos` in the kernel `K`. -/
theorem pushforwardKernelPos_smul {a : ℝ → ℝ} (_ha : IsAdmissibleScale a) (c : ℂ) {K : ℝ → ℂ}
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    pushforwardKernelPos a _ha (c • K) (hK.const_smul c) (hK_int.smul c) =
      c • pushforwardKernelPos a _ha K hK hK_int := by
  rw [pushforwardKernelPos, pushforwardKernelPos, ← ofIntegrable_smul_eq]
  refine L1ConvStarAlgebra.ofIntegrable_congr_ae _ _ (.of_forall fun t ↦ ?_)
  simp only [pushforwardFunPos, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [← smul_eq_mul, smul_comm, smul_eq_mul]

/-- Negation of `pushforwardKernelPos` in the kernel `K`. -/
theorem pushforwardKernelPos_neg {a : ℝ → ℝ} (_ha : IsAdmissibleScale a) {K : ℝ → ℂ}
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    pushforwardKernelPos a _ha (-K) hK.neg hK_int.neg =
      -pushforwardKernelPos a _ha K hK hK_int := by
  rw [pushforwardKernelPos, pushforwardKernelPos, ← ofIntegrable_neg_eq]
  refine L1ConvStarAlgebra.ofIntegrable_congr_ae _ _ (.of_forall fun t ↦ ?_)
  simp only [pushforwardFunPos, Pi.neg_apply, neg_div, smul_neg]

/-- Subtraction of `pushforwardKernelPos` in the kernel `K`. -/
theorem pushforwardKernelPos_sub {a : ℝ → ℝ} (_ha : IsAdmissibleScale a) {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    pushforwardKernelPos a _ha (K₁ - K₂) (hK₁.sub hK₂) (h₁.sub h₂) =
      pushforwardKernelPos a _ha K₁ hK₁ h₁ - pushforwardKernelPos a _ha K₂ hK₂ h₂ := by
  rw [pushforwardKernelPos, pushforwardKernelPos, pushforwardKernelPos, ← ofIntegrable_sub_eq]
  refine L1ConvStarAlgebra.ofIntegrable_congr_ae _ _ (.of_forall fun t ↦ ?_)
  simp only [pushforwardFunPos, Pi.sub_apply, sub_div, smul_sub]

/-- Almost-everywhere invariance of `pushforwardKernelPos` in the kernel `K`. -/
theorem pushforwardKernelPos_congr_ae {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) (hK : K₁ =ᵐ[volume] K₂) :
    pushforwardKernelPos a ha K₁ hK₁ h₁ = pushforwardKernelPos a ha K₂ hK₂ h₂ := by
  rw [pushforwardKernelPos, pushforwardKernelPos]
  refine L1ConvStarAlgebra.ofIntegrable_congr_ae _ _ ?_
  filter_upwards [ae_eq_comp_expScaleInv ha hK] with t ht
  dsimp only [pushforwardFunPos]
  rw [ht]

/-- The zero kernel pushes forward to `0` under `pushforwardKernelNeg`. -/
@[simp]
theorem pushforwardKernelNeg_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    pushforwardKernelNeg a ha (0 : ℝ → ℂ) measurable_zero (HasHausdorffWeight.zero a) = 0 := by
  rw [pushforwardKernelNeg]
  exact (pushforwardKernelPos_congr_ae ha _ measurable_zero _ (HasHausdorffWeight.zero a)
    (.of_forall fun _ ↦ rfl)).trans (pushforwardKernelPos_zero a ha)

/-- Additivity of `pushforwardKernelNeg` in the kernel `K`. -/
theorem pushforwardKernelNeg_add {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    pushforwardKernelNeg a ha (K₁ + K₂) (hK₁.add hK₂) (h₁.add h₂) =
      pushforwardKernelNeg a ha K₁ hK₁ h₁ + pushforwardKernelNeg a ha K₂ hK₂ h₂ :=
  pushforwardKernelPos_add ha (hK₁.comp measurable_neg) (hK₂.comp measurable_neg)
    (h₁.comp_neg ha) (h₂.comp_neg ha)

/-- Complex homogeneity of `pushforwardKernelNeg` in the kernel `K`. -/
theorem pushforwardKernelNeg_smul {a : ℝ → ℝ} (ha : IsAdmissibleScale a) (c : ℂ) {K : ℝ → ℂ}
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    pushforwardKernelNeg a ha (c • K) (hK.const_smul c) (hK_int.smul c) =
      c • pushforwardKernelNeg a ha K hK hK_int :=
  pushforwardKernelPos_smul ha c (hK.comp measurable_neg) (hK_int.comp_neg ha)

/-- Negation of `pushforwardKernelNeg` in the kernel `K`. -/
theorem pushforwardKernelNeg_neg {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {K : ℝ → ℂ}
    (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    pushforwardKernelNeg a ha (-K) hK.neg hK_int.neg =
      -pushforwardKernelNeg a ha K hK hK_int :=
  pushforwardKernelPos_neg ha (hK.comp measurable_neg) (hK_int.comp_neg ha)

/-- Subtraction of `pushforwardKernelNeg` in the kernel `K`. -/
theorem pushforwardKernelNeg_sub {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) :
    pushforwardKernelNeg a ha (K₁ - K₂) (hK₁.sub hK₂) (h₁.sub h₂) =
      pushforwardKernelNeg a ha K₁ hK₁ h₁ - pushforwardKernelNeg a ha K₂ hK₂ h₂ :=
  pushforwardKernelPos_sub ha (hK₁.comp measurable_neg) (hK₂.comp measurable_neg)
    (h₁.comp_neg ha) (h₂.comp_neg ha)

/-- Almost-everywhere invariance of `pushforwardKernelNeg` in the kernel `K`. -/
theorem pushforwardKernelNeg_congr_ae {a : ℝ → ℝ} (ha : IsAdmissibleScale a) {K₁ K₂ : ℝ → ℂ}
    (hK₁ : Measurable K₁) (hK₂ : Measurable K₂)
    (h₁ : HasHausdorffWeight K₁ a) (h₂ : HasHausdorffWeight K₂ a) (hK : K₁ =ᵐ[volume] K₂) :
    pushforwardKernelNeg a ha K₁ hK₁ h₁ = pushforwardKernelNeg a ha K₂ hK₂ h₂ := by
  have hneg : (fun u : ℝ ↦ K₁ (-u)) =ᵐ[volume] fun u : ℝ ↦ K₂ (-u) :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hK
  exact pushforwardKernelPos_congr_ae ha (hK₁.comp measurable_neg) (hK₂.comp measurable_neg)
    (h₁.comp_neg ha) (h₂.comp_neg ha) hneg

/-! ### Pullback Kernel and Mutual Inversion -/

private def halfPullback (a : ℝ → ℝ) (k : L1ConvStarAlgebra ℝ) (u : ℝ) : ℂ :=
  ((Real.sqrt (a u) : ℝ) : ℂ) *
    (invLogScaleWeight a (logScaleMap a u) • (k.ofConv : ℝ → ℂ) (logScaleMap a u))

private theorem measurable_halfPullback {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    (k : L1ConvStarAlgebra ℝ) : Measurable (halfPullback a k) := by
  have hm_sq : Measurable (fun u : ℝ ↦ ((Real.sqrt (a u) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ha.measurable)
  have hm_w : Measurable (fun u : ℝ ↦ invLogScaleWeight a (logScaleMap a u)) :=
    (measurable_invLogScaleWeight a).comp (measurable_logScaleMap ha)
  have hm_k : Measurable (fun u : ℝ ↦ (k.ofConv : ℝ → ℂ) (logScaleMap a u)) :=
    (Lp.stronglyMeasurable k.ofConv).measurable.comp (measurable_logScaleMap ha)
  exact hm_sq.mul (hm_w.smul hm_k)

/-- Pullback of a pair `(kPos, kNeg) : L1ConvStarAlgebra ℝ × L1ConvStarAlgebra ℝ` to a generalized
Hausdorff kernel `K : ℝ → ℂ` satisfying `HasHausdorffWeight K a`, with the Radon--Nikodym
weight guarded to its finite positive locus. -/
def pullbackKernel (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) (u : ℝ) : ℂ :=
  Set.indicator (Set.Ioi (0 : ℝ)) (halfPullback a kPos) u +
    Set.indicator (Set.Iio (0 : ℝ)) (fun v ↦ halfPullback a kNeg (-v)) u

/-- Evaluation of `pullbackKernel a ha kPos kNeg` at `u = 0`. -/
@[simp]
theorem pullbackKernel_apply_zero (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) : pullbackKernel a _ha kPos kNeg 0 = 0 := by
  simp [pullbackKernel]

private theorem pullbackKernel_apply_pos (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) {u : ℝ} (hu : 0 < u) :
    pullbackKernel a ha kPos kNeg u = halfPullback a kPos u := by
  have hnot : u ∉ Set.Iio (0 : ℝ) := not_lt.2 hu.le
  rw [pullbackKernel, Set.indicator_of_mem hu, Set.indicator_of_notMem hnot, add_zero]

private theorem pullbackKernel_apply_neg (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) {u : ℝ} (hu : u < 0) :
    pullbackKernel a ha kPos kNeg u = halfPullback a kNeg (-u) := by
  have hnot : u ∉ Set.Ioi (0 : ℝ) := not_lt.2 hu.le
  rw [pullbackKernel, Set.indicator_of_notMem hnot, Set.indicator_of_mem hu, zero_add]

/-- Borel measurability of `pullbackKernel a ha kPos kNeg`. -/
theorem measurable_pullbackKernel (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) : Measurable (pullbackKernel a ha kPos kNeg) :=
  ((measurable_halfPullback ha kPos).indicator measurableSet_Ioi).add
    (((measurable_halfPullback ha kNeg).comp measurable_neg).indicator measurableSet_Iio)

private theorem integrableOn_Ioi_halfPullback_div {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    (k : L1ConvStarAlgebra ℝ) :
    IntegrableOn (fun u : ℝ ↦ halfPullback a k u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
  have : SigmaFinite (logScaleMeasure a) := sigmaFinite_logScaleMeasure ha
  let g : ℝ → ℂ := fun t ↦ invLogScaleWeight a t • (k.ofConv : ℝ → ℂ) t
  have hg_prod : (fun t : ℝ ↦ (logScaleWeight a t).toReal • g t) =ᵐ[volume]
      (k.ofConv : ℝ → ℂ) := by
    filter_upwards [ae_invLogScaleWeight_mul ha] with t ⟨_, _, hmul⟩
    dsimp only [g]
    rw [smul_smul, hmul, one_smul]
  have hg_int_vol : Integrable (fun t : ℝ ↦ (logScaleWeight a t).toReal • g t) volume :=
    k.integrable_ofConv.congr hg_prod.symm
  have hg_int_log : Integrable g (logScaleMeasure a) :=
    (integrable_rnDeriv_smul_iff (logScaleMeasure_ac_volume ha)).1 hg_int_vol
  have hcomp_int : Integrable (g ∘ logScaleMap a) (volume.restrict (Set.Ioi 0)) := by
    rw [logScaleMeasure_def] at hg_int_log
    exact hg_int_log.comp_measurable (measurable_logScaleMap ha)
  refine hcomp_int.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hau : 0 < a u := ha.pos_of_pos hu
  have hsq_ne : ((Real.sqrt (a u) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hau).ne'
  dsimp only [Function.comp_apply, halfPullback, g]
  rw [abs_of_pos hau, mul_div_cancel_left₀ _ hsq_ne]

/-- The pullback kernel `pullbackKernel a ha kPos kNeg` satisfies `HasHausdorffWeight _ a`. -/
theorem hasHausdorffWeight_pullbackKernel (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) : HasHausdorffWeight (pullbackKernel a ha kPos kNeg) a := by
  rw [hasHausdorffWeight_def]
  have hpos : IntegrableOn
      (fun u : ℝ ↦ pullbackKernel a ha kPos kNeg u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine (integrableOn_Ioi_halfPullback_div ha kPos).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    rw [pullbackKernel_apply_pos a ha kPos kNeg hu]
  have hneg_Ioi : IntegrableOn
      (fun v : ℝ ↦ pullbackKernel a ha kPos kNeg (-v) / ((Real.sqrt |a v| : ℝ) : ℂ))
      (Set.Ioi 0) volume := by
    refine (integrableOn_Ioi_halfPullback_div ha kNeg).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    rw [pullbackKernel_apply_neg a ha kPos kNeg (neg_lt_zero.2 hv), neg_neg]
  have hneg : IntegrableOn
      (fun u : ℝ ↦ pullbackKernel a ha kPos kNeg u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Iio 0) volume := by
    have hcomp := (measurePreserving_neg_Iio_Ioi.integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hneg_Ioi
    refine hcomp.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u hu
    change pullbackKernel a ha kPos kNeg (- -u) / ((Real.sqrt |a (-u)| : ℝ) : ℂ) = _
    rw [neg_neg, ha.abs_neg (ne_of_lt hu)]
  have hunion : IntegrableOn
      (fun u : ℝ ↦ pullbackKernel a ha kPos kNeg u / ((Real.sqrt |a u| : ℝ) : ℂ))
      (Set.Ioi 0 ∪ Set.Iio 0) volume :=
    hpos.union hneg
  rw [← integrableOn_univ]
  exact hunion.congr_set_ae univ_ae_eq_Ioi_union_Iio

/-- Right-inverse property on `(0, ∞)`: pushing forward `pullbackKernel a ha kPos kNeg` recovers
`kPos`. -/
theorem pushforwardKernelPos_pullbackKernel (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    pushforwardKernelPos a ha (pullbackKernel a ha kPos kNeg)
      (measurable_pullbackKernel a ha kPos kNeg)
      (hasHausdorffWeight_pullbackKernel a ha kPos kNeg) = kPos := by
  ext1
  refine Lp.ext ?_
  refine (coeFn_pushforwardKernelPos a ha _ _ _).trans ?_
  filter_upwards [ae_invLogScaleWeight_mul ha] with t ⟨_, _, hmul⟩
  have hu : 0 < expScaleInv a ha t := expScaleInv_pos ha t
  have hau : a (expScaleInv a ha t) = Real.exp t := a_expScaleInv ha t
  have hsq_ne : ((Real.sqrt (Real.exp t) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Real.exp_pos t)).ne'
  rw [pullbackKernel_apply_pos a ha kPos kNeg hu, halfPullback, hau, logScaleMap_expScaleInv ha t,
    mul_div_cancel_left₀ _ hsq_ne, smul_smul]
  change (((logScaleMeasure a).rnDeriv (volume : Measure ℝ) t).toReal *
    invLogScaleWeight a t) • _ = _
  dsimp only [logScaleWeight] at hmul
  rw [hmul, one_smul]

/-- Right-inverse property on `(-∞, 0)`: pushing forward `pullbackKernel a ha kPos kNeg` recovers
`kNeg`. -/
theorem pushforwardKernelNeg_pullbackKernel (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    pushforwardKernelNeg a ha (pullbackKernel a ha kPos kNeg)
      (measurable_pullbackKernel a ha kPos kNeg)
      (hasHausdorffWeight_pullbackKernel a ha kPos kNeg) = kNeg := by
  ext1
  refine Lp.ext ?_
  refine (coeFn_pushforwardKernelNeg a ha _ _ _).trans ?_
  filter_upwards [ae_invLogScaleWeight_mul ha] with t ⟨_, _, hmul⟩
  have hu : -expScaleInv a ha t < 0 := neg_lt_zero.2 (expScaleInv_pos ha t)
  have hau : a (expScaleInv a ha t) = Real.exp t := a_expScaleInv ha t
  have hsq_ne : ((Real.sqrt (Real.exp t) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Real.exp_pos t)).ne'
  rw [pullbackKernel_apply_neg a ha kPos kNeg hu, neg_neg, halfPullback, hau,
    logScaleMap_expScaleInv ha t, mul_div_cancel_left₀ _ hsq_ne, smul_smul]
  change (((logScaleMeasure a).rnDeriv (volume : Measure ℝ) t).toReal *
    invLogScaleWeight a t) • _ = _
  dsimp only [logScaleWeight] at hmul
  rw [hmul, one_smul]

private theorem halfPullback_pushforward_ae {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {K : ℝ → ℂ} (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      halfPullback a (pushforwardKernelPos a ha K hK hK_int) u = K u := by
  have hae_k : ∀ᵐ t ∂volume,
      ((pushforwardKernelPos a ha K hK hK_int).ofConv : ℝ → ℂ) t =
        (logScaleWeight a t).toReal •
          (K (expScaleInv a ha t) / ((Real.sqrt (Real.exp t) : ℝ) : ℂ)) :=
    coeFn_pushforwardKernelPos a ha K hK hK_int
  have hae_w := ae_invLogScaleWeight_mul ha
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_eq_comp_logScaleMap ha (hae_k.and hae_w)] with u hu ⟨hk_u, _, _, hmul_u⟩
  have hau : 0 < a u := ha.pos_of_pos hu
  have hsq_ne : ((Real.sqrt (a u) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hau).ne'
  dsimp only [halfPullback]
  rw [hk_u, expScaleInv_logScaleMap ha hu, logScaleMap_def, Real.exp_log hau, smul_smul,
    mul_comm (invLogScaleWeight a (Real.log (a u))), ← logScaleMap_def a u, hmul_u, one_smul,
    mul_div_cancel₀ _ hsq_ne]

private theorem halfPullback_ae_congr {a : ℝ → ℝ} (ha : IsAdmissibleScale a)
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    (∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), P (logScaleMap a u)) ∧
      (∀ᵐ u ∂volume.restrict (Set.Iio (0 : ℝ)), P (logScaleMap a (-u))) := by
  have h1 : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), P (logScaleMap a u) :=
    ae_eq_comp_logScaleMap ha hP
  refine ⟨h1, ?_⟩
  exact ae_of_ae_map measurePreserving_neg_Iio_Ioi.measurable.aemeasurable
    (measurePreserving_neg_Iio_Ioi.map_eq.symm ▸ h1)

private theorem pullbackKernel_ae_of_half {K₁ K₂ : ℝ → ℂ}
    (hpos : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), K₁ u = K₂ u)
    (hneg : ∀ᵐ u ∂volume.restrict (Set.Iio (0 : ℝ)), K₁ u = K₂ u) :
    K₁ =ᵐ[volume] K₂ := by
  refine ae_of_ae_restrict_of_ae_restrict_compl (Set.Ioi (0 : ℝ)) hpos ?_
  rw [Set.compl_Ioi, Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
  exact hneg

/-- Left-inverse property up to Lebesgue null sets: pulling back the positive and negative
pushforwards of `K` recovers `K` almost everywhere on `ℝ`. -/
theorem pullbackKernel_pushforwardKernel_ae (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    pullbackKernel a ha
      (pushforwardKernelPos a ha K hK hK_int)
      (pushforwardKernelNeg a ha K hK hK_int) =ᵐ[volume] K := by
  have hpos_ae : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      pullbackKernel a ha (pushforwardKernelPos a ha K hK hK_int)
        (pushforwardKernelNeg a ha K hK hK_int) u = K u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      halfPullback_pushforward_ae ha hK hK_int] with u hu hhp
    rw [pullbackKernel_apply_pos a ha _ _ hu, hhp]
  have hneg_Ioi : ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)),
      halfPullback a (pushforwardKernelNeg a ha K hK hK_int) v = K (-v) :=
    halfPullback_pushforward_ae ha (hK.comp measurable_neg) (hK_int.comp_neg ha)
  have hneg_ae : ∀ᵐ u ∂volume.restrict (Set.Iio (0 : ℝ)),
      pullbackKernel a ha (pushforwardKernelPos a ha K hK hK_int)
        (pushforwardKernelNeg a ha K hK hK_int) u = K u := by
    have hcomp : ∀ᵐ u ∂volume.restrict (Set.Iio (0 : ℝ)),
        halfPullback a (pushforwardKernelNeg a ha K hK hK_int) (-u) = K (- -u) :=
      ae_of_ae_map measurePreserving_neg_Iio_Ioi.measurable.aemeasurable
        (measurePreserving_neg_Iio_Ioi.map_eq.symm ▸ hneg_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Iio, hcomp] with u hu hhp
    rw [pullbackKernel_apply_neg a ha _ _ hu, hhp, neg_neg]
  exact pullbackKernel_ae_of_half hpos_ae hneg_ae

/-- The zero pair `(0, 0)` pulls back almost everywhere to the zero kernel. -/
theorem pullbackKernel_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    pullbackKernel a ha 0 0 =ᵐ[volume] 0 := by
  have h0 : ((0 : L1ConvStarAlgebra ℝ).ofConv : ℝ → ℂ) =ᵐ[volume] 0 := by
    rw [L1ConvStarAlgebra.ofConv_zero]
    exact Lp.coeFn_zero ℂ 1 (volume : Measure ℝ)
  obtain ⟨hpos, hneg⟩ := halfPullback_ae_congr ha h0
  refine pullbackKernel_ae_of_half ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hpos] with u hu h0u
    rw [pullbackKernel_apply_pos a ha _ _ hu, halfPullback, h0u]
    simp
  · filter_upwards [ae_restrict_mem measurableSet_Iio, hneg] with u hu h0u
    rw [pullbackKernel_apply_neg a ha _ _ hu, halfPullback, h0u]
    simp

/-- Additivity of `pullbackKernel` in `(kPos, kNeg)` up to Lebesgue null sets. -/
theorem pullbackKernel_add (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (k₁ k₂ l₁ l₂ : L1ConvStarAlgebra ℝ) :
    pullbackKernel a ha (k₁ + k₂) (l₁ + l₂) =ᵐ[volume]
      pullbackKernel a ha k₁ l₁ + pullbackKernel a ha k₂ l₂ := by
  have hk : ((k₁ + k₂).ofConv : ℝ → ℂ) =ᵐ[volume] fun t ↦ k₁.ofConv t + k₂.ofConv t := by
    rw [L1ConvStarAlgebra.ofConv_add]
    exact Lp.coeFn_add k₁.ofConv k₂.ofConv
  have hl : ((l₁ + l₂).ofConv : ℝ → ℂ) =ᵐ[volume] fun t ↦ l₁.ofConv t + l₂.ofConv t := by
    rw [L1ConvStarAlgebra.ofConv_add]
    exact Lp.coeFn_add l₁.ofConv l₂.ofConv
  obtain ⟨hk_pos, _⟩ := halfPullback_ae_congr ha hk
  obtain ⟨_, hl_neg⟩ := halfPullback_ae_congr ha hl
  refine pullbackKernel_ae_of_half ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hk_pos] with u hu hku
    rw [Pi.add_apply, pullbackKernel_apply_pos a ha _ _ hu,
      pullbackKernel_apply_pos a ha _ _ hu, pullbackKernel_apply_pos a ha _ _ hu]
    simp only [halfPullback, hku, smul_add, mul_add]
  · filter_upwards [ae_restrict_mem measurableSet_Iio, hl_neg] with u hu hlu
    rw [Pi.add_apply, pullbackKernel_apply_neg a ha _ _ hu,
      pullbackKernel_apply_neg a ha _ _ hu, pullbackKernel_apply_neg a ha _ _ hu]
    simp only [halfPullback, hlu, smul_add, mul_add]

/-- Complex homogeneity of `pullbackKernel` in `(kPos, kNeg)` up to Lebesgue null sets. -/
theorem pullbackKernel_smul (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (c : ℂ)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    pullbackKernel a ha (c • kPos) (c • kNeg) =ᵐ[volume] c • pullbackKernel a ha kPos kNeg := by
  have hk : ((c • kPos).ofConv : ℝ → ℂ) =ᵐ[volume] fun t ↦ c * kPos.ofConv t := by
    rw [L1ConvStarAlgebra.ofConv_smul]
    filter_upwards [Lp.coeFn_smul c kPos.ofConv] with t ht
    simpa only [Pi.smul_apply, smul_eq_mul] using ht
  have hl : ((c • kNeg).ofConv : ℝ → ℂ) =ᵐ[volume] fun t ↦ c * kNeg.ofConv t := by
    rw [L1ConvStarAlgebra.ofConv_smul]
    filter_upwards [Lp.coeFn_smul c kNeg.ofConv] with t ht
    simpa only [Pi.smul_apply, smul_eq_mul] using ht
  obtain ⟨hk_pos, _⟩ := halfPullback_ae_congr ha hk
  obtain ⟨_, hl_neg⟩ := halfPullback_ae_congr ha hl
  refine pullbackKernel_ae_of_half ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, hk_pos] with u hu hku
    rw [Pi.smul_apply, smul_eq_mul, pullbackKernel_apply_pos a ha _ _ hu,
      pullbackKernel_apply_pos a ha _ _ hu]
    simp only [halfPullback, hku, Complex.real_smul]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Iio, hl_neg] with u hu hlu
    rw [Pi.smul_apply, smul_eq_mul, pullbackKernel_apply_neg a ha _ _ hu,
      pullbackKernel_apply_neg a ha _ _ hu]
    simp only [halfPullback, hlu, Complex.real_smul]
    ring

/-- Negation of `pullbackKernel` in `(kPos, kNeg)` up to Lebesgue null sets. -/
theorem pullbackKernel_neg (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (kPos kNeg : L1ConvStarAlgebra ℝ) :
    pullbackKernel a ha (-kPos) (-kNeg) =ᵐ[volume] -pullbackKernel a ha kPos kNeg := by
  have hneg := pullbackKernel_smul a ha (-1 : ℂ) kPos kNeg
  simpa only [neg_one_smul] using hneg

/-- Subtraction of `pullbackKernel` in `(kPos, kNeg)` up to Lebesgue null sets. -/
theorem pullbackKernel_sub (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (k₁ k₂ l₁ l₂ : L1ConvStarAlgebra ℝ) :
    pullbackKernel a ha (k₁ - k₂) (l₁ - l₂) =ᵐ[volume]
      pullbackKernel a ha k₁ l₁ - pullbackKernel a ha k₂ l₂ := by
  have h1 := pullbackKernel_add a ha k₁ (-k₂) l₁ (-l₂)
  have h2 := pullbackKernel_neg a ha k₂ l₂
  filter_upwards [h1, h2] with u hu1 hu2
  simpa only [sub_eq_add_neg, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] using
    hu1.trans (congrArg (pullbackKernel a ha k₁ l₁ u + ·) hu2)

end LogPushforward

end Papers.arxiv_2306_14000
