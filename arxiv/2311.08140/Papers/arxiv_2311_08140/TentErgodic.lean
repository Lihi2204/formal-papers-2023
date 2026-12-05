module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski, "On
   the existence of extreme coherent distributions with no atoms", arXiv:2311.08140,
   https://arxiv.org/abs/2311.08140. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.UnimodalMap
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Dynamics.Interval.LogisticErgodic
import Mathlib.Dynamics.Ergodic.Extreme

/-!
# Rescaled Tent Maps, Uniform Interval Measures, and Ergodicity

Dynamical and ergodic foundations on compact intervals $[0, s]$ (`Set.Icc (0 : ℝ) s`) for the
construction of non-atomic extreme coherent distributions:

1. The uniform Borel probability measure $\mathcal{U}(s)$ (`Dynamics.uniformIccMeasure`) on $[0, s]$
   for $s > 0$, together with its probability and atomlessness (`NullSingletonClass`) instances,
   specialization to Lebesgue volume on $[0, 1]$, ambient pushforward, and cumulative distribution
   on $[0, x]$.
2. The rescaled tent map $t_r(x) = 2 \min(x, r - x)$ (`Dynamics.rescaledTentMap`) and its interval
   restriction $t_r : [0, r] \to [0, r]$ (`Dynamics.rescaledTentMapIcc`), together with the linear
   scaling homeomorphism $[0, 1] \simeq_t [0, r]$ (`Dynamics.scaleIccHomeomorph`) conjugating
   `Dynamics.tentMapIcc` to `Dynamics.rescaledTentMapIcc` and pushing $\mathcal{U}(1)$ forward to
   $\mathcal{U}(r)$.
3. The piecewise formula for the full tent map $T_2$ and injectivity of forward orbits starting at
   irrational points (`Dynamics.injective_iterate_tentMap_of_irrational`,
   `Dynamics.injective_iterate_tentMapIcc_of_irrational`).
4. Borel preimage and symmetric-difference characterizations of invariance and ergodicity on
   $[0, s]$, ergodicity of $\mathcal{U}(1)$ under $T_2$ and of $\mathcal{U}(r)$ under $t_r$, and
   uniqueness/proportionality of invariant measures absolutely continuous with respect to an
   ergodic measure on $[0, s]$.

## Main declarations

- `Dynamics.uniformIccMeasure`, `Dynamics.uniformIccMeasure_def`,
  `Dynamics.uniformIccMeasure_apply`, `Dynamics.instIsProbabilityMeasureUniformIccMeasure`,
  `Dynamics.instNullSingletonClassUniformIccMeasure`, `Dynamics.uniformIccMeasure_one`,
  `Dynamics.map_val_uniformIccMeasure`, `Dynamics.uniformIccMeasure_Iic`
- `Dynamics.rescaledTentMap`, `Dynamics.rescaledTentMap_def`, `Dynamics.rescaledTentMap_apply`,
  `Dynamics.continuous_rescaledTentMap`, `Dynamics.measurable_rescaledTentMap`,
  `Dynamics.rescaledTentMap_zero`, `Dynamics.rescaledTentMap_self`,
  `Dynamics.rescaledTentMap_half`,
  `Dynamics.rescaledTentMap_of_le_half`, `Dynamics.rescaledTentMap_of_half_le`,
  `Dynamics.rescaledTentMap_eq_ite`, `Dynamics.rescaledTentMap_sub_self`,
  `Dynamics.mapsTo_rescaledTentMap_Icc`, `Dynamics.rescaledTentMap_one`,
  `Dynamics.rescaledTentMap_eq_mul_tentMap_div`
- `Dynamics.rescaledTentMapIcc`, `Dynamics.rescaledTentMapIcc_def`,
  `Dynamics.coe_rescaledTentMapIcc`, `Dynamics.continuous_rescaledTentMapIcc`,
  `Dynamics.measurable_rescaledTentMapIcc`, `Dynamics.rescaledTentMapIcc_one`
- `Dynamics.scaleIccHomeomorph`, `Dynamics.scaleIccHomeomorph_def`,
  `Dynamics.coe_scaleIccHomeomorph_apply`, `Dynamics.coe_scaleIccHomeomorph_symm_apply`,
  `Dynamics.semiconj_scaleIccHomeomorph`, `Dynamics.semiconj_scaleIccHomeomorph_symm`,
  `Dynamics.measurePreserving_scaleIccHomeomorph`,
  `Dynamics.measurePreserving_scaleIccHomeomorph_symm`,
  `Dynamics.preimage_rescaledTentMapIcc_eq`
- `Dynamics.tentMap_eq_ite`, `Dynamics.coe_tentMapIcc_eq_ite`,
  `Dynamics.injective_iterate_tentMap_of_irrational`,
  `Dynamics.injective_iterate_tentMapIcc_of_irrational`
- `Dynamics.measurePreserving_icc_iff_forall_measurableSet_preimage`,
  `Dynamics.ergodic_icc_iff_measurePreserving_and_symmDiff`,
  `Dynamics.not_ergodic_icc_iff_exists_preimage_eq`
- `Dynamics.measurePreserving_tentMapIcc_uniform`, `Dynamics.ergodic_tentMapIcc_uniform`,
  `Dynamics.ergodic_tentMap_restrict_Icc`,
  `Dynamics.measurePreserving_rescaledTentMapIcc_uniform`,
  `Dynamics.volume_preimage_rescaledTentMap_div_eq`,
  `Dynamics.ergodic_rescaledTentMapIcc_uniform`,
  `Dynamics.measurePreserving_rescaledTentMap_restrict_Icc`,
  `Dynamics.ergodic_rescaledTentMap_restrict_Icc`
- `Dynamics.eq_of_ergodic_measurePreserving_absolutelyContinuous_icc`,
  `Dynamics.exists_eq_smul_of_ergodic_measurePreserving_absolutelyContinuous_icc`,
  `Dynamics.eq_uniformIccMeasure_of_rescaledTentMapIcc`,
  `Dynamics.exists_smul_uniformIccMeasure_of_rescaledTentMapIcc`

## Source correspondence

- `Ergodicity.tex`:
  - Section 1 (lines 98–99) and Section 2.1 (line 142): uniform distribution $\mathcal{U}(s)$ on
    $[0, s]$ (`Dynamics.uniformIccMeasure`, `Dynamics.uniformIccMeasure_def`,
    `Dynamics.uniformIccMeasure_apply`, `Dynamics.instIsProbabilityMeasureUniformIccMeasure`,
    `Dynamics.instNullSingletonClassUniformIccMeasure`, `Dynamics.uniformIccMeasure_one`,
    `Dynamics.map_val_uniformIccMeasure`, `Dynamics.uniformIccMeasure_Iic`) and rescaled tent map
    $t_r(x) = 2 \min\{x, r - x\}$ (`Dynamics.rescaledTentMap`, `Dynamics.rescaledTentMapIcc`,
    `Dynamics.mapsTo_rescaledTentMap_Icc`, `Dynamics.rescaledTentMap_eq_mul_tentMap_div`).
  - Section 2.2 (lines 176–183, 218–219): piecewise branch recurrence of $T_2$ and injectivity of
    forward orbits $(x_n)_{n \ge 0}$ for irrational $x_0$ (`Dynamics.tentMap_eq_ite`,
    `Dynamics.coe_tentMapIcc_eq_ite`, `Dynamics.injective_iterate_tentMap_of_irrational`,
    `Dynamics.injective_iterate_tentMapIcc_of_irrational`, reusing `Dynamics.tentMap` and
    `Dynamics.tentMapFamily` from Layer 3), together with homothety of $T_2$ and $t_r$
    (`Dynamics.scaleIccHomeomorph`, `Dynamics.semiconj_scaleIccHomeomorph`,
    `Dynamics.semiconj_scaleIccHomeomorph_symm`).
  - Section 2.3, Definition 2.3 and line 238 (lines 225–238): Borel preimage characterization of
    $T$-invariance (`Dynamics.measurePreserving_icc_iff_forall_measurableSet_preimage`),
    symmetric-difference characterization of ergodicity
    (`Dynamics.ergodic_icc_iff_measurePreserving_and_symmDiff`), and invariant-set witness for
    non-ergodicity (`Dynamics.not_ergodic_icc_iff_exists_preimage_eq`).
  - Section 2.3, Proposition 2.3 (`\label{U(1)-ERG}`, lines 241–243): $T_2$-invariance and
    ergodicity of $\mathcal{U}(1)$ (`Dynamics.measurePreserving_tentMapIcc_uniform`,
    `Dynamics.ergodic_tentMapIcc_uniform`, `Dynamics.ergodic_tentMap_restrict_Icc`).
  - Section 2.3, Corollary 2.1 (`\label{U(r)-tr-inv}`, lines 247–261), Eq. (2.2) (`\label{tr-1}`,
    line 251), and Eq. (2.3) (`\label{tr-inv}`, line 254): scaling preimage relation
    (`Dynamics.preimage_rescaledTentMapIcc_eq`), normalized Lebesgue preimage equality
    (`Dynamics.volume_preimage_rescaledTentMap_div_eq`), and $t_r$-invariance and ergodicity of
    $\mathcal{U}(r)$ (`Dynamics.measurePreserving_scaleIccHomeomorph`,
    `Dynamics.measurePreserving_rescaledTentMapIcc_uniform`,
    `Dynamics.ergodic_rescaledTentMapIcc_uniform`,
    `Dynamics.measurePreserving_rescaledTentMap_restrict_Icc`,
    `Dynamics.ergodic_rescaledTentMap_restrict_Icc`).
  - Section 3, Remark 3.1 (`\label{ERGO-rem}`, lines 356–359) and Section 4 (lines 417–419):
    uniqueness and scalar proportionality of invariant measures absolutely continuous with respect
    to an ergodic measure (`Dynamics.eq_of_ergodic_measurePreserving_absolutelyContinuous_icc`,
    `Dynamics.exists_eq_smul_of_ergodic_measurePreserving_absolutelyContinuous_icc`,
    `Dynamics.eq_uniformIccMeasure_of_rescaledTentMapIcc`,
    `Dynamics.exists_smul_uniformIccMeasure_of_rescaledTentMapIcc`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Dynamics

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

section UniformIccMeasure

private lemma measurableEmbedding_subtype_coe_Icc (a b : ℝ) :
    MeasurableEmbedding (Subtype.val : Icc a b → ℝ) where
  injective := Subtype.val_injective
  measurable := measurable_subtype_coe
  measurableSet_image' _ := measurableSet_Icc.subtype_image

/-- The uniform Borel probability measure $\mathcal{U}(s)$ on the compact interval $[0, s]$ for
$s > 0$, obtained by rescaling the subtype Lebesgue measure on `Set.Icc (0 : ℝ) s` by $s^{-1}$. -/
noncomputable def uniformIccMeasure (s : ℝ) (hs : 0 < s) : Measure (Icc (0 : ℝ) s) :=
  ENNReal.ofReal ((Units.mk0 s hs.ne')⁻¹).val • (volume : Measure ℝ).comap Subtype.val

/-- Representation of `Dynamics.uniformIccMeasure` as `(ENNReal.ofReal s)⁻¹` times the subtype
comap of Lebesgue measure on $\mathbb{R}$. -/
theorem uniformIccMeasure_def (s : ℝ) (hs : 0 < s) :
    uniformIccMeasure s hs = (ENNReal.ofReal s)⁻¹ • (volume : Measure ℝ).comap Subtype.val := by
  change ENNReal.ofReal ((Units.mk0 s hs.ne')⁻¹).val • (volume : Measure ℝ).comap Subtype.val = _
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, ENNReal.ofReal_inv_of_pos hs]

/-- Evaluation of `Dynamics.uniformIccMeasure` on a subset $A \subseteq [0, s]$ in terms of the
ambient Lebesgue measure of `Subtype.val '' A`. -/
theorem uniformIccMeasure_apply {s : ℝ} (hs : 0 < s) (A : Set (Icc (0 : ℝ) s)) :
    uniformIccMeasure s hs A = (ENNReal.ofReal s)⁻¹ * volume (Subtype.val '' A) := by
  rw [uniformIccMeasure_def, smul_apply, smul_eq_mul,
    (measurableEmbedding_subtype_coe_Icc 0 s).comap_apply]

/-- For every $s > 0$, `Dynamics.uniformIccMeasure s hs` is a Borel probability measure on
$[0, s]$. -/
instance instIsProbabilityMeasureUniformIccMeasure (s : ℝ) (hs : 0 < s) :
    IsProbabilityMeasure (uniformIccMeasure s hs) where
  measure_univ := by
    rw [uniformIccMeasure_apply hs, image_univ, Subtype.range_coe, Real.volume_Icc, sub_zero,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top]

/-- For every $s > 0$, `Dynamics.uniformIccMeasure s hs` assigns measure zero to singletons. -/
instance instNullSingletonClassUniformIccMeasure (s : ℝ) (hs : 0 < s) :
    NullSingletonClass (uniformIccMeasure s hs) where
  measure_singleton x := by
    rw [uniformIccMeasure_apply hs, image_singleton, measure_singleton, mul_zero]

/-- On the unit interval $[0, 1]$, `Dynamics.uniformIccMeasure 1 zero_lt_one` agrees with the
canonical subtype volume `volume`. -/
@[simp]
theorem uniformIccMeasure_one :
    uniformIccMeasure 1 zero_lt_one = (volume : Measure (Icc (0 : ℝ) 1)) := by
  rw [uniformIccMeasure_def, ENNReal.ofReal_one, inv_one, one_smul]
  rfl

/-- Pushing `Dynamics.uniformIccMeasure s hs` forward to $\mathbb{R}$ along `Subtype.val` yields
$s^{-1}$ times Lebesgue measure restricted to $[0, s]$. -/
theorem map_val_uniformIccMeasure {s : ℝ} (hs : 0 < s) :
    (uniformIccMeasure s hs).map Subtype.val =
      (ENNReal.ofReal s)⁻¹ • volume.restrict (Icc 0 s) := by
  rw [uniformIccMeasure_def, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    (measurePreserving_subtype_coe measurableSet_Icc).map_eq]

/-- Cumulative mass $\mathcal{U}(s)([0, x]) = x / s$ of `Dynamics.uniformIccMeasure` on the initial
subinterval `Set.Iic x` for $x \in [0, s]$. -/
theorem uniformIccMeasure_Iic {s : ℝ} (hs : 0 < s) (x : Icc (0 : ℝ) s) :
    uniformIccMeasure s hs (Iic x) = ENNReal.ofReal ((x : ℝ) / s) := by
  have himg : Subtype.val '' (Iic x : Set (Icc (0 : ℝ) s)) = Icc (0 : ℝ) (x : ℝ) := by
    ext y
    simp only [mem_image, mem_Iic, mem_Icc]
    exact ⟨fun ⟨z, hzx, hzy⟩ ↦ ⟨hzy ▸ z.2.1, hzy ▸ Subtype.coe_le_coe.mpr hzx⟩,
      fun ⟨hy0, hyx⟩ ↦ ⟨⟨y, hy0, hyx.trans x.2.2⟩, Subtype.mk_le_mk.mpr hyx, rfl⟩⟩
  rw [uniformIccMeasure_apply hs, himg, Real.volume_Icc, sub_zero, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), ENNReal.ofReal_inv_of_pos hs]

end UniformIccMeasure

section RescaledTentMap

/-- The rescaled tent map $t_r : \mathbb{R} \to \mathbb{R}$ at scale $r \in \mathbb{R}$, defined by
$t_r(x) = 2 \min(x, r - x)$. -/
def rescaledTentMap (r x : ℝ) : ℝ :=
  2 * min x (r - x)

/-- Definitional unfolding of `Dynamics.rescaledTentMap`. -/
theorem rescaledTentMap_def (r : ℝ) :
    rescaledTentMap r = fun x ↦ 2 * min x (r - x) := rfl

@[simp, grind =]
theorem rescaledTentMap_apply (r x : ℝ) :
    rescaledTentMap r x = 2 * min x (r - x) := rfl

/-- For every $r \in \mathbb{R}$, `Dynamics.rescaledTentMap r` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_rescaledTentMap (r : ℝ) : Continuous (rescaledTentMap r) := by
  rw [rescaledTentMap_def]
  fun_prop

/-- For every $r \in \mathbb{R}$, `Dynamics.rescaledTentMap r` is Borel measurable on
$\mathbb{R}$. -/
@[fun_prop]
theorem measurable_rescaledTentMap (r : ℝ) : Measurable (rescaledTentMap r) :=
  (continuous_rescaledTentMap r).measurable

/-- Left endpoint evaluation: when $0 \le r$, $t_r(0) = 0$. -/
theorem rescaledTentMap_zero {r : ℝ} (hr : 0 ≤ r) : rescaledTentMap r 0 = 0 := by
  rw [rescaledTentMap_apply, sub_zero, min_eq_left hr, mul_zero]

/-- Right endpoint evaluation: when $0 \le r$, $t_r(r) = 0$. -/
theorem rescaledTentMap_self {r : ℝ} (hr : 0 ≤ r) : rescaledTentMap r r = 0 := by
  rw [rescaledTentMap_apply, sub_self, min_eq_right hr, mul_zero]

/-- Midpoint peak evaluation: $t_r(r / 2) = r$ for every $r \in \mathbb{R}$. -/
theorem rescaledTentMap_half (r : ℝ) : rescaledTentMap r (r / 2) = r := by
  rw [rescaledTentMap_apply, show r - r / 2 = r / 2 by ring, min_self]
  ring

/-- Left-branch evaluation: when $x \le r / 2$, $t_r(x) = 2 x$. -/
theorem rescaledTentMap_of_le_half {r x : ℝ} (hx : x ≤ r / 2) :
    rescaledTentMap r x = 2 * x := by
  rw [rescaledTentMap_apply, min_eq_left (by linarith)]

/-- Right-branch evaluation: when $r / 2 \le x$, $t_r(x) = 2 (r - x)$. -/
theorem rescaledTentMap_of_half_le {r x : ℝ} (hx : r / 2 ≤ x) :
    rescaledTentMap r x = 2 * (r - x) := by
  rw [rescaledTentMap_apply, min_eq_right (by linarith)]

/-- Piecewise conditional formula $t_r(x) = 2 x$ for $x \le r / 2$ and $2 (r - x)$ otherwise. -/
theorem rescaledTentMap_eq_ite (r x : ℝ) :
    rescaledTentMap r x = if x ≤ r / 2 then 2 * x else 2 * (r - x) := by
  split_ifs with hx
  · exact rescaledTentMap_of_le_half hx
  · exact rescaledTentMap_of_half_le (le_of_not_ge hx)

/-- Reflection symmetry $t_r(r - x) = t_r(x)$ across the midpoint $r / 2$. -/
theorem rescaledTentMap_sub_self (r x : ℝ) :
    rescaledTentMap r (r - x) = rescaledTentMap r x := by
  rw [rescaledTentMap_apply, rescaledTentMap_apply, sub_sub_cancel, min_comm]

/-- At unit scale $r = 1$, `Dynamics.rescaledTentMap 1` coincides with `Dynamics.tentMap`. -/
@[simp]
theorem rescaledTentMap_one : rescaledTentMap 1 = tentMap := by
  ext x
  rw [rescaledTentMap_apply, tentMap_eq_tentMapFamily_two_apply, tentMapFamily_apply]

/-- Homothety identity $t_r(x) = r \, T_2(x / r)$ relating `Dynamics.rescaledTentMap r` to
`Dynamics.tentMap` for $r > 0$. -/
theorem rescaledTentMap_eq_mul_tentMap_div {r : ℝ} (hr : 0 < r) (x : ℝ) :
    rescaledTentMap r x = r * tentMap (x / r) := by
  rw [rescaledTentMap_apply, tentMap_eq_tentMapFamily_two_apply, tentMapFamily_apply,
    show r * (2 * min (x / r) (1 - x / r)) = 2 * (r * min (x / r) (1 - x / r)) by ring,
    mul_min_of_nonneg _ _ hr.le, mul_div_cancel₀ x hr.ne', mul_sub, mul_one,
    mul_div_cancel₀ x hr.ne']

/-- When $0 \le r$, `Dynamics.rescaledTentMap r` maps $[0, r]$ into $[0, r]$. -/
theorem mapsTo_rescaledTentMap_Icc {r : ℝ} (hr : 0 ≤ r) :
    MapsTo (rescaledTentMap r) (Icc 0 r) (Icc 0 r) := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · rintro x ⟨hx0, hxr⟩
    rw [le_antisymm hxr hx0, rescaledTentMap_apply]
    exact ⟨by norm_num, by norm_num⟩
  · rintro x ⟨hx0, hxr⟩
    rw [rescaledTentMap_eq_mul_tentMap_div hr_pos]
    have hmem : tentMap (x / r) ∈ Icc (0 : ℝ) 1 :=
      mapsTo_tentMap_Icc ⟨div_nonneg hx0 hr_pos.le, (div_le_one hr_pos).mpr hxr⟩
    exact ⟨mul_nonneg hr_pos.le hmem.1, mul_le_of_le_one_right hr_pos.le hmem.2⟩

/-- Restriction $t_r : [0, r] \to [0, r]$ of `Dynamics.rescaledTentMap r` to `Set.Icc (0 : ℝ) r`
for $0 \le r$. -/
def rescaledTentMapIcc (r : ℝ) (hr : 0 ≤ r) : Icc (0 : ℝ) r → Icc (0 : ℝ) r :=
  (mapsTo_rescaledTentMap_Icc hr).restrict (rescaledTentMap r) (Icc 0 r) (Icc 0 r)

/-- Definitional unfolding of `Dynamics.rescaledTentMapIcc`. -/
theorem rescaledTentMapIcc_def (r : ℝ) (hr : 0 ≤ r) :
    rescaledTentMapIcc r hr =
      (mapsTo_rescaledTentMap_Icc hr).restrict (rescaledTentMap r) (Icc 0 r) (Icc 0 r) := rfl

@[simp, grind =]
theorem coe_rescaledTentMapIcc {r : ℝ} (hr : 0 ≤ r) (x : Icc (0 : ℝ) r) :
    (rescaledTentMapIcc r hr x : ℝ) = rescaledTentMap r x := rfl

/-- Continuity of `Dynamics.rescaledTentMapIcc r hr` on $[0, r]$. -/
@[continuity, fun_prop]
theorem continuous_rescaledTentMapIcc {r : ℝ} (hr : 0 ≤ r) :
    Continuous (rescaledTentMapIcc r hr) :=
  Continuous.subtype_mk ((continuous_rescaledTentMap r).comp continuous_subtype_val) _

/-- Borel measurability of `Dynamics.rescaledTentMapIcc r hr` on $[0, r]$. -/
@[fun_prop]
theorem measurable_rescaledTentMapIcc {r : ℝ} (hr : 0 ≤ r) :
    Measurable (rescaledTentMapIcc r hr) :=
  (continuous_rescaledTentMapIcc hr).measurable

/-- At $r = 1$, `Dynamics.rescaledTentMapIcc 1 zero_le_one` agrees with `Dynamics.tentMapIcc`. -/
@[simp]
theorem rescaledTentMapIcc_one : rescaledTentMapIcc 1 zero_le_one = tentMapIcc := by
  ext x
  rw [coe_rescaledTentMapIcc, coe_tentMapIcc, rescaledTentMap_one]

/-- The linear scaling homeomorphism $[0, 1] \simeq_t [0, r]$ sending $x \mapsto r x$ with inverse
$y \mapsto y / r$ for $r > 0$. -/
noncomputable def scaleIccHomeomorph {r : ℝ} (hr : 0 < r) :
    Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) r where
  toFun x := ⟨r * (x : ℝ), mul_nonneg hr.le x.2.1, mul_le_of_le_one_right hr.le x.2.2⟩
  invFun y := ⟨(y : ℝ) / r, div_nonneg y.2.1 hr.le, (div_le_one hr).mpr y.2.2⟩
  left_inv x := Subtype.ext (mul_div_cancel_left₀ (x : ℝ) hr.ne')
  right_inv y := Subtype.ext (mul_div_cancel₀ (y : ℝ) hr.ne')
  continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.div_const r) _

/-- Definitional formula for `Dynamics.scaleIccHomeomorph`. -/
theorem scaleIccHomeomorph_def {r : ℝ} (hr : 0 < r) (x : Icc (0 : ℝ) 1) :
    scaleIccHomeomorph hr x =
      ⟨r * (x : ℝ), mul_nonneg hr.le x.2.1, mul_le_of_le_one_right hr.le x.2.2⟩ := rfl

@[simp, grind =]
theorem coe_scaleIccHomeomorph_apply {r : ℝ} (hr : 0 < r) (x : Icc (0 : ℝ) 1) :
    (scaleIccHomeomorph hr x : ℝ) = r * (x : ℝ) := rfl

@[simp, grind =]
theorem coe_scaleIccHomeomorph_symm_apply {r : ℝ} (hr : 0 < r) (y : Icc (0 : ℝ) r) :
    ((scaleIccHomeomorph hr).symm y : ℝ) = (y : ℝ) / r := rfl

/-- Topological conjugacy $r \, T_2(x) = t_r(r x)$ from `Dynamics.tentMapIcc` to
`Dynamics.rescaledTentMapIcc r hr.le` via `Dynamics.scaleIccHomeomorph`. -/
theorem semiconj_scaleIccHomeomorph {r : ℝ} (hr : 0 < r) :
    Semiconj (scaleIccHomeomorph hr) tentMapIcc (rescaledTentMapIcc r hr.le) := fun x ↦
  Subtype.ext <| by
    rw [coe_scaleIccHomeomorph_apply, coe_tentMapIcc, coe_rescaledTentMapIcc,
      coe_scaleIccHomeomorph_apply, rescaledTentMap_eq_mul_tentMap_div hr,
      mul_div_cancel_left₀ (x : ℝ) hr.ne']

/-- Inverse topological conjugacy $t_r(y) / r = T_2(y / r)$ from
`Dynamics.rescaledTentMapIcc r hr.le` to `Dynamics.tentMapIcc`. -/
theorem semiconj_scaleIccHomeomorph_symm {r : ℝ} (hr : 0 < r) :
    Semiconj (scaleIccHomeomorph hr).symm (rescaledTentMapIcc r hr.le) tentMapIcc := fun y ↦
  (scaleIccHomeomorph hr).injective <| by
    have h := semiconj_scaleIccHomeomorph hr ((scaleIccHomeomorph hr).symm y)
    rw [(scaleIccHomeomorph hr).apply_symm_apply] at h
    rw [(scaleIccHomeomorph hr).apply_symm_apply, h]

/-- `Dynamics.scaleIccHomeomorph hr` pushes the uniform measure $\mathcal{U}(1)$ on $[0, 1]$
forward to the uniform measure $\mathcal{U}(r)$ on $[0, r]$. -/
theorem measurePreserving_scaleIccHomeomorph {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (scaleIccHomeomorph hr)
      (uniformIccMeasure 1 zero_lt_one) (uniformIccMeasure r hr) := by
  refine ⟨(scaleIccHomeomorph hr).continuous.measurable, ?_⟩
  ext A hA
  rw [(scaleIccHomeomorph hr).measurableEmbedding.map_apply,
    uniformIccMeasure_apply zero_lt_one, uniformIccMeasure_apply hr,
    ENNReal.ofReal_one, inv_one, one_mul]
  have hpre : Subtype.val '' (scaleIccHomeomorph hr ⁻¹' A) =
      (fun z : ℝ ↦ r • z) ⁻¹' (Subtype.val '' A) := by
    ext z
    simp only [mem_image, mem_preimage, smul_eq_mul]
    refine ⟨fun ⟨x, hxA, hxz⟩ ↦ ⟨scaleIccHomeomorph hr x, hxA, ?_⟩,
      fun ⟨y, hyA, hyz⟩ ↦ ?_⟩
    · rw [← hxz, coe_scaleIccHomeomorph_apply]
    · have hz0 : 0 ≤ z := nonneg_of_mul_nonneg_right (hyz ▸ y.2.1) hr
      have hz1 : z ≤ 1 := by nlinarith [y.2.2]
      refine ⟨⟨z, hz0, hz1⟩, ?_, rfl⟩
      have heq : scaleIccHomeomorph hr ⟨z, hz0, hz1⟩ = y := Subtype.ext hyz.symm
      rwa [heq]
  rw [hpre, Measure.addHaar_preimage_smul volume hr.ne', Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr hr), ENNReal.ofReal_inv_of_pos hr]

/-- `(Dynamics.scaleIccHomeomorph hr).symm` pushes the uniform measure $\mathcal{U}(r)$ on $[0, r]$
forward to $\mathcal{U}(1)$ on $[0, 1]$. -/
theorem measurePreserving_scaleIccHomeomorph_symm {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (scaleIccHomeomorph hr).symm
      (uniformIccMeasure r hr) (uniformIccMeasure 1 zero_lt_one) :=
  (measurePreserving_scaleIccHomeomorph hr).symm (scaleIccHomeomorph hr).toMeasurableEquiv

/-- Preimage scaling relation $t_r^{-1}(A) = r \cdot T_2^{-1}(A / r)$ on $[0, r]$ via
`Dynamics.scaleIccHomeomorph`. -/
theorem preimage_rescaledTentMapIcc_eq {r : ℝ} (hr : 0 < r) (A : Set (Icc (0 : ℝ) r)) :
    rescaledTentMapIcc r hr.le ⁻¹' A =
      scaleIccHomeomorph hr '' (tentMapIcc ⁻¹' ((scaleIccHomeomorph hr).symm '' A)) := by
  let e := scaleIccHomeomorph hr
  ext y
  simp only [mem_preimage, mem_image]
  refine ⟨fun hy ↦ ⟨e.symm y, ⟨rescaledTentMapIcc r hr.le y, hy, ?_⟩, e.apply_symm_apply y⟩, ?_⟩
  · exact semiconj_scaleIccHomeomorph_symm hr y
  · rintro ⟨x, ⟨z, hzA, hzx⟩, rfl⟩
    have hz : e (tentMapIcc x) = z := by
      rw [← hzx]
      exact e.apply_symm_apply z
    rwa [← semiconj_scaleIccHomeomorph hr x, hz]

end RescaledTentMap

section IrrationalTentOrbit

/-- Piecewise conditional formula for `Dynamics.tentMap` on $\mathbb{R}$:
$T_2(x) = 2 x$ if $x \le 1 / 2$ and $2 (1 - x)$ if $x > 1 / 2$. -/
theorem tentMap_eq_ite (x : ℝ) :
    tentMap x = if x ≤ 1 / 2 then 2 * x else 2 * (1 - x) := by
  rw [← rescaledTentMap_one, rescaledTentMap_eq_ite]

/-- Piecewise conditional formula for `Dynamics.tentMapIcc` on $[0, 1]$. -/
theorem coe_tentMapIcc_eq_ite (x : Icc (0 : ℝ) 1) :
    (tentMapIcc x : ℝ) = if (x : ℝ) ≤ 1 / 2 then 2 * (x : ℝ) else 2 * (1 - (x : ℝ)) :=
  tentMap_eq_ite x

private lemma exists_int_tentMap_iterate (x₀ : ℝ) (k : ℕ) :
    ∃ a ε : ℤ, (ε = 1 ∨ ε = -1) ∧ tentMap^[k] x₀ = (a : ℝ) + (ε : ℝ) * (2 : ℝ) ^ k * x₀ := by
  induction k with
  | zero =>
    exact ⟨0, 1, Or.inl rfl, by simp⟩
  | succ k ih =>
    obtain ⟨a, ε, hε, hk⟩ := ih
    rw [Function.iterate_succ_apply', hk, tentMap_eq_ite]
    split_ifs with hle
    · refine ⟨2 * a, ε, hε, ?_⟩
      push_cast
      ring
    · refine ⟨2 - 2 * a, -ε, ?_, ?_⟩
      · rcases hε with rfl | rfl <;> simp
      · push_cast
        ring

private lemma tentMap_iterate_ne_of_lt_of_irrational {x₀ : ℝ} (hx₀ : Irrational x₀)
    {m n : ℕ} (hmn : m < n) : tentMap^[m] x₀ ≠ tentMap^[n] x₀ := by
  intro heq
  obtain ⟨am, εm, hεm, hm⟩ := exists_int_tentMap_iterate x₀ m
  obtain ⟨an, εn, hεn, hn⟩ := exists_int_tentMap_iterate x₀ n
  let c : ℤ := εn * (2 : ℤ) ^ n - εm * (2 : ℤ) ^ m
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
  have hpow_lt : (2 : ℤ) ^ m < (2 : ℤ) ^ n :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℤ) < 2) hmn
  have hc_ne : c ≠ 0 := by
    dsimp [c]
    rcases hεn with rfl | rfl <;> rcases hεm with rfl | rfl <;> omega
  have hc_real : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc_ne
  have hlin : (am : ℝ) - (an : ℝ) = x₀ * (c : ℝ) := by
    have hsub : tentMap^[n] x₀ - tentMap^[m] x₀ = 0 := sub_eq_zero.mpr heq.symm
    rw [hm, hn] at hsub
    dsimp [c]
    push_cast
    linarith
  refine hx₀ ⟨(am - an : ℚ) / (c : ℚ), ?_⟩
  push_cast
  exact (div_eq_iff hc_real).mpr hlin

/-- Every forward orbit $n \mapsto T_2^{[n]}(x_0)$ of `Dynamics.tentMap` starting at an irrational
point $x_0 \in \mathbb{R}$ is injective. -/
theorem injective_iterate_tentMap_of_irrational {x₀ : ℝ} (hx₀ : Irrational x₀) :
    Injective (fun n : ℕ ↦ tentMap^[n] x₀) := by
  intro m n heq
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (tentMap_iterate_ne_of_lt_of_irrational hx₀ hlt heq).elim
  · rfl
  · exact (tentMap_iterate_ne_of_lt_of_irrational hx₀ hgt heq.symm).elim

/-- Every forward orbit $n \mapsto T_2^{[n]}(x_0)$ of `Dynamics.tentMapIcc` on $[0, 1]$ starting at
a point $x_0 \in [0, 1]$ with irrational real value is injective. -/
theorem injective_iterate_tentMapIcc_of_irrational {x₀ : Icc (0 : ℝ) 1}
    (hx₀ : Irrational (x₀ : ℝ)) :
    Injective (fun n : ℕ ↦ tentMapIcc^[n] x₀) := fun _ _ heq ↦
  injective_iterate_tentMap_of_irrational hx₀ (by simpa using congrArg Subtype.val heq)

end IrrationalTentOrbit

section ErgodicityCharacterizations

/-- On $[0, s]$, a Borel measurable map $T : [0, s] \to [0, s]$ preserves a Borel measure $\pi$ if
and only if $\pi(T^{-1}(A)) = \pi(A)$ for every Borel subset $A \subseteq [0, s]$. -/
theorem measurePreserving_icc_iff_forall_measurableSet_preimage {s : ℝ}
    {T : Icc (0 : ℝ) s → Icc (0 : ℝ) s} (hT : Measurable T) (π : Measure (Icc (0 : ℝ) s)) :
    MeasurePreserving T π π ↔
      ∀ A : Set (Icc (0 : ℝ) s), MeasurableSet A → π (T ⁻¹' A) = π A :=
  ⟨fun hmp A hA ↦ hmp.measure_preimage hA.nullMeasurableSet,
    fun h ↦ ⟨hT, Measure.ext fun A hA ↦ by rw [Measure.map_apply hT hA, h A hA]⟩⟩

/-- On $[0, s]$ equipped with a Borel probability measure $\pi$, a self-map $T$ is ergodic with
respect to $\pi$ if and only if $T$ preserves $\pi$ and every Borel subset $A \subseteq [0, s]$
satisfying $\pi(T^{-1}(A) \triangle A) = 0$ has $\pi(A) = 0$ or $\pi(A) = 1$. -/
theorem ergodic_icc_iff_measurePreserving_and_symmDiff {s : ℝ}
    {T : Icc (0 : ℝ) s → Icc (0 : ℝ) s} (π : Measure (Icc (0 : ℝ) s)) [IsProbabilityMeasure π] :
    Ergodic T π ↔
      MeasurePreserving T π π ∧
        ∀ A : Set (Icc (0 : ℝ) s), MeasurableSet A →
          π (symmDiff (T ⁻¹' A) A) = 0 → π A = 0 ∨ π A = 1 := by
  refine ⟨fun herg ↦ ⟨herg.toMeasurePreserving, fun A hA hsd ↦ ?_⟩, fun ⟨hmp, h⟩ ↦ ?_⟩
  · rw [Set.symmDiff_def, measure_union_null_iff, ← ae_eq_set] at hsd
    exact herg.prob_eq_zero_or_one hA.nullMeasurableSet hsd
  · refine Ergodic.of_preimage_eq hmp fun A hA hinv ↦ ?_
    have hsd : π (symmDiff (T ⁻¹' A) A) = 0 := by
      rw [hinv, symmDiff_self, bot_eq_empty, measure_empty]
    rcases h A hA hsd with h0 | h1
    · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr h0))
    · have hc : π Aᶜ = 0 := (prob_compl_eq_zero_iff hA).mpr h1
      exact eventuallyEmptyOrUniv_iff'.mpr (Or.inr (ae_eq_univ.mpr hc))

/-- A $\pi$-preserving transformation $T : [0, s] \to [0, s]$ of a Borel probability space fails
to be ergodic if and only if there exists a strictly invariant Borel set $A$ ($T^{-1}(A) = A$)
with $0 < \pi(A) < 1$. -/
theorem not_ergodic_icc_iff_exists_preimage_eq {s : ℝ}
    {T : Icc (0 : ℝ) s → Icc (0 : ℝ) s} {π : Measure (Icc (0 : ℝ) s)} [IsProbabilityMeasure π]
    (hT : MeasurePreserving T π π) :
    ¬ Ergodic T π ↔
      ∃ A : Set (Icc (0 : ℝ) s), MeasurableSet A ∧ T ⁻¹' A = A ∧ 0 < π A ∧ π A < 1 := by
  refine ⟨fun hne ↦ ?_, ?_⟩
  · by_contra! hall
    refine hne (Ergodic.of_preimage_eq hT fun A hA hinv ↦ ?_)
    rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ, prob_compl_eq_zero_iff hA]
    by_contra! hboth
    have hpos : 0 < π A := pos_iff_ne_zero.mpr hboth.1
    have hlt1 : π A < 1 := lt_of_le_of_ne prob_le_one hboth.2
    exact not_lt_of_ge (hall A hA hinv hpos) hlt1
  · rintro ⟨A, hA, hinv, hpos, hlt1⟩ herg
    have hinv_ae : T ⁻¹' A =ᵐ[π] A := by rw [hinv]
    rcases herg.prob_eq_zero_or_one hA.nullMeasurableSet hinv_ae with h0 | h1
    · exact hpos.ne' h0
    · exact hlt1.ne h1

end ErgodicityCharacterizations

section TentMapErgodicity

private noncomputable def circleToLogisticIcc (z : UnitAddCircle) : Icc (0 : ℝ) 1 :=
  ⟨circleToLogisticMap z, circleToLogisticMap_mem_Icc z⟩

private noncomputable def circleToTentIcc (z : UnitAddCircle) : Icc (0 : ℝ) 1 :=
  ulamHomeomorphIcc.symm (circleToLogisticIcc z)

private lemma measurable_circleToTentIcc : Measurable circleToTentIcc :=
  (ulamHomeomorphIcc.symm.continuous.comp
    (Continuous.subtype_mk continuous_circleToLogisticMap circleToLogisticMap_mem_Icc)).measurable

private lemma semiconj_circleToTentIcc :
    Semiconj circleToTentIcc (circleMulMap 2) tentMapIcc := by
  have hlog : Semiconj circleToLogisticIcc (circleMulMap 2) logisticFourIcc := fun z ↦
    Subtype.ext <| by
      change circleToLogisticMap (circleMulMap 2 z) = logisticMap 4 (circleToLogisticMap z)
      rw [← fullLogisticMap_def]
      exact semiconj_circleToLogisticMap z
  intro z
  change ulamHomeomorphIcc.symm (circleToLogisticIcc (circleMulMap 2 z)) =
    tentMapIcc (ulamHomeomorphIcc.symm (circleToLogisticIcc z))
  rw [hlog z, semiconj_ulamHomeomorphIcc_symm]

private lemma measurePreserving_circleToTentIcc :
    MeasurePreserving circleToTentIcc
      (volume : Measure UnitAddCircle) (uniformIccMeasure 1 zero_lt_one) := by
  refine ⟨measurable_circleToTentIcc, ?_⟩
  let g : Icc (0 : ℝ) 1 → ℝ := Subtype.val ∘ ulamHomeomorphIcc
  have hg : MeasurableEmbedding g :=
    unitInterval.measurableEmbedding_coe.comp ulamHomeomorphIcc.measurableEmbedding
  refine hg.map_injective ?_
  have hcomp1 : g ∘ circleToTentIcc = circleToLogisticMap := by
    ext z
    change (ulamHomeomorphIcc (ulamHomeomorphIcc.symm (circleToLogisticIcc z)) : ℝ) =
      circleToLogisticMap z
    rw [ulamHomeomorphIcc.apply_symm_apply]
    rfl
  have hcomp2 : g = ulamVonNeumannMap ∘ Subtype.val := by
    ext x
    exact coe_ulamHomeomorphIcc_apply x
  rw [Measure.map_map hg.measurable measurable_circleToTentIcc, hcomp1,
    measurePreserving_circleToLogisticMap.map_eq, uniformIccMeasure_one, hcomp2,
    ← Measure.map_map continuous_ulamVonNeumannMap.measurable measurable_subtype_coe,
    unitInterval.measurePreserving_coe.map_eq, ← arcsineMeasure_def]

/-- The full tent map `Dynamics.tentMapIcc` on $[0, 1]$ is ergodic with respect to the uniform
probability measure $\mathcal{U}(1)$. -/
theorem ergodic_tentMapIcc_uniform :
    Ergodic tentMapIcc (uniformIccMeasure 1 zero_lt_one) :=
  measurePreserving_circleToTentIcc.ergodic_of_ergodic_semiconj
    (ergodic_circleMulMap (le_refl 2))
    (rescaledTentMapIcc_one ▸ measurable_rescaledTentMapIcc zero_le_one)
    semiconj_circleToTentIcc

/-- The full tent map `Dynamics.tentMapIcc` preserves the uniform probability measure
$\mathcal{U}(1)$ on $[0, 1]$. -/
theorem measurePreserving_tentMapIcc_uniform :
    MeasurePreserving tentMapIcc
      (uniformIccMeasure 1 zero_lt_one) (uniformIccMeasure 1 zero_lt_one) :=
  ergodic_tentMapIcc_uniform.toMeasurePreserving

/-- `Dynamics.tentMap` on $\mathbb{R}$ is ergodic with respect to Lebesgue measure restricted to
$[0, 1]$. -/
theorem ergodic_tentMap_restrict_Icc :
    Ergodic tentMap (volume.restrict (Icc (0 : ℝ) 1)) := by
  have hmp : MeasurePreserving (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
      (uniformIccMeasure 1 zero_lt_one) (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [uniformIccMeasure_one]
    exact unitInterval.measurePreserving_coe
  exact hmp.ergodic_of_ergodic_semiconj ergodic_tentMapIcc_uniform
    continuous_tentMap.measurable coe_tentMapIcc

/-- For every $r > 0$, the rescaled tent map `Dynamics.rescaledTentMapIcc r hr.le` on $[0, r]$ is
ergodic with respect to the uniform probability measure $\mathcal{U}(r)$. -/
theorem ergodic_rescaledTentMapIcc_uniform {r : ℝ} (hr : 0 < r) :
    Ergodic (rescaledTentMapIcc r hr.le) (uniformIccMeasure r hr) :=
  (measurePreserving_scaleIccHomeomorph hr).ergodic_of_ergodic_semiconj
    ergodic_tentMapIcc_uniform (measurable_rescaledTentMapIcc hr.le)
    (semiconj_scaleIccHomeomorph hr)

/-- For every $r > 0$, the rescaled tent map `Dynamics.rescaledTentMapIcc r hr.le` preserves the
uniform probability measure $\mathcal{U}(r)$ on $[0, r]$. -/
theorem measurePreserving_rescaledTentMapIcc_uniform {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (rescaledTentMapIcc r hr.le)
      (uniformIccMeasure r hr) (uniformIccMeasure r hr) :=
  (ergodic_rescaledTentMapIcc_uniform hr).toMeasurePreserving

/-- Normalized Lebesgue invariance $|t_r^{-1}(A) \cap [0, r]| / r = |A| / r$ for every Borel subset
$A \subseteq [0, r]$ and scale $r > 0$. -/
theorem volume_preimage_rescaledTentMap_div_eq {r : ℝ} (hr : 0 < r) {A : Set ℝ}
    (hA : MeasurableSet A) (hA_sub : A ⊆ Icc 0 r) :
    volume {x ∈ Icc 0 r | rescaledTentMap r x ∈ A} / ENNReal.ofReal r =
      volume A / ENNReal.ofReal r := by
  let A' : Set (Icc (0 : ℝ) r) := Subtype.val ⁻¹' A
  have hA' : MeasurableSet A' := hA.preimage measurable_subtype_coe
  have hmp :=
    (measurePreserving_rescaledTentMapIcc_uniform hr).measure_preimage hA'.nullMeasurableSet
  rw [uniformIccMeasure_apply hr, uniformIccMeasure_apply hr] at hmp
  have himg_pre : Subtype.val '' (rescaledTentMapIcc r hr.le ⁻¹' A') =
      {x ∈ Icc 0 r | rescaledTentMap r x ∈ A} := by
    ext x
    simp only [A', mem_image, mem_preimage, coe_rescaledTentMapIcc, mem_ofPred_eq]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.2, hyx ▸ hy⟩,
      fun ⟨hxI, hxA⟩ ↦ ⟨⟨x, hxI⟩, hxA, rfl⟩⟩
  have himg_A : Subtype.val '' A' = A := by
    dsimp [A']
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hA_sub]
  rw [himg_pre, himg_A] at hmp
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm, hmp, mul_comm]

/-- For every $r > 0$, `Dynamics.rescaledTentMap r` on $\mathbb{R}$ is ergodic with respect to
Lebesgue measure restricted to $[0, r]$. -/
theorem ergodic_rescaledTentMap_restrict_Icc {r : ℝ} (hr : 0 < r) :
    Ergodic (rescaledTentMap r) (volume.restrict (Icc (0 : ℝ) r)) := by
  have hmp : MeasurePreserving (Subtype.val : Icc (0 : ℝ) r → ℝ)
      (uniformIccMeasure r hr) ((ENNReal.ofReal r)⁻¹ • volume.restrict (Icc (0 : ℝ) r)) :=
    ⟨measurable_subtype_coe, map_val_uniformIccMeasure hr⟩
  have herg_smul : Ergodic (rescaledTentMap r)
      ((ENNReal.ofReal r)⁻¹ • volume.restrict (Icc (0 : ℝ) r)) :=
    hmp.ergodic_of_ergodic_semiconj (ergodic_rescaledTentMapIcc_uniform hr)
      (measurable_rescaledTentMap r) (coe_rescaledTentMapIcc hr.le)
  have hcancel : ENNReal.ofReal r • ((ENNReal.ofReal r)⁻¹ • volume.restrict (Icc (0 : ℝ) r)) =
      volume.restrict (Icc (0 : ℝ) r) := by
    rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top,
      one_smul]
  exact hcancel ▸ herg_smul.smul_measure (ENNReal.ofReal r)

/-- For every $r > 0$, `Dynamics.rescaledTentMap r` preserves Lebesgue measure restricted to
$[0, r]$. -/
theorem measurePreserving_rescaledTentMap_restrict_Icc {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (rescaledTentMap r)
      (volume.restrict (Icc (0 : ℝ) r)) (volume.restrict (Icc (0 : ℝ) r)) :=
  (ergodic_rescaledTentMap_restrict_Icc hr).toMeasurePreserving

end TentMapErgodicity

section AbsoluteContinuityUniqueness

/-- If $\pi$ and $\sigma$ are $T$-invariant Borel probability measures on $[0, s]$, $\pi$ is
ergodic under $T$, and $\sigma \ll \pi$, then $\sigma = \pi$. -/
theorem eq_of_ergodic_measurePreserving_absolutelyContinuous_icc {s : ℝ}
    {T : Icc (0 : ℝ) s → Icc (0 : ℝ) s} {π σ : Measure (Icc (0 : ℝ) s)}
    [IsProbabilityMeasure π] [IsProbabilityMeasure σ]
    (hπ : Ergodic T π) (hσ : MeasurePreserving T σ σ) (hσπ : σ ≪ π) :
    σ = π :=
  hπ.eq_of_absolutelyContinuous hσ hσπ

/-- If $\pi$ and $\sigma$ are finite $T$-invariant Borel measures on $[0, s]$, $\pi$ is ergodic
under $T$, and $\sigma \ll \pi$, then $\sigma = c \cdot \pi$ for some scalar $c \in [0, \infty]$. -/
theorem exists_eq_smul_of_ergodic_measurePreserving_absolutelyContinuous_icc {s : ℝ}
    {T : Icc (0 : ℝ) s → Icc (0 : ℝ) s} {π σ : Measure (Icc (0 : ℝ) s)}
    [IsFiniteMeasure π] [IsFiniteMeasure σ]
    (hπ : Ergodic T π) (hσ : MeasurePreserving T σ σ) (hσπ : σ ≪ π) :
    ∃ c : ℝ≥0∞, σ = c • π :=
  hπ.eq_smul_of_absolutelyContinuous hσ hσπ

/-- Any $t_r$-invariant Borel probability measure $\sigma$ on $[0, r]$ ($r > 0$) that is absolutely
continuous with respect to $\mathcal{U}(r)$ equals $\mathcal{U}(r)$. -/
theorem eq_uniformIccMeasure_of_rescaledTentMapIcc {r : ℝ} (hr : 0 < r)
    {σ : Measure (Icc (0 : ℝ) r)} [IsProbabilityMeasure σ]
    (hσ : MeasurePreserving (rescaledTentMapIcc r hr.le) σ σ)
    (hσ_ac : σ ≪ uniformIccMeasure r hr) :
    σ = uniformIccMeasure r hr :=
  eq_of_ergodic_measurePreserving_absolutelyContinuous_icc
    (ergodic_rescaledTentMapIcc_uniform hr) hσ hσ_ac

/-- Any finite $t_r$-invariant Borel measure $\sigma$ on $[0, r]$ ($r > 0$) that is absolutely
continuous with respect to $\mathcal{U}(r)$ is a finite nonnegative scalar multiple
$\sigma = c \cdot \mathcal{U}(r)$ with $c \in \mathbb{R}_{\ge 0}$. -/
theorem exists_smul_uniformIccMeasure_of_rescaledTentMapIcc {r : ℝ} (hr : 0 < r)
    {σ : Measure (Icc (0 : ℝ) r)} [IsFiniteMeasure σ]
    (hσ : MeasurePreserving (rescaledTentMapIcc r hr.le) σ σ)
    (hσ_ac : σ ≪ uniformIccMeasure r hr) :
    ∃ c : ℝ≥0, σ = (c : ℝ≥0∞) • uniformIccMeasure r hr := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_ergodic_measurePreserving_absolutelyContinuous_icc
    (ergodic_rescaledTentMapIcc_uniform hr) hσ hσ_ac
  have hc_top : c ≠ ⊤ := by
    have huniv : σ univ = c := by
      rw [hc, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact huniv ▸ measure_ne_top σ univ
  exact ⟨c.toNNReal, by rwa [ENNReal.coe_toNNReal hc_top]⟩

end AbsoluteContinuityUniqueness

end Dynamics
