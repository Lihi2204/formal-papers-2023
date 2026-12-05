module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puck te Rietmole, Marc Uetz, "Sequencing
   Stochastic Jobs with a Single Sample", arXiv:2308.11461 (v1),
   https://arxiv.org/abs/2308.11461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11461.RelativeOptimalityGap

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density

/-!
# Iterated Integrals and Symmetric Processing Time Distributions (Section 5.1)

This module formalizes Observation 5.1 and Subsection 5.1 (including Figure 1's centered
right-triangle domains, 2D change-of-variables surface integrals, double reflection, and Fubini
diagonal-strip representation) of Puck te Rietmole and Marc Uetz, *Sequencing Stochastic Jobs
with a Single Sample* (`arXiv:2308.11461v1`), inside `namespace Papers.«arxiv-2308.11461»` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.11461».probOrder_SAM_observation`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_eq_intervalIntegral`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_eq_full_Iic`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_rev_eq_full_Ici`: Observation 5.1 iterated-integral
  formulas derived from `SAM.dist` and `HasDensity` on product Lebesgue measure.
* `Papers.«arxiv-2308.11461».IsSymmetricDensity`,
  `Papers.«arxiv-2308.11461».Instance.IsSymmetric`: densities symmetric around their expected
  processing time $f(E - x) = f(E + x)$ and symmetric scheduling instances.
* `Papers.«arxiv-2308.11461».symmetricTriangleJK`,
  `Papers.«arxiv-2308.11461».symmetricTriangleKJ`,
  `Papers.«arxiv-2308.11461».symmetricTriangleKJReflected`,
  `Papers.«arxiv-2308.11461».symmetricTriangleKJReflected_subset_symmetricTriangleJK`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_eq_setIntegral_symmetricTriangleJK`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_rev_eq_setIntegral_symmetricTriangleKJ`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_rev_eq_setIntegral_symmetricTriangleKJReflected`:
  Figure 1 centered triangle domains $T_{jk}, T_{kj}, T'_{kj}$ and 2D surface-integral formulas.
* `Papers.«arxiv-2308.11461».probOrder_SAM_sub_probOrder_SAM_of_isSymmetric`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_ge_of_isSymmetric`,
  `Papers.«arxiv-2308.11461».rog_SAM_le_one_half_of_isSymmetric`,
  `Papers.«arxiv-2308.11461».algLe_SAM_RND_of_isSymmetric`: diagonal-strip identity and
  Theorem 5.3 ($\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND}$ for symmetric distributions).
* `Papers.«arxiv-2308.11461».symmetricUnitDensity`,
  `Papers.«arxiv-2308.11461».symmetricWitnessInstance`: canonical uniform non-degenerate witness.

## Source correspondence

* Section 5, Observation 5.1 (`OneSample.tex`, `\label{eq:formula_j_k}`, lines 322–330):
  iterated-integral representation for $\mathbb{P}[\mathrm{SAM} : j \to k]$.
* Section 5.1, Definition 5.2 & Theorem 5.3 (`OneSample.tex`, lines 333–432, including Figure 1
  `\label{fig:Qs_as_triangles_symmetric_case_flipping}`): symmetric processing time distributions,
  2D triangle domains $T_{jk}, T_{kj}$, double reflection, and Fubini diagonal-strip formula.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2308_11461

/-! ### Part 1: Observation 5.1 and 2D Density Representations of `SAM.probOrder` -/

/-- Any affine line `{p : ℝ × ℝ | a * p.1 + b * p.2 = c}` with `(a, b) ≠ (0, 0)` has product
Lebesgue measure zero. -/
private theorem volume_prod_line_null {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (volume.prod volume) {p : ℝ × ℝ | a * p.1 + b * p.2 = c} = 0 := by
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | a * p.1 + b * p.2 = c}
  have hL : MeasurableSet L := measurableSet_eq_fun
    ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
    measurable_const
  rcases hab with ha | hb
  · rw [Measure.prod_apply_symm hL]
    have h0 : ∀ y : ℝ, volume ((fun x : ℝ ↦ (x, y)) ⁻¹' L) = 0 := fun y ↦ by
      have hslice : (fun x : ℝ ↦ (x, y)) ⁻¹' L = {(c - b * y) / a} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, L, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp; linarith
        · intro h; rw [h]; field_simp; ring
      rw [hslice, Real.volume_singleton]
    calc
      ∫⁻ y : ℝ, volume ((fun x : ℝ ↦ (x, y)) ⁻¹' L) ∂volume
          = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂volume := lintegral_congr h0
      _ = 0 := lintegral_zero
  · rw [Measure.prod_apply hL]
    have h0 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' L) = 0 := fun x ↦ by
      have hslice : Prod.mk x ⁻¹' L = {(c - a * x) / b} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, L, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp; linarith
        · intro h; rw [h]; field_simp; ring
      rw [hslice, Real.volume_singleton]
    calc
      ∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' L) ∂volume
          = ∫⁻ _ : ℝ, (0 : ℝ≥0∞) ∂volume := lintegral_congr h0
      _ = 0 := lintegral_zero

/-- Helper transferring an integral over `(0, ∞)` to the full line `ℝ` when the integrand vanishes
on `(-∞, 0)`. -/
theorem setIntegral_Ioi_zero_eq_full {g : ℝ → ℝ} (h_neg : ∀ x < 0, g x = 0) :
    (∫ x in Set.Ioi (0 : ℝ), g x) = ∫ x : ℝ, g x := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ≠ 0} = ({0} : Set ℝ) := by ext x; simp
    rw [hset, Real.volume_singleton]
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Set.indicator_of_notMem (not_lt.mpr hlt.le), h_neg x hlt]
  · exact Set.indicator_of_mem hgt g

/-- Helper transferring an integral over `(0, b]` to `(-∞, b]` when `g` vanishes on `(-∞, 0)`. -/
theorem setIntegral_Ioc_zero_eq_setIntegral_Iic {g : ℝ → ℝ} (h_neg : ∀ x < 0, g x = 0)
    (b : ℝ) : (∫ x in Set.Ioc (0 : ℝ) b, g x) = ∫ x in Set.Iic b, g x := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Iic]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ≠ 0} = ({0} : Set ℝ) := by ext x; simp
    rw [hset, Real.volume_singleton]
  filter_upwards [hne] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hnot : x ∉ Set.Ioc (0 : ℝ) b := fun h ↦ hlt.not_gt h.1
    rw [Set.indicator_of_notMem hnot]
    by_cases hle : x ∈ Set.Iic b
    · rw [Set.indicator_of_mem hle, h_neg x hlt]
    · rw [Set.indicator_of_notMem hle]
  · by_cases hle : x ≤ b
    · have h1 : x ∈ Set.Ioc (0 : ℝ) b := ⟨hgt, hle⟩
      have h2 : x ∈ Set.Iic b := hle
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : x ∉ Set.Ioc (0 : ℝ) b := fun h ↦ hle h.2
      have h2 : x ∉ Set.Iic b := hle
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

private lemma measurableSet_samRatioRegion (c : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ c * p.2 ∧ 0 < p.2} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ c * p.2} :=
    measurableSet_le measurable_fst (measurable_const.mul measurable_snd)
  have h3 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  exact h1.inter (h2.inter h3)

private theorem probOrder_SAM_eq_prod_setIntegral {n : ℕ} {I : Instance n}
    {f : Fin n → ℝ → ℝ} (hf : HasDensity I f) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k =
      ∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ (I.w j / I.w k) * p.2 ∧ 0 < p.2},
        f j p.1 * f k p.2 ∂(volume.prod volume) := by
  have := nullSingletonClass_of_hasDensity hf j
  rw [probOrder_SAM_eq_prod_le_real I hjk, hf.eq_withDensity j, hf.eq_withDensity k,
    MeasureTheory.prod_withDensity₀ (hf.aemeasurable j).ennreal_ofReal
      (hf.aemeasurable k).ennreal_ofReal]
  have hwith : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f j p.1) * ENNReal.ofReal (f k p.2)) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (f j p.1 * f k p.2) :=
    funext fun p ↦ (ENNReal.ofReal_mul (hf.nonneg j p.1)).symm
  rw [hwith]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 / I.w j ≤ p.2 / I.w k}
  let S' : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ (I.w j / I.w k) * p.2 ∧ 0 < p.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_fst.div_const (I.w j)) (measurable_snd.div_const (I.w k))
  have hS'_meas : MeasurableSet S' := measurableSet_samRatioRegion (I.w j / I.w k)
  have hint : Integrable (fun p : ℝ × ℝ ↦ f j p.1 * f k p.2) (volume.prod volume) :=
    (hf.integrable j).mul_prod (hf.integrable k)
  have h_mr : ((volume.prod volume).withDensity fun p : ℝ × ℝ ↦
      ENNReal.ofReal (f j p.1 * f k p.2)).real S =
      ∫ p in S, f j p.1 * f k p.2 ∂(volume.prod volume) := by
    rw [measureReal_def, withDensity_apply _ hS_meas,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (ae_of_all _ fun p ↦ mul_nonneg (hf.nonneg j p.1) (hf.nonneg k p.2)),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS_meas fun p _ ↦
        mul_nonneg (hf.nonneg j p.1) (hf.nonneg k p.2))]
  rw [h_mr, ← integral_indicator hS_meas, ← integral_indicator hS'_meas]
  refine integral_congr_ae ?_
  have hL1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ 0 := by
    rw [ae_iff]
    simpa [not_ne_iff] using volume_prod_line_null (a := 1) (b := 0) (c := 0) (Or.inl one_ne_zero)
  have hL2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ 0 := by
    rw [ae_iff]
    simpa [not_ne_iff] using volume_prod_line_null (a := 0) (b := 1) (c := 0) (Or.inr one_ne_zero)
  filter_upwards [hL1, hL2] with p hp1 hp2
  have hle_iff : p.1 / I.w j ≤ p.2 / I.w k ↔ p.1 ≤ (I.w j / I.w k) * p.2 := by
    rw [div_le_iff₀ (I.w_pos j)]
    have heq : p.2 / I.w k * I.w j = (I.w j / I.w k) * p.2 := by ring
    rw [heq]
  rcases lt_or_gt_of_ne hp1 with hx1 | hx1
  · have hnS' : p ∉ S' := fun h ↦ hx1.not_gt h.1
    rw [Set.indicator_of_notMem hnS', Set.indicator_apply]
    split_ifs
    · rw [hf.neg j p.1 hx1, zero_mul]
    · rfl
  · rcases lt_or_gt_of_ne hp2 with hy2 | hy2
    · have hnS' : p ∉ S' := fun h ↦ hy2.not_gt h.2.2
      rw [Set.indicator_of_notMem hnS', Set.indicator_apply]
      split_ifs
      · rw [hf.neg k p.2 hy2, mul_zero]
      · rfl
    · have hmem : p ∈ S ↔ p ∈ S' := by
        simp only [S, S', Set.mem_ofPred_eq, hle_iff, hx1, hy2, true_and, and_true]
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.mp hp)]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hmem.mpr hp)]

/-- **Observation 5.1**: If processing time distributions admit Lebesgue densities $f_j$, then for
any two distinct jobs $j \neq k$,
$\mathbb{P}[\mathrm{SAM} : j \to k] = \int_0^\infty f_k(y) \int_0^{(w_j / w_k) y} f_j(x) \, dx \,
dy$. -/
theorem probOrder_SAM_observation {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k = ∫ y in Set.Ioi (0 : ℝ),
      f k y * ∫ x in Set.Ioc (0 : ℝ) ((I.w j / I.w k) * y), f j x := by
  let S' : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ (I.w j / I.w k) * p.2 ∧ 0 < p.2}
  have hS'_meas : MeasurableSet S' := measurableSet_samRatioRegion (I.w j / I.w k)
  have hint : Integrable (S'.indicator (fun p : ℝ × ℝ ↦ f j p.1 * f k p.2))
      (volume.prod volume) :=
    ((hf.integrable j).mul_prod (hf.integrable k)).indicator hS'_meas
  rw [probOrder_SAM_eq_prod_setIntegral hf hjk, ← integral_indicator hS'_meas,
    MeasureTheory.integral_prod_symm _ hint, ← integral_indicator measurableSet_Ioi]
  refine congrArg (MeasureTheory.integral volume) (funext fun y ↦ ?_)
  by_cases hy : y ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hy, mul_comm (f k y), ← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine congrArg (MeasureTheory.integral volume) (funext fun x ↦ ?_)
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) ((I.w j / I.w k) * y)
    · have hp : (x, y) ∈ S' := ⟨hx.1, hx.2, hy0⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hx]
    · have hnp : (x, y) ∉ S' := fun h ↦ hx ⟨h.1, h.2.1⟩
      rw [Set.indicator_of_notMem hnp, Set.indicator_of_notMem hx]
  · rw [Set.indicator_of_notMem hy]
    have h0 : ∀ x : ℝ, S'.indicator (fun p : ℝ × ℝ ↦ f j p.1 * f k p.2) (x, y) = 0 := fun x ↦
      Set.indicator_of_notMem (show (x, y) ∉ S' from fun h ↦ hy h.2.2) _
    simp [h0]

/-- Interval-integral form of Observation 5.1 for distinct jobs $j \neq k$:
$\mathbb{P}[\mathrm{SAM} : j \to k] = \int_0^\infty f_k(y) \left(\int_0^{(w_j / w_k) y} f_j(x) \,
dx\right) dy$. -/
theorem probOrder_SAM_eq_intervalIntegral {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k = ∫ y in Set.Ioi (0 : ℝ),
      f k y * ∫ x in (0 : ℝ)..((I.w j / I.w k) * y), f j x := by
  rw [probOrder_SAM_observation hf hjk]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hle : (0 : ℝ) ≤ (I.w j / I.w k) * y :=
    mul_nonneg (div_nonneg (I.w_pos j).le (I.w_pos k).le) (Set.mem_Ioi.mp hy).le
  rw [intervalIntegral.integral_of_le hle]

/-- Full-line outer and $(-\infty, (w_j / w_k) y]$ inner integral representation of
$\mathbb{P}[\mathrm{SAM} : j \to k]$ for distinct jobs $j \neq k$. -/
theorem probOrder_SAM_eq_full_Iic {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k = ∫ y : ℝ,
      f k y * ∫ x in Set.Iic ((I.w j / I.w k) * y), f j x := by
  rw [probOrder_SAM_observation hf hjk,
    setIntegral_Ioi_zero_eq_full (fun y hy ↦ by simp [hf.neg k y hy])]
  refine congrArg (MeasureTheory.integral volume) (funext fun y ↦ ?_)
  rw [setIntegral_Ioc_zero_eq_setIntegral_Iic (hf.neg j)]

/-- Complementary iterated-integral representation of $\mathbb{P}[\mathrm{SAM} : k \to j]$ over
$x \in [(w_j / w_k) y, \infty)$ for distinct jobs $j \neq k$. -/
theorem probOrder_SAM_rev_eq_full_Ici {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I k j = ∫ y : ℝ,
      f k y * ∫ x in Set.Ici ((I.w j / I.w k) * y), f j x := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (I.w j / I.w k) * p.2 ≤ p.1}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (measurable_const.mul measurable_snd) measurable_fst
  have := nullSingletonClass_of_hasDensity hf k
  rw [probOrder_SAM_eq_prod_le_real I hjk.symm, hf.eq_withDensity k, hf.eq_withDensity j,
    MeasureTheory.prod_withDensity₀ (hf.aemeasurable k).ennreal_ofReal
      (hf.aemeasurable j).ennreal_ofReal]
  have hwith : (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f k p.1) * ENNReal.ofReal (f j p.2)) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (f k p.1 * f j p.2) :=
    funext fun p ↦ (ENNReal.ofReal_mul (hf.nonneg k p.1)).symm
  rw [hwith]
  let S0 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 / I.w k ≤ p.2 / I.w j}
  have hS0_meas : MeasurableSet S0 :=
    measurableSet_le (measurable_fst.div_const (I.w k)) (measurable_snd.div_const (I.w j))
  have hint : Integrable (fun p : ℝ × ℝ ↦ f k p.1 * f j p.2) (volume.prod volume) :=
    (hf.integrable k).mul_prod (hf.integrable j)
  have hint_prod : Integrable (S.indicator (fun p : ℝ × ℝ ↦ f j p.1 * f k p.2))
      (volume.prod volume) :=
    ((hf.integrable j).mul_prod (hf.integrable k)).indicator hS_meas
  have h_mr : ((volume.prod volume).withDensity fun p : ℝ × ℝ ↦
      ENNReal.ofReal (f k p.1 * f j p.2)).real S0 =
      ∫ p in S0, f k p.1 * f j p.2 ∂(volume.prod volume) := by
    rw [measureReal_def, withDensity_apply _ hS0_meas,
      ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
        (ae_of_all _ fun p ↦ mul_nonneg (hf.nonneg k p.1) (hf.nonneg j p.2)),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS0_meas fun p _ ↦
        mul_nonneg (hf.nonneg k p.1) (hf.nonneg j p.2))]
  rw [h_mr, ← integral_indicator hS0_meas]
  have hswap_fun : S0.indicator (fun p : ℝ × ℝ ↦ f k p.1 * f j p.2) =
      fun p : ℝ × ℝ ↦ S.indicator (fun q : ℝ × ℝ ↦ f j q.1 * f k q.2) p.swap := by
    ext ⟨y, x⟩
    have hiff : (y, x) ∈ S0 ↔ (x, y) ∈ S := by
      simp only [S0, S, Set.mem_ofPred_eq]
      rw [div_le_div_iff₀ (I.w_pos k) (I.w_pos j), div_mul_eq_mul_div, div_le_iff₀ (I.w_pos k)]
      constructor <;> intro h <;> linarith
    by_cases hp : (x, y) ∈ S
    · rw [Set.indicator_of_mem (hiff.mpr hp), Prod.swap_prod_mk, Set.indicator_of_mem hp]; ring
    · rw [Set.indicator_of_notMem (mt hiff.mp hp), Prod.swap_prod_mk, Set.indicator_of_notMem hp]
  rw [hswap_fun, MeasureTheory.integral_prod_swap, MeasureTheory.integral_prod_symm _ hint_prod]
  refine congrArg (MeasureTheory.integral volume) (funext fun y ↦ ?_)
  rw [mul_comm (f k y), ← MeasureTheory.integral_mul_const,
    ← MeasureTheory.integral_indicator measurableSet_Ici]
  refine congrArg (MeasureTheory.integral volume) (funext fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ici ((I.w j / I.w k) * y)
  · rw [Set.indicator_of_mem (show (x, y) ∈ S from hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (show (x, y) ∉ S from hx), Set.indicator_of_notMem hx]

theorem integrable_mul_setIntegral_Iic {fj fk c : ℝ → ℝ}
    (hfj_nonneg : ∀ x, 0 ≤ fj x) (hfk_nonneg : ∀ y, 0 ≤ fk y)
    (hfj : Integrable fj volume) (hfk : Integrable fk volume) (hc : Monotone c) :
    Integrable (fun y ↦ fk y * ∫ x in Set.Iic (c y), fj x) volume := by
  have hmono : Monotone (fun y ↦ ∫ x in Set.Iic (c y), fj x) := fun y₁ y₂ hy ↦
    MeasureTheory.setIntegral_mono_set hfj.integrableOn
      (Filter.Eventually.of_forall hfj_nonneg)
      (Filter.Eventually.of_forall fun _ hx ↦ Set.Iic_subset_Iic.mpr (hc hy) hx)
  have hmeas : Measurable (fun y ↦ ∫ x in Set.Iic (c y), fj x) := hmono.measurable
  refine (hfk.mul_const (∫ x : ℝ, fj x)).mono'
    (hfk.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have h0 : 0 ≤ ∫ x in Set.Iic (c y), fj x :=
    MeasureTheory.setIntegral_nonneg measurableSet_Iic (fun x _ ↦ hfj_nonneg x)
  have hle : (∫ x in Set.Iic (c y), fj x) ≤ ∫ x : ℝ, fj x :=
    MeasureTheory.setIntegral_le_integral hfj (Filter.Eventually.of_forall hfj_nonneg)
  rw [Real.norm_of_nonneg (mul_nonneg (hfk_nonneg y) h0)]
  exact mul_le_mul_of_nonneg_left hle (hfk_nonneg y)

theorem integral_mul_setIntegral_Iic_sub {fj fk c₁ c₂ : ℝ → ℝ}
    (hfj_nonneg : ∀ x, 0 ≤ fj x) (hfk_nonneg : ∀ y, 0 ≤ fk y)
    (hfk_neg : ∀ y < 0, fk y = 0)
    (hfj : Integrable fj volume) (hfk : Integrable fk volume)
    (hc₁ : Monotone c₁) (hc₂ : Monotone c₂) (hle : ∀ y, 0 ≤ y → c₁ y ≤ c₂ y) :
    (∫ y : ℝ, fk y * ∫ x in Set.Iic (c₂ y), fj x) -
      (∫ y : ℝ, fk y * ∫ x in Set.Iic (c₁ y), fj x) =
      ∫ y : ℝ, fk y * ∫ x in Set.Ioc (c₁ y) (c₂ y), fj x := by
  have hint₁ := integrable_mul_setIntegral_Iic hfj_nonneg hfk_nonneg hfj hfk hc₁
  have hint₂ := integrable_mul_setIntegral_Iic hfj_nonneg hfk_nonneg hfj hfk hc₂
  rw [← MeasureTheory.integral_sub hint₂ hint₁]
  refine congrArg (MeasureTheory.integral volume) (funext fun y ↦ ?_)
  by_cases hy : 0 ≤ y
  · rw [← mul_sub]
    congr 1
    have hdisj : Disjoint (Set.Iic (c₁ y)) (Set.Ioc (c₁ y) (c₂ y)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.not_gt h2.1
    have hunion : (∫ x in Set.Iic (c₁ y), fj x) + (∫ x in Set.Ioc (c₁ y) (c₂ y), fj x) =
        ∫ x in Set.Iic (c₂ y), fj x := by
      rw [← MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hfj.integrableOn hfj.integrableOn, Set.Iic_union_Ioc_eq_Iic (hle y hy)]
    linarith
  · push Not at hy
    simp [hfk_neg y hy]

/-! ### Part 2: Symmetric Processing Time Distributions and Figure 1 Triangles (Section 5.1) -/

/-- A probability density function $f : \mathbb{R} \to \mathbb{R}$ is symmetric around $E \in
\mathbb{R}$ if $f(E - x) = f(E + x)$ for all $x \in \mathbb{R}$. -/
def IsSymmetricDensity (f : ℝ → ℝ) (E : ℝ) : Prop :=
  ∀ x : ℝ, f (E - x) = f (E + x)

theorem isSymmetricDensity_def (f : ℝ → ℝ) (E : ℝ) :
    IsSymmetricDensity f E = (∀ x : ℝ, f (E - x) = f (E + x)) := by
  rfl

@[simp, grind =]
theorem isSymmetricDensity_iff (f : ℝ → ℝ) (E : ℝ) :
    IsSymmetricDensity f E ↔ ∀ x : ℝ, f (E - x) = f (E + x) := by
  rfl

/-- A scheduling instance $I$ has symmetric processing time distributions if its marginal laws
admit densities $f_j$ each symmetric around $\mathbb{E}[P_j]$. -/
def Instance.IsSymmetric {n : ℕ} (I : Instance n) : Prop :=
  ∃ f : Fin n → ℝ → ℝ, HasDensity I f ∧ ∀ j : Fin n, IsSymmetricDensity (f j) (I.expectedProcTime j)

theorem Instance.isSymmetric_def {n : ℕ} (I : Instance n) :
    I.IsSymmetric =
      (∃ f : Fin n → ℝ → ℝ,
        HasDensity I f ∧ ∀ j : Fin n, IsSymmetricDensity (f j) (I.expectedProcTime j)) := by
  rfl

@[simp, grind =]
theorem Instance.isSymmetric_iff {n : ℕ} (I : Instance n) :
    I.IsSymmetric ↔
      ∃ f : Fin n → ℝ → ℝ,
        HasDensity I f ∧ ∀ j : Fin n, IsSymmetricDensity (f j) (I.expectedProcTime j) := by
  rfl

theorem isSymmetric_of_hasDensity {n : ℕ} {I : Instance n} {f : Fin n → ℝ → ℝ}
    (hf : HasDensity I f) (hsym : ∀ j : Fin n, IsSymmetricDensity (f j) (I.expectedProcTime j)) :
    I.IsSymmetric :=
  ⟨f, hf, hsym⟩

/-- If $f$ is symmetric around $E$, then $f(2E - x) = f(x)$ for all $x \in \mathbb{R}$. -/
theorem IsSymmetricDensity.apply_two_mul_sub {f : ℝ → ℝ} {E : ℝ}
    (hf : IsSymmetricDensity f E) (x : ℝ) : f (2 * E - x) = f x := by
  have h := (isSymmetricDensity_iff f E).mp hf (x - E)
  have h1 : E - (x - E) = 2 * E - x := by ring
  have h2 : E + (x - E) = x := by ring
  rw [h1, h2] at h
  exact h

/-- If $f$ is symmetric around $E$ and vanishes on $(-\infty, 0)$, then $f$ vanishes on
$(2E, \infty)$. -/
theorem IsSymmetricDensity.eq_zero_of_gt_two_mul {f : ℝ → ℝ} {E : ℝ}
    (hf : IsSymmetricDensity f E) (h_neg : ∀ x < 0, f x = 0) {x : ℝ} (hx : 2 * E < x) :
    f x = 0 := by
  rw [← hf.apply_two_mul_sub x]
  exact h_neg (2 * E - x) (by linarith)

/-- Right-angled isosceles triangle integration domain $T_{jk} \subset \mathbb{R}^2$ in centered
coordinates $(x', y') = (w_k (x - E_j), w_j (y - E_k))$ for $\mathbb{P}[\mathrm{SAM} : j \to k]$
(Figure 1). -/
def symmetricTriangleJK (wj wk Ej Ek : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -wk * Ej < p.1 ∧ p.1 ≤ p.2 + wj * Ek - wk * Ej ∧
    -wj * Ek < p.2 ∧ p.2 ≤ wj * Ek}

theorem symmetricTriangleJK_def (wj wk Ej Ek : ℝ) :
    symmetricTriangleJK wj wk Ej Ek =
      {p : ℝ × ℝ | -wk * Ej < p.1 ∧ p.1 ≤ p.2 + wj * Ek - wk * Ej ∧
        -wj * Ek < p.2 ∧ p.2 ≤ wj * Ek} := by
  rfl

@[simp, grind =]
theorem mem_symmetricTriangleJK_iff (wj wk Ej Ek : ℝ) (p : ℝ × ℝ) :
    p ∈ symmetricTriangleJK wj wk Ej Ek ↔
      -wk * Ej < p.1 ∧ p.1 ≤ p.2 + wj * Ek - wk * Ej ∧ -wj * Ek < p.2 ∧ p.2 ≤ wj * Ek := by
  rfl

/-- Right-angled isosceles triangle integration domain $T_{kj} \subset \mathbb{R}^2$ in centered
coordinates for $\mathbb{P}[\mathrm{SAM} : k \to j]$ before axis reflections (Figure 1). -/
def symmetricTriangleKJ (wj wk Ej Ek : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -wk * Ej < p.1 ∧ p.1 ≤ wk * Ej ∧
    -wj * Ek < p.2 ∧ p.2 ≤ p.1 + wk * Ej - wj * Ek}

theorem symmetricTriangleKJ_def (wj wk Ej Ek : ℝ) :
    symmetricTriangleKJ wj wk Ej Ek =
      {p : ℝ × ℝ | -wk * Ej < p.1 ∧ p.1 ≤ wk * Ej ∧
        -wj * Ek < p.2 ∧ p.2 ≤ p.1 + wk * Ej - wj * Ek} := by
  rfl

@[simp, grind =]
theorem mem_symmetricTriangleKJ_iff (wj wk Ej Ek : ℝ) (p : ℝ × ℝ) :
    p ∈ symmetricTriangleKJ wj wk Ej Ek ↔
      -wk * Ej < p.1 ∧ p.1 ≤ wk * Ej ∧ -wj * Ek < p.2 ∧ p.2 ≤ p.1 + wk * Ej - wj * Ek := by
  rfl

/-- Doubly-reflected right-angled isosceles triangle $T'_{kj} \subset \mathbb{R}^2$ obtained by
mirroring $T_{kj}$ across both coordinate axes so its right-angle corner aligns with $T_{jk}$
(Figure 1). -/
def symmetricTriangleKJReflected (wj wk Ej Ek : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -wk * Ej < p.1 ∧ p.1 ≤ p.2 - wj * Ek + wk * Ej ∧
    wj * Ek - 2 * wk * Ej < p.2 ∧ p.2 ≤ wj * Ek}

theorem symmetricTriangleKJReflected_def (wj wk Ej Ek : ℝ) :
    symmetricTriangleKJReflected wj wk Ej Ek =
      {p : ℝ × ℝ | -wk * Ej < p.1 ∧ p.1 ≤ p.2 - wj * Ek + wk * Ej ∧
        wj * Ek - 2 * wk * Ej < p.2 ∧ p.2 ≤ wj * Ek} := by
  rfl

@[simp, grind =]
theorem mem_symmetricTriangleKJReflected_iff (wj wk Ej Ek : ℝ) (p : ℝ × ℝ) :
    p ∈ symmetricTriangleKJReflected wj wk Ej Ek ↔
      -wk * Ej < p.1 ∧ p.1 ≤ p.2 - wj * Ek + wk * Ej ∧
        wj * Ek - 2 * wk * Ej < p.2 ∧ p.2 ≤ wj * Ek := by
  rfl

/-- Geometric inclusion of the reflected triangle $T'_{kj} \subseteq T_{jk}$ whenever
$w_k E_j \le w_j E_k$ (Figure 1). -/
theorem symmetricTriangleKJReflected_subset_symmetricTriangleJK
    {wj wk Ej Ek : ℝ} (h : wk * Ej ≤ wj * Ek) :
    symmetricTriangleKJReflected wj wk Ej Ek ⊆ symmetricTriangleJK wj wk Ej Ek := by
  rintro ⟨x, y⟩ hp
  rw [mem_symmetricTriangleKJReflected_iff] at hp
  rcases hp with ⟨hx1, hx2, _, hy2⟩
  rw [mem_symmetricTriangleJK_iff]
  exact ⟨hx1, by linarith, by linarith, hy2⟩

private theorem measurableSet_symmetricTriangleJK (wj wk Ej Ek : ℝ) :
    MeasurableSet (symmetricTriangleJK wj wk Ej Ek) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | -wk * Ej < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 + wj * Ek - wk * Ej} :=
    measurableSet_le measurable_fst ((measurable_snd.add measurable_const).sub measurable_const)
  have h3 : MeasurableSet {p : ℝ × ℝ | -wj * Ek < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ wj * Ek} :=
    measurableSet_le measurable_snd measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

private theorem measurableSet_symmetricTriangleKJ (wj wk Ej Ek : ℝ) :
    MeasurableSet (symmetricTriangleKJ wj wk Ej Ek) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | -wk * Ej < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ wk * Ej} :=
    measurableSet_le measurable_fst measurable_const
  have h3 : MeasurableSet {p : ℝ × ℝ | -wj * Ek < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 + wk * Ej - wj * Ek} :=
    measurableSet_le measurable_snd ((measurable_fst.add measurable_const).sub measurable_const)
  exact h1.inter (h2.inter (h3.inter h4))

private theorem measurableSet_symmetricTriangleKJReflected (wj wk Ej Ek : ℝ) :
    MeasurableSet (symmetricTriangleKJReflected wj wk Ej Ek) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | -wk * Ej < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 - wj * Ek + wk * Ej} :=
    measurableSet_le measurable_fst ((measurable_snd.sub measurable_const).add measurable_const)
  have h3 : MeasurableSet {p : ℝ × ℝ | wj * Ek - 2 * wk * Ej < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h4 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ wj * Ek} :=
    measurableSet_le measurable_snd measurable_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Centered 2D integrand $(x', y') \mapsto \frac{1}{w_j w_k} f_j(E_j + x' / w_k)
f_k(E_k + y' / w_j)$. -/
private noncomputable def symmetricCenteredDensity (wj wk Ej Ek : ℝ) (fj fk : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (1 / (wj * wk)) * (fj (Ej + p.1 / wk) * fk (Ek + p.2 / wj))

private theorem integrable_symmetricCenteredDensity {wj wk : ℝ} (hwj : 0 < wj) (hwk : 0 < wk)
    (Ej Ek : ℝ) {fj fk : ℝ → ℝ} (hfj : Integrable fj volume) (hfk : Integrable fk volume) :
    Integrable (symmetricCenteredDensity wj wk Ej Ek fj fk) (volume.prod volume) := by
  have hj' : Integrable (fun x' : ℝ ↦ fj (Ej + x' / wk)) volume := by
    have h1 := hfj.comp_add_left Ej
    have hrew : (fun x' : ℝ ↦ fj (Ej + x' / wk)) = fun x' : ℝ ↦ fj (Ej + wk⁻¹ * x') := by
      ext x'; simp [div_eq_inv_mul]
    rw [hrew]
    exact h1.comp_mul_left' (inv_ne_zero hwk.ne')
  have hk' : Integrable (fun y' : ℝ ↦ fk (Ek + y' / wj)) volume := by
    have h1 := hfk.comp_add_left Ek
    have hrew : (fun y' : ℝ ↦ fk (Ek + y' / wj)) = fun y' : ℝ ↦ fk (Ek + wj⁻¹ * y') := by
      ext y'; simp [div_eq_inv_mul]
    rw [hrew]
    exact h1.comp_mul_left' (inv_ne_zero hwj.ne')
  exact (hj'.mul_prod hk').const_mul (1 / (wj * wk))

/-- 2D change-of-variables surface-integral representation of $\mathbb{P}[\mathrm{SAM} : j \to k]$
over the Figure 1 right triangle `symmetricTriangleJK` for symmetric densities. -/
theorem probOrder_SAM_eq_setIntegral_symmetricTriangleJK {n : ℕ} {I : Instance n}
    {f : Fin n → ℝ → ℝ} (hf : HasDensity I f)
    (hsym : ∀ i : Fin n, IsSymmetricDensity (f i) (I.expectedProcTime i))
    {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k =
      ∫ p in symmetricTriangleJK (I.w j) (I.w k) (I.expectedProcTime j) (I.expectedProcTime k),
        (1 / (I.w j * I.w k)) *
          (f j (I.expectedProcTime j + p.1 / I.w k) *
            f k (I.expectedProcTime k + p.2 / I.w j)) ∂(volume.prod volume) := by
  let wj := I.w j
  let wk := I.w k
  let Ej := I.expectedProcTime j
  let Ek := I.expectedProcTime k
  let S' : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ (wj / wk) * p.2 ∧ 0 < p.2}
  let S'' : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ (wj / wk) * p.2 ∧ 0 < p.2 ∧ p.2 ≤ 2 * Ek}
  have hS'_meas : MeasurableSet S' := measurableSet_samRatioRegion (wj / wk)
  have hS''_meas : MeasurableSet S'' := by
    rw [show S'' = S' ∩ {p : ℝ × ℝ | p.2 ≤ 2 * Ek} by ext p; simp [S'', S', and_assoc]]
    exact hS'_meas.inter (measurableSet_le measurable_snd measurable_const)
  have hS''_eq : ∫ p in S', f j p.1 * f k p.2 ∂(volume.prod volume) =
      ∫ p in S'', f j p.1 * f k p.2 ∂(volume.prod volume) := by
    rw [← integral_indicator hS'_meas, ← integral_indicator hS''_meas]
    refine congrArg (MeasureTheory.integral (volume.prod volume)) (funext fun p ↦ ?_)
    by_cases hp2 : p.2 ≤ 2 * Ek
    · have hmem : p ∈ S' ↔ p ∈ S'' :=
        ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2, hp2⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩⟩
      by_cases hp : p ∈ S'
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hmem.mp hp)]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hmem.mpr hp)]
    · push Not at hp2
      have hnS'' : p ∉ S'' := fun h ↦ hp2.not_ge h.2.2.2
      rw [Set.indicator_of_notMem hnS'', Set.indicator_apply]
      split_ifs
      · rw [(hsym k).eq_zero_of_gt_two_mul (hf.neg k) hp2, mul_zero]
      · rfl
  have hint_S'' : Integrable (S''.indicator (fun p : ℝ × ℝ ↦ f j p.1 * f k p.2))
      (volume.prod volume) :=
    ((hf.integrable j).mul_prod (hf.integrable k)).indicator hS''_meas
  have hint_tri : Integrable
      ((symmetricTriangleJK wj wk Ej Ek).indicator
        (symmetricCenteredDensity wj wk Ej Ek (f j) (f k)))
      (volume.prod volume) :=
    (integrable_symmetricCenteredDensity (I.w_pos j) (I.w_pos k) Ej Ek
      (hf.integrable j) (hf.integrable k)).indicator (measurableSet_symmetricTriangleJK wj wk Ej Ek)
  change SAM.probOrder I j k =
    ∫ p in symmetricTriangleJK wj wk Ej Ek,
      symmetricCenteredDensity wj wk Ej Ek (f j) (f k) p ∂(volume.prod volume)
  rw [probOrder_SAM_eq_prod_setIntegral hf hjk, hS''_eq, ← integral_indicator hS''_meas,
    MeasureTheory.integral_prod_symm _ hint_S'',
    ← integral_indicator (measurableSet_symmetricTriangleJK wj wk Ej Ek),
    MeasureTheory.integral_prod_symm _ hint_tri]
  have hwj : 0 < wj := I.w_pos j
  have hwk : 0 < wk := I.w_pos k
  let Fy : ℝ → ℝ := fun y ↦
    ∫ x : ℝ, S''.indicator (fun p : ℝ × ℝ ↦ f j p.1 * f k p.2) (x, y)
  have hFy : (∫ y : ℝ, Fy y) =
      ∫ y' : ℝ, (1 / wj) * Fy (Ek + y' / wj) := by
    have h1 : (∫ y : ℝ, Fy y) = ∫ v : ℝ, Fy (Ek + v) :=
      (MeasureTheory.integral_add_left_eq_self Fy Ek).symm
    have h2 : (∫ y' : ℝ, (1 / wj) * Fy (Ek + y' / wj)) =
        (1 / wj) * (|wj| * ∫ v : ℝ, Fy (Ek + v)) := by
      have hrew : (fun y' : ℝ ↦ (1 / wj) * Fy (Ek + y' / wj)) =
          fun y' : ℝ ↦ (1 / wj) * Fy (Ek + wj⁻¹ * y') := by
        ext y'; simp [div_eq_inv_mul]
      rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.Measure.integral_comp_mul_left (fun v ↦ Fy (Ek + v)) wj⁻¹]
      simp
    rw [h1, h2, abs_of_pos hwj]
    have hwjne : wj ≠ 0 := hwj.ne'
    field_simp
  rw [show (∫ y : ℝ, ∫ x : ℝ, S''.indicator (fun p : ℝ × ℝ ↦ f j p.1 * f k p.2) (x, y)) =
    ∫ y : ℝ, Fy y from rfl, hFy]
  refine congrArg (MeasureTheory.integral volume) (funext fun y' ↦ ?_)
  let G : ℝ → ℝ := fun x ↦ S''.indicator (fun p : ℝ × ℝ ↦ f j p.1 * f k p.2) (x, Ek + y' / wj)
  have hGx : (1 / wj) * Fy (Ek + y' / wj) =
      (1 / wj) * ∫ x' : ℝ, (1 / wk) * G (Ej + x' / wk) := by
    dsimp only [Fy, G]
    congr 1
    have h1 : (∫ x : ℝ, G x) = ∫ u : ℝ, G (Ej + u) :=
      (MeasureTheory.integral_add_left_eq_self G Ej).symm
    have h2 : (∫ x' : ℝ, (1 / wk) * G (Ej + x' / wk)) =
        (1 / wk) * (|wk| * ∫ u : ℝ, G (Ej + u)) := by
      have hrew : (fun x' : ℝ ↦ (1 / wk) * G (Ej + x' / wk)) =
          fun x' : ℝ ↦ (1 / wk) * G (Ej + wk⁻¹ * x') := by
        ext x'; simp [div_eq_inv_mul]
      rw [hrew, MeasureTheory.integral_const_mul,
        MeasureTheory.Measure.integral_comp_mul_left (fun u ↦ G (Ej + u)) wk⁻¹]
      simp
    rw [h1, h2, abs_of_pos hwk]
    have hwkne : wk ≠ 0 := hwk.ne'
    field_simp
  rw [hGx, ← MeasureTheory.integral_const_mul]
  refine congrArg (MeasureTheory.integral volume) (funext fun x' ↦ ?_)
  have hiff : (Ej + x' / wk, Ek + y' / wj) ∈ S'' ↔ (x', y') ∈ symmetricTriangleJK wj wk Ej Ek := by
    simp only [S'', symmetricTriangleJK, Set.mem_ofPred_eq]
    have h1 : 0 < Ej + x' / wk ↔ -wk * Ej < x' := by
      rw [← mul_lt_mul_iff_right₀ hwk]
      have hmul : wk * (Ej + x' / wk) = wk * Ej + x' := by
        have hwkne : wk ≠ 0 := hwk.ne'
        field_simp
      rw [mul_zero, hmul]; constructor <;> intro h <;> linarith
    have h2 : Ej + x' / wk ≤ (wj / wk) * (Ek + y' / wj) ↔ x' ≤ y' + wj * Ek - wk * Ej := by
      rw [← mul_le_mul_iff_right₀ hwk]
      have hlhs : wk * (Ej + x' / wk) = wk * Ej + x' := by
        have hwkne : wk ≠ 0 := hwk.ne'
        field_simp
      have hrhs : wk * ((wj / wk) * (Ek + y' / wj)) = wj * Ek + y' := by
        have hwkne : wk ≠ 0 := hwk.ne'
        have hwjne : wj ≠ 0 := hwj.ne'
        field_simp
      rw [hlhs, hrhs]; constructor <;> intro h <;> linarith
    have h3 : 0 < Ek + y' / wj ↔ -wj * Ek < y' := by
      rw [← mul_lt_mul_iff_right₀ hwj]
      have hmul : wj * (Ek + y' / wj) = wj * Ek + y' := by
        have hwjne : wj ≠ 0 := hwj.ne'
        field_simp
      rw [mul_zero, hmul]; constructor <;> intro h <;> linarith
    have h4 : Ek + y' / wj ≤ 2 * Ek ↔ y' ≤ wj * Ek := by
      rw [← mul_le_mul_iff_right₀ hwj]
      have hlhs : wj * (Ek + y' / wj) = wj * Ek + y' := by
        have hwjne : wj ≠ 0 := hwj.ne'
        field_simp
      rw [hlhs]; constructor <;> intro h <;> linarith
    rw [h1, h2, h3, h4]
  dsimp only [G]
  by_cases hp : (x', y') ∈ symmetricTriangleJK wj wk Ej Ek
  · rw [Set.indicator_of_mem (hiff.mpr hp), Set.indicator_of_mem hp]
    unfold symmetricCenteredDensity
    dsimp only
    rw [show (1 / wj) * ((1 / wk) * (f j (Ej + x' / wk) * f k (Ek + y' / wj))) =
      (1 / (wj * wk)) * (f j (Ej + x' / wk) * f k (Ek + y' / wj)) by ring]
  · rw [Set.indicator_of_notMem (mt hiff.mp hp), Set.indicator_of_notMem hp, mul_zero, mul_zero]

/-- 2D change-of-variables surface-integral representation of $\mathbb{P}[\mathrm{SAM} : k \to j]$
over the Figure 1 right triangle `symmetricTriangleKJ` for symmetric densities. -/
theorem probOrder_SAM_rev_eq_setIntegral_symmetricTriangleKJ {n : ℕ} {I : Instance n}
    {f : Fin n → ℝ → ℝ} (hf : HasDensity I f)
    (hsym : ∀ i : Fin n, IsSymmetricDensity (f i) (I.expectedProcTime i))
    {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I k j =
      ∫ p in symmetricTriangleKJ (I.w j) (I.w k) (I.expectedProcTime j) (I.expectedProcTime k),
        (1 / (I.w j * I.w k)) *
          (f j (I.expectedProcTime j + p.1 / I.w k) *
            f k (I.expectedProcTime k + p.2 / I.w j)) ∂(volume.prod volume) := by
  let wj := I.w j
  let wk := I.w k
  let Ej := I.expectedProcTime j
  let Ek := I.expectedProcTime k
  rw [probOrder_SAM_eq_setIntegral_symmetricTriangleJK hf hsym hjk.symm,
    ← integral_indicator (measurableSet_symmetricTriangleJK wk wj Ek Ej),
    ← integral_indicator (measurableSet_symmetricTriangleKJ wj wk Ej Ek),
    ← MeasureTheory.integral_prod_swap]
  refine congrArg (MeasureTheory.integral (volume.prod volume)) (funext fun p ↦ ?_)
  have hiff : p.swap ∈ symmetricTriangleJK wk wj Ek Ej ↔ p ∈ symmetricTriangleKJ wj wk Ej Ek := by
    simp only [symmetricTriangleJK, symmetricTriangleKJ, Set.mem_ofPred_eq, Prod.fst_swap,
      Prod.snd_swap]
    tauto
  by_cases hp : p ∈ symmetricTriangleKJ wj wk Ej Ek
  · rw [Set.indicator_of_mem (hiff.mpr hp), Set.indicator_of_mem hp]
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    ring
  · rw [Set.indicator_of_notMem (mt hiff.mp hp), Set.indicator_of_notMem hp]

/-- Double-reflection identity $(x', y') \mapsto (-x', -y')$ equating the 2D surface integral over
$T'_{kj}$ (`symmetricTriangleKJReflected`) to that over $T_{kj}$ (`symmetricTriangleKJ`) for
symmetric densities (Figure 1). -/
theorem probOrder_SAM_rev_eq_setIntegral_symmetricTriangleKJReflected {n : ℕ} {I : Instance n}
    {f : Fin n → ℝ → ℝ} (hf : HasDensity I f)
    (hsym : ∀ i : Fin n, IsSymmetricDensity (f i) (I.expectedProcTime i))
    {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I k j =
      ∫ p in symmetricTriangleKJReflected (I.w j) (I.w k)
          (I.expectedProcTime j) (I.expectedProcTime k),
        (1 / (I.w j * I.w k)) *
          (f j (I.expectedProcTime j + p.1 / I.w k) *
            f k (I.expectedProcTime k + p.2 / I.w j)) ∂(volume.prod volume) := by
  let wj := I.w j
  let wk := I.w k
  let Ej := I.expectedProcTime j
  let Ek := I.expectedProcTime k
  let D : (ℝ × ℝ) → ℝ := symmetricCenteredDensity wj wk Ej Ek (f j) (f k)
  let T := symmetricTriangleKJ wj wk Ej Ek
  let T' := symmetricTriangleKJReflected wj wk Ej Ek
  let Tneg : Set (ℝ × ℝ) := {p : ℝ × ℝ | (-p.1, -p.2) ∈ T}
  have hTneg_meas : MeasurableSet Tneg :=
    (measurable_fst.neg.prodMk measurable_snd.neg) (measurableSet_symmetricTriangleKJ wj wk Ej Ek)
  have hint_T : Integrable (T.indicator D) (volume.prod volume) :=
    (integrable_symmetricCenteredDensity (I.w_pos j) (I.w_pos k) Ej Ek
      (hf.integrable j) (hf.integrable k)).indicator (measurableSet_symmetricTriangleKJ wj wk Ej Ek)
  have hint_Tneg : Integrable (Tneg.indicator D) (volume.prod volume) :=
    (integrable_symmetricCenteredDensity (I.w_pos j) (I.w_pos k) Ej Ek
      (hf.integrable j) (hf.integrable k)).indicator hTneg_meas
  have hsymD : ∀ p : ℝ × ℝ, D (-p.1, -p.2) = D p := fun p ↦ by
    dsimp only [D, symmetricCenteredDensity]
    have hj_eq : Ej + (-p.1) / wk = Ej - p.1 / wk := by ring
    have hk_eq : Ek + (-p.2) / wj = Ek - p.2 / wj := by ring
    rw [hj_eq, hk_eq, (isSymmetricDensity_iff (f j) Ej).mp (hsym j),
      (isSymmetricDensity_iff (f k) Ek).mp (hsym k)]
  have hreflect : (∫ p in T, D p ∂(volume.prod volume)) =
      ∫ p in Tneg, D p ∂(volume.prod volume) := by
    rw [← integral_indicator (measurableSet_symmetricTriangleKJ wj wk Ej Ek),
      ← integral_indicator hTneg_meas, MeasureTheory.integral_prod _ hint_T,
      MeasureTheory.integral_prod _ hint_Tneg]
    have hinner : ∀ x : ℝ, (∫ y : ℝ, T.indicator D (x, y)) =
        ∫ y : ℝ, Tneg.indicator D (-x, y) := fun x ↦ by
      have hcomp :=
        MeasureTheory.Measure.integral_comp_mul_left (fun y ↦ Tneg.indicator D (-x, y)) (-1)
      simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul, neg_one_mul] at hcomp
      rw [← hcomp]
      refine congrArg (MeasureTheory.integral volume) (funext fun y ↦ ?_)
      have hiff : (-x, -y) ∈ Tneg ↔ (x, y) ∈ T := by
        simp only [Tneg, Set.mem_ofPred_eq, neg_neg]
      by_cases hxy : (x, y) ∈ T
      · rw [Set.indicator_of_mem (hiff.mpr hxy), Set.indicator_of_mem hxy]
        exact (hsymD (x, y)).symm
      · rw [Set.indicator_of_notMem (mt hiff.mp hxy), Set.indicator_of_notMem hxy]
    simp_rw [hinner]
    have hcomp_x := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ∫ y : ℝ, Tneg.indicator D (u, y)) (-1)
    simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul, neg_one_mul] at hcomp_x
    exact hcomp_x
  have hae_set : Tneg =ᵐ[volume.prod volume] T' := by
    have hL1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ -wk * Ej := by
      rw [ae_iff]
      simpa [not_ne_iff] using volume_prod_line_null (a := 1) (b := 0) (c := -wk * Ej)
        (Or.inl one_ne_zero)
    have hL2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ wk * Ej := by
      rw [ae_iff]
      simpa [not_ne_iff] using volume_prod_line_null (a := 1) (b := 0) (c := wk * Ej)
        (Or.inl one_ne_zero)
    have hL3 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.2 ≠ wj * Ek := by
      rw [ae_iff]
      simpa [not_ne_iff] using volume_prod_line_null (a := 0) (b := 1) (c := wj * Ek)
        (Or.inr one_ne_zero)
    have hL4 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 - p.2 ≠ wk * Ej - wj * Ek := by
      rw [ae_iff]
      have hline : {p : ℝ × ℝ | ¬ p.1 - p.2 ≠ wk * Ej - wj * Ek} =
          {p : ℝ × ℝ | 1 * p.1 + (-1) * p.2 = wk * Ej - wj * Ek} := by
        ext p; simp [sub_eq_add_neg]
      rw [hline]
      exact volume_prod_line_null (Or.inl one_ne_zero)
    filter_upwards [hL1, hL2, hL3, hL4] with p h1 h2 h3 h4
    simp only [Tneg, T, T', symmetricTriangleKJ, symmetricTriangleKJReflected, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hb, hc, hd⟩
      refine ⟨lt_of_le_of_ne (by linarith) h1.symm, by linarith, ?_, by linarith⟩
      have hlt_diag : p.1 < p.2 - wj * Ek + wk * Ej :=
        lt_of_le_of_ne (by linarith) (fun heq ↦ h4 (by linarith))
      linarith [lt_of_le_of_ne (by linarith) h1.symm]
    · rintro ⟨ha, hb, hc, hd⟩
      have hlt_y : p.2 < wj * Ek := lt_of_le_of_ne hd h3
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [probOrder_SAM_rev_eq_setIntegral_symmetricTriangleKJ hf hsym hjk]
  refine hreflect.trans ?_
  rw [← integral_indicator hTneg_meas,
    ← integral_indicator (measurableSet_symmetricTriangleKJReflected wj wk Ej Ek)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hae_set] with p hp
  have hp' : p ∈ Tneg ↔ p ∈ T' := hp
  by_cases hp1 : p ∈ Tneg
  · rw [Set.indicator_of_mem hp1, Set.indicator_of_mem (hp'.mp hp1)]; rfl
  · rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem (mt hp'.mpr hp1)]

/-- Reflection identity $\int_{[c, \infty)} f(x) \, dx = \int_{(-\infty, 2E - c]} f(x) \, dx$ for
any symmetric density $f$ around $E$. -/
theorem IsSymmetricDensity.setIntegral_Ici_eq_setIntegral_Iic {f : ℝ → ℝ} {E : ℝ}
    (hf : IsSymmetricDensity f E) (c : ℝ) :
    (∫ x in Set.Ici c, f x) = ∫ x in Set.Iic (2 * E - c), f x := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ici,
    ← MeasureTheory.integral_indicator measurableSet_Iic]
  have hsub : (∫ x : ℝ, (Set.Ici c).indicator f x) =
      ∫ x : ℝ, (Set.Ici c).indicator f (2 * E - x) := by
    have hrew : (fun x : ℝ ↦ (Set.Ici c).indicator f (2 * E - x)) =
        fun x : ℝ ↦ (Set.Ici c).indicator f (2 * E + (-1) * x) := by
      ext x; congr 1; ring
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun u ↦ (Set.Ici c).indicator f (2 * E + u)) (-1)
    simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul] at hcomp
    rw [hrew, hcomp, MeasureTheory.integral_add_left_eq_self]
  rw [hsub]
  refine congrArg (MeasureTheory.integral volume) (funext fun x ↦ ?_)
  by_cases hx : x ≤ 2 * E - c
  · have h1 : 2 * E - x ∈ Set.Ici c := Set.mem_Ici.mpr (by linarith)
    have h2 : x ∈ Set.Iic (2 * E - c) := hx
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hf.apply_two_mul_sub]
  · have h1 : 2 * E - x ∉ Set.Ici c := fun h ↦ hx (by linarith [Set.mem_Ici.mp h])
    have h2 : x ∉ Set.Iic (2 * E - c) := hx
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- Fubini diagonal-strip integral formula (`OneSample.tex`, Section 5.1) for
$\mathbb{P}[\mathrm{SAM} : j \to k] - \mathbb{P}[\mathrm{SAM} : k \to j]$ when
$w_k / \mathbb{E}[P_k] \le w_j / \mathbb{E}[P_j]$. -/
theorem probOrder_SAM_sub_probOrder_SAM_of_isSymmetric {n : ℕ} {I : Instance n}
    {f : Fin n → ℝ → ℝ} (hf : HasDensity I f)
    (hsym : ∀ i : Fin n, IsSymmetricDensity (f i) (I.expectedProcTime i))
    {j k : Fin n} (hjk : j ≠ k)
    (hratio : I.w k / I.expectedProcTime k ≤ I.w j / I.expectedProcTime j) :
    SAM.probOrder I j k - SAM.probOrder I k j =
      ∫ y : ℝ, f k y *
        ∫ x in Set.Ioc
          (2 * I.expectedProcTime j - (I.w j / I.w k) * (2 * I.expectedProcTime k - y))
          ((I.w j / I.w k) * y), f j x := by
  have hrev : SAM.probOrder I k j = ∫ y : ℝ,
      f k y * ∫ x in Set.Iic
        (2 * I.expectedProcTime j - (I.w j / I.w k) * (2 * I.expectedProcTime k - y)),
          f j x := by
    rw [probOrder_SAM_rev_eq_full_Ici hf hjk]
    simp_rw [(hsym j).setIntegral_Ici_eq_setIntegral_Iic]
    have hrefl : ∀ g : ℝ → ℝ, (∫ y : ℝ, g (2 * I.expectedProcTime k - y)) = ∫ y : ℝ, g y :=
      fun g ↦ by
        have hrew : (fun y : ℝ ↦ g (2 * I.expectedProcTime k - y)) =
            fun y : ℝ ↦ g (2 * I.expectedProcTime k + (-1) * y) := by
          ext y; congr 1; ring
        have hcomp := MeasureTheory.Measure.integral_comp_mul_left
          (fun u ↦ g (2 * I.expectedProcTime k + u)) (-1)
        simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul] at hcomp
        rw [hrew, hcomp, MeasureTheory.integral_add_left_eq_self]
    rw [← hrefl (fun y ↦ f k y * ∫ x in Set.Iic (2 * I.expectedProcTime j - (I.w j / I.w k) * y),
      f j x)]
    refine congrArg (MeasureTheory.integral volume) (funext fun y ↦ ?_)
    rw [(hsym k).apply_two_mul_sub]
  rw [probOrder_SAM_eq_full_Iic hf hjk, hrev]
  have hmul : I.w k * I.expectedProcTime j ≤ I.w j * I.expectedProcTime k :=
    (div_le_div_iff₀ (I.expectedProcTime_pos k) (I.expectedProcTime_pos j)).mp hratio
  have hle_E : I.expectedProcTime j ≤ (I.w j / I.w k) * I.expectedProcTime k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (I.w_pos k)]
    linarith
  have hr_nonneg : 0 ≤ I.w j / I.w k := div_nonneg (I.w_pos j).le (I.w_pos k).le
  have hc₁ : Monotone
      (fun y ↦ 2 * I.expectedProcTime j - (I.w j / I.w k) * (2 * I.expectedProcTime k - y)) :=
    fun _ _ _ ↦ by nlinarith
  have hc₂ : Monotone (fun y ↦ (I.w j / I.w k) * y) := fun _ _ hy ↦
    mul_le_mul_of_nonneg_left hy hr_nonneg
  exact integral_mul_setIntegral_Iic_sub (hf.nonneg j) (hf.nonneg k) (hf.neg k)
    (hf.integrable j) (hf.integrable k) hc₁ hc₂ (fun y _ ↦ by linarith)

/-- On any symmetric instance $I$, if $w_k / \mathbb{E}[P_k] \le w_j / \mathbb{E}[P_j]$, then
$\mathbb{P}[\mathrm{SAM} : k \to j] \le \mathbb{P}[\mathrm{SAM} : j \to k]$, proved directly from
the Figure 1 triangle inclusion $T'_{kj} \subseteq T_{jk}$. -/
theorem probOrder_SAM_ge_of_isSymmetric {n : ℕ} {I : Instance n} (hI : I.IsSymmetric)
    {j k : Fin n} (hratio : I.w k / I.expectedProcTime k ≤ I.w j / I.expectedProcTime j) :
    SAM.probOrder I k j ≤ SAM.probOrder I j k := by
  by_cases hjk : j = k
  · subst hjk; exact le_rfl
  · rcases hI with ⟨f, hf, hsym⟩
    have hwj : 0 < I.w j := I.w_pos j
    have hwk : 0 < I.w k := I.w_pos k
    have hmul : I.w k * I.expectedProcTime j ≤ I.w j * I.expectedProcTime k :=
      (div_le_div_iff₀ (I.expectedProcTime_pos k) (I.expectedProcTime_pos j)).mp hratio
    rw [probOrder_SAM_rev_eq_setIntegral_symmetricTriangleKJReflected hf hsym hjk,
      probOrder_SAM_eq_setIntegral_symmetricTriangleJK hf hsym hjk]
    have hint : Integrable
        (symmetricCenteredDensity (I.w j) (I.w k) (I.expectedProcTime j) (I.expectedProcTime k)
          (f j) (f k)) (volume.prod volume) :=
      integrable_symmetricCenteredDensity hwj hwk
        (I.expectedProcTime j) (I.expectedProcTime k) (hf.integrable j) (hf.integrable k)
    exact MeasureTheory.setIntegral_mono_set hint.integrableOn
      (Filter.Eventually.of_forall fun p ↦ mul_nonneg (by positivity)
        (mul_nonneg (hf.nonneg j _) (hf.nonneg k _)))
      (Filter.Eventually.of_forall fun _ hp ↦
        symmetricTriangleKJReflected_subset_symmetricTriangleJK hmul hp)

/-- On any symmetric instance $I$, for distinct jobs $j \neq k$ with
$w_k / \mathbb{E}[P_k] \le w_j / \mathbb{E}[P_j]$,
$\mathbb{P}[\mathrm{SAM} : j \to k] \ge 1/2$. -/
theorem one_half_le_probOrder_SAM_of_isSymmetric {n : ℕ} {I : Instance n} (hI : I.IsSymmetric)
    {j k : Fin n} (hjk : j ≠ k)
    (hratio : I.w k / I.expectedProcTime k ≤ I.w j / I.expectedProcTime j) :
    1 / 2 ≤ SAM.probOrder I j k := by
  have hsum := SAM.probOrder_add_probOrder_eq_one I hjk
  have hle := probOrder_SAM_ge_of_isSymmetric hI hratio
  linarith

/-- On any symmetric scheduling instance $I$, the relative optimality gap of $\mathrm{SAM}$ is at
most $1/2$. -/
theorem rog_SAM_le_one_half_of_isSymmetric {n : ℕ} {I : Instance n} (hI : I.IsSymmetric) :
    rog I SAM ≤ 1 / 2 :=
  rog_le_one_half_of_probOrder_le_probOrder I SAM fun _ _ hlt ↦
    probOrder_SAM_ge_of_isSymmetric hI hlt.le

/-- Over any family $\mathcal{I}$ of symmetric scheduling instances, the worst-case relative
optimality gap of $\mathrm{SAM}$ is at most $1/2$. -/
theorem rogSet_SAM_le_one_half_of_isSymmetric {n : ℕ} {ℐ : Set (Instance n)}
    (hℐ : ∀ I ∈ ℐ, I.IsSymmetric) : rogSet ℐ SAM ≤ 1 / 2 :=
  (rogSet_le_iff SAM (by norm_num)).mpr fun I hI ↦ rog_SAM_le_one_half_of_isSymmetric (hℐ I hI)

/-- **Theorem 5.3**: Over any family $\mathcal{I}$ of symmetric scheduling instances, the
single-sample algorithm $\mathrm{SAM}$ dominates the uniform random algorithm $\mathrm{RND}$
($\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND}$). -/
theorem algLe_SAM_RND_of_isSymmetric {n : ℕ} {ℐ : Set (Instance n)}
    (hℐ : ∀ I ∈ ℐ, I.IsSymmetric) : AlgLe ℐ SAM RND :=
  (algLe_RND_iff_rogSet_le_one_half ℐ SAM).mpr (rogSet_SAM_le_one_half_of_isSymmetric hℐ)

/-! ### Part 3: Concrete Uniform Symmetric Witness on `TauCeti.Probability.uniformMeasure` -/

/-- Open-interval uniform density $f(x) = \frac{1}{2} \mathbf{1}_{(0, 2)}(x)$, which is pointwise
symmetric around $E = 1$ everywhere on $\mathbb{R}$. -/
noncomputable def symmetricUnitDensity (x : ℝ) : ℝ :=
  (Set.Ioo (0 : ℝ) 2).indicator (fun _ ↦ (1 / 2 : ℝ)) x

theorem symmetricUnitDensity_def (x : ℝ) :
    symmetricUnitDensity x = (Set.Ioo (0 : ℝ) 2).indicator (fun _ ↦ (1 / 2 : ℝ)) x := by
  rfl

@[simp, grind =]
theorem symmetricUnitDensity_apply (x : ℝ) :
    symmetricUnitDensity x = (Set.Ioo (0 : ℝ) 2).indicator (fun _ ↦ (1 / 2 : ℝ)) x := by
  rfl

/-- `symmetricUnitDensity` is pointwise symmetric around $E = 1$. -/
theorem isSymmetricDensity_symmetricUnitDensity :
    IsSymmetricDensity symmetricUnitDensity 1 := fun x ↦ by
  rw [symmetricUnitDensity_def, symmetricUnitDensity_def]
  by_cases hx : 1 - x ∈ Set.Ioo (0 : ℝ) 2
  · have hx' : 1 + x ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
  · have hx' : 1 + x ∉ Set.Ioo (0 : ℝ) 2 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

theorem hasDensity_mkUnitMeanInstance_symmetricUnitDensity {n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ j, 0 < w j) : HasDensity (mkUnitMeanInstance w hw) (fun _ ↦ symmetricUnitDensity) where
  nonneg _ x := Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  neg _ x hx := Set.indicator_of_notMem (fun (h : x ∈ Set.Ioo (0 : ℝ) 2) ↦ hx.not_gt h.1) _
  aemeasurable _ := (measurable_const.indicator measurableSet_Ioo).aemeasurable
  eq_withDensity _ := by
    rw [mkUnitMeanInstance_P, TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 2 := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬x ≠ 2} = ({2} : Set ℝ) := by ext x; simp
      rw [hset, Real.volume_singleton]
    filter_upwards [hne] with x hx
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, symmetricUnitDensity_def]
    by_cases h1 : x ∈ Set.Ioo (0 : ℝ) 2
    · have h2 : x ∈ Set.Ioc (0 : ℝ) 2 := ⟨h1.1, h1.2.le⟩
      rw [Set.indicator_of_mem h1, TauCeti.Probability.uniformPDFReal_of_mem h2]
      norm_num
    · have h2 : x ∉ Set.Ioc (0 : ℝ) 2 := fun h ↦ h1 ⟨h.1, lt_of_le_of_ne h.2 hx⟩
      rw [Set.indicator_of_notMem h1, TauCeti.Probability.uniformPDFReal_of_notMem h2]

/-- Concrete non-degenerate two-job symmetric witness instance backed by
`TauCeti.Probability.uniformMeasure 0 2`. -/
noncomputable def symmetricWitnessInstance : Instance 2 :=
  mkUnitMeanInstance ![2, 1] (fun j ↦ by fin_cases j <;> norm_num)

theorem isSymmetric_symmetricWitnessInstance : symmetricWitnessInstance.IsSymmetric :=
  isSymmetric_of_hasDensity
    (hasDensity_mkUnitMeanInstance_symmetricUnitDensity ![2, 1]
      (fun j ↦ by fin_cases j <;> norm_num))
    fun j ↦ by
      change IsSymmetricDensity symmetricUnitDensity
        ((mkUnitMeanInstance ![2, 1] _).expectedProcTime j)
      rw [expectedProcTime_mkUnitMeanInstance]
      exact isSymmetricDensity_symmetricUnitDensity

theorem optCost_lt_maxCost_symmetricWitnessInstance :
    optCost symmetricWitnessInstance < maxCost symmetricWitnessInstance := by
  have hE : ∀ j : Fin 2, symmetricWitnessInstance.expectedProcTime j = 1 :=
    expectedProcTime_mkUnitMeanInstance _ _
  have hanti : Antitone (fun j ↦
      symmetricWitnessInstance.w j / symmetricWitnessInstance.expectedProcTime j) := by
    intro i j hij
    dsimp only
    simp_rw [hE]
    fin_cases i <;> fin_cases j <;> simp_all [symmetricWitnessInstance]
  rw [← sub_pos, maxCost_sub_optCost_of_antitone_ratio _ hanti]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two, hE]
  simp [symmetricWitnessInstance]

end Papers.arxiv_2308_11461
