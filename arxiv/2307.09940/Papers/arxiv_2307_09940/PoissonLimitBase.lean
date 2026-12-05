module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09940.Model
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Uniform.Basic
public import PaperLib.Probability.RandomMeasure.VagueConvergence

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Poisson Process Scaling Limits: Rescaled Point Measures and Intensity Measures

This module defines the rescaled point measures and limiting Poisson intensity measures for
Section 4.2 (Theorem 5) of Fontes, Machado, and Schinazi, *Does genetic diversity help survival?*
(`arXiv:2307.09940`, `main.tex`), and establishes exact rectangle
count integral identities for surviving markers.

## Main declarations

* `div_le_iff_le_natFloor`, `rescaledPointMeasure`, `measurable_rescaledPointMeasure`,
  `rescaledPointMeasure_real_rect`, `rescaledPointMeasure_real_box_bound`: generic rescaled point
  measure on `ℝ≥0 × Y`, measurability, rectangle count formula, and deterministic upper bound.
* `uniformRescaledPointMeasure`, `uniformIntensityMeasure`,
  `isLocallyFiniteMeasure_uniformIntensityMeasure`: rescaled point measure and limiting intensity
  measure on $\mathbb{R}_{\ge 0}^2$ for uniform $(0, 1)$ markers.
* `powerLawRescaledPointMeasure`, `powerLawIntensityMeasure`,
  `isLocallyFiniteMeasure_powerLawIntensityMeasure`: rescaled point measure and limiting intensity
  measure on $\mathbb{R}_{\ge 0} \times \mathbb{R}$ for power-law markers.
* `jointPowerLawRescaledPointMeasure`, `jointPowerLawIntensityMeasure`,
  `isLocallyFiniteMeasure_jointPowerLawIntensityMeasure`: joint multi-location rescaled point
  measure and intensity measure on $\mathrm{Fin}\, n \times (\mathbb{R}_{\ge 0} \times \mathbb{R})$.
* `tendsto_one_add_div_rpow_nat`, `tendsto_natFloor_div`, `tendsto_natCeil_sub_one_div`,
  `expected_rescaled_rect_eq_integral`, `nnvolume_prod_nnvolume_real_rect`,
  `nnvolume_prod_volume_real_rect`: analytic limit helpers and exact expected rectangle count and
  intensity rectangle integral formulas.

## Source correspondence

* Section 4.2 (`main.tex` lines 215–316): definitions of the uniform $(0, 1)$, single-location
  power-law, and joint multi-location power-law rescaled point processes and intensity measures.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2307_09940

/-! ### 1. Rescaled point measures and limiting intensities -/

/-- Index cutoff equivalence for rescaled birth times: `(k : ℝ) / L ≤ S ↔ k ≤ ⌊L * S⌋₊` for
`0 < L` and `0 ≤ S`. -/
theorem div_le_iff_le_natFloor {k : ℕ} {L S : ℝ} (hL : 0 < L) (hS : 0 ≤ S) :
    (k : ℝ) / L ≤ S ↔ k ≤ ⌊L * S⌋₊ := by
  rw [div_le_iff₀ hL, mul_comm S L]
  exact (Nat.le_floor_iff (mul_nonneg hL.le hS)).symm

private lemma isLocallyFiniteMeasure_map_limitPointMeasure
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (ω : Ω)
    {g : ℕ × ℝ → X} (hg : Measurable g)
    (hbound : ∀ x : X, ∃ U ∈ 𝓝 x, ∃ N : ℕ, ∀ p : ℕ × ℝ, g p ∈ U → p.1 ≤ N) :
    IsLocallyFiniteMeasure ((limitPointMeasure c G ω).map g) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hxU, N, hN⟩ := hbound x
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hxU
  refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
  rw [Measure.map_apply hg hVopen.measurableSet,
    limitPointMeasure_apply c G ω (hg hVopen.measurableSet)]
  have hvanish : ∀ k ∉ Finset.range (N + 1),
      (if k ≤ G k ω then (g ⁻¹' V).indicator (fun _ ↦ (1 : ℝ≥0∞)) (k, c k ω) else 0) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    split_ifs with hkG
    · exact Set.indicator_of_notMem
        (fun hmem ↦ absurd (hN (k, c k ω) (hVU hmem)) (by omega)) (fun _ ↦ (1 : ℝ≥0∞))
    · rfl
  rw [tsum_eq_sum hvanish]
  calc ∑ k ∈ Finset.range (N + 1),
        (if k ≤ G k ω then (g ⁻¹' V).indicator (fun _ ↦ (1 : ℝ≥0∞)) (k, c k ω) else 0)
      ≤ ∑ _k ∈ Finset.range (N + 1), (1 : ℝ≥0∞) :=
        Finset.sum_le_sum fun k _ ↦ by
          split_ifs
          · exact Set.indicator_le (fun _ _ ↦ le_rfl) _
          · exact zero_le_one
    _ = ((N + 1 : ℕ) : ℝ≥0∞) := by simp
    _ < ∞ := ENNReal.natCast_lt_top (N + 1)

/-- Construct a bundled `LocallyFiniteMeasure X` from a measure and its local finiteness
proof. -/
def mkLocallyFiniteMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (h : IsLocallyFiniteMeasure μ) : LocallyFiniteMeasure X :=
  ⟨μ, h⟩

/-- Definitional unfolding of `mkLocallyFiniteMeasure`. -/
theorem mkLocallyFiniteMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (h : IsLocallyFiniteMeasure μ) :
    mkLocallyFiniteMeasure μ h = ⟨μ, h⟩ :=
  rfl

@[simp, norm_cast]
theorem toMeasure_mkLocallyFiniteMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (h : IsLocallyFiniteMeasure μ) :
    ((mkLocallyFiniteMeasure μ h : LocallyFiniteMeasure X) : Measure X) = μ :=
  rfl

/-- Generic rescaled point measure on `ℝ≥0 × Y` mapping surviving points `(k, c_k)` to
`(k / L, g L c_k)` when `0 < L` (and `0` when `L ≤ 0`). -/
def rescaledPointMeasure
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (L : ℝ) (g : ℝ → ℝ → Y) (hg : ∀ L, Measurable (g L)) (ω : Ω) :
    LocallyFiniteMeasure (ℝ≥0 × Y) :=
  if hL : 0 < L then
    mkLocallyFiniteMeasure
      ((limitPointMeasure c G ω).map (fun p : ℕ × ℝ ↦
        (Real.toNNReal ((p.1 : ℝ) / L), g L p.2))) (by
      have hmeas : Measurable (fun p : ℕ × ℝ ↦
          (Real.toNNReal ((p.1 : ℝ) / L), g L p.2)) :=
        (continuous_real_toNNReal.measurable.comp
          ((Measurable.of_discrete.comp measurable_fst).div_const L)).prodMk
          ((hg L).comp measurable_snd)
      refine isLocallyFiniteMeasure_map_limitPointMeasure c G ω hmeas fun ⟨s₀, _⟩ ↦ ?_
      let S : ℝ := (s₀ : ℝ) + 1
      refine ⟨{p : ℝ≥0 × Y | (p.1 : ℝ) < S},
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).mem_nhds
          (lt_add_one (s₀ : ℝ)),
        ⌊L * S⌋₊, fun p hp ↦ ?_⟩
      change (Real.toNNReal ((p.1 : ℝ) / L) : ℝ) < S at hp
      rw [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg p.1) hL.le)] at hp
      exact (div_le_iff_le_natFloor hL (add_nonneg s₀.2 zero_le_one)).mp hp.le)
  else 0

/-- Measurability of `rescaledPointMeasure`. -/
theorem measurable_rescaledPointMeasure
    {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] [BorelSpace Y]
    {Ω : Type*} [MeasurableSpace Ω] {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc : ∀ k, Measurable (c k)) (hG : ∀ k, Measurable (G k))
    (L : ℝ) (g : ℝ → ℝ → Y) (hg : ∀ L, Measurable (g L)) :
    Measurable (fun ω ↦ rescaledPointMeasure c G L g hg ω) := by
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
  by_cases hL : 0 < L
  · have hto : (fun ω ↦ ((rescaledPointMeasure c G L g hg ω :
        LocallyFiniteMeasure (ℝ≥0 × Y)) : Measure (ℝ≥0 × Y))) =
        fun ω ↦ (limitPointMeasure c G ω).map (fun p : ℕ × ℝ ↦
          (Real.toNNReal ((p.1 : ℝ) / L), g L p.2)) := by
      ext ω : 1
      dsimp [rescaledPointMeasure]
      rw [dite_eq_left_of_eq_true (eq_true hL)]
      rfl
    rw [hto]
    have hmeas : Measurable (fun p : ℕ × ℝ ↦
        (Real.toNNReal ((p.1 : ℝ) / L), g L p.2)) :=
      (continuous_real_toNNReal.measurable.comp
        ((Measurable.of_discrete.comp measurable_fst).div_const L)).prodMk
        ((hg L).comp measurable_snd)
    exact (Measure.measurable_map _ hmeas).comp (measurable_limitPointMeasure hc hG)
  · have hto : (fun ω ↦ ((rescaledPointMeasure c G L g hg ω :
        LocallyFiniteMeasure (ℝ≥0 × Y)) : Measure (ℝ≥0 × Y))) = fun _ ↦ 0 := by
      ext ω : 1
      dsimp [rescaledPointMeasure]
      rw [dite_eq_right_of_eq_false (eq_false hL)]
      rfl
    rw [hto]
    exact measurable_const

/-- Rescaled point measure on $\mathbb{R}_{\ge 0}^2$ for uniform $(0, 1)$ markers, mapping each
surviving point $(k, c_k)$ of $\tilde{A}_\infty$ to $(k / L, \max(L c_k, 0))$ when $L > 0$
(and $0$ when $L \le 0$). -/
def uniformRescaledPointMeasure {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (L : ℝ) (ω : Ω) : LocallyFiniteMeasure (ℝ≥0 × ℝ≥0) :=
  rescaledPointMeasure c G L (fun L y ↦ Real.toNNReal (L * y))
    (fun _ ↦ continuous_real_toNNReal.measurable.comp (measurable_const.mul measurable_id)) ω

/-- Definitional unfolding of `uniformRescaledPointMeasure`. -/
theorem uniformRescaledPointMeasure_def {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (L : ℝ) (ω : Ω) :
    uniformRescaledPointMeasure c G L ω =
      if hL : 0 < L then
        mkLocallyFiniteMeasure
          ((limitPointMeasure c G ω).map (fun p : ℕ × ℝ ↦
            (Real.toNNReal ((p.1 : ℝ) / L), Real.toNNReal (L * p.2))))
          (by
            have h := (uniformRescaledPointMeasure c G L ω).prop
            dsimp [uniformRescaledPointMeasure, rescaledPointMeasure] at h
            rw [dite_eq_left_of_eq_true (eq_true hL)] at h
            exact h)
      else 0 := by
  by_cases hL : 0 < L
  · rw [dite_eq_left_of_eq_true (eq_true hL)]
    dsimp [uniformRescaledPointMeasure, rescaledPointMeasure]
    rw [dite_eq_left_of_eq_true (eq_true hL)]
  · rw [dite_eq_right_of_eq_false (eq_false hL)]
    dsimp [uniformRescaledPointMeasure, rescaledPointMeasure]
    rw [dite_eq_right_of_eq_false (eq_false hL)]

/-- Underlying measure of `uniformRescaledPointMeasure` when `0 < L`. -/
@[simp]
theorem toMeasure_uniformRescaledPointMeasure_of_pos {Ω : Type*}
    (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) {L : ℝ} (hL : 0 < L) (ω : Ω) :
    ((uniformRescaledPointMeasure c G L ω : LocallyFiniteMeasure (ℝ≥0 × ℝ≥0)) :
        Measure (ℝ≥0 × ℝ≥0)) =
      (limitPointMeasure c G ω).map (fun p : ℕ × ℝ ↦
        (Real.toNNReal ((p.1 : ℝ) / L), Real.toNNReal (L * p.2))) := by
  dsimp [uniformRescaledPointMeasure, rescaledPointMeasure]
  rw [dite_eq_left_of_eq_true (eq_true hL)]
  rfl

/-- `uniformRescaledPointMeasure` vanishes when `L ≤ 0`. -/
@[simp]
theorem uniformRescaledPointMeasure_of_nonpos {Ω : Type*}
    (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) {L : ℝ} (hL : L ≤ 0) (ω : Ω) :
    uniformRescaledPointMeasure c G L ω = 0 := by
  dsimp [uniformRescaledPointMeasure, rescaledPointMeasure]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr hL))

/-- Measurability of `uniformRescaledPointMeasure c G L` into
`LocallyFiniteMeasure (ℝ≥0 × ℝ≥0)`. -/
@[fun_prop]
theorem measurable_uniformRescaledPointMeasure {Ω : Type*} [MeasurableSpace Ω]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc : ∀ k, Measurable (c k)) (hG : ∀ k, Measurable (G k)) (L : ℝ) :
    Measurable (uniformRescaledPointMeasure c G L) :=
  measurable_rescaledPointMeasure hc hG L _
    (fun _ ↦ continuous_real_toNNReal.measurable.comp (measurable_const.mul measurable_id))

/-- Limiting intensity measure on $\mathbb{R}_{\ge 0}^2$ with density $e^{-sy} \, ds \, dy$
with respect to Lebesgue product measure `TauCeti.nnvolume.prod TauCeti.nnvolume`. -/
def uniformIntensityMeasure : Measure (ℝ≥0 × ℝ≥0) :=
  (TauCeti.nnvolume.prod TauCeti.nnvolume).withDensity
    (fun p : ℝ≥0 × ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-((p.1 : ℝ) * (p.2 : ℝ)))))

/-- Definitional unfolding of `uniformIntensityMeasure`. -/
theorem uniformIntensityMeasure_def :
    uniformIntensityMeasure =
      (TauCeti.nnvolume.prod TauCeti.nnvolume).withDensity
        (fun p : ℝ≥0 × ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-((p.1 : ℝ) * (p.2 : ℝ))))) :=
  rfl

instance isLocallyFiniteMeasure_uniformIntensityMeasure :
    IsLocallyFiniteMeasure uniformIntensityMeasure := by
  refine ⟨fun ⟨s₀, y₀⟩ ↦ ?_⟩
  let U : Set (ℝ≥0 × ℝ≥0) := Set.Iic (s₀ + 1) ×ˢ Set.Iic (y₀ + 1)
  refine ⟨U, (nhds_prod_eq (x := s₀) (y := y₀)).symm ▸
    Filter.prod_mem_prod (Iic_mem_nhds (lt_add_one s₀)) (Iic_mem_nhds (lt_add_one y₀)), ?_⟩
  rw [uniformIntensityMeasure_def, withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic)]
  have hsub1 : Set.Iic (s₀ + 1) ⊆ Set.Icc (0 : ℝ≥0) (s₀ + 1) :=
    fun x hx ↦ ⟨Subtype.coe_le_coe.mp x.2, hx⟩
  have hsub2 : Set.Iic (y₀ + 1) ⊆ Set.Icc (0 : ℝ≥0) (y₀ + 1) :=
    fun x hx ↦ ⟨Subtype.coe_le_coe.mp x.2, hx⟩
  have hlt1 : TauCeti.nnvolume (Set.Iic (s₀ + 1)) < ∞ :=
    (measure_mono hsub1).trans_lt (IsCompact.measure_lt_top isCompact_Icc)
  have hlt2 : TauCeti.nnvolume (Set.Iic (y₀ + 1)) < ∞ :=
    (measure_mono hsub2).trans_lt (IsCompact.measure_lt_top isCompact_Icc)
  calc ∫⁻ p in U, ENNReal.ofReal (Real.exp (-((p.1 : ℝ) * (p.2 : ℝ))))
        ∂(TauCeti.nnvolume.prod TauCeti.nnvolume)
      ≤ ∫⁻ _ in U, (1 : ℝ≥0∞) ∂(TauCeti.nnvolume.prod TauCeti.nnvolume) :=
        setLIntegral_mono_ae measurable_const.aemeasurable (ae_of_all _ fun p _ ↦ by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p.1.2 p.2.2))))
    _ = TauCeti.nnvolume (Set.Iic (s₀ + 1)) * TauCeti.nnvolume (Set.Iic (y₀ + 1)) := by
        dsimp only [U]
        rw [setLIntegral_const, one_mul, Measure.prod_prod]
    _ < ∞ := ENNReal.mul_lt_top hlt1 hlt2

/-- Rescaled point measure on $\mathbb{R}_{\ge 0} \times \mathbb{R}$ around location $a$ for
power-law markers under the repaired scaling exponent $\beta = 1 + \alpha$, mapping $(k, c_k)$
to $(k / L, L^{1 + \alpha} (c_k - a / L))$ when $L > 0$ (and $0$ when $L \le 0$). -/
def powerLawRescaledPointMeasure {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (α a L : ℝ) (ω : Ω) : LocallyFiniteMeasure (ℝ≥0 × ℝ) :=
  rescaledPointMeasure c G L (fun L y ↦ L ^ (1 + α) * (y - a / L))
    (fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const)) ω

/-- Definitional unfolding of `powerLawRescaledPointMeasure`. -/
theorem powerLawRescaledPointMeasure_def {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (α a L : ℝ) (ω : Ω) :
    powerLawRescaledPointMeasure c G α a L ω =
      if hL : 0 < L then
        mkLocallyFiniteMeasure
          ((limitPointMeasure c G ω).map (fun p : ℕ × ℝ ↦
            (Real.toNNReal ((p.1 : ℝ) / L), L ^ (1 + α) * (p.2 - a / L))))
          (by
            have h := (powerLawRescaledPointMeasure c G α a L ω).prop
            dsimp [powerLawRescaledPointMeasure, rescaledPointMeasure] at h
            rw [dite_eq_left_of_eq_true (eq_true hL)] at h
            exact h)
      else 0 := by
  by_cases hL : 0 < L
  · rw [dite_eq_left_of_eq_true (eq_true hL)]
    dsimp [powerLawRescaledPointMeasure, rescaledPointMeasure]
    rw [dite_eq_left_of_eq_true (eq_true hL)]
  · rw [dite_eq_right_of_eq_false (eq_false hL)]
    dsimp [powerLawRescaledPointMeasure, rescaledPointMeasure]
    rw [dite_eq_right_of_eq_false (eq_false hL)]

/-- Underlying measure of `powerLawRescaledPointMeasure` when `0 < L`. -/
@[simp]
theorem toMeasure_powerLawRescaledPointMeasure_of_pos {Ω : Type*}
    (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (α a : ℝ) {L : ℝ} (hL : 0 < L) (ω : Ω) :
    ((powerLawRescaledPointMeasure c G α a L ω : LocallyFiniteMeasure (ℝ≥0 × ℝ)) :
        Measure (ℝ≥0 × ℝ)) =
      (limitPointMeasure c G ω).map (fun p : ℕ × ℝ ↦
        (Real.toNNReal ((p.1 : ℝ) / L), L ^ (1 + α) * (p.2 - a / L))) := by
  dsimp [powerLawRescaledPointMeasure, rescaledPointMeasure]
  rw [dite_eq_left_of_eq_true (eq_true hL)]
  rfl

/-- `powerLawRescaledPointMeasure` vanishes when `L ≤ 0`. -/
@[simp]
theorem powerLawRescaledPointMeasure_of_nonpos {Ω : Type*}
    (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (α a : ℝ) {L : ℝ} (hL : L ≤ 0) (ω : Ω) :
    powerLawRescaledPointMeasure c G α a L ω = 0 := by
  dsimp [powerLawRescaledPointMeasure, rescaledPointMeasure]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr hL))

/-- Measurability of `powerLawRescaledPointMeasure c G α a L` into
`LocallyFiniteMeasure (ℝ≥0 × ℝ)`. -/
@[fun_prop]
theorem measurable_powerLawRescaledPointMeasure {Ω : Type*} [MeasurableSpace Ω]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc : ∀ k, Measurable (c k)) (hG : ∀ k, Measurable (G k)) (α a L : ℝ) :
    Measurable (powerLawRescaledPointMeasure c G α a L) :=
  measurable_rescaledPointMeasure hc hG L _
    (fun _ ↦ measurable_const.mul (measurable_id.sub measurable_const))

/-- Limiting marginal intensity measure on $\mathbb{R}_{\ge 0} \times \mathbb{R}$ around location
$a > 0$ with density $\frac{1 - \alpha}{a^\alpha} e^{-a s} \, ds \, dy$. -/
def powerLawIntensityMeasure (α a : ℝ) : Measure (ℝ≥0 × ℝ) :=
  (TauCeti.nnvolume.prod volume).withDensity
    (fun p : ℝ≥0 × ℝ ↦ ENNReal.ofReal ((1 - α) / (a ^ α) * Real.exp (-((p.1 : ℝ) * a))))

/-- Definitional unfolding of `powerLawIntensityMeasure`. -/
theorem powerLawIntensityMeasure_def (α a : ℝ) :
    powerLawIntensityMeasure α a =
      (TauCeti.nnvolume.prod volume).withDensity
        (fun p : ℝ≥0 × ℝ ↦ ENNReal.ofReal ((1 - α) / (a ^ α) * Real.exp (-((p.1 : ℝ) * a)))) :=
  rfl

instance isLocallyFiniteMeasure_powerLawIntensityMeasure (α a : ℝ) :
    IsLocallyFiniteMeasure (powerLawIntensityMeasure α a) := by
  refine ⟨fun ⟨s₀, y₀⟩ ↦ ?_⟩
  let U : Set (ℝ≥0 × ℝ) := Set.Iic (s₀ + 1) ×ˢ Set.Icc (y₀ - 1) (y₀ + 1)
  have hU_meas : MeasurableSet U := measurableSet_Iic.prod measurableSet_Icc
  refine ⟨U, (nhds_prod_eq (x := s₀) (y := y₀)).symm ▸
    Filter.prod_mem_prod (Iic_mem_nhds (lt_add_one s₀))
      (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
  rw [powerLawIntensityMeasure_def, withDensity_apply _ hU_meas]
  have hsub1 : Set.Iic (s₀ + 1) ⊆ Set.Icc (0 : ℝ≥0) (s₀ + 1) :=
    fun x hx ↦ ⟨Subtype.coe_le_coe.mp x.2, hx⟩
  have hlt1 : TauCeti.nnvolume (Set.Iic (s₀ + 1)) < ∞ :=
    (measure_mono hsub1).trans_lt (IsCompact.measure_lt_top isCompact_Icc)
  let C : ℝ := |(1 - α) / (a ^ α)| * Real.exp (((s₀ : ℝ) + 1) * |a|)
  calc ∫⁻ p in U, ENNReal.ofReal ((1 - α) / (a ^ α) * Real.exp (-((p.1 : ℝ) * a)))
        ∂(TauCeti.nnvolume.prod volume)
      ≤ ∫⁻ _ in U, ENNReal.ofReal C ∂(TauCeti.nnvolume.prod volume) :=
        setLIntegral_mono_ae measurable_const.aemeasurable
          (ae_of_all _ fun ⟨s, y⟩ ⟨hs, _⟩ ↦ ENNReal.ofReal_le_ofReal (by
            have hs_le : (s : ℝ) ≤ (s₀ : ℝ) + 1 := hs
            have harg : -((s : ℝ) * a) ≤ ((s₀ : ℝ) + 1) * |a| := by
              calc -((s : ℝ) * a) ≤ |(s : ℝ) * a| := neg_le_abs _
                _ = (s : ℝ) * |a| := by rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg s)]
                _ ≤ ((s₀ : ℝ) + 1) * |a| := mul_le_mul_of_nonneg_right hs_le (abs_nonneg a)
            calc (1 - α) / (a ^ α) * Real.exp (-((s : ℝ) * a))
                ≤ |(1 - α) / (a ^ α)| * Real.exp (-((s : ℝ) * a)) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
              _ ≤ C := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (abs_nonneg _)))
    _ = ENNReal.ofReal C *
        (TauCeti.nnvolume (Set.Iic (s₀ + 1)) * volume (Set.Icc (y₀ - 1) (y₀ + 1))) := by
        dsimp only [U]
        rw [setLIntegral_const, Measure.prod_prod, mul_comm]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top hlt1 (IsCompact.measure_lt_top isCompact_Icc))

/-- Pushing forward a locally finite measure along `Prod.mk i : Y → Fin n × Y` preserves local
finiteness. -/
theorem isLocallyFiniteMeasure_map_prodMk
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {n : ℕ} (i : Fin n) (ν : LocallyFiniteMeasure Y) :
    IsLocallyFiniteMeasure ((ν : Measure Y).map (Prod.mk i)) := by
  refine ⟨fun ⟨j, y⟩ ↦ ?_⟩
  obtain ⟨V, hyV, hV⟩ := (ν : Measure Y).finiteAt_nhds y
  obtain ⟨W, hWV, hWopen, hyW⟩ := mem_nhds_iff.mp hyV
  refine ⟨({j} : Set (Fin n)) ×ˢ W,
    ((isOpen_discrete _).prod hWopen).mem_nhds ⟨rfl, hyW⟩, ?_⟩
  rw [Measure.map_apply measurable_prodMk_left
    ((isOpen_discrete _).prod hWopen).measurableSet]
  by_cases hij : i = j
  · subst hij
    rw [show Prod.mk i ⁻¹' (({i} : Set (Fin n)) ×ˢ W) = W by ext z; simp]
    exact (measure_mono hWV).trans_lt hV
  · rw [show Prod.mk i ⁻¹' (({j} : Set (Fin n)) ×ˢ W) = ∅ by ext z; simp [hij], measure_empty]
    exact ENNReal.zero_lt_top

/-- Joint rescaled point measure on $\mathrm{Fin}\, n \times (\mathbb{R}_{\ge 0} \times \mathbb{R})$
stacking the rescaled point processes around locations $a_0, \dots, a_{n-1}$. -/
def jointPowerLawRescaledPointMeasure {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (α : ℝ) {n : ℕ} (a : Fin n → ℝ) (L : ℝ) (ω : Ω) :
    LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)) :=
  ∑ i : Fin n,
    mkLocallyFiniteMeasure
      (((powerLawRescaledPointMeasure c G α (a i) L ω :
        LocallyFiniteMeasure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ)).map (Prod.mk i))
      (isLocallyFiniteMeasure_map_prodMk i _)

/-- Definitional unfolding of `jointPowerLawRescaledPointMeasure`. -/
theorem jointPowerLawRescaledPointMeasure_def {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (α : ℝ) {n : ℕ} (a : Fin n → ℝ) (L : ℝ) (ω : Ω) :
    jointPowerLawRescaledPointMeasure c G α a L ω =
      ∑ i : Fin n,
        mkLocallyFiniteMeasure
          (((powerLawRescaledPointMeasure c G α (a i) L ω :
            LocallyFiniteMeasure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ)).map (Prod.mk i))
          (isLocallyFiniteMeasure_map_prodMk i _) :=
  rfl

/-- Underlying measure of `jointPowerLawRescaledPointMeasure`. -/
theorem toMeasure_jointPowerLawRescaledPointMeasure {Ω : Type*}
    (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ) (α : ℝ) {n : ℕ} (a : Fin n → ℝ) (L : ℝ) (ω : Ω) :
    ((jointPowerLawRescaledPointMeasure c G α a L ω :
        LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))) :
        Measure (Fin n × (ℝ≥0 × ℝ))) =
      ∑ i : Fin n,
        ((powerLawRescaledPointMeasure c G α (a i) L ω :
          LocallyFiniteMeasure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ)).map (Prod.mk i) := by
  rw [jointPowerLawRescaledPointMeasure_def, LocallyFiniteMeasure.toMeasure_sum]
  rfl

/-- Measurability of `jointPowerLawRescaledPointMeasure c G α a L`. -/
@[fun_prop]
theorem measurable_jointPowerLawRescaledPointMeasure {Ω : Type*} [MeasurableSpace Ω]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc : ∀ k, Measurable (c k)) (hG : ∀ k, Measurable (G k))
    (α : ℝ) {n : ℕ} (a : Fin n → ℝ) (L : ℝ) :
    Measurable (jointPowerLawRescaledPointMeasure c G α a L) := by
  rw [LocallyFiniteMeasure.measurable_iff_toMeasure]
  simp_rw [toMeasure_jointPowerLawRescaledPointMeasure]
  refine Measure.measurable_measure.mpr fun E hE ↦ ?_
  have heval : (fun ω ↦ (∑ i : Fin n,
      ((powerLawRescaledPointMeasure c G α (a i) L ω :
        LocallyFiniteMeasure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ)).map (Prod.mk i)) E) =
      fun ω ↦ ∑ i : Fin n,
        ((powerLawRescaledPointMeasure c G α (a i) L ω :
          LocallyFiniteMeasure (ℝ≥0 × ℝ)) : Measure (ℝ≥0 × ℝ)).map (Prod.mk i) E := by
    ext ω
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ih]
  rw [heval]
  exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ (Measure.measurable_coe hE).comp
    ((Measure.measurable_map (Prod.mk i) measurable_prodMk_left).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp
        (measurable_powerLawRescaledPointMeasure hc hG α (a i) L)))

/-- Joint limiting intensity measure on $\mathrm{Fin}\, n \times (\mathbb{R}_{\ge 0} \times
\mathbb{R})$ associated with distinct positive locations $a_0, \dots, a_{n-1}$. -/
def jointPowerLawIntensityMeasure (α : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    Measure (Fin n × (ℝ≥0 × ℝ)) :=
  ∑ i : Fin n, (powerLawIntensityMeasure α (a i)).map (Prod.mk i)

/-- Definitional unfolding of `jointPowerLawIntensityMeasure`. -/
theorem jointPowerLawIntensityMeasure_def (α : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    jointPowerLawIntensityMeasure α a =
      ∑ i : Fin n, (powerLawIntensityMeasure α (a i)).map (Prod.mk i) :=
  rfl

instance isLocallyFiniteMeasure_jointPowerLawIntensityMeasure (α : ℝ) {n : ℕ}
    (a : Fin n → ℝ) :
    IsLocallyFiniteMeasure (jointPowerLawIntensityMeasure α a) := by
  let ν : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)) :=
    ∑ i : Fin n,
      mkLocallyFiniteMeasure
        ((powerLawIntensityMeasure α (a i)).map (Prod.mk i))
        (isLocallyFiniteMeasure_map_prodMk i
          (mkLocallyFiniteMeasure (powerLawIntensityMeasure α (a i))
            (isLocallyFiniteMeasure_powerLawIntensityMeasure α (a i))))
  have hν : (ν : Measure (Fin n × (ℝ≥0 × ℝ))) = jointPowerLawIntensityMeasure α a := by
    dsimp only [ν]
    rw [LocallyFiniteMeasure.toMeasure_sum, jointPowerLawIntensityMeasure_def]
    rfl
  rw [← hν]
  exact ν.prop

/-! ### 2. Analytic, measure-theoretic, and Laplace helper lemmas -/

private lemma abs_log_one_add_sub_self_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - t| ≤ 2 * t ^ 2 := by
  obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp ht
  have h1t_pos : 0 < 1 + t := by linarith
  have hup : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos h1t_pos]
  have hlow_inv : Real.log ((1 + t)⁻¹) ≤ (1 + t)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
  rw [Real.log_inv] at hlow_inv
  have hlow : 1 - (1 + t)⁻¹ ≤ Real.log (1 + t) := by linarith
  have hdiff : t - (1 - (1 + t)⁻¹) = t ^ 2 / (1 + t) := by field_simp; ring
  have hbound : t ^ 2 / (1 + t) ≤ 2 * t ^ 2 := by
    rw [div_le_iff₀ h1t_pos]
    calc t ^ 2 = t ^ 2 * 1 := (mul_one _).symm
      _ ≤ 2 * t ^ 2 * (1 + t) := by nlinarith [sq_nonneg t]
  rw [abs_le]
  constructor <;> linarith

/-- Exponential limit `(1 + v x / L x) ^ (k x) → exp (s * v₀)` when `v x → v₀`,
`(k x : ℝ) / L x → s`, and `L x → atTop`. -/
theorem tendsto_one_add_div_rpow_nat {ι : Type*} {l : Filter ι}
    {v L : ι → ℝ} {k : ι → ℕ} {v₀ s : ℝ}
    (hv : Tendsto v l (𝓝 v₀))
    (hkL : Tendsto (fun x ↦ (k x : ℝ) / L x) l (𝓝 s))
    (hL : Tendsto L l atTop) :
    Tendsto (fun x ↦ (1 + v x / L x) ^ k x) l (𝓝 (Real.exp (s * v₀))) := by
  have hvL0 : Tendsto (fun x ↦ v x / L x) l (𝓝 0) := by simpa using hv.div_atTop hL
  have hsmall : ∀ᶠ x in l, |v x / L x| ≤ 1 / 2 :=
    (continuous_abs.tendsto 0 |>.comp hvL0).eventually
      (Iic_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 2))
  have herr0 : Tendsto (fun x ↦ 2 * ((k x : ℝ) / L x) * v x * (v x / L x)) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds.mul hkL).mul hv).mul hvL0)
  have hexp_arg :
      Tendsto (fun x ↦ (k x : ℝ) * Real.log (1 + v x / L x)) l (𝓝 (s * v₀)) := by
    have hprod : Tendsto (fun x ↦ ((k x : ℝ) / L x) * v x) l (𝓝 (s * v₀)) := hkL.mul hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hprod.sub herr0) (by simpa using hprod.add herr0) ?_ ?_
    · filter_upwards [hsmall, hL.eventually_gt_atTop 0] with x hx hLx
      have hmul := mul_le_mul_of_nonneg_left (abs_le.mp (abs_log_one_add_sub_self_le hx)).1
        (Nat.cast_nonneg (k x))
      have hid : (k x : ℝ) * (v x / L x - 2 * (v x / L x) ^ 2) =
          ((k x : ℝ) / L x) * v x - 2 * ((k x : ℝ) / L x) * v x * (v x / L x) := by
        field_simp [hLx.ne']
      linarith
    · filter_upwards [hsmall, hL.eventually_gt_atTop 0] with x hx hLx
      have hmul := mul_le_mul_of_nonneg_left (abs_le.mp (abs_log_one_add_sub_self_le hx)).2
        (Nat.cast_nonneg (k x))
      have hid : (k x : ℝ) * (v x / L x + 2 * (v x / L x) ^ 2) =
          ((k x : ℝ) / L x) * v x + 2 * ((k x : ℝ) / L x) * v x * (v x / L x) := by
        field_simp [hLx.ne']
      linarith
  refine ((Real.continuous_exp.tendsto (s * v₀)).comp hexp_arg).congr' ?_
  filter_upwards [hsmall] with x hx
  dsimp only [Function.comp_apply]
  rw [Real.exp_nat_mul, Real.exp_log (by linarith [(abs_le.mp hx).1])]

/-- Product-to-exponential limit $\prod_{k \in S_x} (1 - p_x(k)) \to e^{-\lambda}$ under
uniform smallness $0 \le p_x(k) \le \varepsilon_x \to 0$ and sum convergence
$\sum_{k \in S_x} p_x(k) \to \lambda$. -/
theorem tendsto_prod_one_sub_eq_exp_neg {ι : Type*} {l : Filter ι}
    {S : ι → Finset ℕ} {p : ι → ℕ → ℝ} {ε : ι → ℝ} {lam : ℝ}
    (hp_nn : ∀ x, ∀ k ∈ S x, 0 ≤ p x k)
    (hp_le : ∀ᶠ x in l, ∀ k ∈ S x, p x k ≤ ε x)
    (hε : Tendsto ε l (𝓝 0))
    (hsum : Tendsto (fun x ↦ ∑ k ∈ S x, p x k) l (𝓝 lam)) :
    Tendsto (fun x ↦ ∏ k ∈ S x, (1 - p x k)) l (𝓝 (Real.exp (-lam))) := by
  have hsmall : ∀ᶠ x in l, ε x ≤ 1 / 2 :=
    hε.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have herr0 : Tendsto (fun x ↦ 2 * ε x * ∑ k ∈ S x, p x k) l (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hε).mul hsum
  have hlog_sum : Tendsto (fun x ↦ ∑ k ∈ S x, Real.log (1 - p x k)) l (𝓝 (-lam)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hsum.neg.sub herr0) (by simpa using hsum.neg.add herr0) ?_ ?_
    · filter_upwards [hsmall, hp_le] with x hx hpx
      calc - ∑ k ∈ S x, p x k - 2 * ε x * ∑ k ∈ S x, p x k
          = ∑ k ∈ S x, (-p x k - 2 * ε x * p x k) := by
            rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        _ ≤ ∑ k ∈ S x, Real.log (1 - p x k) := Finset.sum_le_sum fun k hk ↦ by
            have hpk0 := hp_nn x k hk
            have hpkε := hpx k hk
            have habs : |-p x k| ≤ 1 / 2 := by rw [abs_neg, abs_of_nonneg hpk0]; exact hpkε.trans hx
            have h1 := (abs_le.mp (abs_log_one_add_sub_self_le habs)).1
            have hsq : (-p x k) ^ 2 ≤ ε x * p x k := by
              rw [neg_sq, sq]; exact mul_le_mul_of_nonneg_right hpkε hpk0
            rw [← sub_eq_add_neg 1 (p x k)] at h1
            linarith
    · filter_upwards [hsmall, hp_le] with x hx hpx
      calc ∑ k ∈ S x, Real.log (1 - p x k)
          ≤ ∑ k ∈ S x, (-p x k + 2 * ε x * p x k) := Finset.sum_le_sum fun k hk ↦ by
            have hpk0 := hp_nn x k hk
            have hpkε := hpx k hk
            have habs : |-p x k| ≤ 1 / 2 := by rw [abs_neg, abs_of_nonneg hpk0]; exact hpkε.trans hx
            have h2 := (abs_le.mp (abs_log_one_add_sub_self_le habs)).2
            have hsq : (-p x k) ^ 2 ≤ ε x * p x k := by
              rw [neg_sq, sq]; exact mul_le_mul_of_nonneg_right hpkε hpk0
            rw [← sub_eq_add_neg 1 (p x k)] at h2
            calc Real.log (1 - p x k) ≤ -p x k + 2 * (-p x k) ^ 2 := by linarith
              _ ≤ -p x k + 2 * (ε x * p x k) := by gcongr
              _ = -p x k + 2 * ε x * p x k := by ring
        _ = - ∑ k ∈ S x, p x k + 2 * ε x * ∑ k ∈ S x, p x k := by
            rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine ((Real.continuous_exp.tendsto (-lam)).comp hlog_sum).congr' ?_
  filter_upwards [hsmall, hp_le] with x hx hpx
  dsimp only [Function.comp_apply]
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun k hk ↦ Real.exp_log (by linarith [hpx k hk])

private lemma probReal_survival_and_marker_mem_Ioo
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) (m : ℕ) :
    P.real {ω | m + 1 ≤ G (m + 1) ω ∧ c (m + 1) ω ∈ Set.Ioo u v} =
      ∫ x in u..v, (1 - x) ^ m * f x := by
  let _ : IsProbabilityMeasure μ := ⟨by
    rw [← (hc_law 0).map_eq, Measure.map_apply_of_aemeasurable (hc_law 0).aemeasurable
      MeasurableSet.univ]
    simp⟩
  have hpair := hasLaw_pair hc_law hG_cond (m + 1)
  let E : Set (ℝ × ℕ) := Set.Ioo u v ×ˢ Set.Ici (m + 1)
  have hE : MeasurableSet E := measurableSet_Ioo.prod measurableSet_Ici
  have hpre : {ω | m + 1 ≤ G (m + 1) ω ∧ c (m + 1) ω ∈ Set.Ioo u v} =
      (fun ω ↦ (c (m + 1) ω, G (m + 1) ω)) ⁻¹' E := by
    ext ω; simp only [E, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, Set.mem_Ici,
      Set.mem_ofPred_eq]; tauto
  rw [Measure.real, hpre, ← Measure.map_apply_of_aemeasurable hpair.aemeasurable hE,
    hpair.map_eq, Measure.compProd_apply hE]
  have hset : ∀ x, Prod.mk x ⁻¹' E = if x ∈ Set.Ioo u v then Set.Ici (m + 1) else ∅ := fun x ↦ by
    ext k; by_cases hx : x ∈ Set.Ioo u v <;> simp [E, hx]
  simp_rw [hset]
  have hlint : ∫⁻ x, shiftedGeometricKernel x
        (if x ∈ Set.Ioo u v then Set.Ici (m + 1) else ∅) ∂μ =
      ∫⁻ x in Set.Ioo u v, ENNReal.ofReal ((1 - x) ^ m) ∂μ := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioo u v
    · simp only [hx, ↓reduceIte, Set.indicator_of_mem]
      exact shiftedGeometricKernel_Ici_succ (hu.trans hx.1) (hx.2.le.trans hv) m
    · simp [hx]
  have hg_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 - x) ^ m)) := by fun_prop
  rw [hlint, hμ_eq, setLIntegral_withDensity_eq_setLIntegral_mul _
    hf_meas.ennreal_ofReal hg_meas measurableSet_Ioo]
  have hint_f : IntegrableOn f (Set.Ioo u v) volume := by
    have hμ_fin : μ (Set.Ioo u v) < ∞ := measure_lt_top μ (Set.Ioo u v)
    rw [hμ_eq, withDensity_apply _ measurableSet_Ioo] at hμ_fin
    exact (lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable
      (ae_of_all (volume.restrict (Set.Ioo u v)) fun x ↦ hf_nn x)).mp hμ_fin.ne
  have hint_prod : IntegrableOn (fun x ↦ (1 - x) ^ m * f x) (Set.Ioo u v) volume :=
    (hint_f.mul_continuousOn_of_subset
      ((continuous_const.sub continuous_id).pow m).continuousOn
      measurableSet_Ioo isCompact_Icc Set.Ioo_subset_Icc_self).congr_fun
      (fun x _ ↦ mul_comm _ _) measurableSet_Ioo
  have hmul_comm : (∫⁻ x in Set.Ioo u v,
        ((fun x ↦ ENNReal.ofReal (f x)) * fun x ↦ ENNReal.ofReal ((1 - x) ^ m)) x ∂volume) =
      ∫⁻ x in Set.Ioo u v, ENNReal.ofReal ((1 - x) ^ m) * ENNReal.ofReal (f x) ∂volume :=
    setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦
      (Pi.mul_apply _ _ x).trans (mul_comm _ _)
  have hcongr : ∫⁻ x in Set.Ioo u v,
        ENNReal.ofReal ((1 - x) ^ m) * ENNReal.ofReal (f x) ∂volume =
      ENNReal.ofReal (∫ x in Set.Ioo u v, (1 - x) ^ m * f x ∂volume) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        (ENNReal.ofReal_mul (pow_nonneg (by linarith [hx.2, hv]) m)).symm,
      ← ofReal_integral_eq_lintegral_ofReal hint_prod
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦
          mul_nonneg (pow_nonneg (by linarith [hx.2, hv]) m) (hf_nn x)))]
  rw [hmul_comm, hcongr, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (pow_nonneg (by linarith [hx.2, hv]) m) (hf_nn x)),
    intervalIntegral.integral_of_le huv, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma ceil_sub_one_le_floor {L w z : ℝ} (hL : 0 < L) (hwz : w < z) :
    ⌈L * w⌉₊ - 1 ≤ ⌊L * z⌋₊ := by
  by_contra hlt
  rw [not_le] at hlt
  have h2 : 2 ≤ ⌈L * w⌉₊ := by omega
  have hLw_pos : 0 < L * w := by
    by_contra hle
    have hceil : ⌈L * w⌉₊ = 0 := Nat.ceil_eq_zero.mpr (not_lt.mp hle)
    omega
  have hceil_lt : ((⌈L * w⌉₊ - 1 : ℕ) : ℝ) < L * w := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith [Nat.ceil_lt_add_one hLw_pos.le]
  have hle_cast : ((⌊L * z⌋₊ + 1 : ℕ) : ℝ) ≤ ((⌈L * w⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
  rw [Nat.cast_add, Nat.cast_one] at hle_cast
  linarith [Nat.lt_floor_add_one (L * z), mul_lt_mul_of_pos_left hwz hL]

private lemma sum_one_sub_pow_Ico {a b : ℕ} (hab : a ≤ b) {x : ℝ} (hx : x ≠ 0) :
    ∑ m ∈ Finset.Ico a b, (1 - x) ^ m = ((1 - x) ^ a - (1 - x) ^ b) / x := by
  rw [geom_sum_Ico (fun h ↦ hx (by linarith)) hab]
  have hsub : (1 - x) - 1 = -x := by ring
  rw [hsub]
  field_simp
  ring

/-- Limit of `(⌊L * z⌋₊ : ℝ) / L` as `L → ∞` for `0 ≤ z`. -/
theorem tendsto_natFloor_div {z : ℝ} (hz : 0 ≤ z) :
    Tendsto (fun L : ℝ ↦ (⌊L * z⌋₊ : ℝ) / L) atTop (𝓝 z) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [le_div_iff₀ hL]
    calc (z - L⁻¹) * L = L * z - 1 := by field_simp [hL.ne']
      _ ≤ ⌊L * z⌋₊ := (Nat.sub_one_lt_floor (L * z)).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [div_le_iff₀ hL, mul_comm z L]
    exact Nat.floor_le (mul_nonneg hL.le hz)

/-- Limit of `((⌈L * w⌉₊ - 1 : ℕ) : ℝ) / L` as `L → ∞` for `0 < w`. -/
theorem tendsto_natCeil_sub_one_div {w : ℝ} (hw : 0 < w) :
    Tendsto (fun L : ℝ ↦ ((⌈L * w⌉₊ - 1 : ℕ) : ℝ) / L) atTop (𝓝 w) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 / w)] with L hL
    have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
    have hLw1 : 1 ≤ L * w := by
      calc (1 : ℝ) = (1 / w) * w := (one_div_mul_cancel hw.ne').symm
        _ ≤ L * w := mul_le_mul_of_nonneg_right hL hw.le
    have h1 : 1 ≤ ⌈L * w⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
    rw [Nat.cast_sub h1, Nat.cast_one, le_div_iff₀ hLpos]
    calc (w - L⁻¹) * L = L * w - 1 := by field_simp [hLpos.ne']
      _ ≤ (⌈L * w⌉₊ : ℝ) - 1 := sub_le_sub_right (Nat.le_ceil (L * w)) 1
  · filter_upwards [eventually_ge_atTop (1 / w)] with L hL
    have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
    have hLw1 : 1 ≤ L * w := by
      calc (1 : ℝ) = (1 / w) * w := (one_div_mul_cancel hw.ne').symm
        _ ≤ L * w := mul_le_mul_of_nonneg_right hL hw.le
    have h1 : 1 ≤ ⌈L * w⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
    rw [Nat.cast_sub h1, Nat.cast_one, div_le_iff₀ hLpos, mul_comm w L]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ L * w by linarith)]

/-- Rectangle count evaluation for `rescaledPointMeasure`. -/
theorem rescaledPointMeasure_real_rect
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    {L w z : ℝ} (hL : 0 < L) (hw : 0 ≤ w) (hwz : w ≤ z)
    (g : ℝ → ℝ → Y) (hg : ∀ L, Measurable (g L))
    {Q : Y → Prop} [DecidablePred Q] (hQ : MeasurableSet {y : Y | Q y}) (ω : Ω) :
    (rescaledPointMeasure c G L g hg ω : Measure (ℝ≥0 × Y)).real
        {p : ℝ≥0 × Y | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ Q p.2} =
      ∑ ℓ ∈ (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ)),
        if ℓ ≤ G ℓ ω ∧ Q (g L (c ℓ ω)) then (1 : ℝ) else 0 := by
  let E : Set (ℝ≥0 × Y) := {p : ℝ≥0 × Y | w ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ Q p.2}
  have hE_eq : E = (Subtype.val ⁻¹' Set.Icc w z) ×ˢ {y : Y | Q y} := by
    ext ⟨s, y⟩
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2⟩⟩
  have hE_meas : MeasurableSet E :=
    hE_eq ▸ (NNReal.continuous_coe.measurable measurableSet_Icc).prod hQ
  let mapFn : ℕ × ℝ → ℝ≥0 × Y := fun p ↦ (Real.toNNReal ((p.1 : ℝ) / L), g L p.2)
  have hmapFn_meas : Measurable mapFn :=
    (continuous_real_toNNReal.measurable.comp
      ((Measurable.of_discrete.comp measurable_fst).div_const L)).prodMk
      ((hg L).comp measurable_snd)
  have hto : ((rescaledPointMeasure c G L g hg ω : LocallyFiniteMeasure (ℝ≥0 × Y)) :
      Measure (ℝ≥0 × Y)) = (limitPointMeasure c G ω).map mapFn := by
    dsimp [rescaledPointMeasure, mapFn]
    rw [dite_eq_left_of_eq_true (eq_true hL)]
    rfl
  rw [Measure.real, hto, Measure.map_apply hmapFn_meas hE_meas,
    limitPointMeasure_apply c G ω (hmapFn_meas hE_meas)]
  have hmem_iff : ∀ ℓ : ℕ, (ℓ, c ℓ ω) ∈ mapFn ⁻¹' E ↔
      (L * w ≤ (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ L * z) ∧ Q (g L (c ℓ ω)) := fun ℓ ↦ by
    simp only [mapFn, E, Set.mem_preimage, Set.mem_ofPred_eq,
      Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg ℓ) hL.le)]
    rw [le_div_iff₀ hL, div_le_iff₀ hL, mul_comm z L, mul_comm w L, and_assoc]
  let S : Finset ℕ := (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ))
  have hvanish : ∀ ℓ ∉ S,
      (if ℓ ≤ G ℓ ω then (mapFn ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ℓ, c ℓ ω) else 0) =
        0 := by
    intro ℓ hℓ
    simp only [S, Finset.mem_filter, Finset.mem_range, not_and, not_le] at hℓ
    split_ifs with hℓG
    · refine Set.indicator_of_notMem (fun hm ↦ ?_) (fun _ ↦ (1 : ℝ≥0∞))
      rw [hmem_iff] at hm
      have hlt : ℓ < ⌊L * z⌋₊ + 1 := Nat.lt_succ_iff.mpr
        ((div_le_iff_le_natFloor hL (hw.trans hwz)).mp
          ((div_le_iff₀ hL).mpr (by linarith [hm.1.2])))
      linarith [hℓ hlt, hm.1.1]
    · rfl
  rw [tsum_eq_sum hvanish]
  have hterm : ∀ ℓ ∈ S,
      (if ℓ ≤ G ℓ ω then (mapFn ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ℓ, c ℓ ω) else 0) =
        ENNReal.ofReal (if ℓ ≤ G ℓ ω ∧ Q (g L (c ℓ ω)) then (1 : ℝ) else 0) := by
    intro ℓ hℓ
    simp only [S, Finset.mem_filter, Finset.mem_range] at hℓ
    have hLz : (ℓ : ℝ) ≤ L * z := ((div_le_iff₀ hL).mp
      ((div_le_iff_le_natFloor hL (hw.trans hwz)).mpr (Nat.lt_succ_iff.mp hℓ.1))).trans_eq
      (mul_comm z L)
    by_cases hℓG : ℓ ≤ G ℓ ω
    · by_cases hQℓ : Q (g L (c ℓ ω))
      · have hm : (ℓ, c ℓ ω) ∈ mapFn ⁻¹' E := (hmem_iff ℓ).mpr ⟨⟨hℓ.2, hLz⟩, hQℓ⟩
        simp [hℓG, hQℓ, hm]
      · have hnm : (ℓ, c ℓ ω) ∉ mapFn ⁻¹' E := fun hm ↦ hQℓ ((hmem_iff ℓ).mp hm).2
        simp [hℓG, hQℓ, hnm]
    · simp [hℓG]
  have hsum_eq : (∑ ℓ ∈ S,
        if ℓ ≤ G ℓ ω then (mapFn ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ℓ, c ℓ ω) else 0) =
      ENNReal.ofReal (∑ ℓ ∈ S,
        if ℓ ≤ G ℓ ω ∧ Q (g L (c ℓ ω)) then (1 : ℝ) else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ by split_ifs <;> norm_num)]
    exact Finset.sum_congr rfl hterm
  rw [hsum_eq, ENNReal.toReal_ofReal (Finset.sum_nonneg fun ℓ _ ↦ by split_ifs <;> norm_num)]

/-- Deterministic upper bound on `rescaledPointMeasure` over any measurable set with bounded first
coordinate. -/
theorem rescaledPointMeasure_real_box_bound
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    {L v₀ : ℝ} (hL : 0 < L) (g : ℝ → ℝ → Y) (hg : ∀ L, Measurable (g L))
    {E : Set (ℝ≥0 × Y)} (hE : MeasurableSet E) (hEv : ∀ p ∈ E, (p.1 : ℝ) ≤ v₀) (ω : Ω) :
    (rescaledPointMeasure c G L g hg ω : Measure (ℝ≥0 × Y)).real E ≤
      (⌊L * max v₀ 0⌋₊ + 1 : ℕ) := by
  let mapFn : ℕ × ℝ → ℝ≥0 × Y := fun p ↦ (Real.toNNReal ((p.1 : ℝ) / L), g L p.2)
  have hmapFn : Measurable mapFn :=
    (continuous_real_toNNReal.measurable.comp
      ((Measurable.of_discrete.comp measurable_fst).div_const L)).prodMk
      ((hg L).comp measurable_snd)
  have hto : ((rescaledPointMeasure c G L g hg ω : LocallyFiniteMeasure (ℝ≥0 × Y)) :
      Measure (ℝ≥0 × Y)) = (limitPointMeasure c G ω).map mapFn := by
    dsimp [rescaledPointMeasure, mapFn]
    rw [dite_eq_left_of_eq_true (eq_true hL)]
    rfl
  rw [Measure.real, hto, Measure.map_apply hmapFn hE, limitPointMeasure_apply c G ω (hmapFn hE)]
  let N : ℕ := ⌊L * max v₀ 0⌋₊ + 1
  have hvanish : ∀ ℓ ∉ Finset.range N,
      (if ℓ ≤ G ℓ ω then (mapFn ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ℓ, c ℓ ω) else 0) =
        0 := by
    intro ℓ hℓ
    rw [Finset.mem_range, not_lt] at hℓ
    split_ifs with hℓG
    · refine Set.indicator_of_notMem (fun hm ↦ ?_) _
      have h1 : (ℓ : ℝ) / L ≤ max v₀ 0 := by
        simpa [mapFn, Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg ℓ) hL.le)] using
          (hEv (mapFn (ℓ, c ℓ ω)) hm).trans (le_max_left _ _)
      have h2 := (div_le_iff_le_natFloor hL (le_max_right v₀ 0)).mp h1
      omega
    · rfl
  rw [tsum_eq_sum hvanish]
  have hle : ∑ ℓ ∈ Finset.range N,
        (if ℓ ≤ G ℓ ω then (mapFn ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ℓ, c ℓ ω) else 0) ≤
      (N : ℝ≥0∞) := by
    calc ∑ ℓ ∈ Finset.range N,
          (if ℓ ≤ G ℓ ω then (mapFn ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ℓ, c ℓ ω) else 0)
        ≤ ∑ _ℓ ∈ Finset.range N, (1 : ℝ≥0∞) := Finset.sum_le_sum fun ℓ _ ↦ by
          split_ifs
          · exact Set.indicator_le (fun _ _ ↦ le_rfl) _
          · exact zero_le_one
      _ = (N : ℝ≥0∞) := by simp
  calc (∑ ℓ ∈ Finset.range N,
        (if ℓ ≤ G ℓ ω then (mapFn ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ℓ, c ℓ ω) else 0)).toReal
      ≤ (N : ℝ≥0∞).toReal := ENNReal.toReal_mono (ENNReal.natCast_ne_top N) hle
    _ = (N : ℝ) := ENNReal.toReal_natCast N

/-- Exact integral formula for the expected number of surviving markers in `(u, v)` whose birth
time lies in `[w, z]`. -/
theorem expected_rescaled_rect_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hc_law : ∀ k, HasLaw (c k) μ P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ_eq : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {L w z u v : ℝ} (hL : 0 < L) (hwz : w < z) (hLw1 : 1 ≤ L * w)
    (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    (∫ ω, (∑ ℓ ∈ (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ)),
        if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo u v then (1 : ℝ) else 0) ∂P) =
      ∫ x in u..v, ((1 - x) ^ (⌈L * w⌉₊ - 1) - (1 - x) ^ ⌊L * z⌋₊) / x * f x := by
  let S : Finset ℕ := (Finset.range (⌊L * z⌋₊ + 1)).filter (fun ℓ : ℕ ↦ L * w ≤ (ℓ : ℝ))
  have hint_term : ∀ ℓ ∈ S,
      Integrable (fun ω ↦ if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo u v then (1 : ℝ) else 0) P :=
    fun ℓ _ ↦ Integrable.of_bound (Measurable.aestronglyMeasurable (Measurable.ite
      ((measurableSet_le measurable_const (hG_meas ℓ)).inter ((hc_meas ℓ) measurableSet_Ioo))
      measurable_const measurable_const)) 1 (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
  rw [integral_finsetSum S hint_term]
  have hM1 : 1 ≤ ⌈L * w⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hMN : ⌈L * w⌉₊ - 1 ≤ ⌊L * z⌋₊ := ceil_sub_one_le_floor hL hwz
  have hS_eq : S = (Finset.Ico (⌈L * w⌉₊ - 1) ⌊L * z⌋₊).image Nat.succ := by
    ext ℓ
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hℓ_lt, hLwℓ⟩
      have hceil : ⌈L * w⌉₊ ≤ ℓ := Nat.ceil_le.mpr hLwℓ
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
      exact ⟨m, ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      exact ⟨by omega, Nat.ceil_le.mp (by omega)⟩
  have hsum_m : ∑ ℓ ∈ S,
        ∫ ω, (if ℓ ≤ G ℓ ω ∧ c ℓ ω ∈ Set.Ioo u v then (1 : ℝ) else 0) ∂P =
      ∑ m ∈ Finset.Ico (⌈L * w⌉₊ - 1) ⌊L * z⌋₊, ∫ x in u..v, (1 - x) ^ m * f x := by
    rw [hS_eq, Finset.sum_image (fun m₁ _ m₂ _ h ↦ Nat.succ.inj h)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have heq_ind : (fun ω ↦ if m + 1 ≤ G (m + 1) ω ∧ c (m + 1) ω ∈ Set.Ioo u v
        then (1 : ℝ) else 0) =
        {ω | m + 1 ≤ G (m + 1) ω ∧ c (m + 1) ω ∈ Set.Ioo u v}.indicator
          (fun _ ↦ (1 : ℝ)) := by ext ω; simp [Set.indicator]
    have hmeas_set : MeasurableSet {ω | m + 1 ≤ G (m + 1) ω ∧ c (m + 1) ω ∈ Set.Ioo u v} :=
      (measurableSet_le measurable_const (hG_meas (m + 1))).inter
        ((hc_meas (m + 1)) measurableSet_Ioo)
    rw [heq_ind, integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_one]
    exact probReal_survival_and_marker_mem_Ioo hc_law hG_cond hf_meas hf_nn hμ_eq hu huv hv m
  rw [hsum_m]
  let _ : IsProbabilityMeasure μ := ⟨by
    rw [← (hc_law 0).map_eq, Measure.map_apply (hc_meas 0) MeasurableSet.univ]
    simp⟩
  have hint_f : IntegrableOn f (Set.Icc u v) volume := by
    have hμ_fin : μ (Set.Icc u v) < ∞ := measure_lt_top μ (Set.Icc u v)
    rw [hμ_eq, withDensity_apply _ measurableSet_Icc] at hμ_fin
    exact (lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable
      (ae_of_all (volume.restrict (Set.Icc u v)) fun x ↦ hf_nn x)).mp hμ_fin.ne
  have hint_x : ∀ m ∈ Finset.Ico (⌈L * w⌉₊ - 1) ⌊L * z⌋₊,
      IntervalIntegrable (fun x ↦ (1 - x) ^ m * f x) volume u v := by
    intro m _
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    exact (hint_f.mul_continuousOn_of_subset
      ((continuous_const.sub continuous_id).pow m).continuousOn
      measurableSet_Icc isCompact_Icc Subset.rfl).congr_fun
      (fun x _ ↦ mul_comm _ _) measurableSet_Icc
  rw [← intervalIntegral.integral_finsetSum hint_x]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le huv] at hx
  have hx_pos : 0 < x := hu.trans_le hx.1
  rw [← Finset.sum_mul, sum_one_sub_pow_Ico hMN hx_pos.ne']

private lemma nnvolume_prod_real_rect_aux
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν] (toR : Y → ℝ)
    (hmeas : Measurable toR)
    {u v c d : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hcd : c ≤ d)
    (hν : ∀ psi : ℝ → ℝ≥0∞, Measurable psi →
      ∫⁻ y : Y, (Set.Icc c d).indicator psi (toR y) ∂ν = ∫⁻ y in Set.Icc c d, psi y ∂volume)
    {g : ℝ → ℝ → ℝ} (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg_nn : ∀ s ∈ Set.Icc u v, ∀ y ∈ Set.Icc c d, 0 ≤ g s y) :
    ((TauCeti.nnvolume.prod ν).withDensity
        (fun p : ℝ≥0 × Y ↦ ENNReal.ofReal (g p.1 (toR p.2)))).real
        {p : ℝ≥0 × Y | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ c ≤ toR p.2 ∧ toR p.2 ≤ d} =
      ∫ y in c..d, ∫ s in u..v, g s y := by
  let E : Set (ℝ≥0 × Y) :=
    {p : ℝ≥0 × Y | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ c ≤ toR p.2 ∧ toR p.2 ≤ d}
  have hE_eq : E = (Subtype.val ⁻¹' Set.Icc u v) ×ˢ (toR ⁻¹' Set.Icc c d) := by
    ext ⟨s, y⟩
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
  have hE_meas : MeasurableSet E :=
    hE_eq ▸ (NNReal.continuous_coe.measurable measurableSet_Icc).prod (hmeas measurableSet_Icc)
  rw [Measure.real, withDensity_apply _ hE_meas, ← lintegral_indicator hE_meas]
  have hind_eq : E.indicator (fun p : ℝ≥0 × Y ↦ ENNReal.ofReal (g p.1 (toR p.2))) =
      fun p : ℝ≥0 × Y ↦
        (Set.Icc u v).indicator
          (fun s ↦ (Set.Icc c d).indicator (fun y ↦ ENNReal.ofReal (g s y)) (toR p.2)) p.1 := by
    ext ⟨s, y⟩
    by_cases hs : (s : ℝ) ∈ Set.Icc u v <;> by_cases hy : toR y ∈ Set.Icc c d <;>
      dsimp only [E] <;> simp only [Set.mem_ofPred_eq, Set.indicator, hs, hy, ↓reduceIte]
    · simp [hs.1, hs.2, hy.1, hy.2]
    · have hnot : ¬(u ≤ (s : ℝ) ∧ (s : ℝ) ≤ v ∧ c ≤ toR y ∧ toR y ≤ d) := by
        rw [Set.mem_Icc] at hs hy; tauto
      simp [hnot]
    · have hnot : ¬(u ≤ (s : ℝ) ∧ (s : ℝ) ≤ v ∧ c ≤ toR y ∧ toR y ≤ d) := by
        rw [Set.mem_Icc] at hs hy; tauto
      simp [hnot]
    · have hnot : ¬(u ≤ (s : ℝ) ∧ (s : ℝ) ≤ v ∧ c ≤ toR y ∧ toR y ≤ d) := by
        rw [Set.mem_Icc] at hs hy; tauto
      simp [hnot]
  rw [hind_eq]
  have hmeas_prod : Measurable (fun p : ℝ≥0 × Y ↦
      (Set.Icc u v).indicator
        (fun s ↦ (Set.Icc c d).indicator (fun y ↦ ENNReal.ofReal (g s y)) (toR p.2)) p.1) := by
    rw [← hind_eq]
    have hg_meas : Measurable (fun p : ℝ≥0 × Y ↦ ENNReal.ofReal (g (p.1 : ℝ) (toR p.2))) :=
      (hg_cont.measurable.comp
        ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
          (hmeas.comp measurable_snd))).ennreal_ofReal
    exact hg_meas.indicator hE_meas
  rw [lintegral_prod _ hmeas_prod.aemeasurable]
  have hinner_nn (s : ℝ≥0) :
      ∫⁻ y : Y, (Set.Icc u v).indicator
          (fun s' ↦ (Set.Icc c d).indicator (fun y' ↦ ENNReal.ofReal (g s' y')) (toR y)) s ∂ν =
        (Set.Icc u v).indicator (fun s' ↦ ENNReal.ofReal (∫ y in c..d, g s' y)) s := by
    by_cases hs : (s : ℝ) ∈ Set.Icc u v
    · simp only [hs, Set.indicator_of_mem]
      have hg_s_cont : Continuous (fun y' : ℝ ↦ g (s : ℝ) y') :=
        hg_cont.comp (continuous_const.prodMk continuous_id)
      rw [hν _ hg_s_cont.measurable.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal hg_s_cont.continuousOn.integrableOn_Icc
          ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun y hy ↦ hg_nn s hs y hy)),
        intervalIntegral.integral_of_le hcd, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    · simp [hs]
  simp_rw [hinner_nn]
  have hcont_inner : Continuous (fun s : ℝ ↦ ∫ y in c..d, g s y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg_cont c d
  have hmap_nnv : (∫⁻ s : ℝ≥0,
        (Set.Icc u v).indicator (fun s' ↦ ENNReal.ofReal (∫ y in c..d, g s' y)) s
          ∂TauCeti.nnvolume) =
      ∫⁻ s in Set.Icc u v, ENNReal.ofReal (∫ y in c..d, g s y) ∂volume := by
    rw [← lintegral_map (hcont_inner.measurable.ennreal_ofReal.indicator measurableSet_Icc)
        NNReal.continuous_coe.measurable,
      TauCeti.map_coe_nnvolume, ← lintegral_indicator measurableSet_Ici,
      ← lintegral_indicator measurableSet_Icc]
    congr 1; funext x
    by_cases hx : x ∈ Set.Icc u v
    · simp [hx, hu.trans hx.1]
    · simp [hx]
  rw [hmap_nnv]
  have hnn_outer : ∀ s ∈ Set.Icc u v, 0 ≤ ∫ y in c..d, g s y := fun s hs ↦
    intervalIntegral.integral_nonneg hcd fun y hy ↦ hg_nn s hs y hy
  rw [← ofReal_integral_eq_lintegral_ofReal hcont_inner.continuousOn.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ hnn_outer)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hnn_outer),
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le huv]
  rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le hcd]
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le huv]
  have hint_prod : Integrable (Function.uncurry g)
      ((volume.restrict (Set.Ioc u v)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact hg_cont.continuousOn.integrableOn_Icc.mono_set
      (Set.Icc_prod_Icc u v c d ▸ Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact integral_integral_swap hint_prod

/-- Rectangle measure of a density on `ℝ≥0 × ℝ≥0` with respect to `TauCeti.nnvolume.prod
TauCeti.nnvolume`. -/
theorem nnvolume_prod_nnvolume_real_rect {u v c d : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hc : 0 ≤ c) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℝ} (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg_nn : ∀ s ∈ Set.Icc u v, ∀ y ∈ Set.Icc c d, 0 ≤ g s y) :
    ((TauCeti.nnvolume.prod TauCeti.nnvolume).withDensity
        (fun p : ℝ≥0 × ℝ≥0 ↦ ENNReal.ofReal (g p.1 p.2))).real
        {p : ℝ≥0 × ℝ≥0 | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ c ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ d} =
      ∫ y in c..d, ∫ s in u..v, g s y :=
  nnvolume_prod_real_rect_aux TauCeti.nnvolume ((↑) : ℝ≥0 → ℝ) NNReal.continuous_coe.measurable
    hu huv hcd
    (fun psi hpsi ↦ by
      rw [← lintegral_map (hpsi.indicator measurableSet_Icc) NNReal.continuous_coe.measurable,
        TauCeti.map_coe_nnvolume, ← lintegral_indicator measurableSet_Ici,
        ← lintegral_indicator measurableSet_Icc]
      congr 1; funext x
      by_cases hx : x ∈ Set.Icc c d
      · simp [hx, hc.trans hx.1]
      · simp [hx])
    hg_cont hg_nn

/-- Rectangle measure of a density on `ℝ≥0 × ℝ` with respect to `TauCeti.nnvolume.prod volume`. -/
theorem nnvolume_prod_volume_real_rect {u v c d : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hcd : c ≤ d)
    {g : ℝ → ℝ → ℝ} (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg_nn : ∀ s ∈ Set.Icc u v, ∀ y ∈ Set.Icc c d, 0 ≤ g s y) :
    ((TauCeti.nnvolume.prod volume).withDensity
        (fun p : ℝ≥0 × ℝ ↦ ENNReal.ofReal (g p.1 p.2))).real
        {p : ℝ≥0 × ℝ | u ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ v ∧ c ≤ p.2 ∧ p.2 ≤ d} =
      ∫ y in c..d, ∫ s in u..v, g s y :=
  nnvolume_prod_real_rect_aux volume id measurable_id hu huv hcd
    (fun psi _ ↦ lintegral_indicator measurableSet_Icc psi) hg_cont hg_nn

end Papers.arxiv_2307_09940
