module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Che Chang, Matthieu R. Bloch, "Covert
   Online Decision Making: From Sequential Hypothesis Testing to Stochastic Bandits",
   arXiv:2311.12176 (v1), https://arxiv.org/abs/2311.12176. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bloch (2016) Lemma 1: Uniform Quadratic KL–Chi-Squared Mixture Bounds

This module formalizes the non-asymptotic quadratic relative-entropy vs. $\chi^2$-divergence
bounds of Bloch (2016) Lemma 1 on both single mixtures `(1 - α) • q₀ + α • q₁` and uniform
active-arm simplex mixtures `nonNullMix w q = ∑ x, w x • q x` (`w 0 = 0`, `∑ x, w x = 1`),
without third-moment assumptions.

## Main declarations

* `Papers.«arxiv-2311.12176».klDiv_mix_le`,
  `Papers.«arxiv-2311.12176».toReal_klDiv_mix_le`,
  `Papers.«arxiv-2311.12176».klDiv_mix_mono`: sharp quadratic upper bound and weight monotonicity
  for `klDiv ((1 - α) • q₀ + α • q₁) q₀`.
* `Papers.«arxiv-2311.12176».nonNullMix`, `Papers.«arxiv-2311.12176».IsNonNullWeights`:
  convex mixtures over active arms `x ≠ 0`.
* `Papers.«arxiv-2311.12176».chiSqDiv_nonNullMix_ne_top`,
  `Papers.«arxiv-2311.12176».toReal_chiSqDiv_nonNullMix_eq`,
  `Papers.«arxiv-2311.12176».exists_pos_inf_chiSqDiv_of_no_null_mixture`: exact quadratic
  expansion and uniform positivity of `chiSqDiv (nonNullMix w q) (q 0)` over the compact
  active-arm simplex when no active mixture reproduces `q 0`.
* `Papers.«arxiv-2311.12176».bloch_lemma1_upper_uniform`,
  `Papers.«arxiv-2311.12176».bloch_lemma1_lower_uniform`: uniform simplex upper and lower bounds
  between `klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)` and
  `(α^2 / 2) * chiSqDiv (nonNullMix w q) (q 0)`.

## Source correspondence

* Bloch (2016) Lemma 1 used in `(704)`, `(890)`, `(1225)`, `(1405)`, and `(1596)`.
-/

@[expose] public section

open Filter Finset Function InformationTheory MeasurableSpace MeasureTheory Preorder
  ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_12176

section BlochMixtureDiv

private lemma memLp_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (p : ℝ≥0∞) (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun z ↦ ∑ i ∈ s, f i z) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma klFun_le_sq_div_of_le {α r : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hr : 1 - α ≤ r) :
    klFun r ≤ (r - 1) ^ 2 / (2 * (1 - α)) := by
  let c : ℝ := 1 - α
  have hc : 0 < c := sub_pos.mpr hα1
  have hc_le : c ≤ 1 := sub_le_self 1 hα0
  let g : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 / (2 * c) - klFun x
  let g' : ℝ → ℝ := fun x ↦ (x - 1) / c - Real.log x
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2 / (2 * c)) ((x - 1) / c) x := by
      refine (((hasDerivAt_id x).sub_const 1).pow 2).div_const (2 * c) |>.congr_deriv ?_
      dsimp
      field_simp [hc.ne']
    have h2 : HasDerivAt klFun (Real.log x) x := hasDerivAt_klFun (Set.mem_Ioi.mp hx).ne'
    exact h1.sub h2
  have hg'_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (1 / c - 1 / x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - 1) / c) (1 / c) x :=
      ((hasDerivAt_id x).sub_const 1).div_const c |>.congr_deriv (by simp)
    exact h1.sub ((Real.hasDerivAt_log (Set.mem_Ioi.mp hx).ne').congr_deriv (by simp [one_div]))
  have hg'_nonneg_deriv : ∀ x ∈ Set.Ici c, 0 ≤ 1 / c - 1 / x := by
    intro x hx
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hc hx)
  have hg'_mono : MonotoneOn g' (Set.Ici c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici c) ?_ ?_ fun x hx ↦ ?_
    · refine ContinuousOn.sub ?_ (Real.continuousOn_log.mono fun x hx ↦ ?_)
      · exact ((continuous_id.sub continuous_const).div_const c).continuousOn
      · exact (lt_of_lt_of_le hc hx).ne'
    · intro x hx
      exact (hg'_deriv x
        (lt_of_lt_of_le hc (interior_subset hx))).differentiableAt.differentiableWithinAt
    · have hpos : 0 < x := lt_of_lt_of_le hc (interior_subset hx)
      rw [(hg'_deriv x hpos).deriv]
      exact hg'_nonneg_deriv x (interior_subset hx)
  have hg'1 : g' 1 = 0 := by simp [g']
  suffices 0 ≤ g r by dsimp [g] at this; linarith
  rcases le_total 1 r with h1r | hr1
  · have hg_mono : MonotoneOn g (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ fun x hx ↦ ?_
      · exact (((continuous_id.sub continuous_const).pow 2).div_const (2 * c)).sub
          continuous_klFun |>.continuousOn
      · intro x hx
        exact (hg_deriv x
          (lt_of_lt_of_le zero_lt_one (interior_subset hx))).differentiableAt.differentiableWithinAt
      · have hx1 : 1 ≤ x := interior_subset hx
        rw [(hg_deriv x (lt_of_lt_of_le zero_lt_one hx1)).deriv, ← hg'1]
        exact hg'_mono hc_le (le_trans hc_le hx1) hx1
    have hg1 : g 1 = 0 := by simp [g, klFun_one]
    simpa [hg1] using hg_mono (by simp : (1 : ℝ) ∈ Set.Ici 1) h1r h1r
  · have hg_anti : AntitoneOn g (Set.Icc c 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc c 1) ?_ ?_ fun x hx ↦ ?_
      · exact (((continuous_id.sub continuous_const).pow 2).div_const (2 * c)).sub
          continuous_klFun |>.continuousOn
      · intro x hx
        exact (hg_deriv x
          (lt_of_lt_of_le hc (interior_subset hx).1)).differentiableAt.differentiableWithinAt
      · have hxc : x ∈ Set.Icc c 1 := interior_subset hx
        rw [(hg_deriv x (lt_of_lt_of_le hc hxc.1)).deriv, ← hg'1]
        exact hg'_mono hxc.1 hc_le hxc.2
    have hg1 : g 1 = 0 := by simp [g, klFun_one]
    simpa [hg1] using hg_anti ⟨hr, hr1⟩ ⟨hc_le, le_rfl⟩ hr1

private lemma klFun_one_add_ge_sq_div_of_le {δ u : ℝ} (hδ : 0 ≤ δ) (hu0 : -1 ≤ u) (huδ : u ≤ δ) :
    u ^ 2 / (2 * (1 + δ)) ≤ klFun (1 + u) := by
  let c : ℝ := 1 + δ
  have hc : 0 < c := by positivity
  let h : ℝ → ℝ := fun x ↦ klFun (1 + x) - x ^ 2 / (2 * c)
  let h' : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x / c
  rcases hu0.eq_or_lt with rfl | hu_gt
  · simp only [add_neg_cancel, klFun_zero, neg_sq, one_pow]
    have h2c : 1 ≤ 2 * c := by linarith
    exact div_le_one_of_le₀ h2c (by positivity)
  have hh_deriv : ∀ x ∈ Set.Ioi (-1 : ℝ), HasDerivAt h (h' x) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun y : ℝ ↦ klFun (1 + y)) (Real.log (1 + x)) x :=
      ((hasDerivAt_klFun h1x.ne').comp x ((hasDerivAt_id x).const_add 1)).congr_deriv (by simp)
    have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * c)) (x / c) x := by
      refine (((hasDerivAt_id x).pow 2).div_const (2 * c)).congr_deriv ?_
      dsimp
      field_simp [hc.ne']
    exact h1.sub h2
  have hh'_deriv : ∀ x ∈ Set.Ioi (-1 : ℝ), HasDerivAt h' (1 / (1 + x) - 1 / c) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x :=
      (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log h1x.ne').congr_deriv (by simp)
    have h2 : HasDerivAt (fun y : ℝ ↦ y / c) (1 / c) x :=
      (hasDerivAt_id x).div_const c |>.congr_deriv (by simp)
    exact h1.sub h2
  have hh'_mono : MonotoneOn h' (Set.Ioc (-1) δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc (-1) δ) ?_ ?_ fun x hx ↦ ?_
    · refine ContinuousOn.sub ?_ (continuous_id.div_const c).continuousOn
      exact Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
        fun x hx ↦ (by dsimp; linarith [hx.1] : (1 + x) ≠ 0)
    · intro x hx
      exact (hh'_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · have hxmem : x ∈ Set.Ioc (-1) δ := interior_subset hx
      have h1x : 0 < 1 + x := by linarith [hxmem.1]
      rw [(hh'_deriv x hxmem.1).deriv]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1x (by linarith [hxmem.2]))
  have hh'0 : h' 0 = 0 := by simp [h']
  have hh0 : h 0 = 0 := by simp [h, klFun_one]
  suffices 0 ≤ h u by dsimp [h] at this; linarith
  rcases le_total 0 u with h0u | hu0_le
  · have hh_mono : MonotoneOn h (Set.Icc 0 δ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) ?_ ?_ fun x hx ↦ ?_
      · exact ((continuous_klFun.comp (continuous_const.add continuous_id)).sub
          ((continuous_id.pow 2).div_const (2 * c))).continuousOn
      · intro x hx
        have hx1 : -1 < x := by linarith [(interior_subset hx).1]
        exact (hh_deriv x hx1).differentiableAt.differentiableWithinAt
      · have hxmem : x ∈ Set.Icc 0 δ := interior_subset hx
        have hx1 : -1 < x := by linarith [hxmem.1]
        rw [(hh_deriv x hx1).deriv, ← hh'0]
        exact hh'_mono ⟨by norm_num, hδ⟩ ⟨hx1, hxmem.2⟩ hxmem.1
    simpa [hh0] using hh_mono ⟨le_rfl, hδ⟩ ⟨h0u, huδ⟩ h0u
  · have hh_anti : AntitoneOn h (Set.Ioc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0) ?_ ?_ fun x hx ↦ ?_
      · exact ((continuous_klFun.comp (continuous_const.add continuous_id)).sub
          ((continuous_id.pow 2).div_const (2 * c))).continuousOn
      · intro x hx
        exact (hh_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
      · have hxmem : x ∈ Set.Ioc (-1) 0 := interior_subset hx
        rw [(hh_deriv x hxmem.1).deriv, ← hh'0]
        exact hh'_mono ⟨hxmem.1, hxmem.2.trans hδ⟩ ⟨by norm_num, hδ⟩ hxmem.2
    simpa [hh0] using hh_anti ⟨hu_gt, hu0_le⟩ ⟨by norm_num, le_rfl⟩ hu0_le

/-- **Non-asymptotic Bloch (2016) Lemma 1 upper bound**: for any probability measures `q₀, q₁` with
`chiSqDiv q₁ q₀ ≠ ∞` and any `α : ℝ≥0` with `α < 1`,
`klDiv ((1 - α) • q₀ + α • q₁) q₀ ≤`
`ENNReal.ofReal ((α : ℝ)^2 / (2 * (1 - α)) * (chiSqDiv q₁ q₀).toReal)`. -/
theorem klDiv_mix_le {𝒵 : Type*} [MeasurableSpace 𝒵] {q₀ q₁ : Measure 𝒵}
    [IsProbabilityMeasure q₀] [IsProbabilityMeasure q₁] {α : ℝ≥0} (hα : α < 1)
    (hχ : chiSqDiv q₁ q₀ ≠ ∞) :
    klDiv ((1 - α) • q₀ + α • q₁) q₀ ≤
      ENNReal.ofReal ((α : ℝ) ^ 2 / (2 * (1 - (α : ℝ))) * (chiSqDiv q₁ q₀).toReal) := by
  have h1α : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.mpr hα
  have hq₁_ac : q₁ ≪ q₀ := absolutelyContinuous_of_chiSqDiv_ne_top hχ
  let μ : Measure 𝒵 := (1 - α) • q₀ + α • q₁
  have hμ_ac : μ ≪ q₀ := (Measure.AbsolutelyContinuous.rfl.smul_left (1 - α)).add_left
    (hq₁_ac.smul_left α)
  have hrn : μ.rnDeriv q₀ =ᵐ[q₀]
      fun z ↦ (((1 - α : ℝ≥0) : ℝ≥0∞) + (α : ℝ≥0∞) * q₁.rnDeriv q₀ z) := by
    filter_upwards [Measure.rnDeriv_add' ((1 - α) • q₀) (α • q₁) q₀,
      Measure.rnDeriv_smul_left' q₀ q₀ (1 - α),
      Measure.rnDeriv_smul_left' q₁ q₀ α, q₀.rnDeriv_self] with z hadd hsm0 hsm1 hself
    rw [Pi.add_apply] at hadd
    rw [hadd, hsm0, hsm1, Pi.smul_apply, Pi.smul_apply, hself]
    simp [ENNReal.smul_def, smul_eq_mul]
  have hrn_pt : ∀ᵐ z ∂q₀,
      ENNReal.ofReal (klFun ((μ.rnDeriv q₀ z).toReal)) ≤
        ENNReal.ofReal ((α : ℝ) ^ 2 / (2 * (1 - (α : ℝ))) *
          ((q₁.rnDeriv q₀ z).toReal - 1) ^ 2) := by
    filter_upwards [hrn, Measure.rnDeriv_lt_top q₁ q₀] with z hz hz_top
    have htoReal : (μ.rnDeriv q₀ z).toReal =
        (1 - (α : ℝ)) + (α : ℝ) * (q₁.rnDeriv q₀ z).toReal := by
      rw [hz, ENNReal.toReal_add ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
        hz_top.ne), ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.coe_toReal,
        NNReal.coe_sub hα.le, NNReal.coe_one]
    rw [htoReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr_ge : 1 - (α : ℝ) ≤ (1 - (α : ℝ)) + (α : ℝ) * (q₁.rnDeriv q₀ z).toReal := by
      have : 0 ≤ (α : ℝ) * (q₁.rnDeriv q₀ z).toReal :=
        mul_nonneg α.coe_nonneg ENNReal.toReal_nonneg
      linarith
    have hkl := klFun_le_sq_div_of_le α.coe_nonneg hα hr_ge
    have hsq : (((1 - (α : ℝ)) + (α : ℝ) * (q₁.rnDeriv q₀ z).toReal) - 1) ^ 2 =
        (α : ℝ) ^ 2 * ((q₁.rnDeriv q₀ z).toReal - 1) ^ 2 := by ring
    rw [hsq] at hkl
    refine hkl.trans_eq ?_
    ring
  rw [klDiv_eq_lintegral_klFun_of_ac hμ_ac]
  refine (lintegral_mono_ae hrn_pt).trans ?_
  have hc_nn : 0 ≤ (α : ℝ) ^ 2 / (2 * (1 - (α : ℝ))) := div_nonneg (sq_nonneg _) (by linarith)
  simp_rw [ENNReal.ofReal_mul hc_nn]
  rw [lintegral_const_mul _ (by fun_prop), ← chiSqDiv_of_ac hq₁_ac, ENNReal.ofReal_toReal hχ]

/-- Real-valued version of `klDiv_mix_le`. -/
theorem toReal_klDiv_mix_le {𝒵 : Type*} [MeasurableSpace 𝒵] {q₀ q₁ : Measure 𝒵}
    [IsProbabilityMeasure q₀] [IsProbabilityMeasure q₁] {α : ℝ≥0} (hα : α < 1)
    (hχ : chiSqDiv q₁ q₀ ≠ ∞) :
    (klDiv ((1 - α) • q₀ + α • q₁) q₀).toReal ≤
      (α : ℝ) ^ 2 / (2 * (1 - (α : ℝ))) * (chiSqDiv q₁ q₀).toReal :=
  ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (div_nonneg (sq_nonneg _)
      (by have h1 : (α : ℝ) < 1 := hα; linarith)) ENNReal.toReal_nonneg)
    (klDiv_mix_le hα hχ)

/-- Monotonicity of mixture divergence in mixing weight `0 ≤ β ≤ α ≤ 1`. -/
theorem klDiv_mix_mono {𝒵 : Type*} [MeasurableSpace 𝒵] {q₀ q₁ : Measure 𝒵}
    [IsProbabilityMeasure q₀] [IsProbabilityMeasure q₁] {α β : ℝ≥0}
    (hβα : β ≤ α) (hα1 : α ≤ 1) :
    klDiv ((1 - β) • q₀ + β • q₁) q₀ ≤ klDiv ((1 - α) • q₀ + α • q₁) q₀ := by
  rcases eq_or_ne α 0 with rfl | hα0
  · obtain rfl : β = 0 := le_antisymm hβα zero_le
    rfl
  let w : ℝ≥0 := β / α
  have hw_le : w ≤ 1 := div_le_one_of_le₀ hβα zero_le
  have hmix : (1 - β) • q₀ + β • q₁ =
      (1 - w) • q₀ + w • ((1 - α) • q₀ + α • q₁) := by
    have hmul : w * α = β := div_mul_cancel₀ β hα0
    have h1 : (1 - w) + w * (1 - α) = 1 - β := by
      apply NNReal.coe_injective
      push_cast [NNReal.coe_sub hw_le, NNReal.coe_sub hα1, NNReal.coe_sub (hβα.trans hα1)]
      have hmul_r : (w : ℝ) * (α : ℝ) = β := congrArg NNReal.toReal hmul
      linarith
    rw [smul_add, smul_smul, smul_smul, hmul, ← add_assoc, ← add_smul, h1]
  have h1w : (1 - w) + w = 1 := tsub_add_cancel_of_le hw_le
  have hconv := klDiv_smul_add_smul_le_add (μ₁ := q₀) (μ₂ := (1 - α) • q₀ + α • q₁)
    (ν₁ := q₀) (ν₂ := q₀) h1w
  rw [← add_smul, h1w, one_smul] at hconv
  rw [hmix]
  refine hconv.trans ?_
  rw [klDiv_self, mul_zero, zero_add]
  exact mul_le_of_le_one_left bot_le (ENNReal.coe_le_one_iff.mpr hw_le)

/-- Mixture distribution `∑ x, w x • q x` on `Fin (K + 1)`. -/
noncomputable def nonNullMix {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (w : Fin (K + 1) → ℝ≥0) (q : Fin (K + 1) → Measure 𝒵) : Measure 𝒵 :=
  ∑ x : Fin (K + 1), w x • q x

lemma nonNullMix_def {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (w : Fin (K + 1) → ℝ≥0) (q : Fin (K + 1) → Measure 𝒵) :
    nonNullMix w q = ∑ x : Fin (K + 1), w x • q x :=
  rfl

lemma isProbabilityMeasure_nonNullMix {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {w : Fin (K + 1) → ℝ≥0} (hw : ∑ x : Fin (K + 1), w x = 1)
    (q : Fin (K + 1) → Measure 𝒵) [∀ x, IsProbabilityMeasure (q x)] :
    IsProbabilityMeasure (nonNullMix w q) := by
  refine ⟨?_⟩
  rw [nonNullMix_def, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact_mod_cast hw

/-- Predicate for normalized weights supported on active arms `x ≠ 0`. -/
def IsNonNullWeights {K : ℕ} (w : Fin (K + 1) → ℝ≥0) : Prop :=
  w 0 = 0 ∧ ∑ x : Fin (K + 1), w x = 1

lemma IsNonNullWeights.isProbabilityMeasure {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {w : Fin (K + 1) → ℝ≥0} (hw : IsNonNullWeights w) (q : Fin (K + 1) → Measure 𝒵)
    [∀ x, IsProbabilityMeasure (q x)] :
    IsProbabilityMeasure (nonNullMix w q) :=
  isProbabilityMeasure_nonNullMix hw.2 q

private lemma rnDeriv_finset_sum_nnreal {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (w : ι → ℝ≥0) (μ : ι → Measure α) (ν : Measure α)
    [∀ i, IsFiniteMeasure (μ i)] [SigmaFinite ν] :
    (∑ i : ι, w i • μ i).rnDeriv ν =ᵐ[ν]
      fun z ↦ ∑ i : ι, (w i : ℝ≥0∞) * (μ i).rnDeriv ν z := by
  classical
  have hind : ∀ s : Finset ι,
      (∑ i ∈ s, w i • μ i).rnDeriv ν =ᵐ[ν]
        fun z ↦ ∑ i ∈ s, (w i : ℝ≥0∞) * (μ i).rnDeriv ν z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Measure.rnDeriv_zero ν
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Measure.rnDeriv_add' (w a • μ a) (∑ i ∈ s, w i • μ i) ν,
        Measure.rnDeriv_smul_left' (μ a) ν (w a), ih] with z hadd hsm hrest
      rw [Pi.add_apply] at hadd
      rw [hadd, hsm, hrest, Pi.smul_apply]
      simp [ENNReal.smul_def, smul_eq_mul]
  exact hind Finset.univ

/-- Finiteness of `chiSqDiv (nonNullMix w q) (q 0)` when each `q x` (`x ≠ 0`) has finite `χ²`. -/
lemma chiSqDiv_nonNullMix_ne_top {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞) (w : Fin (K + 1) → ℝ≥0) :
    chiSqDiv (nonNullMix w q) (q 0) ≠ ∞ := by
  have hχ_all : ∀ x : Fin (K + 1), chiSqDiv (q x) (q 0) ≠ ∞ := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · exact hχ x hx
  have hac_all : ∀ x, q x ≪ q 0 := fun x ↦ absolutelyContinuous_of_chiSqDiv_ne_top (hχ_all x)
  have hmix_ac : nonNullMix w q ≪ q 0 := by
    intro s hs
    rw [nonNullMix_def, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun x _ ↦ by
      rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul, hac_all x hs, mul_zero]
  have hrn := rnDeriv_finset_sum_nnreal w q (q 0)
  have hrn_lt : ∀ x : Fin (K + 1), ∀ᵐ z ∂(q 0), (q x).rnDeriv (q 0) z < ∞ :=
    fun x ↦ Measure.rnDeriv_lt_top _ _
  have hr_mem : ∀ x, MemLp (fun z ↦ ((q x).rnDeriv (q 0) z).toReal) 2 (q 0) :=
    fun x ↦ memLp_two_rnDeriv_of_chiSqDiv_ne_top (hχ_all x)
  have hmix_mem : MemLp (fun z ↦ ((nonNullMix w q).rnDeriv (q 0) z).toReal) 2 (q 0) := by
    have hsum_mem : MemLp (fun z ↦ ∑ x : Fin (K + 1), (w x : ℝ) * ((q x).rnDeriv (q 0) z).toReal)
        2 (q 0) :=
      memLp_finset_sum' Finset.univ 2 fun x _ ↦ (hr_mem x).const_mul (w x : ℝ)
    refine hsum_mem.ae_eq ?_
    filter_upwards [hrn, ae_all_iff.mpr hrn_lt] with z hz hlt
    rw [nonNullMix_def, hz, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    · intro x _
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hlt x).ne
  have hint_sq : Integrable (fun z ↦ (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2) (q 0) :=
    (hmix_mem.sub (memLp_const 1)).integrable_sq
  rw [chiSqDiv_of_ac hmix_ac,
    ← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- Exact bilinear expansion of `(chiSqDiv (nonNullMix w q) (q 0)).toReal` in weights `w`. -/
lemma toReal_chiSqDiv_nonNullMix_eq {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    {w : Fin (K + 1) → ℝ≥0} (hw : ∑ x, w x = 1) :
    (chiSqDiv (nonNullMix w q) (q 0)).toReal =
      ∑ x : Fin (K + 1), ∑ y : Fin (K + 1), (w x : ℝ) * (w y : ℝ) *
        ∫ z, (((q x).rnDeriv (q 0) z).toReal - 1) *
          (((q y).rnDeriv (q 0) z).toReal - 1) ∂(q 0) := by
  have hχ_all : ∀ x : Fin (K + 1), chiSqDiv (q x) (q 0) ≠ ∞ := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · exact hχ x hx
  have hmix_fin := chiSqDiv_nonNullMix_ne_top hχ w
  rw [← integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hmix_fin]
  have hrn := rnDeriv_finset_sum_nnreal w q (q 0)
  have hrn_lt : ∀ x : Fin (K + 1), ∀ᵐ z ∂(q 0), (q x).rnDeriv (q 0) z < ∞ :=
    fun x ↦ Measure.rnDeriv_lt_top _ _
  have hw_r : ∑ x : Fin (K + 1), (w x : ℝ) = 1 := by
    simpa using congrArg NNReal.toReal hw
  have hae_eq :
      (fun z ↦ (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2) =ᵐ[q 0]
        fun z ↦ ∑ x : Fin (K + 1), ∑ y : Fin (K + 1),
          (w x : ℝ) * (w y : ℝ) *
            ((((q x).rnDeriv (q 0) z).toReal - 1) * (((q y).rnDeriv (q 0) z).toReal - 1)) := by
    filter_upwards [hrn, ae_all_iff.mpr hrn_lt] with z hz hlt
    have hsum_real : ((nonNullMix w q).rnDeriv (q 0) z).toReal =
        ∑ x : Fin (K + 1), (w x : ℝ) * ((q x).rnDeriv (q 0) z).toReal := by
      rw [nonNullMix_def, hz, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
      · intro x _
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hlt x).ne
    have hdiff : ((nonNullMix w q).rnDeriv (q 0) z).toReal - 1 =
        ∑ x : Fin (K + 1), (w x : ℝ) * (((q x).rnDeriv (q 0) z).toReal - 1) := by
      rw [hsum_real]
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hw_r]
    rw [hdiff, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have hint_prod : ∀ x y : Fin (K + 1),
      Integrable (fun z ↦
        (((q x).rnDeriv (q 0) z).toReal - 1) * (((q y).rnDeriv (q 0) z).toReal - 1)) (q 0) :=
    fun x y ↦ (memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top (hχ_all x)).integrable_mul
      (memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top (hχ_all y))
  rw [integral_congr_ae hae_eq, integral_finsetSum _ fun x _ ↦
    integrable_finsetSum _ fun y _ ↦ (hint_prod x y).const_mul ((w x : ℝ) * (w y : ℝ))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun y _ ↦ (hint_prod x y).const_mul ((w x : ℝ) * (w y : ℝ))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul]

private def realSimplex (K : ℕ) : Set (Fin (K + 1) → ℝ) :=
  {w | w 0 = 0 ∧ (∀ x, 0 ≤ w x) ∧ ∑ x : Fin (K + 1), w x = 1}

private lemma isCompact_realSimplex (K : ℕ) : IsCompact (realSimplex K) := by
  have hsub : realSimplex K ⊆ Set.univ.pi fun _ : Fin (K + 1) ↦ Set.Icc (0 : ℝ) 1 := by
    intro w hw x _
    refine ⟨hw.2.1 x, ?_⟩
    have hxle := Finset.single_le_sum (fun y _ ↦ hw.2.1 y) (Finset.mem_univ x)
    linarith [hw.2.2]
  have hclosed : IsClosed (realSimplex K) := by
    have h0 : IsClosed {w : Fin (K + 1) → ℝ | w 0 = 0} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have h1 : IsClosed {w : Fin (K + 1) → ℝ | ∀ x, 0 ≤ w x} := by
      have : {w : Fin (K + 1) → ℝ | ∀ x, 0 ≤ w x} =
          ⋂ x : Fin (K + 1), {w | 0 ≤ w x} := by ext w; simp
      rw [this]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed {w : Fin (K + 1) → ℝ | ∑ x : Fin (K + 1), w x = 1} :=
      isClosed_eq (continuous_finset_sum' Finset.univ fun x _ ↦ continuous_apply x)
        continuous_const
    exact h0.inter (h1.inter h2)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Uniform positivity of `chiSqDiv (nonNullMix w q) (q 0)` over the compact simplex of active
weights when `1 ≤ K`, every `q x` has finite `χ²`, and no mixture equals `q 0`. -/
theorem exists_pos_inf_chiSqDiv_of_no_null_mixture {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      c₀ ≤ (chiSqDiv (nonNullMix w q) (q 0)).toReal := by
  let a : Fin (K + 1) → Fin (K + 1) → ℝ := fun x y ↦
    ∫ z, (((q x).rnDeriv (q 0) z).toReal - 1) * (((q y).rnDeriv (q 0) z).toReal - 1) ∂(q 0)
  let Φ : (Fin (K + 1) → ℝ) → ℝ := fun w ↦
    ∑ x : Fin (K + 1), ∑ y : Fin (K + 1), w x * w y * a x y
  have hΦ_cont : Continuous Φ := by
    refine continuous_finset_sum' Finset.univ fun x _ ↦
      continuous_finset_sum' Finset.univ fun y _ ↦ ?_
    exact (((continuous_apply x).mul (continuous_apply y)).mul continuous_const)
  let w₁ : Fin (K + 1) → ℝ := fun x ↦ if x = ⟨1, by omega⟩ then 1 else 0
  have hw₁_mem : w₁ ∈ realSimplex K := by
    refine ⟨by simp [w₁, Fin.ext_iff], fun x ↦ by dsimp only [w₁]; split_ifs <;> norm_num, ?_⟩
    simp [w₁]
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (isCompact_realSimplex K).exists_isMinOn ⟨w₁, hw₁_mem⟩ hΦ_cont.continuousOn
  let w₀_nn : Fin (K + 1) → ℝ≥0 := fun x ↦ ⟨w₀ x, hw₀_mem.2.1 x⟩
  have hw₀_valid : IsNonNullWeights w₀_nn := by
    refine ⟨Subtype.ext hw₀_mem.1, NNReal.coe_injective ?_⟩
    rw [NNReal.coe_sum]
    exact hw₀_mem.2.2
  have hΦ_eq : ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      Φ (fun x ↦ (w x : ℝ)) = (chiSqDiv (nonNullMix w q) (q 0)).toReal := fun w hw ↦
    (toReal_chiSqDiv_nonNullMix_eq hχ hw.2).symm
  have hpos : 0 < Φ w₀ := by
    have hnonneg : 0 ≤ Φ w₀ := by
      rw [show Φ w₀ = Φ (fun x ↦ (w₀_nn x : ℝ)) from rfl, hΦ_eq w₀_nn hw₀_valid]
      exact ENNReal.toReal_nonneg
    refine lt_of_le_of_ne hnonneg ?_
    intro hzero
    have hχ_zero : (chiSqDiv (nonNullMix w₀_nn q) (q 0)).toReal = 0 := by
      rw [← hΦ_eq w₀_nn hw₀_valid]; exact hzero.symm
    have hχ_fin := chiSqDiv_nonNullMix_ne_top hχ w₀_nn
    have hχ_eq0 : chiSqDiv (nonNullMix w₀_nn q) (q 0) = 0 := by
      rw [← ENNReal.ofReal_toReal hχ_fin, hχ_zero, ENNReal.ofReal_zero]
    have : IsProbabilityMeasure (nonNullMix w₀_nn q) := hw₀_valid.isProbabilityMeasure q
    have hkl0 : klDiv (nonNullMix w₀_nn q) (q 0) = 0 :=
      le_antisymm (hχ_eq0 ▸ klDiv_le_chiSqDiv _ _) bot_le
    exact hno ⟨w₀_nn, hw₀_valid, klDiv_eq_zero_iff.mp hkl0⟩
  refine ⟨Φ w₀, hpos, fun w hw ↦ ?_⟩
  rw [← hΦ_eq w hw]
  exact hw₀_min ⟨congrArg NNReal.toReal hw.1, fun x ↦ (w x).2,
    by simpa using congrArg NNReal.toReal hw.2⟩

/-- **Bloch (2016) Lemma 1 — Uniform simplex upper bound**:
whenever `∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞`, for every `ε > 0`, taking `δ := ε / (1 + ε)` gives
`(klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)).toReal ≤`
`(1 + ε) * (α^2 / 2) * (chiSqDiv (nonNullMix w q) (q 0)).toReal`
uniformly for all `α ≤ δ` and all active-arm weights `w`. -/
theorem bloch_lemma1_upper_uniform {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ < 1 ∧
      ∀ (α : ℝ≥0), α ≤ δ → ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
        (klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)).toReal ≤
          (1 + ε) * ((α : ℝ) ^ 2 / 2) * (chiSqDiv (nonNullMix w q) (q 0)).toReal := by
  let δr : ℝ := ε / (1 + ε)
  have hδr_pos : 0 < δr := div_pos hε (by linarith)
  have hδr_lt : δr < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let δ : ℝ≥0 := ⟨δr, hδr_pos.le⟩
  refine ⟨δ, hδr_pos, hδr_lt, fun α hα w hw ↦ ?_⟩
  have hα1 : α < 1 := lt_of_le_of_lt hα hδr_lt
  have hmix_fin := chiSqDiv_nonNullMix_ne_top hχ w
  have : IsProbabilityMeasure (nonNullMix w q) := hw.isProbabilityMeasure q
  have hle := toReal_klDiv_mix_le hα1 hmix_fin
  have h1α_pos : 0 < 1 - (α : ℝ) := sub_pos.mpr hα1
  have hinv_le : (1 - (α : ℝ))⁻¹ ≤ 1 + ε := by
    have hα_le : (α : ℝ) ≤ ε / (1 + ε) := hα
    have hsub : 1 / (1 + ε) ≤ 1 - (α : ℝ) := by
      have : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp [show (1 + ε) ≠ 0 by linarith]; ring
      linarith
    calc (1 - (α : ℝ))⁻¹ ≤ (1 / (1 + ε))⁻¹ := inv_anti₀ (by positivity) hsub
      _ = 1 + ε := by simp
  have hfrac : (α : ℝ) ^ 2 / (2 * (1 - (α : ℝ))) ≤ (1 + ε) * ((α : ℝ) ^ 2 / 2) := by
    rw [show (α : ℝ) ^ 2 / (2 * (1 - (α : ℝ))) = (1 - (α : ℝ))⁻¹ * ((α : ℝ) ^ 2 / 2) by
      field_simp [h1α_pos.ne']]
    exact mul_le_mul_of_nonneg_right hinv_le (by positivity)
  exact hle.trans (mul_le_mul_of_nonneg_right hfrac ENNReal.toReal_nonneg)

/-- **Bloch (2016) Lemma 1 — Uniform simplex lower bound (without 3rd moments)**:
assuming `1 ≤ K`, finite `chiSqDiv (q x) (q 0)` for all `x ≠ 0`, and no active-arm mixture
reproduces `q 0`, for every `0 < ε < 1`, there exist `0 < δ < 1` and `c_hi > 0` such that:
1. For all `0 ≤ α ≤ δ` and all valid `w`:
   `(1 - ε) * ((α : ℝ)^2 / 2) * (chiSqDiv (nonNullMix w q) (q 0)).toReal ≤`
   `(klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)).toReal`.
2. For all `δ ≤ α ≤ 1` and all valid `w`:
   `c_hi ≤ (klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)).toReal`. -/
theorem bloch_lemma1_lower_uniform {K : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (hK : 1 ≤ K) {q : Fin (K + 1) → Measure 𝒵} [∀ x, IsProbabilityMeasure (q x)]
    (hχ : ∀ x ≠ 0, chiSqDiv (q x) (q 0) ≠ ∞)
    (hno : ¬ ∃ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w ∧ nonNullMix w q = q 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (δ : ℝ≥0) (c_hi : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < c_hi ∧
      (∀ (α : ℝ≥0), α ≤ δ → ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
        (1 - ε) * ((α : ℝ) ^ 2 / 2) * (chiSqDiv (nonNullMix w q) (q 0)).toReal ≤
          (klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)).toReal) ∧
      (∀ (α : ℝ≥0), δ ≤ α → α ≤ 1 → ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
        c_hi ≤ (klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)).toReal) := by
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ := exists_pos_inf_chiSqDiv_of_no_null_mixture hK hχ hno
  have hχ_all : ∀ x : Fin (K + 1), chiSqDiv (q x) (q 0) ≠ ∞ := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp
    · exact hχ x hx
  let R : 𝒵 → ℝ := fun z ↦ ∑ x : Fin (K + 1), |((q x).rnDeriv (q 0) z).toReal - 1|
  have hR_meas : Measurable R := Finset.measurable_sum _ fun x _ ↦
    continuous_abs.measurable.comp ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sub_const 1)
  have hR_mem : MemLp R 2 (q 0) :=
    memLp_finset_sum' Finset.univ 2 fun x _ ↦
      (memLp_two_rnDeriv_sub_one_of_chiSqDiv_ne_top (hχ_all x)).abs
  have hR2_int : Integrable (fun z ↦ R z ^ 2) (q 0) := hR_mem.integrable_sq
  let tail : ℕ → 𝒵 → ℝ := fun M z ↦ if (M : ℝ) < R z then R z ^ 2 else 0
  have htail_int : ∀ M : ℕ, Integrable (tail M) (q 0) := fun M ↦ by
    have htail_set : MeasurableSet {z : 𝒵 | (M : ℝ) < R z} :=
      measurableSet_lt measurable_const hR_meas
    exact (hR2_int.indicator htail_set).congr (ae_of_all _ fun z ↦ by simp [tail, Set.indicator])
  have htail_le : ∀ M : ℕ, ∀ᵐ z ∂(q 0), ‖tail M z‖ ≤ R z ^ 2 := fun M ↦
    ae_of_all _ fun z ↦ by
      dsimp only [tail]
      split_ifs <;> simp [sq_nonneg]
  have htail_lim : ∀ᵐ z ∂(q 0), Tendsto (fun M : ℕ ↦ tail M z) atTop (𝓝 0) := by
    refine ae_of_all _ fun z ↦ ?_
    obtain ⟨M₀, hM₀⟩ := exists_nat_ge (R z)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩)
    have hnot : ¬ (M : ℝ) < R z := not_lt.mpr (hM₀.trans (Nat.cast_le.mpr hM))
    simp [tail, hnot]
  have htend_int : Tendsto (fun M : ℕ ↦ ∫ z, tail M z ∂(q 0)) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun z ↦ R z ^ 2)
      (fun M ↦ (htail_int M).aestronglyMeasurable) hR2_int htail_le htail_lim
  let ε₁ : ℝ := ε / 2
  have hε₁_pos : 0 < ε₁ := half_pos hε
  obtain ⟨M, hM⟩ := (htend_int.eventually (gt_mem_nhds (mul_pos hε₁_pos hc₀_pos))).exists
  let M_pos : ℝ := max (M : ℝ) 1
  have hM_pos : 0 < M_pos := by positivity
  let δr : ℝ := min (1 / 2) (ε₁ / ((1 - ε₁) * M_pos))
  have h1ε₁ : 0 < 1 - ε₁ := by dsimp only [ε₁]; linarith
  have hδr_pos : 0 < δr := lt_min (by norm_num) (div_pos hε₁_pos (mul_pos h1ε₁ hM_pos))
  have hδr_lt : δr < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let δ : ℝ≥0 := ⟨δr, hδr_pos.le⟩
  have hmain : ∀ (α : ℝ≥0), α ≤ δ → ∀ w : Fin (K + 1) → ℝ≥0, IsNonNullWeights w →
      (1 - ε) * ((α : ℝ) ^ 2 / 2) * (chiSqDiv (nonNullMix w q) (q 0)).toReal ≤
        (klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0)).toReal := by
    intro α hα w hw
    have : IsProbabilityMeasure (nonNullMix w q) := hw.isProbabilityMeasure q
    have hα_lt : α < 1 := lt_of_le_of_lt hα hδr_lt
    have hmix_fin := chiSqDiv_nonNullMix_ne_top hχ w
    have hmix_ac : nonNullMix w q ≪ q 0 := absolutelyContinuous_of_chiSqDiv_ne_top hmix_fin
    let μ : Measure 𝒵 := (1 - α) • q 0 + α • nonNullMix w q
    have hμ_ac : μ ≪ q 0 := (Measure.AbsolutelyContinuous.rfl.smul_left (1 - α)).add_left
      (hmix_ac.smul_left α)
    have hμ_kl_fin : klDiv μ (q 0) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_mix_le hα_lt hmix_fin)
    have hrn_mix := rnDeriv_finset_sum_nnreal w q (q 0)
    have hrn_lt_q : ∀ x : Fin (K + 1), ∀ᵐ z ∂(q 0), (q x).rnDeriv (q 0) z < ∞ :=
      fun x ↦ Measure.rnDeriv_lt_top _ _
    have hrn_μ : μ.rnDeriv (q 0) =ᵐ[q 0]
        fun z ↦ (((1 - α : ℝ≥0) : ℝ≥0∞) + (α : ℝ≥0∞) * (nonNullMix w q).rnDeriv (q 0) z) := by
      filter_upwards [Measure.rnDeriv_add' ((1 - α) • q 0) (α • nonNullMix w q) (q 0),
        Measure.rnDeriv_smul_left' (q 0) (q 0) (1 - α),
        Measure.rnDeriv_smul_left' (nonNullMix w q) (q 0) α, (q 0).rnDeriv_self] with
        z hadd hsm0 hsm1 hself
      rw [Pi.add_apply] at hadd
      rw [hadd, hsm0, hsm1, Pi.smul_apply, Pi.smul_apply, hself]
      simp [ENNReal.smul_def, smul_eq_mul]
    have hαM_le : (α : ℝ) * M_pos ≤ ε₁ / (1 - ε₁) := by
      have hα_le_div : (α : ℝ) ≤ ε₁ / ((1 - ε₁) * M_pos) :=
        le_trans hα (min_le_right _ _)
      calc (α : ℝ) * M_pos ≤ (ε₁ / ((1 - ε₁) * M_pos)) * M_pos :=
            mul_le_mul_of_nonneg_right hα_le_div hM_pos.le
        _ = ε₁ / (1 - ε₁) := by field_simp [h1ε₁.ne', hM_pos.ne']
    have hinv_ge : 1 - ε₁ ≤ 1 / (1 + (α : ℝ) * M_pos) := by
      have hle : (1 + (α : ℝ) * M_pos) ≤ 1 / (1 - ε₁) := by
        have : 1 + ε₁ / (1 - ε₁) = 1 / (1 - ε₁) := by
          field_simp [h1ε₁.ne']; ring
        linarith
      exact (le_one_div (by positivity) h1ε₁).mp hle
    let S : Set 𝒵 := {z | R z ≤ (M : ℝ)}
    have hS : MeasurableSet S := measurableSet_le hR_meas measurable_const
    let f_lb : 𝒵 → ℝ := fun z ↦
      if R z ≤ (M : ℝ) then
        ((α : ℝ) ^ 2 / (2 * (1 + (α : ℝ) * M_pos))) *
          (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2
      else 0
    have hf_lb_int : Integrable f_lb (q 0) :=
      ((integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hmix_fin).const_mul
        ((α : ℝ) ^ 2 / (2 * (1 + (α : ℝ) * M_pos)))).indicator hS
        |>.congr (ae_of_all _ fun z ↦ by simp [f_lb, S, Set.indicator])
    have hkl_int : Integrable (fun z ↦ klFun ((μ.rnDeriv (q 0) z).toReal)) (q 0) := by
      obtain ⟨-, hllr⟩ := klDiv_ne_top_iff.mp hμ_kl_fin
      exact (integrable_klFun_rnDeriv_iff hμ_ac).mpr hllr
    have h_ae_lb : ∀ᵐ z ∂(q 0), f_lb z ≤ klFun ((μ.rnDeriv (q 0) z).toReal) := by
      filter_upwards [hrn_μ, hrn_mix, ae_all_iff.mpr hrn_lt_q,
        Measure.rnDeriv_lt_top (nonNullMix w q) (q 0)] with z hzμ hzmix hltq hltm
      have htoReal_μ : (μ.rnDeriv (q 0) z).toReal =
          1 + (α : ℝ) * (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) := by
        rw [hzμ, ENNReal.toReal_add ENNReal.coe_ne_top
          (ENNReal.mul_ne_top ENNReal.coe_ne_top hltm.ne),
          ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.coe_toReal,
          NNReal.coe_sub hα_lt.le, NNReal.coe_one]
        ring
      rw [htoReal_μ]
      by_cases hzS : R z ≤ (M : ℝ)
      · dsimp only [f_lb]
        simp only [hzS, ↓reduceIte]
        have hmix_toReal : ((nonNullMix w q).rnDeriv (q 0) z).toReal =
            ∑ x : Fin (K + 1), (w x : ℝ) * ((q x).rnDeriv (q 0) z).toReal := by
          rw [nonNullMix_def, hzmix, ENNReal.toReal_sum]
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
          · intro x _
            exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hltq x).ne
        have hw_r : ∑ x : Fin (K + 1), (w x : ℝ) = 1 := by
          simpa using congrArg NNReal.toReal hw.2
        have hdiff_le : |((nonNullMix w q).rnDeriv (q 0) z).toReal - 1| ≤ R z := by
          have hdiff : ((nonNullMix w q).rnDeriv (q 0) z).toReal - 1 =
              ∑ x : Fin (K + 1), (w x : ℝ) * (((q x).rnDeriv (q 0) z).toReal - 1) := by
            rw [hmix_toReal]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hw_r]
          rw [hdiff]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (w x).coe_nonneg]
          have hwx : (w x : ℝ) ≤ 1 := by
            have := Finset.single_le_sum (fun y _ ↦ (w y).coe_nonneg) (Finset.mem_univ x)
            linarith
          exact mul_le_of_le_one_left (abs_nonneg _) hwx
        have hu_neg1 : -1 ≤ (α : ℝ) * (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) := by
          have : -(α : ℝ) ≤ (α : ℝ) * (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) := by
            nlinarith [α.coe_nonneg,
              ENNReal.toReal_nonneg (a := (nonNullMix w q).rnDeriv (q 0) z)]
          linarith [NNReal.coe_le_coe.mpr hα_lt.le, NNReal.coe_one]
        have hu_le : (α : ℝ) * (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ≤
            (α : ℝ) * M_pos := by
          have := (le_abs_self _).trans hdiff_le
          have hRM : R z ≤ M_pos := hzS.trans (le_max_left _ _)
          exact mul_le_mul_of_nonneg_left (this.trans hRM) α.coe_nonneg
        have hfun := klFun_one_add_ge_sq_div_of_le (mul_nonneg α.coe_nonneg hM_pos.le)
          hu_neg1 hu_le
        refine le_trans ?_ hfun
        rw [mul_pow]
        ring_nf; rfl
      · dsimp only [f_lb]
        simp only [hzS, ↓reduceIte]
        refine klFun_nonneg ?_
        have : 0 ≤ (1 - (α : ℝ)) + (α : ℝ) * ((nonNullMix w q).rnDeriv (q 0) z).toReal :=
          add_nonneg (sub_nonneg.mpr hα_lt.le) (mul_nonneg α.coe_nonneg ENNReal.toReal_nonneg)
        linarith
    have hkl_real : (klDiv μ (q 0)).toReal =
        ∫ z, klFun ((μ.rnDeriv (q 0) z).toReal) ∂(q 0) := by
      rw [klDiv_eq_lintegral_klFun_of_ac hμ_ac,
        ← ofReal_integral_eq_lintegral_ofReal hkl_int
          (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
    have hsplit : (chiSqDiv (nonNullMix w q) (q 0)).toReal -
        ∫ z, tail M z ∂(q 0) ≤
        ∫ z, (if R z ≤ (M : ℝ) then (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2 else 0)
          ∂(q 0) := by
      have hsq_int := integrable_sq_rnDeriv_sub_one_of_chiSqDiv_ne_top hmix_fin
      have h1 : (chiSqDiv (nonNullMix w q) (q 0)).toReal =
          ∫ z, (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2 ∂(q 0) :=
        (integral_sq_rnDeriv_sub_one_eq_toReal_chiSqDiv hmix_fin).symm
      rw [h1, ← integral_sub hsq_int (htail_int M)]
      refine integral_mono_ae (hsq_int.sub (htail_int M))
        (hsq_int.indicator hS |>.congr (ae_of_all _ fun z ↦ by simp [S, Set.indicator])) ?_
      filter_upwards [hrn_mix, ae_all_iff.mpr hrn_lt_q,
        Measure.rnDeriv_lt_top (nonNullMix w q) (q 0)] with z hzmix hltq hltm
      have hmix_toReal : ((nonNullMix w q).rnDeriv (q 0) z).toReal =
          ∑ x : Fin (K + 1), (w x : ℝ) * ((q x).rnDeriv (q 0) z).toReal := by
        rw [nonNullMix_def, hzmix, ENNReal.toReal_sum]
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
        · intro x _; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hltq x).ne
      have hw_r : ∑ x : Fin (K + 1), (w x : ℝ) = 1 := by
        simpa using congrArg NNReal.toReal hw.2
      have hdiff_le : |((nonNullMix w q).rnDeriv (q 0) z).toReal - 1| ≤ R z := by
        have hdiff : ((nonNullMix w q).rnDeriv (q 0) z).toReal - 1 =
            ∑ x : Fin (K + 1), (w x : ℝ) * (((q x).rnDeriv (q 0) z).toReal - 1) := by
          rw [hmix_toReal]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, hw_r]
        rw [hdiff]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (w x).coe_nonneg]
        have hwx : (w x : ℝ) ≤ 1 := by
          have := Finset.single_le_sum (fun y _ ↦ (w y).coe_nonneg) (Finset.mem_univ x)
          linarith
        exact mul_le_of_le_one_left (abs_nonneg _) hwx
      have hsq_le : (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2 ≤ R z ^ 2 := by
        rw [← sq_abs (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1)]
        exact sq_le_sq' (by linarith [abs_nonneg (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1),
          (Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) ↦
            abs_nonneg (((q x).rnDeriv (q 0) z).toReal - 1))]) hdiff_le
      by_cases hRM : R z ≤ (M : ℝ)
      · have hnot : ¬ (M : ℝ) < R z := not_lt.mpr hRM
        simp [tail, hRM, hnot]
      · have hgt : (M : ℝ) < R z := lt_of_not_ge hRM
        simp only [tail, hgt, hRM, ↓reduceIte]
        linarith
    have htail_bd : ∫ z, tail M z ∂(q 0) ≤ ε₁ * (chiSqDiv (nonNullMix w q) (q 0)).toReal :=
      hM.le.trans (mul_le_mul_of_nonneg_left (hc₀_le w hw) hε₁_pos.le)
    have hint_f : ∫ z, f_lb z ∂(q 0) = ((α : ℝ) ^ 2 / (2 * (1 + (α : ℝ) * M_pos))) *
        ∫ z, (if R z ≤ (M : ℝ) then (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2 else 0)
          ∂(q 0) := by
      have hf_eq : f_lb = fun z ↦ ((α : ℝ) ^ 2 / (2 * (1 + (α : ℝ) * M_pos))) *
          (if R z ≤ (M : ℝ) then (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2 else 0) := by
        ext z; dsimp [f_lb]; split_ifs <;> ring
      rw [hf_eq, integral_const_mul]
    have hstep1 : ∫ z, f_lb z ∂(q 0) ≤ (klDiv μ (q 0)).toReal := by
      rw [hkl_real]; exact integral_mono_ae hf_lb_int hkl_int h_ae_lb
    have hstep2 : (1 - ε₁) * (chiSqDiv (nonNullMix w q) (q 0)).toReal ≤
        ∫ z, (if R z ≤ (M : ℝ) then (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2 else 0)
          ∂(q 0) := by linarith
    have hprod_lb : (1 - ε) ≤ (1 - ε₁) * (1 - ε₁) := by
      dsimp only [ε₁]; nlinarith [sq_nonneg ε]
    have hcoeff : (1 - ε₁) * ((α : ℝ) ^ 2 / 2) ≤ (α : ℝ) ^ 2 / (2 * (1 + (α : ℝ) * M_pos)) := by
      rw [show (α : ℝ) ^ 2 / (2 * (1 + (α : ℝ) * M_pos)) =
          (1 / (1 + (α : ℝ) * M_pos)) * ((α : ℝ) ^ 2 / 2) by field_simp]
      exact mul_le_mul_of_nonneg_right hinv_ge (by positivity)
    calc (1 - ε) * ((α : ℝ) ^ 2 / 2) * (chiSqDiv (nonNullMix w q) (q 0)).toReal
        ≤ (1 - ε₁) * ((α : ℝ) ^ 2 / 2) *
            ((1 - ε₁) * (chiSqDiv (nonNullMix w q) (q 0)).toReal) := by
          have : (1 - ε₁) * ((α : ℝ) ^ 2 / 2) *
                ((1 - ε₁) * (chiSqDiv (nonNullMix w q) (q 0)).toReal) =
              ((1 - ε₁) * (1 - ε₁)) * ((α : ℝ) ^ 2 / 2) *
                (chiSqDiv (nonNullMix w q) (q 0)).toReal := by
            ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_lb (by positivity))
            ENNReal.toReal_nonneg
      _ ≤ ((α : ℝ) ^ 2 / (2 * (1 + (α : ℝ) * M_pos))) *
            ∫ z, (if R z ≤ (M : ℝ) then (((nonNullMix w q).rnDeriv (q 0) z).toReal - 1) ^ 2
              else 0) ∂(q 0) :=
          mul_le_mul hcoeff hstep2 (by positivity) (by positivity)
      _ = ∫ z, f_lb z ∂(q 0) := hint_f.symm
      _ ≤ (klDiv μ (q 0)).toReal := hstep1
  let c_hi : ℝ := (1 - ε) * ((δ : ℝ) ^ 2 / 2) * c₀
  have hδ_pos : 0 < (δ : ℝ) := hδr_pos
  have hc_hi_pos : 0 < c_hi := by
    have : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  refine ⟨δ, c_hi, hδr_pos, hδr_lt, hc_hi_pos, hmain, fun α hδα hα1 w hw ↦ ?_⟩
  have : IsProbabilityMeasure (nonNullMix w q) := hw.isProbabilityMeasure q
  have hmix_fin := chiSqDiv_nonNullMix_ne_top hχ w
  have hkl_fin : klDiv ((1 - α) • q 0 + α • nonNullMix w q) (q 0) ≠ ∞ := by
    have h1α_sum : (1 - α) + α = 1 := tsub_add_cancel_of_le hα1
    have hconv := klDiv_smul_add_smul_le_add (μ₁ := q 0) (μ₂ := nonNullMix w q)
      (ν₁ := q 0) (ν₂ := q 0) h1α_sum
    rw [← add_smul, h1α_sum, one_smul, klDiv_self, mul_zero, zero_add] at hconv
    have hkl_mix : klDiv (nonNullMix w q) (q 0) ≠ ∞ :=
      ne_top_of_le_ne_top hmix_fin (klDiv_le_chiSqDiv _ _)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hkl_mix) hconv
  have hmono := ENNReal.toReal_mono hkl_fin (klDiv_mix_mono (q₀ := q 0) (q₁ := nonNullMix w q)
    hδα hα1)
  exact le_trans
    ((mul_le_mul_of_nonneg_left (hc₀_le w hw) (by positivity)).trans (hmain δ le_rfl w hw))
    hmono

end BlochMixtureDiv

end Papers.arxiv_2311_12176
