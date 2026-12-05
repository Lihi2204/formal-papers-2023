module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Satomi, "Inequality on the optimal
   constant of Young's convolution inequality for locally compact groups and their closed
   subgroups", arXiv:2302.01084, https://arxiv.org/abs/2302.01084, DOI:
   https://doi.org/10.1007/s10231-023-01382-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Papers.arxiv_2302_01084.Defs

import PaperLib.MeasureTheory.Integral.SharpYoung.Tensor
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
import TauCeti.MeasureTheory.Group.OpenSubgroup.Basic
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Optimal Constant on the Boundary and Open Subgroups

This module formalizes Section 3 (Lemmas 3.1 and 3.2) and the open/compact subgroup identities
from Takashi Satomi, *Inequality on the optimal constant of Young's convolution inequality for
locally compact groups and their closed subgroups*:

1. Inversion transform of modular-twisted convolution (`twistedConv_transform_eq`) and symmetry
   $Y(p_1, p_2; G) = Y(p_2, p_1; G)$ (`youngConst_comm`).
2. Sharpness $Y(p_1, p_2; G) = 1$ on the boundary $\{p_1 = 1\} \cup \{p_2 = 1\} \cup
   \{p_1^{-1} + p_2^{-1} = 1\}$ (`youngConst_eq_one_of_boundary`).
3. Monotonicity $Y(p_1, p_2; U) \le Y(p_1, p_2; G)$ for open subgroups $U \le G$
   (`youngConst_openSubgroup_le`) and $Y(p_1, p_2; G) = 1$ whenever $G$ is compact or admits an
   open compact subgroup (`youngConst_eq_one_of_compactSpace`,
   `youngConst_eq_one_of_open_compact_subgroup`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2302_01084

open Filter MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

/-! ### Inversion Transform and Symmetry of `youngConst` -/

/-- Inversion-reflection identity for modular-twisted convolution. -/
theorem twistedConv_transform_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    (φ₁ φ₂ : G → ℂ) (g' : G) :
    twistedConv p₁ μ φ₁ φ₂ g' =
      groupConv μ (fun g ↦ φ₂ g⁻¹ / ((modularFun G g ^ p₂⁻¹.toReal : ℝ) : ℂ))
        (fun g ↦ φ₁ g⁻¹ / ((modularFun G g ^ (youngTargetExp p₁ p₂)⁻¹.toReal : ℝ) : ℂ)) g'⁻¹ *
        ((modularFun G g' ^ (-(youngTargetExp p₁ p₂)⁻¹.toReal) : ℝ) : ℂ) := by
  rw [twistedConv_apply, groupConv_apply, ← integral_mul_left_eq_self _ g', ← integral_mul_const]
  congr with g; simp only [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  set r : ℝ := (youngTargetExp p₁ p₂)⁻¹.toReal
  have hd : 0 < modularFun G g := modularFun_pos g
  have hd' : 0 < modularFun G g' := modularFun_pos g'
  have hmod : modularFun G g⁻¹ ^ (holderConj p₁)⁻¹.toReal =
      (modularFun G g ^ p₂⁻¹.toReal)⁻¹ *
        (modularFun G (g⁻¹ * g'⁻¹) ^ r)⁻¹ * modularFun G g' ^ (-r) := by
    have hmul : modularFun G (g⁻¹ * g'⁻¹) ^ r =
        (modularFun G g ^ r)⁻¹ * (modularFun G g' ^ r)⁻¹ := by
      rw [modularFun_mul, modularFun_inv, modularFun_inv,
        Real.mul_rpow (inv_nonneg.mpr hd.le) (inv_nonneg.mpr hd'.le),
        Real.inv_rpow hd.le, Real.inv_rpow hd'.le]
    rw [hmul, mul_inv, inv_inv, inv_inv, mul_assoc (_ ^ p₂⁻¹.toReal)⁻¹,
      mul_assoc (modularFun G g ^ r), ← Real.rpow_add hd', add_neg_cancel, Real.rpow_zero,
      mul_one, ← Real.rpow_neg hd.le, ← Real.rpow_add hd, modularFun_inv, Real.inv_rpow hd.le,
      ← Real.rpow_neg hd.le]
    congr 1; have hrel := inv_youngTargetExp_toReal_add_inv_holderConj_toReal_left h
    dsimp only [r]; linarith
  have hmodC := congrArg (Complex.ofReal : ℝ → ℂ) hmod; push_cast at hmodC
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc φ₁ (g' * g) * (φ₂ g⁻¹ * ↑(modularFun G g⁻¹ ^ (holderConj p₁)⁻¹.toReal))
      = φ₁ (g' * g) * φ₂ g⁻¹ * ↑(modularFun G g⁻¹ ^ (holderConj p₁)⁻¹.toReal) := by ring
    _ = φ₁ (g' * g) * φ₂ g⁻¹ * ((↑(modularFun G g ^ p₂⁻¹.toReal))⁻¹ *
          (↑(modularFun G (g⁻¹ * g'⁻¹) ^ r))⁻¹ * ↑(modularFun G g' ^ (-r))) := by rw [hmodC]
    _ = _ := by ring

/-- Reformulation of `twistedConv_transform_eq` in terms of `twistedConv p₂ μ`. -/
theorem twistedConv_transform_eq_twistedConv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂)
    (φ₁ φ₂ : G → ℂ) (g' : G) :
    twistedConv p₁ μ φ₁ φ₂ g' =
      twistedConv p₂ μ (fun g ↦ φ₂ g⁻¹ / ((modularFun G g ^ p₂⁻¹.toReal : ℝ) : ℂ))
        (fun g ↦ φ₁ g⁻¹ / ((modularFun G g ^ p₁⁻¹.toReal : ℝ) : ℂ)) g'⁻¹ *
        ((modularFun G g' ^ (-(youngTargetExp p₁ p₂)⁻¹.toReal) : ℝ) : ℂ) := by
  rw [twistedConv_transform_eq μ h, twistedConv_def]; congr 1
  rw [groupConv_apply, groupConv_apply]; congr with g; congr 1
  set u := g⁻¹ * g'⁻¹; have hu : 0 < modularFun G u := modularFun_pos u
  have hexp : modularFun G u ^ (youngTargetExp p₁ p₂)⁻¹.toReal *
      modularFun G u ^ (holderConj p₂)⁻¹.toReal = modularFun G u ^ p₁⁻¹.toReal := by
    rw [← Real.rpow_add hu, inv_youngTargetExp_toReal_add_inv_holderConj_toReal_right h]
  have hne : ((modularFun G u ^ (holderConj p₂)⁻¹.toReal : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu _).ne'
  rw [← hexp, Complex.ofReal_mul, ← div_div, div_mul_cancel₀ _ hne]

section BoundaryAndSubgroups
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma enorm_ofReal_nonneg' {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma eLpNorm_inv_div_modularFun (μ : Measure G) [μ.IsHaarMeasure]
    {q : ℝ≥0∞} (hq : 1 ≤ q) {φ : G → ℂ} (hφ : Measurable φ) :
    eLpNorm (fun g ↦ φ g⁻¹ / ((modularFun G g ^ q⁻¹.toReal : ℝ) : ℂ)) q μ = eLpNorm φ q μ := by
  have hm : Measurable (fun g ↦ φ g⁻¹ / ((modularFun G g ^ q⁻¹.toReal : ℝ) : ℂ)) :=
    (hφ.comp measurable_inv).div
      (Complex.measurable_ofReal.comp (measurable_modularFun.pow_const _))
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hsimp : (fun g ↦ φ g⁻¹ / ((modularFun G g ^ (∞ : ℝ≥0∞)⁻¹.toReal : ℝ) : ℂ)) =
        φ ∘ Inv.inv := by ext g; simp
    rw [hsimp]
    have hle : ∀ {ψ : G → ℂ}, Measurable ψ → eLpNorm (ψ ∘ Inv.inv) ∞ μ ≤ eLpNorm ψ ∞ μ :=
      fun {ψ} hψ ↦ by
        rw [eLpNorm_exponent_top (hψ.comp measurable_inv).aestronglyMeasurable,
          eLpNorm_exponent_top hψ.aestronglyMeasurable]
        exact eLpNormEssSup_le_of_ae_eNorm_bound
          ((Measure.quasiMeasurePreserving_inv_of_regular μ).ae (eNorm_ae_le_eLpNormEssSup ψ μ))
    have hge := hle (hφ.comp measurable_inv)
    have hinv : (φ ∘ Inv.inv) ∘ Inv.inv = φ := by ext g; simp
    rw [hinv] at hge; exact le_antisymm (hle hφ) hge
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hφ.aestronglyMeasurable]; congr 1
  have hrw : (fun g ↦ ‖φ g⁻¹ / ((modularFun G g ^ q⁻¹.toReal : ℝ) : ℂ)‖ₑ ^ q.toReal) =
      fun g ↦ ‖φ g⁻¹‖ₑ ^ q.toReal * ENNReal.ofReal (modularFun G g)⁻¹ := by
    ext g; have hd : 0 < modularFun G g := modularFun_pos g
    rw [div_eq_mul_inv, eNorm_mul, ← Complex.ofReal_inv,
      enorm_ofReal_nonneg' (inv_nonneg.mpr (Real.rpow_nonneg hd.le _)),
      ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← Real.inv_rpow hd.le,
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hd) _),
      ← Real.rpow_mul (inv_nonneg.mpr hd.le), ENNReal.toReal_inv, inv_mul_cancel₀ hr_pos.ne',
      Real.rpow_one]
  rw [hrw, ← lintegral_inv_eq_lintegral_div_modularFun (fun u ↦ ‖φ u⁻¹‖ₑ ^ q.toReal)]
  simp only [inv_inv]

/-- Symmetry of the optimal Young constant: $Y(p_1, p_2; G) = Y(p_2, p_1; G)$. -/
theorem youngConst_comm {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G = youngConst p₂ p₁ G := by
  let μ : Measure G := Measure.haar
  have hsub : ∀ {q₁ q₂ : ℝ≥0∞}, IsValidYoungExponents q₁ q₂ →
      youngRatioSet q₁ q₂ μ ⊆ youngRatioSet q₂ q₁ μ := fun {q₁ q₂} hq r hr ↦ by
    rcases mem_youngRatioSet_iff.mp hr with ⟨φ₁, φ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩
    let ψ₁ : G → ℂ := fun g ↦ φ₂ g⁻¹ / ((modularFun G g ^ q₂⁻¹.toReal : ℝ) : ℂ)
    let ψ₂ : G → ℂ := fun g ↦ φ₁ g⁻¹ / ((modularFun G g ^ q₁⁻¹.toReal : ℝ) : ℂ)
    have hψ₁_m : Measurable ψ₁ := (hm₂.comp measurable_inv).div
      (Complex.measurable_ofReal.comp (measurable_modularFun.pow_const _))
    have hψ₂_m : Measurable ψ₂ := (hm₁.comp measurable_inv).div
      (Complex.measurable_ofReal.comp (measurable_modularFun.pow_const _))
    set q := youngTargetExp q₁ q₂
    have hconv_eq : twistedConv q₁ μ φ₁ φ₂ =
        fun g' ↦ twistedConv q₂ μ ψ₁ ψ₂ g'⁻¹ / ((modularFun G g' ^ q⁻¹.toReal : ℝ) : ℂ) := by
      ext g'; rw [twistedConv_transform_eq_twistedConv μ hq φ₁ φ₂ g',
        Real.rpow_neg (modularFun_nonneg g'), Complex.ofReal_inv, div_eq_mul_inv]
    refine mem_youngRatioSet_iff.mpr ⟨ψ₁, ψ₂, hψ₁_m, hψ₂_m,
      (eLpNorm_inv_div_modularFun μ hq.one_le_right hm₂).trans hn₂,
      (eLpNorm_inv_div_modularFun μ hq.one_le_left hm₁).trans hn₁, ?_⟩
    rw [hconv_eq, eLpNorm_inv_div_modularFun μ (one_le_youngTargetExp hq)
      (measurable_twistedConv q₂ hψ₁_m hψ₂_m), youngTargetExp_comm q₁ q₂]
  rw [youngConst_def, youngConst_def]
  exact congrArg sSup (Subset.antisymm (hsub h) (hsub h.symm))

/-! ### Sharpness on the Boundary -/

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma continuous_groupConv_of_hasCompactSupport_left (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] {φ₁ φ₂ : G → ℂ} (hc₁ : Continuous φ₁)
    (hk₁ : HasCompactSupport φ₁) (hc₂ : Continuous φ₂) : Continuous (groupConv μ φ₁ φ₂) := by
  rw [groupConv_def]
  exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun x y ↦ φ₁ y * φ₂ (y⁻¹ * x)) hk₁
    ((hc₁.comp continuous_snd).mul
      (hc₂.comp (continuous_snd.inv.mul continuous_fst))).continuousOn
    fun _ y _ hy ↦ by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma one_le_eLpNorm_top_of_continuous {μ : Measure G} [μ.IsOpenPosMeasure]
    {F : G → ℂ} (hF : Continuous F) (hlt_top : eLpNorm F ∞ μ ≠ ∞) {x₀ : G} (hx₀ : 1 ≤ ‖F x₀‖) :
    1 ≤ (eLpNorm F ∞ μ).toReal := by
  have h1_le : (1 : ℝ≥0∞) ≤ eLpNorm F ∞ μ := by
    rw [eLpNorm_exponent_top hF.aestronglyMeasurable] at hlt_top ⊢
    by_contra! hlt
    set c : ℝ := (eLpNormEssSup F μ).toReal
    have hc_lt : c < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hlt_top ENNReal.one_ne_top).mpr hlt
    have hU_pos : 0 < μ {x : G | c < ‖F x‖} :=
      (isOpen_lt continuous_const hF.norm).measure_pos μ ⟨x₀, hc_lt.trans_le hx₀⟩
    refine hU_pos.ne' (measure_mono_null (fun x (hx : c < ‖F x‖) ↦ ?_)
      (eNorm_ae_le_eLpNormEssSup F μ))
    change ¬ ‖F x‖ₑ ≤ eLpNormEssSup F μ; intro hle
    have h1 := ENNReal.toReal_mono hlt_top hle
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
    exact hx.not_ge h1
  simpa using ENNReal.toReal_mono hlt_top h1_le

omit [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private lemma eLpNorm_rpow_inv_peak (μ : Measure G) {φ : G → ℝ} (hφ_c : Continuous φ)
    (hφ_nn : ∀ g, 0 ≤ φ g) (hφ_lint : ∫⁻ g, ENNReal.ofReal (φ g) ∂μ = 1)
    {q : ℝ≥0∞} (hq_one : 1 ≤ q) (hq_top : q ≠ ∞) :
    eLpNorm (fun g ↦ ((φ g ^ q.toReal⁻¹ : ℝ) : ℂ)) q μ = 1 := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq_one).ne'
  have hr_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hm : Measurable (fun g ↦ ((φ g ^ q.toReal⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (hφ_c.rpow_const fun _ ↦ Or.inr (by positivity))).measurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hm.aestronglyMeasurable]
  have hrw : (fun g ↦ ‖((φ g ^ q.toReal⁻¹ : ℝ) : ℂ)‖ₑ ^ q.toReal) =
      fun g ↦ ENNReal.ofReal (φ g) := by
    ext g; rw [enorm_ofReal_nonneg' (Real.rpow_nonneg (hφ_nn g) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hφ_nn g) _) hr_pos.le,
      ← Real.rpow_mul (hφ_nn g), inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
  rw [hrw, hφ_lint, ENNReal.one_rpow]

/-- Boundary case $1 / p_1 + 1 / p_2 = 1$: $Y(p_1, p_2; G) = 1$. -/
theorem youngConst_of_inv_add_inv_eq_one [T2Space G] {p₁ p₂ : ℝ≥0∞}
    (h : IsValidYoungExponents p₁ p₂) (hsum : p₁⁻¹ + p₂⁻¹ = 1) :
    youngConst p₁ p₂ G = 1 := by
  let μ : Measure G := Measure.haar
  have hp_top : youngTargetExp p₁ p₂ = ∞ := (youngTargetExp_eq_top_iff h).mpr hsum
  obtain ⟨φ, hφ_nn, _, hφ_int⟩ :=
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ (x₀ := (1 : G)) Filter.univ_mem
  have hφ_nn' : ∀ g, 0 ≤ (φ : G → ℝ) g := hφ_nn
  have hφ_c : Continuous (φ : G → ℝ) := φ.continuous
  have hφ_lint : ∫⁻ g, ENNReal.ofReal (φ g) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hφ_c.integrable_of_hasCompactSupport φ.hasCompactSupport)
      (Filter.Eventually.of_forall hφ_nn'), hφ_int, ENNReal.ofReal_one]
  have htop_case : youngConst ∞ 1 G = 1 := by
    have h' : IsValidYoungExponents ∞ 1 :=
      (isValidYoungExponents_iff ∞ 1).mpr ⟨le_top, le_rfl, by simp⟩
    refine le_antisymm (youngConst_le_one h') ?_
    let φ₁ : G → ℂ := fun _ ↦ 1
    let ψ₂ : G → ℂ := fun g ↦ (φ g : ℂ)
    let φ₂ : G → ℂ := fun g ↦ ψ₂ g⁻¹ / ((modularFun G g ^ (1 : ℝ≥0∞)⁻¹.toReal : ℝ) : ℂ)
    have hψ₂_m : Measurable ψ₂ := (Complex.continuous_ofReal.comp hφ_c).measurable
    have hm₂ : Measurable φ₂ := (hψ₂_m.comp measurable_inv).div
      (Complex.measurable_ofReal.comp (measurable_modularFun.pow_const _))
    have hμ_ne : μ ≠ 0 := fun h0 ↦
      (isOpen_univ.measure_pos μ ⟨1, trivial⟩).ne' (by simp [h0])
    have hn₁ : eLpNorm φ₁ ∞ μ = 1 := by simp [φ₁, eLpNorm_const _ ENNReal.top_ne_zero hμ_ne]
    have hψ₂_eq : ψ₂ = fun g ↦ ((φ g ^ (1 : ℝ≥0∞).toReal⁻¹ : ℝ) : ℂ) := by ext g; simp [ψ₂]
    have hn₂ : eLpNorm φ₂ 1 μ = 1 := by
      rw [eLpNorm_inv_div_modularFun μ le_rfl hψ₂_m, hψ₂_eq]
      exact eLpNorm_rpow_inv_peak μ hφ_c hφ_nn' hφ_lint le_rfl ENNReal.one_ne_top
    have hconv : twistedConv ∞ μ φ₁ φ₂ = φ₁ := by
      ext g'; rw [twistedConv_apply]
      have hfun : (fun g ↦ φ₁ g * (φ₂ (g⁻¹ * g') *
          ((modularFun G (g⁻¹ * g') ^ (holderConj ∞)⁻¹.toReal : ℝ) : ℂ))) =
          fun g ↦ ((φ (g'⁻¹ * g) : ℝ) : ℂ) := by
        ext g; dsimp only [φ₁, φ₂, ψ₂]
        have hne : ((modularFun G (g⁻¹ * g') : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (modularFun_ne_zero _)
        simp [holderConj_top, div_mul_cancel₀ _ hne, mul_inv_rev]
      have hint_cast : ∫ g, ((φ (g'⁻¹ * g) : ℝ) : ℂ) ∂μ =
          ((∫ g, φ (g'⁻¹ * g) ∂μ : ℝ) : ℂ) :=
        Complex.ofRealLI.integral_comp_comm (fun g ↦ φ (g'⁻¹ * g))
      rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hfun)), hint_cast,
        integral_mul_left_eq_self (fun g ↦ (φ : G → ℝ) g) g'⁻¹, hφ_int, Complex.ofReal_one]
    rw [youngConst_def]
    exact le_csSup (bddAbove_youngRatioSet μ h') (mem_youngRatioSet_iff.mpr
      ⟨φ₁, φ₂, measurable_const, hm₂, hn₁, hn₂, by
        rw [hconv, (youngTargetExp_eq_top_iff h').mpr (by simp), hn₁, ENNReal.toReal_one]⟩)
  by_cases hp₁_top : p₁ = ∞
  · have hp₂_one : p₂ = 1 := ENNReal.inv_eq_one.mp (by simpa [hp₁_top] using hsum)
    rwa [hp₁_top, hp₂_one]
  by_cases hp₂_top : p₂ = ∞
  · have hp₁_one : p₁ = 1 := ENNReal.inv_eq_one.mp (by simpa [hp₂_top] using hsum)
    rw [youngConst_comm h, hp₂_top, hp₁_one]; exact htop_case
  refine le_antisymm (youngConst_le_one h) ?_
  set r₁ := p₁.toReal; set r₂ := p₂.toReal
  have hr₁_pos : 0 < r₁ := ENNReal.toReal_pos h.ne_zero_left hp₁_top
  have hr₂_pos : 0 < r₂ := ENNReal.toReal_pos h.ne_zero_right hp₂_top
  have hconj : r₁⁻¹ + r₂⁻¹ = 1 := by
    have heq := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr h.ne_zero_left)
      (ENNReal.inv_ne_top.mpr h.ne_zero_right), ENNReal.toReal_one,
      ENNReal.toReal_inv, ENNReal.toReal_inv] at heq
  let φ₁ : G → ℂ := fun g ↦ ((φ g ^ r₁⁻¹ : ℝ) : ℂ)
  let ψ₂ : G → ℂ := fun g ↦ ((φ g ^ r₂⁻¹ : ℝ) : ℂ)
  let φ₂ : G → ℂ := fun g ↦ ψ₂ g⁻¹ / ((modularFun G g ^ p₂⁻¹.toReal : ℝ) : ℂ)
  have hc₁ : Continuous φ₁ :=
    Complex.continuous_ofReal.comp (hφ_c.rpow_const fun _ ↦ Or.inr (by positivity))
  have hk₁ : HasCompactSupport φ₁ := φ.hasCompactSupport.comp_left
    (g := fun x : ℝ ↦ ((x ^ r₁⁻¹ : ℝ) : ℂ))
    (by rw [Real.zero_rpow (inv_ne_zero hr₁_pos.ne'), Complex.ofReal_zero])
  have hψ₂_c : Continuous ψ₂ :=
    Complex.continuous_ofReal.comp (hφ_c.rpow_const fun _ ↦ Or.inr (by positivity))
  have hm₁ : Measurable φ₁ := hc₁.measurable
  have hm₂ : Measurable φ₂ := (hψ₂_c.measurable.comp measurable_inv).div
    (Complex.measurable_ofReal.comp (measurable_modularFun.pow_const _))
  have hn₁ : eLpNorm φ₁ p₁ μ = 1 :=
    eLpNorm_rpow_inv_peak μ hφ_c hφ_nn' hφ_lint h.one_le_left hp₁_top
  have hn₂ : eLpNorm φ₂ p₂ μ = 1 :=
    (eLpNorm_inv_div_modularFun μ h.one_le_right hψ₂_c.measurable).trans
      (eLpNorm_rpow_inv_peak μ hφ_c hφ_nn' hφ_lint h.one_le_right hp₂_top)
  have hα : (holderConj p₁)⁻¹.toReal = p₂⁻¹.toReal := by
    rw [inv_holderConj_toReal h.one_le_left, ENNReal.toReal_inv, ENNReal.toReal_inv]; linarith
  have hconv_eq : twistedConv p₁ μ φ₁ φ₂ = groupConv μ φ₁ (fun u ↦ ψ₂ u⁻¹) := by
    rw [twistedConv_def]; congr with u; rw [hα]
    have hne : ((modularFun G u ^ p₂⁻¹.toReal : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (modularFun_pos u) _).ne'
    exact div_mul_cancel₀ _ hne
  have hF_cont : Continuous (twistedConv p₁ μ φ₁ φ₂) := hconv_eq ▸
    continuous_groupConv_of_hasCompactSupport_left μ hc₁ hk₁ (hψ₂_c.comp continuous_inv)
  have hF1 : twistedConv p₁ μ φ₁ φ₂ 1 = 1 := by
    rw [hconv_eq, groupConv_apply]
    have hfun : (fun g ↦ φ₁ g * ψ₂ (g⁻¹ * 1)⁻¹) = fun g ↦ ((φ g : ℝ) : ℂ) := by
      ext g; simp only [mul_one, inv_inv, φ₁, ψ₂, ← Complex.ofReal_mul]
      rw [← Real.rpow_add_of_nonneg (hφ_nn' g) (by positivity) (by positivity), hconj,
        Real.rpow_one]
    have hint_cast : ∫ g, ((φ g : ℝ) : ℂ) ∂μ = ((∫ g, φ g ∂μ : ℝ) : ℂ) :=
      Complex.ofRealLI.integral_comp_comm (φ : G → ℝ)
    rw [integral_congr_ae (Filter.Eventually.of_forall (congrFun hfun)), hint_cast, hφ_int,
      Complex.ofReal_one]
  have hlt_top : eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ < ∞ :=
    (eLpNorm_twistedConv_le_mul μ h hm₁ hm₂).trans_lt
      (by rw [hn₁, hn₂, mul_one]; exact ENNReal.one_lt_top)
  rw [hp_top] at hlt_top
  have h1_le : 1 ≤ (eLpNorm (twistedConv p₁ μ φ₁ φ₂) (youngTargetExp p₁ p₂) μ).toReal := by
    rw [hp_top]
    exact one_le_eLpNorm_top_of_continuous hF_cont hlt_top.ne (x₀ := 1) (by rw [hF1, norm_one])
  rw [youngConst_def]
  exact h1_le.trans (le_csSup (bddAbove_youngRatioSet μ h)
    (mem_youngRatioSet_iff.mpr ⟨φ₁, φ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩))

/-- Boundary case $p_1 = 1$: $Y(1, p_2; G) = 1$ for every $1 \le p_2 \le \infty$. -/
theorem youngConst_one_left [T2Space G] {p₂ : ℝ≥0∞} (hp₂ : 1 ≤ p₂) :
    youngConst 1 p₂ G = 1 := by
  have h : IsValidYoungExponents 1 p₂ :=
    (isValidYoungExponents_iff 1 p₂).mpr ⟨le_rfl, hp₂, by rw [inv_one]; exact le_self_add⟩
  have _ : Fact (1 ≤ p₂) := ⟨hp₂⟩
  rcases eq_or_ne p₂ ∞ with rfl | hp₂_top
  · exact youngConst_of_inv_add_inv_eq_one h (by simp)
  refine le_antisymm (youngConst_le_one h) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  let μ : Measure G := Measure.haar
  have hp₂_0 : p₂ ≠ 0 := h.ne_zero_right
  have hr₂_ge : 1 ≤ p₂.toReal := by simpa using ENNReal.toReal_mono hp₂_top hp₂
  have hr₂_pos : 0 < p₂.toReal := zero_lt_one.trans_le hr₂_ge
  obtain ⟨ψ, hψ_nn, _, hψ_int⟩ :=
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ (x₀ := (1 : G)) Filter.univ_mem
  have hψ_nn' : ∀ g, 0 ≤ (ψ : G → ℝ) g := hψ_nn
  have hψ_c : Continuous (ψ : G → ℝ) := ψ.continuous
  have hψ_lint : ∫⁻ g, ENNReal.ofReal (ψ g) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hψ_c.integrable_of_hasCompactSupport ψ.hasCompactSupport)
      (Filter.Eventually.of_forall hψ_nn'), hψ_int, ENNReal.ofReal_one]
  let φ₂ : G → ℂ := fun g ↦ ((ψ g ^ p₂.toReal⁻¹ : ℝ) : ℂ)
  have hc₂ : Continuous φ₂ :=
    Complex.continuous_ofReal.comp (hψ_c.rpow_const fun _ ↦ Or.inr (by positivity))
  have hk₂ : HasCompactSupport φ₂ := ψ.hasCompactSupport.comp_left
    (g := fun x : ℝ ↦ ((x ^ p₂.toReal⁻¹ : ℝ) : ℂ))
    (by rw [Real.zero_rpow (inv_ne_zero hr₂_pos.ne'), Complex.ofReal_zero])
  have hm₂ : Measurable φ₂ := hc₂.measurable
  have hn₂ : eLpNorm φ₂ p₂ μ = 1 := eLpNorm_rpow_inv_peak μ hψ_c hψ_nn' hψ_lint hp₂ hp₂_top
  have hmem₂ : MemLp φ₂ p₂ μ := hc₂.memLp_of_hasCompactSupport hk₂
  let f : Lp ℂ p₂ μ := hmem₂.toLp φ₂
  set δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  have hcont_tr : Continuous (fun u : G ↦ Lp.leftTranslation μ p₂ ℂ u f) :=
    Lp.continuous_leftTranslation_apply hp₂_top f
  have hU_nhds : {u : G | ‖Lp.leftTranslation μ p₂ ℂ u f - f‖ < δ} ∈ 𝓝 (1 : G) := by
    refine (isOpen_lt (hcont_tr.sub continuous_const).norm continuous_const).mem_nhds ?_
    change ‖Lp.leftTranslation μ p₂ ℂ 1 f - f‖ < δ
    rw [Lp.leftTranslation_apply, inv_one, DomMulAct.mk_one, one_smul, sub_self, norm_zero]
    exact hδ
  obtain ⟨χ, hχ_nn, hχ_supp, hχ_int⟩ :=
    TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ hU_nhds
  have hχ_nn' : ∀ u, 0 ≤ (χ : G → ℝ) u := hχ_nn
  have hχ_c : Continuous (χ : G → ℝ) := χ.continuous
  have hχ_lint : ∫⁻ u, ENNReal.ofReal (χ u) ∂μ = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hχ_c.integrable_of_hasCompactSupport χ.hasCompactSupport)
      (Filter.Eventually.of_forall hχ_nn'), hχ_int, ENNReal.ofReal_one]
  let φ₁ : G → ℂ := fun u ↦ (χ u : ℂ)
  have hc₁ : Continuous φ₁ := Complex.continuous_ofReal.comp hχ_c
  have hk₁ : HasCompactSupport φ₁ := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hm₁ : Measurable φ₁ := hc₁.measurable
  have hn₁ : eLpNorm φ₁ 1 μ = 1 := by
    have hφ₁_eq : φ₁ = fun u ↦ ((χ u ^ (1 : ℝ≥0∞).toReal⁻¹ : ℝ) : ℂ) := by ext u; simp [φ₁]
    rw [hφ₁_eq]; exact eLpNorm_rpow_inv_peak μ hχ_c hχ_nn' hχ_lint le_rfl ENNReal.one_ne_top
  have hdiff_bound : ∀ x : G, ‖φ₂ x - twistedConv 1 μ φ₁ φ₂ x‖ₑ ≤
      ∫⁻ u, ‖φ₁ u‖ₑ * ‖φ₂ x - φ₂ (u⁻¹ * x)‖ₑ ∂μ := fun x ↦ by
    have htw : twistedConv 1 μ φ₁ φ₂ x = ∫ u, φ₁ u * φ₂ (u⁻¹ * x) ∂μ := by
      simp [twistedConv_apply]
    have hχC : ∫ u, φ₁ u ∂μ = 1 := by
      have hc : ∫ u, φ₁ u ∂μ = ((∫ u, χ u ∂μ : ℝ) : ℂ) :=
        Complex.ofRealLI.integral_comp_comm (χ : G → ℝ)
      rw [hc, hχ_int, Complex.ofReal_one]
    have hconst : ∫ u, φ₁ u * φ₂ x ∂μ = φ₂ x := by rw [integral_mul_const, hχC, one_mul]
    have hi₁ : Integrable (fun u ↦ φ₁ u * φ₂ x) μ :=
      (hc₁.mul continuous_const).integrable_of_hasCompactSupport hk₁.mul_right
    have hi₂ : Integrable (fun u ↦ φ₁ u * φ₂ (u⁻¹ * x)) μ :=
      (hc₁.mul (hc₂.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
        hk₁.mul_right
    have hsub_eq : φ₂ x - twistedConv 1 μ φ₁ φ₂ x = ∫ u, φ₁ u * (φ₂ x - φ₂ (u⁻¹ * x)) ∂μ := by
      have hmul : (fun u ↦ φ₁ u * (φ₂ x - φ₂ (u⁻¹ * x))) =
          fun u ↦ φ₁ u * φ₂ x - φ₁ u * φ₂ (u⁻¹ * x) := by ext u; ring
      rw [hmul, integral_sub hi₁ hi₂, hconst, htw]
    rw [hsub_eq]; exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
      (by congr with u; rw [eNorm_mul])
  have hshift_lp : ∀ u ∈ tsupport (χ : G → ℝ),
      eLpNorm (fun x ↦ φ₂ x - φ₂ (u⁻¹ * x)) p₂ μ ≤ ENNReal.ofReal δ := fun u hu ↦ by
    have huU : ‖Lp.leftTranslation μ p₂ ℂ u f - f‖ < δ := hχ_supp hu
    let d : Lp ℂ p₂ μ := f - Lp.leftTranslation μ p₂ ℂ u f
    have hae_eq : (fun x ↦ φ₂ x - φ₂ (u⁻¹ * x)) =ᵐ[μ] ⇑d := by
      filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) u f,
        (measurePreserving_mul_left μ u⁻¹).quasiMeasurePreserving.ae hmem₂.coeFn_toLp,
        hmem₂.coeFn_toLp, Lp.coeFn_sub f (Lp.leftTranslation μ p₂ ℂ u f)] with x htr hcomp hf hsub
      exact (congrArg₂ Sub.sub hf.symm (htr.trans hcomp).symm).trans hsub.symm
    rw [eLpNorm_congr_ae hae_eq, ← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top d).ne,
      ← Lp.norm_def, show ‖d‖ = ‖Lp.leftTranslation μ p₂ ℂ u f - f‖ from norm_sub_rev _ _]
    exact ENNReal.ofReal_le_ofReal huU.le
  have herr : eLpNorm (φ₂ - twistedConv 1 μ φ₁ φ₂) p₂ μ ≤ ENNReal.ofReal δ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₂_0 hp₂_top
      (hm₂.sub (measurable_twistedConv 1 hm₁ hm₂)).aestronglyMeasurable]
    refine ((ENNReal.rpow_le_rpow (lintegral_mono fun x ↦
      ENNReal.rpow_le_rpow (hdiff_bound x) hr₂_pos.le) (by positivity)).trans
      (MeasureTheory.lintegral_rpow_lintegral_le hr₂_ge
        (F := fun z : G × G ↦ ‖φ₁ z.1‖ₑ * ‖φ₂ z.2 - φ₂ (z.1⁻¹ * z.2)‖ₑ)
        ((hm₁.eNorm.comp measurable_fst).mul
          ((hm₂.comp measurable_snd).sub
            (hm₂.comp (measurable_fst.inv.mul measurable_snd))).eNorm))).trans ?_
    have hinner : ∀ u : G,
        (∫⁻ x, (‖φ₁ u‖ₑ * ‖φ₂ x - φ₂ (u⁻¹ * x)‖ₑ) ^ p₂.toReal ∂μ) ^ (1 / p₂.toReal) ≤
          ‖φ₁ u‖ₑ * ENNReal.ofReal δ := fun u ↦ by
      by_cases hu : u ∈ tsupport (χ : G → ℝ)
      · simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr₂_pos.le]
        rw [lintegral_const_mul _ (f := fun x ↦ ‖φ₂ x - φ₂ (u⁻¹ * x)‖ₑ ^ p₂.toReal)
          (((hm₂.sub (hm₂.comp (measurable_const_mul u⁻¹))).eNorm).pow_const _),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div p₂.toReal,
          ENNReal.rpow_rpow_inv hr₂_pos.ne']
        have hlp_eq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) hp₂_0 hp₂_top
          (f := fun x ↦ φ₂ x - φ₂ (u⁻¹ * x))
          (hm₂.sub (hm₂.comp (measurable_const_mul u⁻¹))).aestronglyMeasurable
        rw [one_div p₂.toReal] at hlp_eq; rw [← hlp_eq]
        exact mul_le_mul_right (hshift_lp u hu) _
      · have h0 : ‖φ₁ u‖ₑ = 0 := by simp [φ₁, image_eq_zero_of_notMem_tsupport hu]
        simp [h0, hr₂_pos]
    exact (lintegral_mono hinner).trans_eq (by
      rw [lintegral_mul_const _ hm₁.eNorm,
        ← eLpNorm_one_eq_lintegral_eNorm hm₁.aestronglyMeasurable, hn₁, one_mul])
  have htri : (1 : ℝ≥0∞) ≤ eLpNorm (twistedConv 1 μ φ₁ φ₂) p₂ μ + ENNReal.ofReal δ := by
    calc (1 : ℝ≥0∞) = eLpNorm (twistedConv 1 μ φ₁ φ₂ + (φ₂ - twistedConv 1 μ φ₁ φ₂)) p₂ μ := by
          rw [add_sub_cancel, hn₂]
      _ ≤ eLpNorm (twistedConv 1 μ φ₁ φ₂) p₂ μ + eLpNorm (φ₂ - twistedConv 1 μ φ₁ φ₂) p₂ μ :=
          eLpNorm_add_le hp₂
      _ ≤ eLpNorm (twistedConv 1 μ φ₁ φ₂) p₂ μ + ENNReal.ofReal δ := by gcongr
  have hconv_le : eLpNorm (twistedConv 1 μ φ₁ φ₂) p₂ μ ≤ ENNReal.ofReal (youngConst 1 p₂ G) := by
    have hle := eLpNorm_twistedConv_le_youngConst μ h hm₁ hm₂
    rwa [youngTargetExp_one_left, hn₁, hn₂, mul_one, mul_one] at hle
  have h1_le : 1 ≤ youngConst 1 p₂ G + δ := by
    have hcomb : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (youngConst 1 p₂ G + δ) := by
      rw [ENNReal.ofReal_add (youngConst_nonneg 1 p₂ G) hδ.le]
      exact htri.trans (add_le_add hconv_le le_rfl)
    simpa [add_nonneg (youngConst_nonneg 1 p₂ G) hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
  dsimp only [δ] at h1_le; linarith

/-- Boundary case $p_2 = 1$: $Y(p_1, 1; G) = 1$ for every $1 \le p_1 \le \infty$. -/
theorem youngConst_one_right [T2Space G] {p₁ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) :
    youngConst p₁ 1 G = 1 := by
  have h : IsValidYoungExponents p₁ 1 :=
    (isValidYoungExponents_iff p₁ 1).mpr ⟨hp₁, le_rfl, by rw [inv_one]; exact le_add_self⟩
  rw [youngConst_comm h]; exact youngConst_one_left hp₁

/-- On the boundary $\{p_1 = 1\} \cup \{p_2 = 1\} \cup \{p_1^{-1} + p_2^{-1} = 1\}$,
the optimal Young constant satisfies $Y(p_1, p_2; G) = 1$. -/
theorem youngConst_eq_one_of_boundary [T2Space G] {p₁ p₂ : ℝ≥0∞}
    (h : IsValidYoungExponents p₁ p₂) (hb : p₁ = 1 ∨ p₂ = 1 ∨ p₁⁻¹ + p₂⁻¹ = 1) :
    youngConst p₁ p₂ G = 1 := by
  rcases hb with rfl | rfl | hsum
  · exact youngConst_one_left h.one_le_right
  · exact youngConst_one_right h.one_le_left
  · exact youngConst_of_inv_add_inv_eq_one h hsum

/-! ### Open Subgroups and Compact Groups -/

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The modular function of an open subgroup $U \le G$ is the restriction of $\Delta_G$. -/
theorem modularFun_openSubgroup_eq (U : OpenSubgroup G) (u : U) :
    modularFun U u = modularFun G (u : G) := by
  rw [modularFun_eq_inv_modularCharacter, modularFun_eq_inv_modularCharacter,
    OpenSubgroup.modularCharacter_eq U u]

/-- Monotonicity of `youngConst` along an open subgroup $U \le G$:
$Y(p_1, p_2; U) \le Y(p_1, p_2; G)$. -/
theorem youngConst_openSubgroup_le [T2Space G] (U : OpenSubgroup G)
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ U ≤ youngConst p₁ p₂ G := by
  have _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let μ : Measure G := Measure.haar
  let μU : Measure U := μ.comap ((↑) : U → G)
  have hUm : MeasurableSet (U : Set G) := U.isOpen.measurableSet
  have hcoe : MeasurableEmbedding ((↑) : U → G) := MeasurableEmbedding.subtype_coe hUm
  rw [← youngConst_eq_sSup_of_isHaarMeasure μU h, youngConst_def]
  refine csSup_le (youngRatioSet_nonempty μU h.one_le_left h.one_le_right) fun r hr ↦ ?_
  rcases mem_youngRatioSet_iff.mp hr with ⟨ψ₁, ψ₂, hm₁, hm₂, hn₁, hn₂, rfl⟩
  let φ₁ : G → ℂ := Function.extend ((↑) : U → G) ψ₁ 0
  let φ₂ : G → ℂ := Function.extend ((↑) : U → G) ψ₂ 0
  have hφ₁_m : Measurable φ₁ := hcoe.measurable_extend hm₁ measurable_const
  have hφ₂_m : Measurable φ₂ := hcoe.measurable_extend hm₂ measurable_const
  have hoff : ∀ (ψ : U → ℂ), Function.extend ((↑) : U → G) ψ 0 =ᵐ[μ.restrict (U : Set G)ᶜ] 0 :=
    fun ψ ↦ (ae_restrict_mem hUm.compl).mono fun g hg ↦ Function.extend_apply' _ _ _
      (fun ⟨u, hu⟩ ↦ hg (hu ▸ u.2))
  have hn₁' : eLpNorm φ₁ p₁ μ = 1 := by
    rw [eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hUm (hoff ψ₁) p₁]
    have heq : (fun x : (U : Set G) ↦ φ₁ x) = fun u : U ↦ ψ₁ u := by
      ext u; exact Subtype.val_injective.extend_apply ψ₁ 0 ⟨u.1, u.2⟩
    exact heq ▸ hn₁
  have hn₂' : eLpNorm φ₂ p₂ μ = 1 := by
    rw [eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hUm (hoff ψ₂) p₂]
    have heq : (fun x : (U : Set G) ↦ φ₂ x) = fun u : U ↦ ψ₂ u := by
      ext u; exact Subtype.val_injective.extend_apply ψ₂ 0 ⟨u.1, u.2⟩
    exact heq ▸ hn₂
  have hconv_on : ∀ u' : U, twistedConv p₁ μ φ₁ φ₂ (u' : G) = twistedConv p₁ μU ψ₁ ψ₂ u' :=
    fun u' ↦ by
      rw [twistedConv_apply, twistedConv_apply]
      have hzero : (fun g : G ↦ φ₁ g * (φ₂ (g⁻¹ * (u' : G)) *
          ((modularFun G (g⁻¹ * (u' : G)) ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ))) =ᵐ[μ.restrict
            (U : Set G)ᶜ] 0 :=
        (hoff ψ₁).mono fun g (hg : φ₁ g = 0) ↦ by simp [hg]
      rw [integral_eq_subtype_comap_of_ae_eq_zero hUm hzero]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u : U ↦ ?_)
      dsimp only [φ₁, φ₂]
      change Function.extend ((↑) : U → G) ψ₁ 0 (u : G) *
        (Function.extend ((↑) : U → G) ψ₂ 0 (((u⁻¹ * u' : U) : G)) *
          ((modularFun G (((u⁻¹ * u' : U) : G)) ^ (holderConj p₁)⁻¹.toReal : ℝ) : ℂ)) = _
      rw [Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply,
        ← modularFun_openSubgroup_eq U (u⁻¹ * u')]
  set p := youngTargetExp p₁ p₂
  have hle_lp : eLpNorm (twistedConv p₁ μU ψ₁ ψ₂) p μU ≤
      eLpNorm (twistedConv p₁ μ φ₁ φ₂) p μ := by
    calc eLpNorm (twistedConv p₁ μU ψ₁ ψ₂) p μU
        = eLpNorm (fun u' : U ↦ twistedConv p₁ μ φ₁ φ₂ (u' : G)) p μU := by
          simp_rw [hconv_on]
      _ = eLpNorm (twistedConv p₁ μ φ₁ φ₂) p (μ.restrict (U : Set G)) :=
          eLpNorm_comp_subtypeVal hUm _ p
      _ ≤ eLpNorm (twistedConv p₁ μ φ₁ φ₂) p μ := eLpNorm_restrict_le _ p μ _
  have hlt_top : eLpNorm (twistedConv p₁ μ φ₁ φ₂) p μ < ∞ :=
    (eLpNorm_twistedConv_le_mul μ h hφ₁_m hφ₂_m).trans_lt (by rw [hn₁', hn₂', mul_one]; simp)
  exact (ENNReal.toReal_mono hlt_top.ne hle_lp).trans (le_csSup (bddAbove_youngRatioSet μ h)
    (mem_youngRatioSet_iff.mpr ⟨φ₁, φ₂, hφ₁_m, hφ₂_m, hn₁', hn₂', rfl⟩))

/-- For any compact Hausdorff group $G$, $Y(p_1, p_2; G) = 1$. -/
theorem youngConst_eq_one_of_compactSpace [T2Space G] [CompactSpace G]
    {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G = 1 := by
  refine le_antisymm (youngConst_le_one h) ?_
  let μ : Measure G := Measure.haar
  have hμ_pos : 0 < μ univ := isOpen_univ.measure_pos μ ⟨1, trivial⟩
  have hμ_lt : μ univ < ∞ := isCompact_univ.measure_lt_top
  set v : ℝ := (μ univ).toReal
  have hv_pos : 0 < v := ENNReal.toReal_pos hμ_pos.ne' hμ_lt.ne
  have hv_eq : ENNReal.ofReal v = μ univ := ENNReal.ofReal_toReal hμ_lt.ne
  have hnorm : ∀ {q : ℝ≥0∞}, 1 ≤ q →
      eLpNorm (fun _ : G ↦ ((v ^ (-(1 / q.toReal)) : ℝ) : ℂ)) q μ = 1 := fun {q} hq ↦ by
    rw [eLpNorm_const _ (zero_lt_one.trans_le hq).ne' fun h0 ↦ hμ_pos.ne' (by simp [h0]),
      enorm_ofReal_nonneg' (Real.rpow_nonneg hv_pos.le _), ← hv_eq,
      ENNReal.ofReal_rpow_of_pos hv_pos, ← ENNReal.ofReal_mul (Real.rpow_nonneg hv_pos.le _),
      ← Real.rpow_add hv_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  set p := youngTargetExp p₁ p₂
  set c₁ : ℝ := v ^ (-(1 / p₁.toReal)); set c₂ : ℝ := v ^ (-(1 / p₂.toReal))
  let φ₁ : G → ℂ := fun _ ↦ (c₁ : ℂ); let φ₂ : G → ℂ := fun _ ↦ (c₂ : ℂ)
  have hexp : 1 + (-(1 / p₁.toReal) + -(1 / p₂.toReal)) = -(1 / p.toReal) := by
    have htr := inv_youngTargetExp_toReal h
    simp only [ENNReal.toReal_inv, one_div] at htr ⊢; linarith
  have hconv : twistedConv p₁ μ φ₁ φ₂ = fun _ ↦ ((v ^ (-(1 / p.toReal)) : ℝ) : ℂ) := by
    ext g'; simp only [twistedConv_apply, modularFun_eq_one_of_compactSpace, Real.one_rpow,
      Complex.ofReal_one, mul_one, φ₁, φ₂, integral_const, Measure.real, Complex.real_smul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    change v * (c₁ * c₂) = v ^ (-(1 / p.toReal)); dsimp only [c₁, c₂]
    rw [← hexp, Real.rpow_add hv_pos, Real.rpow_one, Real.rpow_add hv_pos]
  rw [youngConst_def]
  exact le_csSup (bddAbove_youngRatioSet μ h) (mem_youngRatioSet_iff.mpr
    ⟨φ₁, φ₂, measurable_const, measurable_const, hnorm h.one_le_left, hnorm h.one_le_right, by
      rw [hconv, hnorm (one_le_youngTargetExp h), ENNReal.toReal_one]⟩)

/-- If $G$ possesses an open compact subgroup $U$, then $Y(p_1, p_2; G) = 1$. -/
theorem youngConst_eq_one_of_open_compact_subgroup [T2Space G] (U : OpenSubgroup G)
    (hU : IsCompact (U : Set G)) {p₁ p₂ : ℝ≥0∞} (h : IsValidYoungExponents p₁ p₂) :
    youngConst p₁ p₂ G = 1 := by
  have _ : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have _ : SecondCountableTopology U :=
    Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
  exact le_antisymm (youngConst_le_one h)
    ((youngConst_eq_one_of_compactSpace (G := U) h).symm.trans_le
      (youngConst_openSubgroup_le U h))

end BoundaryAndSubgroups

end Papers.arxiv_2302_01084
