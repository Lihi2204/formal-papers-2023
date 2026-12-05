module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Syamantak Das, Tanmoy Paul, "A study on various generalizations of Generalized centers $(GC)$ in
   Banach spaces", arXiv:2311.15818 (v2), https://arxiv.org/abs/2311.15818, DOI:
   https://doi.org/10.1080/02331934.2024.2410253#d1e328. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.Function.BochnerWeakClosed
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2311_15818.Defs
public import Papers.arxiv_2311_15818.LEmbeddedCenters

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2311_15818.WeakStarCenters

/-!
# Restricted Generalized Centers in Bochner $L_\infty$ Spaces

This module formalizes the canonical isometric embedding of $L_\infty(\Sigma, X)$ into
$L_1(\Sigma, X^*)^*$ and **Theorem 3.11(b) (`\label{T11}`)** (`main.tex` lines 601–602, 616) of
Das and Paul (`arXiv:2311.15818v2`):

* **Submodule and Bochner dual embeddings**: `submoduleLpIsometry`, `submoduleLpIsometry_apply`,
  `coeFn_submoduleLpIsometry`, `bochnerLinftyToDual`, `bochnerLinftyToDual_apply`, and
  `norm_toBochnerDual_eq`.
* **Theorem 3.11(b) (`\label{T11}`)**: For a reflexive subspace $Y \le X$, a finite measure space
  $(\Omega, \Sigma, \mu)$, $F \in \mathcal{B}(L_\infty(\Sigma, X))$, and a monotone coercive
  radius functional $f : \ell_\infty(F) \to \mathbb{R}$ with $r_f(\cdot, F)$ weak-$*$ lower
  semicontinuous on $L_1(\Sigma, X^*)^*$, $\mathrm{Cent}_{L_\infty(\Sigma, Y)}^f(F) \neq \emptyset$
  (`theorem_3_11_b`).

## Main declarations

* `submoduleLpIsometry`, `submoduleLpIsometry_apply`, `coeFn_submoduleLpIsometry`
* `bochnerLinftyToDual`, `bochnerLinftyToDual_apply`
* `theorem_3_11_b`

## Source correspondence

* `main.tex` (`arXiv:2311.15818v2`), Section 3:
  - Theorem 3.11(b) (`\label{T11}`, lines 601–602, 616): `theorem_3_11_b`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology WeakDual
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_15818

/-! ### Isometric Embedding of $L_\infty(\Sigma, X)$ and Theorem 3.11(b) -/

section LinftyBochnerDual

private lemma norm_toBochnerDual_eq {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X)
    (g : Lp Y ⊤ μ) :
    ‖MeasureTheory.Lp.toBochnerDual (μ := μ) Y g‖ = ‖g‖ := by
  refine le_antisymm ?_ ?_
  · exact (ContinuousLinearMap.le_of_opNorm_le _
      (MeasureTheory.Lp.norm_toBochnerDual_le (μ := μ) Y) g).trans_eq (one_mul _)
  · refine le_of_forall_lt fun c hc ↦ ?_
    by_cases hc0 : c < 0
    · exact hc0.trans_le (norm_nonneg _)
    push Not at hc0
    let g₀ : Ω → Y := (Lp.aestronglyMeasurable g).mk g
    have hg₀_sm : StronglyMeasurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
    have hg₀_ae : (g : Ω → Y) =ᵐ[μ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
    have h_essSup : ENNReal.ofReal c < eLpNorm g₀ ⊤ μ := by
      rw [← eLpNorm_congr_ae (p := ⊤) hg₀_ae, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g),
        ← Lp.norm_def]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).mpr hc
    rw [eLpNorm_exponent_top hg₀_sm.aestronglyMeasurable, eLpNormEssSup_eq_essSup_eNorm,
      essSup_eq_sInf, lt_sInf_iff] at h_essSup
    have hS_pos : 0 < μ {ω | ENNReal.ofReal c < ‖g₀ ω‖ₑ} := by
      by_contra! h0
      have h0' : μ {ω | ENNReal.ofReal c < ‖g₀ ω‖ₑ} = 0 := le_antisymm h0 bot_le
      obtain ⟨b, hcb, hb_lb⟩ := h_essSup
      exact not_lt_of_ge (hb_lb h0') hcb
    let ε : ℝ := 1 / 4
    have hε : 0 < ε := by norm_num
    let u : ℕ → SimpleFunc Ω Y := hg₀_sm.approx
    have hS_sub : {ω | ENNReal.ofReal c < ‖g₀ ω‖ₑ} ⊆
        ⋃ (n : ℕ) (y ∈ (u n).range),
          {ω | u n ω = y ∧ ‖g₀ ω - y‖ ≤ ε * (‖g₀ ω‖ - c) ∧ c < ‖g₀ ω‖} := by
      intro ω hω
      have hc_lt : c < ‖g₀ ω‖ := by
        change ENNReal.ofReal c < ‖g₀ ω‖ₑ at hω
        rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0] at hω
        exact hω
      have hδ : 0 < ε * (‖g₀ ω‖ - c) := mul_pos hε (sub_pos.mpr hc_lt)
      obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (hg₀_sm.tendsto_approx ω)
        (ε * (‖g₀ ω‖ - c)) hδ
      have hdist : ‖g₀ ω - u n ω‖ ≤ ε * (‖g₀ ω‖ - c) := by
        have h1 := (hn n le_rfl).le
        rw [dist_comm, dist_eq_norm] at h1
        exact h1
      rw [Set.mem_iUnion]
      refine ⟨n, Set.mem_iUnion.mpr ⟨u n ω, Set.mem_iUnion.mpr
        ⟨SimpleFunc.mem_range_self (u n) ω, ?_⟩⟩⟩
      exact ⟨rfl, hdist, hc_lt⟩
    have h_union_pos : 0 < μ (⋃ (n : ℕ) (y ∈ (u n).range),
        {ω | u n ω = y ∧ ‖g₀ ω - y‖ ≤ ε * (‖g₀ ω‖ - c) ∧ c < ‖g₀ ω‖}) :=
      lt_of_lt_of_le hS_pos (measure_mono hS_sub)
    have h_not_all_null : ¬ ∀ (n : ℕ), ∀ y ∈ (u n).range,
        μ {ω | u n ω = y ∧ ‖g₀ ω - y‖ ≤ ε * (‖g₀ ω‖ - c) ∧ c < ‖g₀ ω‖} = 0 := by
      intro hall
      have h0 : μ (⋃ (n : ℕ) (y ∈ (u n).range),
          {ω | u n ω = y ∧ ‖g₀ ω - y‖ ≤ ε * (‖g₀ ω‖ - c) ∧ c < ‖g₀ ω‖}) = 0 :=
        measure_iUnion_null fun n ↦
          (measure_biUnion_null_iff (u n).range.countable_toSet).mpr fun y hy ↦ hall n y hy
      exact h_union_pos.ne' h0
    push Not at h_not_all_null
    obtain ⟨n, y, _, hB_ne⟩ := h_not_all_null
    let B : Set Ω := {ω | u n ω = y ∧ ‖g₀ ω - y‖ ≤ ε * (‖g₀ ω‖ - c) ∧ c < ‖g₀ ω‖}
    have hB_meas : MeasurableSet B := by
      have hB_eq : B = (u n ⁻¹' {y}) ∩
          ({ω | ‖g₀ ω - u n ω‖ ≤ ε * (‖g₀ ω‖ - c)} ∩ {ω | c < ‖g₀ ω‖}) := by
        ext ω
        simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h1 ▸ h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h1 ▸ h2, h3⟩⟩
      rw [hB_eq]
      exact ((u n).measurableSet_fiber y).inter
        ((measurableSet_le (hg₀_sm.sub (u n).stronglyMeasurable).norm.measurable
          (measurable_const.mul (hg₀_sm.norm.measurable.sub measurable_const))).inter
          (measurableSet_lt measurable_const hg₀_sm.norm.measurable))
    have hB_pos : 0 < μ B := pos_iff_ne_zero.mpr hB_ne
    have hB_nonempty : B.Nonempty := nonempty_of_measure_ne_zero hB_ne
    obtain ⟨ω₀, _, h_err₀, hc_lt₀⟩ := hB_nonempty
    have hy_pos : 0 < ‖(y : X)‖ := by
      have h1 : ‖g₀ ω₀‖ ≤ ‖y‖ + ‖g₀ ω₀ - y‖ := by
        simpa using norm_add_le y (g₀ ω₀ - y)
      change 0 < ‖y‖
      dsimp only [ε] at h_err₀
      linarith
    obtain ⟨φ, hφ_norm, hφ_y⟩ := exists_dual_vector ℝ (y : X) hy_pos.ne'
    have hφ_y' : φ (y : X) = ‖(y : X)‖ := by simpa using hφ_y
    let f_test : Lp (StrongDual ℝ X) 1 μ :=
      indicatorConstLp 1 hB_meas (measure_ne_top μ B) φ
    have hf_norm : ‖f_test‖ = (μ B).toReal := by
      rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
      simp [hφ_norm, Measure.real]
    have hint_g : IntegrableOn (fun ω ↦ φ (g₀ ω : X)) B μ := by
      refine (((Lp.memLp g).integrable le_top).norm.const_mul ‖φ‖).integrableOn.mono'
        (φ.continuous.comp_aestronglyMeasurable
          (Y.subtypeL.continuous.comp_aestronglyMeasurable hg₀_sm.aestronglyMeasurable)).restrict ?_
      rw [ae_restrict_iff' hB_meas]
      filter_upwards [hg₀_ae] with ω hω _
      rw [Real.norm_eq_abs, hω]
      exact φ.le_opNorm (g₀ ω : X)
    have h_pairing : (μ B).toReal * c <
        MeasureTheory.Lp.toBochnerDual (μ := μ) Y g f_test := by
      rw [MeasureTheory.Lp.toBochnerDual_apply]
      have hae_eq : (fun ω ↦ f_test ω (g ω : X)) =ᵐ[μ]
          B.indicator (fun ω ↦ φ (g₀ ω : X)) := by
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hB_meas)
          (hμs := measure_ne_top μ B) (c := φ), hg₀_ae] with ω hfω hgω
        rw [hfω, hgω]
        by_cases hω : ω ∈ B <;> simp [hω]
      rw [integral_congr_ae hae_eq, integral_indicator hB_meas]
      have h_pos_diff : 0 < ∫ ω in B, (φ (g₀ ω : X) - c) ∂μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsupp : B ⊆ Function.support (fun ω ↦ φ (g₀ ω : X) - c) := by
            intro ω hω
            obtain ⟨huω, herrω, hcω⟩ := hω
            have h_diff : φ (g₀ ω : X) = φ (y : X) + φ ((g₀ ω : X) - (y : X)) := by
              rw [← map_add]; congr 1; exact (add_sub_cancel _ _).symm
            have h_bound : |φ ((g₀ ω : X) - (y : X))| ≤ ‖g₀ ω - y‖ := by
              simpa [hφ_norm] using φ.le_opNorm ((g₀ ω : X) - (y : X))
            have hy_ge : ‖g₀ ω‖ - ‖g₀ ω - y‖ ≤ ‖(y : X)‖ := by
              have : ‖g₀ ω‖ ≤ ‖y‖ + ‖g₀ ω - y‖ := by simpa using norm_add_le y (g₀ ω - y)
              change ‖g₀ ω‖ - ‖g₀ ω - y‖ ≤ ‖y‖
              linarith
            have habs := (abs_le.mp h_bound).1
            dsimp only [ε] at herrω
            rw [Function.mem_support]
            linarith [hφ_y']
          exact lt_of_lt_of_le hB_pos (measure_mono (Set.subset_inter hsupp Set.Subset.rfl))
        · rw [EventuallyLE, ae_restrict_iff' hB_meas]
          refine Filter.Eventually.of_forall fun ω hω ↦ ?_
          obtain ⟨huω, herrω, hcω⟩ := hω
          have h_diff : φ (g₀ ω : X) = φ (y : X) + φ ((g₀ ω : X) - (y : X)) := by
            rw [← map_add]; congr 1; exact (add_sub_cancel _ _).symm
          have h_bound : |φ ((g₀ ω : X) - (y : X))| ≤ ‖g₀ ω - y‖ := by
            simpa [hφ_norm] using φ.le_opNorm ((g₀ ω : X) - (y : X))
          have hy_ge : ‖g₀ ω‖ - ‖g₀ ω - y‖ ≤ ‖(y : X)‖ := by
            have : ‖g₀ ω‖ ≤ ‖y‖ + ‖g₀ ω - y‖ := by simpa using norm_add_le y (g₀ ω - y)
            change ‖g₀ ω‖ - ‖g₀ ω - y‖ ≤ ‖y‖
            linarith
          have habs := (abs_le.mp h_bound).1
          dsimp only [ε] at herrω
          dsimp only [Pi.zero_apply]
          linarith [hφ_y']
        · exact hint_g.sub
            (integrableOn_const (hs := measure_ne_top μ B) (hC := ENNReal.coe_ne_top))
      rw [integral_sub hint_g
        (integrableOn_const (hs := measure_ne_top μ B) (hC := ENNReal.coe_ne_top)),
        setIntegral_const, smul_eq_mul, Measure.real] at h_pos_diff
      linarith
    have hμB_pos : 0 < (μ B).toReal := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top μ B)
    have h_op := (MeasureTheory.Lp.toBochnerDual (μ := μ) Y g).le_opNorm f_test
    rw [hf_norm] at h_op
    have h_abs : MeasureTheory.Lp.toBochnerDual (μ := μ) Y g f_test ≤
        ‖MeasureTheory.Lp.toBochnerDual (μ := μ) Y g‖ * (μ B).toReal :=
      (le_abs_self _).trans h_op
    nlinarith

/-- Canonical isometric embedding of `Lp Y p μ` into `Lp X p μ` for `Y : Submodule ℝ X`. -/
@[expose] noncomputable def submoduleLpIsometry {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp Y p μ →ₗᵢ[ℝ] Lp X p μ where
  toLinearMap := (Y.subtypeL.compLpL (E := ↥Y) (F := X) p μ).toLinearMap
  norm_map' g := by
    change ‖Y.subtypeL.compLpL (E := ↥Y) (F := X) p μ g‖ = ‖g‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine (eLpNorm_congr_ae (ContinuousLinearMap.coeFn_compLpL Y.subtypeL g)).trans ?_
    rw [← eLpNorm_eNorm (fun a ↦ Y.subtypeL (g a))
        (Y.subtypeL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))]
    have h_en : (fun x ↦ ‖Y.subtypeL (g x)‖ₑ) = fun x ↦ ‖g x‖ₑ := by
      ext x; rw [← ofReal_norm, ← ofReal_norm]; rfl
    rw [h_en, eLpNorm_eNorm (g : Ω → Y) (Lp.aestronglyMeasurable g)]

/-- Evaluation of `submoduleLpIsometry μ Y p` agrees with `Y.subtypeL.compLpL`. -/
theorem submoduleLpIsometry_apply {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp Y p μ) :
    submoduleLpIsometry μ Y p g = Y.subtypeL.compLpL (E := ↥Y) (F := X) p μ g := rfl

/-- Pointwise almost-everywhere coercion formula for `submoduleLpIsometry μ Y p g`. -/
theorem coeFn_submoduleLpIsometry {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : Lp Y p μ) :
    (submoduleLpIsometry μ Y p g : Ω → X) =ᵐ[μ] fun ω ↦ (g ω : X) :=
  ContinuousLinearMap.coeFn_compLpL Y.subtypeL g

/-- Canonical isometric embedding of `Lp X ⊤ μ` into `StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ)`. -/
noncomputable def bochnerLinftyToDual {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Lp X ⊤ μ →ₗᵢ[ℝ] StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ) where
  toLinearMap :=
    (MeasureTheory.Lp.bochnerDualPairing
      (ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ)).toLinearMap
  norm_map' g := by
    let toTopL : X →L[ℝ] (⊤ : Submodule ℝ X) :=
      LinearMap.mkContinuous (Submodule.topEquiv (R := ℝ) (M := X)).symm.toLinearMap 1
        fun x ↦ by simp
    let g_top : Lp (⊤ : Submodule ℝ X) ⊤ μ := toTopL.compLpL ⊤ μ g
    have h_eq : MeasureTheory.Lp.bochnerDualPairing
        (ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ) g =
        MeasureTheory.Lp.toBochnerDual (μ := μ) (⊤ : Submodule ℝ X) g_top := by
      ext f
      rw [MeasureTheory.Lp.bochnerDualPairing_apply, MeasureTheory.Lp.toBochnerDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousLinearMap.coeFn_compLpL toTopL g] with ω hω
      rw [hω]; rfl
    have h_norm_gtop : ‖g_top‖ = ‖g‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      congr 1
      refine (eLpNorm_congr_ae (ContinuousLinearMap.coeFn_compLpL toTopL g)).trans ?_
      rw [← eLpNorm_eNorm (fun a ↦ toTopL (g a))
          (toTopL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))]
      have h_en : (fun x ↦ ‖toTopL (g x)‖ₑ) = fun x ↦ ‖g x‖ₑ := by
        ext x; rw [← ofReal_norm, ← ofReal_norm]; rfl
      rw [h_en, eLpNorm_eNorm (g : Ω → X) (Lp.aestronglyMeasurable g)]
    change ‖MeasureTheory.Lp.bochnerDualPairing
      (ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ) g‖ = ‖g‖
    rw [h_eq, norm_toBochnerDual_eq, h_norm_gtop]

/-- Evaluation formula for `bochnerLinftyToDual μ g f`. -/
theorem bochnerLinftyToDual_apply {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : Lp X ⊤ μ) (f : Lp (StrongDual ℝ X) 1 μ) :
    bochnerLinftyToDual μ g f = ∫ ω, f ω (g ω) ∂μ := by
  change MeasureTheory.Lp.bochnerDualPairing
    (ContinuousLinearMap.apply ℝ ℝ : X →L[ℝ] StrongDual ℝ X →L[ℝ] ℝ) g f = ∫ ω, f ω (g ω) ∂μ
  rw [MeasureTheory.Lp.bochnerDualPairing_apply]
  rfl

private lemma bochnerLinftyToDual_image_submodule {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] [NormedAddCommGroup X] [NormedSpace ℝ X] (Y : Submodule ℝ X) :
    bochnerLinftyToDual μ '' ((submoduleLpIsometry μ Y ⊤).toLinearMap.range : Set (Lp X ⊤ μ)) =
      Set.range (MeasureTheory.Lp.toBochnerDual (μ := μ) Y) := by
  ext Φ; constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨g, ?_⟩
    ext f
    rw [bochnerLinftyToDual_apply, MeasureTheory.Lp.toBochnerDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_submoduleLpIsometry μ Y ⊤ g] with ω hω
    have h3 : (submoduleLpIsometry μ Y ⊤).toLinearMap g = submoduleLpIsometry μ Y ⊤ g := rfl
    rw [h3, hω]
  · rintro ⟨g, rfl⟩
    refine ⟨submoduleLpIsometry μ Y ⊤ g, ⟨g, rfl⟩, ?_⟩
    ext f
    rw [bochnerLinftyToDual_apply, MeasureTheory.Lp.toBochnerDual_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_submoduleLpIsometry μ Y ⊤ g] with ω hω
    rw [hω]

/-- **Theorem 3.11(b)** (`\label{T11}`, `main.tex` lines 601–602, 616): Let `Y ≤ X` be a reflexive
subspace of `X` and `(Ω, Σ, μ)` a finite measure space. For every `F ∈ ℬ(L_∞(Σ, X))` and every
monotone, coercive radius functional `f : ℓ_∞(F) → ℝ` such that `r_f(·, F)` is weak-$*$ lower
semicontinuous on `L_1(Σ, X^*)^*`, `Cent_{L_∞(Σ, Y)}^f(F) ≠ ∅`. -/
theorem theorem_3_11_b {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (Y : Submodule ℝ X)
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ ↥Y))
    {F : Set (Lp X ⊤ μ)} (hF : F ∈ nonemptyClosedBoundedSubsets (Lp X ⊤ μ))
    {f : lp (fun _ : F ↦ ℝ) ⊤ → ℝ}
    (hf_mono : IsMonotoneRadiusFun f) (hf_coerc : IsCoerciveRadiusFun f)
    (hf_lsc : LowerSemicontinuous
        (fun φ : WeakDual ℝ (Lp (StrongDual ℝ X) 1 μ) ↦
          radiusFun (bochnerLinftyToDual μ '' F)
            (linIsomLiftFun (bochnerLinftyToDual μ) F f) (WeakDual.toStrongDual φ))) :
    (restrictedCenters
      ((submoduleLpIsometry μ Y ⊤).toLinearMap.range : Set (Lp X ⊤ μ)) F f).Nonempty := by
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have hF_bdd : Bornology.IsBounded F := (mem_nonemptyClosedBoundedSubsets_iff.mp hF).2.2
  let e : Lp X ⊤ μ →ₗᵢ[ℝ] StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ) := bochnerLinftyToDual μ
  let V : Submodule ℝ (Lp X ⊤ μ) := (submoduleLpIsometry μ Y ⊤).toLinearMap.range
  let W : Submodule ℝ (StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ)) :=
    LinearMap.range (MeasureTheory.Lp.toBochnerDual (μ := μ) Y).toLinearMap
  have hW_eq : (W : Set (StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ))) = e '' (V : Set (Lp X ⊤ μ)) :=
    (bochnerLinftyToDual_image_submodule μ Y).symm
  have hW_wstar : IsClosed (WeakDual.toStrongDual ⁻¹'
      (W : Set (StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ)))) :=
    MeasureTheory.Lp.isClosed_weakStar_range_of_isReflexive Y hY
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀_min⟩ := proposition_3_4 W hW_wstar
    (image_mem_nonemptyClosedBoundedSubsets e hF)
    (linIsomLiftFun_isMonotoneRadiusFun e hf_mono)
    (linIsomLiftFun_isCoerciveRadiusFun e hf_coerc) hf_lsc
  rw [hW_eq] at hΦ₀_mem
  rcases hΦ₀_mem with ⟨g₀, hg₀_mem, rfl⟩
  have hbdd_V := bddBelow_radiusFun_image_of_isMonotoneRadiusFun (V : Set (Lp X ⊤ μ)) hf_mono
  have hbdd_W := bddBelow_radiusFun_image_of_isMonotoneRadiusFun
    (W : Set (StrongDual ℝ (Lp (StrongDual ℝ X) 1 μ)))
    (linIsomLiftFun_isMonotoneRadiusFun e hf_mono)
  refine ⟨g₀, hg₀_mem, le_antisymm ?_ (restrictedRadius_le_radiusFun hbdd_V hg₀_mem)⟩
  rw [← radiusFun_linIsomLiftFun_apply e hF_bdd f g₀, hΦ₀_min]
  refine le_csInf (Set.Nonempty.image _ ⟨0, V.zero_mem⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  rw [← radiusFun_linIsomLiftFun_apply e hF_bdd f v]
  exact restrictedRadius_le_radiusFun hbdd_W (hW_eq ▸ ⟨v, hv, rfl⟩)

end LinftyBochnerDual

end Papers.arxiv_2311_15818
