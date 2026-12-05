module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pritpal Matharu, Bartosz Protas,
   "Adjoint-Based Enforcement of State Constraints in PDE Optimization Problems",
   arXiv:2312.01929 (v2), https://arxiv.org/abs/2312.01929v2, DOI:
   https://doi.org/10.1016/j.jcp.2024.113298. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01929.TurbulentClosureRieszAndKappa

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Radon–Nikodym Pushforward Regularity and Analytic 2D LES Closure Witness

Establishes sufficient Radon–Nikodym pushforward absolute continuity and $L^2(0, 1)$ membership
criteria under Kolmogorov modes, and constructs a non-degenerate analytic 2D LES closure witness
verifying `SolvesUnfilteredLES2D`, `SolvesLESPerturbation`, `SolvesLESObjAdjoint`,
`SolvesLESEnstrophyAdjoint`, $L^2(0, 1)$ gradient membership, non-parallelism of the $H^2(0, 1)$
gradient and normal element (`tangentProj1`), and $\kappa_3(\epsilon) \to 1$, $\kappa_4(\epsilon)
\to 1$ (`arXiv:2312.01929v2`, Sections 2.2, 3.3, 4.2, and 5.2) under standard Lean axioms.

## Source correspondence

* `mp23a_v14x.tex` (`arXiv:2312.01929v2`):
  Section 2.2,
  Section 3.3, and Section 4.2.

## Formalization Notes

None (uses the sharp perturbation and adjoint systems `SolvesLESPerturbation` and
`SolvesLESAdjoint` verified in `TurbulentClosureAdjoint.lean`).
-/

public section
noncomputable section
namespace Papers.arxiv_2312_01929

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix Topology

/-! ### Section 1: Kolmogorov Pushforward Measure Bounds and $L^2(0, 1)$ Membership -/

section RadonNikodymPushforwardRegularity

private theorem isCompact_torusBoxClosure'' :
    IsCompact ((fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi))) :=
  (isCompact_Icc.prod isCompact_Icc).image continuous_vec2Mk

private theorem torusBox_subset_torusBoxClosure'' :
    torusBox ⊆ (fun p : ℝ × ℝ ↦ vec2Mk p.1 p.2) ''
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := fun x hx ↦
  ⟨(x 0, x 1), ⟨Ioo_subset_Icc_self ((mem_torusBox_iff x).mp hx).1,
    Ioo_subset_Icc_self ((mem_torusBox_iff x).mp hx).2⟩, vec2Mk_eta x⟩

private theorem volume_torusBox_ne_top'' : volume torusBox ≠ (∞ : ℝ≥0∞) :=
  ne_top_of_le_ne_top isCompact_torusBoxClosure''.measure_lt_top.ne
    (measure_mono torusBox_subset_torusBoxClosure'')

private theorem measurableSet_torusBox'' : MeasurableSet torusBox := by
  have heq : torusBox = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) ⁻¹' Ioo 0 (2 * Real.pi)) ∩
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) ⁻¹' Ioo 0 (2 * Real.pi)) := by
    ext x; simp [mem_torusBox_iff]
  rw [heq]
  exact (measurableSet_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)

private theorem strainStateMap_kolmogorovVorticity (smax lam t : ℝ) (x : Vec2) :
    strainStateMap smax (kolmogorovVorticity lam) (t, x) =
      (Real.sin (x 0) ^ 2 / smax) * Real.exp (-2 * lam * t) := by
  rw [strainStateMap_def, ← real_inner_self_eq_norm_sq, gradient_kolmogorovVorticity,
    inner_vec2_eq, vec2Mk_apply_zero, vec2Mk_apply_one, mul_zero, add_zero]
  have hexp : Real.exp (-lam * t) * Real.exp (-lam * t) = Real.exp (-2 * lam * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((-Real.exp (-lam * t) * Real.sin (x 0)) * (-Real.exp (-lam * t) * Real.sin (x 0))) / smax
      = ((Real.exp (-lam * t) * Real.exp (-lam * t)) * Real.sin (x 0) ^ 2) / smax := by ring
    _ = (Real.sin (x 0) ^ 2 / smax) * Real.exp (-2 * lam * t) := by rw [hexp]; ring

private theorem continuous_strainStateMap_kolmogorov (smax lam : ℝ) :
    Continuous (strainStateMap smax (kolmogorovVorticity lam)) := by
  rw [show strainStateMap smax (kolmogorovVorticity lam) = fun p : ℝ × Vec2 ↦
      (Real.sin (p.2 0) ^ 2 / smax) * Real.exp (-2 * lam * p.1) from
    funext fun p ↦ strainStateMap_kolmogorovVorticity smax lam p.1 p.2]
  exact (((Real.continuous_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 2)).continuous.comp continuous_snd)).pow 2).div_const smax).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst))

/-- Measure domination of nonnegative Kolmogorov-weighted pushforward measures under
`strainStateMap smax (kolmogorovVorticity lam)` by a finite multiple of Lebesgue measure on
`(0, 1)`. -/
theorem weightedPushforward_le_smul_of_kolmogorov {T lam smax K : ℝ}
    (hlam : 0 < lam) (hsmax : 1 ≤ smax) {u : ℝ × Vec2 → ℝ}
    (hu_meas : Measurable u)
    (hbound : ∀ t ∈ Ioo 0 T, ∀ x ∈ torusBox,
      0 ≤ u (t, x) ∧ u (t, x) ≤ K * strainStateMap smax (kolmogorovVorticity lam) (t, x)) :
    ((spaceTimeTorusMeasure T).withDensity (fun p ↦ ENNReal.ofReal (u p))).map
        (strainStateMap smax (kolmogorovVorticity lam)) ≤
      (volume torusBox * ENNReal.ofReal (K / (2 * lam))) • volume.restrict (Ioo (0 : ℝ) 1) := by
  let tw := kolmogorovVorticity lam
  let σ := strainStateMap smax tw
  have hσ_cont : Continuous σ := continuous_strainStateMap_kolmogorov smax lam
  have hσ_meas : Measurable σ := hσ_cont.measurable
  have hsmax_pos : 0 < smax := zero_lt_one.trans_le hsmax
  have hfin_T : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hfin_X : IsFiniteMeasure (volume.restrict torusBox) :=
    isFiniteMeasure_restrict.2 volume_torusBox_ne_top''
  let _ := hfin_T; let _ := hfin_X
  refine Measure.le_iff.2 fun S hS ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply hσ_meas hS,
    withDensity_apply _ (hσ_meas hS),
    ← lintegral_indicator (hσ_meas hS), spaceTimeTorusMeasure_def,
    MeasureTheory.lintegral_prod_symm' _ (hu_meas.ennreal_ofReal.indicator (hσ_meas hS))]
  have hinner : ∀ x ∈ torusBox,
      ∫⁻ t in Ioo 0 T, (σ ⁻¹' S).indicator (fun p ↦ ENNReal.ofReal (u p)) (t, x) ∂volume ≤
        ENNReal.ofReal (K / (2 * lam)) * volume.restrict (Ioo (0 : ℝ) 1) S := fun x hx ↦ by
    by_cases hsin : Real.sin (x 0) = 0
    · have hzero : ∀ t ∈ Ioo 0 T,
          (σ ⁻¹' S).indicator (fun p ↦ ENNReal.ofReal (u p)) (t, x) = 0 := fun t ht ↦ by
        have hσ0 : strainStateMap smax (kolmogorovVorticity lam) (t, x) = 0 := by
          rw [strainStateMap_kolmogorovVorticity, hsin]; simp
        have hub := hbound t ht x hx
        rw [hσ0, mul_zero] at hub
        have hu0 : u (t, x) = 0 := le_antisymm hub.2 hub.1
        simp [indicator, hu0]
      rw [setLIntegral_congr_fun measurableSet_Ioo hzero, lintegral_zero]
      exact bot_le
    · set c : ℝ := Real.sin (x 0) ^ 2 / smax
      have hc_pos : 0 < c := div_pos (sq_pos_of_ne_zero hsin) hsmax_pos
      have hc_le : c ≤ 1 := (div_le_one hsmax_pos).2 ((Real.sin_sq_le_one (x 0)).trans hsmax)
      let f : ℝ → ℝ := fun t ↦ c * Real.exp (-2 * lam * t)
      let f' : ℝ → ℝ := fun t ↦ -2 * lam * f t
      have hf_anti : AntitoneOn f (Ioo 0 T) := fun t₁ _ t₂ _ ht ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hc_pos.le
      have hf' : ∀ t ∈ Ioo 0 T, HasDerivWithinAt f (f' t) (Ioo 0 T) t := fun t _ ↦ by
        have h1 : HasDerivAt f (f' t) t := by
          convert (((hasDerivAt_id' t).const_mul (-2 * lam)).exp).const_mul c using 1
          dsimp [f, f']; ring
        exact h1.hasDerivWithinAt
      let wI : ℝ → ℝ≥0∞ := (S ∩ Ioo 0 1).indicator (fun _ ↦ ENNReal.ofReal (K / (2 * lam)))
      have hle_pt : ∀ t ∈ Ioo 0 T,
          (σ ⁻¹' S).indicator (fun p ↦ ENNReal.ofReal (u p)) (t, x) ≤
            ENNReal.ofReal (-f' t) * wI (f t) := fun t ht ↦ by
        have hft_eq : f t = σ (t, x) := (strainStateMap_kolmogorovVorticity smax lam t x).symm
        have hft_Ioo : f t ∈ Ioo (0 : ℝ) 1 := by
          refine ⟨mul_pos hc_pos (Real.exp_pos _), ?_⟩
          have hexp_lt : Real.exp (-2 * lam * t) < 1 :=
            Real.exp_lt_one_iff.2 (by nlinarith [ht.1])
          calc c * Real.exp (-2 * lam * t) ≤ 1 * Real.exp (-2 * lam * t) :=
                mul_le_mul_of_nonneg_right hc_le (Real.exp_pos _).le
            _ < 1 := by linarith
        by_cases hmem : σ (t, x) ∈ S
        · dsimp only [wI]
          rw [indicator_of_mem (mem_preimage.mpr hmem),
            indicator_of_mem (⟨hft_eq.symm ▸ hmem, hft_Ioo⟩ : f t ∈ S ∩ Ioo 0 1)]
          have hu_le := (hbound t ht x hx).2
          have hfac : ENNReal.ofReal (K * σ (t, x)) =
              ENNReal.ofReal (-f' t) * ENNReal.ofReal (K / (2 * lam)) := by
            have hneg_f' : 0 ≤ -f' t := by dsimp [f']; nlinarith [hlam, hft_Ioo.1]
            rw [← hft_eq, ← ENNReal.ofReal_mul hneg_f']
            congr 1; dsimp [f']; field_simp [hlam.ne']
          exact (ENNReal.ofReal_le_ofReal hu_le).trans_eq hfac
        · rw [indicator_of_notMem (mem_preimage.not.mpr hmem)]; exact bot_le
      calc ∫⁻ t in Ioo 0 T, (σ ⁻¹' S).indicator (fun p ↦ ENNReal.ofReal (u p)) (t, x) ∂volume
          ≤ ∫⁻ t in Ioo 0 T, ENNReal.ofReal (-f' t) * wI (f t) ∂volume :=
            setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hle_pt)
        _ = ∫⁻ y in f '' Ioo 0 T, wI y ∂volume :=
            (lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioo hf' hf_anti
              wI).symm
        _ ≤ ∫⁻ y, wI y ∂volume := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (K / (2 * lam)) * volume.restrict (Ioo (0 : ℝ) 1) S := by
            dsimp only [wI]
            rw [lintegral_indicator (hS.inter measurableSet_Ioo), setLIntegral_const,
              Measure.restrict_apply hS]
  calc ∫⁻ x in torusBox,
        ∫⁻ t in Ioo 0 T, (σ ⁻¹' S).indicator (fun p ↦ ENNReal.ofReal (u p)) (t, x) ∂volume ∂volume
      ≤ ∫⁻ _ in torusBox,
          ENNReal.ofReal (K / (2 * lam)) * volume.restrict (Ioo (0 : ℝ) 1) S ∂volume :=
        setLIntegral_mono_ae' measurableSet_torusBox'' (Eventually.of_forall hinner)
    _ = (volume torusBox * ENNReal.ofReal (K / (2 * lam))) *
          volume.restrict (Ioo (0 : ℝ) 1) S := by
        rw [setLIntegral_const, mul_assoc]; ring

/-- Absolute continuity of both positive and negative weighted pushforwards together with
$L^2(0, 1)$ membership of `rnDerivPushforwardDensity` under Kolmogorov state-map bounds. -/
theorem weightedPushforwardPosNeg_ac_and_memLp_of_kolmogorov {T lam smax K : ℝ}
    (hlam : 0 < lam) (hsmax : 1 ≤ smax) (hK : 0 ≤ K) {w : ℝ × Vec2 → ℝ}
    (hw_meas : Measurable w)
    (hbound : ∀ t ∈ Ioo 0 T, ∀ x ∈ torusBox,
      |w (t, x)| ≤ K * strainStateMap smax (kolmogorovVorticity lam) (t, x)) :
    weightedPushforwardPos T smax (kolmogorovVorticity lam) w ≪ volume.restrict (Ioo 0 1) ∧
      weightedPushforwardNeg T smax (kolmogorovVorticity lam) w ≪ volume.restrict (Ioo 0 1) ∧
      MemLp (rnDerivPushforwardDensity T smax (kolmogorovVorticity lam) w) 2
        (volume.restrict (Ioo 0 1)) := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let C : ℝ≥0∞ := volume torusBox * ENNReal.ofReal (K / (2 * lam))
  have hC_ne_top : C ≠ ⊤ := ENNReal.mul_ne_top volume_torusBox_ne_top'' ENNReal.ofReal_ne_top
  have hσ_nn : ∀ t x, 0 ≤ strainStateMap smax (kolmogorovVorticity lam) (t, x) := fun t x ↦ by
    rw [strainStateMap_kolmogorovVorticity]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (zero_lt_one.trans_le hsmax).le) (Real.exp_pos _).le
  have hpos_le : weightedPushforwardPos T smax (kolmogorovVorticity lam) w ≤ C • ν := by
    rw [weightedPushforwardPos_def]
    exact weightedPushforward_le_smul_of_kolmogorov hlam hsmax
      (hw_meas.max measurable_const) fun t ht x hx ↦
      ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hbound t ht x hx))
        (mul_nonneg hK (hσ_nn t x))⟩
  have hneg_le : weightedPushforwardNeg T smax (kolmogorovVorticity lam) w ≤ C • ν := by
    rw [weightedPushforwardNeg_def]
    exact weightedPushforward_le_smul_of_kolmogorov hlam hsmax
      (hw_meas.neg.max measurable_const) fun t ht x hx ↦
      ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hbound t ht x hx))
        (mul_nonneg hK (hσ_nn t x))⟩
  have hrn_le : ∀ {μ : Measure ℝ}, μ ≤ C • ν →
      (fun σ ↦ (μ.rnDeriv ν σ).toReal) ≤ᵐ[ν] fun _ ↦ C.toReal := fun {μ} hle ↦ by
    have hae : μ.rnDeriv ν ≤ᵐ[ν] fun _ ↦ C := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv μ ν)
        fun s hs _ ↦ ?_
      calc ∫⁻ σ in s, μ.rnDeriv ν σ ∂ν ≤ μ s := Measure.setLIntegral_rnDeriv_le s
        _ ≤ (C • ν) s := Measure.le_iff.1 hle s hs
        _ = C * ν s := by rw [smul_apply, smul_eq_mul]
        _ = ∫⁻ _ in s, C ∂ν := by rw [setLIntegral_const]
    exact hae.mono fun σ hσ ↦ ENNReal.toReal_mono hC_ne_top hσ
  have hpos_ae := hrn_le hpos_le
  have hneg_ae := hrn_le hneg_le
  have hfin_ν : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  let _ := hfin_ν
  have hmeas_d : Measurable (rnDerivPushforwardDensity T smax (kolmogorovVorticity lam) w) := by
    rw [show rnDerivPushforwardDensity T smax (kolmogorovVorticity lam) w = fun σ ↦
        ((weightedPushforwardPos T smax (kolmogorovVorticity lam) w).rnDeriv ν σ).toReal -
          ((weightedPushforwardNeg T smax (kolmogorovVorticity lam) w).rnDeriv ν σ).toReal from
      funext (rnDerivPushforwardDensity_def T smax (kolmogorovVorticity lam) w)]
    exact (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hbdd : ∀ᵐ σ ∂ν,
      rnDerivPushforwardDensity T smax (kolmogorovVorticity lam) w σ ∈
        Icc (-C.toReal) C.toReal := by
    filter_upwards [hpos_ae, hneg_ae] with σ hp hn
    rw [rnDerivPushforwardDensity_def]
    exact ⟨by linarith [ENNReal.toReal_nonneg (a := (weightedPushforwardPos T smax
        (kolmogorovVorticity lam) w).rnDeriv ν σ)],
      by linarith [ENNReal.toReal_nonneg (a := (weightedPushforwardNeg T smax
        (kolmogorovVorticity lam) w).rnDeriv ν σ)]⟩
  exact ⟨Measure.absolutelyContinuous_of_le_smul hpos_le,
    Measure.absolutelyContinuous_of_le_smul hneg_le,
    memLp_of_bounded hbdd hmeas_d.aestronglyMeasurable 2⟩

end RadonNikodymPushforwardRegularity

/-! ### Section 2: Non-Degenerate Analytic 2D LES Closure Control Witness -/

section AnalyticClosureWitness

private def witnessAJ (t : ℝ) : ℝ :=
  (Real.pi ^ 2 / 8) * (Real.exp (-6 * t) - Real.exp (2 * t - 8))

private def witnessAE (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Real.exp (-2 * t) - Real.exp (2 * t - 4))

private theorem hasDerivAt_witnessAJ (t : ℝ) :
    HasDerivAt witnessAJ
      ((Real.pi ^ 2 / 8) * (-6 * Real.exp (-6 * t) - 2 * Real.exp (2 * t - 8))) t := by
  have h1 := ((hasDerivAt_id t).const_mul (-6 : ℝ)).exp
  have h2 := (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (8 : ℝ)).exp
  refine ((h1.sub h2).const_mul (Real.pi ^ 2 / 8)).congr_deriv ?_
  dsimp [witnessAJ]; ring

private theorem hasDerivAt_witnessAE (t : ℝ) :
    HasDerivAt witnessAE
      ((1 / 4 : ℝ) * (-2 * Real.exp (-2 * t) - 2 * Real.exp (2 * t - 4))) t := by
  have h1 := ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have h2 := (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (4 : ℝ)).exp
  refine ((h1.sub h2).const_mul (1 / 4 : ℝ)).congr_deriv ?_
  dsimp [witnessAE]; ring

private theorem witnessAJ_nonneg {t : ℝ} (ht : t ≤ 1) : 0 ≤ witnessAJ t := by
  dsimp [witnessAJ]
  exact mul_nonneg (by positivity) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

private theorem witnessAE_nonneg {t : ℝ} (ht : t ≤ 1) : 0 ≤ witnessAE t := by
  dsimp [witnessAE]
  exact mul_nonneg (by norm_num) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

private theorem witnessAJ_eq_ratio_witnessAE (t : ℝ) :
    witnessAJ t = (Real.pi ^ 2 / 2) * Real.exp (-4 * t) *
      (1 + Real.exp (4 * t - 4)) * witnessAE t := by
  dsimp [witnessAJ, witnessAE]
  have e1 : Real.exp (-4 * t) * Real.exp (-2 * t) = Real.exp (-6 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-4 * t) * Real.exp (4 * t - 4) * Real.exp (-2 * t) =
      Real.exp (-2 * t - 4) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-4 * t) * Real.exp (2 * t - 4) = Real.exp (-2 * t - 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have e4 : Real.exp (-4 * t) * Real.exp (4 * t - 4) * Real.exp (2 * t - 4) =
      Real.exp (2 * t - 8) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (Real.pi ^ 2 / 8) * (Real.exp (-6 * t) - Real.exp (2 * t - 8))
      = (Real.pi ^ 2 / 8) * ((Real.exp (-4 * t) * Real.exp (-2 * t) -
          Real.exp (-4 * t) * Real.exp (2 * t - 4)) +
          (Real.exp (-4 * t) * Real.exp (4 * t - 4) * Real.exp (-2 * t) -
            Real.exp (-4 * t) * Real.exp (4 * t - 4) * Real.exp (2 * t - 4))) := by
        rw [e1, e2, e3, e4]; ring
    _ = (Real.pi ^ 2 / 2) * Real.exp (-4 * t) * (1 + Real.exp (4 * t - 4)) *
          ((1 / 4 : ℝ) * (Real.exp (-2 * t) - Real.exp (2 * t - 4))) := by ring

private theorem gradient_cosMode_x0 (c : ℝ) (x : Vec2) :
    ∇ (fun y : Vec2 ↦ c * Real.cos (y 0)) x = vec2Mk (-c * Real.sin (x 0)) 0 := by
  have hcos : HasFDerivAt (fun y : Vec2 ↦ c * Real.cos (y 0))
      ((c * (-Real.sin (x 0))) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    simpa [Function.comp_def, smul_smul] using ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul c
  have h0 : ∇ (fun y : Vec2 ↦ c * Real.cos (y 0)) x 0 = -c * Real.sin (x 0) := by
    have h : ⟪∇ (fun y : Vec2 ↦ c * Real.cos (y 0)) x, EuclideanSpace.single 0 1⟫_ℝ =
        fderiv ℝ (fun y : Vec2 ↦ c * Real.cos (y 0)) x (EuclideanSpace.single 0 1) := by
      simp [gradient]
    rw [inner_vec2_eq, hcos.fderiv] at h; simpa [mul_comm] using h
  have h1 : ∇ (fun y : Vec2 ↦ c * Real.cos (y 0)) x 1 = 0 := by
    have h : ⟪∇ (fun y : Vec2 ↦ c * Real.cos (y 0)) x, EuclideanSpace.single 1 1⟫_ℝ =
        fderiv ℝ (fun y : Vec2 ↦ c * Real.cos (y 0)) x (EuclideanSpace.single 1 1) := by
      simp [gradient]
    rw [inner_vec2_eq, hcos.fderiv] at h; simpa using h
  rw [← vec2Mk_eta (∇ (fun y : Vec2 ↦ c * Real.cos (y 0)) x), h0, h1]

private theorem laplacian_cosMode_x0 (c : ℝ) (x : Vec2) :
    Δ (fun y : Vec2 ↦ c * Real.cos (y 0)) x = -(c * Real.cos (x 0)) := by
  have hcd2 : ContDiff ℝ 2 (fun y : Vec2 ↦ c * Real.cos (y 0)) :=
    (contDiff_const.mul (Real.contDiff_cos.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).of_le le_top
  have hg : ContDiff ℝ 1 (∇ (fun y : Vec2 ↦ c * Real.cos (y 0))) :=
    (InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp (hcd2.fderiv_right (by norm_num))
  rw [← pointwiseDiv_gradient_eq_laplacian hcd2 x,
    pointwiseDiv_vec2_eq (hg.differentiable one_ne_zero x),
    show (fun y ↦ ∇ (fun z : Vec2 ↦ c * Real.cos (z 0)) y 0) = fun y ↦ -c * Real.sin (y 0) from
      funext fun y ↦ by rw [gradient_cosMode_x0, vec2Mk_apply_zero],
    show (fun y ↦ ∇ (fun z : Vec2 ↦ c * Real.cos (z 0)) y 1) = fun _ ↦ 0 from
      funext fun y ↦ by rw [gradient_cosMode_x0, vec2Mk_apply_one]]
  have hsin : HasFDerivAt (fun y : Vec2 ↦ Real.sin (y 0))
      ((Real.cos (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [(hsin.const_mul (-c)).fderiv]; simp

private theorem perpGrad_cosMode_x0 (c : ℝ) (x : Vec2) :
    perpGrad (fun y : Vec2 ↦ c * Real.cos (y 0)) x = vec2Mk 0 (c * Real.sin (x 0)) := by
  have hcos : HasFDerivAt (fun y : Vec2 ↦ c * Real.cos (y 0))
      ((c * (-Real.sin (x 0))) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    simpa [Function.comp_def, smul_smul] using ((Real.hasDerivAt_cos (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).const_mul c
  rw [perpGrad_def, hcos.fderiv, ← vec2Mk_eta (vec2Mk _ _)]
  ext i; fin_cases i <;> simp [vec2Mk_apply_zero, vec2Mk_apply_one]

private theorem inner_perpGrad_gradient_cosMode_x0 (c₁ c₂ : ℝ) (x : Vec2) :
    ⟪perpGrad (fun y : Vec2 ↦ c₁ * Real.cos (y 0)) x,
      ∇ (fun y : Vec2 ↦ c₂ * Real.cos (y 0)) x⟫_ℝ = 0 := by
  rw [perpGrad_cosMode_x0, gradient_cosMode_x0, inner_vec2_eq, vec2Mk_apply_zero,
    vec2Mk_apply_one, vec2Mk_apply_zero, vec2Mk_apply_one]; ring

private theorem perpDiv_cosMode_mul_gradient_x0 (c₁ c₂ : ℝ) (x : Vec2) :
    perpDiv (fun y : Vec2 ↦ (c₁ * Real.cos (y 0)) • ∇ (fun z : Vec2 ↦ c₂ * Real.cos (z 0)) y) x =
      0 := by
  let V : Vec2 → Vec2 := fun y ↦
    (c₁ * Real.cos (y 0)) • ∇ (fun z : Vec2 ↦ c₂ * Real.cos (z 0)) y
  have hV0 : (fun y : Vec2 ↦ V y 0) = fun y ↦ (-c₁ * c₂) * (Real.cos (y 0) * Real.sin (y 0)) :=
    funext fun y ↦ by
      simp only [V, PiLp.smul_apply, smul_eq_mul, gradient_cosMode_x0, vec2Mk_apply_zero]; ring
  have hV1 : (fun y : Vec2 ↦ V y 1) = fun _ ↦ 0 := funext fun y ↦ by
    simp [V, gradient_cosMode_x0, vec2Mk_apply_one]
  have hcs : HasFDerivAt (fun y : Vec2 ↦ (-c₁ * c₂) * (Real.cos (y 0) * Real.sin (y 0)))
      (((-c₁ * c₂) * (-Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x := by
    have hcs0 : HasDerivAt (fun s : ℝ ↦ (-c₁ * c₂) * (Real.cos s * Real.sin s))
        ((-c₁ * c₂) * (-Real.sin (x 0) ^ 2 + Real.cos (x 0) ^ 2)) (x 0) := by
      refine (((Real.hasDerivAt_cos (x 0)).mul (Real.hasDerivAt_sin (x 0))).const_mul
        (-c₁ * c₂)).congr_deriv ?_
      ring
    simpa [Function.comp_def] using
      hcs0.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  rw [perpDiv_def, hV0, hV1, hcs.fderiv, fderiv_fun_const]; simp

private theorem eddyFluxLinearized_constPhi_one (c₁ c₂ : ℝ) (y : Vec2) :
    eddyFluxLinearized (1 / 2) 0 1 2 (fun _ ↦ 1) (fun _ ↦ 0)
        (∇ (fun z : Vec2 ↦ c₁ * Real.cos (z 0)) y)
        (∇ (fun z : Vec2 ↦ c₂ * Real.cos (z 0)) y) =
      (3 / 2 : ℝ) • ∇ (fun z : Vec2 ↦ c₂ * Real.cos (z 0)) y := by
  simp only [eddyFluxLinearized_def, eddyViscosityDerivS_def, eddyViscosity_def,
    eddyViscosityBase_def]
  norm_num

private theorem solvesLESAdjoint_cosMode_witness {a a' Wcoeff : ℝ → ℝ}
    (ha_cd : ContDiff ℝ 1 a) (ha_deriv : ∀ t : ℝ, HasDerivAt a (a' t) t) (ha1 : a 1 = 0)
    (hode : ∀ t ∈ Ioc (0 : ℝ) 1, -a' t + 2 * a t = Wcoeff t) :
    SolvesLESAdjoint 1 (1 / 2) (1 / 2) 0 1 2 (fun _ ↦ 1) (fun _ ↦ 0)
      (kolmogorovVorticity 2) (kolmogorovVorticity 2)
      (fun t x ↦ Wcoeff t * Real.cos (x 0))
      (fun t x ↦ a t * Real.cos (x 0)) (fun _ _ ↦ 0) := by
  rw [solvesLESAdjoint_def]
  have hcos_cd : ContDiff ℝ 2 (fun x : Vec2 ↦ Real.cos (x 0)) :=
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).of_le le_top
  refine ⟨zero_lt_one, by norm_num, fun t _ ↦ ⟨contDiff_const.mul hcos_cd, contDiff_const,
      (isDoublyTwoPiPeriodic_def _).mpr ⟨fun x ↦ by simp [Real.cos_add_two_pi], fun x ↦ by simp⟩,
      (isDoublyTwoPiPeriodic_def _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    fun x ↦ (ha_cd.mul contDiff_const).contDiffOn, fun t ht x ↦ ⟨?_, ?_⟩,
    fun x ↦ by simp [ha1]⟩
  · have htw_fun : kolmogorovVorticity 2 t = fun z ↦ Real.exp (-2 * t) * Real.cos (z 0) :=
      funext fun z ↦ kolmogorovVorticity_def 2 t z
    have hdw : derivWithin (fun s ↦ a s * Real.cos (x 0)) (Icc 0 1) t = a' t * Real.cos (x 0) :=
      ((ha_deriv t).mul_const _).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (Ioc_subset_Icc_self ht))
    have hdiv : TauCeti.PDE.pointwiseDiv (fun y ↦ eddyFluxLinearized (1 / 2) 0 1 2
        (fun _ ↦ 1) (fun _ ↦ 0) (∇ (kolmogorovVorticity 2 t) y)
        (∇ (fun z ↦ a t * Real.cos (z 0)) y)) x = -(3 / 2 : ℝ) * (a t * Real.cos (x 0)) := by
      rw [show (fun y ↦ eddyFluxLinearized (1 / 2) 0 1 2 (fun _ ↦ 1) (fun _ ↦ 0)
          (∇ (kolmogorovVorticity 2 t) y) (∇ (fun z ↦ a t * Real.cos (z 0)) y)) =
          fun y ↦ (3 / 2 : ℝ) • ∇ (fun z ↦ a t * Real.cos (z 0)) y from funext fun y ↦ by
        rw [htw_fun]; exact eddyFluxLinearized_constPhi_one _ _ y,
        (pointwiseDiv_const_smul_gradient (contDiff_const.mul hcos_cd) (3 / 2 : ℝ) x).2,
        laplacian_cosMode_x0]
      ring
    have hpg :
        ⟪perpGrad (kolmogorovVorticity 2 t) x, ∇ (fun z ↦ a t * Real.cos (z 0)) x⟫_ℝ = 0 := by
      rw [htw_fun]; exact inner_perpGrad_gradient_cosMode_x0 _ (a t) x
    rw [lesAdjointOp1_def, hdw, hpg, hdiv]
    have hode_t := hode t ht
    linear_combination Real.cos (x 0) * hode_t
  · have htw_fun : kolmogorovVorticity 2 t = fun z ↦ Real.exp (-2 * t) * Real.cos (z 0) :=
      funext fun z ↦ kolmogorovVorticity_def 2 t z
    have hpd : perpDiv (fun y ↦ (a t * Real.cos (y 0)) • ∇ (kolmogorovVorticity 2 t) y) x = 0 := by
      rw [htw_fun]; exact perpDiv_cosMode_mul_gradient_x0 (a t) _ x
    rw [lesAdjointOp2_def, show (Δ (fun _ : Vec2 ↦ (0 : ℝ)) x) = 0 by simp, hpd, sub_zero]

private theorem exp_sub_linear_bound {ε t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |Real.exp (-ε * t) - (1 - ε * t)| ≤
      if |ε| ≤ 1 / 2 then 2 * ε ^ 2 else Real.exp |ε| + 1 + |ε| := by
  have h1 : 0 ≤ Real.exp (-ε * t) - (1 - ε * t) := by
    linarith [Real.add_one_le_exp (-ε * t)]
  rw [abs_of_nonneg h1]
  by_cases hε : |ε| ≤ 1 / 2
  · simp only [hε, ↓reduceIte]
    set y : ℝ := -ε * t
    have hyt : |y| ≤ |ε| := by
      rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_right (abs_nonneg _) ht.2
    have hy : |y| ≤ 1 / 2 := hyt.trans hε
    have hpos : 0 < 1 - y := by linarith [(abs_le.1 hy).2]
    have hexp_inv : Real.exp y ≤ (1 - y)⁻¹ := by
      rw [← inv_inv (Real.exp y), ← Real.exp_neg]
      exact inv_anti₀ hpos (by linarith [Real.add_one_le_exp (-y)])
    have hgap : (1 - y)⁻¹ - (1 + y) ≤ 2 * y ^ 2 := by
      have hdiff : (1 - y)⁻¹ - (1 + y) = y ^ 2 * (1 - y)⁻¹ := by
        field_simp [hpos.ne']; ring
      rw [hdiff]
      have hinv2 : (1 - y)⁻¹ ≤ 2 := (inv_le_comm₀ hpos two_pos).2 (by linarith [(abs_le.1 hy).2])
      nlinarith [sq_nonneg y]
    have hy2 : y ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs y, ← sq_abs ε]; exact pow_le_pow_left₀ (abs_nonneg _) hyt 2
    linarith
  · simp only [hε, ↓reduceIte]
    have hle : -ε * t ≤ |ε| := by
      calc -ε * t ≤ |-ε * t| := le_abs_self _
        _ = |ε| * t := by rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
        _ ≤ |ε| := mul_le_of_le_one_right (abs_nonneg _) ht.2
    have hle2 : ε * t ≤ |ε| := by
      calc ε * t ≤ |ε * t| := le_abs_self _
        _ = |ε| * t := by rw [abs_mul, abs_of_nonneg ht.1]
        _ ≤ |ε| := mul_le_of_le_one_right (abs_nonneg _) ht.2
    linarith [Real.exp_le_exp.2 hle]

private theorem bump_mem_closureControlSubmodule :
    let b : ContDiffBump (0.45 : ℝ) := ⟨0.02, 0.04, by norm_num, by norm_num⟩
    (b : ℝ → ℝ) ∈ closureControlSubmodule := by
  intro b
  have hz0 : (b : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
    filter_upwards [IsOpen.mem_nhds isOpen_Iio (by norm_num : (0 : ℝ) ∈ Iio 0.41)] with σ hσ
    exact b.zero_of_le_dist (by
      dsimp [b]; rw [Real.dist_eq, abs_of_neg (by linarith [mem_Iio.1 hσ])]
      linarith [mem_Iio.1 hσ])
  have hz1 : (b : ℝ → ℝ) =ᶠ[𝓝 1] 0 := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi (by norm_num : (1 : ℝ) ∈ Ioi 0.49)] with σ hσ
    exact b.zero_of_le_dist (by
      dsimp [b]; rw [Real.dist_eq, abs_of_pos (by linarith [mem_Ioi.1 hσ])]
      linarith [mem_Ioi.1 hσ])
  have hs := uniqueDiffOn_Icc zero_lt_one
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcd : ContDiff ℝ 3 (b : ℝ → ℝ) := b.contDiff
  rw [mem_closureControlSubmodule_iff, isClosureControl_def]
  refine ⟨hcd.contDiffOn, ?_, ?_, ?_, ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs (hcd.contDiffAt.of_le (by norm_num)) h0,
      hz0.iteratedDeriv_eq 1]; simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs (hcd.contDiffAt.of_le (by norm_num)) h1,
      hz1.iteratedDeriv_eq 1]; simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs hcd.contDiffAt h0, hz0.iteratedDeriv_eq 3]; simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv hs hcd.contDiffAt h1, hz1.iteratedDeriv_eq 3]; simp

private theorem torusIntegral_sin_x0_sq_pos :
    0 < torusIntegral (fun x : Vec2 ↦ Real.sin (x 0) ^ 2) := by
  have hin_nonneg : ∀ x₀ : ℝ, 0 ≤ ∫ x₁ in (0 : ℝ)..(2 * Real.pi),
      Real.sin (vec2Mk x₀ x₁ 0) ^ 2 := fun x₀ ↦
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hc_out : ContinuousOn (fun x₀ : ℝ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi),
      Real.sin (vec2Mk x₀ x₁ 0) ^ 2) (Icc 0 (2 * Real.pi)) := by
    have heq : (fun x₀ : ℝ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi), Real.sin (vec2Mk x₀ x₁ 0) ^ 2) =
        fun x₀ ↦ (2 * Real.pi) * Real.sin x₀ ^ 2 := funext fun x₀ ↦ by
      simp_rw [vec2Mk_apply_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [heq]; exact (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn
  have hmid : 0 < ∫ x₁ in (0 : ℝ)..(2 * Real.pi), Real.sin (vec2Mk (Real.pi / 2) x₁ 0) ^ 2 := by
    simp_rw [vec2Mk_apply_zero, Real.sin_pi_div_two, one_pow, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    exact Real.two_pi_pos
  rw [torusIntegral_def]
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
      continuousOn_const hc_out (fun x₀ _ ↦ hin_nonneg x₀)
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hmid⟩

private theorem spaceTimeTorus_integral_pos_of_nonneg {f : ℝ → Vec2 → ℝ}
    (hf_cont : ContinuousOn (Function.uncurry f) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hf_nn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Vec2, 0 ≤ f t x)
    {t₀ : ℝ} {x₀ : Vec2} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hx₀ : x₀ ∈ torusBox)
    (hpos : 0 < f t₀ x₀) :
    0 < ∫ p, Function.uncurry f p ∂spaceTimeTorusMeasure 1 := by
  have hint := integrable_spaceTimeTorus_of_continuousOn hf_cont
  rw [integral_spaceTimeTorus_eq_iterated zero_le_one hint]
  have hc_slice : Continuous (fun p : ℝ × ℝ ↦ f t₀ (vec2Mk p.1 p.2)) :=
    hf_cont.comp_continuous (continuous_const.prodMk continuous_vec2Mk) fun _ ↦ ⟨ht₀, trivial⟩
  have hc_x0 : Continuous (fun r₀ : ℝ ↦ ∫ r₁ in (0 : ℝ)..(2 * Real.pi),
      f t₀ (vec2Mk r₀ r₁)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc_slice 0 (2 * Real.pi)
  have hc_t : ContinuousOn (fun t : ℝ ↦ torusIntegral (fun x ↦ Function.uncurry f (t, x)))
      (Icc 0 1) := by
    let p2 : ℝ → ℝ := fun s ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le s : ℝ)
    have hp2 : Continuous p2 := continuous_subtype_val.comp continuous_projIcc
    let G : (Icc (0 : ℝ) 1 × ℝ) × ℝ → ℝ := fun q ↦ f q.1.1.1 (vec2Mk (p2 q.1.2) (p2 q.2))
    have hG : Continuous G :=
      hf_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst.fst).prodMk
        (continuous_vec2Mk.comp ((hp2.comp continuous_fst.snd).prodMk (hp2.comp continuous_snd))))
        fun q ↦ ⟨q.1.1.2, trivial⟩
    have h1 : Continuous fun p : Icc (0 : ℝ) 1 × ℝ ↦
        ∫ r₁ in (0 : ℝ)..(2 * Real.pi), G (p, r₁) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (p : Icc (0 : ℝ) 1 × ℝ) r₁ ↦ G (p, r₁)) hG 0 (2 * Real.pi)
    have h2 : Continuous fun t : Icc (0 : ℝ) 1 ↦
        ∫ r₀ in (0 : ℝ)..(2 * Real.pi), ∫ r₁ in (0 : ℝ)..(2 * Real.pi), G ((t, r₀), r₁) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (t : Icc (0 : ℝ) 1) r₀ ↦ ∫ r₁ in (0 : ℝ)..(2 * Real.pi), G ((t, r₀), r₁))
        h1 0 (2 * Real.pi)
    refine (h2.comp (continuous_projIcc (h := zero_le_one))).continuousOn.congr fun t ht ↦ ?_
    simp only [Function.comp_apply, Function.uncurry_apply_pair, torusIntegral_def,
      projIcc_of_mem zero_le_one ht]
    refine intervalIntegral.integral_congr fun r₀ hr₀ ↦ intervalIntegral.integral_congr
      fun r₁ hr₁ ↦ ?_
    rw [uIcc_of_le Real.two_pi_pos.le] at hr₀ hr₁
    simp [G, p2, projIcc_of_mem Real.two_pi_pos.le hr₀, projIcc_of_mem Real.two_pi_pos.le hr₁]
  have htor_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ torusIntegral (fun x ↦ Function.uncurry f (t, x)) :=
    fun t ht ↦ by
      rw [torusIntegral_def]
      exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun r₀ _ ↦
        intervalIntegral.integral_nonneg Real.two_pi_pos.le fun r₁ _ ↦ hf_nn t ht _
  have hinner_x1 : 0 < ∫ r₁ in (0 : ℝ)..(2 * Real.pi), f t₀ (vec2Mk (x₀ 0) r₁) := by
    have hc1 : ContinuousOn (fun r₁ ↦ f t₀ (vec2Mk (x₀ 0) r₁)) (Icc 0 (2 * Real.pi)) :=
      (hc_slice.comp (continuous_const.prodMk continuous_id)).continuousOn
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
        continuousOn_const hc1 (fun _ _ ↦ hf_nn t₀ ht₀ _)
        ⟨x₀ 1, Ioo_subset_Icc_self ((mem_torusBox_iff x₀).1 hx₀).2, by simpa [vec2Mk_eta]⟩
  have hinner_x0 : 0 < torusIntegral (fun x ↦ Function.uncurry f (t₀, x)) := by
    rw [torusIntegral_def]
    simp only [Function.uncurry_apply_pair]
    simpa only [intervalIntegral.integral_zero] using
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.two_pi_pos
        continuousOn_const hc_x0.continuousOn
        (fun _ _ ↦ intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ hf_nn t₀ ht₀ _)
        ⟨x₀ 0, Ioo_subset_Icc_self ((mem_torusBox_iff x₀).1 hx₀).1, hinner_x1⟩
  simpa only [intervalIntegral.integral_zero] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      continuousOn_const hc_t (fun t ht ↦ htor_nn t (Ioc_subset_Icc_self ht))
      ⟨t₀, ht₀, hinner_x0⟩

private def witnessPhi : ℝ → ℝ := fun _ ↦ 1
private def witnessPhi' : ℝ → ℝ := fun _ ↦ 0
private def witnessDPhi : ℝ → ℝ := fun _ ↦ 1
private def witnessPtarget : ℝ → ℝ := fun _ ↦ 0
private def witnessTwSol (ψ : ℝ → ℝ) : ℝ → Vec2 → ℝ := kolmogorovVorticity (1 + ψ 0)
private def witnessTw : ℝ → Vec2 → ℝ := witnessTwSol witnessPhi
private def witnessA' (t : ℝ) : ℝ := -t * Real.exp (-2 * t)
private def witnessDA' (t : ℝ) : ℝ := (-1 + 2 * t) * Real.exp (-2 * t)
private def witnessTw' (t : ℝ) (x : Vec2) : ℝ := witnessA' t * Real.cos (x 0)
private def witnessTwStar (t : ℝ) (x : Vec2) : ℝ := witnessAJ t * Real.cos (x 0)
private def witnessTbwStar (t : ℝ) (x : Vec2) : ℝ := witnessAE t * Real.cos (x 0)

private def witnessWJ (p : ℝ × Vec2) : ℝ :=
  -(eddyViscosityBase 0 1 (‖∇ (witnessTw p.1) p.2‖ ^ 2) *
    ⟪∇ (witnessTw p.1) p.2, ∇ (witnessTwStar p.1) p.2⟫_ℝ)

private def witnessWE (p : ℝ × Vec2) : ℝ :=
  -(eddyViscosityBase 0 1 (‖∇ (witnessTw p.1) p.2‖ ^ 2) *
    ⟪∇ (witnessTw p.1) p.2, ∇ (witnessTbwStar p.1) p.2⟫_ℝ)

private theorem cosModeX0_contDiff : ContDiff ℝ 2 (fun x : Vec2 ↦ Real.cos (x 0)) :=
  (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).of_le le_top

private theorem witnessTw_eq_kolmogorov : witnessTw = kolmogorovVorticity 2 := by
  ext t x; simp only [witnessTw, witnessTwSol, witnessPhi]; norm_num

private theorem witnessTw_reg : ∀ t ∈ Icc (0 : ℝ) 1,
    ContDiff ℝ 2 (witnessTw t) ∧ ContDiff ℝ 2 (witnessTw t) ∧
      IsDoublyTwoPiPeriodic (witnessTw t) ∧ IsDoublyTwoPiPeriodic (witnessTw t) := fun t _ ↦ by
  rw [witnessTw_eq_kolmogorov]
  exact ⟨(contDiff_kolmogorovVorticity 2 t).of_le le_top,
    (contDiff_kolmogorovVorticity 2 t).of_le le_top,
    isDoublyTwoPiPeriodic_kolmogorovVorticity 2 t,
    isDoublyTwoPiPeriodic_kolmogorovVorticity 2 t⟩

private theorem witnessA'_contDiff : ContDiff ℝ 1 witnessA' :=
  (contDiff_id.neg.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).of_le le_top

private theorem hasDerivAt_witnessA' (t : ℝ) : HasDerivAt witnessA' (witnessDA' t) t := by
  have hd := (hasDerivAt_id t).neg.mul (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp)
  refine hd.congr_deriv ?_
  dsimp [witnessA', witnessDA']; ring

private theorem witnessAJ_contDiff : ContDiff ℝ 1 witnessAJ :=
  (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))).of_le
    le_top

private theorem witnessAE_contDiff : ContDiff ℝ 1 witnessAE :=
  (contDiff_const.mul ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))).of_le
    le_top

private theorem witnessTw_les :
    SolvesUnfilteredLES2D 1 (1 / 2) (1 / 2) 0 1 2 (fun _ ↦ 0)
      (fun x ↦ Real.cos (x 0)) witnessPhi witnessTw witnessTw := by
  have h0 := solvesUnfilteredLES2D_kolmogorovVorticity (T := 1) (smax := 2)
    zero_lt_one (by norm_num) (1 / 2) (1 / 2) 1 1
  dsimp only at h0
  rw [show (1 / 2 : ℝ) + 1 * 1 + 1 / 2 = 2 by norm_num,
    show (fun _ : ℝ ↦ (1 : ℝ)) = witnessPhi from rfl, ← witnessTw_eq_kolmogorov] at h0
  exact h0

private theorem witnessTw_pert :
    SolvesLESPerturbation 1 (1 / 2) (1 / 2) 0 1 2 witnessPhi witnessPhi' witnessDPhi
      witnessTw witnessTw witnessTw' witnessTw' := by
  rw [solvesLESPerturbation_def]
  refine ⟨zero_lt_one, by norm_num, fun t _ ↦ ⟨contDiff_const.mul cosModeX0_contDiff,
      contDiff_const.mul cosModeX0_contDiff,
      (isDoublyTwoPiPeriodic_def _).mpr ⟨fun x ↦ by simp [witnessTw', Real.cos_add_two_pi],
        fun x ↦ by simp [witnessTw']⟩,
      (isDoublyTwoPiPeriodic_def _).mpr ⟨fun x ↦ by simp [witnessTw', Real.cos_add_two_pi],
        fun x ↦ by simp [witnessTw']⟩⟩,
    fun x ↦ (witnessA'_contDiff.mul contDiff_const).contDiffOn,
    fun t ht ↦ by
      rw [show (fun y : Vec2 ↦ (eddyViscosityBase 0 1 (‖∇ (witnessTw t) y‖ ^ 2) *
          witnessDPhi (‖∇ (witnessTw t) y‖ ^ 2 / 2)) • ∇ (witnessTw t) y) =
          fun y ↦ ∇ (witnessTw t) y from funext fun y ↦ by
        simp_rw [witnessDPhi, eddyViscosityBase_def]; simp]
      exact (InnerProductSpace.toDual ℝ Vec2).symm.contDiff.comp
        ((witnessTw_reg t (Ioc_subset_Icc_self ht)).1.fderiv_right (by norm_num)),
    fun t ht x ↦ ⟨?_, ?_⟩, fun x ↦ by simp [witnessTw', witnessA']⟩
  · have htw_fun : witnessTw t = fun z ↦ Real.exp (-2 * t) * Real.cos (z 0) :=
      funext fun z ↦ by rw [witnessTw_eq_kolmogorov, kolmogorovVorticity_def]
    have hdw : derivWithin (fun s ↦ witnessTw' s x) (Icc 0 1) t =
        witnessDA' t * Real.cos (x 0) :=
      ((hasDerivAt_witnessA' t).mul_const _).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (Ioc_subset_Icc_self ht))
    have hpg1 : ⟪perpGrad (witnessTw' t) x, ∇ (witnessTw t) x⟫_ℝ = 0 := by
      rw [htw_fun]; exact inner_perpGrad_gradient_cosMode_x0 (witnessA' t) (Real.exp (-2 * t)) x
    have hpg2 : ⟪perpGrad (witnessTw t) x, ∇ (witnessTw' t) x⟫_ℝ = 0 := by
      rw [htw_fun]; exact inner_perpGrad_gradient_cosMode_x0 (Real.exp (-2 * t)) (witnessA' t) x
    have hdivL : TauCeti.PDE.pointwiseDiv (fun y ↦ eddyFluxLinearized (1 / 2) 0 1 2
        witnessPhi witnessPhi' (∇ (witnessTw t) y) (∇ (witnessTw' t) y)) x =
        -(3 / 2 : ℝ) * witnessTw' t x := by
      rw [show (fun y ↦ eddyFluxLinearized (1 / 2) 0 1 2 witnessPhi witnessPhi'
            (∇ (witnessTw t) y) (∇ (witnessTw' t) y)) =
          fun y ↦ (3 / 2 : ℝ) • ∇ (witnessTw' t) y from funext fun y ↦ by
        rw [htw_fun]; exact eddyFluxLinearized_constPhi_one _ _ y,
        (pointwiseDiv_const_smul_gradient (u := witnessTw' t)
          (contDiff_const.mul cosModeX0_contDiff) (3 / 2 : ℝ) x).2,
        show witnessTw' t = fun z ↦ witnessA' t * Real.cos (z 0) from rfl, laplacian_cosMode_x0]
      ring
    have hdivR : TauCeti.PDE.pointwiseDiv (fun y ↦ (eddyViscosityBase 0 1
        (‖∇ (witnessTw t) y‖ ^ 2) * witnessDPhi (‖∇ (witnessTw t) y‖ ^ 2 / 2)) •
        ∇ (witnessTw t) y) x = -witnessTw t x := by
      rw [show (fun y : Vec2 ↦ (eddyViscosityBase 0 1 (‖∇ (witnessTw t) y‖ ^ 2) *
            witnessDPhi (‖∇ (witnessTw t) y‖ ^ 2 / 2)) • ∇ (witnessTw t) y) =
          fun y ↦ ∇ (witnessTw t) y from funext fun y ↦ by
        simp_rw [witnessDPhi, eddyViscosityBase_def]; simp,
        pointwiseDiv_gradient_eq_laplacian (witnessTw_reg t (Ioc_subset_Icc_self ht)).1 x,
        witnessTw_eq_kolmogorov, laplacian_kolmogorovVorticity]
    rw [lesLinearOp1_def, hdw, hpg1, hpg2, hdivL, hdivR, witnessTw_eq_kolmogorov,
      kolmogorovVorticity_def]
    dsimp [witnessTw', witnessA', witnessDA']; ring
  · rw [lesLinearOp2_def, show witnessTw' t = fun z ↦ witnessA' t * Real.cos (z 0) from rfl,
      laplacian_cosMode_x0]
    dsimp [witnessA']; ring

private theorem witnessTw_objAdjoint :
    SolvesLESObjAdjoint 1 1 (1 / 2) (1 / 2) 0 1 2 witnessPtarget witnessPhi witnessPhi'
      witnessTw witnessTw witnessTwStar 0 := by
  rw [solvesLESObjAdjoint_def]
  have hW : (fun t x ↦ (1 / 1 : ℝ) * (witnessPtarget t - palinstrophy2D witnessTw t) *
      Δ (witnessTw t) x) = fun t x ↦ (Real.pi ^ 2 * Real.exp (-6 * t)) * Real.cos (x 0) := by
    ext t x
    rw [witnessTw_eq_kolmogorov, palinstrophy2D_kolmogorovVorticity,
      laplacian_kolmogorovVorticity, kolmogorovVorticity_def]
    dsimp [witnessPtarget]
    have hexp : Real.exp (-2 * 2 * t) * Real.exp (-2 * t) = Real.exp (-6 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (1 / 1 : ℝ) * (0 - Real.pi ^ 2 * Real.exp (-2 * 2 * t)) *
          -(Real.exp (-2 * t) * Real.cos (x 0))
        = Real.pi ^ 2 * (Real.exp (-2 * 2 * t) * Real.exp (-2 * t)) * Real.cos (x 0) := by ring
      _ = (Real.pi ^ 2 * Real.exp (-6 * t)) * Real.cos (x 0) := by rw [hexp]
  have hAJ_1 : witnessAJ 1 = 0 := by
    dsimp [witnessAJ]; rw [show (2 : ℝ) * 1 - 8 = -6 * 1 by norm_num]; ring
  rw [hW, witnessTw_eq_kolmogorov]
  exact solvesLESAdjoint_cosMode_witness witnessAJ_contDiff hasDerivAt_witnessAJ hAJ_1
    fun t _ ↦ by dsimp [witnessAJ]; ring

private theorem witnessTw_enstrophyAdjoint :
    SolvesLESEnstrophyAdjoint 1 (1 / 2) (1 / 2) 0 1 2 witnessPhi witnessPhi'
      witnessTw witnessTw witnessTbwStar 0 := by
  rw [solvesLESEnstrophyAdjoint_def]
  have hW : (fun t x ↦ (1 : ℝ)⁻¹ * witnessTw t x) =
      fun t x ↦ Real.exp (-2 * t) * Real.cos (x 0) := by
    ext t x; rw [witnessTw_eq_kolmogorov, kolmogorovVorticity_def]; simp
  have hAE_1 : witnessAE 1 = 0 := by
    dsimp [witnessAE]; rw [show (2 : ℝ) * 1 - 4 = -2 * 1 by norm_num]; ring
  rw [hW, witnessTw_eq_kolmogorov]
  exact solvesLESAdjoint_cosMode_witness witnessAE_contDiff hasDerivAt_witnessAE hAE_1
    fun t _ ↦ by dsimp [witnessAE]; ring

private theorem witnessWJ_eq (p : ℝ × Vec2) :
    witnessWJ p = -(Real.exp (-2 * p.1) * witnessAJ p.1 * Real.sin (p.2 0) ^ 2) := by
  dsimp [witnessWJ]
  rw [show witnessTwStar p.1 = fun z ↦ witnessAJ p.1 * Real.cos (z 0) from rfl,
    witnessTw_eq_kolmogorov, eddyViscosityBase_def, gradient_kolmogorovVorticity,
    gradient_cosMode_x0, inner_vec2_eq]
  simp_rw [vec2Mk_apply_zero, vec2Mk_apply_one]; ring

private theorem witnessWE_eq (p : ℝ × Vec2) :
    witnessWE p = -(Real.exp (-2 * p.1) * witnessAE p.1 * Real.sin (p.2 0) ^ 2) := by
  dsimp [witnessWE]
  rw [show witnessTbwStar p.1 = fun z ↦ witnessAE p.1 * Real.cos (z 0) from rfl,
    witnessTw_eq_kolmogorov, eddyViscosityBase_def, gradient_kolmogorovVorticity,
    gradient_cosMode_x0, inner_vec2_eq]
  simp_rw [vec2Mk_apply_zero, vec2Mk_apply_one]; ring

private theorem witnessWJ_continuous : Continuous witnessWJ := by
  rw [show witnessWJ = fun p ↦ -(Real.exp (-2 * p.1) * witnessAJ p.1 * Real.sin (p.2 0) ^ 2)
    from funext witnessWJ_eq]
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
    (witnessAJ_contDiff.continuous.comp continuous_fst)).mul
    ((Real.continuous_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 2)).continuous.comp continuous_snd)).pow 2) |>.neg

private theorem witnessWE_continuous : Continuous witnessWE := by
  rw [show witnessWE = fun p ↦ -(Real.exp (-2 * p.1) * witnessAE p.1 * Real.sin (p.2 0) ^ 2)
    from funext witnessWE_eq]
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
    (witnessAE_contDiff.continuous.comp continuous_fst)).mul
    ((Real.continuous_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 2)).continuous.comp continuous_snd)).pow 2) |>.neg

private theorem witnessWJ_pushforward_reg :
    weightedPushforwardPos 1 2 witnessTw witnessWJ ≪ volume.restrict (Ioo 0 1) ∧
      weightedPushforwardNeg 1 2 witnessTw witnessWJ ≪ volume.restrict (Ioo 0 1) ∧
      MemLp (closureGradL2 1 0 1 2 witnessTw witnessTwStar) 2 (volume.restrict (Ioo 0 1)) := by
  have hbd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ torusBox,
      |witnessWJ (t, x)| ≤ (Real.pi ^ 2 / 4) * strainStateMap 2 (kolmogorovVorticity 2) (t, x) :=
    fun t ht x _ ↦ by
    rw [witnessWJ_eq, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (witnessAJ_nonneg ht.2.le)) (sq_nonneg _)), strainStateMap_kolmogorovVorticity]
    have h1 : witnessAJ t ≤ (Real.pi ^ 2 / 8) * Real.exp (-2 * t) := by
      dsimp [witnessAJ]
      have hdiff : Real.exp (-6 * t) - Real.exp (2 * t - 8) ≤ Real.exp (-2 * t) := by
        linarith [Real.exp_le_exp.2 (show (-6 : ℝ) * t ≤ -2 * t by linarith [ht.1]),
          Real.exp_pos (2 * t - 8)]
      exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hfac : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-2 * 2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-2 * t) * witnessAJ t * Real.sin (x 0) ^ 2
        ≤ Real.exp (-2 * t) * ((Real.pi ^ 2 / 8) * Real.exp (-2 * t)) * Real.sin (x 0) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
            (sq_nonneg _)
      _ = (Real.pi ^ 2 / 4) * ((Real.sin (x 0) ^ 2 / 2) * Real.exp (-2 * 2 * t)) := by
          rw [← hfac]; ring
  have hres := witnessTw_eq_kolmogorov ▸
    weightedPushforwardPosNeg_ac_and_memLp_of_kolmogorov (T := 1) (lam := 2) (smax := 2)
      (K := Real.pi ^ 2 / 4) two_pos (by norm_num) (by positivity)
      witnessWJ_continuous.measurable hbd
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [show closureGradL2 1 0 1 2 witnessTw witnessTwStar =
      rnDerivPushforwardDensity 1 2 witnessTw witnessWJ from
    funext fun σ ↦ closureGradL2_def 1 0 1 2 witnessTw witnessTwStar σ]
  exact hres.2.2

private theorem witnessWE_pushforward_reg :
    weightedPushforwardPos 1 2 witnessTw witnessWE ≪ volume.restrict (Ioo 0 1) ∧
      weightedPushforwardNeg 1 2 witnessTw witnessWE ≪ volume.restrict (Ioo 0 1) ∧
      MemLp (closureNormalL2 1 0 1 2 witnessTw witnessTbwStar) 2 (volume.restrict (Ioo 0 1)) := by
  have hbd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ torusBox,
      |witnessWE (t, x)| ≤ (1 / 2 : ℝ) * strainStateMap 2 (kolmogorovVorticity 2) (t, x) :=
    fun t ht x _ ↦ by
    rw [witnessWE_eq, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (witnessAE_nonneg ht.2.le)) (sq_nonneg _)), strainStateMap_kolmogorovVorticity]
    have h1 : witnessAE t ≤ (1 / 4 : ℝ) * Real.exp (-2 * t) := by
      dsimp [witnessAE]; linarith [Real.exp_pos (2 * t - 4)]
    have hfac : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-2 * 2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-2 * t) * witnessAE t * Real.sin (x 0) ^ 2
        ≤ Real.exp (-2 * t) * ((1 / 4 : ℝ) * Real.exp (-2 * t)) * Real.sin (x 0) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
            (sq_nonneg _)
      _ = (1 / 2 : ℝ) * ((Real.sin (x 0) ^ 2 / 2) * Real.exp (-2 * 2 * t)) := by
          rw [← hfac]; ring
  have hres := witnessTw_eq_kolmogorov ▸
    weightedPushforwardPosNeg_ac_and_memLp_of_kolmogorov (T := 1) (lam := 2) (smax := 2)
      (K := 1 / 2) two_pos (by norm_num) (by norm_num)
      witnessWE_continuous.measurable hbd
  refine ⟨hres.1, hres.2.1, ?_⟩
  rw [show closureNormalL2 1 0 1 2 witnessTw witnessTbwStar =
      rnDerivPushforwardDensity 1 2 witnessTw witnessWE from
    funext fun σ ↦ closureNormalL2_def 1 0 1 2 witnessTw witnessTbwStar σ]
  exact hres.2.2

private theorem witness_pair_J {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    ∫ σ in (0 : ℝ)..1, closureGradL2 1 0 1 2 witnessTw witnessTwStar σ * g σ =
      ∫ p, witnessWJ p * g (strainStateMap 2 witnessTw p) ∂spaceTimeTorusMeasure 1 := by
  have hsmap : AEMeasurable (strainStateMap 2 witnessTw) (spaceTimeTorusMeasure 1) := by
    rw [witnessTw_eq_kolmogorov]; exact (continuous_strainStateMap_kolmogorov 2 2).aemeasurable
  have hr := witnessWJ_pushforward_reg
  have heq : (fun p : ℝ × Vec2 ↦ -(eddyViscosityBase 0 1 (‖∇ (witnessTw p.1) p.2‖ ^ 2) *
      ⟪∇ (witnessTw p.1) p.2, ∇ (witnessTwStar p.1) p.2⟫_ℝ)) = witnessWJ := rfl
  simp_rw [closureGradL2_def, heq]
  exact (integral_weight_mul_comp_strainStateMap
    (integrable_spaceTimeTorus_of_continuousOn witnessWJ_continuous.continuousOn)
    hsmap hr.1 hr.2.1 hg).symm

private theorem witness_pair_E {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    ∫ σ in (0 : ℝ)..1, closureNormalL2 1 0 1 2 witnessTw witnessTbwStar σ * g σ =
      ∫ p, witnessWE p * g (strainStateMap 2 witnessTw p) ∂spaceTimeTorusMeasure 1 := by
  have hsmap : AEMeasurable (strainStateMap 2 witnessTw) (spaceTimeTorusMeasure 1) := by
    rw [witnessTw_eq_kolmogorov]; exact (continuous_strainStateMap_kolmogorov 2 2).aemeasurable
  have hr := witnessWE_pushforward_reg
  have heq : (fun p : ℝ × Vec2 ↦ -(eddyViscosityBase 0 1 (‖∇ (witnessTw p.1) p.2‖ ^ 2) *
      ⟪∇ (witnessTw p.1) p.2, ∇ (witnessTbwStar p.1) p.2⟫_ℝ)) = witnessWE := rfl
  simp_rw [closureNormalL2_def, heq]
  exact (integral_weight_mul_comp_strainStateMap
    (integrable_spaceTimeTorus_of_continuousOn witnessWE_continuous.continuousOn)
    hsmap hr.1 hr.2.1 hg).symm

private def witnessIJ : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-2 * t) * witnessAJ t
private def witnessIE : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-2 * t) * witnessAE t

private theorem witnessIJ_eq :
    witnessIJ = (Real.pi ^ 2 / 8) * ((1 - Real.exp (-8)) / 8 - Real.exp (-8)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (Real.pi ^ 2 / 8) * (-(1 / 8 : ℝ) * Real.exp (-8 * s) -
        s * Real.exp (-8))) (Real.exp (-2 * t) * witnessAJ t) t := fun t _ ↦ by
    have h1 := (((hasDerivAt_id t).const_mul (-8 : ℝ)).exp).const_mul (-(1 / 8 : ℝ))
    have h2 := (hasDerivAt_id t).mul_const (Real.exp (-8))
    refine ((h1.sub h2).const_mul (Real.pi ^ 2 / 8)).congr_deriv ?_
    have e1 : Real.exp (-2 * t) * Real.exp (-6 * t) = Real.exp (-8 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-2 * t) * Real.exp (2 * t - 8) = Real.exp (-8) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [witnessAJ]; linear_combination (Real.pi ^ 2 / 8) * (e1.symm - e2.symm)
  rw [witnessIJ, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      witnessAJ_contDiff.continuous).intervalIntegrable _ _)]
  simp; ring

private theorem witnessIE_eq : witnessIE = (1 / 16 : ℝ) * (1 - 5 * Real.exp (-4)) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * (-(1 / 4 : ℝ) * Real.exp (-4 * s) -
        s * Real.exp (-4))) (Real.exp (-2 * t) * witnessAE t) t := fun t _ ↦ by
    have h1 := (((hasDerivAt_id t).const_mul (-4 : ℝ)).exp).const_mul (-(1 / 4 : ℝ))
    have h2 := (hasDerivAt_id t).mul_const (Real.exp (-4))
    refine ((h1.sub h2).const_mul (1 / 4 : ℝ)).congr_deriv ?_
    have e1 : Real.exp (-2 * t) * Real.exp (-2 * t) = Real.exp (-4 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-2 * t) * Real.exp (2 * t - 4) = Real.exp (-4) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [witnessAE]; linear_combination (1 / 4 : ℝ) * (e1.symm - e2.symm)
  rw [witnessIE, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      witnessAE_contDiff.continuous).intervalIntegrable _ _)]
  simp; ring

private theorem witness_dJ_dE_summary :
    let Sx := torusIntegral (fun x : Vec2 ↦ Real.sin (x 0) ^ 2)
    ∫ σ in (0 : ℝ)..1, closureGradL2 1 0 1 2 witnessTw witnessTwStar σ * witnessDPhi σ =
        -(Sx * witnessIJ) ∧
      ∫ σ in (0 : ℝ)..1, closureNormalL2 1 0 1 2 witnessTw witnessTbwStar σ * witnessDPhi σ =
        -(Sx * witnessIE) ∧
      0 < witnessIJ ∧ (0.05 : ℝ) < witnessIE ∧ witnessIJ < 3 * witnessIE := by
  intro Sx
  have hexp4 : Real.exp (-4 : ℝ) < 1 / 50 := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he4 : (50 : ℝ) < Real.exp 4 := by
      rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact (by norm_num : (50 : ℝ) < 2.7 ^ 4).trans
        (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
    linarith
  have hexp8 : Real.exp (-8 : ℝ) < 1 / 2500 := by
    rw [show (-8 : ℝ) = (-4) + (-4) by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (-4 : ℝ)]
  have hIE_pos : (0.05 : ℝ) < witnessIE := by rw [witnessIE_eq]; linarith
  have hIJ_pos : 0 < witnessIJ := by
    rw [witnessIJ_eq]
    exact mul_pos (by positivity) (by linarith [Real.exp_pos (-8 : ℝ)])
  have hIJ_lt : witnessIJ < 3 * witnessIE := by
    rw [witnessIJ_eq, witnessIE_eq]
    have hpi_sq : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_gt_d2, Real.pi_lt_d2]
    have h1 : (Real.pi ^ 2 / 8) * ((1 - Real.exp (-8)) / 8 - Real.exp (-8)) < 10 / 64 := by
      have hexp8_pos := Real.exp_pos (-8 : ℝ); nlinarith
    have h2 : 10 / 64 < 3 * ((1 / 16 : ℝ) * (1 - 5 * Real.exp (-4))) := by linarith
    exact h1.trans h2
  have hdJ :
      ∫ σ in (0 : ℝ)..1, closureGradL2 1 0 1 2 witnessTw witnessTwStar σ * witnessDPhi σ =
        -(Sx * witnessIJ) := by
    rw [witness_pair_J (g := witnessDPhi) continuousOn_const]
    simp_rw [witnessDPhi, mul_one]
    rw [integral_spaceTimeTorus_eq_iterated zero_le_one
      (integrable_spaceTimeTorus_of_continuousOn witnessWJ_continuous.continuousOn)]
    have hrew : ∀ t : ℝ, torusIntegral (fun x : Vec2 ↦ witnessWJ (t, x)) =
        -((Real.exp (-2 * t) * witnessAJ t) * Sx) := fun t ↦ by
      rw [show (fun x : Vec2 ↦ witnessWJ (t, x)) = fun x : Vec2 ↦
          -((Real.exp (-2 * t) * witnessAJ t) * Real.sin (x 0) ^ 2) from
        funext fun x ↦ witnessWJ_eq (t, x), torusIntegral_neg, torusIntegral_const_mul]
    simp_rw [hrew, intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
    change -(witnessIJ * Sx) = -(Sx * witnessIJ); ring
  have hdE :
      ∫ σ in (0 : ℝ)..1, closureNormalL2 1 0 1 2 witnessTw witnessTbwStar σ * witnessDPhi σ =
        -(Sx * witnessIE) := by
    rw [witness_pair_E (g := witnessDPhi) continuousOn_const]
    simp_rw [witnessDPhi, mul_one]
    rw [integral_spaceTimeTorus_eq_iterated zero_le_one
      (integrable_spaceTimeTorus_of_continuousOn witnessWE_continuous.continuousOn)]
    have hrew : ∀ t : ℝ, torusIntegral (fun x : Vec2 ↦ witnessWE (t, x)) =
        -((Real.exp (-2 * t) * witnessAE t) * Sx) := fun t ↦ by
      rw [show (fun x : Vec2 ↦ witnessWE (t, x)) = fun x : Vec2 ↦
          -((Real.exp (-2 * t) * witnessAE t) * Real.sin (x 0) ^ 2) from
        funext fun x ↦ witnessWE_eq (t, x), torusIntegral_neg, torusIntegral_const_mul]
    simp_rw [hrew, intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
    change -(witnessIE * Sx) = -(Sx * witnessIE); ring
  exact ⟨hdJ, hdE, hIJ_pos, hIE_pos, hIJ_lt⟩

private theorem witness_dJ_ne :
    ∫ σ in (0 : ℝ)..1, closureGradL2 1 0 1 2 witnessTw witnessTwStar σ * witnessDPhi σ ≠ 0 := by
  have hs := witness_dJ_dE_summary
  rw [hs.1]
  exact neg_ne_zero.2 (mul_pos torusIntegral_sin_x0_sq_pos hs.2.2.1).ne'

private theorem witness_dE_ne :
    ∫ σ in (0 : ℝ)..1, closureNormalL2 1 0 1 2 witnessTw witnessTbwStar σ * witnessDPhi σ ≠ 0 := by
  have hs := witness_dJ_dE_summary
  rw [hs.2.1]
  exact neg_ne_zero.2 (mul_pos torusIntegral_sin_x0_sq_pos (by linarith [hs.2.2.2.1])).ne'

private theorem witness_proj_ne (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)]
    (hmg : MemLp (closureGradL2 1 0 1 2 witnessTw witnessTwStar) 2 (volume.restrict (Ioo 0 1)))
    (hmn : MemLp (closureNormalL2 1 0 1 2 witnessTw witnessTbwStar) 2 (volume.restrict (Ioo 0 1))) :
    tangentProj1
        (closureSobolevNormalH2 1 0 1 2 ℓ₁ ℓ₂ witnessTw witnessTbwStar hmn : WeightedH2 ℓ₁ ℓ₂)
        (closureSobolevGradH2 1 0 1 2 ℓ₁ ℓ₂ witnessTw witnessTwStar hmg : WeightedH2 ℓ₁ ℓ₂) ≠
      0 := by
  intro hzero
  rw [tangentProj1_eq_zero_iff] at hzero
  rcases hzero with ⟨ζ, hζ⟩
  have htest : ∀ {g : ℝ → ℝ} (hg : g ∈ closureControlSubmodule),
      ∫ σ in (0 : ℝ)..1, closureGradL2 1 0 1 2 witnessTw witnessTwStar σ * g σ =
        ζ * ∫ σ in (0 : ℝ)..1, closureNormalL2 1 0 1 2 witnessTw witnessTbwStar σ * g σ :=
    fun {g} hg ↦ by
    rw [← closureSobolevGradH2_inner (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hmg hg,
      ← closureSobolevNormalH2_inner (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) hmn hg]
    change ⟪(closureSobolevGradH2 1 0 1 2 ℓ₁ ℓ₂ witnessTw witnessTwStar hmg : WeightedH2 ℓ₁ ℓ₂),
        (closureControlToH2Neumann ℓ₁ ℓ₂ g hg : WeightedH2 ℓ₁ ℓ₂)⟫_ℝ =
      ζ * ⟪(closureSobolevNormalH2 1 0 1 2 ℓ₁ ℓ₂ witnessTw witnessTbwStar hmn : WeightedH2 ℓ₁ ℓ₂),
        (closureControlToH2Neumann ℓ₁ ℓ₂ g hg : WeightedH2 ℓ₁ ℓ₂)⟫_ℝ
    rw [hζ, real_inner_smul_left]
  have hs := witness_dJ_dE_summary
  have hSx_pos := torusIntegral_sin_x0_sq_pos
  have h1 := htest (const_mem_closureControlSubmodule 1)
  change ∫ σ in (0 : ℝ)..1, closureGradL2 1 0 1 2 witnessTw witnessTwStar σ * witnessDPhi σ =
      ζ * ∫ σ in (0 : ℝ)..1, closureNormalL2 1 0 1 2 witnessTw witnessTbwStar σ * witnessDPhi σ
    at h1
  rw [hs.1, hs.2.1] at h1
  have hζ_lt : ζ < 3 := by
    have hdiv : witnessIJ = ζ * witnessIE := mul_left_cancel₀ hSx_pos.ne' (by linarith)
    nlinarith [hs.2.2.2.1, hs.2.2.2.2]
  let b : ContDiffBump (0.45 : ℝ) := ⟨0.02, 0.04, by norm_num, by norm_num⟩
  have h2 := htest bump_mem_closureControlSubmodule
  have hσ_cont : Continuous (strainStateMap 2 witnessTw) := by
    rw [witnessTw_eq_kolmogorov]; exact continuous_strainStateMap_kolmogorov 2 2
  rw [witness_pair_J b.continuous.continuousOn, witness_pair_E b.continuous.continuousOn] at h2
  have heq_neg : ∫ p, (-witnessWJ p) * b (strainStateMap 2 witnessTw p) ∂spaceTimeTorusMeasure 1 =
      ζ * ∫ p, (-witnessWE p) * b (strainStateMap 2 witnessTw p) ∂spaceTimeTorusMeasure 1 := by
    have hnegJ : (fun p ↦ (-witnessWJ p) * b (strainStateMap 2 witnessTw p)) =
        fun p ↦ -(witnessWJ p * b (strainStateMap 2 witnessTw p)) := funext fun _ ↦ by ring
    have hnegE : (fun p ↦ (-witnessWE p) * b (strainStateMap 2 witnessTw p)) =
        fun p ↦ -(witnessWE p * b (strainStateMap 2 witnessTw p)) := funext fun _ ↦ by ring
    rw [hnegJ, hnegE, MeasureTheory.integral_neg, MeasureTheory.integral_neg, h2]; ring
  have hE_int_pos :
      0 < ∫ p, (-witnessWE p) * b (strainStateMap 2 witnessTw p) ∂spaceTimeTorusMeasure 1 := by
    refine spaceTimeTorus_integral_pos_of_nonneg (f := fun t x ↦ (-witnessWE (t, x)) *
        b (strainStateMap 2 witnessTw (t, x))) (t₀ := (0.025 : ℝ))
      (x₀ := vec2Mk (Real.pi / 2) 1) ?_ ?_ (by norm_num) ?_ ?_
    · exact (witnessWE_continuous.neg.mul (b.continuous.comp hσ_cont)).continuousOn
    · intro t ht x
      rw [witnessWE_eq, neg_neg]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (witnessAE_nonneg ht.2))
        (sq_nonneg _)) b.nonneg
    · rw [mem_torusBox_iff, vec2Mk_apply_zero, vec2Mk_apply_one]
      exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        ⟨one_pos, by linarith [Real.pi_gt_d2]⟩⟩
    · have hσ_mem : strainStateMap 2 witnessTw (0.025, vec2Mk (Real.pi / 2) 1) ∈
          Metric.closedBall (0.45 : ℝ) b.rIn := by
        rw [witnessTw_eq_kolmogorov, strainStateMap_kolmogorovVorticity, vec2Mk_apply_zero,
          Real.sin_pi_div_two, one_pow]
        have hlow : (0.9 : ℝ) ≤ Real.exp (-2 * 2 * (0.025 : ℝ)) := by
          linarith [Real.add_one_le_exp (-2 * 2 * (0.025 : ℝ))]
        have hhi : Real.exp (-2 * 2 * (0.025 : ℝ)) ≤ 1 / 1.1 := by
          rw [show -2 * (2 : ℝ) * 0.025 = -(0.1 : ℝ) by norm_num, Real.exp_neg, one_div]
          exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2
            (by linarith [Real.add_one_le_exp (0.1 : ℝ)])
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        dsimp [b]; constructor <;> linarith
      rw [b.one_of_mem_closedBall hσ_mem, mul_one, witnessWE_eq, neg_neg, vec2Mk_apply_zero,
        Real.sin_pi_div_two, one_pow, mul_one]
      refine mul_pos (Real.exp_pos _) ?_
      dsimp [witnessAE]
      exact mul_pos (by norm_num) (sub_pos.2 (Real.exp_lt_exp.2 (by norm_num)))
  have h4_le :
      4 * ∫ p, (-witnessWE p) * b (strainStateMap 2 witnessTw p) ∂spaceTimeTorusMeasure 1 ≤
        ∫ p, (-witnessWJ p) * b (strainStateMap 2 witnessTw p) ∂spaceTimeTorusMeasure 1 := by
    have iJ := integrable_spaceTimeTorus_of_continuousOn (T := 1)
      (witnessWJ_continuous.neg.mul (b.continuous.comp hσ_cont)).continuousOn
    have iE := integrable_spaceTimeTorus_of_continuousOn (T := 1)
      (witnessWE_continuous.neg.mul (b.continuous.comp hσ_cont)).continuousOn
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono_ae (iE.const_mul 4) iJ ?_
    rw [spaceTimeTorusMeasure_def, Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_torusBox'')).2
      (Eventually.of_forall fun p hp ↦ ?_)
    dsimp only
    by_cases hbpos : 0 < b (strainStateMap 2 witnessTw p)
    · have hσ_mem : strainStateMap 2 witnessTw p ∈ Metric.ball (0.45 : ℝ) b.rOut := by
        rw [← b.support_eq]; exact hbpos.ne'
      have hσ_gt : (0.41 : ℝ) < strainStateMap 2 witnessTw p := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hσ_mem
        dsimp [b] at hσ_mem; linarith
      have hexp_gt : (0.82 : ℝ) < Real.exp (-4 * p.1) := by
        rw [witnessTw_eq_kolmogorov, strainStateMap_kolmogorovVorticity] at hσ_gt
        have h1 : (Real.sin (p.2 0) ^ 2 / 2) * Real.exp (-2 * 2 * p.1) ≤
            (1 / 2 : ℝ) * Real.exp (-4 * p.1) := by
          rw [show -2 * (2 : ℝ) * p.1 = -4 * p.1 by ring]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Real.sin_sq_le_one _) two_pos.le) (Real.exp_pos _).le
        linarith
      have hratio : (4 : ℝ) ≤ (Real.pi ^ 2 / 2) * Real.exp (-4 * p.1) *
          (1 + Real.exp (4 * p.1 - 4)) := by
        have hpi2 : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
        have hprod : (4 : ℝ) < (Real.pi ^ 2 / 2) * Real.exp (-4 * p.1) := by nlinarith
        exact hprod.le.trans (le_mul_of_one_le_right (by positivity)
          (by linarith [Real.exp_pos (4 * p.1 - 4)]))
      have hAE_nn : 0 ≤ Real.exp (-2 * p.1) * witnessAE p.1 * Real.sin (p.2 0) ^ 2 :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (witnessAE_nonneg hp.1.2.le)) (sq_nonneg _)
      rw [witnessWJ_eq, witnessWE_eq, neg_neg, neg_neg]
      have hJE : Real.exp (-2 * p.1) * witnessAJ p.1 * Real.sin (p.2 0) ^ 2 =
          ((Real.pi ^ 2 / 2) * Real.exp (-4 * p.1) * (1 + Real.exp (4 * p.1 - 4))) *
            (Real.exp (-2 * p.1) * witnessAE p.1 * Real.sin (p.2 0) ^ 2) := by
        rw [witnessAJ_eq_ratio_witnessAE]; ring
      rw [hJE]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hAE_nn) hbpos.le
      linarith
    · have hb0 : b (strainStateMap 2 witnessTw p) = 0 :=
        le_antisymm (not_lt.1 hbpos) b.nonneg
      simp [hb0]
  have h4_le_ζ : 4 ≤ ζ := by nlinarith
  linarith

private def witnessM (ε : ℝ) : ℝ :=
  if |ε| ≤ 1 / 2 then 2 * ε ^ 2 else Real.exp |ε| + 1 + |ε|

private theorem witnessM_tendsto : Tendsto (fun ε ↦ |ε|⁻¹ * witnessM ε) (𝓝[≠] 0) (𝓝 0) := by
  have hev : (fun ε ↦ |ε|⁻¹ * witnessM ε) =ᶠ[𝓝[≠] 0] fun ε ↦ 2 * |ε| := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)), self_mem_nhdsWithin] with ε hε hε0
    have hε_le : |ε| ≤ 1 / 2 := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hε).le
    rw [show witnessM ε = 2 * ε ^ 2 from ite_eq_left hε_le, ← sq_abs ε,
      show |ε|⁻¹ * (2 * |ε| ^ 2) = 2 * (|ε|⁻¹ * |ε|) * |ε| by ring,
      inv_mul_cancel₀ (abs_ne_zero.2 hε0), mul_one]
  have hc : Continuous (fun ε : ℝ ↦ (2 : ℝ) * |ε|) := by fun_prop
  have ht0 : Tendsto (fun ε : ℝ ↦ (2 : ℝ) * |ε|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  exact ht0.congr' hev.symm

private theorem witnessM_grad_bound (ε t : ℝ) (x : Vec2) (ht : t ∈ Icc (0 : ℝ) 1) :
    x ∈ torusBox →
      ‖∇ (witnessTwSol (witnessPhi + ε • witnessDPhi) t) x -
          (∇ (witnessTw t) x + ε • ∇ (witnessTw' t) x)‖ ≤ witnessM ε := by
  intro _
  have hlam : 1 + (witnessPhi + ε • witnessDPhi) 0 = 2 + ε := by
    simp [witnessPhi, witnessDPhi]; ring
  have hg_eq : ∇ (witnessTwSol (witnessPhi + ε • witnessDPhi) t) x -
        (∇ (witnessTw t) x + ε • ∇ (witnessTw' t) x) =
      (-(Real.exp (-2 * t) * Real.sin (x 0) * (Real.exp (-ε * t) - (1 - ε * t)))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i
    have hw1 : ∇ (witnessTwSol (witnessPhi + ε • witnessDPhi) t) x =
        vec2Mk (-Real.exp (-(2 + ε) * t) * Real.sin (x 0)) 0 := by
      dsimp only [witnessTwSol]; rw [hlam, gradient_kolmogorovVorticity]
    have hw0 : ∇ (witnessTw t) x = vec2Mk (-Real.exp (-2 * t) * Real.sin (x 0)) 0 := by
      rw [witnessTw_eq_kolmogorov, gradient_kolmogorovVorticity]
    have hw' : ∇ (witnessTw' t) x = vec2Mk (-witnessA' t * Real.sin (x 0)) 0 :=
      gradient_cosMode_x0 _ x
    rw [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.smul_apply, smul_eq_mul, hw1, hw0, hw']
    fin_cases i
    · suffices -(Real.exp (-(2 + ε) * t) * Real.sin (x 0)) -
          (-(Real.exp (-2 * t) * Real.sin (x 0)) +
            ε * -(-t * Real.exp (-2 * t) * Real.sin (x 0))) =
          -(Real.exp (-2 * t) * Real.sin (x 0) * (Real.exp (-ε * t) - (1 - ε * t))) * 1 by
        simpa [vec2Mk_apply_zero, witnessA']
      rw [show -(2 + ε) * t = -2 * t + -ε * t by ring, Real.exp_add]; ring
    · simp [vec2Mk_apply_one]
  rw [hg_eq, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
  calc Real.exp (-2 * t) * |Real.sin (x 0)| * |Real.exp (-ε * t) - (1 - ε * t)|
      ≤ (1 * 1) * witnessM ε := mul_le_mul (mul_le_mul hexp_le (Real.abs_sin_le_one _)
        (abs_nonneg _) zero_le_one) (exp_sub_linear_bound ht) (abs_nonneg _) (by norm_num)
    _ = witnessM ε := by ring

private theorem witnessM_val_bound (ε t : ℝ) (x : Vec2) (ht : t ∈ Icc (0 : ℝ) 1) :
    x ∈ torusBox →
      |witnessTwSol (witnessPhi + ε • witnessDPhi) t x - (witnessTw t x + ε * witnessTw' t x)| ≤
        witnessM ε := by
  intro _
  have hlam : 1 + (witnessPhi + ε • witnessDPhi) 0 = 2 + ε := by
    simp [witnessPhi, witnessDPhi]; ring
  have hexp : Real.exp (-(2 + ε) * t) = Real.exp (-2 * t) * Real.exp (-ε * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hv_eq : witnessTwSol (witnessPhi + ε • witnessDPhi) t x -
        (witnessTw t x + ε * witnessTw' t x) =
      Real.exp (-2 * t) * Real.cos (x 0) * (Real.exp (-ε * t) - (1 - ε * t)) := by
    have hw1 : witnessTwSol (witnessPhi + ε • witnessDPhi) t x =
        Real.exp (-(2 + ε) * t) * Real.cos (x 0) := by
      dsimp only [witnessTwSol]; rw [hlam, kolmogorovVorticity_def]
    have hw0 : witnessTw t x = Real.exp (-2 * t) * Real.cos (x 0) := by
      rw [witnessTw_eq_kolmogorov, kolmogorovVorticity_def]
    rw [hw1, hw0, hexp]; dsimp only [witnessTw', witnessA']; ring
  rw [hv_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
  calc Real.exp (-2 * t) * |Real.cos (x 0)| * |Real.exp (-ε * t) - (1 - ε * t)|
      ≤ (1 * 1) * witnessM ε := mul_le_mul (mul_le_mul hexp_le (Real.abs_cos_le_one _)
        (abs_nonneg _) zero_le_one) (exp_sub_linear_bound ht) (abs_nonneg _) (by norm_num)
    _ = witnessM ε := by ring

private theorem witness_hc_w' :
    ContinuousOn (Function.uncurry witnessTw') (Icc 0 1 ×ˢ univ) :=
  ((witnessA'_contDiff.continuous.comp continuous_fst).mul (Real.continuous_cos.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd))).continuousOn

private theorem witness_hc_dw' :
    ContinuousOn (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ witnessTw' s p.2) (Icc 0 1) p.1)
      (Icc 0 1 ×ˢ univ) :=
  (((continuous_const.add (continuous_const.mul continuous_fst)).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
    (Real.continuous_cos.comp ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 2)).continuous.comp continuous_snd))).continuousOn.congr fun p hp ↦
    ((hasDerivAt_witnessA' p.1).mul_const _).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one p.1 hp.1)

private theorem witness_hgrad_tw :
    ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (witnessTw p.1) p.2) (Icc 0 1 ×ˢ univ) := by
  rw [witnessTw_eq_kolmogorov]
  have heq : (fun p : ℝ × Vec2 ↦ ∇ (kolmogorovVorticity 2 p.1) p.2) =
      fun p ↦ (-Real.exp (-2 * p.1) * Real.sin (p.2 0)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext p i; rw [gradient_kolmogorovVorticity]; fin_cases i <;>
      simp [vec2Mk_apply_zero, vec2Mk_apply_one]
  rw [heq]
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).neg.mul
    (Real.continuous_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 2)).continuous.comp continuous_snd))).smul continuous_const).continuousOn

private theorem witness_hgrad_tw' :
    ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (witnessTw' p.1) p.2) (Icc 0 1 ×ˢ univ) := by
  have heq : (fun p : ℝ × Vec2 ↦ ∇ (witnessTw' p.1) p.2) =
      fun p ↦ (-witnessA' p.1 * Real.sin (p.2 0)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext p i; rw [show witnessTw' p.1 = fun z ↦ witnessA' p.1 * Real.cos (z 0) from rfl,
      gradient_cosMode_x0]; fin_cases i <;> simp [vec2Mk_apply_zero, vec2Mk_apply_one]
  rw [heq]
  exact ((witnessA'_contDiff.continuous.comp continuous_fst).neg.mul
    (Real.continuous_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 2)).continuous.comp continuous_snd))).smul continuous_const |>.continuousOn

private theorem witness_hgradε (ε : ℝ) :
    ContinuousOn (fun p : ℝ × Vec2 ↦ ∇ (witnessTwSol (witnessPhi + ε • witnessDPhi) p.1) p.2)
      (Icc 0 1 ×ˢ univ) := by
  have heq : (fun p : ℝ × Vec2 ↦ ∇ (witnessTwSol (witnessPhi + ε • witnessDPhi) p.1) p.2) =
      fun p ↦ (-Real.exp (-(2 + ε) * p.1) * Real.sin (p.2 0)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext p i
    have hlam : 1 + (witnessPhi + ε • witnessDPhi) 0 = 2 + ε := by
      simp [witnessPhi, witnessDPhi]; ring
    simp only [witnessTwSol, hlam, gradient_kolmogorovVorticity]
    fin_cases i <;> simp [vec2Mk_apply_zero, vec2Mk_apply_one]
  rw [heq]
  exact (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).neg.mul
    (Real.continuous_sin.comp ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 2)).continuous.comp continuous_snd))).smul continuous_const).continuousOn

private theorem witness_kappa3_one :
    let dJ := ∫ σ in (0 : ℝ)..1,
      closureGradL2 1 0 1 2 witnessTw witnessTwStar σ * witnessDPhi σ
    Tendsto (kappaRatio (fun s : ℝ ↦
        closureObjective 1 1 witnessPtarget (witnessTwSol (witnessPhi + s • witnessDPhi))) 0 1 dJ)
      (𝓝[>] 0) (𝓝 1) := by
  have hsmap : AEMeasurable (strainStateMap 2 witnessTw) (spaceTimeTorusMeasure 1) := by
    rw [witnessTw_eq_kolmogorov]; exact (continuous_strainStateMap_kolmogorov 2 2).aemeasurable
  have hflux' : ∀ t ∈ Ioc (0 : ℝ) 1, ContDiff ℝ 1 (fun y ↦ eddyFluxLinearized (1 / 2) 0 1 2
      witnessPhi witnessPhi' (∇ (witnessTw t) y) (∇ (witnessTw' t) y)) := fun t ht ↦
    contDiff_one_eddyFluxLinearized_of_eta_zero _ _ _ contDiff_const contDiff_const
      (witnessTw_reg t (Ioc_subset_Icc_self ht)).1 (contDiff_const.mul cosModeX0_contDiff)
  have hfluxJ : ∀ t ∈ Ioc (0 : ℝ) 1, ContDiff ℝ 1 (fun y ↦ eddyFluxLinearized (1 / 2) 0 1 2
      witnessPhi witnessPhi' (∇ (witnessTw t) y) (∇ (witnessTwStar t) y)) := fun t ht ↦
    contDiff_one_eddyFluxLinearized_of_eta_zero _ _ _ contDiff_const contDiff_const
      (witnessTw_reg t (Ioc_subset_Icc_self ht)).1 (contDiff_const.mul cosModeX0_contDiff)
  have hc_wJ : ContinuousOn (Function.uncurry witnessTwStar) (Icc 0 1 ×ˢ univ) :=
    ((witnessAJ_contDiff.continuous.comp continuous_fst).mul (Real.continuous_cos.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd))).continuousOn
  have hc_dwJ : ContinuousOn
      (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ witnessTwStar s p.2) (Icc 0 1) p.1)
      (Icc 0 1 ×ˢ univ) :=
    ((continuous_const.mul (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).sub (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).sub continuous_const)))))
      ).mul (Real.continuous_cos.comp ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.comp continuous_snd))).continuousOn.congr fun p hp ↦
      ((hasDerivAt_witnessAJ p.1).mul_const _).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one p.1 hp.1)
  have hc_rhsJ : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase 0 1
      (‖∇ (witnessTw p.1) p.2‖ ^ 2) * ⟪∇ (witnessTw p.1) p.2, ∇ (witnessTwStar p.1) p.2⟫_ℝ *
      witnessDPhi (‖∇ (witnessTw p.1) p.2‖ ^ 2 / 2)) (Icc 0 1 ×ˢ univ) := by
    rw [show (fun p : ℝ × Vec2 ↦ eddyViscosityBase 0 1 (‖∇ (witnessTw p.1) p.2‖ ^ 2) *
        ⟪∇ (witnessTw p.1) p.2, ∇ (witnessTwStar p.1) p.2⟫_ℝ *
        witnessDPhi (‖∇ (witnessTw p.1) p.2‖ ^ 2 / 2)) = fun p ↦ -witnessWJ p from
      funext fun p ↦ by dsimp [witnessWJ, witnessDPhi]; ring]
    exact witnessWJ_continuous.neg.continuousOn
  have hr := witnessWJ_pushforward_reg
  exact tendsto_kappa3_one (D := 1) continuousOn_const witnessTw_reg witnessTw_pert
    witnessTw_objAdjoint hflux' hfluxJ witness_hc_w' hc_wJ witness_hc_dw' hc_dwJ
    witnessWJ_continuous.continuousOn hc_rhsJ continuousOn_const witness_hgrad_tw
    witness_hgrad_tw' witness_hgradε witnessM_tendsto witnessM_grad_bound hsmap hr.1 hr.2.1
    witness_dJ_ne

private theorem witness_kappa4_one :
    let dE := ∫ σ in (0 : ℝ)..1,
      closureNormalL2 1 0 1 2 witnessTw witnessTbwStar σ * witnessDPhi σ
    Tendsto (kappaRatio (fun s : ℝ ↦
        closureAvgEnstrophy 1 (witnessTwSol (witnessPhi + s • witnessDPhi))) 0 1 dE)
      (𝓝[>] 0) (𝓝 1) := by
  have hsmap : AEMeasurable (strainStateMap 2 witnessTw) (spaceTimeTorusMeasure 1) := by
    rw [witnessTw_eq_kolmogorov]; exact (continuous_strainStateMap_kolmogorov 2 2).aemeasurable
  have hflux' : ∀ t ∈ Ioc (0 : ℝ) 1, ContDiff ℝ 1 (fun y ↦ eddyFluxLinearized (1 / 2) 0 1 2
      witnessPhi witnessPhi' (∇ (witnessTw t) y) (∇ (witnessTw' t) y)) := fun t ht ↦
    contDiff_one_eddyFluxLinearized_of_eta_zero _ _ _ contDiff_const contDiff_const
      (witnessTw_reg t (Ioc_subset_Icc_self ht)).1 (contDiff_const.mul cosModeX0_contDiff)
  have hfluxE : ∀ t ∈ Ioc (0 : ℝ) 1, ContDiff ℝ 1 (fun y ↦ eddyFluxLinearized (1 / 2) 0 1 2
      witnessPhi witnessPhi' (∇ (witnessTw t) y) (∇ (witnessTbwStar t) y)) := fun t ht ↦
    contDiff_one_eddyFluxLinearized_of_eta_zero _ _ _ contDiff_const contDiff_const
      (witnessTw_reg t (Ioc_subset_Icc_self ht)).1 (contDiff_const.mul cosModeX0_contDiff)
  have hc_wE : ContinuousOn (Function.uncurry witnessTbwStar) (Icc 0 1 ×ˢ univ) :=
    ((witnessAE_contDiff.continuous.comp continuous_fst).mul (Real.continuous_cos.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd))).continuousOn
  have hc_dwE : ContinuousOn
      (fun p : ℝ × Vec2 ↦ derivWithin (fun s ↦ witnessTbwStar s p.2) (Icc 0 1) p.1)
      (Icc 0 1 ×ˢ univ) :=
    ((continuous_const.mul (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_fst))).sub (continuous_const.mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_fst).sub continuous_const)))))
      ).mul (Real.continuous_cos.comp ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.comp continuous_snd))).continuousOn.congr fun p hp ↦
      ((hasDerivAt_witnessAE p.1).mul_const _).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one p.1 hp.1)
  have hc_rhsE : ContinuousOn (fun p : ℝ × Vec2 ↦ eddyViscosityBase 0 1
      (‖∇ (witnessTw p.1) p.2‖ ^ 2) * ⟪∇ (witnessTw p.1) p.2, ∇ (witnessTbwStar p.1) p.2⟫_ℝ *
      witnessDPhi (‖∇ (witnessTw p.1) p.2‖ ^ 2 / 2)) (Icc 0 1 ×ˢ univ) := by
    rw [show (fun p : ℝ × Vec2 ↦ eddyViscosityBase 0 1 (‖∇ (witnessTw p.1) p.2‖ ^ 2) *
        ⟪∇ (witnessTw p.1) p.2, ∇ (witnessTbwStar p.1) p.2⟫_ℝ *
        witnessDPhi (‖∇ (witnessTw p.1) p.2‖ ^ 2 / 2)) = fun p ↦ -witnessWE p from
      funext fun p ↦ by dsimp [witnessWE, witnessDPhi]; ring]
    exact witnessWE_continuous.neg.continuousOn
  have htw_cont : ContinuousOn (Function.uncurry witnessTw) (Icc 0 1 ×ˢ univ) := by
    rw [witnessTw_eq_kolmogorov]
    have heq : Function.uncurry (kolmogorovVorticity 2) = fun p : ℝ × Vec2 ↦
        Real.exp (-2 * p.1) * Real.cos (p.2 0) :=
      funext fun p ↦ kolmogorovVorticity_def 2 p.1 p.2
    rw [heq]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_cos.comp ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.comp continuous_snd))).continuousOn
  have hwε_cont : ∀ ε : ℝ,
      ContinuousOn (Function.uncurry (witnessTwSol (witnessPhi + ε • witnessDPhi)))
        (Icc 0 1 ×ˢ univ) := fun ε ↦ by
    have hlam : 1 + (witnessPhi + ε • witnessDPhi) 0 = 2 + ε := by
      simp [witnessPhi, witnessDPhi]; ring
    have heq : Function.uncurry (witnessTwSol (witnessPhi + ε • witnessDPhi)) =
        fun p : ℝ × Vec2 ↦ Real.exp (-(2 + ε) * p.1) * Real.cos (p.2 0) :=
      funext fun ⟨t, x⟩ ↦ by
        rw [Function.uncurry_apply_pair]
        dsimp only [witnessTwSol]
        rw [hlam, kolmogorovVorticity_def]
    rw [heq]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_cos.comp ((EuclideanSpace.proj (𝕜 := ℝ)
        (0 : Fin 2)).continuous.comp continuous_snd))).continuousOn
  have hr := witnessWE_pushforward_reg
  exact tendsto_kappa4_one witnessTw_reg witnessTw_pert witnessTw_enstrophyAdjoint hflux' hfluxE
    witness_hc_w' hc_wE witness_hc_dw' hc_dwE witnessWE_continuous.continuousOn hc_rhsE
    continuousOn_const htw_cont hwε_cont witnessM_tendsto witnessM_val_bound hsmap hr.1 hr.2.1
    witness_dE_ne

/-- Non-degenerate analytic 2D LES optimal closure control witness on $[0, 1] \times [0, 2\pi]^2$
verifying exact solutions of `SolvesUnfilteredLES2D`, `SolvesLESPerturbation`,
`SolvesLESObjAdjoint`, `SolvesLESEnstrophyAdjoint`, $L^2(0, 1)$ pushforward regularity of
`closureGradL2` and `closureNormalL2`, non-parallelism of the $H^2(0, 1; \ell_1, \ell_2)$
Riesz gradients under `tangentProj1`, and $\kappa_3(\epsilon) \to 1$, $\kappa_4(\epsilon) \to 1$.
-/
theorem closure_adjoint_control_analytic_witness (ℓ₁ ℓ₂ : ℝ) [Fact (0 < ℓ₁)] [Fact (0 < ℓ₂)] :
    let T : ℝ := 1
    let D : ℝ := 1
    let smax : ℝ := 2
    let νN : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let η : ℝ := 0
    let ν₀ : ℝ := 1
    let φ : ℝ → ℝ := fun _ ↦ 1
    let φ' : ℝ → ℝ := fun _ ↦ 0
    let dφ : ℝ → ℝ := fun _ ↦ 1
    let Ptarget : ℝ → ℝ := fun _ ↦ 0
    let twSol : (ℝ → ℝ) → ℝ → Vec2 → ℝ := fun ψ ↦ kolmogorovVorticity (1 + ψ 0)
    let tw := twSol φ
    let tw' : ℝ → Vec2 → ℝ := fun t x ↦ (-t * Real.exp (-2 * t)) * Real.cos (x 0)
    let twStar : ℝ → Vec2 → ℝ := fun t x ↦
      ((Real.pi ^ 2 / 8) * (Real.exp (-6 * t) - Real.exp (2 * t - 8))) * Real.cos (x 0)
    let tbwStar : ℝ → Vec2 → ℝ := fun t x ↦
      ((1 / 4 : ℝ) * (Real.exp (-2 * t) - Real.exp (2 * t - 4))) * Real.cos (x 0)
    let dJ := ∫ σ in (0 : ℝ)..1, closureGradL2 T η ν₀ smax tw twStar σ * dφ σ
    let dE := ∫ σ in (0 : ℝ)..1, closureNormalL2 T η ν₀ smax tw tbwStar σ * dφ σ
    SolvesUnfilteredLES2D T νN α η ν₀ smax (fun _ ↦ 0) (fun x ↦ Real.cos (x 0)) φ tw tw ∧
      SolvesLESPerturbation T νN α η ν₀ smax φ φ' dφ tw tw tw' tw' ∧
      SolvesLESObjAdjoint T D νN α η ν₀ smax Ptarget φ φ' tw tw twStar 0 ∧
      SolvesLESEnstrophyAdjoint T νN α η ν₀ smax φ φ' tw tw tbwStar 0 ∧
      MemLp (closureGradL2 T η ν₀ smax tw twStar) 2 (volume.restrict (Ioo 0 1)) ∧
      MemLp (closureNormalL2 T η ν₀ smax tw tbwStar) 2 (volume.restrict (Ioo 0 1)) ∧
      (∀ (hmg : MemLp (closureGradL2 T η ν₀ smax tw twStar) 2 (volume.restrict (Ioo 0 1)))
          (hmn : MemLp (closureNormalL2 T η ν₀ smax tw tbwStar) 2 (volume.restrict (Ioo 0 1))),
        tangentProj1 (closureSobolevNormalH2 T η ν₀ smax ℓ₁ ℓ₂ tw tbwStar hmn : WeightedH2 ℓ₁ ℓ₂)
          (closureSobolevGradH2 T η ν₀ smax ℓ₁ ℓ₂ tw twStar hmg : WeightedH2 ℓ₁ ℓ₂) ≠ 0) ∧
      dJ ≠ 0 ∧ dE ≠ 0 ∧
      Tendsto (kappaRatio (fun s : ℝ ↦ closureObjective T D Ptarget (twSol (φ + s • dφ)))
          (0 : ℝ) (1 : ℝ) dJ) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (kappaRatio (fun s : ℝ ↦ closureAvgEnstrophy T (twSol (φ + s • dφ)))
          (0 : ℝ) (1 : ℝ) dE) (𝓝[>] 0) (𝓝 1) :=
  ⟨witnessTw_les, witnessTw_pert, witnessTw_objAdjoint, witnessTw_enstrophyAdjoint,
    witnessWJ_pushforward_reg.2.2, witnessWE_pushforward_reg.2.2, witness_proj_ne ℓ₁ ℓ₂,
    witness_dJ_ne, witness_dE_ne, witness_kappa3_one, witness_kappa4_one⟩

end AnalyticClosureWitness
end Papers.arxiv_2312_01929
