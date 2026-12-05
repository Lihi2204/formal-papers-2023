module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shutian Liu, Quanyan Zhu, "On the Impact of
   Gaslighting on Partially Observed Stochastic Control", arXiv:2304.01134,
   https://arxiv.org/abs/2304.01134. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01134.RobustnessStealthiness

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Information-State Policies, Rollouts, and L¹/Integral Support Lemmas

This module formalizes information-state feedback policies (`InfoStatePolicy`), effort density
admissibility (`IsAdmissibleEffortDensity`), open-loop and feedback causal rollouts
(`openLoopControl`, `infoPolicySeq`, `infoPolicyToCausal`), system/control tail projections for
dynamic programming inductions, and $L^1$ measurability, domination, and translation-continuity
lemmas for `gaslightUpdate`.

## Main declarations

* `Papers.arxiv_2304_01134.InfoStatePolicy`,
  `Papers.arxiv_2304_01134.IsAdmissibleInfoPolicy`,
  `Papers.arxiv_2304_01134.IsAdmissibleEffortDensity`:
  admissible information-state feedback policies and gaslighting effort densities.
* `Papers.arxiv_2304_01134.openLoopControl`,
  `Papers.arxiv_2304_01134.openLoopInfoPolicy`,
  `Papers.arxiv_2304_01134.infoPolicySeq`,
  `Papers.arxiv_2304_01134.infoPolicyToCausal`,
  `Papers.arxiv_2304_01134.isAdmissibleControl_infoPolicyToCausal`:
  control rollouts and measurability/admissibility preservation.
* `Papers.arxiv_2304_01134.tailSystem`, `Papers.arxiv_2304_01134.tailControl`,
  `Papers.arxiv_2304_01134.gaslightSeqFrom_tail`,
  `Papers.arxiv_2304_01134.measurable_uncurry_gaslightSeqFrom`:
  one-step horizon peeling utilities for dynamic programming verification.
* `Papers.arxiv_2304_01134.phi_mul_infoStateDist_le_bound`,
  `Papers.arxiv_2304_01134.integrable_phi_mul_of_bound`,
  `Papers.arxiv_2304_01134.l1Dist_gaslightUpdate_tendsto`:
  domination bounds and $L^1$-continuity of `gaslightUpdate` with respect to stage controls.

## Source correspondence

* Section IV-B in `gaslighting.tex`.

## Formalization Notes

None for this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2304_01134

noncomputable section

/-! ### L¹ measurability, domination, and translation continuity helpers -/

private lemma measurable_of_dist_measurable {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → E} (hdist : ∀ e : E, Measurable (fun ω ↦ dist (f ω) e)) : Measurable f := by
  rw [BorelSpace.measurable_eq (α := E)]; refine measurable_generateFrom fun U hU ↦ ?_
  rcases TopologicalSpace.exists_countable_dense E with ⟨s, hs_count, hs_dense⟩
  let Q₀ : Set (E × ℚ) := {p ∈ s ×ˢ {q : ℚ | 0 < q} | Metric.ball p.1 p.2 ⊆ U}
  have hU_eq : U = ⋃ p ∈ Q₀, Metric.ball p.1 p.2 := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ hp ↦ hp.2)
    rcases Metric.isOpen_iff.mp hU x hx with ⟨r, _, hr_sub⟩
    rcases exists_rat_btwn (half_pos ‹0 < r›) with ⟨q, hq_pos, hq_lt⟩
    rcases Metric.mem_closure_iff.mp (hs_dense x) q hq_pos with ⟨c, hc_mem, hdist_xc⟩
    refine mem_iUnion₂.mpr ⟨(c, q), ⟨⟨hc_mem, Rat.cast_pos.mp hq_pos⟩, fun y hy ↦ hr_sub ?_⟩, ?_⟩
    · rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y c x, dist_comm c x ▸ hdist_xc]
    · simpa [Metric.mem_ball, dist_comm] using hdist_xc
  rw [hU_eq, preimage_iUnion₂]
  exact MeasurableSet.biUnion ((hs_count.prod (Set.to_countable _)).mono fun _ hp ↦ hp.1)
    fun p _ ↦ measurableSet_lt (hdist p.1) measurable_const

lemma toL1_measurable_borel_of_joint {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    {f : Ω → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_joint : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦ f p.1 p.2))
    (hf_int : ∀ ω, Integrable (f ω) volume) :
    @Measurable Ω (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) mΩ
      (borel (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ)) (fun ω ↦ (hf_int ω).toL1 (f ω)) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  refine @measurable_of_dist_measurable Ω (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) mΩ _ _
    (borel _) (@BorelSpace.mk _ _ (borel _) rfl) _ fun e ↦ ?_
  have heq : (fun ω ↦ dist ((hf_int ω).toL1 (f ω)) e) =
      fun ω ↦ ∫ z, |f ω z - (e : EuclideanSpace ℝ (Fin n) → ℝ) z| := by
    ext ω; rw [dist_eq_norm, L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf_int ω).toL1 (f ω)) e, (hf_int ω).coeFn_toL1]
      with z hz1 hz2
    rw [hz1, Pi.sub_apply, hz2, Real.norm_eq_abs]
  rw [heq]
  exact (continuous_abs.measurable.comp
    (hf_joint.sub ((L1.measurable_coeFn e).comp measurable_snd))).stronglyMeasurable
    |>.integral_prod_right'.measurable

lemma measurable_snoc_comp {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {hω : Ω → Fin k → ℝ} (hh : Measurable hω) {yω : Ω → ℝ} (hy : Measurable yω) :
    Measurable (fun ω ↦ (Fin.snoc (α := fun _ ↦ ℝ) (hω ω) (yω ω) : Fin (k + 1) → ℝ)) :=
  measurable_pi_iff.mpr fun i ↦ Fin.lastCases (by simp_rw [Fin.snoc_last]; exact hy)
    (fun j ↦ by simp_rw [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hh) i

lemma snoc_cons_eq {k : ℕ} (y₀ : ℝ) (hist : Fin k → ℝ) (y : ℝ) :
    (Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) y₀ hist) y : Fin (k + 2) → ℝ) =
      Fin.cons (α := fun _ ↦ ℝ) y₀ (Fin.snoc (α := fun _ ↦ ℝ) hist y) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun a ↦ ?_) j) i
  · rw [Fin.cons_zero]
    change Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons y₀ hist) y (Fin.castSucc 0) = y₀
    rw [Fin.snoc_castSucc, Fin.cons_zero]
  · change Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) y₀ hist) y (Fin.last (k + 1)) =
      Fin.cons (α := fun _ ↦ ℝ) y₀ (Fin.snoc (α := fun _ ↦ ℝ) hist y) (Fin.last k).succ
    rw [Fin.snoc_last, Fin.cons_succ, Fin.snoc_last]
  · change Fin.snoc (α := fun _ ↦ ℝ) (Fin.cons (α := fun _ ↦ ℝ) y₀ hist) y a.succ.castSucc =
      Fin.cons (α := fun _ ↦ ℝ) y₀ (Fin.snoc (α := fun _ ↦ ℝ) hist y) a.castSucc.succ
    rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]

lemma integral_psi_shift {n : ℕ} {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ : IsProbDensity ψ) (a : EuclideanSpace ℝ (Fin n)) : ∫ z, ψ (z - a) = 1 := by
  simpa [sub_eq_add_neg] using (integral_add_right_eq_self ψ (-a)).trans hψ.integral_eq_one

lemma lintegral_ofReal_shift {E : Type*} [AddCommGroup E] [MeasureSpace E] [MeasurableAdd E]
    [Measure.IsAddRightInvariant (volume : Measure E)] {f : E → ℝ}
    (hf : IsProbDensity f) (a : E) :
    ∫⁻ x : E, ENNReal.ofReal (f (x - a)) ∂volume = 1 := by
  have hs : ∫⁻ x : E, ENNReal.ofReal (f (x - a)) ∂volume =
      ∫⁻ v : E, ENNReal.ofReal (f v) ∂volume := by
    simpa [sub_eq_add_neg] using lintegral_add_right_eq_self (fun v ↦ ENNReal.ofReal (f v)) (-a)
  rw [hs, ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]

lemma integrable_prod_shift_phi_mul {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_meas : Measurable f) (hf_int : Integrable f volume) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ sys.φ (p.1 - sys.h p.2) * |f p.2|)
      (volume.prod volume) ∧
      ∫ y : ℝ, ∫ ξ : EuclideanSpace ℝ (Fin n), sys.φ (y - sys.h ξ) * |f ξ| = ∫ ξ, |f ξ| := by
  have hm : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      sys.φ (p.1 - sys.h p.2) * |f p.2|) :=
    (hsys.2.2.2.1.measurable.comp
      (measurable_fst.sub (hsys.2.2.2.2.2.2.1.comp measurable_snd))).mul
      ((continuous_abs.measurable.comp hf_meas).comp measurable_snd)
  have hint : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      sys.φ (p.1 - sys.h p.2) * |f p.2|) (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm.aemeasurable,
      lintegral_lintegral_swap hm.eNorm.aemeasurable]
    have hinner : ∀ ξ, ∫⁻ y : ℝ, ‖sys.φ (y - sys.h ξ) * |f ξ|‖ₑ ∂volume = ENNReal.ofReal |f ξ| :=
      fun ξ ↦ by
        have hm_y : Measurable (fun y : ℝ ↦ ENNReal.ofReal (sys.φ (y - sys.h ξ))) :=
          (hsys.2.2.2.1.measurable.comp (measurable_id.sub_const _)).ennreal_ofReal
        have hfac : (fun y : ℝ ↦ ‖sys.φ (y - sys.h ξ) * |f ξ|‖ₑ) =
            fun y ↦ ENNReal.ofReal (sys.φ (y - sys.h ξ)) * ENNReal.ofReal |f ξ| := by
          ext y; rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg _),
            abs_abs, ENNReal.ofReal_mul (hsys.2.2.2.1.nonneg _)]
        rw [hfac, lintegral_mul_const _ hm_y,
          lintegral_ofReal_shift hsys.2.2.2.1 (sys.h ξ), one_mul]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩; rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only; rw [integral_mul_const]
  simpa [sub_eq_add_neg] using
    congrArg (· * |f ξ|) ((integral_add_right_eq_self sys.φ (-sys.h ξ)).trans
      hsys.2.2.2.1.integral_eq_one) |>.trans (one_mul _)

lemma gaslightUpdate_infoStateDist_mono_mul {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) (φo : ℝ → ℝ) (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) (y : ℝ) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : Measurable σ₁) (hσ₁_int : Integrable σ₁ volume)
    (hσ₂_meas : Measurable σ₂) (hσ₂_int : Integrable σ₂ volume) :
    φo y * infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂) ≤
      ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| := by
  by_cases hy : φo y = 0
  · have hzero : ∀ σ, gaslightUpdate sys φo u y σ = 0 := fun σ ↦ by
      ext z; rw [gaslightUpdate_eq_div_kernel, hy, inv_zero, zero_mul, Pi.zero_apply]
    simpa [hy, hzero, infoStateDist_def] using integral_nonneg fun ξ ↦
      mul_nonneg (mul_nonneg (le_trans (Real.exp_pos _).le (hl 0 0)) (hsys.2.2.2.1.nonneg _))
        (abs_nonneg _)
  · have hφo_pos : 0 < φo y := lt_of_le_of_ne (hφo_nn y) (Ne.symm hy)
    have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
    have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
    have hm_joint : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        infoStateKernel sys u y p.1 p.2 * |σ₁ p.2 - σ₂ p.2|) := by
      simp only [infoStateKernel_def]
      exact (((hsys.2.2.1.measurable.comp (measurable_fst.sub (hsys.2.2.2.2.2.1.comp
        (measurable_snd.prodMk measurable_const)))).mul ((measurable_const.mul
        (hsys.2.2.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const))).exp)).mul
        (hsys.2.2.2.1.measurable.comp (measurable_const.sub
          (hsys.2.2.2.2.2.2.1.comp measurable_snd)))).mul
        ((continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas)).comp measurable_snd)
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        infoStateKernel sys u y p.1 p.2 * |σ₁ p.2 - σ₂ p.2|) (volume.prod volume) := by
      refine ⟨hm_joint.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_joint.eNorm.aemeasurable,
        lintegral_lintegral_swap hm_joint.eNorm.aemeasurable]
      have hinner : ∀ ξ, ∫⁻ z, ‖infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ|‖ₑ ∂volume =
          ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|) := fun ξ ↦ by
        have hmψ : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
            ENNReal.ofReal (sys.ψ (z - sys.b ξ u))) :=
          (hsys.2.2.1.measurable.comp (measurable_id.sub_const (sys.b ξ u))).ennreal_ofReal
        have hfac : (fun z ↦ ‖infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ|‖ₑ) =
            fun z ↦ ENNReal.ofReal (sys.ψ (z - sys.b ξ u)) *
              ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|) := by
          ext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg
            (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ)
            (abs_nonneg _))]
          simp only [infoStateKernel_def, infoStateKernelMarginal_def,
            ← ENNReal.ofReal_mul (hsys.2.2.1.nonneg _)]; congr 1; ring
        rw [hfac, lintegral_mul_const _ hmψ, lintegral_ofReal_shift hsys.2.2.1 (sys.b ξ u), one_mul]
      simp_rw [hinner]
      calc
        ∫⁻ ξ, ENNReal.ofReal (infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|)
          ≤ ∫⁻ ξ, ENNReal.ofReal (φHat * l) * ENNReal.ofReal |σ₁ ξ - σ₂ ξ| :=
            lintegral_mono fun ξ ↦ by
              rw [← ENNReal.ofReal_mul (mul_nonneg hφHat_nn hl_nn)]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
              rw [infoStateKernelMarginal_def, mul_comm φHat l]
              exact mul_le_mul (hl ξ u) (hφHat _) (hsys.2.2.2.1.nonneg _) hl_nn
        _ = ENNReal.ofReal (φHat * l) * ∫⁻ ξ, ENNReal.ofReal |σ₁ ξ - σ₂ ξ| :=
            lintegral_const_mul _
              (continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas)).ennreal_ofReal
        _ < ⊤ := by
            have h0 := ofReal_integral_eq_lintegral_ofReal (hσ₁_int.sub hσ₂_int).abs
              (ae_of_all _ fun _ ↦ abs_nonneg _)
            simp only [Pi.sub_apply] at h0
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h0 ▸ ENNReal.ofReal_lt_top)
    have hpoint : ∀ᵐ z ∂volume,
        |gaslightUpdate sys φo u y σ₁ z - gaslightUpdate sys φo u y σ₂ z| ≤
          (φo y)⁻¹ * ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| := by
      filter_upwards [gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u y hσ₁_meas hσ₁_int,
        gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u y hσ₂_meas hσ₂_int]
        with z hz₁ hz₂
      have hk : ∀ {σ : EuclideanSpace ℝ (Fin n) → ℝ},
          Integrable (fun ξ ↦ sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
            gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ) volume →
          Integrable (fun ξ ↦ infoStateKernel sys u y z ξ * σ ξ) volume := fun hz ↦ by
        convert hz.const_mul (φo y) using 1
        ext ξ; simp only [infoStateKernel_def, gaslightLikelihoodRatio_def, div_eq_inv_mul]
        field_simp
      rw [gaslightUpdate_eq_div_kernel, gaslightUpdate_eq_div_kernel, ← mul_sub,
        ← integral_sub (hk hz₁) (hk hz₂), abs_mul, abs_of_nonneg (inv_nonneg.mpr (hφo_nn y))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (hφo_nn y))
      calc
        |∫ ξ, (infoStateKernel sys u y z ξ * σ₁ ξ - infoStateKernel sys u y z ξ * σ₂ ξ)|
          = |∫ ξ, infoStateKernel sys u y z ξ * (σ₁ ξ - σ₂ ξ)| := by
            congr 1; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
        _ ≤ ∫ ξ, |infoStateKernel sys u y z ξ * (σ₁ ξ - σ₂ ξ)| := abs_integral_le_integral_abs
        _ = ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
            integral_congr_ae (ae_of_all _ fun ξ ↦ by
              dsimp only; rw [abs_mul, abs_of_nonneg
                (infoStateKernel_nonneg sys hsys.2.2.1.nonneg hsys.2.2.2.1.nonneg u y z ξ)])
    have hu₁ := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ₁_meas hσ₁_int).1
    have hu₂ := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ₂_meas hσ₂_int).1
    have hint_marg : Integrable (fun ξ ↦ infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|)
        volume := by
      have hm_m : Measurable (fun ξ ↦ infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ|) :=
        (((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (measurable_id.prodMk measurable_const))).exp).mul
          (hsys.2.2.2.1.measurable.comp (measurable_const.sub hsys.2.2.2.2.2.2.1))).mul
          (continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas))
      refine ((hσ₁_int.sub hσ₂_int).abs.const_mul (φHat * l)).mono' hm_m.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, infoStateKernelMarginal_def,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hsys.2.2.2.1.nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (mul_comm φHat l ▸ mul_le_mul (hl ξ u) (hφHat _) (hsys.2.2.2.1.nonneg _) hl_nn)
        (abs_nonneg _)
    have hint_ub : Integrable (fun ξ ↦ l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|) volume := by
      have hm_u : Measurable (fun ξ ↦ l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|) :=
        (measurable_const.mul (hsys.2.2.2.1.measurable.comp
          (measurable_const.sub hsys.2.2.2.2.2.2.1))).mul
          (continuous_abs.measurable.comp (hσ₁_meas.sub hσ₂_meas))
      refine ((hσ₁_int.sub hσ₂_int).abs.const_mul (l * φHat)).mono' hm_u.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs,
        abs_of_nonneg (mul_nonneg hl_nn (hsys.2.2.2.1.nonneg _))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hφHat _) hl_nn) (abs_nonneg _)
    have hdist_le : infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂) ≤
        (φo y)⁻¹ * ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| := by
      rw [infoStateDist_def]
      calc
        ∫ z, |gaslightUpdate sys φo u y σ₁ z - gaslightUpdate sys φo u y σ₂ z|
          ≤ ∫ z, (φo y)⁻¹ * ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
            integral_mono_ae (hu₁.sub hu₂).abs (hprod_int.integral_prod_left.const_mul _) hpoint
        _ = (φo y)⁻¹ * ∫ z, ∫ ξ, infoStateKernel sys u y z ξ * |σ₁ ξ - σ₂ ξ| :=
            integral_const_mul _ _
        _ = (φo y)⁻¹ * ∫ ξ, infoStateKernelMarginal sys u y ξ * |σ₁ ξ - σ₂ ξ| := by
            rw [integral_integral_swap hprod_int]; congr 1
            refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
            dsimp only; rw [integral_mul_const, integral_infoStateKernel sys hsys.2.2.1]
        _ ≤ (φo y)⁻¹ * ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| :=
            mul_le_mul_of_nonneg_left (integral_mono hint_marg hint_ub fun ξ ↦
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl ξ u)
                (hsys.2.2.2.1.nonneg _)) (abs_nonneg _)) (inv_nonneg.mpr (hφo_nn y))
    have h1 := mul_le_mul_of_nonneg_left hdist_le hφo_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hy, one_mul] at h1

lemma phi_mul_infoStateDist_le_bound {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo g : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    (hg_nn : ∀ v, 0 ≤ g v) {C φHat l : ℝ} (hC_nn : 0 ≤ C)
    (h_maj : ∀ y, sys.φ y * (φo y)⁻¹ ≤ g y + C) (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) (u : EuclideanSpace ℝ (Fin m)) (y : ℝ)
    {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ₁_m : Measurable σ₁) (hσ₁_i : Integrable σ₁ volume)
    (hσ₂_m : Measurable σ₂) (hσ₂_i : Integrable σ₂ volume) :
    sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂) ≤
      l * (g y * (φHat * infoStateDist σ₁ σ₂) +
        C * ∫ ξ, sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|) := by
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  let S : ℝ := ∫ ξ, sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|
  have hS_nn : 0 ≤ S := integral_nonneg fun ξ ↦ mul_nonneg (hsys.2.2.2.1.nonneg _) (abs_nonneg _)
  have hS_bd : S ≤ φHat * infoStateDist σ₁ σ₂ := by
    have h1 : Integrable (fun ξ ↦ sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|) volume :=
      ((hσ₁_i.sub hσ₂_i).abs.const_mul φHat).mono ((hsys.2.2.2.1.measurable.comp
        (measurable_const.sub hsys.2.2.2.2.2.2.1)).mul
        (continuous_abs.measurable.comp (hσ₁_m.sub hσ₂_m))).aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg _), abs_abs]
          simpa [Real.norm_of_nonneg (mul_nonneg hφHat_nn (abs_nonneg _)), Pi.sub_apply] using
            mul_le_mul_of_nonneg_right (hφHat _) (abs_nonneg (σ₁ ξ - σ₂ ξ)))
    calc
      S ≤ ∫ ξ, φHat * |σ₁ ξ - σ₂ ξ| := integral_mono h1 ((hσ₁_i.sub hσ₂_i).abs.const_mul φHat)
          fun ξ ↦ mul_le_mul_of_nonneg_right (hφHat _) (abs_nonneg _)
      _ = φHat * infoStateDist σ₁ σ₂ := by rw [integral_const_mul, infoStateDist_def]
  have hker := gaslightUpdate_infoStateDist_mono_mul sys hsys φo hφo_nn hφHat hl u y
    hσ₁_m hσ₁_i hσ₂_m hσ₂_i
  have hS_eq : ∫ ξ, l * sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ| = l * S := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun ξ ↦ by ring)
  rw [hS_eq] at hker
  have hφ_div : sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ₁)
      (gaslightUpdate sys φo u y σ₂) ≤ (g y + C) * (l * S) := by
    by_cases hy : φo y = 0
    · have hzero : ∀ σ, gaslightUpdate sys φo u y σ = 0 := fun σ ↦ by
        ext z; rw [gaslightUpdate_eq_div_kernel, hy, inv_zero, zero_mul, Pi.zero_apply]
      simp only [hzero, infoStateDist_self, mul_zero]
      exact mul_nonneg (add_nonneg (hg_nn y) hC_nn) (mul_nonneg hl_nn hS_nn)
    · have hdist_le : infoStateDist (gaslightUpdate sys φo u y σ₁)
          (gaslightUpdate sys φo u y σ₂) ≤ (φo y)⁻¹ * (l * S) := by
        simpa [mul_assoc] using (mul_le_mul_of_nonneg_left hker
          (inv_nonneg.mpr (hφo_nn y))).trans_eq' (by rw [← mul_assoc, inv_mul_cancel₀ hy, one_mul])
      calc
        sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂)
          ≤ sys.φ y * ((φo y)⁻¹ * (l * S)) :=
              mul_le_mul_of_nonneg_left hdist_le (hsys.2.2.2.1.nonneg y)
        _ = (sys.φ y * (φo y)⁻¹) * (l * S) := by ring
        _ ≤ (g y + C) * (l * S) := mul_le_mul_of_nonneg_right (h_maj y) (mul_nonneg hl_nn hS_nn)
  calc
    sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ₁) (gaslightUpdate sys φo u y σ₂)
      ≤ l * (g y * S + C * S) := hφ_div.trans_eq (by ring)
    _ ≤ l * (g y * (φHat * infoStateDist σ₁ σ₂) + C * S) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hS_bd (hg_nn y)) le_rfl)
          hl_nn

lemma integrable_phi_mul_of_bound {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo g : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    (hg_nn : ∀ v, 0 ≤ g v) (hg_int : Integrable g volume)
    {C φHat l M : ℝ} (hC_nn : 0 ≤ C) (hM_nn : 0 ≤ M)
    (h_maj : ∀ y, sys.φ y * (φo y)⁻¹ ≤ g y + C)
    (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (u : EuclideanSpace ℝ (Fin m)) {σ₁ σ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ₁_meas : Measurable σ₁) (hσ₁_int : Integrable σ₁ volume)
    (hσ₂_meas : Measurable σ₂) (hσ₂_int : Integrable σ₂ volume)
    {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ y, |f y| ≤ M * infoStateDist (gaslightUpdate sys φo u y σ₁)
      (gaslightUpdate sys φo u y σ₂)) :
    Integrable (fun y ↦ sys.φ y * f y) volume ∧
      |∫ y, sys.φ y * f y| ≤ M * (φHat * (∫ y, g y) + C) * l * infoStateDist σ₁ σ₂ := by
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  have hprod := integrable_prod_shift_phi_mul sys hsys (hσ₁_meas.sub hσ₂_meas) (hσ₁_int.sub hσ₂_int)
  let S : ℝ → ℝ := fun y ↦ ∫ ξ, sys.φ (y - sys.h ξ) * |σ₁ ξ - σ₂ ξ|
  have hS_int : Integrable S volume := by
    simpa [S] using hprod.1.integral_prod_left
  let maj : ℝ → ℝ := fun y ↦ M * l * (g y * (φHat * infoStateDist σ₁ σ₂) + C * S y)
  have hmaj_int : Integrable maj volume :=
    ((hg_int.mul_const _).add (hS_int.const_mul C)).const_mul (M * l)
  have hpoint : ∀ y, |sys.φ y * f y| ≤ maj y := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (hsys.2.2.2.1.nonneg y)]
    calc
      sys.φ y * |f y| ≤ sys.φ y * (M * infoStateDist (gaslightUpdate sys φo u y σ₁)
          (gaslightUpdate sys φo u y σ₂)) :=
          mul_le_mul_of_nonneg_left (hf_bd y) (hsys.2.2.2.1.nonneg y)
      _ = M * (sys.φ y * infoStateDist (gaslightUpdate sys φo u y σ₁)
          (gaslightUpdate sys φo u y σ₂)) := by ring
      _ ≤ M * (l * (g y * (φHat * infoStateDist σ₁ σ₂) + C * S y)) :=
          mul_le_mul_of_nonneg_left (phi_mul_infoStateDist_le_bound sys hsys hφo_nn hg_nn hC_nn
            h_maj hφHat hl u y hσ₁_meas hσ₁_int hσ₂_meas hσ₂_int) hM_nn
      _ = maj y := by ring
  have hint : Integrable (fun y ↦ sys.φ y * f y) volume :=
    hmaj_int.mono (hsys.2.2.2.1.measurable.mul hf_meas).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        have hmaj_nn : 0 ≤ maj y := mul_nonneg (mul_nonneg hM_nn hl_nn) (add_nonneg
          (mul_nonneg (hg_nn y) (mul_nonneg hφHat_nn (infoStateDist_nonneg σ₁ σ₂)))
          (mul_nonneg hC_nn (integral_nonneg fun _ ↦ mul_nonneg (hsys.2.2.2.1.nonneg _)
            (abs_nonneg _))))
        simpa [Real.norm_eq_abs, abs_of_nonneg hmaj_nn] using hpoint y)
  refine ⟨hint, ?_⟩
  calc
    |∫ y, sys.φ y * f y| ≤ ∫ y, |sys.φ y * f y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, maj y := integral_mono hint.abs hmaj_int hpoint
    _ = M * l * ((∫ y, g y) * (φHat * infoStateDist σ₁ σ₂) + C * ∫ y, S y) := by
        simp only [maj]
        rw [integral_const_mul, integral_add (hg_int.mul_const _) (hS_int.const_mul C),
          integral_mul_const, integral_const_mul]
    _ = M * (φHat * (∫ y, g y) + C) * l * infoStateDist σ₁ σ₂ := by
        have hS_eq : ∫ y, S y = infoStateDist σ₁ σ₂ := by simpa [S, infoStateDist_def] using hprod.2
        rw [hS_eq]; ring

lemma l1Dist_gaslightUpdate_tendsto {n m K : ℕ} (sys : ControlSystem n m K)
    (hsys : IsControlSystem sys) {φo : ℝ → ℝ} (hφo_nn : ∀ v, 0 ≤ φo v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (hb_cont : ∀ ξ, Continuous (sys.b ξ)) (hL_cont : ∀ ξ, Continuous (sys.L ξ))
    (y : ℝ) {σ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ_meas : Measurable σ)
    (hσ_int : Integrable σ volume) (u₀ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun u ↦ (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int).1.toL1
        (gaslightUpdate sys φo u y σ)) (𝓝 u₀)
      (𝓝 ((gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u₀ y hσ_meas hσ_int).1.toL1
        (gaslightUpdate sys φo u₀ y σ))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let ψL1 := hsys.2.2.1.integrable.toL1 sys.ψ
  have hl_nn : 0 ≤ l := le_trans (Real.exp_pos _).le (hl 0 0)
  have hφHat_nn : 0 ≤ φHat := le_trans (hsys.2.2.2.1.nonneg 0) (hφHat 0)
  let M : ℝ := 2 * l * ((φo y)⁻¹ * φHat)
  have hM_nn : 0 ≤ M := mul_nonneg (mul_nonneg (by positivity) hl_nn)
    (mul_nonneg (inv_nonneg.mpr (hφo_nn y)) hφHat_nn)
  let Δ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u z ξ ↦ |sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) -
      sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀)|
  let F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ := fun u ξ ↦
    (∫ z, Δ u z ξ) * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|
  have hΔ_meas : ∀ u, Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Δ u p.1 p.2) := fun u ↦ by
    have h1 : ∀ u', Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        sys.ψ (p.1 - sys.b p.2 u') * Real.exp (sys.μ * sys.L p.2 u')) := fun u' ↦
      (hsys.2.2.1.measurable.comp (measurable_fst.sub
        (hsys.2.2.2.2.2.1.comp (measurable_snd.prodMk measurable_const)))).mul
        ((measurable_const.mul (hsys.2.2.2.2.2.2.2.1.comp
          (measurable_snd.prodMk measurable_const))).exp)
    exact continuous_abs.measurable.comp ((h1 u).sub (h1 u₀))
  have h1_int : ∀ ξ u', Integrable (fun z ↦ sys.ψ (z - sys.b ξ u') *
      Real.exp (sys.μ * sys.L ξ u')) volume := fun ξ u' ↦ by
    simpa [sub_eq_add_neg] using (hsys.2.2.1.integrable.comp_add_right (-sys.b ξ u')).mul_const _
  have hF_tendsto : ∀ ξ, Tendsto (fun u ↦ F u ξ) (𝓝 u₀) (𝓝 0) := fun ξ ↦ by
    let g : EuclideanSpace ℝ (Fin m) → C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
      fun u ↦ ContinuousMap.id _ - ContinuousMap.const _ (sys.b ξ u)
    have hmp : ∀ u, MeasurePreserving (g u) volume volume := fun u ↦ by
      convert measurePreserving_add_right volume (-sys.b ξ u) using 1
      ext z; simp [g, sub_eq_add_neg]
    have hcomp_t : Tendsto (fun u ↦
        Real.exp (sys.μ * sys.L ξ u) • Lp.compMeasurePreserving (g u) (hmp u) ψL1) (𝓝 u₀)
        (𝓝 (Real.exp (sys.μ * sys.L ξ u₀) • Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1)) :=
      ((Real.continuous_exp.comp
        ((continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin m) ↦ sys.μ).mul
          (hL_cont ξ))).tendsto u₀).smul
        (Tendsto.compMeasurePreservingLp tendsto_const_nhds
          ((continuous_const.sub (ContinuousMap.continuous_const'.comp (hb_cont ξ))).tendsto u₀)
          hmp (hmp u₀) ENNReal.one_ne_top)
    have hnorm_t : Tendsto (fun u ↦
        ‖Real.exp (sys.μ * sys.L ξ u) • Lp.compMeasurePreserving (g u) (hmp u) ψL1 -
          Real.exp (sys.μ * sys.L ξ u₀) • Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1‖)
        (𝓝 u₀) (𝓝 0) := by convert (hcomp_t.sub tendsto_const_nhds).norm using 1; simp
    have hnorm_eq : ∀ u,
        ‖Real.exp (sys.μ * sys.L ξ u) • Lp.compMeasurePreserving (g u) (hmp u) ψL1 -
          Real.exp (sys.μ * sys.L ξ u₀) • Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1‖ =
        ∫ z, Δ u z ξ := fun u ↦ by
      rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
      have hψ_ae : ∀ u', (Lp.compMeasurePreserving (g u') (hmp u') ψL1 :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fun z ↦ sys.ψ (z - sys.b ξ u') := fun u' ↦
        (Lp.coeFn_compMeasurePreserving ψL1 (hmp u')).trans
          ((hmp u').quasiMeasurePreserving.ae_eq_comp (Integrable.coeFn_toL1 hsys.2.2.1.integrable))
      filter_upwards [Lp.coeFn_sub
          (Real.exp (sys.μ * sys.L ξ u) • Lp.compMeasurePreserving (g u) (hmp u) ψL1)
          (Real.exp (sys.μ * sys.L ξ u₀) • Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1),
        Lp.coeFn_smul (Real.exp (sys.μ * sys.L ξ u))
          (Lp.compMeasurePreserving (g u) (hmp u) ψL1),
        Lp.coeFn_smul (Real.exp (sys.μ * sys.L ξ u₀))
          (Lp.compMeasurePreserving (g u₀) (hmp u₀) ψL1),
        hψ_ae u, hψ_ae u₀] with z hsub hs1 hs2 hc1 hc2
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hc1, hc2, Real.norm_eq_abs, mul_comm (Real.exp _), mul_comm (Real.exp _)]
    simpa [F, ← hnorm_eq] using (hnorm_t.mul tendsto_const_nhds).mul tendsto_const_nhds
  have hF_meas : ∀ u, AEStronglyMeasurable (F u) volume := fun u ↦
    (((hΔ_meas u).comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
      |>.integral_prod_right'.measurable.mul ((hsys.2.2.2.1.measurable.comp
        (measurable_const.sub hsys.2.2.2.2.2.2.1)).div_const (φo y))).mul
      (continuous_abs.measurable.comp hσ_meas) |>.aestronglyMeasurable
  have hF_bound : ∀ u ξ, ‖F u ξ‖ ≤ M * |σ ξ| := fun u ξ ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)) (abs_nonneg _))]
    have htri : ∫ z, Δ u z ξ ≤ 2 * l := calc
      ∫ z, Δ u z ξ ≤ ∫ z, (|sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u)| +
          |sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀)|) :=
          integral_mono ((h1_int ξ u).sub (h1_int ξ u₀)).abs
            ((h1_int ξ u).abs.add (h1_int ξ u₀).abs) fun _ ↦ abs_sub _ _
      _ = Real.exp (sys.μ * sys.L ξ u) + Real.exp (sys.μ * sys.L ξ u₀) := by
          have hint_pos : ∀ u', ∫ z, |sys.ψ (z - sys.b ξ u') * Real.exp (sys.μ * sys.L ξ u')| =
              Real.exp (sys.μ * sys.L ξ u') := fun u' ↦ by
            rw [show (fun z ↦ |sys.ψ (z - sys.b ξ u') * Real.exp (sys.μ * sys.L ξ u')|) =
              fun z ↦ sys.ψ (z - sys.b ξ u') * Real.exp (sys.μ * sys.L ξ u') from
              funext fun z ↦ abs_of_nonneg (mul_nonneg (hsys.2.2.1.nonneg _) (Real.exp_pos _).le),
              integral_mul_const, integral_psi_shift hsys.2.2.1, one_mul]
          rw [integral_add (h1_int ξ u).abs (h1_int ξ u₀).abs, hint_pos u, hint_pos u₀]
      _ ≤ l + l := add_le_add (hl ξ u) (hl ξ u₀)
      _ = 2 * l := by ring
    have hlr_le : gaslightLikelihoodRatio sys.φ sys.h φo ξ y ≤ (φo y)⁻¹ * φHat := by
      rw [gaslightLikelihoodRatio_def, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hφHat _) (inv_nonneg.mpr (hφo_nn y))
    simpa [F, M] using mul_le_mul_of_nonneg_right (mul_le_mul htri hlr_le
      (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y) (by positivity))
      (abs_nonneg _)
  have hint_bound : Integrable (fun ξ ↦ M * |σ ξ|) volume := hσ_int.abs.const_mul M
  have hint_F : Tendsto (fun u ↦ ∫ ξ, F u ξ) (𝓝 u₀) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ M * |σ ξ|)
      (Eventually.of_forall hF_meas)
      (Eventually.of_forall fun u ↦ Eventually.of_forall (hF_bound u))
      hint_bound (Eventually.of_forall hF_tendsto)
  filter_upwards [(Metric.tendsto_nhds.mp hint_F) ε hε] with u hu
  have hdist_le :
      dist ((gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int).1.toL1
          (gaslightUpdate sys φo u y σ))
        ((gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u₀ y hσ_meas hσ_int).1.toL1
          (gaslightUpdate sys φo u₀ y σ)) ≤ ∫ ξ, F u ξ := by
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Δ u p.1 p.2 * gaslightLikelihoodRatio sys.φ sys.h φo p.2 y * |σ p.2|)
        (volume.prod volume) := by
      have hm_p : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Δ u p.1 p.2 * gaslightLikelihoodRatio sys.φ sys.h φo p.2 y * |σ p.2|) :=
        ((hΔ_meas u).mul ((hsys.2.2.2.1.measurable.comp
          ((measurable_const : Measurable fun _ :
              EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ y).sub
            (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div_const (φo y))).mul
          ((continuous_abs.measurable.comp hσ_meas).comp measurable_snd)
      refine ⟨hm_p.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm_p.eNorm.aemeasurable,
        lintegral_lintegral_swap hm_p.eNorm.aemeasurable]
      have hinner : ∀ ξ, ∫⁻ z, ‖Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|‖ₑ
            ∂volume = ENNReal.ofReal (F u ξ) := fun ξ ↦ by
        have hm_z : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (Δ u z ξ)) :=
          ((hΔ_meas u).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        have hfac : (fun z ↦ ‖Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|‖ₑ) =
            fun z ↦ ENNReal.ofReal (Δ u z ξ) *
              ENNReal.ofReal (gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ|) := by
          ext z; rw [Real.eNorm_eq_ofReal_abs, mul_assoc, abs_of_nonneg (mul_nonneg (abs_nonneg _)
            (mul_nonneg (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)
              (abs_nonneg _))), ENNReal.ofReal_mul (abs_nonneg _)]
        have hint_z : Integrable (fun z ↦ Δ u z ξ) volume := ((h1_int ξ u).sub (h1_int ξ u₀)).abs
        rw [hfac, lintegral_mul_const _ hm_z,
          ← ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun _ ↦ abs_nonneg _),
          ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ abs_nonneg _)]
        simp only [F, Δ, mul_assoc]
      simp_rw [hinner]
      have hint_Fu : Integrable (F u) volume := hint_bound.mono (hF_meas u)
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hM_nn (abs_nonneg _))]; exact hF_bound u ξ)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Fu (ae_of_all _ fun ξ ↦
        mul_nonneg (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
          (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)) (abs_nonneg _))]
      exact ENNReal.ofReal_lt_top
    have hpoint : ∀ᵐ z ∂volume, |gaslightUpdate sys φo u y σ z - gaslightUpdate sys φo u₀ y σ z| ≤
        ∫ ξ, Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ| := by
      filter_upwards [gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int,
        gaslightUpdate_ae_integrable sys hsys hφo_nn hφHat hl u₀ y hσ_meas hσ_int]
        with z hz1 hz₂
      rw [gaslightUpdate_def, gaslightUpdate_def, ← integral_sub hz1 hz₂]
      calc
        |∫ ξ, (sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
              gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ -
            sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀) *
              gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ)|
          ≤ ∫ ξ, |sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
                gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ -
              sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀) *
                gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ| :=
            abs_integral_le_integral_abs
        _ = ∫ ξ, Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ| :=
            integral_congr_ae (ae_of_all _ fun ξ ↦ by
              dsimp only [Δ]
              rw [show sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) *
                  gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ -
                sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀) *
                  gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ =
                (sys.ψ (z - sys.b ξ u) * Real.exp (sys.μ * sys.L ξ u) -
                  sys.ψ (z - sys.b ξ u₀) * Real.exp (sys.μ * sys.L ξ u₀)) *
                  gaslightLikelihoodRatio sys.φ sys.h φo ξ y * σ ξ by ring,
                abs_mul, abs_mul, abs_of_nonneg
                  (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)])
    have hu1 := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u y hσ_meas hσ_int).1
    have hu2 := (gaslightUpdate_integrable sys hsys hφo_nn hφHat hl u₀ y hσ_meas hσ_int).1
    calc
      ∫ z, ‖(gaslightUpdate sys φo u y σ - gaslightUpdate sys φo u₀ y σ) z‖
        = ∫ z, |gaslightUpdate sys φo u y σ z - gaslightUpdate sys φo u₀ y σ z| := by
          simp [Real.norm_eq_abs]
      _ ≤ ∫ z, ∫ ξ, Δ u z ξ * gaslightLikelihoodRatio sys.φ sys.h φo ξ y * |σ ξ| :=
          integral_mono_ae (hu1.sub hu2).abs hprod_int.integral_prod_left hpoint
      _ = ∫ ξ, F u ξ := by
          rw [integral_integral_swap hprod_int]
          refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
          dsimp only [F]; simp_rw [mul_assoc]; rw [integral_mul_const]
  have hF_nn : 0 ≤ ∫ ξ, F u ξ := integral_nonneg fun ξ ↦ mul_nonneg (mul_nonneg
    (integral_nonneg fun _ ↦ abs_nonneg _)
    (gaslightLikelihoodRatio_nonneg hsys.2.2.2.1.nonneg hφo_nn sys.h ξ y)) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hF_nn] at hu
  exact lt_of_le_of_lt hdist_le hu

/-! ### Information-state policies, effort admissibility, and control rollouts -/

/-- Information-state feedback policy mapping stage `k : Fin K` and current information state
`σ : EuclideanSpace ℝ (Fin n) → ℝ` to a control vector in `EuclideanSpace ℝ (Fin m)`. -/
abbrev InfoStatePolicy (n m K : ℕ) :=
  Fin K → (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin m)

/-- Admissibility of an information-state policy `π`: values lie in `sys.U k`, and on integrable
information states `π k` factors through a Borel-measurable functional on `L¹(ℝⁿ)`. -/
def IsAdmissibleInfoPolicy {n m K : ℕ} (sys : ControlSystem n m K)
    (π : InfoStatePolicy n m K) : Prop :=
  (∀ k σ, π k σ ∈ sys.U k) ∧
    ∃ F : Fin K → (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) → EuclideanSpace ℝ (Fin m),
      (∀ k, @Measurable _ _ (borel _) _ (F k)) ∧
        ∀ k (σ : EuclideanSpace ℝ (Fin n) → ℝ) (hσ : Integrable σ volume),
          π k σ = F k (hσ.toL1 σ)

lemma isAdmissibleInfoPolicy_iff {n m K : ℕ} (sys : ControlSystem n m K)
    (π : InfoStatePolicy n m K) :
    IsAdmissibleInfoPolicy sys π ↔
      (∀ k σ, π k σ ∈ sys.U k) ∧
        ∃ F : Fin K → (EuclideanSpace ℝ (Fin n) →₁[volume] ℝ) → EuclideanSpace ℝ (Fin m),
          (∀ k, @Measurable _ _ (borel _) _ (F k)) ∧
            ∀ k (σ : EuclideanSpace ℝ (Fin n) → ℝ) (hσ : Integrable σ volume),
              π k σ = F k (hσ.toL1 σ) := Iff.rfl

/-- Admissibility of a gaslighter effort sequence `φo : GaslightingEffort K` as a sequence of
probability density functions on `ℝ`. -/
abbrev IsAdmissibleEffortDensity {K : ℕ} (φo : GaslightingEffort K) : Prop :=
  IsGaslightingEffort φo

lemma isAdmissibleEffortDensity_iff {K : ℕ} (φo : GaslightingEffort K) :
    IsAdmissibleEffortDensity φo ↔ ∀ k : Fin K, IsProbDensity (φo k) :=
  isGaslightingEffort_iff φo

/-- Open-loop causal control generated by a stage-wise action sequence `uo`. -/
def openLoopControl {m K : ℕ} (uo : Fin K → EuclideanSpace ℝ (Fin m)) : CausalControl m K :=
  fun k _ ↦ uo k

@[simp]
lemma openLoopControl_apply {m K : ℕ} (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) (hist : Fin k → ℝ) : openLoopControl uo k hist = uo k := rfl

lemma isAdmissibleControl_openLoopControl {n m K : ℕ} (sys : ControlSystem n m K)
    {uo : Fin K → EuclideanSpace ℝ (Fin m)} (huo : ∀ k, uo k ∈ sys.U k) :
    IsAdmissibleControl sys (openLoopControl uo) := by
  rw [isAdmissibleControl_iff]; exact fun k ↦ ⟨measurable_const, fun _ ↦ huo k⟩

/-- Constant-in-`σ` information-state policy induced by a stage-wise action sequence `uo`. -/
def openLoopInfoPolicy {n m K : ℕ} (uo : Fin K → EuclideanSpace ℝ (Fin m)) :
    InfoStatePolicy n m K :=
  fun k _ ↦ uo k

@[simp]
lemma openLoopInfoPolicy_apply {n m K : ℕ} (uo : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) (σ : EuclideanSpace ℝ (Fin n) → ℝ) : openLoopInfoPolicy uo k σ = uo k := rfl

lemma isAdmissibleInfoPolicy_openLoopInfoPolicy {n m K : ℕ} (sys : ControlSystem n m K)
    {uo : Fin K → EuclideanSpace ℝ (Fin m)} (huo : ∀ k, uo k ∈ sys.U k) :
    IsAdmissibleInfoPolicy sys (openLoopInfoPolicy uo) :=
  ⟨fun k _ ↦ huo k, fun k _ ↦ uo k, fun _ ↦ measurable_const, fun _ _ _ ↦ rfl⟩

/-- Zero-padded extension of a finite observation prefix `hist : Fin k → ℝ` to `Fin K → ℝ`. -/
def extendObs {K : ℕ} (k : Fin K) (hist : Fin k → ℝ) : Fin K → ℝ :=
  fun i ↦ if hi : i.1 < k.1 then hist ⟨i.1, hi⟩ else 0

lemma extendObs_lt {K : ℕ} (k : Fin K) (hist : Fin k → ℝ) {i : Fin K} (hi : i.1 < k.1) :
    extendObs k hist i = hist ⟨i.1, hi⟩ := by simp [extendObs, hi]

lemma measurable_extendObs {K : ℕ} (k : Fin K) : Measurable (extendObs k) := by
  rw [measurable_pi_iff]; intro i
  by_cases hi : i.1 < k.1
  · simp only [extendObs, hi, ↓reduceDIte]; exact measurable_pi_apply (⟨i.1, hi⟩ : Fin k)
  · simp only [extendObs, hi, ↓reduceDIte]; exact measurable_const

/-- Zero-padded extension of a natural-indexed observation prefix `hist : Fin k → ℝ` to
`Fin K → ℝ`. -/
def extendObsNat {K : ℕ} (k : ℕ) (hist : Fin k → ℝ) : Fin K → ℝ :=
  fun i ↦ if hi : i.1 < k then hist ⟨i.1, hi⟩ else 0

lemma extendObsNat_lt {K k : ℕ} (hist : Fin k → ℝ) {i : Fin K} (hi : i.1 < k) :
    extendObsNat k hist i = hist ⟨i.1, hi⟩ := by simp [extendObsNat, hi]

lemma extendObsNat_snoc_self {K k : ℕ} (hk : k < K) (hist : Fin k → ℝ) (y : ℝ) :
    extendObsNat (k + 1) (Fin.snoc (α := fun _ ↦ ℝ) hist y) ⟨k, hk⟩ = y := by
  rw [extendObsNat_lt _ (Nat.lt_succ_self k)]
  exact Fin.snoc_last (α := fun _ ↦ ℝ) y hist

/-- Gaslighted information-state sequence rolled out from `sys.ρ` under an information-state
policy `π` and observation path `y : Fin K → ℝ`. -/
def infoPolicySeq {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (y : Fin K → ℝ) : ℕ → EuclideanSpace ℝ (Fin n) → ℝ
  | 0 => sys.ρ
  | k + 1 =>
    if hk : k < K then
      gaslightUpdate sys (φo ⟨k, hk⟩) (π ⟨k, hk⟩ (infoPolicySeq sys φo π y k)) (y ⟨k, hk⟩)
        (infoPolicySeq sys φo π y k)
    else
      infoPolicySeq sys φo π y k

@[simp]
lemma infoPolicySeq_zero {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (y : Fin K → ℝ) : infoPolicySeq sys φo π y 0 = sys.ρ := rfl

lemma infoPolicySeq_succ_of_lt {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (y : Fin K → ℝ) {k : ℕ} (hk : k < K) :
    infoPolicySeq sys φo π y (k + 1) =
      gaslightUpdate sys (φo ⟨k, hk⟩) (π ⟨k, hk⟩ (infoPolicySeq sys φo π y k)) (y ⟨k, hk⟩)
        (infoPolicySeq sys φo π y k) := by simp [infoPolicySeq, hk]

lemma infoPolicySeq_of_ge {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (y : Fin K → ℝ) {k : ℕ} (hk : K ≤ k) :
    infoPolicySeq sys φo π y (k + 1) = infoPolicySeq sys φo π y k := by
  simp [infoPolicySeq, not_lt.mpr hk]

lemma infoPolicySeq_nonneg {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (hρ : ∀ x, 0 ≤ sys.ρ x) (hψ : ∀ w, 0 ≤ sys.ψ w)
    (hφ : ∀ v, 0 ≤ sys.φ v) (hφo : ∀ j v, 0 ≤ φo j v) (y : Fin K → ℝ) :
    ∀ k z, 0 ≤ infoPolicySeq sys φo π y k z
  | 0, z => hρ z
  | k + 1, z => by
    by_cases hk : k < K
    · rw [infoPolicySeq_succ_of_lt sys φo π y hk]
      exact gaslightUpdate_nonneg sys hψ hφ (hφo ⟨k, hk⟩) _ _
        (infoPolicySeq_nonneg sys φo π hρ hψ hφ hφo y k) z
    · rw [infoPolicySeq_of_ge sys φo π y (not_lt.mp hk)]
      exact infoPolicySeq_nonneg sys φo π hρ hψ hφ hφo y k z

lemma infoPolicySeq_integrable {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (hsys : IsControlSystem sys) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat) (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l)
    (y : Fin K → ℝ) :
    ∀ k, Integrable (infoPolicySeq sys φo π y k) volume ∧ Measurable (infoPolicySeq sys φo π y k)
  | 0 => ⟨hsys.2.1.integrable, hsys.2.1.measurable⟩
  | k + 1 => by
    have ih := infoPolicySeq_integrable sys φo π hsys hφo_nn hφHat hl y k
    by_cases hk : k < K
    · rw [infoPolicySeq_succ_of_lt sys φo π y hk]
      exact gaslightUpdate_integrable sys hsys (hφo_nn ⟨k, hk⟩) hφHat hl _ _ ih.2 ih.1
    · rw [infoPolicySeq_of_ge sys φo π y (not_lt.mp hk)]; exact ih

lemma infoPolicySeq_congr_lt {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) {y₁ y₂ : Fin K → ℝ} :
    ∀ k : ℕ, k ≤ K → (∀ i : Fin K, i.1 < k → y₁ i = y₂ i) →
      infoPolicySeq sys φo π y₁ k = infoPolicySeq sys φo π y₂ k
  | 0, _, _ => rfl
  | k + 1, hk, h => by
    have hk' : k < K := hk
    rw [infoPolicySeq_succ_of_lt sys φo π y₁ hk', infoPolicySeq_succ_of_lt sys φo π y₂ hk',
      infoPolicySeq_congr_lt sys φo π k (Nat.le_of_lt hk') fun i hi ↦ h i (Nat.lt_succ_of_lt hi),
      h ⟨k, hk'⟩ (Nat.lt_succ_self k)]

/-- Causal control policy induced by rolling out an information-state policy `π` under
gaslighting effort `φo`. -/
def infoPolicyToCausal {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) : CausalControl m K :=
  fun k hist ↦ π k (infoPolicySeq sys φo π (extendObs k hist) k.1)

lemma infoPolicyToCausal_apply {n m K : ℕ} (sys : ControlSystem n m K) (φo : GaslightingEffort K)
    (π : InfoStatePolicy n m K) (k : Fin K) (hist : Fin k → ℝ) :
    infoPolicyToCausal sys φo π k hist = π k (infoPolicySeq sys φo π (extendObs k hist) k.1) := rfl

lemma infoPolicyToCausal_obsPrefix {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (y : Fin K → ℝ) (k : Fin K) :
    infoPolicyToCausal sys φo π k (obsPrefix y k) = π k (infoPolicySeq sys φo π y k.1) := by
  rw [infoPolicyToCausal_apply]; congr 1
  exact infoPolicySeq_congr_lt sys φo π k.1 (Nat.le_of_lt k.2) fun i hi ↦ by
    rw [extendObs_lt k (obsPrefix y k) hi, obsPrefix_apply]

lemma gaslightSeq_infoPolicyToCausal {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (y : Fin K → ℝ) :
    ∀ k : ℕ, k ≤ K →
      gaslightSeq sys φo (infoPolicyToCausal sys φo π) y k = infoPolicySeq sys φo π y k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < K := hk
    rw [gaslightSeq_succ_of_lt sys φo _ y hk', infoPolicySeq_succ_of_lt sys φo π y hk',
      gaslightSeq_infoPolicyToCausal sys φo π y k (Nat.le_of_lt hk'),
      infoPolicyToCausal_obsPrefix]

lemma gaslightSeq_openLoopControl_eq_infoPolicySeq {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (uo : Fin K → EuclideanSpace ℝ (Fin m)) (y : Fin K → ℝ) :
    ∀ k : ℕ, k ≤ K →
      gaslightSeq sys φo (openLoopControl uo) y k =
        infoPolicySeq sys φo (openLoopInfoPolicy uo) y k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < K := hk
    rw [gaslightSeq_succ_of_lt sys φo _ y hk', infoPolicySeq_succ_of_lt sys φo _ y hk',
      gaslightSeq_openLoopControl_eq_infoPolicySeq sys φo uo y k (Nat.le_of_lt hk')]; rfl

lemma measurable_gaslightUpdate_comp {Ω : Type*} [MeasurableSpace Ω] {n m K : ℕ}
    (sys : ControlSystem n m K) (hsys : IsControlSystem sys) {φo : ℝ → ℝ}
    (hφo_meas : Measurable φo) {uω : Ω → EuclideanSpace ℝ (Fin m)} (hu : Measurable uω)
    {yω : Ω → ℝ} (hy : Measurable yω) {σ : Ω → EuclideanSpace ℝ (Fin n) → ℝ}
    (hσ : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦ σ p.1 p.2)) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) ↦
      gaslightUpdate sys φo (uω p.1) (yω p.1) (σ p.1) p.2) := by
  have hj : Measurable (fun r : (Ω × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
      sys.ψ (r.1.2 - sys.b r.2 (uω r.1.1)) * Real.exp (sys.μ * sys.L r.2 (uω r.1.1)) *
        gaslightLikelihoodRatio sys.φ sys.h φo r.2 (yω r.1.1) * σ r.1.1 r.2) :=
    (((hsys.2.2.1.measurable.comp ((measurable_snd.comp measurable_fst).sub
      (hsys.2.2.2.2.2.1.comp
        (measurable_snd.prodMk (hu.comp (measurable_fst.comp measurable_fst)))))).mul
      (((measurable_const : Measurable (fun _ :
          (Ω × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ sys.μ)).mul
        (hsys.2.2.2.2.2.2.2.1.comp
          (measurable_snd.prodMk (hu.comp (measurable_fst.comp measurable_fst))))).exp)).mul
      ((hsys.2.2.2.1.measurable.comp ((hy.comp (measurable_fst.comp measurable_fst)).sub
        (hsys.2.2.2.2.2.2.1.comp measurable_snd))).div
        (hφo_meas.comp (hy.comp (measurable_fst.comp measurable_fst))))).mul
      (hσ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_uncurry_infoPolicySeq {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (hsys : IsControlSystem sys)
    (hπ : IsAdmissibleInfoPolicy sys π) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) :
    ∀ k : ℕ, k ≤ K →
      Measurable (fun p : (Fin K → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        infoPolicySeq sys φo π p.1 k p.2)
  | 0, _ => hsys.2.1.measurable.comp measurable_snd
  | k + 1, hk => by
    have hk' : k < K := hk
    have ih := measurable_uncurry_infoPolicySeq sys φo π hsys hπ hφo_nn hφo_meas hφHat hl k
      (Nat.le_of_lt hk')
    simp_rw [infoPolicySeq_succ_of_lt sys φo π _ hk']
    rcases hπ.2 with ⟨F, hF_meas, hF_eq⟩
    have hu_meas : Measurable (fun y : Fin K → ℝ ↦
        π ⟨k, hk'⟩ (infoPolicySeq sys φo π y k)) := by
      have heq : (fun y : Fin K → ℝ ↦ π ⟨k, hk'⟩ (infoPolicySeq sys φo π y k)) =
          fun y ↦ F ⟨k, hk'⟩ ((infoPolicySeq_integrable sys φo π hsys hφo_nn hφHat hl y k).1.toL1
            (infoPolicySeq sys φo π y k)) :=
        funext fun y ↦ hF_eq ⟨k, hk'⟩ _
          (infoPolicySeq_integrable sys φo π hsys hφo_nn hφHat hl y k).1
      rw [heq]
      exact (hF_meas ⟨k, hk'⟩).comp (toL1_measurable_borel_of_joint ih
        fun y ↦ (infoPolicySeq_integrable sys φo π hsys hφo_nn hφHat hl y k).1)
    exact measurable_gaslightUpdate_comp sys hsys (hφo_meas ⟨k, hk'⟩) hu_meas
      (measurable_pi_apply ⟨k, hk'⟩) (σ := fun y ↦ infoPolicySeq sys φo π y k) ih

lemma isAdmissibleControl_infoPolicyToCausal {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (π : InfoStatePolicy n m K) (hsys : IsControlSystem sys)
    (hπ : IsAdmissibleInfoPolicy sys π) (hφo_nn : ∀ j v, 0 ≤ φo j v)
    (hφo_meas : ∀ j, Measurable (φo j)) {φHat l : ℝ} (hφHat : ∀ v, sys.φ v ≤ φHat)
    (hl : ∀ x v, Real.exp (sys.μ * sys.L x v) ≤ l) :
    IsAdmissibleControl sys (infoPolicyToCausal sys φo π) := by
  rw [isAdmissibleControl_iff]; intro k; refine ⟨?_, fun hist ↦ hπ.1 k _⟩
  rcases hπ.2 with ⟨F, hF_meas, hF_eq⟩
  have hm := measurable_uncurry_infoPolicySeq sys φo π hsys hπ hφo_nn hφo_meas hφHat hl
    k.1 (Nat.le_of_lt k.2)
  have hm_hist : Measurable (fun p : (Fin k → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      infoPolicySeq sys φo π (extendObs k p.1) k.1 p.2) :=
    hm.comp (((measurable_extendObs k).comp measurable_fst).prodMk measurable_snd)
  have heq : infoPolicyToCausal sys φo π k = fun hist ↦ F k
      ((infoPolicySeq_integrable sys φo π hsys hφo_nn hφHat hl (extendObs k hist) k.1).1.toL1
        (infoPolicySeq sys φo π (extendObs k hist) k.1)) :=
    funext fun hist ↦ hF_eq k _
      (infoPolicySeq_integrable sys φo π hsys hφo_nn hφHat hl (extendObs k hist) k.1).1
  rw [heq]
  exact (hF_meas k).comp (toL1_measurable_borel_of_joint hm_hist
    fun hist ↦ (infoPolicySeq_integrable sys φo π hsys hφo_nn hφHat hl (extendObs k hist) k.1).1)

/-! ### Horizon-peeling tail systems and causal rollouts -/

/-- One-step shifted control system obtained by dropping stage `0`. -/
def tailSystem {n m K : ℕ} (sys : ControlSystem n m (K + 1)) : ControlSystem n m K where
  b := sys.b; h := sys.h; L := sys.L; Φ := sys.Φ; μ := sys.μ
  ρ := sys.ρ; ψ := sys.ψ; φ := sys.φ; U := fun k ↦ sys.U k.succ

@[simp] lemma tailSystem_b {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (tailSystem sys).b = sys.b := rfl
@[simp] lemma tailSystem_h {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (tailSystem sys).h = sys.h := rfl
@[simp] lemma tailSystem_L {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (tailSystem sys).L = sys.L := rfl
@[simp] lemma tailSystem_Φ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (tailSystem sys).Φ = sys.Φ := rfl
@[simp] lemma tailSystem_μ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (tailSystem sys).μ = sys.μ := rfl
@[simp] lemma tailSystem_ρ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (tailSystem sys).ρ = sys.ρ := rfl
@[simp] lemma tailSystem_ψ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (tailSystem sys).ψ = sys.ψ := rfl
@[simp] lemma tailSystem_φ {n m K : ℕ} (sys : ControlSystem n m (K + 1)) :
    (tailSystem sys).φ = sys.φ := rfl
@[simp] lemma tailSystem_U {n m K : ℕ} (sys : ControlSystem n m (K + 1)) (k : Fin K) :
    (tailSystem sys).U k = sys.U k.succ := rfl

lemma isControlSystem_tail {n m K : ℕ} {sys : ControlSystem n m (K + 1)}
    (hsys : IsControlSystem sys) : IsControlSystem (tailSystem sys) :=
  ⟨hsys.1, hsys.2.1, hsys.2.2.1, hsys.2.2.2.1, fun k ↦ hsys.2.2.2.2.1 k.succ,
    hsys.2.2.2.2.2.1, hsys.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2.2⟩

/-- One-step shifted causal control obtained by fixing stage-`0` observation `y₀`. -/
def tailControl {m K : ℕ} (u : CausalControl m (K + 1)) (y₀ : ℝ) : CausalControl m K :=
  fun k hist ↦ u k.succ (Fin.cons y₀ hist)

@[simp]
lemma tailControl_apply {m K : ℕ} (u : CausalControl m (K + 1)) (y₀ : ℝ) (k : Fin K)
    (hist : Fin k → ℝ) : tailControl u y₀ k hist = u k.succ (Fin.cons y₀ hist) := rfl

lemma obsPrefix_cons {K : ℕ} (y₀ : ℝ) (y' : Fin K → ℝ) (k : Fin K) :
    obsPrefix (Fin.cons y₀ y') k.succ = Fin.cons y₀ (obsPrefix y' k) := by
  ext i; refine Fin.cases (by simp [obsPrefix_apply]) (fun j ↦ ?_) i
  rw [obsPrefix_apply, Fin.cons_succ, obsPrefix_apply]; rfl

lemma gaslightSeqFrom_tail {n m K : ℕ} (sys : ControlSystem n m (K + 1))
    (φo : GaslightingEffort (K + 1)) (u : CausalControl m (K + 1))
    (σ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (y₀ : ℝ) (y' : Fin K → ℝ) :
    ∀ k : ℕ, k ≤ K →
      gaslightSeqFrom sys φo u σ₀ (Fin.cons y₀ y') (k + 1) =
        gaslightSeqFrom (tailSystem sys) (Fin.tail φo) (tailControl u y₀)
          (gaslightUpdate sys (φo ⟨0, Nat.zero_lt_succ K⟩)
            (u ⟨0, Nat.zero_lt_succ K⟩ Fin.elim0) y₀ σ₀) y' k
  | 0, _ => by
    rw [gaslightSeqFrom_succ_of_lt sys φo u σ₀ (Fin.cons y₀ y') (Nat.zero_lt_succ K),
      gaslightSeqFrom_zero]
    have hpre : obsPrefix (Fin.cons y₀ y') ⟨0, Nat.zero_lt_succ K⟩ = Fin.elim0 :=
      Subsingleton.elim _ _
    rw [hpre]; rfl
  | k + 1, hk => by
    have hk' : k < K := hk
    rw [gaslightSeqFrom_succ_of_lt sys φo u σ₀ (Fin.cons y₀ y') (Nat.succ_lt_succ hk'),
      gaslightSeqFrom_succ_of_lt (tailSystem sys) _ _ _ y' hk',
      gaslightSeqFrom_tail sys φo u σ₀ y₀ y' k (Nat.le_of_lt hk'),
      ← Fin.succ_mk K k hk', obsPrefix_cons y₀ y' ⟨k, hk'⟩, tailControl_apply]
    simp only [Fin.tail, Fin.succ_mk]; rfl

lemma measurable_uncurry_gaslightSeqFrom {n m K : ℕ} (sys : ControlSystem n m K)
    (φo : GaslightingEffort K) (u : CausalControl m K) (hsys : IsControlSystem sys)
    (hφo_meas : ∀ j, Measurable (φo j)) (hu : ∀ k, Measurable (u k))
    {σ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hσ₀_m : Measurable σ₀) :
    ∀ k : ℕ, k ≤ K →
      Measurable (fun p : (Fin K → ℝ) × EuclideanSpace ℝ (Fin n) ↦
        gaslightSeqFrom sys φo u σ₀ p.1 k p.2)
  | 0, _ => hσ₀_m.comp measurable_snd
  | k + 1, hk => by
    have hk' : k < K := hk
    have ih := measurable_uncurry_gaslightSeqFrom sys φo u hsys hφo_meas hu hσ₀_m k
      (Nat.le_of_lt hk')
    simp_rw [gaslightSeqFrom_succ_of_lt sys φo u σ₀ _ hk']
    have huq : Measurable (fun p : (Fin K → ℝ) ↦ u ⟨k, hk'⟩ (obsPrefix p ⟨k, hk'⟩)) :=
      (hu ⟨k, hk'⟩).comp (measurable_obsPrefix ⟨k, hk'⟩)
    exact measurable_gaslightUpdate_comp sys hsys (hφo_meas ⟨k, hk'⟩) huq
      (measurable_pi_apply ⟨k, hk'⟩) (σ := fun y ↦ gaslightSeqFrom sys φo u σ₀ y k) ih

end

end Papers.arxiv_2304_01134
