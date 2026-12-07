module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v3), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08353.DiffusionGenerator

import PaperLib.Probability.BrownianMotion.EuclideanHarmonicExit
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stopping-Time Dynkin Formula and Bounded-Domain Elliptic BVP (`arXiv:2306.08353v3`, Section III-B)

This module formalizes the stopping-time Dynkin expectation identity and the general-drift bounded
open-domain elliptic Dirichlet boundary value representation from Section III-B (`section3.tex`,
lines 186–245) of Lee, Lo, Wu, and Hsieh (`arXiv:2306.08353v3`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_08353.adapted_driftedIsotropicBrownian`,
  `Papers.arxiv_2306_08353.measurable_driftedIsotropicBrownian`,
  `Papers.arxiv_2306_08353.continuous_driftedIsotropicBrownian`
- `Papers.arxiv_2306_08353.integral_stopped_le_driftedIsotropicBrownian_eq`,
  `Papers.arxiv_2306_08353.integral_stopped_driftedIsotropicBrownian_eq`,
  `Papers.arxiv_2306_08353.integral_stopped_driftedIsotropicBrownian_eq_Icc`
- `Papers.arxiv_2306_08353.ae_firstExitTime_driftedIsotropicBrownian_lt_top_of_isBounded`,
  `Papers.arxiv_2306_08353.integrable_firstExitTime_driftedIsotropicBrownian_of_isBounded`
- `Papers.arxiv_2306_08353.integral_stopped_eq_of_solvesEllipticDirichletBVP_of_isBounded`

## Source correspondence

- `section3.tex`, lines 186–245 (Dynkin's formula, stopped expectation, elliptic Dirichlet BVP,
  and bounded-domain boundary representation).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Gradient NNReal RealInnerProductSpace Topology

section StoppingTimeDynkin

/-- Filtration adaptedness of `driftedIsotropicBrownian` from coordinate adaptedness of `W`. -/
theorem adapted_driftedIsotropicBrownian {D : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {W : Fin D → ℝ≥0 → Ω → ℝ} (hadp : ∀ i, Adapted ℱ (W i)) :
    Adapted ℱ (driftedIsotropicBrownian x v σ₀ W) := fun t ↦
  (@measurable_const _ Ω _ (ℱ t) (x + (t : ℝ) • v)).add
    ((adapted_euclideanDisplacedProcess 0 hadp t).const_smul σ₀)

/-- Fixed-time measurability of `driftedIsotropicBrownian` from coordinate measurability of `W`. -/
theorem measurable_driftedIsotropicBrownian {D : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) {W : Fin D → ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ i t, Measurable (W i t)) (t : ℝ≥0) :
    Measurable (driftedIsotropicBrownian x v σ₀ W t) :=
  measurable_const.add ((measurable_euclideanDisplacedProcess 0 hmeas t).const_smul σ₀)

/-- Sample-path continuity of `driftedIsotropicBrownian` from coordinate path continuity of `W`. -/
theorem continuous_driftedIsotropicBrownian {D : ℕ} {Ω : Type*}
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) {W : Fin D → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : ∀ i, Continuous (W i · ω)) :
    Continuous (fun t ↦ driftedIsotropicBrownian x v σ₀ W t ω) :=
  (continuous_const.add (NNReal.continuous_coe.smul continuous_const)).add
    ((continuous_euclideanDisplacedProcess 0 hcont).const_smul σ₀)

private lemma cont_and_cs_isotropicDiffusionOp {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    Continuous (isotropicDiffusionOp v σ₀ f) ∧ HasCompactSupport (isotropicDiffusionOp v σ₀ f) :=
  ⟨(continuous_const.mul hf.continuous_laplacian).add
    (continuous_const.inner (hf.continuous_gradient (by norm_num))),
   HasCompactSupport.add hcs.laplacian.mul_left
    (hcs.mono_of_forall_gradient fun _ _ hg0 ↦ by simp [hg0])⟩

private lemma untopD_min_nat_top (n : ℕ) :
    (min (⊤ : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0 = (n : ℝ≥0) := by
  rw [min_top_left]; exact WithTop.untopD_coe 0 (n : ℝ≥0)

private lemma untopD_min_nat_coe (r : ℝ≥0) (n : ℕ) :
    (min (r : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0 = min r (n : ℝ≥0) := by
  rw [← WithTop.coe_min]; exact WithTop.untopD_coe 0 (min r (n : ℝ≥0))

private lemma firstExitTime_drifted_congr {D : ℕ} {Ω : Type*}
    (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) {B W : Fin D → ℝ≥0 → Ω → ℝ}
    (U : Set (EuclideanSpace ℝ (Fin D))) {ω : Ω} (hω : ∀ i t, B i t ω = W i t ω) :
    firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω =
      firstExitTime (driftedIsotropicBrownian x v σ₀ W) U ω := by
  have hp : ∀ t, driftedIsotropicBrownian x v σ₀ B t ω =
      driftedIsotropicBrownian x v σ₀ W t ω := fun t ↦ by
    ext i; simp [driftedIsotropicBrownian_apply, hω i t]
  simp only [firstExitTime_apply]; simp_rw [hp]

private def scaledPathIntegral {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    (g : EuclideanSpace ℝ (Fin D) → ℝ)
    (p : (EuclideanSpace ℝ (Fin D) × ℝ≥0) × C(ℝ≥0, EuclideanSpace ℝ (Fin D))) : ℝ :=
  (p.1.2 : ℝ) * ∫ s in (0 : ℝ)..1,
    g (p.1.1 + ((p.1.2 : ℝ) * s) • v + σ₀ • p.2 ((p.1.2 : ℝ) * s).toNNReal)

private lemma continuous_scaledPathIntegral {D : ℕ} (v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) :
    Continuous (scaledPathIntegral v σ₀ g) := by
  have hinner : Continuous
      (fun q : ((EuclideanSpace ℝ (Fin D) × ℝ≥0) × C(ℝ≥0, EuclideanSpace ℝ (Fin D))) × ℝ ↦
        g (q.1.1.1 + ((q.1.1.2 : ℝ) * q.2) • v +
          σ₀ • q.1.2 (((q.1.1.2 : ℝ) * q.2).toNNReal))) :=
    hg.comp (((continuous_fst.comp (continuous_fst.comp continuous_fst)).add
      (((NNReal.continuous_coe.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul
        continuous_snd).smul continuous_const)).add
      ((continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_real_toNNReal.comp ((NNReal.continuous_coe.comp
          (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul
            continuous_snd)))).const_smul σ₀))
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint : Continuous
      (fun p : (EuclideanSpace ℝ (Fin D) × ℝ≥0) × C(ℝ≥0, EuclideanSpace ℝ (Fin D)) ↦
        ∫ s in (0 : ℝ)..1,
          g (p.1.1 + ((p.1.2 : ℝ) * s) • v + σ₀ • p.2 ((p.1.2 : ℝ) * s).toNNReal)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact MeasureTheory.continuous_of_dominated
      (fun _ ↦ (hinner.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (bound := fun _ ↦ C) (fun _ ↦ ae_of_all _ fun _ ↦ hC _) (integrable_const C)
      (ae_of_all _ fun _ ↦ hinner.comp (continuous_id.prodMk continuous_const))
  exact (NNReal.continuous_coe.comp (continuous_snd.comp continuous_fst)).mul hint

private lemma scaledPathIntegral_eq_intervalIntegral {D : ℕ} {Ω : Type*}
    (z v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ) {g : EuclideanSpace ℝ (Fin D) → ℝ}
    {W : Fin D → ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : ∀ i, Continuous (W i · ω)) (r : ℝ≥0) :
    scaledPathIntegral v σ₀ g ((z, r), ⟨fun u ↦ euclideanDisplacedProcess 0 W u ω,
        continuous_euclideanDisplacedProcess 0 hcont⟩) =
      ∫ u in (0 : ℝ)..(r : ℝ), g (driftedIsotropicBrownian z v σ₀ W u.toNNReal ω) := by
  dsimp only [scaledPathIntegral, ContinuousMap.coe_mk]
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hpos
  · simp [← hr0]
  · rw [intervalIntegral.integral_comp_mul_left
      (fun u ↦ g (z + u • v + σ₀ • euclideanDisplacedProcess 0 W u.toNNReal ω)) hpos.ne',
      mul_zero, mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le r.coe_nonneg] at hu
    congr 1; ext i; simp [driftedIsotropicBrownian_apply, Real.coe_toNNReal u hu.1]

private lemma measurable_stopped_gen_integral {D : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {W : Fin D → ℝ≥0 → Ω → ℝ} (hcont : ∀ i ω, Continuous (W i · ω))
    (hmeas : ∀ i t, Measurable (W i t)) (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {g : EuclideanSpace ℝ (Fin D) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C)
    {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) :
    Measurable (fun ω ↦ ∫ s in (0 : ℝ)..(ρ ω : ℝ),
      g (driftedIsotropicBrownian x v σ₀ W s.toNNReal ω)) := by
  let Γ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin D)) := fun ω ↦
    ⟨fun r ↦ euclideanDisplacedProcess 0 W r ω,
      continuous_euclideanDisplacedProcess 0 fun i ↦ hcont i ω⟩
  have hΓ : Measurable Γ :=
    ContinuousMap.measurable_iff_eval.mpr fun r ↦ measurable_euclideanDisplacedProcess 0 hmeas r
  have heq : (fun ω ↦ ∫ s in (0 : ℝ)..(ρ ω : ℝ),
        g (driftedIsotropicBrownian x v σ₀ W s.toNNReal ω)) =
      fun ω ↦ scaledPathIntegral v σ₀ g ((x, ρ ω), Γ ω) :=
    funext fun ω ↦ (scaledPathIntegral_eq_intervalIntegral x v σ₀ (fun i ↦ hcont i ω) (ρ ω)).symm
  rw [heq]
  exact (continuous_scaledPathIntegral v σ₀ hg hC).measurable.comp
    ((measurable_const.prodMk hρ).prodMk hΓ)

/-- Stopping-time Dynkin expectation identity for bounded stopping times `τ ≤ T` and `C²`
compactly supported observables `f` on `EuclideanSpace ℝ (Fin D)`. -/
theorem integral_stopped_le_driftedIsotropicBrownian_eq {D : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin D → ℝ≥0 → Ω → ℝ} (hW_ind : IsIndepBrownian W P)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcont : ∀ i ω, Continuous (W i · ω))
    (hmeas : ∀ i t, Measurable (W i t)) (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {T : ℝ≥0}
    (hτ_le : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0)) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ ω, f (driftedIsotropicBrownian x v σ₀ W ((τ ω).untopD 0) ω) ∂P =
      f x + ∫ ω, (∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
        isotropicDiffusionOp v σ₀ f (driftedIsotropicBrownian x v σ₀ W s.toNNReal ω)) ∂P := by
  have := hW.isProbabilityMeasure
  let X := driftedIsotropicBrownian x v σ₀ W
  let Af := isotropicDiffusionOp v σ₀ f
  obtain ⟨hAf_cont, hAf_cs⟩ := cont_and_cs_isotropicDiffusionOp v σ₀ hf hcs
  obtain ⟨C₀, hC₀⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨CA, hCA⟩ := hAf_cont.bounded_above_of_compact_support hAf_cs
  have hτ_fin_all : ∀ ω, τ ω ≠ ⊤ := fun ω htop ↦ WithTop.coe_ne_top (top_le_iff.mp (htop ▸ hτ_le ω))
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_of_all _ hτ_fin_all
  have hτ0_le : ∀ ω, (τ ω).untopD 0 ≤ T := fun ω ↦ by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hτ_fin_all ω)
    rw [← hr, WithTop.untopD_coe]; exact WithTop.coe_le_coe.mp (hr ▸ hτ_le ω)
  let Wsh : Fin D → ℝ≥0 → Ω → ℝ := fun i ↦ shiftedBrownian (W i) τ
  have hWsh_ind : IsIndepBrownian Wsh P :=
    hW.isIndepBrownian_shiftedBrownian (fun i ↦ ae_of_all _ (hcont i)) hτ hτ_fin
  have hWsh_cont : ∀ i ω, Continuous (Wsh i · ω) := fun i ω ↦ by
    simp only [Wsh, shiftedBrownian_def]
    exact ((hcont i ω).comp (continuous_id.add continuous_const)).sub continuous_const
  have hWsh_meas : ∀ i t, Measurable (Wsh i t) :=
    fun i t ↦ measurable_shiftedBrownian (hmeas i) (hcont i) hτ t
  have hX_adp : Adapted ℱ X := adapted_driftedIsotropicBrownian x v σ₀ fun i ↦ hW.2.2.1 i
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_driftedIsotropicBrownian x v σ₀ fun i ↦ hcont i ω
  let Z₁ : Ω → EuclideanSpace ℝ (Fin D) × ℝ≥0 := fun ω ↦ (X ((τ ω).untopD 0) ω, T - (τ ω).untopD 0)
  let Z₂ : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin D)) := fun ω ↦
    ⟨fun r ↦ euclideanDisplacedProcess 0 Wsh r ω,
      continuous_euclideanDisplacedProcess 0 fun i ↦ hWsh_cont i ω⟩
  have hZ₁_st : Measurable[hτ.measurableSpace] Z₁ :=
    (measurable_stopped_untopD hX_adp hX_cont hτ).prodMk
      ((@measurable_const ℝ≥0 Ω _ hτ.measurableSpace T).sub ((hτ.measurable).untopD 0))
  have hZ₁_meas : Measurable Z₁ := hZ₁_st.mono hτ.measurableSpace_le le_rfl
  have hZ₂_meas : Measurable Z₂ :=
    ContinuousMap.measurable_iff_eval.mpr fun r ↦ measurable_euclideanDisplacedProcess 0 hWsh_meas r
  have hZ₂_comap : MeasurableSpace.comap Z₂ inferInstance ≤
      MeasurableSpace.comap (fun ω i t ↦ Wsh i t ω) inferInstance := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun r ↦ ?_
    rw [MeasurableSpace.comap_comp]
    have hcomp : ((fun γ : C(ℝ≥0, EuclideanSpace ℝ (Fin D)) ↦ γ r) ∘ Z₂) =
        ((fun η : Fin D → ℝ≥0 → ℝ ↦ WithLp.toLp 2 (fun i ↦ η i r)) ∘ fun ω i t ↦ Wsh i t ω) := by
      ext ω i; simp [Z₂, euclideanDisplacedProcess_apply]
    have hm_ev : Measurable (fun (η : Fin D → ℝ≥0 → ℝ) (i : Fin D) ↦ η i r) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply r).comp (measurable_pi_apply i)
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (((PiLp.continuous_toLp 2 _).measurable.comp hm_ev).comap_le)
  have hind_Z : IndepFun Z₂ Z₁ P := (IndepFun_iff_Indep Z₂ Z₁ P).mpr
    (indep_of_indep_of_le (hW.indep_shiftedBrownian_stoppedMeasurableSpace hcont hτ hτ_fin)
      hZ₂_comap hZ₁_st.comap_le)
  let cap : ((EuclideanSpace ℝ (Fin D) × ℝ≥0) × C(ℝ≥0, EuclideanSpace ℝ (Fin D))) →
      ((EuclideanSpace ℝ (Fin D) × ℝ≥0) × C(ℝ≥0, EuclideanSpace ℝ (Fin D))) :=
    fun p ↦ ((p.1.1, min p.1.2 T), p.2)
  have hcap_cont : Continuous cap := ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).min continuous_const)).prodMk continuous_snd
  let Φ : ((EuclideanSpace ℝ (Fin D) × ℝ≥0) × C(ℝ≥0, EuclideanSpace ℝ (Fin D))) → ℝ := fun p ↦
    f (p.1.1 + ((min p.1.2 T : ℝ≥0) : ℝ) • v + σ₀ • p.2 (min p.1.2 T)) - f p.1.1 -
      scaledPathIntegral v σ₀ Af (cap p)
  have hΦ_cont : Continuous Φ := by
    have h1 : Continuous
        (fun p : (EuclideanSpace ℝ (Fin D) × ℝ≥0) × C(ℝ≥0, EuclideanSpace ℝ (Fin D)) ↦
          f (p.1.1 + ((min p.1.2 T : ℝ≥0) : ℝ) • v + σ₀ • p.2 (min p.1.2 T))) :=
      hf.continuous.comp (((continuous_fst.comp continuous_fst).add
        ((NNReal.continuous_coe.comp
          ((continuous_snd.comp continuous_fst).min continuous_const)).smul continuous_const)).add
        ((continuous_eval.comp (continuous_snd.prodMk
          ((continuous_snd.comp continuous_fst).min continuous_const))).const_smul σ₀))
    exact (h1.sub (hf.continuous.comp (continuous_fst.comp continuous_fst))).sub
      ((continuous_scaledPathIntegral v σ₀ hAf_cont hCA).comp hcap_cont)
  have hΦ_bdd : ∀ p, ‖Φ p‖ ≤ 2 * C₀ + (T : ℝ) * CA := fun p ↦ by
    have hr_le : ((min p.1.2 T : ℝ≥0) : ℝ) ≤ (T : ℝ) := by exact_mod_cast min_le_right p.1.2 T
    have hJ_le : ‖scaledPathIntegral v σ₀ Af (cap p)‖ ≤ (T : ℝ) * CA := by
      dsimp only [scaledPathIntegral, cap]
      rw [norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun s ↦ Af (p.1.1 + (((min p.1.2 T : ℝ≥0) : ℝ) * s) • v +
          σ₀ • p.2 (((min p.1.2 T : ℝ≥0) : ℝ) * s).toNNReal)) (C := CA) fun _ _ ↦ hCA _
      rw [sub_zero, abs_of_nonneg zero_le_one, mul_one] at hb
      exact mul_le_mul hr_le hb (norm_nonneg _) T.coe_nonneg
    dsimp only [Φ]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) hJ_le).trans ?_)
    linarith [hC₀ (p.1.1 + ((min p.1.2 T : ℝ≥0) : ℝ) • v + σ₀ • p.2 (min p.1.2 T)), hC₀ p.1.1]
  have hslice_zero : ∀ q : EuclideanSpace ℝ (Fin D) × ℝ≥0,
      ∫ η, Φ (q, η) ∂(P.map Z₂) = 0 := fun ⟨z, δ⟩ ↦ by
    let r : ℝ≥0 := min δ T
    have hq_meas : Measurable (fun η : C(ℝ≥0, EuclideanSpace ℝ (Fin D)) ↦ Φ ((z, δ), η)) :=
      hΦ_cont.measurable.comp (measurable_const.prodMk measurable_id)
    rw [integral_map hZ₂_meas.aemeasurable hq_meas.aestronglyMeasurable]
    have hdyn_r := integral_driftedIsotropicBrownian_eq_add_integral
      hWsh_ind hWsh_cont hWsh_meas z v σ₀ hf hcs r
    have hpt : (fun ω ↦ Φ ((z, δ), Z₂ ω)) = fun ω ↦
        (f (driftedIsotropicBrownian z v σ₀ Wsh r ω) - f z) -
          ∫ u in (0 : ℝ)..(r : ℝ), Af (driftedIsotropicBrownian z v σ₀ Wsh u.toNNReal ω) := by
      ext ω; dsimp only [Φ, cap, Z₂, r]
      rw [scaledPathIntegral_eq_intervalIntegral z v σ₀ (fun i ↦ hWsh_cont i ω) r]; congr 2
    have hf_r_int : Integrable (fun ω ↦ f (driftedIsotropicBrownian z v σ₀ Wsh r ω)) P :=
      Integrable.of_bound (hf.continuous.measurable.comp
        (measurable_driftedIsotropicBrownian z v σ₀ hWsh_meas r)).aestronglyMeasurable
        C₀ (ae_of_all _ fun _ ↦ hC₀ _)
    have hf_sub_int : Integrable (fun ω ↦ f (driftedIsotropicBrownian z v σ₀ Wsh r ω) - f z) P :=
      hf_r_int.sub (integrable_const (f z))
    have hint2 : Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(r : ℝ),
        Af (driftedIsotropicBrownian z v σ₀ Wsh u.toNNReal ω)) P :=
      Integrable.of_bound (measurable_stopped_gen_integral hWsh_cont hWsh_meas z v σ₀
        hAf_cont hCA measurable_const).aestronglyMeasurable ((r : ℝ) * CA) (ae_of_all _ fun ω ↦ by
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
            (b := (r : ℝ)) (f := fun u ↦ Af (driftedIsotropicBrownian z v σ₀ Wsh u.toNNReal ω))
            (C := CA) fun _ _ ↦ hCA _
          rw [sub_zero, abs_of_nonneg r.coe_nonneg, mul_comm] at hb; exact hb)
    rw [hpt, integral_sub hf_sub_int hint2, integral_sub hf_r_int (integrable_const (f z)),
      integral_const, probReal_univ, one_smul, hdyn_r]
    ring
  have hΦ_int_zero : ∫ ω, Φ (Z₁ ω, Z₂ ω) ∂P = 0 := by
    have : IsProbabilityMeasure (P.map Z₁) :=
      (Measure.isProbabilityMeasure_map_iff hZ₁_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P.map Z₂) :=
      (Measure.isProbabilityMeasure_map_iff hZ₂_meas.aemeasurable).mpr inferInstance
    have hmap : P.map (fun ω ↦ (Z₁ ω, Z₂ ω)) = (P.map Z₁).prod (P.map Z₂) :=
      (indepFun_iff_map_prod_eq_prod_map_map hZ₁_meas.aemeasurable hZ₂_meas.aemeasurable).mp
        hind_Z.symm
    rw [← integral_map (hZ₁_meas.prodMk hZ₂_meas).aemeasurable hΦ_cont.aestronglyMeasurable,
      hmap, integral_prod Φ (Integrable.of_bound hΦ_cont.aestronglyMeasurable _
        (ae_of_all _ hΦ_bdd))]
    simp_rw [hslice_zero]; exact integral_zero _ _
  have hΦ_eval : ∀ ω, Φ (Z₁ ω, Z₂ ω) = f (X T ω) - f (X ((τ ω).untopD 0) ω) -
      ∫ s in (((τ ω).untopD 0 : ℝ≥0) : ℝ)..(T : ℝ), Af (X s.toNNReal ω) := fun ω ↦ by
    let t₀ : ℝ≥0 := (τ ω).untopD 0
    have ht₀ : t₀ ≤ T := hτ0_le ω
    have hshift : ∀ r : ℝ≥0, driftedIsotropicBrownian (X t₀ ω) v σ₀ Wsh r ω = X (r + t₀) ω :=
      fun r ↦ by
        ext i; simp [X, Wsh, driftedIsotropicBrownian_apply, shiftedBrownian_apply, t₀]; ring
    have hXT : X t₀ ω + ((T - t₀ : ℝ≥0) : ℝ) • v + σ₀ • (Z₂ ω) (T - t₀) = X T ω := by
      change driftedIsotropicBrownian (X t₀ ω) v σ₀ Wsh (T - t₀) ω = X T ω
      rw [hshift (T - t₀), tsub_add_cancel_of_le ht₀]
    have hint_eq : scaledPathIntegral v σ₀ Af ((X t₀ ω, T - t₀), Z₂ ω) =
        ∫ s in (t₀ : ℝ)..(T : ℝ), Af (X s.toNNReal ω) := by
      rw [scaledPathIntegral_eq_intervalIntegral (X t₀ ω) v σ₀ (fun i ↦ hWsh_cont i ω) (T - t₀)]
      have hadd := intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ Af (X s.toNNReal ω))
        (t₀ : ℝ) (a := 0) (b := ((T - t₀ : ℝ≥0) : ℝ))
      rw [zero_add, NNReal.coe_sub ht₀, sub_add_cancel] at hadd
      rw [← hadd, NNReal.coe_sub ht₀]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht₀))] at hu
      have hsum_nn : (u + (t₀ : ℝ)).toNNReal = u.toNNReal + t₀ := NNReal.eq
        (by rw [NNReal.coe_add, Real.coe_toNNReal u hu.1,
              Real.coe_toNNReal _ (add_nonneg hu.1 t₀.coe_nonneg)])
      rw [hshift u.toNNReal, hsum_nn]
    dsimp only [Φ, cap, Z₁, t₀]; rw [min_eq_left tsub_le_self, hXT, hint_eq]
  have hdyn_T :=
    integral_driftedIsotropicBrownian_eq_add_integral hW_ind hcont hmeas x v σ₀ hf hcs T
  have hsplit_int : ∀ ω, (∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ), Af (X s.toNNReal ω)) =
      (∫ s in (0 : ℝ)..(T : ℝ), Af (X s.toNNReal ω)) -
        (∫ s in (((τ ω).untopD 0 : ℝ≥0) : ℝ)..(T : ℝ), Af (X s.toNNReal ω)) := fun ω ↦ by
    have hc : Continuous (fun s : ℝ ↦ Af (X s.toNNReal ω)) :=
      hAf_cont.comp ((hX_cont ω).comp continuous_real_toNNReal)
    exact eq_sub_of_add_eq (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 (((τ ω).untopD 0 : ℝ≥0) : ℝ))
      (hc.intervalIntegrable (((τ ω).untopD 0 : ℝ≥0) : ℝ) (T : ℝ)))
  have hfXT_int : Integrable (fun ω ↦ f (X T ω)) P := Integrable.of_bound
    (hf.continuous.measurable.comp (measurable_driftedIsotropicBrownian x v σ₀ hmeas
      T)).aestronglyMeasurable C₀ (ae_of_all _ fun _ ↦ hC₀ _)
  have hfXτ_int : Integrable (fun ω ↦ f (X ((τ ω).untopD 0) ω)) P := Integrable.of_bound
    (hf.continuous.measurable.comp ((measurable_stopped_untopD hX_adp hX_cont hτ).mono
      hτ.measurableSpace_le le_rfl)).aestronglyMeasurable C₀ (ae_of_all _ fun _ ↦ hC₀ _)
  have hfX_sub_int : Integrable (fun ω ↦ f (X T ω) - f (X ((τ ω).untopD 0) ω)) P :=
    hfXT_int.sub hfXτ_int
  have hintT_int : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(T : ℝ), Af (X s.toNNReal ω)) P :=
    Integrable.of_bound (measurable_stopped_gen_integral hcont hmeas x v σ₀ hAf_cont hCA
      measurable_const).aestronglyMeasurable ((T : ℝ) * CA) (ae_of_all _ fun ω ↦ by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (T : ℝ))
          (f := fun s ↦ Af (X s.toNNReal ω)) (C := CA) fun _ _ ↦ hCA _
        rw [sub_zero, abs_of_nonneg T.coe_nonneg, mul_comm] at hb; exact hb)
  have hΦ_int : Integrable (fun ω ↦ Φ (Z₁ ω, Z₂ ω)) P :=
    Integrable.of_bound (hΦ_cont.measurable.comp (hZ₁_meas.prodMk hZ₂_meas)).aestronglyMeasurable
      _ (ae_of_all _ fun _ ↦ hΦ_bdd _)
  have hint_rem_eq : (fun ω ↦ ∫ s in (((τ ω).untopD 0 : ℝ≥0) : ℝ)..(T : ℝ), Af (X s.toNNReal ω)) =
      fun ω ↦ (f (X T ω) - f (X ((τ ω).untopD 0) ω)) - Φ (Z₁ ω, Z₂ ω) := by
    ext ω; rw [hΦ_eval ω]; ring
  have hint_rem_int : Integrable
      (fun ω ↦ ∫ s in (((τ ω).untopD 0 : ℝ≥0) : ℝ)..(T : ℝ), Af (X s.toNNReal ω)) P := by
    rw [hint_rem_eq]; exact hfX_sub_int.sub hΦ_int
  change ∫ ω, f (X ((τ ω).untopD 0) ω) ∂P =
    f x + ∫ ω, (∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ), Af (X s.toNNReal ω)) ∂P
  simp_rw [hsplit_int]; rw [integral_sub hintT_int hint_rem_int, hint_rem_eq,
    integral_sub hfX_sub_int hΦ_int, integral_sub hfXT_int hfXτ_int, hΦ_int_zero, sub_zero]
  linarith [hdyn_T]

/-- **Stopping-Time Dynkin Formula**: for any `ℱ`-stopping time `τ` that is almost surely finite
with integrable expectation `E[τ] < ∞` and any `f ∈ C²_c(ℝ^D)`,
`E^x[f(X_τ)] = f(x) + E^x[∫_0^τ A f(X_s) ds]`. -/
theorem integral_stopped_driftedIsotropicBrownian_eq {D : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin D → ℝ≥0 → Ω → ℝ} (hW_ind : IsIndepBrownian W P)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcont : ∀ i ω, Continuous (W i · ω))
    (hmeas : ∀ i t, Measurable (W i t)) (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (hτ_int : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) P)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ ω, f (driftedIsotropicBrownian x v σ₀ W ((τ ω).untopD 0) ω) ∂P =
      f x + ∫ ω, (∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
        isotropicDiffusionOp v σ₀ f (driftedIsotropicBrownian x v σ₀ W s.toNNReal ω)) ∂P := by
  have := hW.isProbabilityMeasure
  let X := driftedIsotropicBrownian x v σ₀ W
  let Af := isotropicDiffusionOp v σ₀ f
  obtain ⟨hAf_cont, hAf_cs⟩ := cont_and_cs_isotropicDiffusionOp v σ₀ hf hcs
  obtain ⟨C₀, hC₀⟩ := hf.continuous.bounded_above_of_compact_support hcs
  obtain ⟨CA, hCA⟩ := hAf_cont.bounded_above_of_compact_support hAf_cs
  have hCA_nn : 0 ≤ CA := (norm_nonneg _).trans (hCA 0)
  have hX_adp : Adapted ℱ X := adapted_driftedIsotropicBrownian x v σ₀ fun i ↦ hW.2.2.1 i
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_driftedIsotropicBrownian x v σ₀ fun i ↦ hcont i ω
  let τn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)
  have hτn_st : ∀ n, IsStoppingTime ℱ (τn n) := fun n ↦ hτ.min (isStoppingTime_const ℱ (n : ℝ≥0))
  have hstep : ∀ n, ∫ ω, f (X ((τn n ω).untopD 0) ω) ∂P =
      f x + ∫ ω, (∫ s in (0 : ℝ)..(((τn n ω).untopD 0 : ℝ≥0) : ℝ), Af (X s.toNNReal ω)) ∂P :=
    fun n ↦ integral_stopped_le_driftedIsotropicBrownian_eq hW_ind hW hcont hmeas x v σ₀
      (hτn_st n) (fun ω ↦ min_le_right _ _) hf hcs
  have h_ev_eq : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, (τn n ω).untopD 0 = (τ ω).untopD 0 := by
    filter_upwards [hτ_fin] with ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    filter_upwards [Filter.Ici_mem_atTop ⌈(r : ℝ)⌉₊] with n hn
    have hr_le : r ≤ (n : ℝ≥0) := by exact_mod_cast (Nat.le_ceil (r : ℝ)).trans (Nat.cast_le.mpr hn)
    dsimp only [τn]; rw [← hr, untopD_min_nat_coe, WithTop.untopD_coe]
    exact min_eq_left hr_le
  have hL_tendsto : Tendsto (fun n ↦ ∫ ω, f (X ((τn n ω).untopD 0) ω) ∂P) atTop
      (𝓝 (∫ ω, f (X ((τ ω).untopD 0) ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C₀)
      (fun n ↦ (hf.continuous.measurable.comp
        ((measurable_stopped_untopD hX_adp hX_cont (hτn_st n)).mono
          (hτn_st n).measurableSpace_le le_rfl)).aestronglyMeasurable)
      (integrable_const C₀) (fun n ↦ ae_of_all _ fun _ ↦ hC₀ _) ?_
    filter_upwards [h_ev_eq] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ hn ↦ by dsimp only; rw [hn])
  have hR_tendsto : Tendsto (fun n ↦ ∫ ω,
      (∫ s in (0 : ℝ)..(((τn n ω).untopD 0 : ℝ≥0) : ℝ), Af (X s.toNNReal ω)) ∂P) atTop
      (𝓝 (∫ ω, (∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ), Af (X s.toNNReal ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ CA * (((τ ω).untopD 0 : ℝ≥0) : ℝ))
      (fun n ↦ (measurable_stopped_gen_integral hcont hmeas x v σ₀ hAf_cont hCA
        (((hτn_st n).measurable.mono (hτn_st n).measurableSpace_le le_rfl).untopD
          0)).aestronglyMeasurable) (hτ_int.const_mul CA)
      (fun n ↦ by
        filter_upwards [hτ_fin] with ω hω
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
        have hle : (((τn n ω).untopD 0 : ℝ≥0) : ℝ) ≤ (((τ ω).untopD 0 : ℝ≥0) : ℝ) := by
          dsimp only [τn]; rw [← hr, untopD_min_nat_coe, WithTop.untopD_coe]
          exact_mod_cast min_le_left r (n : ℝ≥0)
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := (((τn n ω).untopD 0 : ℝ≥0) : ℝ))
          (f := fun s ↦ Af (X s.toNNReal ω)) (C := CA) fun _ _ ↦ hCA _
        rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left hle hCA_nn)) ?_
    filter_upwards [h_ev_eq] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono fun _ hn ↦ by dsimp only; rw [hn])
  exact tendsto_nhds_unique hL_tendsto ((tendsto_const_nhds.add hR_tendsto).congr fun n ↦
    (hstep n).symm)

/-- Set-integral (`Icc 0 τ`) form of the stopping-time Dynkin formula. -/
theorem integral_stopped_driftedIsotropicBrownian_eq_Icc {D : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin D → ℝ≥0 → Ω → ℝ} (hW_ind : IsIndepBrownian W P)
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcont : ∀ i ω, Continuous (W i · ω))
    (hmeas : ∀ i t, Measurable (W i t)) (x v : EuclideanSpace ℝ (Fin D)) (σ₀ : ℝ)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (hτ_int : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) P)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ ω, f (driftedIsotropicBrownian x v σ₀ W ((τ ω).untopD 0) ω) ∂P =
      f x + ∫ ω, (∫ s in Icc (0 : ℝ) (((τ ω).untopD 0 : ℝ≥0) : ℝ),
        isotropicDiffusionOp v σ₀ f (driftedIsotropicBrownian x v σ₀ W s.toNNReal ω)) ∂P := by
  rw [integral_stopped_driftedIsotropicBrownian_eq hW_ind hW hcont hmeas x v σ₀
    hτ hτ_fin hτ_int hf hcs]
  congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), setIntegral_congr_set Ioc_ae_eq_Icc]

private lemma exit_ball_lt_top_and_integrable {D : ℕ} [NeZero D] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) (x v : EuclideanSpace ℝ (Fin D)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {R : ℝ} (hR : 0 < R) :
    (∀ᵐ ω ∂P, firstExitTime (driftedIsotropicBrownian x v σ₀ B) (Metric.ball 0 R) ω < ⊤) ∧
      Integrable (fun ω ↦ (((firstExitTime (driftedIsotropicBrownian x v σ₀ B)
        (Metric.ball 0 R) ω).untopD 0 : ℝ≥0) : ℝ)) P := by
  have := hB.toIsIndepPreBrownian.isProbabilityMeasure
  obtain ⟨W, ℱ, hW_ind, hW_filt, hW_cont, hW_zero, hW_meas, hBW⟩ :=
    hB.exists_clean_filtered_version
  let X := driftedIsotropicBrownian x v σ₀ W
  let V := Metric.ball (0 : EuclideanSpace ℝ (Fin D)) R
  let τ := firstExitTime X V
  have hpath_ae : ∀ᵐ ω ∂P, firstExitTime (driftedIsotropicBrownian x v σ₀ B) V ω = τ ω :=
    hBW.mono fun _ hω ↦ firstExitTime_drifted_congr x v σ₀ V hω
  have hX_zero : ∀ ω, X 0 ω = x := fun ω ↦ by
    ext i; simp [X, driftedIsotropicBrownian_apply, hW_zero i ω]
  by_cases hx : x ∈ V
  · let i₀ : Fin D := ⟨0, NeZero.pos D⟩
    have hσ2_pos : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ₀
    let μ : ℝ := 2 * (|v i₀| + 1) / σ₀ ^ 2
    have hμ_pos : 0 < μ := div_pos (by positivity) hσ2_pos
    let clm₀ : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ := (ContinuousLinearMap.proj i₀).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D ↦ ℝ)).toContinuousLinearMap
    let ψ : EuclideanSpace ℝ (Fin D) → ℝ := fun y ↦ Real.exp (μ * clm₀ y)
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := Real.contDiff_exp.comp (contDiff_const.mul clm₀.contDiff)
    have hclm_app : ∀ y : EuclideanSpace ℝ (Fin D), clm₀ y = y i₀ := fun _ ↦ rfl
    have hψ_hd : ∀ y, HasFDerivAt ψ ((μ * ψ y) • clm₀) y := fun y ↦
      ((clm₀.hasFDerivAt.const_mul μ).exp).congr_fderiv (by ext w; simp [ψ]; ring)
    have hψ_fderiv : fderiv ℝ ψ = fun y ↦ (μ * ψ y) • clm₀ := funext fun y ↦ (hψ_hd y).fderiv
    have hψ_gen : ∀ y, isotropicDiffusionOp v σ₀ ψ y ≥ μ * ψ y := fun y ↦ by
      have hd : DifferentiableAt ℝ (fderiv ℝ ψ) y := by
        rw [hψ_fderiv]; exact (((hψ_hd y).const_mul μ).smul_const clm₀).differentiableAt
      have hlap : Δ ψ y = μ ^ 2 * ψ y := by
        let b := EuclideanSpace.basisFun (Fin D) ℝ
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hd, Finset.sum_eq_single i₀]
        · have hb0 : clm₀ (b i₀) = 1 := by rw [hclm_app]; simp [b]
          have hfn : (fun z ↦ (fderiv ℝ ψ z) (b i₀)) = fun z ↦ μ * ψ z := by
            ext z; rw [hψ_fderiv]; simp [hb0]
          rw [hfn, ((hψ_hd y).const_mul μ).fderiv]; simp [hb0]; ring
        · intro j _ hj
          have hbj : clm₀ (b j) = 0 := by rw [hclm_app]; simp [b, hj]
          have hfn : (fun z ↦ (fderiv ℝ ψ z) (b j)) = fun _ ↦ 0 := by
            ext z; rw [hψ_fderiv]; simp [hbj]
          rw [hfn]; simp
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have hgrad : ⟪v, ∇ ψ y⟫_ℝ = v i₀ * μ * ψ y := by
        rw [real_inner_comm, inner_gradient_left, (hψ_hd y).fderiv, smul_apply, smul_eq_mul,
          hclm_app]; ring
      rw [isotropicDiffusionOp_apply, hlap, hgrad]
      have hcoeff : (σ₀ ^ 2 / 2) * μ + v i₀ = |v i₀| + 1 + v i₀ := by
        dsimp only [μ]; field_simp [hσ2_pos.ne']
      have hge1 : 1 ≤ (σ₀ ^ 2 / 2) * μ + v i₀ := by rw [hcoeff]; linarith [neg_abs_le (v i₀)]
      have hfactor : (σ₀ ^ 2 / 2) * (μ ^ 2 * ψ y) + v i₀ * μ * ψ y =
          ((σ₀ ^ 2 / 2) * μ + v i₀) * (μ * ψ y) := by ring
      rw [hfactor]
      exact le_mul_of_one_le_left (mul_nonneg hμ_pos.le (Real.exp_pos _).le) hge1
    obtain ⟨f, hf_cd, hf_cs, -, -, hf_eq⟩ :=
      (hψ_cd.contDiffOn (s := Metric.ball (0 : EuclideanSpace ℝ (Fin D)) (R + 1)))
        |>.exists_contDiff_eventuallyEq_on_isCompact (isCompact_closedBall 0 R)
          Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith))
    have hf_cd2 : ContDiff ℝ 2 f := hf_cd.of_le (by simp)
    have hclV : closure V = Metric.closedBall 0 R := closure_ball 0 hR.ne'
    let c₀ : ℝ := μ * Real.exp (-μ * R)
    let M₀ : ℝ := Real.exp (μ * R)
    have hc₀_pos : 0 < c₀ := mul_pos hμ_pos (Real.exp_pos _)
    have hf_val : ∀ y ∈ closure V, f y = ψ y := fun y hy ↦ (hf_eq y (hclV ▸ hy)).eq_of_nhds
    have hf_le_M₀ : ∀ y ∈ closure V, f y ≤ M₀ := fun y hy ↦ by
      rw [hf_val y hy]; dsimp only [ψ, M₀]; rw [hclm_app]
      have hy_le : y i₀ ≤ R := (le_abs_self _).trans
        ((PiLp.norm_apply_le y i₀).trans (mem_closedBall_zero_iff.mp (hclV ▸ hy)))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_le hμ_pos.le)
    have hf_gen_ge : ∀ y ∈ closure V, c₀ ≤ isotropicDiffusionOp v σ₀ f y := fun y hy ↦ by
      have hev := hf_eq y (hclV ▸ hy)
      have hlap_eq : Δ f y = Δ ψ y := (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
      have hgrad_eq : ∇ f y = ∇ ψ y := ext_inner_right ℝ fun w ↦ by
        rw [inner_gradient_left, inner_gradient_left, hev.fderiv_eq]
      rw [isotropicDiffusionOp_apply, hlap_eq, hgrad_eq, ← isotropicDiffusionOp_apply]
      have hy_ge : -R ≤ y i₀ := neg_le_of_abs_le
        ((PiLp.norm_apply_le y i₀).trans (mem_closedBall_zero_iff.mp (hclV ▸ hy)))
      have hψ_ge : Real.exp (-μ * R) ≤ ψ y := by
        dsimp only [ψ]; rw [hclm_app]; exact Real.exp_le_exp.mpr (by nlinarith [hμ_pos])
      exact (mul_le_mul_of_nonneg_left hψ_ge hμ_pos.le).trans (hψ_gen y)
    have hX_adp : Adapted ℱ X := adapted_driftedIsotropicBrownian x v σ₀ fun i ↦ hW_filt.2.2.1 i
    have hX_cont : ∀ ω, Continuous (X · ω) :=
      fun ω ↦ continuous_driftedIsotropicBrownian x v σ₀ fun i ↦ hW_cont i ω
    have hX_meas : ∀ t, Measurable (X t) := measurable_driftedIsotropicBrownian x v σ₀ hW_meas
    have hτ_st : IsStoppingTime ℱ τ :=
      hX_adp.isStoppingTime_firstExitTime hX_cont Metric.isOpen_ball
    have hτ_meas : Measurable τ := measurable_firstExitTime hX_meas hX_cont Metric.isOpen_ball
    let τn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)
    have hτn_st : ∀ n, IsStoppingTime ℱ (τn n) :=
      fun n ↦ hτ_st.min (isStoppingTime_const ℱ (n : ℝ≥0))
    have hτn_nn_meas : ∀ n, Measurable (fun ω ↦ (τn n ω).untopD 0) :=
      fun n ↦ (hτ_meas.min measurable_const).untopD 0
    have hτn_meas : ∀ n, Measurable (fun ω ↦ (((τn n ω).untopD 0 : ℝ≥0) : ℝ)) :=
      fun n ↦ NNReal.continuous_coe.measurable.comp (hτn_nn_meas n)
    have hτn_le_n : ∀ n ω, (((τn n ω).untopD 0 : ℝ≥0) : ℝ) ≤ (n : ℝ) := fun n ω ↦ by
      dsimp only [τn]
      cases τ ω with
      | top => rw [untopD_min_nat_top]; exact_mod_cast le_rfl
      | coe r => rw [untopD_min_nat_coe]; exact_mod_cast min_le_right r (n : ℝ≥0)
    have hτn_int_bound : ∀ n, ∫ ω, (((τn n ω).untopD 0 : ℝ≥0) : ℝ) ∂P ≤ M₀ / c₀ := fun n ↦ by
      have hdyn := integral_stopped_le_driftedIsotropicBrownian_eq hW_ind hW_filt hW_cont hW_meas
        x v σ₀ (hτn_st n) (fun ω ↦ min_le_right _ _) hf_cd2 hf_cs
      have hfx_pos : 0 < f x := by rw [hf_val x (subset_closure hx)]; exact Real.exp_pos _
      have hLHS_le : ∫ ω, f (X ((τn n ω).untopD 0) ω) ∂P ≤ M₀ := by
        obtain ⟨C₀, hC₀⟩ := hf_cd2.continuous.bounded_above_of_compact_support hf_cs
        have hf_stop_int : Integrable (fun ω ↦ f (X ((τn n ω).untopD 0) ω)) P :=
          Integrable.of_bound (hf_cd2.continuous.measurable.comp
            ((measurable_stopped_untopD hX_adp hX_cont (hτn_st n)).mono
              (hτn_st n).measurableSpace_le le_rfl)).aestronglyMeasurable
            C₀ (ae_of_all _ fun _ ↦ hC₀ _)
        refine (integral_mono hf_stop_int (integrable_const M₀) fun ω ↦ ?_).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])
        have hle_τ : (((τn n ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
          dsimp only [τn]
          cases τ ω with
          | top => exact le_top
          | coe r => rw [untopD_min_nat_coe]; exact WithTop.coe_le_coe.mpr (min_le_left r (n : ℝ≥0))
        exact hf_le_M₀ _ (mem_closure_of_le_firstExitTime (hX_cont ω)
          (by rw [hX_zero ω]; exact subset_closure hx) hle_τ)
      have hRHS_ge : c₀ * ∫ ω, (((τn n ω).untopD 0 : ℝ≥0) : ℝ) ∂P ≤
          ∫ ω, (∫ s in (0 : ℝ)..(((τn n ω).untopD 0 : ℝ≥0) : ℝ),
            isotropicDiffusionOp v σ₀ f (X s.toNNReal ω)) ∂P := by
        have ht_int : Integrable (fun ω ↦ c₀ * (((τn n ω).untopD 0 : ℝ≥0) : ℝ)) P :=
          Integrable.of_bound (measurable_const.mul (hτn_meas n)).aestronglyMeasurable
            (c₀ * (n : ℝ)) (ae_of_all _ fun ω ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (NNReal.coe_nonneg _))]
              exact mul_le_mul_of_nonneg_left (hτn_le_n n ω) hc₀_pos.le)
        obtain ⟨hAf_cont, hAf_cs⟩ := cont_and_cs_isotropicDiffusionOp v σ₀ hf_cd2 hf_cs
        obtain ⟨CA, hCA⟩ := hAf_cont.bounded_above_of_compact_support hAf_cs
        have hgen_int : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..(((τn n ω).untopD 0 : ℝ≥0) : ℝ),
            isotropicDiffusionOp v σ₀ f (X s.toNNReal ω)) P :=
          Integrable.of_bound (measurable_stopped_gen_integral hW_cont hW_meas x v σ₀
            hAf_cont hCA (hτn_nn_meas n)).aestronglyMeasurable ((n : ℝ) * |CA|)
            (ae_of_all _ fun ω ↦ by
              have hb := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := (0 : ℝ)) (b := (((τn n ω).untopD 0 : ℝ≥0) : ℝ))
                (f := fun s ↦ isotropicDiffusionOp v σ₀ f (X s.toNNReal ω)) (C := |CA|)
                fun _ _ ↦ (hCA _).trans (le_abs_self CA)
              rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hb
              exact hb.trans ((mul_comm _ _).trans_le
                (mul_le_mul_of_nonneg_right (hτn_le_n n ω) (abs_nonneg CA))))
        rw [← integral_const_mul]
        refine integral_mono ht_int hgen_int fun ω ↦ ?_; dsimp only
        have hc_s : Continuous (fun s : ℝ ↦ isotropicDiffusionOp v σ₀ f (X s.toNNReal ω)) :=
          hAf_cont.comp ((hX_cont ω).comp continuous_real_toNNReal)
        rw [show c₀ * (((τn n ω).untopD 0 : ℝ≥0) : ℝ) =
            ∫ _ in (0 : ℝ)..(((τn n ω).untopD 0 : ℝ≥0) : ℝ), c₀ by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]]
        refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg _)
          intervalIntegrable_const (hc_s.intervalIntegrable _ _) fun s hs ↦ ?_
        have hs_le : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
          dsimp only [τn] at hs
          cases hτw : τ ω with
          | top => exact le_top
          | coe r =>
            rw [hτw, untopD_min_nat_coe] at hs
            exact WithTop.coe_le_coe.mpr
              ((Real.toNNReal_le_iff_le_coe.mpr hs.2).trans (min_le_left r (n : ℝ≥0)))
        exact hf_gen_ge _ (mem_closure_of_le_firstExitTime (hX_cont ω)
          (by rw [hX_zero ω]; exact subset_closure hx) hs_le)
      exact (le_div_iff₀' hc₀_pos).mpr (by linarith [hdyn, hfx_pos, hLHS_le, hRHS_ge])
    let E : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ENNReal.ofReal (((τn n ω).untopD 0 : ℝ≥0) : ℝ)
    have hE_meas : ∀ n, Measurable (E n) := fun n ↦ (hτn_meas n).ennreal_ofReal
    have hE_mono : Monotone E := fun m n hmn ω ↦ by
      dsimp only [E, τn]; refine ENNReal.ofReal_le_ofReal ?_
      cases τ ω with
      | top => rw [untopD_min_nat_top, untopD_min_nat_top]; exact_mod_cast hmn
      | coe r =>
        rw [untopD_min_nat_coe, untopD_min_nat_coe]
        exact_mod_cast min_le_min_left r (Nat.cast_le.mpr hmn)
    have hlint_le : ∫⁻ ω, (⨆ n, E n ω) ∂P ≤ ENNReal.ofReal (M₀ / c₀) := by
      rw [lintegral_iSup hE_meas hE_mono]; refine iSup_le fun n ↦ ?_
      have hn_int : Integrable (fun ω ↦ (((τn n ω).untopD 0 : ℝ≥0) : ℝ)) P :=
        Integrable.of_bound (hτn_meas n).aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact hτn_le_n n ω)
      rw [← ofReal_integral_eq_lintegral_ofReal hn_int (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hτn_int_bound n)
    have hae_sup_lt : ∀ᵐ ω ∂P, (⨆ n, E n ω) < ⊤ :=
      ae_lt_top (Measurable.iSup hE_meas) (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne
    have hτ_lt_top : ∀ᵐ ω ∂P, τ ω < ⊤ := by
      filter_upwards [hae_sup_lt] with ω hlt
      rw [lt_top_iff_ne_top]; intro htop
      obtain ⟨N, hN⟩ := exists_nat_gt (⨆ n, E n ω).toReal
      have hEN : E N ω ≤ ⨆ n, E n ω := le_iSup (fun n ↦ E n ω) N
      have hEN_eq : E N ω = (N : ℝ≥0∞) := by dsimp only [E, τn]; rw [htop, untopD_min_nat_top]; simp
      rw [hEN_eq] at hEN
      linarith [show (N : ℝ) ≤ (⨆ n, E n ω).toReal by simpa using ENNReal.toReal_mono hlt.ne hEN]
    have hτ_int_W : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) P := by
      refine ⟨(NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)).aestronglyMeasurable, ?_⟩
      have hle_sup : ∀ᵐ ω ∂P, (‖(((τ ω).untopD 0 : ℝ≥0) : ℝ)‖ₑ : ℝ≥0∞) ≤ ⨆ n, E n ω := by
        filter_upwards [hτ_lt_top] with ω hω
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
        rw [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ← hr, WithTop.untopD_coe]
        refine le_iSup_of_le ⌈(r : ℝ)⌉₊ ?_
        have hr_le : r ≤ (⌈(r : ℝ)⌉₊ : ℝ≥0) := by exact_mod_cast Nat.le_ceil (r : ℝ)
        dsimp only [E, τn]; rw [← hr, untopD_min_nat_coe, min_eq_left hr_le]
      exact (lintegral_mono_ae hle_sup).trans_lt (hlint_le.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨?_, hτ_int_W.congr (by filter_upwards [hpath_ae] with ω h1; rw [h1])⟩
    filter_upwards [hpath_ae, hτ_lt_top] with ω h1 h2; rwa [h1]
  · have hτ0 : ∀ ω, τ ω = 0 := fun ω ↦
      firstExitTime_eq_zero_of_notMem (by rw [hX_zero ω]; exact hx)
    refine ⟨?_, (integrable_const (0 : ℝ)).congr
      (by filter_upwards [hpath_ae] with ω h1; rw [h1, hτ0 ω]; simp)⟩
    filter_upwards [hpath_ae] with ω h1; rw [h1, hτ0 ω]; exact WithTop.coe_lt_top 0

/-- Almost-sure finiteness of the first exit time of `driftedIsotropicBrownian x v σ₀ B` from any
bounded set `U ⊆ EuclideanSpace ℝ (Fin D)` (`[NeZero D]`, `σ₀ ≠ 0`, arbitrary drift `v`). -/
theorem ae_firstExitTime_driftedIsotropicBrownian_lt_top_of_isBounded {D : ℕ} [NeZero D]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) (x v : EuclideanSpace ℝ (Fin D)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin D))} (hUb : IsBounded U) :
    ∀ᵐ ω ∂P, firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω < ⊤ := by
  obtain ⟨R₀, hR₀⟩ := hUb.subset_ball 0
  have hR : 0 < max R₀ 1 := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsub : U ⊆ Metric.ball 0 (max R₀ 1) :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  filter_upwards [(exit_ball_lt_top_and_integrable hB x v hσ₀ hR).1] with ω hω
  exact lt_of_le_of_lt (firstExitTime_mono hsub ω) hω

/-- Integrability of the first exit time `E^x[τ_U] < ∞` of `driftedIsotropicBrownian x v σ₀ B` from
any bounded open set `U ⊆ EuclideanSpace ℝ (Fin D)` (`[NeZero D]`, `σ₀ ≠ 0`, arbitrary drift `v`).
-/
theorem integrable_firstExitTime_driftedIsotropicBrownian_of_isBounded {D : ℕ} [NeZero D]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) (x v : EuclideanSpace ℝ (Fin D)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin D))} (hUo : IsOpen U) (hUb : IsBounded U) :
    Integrable (fun ω ↦ (((firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω).untopD 0 :
      ℝ≥0) : ℝ)) P := by
  obtain ⟨R₀, hR₀⟩ := hUb.subset_ball 0
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsub : U ⊆ Metric.ball 0 R := hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨hfin_ball, hint_ball⟩ := exit_ball_lt_top_and_integrable hB x v hσ₀ hR
  obtain ⟨W, _, _, _, hW_cont, _, hW_meas, hBW⟩ := hB.exists_clean_filtered_version
  have hX_cont : ∀ ω, Continuous (driftedIsotropicBrownian x v σ₀ W · ω) :=
    fun ω ↦ continuous_driftedIsotropicBrownian x v σ₀ fun i ↦ hW_cont i ω
  have hτW_meas : Measurable (fun ω ↦
      (((firstExitTime (driftedIsotropicBrownian x v σ₀ W) U ω).untopD 0 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((measurable_firstExitTime (measurable_driftedIsotropicBrownian x v σ₀ hW_meas)
        hX_cont hUo).untopD 0)
  have hae_eq : (fun ω ↦ (((firstExitTime (driftedIsotropicBrownian x v σ₀ W) U ω).untopD 0 :
        ℝ≥0) : ℝ)) =ᵐ[P]
      fun ω ↦ (((firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω).untopD 0 : ℝ≥0) : ℝ) :=
    hBW.mono fun _ hω ↦ by dsimp only; rw [firstExitTime_drifted_congr x v σ₀ U hω]
  refine hint_ball.mono' (hτW_meas.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [hfin_ball] with ω hω
  have hle_wt : firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω ≤
      firstExitTime (driftedIsotropicBrownian x v σ₀ B) (Metric.ball 0 R) ω :=
    firstExitTime_mono hsub ω
  obtain ⟨rB, hrB⟩ := WithTop.ne_top_iff_exists.mp hω.ne
  obtain ⟨rU, hrU⟩ := WithTop.ne_top_iff_exists.mp (lt_of_le_of_lt hle_wt hω).ne
  rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), ← hrU, ← hrB, WithTop.untopD_coe,
    WithTop.untopD_coe]
  exact_mod_cast WithTop.coe_le_coe.mp (hrU ▸ hrB ▸ hle_wt)

/-- **Unconditional Elliptic Dirichlet BVP Boundary Representation on Bounded Open Domains**: for
`[NeZero D]`, `σ₀ ≠ 0`, arbitrary constant drift `v`, any bounded open set `U ⊆ ℝ^D` with `x ∈ U`,
and any `ϕ` of class `C²` on an open neighborhood `O ⊇ closure U` solving
`SolvesEllipticDirichletBVP U v σ₀ g ϕ`, the stopped diffusion `X_t = x + t v + σ₀ B_t` at
`τ = firstExitTime X U` satisfies `E^x[g(X_τ)] = ϕ(x)`. -/
theorem integral_stopped_eq_of_solvesEllipticDirichletBVP_of_isBounded {D : ℕ} [NeZero D]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : Fin D → ℝ≥0 → Ω → ℝ}
    (hB : IsIndepBrownian B P) (v : EuclideanSpace ℝ (Fin D)) {σ₀ : ℝ} (hσ₀ : σ₀ ≠ 0)
    {U O : Set (EuclideanSpace ℝ (Fin D))} (hUo : IsOpen U) (hUb : IsBounded U)
    (hOo : IsOpen O) (hcl : closure U ⊆ O) {x : EuclideanSpace ℝ (Fin D)} (hx : x ∈ U)
    {g ϕ : EuclideanSpace ℝ (Fin D) → ℝ} (hcd : ContDiffOn ℝ 2 ϕ O)
    (hBVP : SolvesEllipticDirichletBVP U v σ₀ g ϕ) :
    ∫ ω, g (driftedIsotropicBrownian x v σ₀ B
      ((firstExitTime (driftedIsotropicBrownian x v σ₀ B) U ω).untopD 0) ω) ∂P = ϕ x := by
  obtain ⟨W, ℱ, hW_ind, hW_filt, hW_cont, hW_zero, hW_meas, hBW⟩ :=
    hB.exists_clean_filtered_version
  let X := driftedIsotropicBrownian x v σ₀ W
  let τ := firstExitTime X U
  have hX_adp : Adapted ℱ X := adapted_driftedIsotropicBrownian x v σ₀ fun i ↦ hW_filt.2.2.1 i
  have hX_cont : ∀ ω, Continuous (X · ω) :=
    fun ω ↦ continuous_driftedIsotropicBrownian x v σ₀ fun i ↦ hW_cont i ω
  have hX_zero : ∀ ω, X 0 ω = x := fun ω ↦ by
    ext i; simp [X, driftedIsotropicBrownian_apply, hW_zero i ω]
  have hτ_st : IsStoppingTime ℱ τ := hX_adp.isStoppingTime_firstExitTime hX_cont hUo
  have hτ_fin : ∀ᵐ ω ∂P, τ ω < ⊤ :=
    ae_firstExitTime_driftedIsotropicBrownian_lt_top_of_isBounded hW_ind x v hσ₀ hUb
  have hτ_int : Integrable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) P :=
    integrable_firstExitTime_driftedIsotropicBrownian_of_isBounded hW_ind x v hσ₀ hUo hUb
  obtain ⟨f, hf_cd, hf_cs, -, -, hf_eq⟩ :=
    ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact (n := (2 : ℕ∞)) hcd
      hUb.isCompact_closure hOo hcl
  have hf_val : ∀ y ∈ closure U, f y = ϕ y := fun y hy ↦ (hf_eq y hy).eq_of_nhds
  obtain ⟨hAf_cont, -⟩ := cont_and_cs_isotropicDiffusionOp v σ₀ hf_cd hf_cs
  have hAf_zero_cl : ∀ y ∈ closure U, isotropicDiffusionOp v σ₀ f y = 0 := by
    refine fun y hy ↦ closure_minimal (s := U) (t := {z | isotropicDiffusionOp v σ₀ f z = 0})
      (fun z hz ↦ ?_) (isClosed_eq hAf_cont continuous_const) hy
    have hev := hf_eq z (subset_closure hz)
    have hlap : Δ f z = Δ ϕ z := (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds
    have hgrad : ∇ f z = ∇ ϕ z := ext_inner_right ℝ fun w ↦ by
      rw [inner_gradient_left, inner_gradient_left, hev.fderiv_eq]
    change isotropicDiffusionOp v σ₀ f z = 0
    rw [isotropicDiffusionOp_apply, hlap, hgrad, ← isotropicDiffusionOp_apply]
    exact hBVP.2.1 z hz
  have hdyn := integral_stopped_driftedIsotropicBrownian_eq hW_ind hW_filt hW_cont hW_meas
    x v σ₀ hτ_st hτ_fin hτ_int hf_cd hf_cs
  have hgen_zero : (∫ ω, (∫ s in (0 : ℝ)..(((τ ω).untopD 0 : ℝ≥0) : ℝ),
      isotropicDiffusionOp v σ₀ f (X s.toNNReal ω)) ∂P) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hτ_fin] with ω hω
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hs
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    have hsr : (s.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
      rw [← hr, WithTop.untopD_coe] at hs
      rw [← hr]; exact WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hs.2)
    exact hAf_zero_cl _ (mem_closure_of_le_firstExitTime (hX_cont ω)
      (by rw [hX_zero ω]; exact subset_closure hx) hsr)
  rw [hgen_zero, add_zero, hf_val x (subset_closure hx)] at hdyn
  rw [← hdyn]
  refine integral_congr_ae ?_
  filter_upwards [hBW, hτ_fin] with ω hω hfin
  have hp : ∀ t, driftedIsotropicBrownian x v σ₀ B t ω = X t ω := fun t ↦ by
    ext i; simp [X, driftedIsotropicBrownian_apply, hω i t]
  rw [firstExitTime_drifted_congr x v σ₀ U hω, hp]
  have hfr : X ((τ ω).untopD 0) ω ∈ frontier U :=
    mem_frontier_of_firstExitTime_lt_top hUo (hX_cont ω) (by rw [hX_zero ω]; exact hx) hfin
  rw [hf_val _ (frontier_subset_closure hfr), hBVP.2.2 _ hfr]

end StoppingTimeDynkin

end Papers.arxiv_2306_08353
end
