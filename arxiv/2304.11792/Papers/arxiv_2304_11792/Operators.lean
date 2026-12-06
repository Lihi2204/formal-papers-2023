
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongci Hang, Xiang Li, Dunyan Yan, "Mixed
   radial-angular bounds for Hardy-type operators on Heisenberg groups", arXiv:2304.11792,
   https://arxiv.org/abs/2304.11792. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.KoranyiMixedLp
public import PaperLib.Analysis.HeisenbergHeat.KoranyiMixedWitnesses

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Hardy-Type Operators and Mixed Radial–Angular Operator Norms on Heisenberg Groups

This module defines the $n$-dimensional Heisenberg Hardy operator $\mathcal{H}_h$, its dual
operator $\mathcal{H}^*_h$, the weighted Heisenberg Hardy operator $\mathcal{H}_{hw}$, and the
weighted Heisenberg Cesàro operator $\mathcal{H}^*_{hw}$ on `HeisenbergGroupN n`, together with
the mixed radial–angular operator norm
$\|T\|_{L^p_{|x|_h} L^{\bar p_1}_\theta \to L^p_{|x|_h} L^{\bar p_2}_\theta}$, dilation
change-of-variables formulas, and spherical-mean rotation identities.

## Main declarations

* `Papers.arxiv_2304_11792.hardyOp`, `Papers.arxiv_2304_11792.dualHardyOp`,
  `Papers.arxiv_2304_11792.weightedHardyOp`, `Papers.arxiv_2304_11792.weightedCesaroOp`.
* `Papers.arxiv_2304_11792.mixedOpNorm`,
  `Papers.arxiv_2304_11792.mixedOpNorm_eq_of_le_and_tendsto`.
* `Papers.arxiv_2304_11792.hardyOp_eq_integral_ball_one`,
  `Papers.arxiv_2304_11792.dualHardyOp_eq_integral_compl_ball_one`.
* `Papers.arxiv_2304_11792.eKoranyiMixedLpNorm_ofReal`,
  `Papers.arxiv_2304_11792.koranyiMixedLpNorm_ofReal`,
  `Papers.arxiv_2304_11792.memKoranyiMixedLp_ofReal_iff`.
* `Papers.arxiv_2304_11792.hardyOp_koranyiSphericalMean`,
  `Papers.arxiv_2304_11792.dualHardyOp_koranyiSphericalMean`.
* `Papers.arxiv_2304_11792.weightedHardyOp_koranyiSphericalMean`,
  `Papers.arxiv_2304_11792.weightedCesaroOp_koranyiSphericalMean`.

## Source correspondence

* `main.tex` (`arXiv:2304.11792v1`, Section 1):
  * Unnumbered display (1), `main.tex:121-123`: `hardyOp`, `dualHardyOp`.
  * Definition 1 (`main.tex:131-136`): `weightedHardyOp`.
  * Definition 2 (`main.tex:137-147`): `weightedCesaroOp`.
  * Definition 3 (`main.tex:151-157`): `HeisenbergGroupN.MemKoranyiMixedLp`,
    `HeisenbergGroupN.koranyiMixedLpNorm` (imported from
    `PaperLib.Analysis.HeisenbergHeat.KoranyiMixedLp`).
  * Rotation reduction (`main.tex:174-209`, `221-226`): `hardyOp_koranyiSphericalMean`,
    `dualHardyOp_koranyiSphericalMean`, `hardyOp_eq_integral_ball_one`,
    `dualHardyOp_eq_integral_compl_ball_one`, `weightedHardyOp_koranyiSphericalMean`,
    `weightedCesaroOp_koranyiSphericalMean`.

## Formalization notes

* In `main.tex:115`, the Korányi unit-ball volume $\Omega_Q$ is written with an extra factor of $2$;
  `HeisenbergGroupN.unitKoranyiBallVol` gives the exact volume $\Omega_Q = |B(1, 1)|$.
* In `main.tex:132-146`, measurability and weight-integrability hypotheses on $w$ are left
  implicit and made explicit in the integration and commutation lemmas below.
-/

public section

open Filter Function HeisenbergGroupN MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2304_11792

/-! ### 1. Definitions of the Four Hardy-Type Operators and Mixed Operator Norm -/

section Definitions

/-- The **$n$-dimensional Heisenberg Hardy operator**
$$\mathcal{H}_h f(\eta) := \frac{1}{\Omega_Q |\eta|_{\mathbf{H}_n}^Q}
  \int_{|\zeta|_{\mathbf{H}_n} < |\eta|_{\mathbf{H}_n}} f(\zeta)\,d\mu(\zeta)$$
for $\eta \neq 1$, extended by $0$ at the group identity $\eta = 1$. -/
@[expose] noncomputable def hardyOp (n : ℕ) (f : HeisenbergGroupN n → ℂ)
    (η : HeisenbergGroupN n) : ℂ := by
  classical
  exact if η = 1 then 0 else
    ((unitKoranyiBallVol n).toReal * koranyiNorm η ^ (2 * n + 2 : ℝ))⁻¹ •
      ∫ ζ in Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η), f ζ

/-- Definitional unfolding of `hardyOp`. -/
theorem hardyOp_def (n : ℕ) (f : HeisenbergGroupN n → ℂ) (η : HeisenbergGroupN n) :
    hardyOp n f η = (by
      classical
      exact if η = 1 then 0 else
        ((unitKoranyiBallVol n).toReal * koranyiNorm η ^ (2 * n + 2 : ℝ))⁻¹ •
          ∫ ζ in Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η), f ζ) := rfl

@[simp]
theorem hardyOp_one (n : ℕ) (f : HeisenbergGroupN n → ℂ) :
    hardyOp n f 1 = 0 := by
  simp [hardyOp_def]

theorem hardyOp_of_ne_one {n : ℕ} (f : HeisenbergGroupN n → ℂ)
    {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    hardyOp n f η =
      ((unitKoranyiBallVol n).toReal * koranyiNorm η ^ (2 * n + 2 : ℝ))⁻¹ •
        ∫ ζ in Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η), f ζ := by
  simp [hardyOp_def, hη]

/-- The **dual $n$-dimensional Heisenberg Hardy operator**
$$\mathcal{H}^*_h f(\eta) := \int_{|\zeta|_{\mathbf{H}_n} \ge |\eta|_{\mathbf{H}_n}}
  \frac{f(\zeta)}{\Omega_Q |\zeta|_{\mathbf{H}_n}^Q}\,d\mu(\zeta)$$
for $\eta \neq 1$, extended by $0$ at the group identity $\eta = 1$. -/
@[expose] noncomputable def dualHardyOp (n : ℕ) (f : HeisenbergGroupN n → ℂ)
    (η : HeisenbergGroupN n) : ℂ := by
  classical
  exact if η = 1 then 0 else
    ∫ ζ in (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ,
      ((unitKoranyiBallVol n).toReal * koranyiNorm ζ ^ (2 * n + 2 : ℝ))⁻¹ • f ζ

/-- Definitional unfolding of `dualHardyOp`. -/
theorem dualHardyOp_def (n : ℕ) (f : HeisenbergGroupN n → ℂ) (η : HeisenbergGroupN n) :
    dualHardyOp n f η = (by
      classical
      exact if η = 1 then 0 else
        ∫ ζ in (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ,
          ((unitKoranyiBallVol n).toReal * koranyiNorm ζ ^ (2 * n + 2 : ℝ))⁻¹ • f ζ) := rfl

@[simp]
theorem dualHardyOp_one (n : ℕ) (f : HeisenbergGroupN n → ℂ) :
    dualHardyOp n f 1 = 0 := by
  simp [dualHardyOp_def]

theorem dualHardyOp_of_ne_one {n : ℕ} (f : HeisenbergGroupN n → ℂ)
    {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    dualHardyOp n f η =
      ∫ ζ in (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ,
        ((unitKoranyiBallVol n).toReal * koranyiNorm ζ ^ (2 * n + 2 : ℝ))⁻¹ • f ζ := by
  simp [dualHardyOp_def, hη]

/-- The **$n$-dimensional weighted Heisenberg Hardy operator**
$$\mathcal{H}_{hw} f(\eta) := \int_0^1 f(\delta_t \eta)\,w(t)\,dt.$$ -/
@[expose] noncomputable def weightedHardyOp (n : ℕ) (w : ℝ → ℝ) (f : HeisenbergGroupN n → ℂ)
    (η : HeisenbergGroupN n) : ℂ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, w t • f (dilation t η)

/-- Definitional unfolding of `weightedHardyOp`. -/
theorem weightedHardyOp_def (n : ℕ) (w : ℝ → ℝ) (f : HeisenbergGroupN n → ℂ)
    (η : HeisenbergGroupN n) :
    weightedHardyOp n w f η = ∫ t in Set.Ioo (0 : ℝ) 1, w t • f (dilation t η) := rfl

/-- The **$n$-dimensional weighted Heisenberg Cesàro operator**
$$\mathcal{H}^*_{hw} f(\eta) := \int_0^1 \frac{f(\delta_{1/t} \eta)}{t^Q}\,w(t)\,dt.$$ -/
@[expose] noncomputable def weightedCesaroOp (n : ℕ) (w : ℝ → ℝ) (f : HeisenbergGroupN n → ℂ)
    (η : HeisenbergGroupN n) : ℂ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, (t ^ (-(2 * n + 2 : ℝ)) * w t) • f (dilation t⁻¹ η)

/-- Definitional unfolding of `weightedCesaroOp`. -/
theorem weightedCesaroOp_def (n : ℕ) (w : ℝ → ℝ) (f : HeisenbergGroupN n → ℂ)
    (η : HeisenbergGroupN n) :
    weightedCesaroOp n w f η =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        (t ^ (-(2 * n + 2 : ℝ)) * w t) • f (dilation t⁻¹ η) := rfl

/-- The **mixed radial–angular operator norm**
$$\|T\|_{L^p_{|x|_h} L^{\bar p_1}_\theta \to L^p_{|x|_h} L^{\bar p_2}_\theta}
  := \sup\left\{ \frac{\|T f\|_{L^p_{|x|_h} L^{\bar p_2}_\theta}}
    {\|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta}} :
    f \in L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n),\;
    \|f\|_{L^p_{|x|_h} L^{\bar p_1}_\theta} \ne 0 \right\}.$$ -/
@[expose] noncomputable def mixedOpNorm (n : ℕ) (p pBar₁ pBar₂ : ℝ≥0∞)
    (T : (HeisenbergGroupN n → ℂ) → (HeisenbergGroupN n → ℂ)) : ℝ :=
  sSup { r : ℝ | ∃ f : HeisenbergGroupN n → ℂ,
    MemKoranyiMixedLp f p pBar₁ ∧ koranyiMixedLpNorm f p pBar₁ ≠ 0 ∧
    r = koranyiMixedLpNorm (T f) p pBar₂ / koranyiMixedLpNorm f p pBar₁ }

/-- Definitional unfolding of `mixedOpNorm`. -/
theorem mixedOpNorm_def (n : ℕ) (p pBar₁ pBar₂ : ℝ≥0∞)
    (T : (HeisenbergGroupN n → ℂ) → (HeisenbergGroupN n → ℂ)) :
    mixedOpNorm n p pBar₁ pBar₂ T =
      sSup { r : ℝ | ∃ f : HeisenbergGroupN n → ℂ,
        MemKoranyiMixedLp f p pBar₁ ∧ koranyiMixedLpNorm f p pBar₁ ≠ 0 ∧
        r = koranyiMixedLpNorm (T f) p pBar₂ / koranyiMixedLpNorm f p pBar₁ } := rfl

end Definitions

/-! ### 2. Real-to-Complex Bridge and Operator-Norm Sharpness Principle -/

section OperatorNorm

/-- Embedding a real-valued function into `ℂ` preserves `eKoranyiMixedLpNorm`. -/
theorem eKoranyiMixedLpNorm_ofReal {n : ℕ} (f : HeisenbergGroupN n → ℝ) (p pBar : ℝ≥0∞) :
    eKoranyiMixedLpNorm (fun η ↦ (f η : ℂ)) p pBar = eKoranyiMixedLpNorm f p pBar := by
  rw [eKoranyiMixedLpNorm_def, eKoranyiMixedLpNorm_def, eMixedLpNorm_def, eMixedLpNorm_def]
  congr 1; ext r
  by_cases hr : AEStronglyMeasurable (fun ω ↦ koranyiPolarPullback f (ω, r))
      (koranyiSurfaceMeasure n)
  · have hrC : AEStronglyMeasurable
        (fun ω ↦ koranyiPolarPullback (fun η ↦ (f η : ℂ)) (ω, r))
        (koranyiSurfaceMeasure n) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hr
    refine eLpNorm_congr_norm_ae hrC hr (ae_of_all _ fun ω ↦ ?_)
    simp [koranyiPolarPullback_apply]
  · have hrC : ¬ AEStronglyMeasurable
        (fun ω ↦ koranyiPolarPullback (fun η ↦ (f η : ℂ)) (ω, r))
        (koranyiSurfaceMeasure n) := fun h ↦
      hr (by
        simpa [koranyiPolarPullback_apply] using Complex.continuous_re.comp_aestronglyMeasurable h)
    rw [eLpNorm_of_not_aestronglyMeasurable hrC, eLpNorm_of_not_aestronglyMeasurable hr]

/-- Embedding a real-valued function into `ℂ` preserves `koranyiMixedLpNorm`. -/
theorem koranyiMixedLpNorm_ofReal {n : ℕ} (f : HeisenbergGroupN n → ℝ) (p pBar : ℝ≥0∞) :
    koranyiMixedLpNorm (fun η ↦ (f η : ℂ)) p pBar = koranyiMixedLpNorm f p pBar := by
  simp only [koranyiMixedLpNorm_def, eKoranyiMixedLpNorm_ofReal]

/-- Embedding a real-valued function into `ℂ` preserves `MemKoranyiMixedLp`. -/
theorem memKoranyiMixedLp_ofReal_iff {n : ℕ} (f : HeisenbergGroupN n → ℝ) (p pBar : ℝ≥0∞) :
    MemKoranyiMixedLp (fun η ↦ (f η : ℂ)) p pBar ↔ MemKoranyiMixedLp f p pBar := by
  simp only [memKoranyiMixedLp_iff, eKoranyiMixedLpNorm_ofReal]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    simpa using Complex.continuous_re.comp_aestronglyMeasurable h
  · intro h
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable h

/-- Non-vanishing of the radial witness `koranyiMixedLpRadialWitness n p` in
$L^p_{|x|_h} L^{\bar p}_\theta(\mathbf{H}_n)$ for $0 < p < \infty$ and $\bar p \ne 0$. -/
theorem koranyiMixedLpNorm_radialWitness_ne_zero (n : ℕ) {p : ℝ} (hp : 0 < p)
    {pBar : ℝ≥0∞} (hpBar : pBar ≠ 0) :
    koranyiMixedLpNorm (koranyiMixedLpRadialWitness n p) (ENNReal.ofReal p) pBar ≠ 0 := by
  have hmem := memKoranyiMixedLp_koranyiMixedLpRadialWitness (n := n) hp pBar
  intro h0
  have he0 : eKoranyiMixedLpNorm (koranyiMixedLpRadialWitness n p) (ENNReal.ofReal p) pBar = 0 := by
    have := congrArg ENNReal.ofReal h0
    rwa [ofReal_koranyiMixedLpNorm hmem, ENNReal.ofReal_zero] at this
  have hrad_meas : AEStronglyMeasurable
      (fun r : Set.Ioi (0 : ℝ) ↦ Set.indicator (Set.Ioi (1 : ℝ))
        (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p) - 1)) (r : ℝ))
      (Measure.volumeIoiPow (2 * n + 1)) :=
    (((measurable_id.pow_const _).indicator measurableSet_Ioi).comp
      measurable_subtype_coe).aestronglyMeasurable
  have hcomp := eKoranyiMixedLpNorm_comp_koranyiNorm hrad_meas (ENNReal.ofReal p) hpBar
  have hfn : (fun η : HeisenbergGroupN n ↦
      Set.indicator (Set.Ioi (1 : ℝ)) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p) - 1))
        (koranyiNorm η)) = koranyiMixedLpRadialWitness n p := by
    ext η
    change Set.indicator (Set.Ioi (1 : ℝ)) (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p) - 1))
        (koranyiNorm η) =
      if 1 < koranyiNorm η then koranyiNorm η ^ (-((2 * n + 2 : ℝ) / p + 1)) else 0
    by_cases h1 : 1 < koranyiNorm η
    · have hm : koranyiNorm η ∈ Set.Ioi (1 : ℝ) := h1
      simp only [h1, ↓reduceIte, Set.indicator_of_mem hm]
      congr 1; ring
    · have hm : koranyiNorm η ∉ Set.Ioi (1 : ℝ) := h1
      simp only [h1, ↓reduceIte, Set.indicator_of_notMem hm]
  rw [hfn, he0] at hcomp
  rcases mul_eq_zero.mp hcomp.symm with hsurf | hrad
  · have hpos : (0 : ℝ≥0∞) < (koranyiSurfaceMeasure n Set.univ) ^ (pBar⁻¹).toReal :=
      ENNReal.rpow_pos (koranyiSurfaceMeasure_pos n) (measure_ne_top _ _)
    exact hpos.ne' hsurf
  · have hae_zero := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp hrad
    have hae := (TauCeti.ae_volumeIoiPow_iff (2 * n + 1)
      (fun r : ℝ ↦ Set.indicator (Set.Ioi (1 : ℝ))
        (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p) - 1)) r = 0)).mp hae_zero
    have hae_Ioi1 : ∀ᵐ r ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        Set.indicator (Set.Ioi (1 : ℝ))
          (fun r ↦ r ^ (-((2 * n + 2 : ℝ) / p) - 1)) r = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hae] with r hr hr1
      exact hr (lt_trans zero_lt_one hr1)
    have hne_bot : (ae (volume.restrict (Set.Ioi (1 : ℝ)))).NeBot :=
      ae_neBot.mpr (by simp)
    obtain ⟨r, hval, hr1⟩ := (hae_Ioi1.and (ae_restrict_mem measurableSet_Ioi)).exists
    rw [Set.indicator_of_mem hr1] at hval
    exact (Real.rpow_pos_of_pos (lt_trans zero_lt_one hr1) _).ne' hval

/-- **General operator-norm exactness criterion**: an upper bound `‖T f‖ ≤ C ‖f‖` together with
an asymptotic lower bound `c ε ‖f_ε‖ ≤ ‖T f_ε‖` (`c ε → C` as `ε → 0⁺`) pins down
`mixedOpNorm n p pBar₁ pBar₂ T = C`. -/
theorem mixedOpNorm_eq_of_le_and_tendsto {n : ℕ} {p pBar₁ pBar₂ : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp : p ≠ ∞) (hpBar₁ : pBar₁ ≠ 0)
    {T : (HeisenbergGroupN n → ℂ) → (HeisenbergGroupN n → ℂ)} {C : ℝ}
    (hupper : ∀ f : HeisenbergGroupN n → ℂ, MemKoranyiMixedLp f p pBar₁ →
      koranyiMixedLpNorm (T f) p pBar₂ ≤ C * koranyiMixedLpNorm f p pBar₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (f : ℝ → HeisenbergGroupN n → ℂ) (c : ℝ → ℝ)
    (hf_mem : ∀ ε, 0 < ε → ε < ε₀ → MemKoranyiMixedLp (f ε) p pBar₁)
    (hf_ne : ∀ ε, 0 < ε → ε < ε₀ → koranyiMixedLpNorm (f ε) p pBar₁ ≠ 0)
    (hlower : ∀ ε, 0 < ε → ε < ε₀ →
      c ε * koranyiMixedLpNorm (f ε) p pBar₁ ≤ koranyiMixedLpNorm (T (f ε)) p pBar₂)
    (htend : Tendsto c (𝓝[>] 0) (𝓝 C)) :
    mixedOpNorm n p pBar₁ pBar₂ T = C := by
  let S : Set ℝ := { r : ℝ | ∃ g : HeisenbergGroupN n → ℂ,
    MemKoranyiMixedLp g p pBar₁ ∧ koranyiMixedLpNorm g p pBar₁ ≠ 0 ∧
    r = koranyiMixedLpNorm (T g) p pBar₂ / koranyiMixedLpNorm g p pBar₁ }
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp
  have hS_ne : S.Nonempty := by
    have hmem0 := (memKoranyiMixedLp_ofReal_iff (koranyiMixedLpRadialWitness n p.toReal)
      (ENNReal.ofReal p.toReal) pBar₁).mpr
      (memKoranyiMixedLp_koranyiMixedLpRadialWitness (n := n) hp_pos pBar₁)
    have hne0 : koranyiMixedLpNorm
        (fun η ↦ (koranyiMixedLpRadialWitness n p.toReal η : ℂ))
        (ENNReal.ofReal p.toReal) pBar₁ ≠ 0 := by
      rw [koranyiMixedLpNorm_ofReal]
      exact koranyiMixedLpNorm_radialWitness_ne_zero n hp_pos hpBar₁
    rw [hp_eq] at hmem0 hne0
    exact ⟨_, fun η ↦ (koranyiMixedLpRadialWitness n p.toReal η : ℂ), hmem0, hne0, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro r ⟨g, hg_mem, hg_ne, rfl⟩
    have hg_pos : 0 < koranyiMixedLpNorm g p pBar₁ :=
      lt_of_le_of_ne (koranyiMixedLpNorm_nonneg g p pBar₁) (Ne.symm hg_ne)
    exact (div_le_iff₀ hg_pos).mpr (hupper g hg_mem)
  refine le_antisymm (csSup_le hS_ne ?_) ?_
  · rintro r ⟨g, hg_mem, hg_ne, rfl⟩
    have hg_pos : 0 < koranyiMixedLpNorm g p pBar₁ :=
      lt_of_le_of_ne (koranyiMixedLpNorm_nonneg g p pBar₁) (Ne.symm hg_ne)
    exact (div_le_iff₀ hg_pos).mpr (hupper g hg_mem)
  · refine le_of_tendsto htend ?_
    have hnhds : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
    filter_upwards [hnhds] with ε hε
    have hε_pos : 0 < koranyiMixedLpNorm (f ε) p pBar₁ :=
      lt_of_le_of_ne (koranyiMixedLpNorm_nonneg _ _ _) (Ne.symm (hf_ne ε hε.1 hε.2))
    have hle : c ε ≤ koranyiMixedLpNorm (T (f ε)) p pBar₂ / koranyiMixedLpNorm (f ε) p pBar₁ :=
      (le_div_iff₀ hε_pos).mpr (hlower ε hε.1 hε.2)
    exact hle.trans (le_csSup hS_bdd ⟨f ε, hf_mem ε hε.1 hε.2, hf_ne ε hε.1 hε.2, rfl⟩)

end OperatorNorm

/-! ### 3. Dilation Change-of-Variables and Spherical-Mean Rotation Identities -/

section RotationAndScaling

/-- **Unit-ball dilation representation of $\mathcal{H}_h$**: for $\eta \ne 1$,
$$\mathcal{H}_h f(\eta) = \Omega_Q^{-1} \int_{B(1, 1)}
  f(\delta_{|\eta|_{\mathbf{H}_n}} \zeta)\,d\mu(\zeta).$$ -/
theorem hardyOp_eq_integral_ball_one {n : ℕ} (f : HeisenbergGroupN n → ℂ)
    {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    hardyOp n f η =
      (unitKoranyiBallVol n).toReal⁻¹ •
        ∫ ζ in Metric.ball (1 : HeisenbergGroupN n) 1, f (dilation (koranyiNorm η) ζ) := by
  have hr : 0 < koranyiNorm η := koranyiNorm_pos_of_ne_one hη
  rw [hardyOp_of_ne_one f hη, ← integral_indicator measurableSet_ball,
    ← integral_indicator measurableSet_ball]
  have hdil := integral_comp_dilation hr
    ((Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η)).indicator f)
  have hind : (fun ζ : HeisenbergGroupN n ↦
      (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η)).indicator f
        (dilation (koranyiNorm η) ζ)) =
      (Metric.ball (1 : HeisenbergGroupN n) 1).indicator
        (fun ζ ↦ f (dilation (koranyiNorm η) ζ)) := by
    ext ζ
    have hmem : dilation (koranyiNorm η) ζ ∈
        Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η) ↔
        ζ ∈ Metric.ball (1 : HeisenbergGroupN n) 1 := by
      simp only [Metric.mem_ball, HeisenbergGroupN.dist_one_right, koranyiNorm_dilation,
        abs_of_pos hr]
      exact mul_lt_iff_lt_one_right hr
    by_cases hζ : ζ ∈ Metric.ball (1 : HeisenbergGroupN n) 1
    · rw [Set.indicator_of_mem (hmem.mpr hζ), Set.indicator_of_mem hζ]
    · rw [Set.indicator_of_notMem (mt hmem.mp hζ), Set.indicator_of_notMem hζ]
  rw [hind] at hdil
  have hr_ne : koranyiNorm η ^ (2 * n + 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hball : ∫ ζ : HeisenbergGroupN n,
      (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η)).indicator f ζ =
      koranyiNorm η ^ (2 * n + 2 : ℝ) •
        ∫ ζ : HeisenbergGroupN n,
          (Metric.ball (1 : HeisenbergGroupN n) 1).indicator
            (fun ζ ↦ f (dilation (koranyiNorm η) ζ)) ζ := by
    rw [hdil, smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul]
  rw [hball, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]

/-- **Exterior dilation representation of $\mathcal{H}^*_h$**: for $\eta \ne 1$,
$$\mathcal{H}^*_h f(\eta) = \Omega_Q^{-1} \int_{\mathbf{H}_n \setminus B(1, 1)}
  |\zeta|_{\mathbf{H}_n}^{-Q} f(\delta_{|\eta|_{\mathbf{H}_n}} \zeta)\,d\mu(\zeta).$$ -/
theorem dualHardyOp_eq_integral_compl_ball_one {n : ℕ} (f : HeisenbergGroupN n → ℂ)
    {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    dualHardyOp n f η =
      (unitKoranyiBallVol n).toReal⁻¹ •
        ∫ ζ in (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ,
          koranyiNorm ζ ^ (-(2 * n + 2 : ℝ)) • f (dilation (koranyiNorm η) ζ) := by
  have hr : 0 < koranyiNorm η := koranyiNorm_pos_of_ne_one hη
  rw [dualHardyOp_of_ne_one f hη, ← integral_indicator measurableSet_ball.compl,
    ← integral_indicator measurableSet_ball.compl]
  let g : HeisenbergGroupN n → ℂ := fun ζ ↦
    ((unitKoranyiBallVol n).toReal * koranyiNorm ζ ^ (2 * n + 2 : ℝ))⁻¹ • f ζ
  have hdil := integral_comp_dilation hr
    ((Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ.indicator g)
  have hind : (fun ζ : HeisenbergGroupN n ↦
      (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ.indicator g
        (dilation (koranyiNorm η) ζ)) =
      (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ.indicator
        (fun ζ ↦ koranyiNorm η ^ (-(2 * n + 2 : ℝ)) •
          ((unitKoranyiBallVol n).toReal⁻¹ •
            (koranyiNorm ζ ^ (-(2 * n + 2 : ℝ)) • f (dilation (koranyiNorm η) ζ)))) := by
    ext ζ
    have hmem : dilation (koranyiNorm η) ζ ∈
        (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ ↔
        ζ ∈ (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_ball, HeisenbergGroupN.dist_one_right,
        koranyiNorm_dilation, abs_of_pos hr, not_lt]
      exact le_mul_iff_one_le_right hr
    by_cases hζ : ζ ∈ (Metric.ball (1 : HeisenbergGroupN n) 1)ᶜ
    · rw [Set.indicator_of_mem (hmem.mpr hζ), Set.indicator_of_mem hζ]
      dsimp only [g]
      rw [koranyiNorm_dilation, abs_of_pos hr,
        Real.mul_rpow hr.le (koranyiNorm_nonneg ζ), mul_inv, mul_inv,
        ← Real.rpow_neg hr.le, ← Real.rpow_neg (koranyiNorm_nonneg ζ),
        smul_smul, smul_smul]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (mt hmem.mp hζ), Set.indicator_of_notMem hζ]
  rw [hind, integral_indicator measurableSet_ball.compl, integral_smul, integral_smul,
    ← integral_indicator measurableSet_ball.compl] at hdil
  have hr_ne : koranyiNorm η ^ (-(2 * n + 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hcancel := congrArg (fun z : ℂ ↦ (koranyiNorm η ^ (-(2 * n + 2 : ℝ)))⁻¹ • z) hdil
  rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul] at hcancel
  rw [smul_smul, inv_mul_cancel₀ hr_ne, one_smul] at hcancel
  exact hcancel.symm

/-- **Rotation invariance of $\mathcal{H}_h$**: replacing $f$ by its Korányi spherical mean
$M_{\mathrm{S}} f$ leaves $\mathcal{H}_h f$ unchanged everywhere on $\mathbf{H}_n$. -/
theorem hardyOp_koranyiSphericalMean {n : ℕ} {f : HeisenbergGroupN n → ℂ}
    {p pBar : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hpBar : 1 ≤ pBar)
    (hf : MemKoranyiMixedLp f p pBar) :
    hardyOp n (koranyiSphericalMean f) = hardyOp n f := by
  ext η
  by_cases hη : η = 1
  · subst hη; simp
  · rw [hardyOp_of_ne_one _ hη, hardyOp_of_ne_one _ hη]
    congr 1
    have hint1 : IntegrableOn f (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η)) volume :=
      hf.integrableOn_ball hp1 hp hpBar (koranyiNorm η)
    have hint2 : IntegrableOn (koranyiSphericalMean f)
        (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η)) volume :=
      (hf.koranyiSphericalMean hpBar).integrableOn_ball hp1 hp hpBar (koranyiNorm η)
    rw [setIntegral_ball_eq_integral_Ioo hint2, setIntegral_ball_eq_integral_Ioo hint1]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    congr 1
    have hconst : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        koranyiSphericalMean f (dilation r (ω : HeisenbergGroupN n)) =
          (koranyiSphereArea n)⁻¹ •
            ∫ ω' : Metric.sphere (1 : HeisenbergGroupN n) 1,
              f (dilation r (ω' : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := fun ω ↦ by
      rw [koranyiSphericalMean_def, koranyiNorm_dilation, abs_of_pos hr.1,
        koranyiNorm_coe_sphere, mul_one]
    simp_rw [hconst, integral_const, ← koranyiSphereArea_def, smul_smul]
    have harea_ne : koranyiSphereArea n ≠ 0 := (koranyiSphereArea_pos n).ne'
    rw [mul_inv_cancel₀ harea_ne, one_smul]

/-- **Rotation invariance of $\mathcal{H}^*_h$**: replacing $f$ by its Korányi spherical mean
$M_{\mathrm{S}} f$ leaves $\mathcal{H}^*_h f$ unchanged everywhere on $\mathbf{H}_n$. -/
theorem dualHardyOp_koranyiSphericalMean {n : ℕ} {f : HeisenbergGroupN n → ℂ}
    {p pBar : ℝ≥0∞} (hp1 : 1 < p) (hp : p ≠ ∞) (hpBar : 1 ≤ pBar)
    (hf : MemKoranyiMixedLp f p pBar) :
    dualHardyOp n (koranyiSphericalMean f) = dualHardyOp n f := by
  ext η
  by_cases hη : η = 1
  · subst hη; simp
  · rw [dualHardyOp_of_ne_one _ hη, dualHardyOp_of_ne_one _ hη]
    have hr_pos : 0 < koranyiNorm η := koranyiNorm_pos_of_ne_one hη
    let g₁ : HeisenbergGroupN n → ℂ := fun ζ ↦
      ((unitKoranyiBallVol n).toReal * koranyiNorm ζ ^ (2 * n + 2 : ℝ))⁻¹ • f ζ
    let g₂ : HeisenbergGroupN n → ℂ := fun ζ ↦
      ((unitKoranyiBallVol n).toReal * koranyiNorm ζ ^ (2 * n + 2 : ℝ))⁻¹ •
        koranyiSphericalMean f ζ
    have hint1 : Integrable ((Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ.indicator g₁)
        volume := by
      have h0 := hf.integrableOn_compl_ball_koranyiNorm_neg hp1 hp hpBar hr_pos
      have h1 : IntegrableOn g₁ (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ volume := by
        refine IntegrableOn.congr_fun (h0.smul (unitKoranyiBallVol n).toReal⁻¹)
          (fun ζ _ ↦ ?_) measurableSet_ball.compl
        dsimp only [g₁, Pi.smul_apply]
        rw [smul_smul, mul_inv, ← Real.rpow_neg (koranyiNorm_nonneg ζ)]
      exact h1.integrable_indicator measurableSet_ball.compl
    have hint2 : Integrable ((Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ.indicator g₂)
        volume := by
      have h0 := (hf.koranyiSphericalMean hpBar).integrableOn_compl_ball_koranyiNorm_neg
        hp1 hp hpBar hr_pos
      have h1 : IntegrableOn g₂ (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ volume := by
        refine IntegrableOn.congr_fun (h0.smul (unitKoranyiBallVol n).toReal⁻¹)
          (fun ζ _ ↦ ?_) measurableSet_ball.compl
        dsimp only [g₂, Pi.smul_apply]
        rw [smul_smul, mul_inv, ← Real.rpow_neg (koranyiNorm_nonneg ζ)]
      exact h1.integrable_indicator measurableSet_ball.compl
    rw [← integral_indicator measurableSet_ball.compl,
      ← integral_indicator measurableSet_ball.compl,
      integral_eq_integral_Ioi_integral_koranyiSurface _ hint2,
      integral_eq_integral_Ioi_integral_koranyiSurface _ hint1]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    congr 1
    have hr_pos' : 0 < r := hr
    have hmem : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        dilation r (ω : HeisenbergGroupN n) ∈
          (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ ↔
        koranyiNorm η ≤ r := fun ω ↦ by
      simp only [mem_compl_iff, Metric.mem_ball, HeisenbergGroupN.dist_one_right,
        koranyiNorm_dilation, abs_of_pos hr_pos', koranyiNorm_coe_sphere, mul_one, not_lt]
    by_cases hRr : koranyiNorm η ≤ r
    · have h1 : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ.indicator g₁
            (dilation r (ω : HeisenbergGroupN n)) =
          ((unitKoranyiBallVol n).toReal * r ^ (2 * n + 2 : ℝ))⁻¹ •
            f (dilation r (ω : HeisenbergGroupN n)) := fun ω ↦ by
        rw [Set.indicator_of_mem ((hmem ω).mpr hRr)]
        dsimp only [g₁]
        rw [koranyiNorm_dilation, abs_of_pos hr_pos', koranyiNorm_coe_sphere, mul_one]
      have h2 : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ.indicator g₂
            (dilation r (ω : HeisenbergGroupN n)) =
          ((unitKoranyiBallVol n).toReal * r ^ (2 * n + 2 : ℝ))⁻¹ •
            ((koranyiSphereArea n)⁻¹ •
              ∫ ω' : Metric.sphere (1 : HeisenbergGroupN n) 1,
                f (dilation r (ω' : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n) := fun ω ↦ by
        rw [Set.indicator_of_mem ((hmem ω).mpr hRr)]
        dsimp only [g₂]
        rw [koranyiNorm_dilation, abs_of_pos hr_pos', koranyiNorm_coe_sphere, mul_one,
          koranyiSphericalMean_def, koranyiNorm_dilation, abs_of_pos hr_pos',
          koranyiNorm_coe_sphere, mul_one]
      simp_rw [h1, h2, integral_smul, integral_const, ← koranyiSphereArea_def, smul_smul]
      have harea_ne : koranyiSphereArea n ≠ 0 := (koranyiSphereArea_pos n).ne'
      rw [inv_mul_cancel₀ harea_ne, mul_one]
    · have h1 : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ.indicator g₁
            (dilation r (ω : HeisenbergGroupN n)) = 0 := fun ω ↦
        Set.indicator_of_notMem (mt (hmem ω).mp hRr) _
      have h2 : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          (Metric.ball (1 : HeisenbergGroupN n) (koranyiNorm η))ᶜ.indicator g₂
            (dilation r (ω : HeisenbergGroupN n)) = 0 := fun ω ↦
        Set.indicator_of_notMem (mt (hmem ω).mp hRr) _
      simp_rw [h1, h2]

/-- **Rotation commutation of $\mathcal{H}_{hw}$**: $M_{\mathrm{S}}(\mathcal{H}_{hw} f) =
\mathcal{H}_{hw}(M_{\mathrm{S}} f)$ whenever $(\omega, t) \mapsto w(t) f(\delta_{t|\eta|} \omega)$
is integrable on $\mathbf{S}_{\mathbf{H}_n} \times (0, 1)$. -/
theorem weightedHardyOp_koranyiSphericalMean {n : ℕ} {w : ℝ → ℝ}
    {f : HeisenbergGroupN n → ℂ} {η : HeisenbergGroupN n}
    (hint : Integrable (fun q : Metric.sphere (1 : HeisenbergGroupN n) 1 × ℝ ↦
        w q.2 • f (dilation (q.2 * koranyiNorm η) (q.1 : HeisenbergGroupN n)))
      ((koranyiSurfaceMeasure n).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    koranyiSphericalMean (weightedHardyOp n w f) η =
      weightedHardyOp n w (koranyiSphericalMean f) η := by
  rw [koranyiSphericalMean_def, weightedHardyOp_def]
  have h1 : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
      weightedHardyOp n w f (dilation (koranyiNorm η) (ω : HeisenbergGroupN n)) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          w t • f (dilation (t * koranyiNorm η) (ω : HeisenbergGroupN n)) := fun ω ↦ by
    rw [weightedHardyOp_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [dilation_dilation]
  simp_rw [h1]
  rw [integral_integral_swap hint, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [koranyiSphericalMean_def, koranyiNorm_dilation, abs_of_pos ht.1]
  simp_rw [integral_smul, smul_smul, mul_comm (w t)]

/-- **Rotation commutation of $\mathcal{H}^*_{hw}$**: $M_{\mathrm{S}}(\mathcal{H}^*_{hw} f) =
\mathcal{H}^*_{hw}(M_{\mathrm{S}} f)$ under joint integrability on
$\mathbf{S}_{\mathbf{H}_n} \times (0, 1)$. -/
theorem weightedCesaroOp_koranyiSphericalMean {n : ℕ} {w : ℝ → ℝ}
    {f : HeisenbergGroupN n → ℂ} {η : HeisenbergGroupN n}
    (hint : Integrable (fun q : Metric.sphere (1 : HeisenbergGroupN n) 1 × ℝ ↦
        (q.2 ^ (-(2 * n + 2 : ℝ)) * w q.2) •
          f (dilation (q.2⁻¹ * koranyiNorm η) (q.1 : HeisenbergGroupN n)))
      ((koranyiSurfaceMeasure n).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    koranyiSphericalMean (weightedCesaroOp n w f) η =
      weightedCesaroOp n w (koranyiSphericalMean f) η := by
  rw [koranyiSphericalMean_def, weightedCesaroOp_def]
  have h1 : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
      weightedCesaroOp n w f (dilation (koranyiNorm η) (ω : HeisenbergGroupN n)) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (t ^ (-(2 * n + 2 : ℝ)) * w t) •
            f (dilation (t⁻¹ * koranyiNorm η) (ω : HeisenbergGroupN n)) := fun ω ↦ by
    rw [weightedCesaroOp_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [dilation_dilation]
  simp_rw [h1]
  rw [integral_integral_swap hint, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [koranyiSphericalMean_def, koranyiNorm_dilation, abs_of_pos (inv_pos.mpr ht.1)]
  simp_rw [integral_smul, smul_smul, mul_comm (t ^ (-(2 * n + 2 : ℝ)) * w t)]

end RotationAndScaling

end Papers.arxiv_2304_11792
