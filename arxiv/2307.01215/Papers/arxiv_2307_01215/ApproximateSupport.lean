module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional Donoho-Stark
   Approximate Support Uncertainty Principle", arXiv:2307.01215,
   https://arxiv.org/abs/2307.01215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Approximate Support Uncertainty Principles on $L^2(\mathbb{R}^d)$ and $\mathbb{C}^d$

Formalizes the background definitions and Donoho–Stark approximate support uncertainty principles
from Section 1 of K. Mahesh Krishna, *Functional Donoho-Stark Approximate Support Uncertainty
Principle* (`arXiv:2307.01215v1`), proved under standard Lean axioms.

## Main declarations

- `IsEpsSupportedL2`: `ε`-approximate support for functions in `L²(ℝ^d)` (`0 ≤ ε < 1`).
- `lp_norm_eq_integral_sq`, `isEpsSupportedL2_iff_eLpNorm`: norm characterizations of `L²`
  approximate support.
- `donohoStark_approximateSupport`, `donohoStark_approximateSupport_unconditional`: the continuous
  Donoho–Stark approximate support uncertainty principle (Theorem 1.1).
- `donohoStark_approximateSupport_counterexample`: explicit counterexample on `ℝ` when `ε + δ > 1`.
- `IsEpsSupportedFin`, `isEpsSupportedFin_iff_sq`: `ε`-approximate support for vectors in `ℂ^d`
  (Definition 1.2).
- `unitaryDft`, `unitaryDft_apply`, `sum_norm_sq_unitaryDft`, `norm_unitaryDft_le`: unitary
  discrete Fourier transform on `Fin d → ℂ` with Plancherel identity and supremum bound.
- `finite_donohoStark_approximateSupport`, `finite_donohoStark_approximateSupport_unconditional`:
  the finite Donoho–Stark approximate support uncertainty principle (Theorem 1.3).
- `finite_donohoStark_counterexample`: explicit counterexample in `ℂ^3` when `ε + δ > 1`.

## Source correspondence

- `IsEpsSupportedL2`: Section 1 display definition of `ε`-supported functions in `L²(ℝ^d)`.
- `donohoStark_approximateSupport`: Theorem 1.1.
- `IsEpsSupportedFin`: Definition 1.2.
- `finite_donohoStark_approximateSupport`: Theorem 1.3.
-/

public section

namespace Papers.arxiv_2307_01215

open MeasureTheory Filter Topology
open scoped FourierTransform RealInnerProductSpace ENNReal

section ContinuousL2

/-- A function `f ∈ L²(ℝ^d)` is `ε`-supported on a measurable subset `E ⊆ ℝ^d` (`0 ≤ ε < 1`)
if `(∫ x in Eᶜ, ‖f x‖ ^ 2) ^ (1 / 2) ≤ ε * (∫ x, ‖f x‖ ^ 2) ^ (1 / 2)`. -/
def IsEpsSupportedL2 {d : ℕ} (ε : ℝ)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)
    (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧ MeasurableSet E ∧
    (∫ x in Eᶜ, ‖f x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ ε * (∫ x, ‖f x‖ ^ 2) ^ ((1 : ℝ) / 2)

private lemma eLpNorm_two_restrict_toReal {d : ℕ}
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.toReal (eLpNorm f 2 (volume.restrict S)) =
      (∫ x in S, ‖f x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hmem : MemLp f 2 (volume.restrict S) := (Lp.memLp f).restrict S
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (volume.restrict S) :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hmem.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  have hlint : ∫⁻ x in S, ‖f x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x in S, ‖f x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  rw [hlint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- The `L²` norm of `f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume` equals the square root
of the integral of `‖f x‖ ^ 2`. -/
theorem lp_norm_eq_integral_sq {d : ℕ}
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    ‖f‖ = (∫ x, ‖f x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have h1 : eLpNorm (f : _ → ℂ) 2 volume = eLpNorm (f : _ → ℂ) 2 (volume.restrict Set.univ) := by
    rw [Measure.restrict_univ]
  rw [Lp.norm_def, h1, eLpNorm_two_restrict_toReal]
  simp

/-- Characterization of `IsEpsSupportedL2` in terms of `eLpNorm` of the complement indicator. -/
theorem isEpsSupportedL2_iff_eLpNorm {d : ℕ} {ε : ℝ}
    {f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume}
    {E : Set (EuclideanSpace ℝ (Fin d))} :
    IsEpsSupportedL2 ε f E ↔
      0 ≤ ε ∧ ε < 1 ∧ MeasurableSet E ∧
        ENNReal.toReal (eLpNorm (Eᶜ.indicator f) 2 volume) ≤ ε * ‖f‖ := by
  refine ⟨fun ⟨h0, h1, hE, hle⟩ ↦ ⟨h0, h1, hE, ?_⟩, fun ⟨h0, h1, hE, hle⟩ ↦ ⟨h0, h1, hE, ?_⟩⟩
  · rwa [eLpNorm_indicator_eq_eLpNorm_restrict hE.compl.nullMeasurableSet,
      eLpNorm_two_restrict_toReal, lp_norm_eq_integral_sq]
  · rwa [eLpNorm_indicator_eq_eLpNorm_restrict hE.compl.nullMeasurableSet,
      eLpNorm_two_restrict_toReal, lp_norm_eq_integral_sq] at hle

private noncomputable def lpIndicator {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume :=
  ((Lp.memLp f).indicator hE.nullMeasurableSet).toLp (E.indicator (f : _ → ℂ))

private lemma lpIndicator_coeFn {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    (lpIndicator E hE f : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      E.indicator (f : _ → ℂ) :=
  MemLp.coeFn_toLp _

private lemma norm_lpIndicator {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    ‖lpIndicator E hE f‖ = (∫ x in E, ‖f x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [lpIndicator, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet,
    eLpNorm_two_restrict_toReal]

private lemma norm_lpIndicator_le {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    ‖lpIndicator E hE f‖ ≤ ‖f‖ := by
  rw [lpIndicator, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_indicator_le (f : _ → ℂ) hE.nullMeasurableSet)

private lemma norm_sub_lpIndicator {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    ‖f - lpIndicator E hE f‖ = (∫ x in Eᶜ, ‖f x‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hsub : ((f : EuclideanSpace ℝ (Fin d) → ℂ) -
      (lpIndicator E hE f : EuclideanSpace ℝ (Fin d) → ℂ)) =ᵐ[volume]
      Eᶜ.indicator (f : _ → ℂ) := by
    filter_upwards [lpIndicator_coeFn E hE f] with x hx2
    rw [Pi.sub_apply, hx2]
    by_cases hx : x ∈ E <;> simp [hx]
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub f (lpIndicator E hE f)),
    eLpNorm_congr_ae hsub,
    eLpNorm_indicator_eq_eLpNorm_restrict hE.compl.nullMeasurableSet,
    eLpNorm_two_restrict_toReal]

private lemma integrable_lpIndicator_of_measure_ne_top {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) (hEtop : volume E ≠ ∞)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    Integrable (lpIndicator E hE f : EuclideanSpace ℝ (Fin d) → ℂ) volume := by
  have h1 : MemLp (E.indicator (f : _ → ℂ)) 1 volume := by
    have hfin : IsFiniteMeasure (volume.restrict E) := ⟨by simpa [lt_top_iff_ne_top] using hEtop⟩
    rw [memLp_indicator_iff_restrict hE.nullMeasurableSet]
    exact ((Lp.memLp f).restrict E).mono_exponent (by norm_num)
  exact (memLp_one_iff_integrable.mp h1).congr (lpIndicator_coeFn E hE f).symm

private lemma integral_norm_lpIndicator_le {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) (hEtop : volume E ≠ ∞)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
    ∫ x, ‖lpIndicator E hE f x‖ ≤ (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖ := by
  have hfin : IsFiniteMeasure (volume.restrict E) := ⟨by simpa [lt_top_iff_ne_top] using hEtop⟩
  have hcongr : ∫ x, ‖lpIndicator E hE f x‖ = ∫ x in E, ‖f x‖ := by
    rw [← integral_indicator hE]
    refine integral_congr_ae ?_
    filter_upwards [lpIndicator_coeFn E hE f] with x hx
    rw [hx]
    by_cases hxE : x ∈ E <;> simp [hxE]
  rw [hcongr]
  have h2 : MemLp (f : _ → ℂ) 2 (volume.restrict E) := (Lp.memLp f).restrict E
  have h1 : MemLp (f : _ → ℂ) 1 (volume.restrict E) := h2.mono_exponent (by norm_num)
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict E)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) h2.aestronglyMeasurable
  have hpow : 1 / ENNReal.toReal 1 - 1 / ENNReal.toReal 2 = (1 : ℝ) / 2 := by norm_num
  rw [hpow] at hholder
  have hLHS : ENNReal.toReal (eLpNorm (f : _ → ℂ) 1 (volume.restrict E)) = ∫ x in E, ‖f x‖ := by
    rw [eLpNorm_one_eq_lintegral_eNorm h1.aestronglyMeasurable,
      integral_norm_eq_lintegral_eNorm h1.aestronglyMeasurable]
  have hRHS : ENNReal.toReal
      (eLpNorm (f : _ → ℂ) 2 (volume.restrict E) *
        volume.restrict E Set.univ ^ ((1 : ℝ) / 2)) =
      ‖lpIndicator E hE f‖ * (volume.real E) ^ ((1 : ℝ) / 2) := by
    rw [ENNReal.toReal_mul, eLpNorm_two_restrict_toReal, ← norm_lpIndicator E hE f]
    simp only [Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, Measure.real]
  rw [← hLHS]
  have hne : eLpNorm (f : _ → ℂ) 2 (volume.restrict E) *
      volume.restrict E Set.univ ^ ((1 : ℝ) / 2) ≠ ∞ := by
    refine ENNReal.mul_ne_top h2.eLpNorm_ne_top ?_
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hEtop
  have hstep := ENNReal.toReal_mono hne hholder
  rw [hRHS] at hstep
  calc
    ENNReal.toReal (eLpNorm (f : _ → ℂ) 1 (volume.restrict E)) ≤
        ‖lpIndicator E hE f‖ * (volume.real E) ^ ((1 : ℝ) / 2) := hstep
    _ ≤ ‖f‖ * (volume.real E) ^ ((1 : ℝ) / 2) := by
      gcongr
      exact norm_lpIndicator_le E hE f
    _ = (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖ := mul_comm _ _

private lemma fourier_lp_ae_eq_fourierIntegral {d : ℕ}
    (h : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume)
    (hint : Integrable (h : EuclideanSpace ℝ (Fin d) → ℂ) volume) :
    ((𝓕 h : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ (EuclideanSpace ℝ (Fin d))) (h : EuclideanSpace ℝ (Fin d) → ℂ) := by
  let fh : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := 𝓕 h
  have hf_loc : LocallyIntegrable (fh : EuclideanSpace ℝ (Fin d) → ℂ) volume :=
    (Lp.memLp fh).locallyIntegrable (by norm_num)
  have hf'_loc : LocallyIntegrable
      (VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ (EuclideanSpace ℝ (Fin d))) (h : EuclideanSpace ℝ (Fin d) → ℂ)) volume :=
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hint).locallyIntegrable
  refine ae_eq_of_integral_contDiff_smul_eq hf_loc hf'_loc fun g hg hsupp ↦ ?_
  let gS : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
    HasCompactSupport.toSchwartzMap (hsupp.comp_left Complex.ofReal_zero)
      ((Complex.ofRealCLM.contDiff.comp hg).of_le le_rfl)
  have h1 : ∫ x, g x • fh x = ∫ x, gS x * fh x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.real_smul]
    rfl
  have h2 : ∫ x, g x • VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ (EuclideanSpace ℝ (Fin d))) (h : _ → ℂ) x =
      ∫ x, VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ (EuclideanSpace ℝ (Fin d))) (h : _ → ℂ) x * gS x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.real_smul, mul_comm]
    rfl
  rw [h1, h2]
  have htd1 : ∫ x, gS x * fh x = (Lp.toTemperedDistribution h) (𝓕 gS) := by
    have ha := Lp.toTemperedDistribution_apply fh gS
    rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply] at ha
    simpa [smul_eq_mul] using ha.symm
  have htd2 : (Lp.toTemperedDistribution h) (𝓕 gS) =
      ∫ x, h x * (𝓕 (gS : _ → ℂ)) x := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm, SchwartzMap.fourier_coe]
  have hcont_inner : Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (innerₗ (EuclideanSpace ℝ (Fin d)) p.1) p.2 := continuous_inner
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    Real.continuous_fourierChar hcont_inner hint (gS.integrable (μ := volume))
  rw [htd1, htd2]
  simpa [Real.fourier_eq, VectorFourier.fourierIntegral, smul_eq_mul] using hflip.symm

/-- **Unconditional Continuous Donoho–Stark Approximate Support Uncertainty Principle**:
if `f ∈ L²(ℝ^d)` is nonzero, `ε`-supported on `E`, and `𝓕 f` is `δ`-supported on `F`, then
`volume E * volume F ≥ ENNReal.ofReal (max (1 - ε - δ) 0 ^ 2)`. -/
theorem donohoStark_approximateSupport_unconditional {d : ℕ} {ε δ : ℝ}
    {f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume}
    {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hf : f ≠ 0) (hε : IsEpsSupportedL2 ε f E) (hδ : IsEpsSupportedL2 δ (𝓕 f) F) :
    ENNReal.ofReal (max (1 - ε - δ) 0 ^ 2) ≤ volume E * volume F := by
  obtain ⟨hε0, hε1, hE, hε_int⟩ := hε
  obtain ⟨hδ0, hδ1, hF, hδ_int⟩ := hδ
  have hfnorm : 0 < ‖f‖ := norm_pos_iff.mpr hf
  by_cases hEtop : volume E = ∞
  · by_cases hF0 : volume F = 0
    · exfalso
      have hFc_eq : ∫ x in Fᶜ, ‖(𝓕 f) x‖ ^ 2 = ∫ x, ‖(𝓕 f) x‖ ^ 2 := by
        have hsp := integral_add_compl hF
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (𝓕 f))).mp (Lp.memLp (𝓕 f)))
        rwa [setIntegral_measure_zero _ hF0, zero_add] at hsp
      rw [hFc_eq, ← lp_norm_eq_integral_sq, Lp.norm_fourier_eq] at hδ_int
      nlinarith
    · rw [hEtop, ENNReal.top_mul hF0]
      exact le_top
  · by_cases hFtop : volume F = ∞
    · by_cases hE0 : volume E = 0
      · exfalso
        have hEc_eq : ∫ x in Eᶜ, ‖f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
          have hsp := integral_add_compl hE
            ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
          rwa [setIntegral_measure_zero _ hE0, zero_add] at hsp
        rw [hEc_eq, ← lp_norm_eq_integral_sq] at hε_int
        nlinarith
      · rw [hFtop, ENNReal.mul_top hE0]
        exact le_top
    · let fE := lpIndicator E hE f
      let Ff : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := 𝓕 f
      let FfE : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume := 𝓕 fE
      have hint_fE : Integrable (fE : EuclideanSpace ℝ (Fin d) → ℂ) volume :=
        integrable_lpIndicator_of_measure_ne_top hE hEtop f
      have hae_bound : ∀ᵐ ξ ∂volume,
          ‖FfE ξ‖ ≤ (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖ := by
        filter_upwards [fourier_lp_ae_eq_fourierIntegral fE hint_fE] with ξ hξ
        rw [hξ]
        exact (Real.norm_fourier_le_integral_norm _ ξ).trans
          (integral_norm_lpIndicator_le hE hEtop f)
      have hF_bound : ‖lpIndicator F hF FfE‖ ≤
          (volume.real F) ^ ((1 : ℝ) / 2) * ((volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) := by
        rw [lpIndicator, Lp.norm_toLp, Lp.norm_def]
        have hae_ind : ∀ᵐ ξ ∂volume,
            ‖F.indicator (FfE : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ≤
              (F.indicator fun _ ↦ (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) ξ := by
          filter_upwards [hae_bound] with ξ hξ
          by_cases hξF : ξ ∈ F
          · simp only [Set.indicator_of_mem hξF, hξ]
          · simp only [Set.indicator_of_notMem hξF, norm_zero, le_rfl]
        have hle1 := eLpNorm_mono_ae_real (p := 2)
          ((Lp.aestronglyMeasurable FfE).indicator hF) hae_ind
        have hconst := eLpNorm_indicator_const (μ := volume)
          (c := (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖)
          hF.nullMeasurableSet (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        have hconst_nonneg : 0 ≤ (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖ := by positivity
        have hRHS_ne_top :
            eLpNorm (F.indicator fun _ ↦ (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) 2 volume ≠ ∞ := by
          rw [hconst]
          exact ENNReal.mul_ne_top ENNReal.coe_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hFtop)
        have hRHS_eq : ENNReal.toReal
            (eLpNorm (F.indicator fun _ ↦ (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) 2 volume) =
            ((volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) * (volume.real F) ^ ((1 : ℝ) / 2) := by
          rw [hconst, ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
            Real.norm_of_nonneg hconst_nonneg, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat,
            Measure.real, Measure.real]
        calc
          ENNReal.toReal (eLpNorm (F.indicator (FfE : EuclideanSpace ℝ (Fin d) → ℂ)) 2 volume) ≤
              ENNReal.toReal
                (eLpNorm (F.indicator fun _ ↦ (volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) 2 volume) :=
            ENNReal.toReal_mono hRHS_ne_top hle1
          _ = ((volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) * (volume.real F) ^ ((1 : ℝ) / 2) := hRHS_eq
          _ = (volume.real F) ^ ((1 : ℝ) / 2) * ((volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) :=
            mul_comm _ _
      have hdiff_fourier : ‖Ff - FfE‖ ≤ ε * ‖f‖ := by
        have hsubF : Ff - FfE = 𝓕 (f - fE) :=
          ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).map_sub f fE).symm
        rw [hsubF, Lp.norm_fourier_eq, norm_sub_lpIndicator]
        simpa only [← lp_norm_eq_integral_sq] using hε_int
      have hF_Ff : ‖f‖ ≤ ‖lpIndicator F hF Ff‖ + δ * ‖f‖ := by
        have htri : ‖Ff‖ ≤ ‖lpIndicator F hF Ff‖ + ‖Ff - lpIndicator F hF Ff‖ := by
          simpa using norm_add_le (lpIndicator F hF Ff) (Ff - lpIndicator F hF Ff)
        rw [Lp.norm_fourier_eq, norm_sub_lpIndicator] at htri
        have hδ' : (∫ x in Fᶜ, ‖Ff x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ δ * ‖f‖ := by
          simpa only [← lp_norm_eq_integral_sq, Lp.norm_fourier_eq] using hδ_int
        linarith
      have hF_diff : ‖lpIndicator F hF Ff‖ ≤ ‖lpIndicator F hF FfE‖ + ε * ‖f‖ := by
        have hsub : lpIndicator F hF Ff - lpIndicator F hF FfE =
            lpIndicator F hF (Ff - FfE) := by
          apply Lp.ext
          filter_upwards [Lp.coeFn_sub (lpIndicator F hF Ff) (lpIndicator F hF FfE),
            lpIndicator_coeFn F hF Ff, lpIndicator_coeFn F hF FfE,
            lpIndicator_coeFn F hF (Ff - FfE), Lp.coeFn_sub Ff FfE] with x h1 h2 h3 h4 h5
          rw [h1]
          change (lpIndicator F hF Ff) x - (lpIndicator F hF FfE) x =
            (lpIndicator F hF (Ff - FfE)) x
          rw [h2, h3, h4]
          by_cases hx : x ∈ F
          · simp only [Set.indicator_of_mem hx]
            exact (h5 : (Ff - FfE) x = Ff x - FfE x).symm
          · simp only [Set.indicator_of_notMem hx, sub_self]
        have htri : ‖lpIndicator F hF Ff‖ ≤
            ‖lpIndicator F hF FfE‖ + ‖lpIndicator F hF (Ff - FfE)‖ := by
          rw [← hsub]
          simpa using norm_add_le (lpIndicator F hF FfE)
            (lpIndicator F hF Ff - lpIndicator F hF FfE)
        exact htri.trans (add_le_add_right
          ((norm_lpIndicator_le F hF (Ff - FfE)).trans hdiff_fourier) _)
      have hkey : (1 - ε - δ) * ‖f‖ ≤
          ((volume.real F) ^ ((1 : ℝ) / 2) * (volume.real E) ^ ((1 : ℝ) / 2)) * ‖f‖ := by
        linarith [show (volume.real F) ^ ((1 : ℝ) / 2) * ((volume.real E) ^ ((1 : ℝ) / 2) * ‖f‖) =
          ((volume.real F) ^ ((1 : ℝ) / 2) * (volume.real E) ^ ((1 : ℝ) / 2)) * ‖f‖ by ring]
      have h1ed : max (1 - ε - δ) 0 ≤
          (volume.real F) ^ ((1 : ℝ) / 2) * (volume.real E) ^ ((1 : ℝ) / 2) :=
        max_le (le_of_mul_le_mul_right hkey hfnorm) (by positivity)
      have hsq : max (1 - ε - δ) 0 ^ 2 ≤ volume.real E * volume.real F := by
        have h1 : max (1 - ε - δ) 0 ^ 2 ≤
            ((volume.real F) ^ ((1 : ℝ) / 2) * (volume.real E) ^ ((1 : ℝ) / 2)) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (by positivity)]
            exact h1ed)
        have h2 : ((volume.real F) ^ ((1 : ℝ) / 2) * (volume.real E) ^ ((1 : ℝ) / 2)) ^ 2 =
            volume.real E * volume.real F := by
          rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul MeasureTheory.measureReal_nonneg,
            ← Real.rpow_natCast, ← Real.rpow_mul MeasureTheory.measureReal_nonneg]
          norm_num [mul_comm]
        linarith
      calc
        ENNReal.ofReal (max (1 - ε - δ) 0 ^ 2) ≤ ENNReal.ofReal (volume.real E * volume.real F) :=
          ENNReal.ofReal_le_ofReal hsq
        _ = volume E * volume F := by
          rw [ENNReal.ofReal_mul MeasureTheory.measureReal_nonneg, Measure.real, Measure.real,
            ENNReal.ofReal_toReal hEtop, ENNReal.ofReal_toReal hFtop]

/-- **Donoho–Stark Approximate Support Uncertainty Principle**:
if `f ∈ L²(ℝ^d)` is nonzero, `ε`-supported on `E`, `𝓕 f` is `δ`-supported on `F`, and `ε + δ ≤ 1`,
then `ENNReal.ofReal ((1 - ε - δ) ^ 2) ≤ volume E * volume F`. -/
theorem donohoStark_approximateSupport {d : ℕ} {ε δ : ℝ}
    {f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume}
    {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hf : f ≠ 0) (hε : IsEpsSupportedL2 ε f E) (hδ : IsEpsSupportedL2 δ (𝓕 f) F)
    (hsum : ε + δ ≤ 1) :
    ENNReal.ofReal ((1 - ε - δ) ^ 2) ≤ volume E * volume F := by
  have hmax : max (1 - ε - δ) 0 = 1 - ε - δ := max_eq_left (by linarith)
  simpa [hmax] using donohoStark_approximateSupport_unconditional hf hε hδ

private noncomputable def euclid1EquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
    rfl

private lemma volume_closedBall_euclid1 (r : ℝ) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) = ENNReal.ofReal (2 * r) := by
  have hmp : MeasurePreserving euclid1EquivReal volume volume := euclid1EquivReal.measurePreserving
  have hpre : euclid1EquivReal ⁻¹' Metric.closedBall (0 : ℝ) r =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r := by
    ext x
    simp
  rw [← hpre, hmp.measure_preimage measurableSet_closedBall.nullMeasurableSet,
    Real.closedBall_eq_Icc, zero_sub, zero_add, Real.volume_Icc]
  ring_nf

/-- Explicit counterexample on `ℝ` (`EuclideanSpace ℝ (Fin 1)`) showing that the continuous
Donoho–Stark approximate support inequality fails when `ε + δ > 1`. -/
theorem donohoStark_approximateSupport_counterexample :
    ∃ (f : Lp (α := EuclideanSpace ℝ (Fin 1)) ℂ 2 volume)
      (E F : Set (EuclideanSpace ℝ (Fin 1))) (ε δ : ℝ),
      f ≠ 0 ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ < 1 ∧ 1 < ε + δ ∧
      IsEpsSupportedL2 ε f E ∧ IsEpsSupportedL2 δ (𝓕 f) F ∧
      volume E * volume F < ENNReal.ofReal ((1 - ε - δ) ^ 2) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let E : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2)
  have hS : MeasurableSet S := measurableSet_closedBall
  have hE : MeasurableSet E := measurableSet_closedBall
  have hvolS : volume S = ENNReal.ofReal 2 := by simpa [S] using volume_closedBall_euclid1 1
  have hvolE : volume E = ENNReal.ofReal 1 := by simpa [E] using volume_closedBall_euclid1 (1 / 2)
  have hSne : volume S ≠ ∞ := by rw [hvolS]; exact ENNReal.ofReal_ne_top
  let f : Lp (α := EuclideanSpace ℝ (Fin 1)) ℂ 2 volume := indicatorConstLp 2 hS hSne (1 : ℂ)
  have hfnorm : ‖f‖ = Real.sqrt 2 := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.ofNat_ne_top]
    simp [Measure.real, hvolS, Real.sqrt_eq_rpow]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfnorm
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hES : E ⊆ S := Metric.closedBall_subset_closedBall (by norm_num)
  have hvolSE : volume (S \ E) = ENNReal.ofReal 1 := by
    rw [measure_sdiff hES hE.nullMeasurableSet (by rw [hvolE]; exact ENNReal.ofReal_ne_top),
      hvolS, hvolE, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  have hEc_int : ∫ x in Eᶜ, ‖f x‖ ^ 2 = 1 := by
    have hcongr : ∫ x in Eᶜ, ‖f x‖ ^ 2 = ∫ x in Eᶜ, (S.indicator fun _ ↦ (1 : ℝ)) x := by
      refine setIntegral_congr_ae hE.compl ?_
      filter_upwards
        [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hSne) (c := (1 : ℂ))] with x hx _
      rw [hx]
      by_cases hxS : x ∈ S <;> simp [hxS]
    rw [hcongr, setIntegral_indicator hS, setIntegral_const, Measure.real,
      show Eᶜ ∩ S = S \ E by rw [Set.inter_comm]; rfl, hvolSE]
    simp
  let ε : ℝ := 1 / Real.sqrt 2
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hε_supp : IsEpsSupportedL2 ε f E := by
    refine ⟨hε0, hε1, hE, ?_⟩
    rw [← lp_norm_eq_integral_sq, hfnorm, hEc_int]
    simp [ε]
  have hint_f : Integrable (f : EuclideanSpace ℝ (Fin 1) → ℂ) volume := by
    have h1 : MemLp (S.indicator fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ)) 1 volume :=
      memLp_indicator_const 1 hS.nullMeasurableSet 1 (Or.inr hSne)
    exact (memLp_one_iff_integrable.mp h1).congr indicatorConstLp_coeFn.symm
  let g : EuclideanSpace ℝ (Fin 1) → ℂ :=
    VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (EuclideanSpace ℝ (Fin 1))) (f : _ → ℂ)
  have hg_cont : Continuous g :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hint_f
  have hg0 : g 0 = 2 := by
    change 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) 0 = 2
    simp only [Real.fourier_eq', inner_zero_right, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_smul]
    have hcongr : ∫ v, (f : EuclideanSpace ℝ (Fin 1) → ℂ) v =
        ∫ v, (S.indicator fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℂ)) v :=
      integral_congr_ae indicatorConstLp_coeFn
    rw [hcongr, integral_indicator hS, setIntegral_const, Measure.real, hvolS]
    norm_num
  have hball : ∃ r₀ > 0, ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r₀, 1 ≤ ‖g ξ‖ := by
    have h0 : 1 < ‖g 0‖ := by rw [hg0]; norm_num
    have hev : ∀ᶠ ξ in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)), 1 < ‖g ξ‖ :=
      hg_cont.continuousAt.norm.eventually (Ioi_mem_nhds h0)
    rw [Metric.nhds_basis_closedBall.eventually_iff] at hev
    obtain ⟨r₀, hr₀, hsub⟩ := hev
    exact ⟨r₀, hr₀, fun ξ hξ ↦ (hsub hξ).le⟩
  obtain ⟨r₀, hr₀, hlower⟩ := hball
  let R : ℝ := min r₀ (1 / 64)
  have hR_pos : 0 < R := lt_min hr₀ (by norm_num)
  let F : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 R
  have hF : MeasurableSet F := measurableSet_closedBall
  have hvolF : volume F = ENNReal.ofReal (2 * R) := volume_closedBall_euclid1 R
  have hvolF_real : volume.real F = 2 * R := by
    rw [Measure.real, hvolF, ENNReal.toReal_ofReal (by positivity)]
  have hFf_int : ∫ x, ‖(𝓕 f) x‖ ^ 2 = 2 := by
    have hsq : ((∫ x, ‖(𝓕 f) x‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [← lp_norm_eq_integral_sq, Lp.norm_fourier_eq, hfnorm]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
    exact hsq
  have hae_fg :
      ((𝓕 f : Lp (α := EuclideanSpace ℝ (Fin 1)) ℂ 2 volume) :
        EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] g :=
    fourier_lp_ae_eq_fourierIntegral f hint_f
  have hae_fg_F :
      ((𝓕 f : Lp (α := EuclideanSpace ℝ (Fin 1)) ℂ 2 volume) :
        EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume.restrict F] g :=
    ae_restrict_of_ae hae_fg
  have hF_int_congr : ∫ ξ in F, ‖(𝓕 f) ξ‖ ^ 2 = ∫ ξ in F, ‖g ξ‖ ^ 2 := by
    refine setIntegral_congr_ae hF ?_
    filter_upwards [hae_fg] with ξ hξ _
    rw [hξ]
  have hint_gF : IntegrableOn (fun ξ ↦ ‖g ξ‖ ^ 2) F volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (𝓕 f))).mp
      (Lp.memLp (𝓕 f))).integrableOn.congr_fun_ae (by
      filter_upwards [hae_fg_F] with ξ hξ; rw [hξ])
  have hF_lower : 2 * R ≤ ∫ ξ in F, ‖(𝓕 f) ξ‖ ^ 2 := by
    rw [hF_int_congr]
    have h1 : ∫ ξ in F, (1 : ℝ) ≤ ∫ ξ in F, ‖g ξ‖ ^ 2 := by
      refine setIntegral_mono_on
        (integrableOn_const (hs := by rw [hvolF]; exact ENNReal.ofReal_ne_top) (hC := by simp))
        hint_gF hF fun ξ hξ ↦ ?_
      have hle : 1 ≤ ‖g ξ‖ := hlower ξ (Metric.closedBall_subset_closedBall (min_le_left _ _) hξ)
      nlinarith
    have hconst1 : ∫ ξ in F, (1 : ℝ) = 2 * R := by
      simp [hvolF_real]
    linarith
  have hg_upper : ∀ ξ, ‖g ξ‖ ≤ 2 := by
    intro ξ
    change ‖𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ‖ ≤ 2
    refine (Real.norm_fourier_le_integral_norm _ ξ).trans ?_
    have hcongr : ∫ v, ‖(f : EuclideanSpace ℝ (Fin 1) → ℂ) v‖ =
        ∫ v, (S.indicator fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) v := by
      refine integral_congr_ae ?_
      filter_upwards
        [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hSne) (c := (1 : ℂ))] with v hv
      rw [hv]
      by_cases hvs : v ∈ S <;> simp [hvs]
    rw [hcongr, integral_indicator hS, setIntegral_const, Measure.real, hvolS]
    norm_num
  have hF_upper : ∫ ξ in F, ‖(𝓕 f) ξ‖ ^ 2 ≤ 8 * R := by
    rw [hF_int_congr]
    have h1 : ∫ ξ in F, ‖g ξ‖ ^ 2 ≤ ∫ ξ in F, (4 : ℝ) := by
      refine setIntegral_mono_on hint_gF
        (integrableOn_const (hs := by rw [hvolF]; exact ENNReal.ofReal_ne_top) (hC := by simp))
        hF fun ξ _ ↦ ?_
      have := hg_upper ξ
      have := norm_nonneg (g ξ)
      nlinarith
    have h2 : ∫ ξ in F, (4 : ℝ) = 8 * R := by
      simp [hvolF_real]
      ring
    linarith
  have hFc_split : (∫ ξ in F, ‖(𝓕 f) ξ‖ ^ 2) + (∫ ξ in Fᶜ, ‖(𝓕 f) ξ‖ ^ 2) = 2 := by
    have hsp := integral_add_compl (μ := volume) hF
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (𝓕 f))).mp (Lp.memLp (𝓕 f)))
    rw [hFf_int] at hsp
    exact hsp
  have hFc_nonneg : 0 ≤ ∫ ξ in Fᶜ, ‖(𝓕 f) ξ‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hFc_lt : ∫ ξ in Fᶜ, ‖(𝓕 f) ξ‖ ^ 2 < 2 := by
    have hR2 : 0 < 2 * R := by linarith
    have hF_pos : 0 < ∫ ξ in F, ‖(𝓕 f) ξ‖ ^ 2 := lt_of_lt_of_le hR2 hF_lower
    linarith [hFc_split, hF_pos]
  have hFc_gt : 15 / 8 ≤ ∫ ξ in Fᶜ, ‖(𝓕 f) ξ‖ ^ 2 := by
    have hR8 : 8 * R ≤ 1 / 8 := by
      have : R ≤ 1 / 64 := min_le_right _ _
      linarith
    have hF_le : ∫ ξ in F, ‖(𝓕 f) ξ‖ ^ 2 ≤ 1 / 8 := hF_upper.trans hR8
    linarith [hFc_split, hF_le]
  let δ : ℝ := ((∫ ξ in Fᶜ, ‖(𝓕 f) ξ‖ ^ 2) ^ ((1 : ℝ) / 2)) / Real.sqrt 2
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow hFc_nonneg hFc_lt (by norm_num)
  have hδ_supp : IsEpsSupportedL2 δ (𝓕 f) F := by
    refine ⟨hδ0, hδ1, hF, ?_⟩
    rw [← lp_norm_eq_integral_sq, Lp.norm_fourier_eq, hfnorm]
    dsimp [δ]
    rw [div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
  have hε_gt : (1 : ℝ) / 2 < ε := by
    dsimp [ε]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hδ_gt : (3 : ℝ) / 4 < δ := by
    dsimp [δ]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have h1 : (3 : ℝ) / 4 * Real.sqrt 2 < Real.sqrt (15 / 8) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt (15 / 8) ≤ (∫ ξ in Fᶜ, ‖(𝓕 f) ξ‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (by norm_num) hFc_gt (by norm_num)
    linarith
  have hsum_gt : 1 < ε + δ := by linarith
  refine ⟨f, E, F, ε, δ, hf_ne, hε0, hε1, hδ0, hδ1, hsum_gt, hε_supp, hδ_supp, ?_⟩
  rw [hvolE, hvolF, ← ENNReal.ofReal_mul (by norm_num)]
  refine (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_ne_zero (by linarith))).mpr ?_
  have hR_le : R ≤ 1 / 64 := min_le_right _ _
  have hsq_gt : (1 : ℝ) / 16 < (1 - ε - δ) ^ 2 := by nlinarith
  linarith

end ContinuousL2

section FiniteDim

/-- A vector `a : Fin d → ℂ` is `ε`-supported on a subset `M : Finset (Fin d)` (`0 ≤ ε < 1`)
if `(∑ j ∈ Finset.univ \ M, ‖a j‖ ^ 2) ^ (1 / 2) ≤ ε * (∑ j, ‖a j‖ ^ 2) ^ (1 / 2)`. -/
def IsEpsSupportedFin {d : ℕ} (ε : ℝ) (a : Fin d → ℂ) (M : Finset (Fin d)) : Prop :=
  0 ≤ ε ∧ ε < 1 ∧
    (∑ j ∈ Finset.univ \ M, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      ε * (∑ j : Fin d, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2)

/-- Squared characterization of `IsEpsSupportedFin`. -/
theorem isEpsSupportedFin_iff_sq {d : ℕ} {ε : ℝ} {a : Fin d → ℂ} {M : Finset (Fin d)} :
    IsEpsSupportedFin ε a M ↔
      0 ≤ ε ∧ ε < 1 ∧
        ∑ j ∈ Finset.univ \ M, ‖a j‖ ^ 2 ≤ ε ^ 2 * ∑ j : Fin d, ‖a j‖ ^ 2 := by
  have hlhs_nonneg : 0 ≤ ∑ j ∈ Finset.univ \ M, ‖a j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrhs_nonneg : 0 ≤ ∑ j : Fin d, ‖a j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlhs_sq : ((∑ j ∈ Finset.univ \ M, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
      ∑ j ∈ Finset.univ \ M, ‖a j‖ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlhs_nonneg]; norm_num
  have hrhs_sq : (ε * (∑ j : Fin d, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
      ε ^ 2 * ∑ j : Fin d, ‖a j‖ ^ 2 := by
    rw [mul_pow]; congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nonneg]; norm_num
  refine ⟨fun ⟨h0, h1, hle⟩ ↦ ⟨h0, h1, ?_⟩, fun ⟨h0, h1, hle⟩ ↦ ⟨h0, h1, ?_⟩⟩
  · have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hlhs_nonneg _) hle 2
    rwa [hlhs_sq, hrhs_sq] at hsq
  · have hsq : ((∑ j ∈ Finset.univ \ M, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 ≤
        (ε * (∑ j : Fin d, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 := by
      rw [hlhs_sq, hrhs_sq]; exact hle
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0)
      (mul_nonneg h0 (Real.rpow_nonneg hrhs_nonneg _)) hsq

/-- The unitary discrete Fourier transform on `Fin d → ℂ`, normalized by `(Real.sqrt d : ℂ)⁻¹`. -/
@[expose] noncomputable def unitaryDft (d : ℕ) [NeZero d] :
    (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun a k := ((Real.sqrt d : ℂ)⁻¹) *
    ZMod.dft (a ∘ (ZMod.finEquiv d).symm) (ZMod.finEquiv d k)
  map_add' a b := by
    ext k
    have hcomp : (a + b) ∘ (ZMod.finEquiv d).symm =
        (a ∘ (ZMod.finEquiv d).symm) + (b ∘ (ZMod.finEquiv d).symm) := rfl
    simp only [hcomp, map_add, Pi.add_apply, mul_add]
  map_smul' c a := by
    ext k
    have hcomp : (c • a) ∘ (ZMod.finEquiv d).symm =
        c • (a ∘ (ZMod.finEquiv d).symm) := rfl
    simp only [hcomp, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm]

/-- Pointwise evaluation formula for `unitaryDft`. -/
@[simp]
theorem unitaryDft_apply {d : ℕ} [NeZero d] (a : Fin d → ℂ) (k : Fin d) :
    unitaryDft d a k =
      ((Real.sqrt d : ℂ)⁻¹) * ZMod.dft (a ∘ (ZMod.finEquiv d).symm) (ZMod.finEquiv d k) :=
  rfl

private lemma norm_stdAddChar_one {d : ℕ} [NeZero d] (x : ZMod d) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  simp [ZMod.stdAddChar_apply]

private lemma star_stdAddChar {d : ℕ} [NeZero d] (x : ZMod d) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h1 : ZMod.stdAddChar x * star (ZMod.stdAddChar x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_stdAddChar_one]
    norm_num
  have h2 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← ZMod.stdAddChar.map_add_eq_mul, add_neg_cancel, ZMod.stdAddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma sum_stdAddChar_eq_ite {d : ℕ} [NeZero d] (m : ZMod d) :
    ∑ k : ZMod d, ZMod.stdAddChar (-(m * k)) = if m = 0 then (d : ℂ) else 0 := by
  have h1 : (fun _ : ZMod d ↦ (1 : ℂ)) = ZMod.dft (Pi.single (0 : ZMod d) (1 : ℂ)) := by
    ext k; simp [ZMod.dft_apply, Pi.single_apply]
  have hsum : ∑ k : ZMod d, ZMod.stdAddChar (-(m * k)) =
      ZMod.dft (fun _ : ZMod d ↦ (1 : ℂ)) m := by
    simp [ZMod.dft_apply, mul_comm]
  rw [hsum, h1, ZMod.dft_dft]
  by_cases hm : m = 0
  · subst hm; simp
  · simp [hm]

private lemma sum_norm_sq_zmod_dft {d : ℕ} [NeZero d] (Φ : ZMod d → ℂ) :
    ∑ k : ZMod d, ‖ZMod.dft Φ k‖ ^ 2 = (d : ℝ) * ∑ j : ZMod d, ‖Φ j‖ ^ 2 := by
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
  have hC : ((∑ k : ZMod d, ‖ZMod.dft Φ k‖ ^ 2 : ℝ) : ℂ) =
      (((d : ℝ) * ∑ j : ZMod d, ‖Φ j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    simp_rw [hnorm_sq, ZMod.dft_apply, smul_eq_mul, map_sum, map_mul,
      starRingEnd_apply, star_stdAddChar, neg_neg, ← starRingEnd_apply]
    calc
      ∑ k : ZMod d, (∑ j : ZMod d, ZMod.stdAddChar (-(j * k)) * Φ j) *
          (∑ j' : ZMod d, ZMod.stdAddChar (j' * k) * starRingEnd ℂ (Φ j')) =
          ∑ k : ZMod d, ∑ j : ZMod d, ∑ j' : ZMod d,
            Φ j * starRingEnd ℂ (Φ j') * ZMod.stdAddChar (-((j - j') * k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have heq : ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j' * k) =
            ZMod.stdAddChar (-((j - j') * k)) := by
          rw [← ZMod.stdAddChar.map_add_eq_mul]; congr 1; ring
        calc
          ZMod.stdAddChar (-(j * k)) * Φ j *
              (ZMod.stdAddChar (j' * k) * starRingEnd ℂ (Φ j')) =
              Φ j * starRingEnd ℂ (Φ j') *
                (ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (j' * k)) := by ring
          _ = Φ j * starRingEnd ℂ (Φ j') *
              ZMod.stdAddChar (-((j - j') * k)) := by rw [heq]
      _ = ∑ j : ZMod d, ∑ j' : ZMod d,
            Φ j * starRingEnd ℂ (Φ j') *
              ∑ k : ZMod d, ZMod.stdAddChar (-((j - j') * k)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [← Finset.mul_sum]
      _ = (d : ℂ) * ∑ j : ZMod d, Φ j * starRingEnd ℂ (Φ j) := by
        simp_rw [sum_stdAddChar_eq_ite, sub_eq_zero, mul_ite, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ]
        simp only [ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact_mod_cast hC

private lemma norm_inv_sqrt_mul_sq {d : ℕ} [NeZero d] (z : ℂ) :
    ‖((Real.sqrt d : ℂ)⁻¹) * z‖ ^ 2 = (d : ℝ)⁻¹ * ‖z‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  rw [norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]

/-- Plancherel identity for `unitaryDft`. -/
theorem sum_norm_sq_unitaryDft {d : ℕ} [NeZero d] (a : Fin d → ℂ) :
    ∑ k : Fin d, ‖unitaryDft d a k‖ ^ 2 = ∑ j : Fin d, ‖a j‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  simp_rw [unitaryDft_apply, norm_inv_sqrt_mul_sq, ← Finset.mul_sum]
  have hperm1 : ∑ k : Fin d,
      ‖ZMod.dft (a ∘ (ZMod.finEquiv d).symm) (ZMod.finEquiv d k)‖ ^ 2 =
      ∑ k : ZMod d, ‖ZMod.dft (a ∘ (ZMod.finEquiv d).symm) k‖ ^ 2 :=
    Fintype.sum_equiv (ZMod.finEquiv d).toEquiv _ _ fun _ ↦ rfl
  have hperm2 : ∑ j : ZMod d, ‖(a ∘ (ZMod.finEquiv d).symm) j‖ ^ 2 = ∑ j : Fin d, ‖a j‖ ^ 2 :=
    Fintype.sum_equiv (ZMod.finEquiv d).toEquiv.symm _ (fun j ↦ ‖a j‖ ^ 2) fun _ ↦ rfl
  rw [hperm1, sum_norm_sq_zmod_dft, hperm2, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]

/-- Entrywise supremum bound for `unitaryDft`. -/
theorem norm_unitaryDft_le {d : ℕ} [NeZero d] (a : Fin d → ℂ) (k : Fin d) :
    ‖unitaryDft d a k‖ ≤ (Real.sqrt d)⁻¹ * ∑ j : Fin d, ‖a j‖ := by
  rw [unitaryDft_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  rw [ZMod.dft_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j : ZMod d,
      ‖ZMod.stdAddChar (-(j * ZMod.finEquiv d k)) •
        (a ∘ (ZMod.finEquiv d).symm) j‖ =
        ‖(a ∘ (ZMod.finEquiv d).symm) j‖ := by
    intro j
    rw [smul_eq_mul, norm_mul, norm_stdAddChar_one, one_mul]
  simp_rw [hterm]
  exact (Fintype.sum_equiv (ZMod.finEquiv d).toEquiv.symm _ (fun j ↦ ‖a j‖) fun _ ↦ rfl).le

private lemma l2_triangle_fin {d : ℕ} (x y : Fin d → ℂ) :
    (∑ j : Fin d, ‖x j + y j‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      (∑ j : Fin d, ‖x j‖ ^ 2) ^ ((1 : ℝ) / 2) +
        (∑ j : Fin d, ‖y j‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin d))
    (WithLp.toLp 2 y : EuclideanSpace ℂ (Fin d))
  simpa [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow] using h

private lemma sum_norm_le_sqrt_card_mul_l2 {d : ℕ} (a : Fin d → ℂ) (M : Finset (Fin d)) :
    ∑ j ∈ M, ‖a j‖ ≤ Real.sqrt M.card * (∑ j ∈ M, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2) := by
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ if j ∈ M then ‖a j‖ else 0
  let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ if j ∈ M then (1 : ℝ) else 0
  have hcs := real_inner_le_norm u v
  have hinner : ⟪u, v⟫ = ∑ j ∈ M, ‖a j‖ := by
    simp [u, v, PiLp.inner_apply, Finset.sum_ite_mem]
  have hu : ‖u‖ = (∑ j ∈ M, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_rpow]
    congr 1
    simp [u, sq_abs, Finset.sum_ite_mem]
  have hv : ‖v‖ = Real.sqrt M.card := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [v, Finset.sum_ite_mem]
  rw [hinner, hu, hv, mul_comm] at hcs
  exact hcs

private lemma sum_norm_sq_ite_mem {d : ℕ} (f : Fin d → ℂ) (S : Finset (Fin d)) :
    ∑ k : Fin d, ‖if k ∈ S then f k else 0‖ ^ 2 = ∑ k ∈ S, ‖f k‖ ^ 2 := by
  have hterm : ∀ k : Fin d, ‖if k ∈ S then f k else 0‖ ^ 2 = if k ∈ S then ‖f k‖ ^ 2 else 0 := by
    intro k; by_cases hk : k ∈ S <;> simp [hk]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- **Unconditional Finite Donoho–Stark Approximate Support Uncertainty Principle**:
if `a ∈ ℂ^d` is nonzero (`d ≥ 1`), `ε`-supported on `M`, and `unitaryDft d a` is `δ`-supported on
`N`, then `(d : ℝ) * max (1 - ε - δ) 0 ^ 2 ≤ (M.card : ℝ) * (N.card : ℝ)`. -/
theorem finite_donohoStark_approximateSupport_unconditional {d : ℕ} [NeZero d] {ε δ : ℝ}
    {a : Fin d → ℂ} {M N : Finset (Fin d)}
    (ha : a ≠ 0) (hε : IsEpsSupportedFin ε a M) (hδ : IsEpsSupportedFin δ (unitaryDft d a) N) :
    (d : ℝ) * max (1 - ε - δ) 0 ^ 2 ≤ (M.card : ℝ) * (N.card : ℝ) := by
  obtain ⟨hε0, _, hε_sum⟩ := hε
  obtain ⟨hδ0, _, hδ_sum⟩ := hδ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  set normA : ℝ := (∑ j : Fin d, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2)
  have hnormA_pos : 0 < normA := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
    have hsum_pos : 0 < ∑ j : Fin d, ‖a j‖ ^ 2 :=
      Finset.sum_pos' (f := fun j : Fin d ↦ ‖a j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩
    exact Real.rpow_pos_of_pos hsum_pos _
  have hnormF : (∑ k : Fin d, ‖unitaryDft d a k‖ ^ 2) ^ ((1 : ℝ) / 2) = normA := by
    rw [sum_norm_sq_unitaryDft]
  let aM : Fin d → ℂ := fun j ↦ if j ∈ M then a j else 0
  have haM_diff : (∑ j : Fin d, ‖a j - aM j‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ ε * normA := by
    have hsum : ∑ j : Fin d, ‖a j - aM j‖ ^ 2 = ∑ j ∈ Finset.univ \ M, ‖a j‖ ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ M),
        Finset.sum_eq_zero (s := M) fun j hj ↦ by simp [aM, hj], add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [aM, (Finset.mem_sdiff.mp hj).2]
    rwa [hsum]
  have hF_diff : (∑ k : Fin d, ‖unitaryDft d a k - unitaryDft d aM k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      ε * normA := by
    have hlin : ∀ k, unitaryDft d a k - unitaryDft d aM k = unitaryDft d (a - aM) k := fun k ↦ by
      rw [map_sub, Pi.sub_apply]
    simp_rw [hlin, sum_norm_sq_unitaryDft]
    exact haM_diff
  have haM_norm : (∑ j ∈ M, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ normA :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M) fun _ _ _ ↦ sq_nonneg _)
      (by norm_num)
  have hFaM_entry : ∀ k : Fin d,
      ‖unitaryDft d aM k‖ ≤ (Real.sqrt d)⁻¹ * Real.sqrt M.card * normA := by
    intro k
    have hsum : ∑ j : Fin d, ‖aM j‖ = ∑ j ∈ M, ‖a j‖ := by
      rw [← Finset.sum_sdiff (Finset.subset_univ M), Finset.sum_eq_zero, zero_add]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [aM, hj]
      · intro j hj; simp [aM, (Finset.mem_sdiff.mp hj).2]
    calc
      ‖unitaryDft d aM k‖ ≤ (Real.sqrt d)⁻¹ * ∑ j : Fin d, ‖aM j‖ := norm_unitaryDft_le aM k
      _ = (Real.sqrt d)⁻¹ * ∑ j ∈ M, ‖a j‖ := by rw [hsum]
      _ ≤ (Real.sqrt d)⁻¹ * (Real.sqrt M.card * (∑ j ∈ M, ‖a j‖ ^ 2) ^ ((1 : ℝ) / 2)) := by
        gcongr; exact sum_norm_le_sqrt_card_mul_l2 a M
      _ ≤ (Real.sqrt d)⁻¹ * (Real.sqrt M.card * normA) := by gcongr
      _ = (Real.sqrt d)⁻¹ * Real.sqrt M.card * normA := by ring
  have hFaM_N : (∑ k ∈ N, ‖unitaryDft d aM k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt N.card * ((Real.sqrt d)⁻¹ * Real.sqrt M.card * normA) := by
    have hsum : ∑ k ∈ N, ‖unitaryDft d aM k‖ ^ 2 ≤
        (N.card : ℝ) * ((Real.sqrt d)⁻¹ * Real.sqrt M.card * normA) ^ 2 := by
      calc
        ∑ k ∈ N, ‖unitaryDft d aM k‖ ^ 2 ≤
            ∑ _k ∈ N, ((Real.sqrt d)⁻¹ * Real.sqrt M.card * normA) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ by
            have := hFaM_entry k; have := norm_nonneg (unitaryDft d aM k); nlinarith
        _ = (N.card : ℝ) * ((Real.sqrt d)⁻¹ * Real.sqrt M.card * normA) ^ 2 := by simp
    calc
      (∑ k ∈ N, ‖unitaryDft d aM k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          ((N.card : ℝ) * ((Real.sqrt d)⁻¹ * Real.sqrt M.card * normA) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum (by norm_num)
      _ = Real.sqrt N.card * ((Real.sqrt d)⁻¹ * Real.sqrt M.card * normA) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _), ← Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
  have hFa_N_upper : (∑ k ∈ N, ‖unitaryDft d a k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      (∑ k ∈ N, ‖unitaryDft d aM k‖ ^ 2) ^ ((1 : ℝ) / 2) + ε * normA := by
    let u : Fin d → ℂ := fun k ↦ if k ∈ N then unitaryDft d aM k else 0
    let v : Fin d → ℂ := fun k ↦ if k ∈ N then unitaryDft d a k - unitaryDft d aM k else 0
    have huv : ∀ k, u k + v k = if k ∈ N then unitaryDft d a k else 0 := fun k ↦ by
      by_cases hk : k ∈ N <;> simp [u, v, hk]
    have htri := l2_triangle_fin u v
    have hLHS : (∑ k : Fin d, ‖u k + v k‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (∑ k ∈ N, ‖unitaryDft d a k‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      simp_rw [huv, sum_norm_sq_ite_mem]
    have hu : (∑ k : Fin d, ‖u k‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (∑ k ∈ N, ‖unitaryDft d aM k‖ ^ 2) ^ ((1 : ℝ) / 2) := by simp only [u, sum_norm_sq_ite_mem]
    have hv : (∑ k : Fin d, ‖v k‖ ^ 2) ^ ((1 : ℝ) / 2) ≤ ε * normA :=
      le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_le_sum fun k _ ↦ by by_cases hk : k ∈ N <;> simp [v, hk]) (by norm_num))
        hF_diff
    rw [hLHS, hu] at htri
    linarith
  have hFa_N_lower : normA ≤ (∑ k ∈ N, ‖unitaryDft d a k‖ ^ 2) ^ ((1 : ℝ) / 2) + δ * normA := by
    let u : Fin d → ℂ := fun k ↦ if k ∈ N then unitaryDft d a k else 0
    let v : Fin d → ℂ := fun k ↦ if k ∈ Finset.univ \ N then unitaryDft d a k else 0
    have huv : ∀ k, u k + v k = unitaryDft d a k := fun k ↦ by
      by_cases hk : k ∈ N <;> simp [u, v, hk]
    have htri := l2_triangle_fin u v
    have hLHS : (∑ k : Fin d, ‖u k + v k‖ ^ 2) ^ ((1 : ℝ) / 2) = normA := by
      simp_rw [huv]; exact hnormF
    have hu : (∑ k : Fin d, ‖u k‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (∑ k ∈ N, ‖unitaryDft d a k‖ ^ 2) ^ ((1 : ℝ) / 2) := by simp only [u, sum_norm_sq_ite_mem]
    have hv : (∑ k : Fin d, ‖v k‖ ^ 2) ^ ((1 : ℝ) / 2) =
        (∑ k ∈ Finset.univ \ N, ‖unitaryDft d a k‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      simp only [v, sum_norm_sq_ite_mem]
    rw [hLHS, hu, hv] at htri
    rw [hnormF] at hδ_sum
    linarith
  have hkey : (1 - ε - δ) * normA ≤
      (Real.sqrt N.card * (Real.sqrt d)⁻¹ * Real.sqrt M.card) * normA := by
    linarith [show Real.sqrt N.card * ((Real.sqrt d)⁻¹ * Real.sqrt M.card * normA) =
      (Real.sqrt N.card * (Real.sqrt d)⁻¹ * Real.sqrt M.card) * normA by ring]
  have hmax_le : max (1 - ε - δ) 0 ≤ Real.sqrt N.card * (Real.sqrt d)⁻¹ * Real.sqrt M.card :=
    max_le (le_of_mul_le_mul_right hkey hnormA_pos) (by positivity)
  have hsq : max (1 - ε - δ) 0 ^ 2 ≤
      (Real.sqrt N.card * (Real.sqrt d)⁻¹ * Real.sqrt M.card) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (by positivity)]
      exact hmax_le)
  have hprod : (Real.sqrt N.card * (Real.sqrt d)⁻¹ * Real.sqrt M.card) ^ 2 =
      (d : ℝ)⁻¹ * ((M.card : ℝ) * (N.card : ℝ)) := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt hd_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [hprod] at hsq
  calc
    (d : ℝ) * max (1 - ε - δ) 0 ^ 2 ≤ (d : ℝ) * ((d : ℝ)⁻¹ * ((M.card : ℝ) * (N.card : ℝ))) := by
      gcongr
    _ = (M.card : ℝ) * (N.card : ℝ) := by
      rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]

/-- **Finite Donoho–Stark Approximate Support Uncertainty Principle**:
if `a ∈ ℂ^d` is nonzero (`d ≥ 1`), `ε`-supported on `M`, `unitaryDft d a` is `δ`-supported on
`N`, and `ε + δ ≤ 1`, then `(d : ℝ) * (1 - ε - δ) ^ 2 ≤ (M.card : ℝ) * (N.card : ℝ)`. -/
theorem finite_donohoStark_approximateSupport {d : ℕ} [NeZero d] {ε δ : ℝ}
    {a : Fin d → ℂ} {M N : Finset (Fin d)}
    (ha : a ≠ 0) (hε : IsEpsSupportedFin ε a M) (hδ : IsEpsSupportedFin δ (unitaryDft d a) N)
    (hsum : ε + δ ≤ 1) :
    (d : ℝ) * (1 - ε - δ) ^ 2 ≤ (M.card : ℝ) * (N.card : ℝ) := by
  have hmax : max (1 - ε - δ) 0 = 1 - ε - δ := max_eq_left (by linarith)
  simpa [hmax] using finite_donohoStark_approximateSupport_unconditional ha hε hδ

/-- Explicit counterexample in `ℂ^3` showing that the finite Donoho–Stark approximate support
inequality fails when `ε + δ > 1`. -/
theorem finite_donohoStark_counterexample :
    ∃ (a : Fin 3 → ℂ) (M N : Finset (Fin 3)) (ε δ : ℝ),
      a ≠ 0 ∧ 0 ≤ ε ∧ ε < 1 ∧ 0 ≤ δ ∧ δ < 1 ∧ 1 < ε + δ ∧
      IsEpsSupportedFin ε a M ∧ IsEpsSupportedFin δ (unitaryDft 3 a) N ∧
      (M.card : ℝ) * (N.card : ℝ) < (3 : ℝ) * (1 - ε - δ) ^ 2 := by
  let a : Fin 3 → ℂ := ![1, 0, 0]
  let M : Finset (Fin 3) := {0}
  let N : Finset (Fin 3) := {0}
  let ε : ℝ := 17 / 20
  let δ : ℝ := 17 / 20
  have ha : a ≠ 0 := fun h0 ↦ by simpa [a] using congr_fun h0 0
  have hε_supp : IsEpsSupportedFin ε a M := by
    rw [isEpsSupportedFin_iff_sq]
    refine ⟨by norm_num [ε], by norm_num [ε], ?_⟩
    simp [a, M, ε, Fin.sum_univ_three]
    norm_num
  have hδ_supp : IsEpsSupportedFin δ (unitaryDft 3 a) N := by
    rw [isEpsSupportedFin_iff_sq]
    refine ⟨by norm_num [δ], by norm_num [δ], ?_⟩
    have hplanch := sum_norm_sq_unitaryDft (d := 3) a
    have hsum_a : ∑ j : Fin 3, ‖a j‖ ^ 2 = 1 := by simp [a, Fin.sum_univ_three]
    rw [hplanch, hsum_a]
    have h0_val : ‖unitaryDft 3 a 0‖ ^ 2 = 1 / 3 := by
      have h0 : ZMod.dft (a ∘ (ZMod.finEquiv 3).symm) (ZMod.finEquiv 3 0) = 1 := by
        have hsymm : ZMod.finEquiv 3 0 = (0 : ZMod 3) := rfl
        rw [hsymm, ZMod.dft_apply_zero,
          Fintype.sum_equiv (ZMod.finEquiv 3).toEquiv.symm (a ∘ (ZMod.finEquiv 3).symm) a
            fun _ ↦ rfl]
        simp [a, Fin.sum_univ_three]
      rw [unitaryDft_apply, h0, mul_one, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsplit : ∑ k ∈ Finset.univ \ N, ‖unitaryDft 3 a k‖ ^ 2 = 2 / 3 := by
      have hs := Finset.sum_sdiff (Finset.subset_univ N) (f := fun k ↦ ‖unitaryDft 3 a k‖ ^ 2)
      rw [hplanch, hsum_a] at hs
      have hN_sum : ∑ k ∈ N, ‖unitaryDft 3 a k‖ ^ 2 = 1 / 3 := by simpa [N] using h0_val
      linarith
    rw [hsplit]
    norm_num [δ]
  refine ⟨a, M, N, ε, δ, ha, by norm_num [ε], by norm_num [ε], by norm_num [δ], by norm_num [δ],
    by norm_num [ε, δ], hε_supp, hδ_supp, ?_⟩
  simp [M, N, ε, δ]
  norm_num

end FiniteDim

end Papers.arxiv_2307_01215
end
