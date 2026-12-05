module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir Khan, Martin Saveski, Johan Ugander,
   "Off-policy evaluation beyond overlap: partial identification through smoothness",
   arXiv:2305.11812 (v1), https://arxiv.org/abs/2305.11812. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11812.RatesLowerCube
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProductMeasure

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Gaussian OPE KL Chain Rule and Corner Bump Construction

Gaussian conditional outcome potential laws, the observed-data $(X, A, A Y)$ Kullback–Leibler
chain rule and $n$-fold tensorization, and the $L$-Lipschitz corner bump construction with its
KL upper bound and sharp `psi2Inf` separation for Khan, Saveski, and Ugander (2023),
"Off-policy evaluation beyond overlap: partial identification through smoothness"
(`arXiv:2305.11812v1`).

## Main declarations

- `Papers.«arxiv-2305.11812».gaussianShiftKernel`,
  `Papers.«arxiv-2305.11812».gaussianShiftLaw`, `Papers.«arxiv-2305.11812».obsProdLaw`:
  Gaussian conditional outcome potential distributions and $n$-fold i.i.d. observed-data laws.
- `Papers.«arxiv-2305.11812».klDiv_obsLaw_gaussianShiftLaw`,
  `Papers.«arxiv-2305.11812».klDiv_obsLaw_gaussianShiftLaw_unit`,
  `Papers.«arxiv-2305.11812».klDiv_obsProdLaw_eq_mul`:
  disintegration of `obsLaw` via `Measure.compProd` and exact KL chain rule.
- `Papers.«arxiv-2305.11812».bumpFn`, `Papers.«arxiv-2305.11812».klDiv_obsLaw_bumpFn_le`,
  `Papers.«arxiv-2305.11812».psi2Inf_bumpFn_sub_zero_ge`,
  `Papers.«arxiv-2305.11812».repairedEps`,
  `Papers.«arxiv-2305.11812».klDiv_obsProdLaw_repairedEps_le`:
  corner bump construction, KL upper bound, `psi2Inf` separation, and optimal rate scale.

## Source correspondence

- `contents/rates.tex`: Section 4.2 (`\label{thm:lower_bound}`).
- `contents/proofs.tex`: Appendix A.5 (`\label{eq:separation}`, `\label{eq:kl}`,
  `\label{eq:kl_bound}`).
-/

namespace Papers.arxiv_2305_11812

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

public section

/-! ### Gaussian-outcome potential law and canonical KL chain rule -/

section GaussianKLChainRule

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Markov kernel `x ↦ gaussianReal (μ x) v` on `ℝ`. -/
noncomputable def gaussianShiftKernel (μ : 𝒳 → ℝ) (hμ : Measurable μ) (v : ℝ≥0) :
    Kernel 𝒳 ℝ :=
  Kernel.mk (fun x ↦ gaussianReal (μ x) v)
    (measurable_gaussianReal.comp (hμ.prodMk measurable_const))

/-- Evaluation of `gaussianShiftKernel`. -/
@[simp]
theorem gaussianShiftKernel_apply (μ : 𝒳 → ℝ) (hμ : Measurable μ) (v : ℝ≥0) (x : 𝒳) :
    gaussianShiftKernel μ hμ v x = gaussianReal (μ x) v := by rfl

/-- `gaussianShiftKernel` is a Markov kernel. -/
instance instIsMarkovKernelGaussianShiftKernel (μ : 𝒳 → ℝ) (hμ : Measurable μ) (v : ℝ≥0) :
    IsMarkovKernel (gaussianShiftKernel μ hμ v) :=
  ⟨fun x ↦ by rw [gaussianShiftKernel_apply]; infer_instance⟩

/-- Potential-outcome law on `𝒳 × ℝ` with covariate marginal `μ_X` and conditional outcome
$Y \mid X = x \sim \mathcal{N}(\mu(x), v)$. -/
noncomputable def gaussianShiftLaw (μ_X : Measure 𝒳) (μ : 𝒳 → ℝ) (hμ : Measurable μ) (v : ℝ≥0) :
    Measure (𝒳 × ℝ) :=
  μ_X ⊗ₘ gaussianShiftKernel μ hμ v

/-- Definitional unfolding of `gaussianShiftLaw`. -/
theorem gaussianShiftLaw_def (μ_X : Measure 𝒳) (μ : 𝒳 → ℝ) (hμ : Measurable μ) (v : ℝ≥0) :
    gaussianShiftLaw μ_X μ hμ v = μ_X ⊗ₘ gaussianShiftKernel μ hμ v := by rfl

/-- `gaussianShiftLaw` preserves probability measures. -/
instance instIsProbabilityMeasureGaussianShiftLaw (μ_X : Measure 𝒳) [IsProbabilityMeasure μ_X]
    (μ : 𝒳 → ℝ) (hμ : Measurable μ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianShiftLaw μ_X μ hμ v) := by
  rw [gaussianShiftLaw_def]; infer_instance

/-- The covariate marginal of `gaussianShiftLaw μ_X μ hμ v` is `μ_X`. -/
theorem gaussianShiftLaw_map_fst (μ_X : Measure 𝒳) [SFinite μ_X] (μ : 𝒳 → ℝ) (hμ : Measurable μ)
    (v : ℝ≥0) : (gaussianShiftLaw μ_X μ hμ v).map Prod.fst = μ_X := by
  rw [gaussianShiftLaw_def, ← Measure.fst, Measure.fst_compProd]

private lemma integrable_snd_gaussianShiftLaw {μ_X : Measure 𝒳} [IsProbabilityMeasure μ_X]
    {μ : 𝒳 → ℝ} (hμ : Measurable μ) (v : ℝ≥0) (hint : Integrable μ μ_X) :
    Integrable Prod.snd (gaussianShiftLaw μ_X μ hμ v) := by
  rw [gaussianShiftLaw_def]
  refine ⟨measurable_snd.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, Measure.lintegral_compProd (measurable_snd.eNorm)]
  have h0_int : Integrable (id : ℝ → ℝ) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
  have hpoint : ∀ x : 𝒳,
      ∫⁻ y : ℝ, ‖y‖ₑ ∂gaussianReal (μ x) v ≤
        (∫⁻ z : ℝ, ‖z‖ₑ ∂gaussianReal 0 v) + ‖μ x‖ₑ := by
    intro x
    have hmap : gaussianReal (μ x) v = (gaussianReal 0 v).map (fun z ↦ z + μ x) := by
      rw [gaussianReal_map_add_const, zero_add]
    rw [hmap, lintegral_map (show Measurable (fun y : ℝ ↦ ‖y‖ₑ) from measurable_id.eNorm)
      (measurable_add_const (μ x))]
    calc ∫⁻ z : ℝ, ‖z + μ x‖ₑ ∂gaussianReal 0 v
        ≤ ∫⁻ z : ℝ, (‖z‖ₑ + ‖μ x‖ₑ) ∂gaussianReal 0 v :=
          lintegral_mono fun z ↦ eNorm_add_le z (μ x)
      _ = (∫⁻ z : ℝ, ‖z‖ₑ ∂gaussianReal 0 v) + ‖μ x‖ₑ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  calc ∫⁻ x : 𝒳, ∫⁻ y : ℝ, ‖y‖ₑ ∂gaussianShiftKernel μ hμ v x ∂μ_X
      ≤ ∫⁻ x : 𝒳, ((∫⁻ z : ℝ, ‖z‖ₑ ∂gaussianReal 0 v) + ‖μ x‖ₑ) ∂μ_X :=
        lintegral_mono hpoint
    _ = (∫⁻ z : ℝ, ‖z‖ₑ ∂gaussianReal 0 v) + ∫⁻ x : 𝒳, ‖μ x‖ₑ ∂μ_X := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h0_int.hasFiniteIntegral, hint.hasFiniteIntegral⟩

/-- Under integrability of `μ` against `μ_X`, `gaussianShiftLaw μ_X μ hμ v` has conditional mean
`μ`. -/
theorem hasCondMean_gaussianShiftLaw {μ_X : Measure 𝒳} [IsProbabilityMeasure μ_X]
    {μ : 𝒳 → ℝ} (hμ : Measurable μ) (v : ℝ≥0) (hint : Integrable μ μ_X) :
    HasCondMean (gaussianShiftLaw μ_X μ hμ v) μ := by
  let P := gaussianShiftLaw μ_X μ hμ v
  have hsnd : Integrable Prod.snd P := integrable_snd_gaussianShiftLaw hμ v hint
  have hfst : Integrable (fun z : 𝒳 × ℝ ↦ μ z.1) P :=
    (integrable_map_measure hμ.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (by rwa [gaussianShiftLaw_map_fst])
  have hsm : AEStronglyMeasurable[covarSigma 𝒳] (fun z : 𝒳 × ℝ ↦ μ z.1) P :=
    (hμ.comp (covarSigma_def 𝒳 ▸
      comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable
  refine (hasCondMean_def P μ).symm ▸ ⟨hμ, hsnd, (ae_eq_condExp_of_forall_setIntegral_eq
    covarSigma_le hsnd (fun _ _ _ ↦ hfst.integrableOn) (fun s hs _ ↦ ?_) hsm).symm⟩
  rw [covarSigma_def] at hs; rcases hs with ⟨T, hT, rfl⟩
  have hpre : MeasurableSet (Prod.fst ⁻¹' T : Set (𝒳 × ℝ)) := hT.preimage measurable_fst
  rw [← integral_indicator hpre, ← integral_indicator hpre]
  change ∫ z, (Prod.fst ⁻¹' T).indicator (fun z : 𝒳 × ℝ ↦ μ z.1) z
      ∂(μ_X ⊗ₘ gaussianShiftKernel μ hμ v) =
    ∫ z, (Prod.fst ⁻¹' T).indicator Prod.snd z ∂(μ_X ⊗ₘ gaussianShiftKernel μ hμ v)
  rw [Measure.integral_compProd (hfst.indicator hpre), Measure.integral_compProd
    (hsnd.indicator hpre)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ T <;> simp [hx, integral_id_gaussianReal]

/-- `gaussianShiftLaw` belongs to its own `lipschitzFamily` when `μ` is `L`-Lipschitz and
`μ_X`-integrable. -/
theorem gaussianShiftLaw_mem_lipschitzFamily [PseudoMetricSpace 𝒳]
    (π_b : 𝒳 → ℝ) (μ_X : Measure 𝒳) [IsProbabilityMeasure μ_X]
    {μ : 𝒳 → ℝ} (hμ : Measurable μ) (v : ℝ≥0) {L : ℝ}
    (hLip : LipschitzWith L.toNNReal μ) (hint : Integrable μ μ_X) :
    gaussianShiftLaw μ_X μ hμ v ∈ lipschitzFamily π_b (gaussianShiftLaw μ_X μ hμ v) L :=
  mem_lipschitzFamily_iff.mpr
    ⟨inferInstance, isConsistentWith_refl _ _, μ, hLip, hasCondMean_gaussianShiftLaw hμ v hint⟩

private noncomputable def bernoulliKernel (π_b : 𝒳 → ℝ) (hπb : Measurable π_b) :
    Kernel 𝒳 Bool :=
  Kernel.mk (fun x ↦ ENNReal.ofReal (π_b x) • Measure.dirac true +
      ENNReal.ofReal (1 - π_b x) • Measure.dirac false)
    (Measure.measurable_of_measurable_coe _ fun _ _ ↦
      ((ENNReal.measurable_ofReal.comp hπb).mul_const _).add
        ((ENNReal.measurable_ofReal.comp (measurable_const.sub hπb)).mul_const _))

private lemma isMarkovKernel_bernoulliKernel {π_b : 𝒳 → ℝ} (hπb : Measurable π_b)
    (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) :
    IsMarkovKernel (bernoulliKernel π_b hπb) := ⟨fun x ↦ ⟨by
  simp only [bernoulliKernel, Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add (hπb_Icc x).1 (sub_nonneg.mpr (hπb_Icc x).2), add_sub_cancel,
    ENNReal.ofReal_one]⟩⟩

private noncomputable def outcomeKernel (μ : 𝒳 → ℝ) (hμ : Measurable μ) (v : ℝ≥0) :
    Kernel (𝒳 × Bool) ℝ :=
  Kernel.mk (fun p ↦ if p.2 then gaussianReal (μ p.1) v else Measure.dirac 0)
    (Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (measurable_gaussianReal.comp ((hμ.comp measurable_fst).prodMk measurable_const))
      measurable_const)

private lemma isMarkovKernel_outcomeKernel (μ : 𝒳 → ℝ) (hμ : Measurable μ) (v : ℝ≥0) :
    IsMarkovKernel (outcomeKernel μ hμ v) := ⟨fun p ↦ by
  dsimp only [outcomeKernel, Kernel.coe_mk]; split_ifs <;> infer_instance⟩

private lemma obsLaw_gaussianShiftLaw_eq_map (μ_X : Measure 𝒳) [IsProbabilityMeasure μ_X]
    {π_b μ : 𝒳 → ℝ} (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hμ : Measurable μ) (v : ℝ≥0) :
    obsLaw π_b (gaussianShiftLaw μ_X μ hμ v) =
      ((μ_X ⊗ₘ bernoulliKernel π_b hπb) ⊗ₘ outcomeKernel μ hμ v).map
        (MeasurableEquiv.prodAssoc : (𝒳 × Bool) × ℝ ≃ᵐ 𝒳 × Bool × ℝ) := by
  have : IsMarkovKernel (bernoulliKernel π_b hπb) := isMarkovKernel_bernoulliKernel hπb hπb_Icc
  have : IsMarkovKernel (outcomeKernel μ hμ v) := isMarkovKernel_outcomeKernel μ hμ v
  let e : (𝒳 × Bool) × ℝ ≃ᵐ 𝒳 × Bool × ℝ := MeasurableEquiv.prodAssoc
  ext s hs
  rw [obsLaw_def, add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_indicator hs, ← lintegral_indicator hs]
  have hm₁ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, true, z.2)) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  have hm₂ : Measurable (fun z : 𝒳 × ℝ ↦ (z.1, false, (0 : ℝ))) :=
    measurable_fst.prodMk (measurable_const.prodMk measurable_const)
  have hf₁ : Measurable (s.indicator fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (π_b w.1)) :=
    (ENNReal.measurable_ofReal.comp (hπb.comp measurable_fst)).indicator hs
  have hf₂ : Measurable (s.indicator fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (1 - π_b w.1)) :=
    (ENNReal.measurable_ofReal.comp (measurable_const.sub (hπb.comp measurable_fst))).indicator hs
  have hcomp₁ : Measurable (fun a : 𝒳 × ℝ ↦
      s.indicator (fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (π_b w.1)) (a.1, true, a.2)) :=
    hf₁.comp hm₁
  have hcomp₂ : Measurable (fun a : 𝒳 × ℝ ↦
      s.indicator (fun w : 𝒳 × Bool × ℝ ↦ ENNReal.ofReal (1 - π_b w.1)) (a.1, false, (0 : ℝ))) :=
    hf₂.comp hm₂
  rw [lintegral_map hf₁ hm₁, lintegral_map hf₂ hm₂, gaussianShiftLaw_def,
    Measure.lintegral_compProd hcomp₁, Measure.lintegral_compProd hcomp₂]
  dsimp only
  have h1 : (∫⁻ x, ∫⁻ y, (s.indicator fun w ↦ ENNReal.ofReal (π_b w.1)) (x, true, y)
        ∂gaussianShiftKernel μ hμ v x ∂μ_X) =
      ∫⁻ x, ENNReal.ofReal (π_b x) *
        ∫⁻ y, s.indicator 1 (x, true, y) ∂gaussianReal (μ x) v ∂μ_X := by
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hm_y : Measurable (fun y : ℝ ↦ s.indicator (1 : 𝒳 × Bool × ℝ → ℝ≥0∞) (x, true, y)) :=
      ((measurable_one : Measurable fun _ : 𝒳 × Bool × ℝ ↦ (1 : ℝ≥0∞)).indicator hs).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [gaussianShiftKernel_apply, ← lintegral_const_mul _ hm_y]
    refine lintegral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hmem : (x, true, y) ∈ s <;> simp [hmem]
  have h2 : (∫⁻ x, ∫⁻ y, (s.indicator fun w ↦ ENNReal.ofReal (1 - π_b w.1)) (x, false, (0 : ℝ))
        ∂gaussianShiftKernel μ hμ v x ∂μ_X) =
      ∫⁻ x, ENNReal.ofReal (1 - π_b x) * s.indicator 1 (x, false, (0 : ℝ)) ∂μ_X := by
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [gaussianShiftKernel_apply, lintegral_const, measure_univ, mul_one]
    by_cases hmem : (x, false, (0 : ℝ)) ∈ s <;> simp [hmem]
  have hmeas_lhs1 : Measurable (fun x : 𝒳 ↦ ENNReal.ofReal (π_b x) *
      ∫⁻ y, s.indicator 1 (x, true, y) ∂gaussianReal (μ x) v) := by
    have hk : Measurable (fun x : 𝒳 ↦
        ∫⁻ y, s.indicator 1 (x, true, y) ∂gaussianShiftKernel μ hμ v x) :=
      Measurable.lintegral_kernel_prod_right
        (((measurable_one : Measurable fun _ : 𝒳 × Bool × ℝ ↦ (1 : ℝ≥0∞)).indicator hs).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    simp_rw [gaussianShiftKernel_apply] at hk
    exact (ENNReal.measurable_ofReal.comp hπb).mul hk
  rw [h1, h2, ← lintegral_add_left hmeas_lhs1, Measure.map_apply e.measurable hs,
    ← lintegral_indicator_one (hs.preimage e.measurable),
    Measure.lintegral_compProd (measurable_one.indicator (hs.preimage e.measurable))]
  have hmeas_inner : Measurable (fun p : 𝒳 × Bool ↦
      ∫⁻ y, (e ⁻¹' s).indicator 1 (p, y) ∂outcomeKernel μ hμ v p) :=
    Measurable.lintegral_kernel_prod_right (measurable_one.indicator (hs.preimage e.measurable))
  rw [Measure.lintegral_compProd hmeas_inner]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hmeas_b : Measurable (fun b : Bool ↦
      ∫⁻ y, (e ⁻¹' s).indicator 1 ((x, b), y) ∂outcomeKernel μ hμ v (x, b)) :=
    hmeas_inner.comp (measurable_const.prodMk measurable_id)
  change _ = ∫⁻ b, (fun b ↦ ∫⁻ y, (e ⁻¹' s).indicator 1
      ((x, b), y) ∂outcomeKernel μ hμ v (x, b)) b
    ∂(ENNReal.ofReal (π_b x) • Measure.dirac true +
      ENNReal.ofReal (1 - π_b x) • Measure.dirac false)
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hmeas_b, lintegral_dirac' _ hmeas_b]
  simp only [outcomeKernel, Kernel.coe_mk, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
  have hm_dir : Measurable (fun y : ℝ ↦
      (e ⁻¹' s).indicator (1 : (𝒳 × Bool) × ℝ → ℝ≥0∞) ((x, false), y)) :=
    ((measurable_one : Measurable fun _ : (𝒳 × Bool) × ℝ ↦ (1 : ℝ≥0∞)).indicator
      (hs.preimage e.measurable)).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_dirac' _ hm_dir]
  congr 1

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **KL chain rule for observed OPE data `(X, A, A Y)` under Gaussian potential outcomes**:
`klDiv (obsLaw π_b P₁) (obsLaw π_b P₂) = ∫⁻ x, ENNReal.ofReal (π_b x * (μ₁ x - μ₂ x)^2 / (2 * v))
∂μ_X`. -/
theorem klDiv_obsLaw_gaussianShiftLaw (μ_X : Measure 𝒳) [IsProbabilityMeasure μ_X]
    {π_b μ₁ μ₂ : 𝒳 → ℝ} (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (obsLaw π_b (gaussianShiftLaw μ_X μ₁ hμ₁ v))
        (obsLaw π_b (gaussianShiftLaw μ_X μ₂ hμ₂ v)) =
      ∫⁻ x, ENNReal.ofReal (π_b x * (μ₁ x - μ₂ x) ^ 2 / (2 * v)) ∂μ_X := by
  have : IsMarkovKernel (bernoulliKernel π_b hπb) := isMarkovKernel_bernoulliKernel hπb hπb_Icc
  have : IsMarkovKernel (outcomeKernel μ₁ hμ₁ v) := isMarkovKernel_outcomeKernel μ₁ hμ₁ v
  have : IsMarkovKernel (outcomeKernel μ₂ hμ₂ v) := isMarkovKernel_outcomeKernel μ₂ hμ₂ v
  rw [obsLaw_gaussianShiftLaw_eq_map μ_X hπb hπb_Icc hμ₁ v,
    obsLaw_gaussianShiftLaw_eq_map μ_X hπb hπb_Icc hμ₂ v,
    klDiv_map_measurableEquiv _ _ (MeasurableEquiv.prodAssoc : (𝒳 × Bool) × ℝ ≃ᵐ 𝒳 × Bool × ℝ),
    TauCeti.klDiv_compProd_right, Measure.lintegral_compProd (Kernel.measurable_klDiv _ _)]
  refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  have hmeas_b : Measurable (fun b : Bool ↦
      klDiv (outcomeKernel μ₁ hμ₁ v (x, b)) (outcomeKernel μ₂ hμ₂ v (x, b))) :=
    (Kernel.measurable_klDiv (outcomeKernel μ₁ hμ₁ v) (outcomeKernel μ₂ hμ₂ v)).comp
      (measurable_const.prodMk measurable_id)
  change (∫⁻ b, klDiv (outcomeKernel μ₁ hμ₁ v (x, b)) (outcomeKernel μ₂ hμ₂ v (x, b))
    ∂(ENNReal.ofReal (π_b x) • Measure.dirac true +
      ENNReal.ofReal (1 - π_b x) • Measure.dirac false)) = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hmeas_b, lintegral_dirac' _ hmeas_b]
  simp only [outcomeKernel, Kernel.coe_mk, ↓reduceIte, Bool.false_eq_true, klDiv_self,
    smul_eq_mul, mul_zero, add_zero]
  rw [klDiv_gaussianReal_same_var (μ₁ x) (μ₂ x) hv,
    ← ENNReal.ofReal_mul (hπb_Icc x).1, mul_div_assoc']

/-- Unit-variance specialization of `klDiv_obsLaw_gaussianShiftLaw`. -/
theorem klDiv_obsLaw_gaussianShiftLaw_unit (μ_X : Measure 𝒳) [IsProbabilityMeasure μ_X]
    {π_b μ₁ μ₂ : 𝒳 → ℝ} (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1)
    (hμ₁ : Measurable μ₁) (hμ₂ : Measurable μ₂) :
    klDiv (obsLaw π_b (gaussianShiftLaw μ_X μ₁ hμ₁ 1))
        (obsLaw π_b (gaussianShiftLaw μ_X μ₂ hμ₂ 1)) =
      ∫⁻ x, ENNReal.ofReal (π_b x * (μ₁ x - μ₂ x) ^ 2 / 2) ∂μ_X := by
  simpa using klDiv_obsLaw_gaussianShiftLaw μ_X hπb hπb_Icc hμ₁ hμ₂ one_ne_zero

/-- Joint distribution of `n` i.i.d. OPE observations `(X_i, A_i, A_i Y_i)`. -/
noncomputable def obsProdLaw (n : ℕ) (π_b : 𝒳 → ℝ) (P : Measure (𝒳 × ℝ)) :
    Measure (Fin n → 𝒳 × Bool × ℝ) :=
  Measure.pi fun _ : Fin n ↦ obsLaw π_b P

/-- Definitional unfolding of `obsProdLaw`. -/
theorem obsProdLaw_def (n : ℕ) (π_b : 𝒳 → ℝ) (P : Measure (𝒳 × ℝ)) :
    obsProdLaw n π_b P = Measure.pi fun _ : Fin n ↦ obsLaw π_b P := by rfl

/-- `obsProdLaw` is a probability measure whenever `P` is and `π_b` is measurable in `[0, 1]`. -/
theorem isProbabilityMeasure_obsProdLaw (n : ℕ) {π_b : 𝒳 → ℝ} {P : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P] (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (obsProdLaw n π_b P) := by
  have : IsProbabilityMeasure (obsLaw π_b P) := isProbabilityMeasure_obsLaw hπb hπb_Icc
  rw [obsProdLaw_def]; infer_instance

/-- Tensorization of relative entropy across `n` i.i.d. observed-data samples. -/
theorem klDiv_obsProdLaw_eq_mul (n : ℕ) {π_b : 𝒳 → ℝ} {P₁ P₂ : Measure (𝒳 × ℝ)}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hπb : Measurable π_b) (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) :
    klDiv (obsProdLaw n π_b P₁) (obsProdLaw n π_b P₂) =
      (n : ℝ≥0∞) * klDiv (obsLaw π_b P₁) (obsLaw π_b P₂) := by
  have : IsProbabilityMeasure (obsLaw π_b P₁) := isProbabilityMeasure_obsLaw hπb hπb_Icc
  have : IsProbabilityMeasure (obsLaw π_b P₂) := isProbabilityMeasure_obsLaw hπb hπb_Icc
  rw [obsProdLaw_def, obsProdLaw_def, klDiv_pi_const]; simp

end GaussianKLChainRule

/-! ### Corner bump construction, KL bound, and McShane separation -/

section CornerBumpKL

/-- Corner bump function `max 0 (ε - L * dist x (cornerPoint d))`. -/
noncomputable def bumpFn (d : ℕ) (L ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max 0 (ε - L * dist x (cornerPoint d))

/-- Definitional unfolding of `bumpFn`. -/
theorem bumpFn_def (d : ℕ) (L ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bumpFn d L ε x = max 0 (ε - L * dist x (cornerPoint d)) := by rfl

/-- `bumpFn d L ε` is globally `L`-Lipschitz when `0 ≤ L`. -/
theorem lipschitzWith_bumpFn (d : ℕ) {L : ℝ} (hL : 0 ≤ L) (ε : ℝ) :
    LipschitzWith L.toNNReal (bumpFn d L ε) := by
  refine LipschitzWith.of_le_add_mul' L fun x y ↦ ?_
  have htri : dist y (cornerPoint d) ≤ dist y x + dist x (cornerPoint d) := dist_triangle _ _ _
  have hmul := mul_le_mul_of_nonneg_left htri hL
  rw [dist_comm y x, mul_add] at hmul
  dsimp only [bumpFn]
  have hright : ε - L * dist x (cornerPoint d) ≤
      max 0 (ε - L * dist y (cornerPoint d)) + L * dist x y := by
    linarith [le_max_right (0 : ℝ) (ε - L * dist y (cornerPoint d))]
  exact max_le (add_nonneg (le_max_left _ _) (mul_nonneg hL dist_nonneg)) hright

/-- Measurability of `bumpFn d L ε` (for `0 ≤ L`). -/
theorem measurable_bumpFn (d : ℕ) {L : ℝ} (hL : 0 ≤ L) (ε : ℝ) :
    Measurable (bumpFn d L ε) :=
  (lipschitzWith_bumpFn d hL ε).continuous.measurable

/-- `bumpFn d L ε` equals `ε` at `cornerPoint d` when `0 ≤ ε`. -/
@[simp]
theorem bumpFn_corner (d : ℕ) (L : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    bumpFn d L ε (cornerPoint d) = ε := by
  rw [bumpFn_def, dist_self, mul_zero, sub_zero, max_eq_right hε]

/-- Nonnegativity of `bumpFn d L ε`. -/
theorem bumpFn_nonneg (d : ℕ) (L ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bumpFn d L ε x :=
  le_max_left _ _

/-- Upper bound `bumpFn d L ε x ≤ ε` when `0 ≤ L` and `0 ≤ ε`. -/
theorem bumpFn_le (d : ℕ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (x : EuclideanSpace ℝ (Fin d)) : bumpFn d L ε x ≤ ε :=
  max_le hε (sub_le_self _ (mul_nonneg hL dist_nonneg))

/-- On `cube d (1 / 2)`, the support of `bumpFn d L ε` lies in `[1/2 - ε/L, 1/2]^d`. -/
theorem bumpFn_support_subset_box {d : ℕ} {L ε : ℝ} (hL : 0 < L)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ cube d (1 / 2)) (hne : bumpFn d L ε x ≠ 0) :
    x ∈ box d (fun _ ↦ 1 / 2 - ε / L) (fun _ ↦ 1 / 2) := by
  have hpos : 0 < bumpFn d L ε x := lt_of_le_of_ne (bumpFn_nonneg d L ε x) hne.symm
  rw [bumpFn_def, lt_max_iff] at hpos
  have hgt : 0 < ε - L * dist x (cornerPoint d) := hpos.resolve_left (lt_irrefl 0)
  have hdist : dist x (cornerPoint d) < ε / L := (lt_div_iff₀' hL).mpr (by linarith)
  refine mem_box_iff.mpr fun k ↦ ?_
  have hk_coord : |x k - 1 / 2| ≤ dist x (cornerPoint d) := by
    simpa [Real.dist_eq, cornerPoint_apply] using PiLp.dist_apply_le x (cornerPoint d) k
  have hk_lo : 1 / 2 - ε / L ≤ x k := by linarith [(abs_le.mp (hk_coord.trans hdist.le)).1]
  exact ⟨hk_lo, (mem_cube_iff.mp hx k).2⟩

/-- `bumpFn d L ε 0 = 0` whenever `ε ≤ L * (√d / 2)`. -/
theorem bumpFn_zero_at_origin_of_le (d : ℕ) {L ε : ℝ} (h : ε ≤ L * (Real.sqrt d / 2)) :
    bumpFn d L ε 0 = 0 := by
  rw [bumpFn_def, dist_zero_cornerPoint]
  exact max_eq_left (sub_nonpos.mpr h)

/-- KL divergence upper bound for the corner bump against zero mean under `unifCubeLaw d`. -/
theorem klDiv_obsLaw_bumpFn_le (d : ℕ) {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε)
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} (hπb : Measurable π_b)
    (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hsupp : overlapSet π_b = cube d (1 / 2)) :
    let P₁ := gaussianShiftLaw (unifCubeLaw d) (fun _ ↦ 0) measurable_const 1
    let P₂ := gaussianShiftLaw (unifCubeLaw d) (bumpFn d L ε) (measurable_bumpFn d hL.le ε) 1
    klDiv (obsLaw π_b P₁) (obsLaw π_b P₂) ≤ ENNReal.ofReal (2⁻¹ ^ (d + 1) * ε ^ (d + 2) / L ^ d) ∧
    klDiv (obsLaw π_b P₂) (obsLaw π_b P₁) ≤
      ENNReal.ofReal (2⁻¹ ^ (d + 1) * ε ^ (d + 2) / L ^ d) := by
  intro P₁ P₂
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ cube d (1 / 2) | bumpFn d L ε x ≠ 0}
  have hS_meas : MeasurableSet S :=
    (measurableSet_cube d (1 / 2)).inter
      ((measurableSet_eq_fun (measurable_bumpFn d hL.le ε) measurable_const).compl)
  have hS_box : S ∩ cube d 1 ⊆ box d (fun _ ↦ 1 / 2 - ε / L) (fun _ ↦ 1 / 2) := fun x hx ↦
    bumpFn_support_subset_box hL hx.1.1 hx.1.2
  have hS_vol : unifCubeLaw d S ≤ ENNReal.ofReal (2⁻¹ ^ d * (ε / L) ^ d) := by
    refine (unifCubeLaw_le_box hS_box).trans_eq ?_
    have hprod : (∏ _ : Fin d, ENNReal.ofReal ((1 / 2 : ℝ) - (1 / 2 - ε / L))) =
        ENNReal.ofReal (ε / L) ^ d := by simp
    rw [hprod, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (div_nonneg hε hL.le), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hbound : ∫⁻ x, ENNReal.ofReal (π_b x * (bumpFn d L ε x) ^ 2 / 2) ∂unifCubeLaw d ≤
      ENNReal.ofReal (2⁻¹ ^ (d + 1) * ε ^ (d + 2) / L ^ d) := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (π_b x * (bumpFn d L ε x) ^ 2 / 2) ≤
          S.indicator (fun _ ↦ ENNReal.ofReal (ε ^ 2 / 2)) x := by
      intro x
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (bumpFn d L ε x) ^ 2 ≤ ε ^ 2 := by
          have hb := bumpFn_le d hL.le hε x
          have hn := bumpFn_nonneg d L ε x
          nlinarith
        have hπ1 : π_b x ≤ 1 := (hπb_Icc x).2
        nlinarith [sq_nonneg (bumpFn d L ε x)]
      · rw [Set.indicator_of_notMem hxS]
        have hzero : π_b x * (bumpFn d L ε x) ^ 2 / 2 = 0 := by
          by_cases hc : x ∈ cube d (1 / 2)
          · have hnb : bumpFn d L ε x = 0 := by
              by_contra hne; exact hxS ⟨hc, hne⟩
            simp [hnb]
          · have hπ0 : π_b x = 0 := by
              have hnot : ¬ 0 < π_b x := by simpa [← mem_overlapSet_iff, hsupp] using hc
              exact le_antisymm (not_lt.mp hnot) (hπb_Icc x).1
            simp [hπ0]
        rw [hzero, ENNReal.ofReal_zero]
    calc ∫⁻ x, ENNReal.ofReal (π_b x * (bumpFn d L ε x) ^ 2 / 2) ∂unifCubeLaw d
        ≤ ∫⁻ x, S.indicator (fun _ ↦ ENNReal.ofReal (ε ^ 2 / 2)) x ∂unifCubeLaw d :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (ε ^ 2 / 2) * unifCubeLaw d S := by
          rw [lintegral_indicator hS_meas, setLIntegral_const]
      _ ≤ ENNReal.ofReal (ε ^ 2 / 2) * ENNReal.ofReal (2⁻¹ ^ d * (ε / L) ^ d) :=
          mul_le_mul_right hS_vol _
      _ = ENNReal.ofReal (2⁻¹ ^ (d + 1) * ε ^ (d + 2) / L ^ d) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [div_pow, pow_succ, pow_add]; ring
  have hkl1 : klDiv (obsLaw π_b P₁) (obsLaw π_b P₂) =
      ∫⁻ x, ENNReal.ofReal (π_b x * (bumpFn d L ε x) ^ 2 / 2) ∂unifCubeLaw d := by
    rw [klDiv_obsLaw_gaussianShiftLaw_unit (unifCubeLaw d) hπb hπb_Icc]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [zero_sub, neg_sq]
  have hkl2 : klDiv (obsLaw π_b P₂) (obsLaw π_b P₁) =
      ∫⁻ x, ENNReal.ofReal (π_b x * (bumpFn d L ε x) ^ 2 / 2) ∂unifCubeLaw d := by
    rw [klDiv_obsLaw_gaussianShiftLaw_unit (unifCubeLaw d) hπb hπb_Icc]
    refine lintegral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [sub_zero]
  exact ⟨hkl1 ▸ hbound, hkl2 ▸ hbound⟩

/-- Lower bound on `mcShaneLower π_b (bumpFn d L ε) L x` on `cornerCone d`. -/
theorem mcShaneLower_bumpFn_ge_of_mem_cornerCone {d : ℕ}
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hsupp : overlapSet π_b = cube d (1 / 2))
    {x : EuclideanSpace ℝ (Fin d)} (_hx : x ∈ cornerCone d) :
    ε - L * dist x (cornerPoint d) ≤ mcShaneLower π_b (bumpFn d L ε) L x := by
  have hov : (overlapSet π_b).Nonempty := ⟨cornerPoint d, hsupp ▸ cornerPoint_mem_cube_half d⟩
  have hLip : ∀ a ∈ overlapSet π_b, ∀ b ∈ overlapSet π_b,
      |bumpFn d L ε a - bumpFn d L ε b| ≤ L * dist a b := fun a _ b _ ↦ by
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using
      (lipschitzWith_bumpFn d hL ε).dist_le_mul a b
  have hle := le_mcShaneLower hov hL hLip (x := x) (hsupp ▸ cornerPoint_mem_cube_half d)
  rwa [bumpFn_corner d L hε] at hle

/-- Global pointwise ordering `mcShaneLower π_b 0 L x ≤ mcShaneLower π_b (bumpFn d L ε) L x`. -/
theorem mcShaneLower_zero_le_bumpFn {d : ℕ}
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} {L ε : ℝ} (hL : 0 ≤ L)
    (hsupp : overlapSet π_b = cube d (1 / 2)) (x : EuclideanSpace ℝ (Fin d)) :
    mcShaneLower π_b (fun _ ↦ 0) L x ≤ mcShaneLower π_b (bumpFn d L ε) L x := by
  have hov : (overlapSet π_b).Nonempty := ⟨cornerPoint d, hsupp ▸ cornerPoint_mem_cube_half d⟩
  have hLip : ∀ a ∈ overlapSet π_b, ∀ b ∈ overlapSet π_b,
      |bumpFn d L ε a - bumpFn d L ε b| ≤ L * dist a b := fun a _ b _ ↦ by
    simpa [Real.dist_eq, Real.coe_toNNReal L hL] using
      (lipschitzWith_bumpFn d hL ε).dist_le_mul a b
  refine mcShaneLower_le hov fun y hy ↦ ?_
  have hle := le_mcShaneLower hov hL hLip (x := x) hy
  linarith [bumpFn_nonneg d L ε y]

private lemma integrable_pi_e_mcShane_unifCube {d : ℕ}
    {π_b π_e μ : EuclideanSpace ℝ (Fin d) → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hπb : Measurable π_b) (hsupp : overlapSet π_b = cube d (1 / 2))
    (hπe : Measurable π_e) (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hC : ∀ x, π_e x ≤ C)
    (hLip : LipschitzWith L.toNNReal μ) :
    Integrable (fun x ↦ π_e x * mcShaneLower π_b μ L x * noOverlapInd π_b x)
      (unifCubeLaw d) := by
  have hov : (overlapSet π_b).Nonempty := ⟨0, hsupp ▸ zero_mem_cube d (by norm_num)⟩
  have hLipOn : ∀ a ∈ overlapSet π_b, ∀ b ∈ overlapSet π_b, |μ a - μ b| ≤ L * dist a b :=
    fun a _ b _ ↦ by simpa [Real.dist_eq, Real.coe_toNNReal L hL] using hLip.dist_le_mul a b
  have hm := measurable_mcShaneLower hov hL hLipOn
  have hC_nonneg : 0 ≤ C := (hπe_nonneg 0).trans (hC 0)
  let B : ℝ := |μ 0| + Real.sqrt d * L
  have hB_nonneg : 0 ≤ B := by positivity
  refine (integrable_const (C * B)).mono
    (((hπe.mul hm).mul (measurable_noOverlapInd hπb)).aestronglyMeasurable) ?_
  filter_upwards [ae_mem_cube_unifCubeLaw d] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_of_nonneg (mul_nonneg hC_nonneg hB_nonneg)]
  exact (mul_le_mul
    (mul_le_mul (by rw [abs_of_nonneg (hπe_nonneg _)]; exact hC _)
      (mcShaneLower_abs_le hL hsupp hLip hx) (abs_nonneg _) hC_nonneg)
    (by rw [abs_of_nonneg (noOverlapInd_nonneg _ _)]; exact noOverlapInd_le_one _ _)
    (abs_nonneg _) (mul_nonneg hC_nonneg hB_nonneg)).trans_eq (mul_one _)

/-- Separation of the sharp lower partial identification bound `psi2Inf` between zero mean and the
corner bump `bumpFn d L ε`. -/
theorem psi2Inf_bumpFn_sub_zero_ge (d : ℕ) [NeZero d] {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    {π_b π_e : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπb : Measurable π_b) (hπb_nonneg : ∀ x, 0 ≤ π_b x)
    (hsupp : overlapSet π_b = cube d (1 / 2))
    (hπe : Measurable π_e) (hπe_nonneg : ∀ x, 0 ≤ π_e x) (hπe_bdd : ∃ C : ℝ, ∀ x, π_e x ≤ C) :
    let P₁ := gaussianShiftLaw (unifCubeLaw d) (fun _ ↦ 0) measurable_const 1
    let P₂ := gaussianShiftLaw (unifCubeLaw d) (bumpFn d L ε) (measurable_bumpFn d hL ε) 1
    ε * cornerMass d π_e ≤
      psi2Inf (lipschitzFamily π_b P₂ L) π_b π_e -
        psi2Inf (lipschitzFamily π_b P₁ L) π_b π_e := by
  intro P₁ P₂
  have hLip0 : LipschitzWith L.toNNReal (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) :=
    LipschitzWith.const' 0
  have hLip2 : LipschitzWith L.toNNReal (bumpFn d L ε) := lipschitzWith_bumpFn d hL ε
  have hcm1 : HasCondMean P₁ (fun _ ↦ 0) :=
    hasCondMean_gaussianShiftLaw measurable_const 1 (integrable_zero _ _ _)
  have hcm2 : HasCondMean P₂ (bumpFn d L ε) :=
    hasCondMean_gaussianShiftLaw (measurable_bumpFn d hL ε) 1
      (integrable_of_lipschitzWith_unifCubeLaw hL hLip2)
  have hfst1 : P₁.map Prod.fst = unifCubeLaw d := gaussianShiftLaw_map_fst _ _ _ _
  have hfst2 : P₂.map Prod.fst = unifCubeLaw d := gaussianShiftLaw_map_fst _ _ _ _
  have heq1 := psi2Inf_lipschitzFamily_unifCube_eq hL hπb hπb_nonneg hsupp hπe hπe_nonneg hπe_bdd
    hLip0 hcm1 hfst1
  have heq2 := psi2Inf_lipschitzFamily_unifCube_eq hL hπb hπb_nonneg hsupp hπe hπe_nonneg hπe_bdd
    hLip2 hcm2 hfst2
  rcases hπe_bdd with ⟨C, hC⟩
  have hC_nonneg : 0 ≤ C := (hπe_nonneg 0).trans (hC 0)
  have hint_u1 := integrable_pi_e_mcShane_unifCube hL hπb hsupp hπe hπe_nonneg hC hLip0
  have hint_u2 := integrable_pi_e_mcShane_unifCube hL hπb hsupp hπe hπe_nonneg hC hLip2
  rw [heq2, heq1, ← integral_sub hint_u2 hint_u1]
  have hint_cone : Integrable ((cornerCone d).indicator fun x ↦ ε * π_e x) (unifCubeLaw d) := by
    refine (integrable_const (ε * C)).mono
      ((measurable_const.mul hπe).indicator (measurableSet_cornerCone d)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hε hC_nonneg)]
    by_cases hx : x ∈ cornerCone d
    · rw [Set.indicator_of_mem hx, abs_of_nonneg (mul_nonneg hε (hπe_nonneg x))]
      exact mul_le_mul_of_nonneg_left (hC x) hε
    · rw [Set.indicator_of_notMem hx, abs_zero]
      exact mul_nonneg hε hC_nonneg
  have hmono : ∫ x, (cornerCone d).indicator (fun x ↦ ε * π_e x) x ∂unifCubeLaw d ≤
      ∫ x, (π_e x * mcShaneLower π_b (bumpFn d L ε) L x * noOverlapInd π_b x -
        π_e x * mcShaneLower π_b (fun _ ↦ 0) L x * noOverlapInd π_b x) ∂unifCubeLaw d := by
    refine integral_mono hint_cone (hint_u2.sub hint_u1) fun x ↦ ?_
    have hdiff_nonneg : 0 ≤ mcShaneLower π_b (bumpFn d L ε) L x -
        mcShaneLower π_b (fun _ ↦ 0) L x :=
      sub_nonneg.mpr (mcShaneLower_zero_le_bumpFn hL hsupp x)
    by_cases hx : x ∈ cornerCone d
    · rw [Set.indicator_of_mem hx]
      have hno : noOverlapInd π_b x = 1 :=
        noOverlapInd_of_eq_zero (mem_noOverlapSet_iff.mp
          (cornerCone_subset_noOverlap d hπb_nonneg hsupp hx))
      have hsep_x : ε ≤ mcShaneLower π_b (bumpFn d L ε) L x -
          mcShaneLower π_b (fun _ ↦ 0) L x := by
        rw [mcShaneLower_zero_of_mem_cornerCone hL hsupp hx]
        linarith [mcShaneLower_bumpFn_ge_of_mem_cornerCone hL hε hsupp hx]
      rw [hno, mul_one, mul_one, ← mul_sub]
      nlinarith [hπe_nonneg x]
    · rw [Set.indicator_of_notMem hx, ← sub_mul, ← mul_sub]
      exact mul_nonneg (mul_nonneg (hπe_nonneg x) hdiff_nonneg) (noOverlapInd_nonneg _ _)
  rw [integral_indicator (measurableSet_cornerCone d), integral_const_mul,
    ← cornerMass_def] at hmono
  exact hmono

/-- Rate-optimal bump height `ε = (2^d / n)^{1 / (d + 2)} * L^{d / (d + 2)}`. -/
noncomputable def repairedEps (d n : ℕ) (L : ℝ) : ℝ :=
  ((2 : ℝ) ^ d / n) ^ ((1 : ℝ) / ((d : ℝ) + 2)) * L ^ ((d : ℝ) / ((d : ℝ) + 2))

/-- Definitional unfolding of `repairedEps`. -/
theorem repairedEps_def (d n : ℕ) (L : ℝ) :
    repairedEps d n L =
      ((2 : ℝ) ^ d / n) ^ ((1 : ℝ) / ((d : ℝ) + 2)) * L ^ ((d : ℝ) / ((d : ℝ) + 2)) := by rfl

/-- Nonnegativity of `repairedEps`. -/
theorem repairedEps_nonneg (d n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ repairedEps d n L :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hL _)

/-- Positivity of `repairedEps` when `0 < n` and `0 < L`. -/
theorem repairedEps_pos (d : ℕ) {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L) :
    0 < repairedEps d n L :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hL _)

private lemma repairedEps_pow_add_two (d : ℕ) {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 ≤ L) :
    repairedEps d n L ^ (d + 2) = ((2 : ℝ) ^ d / n) * L ^ d := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ne : ((d : ℝ) + 2) ≠ 0 := by positivity
  rw [repairedEps_def, mul_pow]
  simp_rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hL]
  push_cast
  rw [one_div_mul_cancel hm_ne, div_mul_cancel₀ _ hm_ne, Real.rpow_one, Real.rpow_natCast]

/-- Squared rate-optimal bump height `repairedEps d n L ^ 2`. -/
theorem repairedEps_sq (d : ℕ) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    repairedEps d n L ^ 2 =
      ((2 : ℝ) ^ d / n) ^ ((2 : ℝ) / ((d : ℝ) + 2)) * L ^ ((2 * (d : ℝ)) / ((d : ℝ) + 2)) := by
  rw [repairedEps_def, mul_pow]
  simp_rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hL]
  push_cast
  ring_nf

/-- Under `ε = repairedEps d n L`, the `n`-sample observed KL divergence is at most `1 / 2`. -/
theorem klDiv_obsProdLaw_repairedEps_le (d : ℕ) {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    {π_b : EuclideanSpace ℝ (Fin d) → ℝ} (hπb : Measurable π_b)
    (hπb_Icc : ∀ x, π_b x ∈ Set.Icc (0 : ℝ) 1) (hsupp : overlapSet π_b = cube d (1 / 2)) :
    let ε := repairedEps d n L
    let P₁ := gaussianShiftLaw (unifCubeLaw d) (fun _ ↦ 0) measurable_const 1
    let P₂ := gaussianShiftLaw (unifCubeLaw d) (bumpFn d L ε) (measurable_bumpFn d hL.le ε) 1
    klDiv (obsProdLaw n π_b P₂) (obsProdLaw n π_b P₁) ≤ ENNReal.ofReal (1 / 2) := by
  intro ε P₁ P₂
  have h1 := (klDiv_obsLaw_bumpFn_le d hL (repairedEps_nonneg d n hL.le) hπb hπb_Icc hsupp).2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [klDiv_obsProdLaw_eq_mul n hπb hπb_Icc]
  calc (n : ℝ≥0∞) * klDiv (obsLaw π_b P₂) (obsLaw π_b P₁)
      ≤ ENNReal.ofReal n * ENNReal.ofReal (2⁻¹ ^ (d + 1) * ε ^ (d + 2) / L ^ d) := by
        rw [ENNReal.ofReal_natCast]
        exact mul_le_mul_right h1 _
    _ = ENNReal.ofReal ((n : ℝ) * (2⁻¹ ^ (d + 1) * ε ^ (d + 2) / L ^ d)) :=
        (ENNReal.ofReal_mul hn'.le).symm
    _ = ENNReal.ofReal (1 / 2) := by
        congr 1
        dsimp only [ε]
        rw [repairedEps_pow_add_two d hn hL.le, pow_succ]
        have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
        have hLd : L ^ d ≠ 0 := by positivity
        field_simp [hn'.ne', h2d, hLd]
        rw [← mul_pow]; norm_num

/-- Under the repaired sample-size threshold `n ≥ 2^d * (2 / √d)^{d+2} / L^2`, the corner bump
vanishes at the origin (`bumpFn d L (repairedEps d n L) 0 = 0`). -/
theorem bumpFn_repairedEps_zero_at_origin (d : ℕ) [NeZero d] {n : ℕ} (hn : 0 < n)
    {L : ℝ} (hL : 0 < L) (hthr : (2 : ℝ) ^ d * (2 / Real.sqrt d) ^ (d + 2) / L ^ 2 ≤ n) :
    bumpFn d L (repairedEps d n L) 0 = 0 := by
  refine bumpFn_zero_at_origin_of_le d ?_
  have hd_pos : 0 < d := NeZero.pos d
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbound_pow : (repairedEps d n L / L) ^ (d + 2) ≤ (Real.sqrt d / 2) ^ (d + 2) := by
    rw [div_pow, repairedEps_pow_add_two d hn hL.le, pow_add]
    have hL2 : L ^ 2 ≠ 0 := by positivity
    have hLd : L ^ d ≠ 0 := by positivity
    calc ((2 : ℝ) ^ d / n * L ^ d) / (L ^ d * L ^ 2)
        = (2 : ℝ) ^ d / (n * L ^ 2) := by field_simp [hn'.ne', hL2, hLd]
      _ ≤ (2 : ℝ) ^ d / (((2 : ℝ) ^ d * (2 / Real.sqrt d) ^ (d + 2) / L ^ 2) * L ^ 2) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul_of_nonneg_right hthr (sq_nonneg L)
      _ = (Real.sqrt d / 2) ^ (d + 2) := by
          have h2 : (2 : ℝ) ^ d ≠ 0 := by positivity
          have hinv : ((2 / Real.sqrt d) ^ (d + 2))⁻¹ = (Real.sqrt d / 2) ^ (d + 2) := by
            rw [← inv_pow, inv_div]
          field_simp [h2, hL2]
          rw [← hinv]
          field_simp [hsqrt_pos.ne']
  have hle_div : repairedEps d n L / L ≤ Real.sqrt d / 2 := by
    by_contra hlt
    push Not at hlt
    have hpow_lt := pow_lt_pow_left₀ hlt (by positivity) (by omega : d + 2 ≠ 0)
    linarith
  linarith [(div_le_iff₀ hL).mp hle_div]

end CornerBumpKL

end

end Papers.arxiv_2305_11812
