module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yousef Oleyaeimotlagh, Taposh Banerjee,
   Ahmad Taha, Eugene John, "Quickest Change Detection in Statistically Periodic Processes with
   Unknown Post-Change Distribution", arXiv:2303.02826 (v1), https://arxiv.org/abs/2303.02826v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Papers.arxiv_2303_02826.PeriodicShiryaev

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StochasticOrder

/-!
# Robust Periodic Shiryaev Quickest Change Detection and Least Favorable Gaussian Families

First-order upper-tail stochastic dominance on the real line, stochastic boundedness and least
favorable laws (LFL) for `T`-periodic post-change density uncertainty families, product-measure
pushforward monotonicity under coordinatewise quantile couplings, conditional and unconditional
detection-delay maximality of the LFL periodic-threshold Shiryaev stopping rule, exact minimax
optimality over false-alarm constraint classes, and shifted-mean Gaussian and `T = 100`
rectangular-waveform LFL witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_02826.StochasticallyDominatesLaw`,
  `Papers.arxiv_2303_02826.stochasticallyDominatesLaw_iff_isStochasticallyDominated`,
  `Papers.arxiv_2303_02826.stochasticallyDominatesLaw_iff_cdf_le`,
  `Papers.arxiv_2303_02826.pushforwardDensityLaw`: upper-tail stochastic dominance `Z₂ ≻ Z₁`,
  equivalence with `ProbabilityTheory.IsStochasticallyDominated` and reversed CDF order, and
  density-induced observable law `\mathcal{L}(\phi(X), g)`.
* `Papers.arxiv_2303_02826.IsStochasticallyBoundedBy`: stochastic boundedness of a `T`-periodic
  uncertainty family `fam` by a least favorable law `gBar`.
* `Papers.arxiv_2303_02826.stochasticallyDominatesLaw_map_pi_of_monotone`,
  `Papers.arxiv_2303_02826.measure_pi_nonneg_le_of_stochasticallyDominatesLaw`: preservation of
  stochastic dominance under coordinatewise monotone measurable maps on finite product laws.
* `Papers.arxiv_2303_02826.setMeasure_delay_le_lfl`,
  `Papers.arxiv_2303_02826.setMeasure_delay_gt_le_lfl`,
  `Papers.arxiv_2303_02826.condProb_delay_gt_ae_le_lfl`,
  `Papers.arxiv_2303_02826.setLIntegral_delay_le_lfl`,
  `Papers.arxiv_2303_02826.lintegral_delay_le_lfl`,
  `Papers.arxiv_2303_02826.condExpectedDelay`,
  `Papers.arxiv_2303_02826.condDelay_ae_le_lfl`,
  `Papers.arxiv_2303_02826.stochasticallyDominatesLaw_condDelay_lfl`,
  `Papers.arxiv_2303_02826.avgDetectionDelay_le_lfl`,
  `Papers.arxiv_2303_02826.iSup_avgDetectionDelay_eq_lfl`: conditional and unconditional
  post-change delay dominance of the LFL periodic Shiryaev stopping time.
* `Papers.arxiv_2303_02826.robust_periodicShiryaev_minimax_optimal`,
  `Papers.arxiv_2303_02826.exists_robust_periodicShiryaev_minimax_optimal`: minimax optimality
  and threshold existence for the robust constrained quickest change detection problem.
* `Papers.arxiv_2303_02826.gaussianShiftFamily`,
  `Papers.arxiv_2303_02826.isStochasticallyBoundedBy_gaussianShiftFamily`,
  `Papers.arxiv_2303_02826.rectangularPreMean`,
  `Papers.arxiv_2303_02826.rectangularPreDensity`,
  `Papers.arxiv_2303_02826.rectangularLFLDensity`,
  `Papers.arxiv_2303_02826.rectangularPostFamily`,
  `Papers.arxiv_2303_02826.rectangularTruePostDensity`,
  `Papers.arxiv_2303_02826.rectangularGaussian_robust_minimax_optimal`: shifted-mean Gaussian LFL
  families and the `T = 100` rectangular-waveform Gaussian minimax witness.

## Source correspondence

* `arXiv:2303.02826v1`, Section 2.3 (`main.tex:377-587`): `\eqref{eq:stocbounded}`
  (`IsStochasticallyBoundedBy`), `\eqref{eq:LFLshir}`–`\eqref{eq:LFPbelief}`
  (`periodicShiryaevStoppingTime f gBar ρ A`), `\eqref{eq:keystep}` (`condDelay_ae_le_lfl`,
  `stochasticallyDominatesLaw_condDelay_lfl`), `\eqref{eq:keystep2}` (`setMeasure_delay_gt_le_lfl`,
  `condProb_delay_gt_ae_le_lfl`), `\eqref{eq:temp1}`–`\eqref{eq:temp3}`
  (`setMeasure_delay_le_lfl`), and minimax optimality (`robust_periodicShiryaev_minimax_optimal`).
* `arXiv:2303.02826v1`, , Section 5.3 (`main.tex:1708-1732`):
  `\eqref{eq:repeatedLFLshir}`–`\eqref{eq:repeatedLFPbelief}`, `T = 100` alternating `±1`
  rectangular Gaussian model with `σ² = 0.01`, minimum shift `0.1`, true shift `0.8`
  (`+1.8 / -0.2`), and geometric parameter `ρ = 0.01`
  (`rectangularGaussian_robust_minimax_optimal`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_02826

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### Upper-tail stochastic dominance on `ℝ` and density-induced observable laws -/

section StochasticDominance

/-- Upper-tail first-order stochastic dominance `μ₂ ≻ μ₁` on `ℝ`: `μ₁ [t, ∞) ≤ μ₂ [t, ∞)` for
every threshold `t : ℝ`. -/
def StochasticallyDominatesLaw (μ₂ μ₁ : Measure ℝ) : Prop :=
  ∀ t : ℝ, μ₁ (Ici t) ≤ μ₂ (Ici t)

/-- Definitional unfolding of `StochasticallyDominatesLaw`. -/
theorem stochasticallyDominatesLaw_def (μ₂ μ₁ : Measure ℝ) :
    StochasticallyDominatesLaw μ₂ μ₁ = (∀ t : ℝ, μ₁ (Ici t) ≤ μ₂ (Ici t)) := rfl

/-- Characterization of `StochasticallyDominatesLaw`. -/
@[simp, grind =]
theorem stochasticallyDominatesLaw_iff {μ₂ μ₁ : Measure ℝ} :
    StochasticallyDominatesLaw μ₂ μ₁ ↔ ∀ t : ℝ, μ₁ (Ici t) ≤ μ₂ (Ici t) := Iff.rfl

/-- Reflexivity of `StochasticallyDominatesLaw`. -/
theorem StochasticallyDominatesLaw.refl (μ : Measure ℝ) :
    StochasticallyDominatesLaw μ μ := fun _ ↦ le_rfl

/-- Transitivity of `StochasticallyDominatesLaw`. -/
theorem StochasticallyDominatesLaw.trans {μ₃ μ₂ μ₁ : Measure ℝ}
    (h₃₂ : StochasticallyDominatesLaw μ₃ μ₂) (h₂₁ : StochasticallyDominatesLaw μ₂ μ₁) :
    StochasticallyDominatesLaw μ₃ μ₁ :=
  fun t ↦ (h₂₁ t).trans (h₃₂ t)

private lemma ioi_eq_iUnion_ici (x : ℝ) :
    Ioi x = ⋃ n : ℕ, Ici (x + 1 / ((n : ℝ) + 1)) := by
  ext y
  simp only [mem_Ioi, mem_iUnion, mem_Ici]
  constructor
  · intro hxy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxy)
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private lemma measure_ioi_eq_iSup_ici (μ : Measure ℝ) (x : ℝ) :
    μ (Ioi x) = ⨆ n : ℕ, μ (Ici (x + 1 / ((n : ℝ) + 1))) := by
  have hmono : Monotone (fun n : ℕ ↦ Ici (x + 1 / ((n : ℝ) + 1))) := by
    intro m n hmn y hy
    simp only [mem_Ici] at hy ⊢
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  rw [ioi_eq_iUnion_ici x]
  exact tendsto_nhds_unique (tendsto_measure_iUnion_atTop hmono)
    (tendsto_atTop_iSup fun m n hmn ↦ measure_mono (hmono hmn))

/-- For probability measures on `ℝ`, `StochasticallyDominatesLaw μ₂ μ₁` holds if and only if
their cumulative distribution functions satisfy `cdf μ₂ t ≤ cdf μ₁ t` for every `t : ℝ`. -/
theorem stochasticallyDominatesLaw_iff_cdf_le {μ₂ μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    StochasticallyDominatesLaw μ₂ μ₁ ↔ ∀ t : ℝ, cdf μ₂ t ≤ cdf μ₁ t := by
  constructor
  · intro hdom t
    have hioi : μ₁ (Ioi t) ≤ μ₂ (Ioi t) := by
      rw [measure_ioi_eq_iSup_ici μ₁ t, measure_ioi_eq_iSup_ici μ₂ t]
      exact iSup_mono fun n ↦ hdom (t + 1 / ((n : ℝ) + 1))
    have hcompl (ν : Measure ℝ) [IsProbabilityMeasure ν] :
        ν (Iic t) + ν (Ioi t) = 1 := by
      rw [← compl_Iic, measure_add_measure_compl measurableSet_Iic, measure_univ]
    have hiic : μ₂ (Iic t) ≤ μ₁ (Iic t) := by
      refine (ENNReal.add_le_add_iff_right (measure_ne_top μ₁ (Ioi t))).mp ?_
      calc μ₂ (Iic t) + μ₁ (Ioi t)
          ≤ μ₂ (Iic t) + μ₂ (Ioi t) := add_le_add_right hioi _
        _ = 1 := hcompl μ₂
        _ = μ₁ (Iic t) + μ₁ (Ioi t) := (hcompl μ₁).symm
    rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top μ₁ _) hiic
  · intro hcdf t
    exact ((isStochasticallyDominated_iff_cdf_le μ₁ μ₂).mpr hcdf).measure_upperSet_le
      measurableSet_Ici (IsUpperSet.Ici t)

/-- For probability measures on `ℝ`, `StochasticallyDominatesLaw μ₂ μ₁` is equivalent to
`ProbabilityTheory.IsStochasticallyDominated μ₁ μ₂`. -/
theorem stochasticallyDominatesLaw_iff_isStochasticallyDominated {μ₂ μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    StochasticallyDominatesLaw μ₂ μ₁ ↔ IsStochasticallyDominated μ₁ μ₂ :=
  stochasticallyDominatesLaw_iff_cdf_le.trans (isStochasticallyDominated_iff_cdf_le μ₁ μ₂).symm

/-- Law `\mathcal{L}(\phi(X), g)` on `ℝ` of a real-valued observable `φ : 𝒳 → ℝ` when `X` is
distributed according to `densityMeasure μ g`. -/
noncomputable def pushforwardDensityLaw {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    (φ : 𝒳 → ℝ) (g : 𝒳 → ℝ) : Measure ℝ :=
  (densityMeasure μ g).map φ

/-- Definitional unfolding of `pushforwardDensityLaw`. -/
theorem pushforwardDensityLaw_def {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    (φ : 𝒳 → ℝ) (g : 𝒳 → ℝ) :
    pushforwardDensityLaw μ φ g = (densityMeasure μ g).map φ := rfl

/-- Evaluation of `pushforwardDensityLaw μ φ g` on a measurable set `s ⊆ ℝ`. -/
theorem pushforwardDensityLaw_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    {φ : 𝒳 → ℝ} (hφ : Measurable φ) (g : 𝒳 → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    pushforwardDensityLaw μ φ g s = densityMeasure μ g (φ ⁻¹' s) :=
  Measure.map_apply hφ hs

/-- When `g` is a probability density with respect to `μ` and `φ` is measurable,
`pushforwardDensityLaw μ φ g` is a probability measure on `ℝ`. -/
theorem IsDensity.isProbabilityMeasure_pushforwardDensityLaw {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {g : 𝒳 → ℝ} (hg : IsDensity μ g) {φ : 𝒳 → ℝ} (hφ : Measurable φ) :
    IsProbabilityMeasure (pushforwardDensityLaw μ φ g) := by
  let _ := hg.isProbabilityMeasure_densityMeasure
  exact ⟨by rw [pushforwardDensityLaw_def, Measure.map_apply hφ .univ, preimage_univ, measure_univ]⟩

end StochasticDominance

/-! ### Stochastic boundedness and least favorable laws in i.p.i.d. processes -/

section StochasticBoundedness

/-- A `T`-periodic family of post-change density sets `fam` is stochastically bounded by a least
favorable law `gBar` relative to pre-change densities `f` and reference measure `μ` if
`gBar i ∈ fam i` for every slot `i` and the `g`-law of `x ↦ log (gBar i x / f i x)` stochastically
dominates its `gBar i`-law for every `g ∈ fam i`. -/
def IsStochasticallyBoundedBy {T : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ) (fam : Fin T → Set (𝒳 → ℝ))
    (gBar : Fin T → 𝒳 → ℝ) : Prop :=
  (∀ i : Fin T, gBar i ∈ fam i) ∧
    ∀ i : Fin T, ∀ g ∈ fam i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) g)
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i))

/-- Definitional unfolding of `IsStochasticallyBoundedBy`. -/
theorem isStochasticallyBoundedBy_def {T : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (f : Fin T → 𝒳 → ℝ) (fam : Fin T → Set (𝒳 → ℝ))
    (gBar : Fin T → 𝒳 → ℝ) :
    IsStochasticallyBoundedBy μ f fam gBar =
      ((∀ i : Fin T, gBar i ∈ fam i) ∧
        ∀ i : Fin T, ∀ g ∈ fam i, StochasticallyDominatesLaw
          (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) g)
          (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i))) := rfl

/-- Characterization of `IsStochasticallyBoundedBy`. -/
@[simp, grind =]
theorem isStochasticallyBoundedBy_iff {T : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {f : Fin T → 𝒳 → ℝ} {fam : Fin T → Set (𝒳 → ℝ)}
    {gBar : Fin T → 𝒳 → ℝ} :
    IsStochasticallyBoundedBy μ f fam gBar ↔
      (∀ i : Fin T, gBar i ∈ fam i) ∧
        ∀ i : Fin T, ∀ g ∈ fam i, StochasticallyDominatesLaw
          (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) g)
          (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)) := Iff.rfl

/-- Every slot component `gBar i` of a least favorable law belongs to `fam i`. -/
theorem IsStochasticallyBoundedBy.mem {T : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {f : Fin T → 𝒳 → ℝ} {fam : Fin T → Set (𝒳 → ℝ)}
    {gBar : Fin T → 𝒳 → ℝ} (h : IsStochasticallyBoundedBy μ f fam gBar) (i : Fin T) :
    gBar i ∈ fam i := h.1 i

/-- Slotwise log-likelihood-ratio stochastic dominance under `IsStochasticallyBoundedBy`. -/
theorem IsStochasticallyBoundedBy.stochasticallyDominatesLaw {T : ℕ} {𝒳 : Type*}
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} {f : Fin T → 𝒳 → ℝ} {fam : Fin T → Set (𝒳 → ℝ)}
    {gBar : Fin T → 𝒳 → ℝ} (h : IsStochasticallyBoundedBy μ f fam gBar) (i : Fin T)
    {g : 𝒳 → ℝ} (hg : g ∈ fam i) :
    StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) g)
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)) :=
  h.2 i g hg

end StochasticBoundedness

/-! ### Monotone pushforward of finite product laws on `ℝ` -/

section ProductMonotonePushforward

/-- Pushing coordinatewise stochastically ordered Borel probability product measures on
`Fin m → ℝ` forward along a coordinatewise monotone measurable map `Φ : (Fin m → ℝ) → ℝ`
preserves `StochasticallyDominatesLaw`. -/
theorem stochasticallyDominatesLaw_map_pi_of_monotone {m : ℕ} {μ₂ μ₁ : Fin m → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ₁ j)] [∀ j, IsProbabilityMeasure (μ₂ j)]
    (hdom : ∀ j, StochasticallyDominatesLaw (μ₂ j) (μ₁ j)) {Φ : (Fin m → ℝ) → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_mono : Monotone Φ) :
    StochasticallyDominatesLaw ((Measure.pi μ₂).map Φ) ((Measure.pi μ₁).map Φ) := by
  let π : Fin m → Measure (ℝ × ℝ) := fun j ↦ (μ₁ j).quantileCoupling (μ₂ j)
  have hπ : ∀ j, TauCeti.IsCoupling (π j) (μ₁ j) (μ₂ j) :=
    fun j ↦ (μ₁ j).isCoupling_quantileCoupling (μ₂ j)
  let _ : ∀ j, IsProbabilityMeasure (π j) := fun j ↦ (hπ j).isProbabilityMeasure
  let _ : ∀ j, IsProbabilityMeasure ((π j).map Prod.fst) := fun j ↦
    ⟨by rw [Measure.map_apply measurable_fst .univ, preimage_univ, measure_univ]⟩
  let _ : ∀ j, IsProbabilityMeasure ((π j).map Prod.snd) := fun j ↦
    ⟨by rw [Measure.map_apply measurable_snd .univ, preimage_univ, measure_univ]⟩
  have hfst_eq : (fun j ↦ (π j).map Prod.fst) = μ₁ := funext fun j ↦ (hπ j).fst_eq
  have hsnd_eq : (fun j ↦ (π j).map Prod.snd) = μ₂ := funext fun j ↦ (hπ j).snd_eq
  let P : Measure (Fin m → ℝ × ℝ) := Measure.pi π
  let proj₁ : (Fin m → ℝ × ℝ) → (Fin m → ℝ) := fun w j ↦ (w j).1
  let proj₂ : (Fin m → ℝ × ℝ) → (Fin m → ℝ) := fun w j ↦ (w j).2
  have hm₁ : Measurable proj₁ :=
    Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)
  have hm₂ : Measurable proj₂ :=
    Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  have hmap₁ : P.map proj₁ = Measure.pi μ₁ := by
    rw [Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable), hfst_eq]
  have hmap₂ : P.map proj₂ = Measure.pi μ₂ := by
    rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable), hsnd_eq]
  have hae_coord : ∀ j : Fin m, ∀ᵐ w ∂P, (w j).1 ≤ (w j).2 := fun j ↦ by
    have hcdf := stochasticallyDominatesLaw_iff_cdf_le.mp (hdom j)
    exact (measurePreserving_eval (μ := π) j).quasiMeasurePreserving.tendsto_ae.eventually
      ((μ₁ j).ae_fst_le_snd_quantileCoupling (μ₂ j) hcdf)
  have hae_all : ∀ᵐ w ∂P, proj₁ w ≤ proj₂ w := ae_all_iff.mpr hae_coord
  intro t
  rw [Measure.map_apply hΦ_meas measurableSet_Ici, Measure.map_apply hΦ_meas measurableSet_Ici,
    ← hmap₁, ← hmap₂, Measure.map_apply hm₁ (hΦ_meas measurableSet_Ici),
    Measure.map_apply hm₂ (hΦ_meas measurableSet_Ici)]
  refine measure_mono_ae ?_
  filter_upwards [hae_all] with w hw htw
  exact le_trans htw (hΦ_mono hw)

/-- Nonnegativity superlevel-set comparison for product probability laws on `Fin m → ℝ` under a
coordinatewise monotone measurable map `Φ`. -/
theorem measure_pi_nonneg_le_of_stochasticallyDominatesLaw {m : ℕ} {μ₂ μ₁ : Fin m → Measure ℝ}
    [∀ j, IsProbabilityMeasure (μ₁ j)] [∀ j, IsProbabilityMeasure (μ₂ j)]
    (hdom : ∀ j, StochasticallyDominatesLaw (μ₂ j) (μ₁ j)) {Φ : (Fin m → ℝ) → ℝ}
    (hΦ_meas : Measurable Φ) (hΦ_mono : Monotone Φ) :
    Measure.pi μ₁ {z | 0 ≤ Φ z} ≤ Measure.pi μ₂ {z | 0 ≤ Φ z} := by
  have h0 := stochasticallyDominatesLaw_map_pi_of_monotone hdom hΦ_meas hΦ_mono 0
  rwa [Measure.map_apply hΦ_meas measurableSet_Ici,
    Measure.map_apply hΦ_meas measurableSet_Ici] at h0

end ProductMonotonePushforward

/-! ### Conditional stochastic dominance and post-change delay maximality of the LFL rule -/

section LFLDelayDominance

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun a ↦ s.sup' hs (fun i ↦ F i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hF i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hFi : Measurable (F i) := hF i (Finset.mem_cons_self i t)
    have hFt : Measurable (fun a ↦ t.sup' hne (fun j ↦ F j a)) :=
      ih fun j hj ↦ hF j (Finset.mem_cons_of_mem hj)
    have heq : (fun a ↦ (Finset.cons i t hit).sup' (Finset.cons_nonempty hit) (fun j ↦ F j a)) =
        fun a ↦ max (F i a) (t.sup' hne (fun j ↦ F j a)) :=
      funext fun a ↦ Finset.sup'_cons hne _
    rw [heq]
    exact hFi.max hFt

private lemma enat_lt_sub_iff_not_le_add (t : ℕ∞) (k N : ℕ) :
    (N : ℕ∞) < t - (k : ℕ∞) ↔ ¬ t ≤ ((k + N : ℕ) : ℕ∞) := by
  cases t with
  | top => simp
  | coe m =>
    change (N : ℕ∞) < ((m - k : ℕ) : ℕ∞) ↔ ¬ (m : ℕ∞) ≤ ((k + N : ℕ) : ℕ∞)
    norm_cast
    omega

private lemma tsum_indicator_gt_eq_toENNReal (z : ℕ∞) :
    (∑' N : ℕ, if (N : ℕ∞) < z then (1 : ℝ≥0∞) else 0) = z.toENNReal := by
  cases z with
  | top => simp
  | coe m =>
    rw [tsum_eq_sum (s := Finset.range m) fun N hN ↦
        ite_eq_right (by simpa [Nat.cast_lt] using hN),
      Finset.sum_congr rfl fun N hN ↦
        ite_eq_left (Nat.cast_lt.mpr (Finset.mem_range.mp hN))]
    simp

private lemma coe_withTop_eq_natCast : ∀ m : ℕ, ((m : WithTop ℕ) : ℕ∞) = (m : ℕ∞)
  | 0 => rfl
  | m + 1 => congrArg (· + 1) (coe_withTop_eq_natCast m)

private lemma mSet_stop_le {𝒳 : Type*} [MeasurableSpace 𝒳] {τ : (ℕ → 𝒳) → ℕ∞}
    (hτ : IsObsStoppingTime τ) (m : ℕ) : MeasurableSet {ω | τ ω ≤ (m : ℕ∞)} :=
  ((obsFiltration 𝒳).le m) _ (coe_withTop_eq_natCast m ▸ hτ.isStoppingTime m)

variable {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

private noncomputable def spliceLLR (f gBar : Fin T → 𝒳 → ℝ) (k N : ℕ)
    (u : Finset.Icc 1 (k - 1) → 𝒳) (z : Fin (N + 1) → ℝ) (m : ℕ) (hm : m ≤ k + N) : Fin m → ℝ :=
  fun j ↦
    if hj : j.1 + 1 < k then
      let idx : Finset.Icc 1 (k - 1) := ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, by omega⟩⟩
      Real.log (gBar (slotIdx T (j.1 + 1)) (u idx) / f (slotIdx T (j.1 + 1)) (u idx))
    else
      z ⟨j.1 + 1 - k, by omega⟩

private noncomputable def maxStoppedExcess (f gBar : Fin T → 𝒳 → ℝ) (ρ : ℝ) (A : Fin T → ℝ)
    (k N : ℕ) (hne : ((Finset.Icc 1 (k + N)).attach).Nonempty)
    (u : Finset.Icc 1 (k - 1) → 𝒳) (z : Fin (N + 1) → ℝ) : ℝ :=
  ((Finset.Icc 1 (k + N)).attach).sup' hne fun m ↦
    shiryaevBeliefFromLLR ρ m.1 (spliceLLR f gBar k N u z m.1 (Finset.mem_Icc.mp m.2).2) -
      A (slotIdx T m.1)

private noncomputable def postLLRLaw (μ : Measure 𝒳) (f gBar H : Fin T → 𝒳 → ℝ) (k N : ℕ)
    (b : Fin (N + 1)) : Measure ℝ :=
  pushforwardDensityLaw μ
    (fun x ↦ Real.log (gBar (slotIdx T (k + b.1)) x / f (slotIdx T (k + b.1)) x))
    (H (slotIdx T (k + b.1)))

private lemma changePointLaw_stop_le_eq_lintegral {μ : Measure 𝒳}
    {f gBar H : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i))
    (hgBar : ∀ i, IsPosDensity μ (gBar i)) (hH : ∀ i, IsPosDensity μ (H i))
    (ρ : ℝ) (A : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ)
    (hne : ((Finset.Icc 1 (k + N)).attach).Nonempty)
    {B₀ : Set (Finset.Icc 1 (k - 1) → 𝒳)} (hB₀ : MeasurableSet B₀)
    (hPhi_meas : Measurable (fun p : (Finset.Icc 1 (k - 1) → 𝒳) × (Fin (N + 1) → ℝ) ↦
      maxStoppedExcess f gBar ρ A k N hne p.1 p.2)) :
    changePointLaw μ f H k (((Finset.Icc 1 (k - 1)).restrict ⁻¹' B₀) ∩
      {ω | periodicShiryaevStoppingTime f gBar ρ A ω ≤ ((k + N : ℕ) : ℕ∞)}) =
      ∫⁻ u in B₀, Measure.pi (postLLRLaw μ f gBar H k N)
        {z | 0 ≤ maxStoppedExcess f gBar ρ A k N hne u z}
        ∂((preChangeLaw μ f).map (Finset.Icc 1 (k - 1)).restrict) := by
  let hllr : ℕ → 𝒳 → ℝ := fun r x ↦ Real.log (gBar (slotIdx T r) x / f (slotIdx T r) x)
  have hllr_meas (r : ℕ) : Measurable (hllr r) := by
    have hg' := (hgBar (slotIdx T r)).measurable; have hf' := (hf (slotIdx T r)).measurable
    fun_prop
  let selPre : (ℕ → 𝒳) → (Finset.Icc 1 (k - 1) → 𝒳) := (Finset.Icc 1 (k - 1)).restrict
  let selPost : (ℕ → 𝒳) → (Fin (N + 1) → 𝒳) := fun ω b ↦ ω (k + b.1)
  let llrPost : (Fin (N + 1) → 𝒳) → (Fin (N + 1) → ℝ) := fun v b ↦ hllr (k + b.1) (v b)
  have hselPre_meas : Measurable selPre := Finset.measurable_restrict (Finset.Icc 1 (k - 1))
  have hselPost_meas : Measurable selPost :=
    Measurable.of_eval fun b : Fin (N + 1) ↦ measurable_pi_apply (k + b.1)
  have hllrPost_meas : Measurable llrPost :=
    Measurable.of_eval fun b : Fin (N + 1) ↦ (hllr_meas (k + b.1)).comp (measurable_pi_apply b)
  let PH : ℕ → Measure 𝒳 := fun n ↦
    if n = 0 then densityMeasure μ (f 0)
    else if n < k then densityMeasure μ (f (slotIdx T n))
    else densityMeasure μ (H (slotIdx T n))
  let _ : ∀ n, IsProbabilityMeasure (PH n) := fun n ↦ by
    dsimp only [PH]
    split_ifs <;> [exact (hf 0).isDensity.isProbabilityMeasure_densityMeasure;
      exact (hf _).isDensity.isProbabilityMeasure_densityMeasure;
      exact (hH _).isDensity.isProbabilityMeasure_densityMeasure]
  have hchg : changePointLaw μ f H k = Measure.infinitePi PH := changePointLaw_def μ f H k
  have hpre_eq : (changePointLaw μ f H k).map selPre = (preChangeLaw μ f).map selPre := by
    ext S hS
    rw [Measure.map_apply hselPre_meas hS, Measure.map_apply hselPre_meas hS]
    exact changePointLaw_apply_of_obsFiltration (fun i ↦ (hf i).isDensity)
      (fun i ↦ (hH i).isDensity) (by omega) (measurableSet_obsFiltration_iff.mpr ⟨S, hS, rfl⟩)
  have hinj : Function.Injective (fun b : Fin (N + 1) ↦ k + b.1) :=
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)
  have hdisj : Disjoint (Set.range (Subtype.val : Finset.Icc 1 (k - 1) → ℕ))
      (Set.range fun b : Fin (N + 1) ↦ k + b.1) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨a, ha⟩, rfl⟩ ⟨b, hb⟩
    have ha2 := (Finset.mem_Icc.mp ha).2; dsimp only at hb; omega
  have hpair : (changePointLaw μ f H k).map (fun ω ↦ (selPre ω, selPost ω)) =
      ((preChangeLaw μ f).map selPre).prod
        (Measure.pi fun b : Fin (N + 1) ↦ densityMeasure μ (H (slotIdx T (k + b.1)))) := by
    rw [hchg]
    refine (TauCeti.Probability.infinitePi_map_pair_comp PH hinj hdisj).trans ?_
    rw [← hchg, show (fun ω (a : Finset.Icc 1 (k - 1)) ↦ ω a.1) = selPre from rfl, hpre_eq,
      Measure.infinitePi_eq_pi]
    congr 2; funext b; dsimp only [PH]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  let _ : ∀ b : Fin (N + 1), IsProbabilityMeasure (postLLRLaw μ f gBar H k N b) :=
    fun b ↦ (hH _).isDensity.isProbabilityMeasure_pushforwardDensityLaw (hllr_meas _)
  let _ := isProbabilityMeasure_preChangeLaw (fun i ↦ (hf i).isDensity)
  let _ : IsProbabilityMeasure ((preChangeLaw μ f).map selPre) :=
    ⟨by rw [Measure.map_apply hselPre_meas .univ, preimage_univ, measure_univ]⟩
  let _ : ∀ b : Fin (N + 1), IsProbabilityMeasure (densityMeasure μ (H (slotIdx T (k + b.1)))) :=
    fun b ↦ (hH _).isDensity.isProbabilityMeasure_densityMeasure
  have hpost_map :
      (Measure.pi fun b : Fin (N + 1) ↦ densityMeasure μ (H (slotIdx T (k + b.1)))).map llrPost =
        Measure.pi (postLLRLaw μ f gBar H k N) :=
    Measure.pi_map_pi fun b ↦ (hllr_meas (k + b.1)).aemeasurable
  have hjoint : (changePointLaw μ f H k).map (fun ω ↦ (selPre ω, llrPost (selPost ω))) =
      ((preChangeLaw μ f).map selPre).prod (Measure.pi (postLLRLaw μ f gBar H k N)) := by
    have hcomp : (fun ω ↦ (selPre ω, llrPost (selPost ω))) =
        Prod.map id llrPost ∘ fun ω ↦ (selPre ω, selPost ω) := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap hllrPost_meas)
      (hselPre_meas.prodMk hselPost_meas), hpair,
      ← Measure.map_prod_map _ _ measurable_id hllrPost_meas, Measure.map_id, hpost_map]
  let E : Set ((Finset.Icc 1 (k - 1) → 𝒳) × (Fin (N + 1) → ℝ)) :=
    {p | p.1 ∈ B₀ ∧ 0 ≤ maxStoppedExcess f gBar ρ A k N hne p.1 p.2}
  have hE_meas : MeasurableSet E := (measurable_fst hB₀).inter (hPhi_meas measurableSet_Ici)
  have hset_eq : (selPre ⁻¹' B₀) ∩
      {ω | periodicShiryaevStoppingTime f gBar ρ A ω ≤ ((k + N : ℕ) : ℕ∞)} =
      (fun ω ↦ (selPre ω, llrPost (selPost ω))) ⁻¹' E := by
    ext ω
    change (selPre ω ∈ B₀ ∧ periodicShiryaevStoppingTime f gBar ρ A ω ≤ ((k + N : ℕ) : ℕ∞)) ↔
      selPre ω ∈ B₀ ∧ 0 ≤ maxStoppedExcess f gBar ρ A k N hne (selPre ω) (llrPost (selPost ω))
    refine and_congr_right fun _ ↦ ?_
    have hsp (m : ℕ) (hm2 : m ≤ k + N) :
        spliceLLR f gBar k N (selPre ω) (llrPost (selPost ω)) m hm2 =
          fun j : Fin m ↦ hllr (j.1 + 1) (ω (j.1 + 1)) := by
      ext j; dsimp only [spliceLLR, selPre, Finset.restrict, llrPost, selPost, hllr]
      split_ifs with hj
      · rfl
      · have heq : k + (j.1 + 1 - k) = j.1 + 1 := by omega
        simp [heq]
    dsimp only [maxStoppedExcess]
    rw [periodicShiryaevStoppingTime_le_iff, Finset.le_sup'_iff]
    constructor
    · rintro ⟨m, hm1, hm2, hAm⟩
      refine ⟨⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩⟩, Finset.mem_attach _ _, ?_⟩
      rw [shiryaevBelief_eq_shiryaevBeliefFromLLR (fun i ↦ (hf i).pos)
        (fun i ↦ (hgBar i).pos) ρ m ω] at hAm
      rw [hsp m hm2]; linarith
    · rintro ⟨⟨m, hm⟩, _, hAm⟩
      obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      refine ⟨m, hm1, hm2, ?_⟩
      rw [shiryaevBelief_eq_shiryaevBeliefFromLLR (fun i ↦ (hf i).pos)
        (fun i ↦ (hgBar i).pos) ρ m ω, ← hsp m hm2]
      linarith
  have hmap_fn : Measurable (fun ω ↦ (selPre ω, llrPost (selPost ω))) :=
    hselPre_meas.prodMk (hllrPost_meas.comp hselPost_meas)
  rw [hset_eq, ← Measure.map_apply hmap_fn hE_meas,
    hjoint, Measure.prod_apply hE_meas, ← lintegral_indicator hB₀]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ B₀
  · have hsec : Prod.mk u ⁻¹' E = {z | 0 ≤ maxStoppedExcess f gBar ρ A k N hne u z} := by
      ext z; simp [E, hu]
    rw [Set.indicator_of_mem hu, hsec]
  · have hsec : Prod.mk u ⁻¹' E = ∅ := by ext z; simp [E, hu]
    rw [Set.indicator_of_notMem hu, hsec, measure_empty]

private lemma measurable_maxStoppedExcess {f gBar : Fin T → 𝒳 → ℝ}
    (hf : ∀ i, Measurable (f i)) (hgBar : ∀ i, Measurable (gBar i)) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (A : Fin T → ℝ) (k N : ℕ)
    (hne : ((Finset.Icc 1 (k + N)).attach).Nonempty) :
    Measurable (fun p : (Finset.Icc 1 (k - 1) → 𝒳) × (Fin (N + 1) → ℝ) ↦
      maxStoppedExcess f gBar ρ A k N hne p.1 p.2) := by
  have hsp_meas (m : ℕ) (hm : m ≤ k + N) :
      Measurable (fun p : (Finset.Icc 1 (k - 1) → 𝒳) × (Fin (N + 1) → ℝ) ↦
        spliceLLR f gBar k N p.1 p.2 m hm) := by
    refine Measurable.of_eval fun j : Fin m ↦ ?_
    dsimp only [spliceLLR]
    split_ifs with hj
    · have hev : Measurable (fun p : (Finset.Icc 1 (k - 1) → 𝒳) × (Fin (N + 1) → ℝ) ↦
          p.1 ⟨j.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos j.1, by omega⟩⟩) :=
        (measurable_pi_apply _).comp measurable_fst
      exact Real.measurable_log.comp
        (((hgBar (slotIdx T (j.1 + 1))).comp hev).div ((hf (slotIdx T (j.1 + 1))).comp hev))
    · exact (measurable_pi_apply _).comp measurable_snd
  exact measurable_finset_sup' hne fun m _ ↦
    (((continuous_shiryaevBeliefFromLLR hρ₀ hρ₁ m.1).measurable.comp
      (hsp_meas m.1 (Finset.mem_Icc.mp m.2).2)).sub measurable_const)

omit [MeasurableSpace 𝒳] in
private lemma measurable_maxStoppedExcess_apply (f gBar : Fin T → 𝒳 → ℝ) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (A : Fin T → ℝ) (k N : ℕ)
    (hne : ((Finset.Icc 1 (k + N)).attach).Nonempty) (u : Finset.Icc 1 (k - 1) → 𝒳) :
    Measurable (maxStoppedExcess f gBar ρ A k N hne u) := by
  have hsp (m : ℕ) (hm : m ≤ k + N) : Measurable (fun z ↦ spliceLLR f gBar k N u z m hm) := by
    refine Measurable.of_eval fun j : Fin m ↦ ?_
    dsimp only [spliceLLR]
    split_ifs
    · exact measurable_const
    · exact measurable_pi_apply _
  exact measurable_finset_sup' hne fun m _ ↦
    (((continuous_shiryaevBeliefFromLLR hρ₀ hρ₁ m.1).measurable.comp
      (hsp m.1 (Finset.mem_Icc.mp m.2).2)).sub measurable_const)

omit [MeasurableSpace 𝒳] in
private lemma monotone_maxStoppedExcess (f gBar : Fin T → 𝒳 → ℝ) {ρ : ℝ}
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (A : Fin T → ℝ) (k N : ℕ)
    (hne : ((Finset.Icc 1 (k + N)).attach).Nonempty) (u : Finset.Icc 1 (k - 1) → 𝒳) :
    Monotone (maxStoppedExcess f gBar ρ A k N hne u) := by
  intro z₁ z₂ hz
  dsimp only [maxStoppedExcess]
  refine Finset.sup'_le hne _ fun m hm ↦ ?_
  refine le_trans ?_ (Finset.le_sup' (f := fun m' : {x // x ∈ Finset.Icc 1 (k + N)} ↦
    shiryaevBeliefFromLLR ρ m'.1
      (spliceLLR f gBar k N u z₂ m'.1 (Finset.mem_Icc.mp m'.2).2) - A (slotIdx T m'.1)) hm)
  refine sub_le_sub_right (monotone_shiryaevBeliefFromLLR hρ₀ hρ₁ m.1 fun j ↦ ?_) _
  dsimp only [spliceLLR]
  split_ifs
  · exact le_rfl
  · exact hz _

/-- For every change point `k ≥ 1`, horizon `N : ℕ`, and `obsFiltration 𝒳 (k - 1)`-measurable
event `B`, the LFL periodic Shiryaev stopping time stops by time `k + N` on `B` with smaller or
equal probability under `gBar` than under any `g` dominating `gBar` slotwise. -/
theorem setMeasure_delay_le_lfl {μ : Measure 𝒳} {f gBar g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hgBar : ∀ i, IsPosDensity μ (gBar i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hdom : ∀ i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (g i))
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)))
    (A : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) {B : Set (ℕ → 𝒳)}
    (hB : MeasurableSet[obsFiltration 𝒳 (k - 1)] B) :
    changePointLaw μ f gBar k
        (B ∩ {ω | periodicShiryaevStoppingTime f gBar ρ A ω ≤ ((k + N : ℕ) : ℕ∞)}) ≤
      changePointLaw μ f g k
        (B ∩ {ω | periodicShiryaevStoppingTime f gBar ρ A ω ≤ ((k + N : ℕ) : ℕ∞)}) := by
  obtain ⟨B₀, hB₀, hB_eq⟩ := measurableSet_obsFiltration_iff.mp hB
  rw [← hB_eq]
  have hne : ((Finset.Icc 1 (k + N)).attach).Nonempty :=
    Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr (by omega))
  have hPhi_meas := measurable_maxStoppedExcess (fun i ↦ (hf i).measurable)
    (fun i ↦ (hgBar i).measurable) hρ₀ hρ₁ A k N hne
  have hllr_meas (i : Fin T) : Measurable (fun x ↦ Real.log (gBar i x / f i x)) := by
    have hg' := (hgBar i).measurable; have hf' := (hf i).measurable; fun_prop
  have inst₁ : ∀ b : Fin (N + 1), IsProbabilityMeasure (postLLRLaw μ f gBar gBar k N b) :=
    fun b ↦ (hgBar _).isDensity.isProbabilityMeasure_pushforwardDensityLaw (hllr_meas _)
  have inst₂ : ∀ b : Fin (N + 1), IsProbabilityMeasure (postLLRLaw μ f gBar g k N b) :=
    fun b ↦ (hg _).isDensity.isProbabilityMeasure_pushforwardDensityLaw (hllr_meas _)
  have hdom' : ∀ b : Fin (N + 1),
      StochasticallyDominatesLaw (postLLRLaw μ f gBar g k N b) (postLLRLaw μ f gBar gBar k N b) :=
    fun b ↦ hdom (slotIdx T (k + b.1))
  calc changePointLaw μ f gBar k
        (((Finset.Icc 1 (k - 1)).restrict ⁻¹' B₀) ∩
          {ω | periodicShiryaevStoppingTime f gBar ρ A ω ≤ ((k + N : ℕ) : ℕ∞)})
      = ∫⁻ u in B₀, Measure.pi (postLLRLaw μ f gBar gBar k N)
          {z | 0 ≤ maxStoppedExcess f gBar ρ A k N hne u z}
          ∂((preChangeLaw μ f).map (Finset.Icc 1 (k - 1)).restrict) :=
        changePointLaw_stop_le_eq_lintegral hf hgBar hgBar ρ A hk N hne hB₀ hPhi_meas
    _ ≤ ∫⁻ u in B₀, Measure.pi (postLLRLaw μ f gBar g k N)
          {z | 0 ≤ maxStoppedExcess f gBar ρ A k N hne u z}
          ∂((preChangeLaw μ f).map (Finset.Icc 1 (k - 1)).restrict) := by
        refine lintegral_mono fun u ↦ ?_
        exact @measure_pi_nonneg_le_of_stochasticallyDominatesLaw (N + 1)
          (postLLRLaw μ f gBar g k N) (postLLRLaw μ f gBar gBar k N) inst₁ inst₂ hdom'
          (maxStoppedExcess f gBar ρ A k N hne u)
          (measurable_maxStoppedExcess_apply f gBar hρ₀ hρ₁ A k N hne u)
          (monotone_maxStoppedExcess f gBar hρ₀ hρ₁ A k N hne u)
    _ = changePointLaw μ f g k
        (((Finset.Icc 1 (k - 1)).restrict ⁻¹' B₀) ∩
          {ω | periodicShiryaevStoppingTime f gBar ρ A ω ≤ ((k + N : ℕ) : ℕ∞)}) :=
        (changePointLaw_stop_le_eq_lintegral hf hgBar hg ρ A hk N hne hB₀ hPhi_meas).symm

/-- Upper-tail post-change delay comparison on `obsFiltration 𝒳 (k - 1)`-events: for every `k ≥ 1`
and `N : ℕ`, `(τBarStar - k) > N` has at least as large measure on `B` under `gBar` as under `g`. -/
theorem setMeasure_delay_gt_le_lfl {μ : Measure 𝒳} {f gBar g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hgBar : ∀ i, IsPosDensity μ (gBar i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hdom : ∀ i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (g i))
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)))
    (A : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) {B : Set (ℕ → 𝒳)}
    (hB : MeasurableSet[obsFiltration 𝒳 (k - 1)] B) :
    changePointLaw μ f g k
        (B ∩ {ω | (N : ℕ∞) < periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)}) ≤
      changePointLaw μ f gBar k
        (B ∩ {ω | (N : ℕ∞) < periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)}) := by
  let τBarStar := periodicShiryaevStoppingTime f gBar ρ A
  have hτ := isObsStoppingTime_periodicShiryaevStoppingTime
    (fun i ↦ (hf i).measurable) (fun i ↦ (hgBar i).measurable) ρ A
  let S : Set (ℕ → 𝒳) := {ω | τBarStar ω ≤ ((k + N : ℕ) : ℕ∞)}
  have hS : MeasurableSet S := mSet_stop_le hτ (k + N)
  have hB_meas : MeasurableSet B := ((obsFiltration 𝒳).le (k - 1)) _ hB
  have hcompl : {ω | (N : ℕ∞) < τBarStar ω - (k : ℕ∞)} = Sᶜ :=
    Set.ext fun ω ↦ enat_lt_sub_iff_not_le_add (τBarStar ω) k N
  have hpart (Q : Measure (ℕ → 𝒳)) : Q B = Q (B ∩ S) + Q (B ∩ Sᶜ) := by
    have hunion : B = (B ∩ S) ∪ (B ∩ Sᶜ) := by
      ext ω; by_cases h : ω ∈ S <;> simp only [mem_union, mem_inter_iff, mem_compl_iff, h,
        not_true_eq_false, not_false_eq_true, and_true, and_false, or_false, false_or]
    have hdisj : Disjoint (B ∩ S) (B ∩ Sᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    conv_lhs => rw [hunion]
    exact measure_union hdisj (hB_meas.inter hS.compl)
  have hB_eq : changePointLaw μ f g k B = changePointLaw μ f gBar k B :=
    changePointLaw_congr_of_obsFiltration (fun i ↦ (hf i).isDensity) (fun i ↦ (hg i).isDensity)
      (fun i ↦ (hgBar i).isDensity) (by omega) hB
  rw [hcompl]
  refine (ENNReal.add_le_add_iff_left (measure_ne_top (changePointLaw μ f gBar k) (B ∩ S))).mp ?_
  calc changePointLaw μ f gBar k (B ∩ S) + changePointLaw μ f g k (B ∩ Sᶜ)
      ≤ changePointLaw μ f g k (B ∩ S) + changePointLaw μ f g k (B ∩ Sᶜ) :=
        add_le_add_left (setMeasure_delay_le_lfl hf hgBar hg hρ₀ hρ₁ hdom A hk N hB) _
    _ = changePointLaw μ f g k B := (hpart _).symm
    _ = changePointLaw μ f gBar k B := hB_eq
    _ = changePointLaw μ f gBar k (B ∩ S) + changePointLaw μ f gBar k (B ∩ Sᶜ) := hpart _

private lemma ae_le_preChangeLaw_of_condExp_setIntegral_le {μ : Measure 𝒳}
    {f gBar g : Fin T → 𝒳 → ℝ} (hf : ∀ i, IsPosDensity μ (f i))
    (hgBar : ∀ i, IsPosDensity μ (gBar i)) (hg : ∀ i, IsPosDensity μ (g i))
    {k : ℕ} (hk : 1 ≤ k) {Z₁ Z₂ : (ℕ → 𝒳) → ℝ}
    (hZ₁ : Integrable Z₁ (changePointLaw μ f g k))
    (hZ₂ : Integrable Z₂ (changePointLaw μ f gBar k))
    (hle : ∀ B : Set (ℕ → 𝒳), MeasurableSet[obsFiltration 𝒳 (k - 1)] B →
      ∫ ω in B, Z₁ ω ∂changePointLaw μ f g k ≤ ∫ ω in B, Z₂ ω ∂changePointLaw μ f gBar k) :
    (changePointLaw μ f g k)[Z₁ | obsFiltration 𝒳 (k - 1)] ≤ᵐ[preChangeLaw μ f]
      (changePointLaw μ f gBar k)[Z₂ | obsFiltration 𝒳 (k - 1)] := by
  let m := obsFiltration 𝒳 (k - 1)
  have hm : m ≤ MeasurableSpace.pi := (obsFiltration 𝒳).le (k - 1)
  let P₀ := preChangeLaw μ f
  let Pg := changePointLaw μ f g k
  let Pbar := changePointLaw μ f gBar k
  let _ := isProbabilityMeasure_preChangeLaw (fun i ↦ (hf i).isDensity)
  let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hg i).isDensity) k
  let _ := isProbabilityMeasure_changePointLaw (fun i ↦ (hf i).isDensity)
    (fun i ↦ (hgBar i).isDensity) k
  have htrim_g : Pg.trim hm = P₀.trim hm :=
    trim_changePointLaw_obsFiltration (fun i ↦ (hf i).isDensity) (fun i ↦ (hg i).isDensity)
      (by omega)
  have htrim_bar : Pbar.trim hm = P₀.trim hm :=
    trim_changePointLaw_obsFiltration (fun i ↦ (hf i).isDensity) (fun i ↦ (hgBar i).isDensity)
      (by omega)
  let _ : IsFiniteMeasure (P₀.trim hm) :=
    ⟨by rw [trim_measurableSet_eq hm .univ]; exact measure_lt_top P₀ _⟩
  let _ : IsFiniteMeasure (Pg.trim hm) := by rw [htrim_g]; infer_instance
  let _ : IsFiniteMeasure (Pbar.trim hm) := by rw [htrim_bar]; infer_instance
  have hint₁ : Integrable (Pg[Z₁ | m]) (P₀.trim hm) := by
    rw [← htrim_g]
    exact integrable_condExp.trim hm stronglyMeasurable_condExp
  have hint₂ : Integrable (Pbar[Z₂ | m]) (P₀.trim hm) := by
    rw [← htrim_bar]
    exact integrable_condExp.trim hm stronglyMeasurable_condExp
  have hae_trim : Pg[Z₁ | m] ≤ᵐ[P₀.trim hm] Pbar[Z₂ | m] := by
    refine ae_le_of_forall_setIntegral_le hint₁ hint₂ fun B hB _ ↦ ?_
    calc ∫ ω in B, Pg[Z₁ | m] ω ∂P₀.trim hm
        = ∫ ω in B, Pg[Z₁ | m] ω ∂Pg.trim hm := by rw [htrim_g]
      _ = ∫ ω in B, Pg[Z₁ | m] ω ∂Pg := (setIntegral_trim hm stronglyMeasurable_condExp hB).symm
      _ = ∫ ω in B, Z₁ ω ∂Pg := setIntegral_condExp hm hZ₁ hB
      _ ≤ ∫ ω in B, Z₂ ω ∂Pbar := hle B hB
      _ = ∫ ω in B, Pbar[Z₂ | m] ω ∂Pbar := (setIntegral_condExp hm hZ₂ hB).symm
      _ = ∫ ω in B, Pbar[Z₂ | m] ω ∂Pbar.trim hm :=
            setIntegral_trim hm stronglyMeasurable_condExp hB
      _ = ∫ ω in B, Pbar[Z₂ | m] ω ∂P₀.trim hm := by rw [htrim_bar]
  have hbad_m : MeasurableSet[m] {ω | ¬ Pg[Z₁ | m] ω ≤ Pbar[Z₂ | m] ω} := by
    let _ : MeasurableSpace (ℕ → 𝒳) := m
    change MeasurableSet {ω | Pg[Z₁ | m] ω ≤ Pbar[Z₂ | m] ω}ᶜ
    exact (measurableSet_le stronglyMeasurable_condExp.measurable
      stronglyMeasurable_condExp.measurable).compl
  rw [EventuallyLE, ae_iff] at hae_trim ⊢
  rwa [trim_measurableSet_eq hm hbad_m] at hae_trim

/-- Almost-everywhere comparison of conditional post-change tail probabilities given
`obsFiltration 𝒳 (k - 1)`: for every `k ≥ 1` and `N : ℕ`, the conditional probability of
`(τBarStar - k) > N` under `g` is `preChangeLaw μ f`-almost everywhere bounded by that under
`gBar`. -/
theorem condProb_delay_gt_ae_le_lfl {μ : Measure 𝒳} {f gBar g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hgBar : ∀ i, IsPosDensity μ (gBar i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hdom : ∀ i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (g i))
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)))
    (A : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (changePointLaw μ f g k)[Set.indicator
        {ω | (N : ℕ∞) < periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)}
        (fun _ ↦ (1 : ℝ)) | obsFiltration 𝒳 (k - 1)] ≤ᵐ[preChangeLaw μ f]
      (changePointLaw μ f gBar k)[Set.indicator
        {ω | (N : ℕ∞) < periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)}
        (fun _ ↦ (1 : ℝ)) | obsFiltration 𝒳 (k - 1)] := by
  let D : Set (ℕ → 𝒳) := {ω | (N : ℕ∞) < periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)}
  have hτ := isObsStoppingTime_periodicShiryaevStoppingTime
    (fun i ↦ (hf i).measurable) (fun i ↦ (hgBar i).measurable) ρ A
  have hD : MeasurableSet D := by
    have heq : D = {ω | periodicShiryaevStoppingTime f gBar ρ A ω ≤ ((k + N : ℕ) : ℕ∞)}ᶜ :=
      Set.ext fun ω ↦ enat_lt_sub_iff_not_le_add _ k N
    rw [heq]
    exact (mSet_stop_le hτ (k + N)).compl
  refine ae_le_preChangeLaw_of_condExp_setIntegral_le hf hgBar hg hk
    ((integrable_const (1 : ℝ)).indicator hD) ((integrable_const (1 : ℝ)).indicator hD)
    fun B hB ↦ ?_
  rw [setIntegral_indicator hD, setIntegral_indicator hD, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (setMeasure_delay_gt_le_lfl hf hgBar hg hρ₀ hρ₁ hdom A hk N hB)

/-- Set-wise lower-Lebesgue post-change delay inequality on `obsFiltration 𝒳 (k - 1)`-events:
`∫⁻ ω in B, (τBarStar ω - k).toENNReal` is maximized at `gBar`. -/
theorem setLIntegral_delay_le_lfl {μ : Measure 𝒳} {f gBar g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hgBar : ∀ i, IsPosDensity μ (gBar i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hdom : ∀ i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (g i))
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)))
    (A : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k) {B : Set (ℕ → 𝒳)}
    (hB : MeasurableSet[obsFiltration 𝒳 (k - 1)] B) :
    ∫⁻ ω in B, (periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)).toENNReal
        ∂changePointLaw μ f g k ≤
      ∫⁻ ω in B, (periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)).toENNReal
        ∂changePointLaw μ f gBar k := by
  let τBarStar := periodicShiryaevStoppingTime f gBar ρ A
  have hτ := isObsStoppingTime_periodicShiryaevStoppingTime
    (fun i ↦ (hf i).measurable) (fun i ↦ (hgBar i).measurable) ρ A
  let D (N : ℕ) : Set (ℕ → 𝒳) := {ω | (N : ℕ∞) < τBarStar ω - (k : ℕ∞)}
  have hD (N : ℕ) : MeasurableSet (D N) := by
    have heq : D N = {ω | τBarStar ω ≤ ((k + N : ℕ) : ℕ∞)}ᶜ :=
      Set.ext fun ω ↦ enat_lt_sub_iff_not_le_add _ k N
    rw [heq]
    exact (mSet_stop_le hτ (k + N)).compl
  have hlayer (Q : Measure (ℕ → 𝒳)) :
      ∫⁻ ω in B, (τBarStar ω - (k : ℕ∞)).toENNReal ∂Q = ∑' N : ℕ, Q (B ∩ D N) := by
    have hfun (ω : ℕ → 𝒳) : (τBarStar ω - (k : ℕ∞)).toENNReal =
        ∑' N : ℕ, (D N).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω := by
      rw [← tsum_indicator_gt_eq_toENNReal]
      refine tsum_congr fun N ↦ ?_
      by_cases h : (N : ℕ∞) < τBarStar ω - (k : ℕ∞)
      · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    rw [lintegral_congr hfun,
      lintegral_tsum fun N ↦ (measurable_one.indicator (hD N)).aemeasurable]
    refine tsum_congr fun N ↦ ?_
    rw [lintegral_indicator_one (hD N), Measure.restrict_apply (hD N), Set.inter_comm]
  rw [hlayer, hlayer]
  exact tsum_le_tsum fun N ↦ setMeasure_delay_gt_le_lfl hf hgBar hg hρ₀ hρ₁ hdom A hk N hB

/-- Unconditional post-change delay inequality at change point `k ≥ 1`:
`∫⁻ ω, (τBarStar ω - k).toENNReal` under `changePointLaw μ f g k` is bounded above by that under
`changePointLaw μ f gBar k`. -/
theorem lintegral_delay_le_lfl {μ : Measure 𝒳} {f gBar g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hgBar : ∀ i, IsPosDensity μ (gBar i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hdom : ∀ i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (g i))
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)))
    (A : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ω, (periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)).toENNReal
        ∂changePointLaw μ f g k ≤
      ∫⁻ ω, (periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)).toENNReal
        ∂changePointLaw μ f gBar k := by
  simpa using setLIntegral_delay_le_lfl hf hgBar hg hρ₀ hρ₁ hdom A hk MeasurableSet.univ

/-- Real-valued conditional expected post-change delay
`\mathrm{E}[(\tau - k)^+ \mid \mathcal{F}_{k - 1}]` under trajectory measure `P`. -/
noncomputable def condExpectedDelay (P : Measure (ℕ → 𝒳)) (k : ℕ) (τ : (ℕ → 𝒳) → ℕ∞) :
    (ℕ → 𝒳) → ℝ :=
  P[fun ω ↦ ((τ ω - (k : ℕ∞)).toENNReal).toReal | obsFiltration 𝒳 (k - 1)]

/-- Definitional unfolding of `condExpectedDelay`. -/
theorem condExpectedDelay_def (P : Measure (ℕ → 𝒳)) (k : ℕ) (τ : (ℕ → 𝒳) → ℕ∞) :
    condExpectedDelay P k τ =
      P[fun ω ↦ ((τ ω - (k : ℕ∞)).toENNReal).toReal | obsFiltration 𝒳 (k - 1)] := rfl

/-- Almost-everywhere dominance of the conditional expected post-change delay under the least
favorable law `gBar` whenever the LFL post-change delay at `k ≥ 1` has finite expectation. -/
theorem condDelay_ae_le_lfl {μ : Measure 𝒳} {f gBar g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hgBar : ∀ i, IsPosDensity μ (gBar i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hdom : ∀ i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (g i))
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)))
    (A : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hfin : ∫⁻ ω, (periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)).toENNReal
      ∂changePointLaw μ f gBar k ≠ ⊤) :
    condExpectedDelay (changePointLaw μ f g k) k (periodicShiryaevStoppingTime f gBar ρ A)
      ≤ᵐ[preChangeLaw μ f]
    condExpectedDelay (changePointLaw μ f gBar k) k (periodicShiryaevStoppingTime f gBar ρ A) := by
  let τBarStar := periodicShiryaevStoppingTime f gBar ρ A
  have hτ := isObsStoppingTime_periodicShiryaevStoppingTime
    (fun i ↦ (hf i).measurable) (fun i ↦ (hgBar i).measurable) ρ A
  let D (N : ℕ) : Set (ℕ → 𝒳) := {ω | (N : ℕ∞) < τBarStar ω - (k : ℕ∞)}
  have hD (N : ℕ) : MeasurableSet (D N) := by
    have heq : D N = {ω | τBarStar ω ≤ ((k + N : ℕ) : ℕ∞)}ᶜ :=
      Set.ext fun ω ↦ enat_lt_sub_iff_not_le_add _ k N
    rw [heq]
    exact (mSet_stop_le hτ (k + N)).compl
  let Ze : (ℕ → 𝒳) → ℝ≥0∞ := fun ω ↦ (τBarStar ω - (k : ℕ∞)).toENNReal
  have hZe_meas : Measurable Ze := by
    have hZe_eq : Ze = fun ω ↦ ∑' N : ℕ, (D N).indicator (1 : (ℕ → 𝒳) → ℝ≥0∞) ω := by
      ext ω
      dsimp only [Ze]
      rw [← tsum_indicator_gt_eq_toENNReal]
      refine tsum_congr fun N ↦ ?_
      by_cases h : (N : ℕ∞) < τBarStar ω - (k : ℕ∞)
      · rw [ite_eq_left h, Set.indicator_of_mem h, Pi.one_apply]
      · rw [ite_eq_right h, Set.indicator_of_notMem h]
    rw [hZe_eq]
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun _ ↦ Finset.measurable_fun_sum _ fun N _ ↦
      measurable_one.indicator (hD N)
  let Z : (ℕ → 𝒳) → ℝ := fun ω ↦ (Ze ω).toReal
  have hZ_meas : Measurable Z := hZe_meas.ennreal_toReal
  have hfin_g : ∫⁻ ω, Ze ω ∂changePointLaw μ f g k ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (lintegral_delay_le_lfl hf hgBar hg hρ₀ hρ₁ hdom A hk)
  have hint_of_fin {Q : Measure (ℕ → 𝒳)} (hQ : ∫⁻ ω, Ze ω ∂Q ≠ ⊤) :
      Integrable Z Q ∧ ∀ {B : Set (ℕ → 𝒳)}, MeasurableSet B →
        ∫ ω in B, Z ω ∂Q = (∫⁻ ω in B, Ze ω ∂Q).toReal := by
    have hae_lt : ∀ᵐ ω ∂Q, Ze ω < ⊤ := ae_lt_top hZe_meas hQ
    have hae_ofReal : (fun ω ↦ ENNReal.ofReal (Z ω)) =ᵐ[Q] Ze := by
      filter_upwards [hae_lt] with ω hω using ENNReal.ofReal_toReal hω.ne
    have hint : Integrable Z Q := by
      refine ⟨hZ_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
        lintegral_congr_ae hae_ofReal]
      exact hQ.lt_top
    refine ⟨hint, fun {B} _ ↦ ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
      hZ_meas.aestronglyMeasurable.restrict,
      lintegral_congr_ae (ae_restrict_of_ae hae_ofReal)]
  obtain ⟨hint_g, hset_g⟩ := hint_of_fin hfin_g
  obtain ⟨hint_bar, hset_bar⟩ := hint_of_fin hfin
  rw [condExpectedDelay_def, condExpectedDelay_def]
  refine ae_le_preChangeLaw_of_condExp_setIntegral_le hf hgBar hg hk hint_g hint_bar fun B hB ↦ ?_
  have hB_meas : MeasurableSet B := ((obsFiltration 𝒳).le (k - 1)) _ hB
  rw [hset_g hB_meas, hset_bar hB_meas]
  have hB_bar_ne_top : ∫⁻ ω in B, Ze ω ∂changePointLaw μ f gBar k ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral B Ze)
  exact ENNReal.toReal_mono hB_bar_ne_top
    (setLIntegral_delay_le_lfl hf hgBar hg hρ₀ hρ₁ hdom A hk hB)

/-- First-order stochastic dominance of the conditional expected post-change delay random variable
`\mathrm{E}_k^{\bar{G}}[(\bar{\tau}^* - k)^+ \mid \mathcal{F}_{k - 1}] \succ
\mathrm{E}_k^G[(\bar{\tau}^* - k)^+ \mid \mathcal{F}_{k - 1}]`. -/
theorem stochasticallyDominatesLaw_condDelay_lfl {μ : Measure 𝒳} {f gBar g : Fin T → 𝒳 → ℝ}
    {ρ : ℝ} (hf : ∀ i, IsPosDensity μ (f i)) (hgBar : ∀ i, IsPosDensity μ (gBar i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hdom : ∀ i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (g i))
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)))
    (A : Fin T → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (hfin : ∫⁻ ω, (periodicShiryaevStoppingTime f gBar ρ A ω - (k : ℕ∞)).toENNReal
      ∂changePointLaw μ f gBar k ≠ ⊤) :
    StochasticallyDominatesLaw
      ((changePointLaw μ f gBar k).map
        (condExpectedDelay (changePointLaw μ f gBar k) k
          (periodicShiryaevStoppingTime f gBar ρ A)))
      ((changePointLaw μ f g k).map
        (condExpectedDelay (changePointLaw μ f g k) k
          (periodicShiryaevStoppingTime f gBar ρ A))) := by
  let τBarStar := periodicShiryaevStoppingTime f gBar ρ A
  let Y₁ := condExpectedDelay (changePointLaw μ f g k) k τBarStar
  let Y₂ := condExpectedDelay (changePointLaw μ f gBar k) k τBarStar
  have hm₁_obs : Measurable[obsFiltration 𝒳 (k - 1)] Y₁ := stronglyMeasurable_condExp.measurable
  have hm₂_obs : Measurable[obsFiltration 𝒳 (k - 1)] Y₂ := stronglyMeasurable_condExp.measurable
  have hm₁ : Measurable Y₁ := hm₁_obs.mono ((obsFiltration 𝒳).le (k - 1)) le_rfl
  have hm₂ : Measurable Y₂ := hm₂_obs.mono ((obsFiltration 𝒳).le (k - 1)) le_rfl
  have hae := condDelay_ae_le_lfl hf hgBar hg hρ₀ hρ₁ hdom A hk hfin
  intro t
  rw [Measure.map_apply hm₁ measurableSet_Ici, Measure.map_apply hm₂ measurableSet_Ici,
    changePointLaw_apply_of_obsFiltration (fun i ↦ (hf i).isDensity) (fun i ↦ (hg i).isDensity)
      (by omega) (hm₁_obs measurableSet_Ici),
    changePointLaw_apply_of_obsFiltration (fun i ↦ (hf i).isDensity) (fun i ↦ (hgBar i).isDensity)
      (by omega) (hm₂_obs measurableSet_Ici)]
  refine measure_mono_ae ?_
  filter_upwards [hae] with ω hω htω using le_trans htω hω

/-- Averaging over any change-point prior `π : ℕ → ℝ`, the unconditional average detection delay
of `periodicShiryaevStoppingTime f gBar ρ A` under `g` is bounded above by that under `gBar`. -/
theorem avgDetectionDelay_le_lfl {μ : Measure 𝒳} {f gBar g : Fin T → 𝒳 → ℝ} {ρ : ℝ}
    (hf : ∀ i, IsPosDensity μ (f i)) (hgBar : ∀ i, IsPosDensity μ (gBar i))
    (hg : ∀ i, IsPosDensity μ (g i)) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hdom : ∀ i, StochasticallyDominatesLaw
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (g i))
      (pushforwardDensityLaw μ (fun x ↦ Real.log (gBar i x / f i x)) (gBar i)))
    (π : ℕ → ℝ) (A : Fin T → ℝ) :
    avgDetectionDelay μ f g π (periodicShiryaevStoppingTime f gBar ρ A) ≤
      avgDetectionDelay μ f gBar π (periodicShiryaevStoppingTime f gBar ρ A) := by
  rw [avgDetectionDelay_eq_tsum, avgDetectionDelay_eq_tsum]
  exact tsum_le_tsum fun j ↦
    mul_le_mul_right (lintegral_delay_le_lfl hf hgBar hg hρ₀ hρ₁ hdom A (Nat.succ_pos j)) _

/-- When `fam` is stochastically bounded by `gBar`, the worst-case average detection delay of
`periodicShiryaevStoppingTime f gBar ρ A` over `{G | ∀ i, G i ∈ fam i}` is attained at `gBar`. -/
theorem iSup_avgDetectionDelay_eq_lfl {μ : Measure 𝒳} {f gBar : Fin T → 𝒳 → ℝ}
    {fam : Fin T → Set (𝒳 → ℝ)} {ρ : ℝ} (hf : ∀ i, IsPosDensity μ (f i))
    (hfam : ∀ i, ∀ g ∈ fam i, IsPosDensity μ g) (hbdd : IsStochasticallyBoundedBy μ f fam gBar)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {π : ℕ → ℝ} {A : Fin T → ℝ} :
    (⨆ (G : Fin T → 𝒳 → ℝ) (_ : ∀ i, G i ∈ fam i),
        avgDetectionDelay μ f G π (periodicShiryaevStoppingTime f gBar ρ A)) =
      avgDetectionDelay μ f gBar π (periodicShiryaevStoppingTime f gBar ρ A) := by
  refine le_antisymm ?_
    (le_iSup₂ (f := fun (G : Fin T → 𝒳 → ℝ) (_ : ∀ i, G i ∈ fam i) ↦
      avgDetectionDelay μ f G π (periodicShiryaevStoppingTime f gBar ρ A)) gBar hbdd.mem)
  exact iSup₂_le fun G hG ↦ avgDetectionDelay_le_lfl hf (fun i ↦ hfam i _ (hbdd.mem i))
    (fun i ↦ hfam i _ (hG i)) hρ₀ hρ₁ (fun i ↦ hbdd.stochasticallyDominatesLaw i (hG i)) π A

end LFLDelayDominance

/-! ### Exact minimax optimality of the LFL periodic-threshold Shiryaev rule -/

section RobustMinimaxOptimality

variable {T : ℕ} [NeZero T] {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Minimax optimality of the periodic-threshold Shiryaev stopping rule designed using a least
favorable law `gBar`: when `fam` is stochastically bounded by `gBar`, the change point follows
`geomPrior ρ` (`0 < ρ < 1`), and `periodicShiryaevStoppingTime f gBar ρ A` minimizes the relaxed
Bayesian Shiryaev risk for `gBar` while achieving false alarm probability `ENNReal.ofReal α`, it
belongs to `falseAlarmClass μ f (geomPrior ρ) α` and minimizes the worst-case average detection
delay over `fam` across all stopping times in `falseAlarmClass μ f (geomPrior ρ) α` (holding on
any measurable space without needing topological continuity of likelihood ratios or `α ∈ [0, 1]`).
-/
theorem robust_periodicShiryaev_minimax_optimal {μ : Measure 𝒳} {f gBar : Fin T → 𝒳 → ℝ}
    {fam : Fin T → Set (𝒳 → ℝ)} {ρ α : ℝ} {A : Fin T → ℝ}
    (hf : ∀ i, IsPosDensity μ (f i))
    (hfam : ∀ i, ∀ g ∈ fam i, IsPosDensity μ g)
    (hbdd : IsStochasticallyBoundedBy μ f fam gBar)
    (hfa : falseAlarmProb μ f (geomPrior ρ) (periodicShiryaevStoppingTime f gBar ρ A) =
      ENNReal.ofReal α)
    (hopt_lfl : ∃ lam > 0, ∀ τ, IsObsStoppingTime τ →
      bayesianShiryaevRisk μ f gBar (geomPrior ρ) lam
        (periodicShiryaevStoppingTime f gBar ρ A) ≤
      bayesianShiryaevRisk μ f gBar (geomPrior ρ) lam τ)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    periodicShiryaevStoppingTime f gBar ρ A ∈ falseAlarmClass μ f (geomPrior ρ) α ∧
      ∀ τ ∈ falseAlarmClass μ f (geomPrior ρ) α,
        (⨆ (G : Fin T → 𝒳 → ℝ) (_ : ∀ i, G i ∈ fam i),
            avgDetectionDelay μ f G (geomPrior ρ)
              (periodicShiryaevStoppingTime f gBar ρ A)) ≤
          (⨆ (G : Fin T → 𝒳 → ℝ) (_ : ∀ i, G i ∈ fam i),
            avgDetectionDelay μ f G (geomPrior ρ) τ) := by
  have hgBar : ∀ i, IsPosDensity μ (gBar i) := fun i ↦ hfam i (gBar i) (hbdd.mem i)
  have hτStar := isObsStoppingTime_periodicShiryaevStoppingTime
    (fun i ↦ (hf i).measurable) (fun i ↦ (hgBar i).measurable) ρ A
  obtain ⟨lam, _, hopt⟩ := hopt_lfl
  obtain ⟨hmem_fa, hmin_lfl⟩ := optimal_constrained_of_optimal_relaxed hτStar hopt hfa
  refine ⟨hmem_fa, fun τ hτ ↦ ?_⟩
  rw [iSup_avgDetectionDelay_eq_lfl hf hfam hbdd hρ₀ hρ₁]
  exact (hmin_lfl τ hτ).trans
    (le_iSup₂ (f := fun (G : Fin T → 𝒳 → ℝ) (_ : ∀ i, G i ∈ fam i) ↦
      avgDetectionDelay μ f G (geomPrior ρ) τ) gBar hbdd.mem)

/-- Combined existence and minimax optimality of periodic thresholds for robust quickest change
detection: for any false-alarm multiplier `lam > 0`, there exist nonnegative periodic thresholds
`A : Fin T → ℝ` and an achieved false alarm level `α ∈ [0, 1]` at which
`periodicShiryaevStoppingTime f gBar ρ A` is minimax optimal over
`falseAlarmClass μ f (geomPrior ρ) α`. -/
theorem exists_robust_periodicShiryaev_minimax_optimal {μ : Measure 𝒳} {f gBar : Fin T → 𝒳 → ℝ}
    {fam : Fin T → Set (𝒳 → ℝ)} {ρ lam : ℝ}
    (hf : ∀ i, IsPosDensity μ (f i))
    (hfam : ∀ i, ∀ g ∈ fam i, IsPosDensity μ g)
    (hbdd : IsStochasticallyBoundedBy μ f fam gBar)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hlam : 0 < lam) :
    ∃ (A : Fin T → ℝ) (α : ℝ),
      (∀ i, 0 ≤ A i) ∧
      α ∈ Icc (0 : ℝ) 1 ∧
      falseAlarmProb μ f (geomPrior ρ) (periodicShiryaevStoppingTime f gBar ρ A) =
        ENNReal.ofReal α ∧
      (∀ τ, IsObsStoppingTime τ →
        bayesianShiryaevRisk μ f gBar (geomPrior ρ) lam
          (periodicShiryaevStoppingTime f gBar ρ A) ≤
        bayesianShiryaevRisk μ f gBar (geomPrior ρ) lam τ) ∧
      periodicShiryaevStoppingTime f gBar ρ A ∈ falseAlarmClass μ f (geomPrior ρ) α ∧
      ∀ τ ∈ falseAlarmClass μ f (geomPrior ρ) α,
        (⨆ (G : Fin T → 𝒳 → ℝ) (_ : ∀ i, G i ∈ fam i),
            avgDetectionDelay μ f G (geomPrior ρ)
              (periodicShiryaevStoppingTime f gBar ρ A)) ≤
          (⨆ (G : Fin T → 𝒳 → ℝ) (_ : ∀ i, G i ∈ fam i),
            avgDetectionDelay μ f G (geomPrior ρ) τ) := by
  have hgBar : ∀ i, IsPosDensity μ (gBar i) := fun i ↦ hfam i (gBar i) (hbdd.mem i)
  obtain ⟨A, hA_nn, hτStar, _, hopt⟩ :=
    exists_periodicThresholds_optimal hf hgBar hρ₀ hρ₁ hlam
  let _ := isProbabilityMeasure_jointChangePointLaw (isChangePrior_geomPrior hρ₀ hρ₁)
    (fun i ↦ (hf i).isDensity) (fun i ↦ (hgBar i).isDensity)
  let pfa := falseAlarmProb μ f (geomPrior ρ) (periodicShiryaevStoppingTime f gBar ρ A)
  have hpfa_le : pfa ≤ 1 := by
    rw [show pfa = falseAlarmProbWith μ f gBar (geomPrior ρ)
        (periodicShiryaevStoppingTime f gBar ρ A) from
      (falseAlarmProbWith_eq_falseAlarmProb hτStar (fun i ↦ (hf i).isDensity)
        (fun i ↦ (hgBar i).isDensity)).symm, falseAlarmProbWith_def]
    exact prob_le_one
  have hpfa_top : pfa ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hpfa_le
  let α : ℝ := pfa.toReal
  have hα_mem : α ∈ Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hpfa_le)⟩
  have hfa : pfa = ENNReal.ofReal α := (ENNReal.ofReal_toReal hpfa_top).symm
  obtain ⟨hmem_fa, hminmax⟩ :=
    robust_periodicShiryaev_minimax_optimal hf hfam hbdd hfa ⟨lam, hlam, hopt⟩ hρ₀ hρ₁
  exact ⟨A, α, hA_nn, hα_mem, hfa, hopt, hmem_fa, hminmax⟩

end RobustMinimaxOptimality

/-! ### Shifted-mean Gaussian least favorable laws and `T = 100` rectangular-waveform model -/

section GaussianShiftLFL

private lemma isPosDensity_gaussian {m : ℝ} {v : ℝ≥0} (hv : 0 < v) :
    IsPosDensity volume (gaussianPDFReal m v) :=
  ⟨measurable_gaussianPDFReal m v, fun x ↦ gaussianPDFReal_pos m v x hv.ne',
    lintegral_gaussianPDFReal_eq_one m hv.ne'⟩

private lemma densityMeasure_gaussian (m : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    densityMeasure volume (gaussianPDFReal m v) = gaussianReal m v := by
  rw [densityMeasure_def, gaussianReal_of_var_ne_zero m hv.ne', gaussianPDF_def]

private lemma gaussianPDFReal_div_eq (m₂ m₁ : ℝ) {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal m₂ v x / gaussianPDFReal m₁ v x =
      Real.exp ((-(x - m₂) ^ 2 / (2 * (v : ℝ))) - (-(x - m₁) ^ 2 / (2 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hsq : 0 < √(2 * Real.pi * (v : ℝ)) := by positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_def,
    mul_div_mul_left _ _ (inv_pos.mpr hsq).ne', ← Real.exp_sub]

/-- Periodic post-change Gaussian uncertainty family at slot `i : Fin T` consisting of all
Gaussian densities `N(m, v)` with mean `m ≥ μ₀ i + Δ`. -/
def gaussianShiftFamily {T : ℕ} (μ₀ : Fin T → ℝ) (v : ℝ≥0) (Δ : ℝ) (i : Fin T) :
    Set (ℝ → ℝ) :=
  {g | ∃ m : ℝ, μ₀ i + Δ ≤ m ∧ g = gaussianPDFReal m v}

/-- Definitional unfolding of `gaussianShiftFamily`. -/
theorem gaussianShiftFamily_def {T : ℕ} (μ₀ : Fin T → ℝ) (v : ℝ≥0) (Δ : ℝ) (i : Fin T) :
    gaussianShiftFamily μ₀ v Δ i =
      {g | ∃ m : ℝ, μ₀ i + Δ ≤ m ∧ g = gaussianPDFReal m v} := rfl

/-- Membership characterization for `gaussianShiftFamily`. -/
@[simp, grind =]
theorem mem_gaussianShiftFamily_iff {T : ℕ} {μ₀ : Fin T → ℝ} {v : ℝ≥0} {Δ : ℝ} {i : Fin T}
    {g : ℝ → ℝ} :
    g ∈ gaussianShiftFamily μ₀ v Δ i ↔
      ∃ m : ℝ, μ₀ i + Δ ≤ m ∧ g = gaussianPDFReal m v := Iff.rfl

/-- Every density in `gaussianShiftFamily μ₀ v Δ i` with `0 < v` is a strictly positive Lebesgue
probability density on `ℝ`. -/
theorem isPosDensity_of_mem_gaussianShiftFamily {T : ℕ} {μ₀ : Fin T → ℝ} {v : ℝ≥0}
    (hv : 0 < v) {Δ : ℝ} {i : Fin T} {g : ℝ → ℝ} (hg : g ∈ gaussianShiftFamily μ₀ v Δ i) :
    IsPosDensity volume g := by
  rcases hg with ⟨m, _, rfl⟩
  exact isPosDensity_gaussian hv

/-- Every density in `gaussianShiftFamily μ₀ v Δ i` with `0 < v` has a continuous likelihood ratio
with respect to `gaussianPDFReal (μ₀ i) v`. -/
theorem continuous_div_of_mem_gaussianShiftFamily {T : ℕ} {μ₀ : Fin T → ℝ} {v : ℝ≥0}
    (hv : 0 < v) {Δ : ℝ} {i : Fin T} {g : ℝ → ℝ} (hg : g ∈ gaussianShiftFamily μ₀ v Δ i) :
    Continuous (fun x : ℝ ↦ g x / gaussianPDFReal (μ₀ i) v x) := by
  rcases hg with ⟨m, _, rfl⟩
  have heq : (fun x : ℝ ↦ gaussianPDFReal m v x / gaussianPDFReal (μ₀ i) v x) =
      fun x : ℝ ↦ Real.exp ((-(x - m) ^ 2 / (2 * (v : ℝ))) -
        (-(x - μ₀ i) ^ 2 / (2 * (v : ℝ)))) :=
    funext (gaussianPDFReal_div_eq m (μ₀ i) hv)
  rw [heq]
  fun_prop

/-- For any `T`-periodic pre-change mean profile `μ₀ : Fin T → ℝ`, positive variance `0 < v`, and
positive minimum mean shift `0 < Δ`, `gaussianShiftFamily μ₀ v Δ` is stochastically bounded by the
boundary Gaussian family `i ↦ gaussianPDFReal (μ₀ i + Δ) v`. -/
theorem isStochasticallyBoundedBy_gaussianShiftFamily {T : ℕ} (μ₀ : Fin T → ℝ)
    {v : ℝ≥0} (hv : 0 < v) {Δ : ℝ} (hΔ : 0 < Δ) :
    IsStochasticallyBoundedBy volume (fun i ↦ gaussianPDFReal (μ₀ i) v)
      (gaussianShiftFamily μ₀ v Δ) (fun i ↦ gaussianPDFReal (μ₀ i + Δ) v) := by
  refine ⟨fun i ↦ ⟨μ₀ i + Δ, le_rfl, rfl⟩, fun i g hg t ↦ ?_⟩
  rcases hg with ⟨m, hm, rfl⟩
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  let φ : ℝ → ℝ := fun x ↦ Real.log (gaussianPDFReal (μ₀ i + Δ) v x / gaussianPDFReal (μ₀ i) v x)
  have hφ_eq (x : ℝ) : φ x = (Δ / (v : ℝ)) * (x - μ₀ i) - Δ ^ 2 / (2 * (v : ℝ)) := by
    dsimp only [φ]
    rw [gaussianPDFReal_div_eq (μ₀ i + Δ) (μ₀ i) hv x, Real.log_exp]
    field_simp [hv_pos.ne']
    ring
  have hφ_meas : Measurable φ := by
    rw [show φ = fun x ↦ (Δ / (v : ℝ)) * (x - μ₀ i) - Δ ^ 2 / (2 * (v : ℝ)) from funext hφ_eq]
    fun_prop
  have hφ_mono : Monotone φ := by
    intro x₁ x₂ hx
    rw [hφ_eq x₁, hφ_eq x₂]
    have hc : 0 ≤ Δ / (v : ℝ) := div_nonneg hΔ.le hv_pos.le
    nlinarith
  set δ : ℝ := m - (μ₀ i + Δ)
  have hδ : 0 ≤ δ := sub_nonneg.mpr hm
  have hshift : (gaussianReal (μ₀ i + Δ) v).map (· + δ) = gaussianReal m v := by
    rw [gaussianReal_map_add_const, show μ₀ i + Δ + δ = m by dsimp only [δ]; ring]
  rw [pushforwardDensityLaw_apply volume hφ_meas _ measurableSet_Ici,
    pushforwardDensityLaw_apply volume hφ_meas _ measurableSet_Ici,
    densityMeasure_gaussian (μ₀ i + Δ) hv, densityMeasure_gaussian m hv, ← hshift,
    Measure.map_apply (by fun_prop) (hφ_meas measurableSet_Ici)]
  refine measure_mono fun x hx ↦ ?_
  simp only [mem_preimage, mem_Ici] at hx ⊢
  exact hx.trans (hφ_mono (by linarith))

/-- Pre-change `100`-periodic rectangular waveform alternating between `+1` on slots `0..49` and
`-1` on slots `50..99`. -/
def rectangularPreMean (i : Fin 100) : ℝ :=
  if i.1 < 50 then 1 else -1

/-- Definitional unfolding of `rectangularPreMean`. -/
theorem rectangularPreMean_def (i : Fin 100) :
    rectangularPreMean i = if i.1 < 50 then 1 else -1 := rfl

/-- On the first half-period `i.1 < 50`, `rectangularPreMean i = 1`. -/
@[simp, grind =]
theorem rectangularPreMean_of_lt {i : Fin 100} (hi : i.1 < 50) :
    rectangularPreMean i = 1 := ite_eq_left hi

/-- On the second half-period `50 ≤ i.1`, `rectangularPreMean i = -1`. -/
@[simp, grind =]
theorem rectangularPreMean_of_ge {i : Fin 100} (hi : 50 ≤ i.1) :
    rectangularPreMean i = -1 := ite_eq_right (not_lt.mpr hi)

/-- Common Gaussian observation noise variance `σ² = 1 / 100 = 0.01` in `ℝ≥0`. -/
noncomputable def rectangularGaussianVar : ℝ≥0 := (1 : ℝ≥0) / 100

/-- Definitional unfolding of `rectangularGaussianVar`. -/
theorem rectangularGaussianVar_def : rectangularGaussianVar = (1 : ℝ≥0) / 100 := rfl

/-- Pre-change `100`-periodic Gaussian density family `N(rectangularPreMean i, 0.01)`. -/
noncomputable def rectangularPreDensity (i : Fin 100) : ℝ → ℝ :=
  gaussianPDFReal (rectangularPreMean i) rectangularGaussianVar

/-- Definitional unfolding of `rectangularPreDensity`. -/
theorem rectangularPreDensity_def (i : Fin 100) :
    rectangularPreDensity i = gaussianPDFReal (rectangularPreMean i) rectangularGaussianVar := rfl

/-- Least favorable `100`-periodic Gaussian density family
`N(rectangularPreMean i + 1 / 10, 0.01)` for the minimum `+0.1` shift (`+1.1 / -0.9`). -/
noncomputable def rectangularLFLDensity (i : Fin 100) : ℝ → ℝ :=
  gaussianPDFReal (rectangularPreMean i + 1 / 10) rectangularGaussianVar

/-- Definitional unfolding of `rectangularLFLDensity`. -/
theorem rectangularLFLDensity_def (i : Fin 100) :
    rectangularLFLDensity i =
      gaussianPDFReal (rectangularPreMean i + 1 / 10) rectangularGaussianVar := rfl

/-- Post-change `100`-periodic Gaussian uncertainty family with upward mean shift at least
`1 / 10 = 0.1` in every slot. -/
noncomputable def rectangularPostFamily : Fin 100 → Set (ℝ → ℝ) :=
  gaussianShiftFamily rectangularPreMean rectangularGaussianVar (1 / 10)

/-- Definitional unfolding of `rectangularPostFamily`. -/
theorem rectangularPostFamily_def :
    rectangularPostFamily =
      gaussianShiftFamily rectangularPreMean rectangularGaussianVar (1 / 10) := rfl

/-- True post-change `100`-periodic Gaussian density family
`N(rectangularPreMean i + 4 / 5, 0.01)` switching between `+1.8` (`9 / 5`) and `-0.2` (`-1 / 5`). -/
noncomputable def rectangularTruePostDensity (i : Fin 100) : ℝ → ℝ :=
  gaussianPDFReal (rectangularPreMean i + 4 / 5) rectangularGaussianVar

/-- Definitional unfolding of `rectangularTruePostDensity`. -/
theorem rectangularTruePostDensity_def (i : Fin 100) :
    rectangularTruePostDensity i =
      gaussianPDFReal (rectangularPreMean i + 4 / 5) rectangularGaussianVar := rfl

/-- The true post-change `+1.8 / -0.2` rectangular Gaussian density family belongs slotwise to
`rectangularPostFamily`. -/
theorem rectangularTruePostDensity_mem_rectangularPostFamily (i : Fin 100) :
    rectangularTruePostDensity i ∈ rectangularPostFamily i :=
  ⟨rectangularPreMean i + 4 / 5, by linarith, rfl⟩

/-- Joint verification of all standing and theorem hypotheses together with minimax optimality on
the `T = 100` rectangular-waveform Gaussian model (`±1` pre-change mean, `σ² = 0.01`, minimum shift
`Δ = 0.1`, true `+1.8 / -0.2` post-change shift `4 / 5`, and geometric prior `ρ = 0.01`). -/
theorem rectangularGaussian_robust_minimax_optimal :
    (∀ i : Fin 100, IsPosDensity volume (rectangularPreDensity i)) ∧
      (∀ i : Fin 100, ∀ g ∈ rectangularPostFamily i, IsPosDensity volume g) ∧
      (∀ i : Fin 100, ∀ g ∈ rectangularPostFamily i,
        Continuous (fun x : ℝ ↦ g x / rectangularPreDensity i x)) ∧
      IsStochasticallyBoundedBy volume rectangularPreDensity rectangularPostFamily
        rectangularLFLDensity ∧
      (∀ i : Fin 100, rectangularTruePostDensity i ∈ rectangularPostFamily i) ∧
      (∀ i : Fin 100, rectangularLFLDensity i ≠ rectangularPreDensity i) ∧
      IsChangePrior (geomPrior (1 / 100 : ℝ)) ∧
      ∀ lam : ℝ, 0 < lam →
        ∃ (A : Fin 100 → ℝ) (α : ℝ),
          (∀ i, 0 ≤ A i) ∧
          α ∈ Icc (0 : ℝ) 1 ∧
          falseAlarmProb volume rectangularPreDensity (geomPrior (1 / 100))
            (periodicShiryaevStoppingTime rectangularPreDensity rectangularLFLDensity
              (1 / 100) A) = ENNReal.ofReal α ∧
          periodicShiryaevStoppingTime rectangularPreDensity rectangularLFLDensity (1 / 100) A ∈
            falseAlarmClass volume rectangularPreDensity (geomPrior (1 / 100)) α ∧
          (∀ τ ∈ falseAlarmClass volume rectangularPreDensity (geomPrior (1 / 100)) α,
            (⨆ (G : Fin 100 → ℝ → ℝ) (_ : ∀ i, G i ∈ rectangularPostFamily i),
                avgDetectionDelay volume rectangularPreDensity G (geomPrior (1 / 100))
                  (periodicShiryaevStoppingTime rectangularPreDensity rectangularLFLDensity
                    (1 / 100) A)) ≤
              (⨆ (G : Fin 100 → ℝ → ℝ) (_ : ∀ i, G i ∈ rectangularPostFamily i),
                avgDetectionDelay volume rectangularPreDensity G (geomPrior (1 / 100)) τ)) ∧
          avgDetectionDelay volume rectangularPreDensity rectangularTruePostDensity
              (geomPrior (1 / 100))
              (periodicShiryaevStoppingTime rectangularPreDensity rectangularLFLDensity
                (1 / 100) A) ≤
            avgDetectionDelay volume rectangularPreDensity rectangularLFLDensity
              (geomPrior (1 / 100))
              (periodicShiryaevStoppingTime rectangularPreDensity rectangularLFLDensity
                (1 / 100) A) := by
  have hv : 0 < rectangularGaussianVar := by rw [rectangularGaussianVar_def]; norm_num
  have hΔ : (0 : ℝ) < 1 / 10 := by norm_num
  have hρ₀ : (0 : ℝ) < 1 / 100 := by norm_num
  have hρ₁ : (1 / 100 : ℝ) < 1 := by norm_num
  have hf : ∀ i : Fin 100, IsPosDensity volume (rectangularPreDensity i) :=
    fun _ ↦ isPosDensity_gaussian hv
  have hfam : ∀ i : Fin 100, ∀ g ∈ rectangularPostFamily i, IsPosDensity volume g :=
    fun _ _ hg ↦ isPosDensity_of_mem_gaussianShiftFamily hv hg
  have hcont : ∀ i : Fin 100, ∀ g ∈ rectangularPostFamily i,
      Continuous (fun x : ℝ ↦ g x / rectangularPreDensity i x) :=
    fun _ _ hg ↦ continuous_div_of_mem_gaussianShiftFamily hv hg
  have hbdd : IsStochasticallyBoundedBy volume rectangularPreDensity rectangularPostFamily
      rectangularLFLDensity :=
    isStochasticallyBoundedBy_gaussianShiftFamily rectangularPreMean hv hΔ
  have htrue : ∀ i : Fin 100, rectangularTruePostDensity i ∈ rectangularPostFamily i :=
    rectangularTruePostDensity_mem_rectangularPostFamily
  have hne : ∀ i : Fin 100, rectangularLFLDensity i ≠ rectangularPreDensity i := by
    intro i heq
    have hval := congrFun heq (rectangularPreMean i)
    have hdiv : rectangularLFLDensity i (rectangularPreMean i) /
        rectangularPreDensity i (rectangularPreMean i) = 1 :=
      div_self ((hf i).pos _).ne' ▸ congrArg (· / rectangularPreDensity i (rectangularPreMean i))
        hval
    rw [rectangularLFLDensity_def, rectangularPreDensity_def,
      gaussianPDFReal_div_eq _ _ hv, rectangularGaussianVar_def] at hdiv
    have hlog := congrArg Real.log hdiv
    rw [Real.log_exp, Real.log_one] at hlog
    norm_num at hlog
  refine ⟨hf, hfam, hcont, hbdd, htrue, hne, isChangePrior_geomPrior hρ₀ hρ₁, fun lam hlam ↦ ?_⟩
  obtain ⟨A, α, hA_nn, hα, hfa, _, hmem, hminmax⟩ :=
    exists_robust_periodicShiryaev_minimax_optimal hf hfam hbdd hρ₀ hρ₁ hlam
  have hdelay_true :
      avgDetectionDelay volume rectangularPreDensity rectangularTruePostDensity
          (geomPrior (1 / 100))
          (periodicShiryaevStoppingTime rectangularPreDensity rectangularLFLDensity (1 / 100) A) ≤
        avgDetectionDelay volume rectangularPreDensity rectangularLFLDensity
          (geomPrior (1 / 100))
          (periodicShiryaevStoppingTime rectangularPreDensity rectangularLFLDensity (1 / 100) A) :=
    avgDetectionDelay_le_lfl hf (fun i ↦ hfam i _ (hbdd.mem i)) (fun i ↦ hfam i _ (htrue i))
      hρ₀ hρ₁ (fun i ↦ hbdd.stochasticallyDominatesLaw i (htrue i)) _ A
  exact ⟨A, α, hA_nn, hα, hfa, hmem, hminmax, hdelay_true⟩

end GaussianShiftLFL

end Papers.arxiv_2303_02826
