module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Yuan, Amar Shah, Channing Bentz,
   Maria Cameron, "Optimal control for sampling the transition path process and estimating
   rates", arXiv:2305.17112v1, https://arxiv.org/abs/2305.17112v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import Papers.arxiv_2305_17112.OptimalControlRegularized

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StochasticInterval

/-!
# Wiener-Space and Exit-Diffusion Bridge Helpers (`arXiv:2305.17112v1`)

Reusable bridge lemmas connecting `ℝ≥0`-indexed localized multi-Brownian Itô processes
(`IsMultiLocalItoProcess` on `MultiWienerSpace κ`) with `ℝ`-indexed exit diffusions
(`ProbabilityTheory.firstExitTime` and `IsExitDiffusion`) used by the Novikov counterexample and
three-dimensional Bessel realization in `WienerWitnessAndErrata.lean` and
`OptimalControlWitness.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17112

open Filter InnerProductSpace MeasureTheory PaperLib.Analysis.PDE ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal Gradient Matrix NNReal RealInnerProductSpace Topology

/-- Conversion between `nnvolume` set integrals on `Ioc a b` (`a ≤ b` in `ℝ≥0`) and Lebesgue
interval integrals on `(a : ℝ)..(b : ℝ)`. -/
theorem setIntegral_Ioc_nnvolume_eq_intervalIntegral {a b : ℝ≥0} (hab : a ≤ b)
    (f : ℝ → ℝ) :
    ∫ s in Ioc a b, f (s : ℝ) ∂nnvolume = ∫ s in (a : ℝ)..(b : ℝ), f s := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab)]
  have hsub : Ioc (a : ℝ) (b : ℝ) ⊆ Ici (0 : ℝ) := fun x hx ↦
    le_trans (NNReal.coe_nonneg a) hx.1.le
  have hrestr : (volume : Measure ℝ).restrict (Ioc (a : ℝ) (b : ℝ)) =
      (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ioc (a : ℝ) (b : ℝ)) := by
    rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr hsub]
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ) = Ioc a b := by
    ext x; simp [mem_Ioc]
  rw [hrestr, he.setIntegral_map f (Ioc (a : ℝ) (b : ℝ)), hpre]

private lemma integrable_of_measurable_bdd {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-- `nnvolume`-integrability on `Ioc 0 T` of a measurable function bounded on `Ioc 0 T`. -/
theorem integrableOn_Ioc_nnvolume_of_measurable_bdd {T : ℝ≥0} {f : ℝ≥0 → ℝ}
    (hf : Measurable f) {C : ℝ} (hC : ∀ s ∈ Ioc 0 T, |f s| ≤ C) :
    IntegrableOn f (Ioc 0 T) nnvolume := by
  have : Fact (nnvolume (Ioc 0 T) < ⊤) := ⟨by simp [nnvolume_Ioc]⟩
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      simpa only [Real.norm_eq_abs] using hC s hs)

/-- Square rule `(Z_t)²` for a localized multi-Brownian Itô process. -/
theorem isMultiLocalItoProcess_sq {κ : Type*} [Fintype κ]
    {Z : ℝ≥0 → MultiWienerSpace κ → ℝ} {Z₀ : MultiWienerSpace κ → ℝ}
    {aZ : ℝ≥0 → MultiWienerSpace κ → ℝ} {bZ : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hZ : IsMultiLocalItoProcess Z Z₀ aZ bZ) :
    IsMultiLocalItoProcess (fun t ω ↦ (Z t ω) ^ 2) (fun ω ↦ (Z₀ ω) ^ 2)
      (fun t ω ↦ 2 * Z t ω * aZ t ω + ∑ k : κ, (bZ k t ω) ^ 2)
      (fun k t ω ↦ 2 * Z t ω * bZ k t ω) := by
  have hcomp := hZ.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
    rw [hd1]; ext x; simp
  have hsum_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ ∑ k : κ, (bZ k t ω) ^ 2) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, (bZ k t ω) ^ 2) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ (bZ k t ω) ^ 2) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hZ.locallyBrownianIntegrable_diff k).isStronglyPredictable.pow 2
  exact hcomp.congr_ae hcomp.isStronglyPredictable_X
    (((hZ.isStronglyPredictable_X.const_mul 2).mul hZ.isStronglyPredictable_drift).add hsum_pred)
    (fun k ↦ (hZ.isStronglyPredictable_X.const_mul 2).mul
      (hZ.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])

/-- Product rule for two `IsMultiLocalItoProcess`es when the first process has zero diffusion
(pure finite-variation drift), derived by polarization of `x ↦ x²`. -/
theorem isMultiLocalItoProcess_mul_of_zero_diff {κ : Type*} [Fintype κ]
    {E X : ℝ≥0 → MultiWienerSpace κ → ℝ} {E₀ X₀ : MultiWienerSpace κ → ℝ}
    {aE aX : ℝ≥0 → MultiWienerSpace κ → ℝ} {bX : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hE : IsMultiLocalItoProcess E E₀ aE (fun _ _ _ ↦ 0))
    (hX : IsMultiLocalItoProcess X X₀ aX bX) :
    IsMultiLocalItoProcess (fun t ω ↦ E t ω * X t ω) (fun ω ↦ E₀ ω * X₀ ω)
      (fun t ω ↦ X t ω * aE t ω + E t ω * aX t ω)
      (fun k t ω ↦ E t ω * bX k t ω) := by
  have hpol := (((isMultiLocalItoProcess_sq (hE.add hX)).sub (isMultiLocalItoProcess_sq hE)).sub
    (isMultiLocalItoProcess_sq hX)).smul (1 / 2)
  refine hpol.congr_ae (hE.isStronglyPredictable_X.mul hX.isStronglyPredictable_X)
    ((hX.isStronglyPredictable_X.mul hE.isStronglyPredictable_drift).add
      (hE.isStronglyPredictable_X.mul hX.isStronglyPredictable_drift))
    (fun k ↦ hE.isStronglyPredictable_X.mul
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
    (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply, Pi.add_apply]; ring)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, zero_add, zero_pow two_ne_zero,
        Finset.sum_const_zero]
      ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      simp only [Pi.add_apply, zero_add]
      ring)

/-- A continuous real path starting in `(a, b)` remains in `[a, b]` up to its first exit time
`hittingAfter Z (Ioo a b)ᶜ 0`. -/
theorem mem_Icc_of_le_hittingAfter_Ioo {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {a b : ℝ}
    {ω : Ω} (hZ_cont : Continuous fun r : ℝ≥0 ↦ Z r ω) (hZ0 : Z 0 ω ∈ Ioo a b)
    {r : ℝ≥0} (hr : (r : WithTop ℝ≥0) ≤ hittingAfter Z (Ioo a b)ᶜ 0 ω) :
    Z r ω ∈ Icc a b := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with h0 | hr_pos
  · rw [← h0]; exact Ioo_subset_Icc_self hZ0
  · have hlim : Tendsto (fun u ↦ Z u ω) (𝓝[<] r) (𝓝 (Z r ω)) :=
      hZ_cont.continuousAt.continuousWithinAt.tendsto
    have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr_pos⟩
    refine isClosed_Icc.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun u hu ↦ ?_)
    have hlt : (u : WithTop ℝ≥0) < hittingAfter Z (Ioo a b)ᶜ 0 ω :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (mem_Iio.mp hu)) hr
    have hmem : Z u ω ∈ Ioo a b := by
      by_contra hnot
      exact not_le_of_gt hlt (hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ u) hnot)
    exact Ioo_subset_Icc_self hmem

/-- Bridge between `hittingAfter (fun r : ℝ≥0 ↦ Y (r : ℝ) ·) Uᶜ 0` in `WithTop ℝ≥0` and
`ProbabilityTheory.firstExitTime U Y` in `ℝ≥0∞`. -/
theorem firstExitTime_eq_hittingAfter_toENNReal {Ω E : Type*} {U : Set E}
    (Y : ℝ → Ω → E) (ω : Ω) :
    firstExitTime U Y ω =
      match hittingAfter (fun (r : ℝ≥0) ω' ↦ Y (r : ℝ) ω') Uᶜ 0 ω with
      | ⊤ => ⊤
      | (r : ℝ≥0) => (r : ℝ≥0∞) := by
  classical
  let Xnn : ℝ≥0 → Ω → E := fun r ω' ↦ Y (r : ℝ) ω'
  let S : Set ℝ≥0 := {r : ℝ≥0 | 0 ≤ r ∧ Xnn r ω ∈ Uᶜ}
  have hset : ENNReal.ofReal '' {t : ℝ | 0 ≤ t ∧ Y t ω ∉ U} = ((↑) : ℝ≥0 → ℝ≥0∞) '' S := by
    ext z
    simp only [mem_image, mem_ofPred_eq, zero_le, true_and, mem_compl_iff, Xnn, S]
    constructor
    · rintro ⟨t, ⟨ht0, hnot⟩, rfl⟩
      exact ⟨Real.toNNReal t, by simpa [Real.coe_toNNReal t ht0] using hnot,
        by rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht0]⟩
    · rintro ⟨r, hnot, rfl⟩
      exact ⟨(r : ℝ), ⟨r.coe_nonneg, hnot⟩, by simp⟩
  rw [firstExitTime_apply, hset, hittingAfter_def]
  dsimp only
  by_cases h : ∃ j, 0 ≤ j ∧ Xnn j ω ∈ Uᶜ
  · rw [ite_eq_left h]
    change sInf (((↑) : ℝ≥0 → ℝ≥0∞) '' S) = ((sInf S : ℝ≥0) : ℝ≥0∞)
    rw [sInf_image]
    exact (ENNReal.coe_sInf (s := S) ⟨h.choose, h.choose_spec⟩).symm
  · rw [ite_eq_right h]
    change sInf (((↑) : ℝ≥0 → ℝ≥0∞) '' S) = ⊤
    rw [sInf_eq_top]
    rintro _ ⟨r, hr, rfl⟩
    exact absurd ⟨r, hr⟩ h

/-- Stopping-time property and measurability of `firstExitTime` for an adapted continuous
process on `MultiWienerSpace κ`. -/
theorem measurable_firstExitTime_of_adapted {κ : Type*} {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {U : Set E} (hU : IsOpen U) {Y : ℝ → MultiWienerSpace κ → E}
    (hadp : Adapted (multiWienerFiltration κ) (fun (r : ℝ≥0) ω ↦ Y (r : ℝ) ω))
    (hcont : ∀ ω, Continuous fun r : ℝ≥0 ↦ Y (r : ℝ) ω) :
    IsStoppingTime (multiWienerFiltration κ)
        (hittingAfter (fun (r : ℝ≥0) ω ↦ Y (r : ℝ) ω) Uᶜ 0) ∧
      Measurable (firstExitTime U Y) := by
  have hst : IsStoppingTime (multiWienerFiltration κ)
      (hittingAfter (fun (r : ℝ≥0) ω ↦ Y (r : ℝ) ω) Uᶜ 0) :=
    hadp.isStoppingTime_hittingAfter_compl_of_isOpen hcont hU 0
  refine ⟨hst, ?_⟩
  let toENN : WithTop ℝ≥0 → ℝ≥0∞ := fun x ↦ match x with | ⊤ => ⊤ | (r : ℝ≥0) => (r : ℝ≥0∞)
  have htoENN_mono : Monotone toENN := by
    intro a b hab
    cases a with
    | top =>
      cases b with
      | top => exact le_rfl
      | coe r => exact absurd hab (not_le_of_gt (WithTop.coe_lt_top r))
    | coe r =>
      cases b with
      | top => exact le_top
      | coe s => exact ENNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hab)
  have hmeas_hit : Measurable (hittingAfter (fun (r : ℝ≥0) ω ↦ Y (r : ℝ) ω) Uᶜ 0) := by
    refine measurable_of_Iic fun a ↦ ?_
    cases a with
    | top =>
      rw [show hittingAfter (fun (r : ℝ≥0) ω ↦ Y (r : ℝ) ω) Uᶜ 0 ⁻¹' Iic ⊤ = univ by ext; simp]
      exact MeasurableSet.univ
    | coe t => exact (multiWienerFiltration κ).le t _ (hst t)
  have heq : firstExitTime U Y =
      toENN ∘ hittingAfter (fun (r : ℝ≥0) ω ↦ Y (r : ℝ) ω) Uᶜ 0 :=
    funext (firstExitTime_eq_hittingAfter_toENNReal Y)
  rw [heq]
  exact htoENN_mono.measurable.comp hmeas_hit

/-- Continuity on `ℝ` of a function clamped on `(-∞, 0)` whose restriction to `ℝ≥0` is
continuous. -/
theorem continuous_real_of_nnreal {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hneg : ∀ t < 0, f t = f 0) (hnn : Continuous fun r : ℝ≥0 ↦ f (r : ℝ)) :
    Continuous f := by
  have heq : f = fun t : ℝ ↦ f (Real.toNNReal t : ℝ) := by
    ext t
    by_cases ht : 0 ≤ t
    · rw [Real.coe_toNNReal t ht]
    · rw [hneg t (lt_of_not_ge ht), Real.toNNReal_of_nonpos (lt_of_not_ge ht).le, NNReal.coe_zero]
  rw [heq]
  exact hnn.comp continuous_real_toNNReal

/-- Gradient of a 1D lifted function `y ↦ g (y 0)` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem gradient_single1D {g : ℝ → ℝ} {g' : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g g' (x 0)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) x =
      EuclideanSpace.single (0 : Fin 1) g' := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : ∀ y : EuclideanSpace ℝ (Fin 1), innerSL ℝ e0 y = y 0 := fun y ↦ by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
  have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (innerSL ℝ e0) x :=
    (innerSL ℝ e0).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (he0 y).symm)
  have hfderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (g' • innerSL ℝ e0) x := hg.comp_hasFDerivAt x hcoord
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) (g' • e0) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfderiv using 1
    ext v
    rw [toDual_apply_apply, smul_apply, innerSL_apply_apply, inner_smul_left]
    simp [e0]
  rw [hgrad.gradient]
  ext i; fin_cases i; simp [e0]

/-- `(0, 0)` entry of the Hessian matrix of a 1D lifted function `y ↦ g (y 0)`. -/
theorem hessianMatrix_single1D_zero {g g' : ℝ → ℝ} {g'' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)}
    (hg : ∀ᶠ u in 𝓝 (x 0), HasDerivAt g (g' u) u) (hg' : HasDerivAt g' g'' (x 0)) :
    hessianMatrix (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) x 0 0 = g'' := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he0 : ∀ y : EuclideanSpace ℝ (Fin 1), innerSL ℝ e0 y = y 0 := fun y ↦ by
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
  have hproj_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hfderiv_ev : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0)) =ᶠ[𝓝 x]
      fun y ↦ g' (y 0) • innerSL ℝ e0 := by
    filter_upwards [hproj_cont.continuousAt.preimage_mem_nhds hg] with y hy
    have hy' : HasDerivAt g (g' (y 0)) (y 0) := hy
    have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (innerSL ℝ e0) y :=
      (innerSL ℝ e0).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (he0 z).symm)
    exact (hy'.comp_hasFDerivAt y hcoord).fderiv
  have hcoord_x : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (innerSL ℝ e0) x :=
    (innerSL ℝ e0).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (he0 z).symm)
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g' (y 0) • innerSL ℝ e0)
      ((g'' • innerSL ℝ e0).smulRight (innerSL ℝ e0)) x :=
    (hg'.comp_hasFDerivAt x hcoord_x).smul_const (innerSL ℝ e0)
  rw [hessianMatrix_apply, (h2.congr_of_eventuallyEq hfderiv_ev).fderiv]
  change ((g'' • innerSL ℝ e0) e0) • (innerSL ℝ e0 e0) = g''
  simp [e0, he0]

/-- If a localized multi-Brownian Itô process `Φ` has uniformly positive drift `≥ c > 0` before a
stopping time `τW` and `stoppedProcess Φ τW` is uniformly bounded by `B`, then `τW ≠ ⊤` almost
surely and the `ℝ≥0∞`-valued exit time `τ` has finite expectation `≤ 2 B / c`. -/
theorem ae_stoppingTime_ne_top_and_integrable_toReal {κ : Type*} [Fintype κ]
    {Φ : ℝ≥0 → MultiWienerSpace κ → ℝ} {Φ₀ : MultiWienerSpace κ → ℝ}
    {aΦ : ℝ≥0 → MultiWienerSpace κ → ℝ} {bΦ : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hΦ : IsMultiLocalItoProcess Φ Φ₀ aΦ bΦ)
    {τW : MultiWienerSpace κ → WithTop ℝ≥0}
    (hτW : IsStoppingTime (multiWienerFiltration κ) τW)
    {τ : MultiWienerSpace κ → ℝ≥0∞}
    (hτ_eq : ∀ ω, τ ω = match τW ω with | ⊤ => ⊤ | (r : ℝ≥0) => (r : ℝ≥0∞))
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (ha_low : ∀ s : ℝ≥0, ∀ ω, (s : WithTop ℝ≥0) ≤ τW ω → c ≤ aΦ s ω)
    (ha_bdd : ∀ s : ℝ≥0, ∀ ω, (s : WithTop ℝ≥0) ≤ τW ω → |aΦ s ω| ≤ B)
    (hΦ_bdd : ∀ s : ℝ≥0, ∀ ω, |MeasureTheory.stoppedProcess Φ τW s ω| ≤ B) :
    (∀ᵐ ω ∂(multiWienerMeasure κ), τ ω ≠ ⊤) ∧
      Integrable (fun ω ↦ (τ ω).toReal) (multiWienerMeasure κ) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  have hstop := hΦ.stoppedProcess hτW
  let a_stop : ℝ≥0 → MultiWienerSpace κ → ℝ :=
    fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τW ω then aΦ s ω else 0
  have ha_stop_bdd : ∀ s ω, |a_stop s ω| ≤ B := by
    intro s ω; dsimp only [a_stop]; split_ifs with hle
    · exact ha_bdd s ω hle
    · rw [abs_zero]; exact hB
  have ha_stop_nn : ∀ s ω, 0 ≤ a_stop s ω := by
    intro s ω; dsimp only [a_stop]; split_ifs with hle
    · exact le_trans hc.le (ha_low s ω hle)
    · exact le_rfl
  have hexp_T : ∀ T : ℝ≥0,
      ∫ ω, (∫ s in Ioc 0 T, a_stop s ω ∂nnvolume) ∂P ≤ 2 * B := by
    intro T
    have hnorm_pred : IsStronglyPredictable ℱ (fun s ω ↦ |a_stop s ω|) :=
      hstop.isStronglyPredictable_drift.norm
    have ha_int : Integrable (fun ω ↦ ∫ s in Ioc 0 T, |a_stop s ω| ∂nnvolume) P := by
      have hm : AEStronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 T, |a_stop s ω| ∂nnvolume) P :=
        (((isStronglyPredictable_integral_Ioc hnorm_pred).stronglyAdapted
          T).mono (ℱ.le T)).aestronglyMeasurable
      refine Integrable.of_bound hm (B * (T : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hbd := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Ioc 0 T)
        (C := B) (by simp [nnvolume_Ioc]) (f := fun s ↦ |a_stop s ω|)
        (fun s _ ↦ by rw [Real.norm_eq_abs, abs_abs]; exact ha_stop_bdd s ω)
      rwa [Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hbd
    have heq := hstop.expectation_eq_of_bdd T
      (Filter.Eventually.of_forall fun ω s _ ↦ hΦ_bdd s ω) ha_int
    have hT_le : ∫ ω, MeasureTheory.stoppedProcess Φ τW T ω ∂P ≤ B := by
      calc ∫ ω, MeasureTheory.stoppedProcess Φ τW T ω ∂P
          ≤ ∫ _ω, B ∂P := integral_mono
            (integrable_of_measurable_bdd
              ((hstop.isStronglyPredictable_X.stronglyAdapted T).mono (ℱ.le T)).measurable
              fun ω ↦ hΦ_bdd T ω)
            (integrable_const B)
            fun ω ↦ (abs_le.mp (hΦ_bdd T ω)).2
        _ = B := by rw [integral_const, probReal_univ, one_smul]
    have h0_ge : -B ≤ ∫ ω, Φ₀ ω ∂P := by
      have h0_ae : Φ₀ =ᵐ[P] Φ 0 := hΦ.zero_ae_eq.symm
      rw [integral_congr_ae h0_ae]
      have h0_eq : ∀ ω, MeasureTheory.stoppedProcess Φ τW 0 ω = Φ 0 ω := fun ω ↦
        stoppedProcess_eq_of_le bot_le
      calc -B = ∫ _ω, (-B) ∂P := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ ω, Φ 0 ω ∂P := integral_mono (integrable_const (-B))
            (integrable_of_measurable_bdd ((hΦ.isStronglyPredictable_X.stronglyAdapted 0).mono
              (ℱ.le 0)).measurable fun ω ↦ by rw [← h0_eq ω]; exact hΦ_bdd 0 ω)
            fun ω ↦ by
              have h := (abs_le.mp (hΦ_bdd 0 ω)).1
              rwa [h0_eq ω] at h
    change ∫ ω, MeasureTheory.stoppedProcess Φ τW T ω ∂P =
      (∫ ω, Φ₀ ω ∂P) + ∫ ω, (∫ s in Ioc 0 T, a_stop s ω ∂nnvolume) ∂P at heq
    linarith
  have hmeas_τ : Measurable τ := by
    let toENN : WithTop ℝ≥0 → ℝ≥0∞ := fun x ↦ match x with | ⊤ => ⊤ | (r : ℝ≥0) => (r : ℝ≥0∞)
    have hmono : Monotone toENN := by
      intro a b hab
      cases a with
      | top =>
        cases b with
        | top => exact le_rfl
        | coe r => exact absurd hab (not_le_of_gt (WithTop.coe_lt_top r))
      | coe r =>
        cases b with
        | top => exact le_top
        | coe s => exact ENNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hab)
    have hm_hit : Measurable τW := by
      refine measurable_of_Iic fun a ↦ ?_
      cases a with
      | top => rw [show τW ⁻¹' Iic ⊤ = univ by ext; simp]; exact MeasurableSet.univ
      | coe t => exact (ℱ.le t) _ (hτW t)
    have hfun : τ = toENN ∘ τW := funext hτ_eq
    rw [hfun]; exact hmono.measurable.comp hm_hit
  have hlint_τ : ∫⁻ ω, τ ω ∂P ≤ ENNReal.ofReal (2 * B / c) := by
    let g : ℕ → MultiWienerSpace κ → ℝ≥0∞ := fun n ω ↦
      ENNReal.ofReal (c⁻¹ * ∫ s in Ioc 0 (n : ℝ≥0), a_stop s ω ∂nnvolume)
    have hstop_meas : ∀ ω, Measurable (fun s ↦ a_stop s ω) := fun ω ↦
      ((hstop.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const))
    have hraw_meas : ∀ ω, Measurable (fun s ↦ aΦ s ω) := fun ω ↦
      ((hΦ.isStronglyPredictable_drift.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const))
    have hg_mono : Monotone g := fun m n hmn ω ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set (integrableOn_Ioc_nnvolume_of_measurable_bdd (hstop_meas ω)
            fun s _ ↦ ha_stop_bdd s ω)
          (Filter.Eventually.of_forall fun s ↦ ha_stop_nn s ω)
          (Filter.Eventually.of_forall fun s hs ↦ ⟨hs.1, hs.2.trans (Nat.cast_le.mpr hmn)⟩))
        (inv_nonneg.mpr hc.le))
    have hg_meas : ∀ n, Measurable (g n) := fun n ↦
      ENNReal.measurable_ofReal.comp (measurable_const.mul
        (((isStronglyPredictable_integral_Ioc hstop.isStronglyPredictable_drift).stronglyAdapted
          (n : ℝ≥0)).mono (ℱ.le (n : ℝ≥0))).measurable)
    have hτ_le_sup : ∀ ω, τ ω ≤ ⨆ n : ℕ, g n ω := by
      intro ω
      rw [hτ_eq ω]
      cases hτw : τW ω with
      | top =>
        refine eq_top_iff.mp (iSup_eq_top.mpr fun M hM ↦ ?_)
        obtain ⟨n, hn⟩ := exists_nat_gt M.toReal
        refine ⟨n, ?_⟩
        have hge : ENNReal.ofReal (n : ℝ) ≤ g n ω := by
          dsimp [g]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcongr : ∫ s in Ioc 0 (n : ℝ≥0), a_stop s ω ∂nnvolume =
              ∫ s in Ioc 0 (n : ℝ≥0), aΦ s ω ∂nnvolume :=
            setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
              change (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τW ω then aΦ s ω else 0) = aΦ s ω
              rw [hτw]; exact ite_eq_left le_top
          rw [hcongr]
          have hlow : ∫ _ in Ioc 0 (n : ℝ≥0), c ∂nnvolume ≤
              ∫ s in Ioc 0 (n : ℝ≥0), aΦ s ω ∂nnvolume :=
            setIntegral_mono_on (integrableOn_const (hs := by simp [nnvolume_Ioc]))
              (integrableOn_Ioc_nnvolume_of_measurable_bdd (hraw_meas ω)
                fun s _ ↦ ha_bdd s ω (by rw [hτw]; exact le_top))
              measurableSet_Ioc fun s _ ↦ ha_low s ω (by rw [hτw]; exact le_top)
          rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, NNReal.coe_natCast] at hlow
          have hmul := mul_le_mul_of_nonneg_left (show c * (n : ℝ) ≤
            ∫ s in Ioc 0 (n : ℝ≥0), aΦ s ω ∂nnvolume by linarith) (inv_nonneg.mpr hc.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
        calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM.ne).symm
          _ < ENNReal.ofReal (n : ℝ) := ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr
              (by by_contra h0; push Not at h0; interval_cases n
                  simp only [Nat.cast_zero] at hn; linarith [ENNReal.toReal_nonneg (a := M)]))
              |>.mpr hn
          _ ≤ g n ω := hge
      | coe u =>
        obtain ⟨n, hn⟩ := exists_nat_ge (u : ℝ)
        refine le_trans ?_ (le_iSup (fun m ↦ g m ω) n)
        dsimp [g]
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hIoc_sub : Ioc 0 u ⊆ Ioc 0 (n : ℝ≥0) := fun s hs ↦
          ⟨hs.1, hs.2.trans (NNReal.coe_le_coe.mp (by simpa using hn))⟩
        have hlow1 : c * (u : ℝ) ≤ ∫ s in Ioc 0 u, a_stop s ω ∂nnvolume := by
          have h1 : ∫ _ in Ioc 0 u, c ∂nnvolume ≤ ∫ s in Ioc 0 u, a_stop s ω ∂nnvolume :=
            setIntegral_mono_on (integrableOn_const (hs := by simp [nnvolume_Ioc]))
              (integrableOn_Ioc_nnvolume_of_measurable_bdd (hstop_meas ω)
                fun s _ ↦ ha_stop_bdd s ω)
              measurableSet_Ioc fun s hs ↦ by
                have hle : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τW ω := by
                  rw [hτw]; exact WithTop.coe_le_coe.mpr hs.2
                change c ≤ if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τW ω then aΦ s ω else 0
                rw [ite_eq_left hle]
                exact ha_low s ω hle
          rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal] at h1
          linarith
        have hlow2 : ∫ s in Ioc 0 u, a_stop s ω ∂nnvolume ≤
            ∫ s in Ioc 0 (n : ℝ≥0), a_stop s ω ∂nnvolume :=
          setIntegral_mono_set
            (integrableOn_Ioc_nnvolume_of_measurable_bdd (hstop_meas ω)
              fun s _ ↦ ha_stop_bdd s ω)
            (Filter.Eventually.of_forall fun s ↦ ha_stop_nn s ω)
            (Filter.Eventually.of_forall hIoc_sub)
        have hmul := mul_le_mul_of_nonneg_left (hlow1.trans hlow2) (inv_nonneg.mpr hc.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul
    calc ∫⁻ ω, τ ω ∂P ≤ ∫⁻ ω, ⨆ n : ℕ, g n ω ∂P := lintegral_mono hτ_le_sup
      _ = ⨆ n : ℕ, ∫⁻ ω, g n ω ∂P := lintegral_iSup hg_meas hg_mono
      _ ≤ ENNReal.ofReal (2 * B / c) := by
        refine iSup_le fun n ↦ ?_
        have hint_gn : Integrable (fun ω ↦ c⁻¹ * ∫ s in Ioc 0 (n : ℝ≥0), a_stop s ω ∂nnvolume) P :=
          (integrable_of_measurable_bdd
            (((isStronglyPredictable_integral_Ioc hstop.isStronglyPredictable_drift).stronglyAdapted
              (n : ℝ≥0)).mono (ℱ.le (n : ℝ≥0))).measurable
            fun ω ↦ by
              have hbd := norm_setIntegral_le_of_norm_le_const (μ := nnvolume)
                (s := Ioc 0 (n : ℝ≥0)) (C := B) (by simp [nnvolume_Ioc])
                (f := fun s ↦ a_stop s ω)
                (fun s _ ↦ by rw [Real.norm_eq_abs]; exact ha_stop_bdd s ω)
              rwa [Real.norm_eq_abs, Measure.real, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal] at hbd).const_mul c⁻¹
        rw [← ofReal_integral_eq_lintegral_ofReal hint_gn (Filter.Eventually.of_forall fun ω ↦
          mul_nonneg (inv_nonneg.mpr hc.le) (setIntegral_nonneg measurableSet_Ioc
            fun s _ ↦ ha_stop_nn s ω))]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hexp_T (n : ℝ≥0)) (inv_nonneg.mpr hc.le)
  have hne_top : ∀ᵐ ω ∂P, τ ω ≠ ⊤ :=
    (ae_lt_top' hmeas_τ.aemeasurable (lt_of_le_of_lt hlint_τ ENNReal.ofReal_lt_top).ne).mono
      fun _ h ↦ h.ne
  exact ⟨hne_top, integrable_toReal_of_lintegral_ne_top hmeas_τ.aemeasurable
    (lt_of_le_of_lt hlint_τ ENNReal.ofReal_lt_top).ne⟩

/-- Whenever `firstExitTime U X ω ≠ ⊤` for a continuous path starting in an open set `U`, the
exit position `X (firstExitTime U X ω).toReal ω` lies in `frontier U`. -/
theorem mem_frontier_of_firstExitTime_ne_top {E Ω : Type*} [TopologicalSpace E]
    {U : Set E} {X : ℝ → Ω → E} {ω : Ω}
    (hU : IsOpen U) (hcont : Continuous fun t ↦ X t ω) (h0 : X 0 ω ∈ U)
    (hfin : firstExitTime U X ω ≠ ⊤) :
    X (firstExitTime U X ω).toReal ω ∈ frontier U := by
  set s : ℝ := (firstExitTime U X ω).toReal
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hτ_eq : firstExitTime U X ω = ENNReal.ofReal s := (ENNReal.ofReal_toReal hfin).symm
  have hnotMem : X s ω ∉ U := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hcont) s hmem
    have hge : ENNReal.ofReal (s + ε / 2) ≤ firstExitTime U X ω := by
      rw [firstExitTime_apply]
      refine le_sInf fun y hy ↦ ?_
      rcases hy with ⟨t, ⟨ht0, htnot⟩, rfl⟩
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt
      push Not at hlt
      have htU : X t ω ∈ U := by
        by_cases hts : t < s
        · exact mem_of_lt_firstExitTime ht0
            (hτ_eq ▸ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hts)
        · push Not at hts
          refine hball ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hts)]
          linarith
      exact htnot htU
    rw [hτ_eq] at hge
    have hle : s + ε / 2 ≤ s := (ENNReal.ofReal_le_ofReal_iff hs0).1 hge
    linarith
  have hcl : X s ω ∈ closure U := by
    rcases eq_or_lt_of_le hs0 with hzero | hspos
    · rw [← hzero]; exact subset_closure h0
    · let tseq : ℕ → ℝ := fun k ↦ s * (1 - 1 / ((k : ℝ) + 2))
      have htseq_tendsto : Tendsto tseq atTop (𝓝 s) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
            dsimp only [Function.comp_def]; push_cast; ring
        have h2 : Tendsto (fun k : ℕ ↦ s * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (s * (1 - 0))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub h1)
        simpa [tseq] using h2
      refine mem_closure_of_tendsto (hcont.continuousAt.tendsto.comp htseq_tendsto)
        (Filter.Eventually.of_forall fun k ↦ ?_)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_lt1 : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one hk_pos]; linarith
      have ht_nonneg : 0 ≤ tseq k := mul_nonneg hspos.le (sub_nonneg.2 hk_lt1.le)
      have ht_lt : tseq k < s := by
        have : 1 - 1 / ((k : ℝ) + 2) < 1 := by linarith [div_pos zero_lt_one hk_pos]
        nlinarith
      exact mem_of_lt_firstExitTime ht_nonneg
        (hτ_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hspos).2 ht_lt)
  exact ⟨hcl, by rw [hU.interior_eq]; exact hnotMem⟩

/-- Zero-discount `IsExitDiffusion` constructor on `MultiWienerSpace κ`: whenever `Q (X_r)` stopped
at `τW` is an `IsMultiLocalItoProcess` with generator drift `homEllipticOp b Φ 0 (α r) Q (X r)` on
`closure D`, `τ` has finite expectation, and `Q`, `f`, `homEllipticOp ... Q` are bounded on
`closure D × U`, the 9-part `IsExitDiffusion` predicate holds automatically. -/
theorem isExitDiffusion_zeroDiscount_of_stoppedMultiIto {d d' : ℕ} {A : Type*}
    [MeasurableSpace A] {κ : Type*} [Fintype κ]
    {b : EuclideanSpace ℝ (Fin d) → A → EuclideanSpace ℝ (Fin d)}
    {Φ : EuclideanSpace ℝ (Fin d) → A → Matrix (Fin d) (Fin d') ℝ}
    {f : EuclideanSpace ℝ (Fin d) → A → ℝ} {g Q : EuclideanSpace ℝ (Fin d) → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {U : Set A}
    {x₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℝ → MultiWienerSpace κ → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → MultiWienerSpace κ → A}
    {τW : MultiWienerSpace κ → WithTop ℝ≥0}
    {bQ : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hD : IsOpen D) (hx₀ : x₀ ∈ D)
    (hX0 : ∀ ω, X 0 ω = x₀) (hX_neg : ∀ ω, ∀ t < 0, X t ω = X 0 ω)
    (hX_cont : ∀ ω, Continuous fun r : ℝ≥0 ↦ X (r : ℝ) ω)
    (hX_joint : Measurable (Function.uncurry X))
    (hα_joint : Measurable (Function.uncurry α))
    (hα_U : ∀ s : ℝ, ∀ ω, X s ω ∈ closure D → α s ω ∈ U)
    (hbdy_eq : ∀ y ∈ frontier D, g y = Q y)
    (hQ_meas : Measurable Q) (hg_meas : Measurable g)
    (hf_meas : Measurable (Function.uncurry f))
    (hL_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × A ↦ homEllipticOp b Φ 0 p.2 Q p.1)
    {B_Q B_f B_L : ℝ} (hB_Q : 0 ≤ B_Q) (hB_f : 0 ≤ B_f) (hB_L : 0 ≤ B_L)
    (hQ_bdd : ∀ y ∈ closure D, |Q y| ≤ B_Q)
    (hf_bdd : ∀ y ∈ closure D, ∀ a ∈ U, |f y a| ≤ B_f)
    (hL_bdd : ∀ y ∈ closure D, ∀ a ∈ U, |homEllipticOp b Φ 0 a Q y| ≤ B_L)
    (hτ_eq : ∀ ω, firstExitTime D X ω = match τW ω with | ⊤ => ⊤ | (r : ℝ≥0) => (r : ℝ≥0∞))
    (hτ_meas : Measurable (firstExitTime D X))
    (hτ_fin : ∀ᵐ ω ∂(multiWienerMeasure κ), firstExitTime D X ω ≠ ⊤)
    (hτ_int : Integrable (fun ω ↦ (firstExitTime D X ω).toReal) (multiWienerMeasure κ))
    (hmem_cl : ∀ r : ℝ≥0, ∀ ω, (r : WithTop ℝ≥0) ≤ τW ω → X (r : ℝ) ω ∈ closure D)
    (hQ_ito : IsMultiLocalItoProcess
      (MeasureTheory.stoppedProcess (fun (r : ℝ≥0) ω ↦ Q (X (r : ℝ) ω)) τW)
      (fun _ ↦ Q x₀)
      (fun r ω ↦ if (r : WithTop ℝ≥0) ≤ τW ω then
        homEllipticOp b Φ 0 (α (r : ℝ) ω) Q (X (r : ℝ) ω) else 0)
      bQ) :
    IsExitDiffusion b Φ f g 0 D U Q (multiWienerMeasure κ) x₀ X α (firstExitTime D X) := by
  let P := multiWienerMeasure κ
  let τ := firstExitTime D X
  have hX_cont_r : ∀ ω, Continuous fun s : ℝ ↦ X s ω := fun ω ↦
    continuous_real_of_nnreal (hX_neg ω) (hX_cont ω)
  have hX_meas_r : ∀ ω, Measurable fun s : ℝ ↦ X s ω := fun ω ↦ (hX_cont_r ω).measurable
  have hα_meas_r : ∀ ω, Measurable fun s : ℝ ↦ α s ω := fun ω ↦
    hα_joint.comp (measurable_id.prodMk measurable_const)
  have hexit_bdy : ∀ ω, τ ω ≠ ⊤ → X (τ ω).toReal ω ∈ frontier D := fun ω hfin_ω ↦
    mem_frontier_of_firstExitTime_ne_top hD (hX_cont_r ω) (by rw [hX0]; exact hx₀) hfin_ω
  have hmem_stop : ∀ t : ℝ, 0 ≤ t → ∀ ω, τ ω ≠ ⊤ → X (stoppedTime τ t ω) ω ∈ closure D := by
    intro t _ ω hfin_ω
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hfin_ω
    have hv_eq : τ ω = (v : ℝ≥0∞) := hv
    have hle_v : stoppedTime τ t ω ≤ (v : ℝ) := by
      have h1 : stoppedTime τ t ω ≤ (τ ω).toReal := by
        rw [stoppedTime_apply]
        exact ENNReal.toReal_mono hfin_ω (min_le_right _ _)
      rwa [hv_eq, ENNReal.coe_toReal] at h1
    let rs := Real.toNNReal (stoppedTime τ t ω)
    have hrs_coe : (rs : ℝ) = stoppedTime τ t ω :=
      Real.coe_toNNReal _ (stoppedTime_nonneg τ t ω)
    have hrs_le : (rs : WithTop ℝ≥0) ≤ τW ω := by
      have htau := hτ_eq ω
      cases htw : τW ω with
      | top => exact le_top
      | coe w =>
        have hvw : v = w := by
          have : (v : ℝ≥0∞) = (w : ℝ≥0∞) := by
            dsimp only [τ] at hv_eq
            rw [← hv_eq, htau, htw]
          exact ENNReal.coe_inj.mp this
        subst hvw
        exact WithTop.coe_le_coe.mpr (NNReal.coe_le_coe.mp (by simpa [hrs_coe] using hle_v))
    simpa [hrs_coe] using hmem_cl rs ω hrs_le
  have htrans : SatisfiesExitTransversality P 0 Q X τ :=
    satisfiesExitTransversality_zero_of_ae_lt_top hB_Q hQ_bdd
      (fun T hT ↦ Filter.Eventually.of_forall fun ω hlt ↦
        subset_closure (mem_of_lt_firstExitTime hT hlt))
      hτ_fin
  have hf_path_meas : ∀ ω, Measurable fun s : ℝ ↦
      Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω) := fun ω ↦ by
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
    exact hf_meas.comp ((hX_meas_r ω).prodMk (hα_meas_r ω))
  have hcost_intOn : ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω)) (exitInterval τ ω) volume := by
    filter_upwards [hτ_fin] with ω hfin_ω
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hfin_ω
    have hv_eq : τ ω = (v : ℝ≥0∞) := hv
    have hexit_eq : exitInterval τ ω = Ico (0 : ℝ) (v : ℝ) := by
      ext s
      rw [mem_exitInterval_iff, hv_eq, mem_Ico]
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0]
      · simp [hs0.not_ge]
    have : Fact (volume (exitInterval τ ω) < ⊤) := by
      rw [hexit_eq, Real.volume_Ico]; exact ⟨ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (hf_path_meas ω).aestronglyMeasurable B_f ?_
    filter_upwards [ae_restrict_mem (measurableSet_exitInterval τ ω)] with s hs
    have hs' := (mem_exitInterval_iff _ _ _).mp hs
    have hmemD : X s ω ∈ D := mem_of_lt_firstExitTime hs'.1 hs'.2
    rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
    exact hf_bdd _ (subset_closure hmemD) _ (hα_U s ω (subset_closure hmemD))
  have hcost_dom : Integrable
      (fun ω ↦ ∫ s in exitInterval τ ω, ‖Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω)‖) P := by
    have hmeas_int : Measurable
        (fun ω ↦ ∫ s in exitInterval τ ω, ‖Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω)‖) := by
      have heq : (fun ω ↦ ∫ s in exitInterval τ ω,
          ‖Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω)‖) =
          fun ω ↦ ∫ s : ℝ, (if 0 ≤ s ∧ ENNReal.ofReal s < τ ω then
            ‖f (X s ω) (α s ω)‖ else 0) ∂volume := by
        ext ω
        rw [← integral_indicator (measurableSet_exitInterval τ ω)]
        congr 1; ext s
        simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
        by_cases hs : s ∈ exitInterval τ ω
        · rw [indicator_of_mem hs, ite_eq_left ((mem_exitInterval_iff _ _ _).mp hs)]
        · rw [indicator_of_notMem hs,
            ite_eq_right (fun h ↦ hs ((mem_exitInterval_iff _ _ _).mpr h))]
      rw [heq]
      have hset_meas : MeasurableSet {p : MultiWienerSpace κ × ℝ |
          0 ≤ p.2 ∧ ENNReal.ofReal p.2 < τ p.1} :=
        (measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
            (hτ_meas.comp measurable_fst))
      have hprod_meas : Measurable fun p : MultiWienerSpace κ × ℝ ↦
          if 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < τ p.1 then ‖f (X p.2 p.1) (α p.2 p.1)‖ else 0 :=
        Measurable.ite hset_meas
          (measurable_norm.comp (hf_meas.comp
            ((hX_joint.comp (measurable_snd.prodMk measurable_fst)).prodMk
              (hα_joint.comp (measurable_snd.prodMk measurable_fst)))))
          measurable_const
      exact hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
    refine (hτ_int.const_mul B_f).mono' hmeas_int.aestronglyMeasurable ?_
    filter_upwards [hτ_fin] with ω hfin_ω
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hfin_ω
    have hv_eq : τ ω = (v : ℝ≥0∞) := hv
    have hexit_eq : exitInterval τ ω = Ico (0 : ℝ) (v : ℝ) := by
      ext s
      rw [mem_exitInterval_iff, hv_eq, mem_Ico]
      rcases le_or_gt 0 s with hs0 | hs0
      · rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0]
      · simp [hs0.not_ge]
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := exitInterval τ ω)
      (C := B_f) (by rw [hexit_eq, Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      (f := fun s ↦ ‖Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω)‖)
      (fun s hs ↦ by
        have hs' := (mem_exitInterval_iff _ _ _).mp hs
        have hmemD : X s ω ∈ D := mem_of_lt_firstExitTime hs'.1 hs'.2
        rw [Real.norm_eq_abs, abs_norm, neg_zero, zero_mul, Real.exp_zero, one_mul,
          Real.norm_eq_abs]
        exact hf_bdd _ (subset_closure hmemD) _ (hα_U s ω (subset_closure hmemD)))
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      Measure.real, hexit_eq, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal v.coe_nonneg] at hbd
    have htoReal : (τ ω).toReal = (v : ℝ) := by rw [hv_eq, ENNReal.coe_toReal]
    rw [hexit_eq, show (firstExitTime D X ω).toReal = (v : ℝ) from htoReal]
    exact hbd
  have hterm_int : Integrable (fun ω ↦
      if τ ω ≠ ⊤ then Real.exp (-(0 : ℝ) * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) P := by
    have hm : Measurable (fun ω ↦
        if τ ω ≠ ⊤ then Real.exp (-(0 : ℝ) * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) := by
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
      exact Measurable.ite (measurableSet_eq_fun hτ_meas measurable_const).compl
        (hg_meas.comp
          (hX_joint.comp ((ENNReal.measurable_toReal.comp hτ_meas).prodMk measurable_id)))
        measurable_const
    refine integrable_of_measurable_bdd hm (C := B_Q) fun ω ↦ ?_
    split_ifs with hfin_ω
    · rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
      have hfr := hexit_bdy ω hfin_ω
      rw [hbdy_eq _ hfr]
      exact hQ_bdd _ hfr.1
    · rw [abs_zero]; exact hB_Q
  rw [isExitDiffusion_iff]
  refine ⟨Filter.Eventually.of_forall hX0, ?_, ?_, htrans, hcost_intOn, hcost_dom, hterm_int,
    ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun ω s hs ↦ ?_
    have hs' := (mem_exitInterval_iff _ _ _).mp hs
    have hmemD : X s ω ∈ D := mem_of_lt_firstExitTime hs'.1 hs'.2
    exact ⟨hmemD, hα_U s ω (subset_closure hmemD)⟩
  · exact Filter.Eventually.of_forall fun ω hfin_ω ↦ hexit_bdy ω hfin_ω
  · intro T hT
    refine ⟨?_, ?_, ?_⟩
    · have hm : Measurable (stoppedDiscountedValue 0 Q X τ T) := by
        have heq : stoppedDiscountedValue 0 Q X τ T =
            fun ω ↦ Q (X (stoppedTime τ T ω) ω) := by
          ext ω; simp [stoppedDiscountedValue_apply]
        rw [heq]
        have hst_meas : Measurable (stoppedTime τ T) := by
          have : stoppedTime τ T = fun ω ↦ (min (ENNReal.ofReal T) (τ ω)).toReal := by
            ext ω; exact stoppedTime_apply τ T ω
          rw [this]
          exact ENNReal.measurable_toReal.comp (measurable_const.min hτ_meas)
        exact hQ_meas.comp (hX_joint.comp (hst_meas.prodMk measurable_id))
      refine Integrable.of_bound hm.aestronglyMeasurable B_Q ?_
      filter_upwards [hτ_fin] with ω hfin_ω
      rw [stoppedDiscountedValue_apply, neg_zero, zero_mul, Real.exp_zero, one_mul,
        Real.norm_eq_abs]
      exact hQ_bdd _ (hmem_stop T hT ω hfin_ω)
    · have hm : Measurable (fun ω ↦ ∫ s in (0 : ℝ)..stoppedTime τ T ω,
          Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω)) := by
        have heq : (fun ω ↦ ∫ s in (0 : ℝ)..stoppedTime τ T ω,
            Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω)) =
            fun ω ↦ ∫ s : ℝ, (if 0 < s ∧ s ≤ stoppedTime τ T ω then
              f (X s ω) (α s ω) else 0) ∂volume := by
          ext ω
          rw [intervalIntegral.integral_of_le (stoppedTime_nonneg τ T ω),
            ← integral_indicator measurableSet_Ioc]
          congr 1; ext s
          simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
          by_cases hs : s ∈ Ioc 0 (stoppedTime τ T ω)
          · rw [indicator_of_mem hs, ite_eq_left (mem_Ioc.mp hs)]
          · rw [indicator_of_notMem hs, ite_eq_right (by simpa [mem_Ioc] using hs)]
        rw [heq]
        have hst_meas : Measurable (stoppedTime τ T) := by
          have : stoppedTime τ T = fun ω ↦ (min (ENNReal.ofReal T) (τ ω)).toReal := by
            ext ω; exact stoppedTime_apply τ T ω
          rw [this]
          exact ENNReal.measurable_toReal.comp (measurable_const.min hτ_meas)
        have hset_meas : MeasurableSet {p : MultiWienerSpace κ × ℝ |
            0 < p.2 ∧ p.2 ≤ stoppedTime τ T p.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd (hst_meas.comp measurable_fst))
        have hprod_meas : Measurable fun p : MultiWienerSpace κ × ℝ ↦
            if 0 < p.2 ∧ p.2 ≤ stoppedTime τ T p.1 then f (X p.2 p.1) (α p.2 p.1) else 0 :=
          Measurable.ite hset_meas
            (hf_meas.comp ((hX_joint.comp (measurable_snd.prodMk measurable_fst)).prodMk
              (hα_joint.comp (measurable_snd.prodMk measurable_fst))))
            measurable_const
        exact hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
      refine integrable_of_measurable_bdd hm (C := B_f * T) fun ω ↦ ?_
      rw [intervalIntegral.integral_of_le (stoppedTime_nonneg τ T ω), integral_Ioc_eq_integral_Ioo]
      have hst_le_T : stoppedTime τ T ω ≤ T := stoppedTime_le_of_nonneg hT ω
      have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume)
        (s := Ioo 0 (stoppedTime τ T ω)) (C := B_f)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
        (f := fun s ↦ Real.exp (-(0 : ℝ) * s) * f (X s ω) (α s ω))
        (fun s hs ↦ by
          have hs_lt_tau : ENNReal.ofReal s < τ ω := ((lt_stoppedTime_iff hs.1.le).1 hs.2).2
          have hmemD : X s ω ∈ D := mem_of_lt_firstExitTime hs.1.le hs_lt_tau
          rw [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
          exact hf_bdd _ (subset_closure hmemD) _ (hα_U s ω (subset_closure hmemD)))
      rw [Real.norm_eq_abs, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (stoppedTime_nonneg τ T ω)] at hbd
      exact le_trans hbd (by linarith [mul_le_mul_of_nonneg_left hst_le_T hB_f])
    · have hm : Measurable (fun ω ↦ if τ ω ≤ ENNReal.ofReal T then
          Real.exp (-(0 : ℝ) * (τ ω).toReal) * g (X (τ ω).toReal ω) else 0) := by
        simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
        exact Measurable.ite (measurableSet_le hτ_meas measurable_const)
          (hg_meas.comp
            (hX_joint.comp ((ENNReal.measurable_toReal.comp hτ_meas).prodMk measurable_id)))
          measurable_const
      exact hm.aestronglyMeasurable
  · intro T hT
    let I : (ℝ → MultiWienerSpace κ → Fin d' → ℝ) → ℝ → MultiWienerSpace κ → ℝ := fun _ t ω ↦
      stoppedDiscountedValue 0 Q X τ t ω - stoppedDiscountedValue 0 Q X τ 0 ω -
        ∫ s in (0 : ℝ)..t, stoppedGeneratorDrift b Φ 0 Q X α τ s ω
    have hdrift_bdd : ∀ s : ℝ, ∀ ω, |stoppedGeneratorDrift b Φ 0 Q X α τ s ω| ≤ B_L := by
      intro s ω
      rw [stoppedGeneratorDrift_apply]
      split_ifs with hlt
      · rw [neg_zero, zero_mul, Real.exp_zero, one_mul]
        have hs0 : 0 ≤ s ∨ s < 0 := le_or_gt 0 s
        have hmemD : X s ω ∈ D := by
          rcases hs0 with hs0 | hs0
          · rw [max_eq_left hs0] at hlt
            exact mem_of_lt_firstExitTime hs0 hlt
          · rw [hX_neg ω s hs0, hX0]; exact hx₀
        exact hL_bdd _ (subset_closure hmemD) _ (hα_U s ω (subset_closure hmemD))
      · rw [abs_zero]; exact hB_L
    have hdrift_meas_ω : ∀ ω, Measurable fun s : ℝ ↦
        stoppedGeneratorDrift b Φ 0 Q X α τ s ω := fun ω ↦ by
      have heq : (fun s : ℝ ↦ stoppedGeneratorDrift b Φ 0 Q X α τ s ω) =
          fun s : ℝ ↦ if ENNReal.ofReal (max s 0) < τ ω then
            homEllipticOp b Φ 0 (α s ω) Q (X s ω) else 0 := by
        ext s; simp [stoppedGeneratorDrift_apply]
      rw [heq]
      exact Measurable.ite
        (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.max measurable_const))
          measurable_const)
        (hL_meas.comp ((hX_meas_r ω).prodMk (hα_meas_r ω)))
        measurable_const
    have hdrift_int : ∀ ω, IntervalIntegrable
        (fun s ↦ stoppedGeneratorDrift b Φ 0 Q X α τ s ω) volume 0 T := fun ω ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      have : Fact (volume (Ioc (0 : ℝ) T) < ⊤) := by
        rw [Real.volume_Ioc]; exact ⟨ENNReal.ofReal_lt_top⟩
      exact Integrable.of_bound (hdrift_meas_ω ω).aestronglyMeasurable B_L
        (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs]; exact hdrift_bdd s ω)
    have hdrift_int_meas : Measurable
        (fun ω ↦ ∫ s in (0 : ℝ)..T, stoppedGeneratorDrift b Φ 0 Q X α τ s ω) := by
      have heq : (fun ω ↦ ∫ s in (0 : ℝ)..T, stoppedGeneratorDrift b Φ 0 Q X α τ s ω) =
          fun ω ↦ ∫ s : ℝ, (if 0 < s ∧ s ≤ T then
            if ENNReal.ofReal (max s 0) < τ ω then
              homEllipticOp b Φ 0 (α s ω) Q (X s ω) else 0
            else 0) ∂volume := by
        ext ω
        rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
        congr 1; ext s
        by_cases hs : s ∈ Ioc 0 T
        · rw [indicator_of_mem hs, ite_eq_left (mem_Ioc.mp hs)]
          simp [stoppedGeneratorDrift_apply]
        · rw [indicator_of_notMem hs]
          exact (ite_eq_right (by simpa [mem_Ioc] using hs)).symm
      rw [heq]
      have hset_meas : MeasurableSet {p : MultiWienerSpace κ × ℝ |
          ENNReal.ofReal (max p.2 0) < τ p.1} :=
        measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.max measurable_const))
          (hτ_meas.comp measurable_fst)
      have hprod_meas : Measurable fun p : MultiWienerSpace κ × ℝ ↦
          if 0 < p.2 ∧ p.2 ≤ T then
            if ENNReal.ofReal (max p.2 0) < τ p.1 then
              homEllipticOp b Φ 0 (α p.2 p.1) Q (X p.2 p.1) else 0
          else 0 :=
        Measurable.ite
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const))
          (Measurable.ite hset_meas
            (hL_meas.comp
              ((hX_joint.comp (measurable_snd.prodMk measurable_fst)).prodMk
                (hα_joint.comp (measurable_snd.prodMk measurable_fst))))
            measurable_const)
          measurable_const
      exact hprod_meas.stronglyMeasurable.integral_prod_right'.measurable
    have hdrift_int_P : Integrable
        (fun ω ↦ ∫ s in (0 : ℝ)..T, stoppedGeneratorDrift b Φ 0 Q X α τ s ω) P := by
      refine integrable_of_measurable_bdd hdrift_int_meas (C := B_L * T) fun ω ↦ ?_
      rw [intervalIntegral.integral_of_le hT]
      have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 T)
        (C := B_L) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (f := fun s ↦ stoppedGeneratorDrift b Φ 0 Q X α τ s ω)
        (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hdrift_bdd s ω)
      rw [Real.norm_eq_abs, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hT] at hbd
      exact hbd
    have hZ_T_int : Integrable (stoppedDiscountedValue 0 Q X τ T) P := by
      have hm : Measurable (stoppedDiscountedValue 0 Q X τ T) := by
        have heq : stoppedDiscountedValue 0 Q X τ T = fun ω ↦ Q (X (stoppedTime τ T ω) ω) := by
          ext ω; simp [stoppedDiscountedValue_apply]
        rw [heq]
        have hst_meas : Measurable (stoppedTime τ T) := by
          have : stoppedTime τ T = fun ω ↦ (min (ENNReal.ofReal T) (τ ω)).toReal := by
            ext ω; exact stoppedTime_apply τ T ω
          rw [this]
          exact ENNReal.measurable_toReal.comp (measurable_const.min hτ_meas)
        exact hQ_meas.comp (hX_joint.comp (hst_meas.prodMk measurable_id))
      refine Integrable.of_bound hm.aestronglyMeasurable B_Q ?_
      filter_upwards [hτ_fin] with ω hfin_ω
      rw [stoppedDiscountedValue_apply, neg_zero, zero_mul, Real.exp_zero, one_mul,
        Real.norm_eq_abs]
      exact hQ_bdd _ (hmem_stop T hT ω hfin_ω)
    have hZ_0_int : Integrable (stoppedDiscountedValue 0 Q X τ 0) P := by
      have heq : stoppedDiscountedValue 0 Q X τ 0 = fun _ ↦ Q x₀ := by
        ext ω; rw [stoppedDiscountedValue_zero, hX0]
      rw [heq]; exact integrable_const _
    refine ⟨I, ?_, (hZ_T_int.sub hZ_0_int).sub hdrift_int_P, ?_,
      Filter.Eventually.of_forall hdrift_int⟩
    · rw [hasStoppedItoDynkinExpansion_iff]
      intro t _ ω; dsimp [I]; ring
    · let t₀ : ℝ≥0 := Real.toNNReal T
      have ht₀_coe : (t₀ : ℝ) = T := Real.coe_toNNReal T hT
      let a_stop : ℝ≥0 → MultiWienerSpace κ → ℝ := fun r ω ↦
        if (r : WithTop ℝ≥0) ≤ τW ω then
          homEllipticOp b Φ 0 (α (r : ℝ) ω) Q (X (r : ℝ) ω) else 0
      have ha_stop_bdd : ∀ r ω, |a_stop r ω| ≤ B_L := fun r ω ↦ by
        change |if (r : WithTop ℝ≥0) ≤ τW ω then
          homEllipticOp b Φ 0 (α (r : ℝ) ω) Q (X (r : ℝ) ω) else 0| ≤ B_L
        by_cases hle : (r : WithTop ℝ≥0) ≤ τW ω
        · rw [ite_eq_left hle]
          have hcl := hmem_cl r ω hle
          exact hL_bdd _ hcl _ (hα_U (r : ℝ) ω hcl)
        · rw [ite_eq_right hle, abs_zero]; exact hB_L
      have hstop_bdd : ∀ r : ℝ≥0, ∀ ω,
          |MeasureTheory.stoppedProcess (fun (u : ℝ≥0) ω' ↦ Q (X (u : ℝ) ω')) τW r ω| ≤ B_Q := by
        intro r ω
        by_cases hle : (r : WithTop ℝ≥0) ≤ τW ω
        · rw [stoppedProcess_eq_of_le hle]; exact hQ_bdd _ (hmem_cl r ω hle)
        · rw [stoppedProcess_eq_of_ge (le_of_not_ge hle)]
          cases htw : τW ω with
          | top => exact absurd (htw ▸ le_top) hle
          | coe w => exact hQ_bdd _ (hmem_cl w ω (htw ▸ le_rfl))
      have ha_int : Integrable (fun ω ↦ ∫ r in Ioc 0 t₀, |a_stop r ω| ∂nnvolume) P := by
        have hnorm_pred : IsStronglyPredictable (multiWienerFiltration κ)
            (fun r ω ↦ |a_stop r ω|) := hQ_ito.isStronglyPredictable_drift.norm
        have hm : AEStronglyMeasurable
            (fun ω ↦ ∫ r in Ioc 0 t₀, |a_stop r ω| ∂nnvolume) P :=
          (((isStronglyPredictable_integral_Ioc hnorm_pred).stronglyAdapted
            t₀).mono ((multiWienerFiltration κ).le t₀)).aestronglyMeasurable
        refine Integrable.of_bound hm (B_L * (t₀ : ℝ)) (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hbd := norm_setIntegral_le_of_norm_le_const (μ := nnvolume) (s := Ioc 0 t₀)
          (C := B_L) (by simp [nnvolume_Ioc]) (f := fun r ↦ |a_stop r ω|)
          (fun r _ ↦ by rw [Real.norm_eq_abs, abs_abs]; exact ha_stop_bdd r ω)
        rwa [Measure.real, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal] at hbd
      have heq_ito := hQ_ito.expectation_eq_of_bdd t₀
        (Filter.Eventually.of_forall fun ω r _ ↦ hstop_bdd r ω) ha_int
      have hZ0_int_val : ∫ ω, stoppedDiscountedValue 0 Q X τ 0 ω ∂P = Q x₀ := by
        have heq : stoppedDiscountedValue 0 Q X τ 0 = fun _ ↦ Q x₀ := by
          ext ω; rw [stoppedDiscountedValue_zero, hX0]
        rw [heq, integral_const, probReal_univ, one_smul]
      have hZT_ae : stoppedDiscountedValue 0 Q X τ T =ᵐ[P]
          MeasureTheory.stoppedProcess (fun (r : ℝ≥0) ω' ↦ Q (X (r : ℝ) ω')) τW t₀ := by
        filter_upwards [hτ_fin] with ω hfin_ω
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hfin_ω
        have hw_eq : τ ω = (w : ℝ≥0∞) := hw
        have htau := hτ_eq ω
        cases htw : τW ω with
        | top =>
          simp only [htw] at htau
          exact absurd htau hfin_ω
        | coe u =>
          have hwu : w = u := ENNReal.coe_inj.mp (by rw [← hw_eq]; simpa [τ, htw] using htau)
          subst hwu
          rw [stoppedDiscountedValue_apply, neg_zero, zero_mul, Real.exp_zero, one_mul]
          by_cases hlt : t₀ < w
          · have hle_top : (t₀ : WithTop ℝ≥0) ≤ τW ω := by
              rw [htw]; exact WithTop.coe_le_coe.mpr hlt.le
            have hlt_tau : ENNReal.ofReal T < τ ω := by
              rw [← ht₀_coe, ENNReal.ofReal_coe_nnreal, hw_eq]; exact ENNReal.coe_lt_coe.mpr hlt
            rw [stoppedTime_eq_of_lt hT hlt_tau, stoppedProcess_eq_of_le hle_top, ht₀_coe]
          · push Not at hlt
            have hge_top : τW ω ≤ (t₀ : WithTop ℝ≥0) := by
              rw [htw]; exact WithTop.coe_le_coe.mpr hlt
            have hle_tau : τ ω ≤ ENNReal.ofReal T := by
              rw [← ht₀_coe, ENNReal.ofReal_coe_nnreal, hw_eq]; exact ENNReal.coe_le_coe.mpr hlt
            rw [stoppedTime_eq_of_le hle_tau, stoppedProcess_eq_of_ge hge_top,
              hw_eq, ENNReal.coe_toReal, show (τW ω).untopA = w by rw [htw]; rfl]
      have hdrift_ae : (fun ω ↦ ∫ s in (0 : ℝ)..T, stoppedGeneratorDrift b Φ 0 Q X α τ s ω) =ᵐ[P]
          fun ω ↦ ∫ r in Ioc 0 t₀, a_stop r ω ∂nnvolume := by
        filter_upwards [hτ_fin] with ω hfin_ω
        obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hfin_ω
        have hw_eq : τ ω = (w : ℝ≥0∞) := hw
        have htau := hτ_eq ω
        cases htw : τW ω with
        | top =>
          simp only [htw] at htau
          exact absurd htau hfin_ω
        | coe u =>
          have hwu : w = u := ENNReal.coe_inj.mp (by rw [← hw_eq]; simpa [τ, htw] using htau)
          subst hwu
          have ha_congr : ∫ r in Ioc 0 t₀, a_stop r ω ∂nnvolume =
              ∫ r in Ioc 0 t₀, (if (Real.toNNReal (r : ℝ) : WithTop ℝ≥0) ≤ τW ω then
                homEllipticOp b Φ 0 (α (r : ℝ) ω) Q (X (r : ℝ) ω) else 0) ∂nnvolume := by
            congr 1; ext r; dsimp [a_stop]; rw [Real.toNNReal_coe]
          rw [ha_congr, setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t₀)
            (fun s : ℝ ↦ if (Real.toNNReal s : WithTop ℝ≥0) ≤ τW ω then
              homEllipticOp b Φ 0 (α s ω) Q (X s ω) else 0), NNReal.coe_zero, ht₀_coe]
          rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          have hae_ne : ∀ᵐ s : ℝ ∂volume, s ≠ (w : ℝ) := by
            rw [ae_iff]; simp [measure_singleton]
          filter_upwards [hae_ne] with s hne hs
          have hs0 : 0 ≤ s := hs.1.le
          rw [stoppedGeneratorDrift_apply, max_eq_left hs0, neg_zero, zero_mul, Real.exp_zero,
            one_mul, hw_eq, htw, ← ENNReal.ofReal_coe_nnreal]
          by_cases hsu : s < (w : ℝ)
          · have h1 : ENNReal.ofReal s < ENNReal.ofReal (w : ℝ) :=
              (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0).mpr hsu
            have h2 : (Real.toNNReal s : WithTop ℝ≥0) ≤ (w : WithTop ℝ≥0) :=
              WithTop.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hsu.le)
            rw [ite_eq_left h1, ite_eq_left h2]
          · have hgt : (w : ℝ) < s := lt_of_le_of_ne (not_lt.mp hsu) hne.symm
            have h1 : ¬ ENNReal.ofReal s < ENNReal.ofReal (w : ℝ) :=
              not_lt.mpr (ENNReal.ofReal_le_ofReal hgt.le)
            have h2 : ¬ (Real.toNNReal s : WithTop ℝ≥0) ≤ (w : WithTop ℝ≥0) :=
              not_le.mpr (WithTop.coe_lt_coe.mpr (by
                rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s hs0]; exact hgt))
            rw [ite_eq_right h1, ite_eq_right h2]
      change ∫ ω, MeasureTheory.stoppedProcess (fun (r : ℝ≥0) ω' ↦ Q (X (r : ℝ) ω')) τW t₀ ω ∂P =
        (∫ _ω, Q x₀ ∂P) + ∫ ω, (∫ r in Ioc 0 t₀, a_stop r ω ∂nnvolume) ∂P at heq_ito
      rw [integral_const, probReal_univ, one_smul] at heq_ito
      dsimp [I]
      have hZ_sub_int : Integrable (fun ω ↦
          stoppedDiscountedValue 0 Q X τ T ω - stoppedDiscountedValue 0 Q X τ 0 ω) P :=
        hZ_T_int.sub hZ_0_int
      change ∫ ω, ((stoppedDiscountedValue 0 Q X τ T ω - stoppedDiscountedValue 0 Q X τ 0 ω) -
        ∫ s in (0 : ℝ)..T, stoppedGeneratorDrift b Φ 0 Q X α τ s ω) ∂P = 0
      rw [integral_sub hZ_sub_int hdrift_int_P, integral_sub hZ_T_int hZ_0_int,
        integral_congr_ae hZT_ae, hZ0_int_val, integral_congr_ae hdrift_ae]
      linarith

end Papers.arxiv_2305_17112

end
end
