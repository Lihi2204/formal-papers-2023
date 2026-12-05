module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Does genetic diversity help survival?", arXiv:2307.09940,
   https://arxiv.org/abs/2307.09940. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09940.PoissonLimitPowerLawRects
public import Papers.arxiv_2307_09940.PoissonLimitUniform
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Poisson Process Vague Convergence in the Power-Law Regime

This module proves Theorem 5 (`main.tex` lines 217–220 and lines 301–316) in the power-law
regime ($C \sim \mathrm{Beta}(1 - \alpha, 1)$, density $(1 - \alpha) x^{-\alpha}$ on $(0, 1)$,
$0 < \alpha < 1$, under the repaired spatial scaling exponent $\beta = 1 + \alpha$):
1. `tendsto_jointPowerLawRescaledPointMeasure_poisson`: joint vague convergence of the stacked
   rescaled point process `jointPowerLawRescaledPointMeasure c G α a L` on
   $\mathrm{Fin}\, n \times (\mathbb{R}_{\ge 0} \times \mathbb{R})$ to a Poisson random measure
   with intensity `jointPowerLawIntensityMeasure α a`.
2. `powerLawSliceLocallyFiniteMeasure`: continuous projection extracting the $i$-th location slice
   from `LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))` to `LocallyFiniteMeasure (ℝ≥0 × ℝ)`.
3. `isPoissonRandomMeasure_powerLawSliceMeasure` and `iIndepFun_powerLawSliceMeasure`: the
   coordinates of `(jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw` under
   `powerLawSliceLocallyFiniteMeasure` are independent Poisson random measures on
   $\mathbb{R}_{\ge 0} \times \mathbb{R}$ with marginal intensity measures
   `powerLawIntensityMeasure α (a i)`.
4. `tendsto_pi_powerLawRescaledPointMeasure_poisson` and
   `tendsto_powerLawRescaledPointMeasure_poisson`: joint tuple convergence in distribution of
   $(i \mapsto \text{powerLawRescaledPointMeasure } c\; G\; \alpha\; (a_i)\; L)$ to the product of
   independent marginal Poisson process laws, as well as single-location marginal vague convergence.
5. `exists_intendedDomain_poissonLimit`: intended-domain non-vacuity witness instantiating Theorem 5
   in both the uniform $(0, 1)$ case (`CanonicalOmega`, `TauCeti.Probability.uniformMeasure 0 1`)
   and the power-law $\alpha = 1/2$ case (`CanonicalOmega`, `betaMeasure (1 / 2) 1`).

## Main declarations

* `Papers.arxiv_2307_09940.tendsto_jointPowerLawRescaledPointMeasure_poisson`
* `Papers.arxiv_2307_09940.powerLawSliceLocallyFiniteMeasure`
* `Papers.arxiv_2307_09940.isPoissonRandomMeasure_powerLawSliceMeasure`
* `Papers.arxiv_2307_09940.iIndepFun_powerLawSliceMeasure`
* `Papers.arxiv_2307_09940.tendsto_pi_powerLawRescaledPointMeasure_poisson`
* `Papers.arxiv_2307_09940.tendsto_powerLawRescaledPointMeasure_poisson`
* `Papers.arxiv_2307_09940.exists_intendedDomain_poissonLimit`

## Source correspondence

* Section 4.2 (`main.tex` lines 217–220, 301–316): convergence in distribution of the rescaled
  power-law point processes $\{\tilde{A}_\infty^{(a, L)}, a > 0\}$ to independent non-homogeneous
  Poisson processes on $[0, +\infty) \times \mathbb{R}$ with marginal intensity measures
  $\frac{1 - \alpha}{a^\alpha} e^{-a s}\, ds\, dy$.

## Formalization Notes

* In `main.tex` line 306, the spatial scaling exponent is stated as $\beta = 1 / (1 - \alpha)$
  instead of $\beta = 1 + \alpha$; all power-law scaling results here use the repaired exponent
  $\beta = 1 + \alpha$.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal Nat NNReal Topology

namespace Papers.arxiv_2307_09940

private lemma lintegral_eval_poissonLocallyFiniteLaw {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (Λ : Measure X) [IsLocallyFiniteMeasure Λ]
    {K : Set X} (hKm : MeasurableSet K) (hfin : Λ K < ∞) :
    (∫⁻ μ : LocallyFiniteMeasure X, (μ : Measure X) K
      ∂(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X))) = Λ K := by
  have hprm := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw Λ
  have hlaw := hprm.hasLaw hKm hfin
  have h1 :
      (∫⁻ x : ℝ≥0∞, x
        ∂(Measure.map (fun μ : LocallyFiniteMeasure X ↦ (μ : Measure X) K)
          (Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)))) =
      ∫⁻ μ : LocallyFiniteMeasure X, (μ : Measure X) K
        ∂(Λ.poissonLocallyFiniteLaw : Measure (LocallyFiniteMeasure X)) :=
    lintegral_map' measurable_id.aemeasurable hlaw.aemeasurable
  have h2 :
      (∫⁻ x : ℝ≥0∞, x
        ∂((ProbabilityTheory.poissonMeasure (Λ K).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞))) =
      ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(ProbabilityTheory.poissonMeasure (Λ K).toNNReal) :=
    lintegral_map measurable_id (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ≥0∞))
  rw [← h1, hlaw.map_eq, h2, TauCeti.Probability.lintegral_natCast_poissonMeasure,
    ENNReal.coe_toNNReal hfin.ne]

private lemma measure_finsetSum_apply {X ι : Type*} [MeasurableSpace X]
    (s : Finset ι) (μ : ι → Measure X) (E : Set X) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

private lemma isLocallyFiniteMeasure_sliceMap {n : ℕ} (i : Fin n)
    (ν : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))) :
    IsLocallyFiniteMeasure (((ν : Measure (Fin n × (ℝ≥0 × ℝ))).restrict
      ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i})).map Prod.snd) := by
  refine ⟨fun q₀ ↦ ?_⟩
  obtain ⟨U, hUq, hU⟩ := (ν : Measure (Fin n × (ℝ≥0 × ℝ))).finiteAt_nhds (i, q₀)
  have hcont : ContinuousAt (fun q : ℝ≥0 × ℝ ↦ (i, q)) q₀ :=
    (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨W, hWU, hWopen, hqW⟩ := mem_nhds_iff.mp (hcont.preimage_mem_nhds hUq)
  refine ⟨W, hWopen.mem_nhds hqW, ?_⟩
  rw [Measure.map_apply measurable_snd hWopen.measurableSet,
    Measure.restrict_apply (measurable_snd hWopen.measurableSet)]
  have hsub : Prod.snd ⁻¹' W ∩ {p : Fin n × (ℝ≥0 × ℝ) | p.1 = i} ⊆ U := by
    rintro ⟨i', q⟩ ⟨hq, hi'⟩
    dsimp only [Set.mem_preimage, Set.mem_ofPred_eq] at hq hi'
    subst hi'
    exact hWU hq
  exact (measure_mono hsub).trans_lt hU

/-- Continuous slice map extracting the `i`-th location coordinate from a joint locally finite
measure on `Fin n × (ℝ≥0 × ℝ)` to `LocallyFiniteMeasure (ℝ≥0 × ℝ)`. -/
def powerLawSliceLocallyFiniteMeasure {n : ℕ} (i : Fin n)
    (ν : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))) : LocallyFiniteMeasure (ℝ≥0 × ℝ) :=
  mkLocallyFiniteMeasure
    (((ν : Measure (Fin n × (ℝ≥0 × ℝ))).restrict
      ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i})).map Prod.snd)
    (by exact isLocallyFiniteMeasure_sliceMap i ν)

/-- Definitional unfolding of `powerLawSliceLocallyFiniteMeasure`. -/
theorem powerLawSliceLocallyFiniteMeasure_def {n : ℕ} (i : Fin n)
    (ν : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))) :
    powerLawSliceLocallyFiniteMeasure i ν =
      mkLocallyFiniteMeasure
        (((ν : Measure (Fin n × (ℝ≥0 × ℝ))).restrict
          ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i})).map Prod.snd)
        (by exact isLocallyFiniteMeasure_sliceMap i ν) :=
  rfl

/-- Underlying measure of `powerLawSliceLocallyFiniteMeasure`. -/
@[simp, norm_cast]
theorem toMeasure_powerLawSliceLocallyFiniteMeasure {n : ℕ} (i : Fin n)
    (ν : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))) :
    ((powerLawSliceLocallyFiniteMeasure i ν : LocallyFiniteMeasure (ℝ≥0 × ℝ)) :
        Measure (ℝ≥0 × ℝ)) =
      ((ν : Measure (Fin n × (ℝ≥0 × ℝ))).restrict
        ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i})).map Prod.snd :=
  rfl

/-- Integrals of `f : C_c(ℝ≥0 × ℝ, ℝ)` against `powerLawSliceLocallyFiniteMeasure i ν` equal
integrals of the lifted compactly supported function against `ν`. -/
theorem integral_powerLawSliceLocallyFiniteMeasure {n : ℕ} (i : Fin n)
    (ν : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))) (f : C_c(ℝ≥0 × ℝ, ℝ)) :
    ∫ q, f q ∂(powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ)) =
      ∫ p, (if p.1 = i then f p.2 else 0) ∂(ν : Measure (Fin n × (ℝ≥0 × ℝ))) := by
  let _ := (powerLawSliceLocallyFiniteMeasure i ν).prop
  rw [toMeasure_powerLawSliceLocallyFiniteMeasure]
  have hf_int : Integrable f
      (powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ)) :=
    f.integrable
  rw [toMeasure_powerLawSliceLocallyFiniteMeasure] at hf_int
  rw [integral_map measurable_snd.aemeasurable hf_int.aestronglyMeasurable]
  have hS_meas : MeasurableSet ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i}) :=
    measurable_fst (measurableSet_singleton i)
  have hS_ind : (fun p : Fin n × (ℝ≥0 × ℝ) ↦ if p.1 = i then f p.2 else 0) =
      ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i}).indicator (fun p ↦ f p.2) := by
    ext ⟨i', q⟩
    by_cases hi' : i' = i <;> simp [hi']
  rw [← integral_indicator hS_meas, ← hS_ind]

private lemma integral_powerLawSlice_eq_compactMap {n : ℕ} (i : Fin n)
    (f : C_c(ℝ≥0 × ℝ, ℝ)) :
    ∃ F : C_c(Fin n × (ℝ≥0 × ℝ), ℝ), ∀ μ : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)),
      ∫ q, f q ∂(powerLawSliceLocallyFiniteMeasure i μ : Measure (ℝ≥0 × ℝ)) =
        ∫ p, F p ∂(μ : Measure (Fin n × (ℝ≥0 × ℝ))) := by
  let F : C_c(Fin n × (ℝ≥0 × ℝ), ℝ) :=
    { toFun := fun p ↦ if p.1 = i then f p.2 else 0
      continuous_toFun := by
        refine continuous_iff_continuousAt.mpr fun ⟨i', q⟩ ↦ ?_
        have hopen : IsOpen ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i'}) :=
          (isOpen_discrete {i'}).preimage continuous_fst
        by_cases hi' : i' = i
        · have hf_cont : ContinuousAt (fun p : Fin n × (ℝ≥0 × ℝ) ↦ f p.2) (i', q) :=
            (f.continuous.comp continuous_snd).continuousAt
          refine hf_cont.congr ?_
          filter_upwards [hopen.mem_nhds rfl] with p hp
          have hpi : p.1 = i := (hp : p.1 = i').trans hi'
          simp [hpi]
        · refine (continuousAt_const :
              ContinuousAt (fun _ : Fin n × (ℝ≥0 × ℝ) ↦ (0 : ℝ)) (i', q)).congr ?_
          filter_upwards [hopen.mem_nhds rfl] with p hp
          have hpi : p.1 ≠ i := fun h ↦ hi' ((hp : p.1 = i').symm.trans h)
          simp [hpi]
      hasCompactSupport' := by
        have hcomp : IsCompact (({i} : Set (Fin n)) ×ˢ tsupport f) :=
          isCompact_singleton.prod f.hasCompactSupport
        refine hcomp.of_isClosed_subset
          (isClosed_tsupport (fun p : Fin n × (ℝ≥0 × ℝ) ↦ if p.1 = i then f p.2 else 0)) ?_
        refine closure_minimal (fun ⟨i', q⟩ hq ↦ ?_) hcomp.isClosed
        simp only [Function.mem_support, ne_eq] at hq
        by_cases hi' : i' = i
        · subst hi'
          exact ⟨rfl, subset_tsupport _ (fun hf0 ↦ hq (by simp [hf0]))⟩
        · exact False.elim (hq (by simp [hi'])) }
  exact ⟨F, fun μ ↦ integral_powerLawSliceLocallyFiniteMeasure i μ f⟩

/-- Continuity of `powerLawSliceLocallyFiniteMeasure i` for the vague topology. -/
@[continuity]
theorem continuous_powerLawSliceLocallyFiniteMeasure {n : ℕ} (i : Fin n) :
    Continuous (powerLawSliceLocallyFiniteMeasure i) := by
  rw [continuous_iff_continuousAt]
  intro ν₀
  change Tendsto (powerLawSliceLocallyFiniteMeasure i) (𝓝 ν₀)
    (𝓝 (powerLawSliceLocallyFiniteMeasure i ν₀))
  rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  obtain ⟨F, hF⟩ := integral_powerLawSlice_eq_compactMap i f
  simp_rw [hF]
  exact (LocallyFiniteMeasure.continuous_integral F).continuousAt

/-- Measurability of `powerLawSliceLocallyFiniteMeasure i`. -/
@[fun_prop]
theorem measurable_powerLawSliceLocallyFiniteMeasure {n : ℕ} (i : Fin n) :
    Measurable (powerLawSliceLocallyFiniteMeasure i) :=
  (continuous_powerLawSliceLocallyFiniteMeasure i).measurable

/-- Slicing `jointPowerLawRescaledPointMeasure c G α a L ω` at index `i` recovers
`powerLawRescaledPointMeasure c G α (a i) L ω`. -/
@[simp]
theorem powerLawSliceLocallyFiniteMeasure_jointPowerLawRescaledPointMeasure
    {Ω : Type*} (c : ℕ → Ω → ℝ) (G : ℕ → Ω → ℕ)
    (α : ℝ) {n : ℕ} (a : Fin n → ℝ) (L : ℝ) (ω : Ω) (i : Fin n) :
    powerLawSliceLocallyFiniteMeasure i (jointPowerLawRescaledPointMeasure c G α a L ω) =
      powerLawRescaledPointMeasure c G α (a i) L ω := by
  refine LocallyFiniteMeasure.ext fun E hE ↦ ?_
  have hSi : MeasurableSet ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i}) :=
    measurable_fst (measurableSet_singleton i)
  rw [toMeasure_powerLawSliceLocallyFiniteMeasure,
    Measure.map_apply measurable_snd hE,
    Measure.restrict_apply (measurable_snd hE),
    toMeasure_jointPowerLawRescaledPointMeasure, measure_finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · rw [Measure.map_apply measurable_prodMk_left ((measurable_snd hE).inter hSi)]
    congr 1; ext q; simp
  · intro i' _ hi'
    rw [Measure.map_apply measurable_prodMk_left ((measurable_snd hE).inter hSi)]
    have hemp : Prod.mk i' ⁻¹' (Prod.snd ⁻¹' E ∩ {p : Fin n × (ℝ≥0 × ℝ) | p.1 = i}) = ∅ := by
      ext q; simp [hi']
    rw [hemp, measure_empty]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **Theorem 5 (Power-law joint vague convergence to stacked Poisson processes)** (`main.tex`
lines 217–220 and lines 301–316): when $C \sim \mathrm{Beta}(1 - \alpha, 1)$ ($0 < \alpha < 1$,
density $(1 - \alpha) x^{-\alpha}$ on $(0, 1)$), and $a_0, \dots, a_{n-1}$ are distinct positive
locations, the stacked rescaled point measure `jointPowerLawRescaledPointMeasure c G α a L`
converges in distribution (for the vague topology on
`LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))`) to
`(jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw`. -/
theorem tendsto_jointPowerLawRescaledPointMeasure_poisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {n : ℕ} {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a) :
    Tendsto (fun L : ℕ ↦
      (ProbabilityMeasure.map ⟨P, inferInstance⟩
          (jointPowerLawRescaledPointMeasure c G α a L) :
        ProbabilityMeasure (LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)))))
      atTop (𝓝 (jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw) := by
  classical
  have hlim_eq : (jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw =
      ProbabilityMeasure.map
        ⟨((jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw :
          Measure (LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)))), inferInstance⟩ id :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  rw [hlim_eq]
  let 𝒟 : Set C_c(Fin n × (ℝ≥0 × ℝ), ℝ) := {g : C_c(Fin n × (ℝ≥0 × ℝ), ℝ) | ∀ x, 0 ≤ g x}
  refine tendsto_probabilityMeasure_map_of_dense_laplace_of_bdd_expected_compact
    (P := fun _ : ℕ ↦ P)
    (ξ := fun L : ℕ ↦ jointPowerLawRescaledPointMeasure c G α a L)
    (ξ' := (id : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)) →
      LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))))
    (fun L ↦ measurable_jointPowerLawRescaledPointMeasure hc_meas hG_meas α a L)
    measurable_id (𝒟 := 𝒟) (fun _ hg ↦ hg)
    (fun f hf ↦ ⟨tsupport f, f.hasCompactSupport, Subset.rfl,
      fun _ hε ↦ ⟨f, hf, Subset.rfl, fun x ↦ by simpa using hε.le⟩⟩)
    (fun K hK ↦ ?_) (fun f hf ↦ ?_)
  · obtain ⟨v₀, hv₀⟩ :=
      (hK.image (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).bddAbove
    obtain ⟨b₀, hb₀⟩ :=
      (hK.image (continuous_snd.comp continuous_snd)).bddBelow
    obtain ⟨d₀, hd₀⟩ :=
      (hK.image (continuous_snd.comp continuous_snd)).bddAbove
    let V : ℝ := max v₀ 1
    let B : ℝ := min b₀ (-1)
    let D : ℝ := max d₀ 1
    have hV1 : 1 ≤ V := le_max_right _ _
    have hB_neg : B ≤ -1 := min_le_right _ _
    have hD1 : 1 ≤ D := le_max_right _ _
    have hBD : B ≤ D := by linarith
    let Box : Set (Fin n × (ℝ≥0 × ℝ)) :=
      {p : Fin n × (ℝ≥0 × ℝ) | (p.2.1 : ℝ) ≤ V ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D}
    have hK_sub : K ⊆ Box := fun p hp ↦
      ⟨(hv₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _),
       (min_le_left _ _).trans (hb₀ ⟨p, hp, rfl⟩),
       (hd₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
    let Csum : ℝ := ∑ i : Fin n, (1 - α) * (a i / 2) ^ (-α) * (D - B)
    let CΛsum : ℝ := ∑ i : Fin n, (1 - α) / (a i ^ α)
    have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1.le)
        (Real.rpow_nonneg (half_pos (ha_pos i)).le _)) (sub_nonneg.mpr hBD)
    have hCΛsum_nn : 0 ≤ CΛsum := Finset.sum_nonneg fun i _ ↦
      div_nonneg (sub_nonneg.mpr hα1.le) (Real.rpow_nonneg (ha_pos i).le α)
    let Cval : ℝ := max (Csum * (V + 1)) (CΛsum * V * (D - B))
    have hCval_nn : 0 ≤ Cval := le_max_of_le_left (mul_nonneg hCsum_nn (by linarith))
    let C : ℝ≥0 := ⟨Cval, hCval_nn⟩
    refine ⟨C, ?_, ?_⟩
    · have hlow_ev : ∀ i : Fin n, ∀ᶠ L : ℕ in atTop,
          a i / 2 ≤ a i + B / (L : ℝ) ^ α := by
        intro i
        have hlim : Tendsto (fun L : ℕ ↦ a i + B / (L : ℝ) ^ α) atTop (𝓝 (a i)) := by
          simpa using tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop
              ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop))
        exact (hlim.eventually (lt_mem_nhds (half_lt_self (ha_pos i)))).mono fun _ h ↦ h.le
      filter_upwards [eventually_ge_atTop 1, eventually_all.mpr hlow_ev] with L hL1 hlow
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have h1L_le1 : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hL1) hLpos.le
      have hBox_sub : Box ⊆
          {p : Fin n × (ℝ≥0 × ℝ) |
            (0 : ℝ) ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ V ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D} :=
        fun p hp ↦ ⟨p.2.1.2, hp.1, hp.2.1, hp.2.2⟩
      calc (∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) K ∂P)
          ≤ ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) Box ∂P :=
            lintegral_mono fun ω ↦ measure_mono hK_sub
        _ ≤ ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ)))
              {p : Fin n × (ℝ≥0 × ℝ) |
                (0 : ℝ) ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ V ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D} ∂P :=
            lintegral_mono fun ω ↦ measure_mono hBox_sub
        _ ≤ ENNReal.ofReal (Csum * (V - 0 + 1 / (L : ℝ))) :=
            jointPowerLawRescaledPointMeasure_box_lintegral_le hc_meas hG_meas hα0 hα1
              ha_pos hc_law hLpos le_rfl (zero_le_one.trans hV1) hBD hlow
        _ ≤ ENNReal.ofReal (Csum * (V + 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr; linarith
        _ ≤ ENNReal.ofReal Cval := ENNReal.ofReal_le_ofReal (le_max_left _ _)
        _ = C := ENNReal.ofReal_coe_nnreal (p := C)
    · have hΛ_box : jointPowerLawIntensityMeasure α a Box ≤
          ENNReal.ofReal (CΛsum * V * (D - B)) := by
        have hBox_sub : Box ⊆
            {p : Fin n × (ℝ≥0 × ℝ) |
              (0 : ℝ) ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ V ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D} :=
          fun p hp ↦ ⟨p.2.1.2, hp.1, hp.2.1, hp.2.2⟩
        simpa [CΛsum] using (measure_mono hBox_sub).trans
          (jointPowerLawIntensityMeasure_box_le hα1 ha_pos le_rfl (zero_le_one.trans hV1) hBD)
      have hΛ_K : jointPowerLawIntensityMeasure α a K ≤ C := by
        calc jointPowerLawIntensityMeasure α a K
            ≤ jointPowerLawIntensityMeasure α a Box := measure_mono hK_sub
          _ ≤ ENNReal.ofReal (CΛsum * V * (D - B)) := hΛ_box
          _ ≤ ENNReal.ofReal Cval := ENNReal.ofReal_le_ofReal (le_max_right _ _)
          _ = C := ENNReal.ofReal_coe_nnreal (p := C)
      calc (∫⁻ μ : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)),
              (μ : Measure (Fin n × (ℝ≥0 × ℝ))) K
              ∂((jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw :
                Measure (LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)))))
          = jointPowerLawIntensityMeasure α a K :=
            lintegral_eval_poissonLocallyFiniteLaw (jointPowerLawIntensityMeasure α a)
              hK.isClosed.measurableSet hK.measure_lt_top
        _ ≤ C := hΛ_K
  · dsimp only [𝒟] at hf
    simp only [id_eq,
      Measure.integral_exp_neg_poissonLocallyFiniteLaw (jointPowerLawIntensityMeasure α a) hf]
    obtain ⟨v₀_raw, hv₀⟩ :=
      (f.hasCompactSupport.image
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).bddAbove
    obtain ⟨b₀_raw, hb₀⟩ :=
      (f.hasCompactSupport.image (continuous_snd.comp continuous_snd)).bddBelow
    obtain ⟨d₀_raw, hd₀⟩ :=
      (f.hasCompactSupport.image (continuous_snd.comp continuous_snd)).bddAbove
    let V : ℝ := max v₀_raw 1
    let B : ℝ := min b₀_raw (-1)
    let D : ℝ := max d₀_raw 1
    have hV1 : 1 ≤ V := le_max_right _ _
    have hB_neg : B ≤ -1 := min_le_right _ _
    have hD1 : 1 ≤ D := le_max_right _ _
    have hVpos : 0 < V := zero_lt_one.trans_le hV1
    have hBD : B < D := by linarith
    let K : Set (Fin n × (ℝ≥0 × ℝ)) :=
      {p : Fin n × (ℝ≥0 × ℝ) | (p.2.1 : ℝ) ≤ V ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D}
    have hK : IsCompact K := by
      have heq : K = (Set.univ : Set (Fin n)) ×ˢ
          ((Subtype.val ⁻¹' Set.Icc 0 V) ×ˢ Set.Icc B D) := by
        ext ⟨i, s, y⟩
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Set.mem_univ i, ⟨⟨s.2, h1⟩, ⟨h2, h3⟩⟩⟩,
          fun ⟨_, ⟨⟨_, h1⟩, ⟨h2, h3⟩⟩⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [heq]
      exact isCompact_univ.prod
        ((isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc).prod
          isCompact_Icc)
    have hfs : tsupport f ⊆ K := fun p hp ↦
      ⟨(hv₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _),
       (min_le_left _ _).trans (hb₀ ⟨p, hp, rfl⟩),
       (hd₀ ⟨p, hp, rfl⟩).trans (le_max_left _ _)⟩
    obtain ⟨Mf_raw, hMf_raw⟩ :=
      (f.hasCompactSupport.image f.continuous).bddAbove
    let Mf : ℝ := max Mf_raw 1
    have hMf1 : 1 ≤ Mf := le_max_right _ _
    have hf_le : ∀ x, f x ≤ Mf := fun x ↦ by
      by_cases hx : x ∈ tsupport f
      · exact (hMf_raw ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx]
        exact zero_le_one.trans hMf1
    let Csum : ℝ := ∑ i : Fin n, (1 - α) * (a i / 2) ^ (-α) * (D - B)
    let CΛsum : ℝ := ∑ i : Fin n, (1 - α) / (a i ^ α)
    have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1.le)
        (Real.rpow_nonneg (half_pos (ha_pos i)).le _)) (sub_nonneg.mpr hBD.le)
    have hCΛsum_nn : 0 ≤ CΛsum := Finset.sum_nonneg fun i _ ↦
      div_nonneg (sub_nonneg.mpr hα1.le) (Real.rpow_nonneg (ha_pos i).le α)
    let C₀ : ℝ := max (Csum * (V + 1)) (CΛsum * V * (D - B))
    have hC₀ : 0 ≤ C₀ := le_max_of_le_left (mul_nonneg hCsum_nn (by linarith))
    refine tendsto_laplace_of_simple_rect_approx
      (fun L ↦ measurable_jointPowerLawRescaledPointMeasure hc_meas hG_meas α a L)
      hf hK hfs hMf1 hf_le hC₀ fun ε hε ↦ ?_
    let K_slice : Set (ℝ≥0 × ℝ) :=
      {q : ℝ≥0 × ℝ | (q.1 : ℝ) ≤ V ∧ B ≤ q.2 ∧ q.2 ≤ D}
    have hK_slice : IsCompact K_slice := by
      have heq : K_slice = (Subtype.val ⁻¹' Set.Icc 0 V) ×ˢ Set.Icc B D := by
        ext ⟨s, y⟩
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨s.2, h1⟩, ⟨h2, h3⟩⟩, fun ⟨⟨_, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨h1, h2, h3⟩⟩
      rw [heq]
      exact (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc).prod
        isCompact_Icc
    have huc_i : ∀ i : Fin n, ∃ r > 0,
        ∀ q₁ ∈ K_slice, ∀ q₂ ∈ K_slice, dist q₁ q₂ < r →
          |f (i, q₁) - f (i, q₂)| < ε := fun i ↦ by
      have hcont_i : Continuous (fun q : ℝ≥0 × ℝ ↦ f (i, q)) :=
        f.continuous.comp (continuous_const.prodMk continuous_id)
      obtain ⟨rᵢ, hrᵢ, hucᵢ⟩ := Metric.uniformContinuousOn_iff.mp
        (hK_slice.uniformContinuousOn_of_continuous hcont_i.continuousOn) ε hε
      exact ⟨rᵢ, hrᵢ, fun q₁ hq₁ q₂ hq₂ hdist ↦ by
        simpa only [Real.dist_eq] using hucᵢ q₁ hq₁ q₂ hq₂ hdist⟩
    have hr_ex : ∃ r > 0, ∀ i : Fin n,
        ∀ q₁ ∈ K_slice, ∀ q₂ ∈ K_slice, dist q₁ q₂ < r →
          |f (i, q₁) - f (i, q₂)| < ε := by
      choose r_fn hr_fn huc_fn using huc_i
      rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with h_empty | h_ne
      · refine ⟨1, zero_lt_one, fun i ↦ False.elim ?_⟩
        have hmem := Finset.mem_univ i
        rw [h_empty] at hmem
        exact Finset.notMem_empty i hmem
      · let rmin : ℝ := (Finset.univ : Finset (Fin n)).inf' h_ne r_fn
        have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff h_ne).mpr fun i _ ↦ hr_fn i
        refine ⟨rmin, hrmin_pos, fun i q₁ hq₁ q₂ hq₂ hdist ↦ ?_⟩
        exact huc_fn i q₁ hq₁ q₂ hq₂ (hdist.trans_le (Finset.inf'_le r_fn (Finset.mem_univ i)))
    obtain ⟨r, hr, huc⟩ := hr_ex
    let scaleFac : ℝ := max (Csum + 1) (CΛsum + 1)
    have hscaleFac_pos : 0 < scaleFac := by positivity
    let δ : ℝ := min (V / 2) (min (r / 2) (ε / (4 * scaleFac * (D - B + 1))))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hVpos) (lt_min (half_pos hr) (div_pos hε (by positivity)))
    have hδV : δ < V := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hVpos)
    obtain ⟨m, _hm1, w, z, u_gap, v_gap, hwz_props, hI_disj, huv_props, huv_sum, hI_cov⟩ :=
      exists_disjoint_Icc_partition hδV (half_pos hr)
        (show 0 < ε / (4 * scaleFac * (D - B + 1)) by positivity)
    obtain ⟨K_cnt, _hK1, b, d, hbd_props, hJ_disj, hJ_cov⟩ :=
      exists_disjoint_Ioo_partition hBD (half_pos hr)
    let P_cnt : ℕ := m * (n * K_cnt)
    let e : Fin m × (Fin n × Fin K_cnt) ≃ Fin P_cnt :=
      (Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv
    let R_triple : Fin m × (Fin n × Fin K_cnt) → Set (Fin n × (ℝ≥0 × ℝ)) := fun jik ↦
      {p : Fin n × (ℝ≥0 × ℝ) | p.1 = jik.2.1 ∧
        w jik.1 ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ z jik.1 ∧
        b jik.2.2 < p.2.2 ∧ p.2.2 < d jik.2.2}
    let R : Fin P_cnt → Set (Fin n × (ℝ≥0 × ℝ)) := fun p ↦ R_triple (e.symm p)
    have hw_nn : ∀ j, 0 ≤ w j := fun j ↦ (hδ_pos.trans (hwz_props j).1).le
    let c_p : Fin P_cnt → ℝ := fun p ↦
      let jik := e.symm p
      f (jik.2.1, ⟨w jik.1, hw_nn jik.1⟩, b jik.2.2)
    let E_bad : Set (Fin n × (ℝ≥0 × ℝ)) := K \ (⋃ p : Fin P_cnt, R p)
    have hR_meas : ∀ p, MeasurableSet (R p) := fun p ↦ by
      let jik := e.symm p
      have heq : R p = ({jik.2.1} : Set (Fin n)) ×ˢ
          (({q : ℝ≥0 × ℝ | w jik.1 ≤ (q.1 : ℝ)} ∩
            {q : ℝ≥0 × ℝ | (q.1 : ℝ) ≤ z jik.1}) ∩
          ({q : ℝ≥0 × ℝ | b jik.2.2 < q.2} ∩
            {q : ℝ≥0 × ℝ | q.2 < d jik.2.2})) := by
        ext ⟨i, s, y⟩
        simp only [R, R_triple, Set.mem_prod, Set.mem_singleton_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq]
        tauto
      rw [heq]
      exact (measurableSet_singleton jik.2.1).prod
        ((((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Ici).inter
          ((NNReal.continuous_coe.measurable.comp measurable_fst) measurableSet_Iic)).inter
          ((measurable_snd measurableSet_Ioi).inter (measurable_snd measurableSet_Iio)))
    have hR_sub : ∀ p, R p ⊆ K := fun p ⟨i, s, y⟩ ⟨_hi, _h1, h2, h3, h4⟩ ↦
      ⟨h2.trans (hwz_props _).2.2.1.le, (hbd_props _).1.trans h3.le,
       h4.le.trans (hbd_props _).2.2.1⟩
    have hR_disj : Pairwise (Disjoint on R) := fun p₁ p₂ hp ↦ by
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ⟨i, s, y⟩ h1 h2
      have hne : e.symm p₁ ≠ e.symm p₂ := fun heq ↦ hp (e.symm.injective heq)
      by_cases hi : (e.symm p₁).2.1 = (e.symm p₂).2.1
      · by_cases hj : (e.symm p₁).1 = (e.symm p₂).1
        · have hk : (e.symm p₁).2.2 ≠ (e.symm p₂).2.2 :=
            fun hk' ↦ hne (Prod.ext hj (Prod.ext hi hk'))
          exact Set.disjoint_left.mp (hJ_disj hk) ⟨h1.2.2.2.1, h1.2.2.2.2⟩
            ⟨h2.2.2.2.1, h2.2.2.2.2⟩
        · exact Set.disjoint_left.mp (hI_disj hj) ⟨h1.2.1, h1.2.2.1⟩ ⟨h2.2.1, h2.2.2.1⟩
      · exact hi (h1.1.symm.trans h2.1)
    have hE_meas : MeasurableSet E_bad :=
      hK.isClosed.measurableSet.diff (MeasurableSet.iUnion hR_meas)
    have hfg_pt : ∀ x ∈ K, x ∉ E_bad →
        |f x - ∑ p, (R p).indicator (fun _ ↦ c_p p) x| ≤ ε := by
      intro x hxK hxE
      have hxU : x ∈ ⋃ p : Fin P_cnt, R p := by
        by_contra hnot
        exact hxE ⟨hxK, hnot⟩
      obtain ⟨p₀, hp₀⟩ := Set.mem_iUnion.mp hxU
      have hsum : (∑ p, (R p).indicator (fun _ ↦ c_p p) x) = c_p p₀ := by
        rw [Finset.sum_eq_single p₀]
        · exact Set.indicator_of_mem hp₀ _
        · intro p _ hpp₀
          exact Set.indicator_of_notMem (fun hp ↦ Set.disjoint_left.mp (hR_disj hpp₀) hp hp₀) _
        · intro h; exact absurd (Finset.mem_univ p₀) h
      rw [hsum]
      let jik := e.symm p₀
      let pt₂ : ℝ≥0 × ℝ := (⟨w jik.1, hw_nn jik.1⟩, b jik.2.2)
      have hxK₂ : x.2 ∈ K_slice := hxK
      have hpt₂K : pt₂ ∈ K_slice :=
        ⟨(hwz_props jik.1).2.1.le.trans (hwz_props jik.1).2.2.1.le,
         (hbd_props jik.2.2).1, (hbd_props jik.2.2).2.1.le.trans (hbd_props jik.2.2).2.2.1⟩
      have hdist : dist x.2 pt₂ < r := by
        have hd1 : dist x.2.1 pt₂.1 < r / 2 := by
          rw [NNReal.dist_eq]
          change |(x.2.1 : ℝ) - w jik.1| < r / 2
          have hlo : (w jik.1 : ℝ) ≤ x.2.1 := hp₀.2.1
          have hhi : (x.2.1 : ℝ) ≤ z jik.1 := hp₀.2.2.1
          rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
          linarith [(hwz_props jik.1).2.2.2]
        have hd2 : dist x.2.2 pt₂.2 < r / 2 := by
          rw [Real.dist_eq]
          have hlo : b jik.2.2 ≤ x.2.2 := hp₀.2.2.2.1.le
          have hhi : x.2.2 ≤ d jik.2.2 := hp₀.2.2.2.2.le
          rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
          linarith [(hbd_props jik.2.2).2.2.2]
        rw [Prod.dist_eq]
        exact max_lt (hd1.trans (half_lt_self hr)) (hd2.trans (half_lt_self hr))
      have hxi : x.1 = jik.2.1 := hp₀.1
      have hfx : f x = f (jik.2.1, x.2) := by
        rcases x with ⟨i', q⟩
        change i' = jik.2.1 at hxi
        subst hxi
        rfl
      rw [hfx]
      exact (huc jik.2.1 x.2 hxK₂ pt₂ hpt₂K hdist).le
    let E₁ : Set (Fin n × (ℝ≥0 × ℝ)) :=
      {p : Fin n × (ℝ≥0 × ℝ) | (0 : ℝ) ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ δ ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D}
    let E₂ : Fin (m + 1) → Set (Fin n × (ℝ≥0 × ℝ)) := fun q ↦
      {p : Fin n × (ℝ≥0 × ℝ) |
        u_gap q ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ v_gap q ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D}
    let E₃ : Set (Fin n × (ℝ≥0 × ℝ)) := {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 = D}
    let E₄ : Fin K_cnt → Set (Fin n × (ℝ≥0 × ℝ)) := fun k ↦ {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 = b k}
    have hE_cov : E_bad ⊆ E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃ ∪ (⋃ k : Fin K_cnt, E₄ k) := by
      rintro ⟨i, s, y⟩ ⟨⟨hsV, hyB, hyD⟩, hnotR⟩
      have hnot_triple : ∀ j k, ⟨i, s, y⟩ ∉ R_triple (j, i, k) := fun j k hm ↦
        hnotR (Set.mem_iUnion.mpr ⟨e (j, i, k), by simpa [R] using hm⟩)
      by_cases hsδ : (s : ℝ) ≤ δ
      · exact Or.inl (Or.inl (Or.inl ⟨s.2, hsδ, hyB, hyD⟩))
      · have hs_mem : (s : ℝ) ∈ Set.Icc δ V := ⟨(not_le.mp hsδ).le, hsV⟩
        by_cases hsI : (s : ℝ) ∈ ⋃ j : Fin m, Set.Icc (w j) (z j)
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hsI
          have hy_not : y ∉ ⋃ k : Fin K_cnt, Set.Ioo (b k) (d k) := by
            intro hyU
            obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hyU
            exact hnot_triple j k ⟨rfl, hj.1, hj.2, hk.1, hk.2⟩
          rcases hJ_cov y ⟨hyB, hyD⟩ hy_not with hy_eq | ⟨k, hy_eq⟩
          · exact Or.inl (Or.inr hy_eq)
          · exact Or.inr (Set.mem_iUnion.mpr ⟨k, hy_eq⟩)
        · obtain ⟨q, hq⟩ := hI_cov s hs_mem hsI
          exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨q, hq.1, hq.2, hyB, hyD⟩)))
    have hE₁_meas : MeasurableSet E₁ := by
      have heq : E₁ =
          ({p : Fin n × (ℝ≥0 × ℝ) | (0 : ℝ) ≤ (p.2.1 : ℝ)} ∩
            {p : Fin n × (ℝ≥0 × ℝ) | (p.2.1 : ℝ) ≤ δ}) ∩
          ({p : Fin n × (ℝ≥0 × ℝ) | B ≤ p.2.2} ∩ {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 ≤ D}) := by
        ext ⟨i, s, y⟩
        exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
          fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
      rw [heq]
      exact (((NNReal.continuous_coe.measurable.comp
          (measurable_fst.comp measurable_snd)) measurableSet_Ici).inter
        ((NNReal.continuous_coe.measurable.comp
          (measurable_fst.comp measurable_snd)) measurableSet_Iic)).inter
        (((measurable_snd.comp measurable_snd) measurableSet_Ici).inter
          ((measurable_snd.comp measurable_snd) measurableSet_Iic))
    have hE₂_meas : ∀ q, MeasurableSet (E₂ q) := fun q ↦ by
      have heq : E₂ q =
          ({p : Fin n × (ℝ≥0 × ℝ) | u_gap q ≤ (p.2.1 : ℝ)} ∩
            {p : Fin n × (ℝ≥0 × ℝ) | (p.2.1 : ℝ) ≤ v_gap q}) ∩
          ({p : Fin n × (ℝ≥0 × ℝ) | B ≤ p.2.2} ∩ {p : Fin n × (ℝ≥0 × ℝ) | p.2.2 ≤ D}) := by
        ext ⟨i, s, y⟩
        exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩,
          fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
      rw [heq]
      exact (((NNReal.continuous_coe.measurable.comp
          (measurable_fst.comp measurable_snd)) measurableSet_Ici).inter
        ((NNReal.continuous_coe.measurable.comp
          (measurable_fst.comp measurable_snd)) measurableSet_Iic)).inter
        (((measurable_snd.comp measurable_snd) measurableSet_Ici).inter
          ((measurable_snd.comp measurable_snd) measurableSet_Iic))
    have hE₃_meas : MeasurableSet E₃ :=
      (measurable_snd.comp measurable_snd) (measurableSet_singleton D)
    have hE₄_meas : ∀ k, MeasurableSet (E₄ k) := fun k ↦
      (measurable_snd.comp measurable_snd) (measurableSet_singleton (b k))
    have hΛ_E₁ : jointPowerLawIntensityMeasure α a E₁ ≤
        ENNReal.ofReal (CΛsum * δ * (D - B)) := by
      simpa [E₁, CΛsum] using
        jointPowerLawIntensityMeasure_box_le hα1 ha_pos le_rfl hδ_pos.le hBD.le
    have hΛ_E₂ : ∀ q, jointPowerLawIntensityMeasure α a (E₂ q) ≤
        ENNReal.ofReal (CΛsum * (v_gap q - u_gap q) * (D - B)) := fun q ↦
      jointPowerLawIntensityMeasure_box_le hα1 ha_pos (hδ_pos.trans_le (huv_props q).1).le
        (huv_props q).2.1 hBD.le
    have hΛ_E_bad : (jointPowerLawIntensityMeasure α a).real E_bad ≤ ε := by
      have hle : jointPowerLawIntensityMeasure α a E_bad ≤ ENNReal.ofReal (ε / 2) := by
        calc jointPowerLawIntensityMeasure α a E_bad
            ≤ jointPowerLawIntensityMeasure α a
                (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃ ∪ (⋃ k : Fin K_cnt, E₄ k)) :=
              measure_mono hE_cov
          _ ≤ jointPowerLawIntensityMeasure α a E₁ +
                ∑ q : Fin (m + 1), jointPowerLawIntensityMeasure α a (E₂ q) := by
              have h3 : jointPowerLawIntensityMeasure α a E₃ = 0 :=
                jointPowerLawIntensityMeasure_slice_eq_zero α a D
              have h4 : jointPowerLawIntensityMeasure α a (⋃ k : Fin K_cnt, E₄ k) = 0 := by
                refine le_antisymm ?_ bot_le
                exact ((measure_iUnion_le _).trans_eq (tsum_fintype _)).trans_eq
                  (Finset.sum_eq_zero fun k _ ↦
                    jointPowerLawIntensityMeasure_slice_eq_zero α a (b k))
              calc jointPowerLawIntensityMeasure α a
                    (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃ ∪ (⋃ k : Fin K_cnt, E₄ k))
                  ≤ jointPowerLawIntensityMeasure α a (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃) +
                      jointPowerLawIntensityMeasure α a (⋃ k : Fin K_cnt, E₄ k) :=
                    measure_union_le _ _
                _ ≤ jointPowerLawIntensityMeasure α a (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q)) +
                      jointPowerLawIntensityMeasure α a E₃ + 0 := by
                    rw [h4]; gcongr; exact measure_union_le _ _
                _ ≤ jointPowerLawIntensityMeasure α a E₁ +
                      jointPowerLawIntensityMeasure α a (⋃ q : Fin (m + 1), E₂ q) := by
                    rw [h3, add_zero, add_zero]; exact measure_union_le _ _
                _ ≤ jointPowerLawIntensityMeasure α a E₁ +
                      ∑ q : Fin (m + 1), jointPowerLawIntensityMeasure α a (E₂ q) := by
                    gcongr; exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
          _ ≤ ENNReal.ofReal (CΛsum * δ * (D - B)) +
                ∑ q : Fin (m + 1), ENNReal.ofReal (CΛsum * (v_gap q - u_gap q) * (D - B)) :=
              add_le_add hΛ_E₁ (Finset.sum_le_sum fun q _ ↦ hΛ_E₂ q)
          _ = ENNReal.ofReal (CΛsum * δ * (D - B) +
                ∑ q : Fin (m + 1), CΛsum * (v_gap q - u_gap q) * (D - B)) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦
                  mul_nonneg (mul_nonneg hCΛsum_nn (sub_nonneg.mpr (huv_props q).2.1))
                    (sub_nonneg.mpr hBD.le)),
                ← ENNReal.ofReal_add
                  (mul_nonneg (mul_nonneg hCΛsum_nn hδ_pos.le) (sub_nonneg.mpr hBD.le))
                  (Finset.sum_nonneg fun q _ ↦
                    mul_nonneg (mul_nonneg hCΛsum_nn (sub_nonneg.mpr (huv_props q).2.1))
                      (sub_nonneg.mpr hBD.le))]
          _ ≤ ENNReal.ofReal (ε / 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hsum_fac : (∑ q : Fin (m + 1), CΛsum * (v_gap q - u_gap q) * (D - B)) =
                  CΛsum * (∑ q : Fin (m + 1), (v_gap q - u_gap q)) * (D - B) := by
                simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
              rw [hsum_fac]
              have hDB1_pos : 0 < D - B + 1 := by linarith
              have hden_pos : 0 < 4 * scaleFac * (D - B + 1) := by positivity
              have hCΛ_le : CΛsum ≤ scaleFac := le_max_of_le_right (by linarith)
              have hδ_bound : δ ≤ ε / (4 * scaleFac * (D - B + 1)) :=
                (min_le_right _ _).trans (min_le_right _ _)
              have hgap_nn : 0 ≤ ∑ q : Fin (m + 1), (v_gap q - u_gap q) :=
                Finset.sum_nonneg fun q _ ↦ sub_nonneg.mpr (huv_props q).2.1
              have h1 : CΛsum * δ * (D - B) ≤ ε / 4 := by
                calc CΛsum * δ * (D - B)
                    ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) * (D - B + 1) := by
                      gcongr; linarith
                  _ = ε / 4 := by field_simp [hscaleFac_pos.ne', hDB1_pos.ne']
              have h2 : CΛsum * (∑ q : Fin (m + 1), (v_gap q - u_gap q)) * (D - B) ≤ ε / 4 := by
                calc CΛsum * (∑ q : Fin (m + 1), (v_gap q - u_gap q)) * (D - B)
                    ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) * (D - B + 1) := by
                      gcongr; linarith
                  _ = ε / 4 := by field_simp [hscaleFac_pos.ne', hDB1_pos.ne']
              linarith
      calc (jointPowerLawIntensityMeasure α a).real E_bad
          ≤ (ENNReal.ofReal (ε / 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = ε / 2 := ENNReal.toReal_ofReal (by positivity)
        _ ≤ ε := by linarith
    have hΛ_K : (jointPowerLawIntensityMeasure α a).real K ≤ C₀ := by
      have hle : jointPowerLawIntensityMeasure α a K ≤ ENNReal.ofReal (CΛsum * V * (D - B)) := by
        have hsub : K ⊆
            {p : Fin n × (ℝ≥0 × ℝ) |
              (0 : ℝ) ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ V ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D} :=
          fun p hp ↦ ⟨p.2.1.2, hp.1, hp.2.1, hp.2.2⟩
        simpa [CΛsum] using (measure_mono hsub).trans
          (jointPowerLawIntensityMeasure_box_le hα1 ha_pos le_rfl hVpos.le hBD.le)
      calc (jointPowerLawIntensityMeasure α a).real K
          ≤ (ENNReal.ofReal (CΛsum * V * (D - B))).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = CΛsum * V * (D - B) :=
            ENNReal.toReal_ofReal
              (mul_nonneg (mul_nonneg hCΛsum_nn hVpos.le) (sub_nonneg.mpr hBD.le))
        _ ≤ C₀ := le_max_right _ _
    refine ⟨P_cnt, R, c_p, E_bad,
      fun p ↦ ⟨hR_meas p, hR_sub p, hf _, hf_le _⟩, hR_disj, hE_meas, Set.sdiff_subset,
      hfg_pt, hΛ_K, hΛ_E_bad, ?_, ?_⟩
    · have hlow_ev : ∀ i : Fin n, ∀ᶠ L : ℕ in atTop,
          a i / 2 ≤ a i + B / (L : ℝ) ^ α := by
        intro i
        have hlim : Tendsto (fun L : ℕ ↦ a i + B / (L : ℝ) ^ α) atTop (𝓝 (a i)) := by
          simpa using tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop
              ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop))
        exact (hlim.eventually (lt_mem_nhds (half_lt_self (ha_pos i)))).mono fun _ h ↦ h.le
      let L₀ : ℕ := Nat.ceil (4 * ((m : ℝ) + 2) * Csum / ε) + 1
      filter_upwards [eventually_ge_atTop (max L₀ 1), eventually_all.mpr hlow_ev] with L hL hlow
      have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
      have hLL₀ : L₀ ≤ L := (le_max_left _ _).trans hL
      have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hL1)
      have h1L_le1 : 1 / (L : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hL1) hLpos.le
      have h_E₁_lint :
          ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) E₁ ∂P ≤
            ENNReal.ofReal (Csum * (δ + 1 / (L : ℝ))) := by
        simpa [E₁, Csum] using jointPowerLawRescaledPointMeasure_box_lintegral_le
          hc_meas hG_meas hα0 hα1 ha_pos hc_law hLpos le_rfl hδ_pos.le hBD.le hlow
      have h_E₂_lint : ∀ q,
          ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) (E₂ q) ∂P ≤
            ENNReal.ofReal (Csum * (v_gap q - u_gap q + 1 / (L : ℝ))) := fun q ↦ by
        simpa [E₂, Csum] using jointPowerLawRescaledPointMeasure_box_lintegral_le
          hc_meas hG_meas hα0 hα1 ha_pos hc_law hLpos
          (hδ_pos.trans_le (huv_props q).1).le (huv_props q).2.1 hBD.le hlow
      have h_E₃_lint :
          ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) E₃ ∂P = 0 :=
        jointPowerLawRescaledPointMeasure_slice_lintegral_zero hc_meas hG_meas α a hc_law hLpos D
      have h_E₄_lint : ∀ k,
          ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) (E₄ k) ∂P = 0 := fun k ↦
        jointPowerLawRescaledPointMeasure_slice_lintegral_zero
          hc_meas hG_meas α a hc_law hLpos (b k)
      have h_pt_union : ∀ ω,
          (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) E_bad ≤
          (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) E₁ +
            (∑ q : Fin (m + 1),
              (jointPowerLawRescaledPointMeasure c G α a L ω :
                Measure (Fin n × (ℝ≥0 × ℝ))) (E₂ q)) +
            (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))) E₃ +
            ∑ k : Fin K_cnt,
              (jointPowerLawRescaledPointMeasure c G α a L ω :
                Measure (Fin n × (ℝ≥0 × ℝ))) (E₄ k) := by
        intro ω
        let ν : Measure (Fin n × (ℝ≥0 × ℝ)) := jointPowerLawRescaledPointMeasure c G α a L ω
        calc ν E_bad
            ≤ ν (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃ ∪ (⋃ k : Fin K_cnt, E₄ k)) :=
              measure_mono hE_cov
          _ ≤ ν (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q) ∪ E₃) + ν (⋃ k : Fin K_cnt, E₄ k) :=
              measure_union_le _ _
          _ ≤ ν (E₁ ∪ (⋃ q : Fin (m + 1), E₂ q)) + ν E₃ + ∑ k : Fin K_cnt, ν (E₄ k) := by
              gcongr
              · exact measure_union_le _ _
              · exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
          _ ≤ ν E₁ + ∑ q : Fin (m + 1), ν (E₂ q) + ν E₃ + ∑ k : Fin K_cnt, ν (E₄ k) := by
              gcongr
              exact (measure_union_le _ _).trans
                (by gcongr; exact (measure_iUnion_le _).trans_eq (tsum_fintype _))
      have hmeas_E₁ : Measurable (fun ω ↦
          (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))) E₁) :=
        (Measure.measurable_coe hE₁_meas).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_jointPowerLawRescaledPointMeasure hc_meas hG_meas α a L))
      have hmeas_E₂ : ∀ q, Measurable (fun ω ↦
          (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))) (E₂ q)) := fun q ↦
        (Measure.measurable_coe (hE₂_meas q)).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_jointPowerLawRescaledPointMeasure hc_meas hG_meas α a L))
      have hmeas_E₃ : Measurable (fun ω ↦
          (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))) E₃) :=
        (Measure.measurable_coe hE₃_meas).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_jointPowerLawRescaledPointMeasure hc_meas hG_meas α a L))
      have hmeas_E₄ : ∀ k, Measurable (fun ω ↦
          (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))) (E₄ k)) := fun k ↦
        (Measure.measurable_coe (hE₄_meas k)).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_jointPowerLawRescaledPointMeasure hc_meas hG_meas α a L))
      have h_E_bad_lint :
          ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))) E_bad ∂P ≤ ENNReal.ofReal ε := by
        calc ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
                Measure (Fin n × (ℝ≥0 × ℝ))) E_bad ∂P
            ≤ ∫⁻ ω, ((jointPowerLawRescaledPointMeasure c G α a L ω :
                  Measure (Fin n × (ℝ≥0 × ℝ))) E₁ +
                (∑ q : Fin (m + 1),
                  (jointPowerLawRescaledPointMeasure c G α a L ω :
                    Measure (Fin n × (ℝ≥0 × ℝ))) (E₂ q)) +
                (jointPowerLawRescaledPointMeasure c G α a L ω :
                  Measure (Fin n × (ℝ≥0 × ℝ))) E₃ +
                ∑ k : Fin K_cnt,
                  (jointPowerLawRescaledPointMeasure c G α a L ω :
                    Measure (Fin n × (ℝ≥0 × ℝ))) (E₄ k)) ∂P :=
              lintegral_mono h_pt_union
          _ = (∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
                  Measure (Fin n × (ℝ≥0 × ℝ))) E₁ ∂P) +
                (∑ q : Fin (m + 1),
                  ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
                    Measure (Fin n × (ℝ≥0 × ℝ))) (E₂ q) ∂P) +
                (∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
                  Measure (Fin n × (ℝ≥0 × ℝ))) E₃ ∂P) +
                ∑ k : Fin K_cnt,
                  ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
                    Measure (Fin n × (ℝ≥0 × ℝ))) (E₄ k) ∂P := by
              have hS₂ : Measurable (fun ω ↦ ∑ q : Fin (m + 1),
                  (jointPowerLawRescaledPointMeasure c G α a L ω :
                    Measure (Fin n × (ℝ≥0 × ℝ))) (E₂ q)) :=
                Finset.measurable_fun_sum Finset.univ fun q _ ↦ hmeas_E₂ q
              have h1 := lintegral_add_left (μ := P) ((hmeas_E₁.add hS₂).add hmeas_E₃)
                (fun ω ↦ ∑ k : Fin K_cnt,
                  (jointPowerLawRescaledPointMeasure c G α a L ω :
                    Measure (Fin n × (ℝ≥0 × ℝ))) (E₄ k))
              have h2 := lintegral_add_left (μ := P) (hmeas_E₁.add hS₂)
                (fun ω ↦ (jointPowerLawRescaledPointMeasure c G α a L ω :
                  Measure (Fin n × (ℝ≥0 × ℝ))) E₃)
              have h3 := lintegral_add_left (μ := P) hmeas_E₁
                (fun ω ↦ ∑ q : Fin (m + 1),
                  (jointPowerLawRescaledPointMeasure c G α a L ω :
                    Measure (Fin n × (ℝ≥0 × ℝ))) (E₂ q))
              have h4 := lintegral_finsetSum (μ := P) Finset.univ fun q _ ↦ hmeas_E₂ q
              have h5 := lintegral_finsetSum (μ := P) Finset.univ fun k _ ↦ hmeas_E₄ k
              simp only [Pi.add_apply] at h1 h2 h3
              rw [h1, h2, h3, h4, h5]
          _ ≤ ENNReal.ofReal (Csum * (δ + 1 / (L : ℝ))) +
                ∑ q : Fin (m + 1), ENNReal.ofReal (Csum * (v_gap q - u_gap q + 1 / (L : ℝ))) := by
              rw [h_E₃_lint, Finset.sum_eq_zero (fun k _ ↦ h_E₄_lint k), add_zero, add_zero]
              exact add_le_add h_E₁_lint (Finset.sum_le_sum fun q _ ↦ h_E₂_lint q)
          _ = ENNReal.ofReal (Csum * (δ + 1 / (L : ℝ)) +
                ∑ q : Fin (m + 1), Csum * (v_gap q - u_gap q + 1 / (L : ℝ))) := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦
                  mul_nonneg hCsum_nn (add_nonneg (sub_nonneg.mpr (huv_props q).2.1)
                    (one_div_nonneg.mpr hLpos.le))),
                ← ENNReal.ofReal_add
                  (mul_nonneg hCsum_nn (add_nonneg hδ_pos.le (one_div_nonneg.mpr hLpos.le)))
                  (Finset.sum_nonneg fun q _ ↦
                    mul_nonneg hCsum_nn (add_nonneg (sub_nonneg.mpr (huv_props q).2.1)
                      (one_div_nonneg.mpr hLpos.le)))]
          _ ≤ ENNReal.ofReal ε := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hsum_eq :
                  Csum * (δ + 1 / (L : ℝ)) +
                    ∑ q : Fin (m + 1), Csum * (v_gap q - u_gap q + 1 / (L : ℝ)) =
                  Csum * δ + Csum * (∑ q : Fin (m + 1), (v_gap q - u_gap q)) +
                    ((m + 2 : ℕ) : ℝ) * (Csum / (L : ℝ)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_fin, nsmul_eq_mul]
                push_cast; ring
              rw [hsum_eq]
              have hDB1_pos : 0 < D - B + 1 := by linarith
              have hden_pos : 0 < 4 * scaleFac * (D - B + 1) := by positivity
              have hCsum_le : Csum ≤ scaleFac := le_max_of_le_left (by linarith)
              have hδ_bound : δ ≤ ε / (4 * scaleFac * (D - B + 1)) :=
                (min_le_right _ _).trans (min_le_right _ _)
              have h1 : Csum * δ ≤ ε / 4 := by
                calc Csum * δ ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) := by gcongr
                  _ ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) * (D - B + 1) := by
                      have hnn : 0 ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) := by positivity
                      calc scaleFac * (ε / (4 * scaleFac * (D - B + 1)))
                          = scaleFac * (ε / (4 * scaleFac * (D - B + 1))) * 1 := (mul_one _).symm
                        _ ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) * (D - B + 1) := by
                            gcongr; linarith
                  _ = ε / 4 := by field_simp [hscaleFac_pos.ne', hDB1_pos.ne']
              have hgap_nn : 0 ≤ ∑ q : Fin (m + 1), (v_gap q - u_gap q) :=
                Finset.sum_nonneg fun q _ ↦ sub_nonneg.mpr (huv_props q).2.1
              have h2 : Csum * (∑ q : Fin (m + 1), (v_gap q - u_gap q)) ≤ ε / 4 := by
                calc Csum * (∑ q : Fin (m + 1), (v_gap q - u_gap q))
                    ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) := by gcongr
                  _ ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) * (D - B + 1) := by
                      have hnn : 0 ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) := by positivity
                      calc scaleFac * (ε / (4 * scaleFac * (D - B + 1)))
                          = scaleFac * (ε / (4 * scaleFac * (D - B + 1))) * 1 := (mul_one _).symm
                        _ ≤ scaleFac * (ε / (4 * scaleFac * (D - B + 1))) * (D - B + 1) := by
                            gcongr; linarith
                  _ = ε / 4 := by field_simp [hscaleFac_pos.ne', hDB1_pos.ne']
              have h3 : ((m + 2 : ℕ) : ℝ) * (Csum / (L : ℝ)) ≤ ε / 4 := by
                have hceil : 4 * ((m : ℝ) + 2) * Csum / ε ≤ (L : ℝ) := by
                  calc 4 * ((m : ℝ) + 2) * Csum / ε
                      ≤ (Nat.ceil (4 * ((m : ℝ) + 2) * Csum / ε) : ℝ) := Nat.le_ceil _
                    _ ≤ (L₀ : ℝ) := by
                        exact_mod_cast (by omega : Nat.ceil (4 * ((m : ℝ) + 2) * Csum / ε) ≤ L₀)
                    _ ≤ (L : ℝ) := by exact_mod_cast hLL₀
                rw [← mul_div_assoc, div_le_iff₀ hLpos]
                calc ((m + 2 : ℕ) : ℝ) * Csum
                    = (4 * ((m : ℝ) + 2) * Csum / ε) * (ε / 4) := by
                        push_cast; field_simp [hε.ne']
                  _ ≤ (L : ℝ) * (ε / 4) := by gcongr
                  _ = (ε / 4) * (L : ℝ) := mul_comm _ _
              linarith
      have hK_lint :
          ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))) K ∂P ≤ ENNReal.ofReal C₀ := by
        have hBox_sub : K ⊆
            {p : Fin n × (ℝ≥0 × ℝ) |
              (0 : ℝ) ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ V ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D} :=
          fun p hp ↦ ⟨p.2.1.2, hp.1, hp.2.1, hp.2.2⟩
        calc ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
                Measure (Fin n × (ℝ≥0 × ℝ))) K ∂P
            ≤ ∫⁻ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
                Measure (Fin n × (ℝ≥0 × ℝ)))
                {p : Fin n × (ℝ≥0 × ℝ) |
                  (0 : ℝ) ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ V ∧ B ≤ p.2.2 ∧ p.2.2 ≤ D} ∂P :=
              lintegral_mono fun ω ↦ measure_mono hBox_sub
          _ ≤ ENNReal.ofReal (Csum * (V - 0 + 1 / (L : ℝ))) :=
              jointPowerLawRescaledPointMeasure_box_lintegral_le hc_meas hG_meas hα0 hα1
                ha_pos hc_law hLpos le_rfl hVpos.le hBD.le hlow
          _ ≤ ENNReal.ofReal (Csum * (V + 1)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              gcongr; linarith
          _ ≤ ENNReal.ofReal C₀ := ENNReal.ofReal_le_ofReal (le_max_left _ _)
      have hint_K : Integrable
          (fun ω ↦ (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))).real K) P := by
        refine ⟨((Measure.measurable_coe hK.isClosed.measurableSet).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_jointPowerLawRescaledPointMeasure hc_meas
              hG_meas α a L))).ennreal_toReal.aestronglyMeasurable,
          ?_⟩
        rw [HasFiniteIntegral]
        refine (lintegral_mono fun ω ↦ ?_).trans_lt (hK_lint.trans_lt ENNReal.ofReal_lt_top)
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
          Measure.real, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
      have hint_E : Integrable
          (fun ω ↦ (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))).real E_bad) P := by
        refine ⟨((Measure.measurable_coe hE_meas).comp
          (LocallyFiniteMeasure.measurable_toMeasure.comp
            (measurable_jointPowerLawRescaledPointMeasure hc_meas
              hG_meas α a L))).ennreal_toReal.aestronglyMeasurable,
          ?_⟩
        rw [HasFiniteIntegral]
        refine (lintegral_mono fun ω ↦ ?_).trans_lt (h_E_bad_lint.trans_lt ENNReal.ofReal_lt_top)
        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg,
          Measure.real, ENNReal.ofReal_toReal ((measure_mono Set.sdiff_subset).trans_lt
            hK.measure_lt_top).ne]
      have hK_int_le :
          ∫ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))).real K ∂P ≤ C₀ := by
        have h1 : ENNReal.ofReal
            (∫ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))).real K ∂P) ≤
            ENNReal.ofReal C₀ := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_K
            (ae_of_all _ fun _ ↦ measureReal_nonneg)]
          refine (lintegral_mono fun ω ↦ ?_).trans hK_lint
          rw [Measure.real, ENNReal.ofReal_toReal hK.measure_lt_top.ne]
        exact (ENNReal.ofReal_le_ofReal_iff hC₀).mp h1
      have hE_int_le :
          ∫ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
            Measure (Fin n × (ℝ≥0 × ℝ))).real E_bad ∂P ≤ ε := by
        have h1 : ENNReal.ofReal
            (∫ ω, (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))).real E_bad ∂P) ≤
            ENNReal.ofReal ε := by
          rw [ofReal_integral_eq_lintegral_ofReal hint_E
            (ae_of_all _ fun _ ↦ measureReal_nonneg)]
          refine (lintegral_mono fun ω ↦ ?_).trans h_E_bad_lint
          rw [Measure.real, ENNReal.ofReal_toReal ((measure_mono Set.sdiff_subset).trans_lt
            hK.measure_lt_top).ne]
        exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp h1
      exact ⟨hint_K, hint_E, hK_int_le, hE_int_le⟩
    · have hreal := tendsto_jointPowerLaw_laplace_rects hc_meas hG_meas hindep hα0 hα1
        hc_law hG_cond
        (fun j ↦ hδ_pos.trans (hwz_props j).1) (fun j ↦ (hwz_props j).2.1) hI_disj
        ha_pos ha_inj (b := fun _ k ↦ b k) (d := fun _ k ↦ d k)
        (fun _ k ↦ (hbd_props k).2.1) (fun _ ↦ hJ_disj)
        (t := fun j i k ↦ f (i, ⟨w j, hw_nn j⟩, b k)) (fun j i k ↦ hf _)
      have hsum1 : ∀ (L : ℝ) (ω : Ω),
          (∑ p : Fin P_cnt, c_p p *
            (jointPowerLawRescaledPointMeasure c G α a L ω :
              Measure (Fin n × (ℝ≥0 × ℝ))).real (R p)) =
          ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin K_cnt,
            f (i, ⟨w j, hw_nn j⟩, b k) *
              (jointPowerLawRescaledPointMeasure c G α a L ω :
                Measure (Fin n × (ℝ≥0 × ℝ))).real
                {p : Fin n × (ℝ≥0 × ℝ) | p.1 = i ∧
                  w j ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ z j ∧
                  b k < p.2.2 ∧ p.2.2 < d k} := by
        intro L ω
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp [c_p, R, R_triple]
      have hsum2 :
          (∑ p : Fin P_cnt, (1 - Real.exp (-c_p p)) *
            (jointPowerLawIntensityMeasure α a).real (R p)) =
          ∑ j : Fin m, ∑ i : Fin n, ∑ k : Fin K_cnt,
            (1 - Real.exp (-f (i, ⟨w j, hw_nn j⟩, b k))) *
              (jointPowerLawIntensityMeasure α a).real
                {p : Fin n × (ℝ≥0 × ℝ) | p.1 = i ∧
                  w j ≤ (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) ≤ z j ∧
                  b k < p.2.2 ∧ p.2.2 < d k} := by
        rw [← e.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp [c_p, R, R_triple]
      simp_rw [hsum1, hsum2]
      exact hreal.comp tendsto_natCast_atTop_atTop

/-- Each location slice of the limiting joint Poisson process on
`LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))` is a Poisson random measure on `ℝ≥0 × ℝ` with
intensity measure `powerLawIntensityMeasure α (a i)`. -/
theorem isPoissonRandomMeasure_powerLawSliceMeasure (α : ℝ) {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    TauCeti.Probability.IsPoissonRandomMeasure
      ((jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw :
        Measure (LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))))
      (fun ν ↦ (powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ)))
      (powerLawIntensityMeasure α (a i)) := by
  have hprm := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw
    (jointPowerLawIntensityMeasure α a)
  have hSi : MeasurableSet ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i}) :=
    measurable_fst (measurableSet_singleton i)
  have hres := hprm.restrict hSi
  have hmap := hres.map (f := Prod.snd) measurable_snd
  have hΛ : ((jointPowerLawIntensityMeasure α a).restrict
      ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i})).map Prod.snd = powerLawIntensityMeasure α (a i) := by
    ext E hE
    rw [Measure.map_apply measurable_snd hE, Measure.restrict_apply (measurable_snd hE),
      jointPowerLawIntensityMeasure_def, measure_finsetSum_apply, Finset.sum_eq_single i]
    · rw [Measure.map_apply measurable_prodMk_left ((measurable_snd hE).inter hSi)]
      congr 1; ext q; simp
    · intro i' _ hi'
      rw [Measure.map_apply measurable_prodMk_left ((measurable_snd hE).inter hSi)]
      have hemp : Prod.mk i' ⁻¹' (Prod.snd ⁻¹' E ∩ {p : Fin n × (ℝ≥0 × ℝ) | p.1 = i}) = ∅ := by
        ext q; simp [hi']
      rw [hemp, measure_empty]
    · intro h; exact absurd (Finset.mem_univ i) h
  rwa [hΛ] at hmap

/-- The location slices `(i ↦ (powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ)))` of
the limiting joint Poisson process are mutually independent random measures. -/
theorem iIndepFun_powerLawSliceMeasure (α : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    iIndepFun (fun i ν ↦ (powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ)))
      ((jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw :
        Measure (LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)))) := by
  have hprm := Measure.isPoissonRandomMeasure_poissonLocallyFiniteLaw
    (jointPowerLawIntensityMeasure α a)
  have hSi : ∀ i : Fin n, MeasurableSet ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i}) := fun i ↦
    measurable_fst (measurableSet_singleton i)
  have hdisj : Pairwise (Disjoint on fun i : Fin n ↦ ({p : Fin n × (ℝ≥0 × ℝ) | p.1 = i})) := by
    intro i j hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro p h1 h2
    exact hij (h1.symm.trans h2)
  have hind := hprm.iIndepFun_restrict hSi hdisj
  exact hind.comp (fun (_ : Fin n) (μ : Measure (Fin n × (ℝ≥0 × ℝ))) ↦ μ.map Prod.snd)
    (fun _ ↦ Measure.measurable_map Prod.snd measurable_snd)

/-- Pushing `(jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw` forward by
`powerLawSliceLocallyFiniteMeasure i` gives
`(powerLawIntensityMeasure α (a i)).poissonLocallyFiniteLaw`. -/
theorem map_powerLawSlice_jointPowerLaw_eq (α : ℝ) {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    ProbabilityMeasure.map (jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw
        (powerLawSliceLocallyFiniteMeasure i) =
      (powerLawIntensityMeasure α (a i)).poissonLocallyFiniteLaw := by
  let P_joint : Measure (LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ))) :=
    (jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw
  have hprm_slice := isPoissonRandomMeasure_powerLawSliceMeasure α a i
  let P₁_pm : ProbabilityMeasure (LocallyFiniteMeasure (ℝ≥0 × ℝ)) :=
    ProbabilityMeasure.map ⟨P_joint, inferInstance⟩ (powerLawSliceLocallyFiniteMeasure i)
  let P₂_pm : ProbabilityMeasure (LocallyFiniteMeasure (ℝ≥0 × ℝ)) :=
    (powerLawIntensityMeasure α (a i)).poissonLocallyFiniteLaw
  have hprob_eq :
      (ProbabilityMeasure.map ⟨(P₁_pm : Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ))),
          inferInstance⟩ id : ProbabilityMeasure (LocallyFiniteMeasure (ℝ≥0 × ℝ))) =
        ProbabilityMeasure.map ⟨(P₂_pm : Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ))),
          inferInstance⟩ id := by
    rw [probabilityMeasure_map_eq_iff_forall_laplace_compactlySupported
      measurable_id measurable_id]
    intro f hf
    simp only [id_eq]
    have hcont_f : Continuous (fun μ : LocallyFiniteMeasure (ℝ≥0 × ℝ) ↦
        Real.exp (- ∫ x, f x ∂(μ : Measure (ℝ≥0 × ℝ)))) :=
      LocallyFiniteMeasure.continuous_exp_neg_integral f
    have hLHS_real : ∫ μ, Real.exp (- ∫ x, f x ∂(μ : Measure (ℝ≥0 × ℝ)))
          ∂(P₁_pm : Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ))) =
        ∫ ν, Real.exp (- ∫ x, f x ∂(powerLawSliceLocallyFiniteMeasure i ν :
            Measure (ℝ≥0 × ℝ))) ∂P_joint := by
      change ∫ μ, Real.exp (- ∫ x, f x ∂(μ : Measure (ℝ≥0 × ℝ)))
          ∂(P_joint.map (powerLawSliceLocallyFiniteMeasure i)) = _
      exact integral_map (measurable_powerLawSliceLocallyFiniteMeasure i).aemeasurable
        hcont_f.aestronglyMeasurable
    have hRHS_real : ∫ μ, Real.exp (- ∫ x, f x ∂(μ : Measure (ℝ≥0 × ℝ)))
          ∂(P₂_pm : Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ))) =
        Real.exp (- ∫ x, (1 - Real.exp (- f x)) ∂(powerLawIntensityMeasure α (a i))) :=
      Measure.integral_exp_neg_poissonLocallyFiniteLaw (powerLawIntensityMeasure α (a i)) hf
    rw [hLHS_real, hRHS_real]
    let g : ℝ≥0 × ℝ → ℝ := fun x ↦ 1 - Real.exp (- f x)
    have hg_int : Integrable g (powerLawIntensityMeasure α (a i)) :=
      (by fun_prop : Continuous g).integrable_of_hasCompactSupport
        (f.hasCompactSupport.comp_left (g := fun t : ℝ ↦ 1 - Real.exp (-t)) (by simp))
    have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x)))
    have hexp_nn : ∀ {t : ℝ}, 0 ≤ t →
        (ENNReal.expNeg (ENNReal.ofReal t) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-t)) := by
      intro t ht
      rw [ENNReal.ofReal_eq_coe_nnreal ht, ENNReal.expNeg_coe,
        ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
      congr 1; ext; simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hLHS_int : Integrable (fun ν : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)) ↦
        Real.exp (- ∫ x, f x ∂(powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ))))
        P_joint :=
      Integrable.of_bound
        (hcont_f.measurable.comp
          (measurable_powerLawSliceLocallyFiniteMeasure i)).aestronglyMeasurable
        1 (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg hf)))
    have hLHS_enn : ENNReal.ofReal (∫ ν, Real.exp (- ∫ x, f x
          ∂(powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ))) ∂P_joint) =
        P_joint.laplaceFunctional
          (fun ν ↦ (powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ)))
          (fun x ↦ ENNReal.ofReal (f x)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hLHS_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        Measure.laplaceFunctional_def]
      refine lintegral_congr fun ν ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal f.integrable (ae_of_all _ hf),
        hexp_nn (integral_nonneg hf)]
    have hRHS_enn :
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞)
          ∂(powerLawIntensityMeasure α (a i))) : ℝ≥0∞) =
        ENNReal.ofReal (Real.exp (- ∫ x, g x ∂(powerLawIntensityMeasure α (a i)))) := by
      have hpt : ∀ x, 1 - (ENNReal.expNeg (ENNReal.ofReal (f x)) : ℝ≥0∞) = ENNReal.ofReal (g x) :=
        fun x ↦ by
          rw [hexp_nn (hf x), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      simp_rw [hpt]
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
        hexp_nn (integral_nonneg hg_nn)]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _).le).mp (hLHS_enn.trans
        ((hprm_slice.laplaceFunctional_eq_expNeg f.continuous.measurable.ennreal_ofReal).trans
          hRHS_enn))
  have hto_eq : (P₁_pm : Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ))) =
      (P₂_pm : Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ))) := by
    have h1 := congrArg ProbabilityMeasure.toMeasure hprob_eq
    change ((P₁_pm : Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ)))).map id =
      ((P₂_pm : Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ)))).map id at h1
    simpa only [Measure.map_id] using h1
  exact ProbabilityMeasure.toMeasure_injective hto_eq

/-- **Theorem 5 (Power-law joint convergence to independent Poisson processes)** (`main.tex`
lines 217–220 and lines 301–316): when $C \sim \mathrm{Beta}(1 - \alpha, 1)$ ($0 < \alpha < 1$)
and $a_0, \dots, a_{n-1}$ are distinct positive locations, the tuple of rescaled point processes
$(i \mapsto \mathrm{powerLawRescaledPointMeasure}\; c\; G\; \alpha\; (a_i)\; L)$ converges in
distribution (in `ProbabilityMeasure (Fin n → LocallyFiniteMeasure (ℝ≥0 × ℝ))`) to the product
measure `ProbabilityMeasure.pi (fun i ↦ (powerLawIntensityMeasure α (a i)).poissonLocallyFiniteLaw)`
of independent non-homogeneous Poisson processes with marginal intensities
$\frac{1 - \alpha}{a_i^\alpha} e^{-a_i s} \, ds \, dy$. -/
theorem tendsto_pi_powerLawRescaledPointMeasure_poisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {n : ℕ} {a : Fin n → ℝ} (ha_pos : ∀ i, 0 < a i) (ha_inj : Function.Injective a) :
    Tendsto (fun L : ℕ ↦
      (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω (i : Fin n) ↦ powerLawRescaledPointMeasure c G α (a i) L ω) :
        ProbabilityMeasure (Fin n → LocallyFiniteMeasure (ℝ≥0 × ℝ))))
      atTop
      (𝓝 (ProbabilityMeasure.pi
        (fun i : Fin n ↦ (powerLawIntensityMeasure α (a i)).poissonLocallyFiniteLaw))) := by
  let Φ : LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)) → (Fin n → LocallyFiniteMeasure (ℝ≥0 × ℝ)) :=
    fun ν i ↦ powerLawSliceLocallyFiniteMeasure i ν
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun i ↦ continuous_powerLawSliceLocallyFiniteMeasure i
  have hΦ_meas : Measurable Φ := hΦ_cont.measurable
  have hjoint := tendsto_jointPowerLawRescaledPointMeasure_poisson hc_meas hG_meas hindep hα0 hα1
    hc_law hG_cond ha_pos ha_inj
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_measurable_of_ae_continuousAt
    hjoint hΦ_meas (ae_of_all _ fun _ ↦ hΦ_cont.continuousAt)
  have heq_seq : (fun L : ℕ ↦
      (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω (i : Fin n) ↦ powerLawRescaledPointMeasure c G α (a i) L ω) :
        ProbabilityMeasure (Fin n → LocallyFiniteMeasure (ℝ≥0 × ℝ)))) =
      fun L : ℕ ↦
        (ProbabilityMeasure.map ⟨P, inferInstance⟩
          (jointPowerLawRescaledPointMeasure c G α a L)).map Φ := by
    ext1 L
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (fun ω (i : Fin n) ↦ powerLawRescaledPointMeasure c G α (a i) L ω) =
      (P.map (jointPowerLawRescaledPointMeasure c G α a L)).map Φ
    rw [Measure.map_map hΦ_meas
      (measurable_jointPowerLawRescaledPointMeasure hc_meas hG_meas α a L)]
    have hfun_eq : (fun ω (i : Fin n) ↦ powerLawRescaledPointMeasure c G α (a i) L ω) =
        Φ ∘ jointPowerLawRescaledPointMeasure c G α a L := by
      funext ω i
      exact (powerLawSliceLocallyFiniteMeasure_jointPowerLawRescaledPointMeasure
        c G α a (L : ℝ) ω i).symm
    rw [hfun_eq]
  rw [heq_seq]
  have hlim_pi :
      ((jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw).map Φ =
        ProbabilityMeasure.pi
          (fun i : Fin n ↦ (powerLawIntensityMeasure α (a i)).poissonLocallyFiniteLaw) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
    have hmeas_slices : ∀ i : Fin n,
        Measurable (fun ν ↦ powerLawSliceLocallyFiniteMeasure i ν) :=
      measurable_powerLawSliceLocallyFiniteMeasure
    have hind_slices :
        iIndepFun (fun i ν ↦ powerLawSliceLocallyFiniteMeasure i ν)
          ((jointPowerLawIntensityMeasure α a).poissonLocallyFiniteLaw :
            Measure (LocallyFiniteMeasure (Fin n × (ℝ≥0 × ℝ)))) := by
      have hind_to := iIndepFun_powerLawSliceMeasure α a
      rw [iIndepFun_iff_iIndep] at hind_to ⊢
      have hcomap_eq :
          (fun i : Fin n ↦ MeasurableSpace.comap
            (fun ν ↦ powerLawSliceLocallyFiniteMeasure i ν) inferInstance) =
          fun i : Fin n ↦ MeasurableSpace.comap
            (fun ν ↦ (powerLawSliceLocallyFiniteMeasure i ν : Measure (ℝ≥0 × ℝ)))
            inferInstance := by
        ext1 i
        rw [BorelSpace.measurable_eq (α := LocallyFiniteMeasure (ℝ≥0 × ℝ)),
          LocallyFiniteMeasure.borel_eq_comap_toMeasure, MeasurableSpace.comap_comp]
        rfl
      rw [hcomap_eq]
      exact hind_to
    have hpi := hind_slices.map_fun_eq_pi_map (fun i ↦ (hmeas_slices i).aemeasurable)
    have hfun : (fun ν (i : Fin n) ↦ powerLawSliceLocallyFiniteMeasure i ν) = Φ := rfl
    rw [hfun] at hpi
    rw [hpi]
    congr 1
    ext1 i
    have hmap_i := congrArg ProbabilityMeasure.toMeasure (map_powerLawSlice_jointPowerLaw_eq α a i)
    simpa [ProbabilityMeasure.toMeasure_map] using hmap_i
  rwa [hlim_pi] at hmap

/-- **Theorem 5 (Power-law single-location marginal vague convergence)** (`main.tex` lines 217–220
and lines 301–316): for each single location $a > 0$, `powerLawRescaledPointMeasure c G α a L`
converges in distribution (for the vague topology on `LocallyFiniteMeasure (ℝ≥0 × ℝ)`) to
`(powerLawIntensityMeasure α a).poissonLocallyFiniteLaw`. -/
theorem tendsto_powerLawRescaledPointMeasure_poisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ}
    (hc_meas : ∀ k, Measurable (c k))
    (hG_meas : ∀ k, Measurable (G k))
    (hindep : iIndepFun (fun k ω ↦ (c k ω, G k ω)) P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hc_law : ∀ k, HasLaw (c k) (betaMeasure (1 - α) 1) P)
    (hG_cond : ∀ k, HasCondDistrib (G k) (c k) shiftedGeometricKernel P)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℕ ↦
      (ProbabilityMeasure.map ⟨P, inferInstance⟩ (powerLawRescaledPointMeasure c G α a L) :
        ProbabilityMeasure (LocallyFiniteMeasure (ℝ≥0 × ℝ))))
      atTop (𝓝 (powerLawIntensityMeasure α a).poissonLocallyFiniteLaw) := by
  let aVec : Fin 1 → ℝ := fun _ ↦ a
  have ha_pos : ∀ i : Fin 1, 0 < aVec i := fun _ ↦ ha
  have ha_inj : Function.Injective aVec := fun i j _ ↦ Subsingleton.elim i j
  have hpi := tendsto_pi_powerLawRescaledPointMeasure_poisson hc_meas hG_meas hindep hα0 hα1
    hc_law hG_cond ha_pos ha_inj
  have heval_cont : Continuous (fun (x : Fin 1 → LocallyFiniteMeasure (ℝ≥0 × ℝ)) ↦ x 0) :=
    continuous_apply (0 : Fin 1)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpi heval_cont
  have hseq_eq : (fun L : ℕ ↦
      (ProbabilityMeasure.map ⟨P, inferInstance⟩ (powerLawRescaledPointMeasure c G α a L) :
        ProbabilityMeasure (LocallyFiniteMeasure (ℝ≥0 × ℝ)))) =
      fun L : ℕ ↦
        (ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω (i : Fin 1) ↦ powerLawRescaledPointMeasure c G α (aVec i) L ω)).map
          (fun x : Fin 1 → LocallyFiniteMeasure (ℝ≥0 × ℝ) ↦ x 0) := by
    ext1 L
    apply ProbabilityMeasure.toMeasure_injective
    have hm : Measurable
        (fun ω (i : Fin 1) ↦ powerLawRescaledPointMeasure c G α (aVec i) L ω) :=
      measurable_pi_iff.mpr fun i ↦
        measurable_powerLawRescaledPointMeasure hc_meas hG_meas α (aVec i) L
    change P.map (powerLawRescaledPointMeasure c G α a L) =
      (P.map (fun ω (i : Fin 1) ↦ powerLawRescaledPointMeasure c G α (aVec i) L ω)).map
        (fun x : Fin 1 → LocallyFiniteMeasure (ℝ≥0 × ℝ) ↦ x 0)
    rw [Measure.map_map heval_cont.measurable hm]
    rfl
  have hlim_eq :
      (ProbabilityMeasure.pi
        (fun i : Fin 1 ↦ (powerLawIntensityMeasure α (aVec i)).poissonLocallyFiniteLaw)).map
          (fun x : Fin 1 → LocallyFiniteMeasure (ℝ≥0 × ℝ) ↦ x 0) =
      (powerLawIntensityMeasure α a).poissonLocallyFiniteLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi]
    exact (MeasureTheory.measurePreserving_eval
      (fun i : Fin 1 ↦ ((powerLawIntensityMeasure α (aVec i)).poissonLocallyFiniteLaw :
        Measure (LocallyFiniteMeasure (ℝ≥0 × ℝ)))) 0).map_eq
  rw [hseq_eq, ← hlim_eq]
  exact hmap

/-- Intended-domain non-vacuity witness instantiating Theorem 5 in both regimes on
`CanonicalOmega`:
1. Uniform markers $C \sim \mathrm{Unif}(0, 1)$: `uniformRescaledPointMeasure` converges in
   distribution to `uniformIntensityMeasure.poissonLocallyFiniteLaw`.
2. Power-law markers $C \sim \mathrm{Beta}(1 - \alpha, 1)$ at $\alpha = 1 / 2$ and distinct
   locations $a = (1, 2)$: the joint tuple `(i ↦ powerLawRescaledPointMeasure ... (a i) L)`
   converges in distribution to the product of independent Poisson random measures with marginal
   intensities `powerLawIntensityMeasure (1 / 2) 1` and `powerLawIntensityMeasure (1 / 2) 2`. -/
theorem exists_intendedDomain_poissonLimit :
    (Tendsto (fun L : ℕ ↦
      (ProbabilityMeasure.map
        ⟨canonicalMeasure (TauCeti.Probability.uniformMeasure 0 1),
          @isProbabilityMeasure_canonicalMeasure (TauCeti.Probability.uniformMeasure 0 1)
            (TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one)⟩
        (uniformRescaledPointMeasure canonicalMarker canonicalSurvival L) :
        ProbabilityMeasure (LocallyFiniteMeasure (ℝ≥0 × ℝ≥0))))
      atTop (𝓝 uniformIntensityMeasure.poissonLocallyFiniteLaw)) ∧
    (Tendsto (fun L : ℕ ↦
      (ProbabilityMeasure.map
        ⟨canonicalMeasure (betaMeasure (1 - (1 / 2 : ℝ)) 1),
          @isProbabilityMeasure_canonicalMeasure (betaMeasure (1 - (1 / 2 : ℝ)) 1)
            (isProbabilityMeasureBeta (by norm_num) zero_lt_one)⟩
        (fun ω (i : Fin 2) ↦
          powerLawRescaledPointMeasure canonicalMarker canonicalSurvival (1 / 2 : ℝ)
            (![(1 : ℝ), 2] i) L ω) :
        ProbabilityMeasure (Fin 2 → LocallyFiniteMeasure (ℝ≥0 × ℝ))))
      atTop
      (𝓝 (ProbabilityMeasure.pi
        (fun i : Fin 2 ↦
          (powerLawIntensityMeasure (1 / 2 : ℝ) (![(1 : ℝ), 2] i)).poissonLocallyFiniteLaw)))) := by
  let μ₀ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let _ : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  let μ₁ : Measure ℝ := betaMeasure (1 - (1 / 2 : ℝ)) 1
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasureBeta (by norm_num) zero_lt_one
  have hunif : Tendsto (fun L : ℕ ↦
      (ProbabilityMeasure.map ⟨canonicalMeasure μ₀, isProbabilityMeasure_canonicalMeasure μ₀⟩
        (uniformRescaledPointMeasure canonicalMarker canonicalSurvival L) :
        ProbabilityMeasure (LocallyFiniteMeasure (ℝ≥0 × ℝ≥0))))
      atTop (𝓝 uniformIntensityMeasure.poissonLocallyFiniteLaw) :=
    tendsto_uniformRescaledPointMeasure_poisson
      measurable_canonicalMarker measurable_canonicalSurvival
      (iIndepFun_canonical μ₀) (hasLaw_canonicalMarker μ₀) (hasCondDistrib_canonicalSurvival μ₀)
  have ha_pos : ∀ i : Fin 2, 0 < ![(1 : ℝ), 2] i := fun i ↦ by
    fin_cases i <;> norm_num
  have ha_inj : Function.Injective ![(1 : ℝ), 2] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hpow := tendsto_pi_powerLawRescaledPointMeasure_poisson
    measurable_canonicalMarker measurable_canonicalSurvival
    (iIndepFun_canonical μ₁) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (hasLaw_canonicalMarker μ₁) (hasCondDistrib_canonicalSurvival μ₁) ha_pos ha_inj
  exact ⟨hunif, hpow⟩

end Papers.arxiv_2307_09940
