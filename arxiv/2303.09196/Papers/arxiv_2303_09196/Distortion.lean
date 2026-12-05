module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.StatisticalBound
public import PaperLib.Probability.Decision.Newsvendor
public import TauCeti.Probability.Distributions.OrderStatistic.Joint

import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.MeasureTheory.MeasurableSpace.StrictMono

/-!
# Distortion Risks, Log-Concave Calibration Sets, and Newsvendor Case Study

Finite-sample confidence bound for distortion risks (`cor:simple-distortion`), convexity of the
distortion chance-constrained calibration set via Prékopa–Leindler log-concavity
(`sec:calibration`), and the Newsvendor upper bound, convexity, and chance guarantee
(`content-old/cases.tex`).

## Source correspondence

- `content/statistics.tex`, Section `\label{sec:calibration}`:
  - Corollary `\label{cor:simple-distortion}` and `\label{eq:distortion-confidence}` (lines
    279–295): `simple_distortion_bound`, `simple_distortion_bound_essSup`.
  - Convexity of distortion calibration (lines 301–308): `uniformOrderStatMeasure`,
    `distortionChanceSet`, `convex_distortionChanceSet`, `convexOn_distortionCalibration`.
- `content-old/cases.tex`, Newsvendor (lines 19–30): `newsvendorLoss`, `newsvendorUpperBound`,
  `newsvendorLoss_le_upperBound`, `newsvendorUpperBound_eq_sSup`, `convexOn_newsvendorLoss`,
  `convexOn_orderedRiskReal_newsvendor`, `newsvendor_orderedRisk_bound`,
  `exists_newsvendor_orderedRisk_witness`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Distortion-risk confidence bound (`cor:simple-distortion`) -/

section SimpleDistortion

/-- **Corollary 1 (`cor:simple-distortion`, `eq:distortion-confidence`)**: for any
`μ ∈ monotoneCone (m + 1) ∩ simplex (m + 1)`, the distortion risk
`discreteOrderSRM μ (Fin.snoc Z zMax)` upper bounds `∫ x, x ∂law` with probability at least the
uniform order-statistic dominance probability $\mathbb{P}[\sum_{i=1}^k \mu_i \le U_{(k)}, \forall
k]$. -/
theorem simple_distortion_bound {m : ℕ} {Ω ΩU : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩU]
    {P : Measure Ω} [IsProbabilityMeasure P] {PU : Measure ΩU} [IsProbabilityMeasure PU]
    {law : Measure ℝ} [IsProbabilityMeasure law] (hInt : Integrable id law) {zMax : ℝ}
    (hZmax : ∀ᵐ x ∂law, x ≤ zMax) {Z : Fin m → Ω → ℝ} (hindepZ : iIndepFun Z P)
    (hlawZ : ∀ i, HasLaw (Z i) law P) {U : Fin m → ΩU → ℝ} (hindepU : iIndepFun U PU)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) PU)
    {μ : Fin (m + 1) → ℝ} (hμ_mono : μ ∈ monotoneCone (m + 1)) (hμ_simp : μ ∈ simplex (m + 1)) :
    PU.real {ω' | ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, μ i) ≤
        (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i (fun j ↦ U j ω')) 1 :
          Fin (m + 1) → ℝ) k} ≤
      P.real {ω | ∫ x, x ∂law ≤
        ProbabilityTheory.discreteOrderSRM μ (Fin.snoc (fun i ↦ Z i ω) zMax)} := by
  let A : Set (Fin (m + 1) → ℝ) := Matrix.permutohedron μ
  have hAperm : Convex.IsPermInvariant A := isPermInvariant_permutohedron μ
  have hE_meas : MeasurableSet (A + majorizationCone (m + 1)) :=
    measurableSet_add_majorizationCone_of_isCompact (isCompact_permutohedron μ)
  have hmain := mean_bound_uniformSimplex hInt hZmax hindepZ hlawZ hAperm hE_meas
  have hset_rhs : {ω | ((∫ x, x ∂law : ℝ) : EReal) ≤
        orderedRisk A (Fin.snoc (fun i ↦ Z i ω) zMax)} =
      {ω | ∫ x, x ∂law ≤
        ProbabilityTheory.discreteOrderSRM μ (Fin.snoc (fun i ↦ Z i ω) zMax)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderedRisk_permutohedron_eq_discreteOrderSRM hμ_mono,
      EReal.coe_le_coe_iff, A]
  rw [hset_rhs] at hmain
  let ν'_fn : (Fin m → ℝ) → (Fin (m + 1) → ℝ) :=
    fun u ↦ TauCeti.tupleSpacings 0 1 (fun i ↦ TauCeti.orderStatistic i u)
  let Uvec : ΩU → Fin m → ℝ := fun ω' j ↦ U j ω'
  have hU_aem : AEMeasurable Uvec PU := AEMeasurable.of_eval fun j ↦ (hlawU j).aemeasurable
  have hν_meas : Measurable ν'_fn := (TauCeti.measurable_tupleSpacings 0 1).comp (by fun_prop)
  have hmap_ν : PU.map (ν'_fn ∘ Uvec) = uniformSimplexMeasure (m + 1) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hν_meas.aemeasurable hU_aem,
      (hindepU.hasLaw_pi hlawU).map_eq, ← uniformSimplexMeasure_eq_map_tupleSpacings m]
  let EU : Set ΩU := {ω' | ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, μ i) ≤
    (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i (fun j ↦ U j ω')) 1 : Fin (m + 1) → ℝ) k}
  have hsub_EU : EU ⊆ (ν'_fn ∘ Uvec) ⁻¹' (A + majorizationCone (m + 1)) := by
    intro ω' hω'
    have hμ_mem : μ ∈ A := subset_convexHull ℝ _ ⟨1, rfl⟩
    have hmaj : ν'_fn (Uvec ω') - μ ∈ majorizationCone (m + 1) := by
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hsum_ν : ∑ i ∈ Finset.Iic k, ν'_fn (Uvec ω') i =
            (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i (Uvec ω')) 1 :
              Fin (m + 1) → ℝ) k := by
          dsimp only [ν'_fn]
          rw [TauCeti.sum_Iic_tupleSpacings, sub_zero]
        rw [Finset.sum_congr rfl (fun i _ ↦ Pi.sub_apply _ _ i), Finset.sum_sub_distrib,
          hsum_ν, sub_nonneg]
        exact hω' k
      · simp only [Pi.sub_apply, Finset.sum_sub_distrib, ν'_fn, TauCeti.sum_tupleSpacings,
          sub_zero, (mem_simplex_iff.mp hμ_simp).2, sub_self]
    exact ⟨μ, hμ_mem, ν'_fn (Uvec ω') - μ, hmaj, by ext i; simp⟩
  have hle_EU :
      PU.real EU ≤ (uniformSimplexMeasure (m + 1)).real (A + majorizationCone (m + 1)) := by
    rw [← hmap_ν, map_measureReal_apply_of_aemeasurable (hν_meas.comp_aemeasurable hU_aem) hE_meas]
    exact measureReal_mono hsub_EU
  exact hle_EU.trans hmain

/-- **Corollary 1 (`cor:simple-distortion`, essential-supremum specialization)**: setting
$z_{\max} = \mathrm{ess\,sup}[Z]$ whenever `law` is essentially bounded above. -/
theorem simple_distortion_bound_essSup {m : ℕ} {Ω ΩU : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΩU] {P : Measure Ω} [IsProbabilityMeasure P] {PU : Measure ΩU}
    [IsProbabilityMeasure PU] {law : Measure ℝ} [IsProbabilityMeasure law]
    (hInt : Integrable id law) (hbdd : Filter.IsBoundedUnder (· ≤ ·) (ae law) id)
    {Z : Fin m → Ω → ℝ} (hindepZ : iIndepFun Z P) (hlawZ : ∀ i, HasLaw (Z i) law P)
    {U : Fin m → ΩU → ℝ} (hindepU : iIndepFun U PU)
    (hlawU : ∀ i, HasLaw (U i) (TauCeti.Probability.uniformMeasure 0 1) PU)
    {μ : Fin (m + 1) → ℝ} (hμ_mono : μ ∈ monotoneCone (m + 1)) (hμ_simp : μ ∈ simplex (m + 1)) :
    PU.real {ω' | ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, μ i) ≤
        (Fin.snoc (fun i : Fin m ↦ TauCeti.orderStatistic i (fun j ↦ U j ω')) 1 :
          Fin (m + 1) → ℝ) k} ≤
      P.real {ω | ∫ x, x ∂law ≤
        ProbabilityTheory.discreteOrderSRM μ (Fin.snoc (fun i ↦ Z i ω) (essSup id law))} :=
  simple_distortion_bound hInt (ae_le_essSup hbdd) hindepZ hlawZ hindepU hlawU hμ_mono hμ_simp

end SimpleDistortion

/-! ### Convexity of the distortion chance-constrained set (`sec:calibration`, lines 301–308) -/

section DistortionCalibrationConvexity

/-- The joint law of the sorted `m` iid unit-uniform order statistics in `Fin m → ℝ`. -/
def uniformOrderStatMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
    (fun x i ↦ TauCeti.orderStatistic i x)

/-- Definitional unfolding of `uniformOrderStatMeasure`. -/
lemma uniformOrderStatMeasure_def (m : ℕ) :
    uniformOrderStatMeasure m =
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 1).map
        (fun x i ↦ TauCeti.orderStatistic i x) := rfl

/-- `uniformOrderStatMeasure m` is a probability measure. -/
instance instIsProbabilityMeasure_uniformOrderStatMeasure (m : ℕ) :
    IsProbabilityMeasure (uniformOrderStatMeasure m) := by
  have hU : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hpi : IsProbabilityMeasure
      (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    Measure.pi.instIsProbabilityMeasure _
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
    (fun (x : Fin m → ℝ) i ↦ TauCeti.orderStatistic i x)).aemeasurable).mpr hpi

private lemma hasPrekopaLeindler_uniformOrderStatMeasure (m : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : (uniformOrderStatMeasure m).HasPrekopaLeindler θ := by
  rw [uniformOrderStatMeasure_def, TauCeti.Probability.map_orderStatistics_pi_uniformMeasure]
  let C : Set (Fin m → ℝ) := {y | StrictMono y ∧ ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1}
  have hC_conv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    have hIoo : ∀ i, a * x i + b * y i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦
      (convex_Ioo (0 : ℝ) 1) (hx.2 i) (hy.2 i) ha hb hab
    refine ⟨fun i j hij ↦ ?_, hIoo⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy.1 hij
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · have ha1 : a = 1 := by linarith
        subst ha1
        simpa using hx.1 hij
      · exact add_lt_add (mul_lt_mul_of_pos_left (hx.1 hij) ha_pos)
          (mul_lt_mul_of_pos_left (hy.1 hij) hb_pos)
  have hC_meas : MeasurableSet C :=
    TauCeti.measurableSet_strictMono_mem_Ioo m 0 1
  have hφ_meas : Measurable (C.indicator fun _ ↦ ((m.factorial : ℕ) : ℝ≥0∞)) :=
    measurable_const.indicator hC_meas
  have hφ_lc : TauCeti.LogConcave (C.indicator fun _ ↦ ((m.factorial : ℕ) : ℝ≥0∞)) :=
    hC_conv.logConcave_indicator _
  exact (TauCeti.hasPrekopaLeindler_volume_pi (Fin m) hθ₀ hθ₁).withDensity hθ₀ hθ₁ hφ_meas hφ_lc

/-- The chance-constrained distortion weight set (`sec:calibration`, lines 305–307):
$\{\mu \in \mathbb{R}^{m+1}_{\uparrow} \cap \Delta^{m+1} : \mathbb{P}[\sum_{i=1}^k \mu_i \le
U_{(k)}, \, \forall k] \ge 1 - \delta\}$. -/
def distortionChanceSet (m : ℕ) (δ : ℝ) : Set (Fin (m + 1) → ℝ) :=
  {μ | μ ∈ monotoneCone (m + 1) ∩ simplex (m + 1) ∧
    1 - δ ≤ (uniformOrderStatMeasure m).real {y : Fin m → ℝ | ∀ k : Fin (m + 1),
      (∑ i ∈ Finset.Iic k, μ i) ≤ (Fin.snoc y 1 : Fin (m + 1) → ℝ) k}}

/-- **Convexity of the distortion chance-constrained calibration set** (`sec:calibration`,
lines 302–308): for every sample size `m` and tolerance `δ`, `distortionChanceSet m δ` is a convex
subset of `Fin (m + 1) → ℝ`, by Prékopa–Leindler applied to the uniform order-statistic density
on `StrictMono y ∧ ∀ i, y i ∈ Ioo 0 1`. -/
theorem convex_distortionChanceSet (m : ℕ) (δ : ℝ) : Convex ℝ (distortionChanceSet m δ) := by
  let S : Set ((Fin (m + 1) → ℝ) × (Fin m → ℝ)) :=
    {p | ∀ k : Fin m, (∑ i ∈ Finset.Iic k.castSucc, p.1 i) ≤ p.2 k}
  have hS_conv : Convex ℝ S := by
    intro p hp q hq a b ha hb _ k
    change (∑ i ∈ Finset.Iic k.castSucc, (a * p.1 i + b * q.1 i)) ≤ a * p.2 k + b * q.2 k
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hp k) ha) (mul_le_mul_of_nonneg_left (hq k) hb)
  have hS_meas : MeasurableSet S := by
    have heq : S = ⋂ k : Fin m, {p : (Fin (m + 1) → ℝ) × (Fin m → ℝ) |
        (∑ i ∈ Finset.Iic k.castSucc, p.1 i) ≤ p.2 k} := by
      ext p; simp [S]
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hlc : TauCeti.LogConcave fun μ : Fin (m + 1) → ℝ ↦
      uniformOrderStatMeasure m (Prod.mk μ ⁻¹' S) :=
    hS_conv.logConcave_measure_preimage_prodMk
      (fun _ h0 h1 ↦ hasPrekopaLeindler_uniformOrderStatMeasure m h0 h1) hS_meas
  have hconv_prob : Convex ℝ {μ : Fin (m + 1) → ℝ |
      ENNReal.ofReal (1 - δ) ≤ uniformOrderStatMeasure m (Prod.mk μ ⁻¹' S)} :=
    hlc.convex_ge (ENNReal.ofReal (1 - δ))
  have hset_eq : distortionChanceSet m δ =
      (monotoneCone (m + 1) ∩ simplex (m + 1)) ∩
        {μ : Fin (m + 1) → ℝ |
          ENNReal.ofReal (1 - δ) ≤ uniformOrderStatMeasure m (Prod.mk μ ⁻¹' S)} := by
    ext μ
    simp only [distortionChanceSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hμ ↦ ?_
    have hslice : {y : Fin m → ℝ | ∀ k : Fin (m + 1), (∑ i ∈ Finset.Iic k, μ i) ≤
        (Fin.snoc y 1 : Fin (m + 1) → ℝ) k} = Prod.mk μ ⁻¹' S := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
      constructor
      · intro h k
        simpa [Fin.snoc_castSucc] using h k.castSucc
      · intro h k
        induction k using Fin.lastCases with
        | last =>
          have huniv : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
          rw [huniv, (mem_simplex_iff.mp hμ.2).2, Fin.snoc_last]
        | cast r =>
          simpa [Fin.snoc_castSucc] using h r
    rw [hslice]
    have hne_top : uniformOrderStatMeasure m (Prod.mk μ ⁻¹' S) ≠ ⊤ := measure_ne_top _ _
    by_cases h1 : 0 ≤ 1 - δ
    · exact (ENNReal.ofReal_le_iff_le_toReal hne_top).symm
    · have hlt : 1 - δ ≤ 0 := (not_le.mp h1).le
      rw [ENNReal.ofReal_eq_zero.mpr hlt]
      simp [hlt.trans measureReal_nonneg]
  rw [hset_eq]
  exact ((convex_monotoneCone (m + 1)).inter (convex_simplex (m + 1))).inter hconv_prob

/-- Convexity of the distortion calibration objective over the chance-constrained feasible set:
if `φ` is convex on `monotoneCone (m + 1) ∩ simplex (m + 1)`, then `φ` is convex on
`distortionChanceSet m δ`. -/
theorem convexOn_distortionCalibration {m : ℕ} {δ : ℝ} {φ : (Fin (m + 1) → ℝ) → ℝ}
    (hφ : ConvexOn ℝ (monotoneCone (m + 1) ∩ simplex (m + 1)) φ) :
    ConvexOn ℝ (distortionChanceSet m δ) φ :=
  hφ.subset (fun _ hμ ↦ hμ.1) (convex_distortionChanceSet m δ)

/-- Non-vacuity witness: `Pi.single (Fin.last m) 1 ∈ distortionChanceSet m δ` for `0 ≤ δ`. -/
theorem single_last_mem_distortionChanceSet (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    Pi.single (Fin.last m) (1 : ℝ) ∈ distortionChanceSet m δ := by
  classical
  have hmono : Pi.single (Fin.last m) (1 : ℝ) ∈ monotoneCone (m + 1) := by
    intro a b hab
    by_cases hb : b = Fin.last m
    · subst hb
      by_cases ha : a = Fin.last m
      · subst ha; exact le_rfl
      · simp [Pi.single_eq_of_ne ha]
    · have ha : a ≠ Fin.last m := fun h ↦ by subst h; exact hb (le_antisymm (Fin.le_last _) hab)
      simp [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne hb]
  have hsimp : Pi.single (Fin.last m) (1 : ℝ) ∈ simplex (m + 1) := single_mem_simplex (Fin.last m)
  refine ⟨⟨hmono, hsimp⟩, ?_⟩
  have hae : ∀ᵐ y ∂uniformOrderStatMeasure m, ∀ k : Fin (m + 1),
      (∑ i ∈ Finset.Iic k, Pi.single (Fin.last m) (1 : ℝ) i) ≤
        (Fin.snoc y 1 : Fin (m + 1) → ℝ) k := by
    have hcube : ∀ᵐ y ∂uniformOrderStatMeasure m, ∀ i : Fin m, y i ∈ Set.Ioo (0 : ℝ) 1 := by
      have hmeas_cube : MeasurableSet {y : Fin m → ℝ | ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1} := by
        have : {y : Fin m → ℝ | ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1} =
            Set.univ.pi fun _ ↦ Set.Ioo (0 : ℝ) 1 := by ext y; simp
        rw [this]
        exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
      rw [uniformOrderStatMeasure_def, ae_map_iff (by fun_prop) hmeas_cube]
      have hU : ∀ᵐ x ∂(Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure (0 : ℝ) 1),
          ∀ i : Fin m, x i ∈ Set.Ioo (0 : ℝ) 1 := by
        have hU_eq : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 =
            volume.restrict (Set.Ioo (0 : ℝ) 1) := by
          rw [TauCeti.Probability.uniformMeasure_eq_smul]
          norm_num
          exact MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm
        have h1 : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure (0 : ℝ) 1,
            u ∈ Set.Ioo (0 : ℝ) 1 := by
          rw [hU_eq]
          exact ae_restrict_mem measurableSet_Ioo
        exact ae_all_iff.mpr fun i ↦ Measure.tendsto_eval_ae_ae.eventually h1
      filter_upwards [hU] with x hx i
      simp only [TauCeti.orderStatistic_def]
      exact hx (Tuple.sort x i)
    filter_upwards [hcube] with y hy k
    induction k using Fin.lastCases with
    | last =>
      have huniv : Finset.Iic (Fin.last m) = Finset.univ := by ext j; simp [Fin.le_last]
      rw [huniv, (mem_simplex_iff.mp hsimp).2, Fin.snoc_last]
    | cast r =>
      have hzero : ∑ i ∈ Finset.Iic r.castSucc, Pi.single (Fin.last m) (1 : ℝ) i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hlt : i < Fin.last m := lt_of_le_of_ne (Finset.mem_Iic.mp hi |>.trans (Fin.le_last _))
          fun h ↦ by
            have hle := Finset.mem_Iic.mp hi
            rw [h] at hle
            exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last r))
        simp [hlt.ne]
      rw [hzero, Fin.snoc_castSucc]
      exact (hy r).1.le
  have h1 : (uniformOrderStatMeasure m).real {y : Fin m → ℝ | ∀ k : Fin (m + 1),
      (∑ i ∈ Finset.Iic k, Pi.single (Fin.last m) (1 : ℝ) i) ≤
        (Fin.snoc y 1 : Fin (m + 1) → ℝ) k} = 1 := by
    have hae_univ : ({y : Fin m → ℝ | ∀ k : Fin (m + 1),
        (∑ i ∈ Finset.Iic k, Pi.single (Fin.last m) (1 : ℝ) i) ≤
          (Fin.snoc y 1 : Fin (m + 1) → ℝ) k} : Set (Fin m → ℝ)) =ᵐ[
          uniformOrderStatMeasure m] Set.univ := by
      filter_upwards [hae] with y hy
      exact ⟨fun _ ↦ Set.mem_univ y, fun _ ↦ hy⟩
    rw [Measure.real, measure_congr hae_univ, measure_univ, ENNReal.toReal_one]
  rw [h1]
  linarith

end DistortionCalibrationConvexity

/-! ### Newsvendor loss, upper bound, convexity, and chance guarantee (`content-old/cases.tex`) -/

section Newsvendor

/-- **Newsvendor loss (`content-old/cases.tex`, line 25)**:
$\ell(\theta, \xi) = c \theta + b [\xi - \theta]_+ + h [\theta - \xi]_+$. -/
def newsvendorLoss (c b h θ ξ : ℝ) : ℝ :=
  c * θ + b * max (ξ - θ) 0 + h * max (θ - ξ) 0

/-- Bridge connecting `newsvendorLoss` (`content-old/cases.tex`, line 25) to canonical
`ProbabilityTheory.newsvendorLoss` (`PaperLib.Probability.Decision.Newsvendor`). -/
theorem newsvendorLoss_eq_paperLib (c b h θ ξ : ℝ) :
    newsvendorLoss c b h θ ξ = c * θ + ProbabilityTheory.newsvendorLoss h b ξ θ := by
  rw [newsvendorLoss, ProbabilityTheory.newsvendorLoss_apply]
  ring

/-- Robust worst-case upper bound $\ell_n(\theta) = \max\{(c - b)\theta + b \bar{D}, (c +
h)\theta\}$ for demand $\xi \in [0, \bar{D}]$ (`cases.tex`, line 29). -/
def newsvendorUpperBound (c b h Dbar θ : ℝ) : ℝ :=
  max ((c - b) * θ + b * Dbar) ((c + h) * θ)

/-- Pointwise validity of `newsvendorUpperBound` on `[0, Dbar]` when `0 ≤ b` and `0 ≤ h`. -/
theorem newsvendorLoss_le_upperBound {c b h Dbar θ ξ : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hξ0 : 0 ≤ ξ) (hξD : ξ ≤ Dbar) :
    newsvendorLoss c b h θ ξ ≤ newsvendorUpperBound c b h Dbar θ := by
  rw [newsvendorLoss, newsvendorUpperBound]
  rcases le_total θ ξ with hθξ | hξθ
  · rw [max_eq_left (sub_nonneg.mpr hθξ), max_eq_right (sub_nonpos.mpr hθξ), mul_zero, add_zero]
    have hmul : b * (ξ - θ) ≤ b * (Dbar - θ) := mul_le_mul_of_nonneg_left (by linarith) hb
    refine le_trans ?_ (le_max_left _ _)
    linarith
  · rw [max_eq_right (sub_nonpos.mpr hξθ), max_eq_left (sub_nonneg.mpr hξθ), mul_zero, add_zero]
    have hmul : h * (θ - ξ) ≤ h * θ := mul_le_mul_of_nonneg_left (by linarith) hh
    refine le_trans ?_ (le_max_right _ _)
    linarith

/-- Exact supremum characterization of `newsvendorUpperBound` over `[0, Dbar]`: for `0 ≤ Dbar`,
`0 ≤ b`, and `0 ≤ h`,
$\sup_{\xi \in [0, \bar{D}]} \ell(\theta, \xi) = \max\{(c - b)\theta + b \bar{D}, (c + h)\theta\}$.
-/
theorem newsvendorUpperBound_eq_sSup {c b h Dbar θ : ℝ} (hD : 0 ≤ Dbar) (hb : 0 ≤ b) (hh : 0 ≤ h) :
    sSup ((fun ξ ↦ newsvendorLoss c b h θ ξ) '' Set.Icc (0 : ℝ) Dbar) =
      newsvendorUpperBound c b h Dbar θ := by
  have hne : ((fun ξ ↦ newsvendorLoss c b h θ ξ) '' Set.Icc (0 : ℝ) Dbar).Nonempty :=
    ⟨newsvendorLoss c b h θ 0, 0, ⟨le_rfl, hD⟩, rfl⟩
  have hbdd : BddAbove ((fun ξ ↦ newsvendorLoss c b h θ ξ) '' Set.Icc (0 : ℝ) Dbar) := by
    refine ⟨newsvendorUpperBound c b h Dbar θ, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    exact newsvendorLoss_le_upperBound hb hh hξ.1 hξ.2
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact newsvendorLoss_le_upperBound hb hh hξ.1 hξ.2
  · rw [newsvendorUpperBound]
    refine max_le ?_ ?_
    · have hD_mem : newsvendorLoss c b h θ Dbar ∈
          (fun ξ ↦ newsvendorLoss c b h θ ξ) '' Set.Icc (0 : ℝ) Dbar :=
        ⟨Dbar, ⟨hD, le_rfl⟩, rfl⟩
      refine le_trans ?_ (le_csSup hbdd hD_mem)
      rw [newsvendorLoss]
      have h1 : b * (Dbar - θ) ≤ b * max (Dbar - θ) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hb
      have h2 : 0 ≤ h * max (θ - Dbar) 0 := mul_nonneg hh (le_max_right _ _)
      linarith
    · have h0_mem : newsvendorLoss c b h θ 0 ∈
          (fun ξ ↦ newsvendorLoss c b h θ ξ) '' Set.Icc (0 : ℝ) Dbar :=
        ⟨0, ⟨le_rfl, hD⟩, rfl⟩
      refine le_trans ?_ (le_csSup hbdd h0_mem)
      rw [newsvendorLoss]
      have h1 : 0 ≤ b * max (0 - θ) 0 := mul_nonneg hb (le_max_right _ _)
      have h2 : h * θ ≤ h * max (θ - 0) 0 :=
        mul_le_mul_of_nonneg_left (by simp) hh
      linarith

/-- Convexity of `θ ↦ newsvendorLoss c b h θ ξ` when `0 ≤ b` and `0 ≤ h`. -/
theorem convexOn_newsvendorLoss {c b h ξ : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    ConvexOn ℝ Set.univ (fun θ ↦ newsvendorLoss c b h θ ξ) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [newsvendorLoss, smul_eq_mul]
  have hlin : c * (t₁ * θ₁ + t₂ * θ₂) = t₁ * (c * θ₁) + t₂ * (c * θ₂) := by ring
  have h1 : max (ξ - (t₁ * θ₁ + t₂ * θ₂)) 0 ≤ t₁ * max (ξ - θ₁) 0 + t₂ * max (ξ - θ₂) 0 := by
    have heq : ξ - (t₁ * θ₁ + t₂ * θ₂) = t₁ * (ξ - θ₁) + t₂ * (ξ - θ₂) := by
      calc ξ - (t₁ * θ₁ + t₂ * θ₂) = (t₁ + t₂) * ξ - (t₁ * θ₁ + t₂ * θ₂) := by
            rw [hsum, one_mul]
        _ = t₁ * (ξ - θ₁) + t₂ * (ξ - θ₂) := by ring
    rw [heq]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂))
      (add_nonneg (mul_nonneg ht₁ (le_max_right _ _)) (mul_nonneg ht₂ (le_max_right _ _)))
  have h2 : max ((t₁ * θ₁ + t₂ * θ₂) - ξ) 0 ≤ t₁ * max (θ₁ - ξ) 0 + t₂ * max (θ₂ - ξ) 0 := by
    have heq : (t₁ * θ₁ + t₂ * θ₂) - ξ = t₁ * (θ₁ - ξ) + t₂ * (θ₂ - ξ) := by
      calc (t₁ * θ₁ + t₂ * θ₂) - ξ = (t₁ * θ₁ + t₂ * θ₂) - (t₁ + t₂) * ξ := by
            rw [hsum, one_mul]
        _ = t₁ * (θ₁ - ξ) + t₂ * (θ₂ - ξ) := by ring
    rw [heq]
    exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂))
      (add_nonneg (mul_nonneg ht₁ (le_max_right _ _)) (mul_nonneg ht₂ (le_max_right _ _)))
  have h1' := mul_le_mul_of_nonneg_left h1 hb
  have h2' := mul_le_mul_of_nonneg_left h2 hh
  linarith

/-- Finite-sample ordered-risk chance bound for the Newsvendor loss (`cases.tex`, lines 25–30)
under demand supported almost surely on `[0, Dbar]`. -/
theorem newsvendor_orderedRisk_bound {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {demandLaw : Measure ℝ} [IsProbabilityMeasure demandLaw]
    {c b h Dbar : ℝ} (hsupp : ∀ᵐ ξ ∂demandLaw, ξ ∈ Set.Icc (0 : ℝ) Dbar)
    (hb : 0 ≤ b) (hh : 0 ≤ h) (θ : ℝ)
    {ξ : Fin m → Ω → ℝ} (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) demandLaw P)
    {A : Set (Fin (m + 1) → ℝ)} (hAperm : Convex.IsPermInvariant A)
    (hE_meas : MeasurableSet (A + majorizationCone (m + 1))) :
    (uniformSimplexMeasure (m + 1)).real (A + majorizationCone (m + 1)) ≤
      P.real {ω | ((∫ x, newsvendorLoss c b h θ x ∂demandLaw : ℝ) : EReal) ≤
        orderedRisk A (Fin.snoc (fun i ↦ newsvendorLoss c b h θ (ξ i ω))
          (newsvendorUpperBound c b h Dbar θ))} := by
  let L : ℝ → ℝ := fun x ↦ newsvendorLoss c b h θ x
  have hL_meas : Measurable L := by
    dsimp only [L, newsvendorLoss]
    fun_prop
  let lossLaw : Measure ℝ := demandLaw.map L
  have hloss_prob : IsProbabilityMeasure lossLaw :=
    (Measure.isProbabilityMeasure_map_iff hL_meas.aemeasurable).mpr ‹_›
  let C : ℝ := |c * θ| + b * (Dbar + |θ|) + h * (|θ| + Dbar)
  have hL_bound : ∀ᵐ x ∂demandLaw, ‖L x‖ ≤ C := by
    filter_upwards [hsupp] with x hx
    have h1 : max (x - θ) 0 ≤ Dbar + |θ| :=
      max_le (by linarith [hx.2, neg_abs_le θ]) (by linarith [hx.1, hx.2, abs_nonneg θ])
    have h2 : max (θ - x) 0 ≤ |θ| + Dbar :=
      max_le (by linarith [hx.1, hx.2, le_abs_self θ]) (by linarith [hx.1, hx.2, abs_nonneg θ])
    dsimp only [L, newsvendorLoss, C]
    rw [Real.norm_eq_abs]
    have hnn1 : 0 ≤ b * max (x - θ) 0 := mul_nonneg hb (le_max_right _ _)
    have hnn2 : 0 ≤ h * max (θ - x) 0 := mul_nonneg hh (le_max_right _ _)
    calc |c * θ + b * max (x - θ) 0 + h * max (θ - x) 0|
        ≤ |c * θ| + |b * max (x - θ) 0| + |h * max (θ - x) 0| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |c * θ| + b * max (x - θ) 0 + h * max (θ - x) 0 := by
          rw [abs_of_nonneg hnn1, abs_of_nonneg hnn2]
      _ ≤ |c * θ| + b * (Dbar + |θ|) + h * (|θ| + Dbar) := by
          gcongr
  have hInt_L : Integrable L demandLaw :=
    Integrable.of_bound hL_meas.aestronglyMeasurable C hL_bound
  have hInt_id : Integrable id lossLaw :=
    (integrable_map_measure aestronglyMeasurable_id hL_meas.aemeasurable).mpr hInt_L
  have hZmax : ∀ᵐ y ∂lossLaw, y ≤ newsvendorUpperBound c b h Dbar θ := by
    refine (ae_map_iff hL_meas.aemeasurable measurableSet_Iic).mpr ?_
    filter_upwards [hsupp] with x hx
    exact newsvendorLoss_le_upperBound hb hh hx.1 hx.2
  have hindep_L : iIndepFun (fun i ω ↦ L (ξ i ω)) P :=
    hindep.comp (fun _ ↦ L) (fun _ ↦ hL_meas)
  have hlaw_L : ∀ i, HasLaw (fun ω ↦ L (ξ i ω)) lossLaw P := fun i ↦
    ⟨hL_meas.comp_aemeasurable (hlaw i).aemeasurable, by
      rw [show (fun ω ↦ L (ξ i ω)) = L ∘ ξ i from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hL_meas.aemeasurable (hlaw i).aemeasurable,
        (hlaw i).map_eq]⟩
  have hmean : ∫ y, y ∂lossLaw = ∫ x, L x ∂demandLaw :=
    integral_map hL_meas.aemeasurable aestronglyMeasurable_id
  simpa only [hmean] using
    mean_bound_uniformSimplex hInt_id hZmax hindep_L hlaw_L hAperm hE_meas

private lemma convexOn_newsvendorUpperBound (c b h Dbar : ℝ) :
    ConvexOn ℝ Set.univ (fun θ ↦ newsvendorUpperBound c b h Dbar θ) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [newsvendorUpperBound, smul_eq_mul]
  refine max_le ?_ ?_
  · have heq : (c - b) * (t₁ * θ₁ + t₂ * θ₂) + b * Dbar =
        t₁ * ((c - b) * θ₁ + b * Dbar) + t₂ * ((c - b) * θ₂ + b * Dbar) := by
      calc (c - b) * (t₁ * θ₁ + t₂ * θ₂) + b * Dbar
          = (c - b) * (t₁ * θ₁ + t₂ * θ₂) + (t₁ + t₂) * (b * Dbar) := by rw [hsum, one_mul]
        _ = t₁ * ((c - b) * θ₁ + b * Dbar) + t₂ * ((c - b) * θ₂ + b * Dbar) := by ring
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₂)
  · have heq : (c + h) * (t₁ * θ₁ + t₂ * θ₂) =
        t₁ * ((c + h) * θ₁) + t₂ * ((c + h) * θ₂) := by ring
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₁)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₂)

private lemma convexOn_orderedRiskReal_comp {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A : Set (Fin n → ℝ)} (hAne : A.Nonempty) (hAsub : A ⊆ simplex n)
    {f : Fin n → E → ℝ} (hf : ∀ i, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun θ ↦ orderedRiskReal A (fun i ↦ f i θ)) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  dsimp only
  rw [orderedRiskReal_def]
  refine csSup_le (hAne.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  have hμ_nn : ∀ i, 0 ≤ μ i := (mem_simplex_iff.mp (hAsub hμ)).1
  have hdot : μ ⬝ᵥ (fun i ↦ f i (t₁ • θ₁ + t₂ • θ₂)) ≤
      t₁ * (μ ⬝ᵥ fun i ↦ f i θ₁) + t₂ * (μ ⬝ᵥ fun i ↦ f i θ₂) := by
    calc μ ⬝ᵥ (fun i ↦ f i (t₁ • θ₁ + t₂ • θ₂))
        = ∑ i : Fin n, μ i * f i (t₁ • θ₁ + t₂ • θ₂) := rfl
      _ ≤ ∑ i : Fin n, μ i * (t₁ * f i θ₁ + t₂ * f i θ₂) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((hf i).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) ht₁ ht₂ hsum) (hμ_nn i)
      _ = t₁ * (∑ i : Fin n, μ i * f i θ₁) + t₂ * (∑ i : Fin n, μ i * f i θ₂) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = t₁ * (μ ⬝ᵥ fun i ↦ f i θ₁) + t₂ * (μ ⬝ᵥ fun i ↦ f i θ₂) := rfl
  have h1 : μ ⬝ᵥ (fun i ↦ f i θ₁) ≤ orderedRiskReal A (fun i ↦ f i θ₁) :=
    le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _) ⟨μ, hμ, rfl⟩
  have h2 : μ ⬝ᵥ (fun i ↦ f i θ₂) ≤ orderedRiskReal A (fun i ↦ f i θ₂) :=
    le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _) ⟨μ, hμ, rfl⟩
  simpa only [smul_eq_mul] using hdot.trans
    (add_le_add (mul_le_mul_of_nonneg_left h1 ht₁) (mul_le_mul_of_nonneg_left h2 ht₂))

/-- Convexity of the ordered-risk Newsvendor objective in the order quantity `θ` for any nonempty
ambiguity set `A ⊆ simplex (m + 1)` and nonnegative backorder/holding costs `b, h`. -/
theorem convexOn_orderedRiskReal_newsvendor {m : ℕ} {A : Set (Fin (m + 1) → ℝ)}
    (hAne : A.Nonempty) (hAsub : A ⊆ simplex (m + 1)) {c b h Dbar : ℝ}
    (hb : 0 ≤ b) (hh : 0 ≤ h) (ξ : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (fun θ ↦ orderedRiskReal A
      (Fin.snoc (fun i ↦ newsvendorLoss c b h θ (ξ i)) (newsvendorUpperBound c b h Dbar θ))) := by
  have hconv : ∀ k : Fin (m + 1), ConvexOn ℝ Set.univ (fun θ ↦
      (Fin.snoc (fun i ↦ newsvendorLoss c b h θ (ξ i))
        (newsvendorUpperBound c b h Dbar θ) : Fin (m + 1) → ℝ) k) := fun k ↦ by
    induction k using Fin.lastCases with
    | last =>
      simpa only [Fin.snoc_last] using convexOn_newsvendorUpperBound c b h Dbar
    | cast i =>
      simpa only [Fin.snoc_castSucc] using convexOn_newsvendorLoss (c := c) (ξ := ξ i) hb hh
  exact convexOn_orderedRiskReal_comp hAne hAsub hconv

/-- Unconditional non-degenerate joint-hypothesis witness for `newsvendor_orderedRisk_bound`
with the Newsvendor parameters (`c = 1`, `b = 14`, `h = 2`, `Dbar = 100`, `m = 19` corresponding
to `n = 20`, `A = simplex 20`, and uniform demand on `[0, 100]`). -/
theorem exists_newsvendor_orderedRisk_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (demandLaw : Measure ℝ)
      (ξ : Fin 19 → Ω → ℝ) (A : Set (Fin 20 → ℝ)) (θ : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure demandLaw ∧
        (∀ᵐ x ∂demandLaw, x ∈ Set.Icc (0 : ℝ) 100) ∧
        (0 : ℝ) ≤ 14 ∧ (0 : ℝ) ≤ 2 ∧
        iIndepFun ξ P ∧ (∀ i, HasLaw (ξ i) demandLaw P) ∧
        A = simplex 20 ∧ A.Nonempty ∧ A ⊆ simplex 20 ∧ Convex.IsPermInvariant A ∧
        MeasurableSet (A + majorizationCone 20) ∧
        (uniformSimplexMeasure 20).real (A + majorizationCone 20) ≤
          P.real {ω | ((∫ x, newsvendorLoss 1 14 2 θ x ∂demandLaw : ℝ) : EReal) ≤
            orderedRisk A (Fin.snoc (fun i ↦ newsvendorLoss 1 14 2 θ (ξ i ω))
              (newsvendorUpperBound 1 14 2 100 θ))} := by
  let D : Measure ℝ := TauCeti.Probability.uniformMeasure (0 : ℝ) 100
  have hD_prob : IsProbabilityMeasure D :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 100)
  let P : Measure (Fin 19 → ℝ) := Measure.pi fun _ : Fin 19 ↦ D
  have hP_prob : IsProbabilityMeasure P := Measure.pi.instIsProbabilityMeasure _
  have hsupp : ∀ᵐ x ∂D, x ∈ Set.Icc (0 : ℝ) 100 := by
    rw [show D = (ENNReal.ofReal (100 - 0))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) 100) from
      TauCeti.Probability.uniformMeasure_eq_smul]
    exact Measure.ae_smul_measure
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ Set.Ioc_subset_Icc_self hx) _
  have hindep : iIndepFun (fun (i : Fin 19) (ω : Fin 19 → ℝ) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_pi fun _ : Fin 19 ↦ aemeasurable_id
  have hlaw : ∀ i : Fin 19, HasLaw (fun ω : Fin 19 → ℝ ↦ ω i) D P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 19 ↦ D) i).map_eq⟩
  have hAne : (simplex 20).Nonempty :=
    ⟨fun _ ↦ (20 : ℝ)⁻¹, barycenter_mem_simplex (by omega : 0 < 20)⟩
  have hE_meas : MeasurableSet (simplex 20 + majorizationCone 20) :=
    measurableSet_add_majorizationCone_of_isCompact (isCompact_simplex 20)
  refine ⟨Fin 19 → ℝ, inferInstance, P, D, fun i ω ↦ ω i, simplex 20, 50,
    hP_prob, hD_prob, hsupp, by norm_num, by norm_num, hindep, hlaw, rfl, hAne, Subset.rfl,
    isPermInvariant_simplex 20, hE_meas,
    newsvendor_orderedRisk_bound hsupp (by norm_num) (by norm_num) 50 hindep hlaw
      (isPermInvariant_simplex 20) hE_meas⟩

end Newsvendor

end Papers.arxiv_2303_09196
