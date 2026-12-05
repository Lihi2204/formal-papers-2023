module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charilaos Efthymiou, Kostas Zampetakis,
   "Broadcasting with Random Matrices", arXiv:2302.11657 (v1), https://arxiv.org/abs/2302.11657v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_11657.TreeInfluences

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Broadcasting with Random Matrices: Second-Moment Reconstruction and Flipped Majority Vote

Formalization of Sections 9–12 (`sec:ProofGeneralReconstruction`, `sec:ProofOfSecontToTV`,
`sec:LemRatioOfFh`, `sec:ProofLemmaBound`) of Efthymiou and Zampetakis,
*"Broadcasting with Random Matrices"* (`arXiv:2302.11657v1`):

## Main declarations

- **Section 10 (`sec:ProofOfSecontToTV`)**: `condRootGivenStat`, `lem:LowerTV`
  (`expected_condRootDiff_abs_le_sphereTV`, `expected_condRootDiff_sq_le_sphereTV`), Cauchy–Schwarz
  (`sq_condSphereIntegral_sub_le_four_mul`, `sq_integral_le_four_mul_of_sq_le`),
  `lem:YuvalSecSpin` (`sq_expected_diff_le_secondMoment`), and `thm:TVtoSecond`
  (`secondMoment_sphereTV_lowerBound`, `secondMoment_sphereTV_lowerBound_determ`).
- **Section 11 (`sec:LemRatioOfFh`)**: `lem:ExpSigma` (`condSpinExp_eq_prod_signedEdgeInfluence`),
  `lem:ExpSigmaSigma` (`twoPointSpinCorr_eq_prod_signedEdgeInfluence`), `def:DefOfFlipMaj`
  (`flippedMajorityVote`), and `prop:RatioOfFh` (`flippedMajorityVote_expected_diff`,
  `flippedMajorityVote_expected_sq`).
- **Sections 9 & 12 (`sec:ProofGeneralReconstruction`, `sec:ProofLemmaBound`)**:
  `lem:lowerBoundDtree` (`deltaAry_flippedMajorityVote_ratio_ge`) and `thrm:GeneralDeltary`
  (`deltaAry_reconstruction`).

## Source correspondence

In Efthymiou & Zampetakis (`arXiv:2302.11657v1`): Section 9 (`thrm:GeneralDeltary`), Section 10
(`thm:TVtoSecond`, `lem:LowerTV`, `lem:YuvalSecSpin`), Section 11 (`def:DefOfFlipMaj`,
`prop:RatioOfFh`, `lem:ExpSigma`, `lem:ExpSigmaSigma`), Section 12 (`lem:lowerBoundDtree`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_11657

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal

/-! ### 1. Conditional root marginals and second-moment lower bound (`thm:TVtoSecond`) -/

section SecondMomentBound

private lemma integral_fintype_real {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    ∫ x, f x ∂μ = ∑ x : α, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

private lemma measureReal_eq_sum_filter {α : Type*} [MeasurableSpace α] [Fintype α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (s : Set α) [DecidablePred (· ∈ s)] :
    μ.real s = ∑ x ∈ Finset.univ.filter (· ∈ s), μ.real {x} := by
  have hs : s = ⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set α) := by ext x; simp
  nth_rw 1 [hs]
  exact measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun x _ ↦ measurableSet_singleton x)

private lemma integral_comp_stat_eq_sum_image {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    (h_stat : α → ℝ) (S : Finset ℝ) (hmaps : ∀ x : α, h_stat x ∈ S) (g : ℝ → ℝ) :
    ∫ x, g (h_stat x) ∂μ = ∑ t ∈ S, g t * μ.real {x : α | h_stat x = t} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [integral_fintype_real, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
    (g := h_stat) (fun x _ ↦ hmaps x)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [measureReal_eq_sum_filter μ {x : α | h_stat x = t}, Finset.mul_sum]
  refine Finset.sum_congr (by ext x; simp) fun x hx ↦ ?_
  rw [(Finset.mem_filter.mp hx).2, mul_comm]

/-- Conditional probability `μ(σ(r) = s | G(σ_Λ) = t)` of the root spin given `stat(σ_Λ) = t`
(`sec:ProofOfSecontToTV`, `\eqref{eq:LowerTV}`). -/
noncomputable def condRootGivenStat {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) (t : ℝ) (s : Bool) : ℝ :=
  ((spinGlassGibbsMeasure G_gr J β)[|{σ : V → Bool | stat (fun v ↦ σ v.1) = t}]).real
    {σ : V → Bool | σ r = s}

/-- Definitional unfolding of `condRootGivenStat`. -/
theorem condRootGivenStat_def {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) (t : ℝ) (s : Bool) :
    condRootGivenStat G_gr J β r h stat t s =
      ((spinGlassGibbsMeasure G_gr J β)[|{σ : V → Bool | stat (fun v ↦ σ v.1) = t}]).real
        {σ : V → Bool | σ r = s} := rfl

private lemma measurable_restrictToSphere {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (r : V) (h : ℕ) :
    Measurable (fun (σ : V → Bool) (v : spinGlassSphereFinset G_gr r h) ↦ σ v.1) :=
  measurable_pi_iff.mpr fun (v : spinGlassSphereFinset G_gr r h) ↦ measurable_pi_apply v.1

private lemma condRootGivenStat_mul_measureReal {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) (t : ℝ) (s : Bool) :
    condRootGivenStat G_gr J β r h stat t s *
        (spinGlassGibbsMeasure G_gr J β).real {σ : V → Bool | stat (fun v ↦ σ v.1) = t} =
      (1 / 2 : ℝ) * (spinGlassCondSphereLaw G_gr J β r h s).real {τ | stat τ = t} := by
  let μ := spinGlassGibbsMeasure G_gr J β
  let A : Set (V → Bool) := {σ | stat (fun v ↦ σ v.1) = t}
  let B : Set (spinGlassSphereFinset G_gr r h → Bool) := {τ | stat τ = t}
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hB_meas : MeasurableSet B := (Set.toFinite B).measurableSet
  have hr_meas : MeasurableSet {σ : V → Bool | σ r = s} :=
    @measurable_pi_apply V (fun _ ↦ Bool) _ r {s} (measurableSet_singleton s)
  have hlhs : condRootGivenStat G_gr J β r h stat t s * μ.real A =
      μ.real (A ∩ {σ : V → Bool | σ r = s}) := by
    rw [condRootGivenStat_def, measureReal_def, cond_apply hA_meas, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    change (μ.real A)⁻¹ * μ.real (A ∩ {σ : V → Bool | σ r = s}) * μ.real A = _
    by_cases h0 : μ.real A = 0
    · have hA0 : μ A = 0 :=
        (ENNReal.toReal_eq_zero_iff (μ A)).mp h0 |>.resolve_right (measure_ne_top μ A)
      rw [h0, measureReal_def, measure_mono_null Set.inter_subset_left hA0,
        ENNReal.toReal_zero, mul_zero]
    · field_simp [h0]
  have hrhs : (spinGlassCondSphereLaw G_gr J β r h s).real B =
      2 * μ.real (A ∩ {σ : V → Bool | σ r = s}) := by
    rw [spinGlassCondSphereLaw_def, measureReal_def,
      Measure.map_apply (measurable_restrictToSphere G_gr r h) hB_meas, cond_apply hr_meas,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
      spinGlassGibbsMeasure_real_eval_eq_half, show ({σ : V → Bool | σ r = s} ∩
        (fun (σ : V → Bool) (v : spinGlassSphereFinset G_gr r h) ↦ σ v.1) ⁻¹' B) =
        A ∩ {σ : V → Bool | σ r = s} by ext σ; simp [A, B, and_comm]]
    ring
  rw [hlhs, hrhs]; ring

private lemma abs_condRootGivenStat_sub_le_one {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) (t : ℝ) :
    |condRootGivenStat G_gr J β r h stat t true -
      condRootGivenStat G_gr J β r h stat t false| ≤ 1 := by
  let ν := (spinGlassGibbsMeasure G_gr J β)[|{σ : V → Bool | stat (fun v ↦ σ v.1) = t}]
  have h1 : 0 ≤ ν.real {σ : V → Bool | σ r = true} := measureReal_nonneg
  have h2 : 0 ≤ ν.real {σ : V → Bool | σ r = false} := measureReal_nonneg
  have hdisj : Disjoint {σ : V → Bool | σ r = true} {σ : V → Bool | σ r = false} :=
    Set.disjoint_left.mpr fun _ ht hf ↦ Bool.false_ne_true (hf.symm.trans ht)
  have hmf : MeasurableSet {σ : V → Bool | σ r = false} :=
    @measurable_pi_apply V (fun _ ↦ Bool) _ r {false} (measurableSet_singleton false)
  have hsum : ν.real {σ : V → Bool | σ r = true} + ν.real {σ : V → Bool | σ r = false} ≤ 1 := by
    rw [← measureReal_union hdisj hmf]
    by_cases h0 : (spinGlassGibbsMeasure G_gr J β)
        {σ : V → Bool | stat (fun v ↦ σ v.1) = t} = 0
    · simp [ν, cond_eq_zero.mpr (Or.inr h0)]
    · have _ : IsProbabilityMeasure ν := cond_isProbabilityMeasure h0
      exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ])
  rw [condRootGivenStat_def, condRootGivenStat_def, abs_le]
  constructor <;> linarith

/-- **Lemma `lem:LowerTV` (`\eqref{eq:LowerTV}`)**:
Expected absolute root posterior bias given `stat(σ_Λ)` is bounded above by
`spinGlassSphereTV G_gr J β r h`. -/
theorem expected_condRootDiff_abs_le_sphereTV {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) :
    (∫ σ : V → Bool,
      |condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) true -
        condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) false|
      ∂spinGlassGibbsMeasure G_gr J β) ≤
      spinGlassSphereTV G_gr J β r h := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let _ : Fintype (spinGlassSphereFinset G_gr r h → Bool) := Fintype.ofFinite _
  let μ := spinGlassGibbsMeasure G_gr J β
  let μp := spinGlassCondSphereLaw G_gr J β r h true
  let μm := spinGlassCondSphereLaw G_gr J β r h false
  let imStat : Finset ℝ := Finset.univ.image stat
  rw [integral_comp_stat_eq_sum_image μ (fun σ : V → Bool ↦ stat (fun v ↦ σ v.1)) imStat
    (fun _ ↦ Finset.mem_image_of_mem stat (Finset.mem_univ _))
    (fun t ↦ |condRootGivenStat G_gr J β r h stat t true -
      condRootGivenStat G_gr J β r h stat t false|)]
  have hbayes : ∀ t : ℝ,
      |condRootGivenStat G_gr J β r h stat t true -
          condRootGivenStat G_gr J β r h stat t false| *
        μ.real {σ : V → Bool | stat (fun v ↦ σ v.1) = t} =
      (1 / 2 : ℝ) * |μp.real {τ | stat τ = t} - μm.real {τ | stat τ = t}| := fun t ↦ by
    rw [← abs_of_nonneg (measureReal_nonneg : 0 ≤ μ.real _), ← abs_mul, sub_mul,
      condRootGivenStat_mul_measureReal G_gr J β r h stat t true,
      condRootGivenStat_mul_measureReal G_gr J β r h stat t false,
      ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  simp_rw [hbayes, ← Finset.mul_sum]
  rw [spinGlassSphereTV_eq_half_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := imStat) (g := stat)
    (fun τ _ ↦ Finset.mem_image_of_mem stat (Finset.mem_univ τ))]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [measureReal_eq_sum_filter μp {τ | stat τ = t},
    measureReal_eq_sum_filter μm {τ | stat τ = t}, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- **Quadratic root-bias contraction (`\eqref{eq:StepA4TVtoSecond}`)**:
Expected squared root posterior bias given `stat(σ_Λ)` is bounded above by
`spinGlassSphereTV G_gr J β r h`. -/
theorem expected_condRootDiff_sq_le_sphereTV {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) :
    (∫ σ : V → Bool,
      (condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) true -
        condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) false) ^ 2
      ∂spinGlassGibbsMeasure G_gr J β) ≤
      spinGlassSphereTV G_gr J β r h := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  refine (integral_mono Integrable.of_finite Integrable.of_finite fun σ ↦ ?_).trans
    (expected_condRootDiff_abs_le_sphereTV G_gr J β r h stat)
  have hle1 := abs_condRootGivenStat_sub_le_one G_gr J β r h stat (stat (fun v ↦ σ v.1))
  have hnn := abs_nonneg (condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) true -
    condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) false)
  rw [← sq_abs]; nlinarith

/-- **Pointwise fixed-`(G_gr, J)` Bayes–Cauchy–Schwarz inequality**:
`((∫ τ, stat τ ∂μ_Λ^+) - (∫ τ, stat τ ∂μ_Λ^-)) ^ 2 ≤ 4 * ⟨stat^2⟩_μ * ⟨D^2⟩_μ`. -/
theorem sq_condSphereIntegral_sub_le_four_mul {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) :
    (((∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
      (∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h false)) ^ 2) ≤
      4 * (∫ σ : V → Bool, (stat (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β) *
        (∫ σ : V → Bool,
          (condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) true -
            condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) false) ^ 2
          ∂spinGlassGibbsMeasure G_gr J β) := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let _ : Fintype (spinGlassSphereFinset G_gr r h → Bool) := Fintype.ofFinite _
  let μ := spinGlassGibbsMeasure G_gr J β
  let imStat : Finset ℝ := Finset.univ.image stat
  let D : ℝ → ℝ := fun t ↦
    condRootGivenStat G_gr J β r h stat t true - condRootGivenStat G_gr J β r h stat t false
  have hmaps_τ : ∀ τ : spinGlassSphereFinset G_gr r h → Bool, stat τ ∈ imStat :=
    fun τ ↦ Finset.mem_image_of_mem stat (Finset.mem_univ τ)
  have hmaps_σ : ∀ σ : V → Bool, stat (fun v ↦ σ v.1) ∈ imStat :=
    fun _ ↦ Finset.mem_image_of_mem stat (Finset.mem_univ _)
  have hdiff : (∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
      (∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h false) =
      2 * ∑ t ∈ imStat,
        (t * Real.sqrt (μ.real {σ : V → Bool | stat (fun v ↦ σ v.1) = t})) *
          (D t * Real.sqrt (μ.real {σ : V → Bool | stat (fun v ↦ σ v.1) = t})) := by
    rw [integral_comp_stat_eq_sum_image _ stat imStat hmaps_τ (fun x ↦ x),
      integral_comp_stat_eq_sum_image _ stat imStat hmaps_τ (fun x ↦ x),
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsq : Real.sqrt (μ.real {σ : V → Bool | stat (fun v ↦ σ v.1) = t}) *
        Real.sqrt (μ.real {σ : V → Bool | stat (fun v ↦ σ v.1) = t}) =
        μ.real {σ : V → Bool | stat (fun v ↦ σ v.1) = t} := Real.mul_self_sqrt measureReal_nonneg
    have h1 := condRootGivenStat_mul_measureReal G_gr J β r h stat t true
    have h2 := condRootGivenStat_mul_measureReal G_gr J β r h stat t false
    have hb : (spinGlassCondSphereLaw G_gr J β r h true).real {τ | stat τ = t} -
        (spinGlassCondSphereLaw G_gr J β r h false).real {τ | stat τ = t} =
        2 * (D t * μ.real {σ : V → Bool | stat (fun v ↦ σ v.1) = t}) := by
      dsimp only [D, μ]; linarith
    rw [← mul_sub, hb]; nth_rw 1 [← hsq]; ring
  have hsq_sum : ∀ f : ℝ → ℝ, (∫ σ : V → Bool, (f (stat (fun v ↦ σ v.1))) ^ 2 ∂μ) =
      ∑ t ∈ imStat, (f t * Real.sqrt (μ.real {σ : V → Bool | stat (fun v ↦ σ v.1) = t})) ^ 2 :=
    fun f ↦ by
      rw [integral_comp_stat_eq_sum_image μ (fun σ ↦ stat (fun v ↦ σ v.1)) imStat hmaps_σ
        (fun t ↦ (f t) ^ 2)]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
  rw [hdiff, show (∫ σ : V → Bool, (stat (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β) = _
      from hsq_sum (fun x ↦ x),
    show (∫ σ : V → Bool,
      (condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) true -
        condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) false) ^ 2
      ∂spinGlassGibbsMeasure G_gr J β) = _ from hsq_sum D,
    mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq imStat _ _) (by norm_num)

/-- **Pointwise fixed-`(G_gr, J)` second-moment sphere-TV bound**:
`((∫ τ, stat τ ∂μ_Λ^+) - (∫ τ, stat τ ∂μ_Λ^-)) ^ 2 ≤ 4 * ⟨stat^2⟩_μ * spinGlassSphereTV`. -/
theorem sq_condSphereIntegral_sub_le_four_mul_sphereTV {V : Type*} [Fintype V]
    (G_gr : SimpleGraph V) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) :
    (((∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
      (∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h false)) ^ 2) ≤
      4 * (∫ σ : V → Bool, (stat (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β) *
        spinGlassSphereTV G_gr J β r h :=
  (sq_condSphereIntegral_sub_le_four_mul G_gr J β r h stat).trans
    (mul_le_mul_of_nonneg_left (expected_condRootDiff_sq_le_sphereTV G_gr J β r h stat)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)))

/-- **Outer-measure quadratic Cauchy–Schwarz propagation**:
If `(X ω) ^ 2 ≤ 4 * A ω * B ω` with `0 ≤ A ω` and `0 ≤ B ω` for integrable `X, A, B` on `(Ω, P)`,
then `(∫ ω, X ω ∂P) ^ 2 ≤ 4 * (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P)`. -/
theorem sq_integral_le_four_mul_of_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X A B : Ω → ℝ} (hX : Integrable X P) (hA : Integrable A P) (hB : Integrable B P)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) (hsq : ∀ ω, X ω ^ 2 ≤ 4 * A ω * B ω) :
    (∫ ω, X ω ∂P) ^ 2 ≤ 4 * (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P) := by
  have hquad_pt : ∀ (s : ℝ) (ω : Ω), 0 ≤ (4 * s ^ 2) * A ω + (2 * s) * X ω + B ω := fun s ω ↦ by
    rcases eq_or_lt_of_le (hA0 ω) with hA_zero | hA_pos
    · have hX0 : X ω = 0 := sq_eq_zero_iff.mp
        (le_antisymm ((hsq ω).trans (by rw [← hA_zero]; norm_num)) (sq_nonneg _))
      rw [← hA_zero, hX0]; linarith [hB0 ω]
    · have hdisc : 0 ≤ (4 * s * A ω + X ω) ^ 2 + (4 * A ω * B ω - X ω ^ 2) :=
        add_nonneg (sq_nonneg _) (sub_nonneg.mpr (hsq ω))
      have hid : 4 * A ω * ((4 * s ^ 2) * A ω + (2 * s) * X ω + B ω) =
          (4 * s * A ω + X ω) ^ 2 + (4 * A ω * B ω - X ω ^ 2) := by ring
      nlinarith
  have hquad_int : ∀ s : ℝ,
      0 ≤ (4 * s ^ 2) * (∫ ω, A ω ∂P) + (2 * s) * (∫ ω, X ω ∂P) + (∫ ω, B ω ∂P) := fun s ↦ by
    have hint1 : Integrable (fun ω ↦ (4 * s ^ 2) * A ω + (2 * s) * X ω) P :=
      (hA.const_mul (4 * s ^ 2)).add (hX.const_mul (2 * s))
    have hnn : 0 ≤ ∫ ω, ((4 * s ^ 2) * A ω + (2 * s) * X ω + B ω) ∂P :=
      integral_nonneg (hquad_pt s)
    rwa [integral_add hint1 hB, integral_add (hA.const_mul _) (hX.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
  set IA := ∫ ω, A ω ∂P; set IX := ∫ ω, X ω ∂P; set IB := ∫ ω, B ω ∂P
  have hIA0 : 0 ≤ IA := integral_nonneg hA0
  rcases eq_or_lt_of_le hIA0 with hIA_zero | hIA_pos
  · by_cases hIX0 : IX = 0
    · rw [hIX0, ← hIA_zero]; norm_num
    · have hq := hquad_int (-(IB + 1) / (2 * IX))
      rw [← hIA_zero, mul_zero, zero_add] at hq
      have hsimp : 2 * (-(IB + 1) / (2 * IX)) * IX + IB = -1 := by field_simp [hIX0]; ring
      linarith
  · have hIA_ne : IA ≠ 0 := hIA_pos.ne'
    have hmul : 0 ≤ 4 * IA * (4 * (-IX / (4 * IA)) ^ 2 * IA + 2 * (-IX / (4 * IA)) * IX + IB) :=
      mul_nonneg (by positivity) (hquad_int (-IX / (4 * IA)))
    have hid : 4 * IA * (4 * (-IX / (4 * IA)) ^ 2 * IA + 2 * (-IX / (4 * IA)) * IX + IB) =
        4 * IA * IB - IX ^ 2 := by field_simp [hIA_ne]; ring
    linarith

private lemma measurable_spinGlassIndWeight {V : Type*} [Fintype V]
    (G_gr : SimpleGraph V) (β : ℝ) (σ : V → Bool) :
    Measurable fun J : Sym2 V → ℝ ↦ spinGlassIndWeight G_gr J β σ := by
  simp only [spinGlassIndWeight_def, spinGlassIndEnergy_def]
  refine Real.measurable_exp.comp (measurable_const.mul (measurable_const.mul ?_))
  refine Finset.measurable_sum Finset.univ fun u _ ↦
    Finset.measurable_sum Finset.univ fun v _ ↦ ?_
  by_cases h : G_gr.Adj u v ∧ σ u = σ v
  · simp only [ite_eq_left h]; exact measurable_pi_apply s(u, v)
  · simp only [ite_eq_right h]; exact measurable_const

private lemma measurable_spinGlassGibbsMeasure_real_singleton {V : Type*} [Fintype V]
    (G_gr : SimpleGraph V) (β : ℝ) (σ : V → Bool) :
    Measurable fun J : Sym2 V → ℝ ↦ (spinGlassGibbsMeasure G_gr J β).real {σ} := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  simp only [spinGlassGibbsMeasure_real_singleton, spinGlassIndPartition_def]
  exact (measurable_spinGlassIndWeight G_gr β σ).div
    (Finset.measurable_sum Finset.univ fun η _ ↦ measurable_spinGlassIndWeight G_gr β η)

private lemma measurable_spinGlassCondSphereLaw_real_singleton {V : Type*} [Fintype V]
    (G_gr : SimpleGraph V) (β : ℝ) (r : V) (h : ℕ) (s : Bool)
    (τ : spinGlassSphereFinset G_gr r h → Bool) :
    Measurable fun J : Sym2 V → ℝ ↦ (spinGlassCondSphereLaw G_gr J β r h s).real {τ} := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have heq : (fun J : Sym2 V → ℝ ↦ (spinGlassCondSphereLaw G_gr J β r h s).real {τ}) =
      fun J ↦ 2 * ∑ σ ∈ Finset.univ.filter
        (fun σ : V → Bool ↦ σ r = s ∧ ∀ v : spinGlassSphereFinset G_gr r h, σ v.1 = τ v),
        (spinGlassGibbsMeasure G_gr J β).real {σ} := by
    ext J
    rw [spinGlassCondSphereLaw_real_singleton,
      measureReal_eq_sum_filter (spinGlassGibbsMeasure G_gr J β)]
    rfl
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum _ fun σ _ ↦
    measurable_spinGlassGibbsMeasure_real_singleton G_gr β σ)

private lemma integrable_spinGlassSphereTV {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ] :
    Integrable (fun J : Sym2 V → ℝ ↦ spinGlassSphereTV G_gr J β r h)
      (treeSpinGlassMeasure V φ) := by
  let _ : Fintype (spinGlassSphereFinset G_gr r h → Bool) := Fintype.ofFinite _
  have hm : Measurable fun J : Sym2 V → ℝ ↦ spinGlassSphereTV G_gr J β r h := by
    simp_rw [spinGlassSphereTV_eq_half_sum]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun τ _ ↦ ?_)
    exact continuous_abs.measurable.comp
      ((measurable_spinGlassCondSphereLaw_real_singleton G_gr β r h true τ).sub
        (measurable_spinGlassCondSphereLaw_real_singleton G_gr β r h false τ))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun J ↦ ?_)
  rw [Real.norm_of_nonneg (spinGlassSphereTV_nonneg G_gr J β r h)]
  exact spinGlassSphereTV_le_one G_gr J β r h

private lemma integrable_condRootDiff_sq {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (stat : (Sym2 V → ℝ) → (spinGlassSphereFinset G_gr r h → Bool) → ℝ)
    (hmeas : ∀ τ, Measurable fun J ↦ stat J τ) :
    Integrable (fun J : Sym2 V → ℝ ↦
      ∫ σ : V → Bool,
        (condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) true -
          condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) false) ^ 2
        ∂spinGlassGibbsMeasure G_gr J β) (treeSpinGlassMeasure V φ) := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hcond_meas : ∀ (σ : V → Bool) (s : Bool),
      Measurable fun J : Sym2 V → ℝ ↦
        condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) s := fun σ s ↦ by
    have heq : (fun J : Sym2 V → ℝ ↦
        condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) s) =
        fun J ↦
          (∑ η : V → Bool,
            if stat J (fun v ↦ η v.1) = stat J (fun v ↦ σ v.1) ∧ η r = s then
              (spinGlassGibbsMeasure G_gr J β).real {η} else 0) /
          (∑ η : V → Bool,
            if stat J (fun v ↦ η v.1) = stat J (fun v ↦ σ v.1) then
              (spinGlassGibbsMeasure G_gr J β).real {η} else 0) := by
      ext J
      let μ := spinGlassGibbsMeasure G_gr J β
      let A : Set (V → Bool) := {η | stat J (fun v ↦ η v.1) = stat J (fun v ↦ σ v.1)}
      rw [condRootGivenStat_def, measureReal_def, cond_apply (Set.toFinite A).measurableSet,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
        inv_mul_eq_div, measureReal_eq_sum_filter μ A,
        measureReal_eq_sum_filter μ (A ∩ {η | η r = s}), Finset.sum_filter, Finset.sum_filter]
      rfl
    rw [heq]
    refine Measurable.div (Finset.measurable_sum Finset.univ fun η _ ↦ ?_)
      (Finset.measurable_sum Finset.univ fun η _ ↦
        Measurable.ite (measurableSet_eq_fun (hmeas _) (hmeas _))
          (measurable_spinGlassGibbsMeasure_real_singleton G_gr β η) measurable_const)
    by_cases hs : η r = s
    · simp only [hs, and_true]
      exact Measurable.ite (measurableSet_eq_fun (hmeas _) (hmeas _))
        (measurable_spinGlassGibbsMeasure_real_singleton G_gr β η) measurable_const
    · simp only [hs, and_false, ↓reduceIte]; exact measurable_const
  have hm : Measurable fun J : Sym2 V → ℝ ↦
      ∫ σ : V → Bool,
        (condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) true -
          condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) false) ^ 2
        ∂spinGlassGibbsMeasure G_gr J β := by
    simp_rw [integral_fintype_real]
    exact Finset.measurable_sum Finset.univ fun σ _ ↦
      (measurable_spinGlassGibbsMeasure_real_singleton G_gr β σ).mul
        (((hcond_meas σ true).sub (hcond_meas σ false)).pow_const 2)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun J ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (expected_condRootDiff_sq_le_sphereTV G_gr J β r h (stat J)).trans
    (spinGlassSphereTV_le_one G_gr J β r h)

private lemma integrable_sum_prob_mul {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (P : Measure Ω) {w g : Ω → α → ℝ}
    (hw_meas : ∀ x, Measurable fun ω ↦ w ω x) (hg_meas : ∀ x, Measurable fun ω ↦ g ω x)
    (hw0 : ∀ ω x, 0 ≤ w ω x) (hw1 : ∀ ω x, w ω x ≤ 1)
    (hg_int : ∀ x, Integrable (fun ω ↦ g ω x) P) :
    Integrable (fun ω ↦ ∑ x : α, w ω x * g ω x) P :=
  integrable_finsetSum Finset.univ fun x _ ↦
    Integrable.mono' (hg_int x).norm ((hw_meas x).mul (hg_meas x)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hw0 ω x)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hw1 ω x))

private lemma integrable_condSphereDiff {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (stat : (Sym2 V → ℝ) → (spinGlassSphereFinset G_gr r h → Bool) → ℝ)
    (hmeas : ∀ τ, Measurable fun J ↦ stat J τ)
    (hint : ∀ τ, Integrable (fun J ↦ (stat J τ) ^ 2) (treeSpinGlassMeasure V φ)) :
    Integrable (fun J : Sym2 V → ℝ ↦
      (∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
        (∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h false))
      (treeSpinGlassMeasure V φ) := by
  let _ : Fintype (spinGlassSphereFinset G_gr r h → Bool) := Fintype.ofFinite _
  have hint_L1 : ∀ τ, Integrable (fun J ↦ stat J τ) (treeSpinGlassMeasure V φ) := fun τ ↦
    Integrable.mono' ((hint τ).add (integrable_const (1 : ℝ))) (hmeas τ).aestronglyMeasurable
      (ae_of_all _ fun J ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|stat J τ| - 1), sq_abs (stat J τ), abs_nonneg (stat J τ)])
  have hint_side : ∀ s : Bool, Integrable (fun J : Sym2 V → ℝ ↦
      ∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h s) (treeSpinGlassMeasure V φ) :=
    fun s ↦ by
      simp_rw [integral_fintype_real]
      exact integrable_sum_prob_mul _
        (measurable_spinGlassCondSphereLaw_real_singleton G_gr β r h s) hmeas
        (fun _ _ ↦ measureReal_nonneg)
        (fun _ _ ↦ (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ])) hint_L1
  exact (hint_side true).sub (hint_side false)

private lemma integrable_stat_sq_gibbs {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ)
    (stat : (Sym2 V → ℝ) → (spinGlassSphereFinset G_gr r h → Bool) → ℝ)
    (hmeas : ∀ τ, Measurable fun J ↦ stat J τ)
    (hint : ∀ τ, Integrable (fun J ↦ (stat J τ) ^ 2) (treeSpinGlassMeasure V φ)) :
    Integrable (fun J : Sym2 V → ℝ ↦
      ∫ σ : V → Bool, (stat J (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β)
      (treeSpinGlassMeasure V φ) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  simp_rw [integral_fintype_real]
  exact integrable_sum_prob_mul _
    (measurable_spinGlassGibbsMeasure_real_singleton G_gr β)
    (fun σ ↦ (hmeas (fun v ↦ σ v.1)).pow_const 2)
    (fun _ _ ↦ measureReal_nonneg)
    (fun _ _ ↦ (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]))
    (fun σ ↦ hint (fun v ↦ σ v.1))

/-- **Lemma `lem:YuvalSecSpin` (cleared-denominator form)**:
`(E_J[⟨stat⟩_+ - ⟨stat⟩_-]) ^ 2 ≤ 4 * E_J[⟨stat^2⟩_μ] * E_J[⟨D^2⟩_μ]`. -/
theorem sq_expected_diff_le_four_mul_secondMoment {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (stat : (Sym2 V → ℝ) → (spinGlassSphereFinset G_gr r h → Bool) → ℝ)
    (hmeas : ∀ τ, Measurable fun J ↦ stat J τ)
    (hint : ∀ τ, Integrable (fun J ↦ (stat J τ) ^ 2) (treeSpinGlassMeasure V φ)) :
    ((∫ J, ((∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
        (∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h false))
        ∂treeSpinGlassMeasure V φ) ^ 2) ≤
      4 * (∫ J, (∫ σ : V → Bool, (stat J (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β)
          ∂treeSpinGlassMeasure V φ) *
        (∫ J, (∫ σ : V → Bool,
            (condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) true -
              condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) false) ^ 2
            ∂spinGlassGibbsMeasure G_gr J β) ∂treeSpinGlassMeasure V φ) :=
  sq_integral_le_four_mul_of_sq_le (treeSpinGlassMeasure V φ)
    (integrable_condSphereDiff G_gr β r h φ stat hmeas hint)
    (integrable_stat_sq_gibbs G_gr β r h φ stat hmeas hint)
    (integrable_condRootDiff_sq G_gr β r h φ stat hmeas)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun J ↦ sq_condSphereIntegral_sub_le_four_mul G_gr J β r h (stat J))

/-- **Lemma `lem:YuvalSecSpin` (`\eqref{eq:CSbound}`, ratio form)**:
`(E_J[⟨stat⟩_+ - ⟨stat⟩_-]) ^ 2 / (4 * E_J[⟨stat^2⟩_μ]) ≤ E_J[⟨D^2⟩_μ]`. -/
theorem sq_expected_diff_le_secondMoment {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (stat : (Sym2 V → ℝ) → (spinGlassSphereFinset G_gr r h → Bool) → ℝ)
    (hmeas : ∀ τ, Measurable fun J ↦ stat J τ)
    (hint : ∀ τ, Integrable (fun J ↦ (stat J τ) ^ 2) (treeSpinGlassMeasure V φ)) :
    (((∫ J, ((∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
        (∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h false))
        ∂treeSpinGlassMeasure V φ) ^ 2) /
      (4 * ∫ J, (∫ σ : V → Bool, (stat J (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β)
        ∂treeSpinGlassMeasure V φ)) ≤
      ∫ J, (∫ σ : V → Bool,
          (condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) true -
            condRootGivenStat G_gr J β r h (stat J) (stat J (fun v ↦ σ v.1)) false) ^ 2
          ∂spinGlassGibbsMeasure G_gr J β) ∂treeSpinGlassMeasure V φ := by
  have hden_nn : 0 ≤ 4 * ∫ J, (∫ σ : V → Bool, (stat J (fun v ↦ σ v.1)) ^ 2
      ∂spinGlassGibbsMeasure G_gr J β) ∂treeSpinGlassMeasure V φ :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hden_nn with hzero | hpos
  · rw [← hzero, div_zero]
    exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · rw [div_le_iff₀ hpos, mul_comm]
    exact sq_expected_diff_le_four_mul_secondMoment G_gr β r h φ stat hmeas hint

/-- Specialization of `sq_expected_diff_le_secondMoment` to coupling-independent `stat`. -/
theorem sq_expected_diff_le_secondMoment_determ {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) :
    (((∫ J, ((∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
        (∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h false)) ∂treeSpinGlassMeasure V φ) ^ 2) /
      (4 * ∫ J, (∫ σ : V → Bool, (stat (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β)
        ∂treeSpinGlassMeasure V φ)) ≤
      ∫ J, (∫ σ : V → Bool, (condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) true -
          condRootGivenStat G_gr J β r h stat (stat (fun v ↦ σ v.1)) false) ^ 2
        ∂spinGlassGibbsMeasure G_gr J β) ∂treeSpinGlassMeasure V φ :=
  sq_expected_diff_le_secondMoment G_gr β r h φ (fun _ ↦ stat)
    (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _)

/-- **Theorem `thm:TVtoSecond` (`\eqref{eq:TVtoSecond}`)**:
Second-moment lower bound on the expected conditional `h`-sphere total variation distance. -/
theorem secondMoment_sphereTV_lowerBound {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (stat : (Sym2 V → ℝ) → (spinGlassSphereFinset G_gr r h → Bool) → ℝ)
    (hmeas : ∀ τ, Measurable fun J ↦ stat J τ)
    (hint : ∀ τ, Integrable (fun J ↦ (stat J τ) ^ 2) (treeSpinGlassMeasure V φ)) :
    (((∫ J, ((∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
        (∫ τ, stat J τ ∂spinGlassCondSphereLaw G_gr J β r h false))
        ∂treeSpinGlassMeasure V φ) ^ 2) /
      (4 * ∫ J, (∫ σ : V → Bool, (stat J (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β)
        ∂treeSpinGlassMeasure V φ)) ≤
      ∫ J, spinGlassSphereTV G_gr J β r h ∂treeSpinGlassMeasure V φ :=
  (sq_expected_diff_le_secondMoment G_gr β r h φ stat hmeas hint).trans
    (integral_mono (integrable_condRootDiff_sq G_gr β r h φ stat hmeas)
      (integrable_spinGlassSphereTV G_gr β r h φ)
      fun J ↦ expected_condRootDiff_sq_le_sphereTV G_gr J β r h (stat J))

/-- Specialization of `secondMoment_sphereTV_lowerBound` to coupling-independent `stat`. -/
theorem secondMoment_sphereTV_lowerBound_determ {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (stat : (spinGlassSphereFinset G_gr r h → Bool) → ℝ) :
    (((∫ J, ((∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h true) -
        (∫ τ, stat τ ∂spinGlassCondSphereLaw G_gr J β r h false)) ∂treeSpinGlassMeasure V φ) ^ 2) /
      (4 * ∫ J, (∫ σ : V → Bool, (stat (fun v ↦ σ v.1)) ^ 2 ∂spinGlassGibbsMeasure G_gr J β)
        ∂treeSpinGlassMeasure V φ)) ≤
      ∫ J, spinGlassSphereTV G_gr J β r h ∂treeSpinGlassMeasure V φ :=
  secondMoment_sphereTV_lowerBound G_gr β r h φ (fun _ ↦ stat)
    (fun _ ↦ measurable_const) (fun _ ↦ integrable_const _)

end SecondMomentBound

/-! ### 2. Tree spin correlations and flipped majority vote moments (`prop:RatioOfFh`) -/

section FlippedMajorityVote

private lemma integral_isingSpin_eq_sub {V : Type*} [Finite V] (ν : Measure (V → Bool))
    [IsFiniteMeasure ν] (w : V) :
    (∫ σ : V → Bool, isingSpin (σ w) ∂ν) =
      ν.real {σ : V → Bool | σ w = true} - ν.real {σ : V → Bool | σ w = false} := by
  classical
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  rw [integral_fintype_real, measureReal_eq_sum_filter ν {σ : V → Bool | σ w = true},
    measureReal_eq_sum_filter ν {σ : V → Bool | σ w = false},
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : V → Bool ↦ σ w = true),
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun σ hσ ↦ by
      rw [(Finset.mem_filter.mp hσ).2, isingSpin_true, mul_one]
  · refine Finset.sum_congr (by ext σ; cases σ w <;> simp) fun σ hσ ↦ ?_
    have hwf : σ w = false := (Finset.mem_filter.mp hσ).2
    rw [hwf, isingSpin_false, mul_neg_one]

private lemma treePathEdges_first_step_recon {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (hT : T.IsTree) {u w : V} (huw : u ≠ w) :
    ∃ v : V, T.Adj u v ∧
      (T.deleteEdges {s(u, v)}).connectedComponentMk w =
        (T.deleteEdges {s(u, v)}).connectedComponentMk v ∧
      treePathEdges T u w = insert s(u, v) (treePathEdges T v w) ∧
      s(u, v) ∉ treePathEdges T v w ∧
      (treePathEdges T v w).card < (treePathEdges T u w).card := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path u w
  cases p with
  | nil => exact (huw rfl).elim
  | @cons _ v _ hadj q =>
    have hq : q.IsPath := hp.of_cons
    have hnd : s(u, v) ∉ q.edges := (List.nodup_cons.mp hp.edges_nodup).1
    have hedges : treePathEdges T u w = insert s(u, v) (treePathEdges T v w) := by
      rw [treePathEdges_eq_edges_toFinset T hT hp, treePathEdges_eq_edges_toFinset T hT hq,
        SimpleGraph.Walk.edges_cons, List.toFinset_cons]
    have hnot_mem : s(u, v) ∉ treePathEdges T v w := by
      rwa [treePathEdges_eq_edges_toFinset T hT hq, List.mem_toFinset]
    have hcard : (treePathEdges T v w).card < (treePathEdges T u w).card := by
      rw [hedges, Finset.card_insert_of_notMem hnot_mem]; exact Nat.lt_succ_self _
    have hsub : ∀ e ∈ q.edges, e ∈ (T.deleteEdges {s(u, v)}).edgeSet := fun e he ↦ by
      rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨q.edges_subset_edgeSet he, fun heq ↦ hnd (heq ▸ he)⟩
    exact ⟨v, hadj,
      (SimpleGraph.ConnectedComponent.eq.mpr ⟨q.transfer _ hsub⟩).symm, hedges, hnot_mem, hcard⟩

private lemma cond_single_real_eval {V : Type*} [Fintype V] (G_gr : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (u : V) (s : Bool) (P : (V → Bool) → Prop) :
    let _ := Classical.decEq V
    ((spinGlassGibbsMeasure G_gr J β)[|{σ : V → Bool | σ u = s}]).real {σ : V → Bool | P σ} =
      2 * (∑ σ : V → Bool,
          @ite ℝ (σ u = s ∧ P σ) (Classical.propDecidable _) (spinGlassIndWeight G_gr J β σ) 0) /
        spinGlassIndPartition G_gr J β := by
  classical
  intro _
  let μ := spinGlassGibbsMeasure G_gr J β
  have hu : MeasurableSet {σ : V → Bool | σ u = s} :=
    @measurable_pi_apply V (fun _ ↦ Bool) _ u {s} (measurableSet_singleton s)
  rw [measureReal_def, cond_apply hu, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, spinGlassGibbsMeasure_real_eval_eq_half,
    measureReal_eq_sum_filter μ ({σ : V → Bool | σ u = s} ∩ {σ : V → Bool | P σ}),
    Finset.sum_filter]
  have hsum_div : (∑ σ : V → Bool,
      if σ ∈ {σ : V → Bool | σ u = s} ∩ {σ : V → Bool | P σ} then μ.real {σ} else 0) =
      (∑ σ : V → Bool, if σ u = s ∧ P σ then spinGlassIndWeight G_gr J β σ else 0) /
        spinGlassIndPartition G_gr J β := by
    rw [Finset.sum_div]
    refine Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun σ _ ↦ ?_
    by_cases h : σ u = s ∧ P σ
    · have hm : σ ∈ {σ : V → Bool | σ u = s} ∩ {σ : V → Bool | P σ} := h
      rw [ite_eq_left hm, ite_eq_left h, spinGlassGibbsMeasure_real_singleton]
    · have hm : σ ∉ {σ : V → Bool | σ u = s} ∩ {σ : V → Bool | P σ} := h
      rw [ite_eq_right hm, ite_eq_right h, zero_div]
  rw [hsum_div]
  have hcongr : (∑ σ : V → Bool, if σ u = s ∧ P σ then spinGlassIndWeight G_gr J β σ else 0) =
      @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool)
        (@Pi.instFintype V (fun _ ↦ Bool) (Classical.decEq V) _ _)) fun σ ↦
        @ite ℝ (σ u = s ∧ P σ) (Classical.propDecidable _) (spinGlassIndWeight G_gr J β σ) 0 :=
    Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ])
      fun _ _ ↦ by split_ifs <;> rfl
  rw [hcongr]; ring

private lemma sum_univ_fintype_congr {α : Type*} {inst1 inst2 : Fintype α} {f g : α → ℝ}
    (h : ∀ x, f x = g x) :
    @Finset.sum α ℝ _ (@Finset.univ α inst1) f = @Finset.sum α ℝ _ (@Finset.univ α inst2) g :=
  Finset.sum_congr (Finset.ext fun _ ↦ by simp only [Finset.mem_univ]) fun x _ ↦ h x

private lemma cond_adj_markov_step {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) {u v w : V} (hadj : T.Adj u v)
    (hw : (T.deleteEdges {s(u, v)}).connectedComponentMk w =
      (T.deleteEdges {s(u, v)}).connectedComponentMk v) (s bw : Bool) :
    ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ u = s}]).real {σ : V → Bool | σ w = bw} =
      ∑ ξ : Bool, spinGlassMatrix β (J s(u, v)) s ξ *
        ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ v = ξ}]).real
          {σ : V → Bool | σ w = bw} := by
  classical
  let cu := (T.deleteEdges {s(u, v)}).connectedComponentMk u
  let cv := (T.deleteEdges {s(u, v)}).connectedComponentMk v
  have hT_cu : cu.toSimpleGraph.IsTree :=
    (hT.isAcyclic.anti (SimpleGraph.deleteEdges_le {s(u, v)})).isTree_connectedComponent cu
  let Ju : Sym2 cu → ℝ := J ∘ Sym2.map Subtype.val
  let Jv : Sym2 cv → ℝ := J ∘ Sym2.map Subtype.val
  let Z_cu : ℝ := ∏ e ∈ cu.toSimpleGraph.edgeFinset, (Real.exp (β * Ju e) + 1)
  let ru : cu := ⟨u, ConnectedComponent.connectedComponentMk_mem⟩
  let rv : cv := ⟨v, ConnectedComponent.connectedComponentMk_mem⟩
  have hZcu_root : ∀ b : Bool,
      (∑ σ₁ : cu → Bool, if σ₁ ru = b then
        spinGlassIndWeight cu.toSimpleGraph Ju β σ₁ else 0) = Z_cu := fun b ↦
    (sum_univ_fintype_congr fun _ ↦ rfl).trans
      (sum_spinGlassIndWeight_root cu.toSimpleGraph hT_cu Ju β ru b)
  let Bw : Bool → ℝ := fun ξ ↦ ∑ σ₂ : cv → Bool,
    if (σ₂ ⟨w, hw⟩ = bw) ∧ σ₂ rv = ξ then spinGlassIndWeight cv.toSimpleGraph Jv β σ₂ else 0
  let sumV : ((V → Bool) → ℝ) → ℝ := @Finset.sum (V → Bool) ℝ _ (@Finset.univ (V → Bool)
    (@Pi.instFintype V (fun _ ↦ Bool) (Classical.decEq V) _ _))
  have hcut : ∀ (Pu : (cu → Bool) → Prop) (ξ : Bool),
      sumV (fun σ ↦ @ite ℝ (Pu (fun x ↦ σ x.1) ∧ (σ w = bw) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      (∑ σ₁ : cu → Bool, if Pu σ₁ then
        spinGlassIndWeight cu.toSimpleGraph Ju β σ₁ *
          Real.exp (β * (if σ₁ ru = ξ then J s(u, v) else 0)) else 0) * Bw ξ := fun Pu ξ ↦ by
    refine (sum_univ_fintype_congr fun _ ↦ rfl).trans
      ((sum_spinGlassIndWeight_edgeCut T hT J β hadj Pu (fun σ₂ ↦ σ₂ ⟨w, hw⟩ = bw) ξ).trans ?_)
    exact congrArg₂ (· * ·) (sum_univ_fintype_congr fun _ ↦ by split_ifs <;> rfl)
      (sum_univ_fintype_congr fun _ ↦ by split_ifs <;> rfl)
  have hcut_u : ∀ ξ : Bool,
      sumV (fun σ ↦ @ite ℝ ((σ u = s) ∧ (σ w = bw) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      (Z_cu * Real.exp (β * (if s = ξ then J s(u, v) else 0))) * Bw ξ := fun ξ ↦ by
    rw [hcut (fun σ₁ ↦ σ₁ ru = s) ξ]; congr 1; rw [← hZcu_root s, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ₁ _ ↦ by by_cases hs : σ₁ ru = s <;> simp [hs]
  have hcut_v : ∀ ξ : Bool,
      sumV (fun σ ↦ @ite ℝ (σ v = ξ ∧ σ w = bw)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      (Z_cu * (Real.exp (β * J s(u, v)) + 1)) * Bw ξ := fun ξ ↦ by
    have hrew : sumV (fun σ ↦ @ite ℝ (σ v = ξ ∧ σ w = bw)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      sumV (fun σ ↦ @ite ℝ (True ∧ (σ w = bw) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) :=
      Finset.sum_congr rfl fun σ _ ↦ by
        by_cases h1 : σ v = ξ <;> by_cases h2 : σ w = bw <;> simp [h1, h2]
    rw [hrew, hcut (fun _ ↦ True) ξ]; congr 1
    trans ((∑ σ₁ : cu → Bool, if σ₁ ru = true then
        spinGlassIndWeight cu.toSimpleGraph Ju β σ₁ else 0) *
        Real.exp (β * (if true = ξ then J s(u, v) else 0)) +
      (∑ σ₁ : cu → Bool, if σ₁ ru = false then
        spinGlassIndWeight cu.toSimpleGraph Ju β σ₁ else 0) *
        Real.exp (β * (if false = ξ then J s(u, v) else 0)))
    · rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ₁ _ ↦ by cases σ₁ ru <;> simp
    · rw [hZcu_root true, hZcu_root false]; cases ξ <;> simp <;> ring
  rw [cond_single_real_eval T J β u s (fun σ ↦ σ w = bw)]
  have hsplit : sumV (fun σ ↦ @ite ℝ (σ u = s ∧ σ w = bw)
      (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) =
      ∑ ξ : Bool, sumV (fun σ ↦ @ite ℝ ((σ u = s) ∧ (σ w = bw) ∧ σ v = ξ)
        (Classical.propDecidable _) (spinGlassIndWeight T J β σ) 0) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    cases σ v <;> by_cases h1 : σ u = s <;> by_cases h2 : σ w = bw <;> simp [h1, h2]
  dsimp only [sumV] at hsplit hcut_u hcut_v
  rw [hsplit, Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [cond_single_real_eval T J β v ξ (fun σ ↦ σ w = bw), hcut_v ξ, hcut_u ξ,
    spinGlassMatrix_apply]
  have hden : Real.exp (β * J s(u, v)) + 1 ≠ 0 := by positivity
  have hpart : spinGlassIndPartition T J β ≠ 0 := (spinGlassIndPartition_pos T J β).ne'
  split_ifs with hs
  · field_simp [hden, hpart]
  · rw [mul_zero, Real.exp_zero]; field_simp [hden, hpart]

/-- **Lemma `lem:ExpSigma` (`\eqref{eq:ExpSigmaEq}`)**:
On any finite tree `T`, the conditional expectation of `isingSpin (σ w)` given `σ u = s` equals
`isingSpin s * ∏_{e ∈ path(u, w)} signedEdgeInfluence β (J e)`. -/
theorem condSpinExp_eq_prod_signedEdgeInfluence {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (u w : V) (s : Bool) :
    (∫ σ : V → Bool, isingSpin (σ w)
      ∂((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ u = s}])) =
      isingSpin s * ∏ e ∈ treePathEdges T u w, signedEdgeInfluence β (J e) := by
  classical
  suffices hmain : ∀ (k : ℕ) (u : V) (s : Bool),
      (treePathEdges T u w).card = k →
      (∫ σ : V → Bool, isingSpin (σ w)
        ∂((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ u = s}])) =
        isingSpin s * ∏ e ∈ treePathEdges T u w, signedEdgeInfluence β (J e) from
    hmain (treePathEdges T u w).card u s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u s hcard
    have _ : IsProbabilityMeasure ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ u = s}]) :=
      cond_isProbabilityMeasure (by simp)
    rw [integral_isingSpin_eq_sub]
    by_cases huw : u = w
    · subst huw
      rw [treePathEdges_self T hT u, Finset.prod_empty, mul_one]
      have hself : ∀ b : Bool,
          ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ u = s}]).real
            {σ : V → Bool | σ u = b} = if b = s then 1 else 0 := fun b ↦ by
        have hmu : MeasurableSet {σ : V → Bool | σ u = s} :=
          @measurable_pi_apply V (fun _ ↦ Bool) _ u {s} (measurableSet_singleton s)
        rw [measureReal_def, cond_apply hmu]
        by_cases hbs : b = s
        · subst hbs; rw [Set.inter_self, spinGlassGibbsMeasure_eval_eq_half]; norm_num
        · have hempty : ({σ : V → Bool | σ u = s} ∩ {σ : V → Bool | σ u = b}) = ∅ := by
            ext σ
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
              iff_false, not_and]
            rintro rfl hbu; exact hbs hbu.symm
          simp [hempty, hbs]
      rw [hself true, hself false]
      cases s <;> simp
    · obtain ⟨v, hadj, hcomp, hedges, hnot_mem, hlt⟩ := treePathEdges_first_step_recon T hT huw
      rw [cond_adj_markov_step T hT J β hadj hcomp s true,
        cond_adj_markov_step T hT J β hadj hcomp s false, ← Finset.sum_sub_distrib]
      have hstep : ∀ ξ : Bool,
          spinGlassMatrix β (J s(u, v)) s ξ *
            ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ v = ξ}]).real
              {σ : V → Bool | σ w = true} -
          spinGlassMatrix β (J s(u, v)) s ξ *
            ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ v = ξ}]).real
              {σ : V → Bool | σ w = false} =
          spinGlassMatrix β (J s(u, v)) s ξ *
            (isingSpin ξ * ∏ e ∈ treePathEdges T v w, signedEdgeInfluence β (J e)) := fun ξ ↦ by
        have _ : IsProbabilityMeasure ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ v = ξ}]) :=
          cond_isProbabilityMeasure (by simp)
        rw [← mul_sub, ← integral_isingSpin_eq_sub,
          ih (treePathEdges T v w).card (hcard ▸ hlt) v ξ rfl]
      simp_rw [hstep, ← mul_assoc, ← Finset.sum_mul]
      have hmat_sum : (∑ ξ : Bool, spinGlassMatrix β (J s(u, v)) s ξ * isingSpin ξ) =
          isingSpin s * signedEdgeInfluence β (J s(u, v)) := by
        have hden1 : Real.exp (β * J s(u, v)) + 1 ≠ 0 := by positivity
        have hden2 : 1 + Real.exp (β * J s(u, v)) ≠ 0 := by positivity
        cases s <;> simp [spinGlassMatrix_apply, signedEdgeInfluence_def] <;>
          field_simp [hden1, hden2] <;> ring
      rw [hmat_sum, hedges, Finset.prod_insert hnot_mem, mul_assoc]

/-- **Lemma `lem:ExpSigmaSigma`**:
On any finite tree `T`, the two-point spin correlation `⟨σ(u) σ(v)⟩_μ` equals
`∏_{e ∈ path(u, v)} signedEdgeInfluence β (J e)`. -/
theorem twoPointSpinCorr_eq_prod_signedEdgeInfluence {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (u v : V) :
    (∫ σ : V → Bool, isingSpin (σ u) * isingSpin (σ v) ∂spinGlassGibbsMeasure T J β) =
      ∏ e ∈ treePathEdges T u v, signedEdgeInfluence β (J e) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  let μ := spinGlassGibbsMeasure T J β
  have hcond_sing : ∀ (b : Bool) (σ : V → Bool),
      (μ[|{η : V → Bool | η u = b}]).real {σ} = if σ u = b then 2 * μ.real {σ} else 0 :=
    fun b σ ↦ by
      have hm : MeasurableSet {η : V → Bool | η u = b} :=
        @measurable_pi_apply V (fun _ ↦ Bool) _ u {b} (measurableSet_singleton b)
      rw [measureReal_def, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← measureReal_def, spinGlassGibbsMeasure_real_eval_eq_half]
      by_cases hb : σ u = b
      · rw [show ({η : V → Bool | η u = b} ∩ {σ}) = {σ} by ext η; simp [hb], ite_eq_left hb]; ring
      · have hinter : ({η : V → Bool | η u = b} ∩ {σ}) = ∅ := by
          ext η; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and]; rintro h1 rfl; exact hb h1
        rw [hinter, ite_eq_right hb]; simp
  have hlaw_tot : (∫ σ : V → Bool, isingSpin (σ u) * isingSpin (σ v) ∂μ) =
      (1 / 2 : ℝ) * (∫ σ : V → Bool, isingSpin (σ v) ∂(μ[|{η : V → Bool | η u = true}])) -
        (1 / 2 : ℝ) * (∫ σ : V → Bool, isingSpin (σ v) ∂(μ[|{η : V → Bool | η u = false}])) := by
    have _ : IsProbabilityMeasure (μ[|{η : V → Bool | η u = true}]) :=
      cond_isProbabilityMeasure (by simp [μ])
    have _ : IsProbabilityMeasure (μ[|{η : V → Bool | η u = false}]) :=
      cond_isProbabilityMeasure (by simp [μ])
    rw [integral_fintype_real, integral_fintype_real, integral_fintype_real,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hcond_sing true σ, hcond_sing false σ]
    cases σ u <;> simp <;> ring
  rw [hlaw_tot, condSpinExp_eq_prod_signedEdgeInfluence T hT J β u v true,
    condSpinExp_eq_prod_signedEdgeInfluence T hT J β u v false,
    isingSpin_true, isingSpin_false]
  ring

/-- **Definition `def:DefOfFlipMaj` (`\eqref{eq:DefOfFlipMaj}`)**:
Flipped majority vote `F_h(τ) = ∑_{u ∈ Λ} τ(u) ∏_{e ∈ path(r, u)} Γ̂_e` on height-`h` sphere
configurations. -/
noncomputable def flippedMajorityVote {V : Type*} [Fintype V] (T : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (τ : spinGlassSphereFinset T r h → Bool) : ℝ :=
  ∑ u : spinGlassSphereFinset T r h,
    isingSpin (τ u) * ∏ e ∈ treePathEdges T r u.1, signedEdgeInfluence β (J e)

/-- Definitional unfolding of `flippedMajorityVote`. -/
theorem flippedMajorityVote_def {V : Type*} [Fintype V] (T : SimpleGraph V)
    (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ)
    (τ : spinGlassSphereFinset T r h → Bool) :
    flippedMajorityVote T J β r h τ =
      ∑ u : spinGlassSphereFinset T r h,
        isingSpin (τ u) * ∏ e ∈ treePathEdges T r u.1, signedEdgeInfluence β (J e) := rfl

private lemma signedEdgeInfluence_sq_eq (β x : ℝ) :
    signedEdgeInfluence β x ^ 2 = edgeInfluence β x ^ 2 := by
  rw [← sq_abs, abs_signedEdgeInfluence]

/-- **Quenched first moments of `flippedMajorityVote` (`\eqref{eq:FirstMomOfFh+}`,
`\eqref{eq:FirstMomOfFh-}`)**:
`⟨F_h⟩_{μ_Λ^s} = isingSpin s * ∑_{v ∈ Λ} ∏_{e ∈ path(r, v)} Γ_e ^ 2`. -/
theorem quenched_flippedMajorityVote_firstMoment {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) (s : Bool) :
    (∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h s) =
      isingSpin s * ∑ v ∈ spinGlassSphereFinset T r h,
        ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2 := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have _ : IsProbabilityMeasure ((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ r = s}]) :=
    cond_isProbabilityMeasure (by simp)
  rw [spinGlassCondSphereLaw_def,
    integral_map (measurable_restrictToSphere T r h).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [flippedMajorityVote_def]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ u : spinGlassSphereFinset T r h,
      (∫ σ : V → Bool,
        isingSpin (σ u.1) * (∏ e ∈ treePathEdges T r u.1, signedEdgeInfluence β (J e))
        ∂((spinGlassGibbsMeasure T J β)[|{σ : V → Bool | σ r = s}])) =
      isingSpin s * ∏ e ∈ treePathEdges T r u.1, edgeInfluence β (J e) ^ 2 := fun u ↦ by
    rw [integral_mul_const, condSpinExp_eq_prod_signedEdgeInfluence T hT J β r u.1 s, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun e _ ↦ by rw [← sq, signedEdgeInfluence_sq_eq]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  exact Finset.sum_coe_sort (spinGlassSphereFinset T r h)
    (fun v ↦ ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2)

/-- **Quenched second moment of `flippedMajorityVote` (`\eqref{eq:FinalFormOfSecondMom}`)**:
`⟨F_h ^ 2⟩_μ = ∑_{u, v ∈ Λ} (∏_{e ∈ path(u, v)} Γ_e ^ 2) * (∏_{e' ∈ path(r, u ∧ v)} Γ_{e'} ^ 2)`. -/
theorem quenched_flippedMajorityVote_secondMoment {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (J : Sym2 V → ℝ) (β : ℝ) (r : V) (h : ℕ) :
    (∫ σ : V → Bool, (flippedMajorityVote T J β r h (fun v ↦ σ v.1)) ^ 2
      ∂spinGlassGibbsMeasure T J β) =
      ∑ u ∈ spinGlassSphereFinset T r h, ∑ v ∈ spinGlassSphereFinset T r h,
        (∏ e ∈ treePathEdges T u v, edgeInfluence β (J e) ^ 2) *
          (∏ e' ∈ treePathEdges T r (treeLowestCommonAncestor T r u v),
            edgeInfluence β (J e') ^ 2) := by
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  have hsq : ∀ σ : V → Bool, (flippedMajorityVote T J β r h (fun v ↦ σ v.1)) ^ 2 =
      ∑ u ∈ spinGlassSphereFinset T r h, ∑ v ∈ spinGlassSphereFinset T r h,
        (isingSpin (σ u) * isingSpin (σ v)) *
          ((∏ e ∈ treePathEdges T r u, signedEdgeInfluence β (J e)) *
            (∏ e ∈ treePathEdges T r v, signedEdgeInfluence β (J e))) := fun σ ↦ by
    rw [flippedMajorityVote_def, Finset.sum_coe_sort (spinGlassSphereFinset T r h)
      (fun u ↦ isingSpin (σ u) * ∏ e ∈ treePathEdges T r u, signedEdgeInfluence β (J e)),
      sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hsq]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_mul_const, twoPointSpinCorr_eq_prod_signedEdgeInfluence T hT J β u v,
    prod_treePathEdges_mul_root_mul_root T hT r u v (fun e ↦ signedEdgeInfluence β (J e))]
  simp_rw [signedEdgeInfluence_sq_eq]

private lemma measurable_signedEdgeInfluence (β : ℝ) : Measurable (signedEdgeInfluence β) := by
  change Measurable fun x : ℝ ↦ signedEdgeInfluence β x; simp_rw [signedEdgeInfluence_def]; fun_prop

private lemma measurable_edgeInfluence (β : ℝ) : Measurable (edgeInfluence β) := by
  change Measurable fun x : ℝ ↦ edgeInfluence β x; simp_rw [edgeInfluence_def]; fun_prop

private lemma integrable_edgeInfluence_sq (β : ℝ) (φ : Measure ℝ) [IsFiniteMeasure φ] :
    Integrable (fun x : ℝ ↦ edgeInfluence β x ^ 2) φ := by
  simp_rw [edgeInfluence_sq_eq]; exact integrable_ksIntegrand β φ

private lemma integrable_prod_finset_measurePi {ι : Type*} [Fintype ι] (φ : Measure ℝ)
    [IsProbabilityMeasure φ] (S : Finset ι) {g : ℝ → ℝ} (hg : Integrable g φ) :
    Integrable (fun J : ι → ℝ ↦ ∏ i ∈ S, g (J i)) (Measure.pi fun _ : ι ↦ φ) := by
  classical
  have hprod : (fun J : ι → ℝ ↦ ∏ i ∈ S, g (J i)) =
      fun J ↦ ∏ i : ι, (if i ∈ S then g (J i) else 1) := by
    ext J
    simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hprod]
  exact MeasureTheory.Integrable.fintype_prod
    (f := fun (i : ι) (x : ℝ) ↦ if i ∈ S then g x else 1)
    fun _ ↦ by split_ifs; exacts [hg, integrable_const 1]

private lemma integral_prod_finset_measurePi {ι : Type*} [Fintype ι] (φ : Measure ℝ)
    [IsProbabilityMeasure φ] (S : Finset ι) (g : ℝ → ℝ) :
    (∫ J : ι → ℝ, (∏ i ∈ S, g (J i)) ∂Measure.pi (fun _ : ι ↦ φ)) =
      ∏ _ ∈ S, (∫ x : ℝ, g x ∂φ) := by
  classical
  let f : ι → ℝ → ℝ := fun i x ↦ if i ∈ S then g x else 1
  have hprod : (fun J : ι → ℝ ↦ ∏ i ∈ S, g (J i)) = fun J ↦ ∏ i : ι, f i (J i) := by
    ext J
    simp only [f, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod]
  have hterm : ∀ i : ι, (∫ x : ℝ, f i x ∂φ) = if i ∈ S then ∫ x : ℝ, g x ∂φ else 1 := fun i ↦ by
    dsimp only [f]; split_ifs <;> [rfl; simp]
  simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

/-- Single-edge expectation of `edgeInfluence β (J e) ^ 2` under `treeSpinGlassMeasure V φ`. -/
theorem expected_edgeInfluence_sq_eq {V : Type*} [Fintype V] (β : ℝ) (φ : Measure ℝ)
    [IsProbabilityMeasure φ] (e : Sym2 V) :
    (∫ J : Sym2 V → ℝ, edgeInfluence β (J e) ^ 2 ∂treeSpinGlassMeasure V φ) =
      ∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ := by
  rw [treeSpinGlassMeasure_def]
  exact MeasureTheory.integral_comp_eval (X := fun _ : Sym2 V ↦ ℝ) (μ := fun _ : Sym2 V ↦ φ)
    ((measurable_edgeInfluence β).pow_const 2).aestronglyMeasurable

/-- Disjointness of `treePathEdges T u v` and `treePathEdges T r (treeLowestCommonAncestor T r u v)`
in any tree `T`. -/
theorem disjoint_treePathEdges_root_lca_pair {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (r u v : V) :
    Disjoint (treePathEdges T u v) (treePathEdges T r (treeLowestCommonAncestor T r u v)) := by
  let _ := Classical.decEq V
  rw [treePathEdges_eq_union_lca T hT r u v]
  have hd1 : Disjoint (treePathEdges T r (treeLowestCommonAncestor T r u v))
      (treePathEdges T (treeLowestCommonAncestor T r u v) u) :=
    disjoint_treePathEdges_root_lca T hT r u v
  have hd2 : Disjoint (treePathEdges T r (treeLowestCommonAncestor T r u v))
      (treePathEdges T (treeLowestCommonAncestor T r u v) v) := by
    rw [treeLowestCommonAncestor_comm T hT r u v]
    exact disjoint_treePathEdges_root_lca T hT r v u
  exact (Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩).symm

/-- **Proposition `prop:RatioOfFh` (`\eqref{eq:EqOfRarioOfFhNum}`)**:
Disordered expectation of the conditional first-moment difference of `flippedMajorityVote`:
`E_J[⟨F_h⟩_{μ_Λ^+} - ⟨F_h⟩_{μ_Λ^-}] = 2 ∑_{v ∈ Λ} ∏_{e ∈ path(r, v)} E_J[Γ_e ^ 2]`. -/
theorem flippedMajorityVote_expected_diff {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ] :
    (∫ J : Sym2 V → ℝ,
      ((∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h true) -
        (∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h false))
      ∂treeSpinGlassMeasure V φ) =
      2 * ∑ v ∈ spinGlassSphereFinset T r h,
        ∏ e ∈ treePathEdges T r v,
          ∫ J : Sym2 V → ℝ, edgeInfluence β (J e) ^ 2 ∂treeSpinGlassMeasure V φ := by
  have hdiff_J : ∀ J : Sym2 V → ℝ,
      (∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h true) -
        (∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h false) =
      2 * ∑ v ∈ spinGlassSphereFinset T r h,
        ∏ e ∈ treePathEdges T r v, edgeInfluence β (J e) ^ 2 := fun J ↦ by
    rw [quenched_flippedMajorityVote_firstMoment T hT J β r h true,
      quenched_flippedMajorityVote_firstMoment T hT J β r h false,
      isingSpin_true, isingSpin_false]; ring
  simp_rw [hdiff_J]
  rw [integral_const_mul, treeSpinGlassMeasure_def,
    integral_finsetSum (spinGlassSphereFinset T r h) fun v _ ↦
      integrable_prod_finset_measurePi φ (treePathEdges T r v) (integrable_edgeInfluence_sq β φ)]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_prod_finset_measurePi φ (treePathEdges T r v) (fun x ↦ edgeInfluence β x ^ 2),
    ← treeSpinGlassMeasure_def]
  exact Finset.prod_congr rfl fun e _ ↦ (expected_edgeInfluence_sq_eq β φ e).symm

/-- **Proposition `prop:RatioOfFh` (`\eqref{eq:EqOfRarioOfFhDen}`)**:
Disordered second moment of `flippedMajorityVote`:
`E_J[⟨F_h ^ 2⟩_μ] = ∑_{u, v ∈ Λ} (∏_{e ∈ path(u, v)} E_J[Γ_e ^ 2]) *
(∏_{e' ∈ path(r, u ∧ v)} E_J[Γ_{e'} ^ 2])`. -/
theorem flippedMajorityVote_expected_sq {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ] :
    (∫ J : Sym2 V → ℝ,
      (∫ σ : V → Bool, (flippedMajorityVote T J β r h (fun v ↦ σ v.1)) ^ 2
        ∂spinGlassGibbsMeasure T J β)
      ∂treeSpinGlassMeasure V φ) =
      ∑ u ∈ spinGlassSphereFinset T r h, ∑ v ∈ spinGlassSphereFinset T r h,
        (∏ e ∈ treePathEdges T u v,
            ∫ J : Sym2 V → ℝ, edgeInfluence β (J e) ^ 2 ∂treeSpinGlassMeasure V φ) *
          (∏ e' ∈ treePathEdges T r (treeLowestCommonAncestor T r u v),
            ∫ J : Sym2 V → ℝ, edgeInfluence β (J e') ^ 2 ∂treeSpinGlassMeasure V φ) := by
  classical
  simp_rw [quenched_flippedMajorityVote_secondMoment T hT _ β r h]
  have hunion_prod : ∀ (u v : V) (J : Sym2 V → ℝ),
      (∏ e ∈ treePathEdges T u v, edgeInfluence β (J e) ^ 2) *
        (∏ e' ∈ treePathEdges T r (treeLowestCommonAncestor T r u v),
          edgeInfluence β (J e') ^ 2) =
      ∏ e ∈ treePathEdges T u v ∪ treePathEdges T r (treeLowestCommonAncestor T r u v),
        edgeInfluence β (J e) ^ 2 := fun u v _ ↦
    (Finset.prod_union (disjoint_treePathEdges_root_lca_pair T hT r u v)).symm
  simp_rw [hunion_prod, treeSpinGlassMeasure_def]
  rw [integral_finsetSum (spinGlassSphereFinset T r h) fun u _ ↦
    integrable_finsetSum (spinGlassSphereFinset T r h) fun v _ ↦
      integrable_prod_finset_measurePi φ _ (integrable_edgeInfluence_sq β φ)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finsetSum (spinGlassSphereFinset T r h) fun v _ ↦
    integrable_prod_finset_measurePi φ _ (integrable_edgeInfluence_sq β φ)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_prod_finset_measurePi φ _ (fun x ↦ edgeInfluence β x ^ 2),
    Finset.prod_union (disjoint_treePathEdges_root_lca_pair T hT r u v),
    ← treeSpinGlassMeasure_def]
  congr 1
  · exact Finset.prod_congr rfl fun e _ ↦ (expected_edgeInfluence_sq_eq β φ e).symm
  · exact Finset.prod_congr rfl fun e' _ ↦ (expected_edgeInfluence_sq_eq β φ e').symm

private lemma measurable_flippedMajorityVote {V : Type*} [Fintype V] (T : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (τ : spinGlassSphereFinset T r h → Bool) :
    Measurable fun J : Sym2 V → ℝ ↦ flippedMajorityVote T J β r h τ := by
  simp_rw [flippedMajorityVote_def]
  refine Finset.measurable_sum Finset.univ fun u _ ↦ measurable_const.mul ?_
  exact Finset.measurable_prod (treePathEdges T r u.1) fun e _ ↦
    (measurable_signedEdgeInfluence β).comp (measurable_pi_apply e)

private lemma integrable_flippedMajorityVote_sq {V : Type*} [Fintype V] (T : SimpleGraph V)
    (β : ℝ) (r : V) (h : ℕ) (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (τ : spinGlassSphereFinset T r h → Bool) :
    Integrable (fun J : Sym2 V → ℝ ↦ (flippedMajorityVote T J β r h τ) ^ 2)
      (treeSpinGlassMeasure V φ) := by
  let C : ℝ := ((spinGlassSphereFinset T r h).card : ℝ)
  refine Integrable.of_bound
    ((measurable_flippedMajorityVote T β r h τ).pow_const 2).aestronglyMeasurable
    (C ^ 2) (ae_of_all _ fun J ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (flippedMajorityVote T J β r h τ)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  rw [flippedMajorityVote_def]
  have h1 : ∀ u : spinGlassSphereFinset T r h,
      |isingSpin (τ u) * ∏ e ∈ treePathEdges T r u.1, signedEdgeInfluence β (J e)| ≤ 1 :=
    fun u ↦ by
      rw [abs_mul, abs_isingSpin, one_mul, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _)
        fun e _ ↦ (abs_signedEdgeInfluence β (J e)).le.trans (edgeInfluence_le_one β (J e))
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun u _ ↦ h1 u).trans (by simp [C]))

end FlippedMajorityVote

/-! ### 3. Regular $\Delta$-ary tree LCA combinatorics and reconstruction (`lem:lowerBoundDtree`) -/

section DeltaAryReconstruction

private lemma prefix_snoc_iff {α : Type*} {p w : List α} {i : α} :
    p <+: w ++ [i] ↔ p <+: w ∨ p = w ++ [i] := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, ?_⟩
  · induction t using List.reverseRecOn with
    | nil => rw [List.append_nil] at ht; exact Or.inr ht
    | append_singleton t' _ _ =>
      rw [← List.append_assoc] at ht
      exact Or.inl ⟨t', by simpa using congrArg List.dropLast ht⟩
  · rintro (h | rfl) <;> [exact h.trans ⟨[i], rfl⟩; exact ⟨[], List.append_nil _⟩]

private lemma exists_uhRootPath (ω : List ℕ → ℕ) (h : ℕ) (u : ulamHarrisBallFinset ω h) :
    ∃ p : (ulamHarrisTreeGraph ω h).Walk (ulamHarrisTreeRoot ω h) u,
      p.IsPath ∧ p.length = u.1.length ∧
        ∀ x : ulamHarrisBallFinset ω h, x ∈ p.support ↔ x.1 <+: u.1 := by
  rcases u with ⟨w, hw⟩
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun x ↦ ?_⟩
    change x ∈ [ulamHarrisTreeRoot ω h] ↔ x.1 <+: []
    simp [Subtype.ext_iff, ulamHarrisTreeRoot_coe]
  | append_singleton v i ih =>
    have hvi := mem_ulamHarrisBallFinset.mp hw
    have hv : v ∈ ulamHarrisBallFinset ω h := mem_ulamHarrisBallFinset.mpr
      ⟨le_trans (by simp) hvi.1, ulamHarrisAlive_of_prefix ⟨[i], rfl⟩ hvi.2⟩
    rcases ih hv with ⟨q, hq_path, hq_len, hq_supp⟩
    have hadj : (ulamHarrisTreeGraph ω h).Adj ⟨v, hv⟩ ⟨v ++ [i], hw⟩ :=
      ulamHarrisTreeGraph_adj.mpr (ulamHarrisGraph_adj_snoc v i)
    let p := q.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
    have hsupp : ∀ x : ulamHarrisBallFinset ω h, x ∈ p.support ↔ x.1 <+: v ++ [i] := fun x ↦ by
      simp only [p, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_append, List.mem_singleton,
        hq_supp x, Subtype.ext_iff, prefix_snoc_iff]
    refine ⟨p, ?_, by simp [p, hq_len], hsupp⟩
    rw [SimpleGraph.Walk.isPath_def]; dsimp only [p]; rw [SimpleGraph.Walk.support_append]
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
    refine List.nodup_append.mpr ⟨hq_path.support_nodup, List.nodup_singleton _,
      fun a ha b hb hab ↦ ?_⟩
    rw [List.mem_singleton] at hb; subst hb; subst hab
    have hle := ((hq_supp ⟨v ++ [i], hw⟩).mp ha).length_le; simp at hle

/-- Exact path edge cardinality `|path(r, u)| = u.1.length` in `ulamHarrisTreeGraph ω h`. -/
theorem card_treePathEdges_ulamHarrisTreeRoot (ω : List ℕ → ℕ) (h : ℕ)
    (u : ulamHarrisBallFinset ω h) :
    (treePathEdges (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) u).card = u.1.length := by
  rcases exists_uhRootPath ω h u with ⟨p, hp, hlen, _⟩
  rw [treePathEdges_eq_edges_toFinset _ (isTree_ulamHarrisTreeGraph ω h) hp,
    List.toFinset_card_of_nodup hp.edges_nodup, SimpleGraph.Walk.length_edges, hlen]

/-- In `ulamHarrisTreeGraph ω h`, the lowest common ancestor `u ∧_r v` is a common word prefix of
both `u` and `v`. -/
theorem prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph (ω : List ℕ → ℕ) (h : ℕ)
    (u v : ulamHarrisBallFinset ω h) :
    let z := treeLowestCommonAncestor (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) u v
    z.1 <+: u.1 ∧ z.1 <+: v.1 := by
  let T := ulamHarrisTreeGraph ω h; let r := ulamHarrisTreeRoot ω h
  have hT : T.IsTree := isTree_ulamHarrisTreeGraph ω h
  rcases exists_uhRootPath ω h u with ⟨pu, hpu, _, hsu⟩
  rcases exists_uhRootPath ω h v with ⟨pv, hpv, _, hsv⟩
  have hex : (∃ p : T.Walk r u, p.IsPath) ∧ (∃ q : T.Walk r v, q.IsPath) := ⟨⟨pu, hpu⟩, ⟨pv, hpv⟩⟩
  intro z
  have hz_both : z ∈ hex.1.choose.support ∧ z ∈ hex.2.choose.support := by
    dsimp only [z]; rw [treeLowestCommonAncestor_def, dite_eq_left hex]; dsimp only
    generalize_proofs _ _ _ _ hne _
    simpa using List.mem_filter.mp (List.getLast_mem hne)
  have hpu_eq : hex.1.choose = pu := (hT.existsUnique_path r u).unique hex.1.choose_spec hpu
  have hpv_eq : hex.2.choose = pv := (hT.existsUnique_path r v).unique hex.2.choose_spec hpv
  exact ⟨(hsu z).mp (hpu_eq ▸ hz_both.1), (hsv z).mp (hpv_eq ▸ hz_both.2)⟩

/-- Path-length identity `|path(u, v)| = (|u| - |u ∧_r v|) + (|v| - |u ∧_r v|)` in
`ulamHarrisTreeGraph ω h`. -/
theorem card_treePathEdges_ulamHarrisTreeGraph_eq (ω : List ℕ → ℕ) (h : ℕ)
    (u v : ulamHarrisBallFinset ω h) :
    let T := ulamHarrisTreeGraph ω h
    let r := ulamHarrisTreeRoot ω h
    let z := treeLowestCommonAncestor T r u v
    (treePathEdges T u v).card = (u.1.length - z.1.length) + (v.1.length - z.1.length) := by
  intro T r z
  have hT : T.IsTree := isTree_ulamHarrisTreeGraph ω h
  have hru : (treePathEdges T r u).card =
      (treePathEdges T r z).card + (treePathEdges T z u).card := by
    rw [treePathEdges_root_eq_union_lca T hT r u v,
      Finset.card_union_of_disjoint (disjoint_treePathEdges_root_lca T hT r u v)]
  have hrv : (treePathEdges T r v).card =
      (treePathEdges T r z).card + (treePathEdges T z v).card := by
    dsimp only [z]
    rw [treeLowestCommonAncestor_comm T hT r u v, treePathEdges_root_eq_union_lca T hT r v u,
      Finset.card_union_of_disjoint (disjoint_treePathEdges_root_lca T hT r v u)]
  rw [card_treePathEdges_ulamHarrisTreeRoot ω h u,
    card_treePathEdges_ulamHarrisTreeRoot ω h z] at hru
  rw [card_treePathEdges_ulamHarrisTreeRoot ω h v,
    card_treePathEdges_ulamHarrisTreeRoot ω h z] at hrv
  have huv : (treePathEdges T u v).card =
      (treePathEdges T z u).card + (treePathEdges T z v).card := by
    dsimp only [z]
    rw [treePathEdges_eq_union_lca T hT r u v,
      Finset.card_union_of_disjoint (disjoint_treePathEdges_lca T hT r u v)]
  omega

private lemma mem_uhSphere_iff {ω : List ℕ → ℕ} {h ℓ : ℕ} {u : ulamHarrisBallFinset ω h} :
    u ∈ spinGlassSphereFinset (ulamHarrisTreeGraph ω h) (ulamHarrisTreeRoot ω h) ℓ ↔
      u.1.length = ℓ := by
  rw [mem_spinGlassSphereFinset, edist_ulamHarrisTreeRoot, ENat.natCast_inj]

private lemma card_ulamHarrisGenFinset_const (Δ n : ℕ) :
    (ulamHarrisGenFinset (fun _ : List ℕ ↦ Δ) n).card = Δ ^ n := by
  rw [← ulamHarrisGenSize_apply]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ulamHarrisGenSize_succ_eq_sum, Finset.sum_const, ← ulamHarrisGenSize_apply, ih,
      smul_eq_mul, pow_succ]

private lemma card_spinGlassSphereFinset_const (Δ h ℓ : ℕ) (hℓ : ℓ ≤ h) :
    (spinGlassSphereFinset (ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h)
      (ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h) ℓ).card = Δ ^ ℓ := by
  rw [← card_ulamHarrisGenFinset_const Δ ℓ]
  refine Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ mem_ulamHarrisGenFinset.mpr
      ⟨mem_uhSphere_iff.mp hu, (mem_ulamHarrisBallFinset.mp u.2).2⟩)
    (fun _ _ _ _ h1 ↦ Subtype.ext h1) fun w hw ↦ ?_
  rcases mem_ulamHarrisGenFinset.mp hw with ⟨hlen, halive⟩
  exact ⟨⟨w, mem_ulamHarrisBallFinset.mpr ⟨hlen ▸ hℓ, halive⟩⟩, mem_uhSphere_iff.mpr hlen, rfl⟩

private lemma card_sphere_filter_prefix_const (Δ h : ℕ)
    (z : ulamHarrisBallFinset (fun _ : List ℕ ↦ Δ) h) :
    ((spinGlassSphereFinset (ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h)
      (ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h) h).filter (fun u ↦ z.1 <+: u.1)).card =
      Δ ^ (h - z.1.length) := by
  let ωΔ : List ℕ → ℕ := fun _ ↦ Δ
  rcases mem_ulamHarrisBallFinset.mp z.2 with ⟨_, hz_alive⟩
  rw [← card_ulamHarrisGenFinset_const Δ (h - z.1.length)]
  refine (Finset.card_bij
    (fun (w : List ℕ) (hw : w ∈ ulamHarrisGenFinset ωΔ (h - z.1.length)) ↦
      (⟨z.1 ++ w, mem_ulamHarrisBallFinset.mpr ⟨by
        rw [List.length_append, (mem_ulamHarrisGenFinset.mp hw).1]; omega, by
        rw [ulamHarrisAlive_append, hz_alive, Bool.true_and]
        exact (mem_ulamHarrisGenFinset.mp hw).2⟩⟩ : ulamHarrisBallFinset ωΔ h))
    (fun w hw ↦ Finset.mem_filter.mpr ⟨mem_uhSphere_iff.mpr (by
      rw [List.length_append, (mem_ulamHarrisGenFinset.mp hw).1]; omega), ⟨w, rfl⟩⟩)
    (fun _ _ _ _ heq ↦ List.append_cancel_left (Subtype.mk.inj heq)) fun u hu ↦ ?_).symm
  rcases Finset.mem_filter.mp hu with ⟨hu_sph, w, hzw⟩
  have hu_len := mem_uhSphere_iff.mp hu_sph
  have hw_len : w.length = h - z.1.length := by
    have h1 := congrArg List.length hzw; rw [List.length_append, hu_len] at h1; omega
  have hw_alive : ulamHarrisAlive ωΔ w = true := by
    have hu_alive := (mem_ulamHarrisBallFinset.mp u.2).2
    rw [← hzw, ulamHarrisAlive_append, Bool.and_eq_true] at hu_alive; exact hu_alive.2
  exact ⟨w, mem_ulamHarrisGenFinset.mpr ⟨hw_len, hw_alive⟩, Subtype.ext hzw⟩

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (∑ ℓ ∈ Finset.range n, q ^ ℓ) ≤ (1 - q)⁻¹ := by
  have hident : (∑ ℓ ∈ Finset.range n, q ^ ℓ) * (1 - q) = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hq1)]
  linarith [pow_nonneg hq0 n]

private lemma sum_lca_pow_le_const {Δ : ℕ} (hΔ : 0 < Δ) (h : ℕ) {K : ℝ}
    (hK0 : 0 ≤ K) (hKΔ : K < (Δ : ℝ)) :
    let T := ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h
    let r := ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h
    let Λ := spinGlassSphereFinset T r h
    (∑ u ∈ Λ, ∑ v ∈ Λ, K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card) ≤
      (Δ : ℝ) ^ (2 * h) * (1 - K / (Δ : ℝ))⁻¹ := by
  classical
  intro T r Λ
  let ωΔ : List ℕ → ℕ := fun _ ↦ Δ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hprod_sum : (∑ u ∈ Λ, ∑ v ∈ Λ,
      K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card) =
      ∑ z : ulamHarrisBallFinset ωΔ h,
        (((Λ ×ˢ Λ).filter (fun p ↦ treeLowestCommonAncestor T r p.1 p.2 = z)).card : ℝ) *
          K ^ z.1.length := by
    rw [← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (s := Λ ×ˢ Λ) (t := Finset.univ)
        (g := fun p ↦ treeLowestCommonAncestor T r p.1 p.2) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ K ^ z.1.length) fun p hp ↦ by
      rw [(Finset.mem_filter.mp hp).2, card_treePathEdges_ulamHarrisTreeRoot ωΔ h z],
      Finset.sum_const, nsmul_eq_mul]
  have hz_card_le : ∀ z : ulamHarrisBallFinset ωΔ h,
      (((Λ ×ˢ Λ).filter (fun p ↦ treeLowestCommonAncestor T r p.1 p.2 = z)).card : ℝ) ≤
        (Δ : ℝ) ^ (2 * (h - z.1.length)) := fun z ↦ by
    have hsub : (Λ ×ˢ Λ).filter (fun p ↦ treeLowestCommonAncestor T r p.1 p.2 = z) ⊆
        (Λ.filter (fun u ↦ z.1 <+: u.1)) ×ˢ (Λ.filter (fun v ↦ z.1 <+: v.1)) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_lca⟩
      rcases Finset.mem_product.mp hp_mem with ⟨hu, hv⟩
      have hpref := prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph ωΔ h p.1 p.2
      dsimp only at hpref; rw [hp_lca] at hpref
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hu, hpref.1⟩, Finset.mem_filter.mpr ⟨hv, hpref.2⟩⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by
      rw [Finset.card_product, card_sphere_filter_prefix_const Δ h z, two_mul, pow_add])
  have hstep1 : (∑ u ∈ Λ, ∑ v ∈ Λ,
      K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card) ≤
      ∑ z : ulamHarrisBallFinset ωΔ h, (Δ : ℝ) ^ (2 * (h - z.1.length)) * K ^ z.1.length := by
    rw [hprod_sum]
    exact Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right (hz_card_le z) (pow_nonneg hK0 _)
  have hstep2 : (∑ z : ulamHarrisBallFinset ωΔ h,
      (Δ : ℝ) ^ (2 * (h - z.1.length)) * K ^ z.1.length) =
      (Δ : ℝ) ^ (2 * h) * ∑ ℓ ∈ Finset.range (h + 1), (K / (Δ : ℝ)) ^ ℓ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (h + 1))
      (g := fun z : ulamHarrisBallFinset ωΔ h ↦ z.1.length) (fun z _ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_ulamHarrisBallFinset.mp z.2).1)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    have hfib : Finset.univ.filter (fun z : ulamHarrisBallFinset ωΔ h ↦ z.1.length = ℓ) =
        spinGlassSphereFinset T r ℓ := by ext z; simp [T, r]
    rw [Finset.sum_congr hfib (g := fun _ ↦ (Δ : ℝ) ^ (2 * (h - ℓ)) * K ^ ℓ)
      (fun z hz ↦ by rw [mem_uhSphere_iff.mp hz]), Finset.sum_const,
      card_spinGlassSphereFinset_const Δ h ℓ hℓ_le, nsmul_eq_mul, Nat.cast_pow, div_pow]
    have h2h : 2 * h = ℓ + (ℓ + 2 * (h - ℓ)) := by omega
    have hΔℓ_ne : (Δ : ℝ) ^ ℓ ≠ 0 := pow_ne_zero ℓ hΔ_pos.ne'
    rw [h2h, pow_add, pow_add]; field_simp [hΔℓ_ne]
  refine hstep1.trans ?_; rw [hstep2]
  exact mul_le_mul_of_nonneg_left
    (geom_sum_le_inv_one_sub (div_nonneg hK0 hΔ_pos.le) ((div_lt_one hΔ_pos).mpr hKΔ) (h + 1))
    (by positivity)

private lemma ksThreshold_lt_nat_props {Δ : ℕ} {β : ℝ} (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (hks : ksThreshold β φ < (Δ : ℝ≥0∞)) :
    let p : ℝ := ∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ
    let K : ℝ := (ksThreshold β φ).toReal
    0 < Δ ∧ 0 < p ∧ 1 ≤ K ∧ K < (Δ : ℝ) ∧ p * K = 1 := by
  intro p K
  have h1_le : 1 ≤ ksThreshold β φ := one_le_ksThreshold β φ
  have hΔ_gt1 : 1 < Δ := by exact_mod_cast lt_of_le_of_lt h1_le hks
  have hks_lt_top : ksThreshold β φ < ⊤ := hks.trans (ENNReal.natCast_lt_top Δ)
  have hp_eq : p = ∫ x : ℝ, ((1 - Real.exp (β * x)) / (1 + Real.exp (β * x))) ^ 2 ∂φ :=
    integral_congr_ae (ae_of_all _ fun x ↦ edgeInfluence_sq_eq β x)
  have hp_pos : 0 < p := by
    rw [hp_eq]; rwa [ksThreshold_def, ENNReal.inv_lt_top, ENNReal.ofReal_pos] at hks_lt_top
  have hK_eq : K = p⁻¹ := by
    dsimp only [K]
    rw [ksThreshold_def, ← hp_eq, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le]
  exact ⟨by omega, hp_pos,
    by simpa [K] using ENNReal.toReal_mono hks_lt_top.ne h1_le,
    by simpa [K] using ENNReal.toReal_strict_mono (ENNReal.natCast_ne_top Δ) hks,
    by rw [hK_eq, mul_inv_cancel₀ hp_pos.ne']⟩

/-- **Lemma `lem:lowerBoundDtree` (`\eqref{eq:EqOfRarioOfFhDreg}`)**:
On the regular `Δ`-ary tree of height `h` with `ksThreshold β φ < Δ` and
`1 + δ = Δ / Δ_KS` (`δ = Δ / Δ_KS - 1 > 0`), the flipped-majority-vote second-moment ratio is
bounded below by `δ / (1 + δ)` uniformly in `h`. -/
theorem deltaAry_flippedMajorityVote_ratio_ge {Δ : ℕ} (h : ℕ) {β : ℝ} (φ : Measure ℝ)
    [IsProbabilityMeasure φ] (hks : ksThreshold β φ < (Δ : ℝ≥0∞)) :
    let T := ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h
    let r := ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h
    let μ_J := treeSpinGlassMeasure (ulamHarrisBallFinset (fun _ : List ℕ ↦ Δ) h) φ
    let δ : ℝ := (Δ : ℝ) / (ksThreshold β φ).toReal - 1
    δ / (1 + δ) ≤
      ((∫ J, ((∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h true) -
          (∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h false))
          ∂μ_J) ^ 2) /
        (4 * ∫ J, (∫ σ, (flippedMajorityVote T J β r h (fun v ↦ σ v.1)) ^ 2
          ∂spinGlassGibbsMeasure T J β) ∂μ_J) := by
  intro T r μ_J δ
  have hT : T.IsTree := isTree_ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h
  rcases ksThreshold_lt_nat_props φ hks with ⟨hΔ, hp_pos, h1K, hKΔ, hpK⟩
  let p : ℝ := ∫ x : ℝ, edgeInfluence β x ^ 2 ∂φ
  let K : ℝ := (ksThreshold β φ).toReal
  have hK_pos : 0 < K := by linarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  let Λ := spinGlassSphereFinset T r h
  have hnum : (∫ J,
      ((∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h true) -
        (∫ τ, flippedMajorityVote T J β r h τ ∂spinGlassCondSphereLaw T J β r h false)) ∂μ_J) =
      2 * (Δ : ℝ) ^ h * p ^ h := by
    dsimp only [μ_J]; rw [flippedMajorityVote_expected_diff T hT β r h φ]
    have hv_prod : ∀ v ∈ Λ,
        (∏ e ∈ treePathEdges T r v,
          ∫ J, edgeInfluence β (J e) ^ 2 ∂treeSpinGlassMeasure _ φ) = p ^ h := fun v hv ↦ by
      simp_rw [expected_edgeInfluence_sq_eq β φ, Finset.prod_const]
      rw [card_treePathEdges_ulamHarrisTreeRoot _ h v, mem_uhSphere_iff.mp hv]
    rw [Finset.sum_congr rfl hv_prod, Finset.sum_const,
      card_spinGlassSphereFinset_const Δ h h le_rfl, nsmul_eq_mul, Nat.cast_pow]; ring
  have hden_sum : (∫ J, (∫ σ, (flippedMajorityVote T J β r h (fun v ↦ σ v.1)) ^ 2
      ∂spinGlassGibbsMeasure T J β) ∂μ_J) =
      p ^ (2 * h) * ∑ u ∈ Λ, ∑ v ∈ Λ,
        K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card := by
    dsimp only [μ_J]; rw [flippedMajorityVote_expected_sq T hT β r h φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp_rw [expected_edgeInfluence_sq_eq β φ, Finset.prod_const]
    have hu_len : u.1.length = h := mem_uhSphere_iff.mp hu
    have hv_len : v.1.length = h := mem_uhSphere_iff.mp hv
    let z := treeLowestCommonAncestor T r u v
    have hz_le : z.1.length ≤ h :=
      le_trans (prefix_treeLowestCommonAncestor_ulamHarrisTreeGraph _ h u v).1.length_le hu_len.le
    have hc := card_treePathEdges_ulamHarrisTreeGraph_eq (fun _ : List ℕ ↦ Δ) h u v
    change (treePathEdges T u v).card = (u.1.length - z.1.length) + (v.1.length - z.1.length) at hc
    have huv_card : (treePathEdges T u v).card = 2 * (h - z.1.length) := by omega
    rw [huv_card, show (treePathEdges T r (treeLowestCommonAncestor T r u v)).card = z.1.length
      from card_treePathEdges_ulamHarrisTreeRoot _ h z]
    have hexp : 2 * h = (2 * (h - z.1.length) + z.1.length) + z.1.length := by omega
    calc
      p ^ (2 * (h - z.1.length)) * p ^ z.1.length
        = p ^ (2 * (h - z.1.length) + z.1.length) * (p * K) ^ z.1.length := by
            rw [hpK, one_pow, mul_one, pow_add]
      _ = p ^ (2 * h) * K ^ z.1.length := by rw [mul_pow, ← mul_assoc, ← pow_add, ← hexp]
  have hΛ_ne : Λ.Nonempty := Finset.card_pos.mp
    (by rw [card_spinGlassSphereFinset_const Δ h h le_rfl]; exact pow_pos hΔ h)
  have hsum_pos : 0 < ∑ u ∈ Λ, ∑ v ∈ Λ,
      K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card :=
    Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ pow_pos hK_pos _) hΛ_ne) hΛ_ne
  have hden_pos : 0 < 4 * ∫ J, (∫ σ, (flippedMajorityVote T J β r h (fun v ↦ σ v.1)) ^ 2
      ∂spinGlassGibbsMeasure T J β) ∂μ_J := by rw [hden_sum]; positivity
  have hratio_δ : δ / (1 + δ) = 1 - K / (Δ : ℝ) := by
    change ((Δ : ℝ) / K - 1) / (1 + ((Δ : ℝ) / K - 1)) = 1 - K / (Δ : ℝ)
    field_simp [hK_pos.ne', hΔ_pos.ne']; ring
  rw [le_div_iff₀ hden_pos, hnum, hden_sum, hratio_δ]
  have hub := sum_lca_pow_le_const hΔ h hK_pos.le hKΔ
  have h1sub_pos : 0 < 1 - K / (Δ : ℝ) := sub_pos.mpr ((div_lt_one hΔ_pos).mpr hKΔ)
  have hub_mul : (∑ u ∈ Λ, ∑ v ∈ Λ,
      K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card) * (1 - K / (Δ : ℝ)) ≤
      (Δ : ℝ) ^ (2 * h) :=
    (mul_le_mul_of_nonneg_right hub h1sub_pos.le).trans
      (by rw [mul_assoc, inv_mul_cancel₀ h1sub_pos.ne', mul_one])
  calc
    (1 - K / (Δ : ℝ)) *
        (4 * (p ^ (2 * h) * ∑ u ∈ Λ, ∑ v ∈ Λ,
          K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card))
      = (4 * p ^ (2 * h)) *
          ((∑ u ∈ Λ, ∑ v ∈ Λ,
            K ^ (treePathEdges T r (treeLowestCommonAncestor T r u v)).card) *
            (1 - K / (Δ : ℝ))) := by ring
    _ ≤ (4 * p ^ (2 * h)) * (Δ : ℝ) ^ (2 * h) :=
          mul_le_mul_of_nonneg_left hub_mul (by positivity)
    _ = (2 * (Δ : ℝ) ^ h * p ^ h) ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 h]; ring

/-- **Theorem `thrm:GeneralDeltary` (reconstruction half)**:
When `ksThreshold β φ < Δ`, the disordered spin-glass Gibbs distribution on the regular `Δ`-ary
tree exhibits reconstruction (`DeltaArySpinGlassReconstruction Δ β φ`). -/
theorem deltaAry_reconstruction {Δ : ℕ} {β : ℝ} (φ : Measure ℝ) [IsProbabilityMeasure φ]
    (hks : ksThreshold β φ < (Δ : ℝ≥0∞)) :
    DeltaArySpinGlassReconstruction Δ β φ := by
  rcases ksThreshold_lt_nat_props φ hks with ⟨hΔ, _, h1K, hKΔ, _⟩
  let K : ℝ := (ksThreshold β φ).toReal
  have hK_pos : 0 < K := by linarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  let δ : ℝ := (Δ : ℝ) / K - 1
  have hδ_pos : 0 < δ / (1 + δ) := by
    rw [show δ / (1 + δ) = ((Δ : ℝ) - K) / (Δ : ℝ) by
      dsimp only [δ]; field_simp [hK_pos.ne', hΔ_pos.ne']; ring]
    exact div_pos (sub_pos.mpr hKΔ) hΔ_pos
  have hlower : ∀ h : ℕ, δ / (1 + δ) ≤ deltaArySpinGlassExpectedTV Δ β φ h := fun h ↦ by
    let T := ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h
    let r := ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h
    rw [deltaArySpinGlassExpectedTV_def]
    exact (deltaAry_flippedMajorityVote_ratio_ge h φ hks).trans
      (secondMoment_sphereTV_lowerBound T β r h φ (fun J ↦ flippedMajorityVote T J β r h)
        (measurable_flippedMajorityVote T β r h) (integrable_flippedMajorityVote_sq T β r h φ))
  have hupper : ∀ h : ℕ, deltaArySpinGlassExpectedTV Δ β φ h ≤ 1 := fun h ↦ by
    let T := ulamHarrisTreeGraph (fun _ : List ℕ ↦ Δ) h
    let r := ulamHarrisTreeRoot (fun _ : List ℕ ↦ Δ) h
    rw [deltaArySpinGlassExpectedTV_def]
    exact (integral_mono (integrable_spinGlassSphereTV T β r h φ) (integrable_const (1 : ℝ))
      fun J ↦ spinGlassSphereTV_le_one T J β r h).trans (by simp)
  rw [deltaArySpinGlassReconstruction_iff]
  exact lt_of_lt_of_le hδ_pos (Filter.le_limsup_of_frequently_le
    ((Filter.Eventually.of_forall hlower).frequently)
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall hupper)⟩)

end DeltaAryReconstruction

end Papers.arxiv_2302_11657
