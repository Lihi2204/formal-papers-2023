module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v1), https://arxiv.org/abs/2310.03201v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.RateIndependentPlasticityRecovery

/-!
# Euler–Lagrange Identity and Variational Soundness for Rate-Independent Plasticity

This module formalizes the space-time integration-by-parts identity and forward variational
soundness for rate-independent quasi-static single-crystal plasticity from Section 5 of Amit
Acharya, *A Hidden Convexity in Continuum Mechanics, with application to classical,
continuous-time, rate-(in)dependent plasticity* (`arXiv:2310.03201v1`), under standard Lean axioms.
Converse Euler–Lagrange/initial/KKT recovery and dual existence at $D = 0$ continue in
`Papers.arxiv_2310_03201.RateIndependentPlasticityConverse`.

## Main declarations

- `Papers.arxiv_2310_03201.rateIndependentFirstVariation_eq_eulerLagrange`: space-time
  integration-by-parts identity rewriting `rateIndependentFirstVariation` into bulk, boundary, and
  initial-condition residuals.
- `Papers.arxiv_2310_03201.rateIndependentFirstVariation_eq_zero_of_primalSolution`: forward
  variational soundness along strong primal solutions.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 5 (,
  lines 445–457).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### Space-time integration by parts and forward variational soundness -/

section DualEulerLagrange

private lemma single_ofLp_apply {m : ℕ} (k j : Fin m) (c : ℝ) :
    (c • EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then c else 0 := by
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hs : (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then (1 : ℝ) else 0 :=
    Pi.single_apply k (1 : ℝ) j
  rw [hs]; split_ifs <;> ring

private lemma matElem_eq_frobInner (i j : Fin 3) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    Q i j = frobInnerCLM (Matrix.single i j (1 : ℝ)) Q := by
  rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ ha; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma contDiff_matElem (i j : Fin 3) :
    ContDiff ℝ 1 (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := funext (matElem_eq_frobInner i j)
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).contDiff

private lemma contDiff_euclidElem {m : ℕ} (k : Fin m) :
    ContDiff ℝ 1 (fun v : EuclideanSpace ℝ (Fin m) ↦ v k) :=
  (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff

private lemma continuous_uncurry_of_prod {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hf : Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ f p.1 p.2) :
    Continuous (uncurry f) := hf

private lemma intervalIntegral_eq_zero_of_forall_Ioo {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo 0 T, f t = 0) : (∫ t in (0 : ℝ)..T, f t) = 0 := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero hf

private lemma integrable_spaceTime_set_interval
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, f x t) Ω volume ∧
      ∀ x, IntervalIntegrable (f x) volume 0 T := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hprod := integrable_uncurry_on_prod_Ioc hΩb hΩm Subset.rfl hvol (T := T) hf
  refine ⟨?_, fun x ↦ (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T⟩
  simpa [IntegrableOn, intervalIntegral.integral_of_le hT, uncurry] using hprod.integral_prod_left

private lemma integral_spaceTime_add
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) {f g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (hg : Continuous (uncurry g)) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, f x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, g x t) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, (f x t + g x t) := by
  have hif := integrable_spaceTime_set_interval hΩb hΩm hT hf
  have hig := integrable_spaceTime_set_interval hΩb hΩm hT hg
  rw [← integral_add hif.1 hig.1]
  exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral.integral_add (hif.2 x) (hig.2 x)).symm

private lemma integral_spaceTime_add8
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) {f1 f2 f3 f4 f5 f6 f7 f8 g : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hf1 : Continuous (uncurry f1)) (hf2 : Continuous (uncurry f2))
    (hf3 : Continuous (uncurry f3)) (hf4 : Continuous (uncurry f4))
    (hf5 : Continuous (uncurry f5)) (hf6 : Continuous (uncurry f6))
    (hf7 : Continuous (uncurry f7)) (hf8 : Continuous (uncurry f8))
    (hsum : ∀ x t, f1 x t + f2 x t + f3 x t + f4 x t + f5 x t + f6 x t + f7 x t + f8 x t = g x t) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, f1 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, f2 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, f3 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, f4 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, f5 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, f6 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, f7 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, f8 x t) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, g x t := by
  rw [integral_spaceTime_add hΩb hΩm hT hf1 hf2,
    integral_spaceTime_add hΩb hΩm hT (continuous_uncurry_of_prod (hf1.add hf2)) hf3,
    integral_spaceTime_add hΩb hΩm hT (continuous_uncurry_of_prod ((hf1.add hf2).add hf3)) hf4,
    integral_spaceTime_add hΩb hΩm hT
      (continuous_uncurry_of_prod (((hf1.add hf2).add hf3).add hf4)) hf5,
    integral_spaceTime_add hΩb hΩm hT
      (continuous_uncurry_of_prod ((((hf1.add hf2).add hf3).add hf4).add hf5)) hf6,
    integral_spaceTime_add hΩb hΩm hT
      (continuous_uncurry_of_prod (((((hf1.add hf2).add hf3).add hf4).add hf5).add hf6)) hf7,
    integral_spaceTime_add hΩb hΩm hT
      (continuous_uncurry_of_prod
        ((((((hf1.add hf2).add hf3).add hf4).add hf5).add hf6).add hf7)) hf8]
  exact setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ hsum x t

private lemma intervalIntegral_sum_univ {ι : Type*} [Fintype ι] {T : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i, IntervalIntegrable (f i) volume 0 T) :
    IntervalIntegrable (fun t ↦ ∑ i : ι, f i t) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, ∑ i : ι, f i t) = ∑ i : ι, ∫ t in (0 : ℝ)..T, f i t := by
  classical
  have hgen : ∀ s : Finset ι, (∀ i ∈ s, IntervalIntegrable (f i) volume 0 T) →
      IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume 0 T ∧
        (∫ t in (0 : ℝ)..T, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in (0 : ℝ)..T, f i t := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; have ha_int := hs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [intervalIntegral.integral_add ha_int hs_int, hs_eq]⟩
  exact hgen Finset.univ fun i _ ↦ hf i

private lemma integrableOn_and_setIntegral_sum_univ {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {Ω : Set α} {f : ι → α → ℝ} (hf : ∀ i, IntegrableOn (f i) Ω μ) :
    IntegrableOn (fun x ↦ ∑ i : ι, f i x) Ω μ ∧
      (∫ x in Ω, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x in Ω, f i x ∂μ := by
  classical
  have hgen : ∀ s : Finset ι, (∀ i ∈ s, IntegrableOn (f i) Ω μ) →
      IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) Ω μ ∧
        (∫ x in Ω, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in Ω, f i x ∂μ := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs; have ha_int := hs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩
  exact hgen Finset.univ fun i _ ↦ hf i

private lemma integral_spaceTime_sum_univ {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) {f : ι → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hf : ∀ i, Continuous (uncurry (f i))) :
    (∑ i : ι, ∫ x in Ω, ∫ t in (0 : ℝ)..T, f i x t) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, ∑ i : ι, f i x t := by
  rw [← (integrableOn_and_setIntegral_sum_univ fun i ↦
    (integrable_spaceTime_set_interval hΩb hΩm hT (hf i)).1).2]
  exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral_sum_univ fun i ↦
    (integrable_spaceTime_set_interval hΩb hΩm hT (hf i)).2 x).2.symm

private lemma integral_spaceTime_sum_univ2 {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) {f : ι₁ → ι₂ → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hf : ∀ i j, Continuous (uncurry (f i j))) :
    (∑ i : ι₁, ∑ j : ι₂, ∫ x in Ω, ∫ t in (0 : ℝ)..T, f i j x t) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, ∑ i : ι₁, ∑ j : ι₂, f i j x t := by
  simp_rw [integral_spaceTime_sum_univ hΩb hΩm hT (fun j ↦ hf _ j)]
  exact integral_spaceTime_sum_univ hΩb hΩm hT fun i ↦ continuous_finsetSum _ fun j _ ↦ hf i j

private lemma integrableOn_boundary_cont
    {Ω s : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hs : s ⊆ frontier Ω) (hsm : MeasurableSet s) {T : ℝ} (hT : 0 ≤ T)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, f x t) s DΩ.boundaryMeasure ∧
      ∀ x, IntervalIntegrable (f x) volume 0 T := by
  have : IsFiniteMeasure DΩ.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.1
  have hK : IsCompact (closure (frontier Ω) ×ˢ Icc 0 T) :=
    (hΩb.closure.subset frontier_subset_closure).isCompact_closure.prod isCompact_Icc
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (DΩ.boundaryMeasure.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top DΩ.boundaryMeasure s⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hprod : Integrable (uncurry f)
      ((DΩ.boundaryMeasure.restrict s).prod (volume.restrict (Ioc 0 T))) := by
    refine (integrable_const |Cf|).mono' hf.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂((DΩ.boundaryMeasure.restrict s).prod (volume.restrict (Ioc 0 T))),
        p ∈ s ×ˢ Ioc 0 T := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (hsm.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    exact (hCf p ⟨subset_closure (hs hp.1), Ioc_subset_Icc_self hp.2⟩).trans (le_abs_self Cf)
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa [IntegrableOn, intervalIntegral.integral_of_le hT, uncurry] using hprod.integral_prod_left
  · have hfx : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    exact hfx.intervalIntegrable 0 T

private lemma integrableOn_boundary_normal_mul
    {Ω s : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hs : s ⊆ frontier Ω) (hsm : MeasurableSet s) {T : ℝ} (hT : 0 ≤ T) (j : Fin 3)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, f x t * DΩ.outwardNormal x j) s DΩ.boundaryMeasure ∧
      ∀ x, IntervalIntegrable (fun t ↦ f x t * DΩ.outwardNormal x j) volume 0 T := by
  have : IsFiniteMeasure DΩ.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.1
  have hmeasN := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.1
  have hnormN := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.2.1
  have hK : IsCompact (closure (frontier Ω) ×ˢ Icc 0 T) :=
    (hΩb.closure.subset frontier_subset_closure).isCompact_closure.prod isCompact_Icc
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (DΩ.boundaryMeasure.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_lt_top DΩ.boundaryMeasure s⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hprod : Integrable (uncurry fun x t ↦ f x t * DΩ.outwardNormal x j)
      ((DΩ.boundaryMeasure.restrict s).prod (volume.restrict (Ioc 0 T))) := by
    have hmeas : Measurable (uncurry fun x t ↦ f x t * DΩ.outwardNormal x j) :=
      hf.measurable.mul (((contDiff_euclidElem j).continuous.measurable.comp hmeasN).comp
        measurable_fst)
    refine (integrable_const |Cf|).mono' hmeas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ p ∂((DΩ.boundaryMeasure.restrict s).prod (volume.restrict (Ioc 0 T))),
        p ∈ s ×ˢ Ioc 0 T := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (hsm.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    have hpf : p.1 ∈ frontier Ω := hs hp.1
    have hnj : |DΩ.outwardNormal p.1 j| ≤ 1 := by
      calc |DΩ.outwardNormal p.1 j| = ‖DΩ.outwardNormal p.1 j‖ := rfl
        _ ≤ ‖DΩ.outwardNormal p.1‖ := PiLp.norm_apply_le (DΩ.outwardNormal p.1) j
        _ = 1 := hnormN p.1 hpf
    change |f p.1 p.2 * DΩ.outwardNormal p.1 j| ≤ |Cf|
    calc |f p.1 p.2 * DΩ.outwardNormal p.1 j|
        = |f p.1 p.2| * |DΩ.outwardNormal p.1 j| := abs_mul _ _
      _ ≤ |f p.1 p.2| * 1 := mul_le_mul_of_nonneg_left hnj (abs_nonneg _)
      _ = ‖f p.1 p.2‖ := by rw [mul_one, Real.norm_eq_abs]
      _ ≤ Cf := hCf p ⟨subset_closure hpf, Ioc_subset_Icc_self hp.2⟩
      _ ≤ |Cf| := le_abs_self Cf
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa [IntegrableOn, intervalIntegral.integral_of_le hT, uncurry] using hprod.integral_prod_left
  · have hfx : Continuous (fun t ↦ f x t * DΩ.outwardNormal x j) :=
      (hf.comp (continuous_const.prodMk continuous_id)).mul continuous_const
    exact hfx.intervalIntegrable 0 T

private lemma boundary_spaceTime_sum_univ_of_int {ι : Type*} [Fintype ι]
    {s : Set (EuclideanSpace ℝ (Fin 3))} {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hsm : MeasurableSet s) {T : ℝ} {f : ι → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, f i x t) s μ ∧
      ∀ x, IntervalIntegrable (f i x) volume 0 T) :
    (IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, ∑ i : ι, f i x t) s μ ∧
      ∀ x, IntervalIntegrable (fun t ↦ ∑ i : ι, f i x t) volume 0 T) ∧
    (∑ i : ι, ∫ x in s, (∫ t in (0 : ℝ)..T, f i x t) ∂μ) =
      ∫ x in s, (∫ t in (0 : ℝ)..T, ∑ i : ι, f i x t) ∂μ := by
  have hsum := integrableOn_and_setIntegral_sum_univ fun i ↦ (hf i).1
  have hcongr : ∀ x, (∫ t in (0 : ℝ)..T, ∑ i : ι, f i x t) =
      ∑ i : ι, ∫ t in (0 : ℝ)..T, f i x t :=
    fun x ↦ (intervalIntegral_sum_univ fun i ↦ (hf i).2 x).2
  refine ⟨⟨hsum.1.congr_fun (fun x _ ↦ (hcongr x).symm) hsm,
    fun x ↦ (intervalIntegral_sum_univ fun i ↦ (hf i).2 x).1⟩, ?_⟩
  rw [← hsum.2]
  exact setIntegral_congr_fun hsm fun x _ ↦ (hcongr x).symm

private lemma boundary_spaceTime_sub_of_int
    {s : Set (EuclideanSpace ℝ (Fin 3))} {μ : Measure (EuclideanSpace ℝ (Fin 3))}
    (hsm : MeasurableSet s) {T : ℝ} {f g h : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hf : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, f x t) s μ ∧
      ∀ x, IntervalIntegrable (f x) volume 0 T)
    (hg : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, g x t) s μ ∧
      ∀ x, IntervalIntegrable (g x) volume 0 T)
    (hfg : ∀ x t, f x t - g x t = h x t) :
    (∫ x in s, (∫ t in (0 : ℝ)..T, f x t) ∂μ) -
      (∫ x in s, (∫ t in (0 : ℝ)..T, g x t) ∂μ) =
      ∫ x in s, (∫ t in (0 : ℝ)..T, h x t) ∂μ := by
  rw [← integral_sub hf.1 hg.1]
  refine setIntegral_congr_fun hsm fun x _ ↦ ?_
  rw [← intervalIntegral.integral_sub (hf.2 x) (hg.2 x)]
  exact intervalIntegral.integral_congr fun t _ ↦ hfg x t

private lemma space_setIntegral_sub
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {f g h : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x - g x = h x) :
    (∫ x in Ω, f x) - (∫ x in Ω, g x) = ∫ x in Ω, h x := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  rw [← integral_sub (integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol hf)
    (integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol hg)]
  exact setIntegral_congr_fun hΩm fun x _ ↦ hfg x

private lemma integral_neg_mul_spatialPartial_single
    {Ω s : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hs : s ⊆ frontier Ω) (hsm : MeasurableSet s) {T : ℝ} (hT : 0 ≤ T) (j : Fin 3)
    {u d : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (uncurry u)) (hd : ContDiff ℝ 1 (uncurry d))
    (hds : ∀ x ∈ frontier Ω, x ∉ s → ∀ t ∈ Icc 0 T, d x t = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(u x t * spatialPartial j (fun z ↦ d z t) x)) =
      -(∫ x in s, (∫ t in (0 : ℝ)..T, u x t * d x t * DΩ.outwardNormal x j)
        ∂DΩ.boundaryMeasure) +
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, spatialPartial j (fun z ↦ u z t) x * d x t := by
  let Fj : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun x t ↦ u x t • EuclideanSpace.single j (1 : ℝ)
  have hFj_c1 : ContDiff ℝ 1 (uncurry Fj) := by
    change ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      u p.1 p.2 • EuclideanSpace.single j (1 : ℝ)
    exact hu.smul contDiff_const
  have hFj_app : ∀ x t k, Fj x t k = if k = j then u x t else 0 := fun x t k ↦
    single_ofLp_apply j k (u x t)
  have hgg := integral_neg_sum_mul_spatialPartial hDΩ hΩb hΩm hs hsm hT hFj_c1 hd hds
  have h1 : (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(u x t * spatialPartial j (fun z ↦ d z t) x)) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ k : Fin 3, Fj x t k * spatialPartial k (fun y ↦ d y t) x) :=
    setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
      simp only [hFj_app, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (∫ x in s, (∫ t in (0 : ℝ)..T,
        ⟪Fj x t, DΩ.outwardNormal x⟫_ℝ * d x t) ∂DΩ.boundaryMeasure) =
      ∫ x in s, (∫ t in (0 : ℝ)..T, u x t * d x t * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure :=
    setIntegral_congr_fun hsm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, hFj_app, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true]; ring
  have h3 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        (∑ k : Fin 3, spatialPartial k (fun y ↦ Fj y t k) x) * d x t) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, spatialPartial j (fun z ↦ u z t) x * d x t :=
    setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
      have hs' : ∀ k : Fin 3, spatialPartial k (fun y ↦ Fj y t k) x =
          if k = j then spatialPartial j (fun z ↦ u z t) x else 0 := fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp [Fj]
        · have hz : (fun y ↦ Fj y t k) = fun _ ↦ (0 : ℝ) := by ext y; simp [hFj_app, hk]
          rw [hz, spatialPartial_zero]; simp [hk]
      simp only [hs', Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h1, hgg, h2, h3]

private lemma integral_neg_sum2_mul_spatialPartial
    {Ω s : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hs : s ⊆ frontier Ω) (hsm : MeasurableSet s) {T : ℝ} (hT : 0 ≤ T)
    {u d : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ∀ i j, ContDiff ℝ 1 (uncurry (u i j))) (hd : ∀ i j, ContDiff ℝ 1 (uncurry (d i j)))
    (hds : ∀ i j, ∀ x ∈ frontier Ω, x ∉ s → ∀ t ∈ Icc 0 T, d i j x t = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      -(∑ i : Fin 3, ∑ j : Fin 3, u i j x t * spatialPartial j (fun z ↦ d i j z t) x)) =
      -(∫ x in s, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, u i j x t * d i j x t * DΩ.outwardNormal x j)
        ∂DΩ.boundaryMeasure) +
      ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, spatialPartial j (fun z ↦ u i j z t) x * d i j x t := by
  have hsp : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin 3, ∑ j : Fin 3, u i j x t * spatialPartial j (fun z ↦ d i j z t) x)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(u i j x t * spatialPartial j (fun z ↦ d i j z t) x) := by
    rw [integral_spaceTime_sum_univ2 hΩb hΩm hT fun i j ↦ continuous_uncurry_of_prod
      ((hu i j).continuous.mul (continuous_uncurry_spatialPartial (hd i j) j)).neg]
    exact setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
      simp only [Finset.sum_neg_distrib]
  rw [hsp]
  simp_rw [integral_neg_mul_spatialPartial_single hDΩ hΩb hΩm hs hsm hT _ (hu _ _) (hd _ _)
    (hds _ _), Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hi_ij : ∀ i j : Fin 3,
      IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, u i j x t * d i j x t * DΩ.outwardNormal x j)
        s DΩ.boundaryMeasure ∧
      ∀ x, IntervalIntegrable (fun t ↦ u i j x t * d i j x t * DΩ.outwardNormal x j) volume 0 T :=
    fun i j ↦ integrableOn_boundary_normal_mul hDΩ hΩb hs hsm hT j
      (continuous_uncurry_of_prod ((hu i j).continuous.mul (hd i j).continuous))
  have hi_i : ∀ i : Fin 3,
      (IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, u i j x t * d i j x t * DΩ.outwardNormal x j) s DΩ.boundaryMeasure ∧
        ∀ x, IntervalIntegrable (fun t ↦
          ∑ j : Fin 3, u i j x t * d i j x t * DΩ.outwardNormal x j) volume 0 T) ∧
      (∑ j : Fin 3, ∫ x in s, (∫ t in (0 : ℝ)..T, u i j x t * d i j x t * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure) =
        ∫ x in s, (∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, u i j x t * d i j x t * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure :=
    fun i ↦ boundary_spaceTime_sum_univ_of_int hsm (hi_ij i)
  have hib : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in s, (∫ t in (0 : ℝ)..T,
        u i j x t * d i j x t * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure) =
      ∫ x in s, (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, ∑ j : Fin 3,
        u i j x t * d i j x t * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure := by
    simp_rw [(hi_i _).2]
    exact (boundary_spaceTime_sum_univ_of_int hsm fun i ↦ (hi_i i).1).2
  have hir := integral_spaceTime_sum_univ2 hΩb hΩm hT fun i j ↦
    continuous_uncurry_of_prod (f := fun x t ↦ spatialPartial j (fun y ↦ u i j y t) x * d i j x t)
      ((continuous_uncurry_spatialPartial (hu i j) j).mul (hd i j).continuous)
  rw [hib, hir]

private lemma integral_neg_sum_mul_timePartial {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) {u d : ι → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ∀ i, ContDiff ℝ 1 (uncurry (u i))) (hd : ∀ i, ContDiff ℝ 1 (uncurry (d i)))
    (hdT : ∀ i, ∀ x ∈ Ω, d i x T = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(∑ i : ι, u i x t * timePartial (d i) x t)) =
      (∫ x in Ω, ∑ i : ι, u i x 0 * d i x 0) +
        ∫ x in Ω, ∫ t in (0 : ℝ)..T, ∑ i : ι, timePartial (u i) x t * d i x t := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hsp : (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(∑ i : ι, u i x t * timePartial (d i) x t)) =
      ∑ i : ι, ∫ x in Ω, ∫ t in (0 : ℝ)..T, -(u i x t * timePartial (d i) x t) := by
    rw [integral_spaceTime_sum_univ hΩb hΩm hT fun i ↦
      continuous_uncurry_of_prod (f := fun x t ↦ -(u i x t * timePartial (d i) x t))
        ((hu i).continuous.mul (continuous_uncurry_timePartial (hd i))).neg]
    exact setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
      simp only [Finset.sum_neg_distrib]
  rw [hsp]
  simp_rw [integral_neg_mul_timePartial hΩb hΩm hT (hu _) (hd _) (hdT _), Finset.sum_add_distrib]
  have hii : (∑ i : ι, ∫ x in Ω, u i x 0 * d i x 0) =
      ∫ x in Ω, ∑ i : ι, u i x 0 * d i x 0 :=
    (integrableOn_and_setIntegral_sum_univ fun i ↦
      integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
        ((contDiff_spaceSlice (hu i) 0).continuous.mul
          (contDiff_spaceSlice (hd i) 0).continuous)).2.symm
  have hir := integral_spaceTime_sum_univ hΩb hΩm hT fun i ↦
    continuous_uncurry_of_prod (f := fun x t ↦ timePartial (u i) x t * d i x t)
      ((continuous_uncurry_timePartial (hu i)).mul (hd i).continuous)
  rw [hii, hir]

private def riBulkELIntegrand {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalField M) (δD : RateIndependentDualField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) +
    (∑ i : Fin 3, ∑ j : Fin 3, riPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
    (∑ α : Fin M, riHardeningResidual law U x t α * δD.CapGamma x t α) +
    (∑ i : Fin 3, ∑ j : Fin 3, riDeformationGradResidual U x t i j * δD.Phi x t i j) +
    (∑ α : Fin M,
      ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
        (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
        (U.r x t α - U.p x t α ^ 2) * δD.nu x t α))

private lemma riBulkELIntegrand_eq {M : ℕ} (law : RateIndependentConstitutiveLaw M)
    (U : RateIndependentPrimalField M) (δD : RateIndependentDualField M)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    riBulkELIntegrand law U δD x t =
      (∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) +
        (∑ i : Fin 3, ∑ j : Fin 3, riPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
        (∑ α : Fin M, riHardeningResidual law U x t α * δD.CapGamma x t α) +
        (∑ i : Fin 3, ∑ j : Fin 3, riDeformationGradResidual U x t i j * δD.Phi x t i j) +
        (∑ α : Fin M,
          ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
            (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
            (U.r x t α - U.p x t α ^ 2) * δD.nu x t α)) := by rfl

private lemma riBulkELIntegrand_eq_zero_of_primal {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    {T : ℝ} {law : RateIndependentConstitutiveLaw M} {bc : RateIndependentSideConditions M}
    {U : RateIndependentPrimalField M}
    (hsol : IsRateIndependentPrimalSolution Ω bdryTraction bdryDisp DΩ T law bc U)
    (δD : RateIndependentDualField M) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    riBulkELIntegrand law U δD x t = 0 := by
  obtain ⟨heq, hflow, hhard, hcompat, hYs, hrY, hrp, -⟩ :=
    (isRateIndependentPrimalSolution_iff Ω bdryTraction bdryDisp DΩ T law bc U).mp hsol
  simp only [riBulkELIntegrand]
  have s1 : (∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [heq x hx t ht i, zero_mul]
  have s2 : (∑ i : Fin 3, ∑ j : Fin 3,
      riPlasticFlowResidual law U x t i j * δD.Pi x t i j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hflow x hx t ht i j, zero_mul]
  have s3 : (∑ α : Fin M, riHardeningResidual law U x t α * δD.CapGamma x t α) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by rw [hhard x hx t ht α, zero_mul]
  have s4 : (∑ i : Fin 3, ∑ j : Fin 3,
      riDeformationGradResidual U x t i j * δD.Phi x t i j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hcompat x hx t ht i j, zero_mul]
  have s5 : (∑ α : Fin M,
      ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
        (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
        (U.r x t α - U.p x t α ^ 2) * δD.nu x t α)) = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by
      rw [hYs x hx t ht α, hrY x hx t ht α, hrp x hx t ht α]; norm_num
  rw [s1, s2, s3, s4, s5]; norm_num

/-- Space-time integration-by-parts identity for the rate-independent dual first variation:
under `RateIndependentRegularity` and `IsRateIndependentAdmissibleVariation`,
`rateIndependentFirstVariation` equals the sum of the bulk residuals over $\Omega \times (0, T)$,
the natural traction and displacement boundary residuals over $\partial\Omega_{\bar{t}} \times
(0, T)$ and $\partial\Omega_y \times (0, T)$, and the initial-condition residuals for $P$ and
$g$ over $\Omega$. -/
theorem rateIndependentFirstVariation_eq_eulerLagrange {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 ≤ T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (δD : RateIndependentDualField M)
    (hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD) :
    rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ((∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) +
          (∑ i : Fin 3, ∑ j : Fin 3, riPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
          (∑ α : Fin M, riHardeningResidual law U x t α * δD.CapGamma x t α) +
          (∑ i : Fin 3, ∑ j : Fin 3, riDeformationGradResidual U x t i j * δD.Phi x t i j) +
          (∑ α : Fin M,
            ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
              (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
              (U.r x t α - U.p x t α ^ 2) * δD.nu x t α)))) +
      (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, (-riTractionBdryResidual DΩ law bc U x t i) * δD.gamma x t i)
          ∂DΩ.boundaryMeasure) +
      (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3,
          (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure) +
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) +
      (∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) := by
  simp_rw [← riBulkELIntegrand_eq]
  obtain ⟨hN_c1, hY_cont, hh_cont, hy_c1, hF_c1, hP_c1, hg_c1, hr_cont, hs_cont, hp_cont,
    htbar_cont, hyb_cont, hP0_cont, hg0_cont⟩ := (rateIndependentRegularity_iff law bc U).mp hreg
  obtain ⟨hgam_c1, hPhi_c1, hPi_c1, hGam_c1, hmu_cont, hrho_cont, hnu_cont,
    hgam_bdry, hPhi_bdry, hPi_T, hGam_T⟩ :=
    (isRateIndependentAdmissibleVariation_iff Ω bdryTraction bdryDisp T δD).mp hadm
  have hN_ij_c1 : ∀ i j : Fin 3,
      ContDiff ℝ 1 (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t) i j) := fun i j ↦
    (contDiff_matElem i j).comp hN_c1
  have hgam_i_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δD.gamma x t i) := fun i ↦
    (contDiff_euclidElem i).comp hgam_c1
  have hPhi_ij_c1 : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δD.Phi x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hPhi_c1
  have hPi_ij_c1 : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δD.Pi x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hPi_c1
  have hGam_a_c1 : ∀ α : Fin M, ContDiff ℝ 1 (uncurry fun x t ↦ δD.CapGamma x t α) := fun α ↦
    (contDiff_euclidElem α).comp hGam_c1
  have hy_i_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.y x t i) := fun i ↦
    (contDiff_euclidElem i).comp hy_c1
  have hP_ij_c1 : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.P x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hP_c1
  have hg_a_c1 : ∀ α : Fin M, ContDiff ℝ 1 (uncurry fun x t ↦ U.g x t α) := fun α ↦
    (contDiff_euclidElem α).comp hg_c1
  let A1 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, ∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j *
      spatialPartial j (fun z ↦ δD.gamma z t i) x)
  let A2 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, ∑ j : Fin 3, U.P x t i j * timePartial (fun z s ↦ δD.Pi z s i j) x t)
  let A3 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, ∑ j : Fin 3, δD.Pi x t i j *
      ∑ α : Fin M, U.r x t α * law.slipDir α i * ∑ k : Fin 3, law.slipNormal α k * U.P x t k j)
  let A4 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, U.y x t i * ∑ j : Fin 3, spatialPartial j (fun z ↦ δD.Phi z t i j) x)
  let A5 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, ∑ j : Fin 3, δD.Phi x t i j * U.F x t i j)
  let A6 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ α : Fin M, U.g x t α * timePartial (fun z s ↦ δD.CapGamma z s α) x t)
  let A7 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ α : Fin M, ∑ β : Fin M, δD.CapGamma x t α * law.hardening α β (U.g x t) * U.r x t β)
  let A8 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ α : Fin M,
      (δD.rho x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) +
        δD.rho x t α * U.s x t α ^ 2 +
        U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) * δD.mu x t α +
        U.r x t α * δD.nu x t α - δD.nu x t α * U.p x t α ^ 2)
  have hcA1 : Continuous (uncurry A1) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      (hN_ij_c1 i j).continuous.mul (continuous_uncurry_spatialPartial (hgam_i_c1 i) j))
  have hcA2 : Continuous (uncurry A2) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      (hP_ij_c1 i j).continuous.mul (continuous_uncurry_timePartial (hPi_ij_c1 i j)))
  have hcA3 : Continuous (uncurry A3) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ (hPi_ij_c1 i j).continuous.mul
      (continuous_finsetSum _ fun α _ ↦
        (((contDiff_euclidElem α).continuous.comp hr_cont).mul continuous_const).mul
          (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hP_ij_c1 k j).continuous)))
  have hcA4 : Continuous (uncurry A4) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    (hy_i_c1 i).continuous.mul
      (continuous_finsetSum _ fun j _ ↦ continuous_uncurry_spatialPartial (hPhi_ij_c1 i j) j))
  have hcA5 : Continuous (uncurry A5) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      (hPhi_ij_c1 i j).continuous.mul ((contDiff_matElem i j).continuous.comp hF_c1.continuous))
  have hcA6 : Continuous (uncurry A6) := Continuous.neg (continuous_finsetSum _ fun α _ ↦
    (hg_a_c1 α).continuous.mul (continuous_uncurry_timePartial (hGam_a_c1 α)))
  have hcA7 : Continuous (uncurry A7) := Continuous.neg (continuous_finsetSum _ fun α _ ↦
    continuous_finsetSum _ fun β _ ↦ ((hGam_a_c1 α).continuous.mul (hh_cont α β)).mul
      ((contDiff_euclidElem β).continuous.comp hr_cont))
  have hcA8 : Continuous (uncurry A8) := continuous_finsetSum _ fun α _ ↦
    ((((((contDiff_euclidElem α).continuous.comp hrho_cont).mul (hY_cont α)).add
      (((contDiff_euclidElem α).continuous.comp hrho_cont).mul
        (((contDiff_euclidElem α).continuous.comp hs_cont).pow 2))).add
      ((((contDiff_euclidElem α).continuous.comp hr_cont).mul (hY_cont α)).mul
        ((contDiff_euclidElem α).continuous.comp hmu_cont))).add
      (((contDiff_euclidElem α).continuous.comp hr_cont).mul
        ((contDiff_euclidElem α).continuous.comp hnu_cont))).sub
      (((contDiff_euclidElem α).continuous.comp hnu_cont).mul
        (((contDiff_euclidElem α).continuous.comp hp_cont).pow 2))
  have hbulk_split := (integral_spaceTime_add8
    (g := fun x t ↦ rateIndependentJetPairing law (U.atPoint x t) (rateIndependentDualJetAt δD x t))
    hΩb hΩm hT hcA1 hcA2 hcA3 hcA4 hcA5 hcA6 hcA7 hcA8 fun x t ↦ by
      simp only [rateIndependentJetPairing_apply, rateIndependentDualJetAt_apply,
        RateIndependentPrimalField.atPoint_apply, Matrix.of_apply,
        A1, A2, A3, A4, A5, A6, A7, A8]; ring).symm
  have hibp_gam : (∫ x in Ω, ∫ t in (0 : ℝ)..T, A1 x t) =
      -(∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
          δD.gamma x t i) ∂DΩ.boundaryMeasure) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i) := by
    refine Eq.trans (integral_neg_sum2_mul_spatialPartial hDΩ hΩb hΩm hbt hbtm hT hN_ij_c1
      (fun i _ ↦ hgam_i_c1 i) fun i _ x hxf hxb t ht ↦ by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (hgam_bdry x hxf hxb t ht)) ?_
    congr 1
    · congr 1; refine setIntegral_congr_fun hbtm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦
        Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · refine setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦
        Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [riEquilibriumResidual_apply, Finset.sum_mul]
  have hibp_Phi : (∫ x in Ω, ∫ t in (0 : ℝ)..T, A4 x t) =
      -(∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, U.y x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, spatialPartial j (fun z ↦ U.y z t i) x * δD.Phi x t i j) := by
    have hsp4 : (∫ x in Ω, ∫ t in (0 : ℝ)..T, A4 x t) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          -(∑ i : Fin 3, ∑ j : Fin 3, U.y x t i * spatialPartial j (fun z ↦ δD.Phi z t i j) x) :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        simp only [A4, Finset.mul_sum]
    rw [hsp4]
    exact integral_neg_sum2_mul_spatialPartial hDΩ hΩb hΩm hbd hbdm hT (fun i _ ↦ hy_i_c1 i)
      hPhi_ij_c1 fun i j x hxf hxb t ht ↦ by
        simpa using congrArg (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) (hPhi_bdry x hxf hxb t ht)
  have hibp_Pi : (∫ x in Ω, ∫ t in (0 : ℝ)..T, A2 x t) =
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, U.P x 0 i j * δD.Pi x 0 i j) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, timePartial (fun z s ↦ U.P z s i j) x t * δD.Pi x t i j) := by
    simpa only [A2, Fintype.sum_prod_type] using
      integral_neg_sum_mul_timePartial (ι := Fin 3 × Fin 3) hΩb hΩm hT
        (fun ij ↦ hP_ij_c1 ij.1 ij.2) (fun ij ↦ hPi_ij_c1 ij.1 ij.2)
        (fun ij x hx ↦ congrArg (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q ij.1 ij.2) (hPi_T x hx))
  have hibp_Gam : (∫ x in Ω, ∫ t in (0 : ℝ)..T, A6 x t) =
      (∫ x in Ω, ∑ α : Fin M, U.g x 0 α * δD.CapGamma x 0 α) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ α : Fin M, timePartial (fun z s ↦ U.g z s α) x t * δD.CapGamma x t α) :=
    integral_neg_sum_mul_timePartial hΩb hΩm hT hg_a_c1 hGam_a_c1
      (fun α x hx ↦ congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v α) (hGam_T x hx))
  let B_eq : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, riEquilibriumResidual law U x t i * δD.gamma x t i
  let B_dy : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, ∑ j : Fin 3, spatialPartial j (fun z ↦ U.y z t i) x * δD.Phi x t i j
  let B_dtP : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, ∑ j : Fin 3, timePartial (fun z s ↦ U.P z s i j) x t * δD.Pi x t i j
  let B_dtg : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ α : Fin M, timePartial (fun z s ↦ U.g z s α) x t * δD.CapGamma x t α
  have hBeq_eq : uncurry B_eq = fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      ∑ i : Fin 3, (∑ j : Fin 3, spatialPartial j
        (fun z ↦ law.stressN (U.F z p.2) (U.P z p.2) i j) p.1) * (δD.gamma p.1 p.2).ofLp i := by
    ext ⟨x, t⟩; simp [B_eq, riEquilibriumResidual_apply]
  have hcBeq : Continuous (uncurry B_eq) := by
    rw [hBeq_eq]
    exact continuous_finsetSum _ fun i _ ↦ Continuous.mul
      (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ ∑ j : Fin 3,
        spatialPartial j (fun z ↦ law.stressN (U.F z p.2) (U.P z p.2) i j) p.1)
      (g := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (δD.gamma p.1 p.2).ofLp i)
      (continuous_finsetSum _ fun j _ ↦ continuous_uncurry_spatialPartial (hN_ij_c1 i j) j)
      (hgam_i_c1 i).continuous
  have hcBdy : Continuous (uncurry B_dy) :=
    continuous_uncurry_of_prod (f := B_dy)
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_uncurry_spatialPartial (hy_i_c1 i) j).mul (hPhi_ij_c1 i j).continuous)
  have hcBdtP : Continuous (uncurry B_dtP) :=
    continuous_uncurry_of_prod (f := B_dtP)
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (continuous_uncurry_timePartial (hP_ij_c1 i j)).mul (hPi_ij_c1 i j).continuous)
  have hcBdtg : Continuous (uncurry B_dtg) :=
    continuous_uncurry_of_prod (f := B_dtg)
      (continuous_finsetSum _ fun α _ ↦
        (continuous_uncurry_timePartial (hg_a_c1 α)).mul (hGam_a_c1 α).continuous)
  have hbulk_comb :=
    integral_spaceTime_add8 (g := riBulkELIntegrand law U δD)
      hΩb hΩm hT hcBeq hcBdtP hcA3 hcBdtg hcA7 hcBdy hcA5 hcA8
    fun x t ↦ by
      have h3 : A3 x t =
          -(∑ i : Fin 3, ∑ j : Fin 3, (∑ α : Fin M, U.r x t α * law.slipDir α i *
            ∑ k : Fin 3, law.slipNormal α k * U.P x t k j) * δD.Pi x t i j) := by
        simp only [A3]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h7 : A7 x t =
          -(∑ α : Fin M, (∑ β : Fin M, law.hardening α β (U.g x t) * U.r x t β) *
            δD.CapGamma x t α) := by
        simp only [A7]; congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ ↦ by ring
      have h5 : A5 x t = -(∑ i : Fin 3, ∑ j : Fin 3, U.F x t i j * δD.Phi x t i j) := by
        simp only [A5]; congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have h8 : A8 x t = ∑ α : Fin M,
          ((law.yieldFunc α (U.F x t) (U.P x t) (U.g x t) + U.s x t α ^ 2) * δD.rho x t α +
            (U.r x t α * law.yieldFunc α (U.F x t) (U.P x t) (U.g x t)) * δD.mu x t α +
            (U.r x t α - U.p x t α ^ 2) * δD.nu x t α) := by
        simp only [A8]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h3, h7, h5, h8]
      simp only [riBulkELIntegrand, B_eq, B_dtP, B_dtg, B_dy,
        riPlasticFlowResidual_apply, riHardeningResidual_apply, riDeformationGradResidual_apply,
        sub_mul, Finset.sum_sub_distrib]
      ring
  have hbt_intN :
      IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
        (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
          δD.gamma x t i) bdryTraction DΩ.boundaryMeasure ∧
      ∀ x, IntervalIntegrable (fun t ↦ ∑ i : Fin 3,
        (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
          δD.gamma x t i) volume 0 T := by
    have hsum := (boundary_spaceTime_sum_univ_of_int hbtm fun i : Fin 3 ↦
      (boundary_spaceTime_sum_univ_of_int hbtm fun j : Fin 3 ↦
        integrableOn_boundary_normal_mul hDΩ hΩb hbt hbtm hT j
          (continuous_uncurry_of_prod
            (f := fun x t ↦ law.stressN (U.F x t) (U.P x t) i j * δD.gamma x t i)
            (Continuous.mul
              (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
                law.stressN (U.F p.1 p.2) (U.P p.1 p.2) i j)
              (g := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (δD.gamma p.1 p.2).ofLp i)
              (hN_ij_c1 i j).continuous (hgam_i_c1 i).continuous))).1).1
    have heq : ∀ x t, (∑ i : Fin 3, ∑ j : Fin 3,
          law.stressN (U.F x t) (U.P x t) i j * δD.gamma x t i * DΩ.outwardNormal x j) =
        ∑ i : Fin 3, (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
          δD.gamma x t i := fun x t ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine ⟨hsum.1.congr_fun (fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ heq x t) hbtm,
      fun x ↦ (hsum.2 x).congr (fun t _ ↦ heq x t)⟩
  have hbt_comb := boundary_spaceTime_sub_of_int
    (f := fun x t ↦ ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i)
    (g := fun x t ↦ ∑ i : Fin 3,
      (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) * δD.gamma x t i)
    (h := fun x t ↦ ∑ i : Fin 3, (-riTractionBdryResidual DΩ law bc U x t i) * δD.gamma x t i)
    hbtm
    (integrableOn_boundary_cont hDΩ hΩb hbt hbtm hT
      (continuous_uncurry_of_prod
        (f := fun x t ↦ ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i)
        (continuous_finsetSum _ fun i _ ↦
          ((contDiff_euclidElem i).continuous.comp htbar_cont).mul (hgam_i_c1 i).continuous)))
    hbt_intN (fun x t ↦ by
      simp only [riTractionBdryResidual_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hbd_comb := boundary_spaceTime_sub_of_int
    (f := fun x t ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
    (g := fun x t ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      U.y x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
    (h := fun x t ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j) hbdm
    (boundary_spaceTime_sum_univ_of_int hbdm fun i : Fin 3 ↦
      (boundary_spaceTime_sum_univ_of_int hbdm fun j : Fin 3 ↦
        integrableOn_boundary_normal_mul hDΩ hΩb hbd hbdm hT j
          (continuous_uncurry_of_prod
            (f := fun x t ↦ bc.yBdry x t i * δD.Phi x t i j)
            (Continuous.mul
              (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (bc.yBdry p.1 p.2).ofLp i)
              (g := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ δD.Phi p.1 p.2 i j)
              ((contDiff_euclidElem i).continuous.comp hyb_cont)
              (hPhi_ij_c1 i j).continuous))).1).1
    (boundary_spaceTime_sum_univ_of_int hbdm fun i : Fin 3 ↦
      (boundary_spaceTime_sum_univ_of_int hbdm fun j : Fin 3 ↦
        integrableOn_boundary_normal_mul hDΩ hΩb hbd hbdm hT j
          (continuous_uncurry_of_prod
            (f := fun x t ↦ U.y x t i * δD.Phi x t i j)
            (Continuous.mul
              (f := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ (U.y p.1 p.2).ofLp i)
              (g := fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ δD.Phi p.1 p.2 i j)
              (hy_i_c1 i).continuous (hPhi_ij_c1 i j).continuous))).1).1
    (fun x t ↦ by
      simp only [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
  have hP0_comb := space_setIntegral_sub hΩb hΩm
    (f := fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, U.P x 0 i j * δD.Pi x 0 i j)
    (g := fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j)
    (h := fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j)
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (contDiff_spaceSlice (hP_ij_c1 i j) 0).continuous.mul
        (contDiff_spaceSlice (hPi_ij_c1 i j) 0).continuous)
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((contDiff_matElem i j).continuous.comp hP0_cont).mul
        (contDiff_spaceSlice (hPi_ij_c1 i j) 0).continuous)
    (fun x ↦ by
      simp_rw [← Finset.sum_sub_distrib, sub_mul])
  have hg0_comb := space_setIntegral_sub hΩb hΩm
    (f := fun x ↦ ∑ α : Fin M, U.g x 0 α * δD.CapGamma x 0 α)
    (g := fun x ↦ ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α)
    (h := fun x ↦ ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α)
    (continuous_finsetSum _ fun α _ ↦
      (contDiff_spaceSlice (hg_a_c1 α) 0).continuous.mul
        (contDiff_spaceSlice (hGam_a_c1 α) 0).continuous)
    (continuous_finsetSum _ fun α _ ↦
      ((contDiff_euclidElem α).continuous.comp hg0_cont).mul
        (contDiff_spaceSlice (hGam_a_c1 α) 0).continuous)
    (fun x ↦ by
      simp_rw [← Finset.sum_sub_distrib, sub_mul])
  rw [rateIndependentFirstVariation_apply, hbulk_split, hibp_gam, hibp_Phi, hibp_Pi, hibp_Gam]
  dsimp only [B_eq, B_dy, B_dtP, B_dtg] at hbulk_comb
  have hbulk_eq : (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_eq x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dtP x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A3 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dtg x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A7 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dy x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A5 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A8 x t) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, riBulkELIntegrand law U δD x t := by
    simpa only [B_eq, B_dy, B_dtP, B_dtg] using hbulk_comb
  calc
    (-(∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
            δD.gamma x t i) ∂DΩ.boundaryMeasure) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_eq x t)) +
      ((∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, U.P x 0 i j * δD.Pi x 0 i j) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dtP x t)) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A3 x t) +
      (-(∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, U.y x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dy x t)) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A5 x t) +
      ((∫ x in Ω, ∑ α : Fin M, U.g x 0 α * δD.CapGamma x 0 α) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dtg x t)) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A7 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A8 x t) -
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) +
      (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i) ∂DΩ.boundaryMeasure) +
      (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure) -
      (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α)
      = ((∫ x in Ω, ∫ t in (0 : ℝ)..T, B_eq x t) +
          (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dtP x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A3 x t) +
          (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dtg x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A7 x t) +
          (∫ x in Ω, ∫ t in (0 : ℝ)..T, B_dy x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A5 x t) +
          (∫ x in Ω, ∫ t in (0 : ℝ)..T, A8 x t)) +
        ((∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i) ∂DΩ.boundaryMeasure) -
          (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
            ∑ i : Fin 3, (∑ j : Fin 3,
              law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
              δD.gamma x t i) ∂DΩ.boundaryMeasure)) +
        ((∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) -
          (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
            ∑ i : Fin 3, ∑ j : Fin 3, U.y x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
              ∂DΩ.boundaryMeasure)) +
        ((∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, U.P x 0 i j * δD.Pi x 0 i j) -
          (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j)) +
        ((∫ x in Ω, ∑ α : Fin M, U.g x 0 α * δD.CapGamma x 0 α) -
          (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α)) := by ring
    _ = (∫ x in Ω, ∫ t in (0 : ℝ)..T, riBulkELIntegrand law U δD x t) +
        (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, (-riTractionBdryResidual DΩ law bc U x t i) * δD.gamma x t i)
            ∂DΩ.boundaryMeasure) +
        (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3,
            (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) +
        (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) +
        (∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) := by
      rw [hbulk_eq, hbt_comb, hbd_comb, hP0_comb, hg0_comb]

/-- Variational soundness: if a regular primal field `U` is a strong solution of the
rate-independent plasticity IBVP (`IsRateIndependentPrimalSolution`), then
`rateIndependentFirstVariation` vanishes for every admissible variation `δD`. -/
theorem rateIndependentFirstVariation_eq_zero_of_primalSolution {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 ≤ T) (law : RateIndependentConstitutiveLaw M)
    (bc : RateIndependentSideConditions M) (U : RateIndependentPrimalField M)
    (hreg : RateIndependentRegularity law bc U)
    (hsol : IsRateIndependentPrimalSolution Ω bdryTraction bdryDisp DΩ T law bc U)
    (δD : RateIndependentDualField M)
    (hadm : IsRateIndependentAdmissibleVariation Ω bdryTraction bdryDisp T δD) :
    rateIndependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0 := by
  rw [rateIndependentFirstVariation_eq_eulerLagrange hDΩ hΩb hΩm hbt hbtm hbd hbdm hT law bc U
    hreg δD hadm]
  simp_rw [← riBulkELIntegrand_eq]
  obtain ⟨-, -, -, -, -, -, -, htr, hyd, hP0, hg0, -⟩ :=
    (isRateIndependentPrimalSolution_iff Ω bdryTraction bdryDisp DΩ T law bc U).mp hsol
  rw [setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        intervalIntegral_eq_zero_of_forall_Ioo hT fun t ht ↦
          riBulkELIntegrand_eq_zero_of_primal hsol δD hx ht,
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        intervalIntegral_eq_zero_of_forall_Ioo hT fun t ht ↦
          Finset.sum_eq_zero fun i _ ↦ by rw [htr x hx t ht i, neg_zero, zero_mul],
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        intervalIntegral_eq_zero_of_forall_Ioo hT fun t ht ↦
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [hyd x hx t ht i, sub_self, zero_mul, zero_mul],
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hP0 x hx i j, sub_self, zero_mul],
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        Finset.sum_eq_zero fun α _ ↦ by rw [hg0 x hx α, sub_self, zero_mul]]
  norm_num

end DualEulerLagrange

end Papers.arxiv_2310_03201
