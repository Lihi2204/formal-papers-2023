module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.RateDependentPlasticityRecovery
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Space-Time Integration by Parts and Soundness for Rate-Dependent Plasticity

This module formalizes the space-time integration-by-parts identity for
`rateDependentFirstVariation` and forward variational soundness for regular strong primal
solutions in Section 4 of Amit Acharya, *A Hidden Convexity in Continuum Mechanics, with
application to classical, continuous-time, rate-(in)dependent plasticity* (`arXiv:2310.03201v3`),
under standard Lean axioms. Converse variational recovery and $D = 0$ dual existence continue in
`Papers.arxiv_2310_03201.RateDependentPlasticityConverse2`.

## Main declarations

- `Papers.arxiv_2310_03201.rateDependentFirstVariation_eq_eulerLagrange`: space-time integration
  by parts identity matching all five interior equations, traction/displacement boundary conditions,
  and all four initial conditions.
- `Papers.arxiv_2310_03201.rateDependentFirstVariation_eq_zero_of_primalSolution`: vanishing of
  `rateDependentFirstVariation` for regular strong primal solutions.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 4 (,
  lines 351–363).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

section SoundnessAndIBP

private lemma single_ofLp_apply {m : ℕ} (k j : Fin m) (c : ℝ) :
    (c • EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then c else 0 := by
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hs : (EuclideanSpace.single k (1 : ℝ)).ofLp j = if j = k then (1 : ℝ) else 0 :=
    Pi.single_apply k (1 : ℝ) j
  rw [hs]; split_ifs <;> ring

private lemma sum_smul_single_apply {m : ℕ} (c : Fin m → ℝ) (j : Fin m) :
    (∑ k : Fin m, c k • EuclideanSpace.single k (1 : ℝ)).ofLp j = c j := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]; simp_rw [single_ofLp_apply]; simp

private lemma intervalIntegral_eq_zero_of_forall_Ioo {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Ioo 0 T, f t = 0) : (∫ t in (0 : ℝ)..T, f t) = 0 := by
  rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_eq_zero_of_forall_eq_zero hf

private lemma intervalIntegral_sum_univ {ι : Type*} [Fintype ι] {T : ℝ}
    {f : ι → ℝ → ℝ} (hf : ∀ i, IntervalIntegrable (f i) volume 0 T) :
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
  exact (hgen Finset.univ fun i _ ↦ hf i).2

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
  refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
  exact (intervalIntegral.integral_add (hif.2 x) (hig.2 x)).symm

private lemma integrableOn_boundary_interval
    {Ω s : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω)
    (hs : s ⊆ frontier Ω) (hsm : MeasurableSet s) {T : ℝ} (hT : 0 ≤ T)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)} (hg : Continuous (uncurry g)) :
    IntegrableOn
      (fun x ↦ ∫ t in (0 : ℝ)..T, ⟪g x t, DΩ.outwardNormal x⟫_ℝ) s DΩ.boundaryMeasure := by
  have : IsFiniteMeasure DΩ.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.1
  have hmeasN := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.1
  have hnormN := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.2.1
  have hK : IsCompact (closure (frontier Ω) ×ˢ Icc 0 T) :=
    (hΩb.closure.subset frontier_subset_closure).isCompact_closure.prod isCompact_Icc
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have : IsFiniteMeasure (DΩ.boundaryMeasure.restrict s) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  have hprod : Integrable (uncurry fun x t ↦ ⟪g x t, DΩ.outwardNormal x⟫_ℝ)
      ((DΩ.boundaryMeasure.restrict s).prod (volume.restrict (Ioc 0 T))) := by
    refine (integrable_const |Cg|).mono' ((continuous_inner.measurable.comp
      (hg.measurable.prodMk (hmeasN.comp measurable_fst))).aestronglyMeasurable) ?_
    have hmem : ∀ᵐ p ∂((DΩ.boundaryMeasure.restrict s).prod (volume.restrict (Ioc 0 T))),
        p ∈ s ×ˢ Ioc 0 T := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (hsm.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    have hpf : p.1 ∈ frontier Ω := hs hp.1
    change |⟪g p.1 p.2, DΩ.outwardNormal p.1⟫_ℝ| ≤ |Cg|
    calc |⟪g p.1 p.2, DΩ.outwardNormal p.1⟫_ℝ|
        ≤ ‖g p.1 p.2‖ * ‖DΩ.outwardNormal p.1‖ := abs_real_inner_le_norm _ _
      _ = ‖g p.1 p.2‖ := by rw [hnormN p.1 hpf, mul_one]
      _ ≤ Cg := hCg p ⟨subset_closure hpf, Ioc_subset_Icc_self hp.2⟩
      _ ≤ |Cg| := le_abs_self Cg
  simpa [IntegrableOn, intervalIntegral.integral_of_le hT, uncurry] using hprod.integral_prod_left

private lemma contDiff_matElem (i j : Fin 3) :
    ContDiff ℝ 1 (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) := by
  have heq : (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) =
      frobInnerCLM (Matrix.single i j (1 : ℝ)) := by
    ext Q; rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hr.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [heq]; exact (frobInnerCLM (Matrix.single i j (1 : ℝ))).contDiff

private lemma continuous_matElem (i j : Fin 3) :
    Continuous (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Q i j) :=
  (contDiff_matElem i j).continuous

private lemma setIntegral_sub_of_continuous
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ x in Ω, f x) - (∫ x in Ω, g x) = ∫ x in Ω, (f x - g x) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  exact (integral_sub (integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol hf)
    (integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol hg)).symm

private lemma ibp_time_euclid {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T)
    {u δw : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hu : ContDiff ℝ 1 (uncurry u)) (hδw : ContDiff ℝ 1 (uncurry δw))
    (hδwT : ∀ x ∈ Ω, ∀ i : Fin m, δw x T i = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin m, u x t i * timePartial (fun z s ↦ δw z s i) x t)) =
      (∫ x in Ω, ∑ i : Fin m, u x 0 i * δw x 0 i) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin m, timePartial (fun z s ↦ u z s i) x t * δw x t i) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hu_i : ∀ i : Fin m, ContDiff ℝ 1 (uncurry fun x t ↦ u x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp hu
  have hδ_i : ∀ i : Fin m, ContDiff ℝ 1 (uncurry fun x t ↦ δw x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp hδw
  have hct1 : ∀ i : Fin m, Continuous (uncurry fun x t ↦
      -(u x t i * timePartial (fun z s ↦ δw z s i) x t)) := fun i ↦
    ((hu_i i).continuous.mul (continuous_uncurry_timePartial (hδ_i i))).neg
  have hct2 : ∀ i : Fin m, Continuous (uncurry fun x t ↦
      timePartial (fun z s ↦ u z s i) x t * δw x t i) := fun i ↦
    (continuous_uncurry_timePartial (hu_i i)).mul (hδ_i i).continuous
  have hlhs : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin m, u x t i * timePartial (fun z s ↦ δw z s i) x t)) =
      ∑ i : Fin m, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(u x t i * timePartial (fun z s ↦ δw z s i) x t) := by
    simp_rw [← Finset.sum_neg_distrib]
    rw [setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct1 i)).2 x]
    exact (integrableOn_and_setIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct1 i)).1).2
  have hi_ibp : ∀ i : Fin m,
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(u x t i * timePartial (fun z s ↦ δw z s i) x t)) =
      (∫ x in Ω, u x 0 i * δw x 0 i) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, timePartial (fun z s ↦ u z s i) x t * δw x t i) := fun i ↦
    integral_neg_mul_timePartial hΩb hΩm hT (hu_i i) (hδ_i i) (fun x hx ↦ hδwT x hx i)
  have hii : ∀ i : Fin m, IntegrableOn (fun x ↦ u x 0 i * δw x 0 i) Ω volume := fun i ↦
    integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
      ((contDiff_spaceSlice (hu_i i) 0).continuous.mul (contDiff_spaceSlice (hδ_i i) 0).continuous)
  have hii_eq : (∑ i : Fin m, ∫ x in Ω, u x 0 i * δw x 0 i) =
      ∫ x in Ω, ∑ i : Fin m, u x 0 i * δw x 0 i :=
    (integrableOn_and_setIntegral_sum_univ hii).2.symm
  have hir_eq : (∑ i : Fin m, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        timePartial (fun z s ↦ u z s i) x t * δw x t i) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin m, timePartial (fun z s ↦ u z s i) x t * δw x t i := by
    rw [← (integrableOn_and_setIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct2 i)).1).2]
    exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct2 i)).2 x).symm
  rw [hlhs]; simp_rw [hi_ibp, Finset.sum_add_distrib, hii_eq, hir_eq]

private lemma ibp_time_matrix
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T)
    {P δPi : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hP : ContDiff ℝ 1 (uncurry P)) (hδPi : ContDiff ℝ 1 (uncurry δPi))
    (hδPiT : ∀ x ∈ Ω, ∀ i j : Fin 3, δPi x T i j = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin 3, ∑ j : Fin 3, P x t i j * timePartial (fun z s ↦ δPi z s i j) x t)) =
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, P x 0 i j * δPi x 0 i j) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, timePartial (fun z s ↦ P z s i j) x t * δPi x t i j) := by
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hP_ij : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ P x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hP
  have hδ_ij : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δPi x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hδPi
  have hct1 : ∀ i j : Fin 3, Continuous (uncurry fun x t ↦
      -(P x t i j * timePartial (fun z s ↦ δPi z s i j) x t)) := fun i j ↦
    ((hP_ij i j).continuous.mul (continuous_uncurry_timePartial (hδ_ij i j))).neg
  have hct2 : ∀ i j : Fin 3, Continuous (uncurry fun x t ↦
      timePartial (fun z s ↦ P z s i j) x t * δPi x t i j) := fun i j ↦
    (continuous_uncurry_timePartial (hP_ij i j)).mul (hδ_ij i j).continuous
  have hct1_i : ∀ i : Fin 3, Continuous (uncurry fun x t ↦
      ∑ j : Fin 3, -(P x t i j * timePartial (fun z s ↦ δPi z s i j) x t)) := fun i ↦
    continuous_finsetSum _ fun j _ ↦ hct1 i j
  have hct2_i : ∀ i : Fin 3, Continuous (uncurry fun x t ↦
      ∑ j : Fin 3, timePartial (fun z s ↦ P z s i j) x t * δPi x t i j) := fun i ↦
    continuous_finsetSum _ fun j _ ↦ hct2 i j
  have hlhs : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin 3, ∑ j : Fin 3, P x t i j * timePartial (fun z s ↦ δPi z s i j) x t)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(P x t i j * timePartial (fun z s ↦ δPi z s i j) x t) := by
    have hneg : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          -(∑ i : Fin 3, ∑ j : Fin 3, P x t i j * timePartial (fun z s ↦ δPi z s i j) x t)) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, -(P x t i j * timePartial (fun z s ↦ δPi z s i j) x t) :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        simp only [← Finset.sum_neg_distrib]
    rw [hneg]
    have houter : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, -(P x t i j * timePartial (fun z s ↦ δPi z s i j) x t)) =
        ∑ i : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, -(P x t i j * timePartial (fun z s ↦ δPi z s i j) x t) := by
      rw [setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral_sum_univ fun i ↦
        (integrable_spaceTime_set_interval hΩb hΩm hT (hct1_i i)).2 x]
      exact (integrableOn_and_setIntegral_sum_univ fun i ↦
        (integrable_spaceTime_set_interval hΩb hΩm hT (hct1_i i)).1).2
    rw [houter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral_sum_univ fun j ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct1 i j)).2 x]
    exact (integrableOn_and_setIntegral_sum_univ fun j ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct1 i j)).1).2
  have hij_ibp : ∀ i j : Fin 3,
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(P x t i j * timePartial (fun z s ↦ δPi z s i j) x t)) =
      (∫ x in Ω, P x 0 i j * δPi x 0 i j) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, timePartial (fun z s ↦ P z s i j) x t * δPi x t i j) :=
    fun i j ↦ integral_neg_mul_timePartial hΩb hΩm hT (hP_ij i j) (hδ_ij i j)
      (fun x hx ↦ hδPiT x hx i j)
  have hii : ∀ i j : Fin 3, IntegrableOn (fun x ↦ P x 0 i j * δPi x 0 i j) Ω volume := fun i j ↦
    integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
      ((contDiff_spaceSlice (hP_ij i j) 0).continuous.mul
        (contDiff_spaceSlice (hδ_ij i j) 0).continuous)
  have hii_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, P x 0 i j * δPi x 0 i j) =
      ∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, P x 0 i j * δPi x 0 i j := by
    have hinner : ∀ i : Fin 3, (∑ j : Fin 3, ∫ x in Ω, P x 0 i j * δPi x 0 i j) =
        ∫ x in Ω, ∑ j : Fin 3, P x 0 i j * δPi x 0 i j := fun i ↦
      (integrableOn_and_setIntegral_sum_univ fun j ↦ hii i j).2.symm
    simp_rw [hinner]
    exact (integrableOn_and_setIntegral_sum_univ fun i ↦
      (integrableOn_and_setIntegral_sum_univ fun j ↦ hii i j).1).2.symm
  have hir_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        timePartial (fun z s ↦ P z s i j) x t * δPi x t i j) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, timePartial (fun z s ↦ P z s i j) x t * δPi x t i j := by
    have hinner : ∀ i : Fin 3, (∑ j : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          timePartial (fun z s ↦ P z s i j) x t * δPi x t i j) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T, ∑ j : Fin 3,
          timePartial (fun z s ↦ P z s i j) x t * δPi x t i j := fun i ↦ by
      rw [← (integrableOn_and_setIntegral_sum_univ fun j ↦
        (integrable_spaceTime_set_interval hΩb hΩm hT (hct2 i j)).1).2]
      exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral_sum_univ fun j ↦
        (integrable_spaceTime_set_interval hΩb hΩm hT (hct2 i j)).2 x).symm
    simp_rw [hinner]
    rw [← (integrableOn_and_setIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct2_i i)).1).2]
    exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct2_i i)).2 x).symm
  rw [hlhs]; simp_rw [hij_ibp, Finset.sum_add_distrib, hii_eq, hir_eq]

private lemma ibp_space_stress
    {Ω bdryTraction : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    {T : ℝ} (hT : 0 ≤ T)
    {S : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {δγ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ContDiff ℝ 1 (uncurry S)) (hδγ : ContDiff ℝ 1 (uncurry δγ))
    (hδγ_bdry : ∀ x ∈ frontier Ω, x ∉ bdryTraction → ∀ t ∈ Icc 0 T, ∀ i : Fin 3, δγ x t i = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x) =
      (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, (∑ j : Fin 3, S x t i j * DΩ.outwardNormal x j) * δγ x t i)
          ∂DΩ.boundaryMeasure) -
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, (∑ j : Fin 3, spatialPartial j (fun z ↦ S z t i j) x) * δγ x t i) := by
  have hS_ij : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ S x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hS
  have hδ_i : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δγ x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hδγ
  have hct : ∀ i : Fin 3, Continuous (uncurry fun x t ↦
      -(∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x)) := fun i ↦
    Continuous.neg (continuous_finsetSum _ fun j _ ↦
      (hS_ij i j).continuous.mul (continuous_uncurry_spatialPartial (hδ_i i) j))
  have hneg : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin 3, ∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x)) =
      ∑ i : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x) := by
    have h1 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          -(∑ i : Fin 3, ∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x)) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, -(∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x) :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        simp only [← Finset.sum_neg_distrib]
    rw [h1, setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct i)).2 x]
    exact (integrableOn_and_setIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct i)).1).2
  have hi_ibp : ∀ i : Fin 3,
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x)) =
      -(∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        (∑ j : Fin 3, S x t i j * DΩ.outwardNormal x j) * δγ x t i) ∂DΩ.boundaryMeasure) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        (∑ j : Fin 3, spatialPartial j (fun z ↦ S z t i j) x) * δγ x t i) := fun i ↦ by
    let Fi : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x t ↦
      ∑ j : Fin 3, S x t i j • EuclideanSpace.single j (1 : ℝ)
    have hFi_c1 : ContDiff ℝ 1 (uncurry Fi) := ContDiff.sum fun j _ ↦
      (hS_ij i j).smul contDiff_const
    have hFi_app : ∀ x t j, Fi x t j = S x t i j := fun x t j ↦
      sum_smul_single_apply (fun k ↦ S x t i k) j
    have hgg := integral_neg_sum_mul_spatialPartial hDΩ hΩb hΩm hbt hbtm hT hFi_c1 (hδ_i i)
      (fun x hxf hxb t ht ↦ hδγ_bdry x hxf hxb t ht i)
    have h1 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          -(∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x)) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          -(∑ j : Fin 3, Fi x t j * spatialPartial j (fun z ↦ δγ z t i) x) :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        simp only [hFi_app]
    have h2 : (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ⟪Fi x t, DΩ.outwardNormal x⟫_ℝ * δγ x t i) ∂DΩ.boundaryMeasure) =
        ∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          (∑ j : Fin 3, S x t i j * DΩ.outwardNormal x j) * δγ x t i) ∂DΩ.boundaryMeasure :=
      setIntegral_congr_fun hbtm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [star_trivial, hFi_app]; ring
    have h3 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (∑ j : Fin 3, spatialPartial j (fun z ↦ Fi z t j) x) * δγ x t i) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (∑ j : Fin 3, spatialPartial j (fun z ↦ S z t i j) x) * δγ x t i :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        simp only [hFi_app]
    rw [h1, hgg, h2, h3]
  have hib_eq : (∑ i : Fin 3, ∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        (∑ j : Fin 3, S x t i j * DΩ.outwardNormal x j) * δγ x t i) ∂DΩ.boundaryMeasure) =
      ∫ x in bdryTraction, (∫ t in (0 : ℝ)..T, ∑ i : Fin 3,
        (∑ j : Fin 3, S x t i j * DΩ.outwardNormal x j) * δγ x t i) ∂DΩ.boundaryMeasure := by
    have hib : ∀ i : Fin 3, IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T,
        (∑ j : Fin 3, S x t i j * DΩ.outwardNormal x j) * δγ x t i)
        bdryTraction DΩ.boundaryMeasure := fun i ↦ by
      let gi : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x t ↦
        ∑ j : Fin 3, (S x t i j * δγ x t i) • EuclideanSpace.single j (1 : ℝ)
      have hgi_c : Continuous (uncurry gi) := continuous_finsetSum _ fun j _ ↦
        ((hS_ij i j).continuous.mul (hδ_i i).continuous).smul continuous_const
      have hin : ∀ x t, ⟪gi x t, DΩ.outwardNormal x⟫_ℝ =
          (∑ j : Fin 3, S x t i j * DΩ.outwardNormal x j) * δγ x t i := fun x t ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [star_trivial, sum_smul_single_apply (fun k ↦ S x t i k * δγ x t i) j]; ring
      simpa only [hin] using integrableOn_boundary_interval hDΩ hΩb hbt hbtm hT hgi_c
    rw [← (integrableOn_and_setIntegral_sum_univ hib).2]
    refine setIntegral_congr_fun hbtm fun x _ ↦ (intervalIntegral_sum_univ fun i ↦ ?_).symm
    exact ((continuous_finsetSum _ fun j _ ↦
      ((hS_ij i j).continuous.comp (continuous_const.prodMk continuous_id)).mul
        continuous_const).mul
      ((hδ_i i).continuous.comp (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T
  have hir_eq : (∑ i : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        (∑ j : Fin 3, spatialPartial j (fun z ↦ S z t i j) x) * δγ x t i) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, (∑ j : Fin 3, spatialPartial j (fun z ↦ S z t i j) x) * δγ x t i := by
    have hcr : ∀ i : Fin 3, Continuous (uncurry fun x t ↦
        (∑ j : Fin 3, spatialPartial j (fun z ↦ S z t i j) x) * δγ x t i) := fun i ↦
      (continuous_finsetSum _ fun j _ ↦
        continuous_uncurry_spatialPartial (hS_ij i j) j).mul (hδ_i i).continuous
    rw [← (integrableOn_and_setIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hcr i)).1).2]
    exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hcr i)).2 x).symm
  have hflip : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin 3, ∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x)) =
      -(∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, S x t i j * spatialPartial j (fun z ↦ δγ z t i) x) := by
    simp_rw [intervalIntegral.integral_neg]; exact integral_neg _
  rw [hneg] at hflip
  simp_rw [hi_ibp, Finset.sum_add_distrib, Finset.sum_neg_distrib, hib_eq, hir_eq] at hflip
  linarith

private lemma ibp_space_disp
    {Ω bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 ≤ T)
    {y : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {δPhi : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hy : ContDiff ℝ 1 (uncurry y)) (hδPhi : ContDiff ℝ 1 (uncurry δPhi))
    (hδPhi_bdry : ∀ x ∈ frontier Ω, x ∉ bdryDisp → ∀ t ∈ Icc 0 T, ∀ i j : Fin 3, δPhi x t i j = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin 3, y x t i * ∑ j : Fin 3, spatialPartial j (fun z ↦ δPhi z t i j) x)) =
      -(∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, y x t i * δPhi x t i j * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j) := by
  have hy_i : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ y x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hy
  have hPhi_ij : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δPhi x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hδPhi
  have hct : ∀ i j : Fin 3, Continuous (uncurry fun x t ↦
      -(y x t i * spatialPartial j (fun z ↦ δPhi z t i j) x)) := fun i j ↦
    ((hy_i i).continuous.mul (continuous_uncurry_spatialPartial (hPhi_ij i j) j)).neg
  have hct_i : ∀ i : Fin 3, Continuous (uncurry fun x t ↦
      ∑ j : Fin 3, -(y x t i * spatialPartial j (fun z ↦ δPhi z t i j) x)) := fun i ↦
    continuous_finsetSum _ fun j _ ↦ hct i j
  have hsp : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ i : Fin 3, y x t i * ∑ j : Fin 3, spatialPartial j (fun z ↦ δPhi z t i j) x)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(y x t i * spatialPartial j (fun z ↦ δPhi z t i j) x) := by
    have ha : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          -(∑ i : Fin 3, y x t i * ∑ j : Fin 3, spatialPartial j (fun z ↦ δPhi z t i j) x)) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, -(y x t i * spatialPartial j (fun z ↦ δPhi z t i j) x) :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        simp only [Finset.mul_sum, Finset.sum_neg_distrib]
    rw [ha]
    have houter : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, -(y x t i * spatialPartial j (fun z ↦ δPhi z t i j) x)) =
        ∑ i : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          ∑ j : Fin 3, -(y x t i * spatialPartial j (fun z ↦ δPhi z t i j) x) := by
      rw [setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral_sum_univ fun i ↦
        (integrable_spaceTime_set_interval hΩb hΩm hT (hct_i i)).2 x]
      exact (integrableOn_and_setIntegral_sum_univ fun i ↦
        (integrable_spaceTime_set_interval hΩb hΩm hT (hct_i i)).1).2
    rw [houter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral_sum_univ fun j ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct i j)).2 x]
    exact (integrableOn_and_setIntegral_sum_univ fun j ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hct i j)).1).2
  have hij_ibp : ∀ i j : Fin 3,
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(y x t i * spatialPartial j (fun z ↦ δPhi z t i j) x)) =
      -(∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        y x t i * δPhi x t i j * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j) := fun i j ↦ by
    let Fij : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t ↦ y x t i • EuclideanSpace.single j (1 : ℝ)
    have hFij_c1 : ContDiff ℝ 1 (uncurry Fij) := (hy_i i).smul contDiff_const
    have hFij_app : ∀ x t k, Fij x t k = if k = j then y x t i else 0 := fun x t k ↦
      single_ofLp_apply j k (y x t i)
    have hgg := integral_neg_sum_mul_spatialPartial hDΩ hΩb hΩm hbd hbdm hT hFij_c1
      (hPhi_ij i j) (fun x hxf hxb t ht ↦ hδPhi_bdry x hxf hxb t ht i j)
    have h1 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          -(y x t i * spatialPartial j (fun z ↦ δPhi z t i j) x)) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          -(∑ k : Fin 3, Fij x t k * spatialPartial k (fun z ↦ δPhi z t i j) x) :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        simp only [hFij_app, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ⟪Fij x t, DΩ.outwardNormal x⟫_ℝ * δPhi x t i j) ∂DΩ.boundaryMeasure) =
        ∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          y x t i * δPhi x t i j * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure :=
      setIntegral_congr_fun hbdm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial, hFij_app, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]; ring
    have h3 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (∑ k : Fin 3, spatialPartial k (fun z ↦ Fij z t k) x) * δPhi x t i j) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        have hs : ∀ k : Fin 3, spatialPartial k (fun z ↦ Fij z t k) x =
            if k = j then spatialPartial j (fun z ↦ y z t i) x else 0 := fun k ↦ by
          by_cases hk : k = j
          · subst hk; simp [Fij]
          · have hz : (fun z ↦ Fij z t k) = fun _ ↦ (0 : ℝ) := by ext z; simp [hFij_app, hk]
            rw [hz, spatialPartial_zero]
            simp [hk]
        simp only [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, hgg, h2, h3]
  have hib : ∀ i j : Fin 3, IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T,
      y x t i * δPhi x t i j * DΩ.outwardNormal x j) bdryDisp DΩ.boundaryMeasure := fun i j ↦ by
    let gij : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t ↦ (y x t i * δPhi x t i j) • EuclideanSpace.single j (1 : ℝ)
    have hgij_c : Continuous (uncurry gij) :=
      ((hy_i i).continuous.mul (hPhi_ij i j).continuous).smul continuous_const
    have hin : ∀ x t, ⟪gij x t, DΩ.outwardNormal x⟫_ℝ =
        y x t i * δPhi x t i j * DΩ.outwardNormal x j := fun x t ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hs : ∀ k : Fin 3, star ((gij x t).ofLp k) =
          if k = j then y x t i * δPhi x t i j else 0 := fun k ↦ by
        rw [star_trivial]
        exact single_ofLp_apply j k (y x t i * δPhi x t i j)
      change (∑ k : Fin 3, DΩ.outwardNormal x k * star ((gij x t).ofLp k)) = _
      simp only [hs, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    simpa only [hin] using integrableOn_boundary_interval hDΩ hΩb hbd hbdm hT hgij_c
  have hib_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        y x t i * δPhi x t i j * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure) =
      ∫ x in bdryDisp, (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, ∑ j : Fin 3,
        y x t i * δPhi x t i j * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure := by
    have hinner : ∀ i : Fin 3, (∑ j : Fin 3, ∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          y x t i * δPhi x t i j * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure) =
        ∫ x in bdryDisp, ∑ j : Fin 3, (∫ t in (0 : ℝ)..T,
          y x t i * δPhi x t i j * DΩ.outwardNormal x j) ∂DΩ.boundaryMeasure := fun i ↦
      (integrableOn_and_setIntegral_sum_univ fun j ↦ hib i j).2.symm
    simp_rw [hinner]
    rw [← (integrableOn_and_setIntegral_sum_univ fun i ↦
      (integrableOn_and_setIntegral_sum_univ fun j ↦ hib i j).1).2]
    refine setIntegral_congr_fun hbdm fun x _ ↦ ?_
    have hint_ij : ∀ i j : Fin 3, IntervalIntegrable
        (fun t ↦ y x t i * δPhi x t i j * DΩ.outwardNormal x j) volume 0 T := fun i j ↦
      (((hy_i i).continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((hPhi_ij i j).continuous.comp (continuous_const.prodMk continuous_id))).mul_const
        (DΩ.outwardNormal x j) |>.intervalIntegrable 0 T
    have hsum_i : (∫ t in (0 : ℝ)..T, ∑ i : Fin 3, ∑ j : Fin 3,
          y x t i * δPhi x t i j * DΩ.outwardNormal x j) =
        ∑ i : Fin 3, ∫ t in (0 : ℝ)..T, ∑ j : Fin 3,
          y x t i * δPhi x t i j * DΩ.outwardNormal x j :=
      intervalIntegral_sum_univ fun i ↦
        (continuous_finsetSum _ fun j _ ↦ (((hy_i i).continuous.comp
          (continuous_const.prodMk continuous_id)).mul ((hPhi_ij i j).continuous.comp
          (continuous_const.prodMk continuous_id))).mul_const
          (DΩ.outwardNormal x j)).intervalIntegrable 0 T
    rw [hsum_i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (intervalIntegral_sum_univ fun j ↦ hint_ij i j).symm
  have hcr : ∀ i j : Fin 3, Continuous (uncurry fun x t ↦
      spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j) := fun i j ↦
    (continuous_uncurry_spatialPartial (hy_i i) j).mul (hPhi_ij i j).continuous
  have hcr_i : ∀ i : Fin 3, Continuous (uncurry fun x t ↦
      ∑ j : Fin 3, spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j) := fun i ↦
    continuous_finsetSum _ fun j _ ↦ hcr i j
  have hir_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, ∑ j : Fin 3,
        spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j := by
    have hinner : ∀ i : Fin 3, (∑ j : Fin 3, ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T, ∑ j : Fin 3,
          spatialPartial j (fun z ↦ y z t i) x * δPhi x t i j := fun i ↦ by
      rw [← (integrableOn_and_setIntegral_sum_univ fun j ↦
        (integrable_spaceTime_set_interval hΩb hΩm hT (hcr i j)).1).2]
      exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral_sum_univ fun j ↦
        (integrable_spaceTime_set_interval hΩb hΩm hT (hcr i j)).2 x).symm
    simp_rw [hinner]
    rw [← (integrableOn_and_setIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hcr_i i)).1).2]
    exact setIntegral_congr_fun hΩm fun x _ ↦ (intervalIntegral_sum_univ fun i ↦
      (integrable_spaceTime_set_interval hΩb hΩm hT (hcr_i i)).2 x).symm
  rw [hsp]; simp_rw [hij_ibp, Finset.sum_add_distrib, Finset.sum_neg_distrib, hib_eq, hir_eq]

/-- Space-time integration-by-parts identity for the rate-dependent dual first variation:
under `RateDependentRegularity` and `IsRateDependentAdmissibleVariation`,
`rateDependentFirstVariation` equals the sum of the five interior PDE residuals over
$\Omega \times (0, T)$, the natural traction and displacement boundary residuals over
$\partial\Omega_{\bar{t}} \times (0, T)$ and $\partial\Omega_y \times (0, T)$, and the four
initial-condition residuals over $\Omega$. -/
theorem rateDependentFirstVariation_eq_eulerLagrange {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 ≤ T) (law : RateDependentConstitutiveLaw M)
    (bc : RateDependentSideConditions M) (U : RateDependentPrimalField M)
    (hreg : RateDependentRegularity law bc U)
    (δD : RateDependentDualField M)
    (hadm : IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD) :
    rateDependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        ((∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i) +
          (∑ i : Fin 3, ∑ j : Fin 3, rdPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
          (∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α) +
          (∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i) +
          (∑ i : Fin 3, ∑ j : Fin 3, rdDeformationGradResidual U x t i j * δD.Phi x t i j))) +
      (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, rdTractionBdryResidual DΩ law bc U x t i * δD.gamma x t i)
          ∂DΩ.boundaryMeasure) +
      (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3,
          (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure) +
      (∫ x in Ω, ∑ i : Fin 3, law.rho0 x * (U.v x 0 i - bc.v0 x i) * δD.gamma x 0 i) +
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) +
      (∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) +
      (∫ x in Ω, ∑ i : Fin 3, (U.y x 0 i - bc.y0 x i) * δD.xi x 0 i) := by
  obtain ⟨hrho_c1, hN_c1, hr_cont, hh_cont, htbar_cont, hyb_cont, hy0_cont, hv0_cont, hP0_cont,
    hg0_cont, hy_c1, hv_c1, hF_c1, hP_c1, hg_c1⟩ := (rateDependentRegularity_iff law bc U).mp hreg
  obtain ⟨hδc1, hgam_T, hPi_T, hGam_T, hxi_T, hgam_bdry, hPhi_bdry⟩ :=
    (isRateDependentAdmissibleVariation_iff Ω bdryTraction bdryDisp T δD).mp hadm
  obtain ⟨hxi_c1, hgam_c1, hPhi_c1, hPi_c1, hGam_c1⟩ := (rateDependentDualC1_iff δD).mp hδc1
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))) Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hrho_x_c1 : ContDiff ℝ 1 (uncurry fun x (_ : ℝ) ↦ law.rho0 x) := hrho_c1.comp contDiff_fst
  have hrhov_c1 : ContDiff ℝ 1 (uncurry fun x t ↦ law.rho0 x • U.v x t) := hrho_x_c1.smul hv_c1
  have hS_ij_c1 : ∀ i j : Fin 3,
      ContDiff ℝ 1 (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t) i j) := fun i j ↦
    (hN_c1 i j).comp (hF_c1.prodMk hP_c1)
  have hS_c1 : ContDiff ℝ 1 (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t)) := by
    have heq : (uncurry fun x t ↦ law.stressN (U.F x t) (U.P x t)) =
        fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          ∑ i : Fin 3, ∑ j : Fin 3,
            law.stressN (U.F p.1 p.2) (U.P p.1 p.2) i j • Matrix.single i j (1 : ℝ) := by
      ext ⟨x, t⟩ i j
      simp only [uncurry_apply_pair, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by
        split_ifs with h0
        · exact absurd h0.1 ha
        · rfl) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single j (fun b _ hb ↦ by
        split_ifs with h0
        · exact absurd h0.2 hb
        · rfl) (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp
    rw [heq]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (hS_ij_c1 i j).smul contDiff_const
  have hgam_i_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δD.gamma x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hgam_c1
  have hPhi_ij_c1 : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δD.Phi x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hPhi_c1
  have hPi_ij_c1 : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δD.Pi x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hPi_c1
  have hGam_a_c1 : ∀ α : Fin M, ContDiff ℝ 1 (uncurry fun x t ↦ δD.CapGamma x t α) := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff.comp hGam_c1
  have hxi_i_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ δD.xi x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hxi_c1
  have hy_i_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.y x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hy_c1
  have hv_i_c1 : ∀ i : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.v x t i) := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hv_c1
  have hP_ij_c1 : ∀ i j : Fin 3, ContDiff ℝ 1 (uncurry fun x t ↦ U.P x t i j) := fun i j ↦
    (contDiff_matElem i j).comp hP_c1
  have hg_a_c1 : ∀ α : Fin M, ContDiff ℝ 1 (uncurry fun x t ↦ U.g x t α) := fun α ↦
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).contDiff.comp hg_c1
  have hF_ij_cont : ∀ i j : Fin 3, Continuous (uncurry fun x t ↦ U.F x t i j) := fun i j ↦
    (continuous_matElem i j).comp hF_c1.continuous
  have hr_a_cont : ∀ α : Fin M, Continuous (uncurry fun x t ↦
      law.slipRate α (U.F x t) (U.P x t) (U.g x t)) := fun α ↦
    (hr_cont α).comp (hF_c1.continuous.prodMk (hP_c1.continuous.prodMk hg_c1.continuous))
  have hh_ab_cont : ∀ α β : Fin M, Continuous (uncurry fun x t ↦ law.hardening α β (U.g x t)) :=
    fun α β ↦ (hh_cont α β).comp hg_c1.continuous
  let A1 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, (law.rho0 x • U.v x t) i * timePartial (fun z s ↦ δD.gamma z s i) x t)
  let A2 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, ∑ j : Fin 3,
      law.stressN (U.F x t) (U.P x t) i j * spatialPartial j (fun z ↦ δD.gamma z t i) x
  let A3 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, ∑ j : Fin 3, U.P x t i j * timePartial (fun z s ↦ δD.Pi z s i j) x t)
  let A4 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, ∑ j : Fin 3, δD.Pi x t i j *
      ∑ α : Fin M, law.slipRate α (U.F x t) (U.P x t) (U.g x t) * law.slipDir α i *
        ∑ k : Fin 3, law.slipNormal α k * U.P x t k j)
  let A5 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ α : Fin M, U.g x t α * timePartial (fun z s ↦ δD.CapGamma z s α) x t)
  let A6 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ α : Fin M, ∑ β : Fin M, δD.CapGamma x t α * law.hardening α β (U.g x t) *
      law.slipRate β (U.F x t) (U.P x t) (U.g x t))
  let A7 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, U.y x t i * timePartial (fun z s ↦ δD.xi z s i) x t)
  let A8 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, δD.xi x t i * U.v x t i)
  let A9 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, U.y x t i * ∑ j : Fin 3, spatialPartial j (fun z ↦ δD.Phi z t i j) x)
  let A10 : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    -(∑ i : Fin 3, ∑ j : Fin 3, δD.Phi x t i j * U.F x t i j)
  have hcA1 : Continuous (uncurry A1) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    ((hrho_c1.continuous.comp continuous_fst).mul (hv_i_c1 i).continuous).mul
      (continuous_uncurry_timePartial (hgam_i_c1 i)))
  have hcA2 : Continuous (uncurry A2) := continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      (hS_ij_c1 i j).continuous.mul (continuous_uncurry_spatialPartial (hgam_i_c1 i) j)
  have hcA3 : Continuous (uncurry A3) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      (hP_ij_c1 i j).continuous.mul (continuous_uncurry_timePartial (hPi_ij_c1 i j)))
  have hcA4 : Continuous (uncurry A4) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ (hPi_ij_c1 i j).continuous.mul
      (continuous_finsetSum _ fun α _ ↦ ((hr_a_cont α).mul continuous_const).mul
        (continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hP_ij_c1 k j).continuous)))
  have hcA5 : Continuous (uncurry A5) := Continuous.neg (continuous_finsetSum _ fun α _ ↦
    (hg_a_c1 α).continuous.mul (continuous_uncurry_timePartial (hGam_a_c1 α)))
  have hcA6 : Continuous (uncurry A6) := Continuous.neg (continuous_finsetSum _ fun α _ ↦
    continuous_finsetSum _ fun β _ ↦
      ((hGam_a_c1 α).continuous.mul (hh_ab_cont α β)).mul (hr_a_cont β))
  have hcA7 : Continuous (uncurry A7) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    (hy_i_c1 i).continuous.mul (continuous_uncurry_timePartial (hxi_i_c1 i)))
  have hcA8 : Continuous (uncurry A8) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    (hxi_i_c1 i).continuous.mul (hv_i_c1 i).continuous)
  have hcA9 : Continuous (uncurry A9) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    (hy_i_c1 i).continuous.mul
      (continuous_finsetSum _ fun j _ ↦ continuous_uncurry_spatialPartial (hPhi_ij_c1 i j) j))
  have hcA10 : Continuous (uncurry A10) := Continuous.neg (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ (hPhi_ij_c1 i j).continuous.mul (hF_ij_cont i j))
  have hbulk_split : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        rateDependentJetPairing law (U.atPoint x t) (rateDependentDualJetAt δD x t) x) =
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A1 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A2 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A3 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A4 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A5 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A6 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A7 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A8 x t) +
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, A9 x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A10 x t) := by
    have hcongr : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          rateDependentJetPairing law (U.atPoint x t) (rateDependentDualJetAt δD x t) x) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (fun x t ↦ A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t +
            A9 x t + A10 x t) x t :=
      setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ by
        have hA1 : A1 x t = ∑ i : Fin 3, -law.rho0 x * U.v x t i *
            timePartial (fun z s ↦ δD.gamma z s i) x t := by
          simp only [A1, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        change rateDependentJetPairing law (U.atPoint x t) (rateDependentDualJetAt δD x t) x =
          A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t + A9 x t + A10 x t
        rw [hA1]
        simp only [rateDependentJetPairing_apply, rateDependentDualJetAt_apply,
          RateDependentPrimalField.atPoint_apply, Matrix.of_apply,
          A2, A3, A4, A5, A6, A7, A8, A9, A10]
        ring
    have hs2 : Continuous (uncurry fun x t ↦ A1 x t + A2 x t) := hcA1.add hcA2
    have hs3 : Continuous (uncurry fun x t ↦ A1 x t + A2 x t + A3 x t) := hs2.add hcA3
    have hs4 : Continuous (uncurry fun x t ↦ A1 x t + A2 x t + A3 x t + A4 x t) := hs3.add hcA4
    have hs5 : Continuous (uncurry fun x t ↦ A1 x t + A2 x t + A3 x t + A4 x t + A5 x t) :=
      hs4.add hcA5
    have hs6 : Continuous (uncurry fun x t ↦
        A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t) := hs5.add hcA6
    have hs7 : Continuous (uncurry fun x t ↦
        A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t) := hs6.add hcA7
    have hs8 : Continuous (uncurry fun x t ↦
        A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t) := hs7.add hcA8
    have hs9 : Continuous (uncurry fun x t ↦
        A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t + A9 x t) :=
      hs8.add hcA9
    have hs10 : Continuous (uncurry fun x t ↦
        A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t + A9 x t + A10 x t) :=
      hs9.add hcA10
    have hsplit9 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t + A9 x t) +
            A10 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t + A9 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A10 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hs9 hcA10).symm
    have hsplit8 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t) + A9 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t + A8 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A9 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hs8 hcA9).symm
    have hsplit7 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t) + A8 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t + A7 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A8 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hs7 hcA8).symm
    have hsplit6 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t) + A7 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          A1 x t + A2 x t + A3 x t + A4 x t + A5 x t + A6 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A7 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hs6 hcA7).symm
    have hsplit5 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (A1 x t + A2 x t + A3 x t + A4 x t + A5 x t) + A6 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A1 x t + A2 x t + A3 x t + A4 x t + A5 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A6 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hs5 hcA6).symm
    have hsplit4 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (A1 x t + A2 x t + A3 x t + A4 x t) + A5 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A1 x t + A2 x t + A3 x t + A4 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A5 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hs4 hcA5).symm
    have hsplit3 : (∫ x in Ω, ∫ t in (0 : ℝ)..T, (A1 x t + A2 x t + A3 x t) + A4 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A1 x t + A2 x t + A3 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A4 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hs3 hcA4).symm
    have hsplit2 : (∫ x in Ω, ∫ t in (0 : ℝ)..T, (A1 x t + A2 x t) + A3 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A1 x t + A2 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A3 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hs2 hcA3).symm
    have hsplit1 : (∫ x in Ω, ∫ t in (0 : ℝ)..T, A1 x t + A2 x t) =
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A1 x t) +
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, A2 x t) :=
      (integral_spaceTime_add hΩb hΩm hT hcA1 hcA2).symm
    rw [hcongr, hsplit9, hsplit8, hsplit7, hsplit6, hsplit5, hsplit4, hsplit3, hsplit2, hsplit1]
  have hibp1 := ibp_time_euclid hΩb hΩm hT hrhov_c1 hgam_c1 hgam_T
  have hibp2 := ibp_space_stress hDΩ hΩb hΩm hbt hbtm hT hS_c1 hgam_c1 hgam_bdry
  have hibp3 := ibp_time_matrix hΩb hΩm hT hP_c1 hPi_c1 hPi_T
  have hibp5 := ibp_time_euclid hΩb hΩm hT hg_c1 hGam_c1 hGam_T
  have hibp7 := ibp_time_euclid hΩb hΩm hT hy_c1 hxi_c1 hxi_T
  have hibp9 := ibp_space_disp hDΩ hΩb hΩm hbd hbdm hT hy_c1 hPhi_c1 hPhi_bdry
  have hdt_rhov : ∀ x t i, timePartial (fun z s ↦ (law.rho0 z • U.v z s) i) x t =
      law.rho0 x * timePartial (fun z s ↦ U.v z s i) x t := fun x t i ↦ by
    simp only [timePartial_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    have hdv : HasDerivAt (fun s ↦ (U.v x s).ofLp i)
        (deriv (fun s ↦ (U.v x s).ofLp i) t) t :=
      (((hv_i_c1 i).contDiffAt (x := (x, t))).differentiableAt one_ne_zero |>.comp t
        ((differentiableAt_const x).prodMk differentiableAt_id)).hasDerivAt
    exact (HasDerivAt.mul (hasDerivAt_const t (law.rho0 x)) hdv).deriv.trans (by simp)
  let B_mom : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i
  let B_flw : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, ∑ j : Fin 3, rdPlasticFlowResidual law U x t i j * δD.Pi x t i j
  let B_hrd : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α
  let B_vel : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i
  let B_def : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, ∑ j : Fin 3, rdDeformationGradResidual U x t i j * δD.Phi x t i j
  let R1t : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, timePartial (fun z s ↦ (law.rho0 z • U.v z s) i) x t * δD.gamma x t i
  let R2t : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, (∑ j : Fin 3, spatialPartial j (fun z ↦ law.stressN (U.F z t) (U.P z t) i j) x) *
      δD.gamma x t i
  let R3t : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, ∑ j : Fin 3, timePartial (fun z s ↦ U.P z s i j) x t * δD.Pi x t i j
  let R5t : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ α : Fin M, timePartial (fun z s ↦ U.g z s α) x t * δD.CapGamma x t α
  let R7t : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, timePartial (fun z s ↦ U.y z s i) x t * δD.xi x t i
  let R9t : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
    ∑ i : Fin 3, ∑ j : Fin 3, spatialPartial j (fun z ↦ U.y z t i) x * δD.Phi x t i j
  have hcR1 : Continuous (uncurry R1t) := by
    have h1 : (uncurry R1t) = fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        ∑ i : Fin 3, (law.rho0 p.1 * timePartial (fun z s ↦ U.v z s i) p.1 p.2) *
          δD.gamma p.1 p.2 i := by
      ext ⟨x, t⟩
      simp only [uncurry_apply_pair, R1t]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hdt_rhov x t i]
    rw [h1]
    exact continuous_finsetSum _ fun i _ ↦
      ((hrho_c1.continuous.comp continuous_fst).mul
        (continuous_uncurry_timePartial (hv_i_c1 i))).mul (hgam_i_c1 i).continuous
  have hcR2 : Continuous (uncurry R2t) := continuous_finsetSum _ fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ continuous_uncurry_spatialPartial (hS_ij_c1 i j) j).mul
      (hgam_i_c1 i).continuous
  have hcR3 : Continuous (uncurry R3t) := continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      (continuous_uncurry_timePartial (hP_ij_c1 i j)).mul (hPi_ij_c1 i j).continuous
  have hcR5 : Continuous (uncurry R5t) := continuous_finsetSum _ fun α _ ↦
    (continuous_uncurry_timePartial (hg_a_c1 α)).mul (hGam_a_c1 α).continuous
  have hcR7 : Continuous (uncurry R7t) := continuous_finsetSum _ fun i _ ↦
    (continuous_uncurry_timePartial (hy_i_c1 i)).mul (hxi_i_c1 i).continuous
  have hcR9 : Continuous (uncurry R9t) := continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      (continuous_uncurry_spatialPartial (hy_i_c1 i) j).mul (hPhi_ij_c1 i j).continuous
  have hbulk_comb :
      ((∫ x in Ω, ∫ t in (0 : ℝ)..T, R1t x t) - (∫ x in Ω, ∫ t in (0 : ℝ)..T, R2t x t)) +
      ((∫ x in Ω, ∫ t in (0 : ℝ)..T, R3t x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A4 x t)) +
      ((∫ x in Ω, ∫ t in (0 : ℝ)..T, R5t x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A6 x t)) +
      ((∫ x in Ω, ∫ t in (0 : ℝ)..T, R7t x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A8 x t)) +
      ((∫ x in Ω, ∫ t in (0 : ℝ)..T, R9t x t) + (∫ x in Ω, ∫ t in (0 : ℝ)..T, A10 x t)) =
      ∫ x in Ω, ∫ t in (0 : ℝ)..T,
        (B_mom x t + B_flw x t + B_hrd x t + B_vel x t + B_def x t) := by
    have hsub12 : (∫ x in Ω, ∫ t in (0 : ℝ)..T, R1t x t) -
        (∫ x in Ω, ∫ t in (0 : ℝ)..T, R2t x t) =
        ∫ x in Ω, ∫ t in (0 : ℝ)..T, (fun x t ↦ R1t x t - R2t x t) x t := by
      have hi1 := integrable_spaceTime_set_interval hΩb hΩm hT hcR1
      have hi2 := integrable_spaceTime_set_interval hΩb hΩm hT hcR2
      rw [← integral_sub hi1.1 hi2.1]
      exact setIntegral_congr_fun hΩm fun x _ ↦
        (intervalIntegral.integral_sub (hi1.2 x) (hi2.2 x)).symm
    have hc12 : Continuous (uncurry fun x t ↦ R1t x t - R2t x t) := hcR1.sub hcR2
    have hc34 : Continuous (uncurry fun x t ↦ R3t x t + A4 x t) := hcR3.add hcA4
    have hc56 : Continuous (uncurry fun x t ↦ R5t x t + A6 x t) := hcR5.add hcA6
    have hc78 : Continuous (uncurry fun x t ↦ R7t x t + A8 x t) := hcR7.add hcA8
    have hc910 : Continuous (uncurry fun x t ↦ R9t x t + A10 x t) := hcR9.add hcA10
    have hc14 : Continuous (uncurry fun x t ↦ (R1t x t - R2t x t) + (R3t x t + A4 x t)) :=
      hc12.add hc34
    have hc16 : Continuous (uncurry fun x t ↦
        ((R1t x t - R2t x t) + (R3t x t + A4 x t)) + (R5t x t + A6 x t)) := hc14.add hc56
    have hc18 : Continuous (uncurry fun x t ↦
        (((R1t x t - R2t x t) + (R3t x t + A4 x t)) + (R5t x t + A6 x t)) +
          (R7t x t + A8 x t)) := hc16.add hc78
    rw [hsub12, integral_spaceTime_add hΩb hΩm hT hcR3 hcA4,
      integral_spaceTime_add hΩb hΩm hT hcR5 hcA6,
      integral_spaceTime_add hΩb hΩm hT hcR7 hcA8,
      integral_spaceTime_add hΩb hΩm hT hcR9 hcA10,
      integral_spaceTime_add hΩb hΩm hT hc12 hc34,
      integral_spaceTime_add hΩb hΩm hT hc14 hc56,
      integral_spaceTime_add hΩb hΩm hT hc16 hc78,
      integral_spaceTime_add hΩb hΩm hT hc18 hc910]
    refine setIntegral_congr_fun hΩm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
    have hA4 : A4 x t = -(∑ i : Fin 3, ∑ j : Fin 3, (∑ α : Fin M,
        law.slipRate α (U.F x t) (U.P x t) (U.g x t) * law.slipDir α i *
          ∑ k : Fin 3, law.slipNormal α k * U.P x t k j) * δD.Pi x t i j) := by
      simp only [A4]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hA6 : A6 x t = -(∑ α : Fin M, (∑ β : Fin M, law.hardening α β (U.g x t) *
        law.slipRate β (U.F x t) (U.P x t) (U.g x t)) * δD.CapGamma x t α) := by
      simp only [A6]; congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun β _ ↦ by ring
    have hA8 : A8 x t = -(∑ i : Fin 3, U.v x t i * δD.xi x t i) := by
      simp only [A8]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hA10 : A10 x t = -(∑ i : Fin 3, ∑ j : Fin 3, U.F x t i j * δD.Phi x t i j) := by
      simp only [A10]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hA4, hA6, hA8, hA10]
    simp only [R1t, R2t, R3t, R5t, R7t, R9t, B_mom, B_flw, B_hrd, B_vel, B_def,
      rdMomentumResidual_apply, rdPlasticFlowResidual_apply, rdHardeningResidual_apply,
      rdVelocityResidual_apply, rdDeformationGradResidual_apply, hdt_rhov,
      sub_mul, Finset.sum_sub_distrib]
    ring
  have hbt_comb :
      (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
          δD.gamma x t i) ∂DΩ.boundaryMeasure) -
      (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i) ∂DΩ.boundaryMeasure) =
      ∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, rdTractionBdryResidual DΩ law bc U x t i * δD.gamma x t i)
          ∂DΩ.boundaryMeasure := by
    let gN : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x t ↦
      ∑ j : Fin 3, (∑ i : Fin 3, law.stressN (U.F x t) (U.P x t) i j * δD.gamma x t i) •
        EuclideanSpace.single j (1 : ℝ)
    let fB : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦
      ∑ i : Fin 3, bc.tractionBar x t i * δD.gamma x t i
    have hgN_c : Continuous (uncurry gN) := continuous_finsetSum _ fun j _ ↦
      (continuous_finsetSum _ fun i _ ↦
        (hS_ij_c1 i j).continuous.mul (hgam_i_c1 i).continuous).smul continuous_const
    have hfB_c : Continuous (uncurry fB) := continuous_finsetSum _ fun i _ ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp htbar_cont).mul
        (hgam_i_c1 i).continuous
    have hN_in : ∀ x t, ⟪gN x t, DΩ.outwardNormal x⟫_ℝ =
        ∑ i : Fin 3, (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
          δD.gamma x t i := fun x t ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hs : ∀ k : Fin 3, star ((gN x t).ofLp k) =
          ∑ i : Fin 3, law.stressN (U.F x t) (U.P x t) i k * δD.gamma x t i := fun k ↦ by
        rw [star_trivial]
        exact sum_smul_single_apply
          (fun m ↦ ∑ i : Fin 3, law.stressN (U.F x t) (U.P x t) i m * δD.gamma x t i) k
      change (∑ i : Fin 3, DΩ.outwardNormal x i * star ((gN x t).ofLp i)) = _
      simp_rw [hs, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hiN := integrableOn_boundary_interval hDΩ hΩb hbt hbtm hT hgN_c
    have hiB : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T,
      fB x t) bdryTraction DΩ.boundaryMeasure := by
      have : IsFiniteMeasure DΩ.boundaryMeasure := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.1
      have hK : IsCompact (closure (frontier Ω) ×ˢ Icc 0 T) :=
        (hΩb.closure.subset frontier_subset_closure).isCompact_closure.prod isCompact_Icc
      obtain ⟨CB, hCB⟩ := hK.exists_bound_of_continuousOn hfB_c.continuousOn
      have : IsFiniteMeasure (DΩ.boundaryMeasure.restrict bdryTraction) := ⟨by simp⟩
      have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
      have hprod : Integrable (uncurry fB)
          ((DΩ.boundaryMeasure.restrict bdryTraction).prod (volume.restrict (Ioc 0 T))) := by
        refine (integrable_const |CB|).mono' hfB_c.aestronglyMeasurable ?_
        have hmem : ∀ᵐ p ∂((DΩ.boundaryMeasure.restrict bdryTraction).prod
            (volume.restrict (Ioc 0 T))), p ∈ bdryTraction ×ˢ Ioc 0 T := by
          rw [Measure.prod_restrict]; exact ae_restrict_mem (hbtm.prod measurableSet_Ioc)
        filter_upwards [hmem] with p hp
        exact (hCB p ⟨subset_closure (hbt hp.1), Ioc_subset_Icc_self hp.2⟩).trans (le_abs_self CB)
      simpa [IntegrableOn, intervalIntegral.integral_of_le hT,
        uncurry] using hprod.integral_prod_left
    have hrewriteN : (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, (∑ j : Fin 3, law.stressN (U.F x t) (U.P x t) i j * DΩ.outwardNormal x j) *
            δD.gamma x t i) ∂DΩ.boundaryMeasure) =
        ∫ x in bdryTraction, (∫ t in (0 : ℝ)..T, ⟪gN x t, DΩ.outwardNormal x⟫_ℝ)
          ∂DΩ.boundaryMeasure :=
      setIntegral_congr_fun hbtm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦
        (hN_in x t).symm
    rw [hrewriteN, ← integral_sub hiN hiB]
    refine setIntegral_congr_fun hbtm fun x _ ↦ ?_
    have hiNx : IntervalIntegrable (fun t ↦ ⟪gN x t, DΩ.outwardNormal x⟫_ℝ) volume 0 T :=
      (continuous_inner.comp ((hgN_c.comp (continuous_const.prodMk continuous_id)).prodMk
        continuous_const)).intervalIntegrable 0 T
    have hiBx : IntervalIntegrable (fB x) volume 0 T :=
      (hfB_c.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_sub hiNx hiBx]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hN_in x t]
    simp only [fB, rdTractionBdryResidual_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hbd_comb :
      (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure) -
      (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3, U.y x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure) =
      ∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
        ∑ i : Fin 3, ∑ j : Fin 3,
          (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j)
          ∂DΩ.boundaryMeasure := by
    let gB : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x t ↦
      ∑ j : Fin 3, (∑ i : Fin 3, bc.yBdry x t i * δD.Phi x t i j) •
        EuclideanSpace.single j (1 : ℝ)
    let gU : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun x t ↦
      ∑ j : Fin 3, (∑ i : Fin 3, U.y x t i * δD.Phi x t i j) •
        EuclideanSpace.single j (1 : ℝ)
    have hgB_c : Continuous (uncurry gB) := continuous_finsetSum _ fun j _ ↦
      (continuous_finsetSum _ fun i _ ↦
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hyb_cont).mul
          (hPhi_ij_c1 i j).continuous).smul continuous_const
    have hgU_c : Continuous (uncurry gU) := continuous_finsetSum _ fun j _ ↦
      (continuous_finsetSum _ fun i _ ↦
        (hy_i_c1 i).continuous.mul (hPhi_ij_c1 i j).continuous).smul continuous_const
    have hB_in : ∀ x t, ⟪gB x t, DΩ.outwardNormal x⟫_ℝ =
        ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j :=
      fun x t ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        have hs : ∀ k : Fin 3, star ((gB x t).ofLp k) =
            ∑ i : Fin 3, bc.yBdry x t i * δD.Phi x t i k := fun k ↦ by
          rw [star_trivial]
          exact sum_smul_single_apply
            (fun m ↦ ∑ i : Fin 3, bc.yBdry x t i * δD.Phi x t i m) k
        change (∑ i : Fin 3, DΩ.outwardNormal x i * star ((gB x t).ofLp i)) = _
        simp_rw [hs, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hU_in : ∀ x t, ⟪gU x t, DΩ.outwardNormal x⟫_ℝ =
        ∑ i : Fin 3, ∑ j : Fin 3, U.y x t i * δD.Phi x t i j * DΩ.outwardNormal x j :=
      fun x t ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        have hs : ∀ k : Fin 3, star ((gU x t).ofLp k) =
            ∑ i : Fin 3, U.y x t i * δD.Phi x t i k := fun k ↦ by
          rw [star_trivial]
          exact sum_smul_single_apply
            (fun m ↦ ∑ i : Fin 3, U.y x t i * δD.Phi x t i m) k
        change (∑ i : Fin 3, DΩ.outwardNormal x i * star ((gU x t).ofLp i)) = _
        simp_rw [hs, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hiB := integrableOn_boundary_interval hDΩ hΩb hbd hbdm hT hgB_c
    have hiU := integrableOn_boundary_interval hDΩ hΩb hbd hbdm hT hgU_c
    have hrewriteB : (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, bc.yBdry x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) =
        ∫ x in bdryDisp, (∫ t in (0 : ℝ)..T, ⟪gB x t, DΩ.outwardNormal x⟫_ℝ)
          ∂DΩ.boundaryMeasure :=
      setIntegral_congr_fun hbdm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦
        (hB_in x t).symm
    have hrewriteU : (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
          ∑ i : Fin 3, ∑ j : Fin 3, U.y x t i * δD.Phi x t i j * DΩ.outwardNormal x j)
            ∂DΩ.boundaryMeasure) =
        ∫ x in bdryDisp, (∫ t in (0 : ℝ)..T, ⟪gU x t, DΩ.outwardNormal x⟫_ℝ)
          ∂DΩ.boundaryMeasure :=
      setIntegral_congr_fun hbdm fun x _ ↦ intervalIntegral.integral_congr fun t _ ↦
        (hU_in x t).symm
    rw [hrewriteB, hrewriteU, ← integral_sub hiB hiU]
    refine setIntegral_congr_fun hbdm fun x _ ↦ ?_
    have hiBx : IntervalIntegrable (fun t ↦ ⟪gB x t, DΩ.outwardNormal x⟫_ℝ) volume 0 T :=
      (continuous_inner.comp ((hgB_c.comp (continuous_const.prodMk continuous_id)).prodMk
        continuous_const)).intervalIntegrable 0 T
    have hiUx : IntervalIntegrable (fun t ↦ ⟪gU x t, DΩ.outwardNormal x⟫_ℝ) volume 0 T :=
      (continuous_inner.comp ((hgU_c.comp (continuous_const.prodMk continuous_id)).prodMk
        continuous_const)).intervalIntegrable 0 T
    rw [← intervalIntegral.integral_sub hiBx hiUx]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hB_in x t, hU_in x t, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hinit1 :
      (∫ x in Ω, (∑ i : Fin 3, law.rho0 x * bc.v0 x i * δD.gamma x 0 i) +
        ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) =
      (∫ x in Ω, ∑ i : Fin 3, law.rho0 x * bc.v0 x i * δD.gamma x 0 i) +
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) :=
    integral_add
      (integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
        (continuous_finsetSum _ fun i _ ↦
          (hrho_c1.continuous.mul ((EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hv0_cont)).mul
            (contDiff_spaceSlice (hgam_i_c1 i) 0).continuous))
      (integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
        (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
          ((continuous_matElem i j).comp hP0_cont).mul
            (contDiff_spaceSlice (hPi_ij_c1 i j) 0).continuous))
  have hinit2 :
      (∫ x in Ω, (∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α) +
        ∑ i : Fin 3, bc.y0 x i * δD.xi x 0 i) =
      (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α) +
      (∫ x in Ω, ∑ i : Fin 3, bc.y0 x i * δD.xi x 0 i) :=
    integral_add
      (integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
        (continuous_finsetSum _ fun α _ ↦
          ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp hg0_cont).mul
            (contDiff_spaceSlice (hGam_a_c1 α) 0).continuous))
      (integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
        (continuous_finsetSum _ fun i _ ↦
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hy0_cont).mul
            (contDiff_spaceSlice (hxi_i_c1 i) 0).continuous))
  have hv0_comb :
      (∫ x in Ω, ∑ i : Fin 3, (law.rho0 x • U.v x 0) i * δD.gamma x 0 i) -
      (∫ x in Ω, ∑ i : Fin 3, law.rho0 x * bc.v0 x i * δD.gamma x 0 i) =
      ∫ x in Ω, ∑ i : Fin 3, law.rho0 x * (U.v x 0 i - bc.v0 x i) * δD.gamma x 0 i := by
    have h1 := setIntegral_sub_of_continuous hΩb hΩm
      (f := fun x ↦ ∑ i : Fin 3, (law.rho0 x • U.v x 0) i * δD.gamma x 0 i)
      (g := fun x ↦ ∑ i : Fin 3, law.rho0 x * bc.v0 x i * δD.gamma x 0 i)
      (continuous_finsetSum _ fun i _ ↦
        (hrho_c1.continuous.mul (contDiff_spaceSlice (hv_i_c1 i) 0).continuous).mul
          (contDiff_spaceSlice (hgam_i_c1 i) 0).continuous)
      (continuous_finsetSum _ fun i _ ↦
        (hrho_c1.continuous.mul ((EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hv0_cont)).mul
          (contDiff_spaceSlice (hgam_i_c1 i) 0).continuous)
    rw [h1]
    refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP0_comb :
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, U.P x 0 i j * δD.Pi x 0 i j) -
      (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j) =
      ∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3, (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j := by
    have h1 := setIntegral_sub_of_continuous hΩb hΩm
      (f := fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, U.P x 0 i j * δD.Pi x 0 i j)
      (g := fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, bc.P0 x i j * δD.Pi x 0 i j)
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (contDiff_spaceSlice (hP_ij_c1 i j) 0).continuous.mul
          (contDiff_spaceSlice (hPi_ij_c1 i j) 0).continuous)
      (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        ((continuous_matElem i j).comp hP0_cont).mul
          (contDiff_spaceSlice (hPi_ij_c1 i j) 0).continuous)
    rw [h1]
    refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
    simp_rw [← Finset.sum_sub_distrib, sub_mul]
  have hg0_comb :
      (∫ x in Ω, ∑ α : Fin M, U.g x 0 α * δD.CapGamma x 0 α) -
      (∫ x in Ω, ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α) =
      ∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α := by
    have h1 := setIntegral_sub_of_continuous hΩb hΩm
      (f := fun x ↦ ∑ α : Fin M, U.g x 0 α * δD.CapGamma x 0 α)
      (g := fun x ↦ ∑ α : Fin M, bc.g0 x α * δD.CapGamma x 0 α)
      (continuous_finsetSum _ fun α _ ↦
        (contDiff_spaceSlice (hg_a_c1 α) 0).continuous.mul
          (contDiff_spaceSlice (hGam_a_c1 α) 0).continuous)
      (continuous_finsetSum _ fun α _ ↦
        ((EuclideanSpace.proj α : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).continuous.comp hg0_cont).mul
          (contDiff_spaceSlice (hGam_a_c1 α) 0).continuous)
    rw [h1]
    refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
    simp_rw [← Finset.sum_sub_distrib, sub_mul]
  have hy0_comb :
      (∫ x in Ω, ∑ i : Fin 3, U.y x 0 i * δD.xi x 0 i) -
      (∫ x in Ω, ∑ i : Fin 3, bc.y0 x i * δD.xi x 0 i) =
      ∫ x in Ω, ∑ i : Fin 3, (U.y x 0 i - bc.y0 x i) * δD.xi x 0 i := by
    have h1 := setIntegral_sub_of_continuous hΩb hΩm
      (f := fun x ↦ ∑ i : Fin 3, U.y x 0 i * δD.xi x 0 i)
      (g := fun x ↦ ∑ i : Fin 3, bc.y0 x i * δD.xi x 0 i)
      (continuous_finsetSum _ fun i _ ↦
        (contDiff_spaceSlice (hy_i_c1 i) 0).continuous.mul
          (contDiff_spaceSlice (hxi_i_c1 i) 0).continuous)
      (continuous_finsetSum _ fun i _ ↦
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hy0_cont).mul
          (contDiff_spaceSlice (hxi_i_c1 i) 0).continuous)
    rw [h1]
    refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
    simp_rw [← Finset.sum_sub_distrib, sub_mul]
  rw [rateDependentFirstVariation_apply, hbulk_split, hibp1, hibp2, hibp3, hibp5, hibp7, hibp9,
    hinit1, hinit2]
  dsimp only [R1t, R2t, R3t, R5t, R7t, R9t, B_mom, B_flw, B_hrd, B_vel, B_def] at hbulk_comb
  linarith [hbulk_comb, hbt_comb, hbd_comb, hv0_comb, hP0_comb, hg0_comb, hy0_comb]

/-- Variational soundness: if a regular primal field `U` is a strong solution of the rate-dependent
plasticity IBVP (`IsRateDependentPrimalSolution`), then `rateDependentFirstVariation` vanishes
for every admissible variation `δD`. -/
theorem rateDependentFirstVariation_eq_zero_of_primalSolution {M : ℕ}
    {Ω bdryTraction bdryDisp : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ) (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hbt : bdryTraction ⊆ frontier Ω) (hbtm : MeasurableSet bdryTraction)
    (hbd : bdryDisp ⊆ frontier Ω) (hbdm : MeasurableSet bdryDisp)
    {T : ℝ} (hT : 0 ≤ T) (law : RateDependentConstitutiveLaw M)
    (bc : RateDependentSideConditions M) (U : RateDependentPrimalField M)
    (hreg : RateDependentRegularity law bc U)
    (hsol : IsRateDependentPrimalSolution Ω bdryTraction bdryDisp DΩ T law bc U)
    (δD : RateDependentDualField M)
    (hadm : IsRateDependentAdmissibleVariation Ω bdryTraction bdryDisp T δD) :
    rateDependentFirstVariation Ω bdryTraction bdryDisp DΩ T law bc U δD = 0 := by
  rw [rateDependentFirstVariation_eq_eulerLagrange hDΩ hΩb hΩm hbt hbtm hbd hbdm hT law bc U
    hreg δD hadm]
  obtain ⟨hmom, hflw, hhrd, hvel, hdef, htr, hyd, hy0, hv0, hP0, hg0, -⟩ :=
    (isRateDependentPrimalSolution_iff Ω bdryTraction bdryDisp DΩ T law bc U).mp hsol
  have h1 : (∫ x in Ω, ∫ t in (0 : ℝ)..T,
      ((∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i) +
        (∑ i : Fin 3, ∑ j : Fin 3, rdPlasticFlowResidual law U x t i j * δD.Pi x t i j) +
        (∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α) +
        (∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i) +
        (∑ i : Fin 3, ∑ j : Fin 3, rdDeformationGradResidual U x t i j * δD.Phi x t i j))) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      intervalIntegral_eq_zero_of_forall_Ioo hT fun t ht ↦ by
        have s1 : (∑ i : Fin 3, rdMomentumResidual law U x t i * δD.gamma x t i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hmom x hx t ht i, zero_mul]
        have s2 : (∑ i : Fin 3, ∑ j : Fin 3,
            rdPlasticFlowResidual law U x t i j * δD.Pi x t i j) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [hflw x hx t ht i j, zero_mul]
        have s3 : (∑ α : Fin M, rdHardeningResidual law U x t α * δD.CapGamma x t α) = 0 :=
          Finset.sum_eq_zero fun α _ ↦ by rw [hhrd x hx t ht α, zero_mul]
        have s4 : (∑ i : Fin 3, rdVelocityResidual U x t i * δD.xi x t i) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [hvel x hx t ht i, zero_mul]
        have s5 : (∑ i : Fin 3, ∑ j : Fin 3,
            rdDeformationGradResidual U x t i j * δD.Phi x t i j) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [hdef x hx t ht i j, zero_mul]
        rw [s1, s2, s3, s4, s5]; norm_num
  have h2 : (∫ x in bdryTraction, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, rdTractionBdryResidual DΩ law bc U x t i * δD.gamma x t i)
        ∂DΩ.boundaryMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      intervalIntegral_eq_zero_of_forall_Ioo hT fun t ht ↦
        Finset.sum_eq_zero fun i _ ↦ by rw [htr x hx t ht i, zero_mul]
  have h3 : (∫ x in bdryDisp, (∫ t in (0 : ℝ)..T,
      ∑ i : Fin 3, ∑ j : Fin 3,
        (bc.yBdry x t i - U.y x t i) * δD.Phi x t i j * DΩ.outwardNormal x j)
        ∂DΩ.boundaryMeasure) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      intervalIntegral_eq_zero_of_forall_Ioo hT fun t ht ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hyd x hx t ht i, sub_self, zero_mul, zero_mul]
  have h4 : (∫ x in Ω, ∑ i : Fin 3, law.rho0 x * (U.v x 0 i - bc.v0 x i) * δD.gamma x 0 i) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ by rw [hv0 x hx i, sub_self, mul_zero, zero_mul]
  have h5 : (∫ x in Ω, ∑ i : Fin 3, ∑ j : Fin 3,
      (U.P x 0 i j - bc.P0 x i j) * δD.Pi x 0 i j) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hP0 x hx i j, sub_self, zero_mul]
  have h6 : (∫ x in Ω, ∑ α : Fin M, (U.g x 0 α - bc.g0 x α) * δD.CapGamma x 0 α) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      Finset.sum_eq_zero fun α _ ↦ by rw [hg0 x hx α, sub_self, zero_mul]
  have h7 : (∫ x in Ω, ∑ i : Fin 3, (U.y x 0 i - bc.y0 x i) * δD.xi x 0 i) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      Finset.sum_eq_zero fun i _ ↦ by rw [hy0 x hx i, sub_self, zero_mul]
  rw [h1, h2, h3, h4, h5, h6, h7]; norm_num

end SoundnessAndIBP

end Papers.arxiv_2310_03201
