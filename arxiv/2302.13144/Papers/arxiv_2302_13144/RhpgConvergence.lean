module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyuan Zhang, Tamer Başar, "Revisiting
   LQR Control from the Perspective of Receding-Horizon Policy Gradient", arXiv:2302.13144,
   https://arxiv.org/abs/2302.13144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.Perturbation
public import PaperLib.Optimization.FirstOrder.ZerothOrderSGD
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2302_13144.DynamicProgrammingBias
public import Papers.arxiv_2302_13144.FiniteHorizonApprox
public import Papers.arxiv_2302_13144.FiniteHorizonFormulation
public import Papers.arxiv_2302_13144.Formulation
public import Papers.arxiv_2302_13144.RhpgSampleComplexity
public import Papers.arxiv_2302_13144.SampleComplexity
public import Papers.arxiv_2302_13144.StageConvergence
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Instances.Matrix

/-!
# End-to-End Algorithm 1 Convergence & Closed-Loop Stability for RHPG

Formalization of Algorithm 1's end-to-end $N$-stage sample complexity and closed-loop
stabilization guarantee for Receding-Horizon Policy Gradient (`arXiv:2302.13144`, `algorithm.tex`
§3.3, Algorithm 1 & lines 89–90), together with an intended-domain non-vacuity witness:

1. **End-to-end $N$-stage RHPG convergence & closed-loop stability (`algorithm.tex` Alg. 1, §3.3)**:
   `theorem_rhpg_end_to_end`, `theorem_rhpg_end_to_end_stabilizing`.
2. **Intended-domain non-vacuity witness**:
   `exists_rhpg_sample_complexity_witness` on an open-loop unstable LQR plant with zero
   initialization `Kinit = fun _ ↦ 0 ∉ stabilizingPolicies A B`.

## Main declarations

- `Papers.arxiv_2302_13144.theorem_rhpg_end_to_end`,
  `Papers.arxiv_2302_13144.theorem_rhpg_end_to_end_stabilizing`.
- `Papers.arxiv_2302_13144.exists_rhpg_sample_complexity_witness`.

## Source correspondence

In `arXiv:2302.13144`:
- `algorithm.tex` (`\label{alg:DP}`, lines 89–90): `theorem_rhpg_end_to_end`,
  `theorem_rhpg_end_to_end_stabilizing`.

## Formalization Notes

None for the $N$-stage sample-complexity union bound under the repaired dynamic-programming error
tolerance of Theorem 3.2 (see `README.md#formalization-notes` for the five upstream
discrepancies in Sections 2.2, 3.1, 3.2, and Appendices A–B).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2302_13144

/-! ### Section 1: Frobenius Sphere Carrier, Tail Congruence & Measurability -/

section EndToEndHelpers

open scoped Matrix.Norms.Frobenius

private lemma frob_smul_eq_conv {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (x : Matrix m n ℝ) :
    @HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
      (@instHSMul ℝ (Matrix m n ℝ)
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c x = c • x := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have hs1 := @inner_smul_left ℝ (Matrix m n ℝ) _ _ _ x z c
  have hs2 := Matrix.frobenius_inner_smul_left c x z
  rw [conj_trivial] at hs1
  exact hs1.trans hs2.symm

private noncomputable def frobLinearEquivConv (m n : Type*) [Fintype m] [Fintype n] :
    @LinearEquiv ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid inferInstance
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance :=
  let e := Matrix.matrixFrobeniusEquiv m n
  @LinearEquiv.mk ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ) (RingHom.id ℝ) _ _
    (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid inferInstance
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance
    (@LinearMap.mk ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ)
      (Matrix m n ℝ) (EuclideanSpace ℝ (m × n))
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid inferInstance
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule inferInstance
      { toFun := e, map_add' := e.map_add }
      fun c x ↦ by
        dsimp only [RingHom.id_apply]
        change e (@HSMul.hSMul ℝ (Matrix m n ℝ) (Matrix m n ℝ)
          (@instHSMul ℝ (Matrix m n ℝ)
            Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.toSMul) c x) = c • e x
        rw [frob_smul_eq_conv, e.map_smul])
    e.symm e.left_inv e.right_inv

/-- Borel space instance on `Matrix m n ℝ` with the scoped Frobenius topology. -/
local instance instBorelSpaceMatrixFrobeniusConv (m n : Type*) [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] ↦
      BorelSpace E) (E := Matrix m n ℝ) :=
  @Matrix.instBorelSpaceOfCountableOfSecondCountableTopology m n ℝ _ _ _ _ _ _

/-- Finite-dimensional real vector space instance on `Matrix m n ℝ` with the Frobenius norm. -/
local instance instFiniteDimensionalMatrixFrobeniusConv (m n : Type*)
    [Fintype m] [Fintype n] :
    (fun {E : Type _} [NormedAddCommGroup E] [InnerProductSpace ℝ E] ↦
      FiniteDimensional ℝ E) (E := Matrix m n ℝ) :=
  @LinearEquiv.finiteDimensional ℝ (EuclideanSpace ℝ (m × n)) Real.instDivisionRing
    inferInstance inferInstance (Matrix m n ℝ)
    Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (frobLinearEquivConv m n).symm inferInstance

/-- Probability-measure instance for `TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)`. -/
noncomputable local instance instIsProbSphereMatrixFrobeniusConv (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] :
    IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure (Matrix m n ℝ)) :=
  @TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    (Matrix m n ℝ) _ _ _ _ _ inferInstance

/-- Probability-measure instance for `rhpgStepMeasure m n ν`. -/
noncomputable local instance instIsProbRhpgStepMeasureConv (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rhpgStepMeasure m n ν) := by
  rw [rhpgStepMeasure_def]; infer_instance

/-- Probability-measure instance for `rhpgStageMeasure m n ν`. -/
noncomputable local instance instIsProbRhpgStageMeasureConv (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rhpgStageMeasure m n ν) := by
  rw [rhpgStageMeasure_def]; infer_instance

/-- Probability-measure instance for `rhpgMeasure m n ν`. -/
noncomputable local instance instIsProbRhpgMeasureConv (m n : Type*)
    [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rhpgMeasure m n ν) := by
  rw [rhpgMeasure_def]; infer_instance

private lemma rhpgStageMeasure_ne_top_conv (m n : Type*) [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (s : Set (ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀)) :
    rhpgStageMeasure m n ν s ≠ ⊤ :=
  measure_ne_top _ _

private lemma rhpgMeasure_ne_top_conv (m n : Type*) [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (s : Set (ℕ → ℕ → Metric.sphere (0 : Matrix m n ℝ) 1 × Ω₀)) :
    rhpgMeasure m n ν s ≠ ⊤ :=
  measure_ne_top _ _

private abbrev RhpgDir (m n : Type*) [Fintype m] [Fintype n] : Type _ :=
  Metric.sphere (0 : Matrix m n ℝ) 1

private lemma nonempty_rhpgDir_conv (m n : Type*) [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] : Nonempty (RhpgDir m n) := by
  obtain ⟨u₀, hu₀⟩ :=
    NormedSpace.sphere_nonempty (x := (0 : Matrix m n ℝ)).mpr (zero_le_one : (0 : ℝ) ≤ 1)
  exact ⟨⟨u₀, hu₀⟩⟩

private lemma rhpgMeasure_real_univ_conv (m n : Type*) [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (ν : Measure Ω₀) [IsProbabilityMeasure ν] :
    (rhpgMeasure m n ν).real Set.univ = 1 :=
  probReal_univ

private lemma measurable_domRestrict_conv {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (s : Set ι) :
    Measurable (s.domRestrict : (∀ i, β i) → (∀ i : s, β i)) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

private lemma rhpgMeasure_inter_domRestrict_prodMk_eq (m n Ω₀ : Type*) [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (h : ℕ) {G_tail : Set (Set.Ioi h → ℕ → RhpgDir m n × Ω₀)} (hG_tail_meas : MeasurableSet G_tail)
    {E_set : Set ((Set.Ioi h → ℕ → RhpgDir m n × Ω₀) × (ℕ → RhpgDir m n × Ω₀))}
    (hE_meas : MeasurableSet E_set) :
    let Good_d : Set (ℕ → ℕ → RhpgDir m n × Ω₀) := (Set.Ioi h).domRestrict ⁻¹' G_tail
    (rhpgMeasure m n ν) (Good_d ∩ ((fun ω ↦ ((Set.Ioi h).domRestrict ω, ω h)) ⁻¹' E_set)) =
      ∫⁻ f, (rhpgStageMeasure m n ν) (Prod.mk f ⁻¹' E_set)
        ∂(((rhpgMeasure m n ν).restrict Good_d).map (Set.Ioi h).domRestrict) := by
  intro Good_d
  have hfin_all : @IsFiniteMeasure _ MeasurableSpace.pi (rhpgMeasure m n ν) := inferInstance
  have hmap_Y : (rhpgMeasure m n ν).map (fun ω ↦ ω h) = rhpgStageMeasure m n ν := by
    simpa only [rhpgMeasure_def] using
      MeasureTheory.Measure.infinitePi_map_eval (fun _ : ℕ ↦ rhpgStageMeasure m n ν) h
  let m_tail := @MeasurableSpace.comap (ℕ → ℕ → RhpgDir m n × Ω₀)
    (Set.Ioi h → ℕ → RhpgDir m n × Ω₀) (Set.Ioi h).domRestrict MeasurableSpace.pi
  have hm_tail_le : m_tail ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℕ → RhpgDir m n × Ω₀)) :=
    (measurable_domRestrict_conv (Set.Ioi h)).comap_le
  have hX_meas : @Measurable (ℕ → ℕ → RhpgDir m n × Ω₀)
      (Set.Ioi h → ℕ → RhpgDir m n × Ω₀) m_tail MeasurableSpace.pi (Set.Ioi h).domRestrict :=
    @measurable_iff_comap_le _ _ m_tail MeasurableSpace.pi (Set.Ioi h).domRestrict |>.mpr le_rfl
  have hY_meas : @Measurable (ℕ → ℕ → RhpgDir m n × Ω₀) (ℕ → RhpgDir m n × Ω₀)
      MeasurableSpace.pi MeasurableSpace.pi (fun ω ↦ ω h) :=
    measurable_pi_apply h
  have hind_XY : @Indep (ℕ → ℕ → RhpgDir m n × Ω₀)
      (MeasurableSpace.comap (fun ω : ℕ → ℕ → RhpgDir m n × Ω₀ ↦ ω h) MeasurableSpace.pi)
      m_tail MeasurableSpace.pi (rhpgMeasure m n ν) := by
    have hdisj : Disjoint ({h} : Set ℕ) (Set.Ioi h) := by
      rw [Set.disjoint_singleton_left]; simp
    have hind0 := TauCeti.Probability.indepFun_domRestrict_infinitePi
      (fun _ : ℕ ↦ rhpgStageMeasure m n ν) hdisj
    have h1 := hind0.comp (measurable_pi_apply (⟨h, rfl⟩ : ({h} : Set ℕ))) measurable_id
    have h1' : IndepFun (fun ω : ℕ → ℕ → RhpgDir m n × Ω₀ ↦ ω h) (Set.Ioi h).domRestrict
        (rhpgMeasure m n ν) := by
      change IndepFun (fun ω : ℕ → ℕ → RhpgDir m n × Ω₀ ↦ ω h) (Set.Ioi h).domRestrict
        (Measure.infinitePi fun _ : ℕ ↦ rhpgStageMeasure m n ν)
      exact h1
    exact (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp h1'
  have hGood_m : MeasurableSet[m_tail] Good_d := ⟨G_tail, hG_tail_meas, rfl⟩
  have hmap_prod := @TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
    (ℕ → ℕ → RhpgDir m n × Ω₀) (Set.Ioi h → ℕ → RhpgDir m n × Ω₀) (ℕ → RhpgDir m n × Ω₀)
    m_tail MeasurableSpace.pi MeasurableSpace.pi MeasurableSpace.pi
    (rhpgMeasure m n ν) hfin_all (Set.Ioi h).domRestrict (fun ω ↦ ω h)
    hm_tail_le hX_meas hY_meas hind_XY Good_d hGood_m
  have hXY_meas : @Measurable (ℕ → ℕ → RhpgDir m n × Ω₀)
      ((Set.Ioi h → ℕ → RhpgDir m n × Ω₀) × (ℕ → RhpgDir m n × Ω₀))
      MeasurableSpace.pi Prod.instMeasurableSpace
      (fun ω ↦ ((Set.Ioi h).domRestrict ω, ω h)) :=
    (@Measurable.mono _ _ m_tail MeasurableSpace.pi MeasurableSpace.pi MeasurableSpace.pi
      (Set.Ioi h).domRestrict hX_meas hm_tail_le le_rfl).prodMk hY_meas
  rw [Set.inter_comm, ← Measure.restrict_apply' (hm_tail_le Good_d hGood_m),
    ← @Measure.map_apply _ _ MeasurableSpace.pi _ (rhpgMeasure m n ν |>.restrict Good_d)
      _ hXY_meas E_set hE_meas,
    hmap_prod, hmap_Y, Measure.prod_apply hE_meas]

private lemma rhpgMeasure_restrict_map_domRestrict_ae_mem (m n Ω₀ : Type*) [Fintype m] [Fintype n]
    [MeasurableSpace Ω₀] (ν : Measure Ω₀)
    (h : ℕ) {G_tail : Set (Set.Ioi h → ℕ → RhpgDir m n × Ω₀)}
    (hG_tail_meas : MeasurableSet G_tail) :
    let Good_d : Set (ℕ → ℕ → RhpgDir m n × Ω₀) := (Set.Ioi h).domRestrict ⁻¹' G_tail
    ∀ᵐ f ∂(((rhpgMeasure m n ν).restrict Good_d).map (Set.Ioi h).domRestrict), f ∈ G_tail := by
  intro Good_d
  have hX_meas : Measurable ((Set.Ioi h).domRestrict :
      (ℕ → ℕ → RhpgDir m n × Ω₀) → (Set.Ioi h → ℕ → RhpgDir m n × Ω₀)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [ae_iff, ← Set.compl_def, Measure.map_apply hX_meas hG_tail_meas.compl,
    Measure.restrict_apply (hG_tail_meas.compl.preimage hX_meas)]
  have hemp : (Set.Ioi h).domRestrict ⁻¹' G_tailᶜ ∩ Good_d = ∅ := by
    dsimp [Good_d]; ext ω; simp
  rw [hemp, measure_empty]

private lemma rhpgMeasure_restrict_map_domRestrict_univ (m n Ω₀ : Type*) [Fintype m] [Fintype n]
    [MeasurableSpace Ω₀] (ν : Measure Ω₀)
    (h : ℕ) (Good_d : Set (ℕ → ℕ → RhpgDir m n × Ω₀)) :
    (((rhpgMeasure m n ν).restrict Good_d).map (Set.Ioi h).domRestrict) Set.univ =
      (rhpgMeasure m n ν) Good_d := by
  have hX_meas : Measurable ((Set.Ioi h).domRestrict :
      (ℕ → ℕ → RhpgDir m n × Ω₀) → (Set.Ioi h → ℕ → RhpgDir m n × Ω₀)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]

private lemma ennreal_mul_le_lintegral_of_ae_ge_conv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ≥0∞} {c : ℝ≥0∞} (hc : ∀ᵐ x ∂μ, c ≤ f x) :
    c * μ Set.univ ≤ ∫⁻ x, f x ∂μ := by
  calc c * μ Set.univ = ∫⁻ _, c ∂μ := (lintegral_const c).symm
    _ ≤ ∫⁻ x, f x ∂μ := lintegral_mono_ae hc

private lemma toReal_mul_le_of_ennreal_conv (a b c : ℝ≥0∞) (h : a * b ≤ c) (hc : c ≠ ⊤) :
    a.toReal * b.toReal ≤ c.toReal := by
  have h1 := ENNReal.toReal_mono hc h
  rwa [ENNReal.toReal_mul] at h1

private lemma rhpgMeasure_real_succ_le_conv (m n Ω₀ : Type*) [Fintype m] [Fintype n]
    [Nonempty m] [Nonempty n] [MeasurableSpace Ω₀] (ν : Measure Ω₀) [IsProbabilityMeasure ν]
    (h : ℕ) {G_tail : Set (Set.Ioi h → ℕ → RhpgDir m n × Ω₀)}
    (hG_tail_meas : MeasurableSet G_tail)
    {E_set : Set ((Set.Ioi h → ℕ → RhpgDir m n × Ω₀) × (ℕ → RhpgDir m n × Ω₀))}
    (hE_meas : MeasurableSet E_set) {δ : ℝ} (h1mδ : 0 ≤ 1 - δ)
    (hprob : ∀ f ∈ G_tail, 1 - δ ≤ ((rhpgStageMeasure m n ν) (Prod.mk f ⁻¹' E_set)).toReal) :
    let Good_d : Set (ℕ → ℕ → RhpgDir m n × Ω₀) := (Set.Ioi h).domRestrict ⁻¹' G_tail
    let Good_succ : Set (ℕ → ℕ → RhpgDir m n × Ω₀) :=
      Good_d ∩ ((fun ω ↦ ((Set.Ioi h).domRestrict ω, ω h)) ⁻¹' E_set)
    (1 - δ) * (rhpgMeasure m n ν).real Good_d ≤ (rhpgMeasure m n ν).real Good_succ := by
  intro Good_d Good_succ
  have hdisj_eq := rhpgMeasure_inter_domRestrict_prodMk_eq m n Ω₀ ν h hG_tail_meas hE_meas
  have hsupp := rhpgMeasure_restrict_map_domRestrict_ae_mem m n Ω₀ ν h hG_tail_meas
  have h_ae : ∀ᵐ f ∂(((rhpgMeasure m n ν).restrict Good_d).map (Set.Ioi h).domRestrict),
      ENNReal.ofReal (1 - δ) ≤ (rhpgStageMeasure m n ν) (Prod.mk f ⁻¹' E_set) := by
    filter_upwards [hsupp] with f hf
    have hfin : (rhpgStageMeasure m n ν) (Prod.mk f ⁻¹' E_set) ≠ ⊤ :=
      rhpgStageMeasure_ne_top_conv m n ν _
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hprob f hf)
  have h_enn : ENNReal.ofReal (1 - δ) * (rhpgMeasure m n ν) Good_d ≤
      (rhpgMeasure m n ν) Good_succ := by
    change ENNReal.ofReal (1 - δ) * (rhpgMeasure m n ν) Good_d ≤
      (rhpgMeasure m n ν) (Good_d ∩ ((fun ω ↦ ((Set.Ioi h).domRestrict ω, ω h)) ⁻¹' E_set))
    rw [hdisj_eq, ← rhpgMeasure_restrict_map_domRestrict_univ m n Ω₀ ν h Good_d]
    exact ennreal_mul_le_lintegral_of_ae_ge_conv _ h_ae
  have h1 := toReal_mul_le_of_ennreal_conv _ _ _ h_enn (rhpgMeasure_ne_top_conv m n ν _)
  rwa [ENNReal.toReal_ofReal h1mδ] at h1

section L2OpNormBridge

open scoped Matrix.Norms.L2Operator

private noncomputable def l2OpNormConv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ℝ :=
  ‖M‖

private lemma l2OpNormConv_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    l2OpNormConv M = ‖M‖ := rfl

end L2OpNormBridge

private lemma stage_prop_sample_l2_of_uniform_conv {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {N h : ℕ} (hh : h < N) (Kinit : ℕ → Matrix m n ℝ) (Ktail : ℕ → Matrix m n ℝ)
    (hδ_tail : ∀ s, h < s → s < N →
      l2OpNormConv (rhpgPolicyError A B Q R QN N Ktail s) ≤ rhpgErrorTol A B R QN Pstar hR ε)
    {r η : ℝ} (hr : r ≠ 0) (hη0 : 0 < η)
    (hη_le : η ≤ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε δ)
    {T : ℕ}
    (hT_lo : rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit η ε δ ≤ T) :
    1 - δ ≤ (rhpgStageMeasure m n ν).real {ω |
      l2OpNormConv (rhpgIterates A B Q R QN N Ktail h r η x₀ (Kinit h) T ω -
        rhpgOptGain A B Q R QN N Ktail h) ≤ rhpgErrorTol A B R QN Pstar hR ε} := by
  let tol := rhpgErrorTol A B R QN Pstar hR ε
  let α_lo := rhpgUniformStrongConvexity hR hS₀
  let L_hi := rhpgUniformSmoothness B R QN Pstar hS₀
  let D₀_hi := rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit
  have htol_pos : 0 < tol := rhpgErrorTol_pos A B QN hQ hR hP hdare hε
  have hα_pos : 0 < α_lo := rhpgUniformStrongConvexity_pos hR hS₀
  have hL_pos : 0 < L_hi := rhpgUniformSmoothness_pos B QN Pstar hR hS₀
  have hD_pos : 0 < D₀_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hQN_psd : QN.PosSemidef := add_sub_cancel Pstar QN ▸ hP.add hQN
  obtain ⟨hα_le, hL_le, hBl, hBh, hK_sq, hD₀⟩ :=
    stage_uniform_bounds_hold ν x₀ A B hQ hR hP hdare hQN hS₀ hε hh Kinit Ktail hδ_tail
  exact stage_prop_sample_l2_of_bounds hx₀_meas hx₀ A B hQ.posSemidef hR hQN_psd hS₀
    hh Ktail hr (Kinit h) hα_pos hL_pos hD_pos htol_pos hδ
    hα_le hL_le hBl hBh hK_sq hD₀ hη0 hη_le hT_lo

private lemma rhpgLyapBack_congr {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {K₁ K₂ : ℕ → Matrix m n ℝ} (k : ℕ)
    (hcongr : ∀ s, N - k ≤ s → K₁ s = K₂ s) :
    rhpgLyapBack A B Q R QN N K₁ k = rhpgLyapBack A B Q R QN N K₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rhpgLyapBack_succ, rhpgLyapBack_succ, hcongr (N - (k + 1)) le_rfl,
      ih fun s hs ↦ hcongr s (by omega)]

private lemma rhpgLyap_congr_of_ge {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {K₁ K₂ : ℕ → Matrix m n ℝ} (t : ℕ)
    (hcongr : ∀ s, t ≤ s → K₁ s = K₂ s) :
    rhpgLyap A B Q R QN N K₁ t = rhpgLyap A B Q R QN N K₂ t := by
  rw [rhpgLyap_apply, rhpgLyap_apply]
  by_cases ht : t ≤ N
  · exact rhpgLyapBack_congr A B Q R QN N (N - t) fun s hs ↦ hcongr s (by omega)
  · have hzero : N - t = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge ht)
    rw [hzero]
    rfl

private lemma rhpgOptGain_congr_of_ge {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {K₁ K₂ : ℕ → Matrix m n ℝ} (t : ℕ)
    (hcongr : ∀ s, t + 1 ≤ s → K₁ s = K₂ s) :
    rhpgOptGain A B Q R QN N K₁ t = rhpgOptGain A B Q R QN N K₂ t := by
  rw [rhpgOptGain_apply, rhpgOptGain_apply, rhpgLyap_congr_of_ge A B Q R QN N (t + 1) hcongr]

private lemma rhpgPolicyError_congr_of_ge {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {K₁ K₂ : ℕ → Matrix m n ℝ} (t : ℕ)
    (hcongr : ∀ s, t ≤ s → K₁ s = K₂ s) :
    rhpgPolicyError A B Q R QN N K₁ t = rhpgPolicyError A B Q R QN N K₂ t := by
  rw [rhpgPolicyError_apply, rhpgPolicyError_apply, hcongr t le_rfl,
    rhpgOptGain_congr_of_ge A B Q R QN N t fun s hs ↦ hcongr s (by omega)]

private lemma rhpgAlgorithmBack_eq_of_lt {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (ω : ℕ → ℕ → RhpgDir m n × Ω₀) (d s : ℕ) (hs : s < N - d) :
    rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d s = Kinit s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hne : s ≠ N - (d + 1) := by omega
    rw [rhpgAlgorithmBack_succ]
    simp only [hne, ↓reduceIte]
    exact ih (by omega)

private lemma rhpgAlgorithmBack_congr_Ici {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (x₀ : Ω₀ → n → ℝ)
    (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    {ω₁ ω₂ : ℕ → ℕ → RhpgDir m n × Ω₀} (d : ℕ)
    (hcongr : ∀ t ∈ Set.Ici (N - d), ω₁ t = ω₂ t) :
    rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω₁ d =
      rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω₂ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have htail : rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω₁ d =
        rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω₂ d :=
      ih fun t ht ↦ hcongr t (Set.mem_Ici.mpr (by have := Set.mem_Ici.mp ht; omega))
    ext s i j
    rw [rhpgAlgorithmBack_succ, rhpgAlgorithmBack_succ, htail]
    by_cases hs : s = N - (d + 1)
    · subst hs
      simp only [↓reduceIte, hcongr (N - (d + 1)) (Set.mem_Ici.mpr le_rfl)]
    · simp only [hs, ↓reduceIte]

private lemma measurable_matrix_inv {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) := by
  have heq : (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) =
      fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j; rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv]
  rw [heq]
  have hdet : Continuous (Matrix.det : Matrix m m ℝ → ℝ) := by
    have hfun : (Matrix.det : Matrix m m ℝ → ℝ) =
        fun M ↦ ∑ σ : Equiv.Perm m, Equiv.Perm.sign σ • ∏ i : m, M (σ i) i :=
      funext Matrix.det_apply
    rw [hfun]
    exact continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul
      (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).comp (continuous_apply (σ i))) _
  have hadj : Continuous (Matrix.adjugate : Matrix m m ℝ → Matrix m m ℝ) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simp only [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ ↦ Continuous.const_smul
      (continuous_finsetProd _ fun k _ ↦ ?_) _
    simp only [Matrix.updateRow_apply]
    by_cases hk : σ k = j
    · simp only [hk, ↓reduceIte]; exact continuous_const
    · simp only [hk, ↓reduceIte]; exact (continuous_apply k).comp (continuous_apply (σ k))
  exact hdet.measurable.inv.smul hadj.measurable

private lemma measurable_matrix_mul {p q r α : Type*} [Fintype q] [MeasurableSpace α]
    {f : α → Matrix p q ℝ} {g : α → Matrix q r ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ f a * g a) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hf)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hg))

private lemma measurable_matrix_transpose {p q α : Type*} [MeasurableSpace α]
    {f : α → Matrix p q ℝ} (hf : Measurable f) :
    Measurable (fun a ↦ (f a)ᵀ) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hf)

private lemma measurable_rhpgLyapBack {n m α : Type*} [Fintype n] [Fintype m] [MeasurableSpace α]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {Ktail : α → ℕ → Matrix m n ℝ}
    (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (k : ℕ) :
    Measurable (fun a ↦ rhpgLyapBack A B Q R QN N (Ktail a) k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp_rw [rhpgLyapBack_succ, Matrix.lyapunovStep_def]
    have hK := hKtail (N - (k + 1))
    have hABK : Measurable (fun a ↦ A - B * Ktail a (N - (k + 1))) :=
      measurable_const.sub (measurable_matrix_mul measurable_const hK)
    exact ((measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_transpose hABK) ih) hABK).add
      (measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_transpose hK)
        measurable_const) hK)).add measurable_const

private lemma measurable_rhpgOptGain {n m α : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [MeasurableSpace α] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) {Ktail : α → ℕ → Matrix m n ℝ}
    (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (t : ℕ) :
    Measurable (fun a ↦ rhpgOptGain A B Q R QN N (Ktail a) t) := by
  simp_rw [rhpgOptGain_apply, rhpgLyap_apply, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  have hP := measurable_rhpgLyapBack A B Q R QN N hKtail (N - (t + 1))
  have hS : Measurable (fun a ↦ R + Bᵀ * rhpgLyapBack A B Q R QN N (Ktail a) (N - (t + 1)) * B) :=
    measurable_const.add (measurable_matrix_mul (measurable_matrix_mul measurable_const hP)
      measurable_const)
  exact measurable_matrix_mul (measurable_matrix_inv.comp hS)
    (measurable_matrix_mul (measurable_matrix_mul measurable_const hP) measurable_const)

private lemma measurable_rhpgPolicyError {n m α : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [MeasurableSpace α] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ) {Ktail : α → ℕ → Matrix m n ℝ}
    (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (t : ℕ) :
    Measurable (fun a ↦ rhpgPolicyError A B Q R QN N (Ktail a) t) := by
  simp_rw [rhpgPolicyError_apply]
  exact (hKtail t).sub (measurable_rhpgOptGain A B Q R QN N hKtail t)

private lemma measurable_closedLoopStateTV_param {n m α : Type*} [Fintype n] [Fintype m]
    [MeasurableSpace α] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Ktail : α → ℕ → Matrix m n ℝ} (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s))
    (h s : ℕ) :
    Measurable (fun q : α × Matrix m n ℝ × (n → ℝ) ↦
      closedLoopStateTV A B (fun t ↦ if t = 0 then q.2.1 else Ktail q.1 (h + t)) q.2.2 s) := by
  induction s with
  | zero =>
    simp only [closedLoopStateTV_zero]
    exact measurable_snd.comp measurable_snd
  | succ s ih =>
    simp only [closedLoopStateTV_succ]
    refine Measurable.of_eval fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    have hK : Measurable (fun q : α × Matrix m n ℝ × (n → ℝ) ↦
        (A - B * (if s = 0 then q.2.1 else Ktail q.1 (h + s))) i j) := by
      by_cases hs : s = 0
      · simp only [hs, ↓reduceIte]
        have hM : Measurable (fun q : α × Matrix m n ℝ × (n → ℝ) ↦ A - B * q.2.1) :=
          measurable_const.sub (measurable_matrix_mul measurable_const
            (measurable_fst.comp measurable_snd))
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)
      · simp only [hs, ↓reduceIte]
        have hM : Measurable (fun q : α × Matrix m n ℝ × (n → ℝ) ↦ A - B * Ktail q.1 (h + s)) :=
          measurable_const.sub (measurable_matrix_mul measurable_const
            ((hKtail (h + s)).comp measurable_fst))
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)
    exact hK.mul ((measurable_pi_apply j).comp ih)

private lemma measurable_rhpgStageSampleCost_param {n m α : Type*} [Fintype n] [Fintype m]
    [MeasurableSpace α] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (QN : Matrix n n ℝ) (N : ℕ)
    {Ktail : α → ℕ → Matrix m n ℝ} (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (h : ℕ) :
    Measurable (fun q : α × Matrix m n ℝ × (n → ℝ) ↦
      rhpgStageSampleCost A B Q R QN N (Ktail q.1) h q.2.1 q.2.2) := by
  simp_rw [rhpgStageSampleCost_apply]
  refine Measurable.add (Finset.measurable_sum _ fun s _ ↦ ?_) ?_
  · have hx := measurable_closedLoopStateTV_param A B hKtail h s
    have hK_s : Measurable (fun q : α × Matrix m n ℝ × (n → ℝ) ↦
        if s = 0 then q.2.1 else Ktail q.1 (h + s)) := by
      by_cases hs : s = 0
      · simp only [hs, ↓reduceIte]; exact measurable_fst.comp measurable_snd
      · simp only [hs, ↓reduceIte]; exact (hKtail (h + s)).comp measurable_fst
    have hM : Measurable (fun q : α × Matrix m n ℝ × (n → ℝ) ↦
        Q + (if s = 0 then q.2.1 else Ktail q.1 (h + s))ᵀ * R *
          (if s = 0 then q.2.1 else Ktail q.1 (h + s))) :=
      measurable_const.add (measurable_matrix_mul
        (measurable_matrix_mul (measurable_matrix_transpose hK_s) measurable_const) hK_s)
    refine Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hx).mul ?_
    exact Finset.measurable_sum _ fun j _ ↦
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).mul
        ((measurable_pi_apply j).comp hx))
  · have hxN := measurable_closedLoopStateTV_param A B hKtail h (N - h)
    exact Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp hxN).mul
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ((measurable_pi_apply j).comp hxN))

private lemma measurable_rhpgTwoPointGrad_param {n m Ω₀ α : Type*} [Fintype n] [Fintype m]
    [MeasurableSpace Ω₀] [MeasurableSpace α] {x₀ : Ω₀ → n → ℝ} (hx₀ : Measurable x₀)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {Ktail : α → ℕ → Matrix m n ℝ}
    (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (h : ℕ) (r : ℝ) :
    Measurable (fun q : α × Matrix m n ℝ × (RhpgDir m n × Ω₀) ↦
      rhpgTwoPointGrad A B Q R QN N (Ktail q.1) h r x₀ q.2.1 q.2.2) := by
  have heq : (fun q : α × Matrix m n ℝ × (RhpgDir m n × Ω₀) ↦
      rhpgTwoPointGrad A B Q R QN N (Ktail q.1) h r x₀ q.2.1 q.2.2) =
      fun q ↦ (((Fintype.card m * Fintype.card n : ℕ) : ℝ) / (2 * r) *
        (rhpgStageSampleCost A B Q R QN N (Ktail q.1) h
            (q.2.1 + r • (q.2.2.1 : Matrix m n ℝ)) (x₀ q.2.2.2) -
          rhpgStageSampleCost A B Q R QN N (Ktail q.1) h
            (q.2.1 - r • (q.2.2.1 : Matrix m n ℝ)) (x₀ q.2.2.2))) •
        (q.2.2.1 : Matrix m n ℝ) := by
    ext q i j
    exact congrFun (congrFun (rhpgTwoPointGrad_eq_formula A B Q R QN N (Ktail q.1) h r x₀
      q.2.1 q.2.2) i) j
  rw [heq]
  have hcost := measurable_rhpgStageSampleCost_param A B Q R QN N hKtail h
  have hu : Measurable (fun q : α × Matrix m n ℝ × (RhpgDir m n × Ω₀) ↦
      (q.2.2.1 : Matrix m n ℝ)) :=
    continuous_subtype_val.measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hx : Measurable (fun q : α × Matrix m n ℝ × (RhpgDir m n × Ω₀) ↦ x₀ q.2.2.2) :=
    hx₀.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hK : Measurable (fun q : α × Matrix m n ℝ × (RhpgDir m n × Ω₀) ↦ q.2.1) :=
    measurable_fst.comp measurable_snd
  have hplus := hcost.comp (measurable_fst.prodMk ((hK.add (hu.const_smul r)).prodMk hx))
  have hminus := hcost.comp (measurable_fst.prodMk ((hK.sub (hu.const_smul r)).prodMk hx))
  exact (measurable_const.mul (hplus.sub hminus)).smul hu

private lemma measurable_rhpgIterates_param {n m Ω₀ α : Type*} [Fintype n] [Fintype m]
    [MeasurableSpace Ω₀] [MeasurableSpace α] {x₀ : Ω₀ → n → ℝ} (hx₀ : Measurable x₀)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) {Ktail : α → ℕ → Matrix m n ℝ}
    (hKtail : ∀ s, Measurable (fun a ↦ Ktail a s)) (h : ℕ) (r η : ℝ)
    (Kinit : Matrix m n ℝ) (t : ℕ) :
    Measurable (fun q : α × (ℕ → RhpgDir m n × Ω₀) ↦
      rhpgIterates A B Q R QN N (Ktail q.1) h r η x₀ Kinit t q.2) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    have hg := measurable_rhpgTwoPointGrad_param hx₀ A B Q R QN N hKtail h r
    have hωk : Measurable (fun q : α × (ℕ → RhpgDir m n × Ω₀) ↦ q.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    exact ih.sub ((hg.comp (measurable_fst.prodMk (ih.prodMk hωk))).const_smul η)

private lemma measurable_rhpgAlgorithmBack {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [MeasurableSpace Ω₀] {x₀ : Ω₀ → n → ℝ} (hx₀ : Measurable x₀)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (QN : Matrix n n ℝ) (N : ℕ) (r η : ℕ → ℝ) (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (d s : ℕ) :
    Measurable (fun ω : ℕ → ℕ → RhpgDir m n × Ω₀ ↦
      rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d s) := by
  induction d generalizing s with
  | zero => exact measurable_const
  | succ d ih =>
    simp_rw [rhpgAlgorithmBack_succ]
    by_cases hs : s = N - (d + 1)
    · subst hs
      simp only [↓reduceIte]
      have hit := measurable_rhpgIterates_param hx₀ A B Q R QN N
        (Ktail := fun ω u ↦ rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d u)
        (fun u ↦ ih u) (N - (d + 1)) (r (N - (d + 1))) (η (N - (d + 1)))
        (Kinit (N - (d + 1))) (T (N - (d + 1)))
      exact hit.comp (measurable_id.prodMk (measurable_pi_apply (N - (d + 1))))
    · simp only [hs, ↓reduceIte]
      exact ih s

end EndToEndHelpers

/-! ### Section 2: End-to-End Algorithm 1 Convergence & Closed-Loop Stability -/

section EndToEndMain

open scoped Matrix.Norms.L2Operator

/-- **End-to-End $N$-Stage Sample Complexity of Receding-Horizon Policy Gradient (`algorithm.tex`,
Algorithm 1 & Section 3.3, lines 89–90)**:
Under $Q \succ 0$, $R \succ 0$, stabilizing DARE solution $P^* \succeq 0$, $Q_N \succeq P^*$,
$\Sigma_0 = \mathbb{E}[x_0 x_0^\top] \succ 0$ with finite fourth moments, horizon
$N \ge \max\{1, N_0^{\mathrm{DP}}(\varepsilon)\}$, nonzero smoothing radii $r_h \ne 0$, stepsizes
$0 < \eta_h \le \eta_{\max}(\varepsilon, \delta)$ (`O(ε^2)`), and inner-loop iterations
$T_h \ge T_{\mathrm{unif}}(\varepsilon, \delta)$ (`O(ε^{-2} \log(1 / (δ \varepsilon^2)))`),
Algorithm 1 outputs $K_{0, T_0}$ satisfying $\|K_{0, T_0} - K^*\|_2 \le \varepsilon$ with
probability at least $1 - N \delta$. -/
theorem theorem_rhpg_end_to_end {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (r η : ℕ → ℝ) (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (hr : ∀ h < N, r h ≠ 0)
    (hη0 : ∀ h < N, 0 < η h)
    (hη_le : ∀ h < N, η h ≤ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε δ)
    (hT_lo : ∀ h < N, rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit (η h) ε δ ≤ T h) :
    1 - (N : ℝ) * δ ≤ (rhpgMeasure m n ν).real {ω |
      ‖rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω 0 - Matrix.lqrGain A B R Pstar‖ ≤ ε} := by
  let μ_all := rhpgMeasure m n ν
  let tol := rhpgErrorTol A B R QN Pstar hR ε
  let α_lo := rhpgUniformStrongConvexity hR hS₀
  let L_hi := rhpgUniformSmoothness B R QN Pstar hS₀
  let D₀_hi := rhpgUniformInitSuboptCap A B QN Pstar hR hS₀ N Kinit
  have htol_pos : 0 < tol := rhpgErrorTol_pos A B QN hQ hR hP hdare hε
  have hα_pos : 0 < α_lo := rhpgUniformStrongConvexity_pos hR hS₀
  have hL_pos : 0 < L_hi := rhpgUniformSmoothness_pos B QN Pstar hR hS₀
  have hD_pos : 0 < D₀_hi := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  obtain ⟨u₀_dir⟩ := nonempty_rhpgDir_conv m n
  obtain ⟨ω₀_init⟩ := Measure.nonempty_of_neZero ν
  let p₀ : ℕ → RhpgDir m n × Ω₀ := fun _ ↦ (u₀_dir, ω₀_init)
  let Good : ℕ → Set (ℕ → ℕ → RhpgDir m n × Ω₀) := fun d ↦
    {ω | ∀ s, N - d ≤ s → s < N →
      ‖rhpgPolicyError A B Q R QN N (rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d) s‖ ≤ tol}
  have hGood_meas : ∀ d, MeasurableSet (Good d) := fun d ↦ by
    have heq : Good d = ⋂ s ∈ Finset.Ico (N - d) N,
        {ω | ‖rhpgPolicyError A B Q R QN N
          (rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d) s‖ ≤ tol} := by
      ext ω; simp [Good, Finset.mem_Ico]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun s _ ↦ ?_
    have hm := measurable_rhpgPolicyError A B Q R QN N
      (Ktail := fun ω u ↦ rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d u)
      (fun u ↦ measurable_rhpgAlgorithmBack hx₀_meas A B Q R QN N r η Kinit T d u) s
    exact measurableSet_le hm.norm measurable_const
  have hind_d : ∀ d ≤ N, 1 - (d : ℝ) * δ ≤ μ_all.real (Good d) := by
    intro d hdN
    induction d with
    | zero =>
      have huniv : Good 0 = Set.univ := by
        ext ω; simp only [Good, Nat.sub_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro s hs1 hs2; omega
      rw [huniv, rhpgMeasure_real_univ_conv]; simp
    | succ d ih =>
      have hd_lt : d < N := Nat.lt_of_succ_le hdN
      have ih_d := ih hd_lt.le
      rcases le_or_gt (1 - ((d + 1 : ℕ) : ℝ) * δ) 0 with hnonpos | hpos
      · exact hnonpos.trans measureReal_nonneg
      · have h1mδ_pos : 0 < 1 - δ := by
          have : (0 : ℝ) ≤ (d : ℝ) * δ := mul_nonneg (Nat.cast_nonneg d) hδ.le
          push_cast at hpos; linarith
        have h1mdδ_pos : 0 < 1 - (d : ℝ) * δ := by
          push_cast at hpos; linarith
        let h : ℕ := N - (d + 1)
        have hhN : h < N := by dsimp [h]; omega
        have hNd : N - d = h + 1 := by dsimp [h]; omega
        let extendTail : (Set.Ioi h → ℕ → RhpgDir m n × Ω₀) →
            (ℕ → ℕ → RhpgDir m n × Ω₀) :=
          fun f t ↦ if ht : t ∈ Set.Ioi h then f ⟨t, ht⟩ else p₀
        have hext_meas : Measurable extendTail := by
          refine Measurable.of_eval fun t ↦ ?_
          by_cases ht : t ∈ Set.Ioi h
          · simp only [extendTail, ht, ↓reduceDIte]
            exact measurable_pi_apply (⟨t, ht⟩ : Set.Ioi h)
          · simp only [extendTail, ht, ↓reduceDIte]
            exact measurable_const
        let KtailOf : (Set.Ioi h → ℕ → RhpgDir m n × Ω₀) → ℕ → Matrix m n ℝ :=
          fun f ↦ rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T (extendTail f) d
        have hKtailOf_meas : ∀ s, Measurable (fun f ↦ KtailOf f s) := fun s ↦
          (measurable_rhpgAlgorithmBack hx₀_meas A B Q R QN N r η Kinit T d s).comp hext_meas
        have hKtail_eq : ∀ ω,
            rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d =
              KtailOf ((Set.Ioi h).domRestrict ω) := fun ω ↦ by
          refine rhpgAlgorithmBack_congr_Ici A B Q R QN N r η x₀ Kinit T d fun t ht ↦ ?_
          have ht_gt : t ∈ Set.Ioi h := by
            rw [Set.mem_Ici, hNd] at ht; exact Set.mem_Ioi.mpr (by omega)
          dsimp only [extendTail, Set.domRestrict_apply]
          simp only [ht_gt, ↓reduceDIte]
        let G_tail : Set (Set.Ioi h → ℕ → RhpgDir m n × Ω₀) :=
          {f | ∀ s, h + 1 ≤ s → s < N →
            ‖rhpgPolicyError A B Q R QN N (KtailOf f) s‖ ≤ tol}
        have hG_tail_meas : MeasurableSet G_tail := by
          have heq : G_tail = ⋂ s ∈ Finset.Ico (h + 1) N,
              {f | ‖rhpgPolicyError A B Q R QN N (KtailOf f) s‖ ≤ tol} := by
            ext f; simp [G_tail, Finset.mem_Ico]
          rw [heq]
          refine Finset.measurableSet_biInter _ fun s _ ↦ ?_
          have hm := measurable_rhpgPolicyError A B Q R QN N hKtailOf_meas s
          exact measurableSet_le hm.norm measurable_const
        have hGood_eq : Good d = (Set.Ioi h).domRestrict ⁻¹' G_tail := by
          ext ω; simp only [Good, G_tail, hNd, Set.mem_ofPred_eq, Set.mem_preimage, hKtail_eq ω]
        let Ψ : (Set.Ioi h → ℕ → RhpgDir m n × Ω₀) × (ℕ → RhpgDir m n × Ω₀) → ℝ := fun q ↦
          ‖rhpgIterates A B Q R QN N (KtailOf q.1) h (r h) (η h) x₀ (Kinit h) (T h) q.2 -
            rhpgOptGain A B Q R QN N (KtailOf q.1) h‖
        have hΨ_meas : Measurable Ψ := by
          have hit := measurable_rhpgIterates_param hx₀_meas A B Q R QN N hKtailOf_meas
            h (r h) (η h) (Kinit h) (T h)
          have hopt : Measurable (fun q : (Set.Ioi h → ℕ → RhpgDir m n × Ω₀) ×
              (ℕ → RhpgDir m n × Ω₀) ↦ rhpgOptGain A B Q R QN N (KtailOf q.1) h) :=
            (measurable_rhpgOptGain A B Q R QN N hKtailOf_meas h).comp measurable_fst
          exact continuous_norm.measurable.comp (hit.sub hopt)
        have hGood_succ_eq : Good (d + 1) =
            Good d ∩ ((fun ω ↦ ((Set.Ioi h).domRestrict ω, ω h)) ⁻¹' {q | Ψ q ≤ tol}) := by
          ext ω
          simp only [Good, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
          constructor
          · intro hall
            refine ⟨fun s hs1 hs2 ↦ ?_, ?_⟩
            · have hs_ne : s ≠ h := by omega
              have hcongr : ∀ t, s ≤ t →
                  rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1) t =
                    rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d t := fun t ht ↦ by
                rw [rhpgAlgorithmBack_succ]
                simp only [show t ≠ N - (d + 1) by omega, ↓reduceIte]
              rw [← rhpgPolicyError_congr_of_ge A B Q R QN N s hcongr]
              exact hall s (by omega) hs2
            · have h_step := hall h le_rfl hhN
              have heq_alg : rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1) h =
                  rhpgIterates A B Q R QN N
                    (rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d)
                    h (r h) (η h) x₀ (Kinit h) (T h) (ω h) := by
                rw [rhpgAlgorithmBack_succ]
                simp only [show h = N - (d + 1) by omega, ↓reduceIte]
              have hcongr : ∀ t, h + 1 ≤ t →
                  rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1) t =
                    rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d t := fun t ht ↦ by
                rw [rhpgAlgorithmBack_succ]
                simp only [show t ≠ N - (d + 1) by omega, ↓reduceIte]
              have heq_opt : rhpgOptGain A B Q R QN N
                  (rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1)) h =
                  rhpgOptGain A B Q R QN N
                    (rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d) h :=
                rhpgOptGain_congr_of_ge A B Q R QN N h hcongr
              dsimp only [Ψ]
              rw [← hKtail_eq ω, ← heq_alg, ← heq_opt]
              exact h_step
          · rintro ⟨hd_ok, hstep_ok⟩ s hs1 hs2
            by_cases hsh : s = h
            · subst hsh
              have heq_alg : rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1) h =
                  rhpgIterates A B Q R QN N
                    (rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d)
                    h (r h) (η h) x₀ (Kinit h) (T h) (ω h) := by
                rw [rhpgAlgorithmBack_succ]
                simp only [show h = N - (d + 1) by omega, ↓reduceIte]
              have hcongr : ∀ t, h + 1 ≤ t →
                  rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1) t =
                    rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d t := fun t ht ↦ by
                rw [rhpgAlgorithmBack_succ]
                simp only [show t ≠ N - (d + 1) by omega, ↓reduceIte]
              have heq_opt : rhpgOptGain A B Q R QN N
                  (rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1)) h =
                  rhpgOptGain A B Q R QN N
                    (rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d) h :=
                rhpgOptGain_congr_of_ge A B Q R QN N h hcongr
              rw [rhpgPolicyError_apply, heq_alg, heq_opt, hKtail_eq ω]
              exact hstep_ok
            · have hcongr : ∀ t, s ≤ t →
                  rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω (d + 1) t =
                    rhpgAlgorithmBack A B Q R QN N r η x₀ Kinit T ω d t := fun t ht ↦ by
                rw [rhpgAlgorithmBack_succ]
                simp only [show t ≠ N - (d + 1) by omega, ↓reduceIte]
              rw [rhpgPolicyError_congr_of_ge A B Q R QN N s hcongr]
              exact hd_ok s (by omega) hs2
        let E_set : Set ((Set.Ioi h → ℕ → RhpgDir m n × Ω₀) × (ℕ → RhpgDir m n × Ω₀)) :=
          {q | Ψ q ≤ tol}
        have hE_meas : MeasurableSet E_set := measurableSet_le hΨ_meas measurable_const
        have h_real : (1 - δ) * μ_all.real (Good d) ≤ μ_all.real (Good (d + 1)) := by
          rw [hGood_succ_eq, hGood_eq]
          refine rhpgMeasure_real_succ_le_conv m n Ω₀ ν h hG_tail_meas hE_meas h1mδ_pos.le
            fun f hf ↦ ?_
          have hsub : {ω | l2OpNormConv
                (rhpgIterates A B Q R QN N (KtailOf f) h (r h) (η h) x₀ (Kinit h) (T h) ω -
                  rhpgOptGain A B Q R QN N (KtailOf f) h) ≤ tol} ⊆
              Prod.mk f ⁻¹' E_set := fun _ hω ↦ hω
          exact (stage_prop_sample_l2_of_uniform_conv hx₀_meas hx₀ A B hQ hR hP hdare hQN hS₀
            hε hδ hhN Kinit (KtailOf f) hf (hr h hhN) (hη0 h hhN) (hη_le h hhN)
            (hT_lo h hhN)).trans
            (measureReal_mono hsub (rhpgStageMeasure_ne_top_conv m n ν _))
        have h_alg : 1 - ((d + 1 : ℕ) : ℝ) * δ ≤ (1 - δ) * (1 - (d : ℝ) * δ) := by
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg d) (sq_nonneg δ)]
        exact h_alg.trans ((mul_le_mul_of_nonneg_left ih_d h1mδ_pos.le).trans h_real)
  have hGood_N := hind_d N le_rfl
  refine hGood_N.trans (measureReal_mono (fun ω hω ↦ ?_) (rhpgMeasure_ne_top_conv m n ν _))
  exact theorem_LQR_DP A B hQ hR hP hdare hQN hε hN1 hN0
    (rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω) fun h hhN ↦ by
      have h0 := hω h (by omega) hhN
      simpa only [rhpgAlgorithm_def] using h0

/-- **End-to-End Closed-Loop Stability of Receding-Horizon Policy Gradient (`algorithm.tex`,
Section 3.3, lines 89–90 & Theorem 3.2)**:
Under the hypotheses of `theorem_rhpg_end_to_end`, if $\varepsilon > 0$ satisfies the stability
margin $\sqrt{\kappa_{P^*}} \|B\|_2 \varepsilon < 1 - \|A - B K^*\|_*$, then the policy $K_{0, T_0}$
returned by Algorithm 1 is closed-loop Schur stabilizing ($K_{0, T_0} \in \mathcal{K}$) with
probability at least $1 - N \delta$. -/
theorem theorem_rhpg_end_to_end_stabilizing {n m Ω₀ : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] [Nonempty n] [Nonempty m] [MeasurableSpace Ω₀]
    {ν : Measure Ω₀} [IsProbabilityMeasure ν] {x₀ : Ω₀ → n → ℝ}
    (hx₀_meas : Measurable x₀) (hx₀ : ∀ i : n, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pstar QN : Matrix n n ℝ} (hQ : Q.PosDef) (hR : R.PosDef) (hP : Pstar.PosSemidef)
    (hdare : Matrix.riccatiStep A B Q R Pstar = Pstar) (hQN : (QN - Pstar).PosSemidef)
    (hS₀ : (vecSecondMoment ν x₀).PosDef) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hN0 : (N : ℝ) ≥ rhpgHorizon A B R QN Pstar hR ε)
    (r η : ℕ → ℝ) (Kinit : ℕ → Matrix m n ℝ) (T : ℕ → ℕ)
    (hr : ∀ h < N, r h ≠ 0)
    (hη0 : ∀ h < N, 0 < η h)
    (hη_le : ∀ h < N, η h ≤ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ ε δ)
    (hT_lo : ∀ h < N, rhpgUniformStageIters A B QN Pstar hR hS₀ N Kinit (η h) ε δ ≤ T h)
    (hball : √(Pstar.l2CondNumber) * ‖B‖ * ε <
      1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar)) :
    1 - (N : ℝ) * δ ≤ (rhpgMeasure m n ν).real {ω |
      rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω 0 ∈ stabilizingPolicies A B} := by
  have hend := theorem_rhpg_end_to_end hx₀_meas hx₀ A B hQ hR hP hdare hQN hS₀ hε hδ
    hN1 hN0 r η Kinit T hr hη0 hη_le hT_lo
  refine hend.trans (measureReal_mono (fun ω hω ↦ ?_) (rhpgMeasure_ne_top_conv m n ν _))
  exact (Matrix.isSchurStable_closedLoop_of_l2_opNorm_sub A B (Matrix.lqrGain A B R Pstar)
    (rhpgAlgorithm A B Q R QN N r η x₀ Kinit T ω 0)
    (Matrix.posDef_of_dare_of_posDef hQ hR hP hdare)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hω (by positivity)) hball)).2

end EndToEndMain

/-! ### Section 3: Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

open scoped Matrix.Norms.L2Operator

/-- **Intended-domain non-vacuity witness for RHPG sample complexity and cold-start stabilization**:
on `Fin 1` with open-loop unstable plant $A = (2)$ ($\neg A.\mathrm{IsSchurStable}$), $B = (1)$,
$Q = (1)$, $R = (1)$, stabilizing DARE solution $P^* = (2 + \sqrt{5})$, $Q_N = P^*$, Rademacher
initial state $x_0 \in \{\pm 1\}$ ($\Sigma_0 = I \succ 0$), horizon $N = 2$, and unstable zero
initialization $K_{\mathrm{init}} \equiv 0 \notin \mathcal{K}$, every stage iteration count
$T_h \ge T_{\mathrm{unif}}$ achieves $\|K_{0, T_0} - K^*\|_2 \le 1/20$ and
$K_{0, T_0} \in \mathcal{K}$ simultaneously with probability at least $1 / 2$. -/
theorem exists_rhpg_sample_complexity_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pstar : Matrix (Fin 1) (Fin 1) ℝ := (2 + √5) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let QN : Matrix (Fin 1) (Fin 1) ℝ := Pstar
    let ν : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let x₀ : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else -1
    let Kinit : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    ∃ (_hQ : Q.PosDef) (hR : R.PosDef) (_hP : Pstar.PosSemidef)
      (_hdare : Matrix.riccatiStep A B Q R Pstar = Pstar)
      (_hQN : (QN - Pstar).PosSemidef) (hS₀ : (vecSecondMoment ν x₀).PosDef)
      (_hν : IsProbabilityMeasure ν),
      ¬ A.IsSchurStable ∧
      Kinit 0 ∉ stabilizingPolicies A B ∧
      0 < rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ (1 / 20) (1 / 4) ∧
      ∀ T : ℕ → ℕ,
        (∀ h < 2, rhpgUniformStageIters A B QN Pstar hR hS₀ 2 Kinit
          (rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ (1 / 20) (1 / 4))
          (1 / 20) (1 / 4) ≤ T h) →
        (1 / 2 : ℝ) ≤ (rhpgMeasure (Fin 1) (Fin 1) ν).real {ω |
          ‖rhpgAlgorithm A B Q R QN 2 (fun _ ↦ 1)
            (fun _ ↦ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ (1 / 20) (1 / 4))
            x₀ Kinit T ω 0 - Matrix.lqrGain A B R Pstar‖ ≤ 1 / 20 ∧
          rhpgAlgorithm A B Q R QN 2 (fun _ ↦ 1)
            (fun _ ↦ rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ (1 / 20) (1 / 4))
            x₀ Kinit T ω 0 ∈ stabilizingPolicies A B} := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Q : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let p : ℝ := 2 + √5
  let Pstar : Matrix (Fin 1) (Fin 1) ℝ := p • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let QN : Matrix (Fin 1) (Fin 1) ℝ := Pstar
  let ν : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let x₀ : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 1 else -1
  let Kinit : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
  have hsqrt5_sq : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt2 : 2 < √5 := by nlinarith [hsqrt5_sq, Real.sqrt_nonneg 5]
  have hsqrt5_lt3 : √5 < 3 := by nlinarith [hsqrt5_sq, Real.sqrt_nonneg 5]
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hQ : Q.PosDef := Matrix.PosDef.one
  have hR : R.PosDef := Matrix.PosDef.one
  have hP_pos : Pstar.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Pstar]) fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; simp [h])
    simpa [Pstar, dotProduct, Matrix.mulVec, sq, mul_left_comm] using
      mul_pos hp_pos (sq_pos_of_ne_zero hx0)
  have hP : Pstar.PosSemidef := hP_pos.posSemidef
  have hS_inv : (R + Bᵀ * Pstar * B)⁻¹ = Matrix.of ![![(1 + p)⁻¹]] := by
    have hS : R + Bᵀ * Pstar * B = Matrix.of ![![1 + p]] := by
      ext i j; fin_cases i; fin_cases j; simp [R, B, Pstar]
    rw [hS]
    refine Matrix.inv_eq_left_inv (Matrix.ext fun i j ↦ ?_)
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, inv_mul_cancel₀ (by linarith : 1 + p ≠ 0)]
  have hdare : Matrix.riccatiStep A B Q R Pstar = Pstar := by
    rw [Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, hS_inv]
    ext i j; fin_cases i; fin_cases j
    simp [A, B, Q, Pstar, Matrix.mul_apply]
    have h1p : 1 + p ≠ 0 := by linarith
    field_simp [h1p]
    dsimp [p]; ring_nf; rw [hsqrt5_sq]; ring
  have hQN : (QN - Pstar).PosSemidef := by
    dsimp [QN]; rw [sub_self]; exact Matrix.PosSemidef.zero
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hS₀_eq : vecSecondMoment ν x₀ = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [vecSecondMoment_apply]
    have hint_dirac : ∀ b : Bool,
        ∫ ω₀, x₀ ω₀ 0 * x₀ ω₀ 0 ∂Measure.dirac b = x₀ b 0 * x₀ b 0 := fun b ↦
      integral_dirac _ b
    have hsm : ∀ (c : ℝ≥0∞) (μ : Measure Bool),
        ∫ ω₀, x₀ ω₀ 0 * x₀ ω₀ 0 ∂(c • μ) = c.toReal • ∫ ω₀, x₀ ω₀ 0 * x₀ ω₀ 0 ∂μ :=
      fun c μ ↦ integral_smul_measure _ c
    have hhalf : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
    have hdirac_int : ∀ b : Bool,
        Integrable (fun ω₀ ↦ x₀ ω₀ 0 * x₀ ω₀ 0) (Measure.dirac b) := fun b ↦
      integrable_dirac (by simp [x₀])
    have hfin1 := (hdirac_int true).smul_measure hhalf
    have hfin2 := (hdirac_int false).smul_measure hhalf
    dsimp only [ν]
    rw [integral_add_measure hfin1 hfin2, hsm, hsm, hint_dirac, hint_dirac]
    simp [x₀]; norm_num
  have hS₀ : (vecSecondMoment ν x₀).PosDef := by
    rw [hS₀_eq]; exact Matrix.PosDef.one
  have hx₀_meas : Measurable x₀ := measurable_of_countable x₀
  have hx₀_lp : ∀ i : Fin 1, MemLp (fun ω₀ ↦ x₀ ω₀ i) 4 ν := fun i ↦
    MemLp.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun b ↦ by fin_cases i; cases b <;> simp [x₀])
  have hA_unstab : ¬ A.IsSchurStable := by
    intro hschur
    have hpow : ∀ k : ℕ, (A ^ k) 0 0 = (2 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]; simp [A, pow_succ]
    have htend : Tendsto (fun k : ℕ ↦ (A ^ k) 0 0) atTop (𝓝 0) := by
      simpa using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hschur) 0) 0
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds (htend.congr hpow)
      fun _ ↦ one_le_pow₀ (by norm_num)]
  have hKinit_unstab : Kinit 0 ∉ stabilizingPolicies A B := by
    rw [mem_stabilizingPolicies_iff]
    simpa [Kinit, B] using hA_unstab
  have hN0 : (2 : ℝ) ≥ rhpgHorizon A B R QN Pstar hR (1 / 20) := by
    rw [rhpgHorizon_def]
    have hzero : rhpgNormError Pstar (QN - Pstar) = 0 := by
      rw [rhpgNormError_apply]; dsimp [QN]; simp
    rw [hzero]; norm_num
  have hcond : Pstar.l2CondNumber = 1 := by
    rw [hP_pos.l2CondNumber_eq_eigenvalues₀_zero_div_last]
    have hidx : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card (Fin 1))) =
        ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
      Fin.ext (by simp)
    have hlam_pos : 0 < hP_pos.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      rw [← hP_pos.isHermitian.eigenvalues_apply_equivOfCardEq]
      exact hP_pos.eigenvalues_pos _
    rw [hidx, div_self hlam_pos.ne']
  have hB_norm : ‖B‖ = 1 := by simp [B]
  have hball : √(Pstar.l2CondNumber) * ‖B‖ * (1 / 20 : ℝ) <
      1 - Matrix.weightedOpNorm Pstar (A - B * Matrix.lqrGain A B R Pstar) := by
    rw [hcond, Real.sqrt_one, hB_norm, one_mul, one_mul]
    have hw_le := Matrix.weightedOpNorm_closedLoop_le_of_dare hQ hR hP hdare
    have hQ_min : hQ.isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 1 := by
      have hidx : (⟨Fintype.card (Fin 1) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :
          Fin (Fintype.card (Fin 1))) = ⟨0, Fintype.card_pos⟩ := Fin.ext (by simp)
      rw [hidx, ← Matrix.l2_opNorm_eq_eigenvalues₀_zero hQ.posSemidef]
      simp [Q]
    have hP_max : hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = p := by
      rw [← Matrix.l2_opNorm_eq_eigenvalues₀_zero hP]
      refine le_antisymm ?_ ?_
      · rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ hp_pos.le fun x ↦ ?_
        have h1 : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1)).trans
            LinearMap.toContinuousLinearMap Pstar) x‖ ^ 2 ≤ (p * ‖x‖) ^ 2 := by
          simp [Pstar, EuclideanSpace.norm_sq_eq, mul_pow]
        exact le_of_sq_le_sq h1 (by positivity)
      · have h := Matrix.norm_apply_le_l2_opNorm Pstar 0 0
        simpa only [Pstar, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          Real.norm_eq_abs, abs_of_pos hp_pos] using h
    rw [hQ_min, hP_max] at hw_le
    have hsqrt_lt : √(1 - 1 / p) < 9 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have hdiv : 1 / 5 < 1 / p := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hp_pos]
        dsimp [p]; linarith
      linarith
    linarith
  let η₀ := rhpgUniformMaxStepsize ν x₀ A B QN Pstar hR hS₀ (1 / 20) (1 / 4)
  have hη₀_pos : 0 < η₀ :=
    rhpgUniformMaxStepsize_pos ν x₀ A B hQ hR hP hdare hS₀ (by norm_num) (by norm_num)
  refine ⟨hQ, hR, hP, hdare, hQN, hS₀, hν, hA_unstab, hKinit_unstab, hη₀_pos, fun T hT_lo ↦ ?_⟩
  have hend := theorem_rhpg_end_to_end hx₀_meas hx₀_lp A B hQ hR hP hdare hQN hS₀
    (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 4) (by omega : 1 ≤ 2) hN0
    (fun _ ↦ 1) (fun _ ↦ η₀) Kinit T
    (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ hη₀_pos) (fun _ _ ↦ le_rfl) hT_lo
  refine (by norm_num : (1 / 2 : ℝ) ≤ 1 - (2 : ℕ) * (1 / 4)).trans
    (hend.trans (measureReal_mono (fun ω hω ↦ ⟨hω, ?_⟩)
      (rhpgMeasure_ne_top_conv (Fin 1) (Fin 1) ν _)))
  exact (Matrix.isSchurStable_closedLoop_of_l2_opNorm_sub A B (Matrix.lqrGain A B R Pstar)
    (rhpgAlgorithm A B Q R QN 2 (fun _ ↦ 1) (fun _ ↦ η₀) x₀ Kinit T ω 0)
    (Matrix.posDef_of_dare_of_posDef hQ hR hP hdare)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hω (by positivity)) hball)).2

end NonVacuityWitness

end Papers.arxiv_2302_13144
