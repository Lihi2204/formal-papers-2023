module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2303_11789.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-! # Operator-Valued Random Elements and Conditional Expectations (`arXiv:2303.11789v12`,
  App. B) -/
public section
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal
namespace Papers.arxiv_2303_11789
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### 1. Norm random elements, `InL0Sub` bridges, and simple-function measurability -/
private theorem measure_compl_eq_zero_of_eq_one [IsProbabilityMeasure P] {s : Set Ω}
    (hs : MeasurableSet[mΩ] s) (hP : P s = 1) : P sᶜ = 0 := by
  rw [measure_compl hs (measure_ne_top P s), measure_univ, hP, tsub_self]
private theorem measure_eq_one_of_compl_zero [IsProbabilityMeasure P] {s : Set Ω}
    (hs : MeasurableSet[mΩ] s) (hc : P sᶜ = 0) : P s = 1 := by
  have h := measure_add_measure_compl hs (μ := P); rwa [hc, add_zero, measure_univ] at h
private theorem isClosed_measurableSet_borel {α : Type*} {τ : TopologicalSpace α} {s : Set α}
    (hs : IsClosed[τ] s) : MeasurableSet[@borel α τ] s := by
  let : MeasurableSpace α := @borel α τ
  exact (MeasurableSpace.measurableSet_generateFrom hs.isOpen_compl).of_compl
private theorem isSeparable_univ_of_separableSpace (α : Type*) [TopologicalSpace α]
    [SeparableSpace α] : IsSeparable (univ : Set α) :=
  let ⟨D, hDc, hDd⟩ := exists_countable_dense α; ⟨D, hDc, fun x _ ↦ hDd x⟩

section NormElem
variable {X : Type*}
theorem InL0Sub.hm [TopologicalSpace X] {G : MeasurableSpace Ω} {f : Ω → X} (hf : InL0Sub P G f) :
    G ≤ mΩ := (inL0Sub_iff.mp hf).1
theorem InL0Sub.aestronglyMeasurable_of_le [TopologicalSpace X] {G : MeasurableSpace Ω} {f : Ω → X}
    (hf : InL0Sub P G f) : AEStronglyMeasurable[G] f P :=
  let ⟨_, h⟩ := inL0Sub_iff.mp hf; ⟨h.mk f, h.stronglyMeasurable_mk, ae_eq_of_ae_eq_trim h.ae_eq_mk⟩
theorem InL0Sub.aestronglyMeasurable [TopologicalSpace X] {G : MeasurableSpace Ω} {f : Ω → X}
    (hf : InL0Sub P G f) : AEStronglyMeasurable[mΩ] f P :=
  let ⟨hm, h⟩ := inL0Sub_iff.mp hf
  ⟨h.mk f, h.stronglyMeasurable_mk.mono hm, ae_eq_of_ae_eq_trim h.ae_eq_mk⟩
theorem InL0Sub.mono [TopologicalSpace X] {G₁ G₂ : MeasurableSpace Ω} {f : Ω → X}
    (hf : InL0Sub P G₁ f) (hle : G₁ ≤ G₂) (hG₂ : G₂ ≤ mΩ) : InL0Sub P G₂ f := by
  rcases inL0Sub_iff.mp hf with ⟨hm₁, h⟩
  obtain ⟨N, hNs, hNm, hPN⟩ := @exists_measurable_superset_of_null Ω G₁ (P.trim hm₁) _ h.ae_eq_mk
  refine inL0Sub_iff.mpr ⟨hG₂, (h.stronglyMeasurable_mk.mono hle).aestronglyMeasurable.congr
    ((ae_iff (μ := P.trim hG₂)).mpr (measure_mono_null (μ := P.trim hG₂)
      (fun _ hω ↦ hNs (Ne.symm hω)) ?_))⟩
  rw [trim_measurableSet_eq hG₂ (hle _ hNm), ← trim_measurableSet_eq hm₁ hNm]
  exact hPN
private theorem IsRandomElement.comp_continuous {U₁ U₂ : Type*} {τ₁ : TopologicalSpace U₁}
    {τ₂ : TopologicalSpace U₂} {φ : U₁ → U₂} (hφ : Continuous[τ₁, τ₂] φ) {f : Ω → U₁}
    (hf : IsRandomElement P τ₁ f) : IsRandomElement P τ₂ (fun ω ↦ φ (f ω)) := by
  let : TopologicalSpace U₁ := τ₁; let : TopologicalSpace U₂ := τ₂
  rcases isRandomElement_iff.mp hf with ⟨hfm, hsep⟩
  rcases isAlmostSeparablyValued_iff.mp hsep with ⟨U₀, hUs, _, Ω₀, hΩm, hPΩ, hm⟩
  exact isRandomElement_iff.mpr ⟨hφ.borel_measurable.comp hfm, isAlmostSeparablyValued_iff.mpr
    ⟨closure (φ '' U₀), (hUs.image hφ).closure, isClosed_closure, Ω₀, hΩm, hPΩ, fun _ hω ↦
      subset_closure (mem_image_of_mem φ (hm hω))⟩⟩
/-- Any norm random element on a probability space is Bochner `AEStronglyMeasurable`. -/
theorem IsNormRandomElement.aestronglyMeasurable [SeminormedAddCommGroup X] [IsProbabilityMeasure P]
    {f : Ω → X} (hf : IsNormRandomElement P f) : AEStronglyMeasurable[mΩ] f P := by
  let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  rcases isRandomElement_iff.mp (isNormRandomElement_iff.mp hf) with ⟨hfm, hsep⟩
  rcases isAlmostSeparablyValued_iff.mp hsep with ⟨U₀, hUs, _, Ω₀, hΩm, hPΩ, hm⟩
  exact aestronglyMeasurable_iff_aemeasurable_separable.mpr ⟨hfm.aemeasurable, U₀, hUs, ae_iff.mpr
    (measure_mono_null (show {ω | f ω ∉ U₀} ⊆ Ω₀ᶜ from fun _ hω h ↦ hω (hm h))
      (measure_compl_eq_zero_of_eq_one hΩm hPΩ))⟩
/-- Any norm random element belongs to `L⁰(Ω, σ(f; τ_N); X)`. -/
theorem IsNormRandomElement.inL0Sub_genSigma [SeminormedAddCommGroup X] [IsProbabilityMeasure P]
    {f : Ω → X} (hf : IsNormRandomElement P f) :
    InL0Sub P (genSigma (inferInstance : TopologicalSpace X) f) f := by
  let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  rcases isRandomElement_iff.mp (isNormRandomElement_iff.mp hf) with ⟨hfm, hsep⟩
  rcases isAlmostSeparablyValued_iff.mp hsep with ⟨U₀, hUs, hUc, Ω₀, hΩm, hPΩ, hmaps⟩
  have hm : genSigma (inferInstance : TopologicalSpace X) f ≤ mΩ :=
    (genSigma_def _ f).symm ▸ hfm.comap_le
  have hp : MeasurableSet[genSigma (inferInstance : TopologicalSpace X) f] (f ⁻¹' U₀) :=
    (genSigma_def _ f).symm ▸ ⟨U₀, hUc.measurableSet, rfl⟩
  refine inL0Sub_iff.mpr ⟨hm, (aestronglyMeasurable_iff_aemeasurable_separable (μ := P.trim hm)).mpr
    ⟨((@comap_measurable Ω X (borel X) f).mono (genSigma_def _ f).symm.le le_rfl).aemeasurable, U₀,
      hUs, (ae_iff (μ := P.trim hm)).mpr ?_⟩⟩
  change (P.trim hm) (f ⁻¹' U₀)ᶜ = 0; rw [trim_measurableSet_eq hm hp.compl]
  exact measure_mono_null (show (f ⁻¹' U₀)ᶜ ⊆ Ω₀ᶜ from fun _ hω h ↦ hω (hmaps h))
    (measure_compl_eq_zero_of_eq_one hΩm hPΩ)
/-- In a separable seminormed space, every Borel-measurable map is a norm random element. -/
theorem isNormRandomElement_of_measurable_separable [SeminormedAddCommGroup X] [SeparableSpace X]
    [IsProbabilityMeasure P] {f : Ω → X} (hf : @Measurable Ω X mΩ (@borel X inferInstance) f) :
    IsNormRandomElement P f :=
  isNormRandomElement_iff.mpr <| isRandomElement_iff.mpr ⟨hf, isAlmostSeparablyValued_iff.mpr ⟨univ,
    isSeparable_univ_of_separableSpace X, isClosed_univ, univ, .univ, measure_univ,
    mapsTo_univ f _⟩⟩
/-- Every norm random element is a.e. approximated by simple functions
(Lemma B.1, ). -/
theorem IsNormRandomElement.isSimpleApproxMeasurable [NormedAddCommGroup X] [IsProbabilityMeasure P]
    {f : Ω → X} (hf : IsNormRandomElement P f) : IsSimpleApproxMeasurable P f := by
  let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  rcases isRandomElement_iff.mp (isNormRandomElement_iff.mp hf) with ⟨hfm, hsep⟩
  rcases isAlmostSeparablyValued_iff.mp hsep with ⟨U₀, hUs, _, Ω₀, hΩm, hPΩ, hm⟩
  let : SeparableSpace (insert (0 : X) U₀ : Set X) :=
    ((countable_singleton (0 : X)).isSeparable.union hUs).separableSpace
  exact isSimpleApproxMeasurable_iff.mpr ⟨SimpleFunc.approxOn f hfm (insert 0 U₀) 0
    (mem_insert 0 U₀), (ae_iff.mpr (measure_compl_eq_zero_of_eq_one hΩm hPΩ)).mono fun _ hω ↦
      SimpleFunc.tendsto_approxOn hfm (mem_insert 0 U₀) (subset_closure (mem_insert_of_mem 0
        (hm hω)))⟩
private theorem isNormRandomElement_of_aestronglyMeasurable [SeminormedAddCommGroup X]
    [IsProbabilityMeasure P] [P.IsComplete] {f : Ω → X} (hf : AEStronglyMeasurable[mΩ] f P) :
    IsNormRandomElement P f := by
  let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  rcases aestronglyMeasurable_iff_aemeasurable_separable.mp hf with ⟨hfa, U, hUs, hUae⟩
  have hfm : Measurable f := hfa.nullMeasurable.measurable_of_complete
  have hΩm : MeasurableSet (f ⁻¹' closure U) := hfm isClosed_closure.measurableSet
  exact isNormRandomElement_iff.mpr <| isRandomElement_iff.mpr ⟨hfm, isAlmostSeparablyValued_iff.mpr
    ⟨closure U, hUs.closure, isClosed_closure, f ⁻¹' closure U, hΩm, measure_eq_one_of_compl_zero
      hΩm (measure_mono_null (show (f ⁻¹' closure U)ᶜ ⊆ {ω | f ω ∉ U} from fun _ hω h ↦
        hω (subset_closure h)) (ae_iff.mp hUae)), fun _ h ↦ h⟩⟩
/-- Equivalence between simple-function measurability and norm random elements
(Lemma B.1, ). -/
theorem isSimpleApproxMeasurable_iff_isNormRandomElement [NormedAddCommGroup X]
    [IsProbabilityMeasure P] [P.IsComplete] {f : Ω → X} :
    IsSimpleApproxMeasurable P f ↔ IsNormRandomElement P f :=
  ⟨fun h ↦ let ⟨fn, hfn⟩ := isSimpleApproxMeasurable_iff.mp h
    isNormRandomElement_of_aestronglyMeasurable
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (fn n).aestronglyMeasurable) hfn),
    IsNormRandomElement.isSimpleApproxMeasurable⟩
end NormElem

/-! ### 2. SOT operator-norm measurability, `diagOp` ↔ `stackedOp`, and separable SOT Borel -/
section SOTNorm
variable {Y Z : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
/-- Closed balls `{T : Y →L[ℝ] Z | ‖T‖ ≤ r}` in operator norm are closed in `strongOpTopology`. -/
theorem isClosed_strongOp_opNorm_le (r : ℝ) :
    IsClosed[strongOpTopology Y Z] {T : Y →L[ℝ] Z | ‖T‖ ≤ r} := by
  by_cases hr : r < 0
  · exact (Set.ext fun T ↦ ⟨fun h ↦ False.elim ((hr.trans_le (norm_nonneg T)).not_ge h),
      False.elim⟩ : {T : Y →L[ℝ] Z | ‖T‖ ≤ r} = ∅) ▸ @isClosed_empty _ (strongOpTopology Y Z)
  · push Not at hr; exact (Set.ext fun T ↦ by
      simp only [Set.mem_ofPred_eq, mem_iInter, mem_preimage, Metric.mem_closedBall,
        dist_zero_right]
      exact ⟨fun hT y ↦ (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg y)),
        T.opNorm_le_bound hr⟩ : {T : Y →L[ℝ] Z | ‖T‖ ≤ r} =
        ⋂ y : Y, (fun T : Y →L[ℝ] Z ↦ T y) ⁻¹' Metric.closedBall 0 (r * ‖y‖)) ▸
      @isClosed_iInter _ _ (strongOpTopology Y Z) _ fun y ↦ @IsClosed.preimage _ _
        (strongOpTopology Y Z) _ _ (continuous_eval_strongOp y) _ Metric.isClosed_closedBall
/-- The operator norm `T ↦ ‖T‖` is Borel measurable with respect to `strongOpBorel Y Z`. -/
theorem measurable_strongOp_opNorm :
    @Measurable (Y →L[ℝ] Z) ℝ (strongOpBorel Y Z) (@borel ℝ inferInstance)
      (fun T : Y →L[ℝ] Z ↦ ‖T‖) := by
  let : MeasurableSpace (Y →L[ℝ] Z) := @borel _ (strongOpTopology Y Z)
  rw [← BorelSpace.measurable_eq (α := ℝ), strongOpBorel_def]
  exact measurable_of_Iic fun r ↦ isClosed_measurableSet_borel (isClosed_strongOp_opNorm_le r)
private theorem genSigma_comp_le {U₁ U₂ : Type*} {τ₁ : TopologicalSpace U₁}
    {τ₂ : TopologicalSpace U₂} {φ : U₁ → U₂} (hφ : Continuous[τ₁, τ₂] φ) (f : Ω → U₁) :
    genSigma τ₂ (φ ∘ f) ≤ genSigma τ₁ f := by
  rw [genSigma_def, genSigma_def, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (@Continuous.borel_measurable _ _ τ₁ τ₂ _ hφ).comap_le
private theorem genSigma_eval_le_strongOp (T : Ω → Y →L[ℝ] Z) (y : Y) :
    genSigma (inferInstance : TopologicalSpace Z) (fun ω ↦ T ω y) ≤
      genSigma (strongOpTopology Y Z) T := genSigma_comp_le (continuous_eval_strongOp y) T
end SOTNorm

section DiagStacked
variable {V X : Type*} [Fintype V] {Y : V → Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [∀ j, SeminormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
private noncomputable def onesTensorCLM : X →L[ℝ] NodeSpace V X :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : V ↦ X)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun _ : V ↦ ContinuousLinearMap.id ℝ X
private noncomputable def projLpCLM (j : V) : PiLp 2 Y →L[ℝ] Y j :=
  ContinuousLinearMap.proj j ∘L (PiLp.continuousLinearEquiv 2 ℝ Y).toContinuousLinearMap
private theorem continuous_strongOp_comp_onesTensor :
    Continuous[strongOpTopology (NodeSpace V X) (PiLp 2 Y), strongOpTopology X (PiLp 2 Y)]
      (· ∘L onesTensorCLM) := by
  rw [strongOpTopology_def X (PiLp 2 Y), continuous_iInf_rng]; intro x; rw [continuous_induced_rng]
  have heq : onesTensorCLM (V := V) x = onesTensor V x := by ext i; simp [onesTensorCLM]
  simpa [Function.comp_def, heq] using continuous_eval_strongOp (onesTensor V x)
private theorem continuous_strongOp_diagOp_proj :
    Continuous[strongOpTopology X (PiLp 2 Y), strongOpTopology (NodeSpace V X) (PiLp 2 Y)]
      (fun S ↦ diagOp fun j ↦ projLpCLM j ∘L S) := by
  let τ := strongOpTopology X (PiLp 2 Y)
  rw [strongOpTopology_def (NodeSpace V X) (PiLp 2 Y), continuous_iInf_rng]; intro u
  rw [continuous_induced_rng]; exact (show ((fun T : NodeSpace V X →L[ℝ] PiLp 2 Y ↦ T u) ∘
      fun S : X →L[ℝ] PiLp 2 Y ↦ diagOp fun j ↦ projLpCLM j ∘L S) =
      fun S ↦ (PiLp.continuousLinearEquiv 2 ℝ Y).symm (fun j ↦ projLpCLM j (S (u.ofLp j))) by
    ext S j; simp [projLpCLM]) ▸ @Continuous.comp _ _ _ τ inferInstance inferInstance _ _
      (PiLp.continuousLinearEquiv 2 ℝ Y).symm.continuous (@continuous_pi _ _ _ τ _ _ fun j ↦
        @Continuous.comp _ _ _ τ inferInstance inferInstance _ _ (projLpCLM j).continuous
          (continuous_eval_strongOp (u.ofLp j)))
private theorem continuous_strongOp_proj_node (j : V) :
    Continuous[strongOpTopology X (PiLp 2 Y), strongOpTopology X (Y j)] (projLpCLM j ∘L ·) := by
  let : TopologicalSpace (X →L[ℝ] PiLp 2 Y) := strongOpTopology X (PiLp 2 Y)
  rw [strongOpTopology_def X (Y j), continuous_iInf_rng]; intro x; rw [continuous_induced_rng]
  exact (projLpCLM (V := V) (Y := Y) j).continuous.comp (continuous_eval_strongOp x)
/-- Equality of strong-operator `σ`-algebras generated by `diagOp H` and `stackedOp H`. -/
theorem genSigma_diagOp_eq_genSigma_stackedOp (H : ∀ j : V, Ω → X →L[ℝ] Y j) :
    genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y)) (fun ω ↦ diagOp fun j ↦ H j ω) =
      genSigma (strongOpTopology X (PiLp 2 Y)) (fun ω ↦ stackedOp fun j ↦ H j ω) :=
  le_antisymm ((show (fun ω ↦ diagOp fun j ↦ H j ω) = (fun S ↦ diagOp fun j ↦ projLpCLM j ∘L S) ∘
      fun ω ↦ stackedOp fun j ↦ H j ω by ext ω u j; simp [projLpCLM]) ▸
      genSigma_comp_le continuous_strongOp_diagOp_proj _)
    ((show (fun ω ↦ stackedOp fun j ↦ H j ω) = (· ∘L onesTensorCLM) ∘ fun ω ↦ diagOp fun j ↦ H j ω
      by ext ω x j; simp [onesTensorCLM]) ▸ genSigma_comp_le continuous_strongOp_comp_onesTensor _)
/-- Equivalence of `IsSOTRandomElement` between `diagOp H` and `stackedOp H`. -/
theorem isSOTRandomElement_diagOp_iff_stackedOp (H : ∀ j : V, Ω → X →L[ℝ] Y j) :
    IsSOTRandomElement P (fun ω ↦ diagOp fun j ↦ H j ω) ↔
      IsSOTRandomElement P (fun ω ↦ stackedOp fun j ↦ H j ω) := by
  simp only [isSOTRandomElement_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h.comp_continuous (continuous_strongOp_comp_onesTensor (V := V) (X := X) (Y := Y))
      using 2; ext x j; simp [onesTensorCLM]
  · convert h.comp_continuous (continuous_strongOp_diagOp_proj (V := V) (X := X) (Y := Y))
      using 2; ext u j; simp [projLpCLM]
/-- Each node operator `H j` generates a sub-`σ`-algebra of `stackedOp H`. -/
theorem genSigma_node_le_genSigma_stackedOp (H : ∀ i : V, Ω → X →L[ℝ] Y i) (j : V) :
    genSigma (strongOpTopology X (Y j)) (H j) ≤
      genSigma (strongOpTopology X (PiLp 2 Y)) (fun ω ↦ stackedOp fun i ↦ H i ω) :=
  (show H j = (projLpCLM j ∘L ·) ∘ fun ω ↦ stackedOp fun i ↦ H i ω by ext ω x; simp [projLpCLM]) ▸
    genSigma_comp_le (continuous_strongOp_proj_node j) _
/-- If `stackedOp H` is an SOT random element, so is each node component `H j`. -/
theorem isSOTRandomElement_node_of_stackedOp {H : ∀ i : V, Ω → X →L[ℝ] Y i}
    (hH : IsSOTRandomElement P (fun ω ↦ stackedOp fun i ↦ H i ω)) (j : V) :
    IsSOTRandomElement P (H j) := by
  rw [isSOTRandomElement_iff] at hH ⊢
  convert hH.comp_continuous (continuous_strongOp_proj_node (X := X) (Y := Y) j) using 2
  ext x; simp [projLpCLM]
end DiagStacked

section SepSOT
variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
private theorem induced_strongOp_opNormBall_eq {y_ : ℕ → Y} (hy_ : DenseRange y_) (N : ℕ) :
    TopologicalSpace.induced Subtype.val (strongOpTopology Y Z) = TopologicalSpace.induced
      (fun (T : {T : Y →L[ℝ] Z | ‖T‖ ≤ (N : ℝ)}) (k : ℕ) ↦ T.1 (y_ k)) inferInstance := by
  set B : Set (Y →L[ℝ] Z) := {T : Y →L[ℝ] Z | ‖T‖ ≤ (N : ℝ)}
  let Φ : B → (ℕ → Z) := fun T k ↦ T.1 (y_ k)
  let t₁ := TopologicalSpace.induced (Subtype.val : B → Y →L[ℝ] Z) (strongOpTopology Y Z)
  let t₂ := TopologicalSpace.induced Φ inferInstance
  change t₁ = t₂
  refine le_antisymm ?_ ?_
  · rw [show t₁ = _ from rfl, show t₂ = _ from rfl,
      ← continuous_iff_le_induced (t₁ := t₁) (t₂ := inferInstance) (f := Φ)]
    exact @continuous_pi _ _ _ t₁ _ _ fun k ↦ @Continuous.comp B _ Z t₁ (strongOpTopology Y Z)
      inferInstance _ _ (continuous_eval_strongOp (y_ k)) (@continuous_induced_dom B _ _ _)
  · change t₂ ≤ TopologicalSpace.induced Subtype.val (strongOpTopology Y Z)
    rw [strongOpTopology_def, induced_iInf]; refine le_iInf fun y ↦ ?_
    rw [induced_compose, ← continuous_iff_le_induced (t₁ := t₂) (t₂ := inferInstance)]
    let : TopologicalSpace B := t₂; rw [continuous_iff_continuousAt]; intro T
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hy_ y) (ε / (4 * ((N : ℝ) + 1)))
      (div_pos hε (by positivity))
    filter_upwards [((Metric.isOpen_ball (x := T.1 (y_ k)) (ε := ε / 2)).preimage
      ((continuous_apply k).comp (continuous_induced_dom (f := Φ)))).mem_nhds
      (Metric.mem_ball_self (half_pos hε))] with S hS
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, Function.comp_apply] at hS
    change ‖S.1 (y_ k) - T.1 (y_ k)‖ < ε / 2 at hS
    rw [dist_eq_norm] at hk ⊢
    have hSN : ‖S.1‖ ≤ (N : ℝ) := S.2; have hTN : ‖T.1‖ ≤ (N : ℝ) := T.2
    have hST : ‖S.1 - T.1‖ ≤ 2 * ((N : ℝ) + 1) := by linarith [norm_sub_le S.1 T.1]
    change ‖(S.1 : Y →L[ℝ] Z) y - T.1 y‖ < ε
    rw [show (S.1 : Y →L[ℝ] Z) y - T.1 y = (S.1 - T.1) (y - y_ k) + (S.1 (y_ k) - T.1 (y_ k)) by
      simp only [sub_apply, map_sub]; abel]
    have h1 := (norm_add_le ((S.1 - T.1) (y - y_ k)) (S.1 (y_ k) - T.1 (y_ k))).trans
      (add_le_add ((S.1 - T.1).le_opNorm (y - y_ k)) le_rfl)
    have h2 : ‖S.1 - T.1‖ * ‖y - y_ k‖ ≤ ε / 2 := by
      have hle : ‖S.1 - T.1‖ * ‖y - y_ k‖ ≤
          (2 * ((N : ℝ) + 1)) * (ε / (4 * ((N : ℝ) + 1))) :=
        mul_le_mul hST hk.le (norm_nonneg _) (by positivity)
      have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
      calc
        ‖S.1 - T.1‖ * ‖y - y_ k‖ ≤ (2 * ((N : ℝ) + 1)) * (ε / (4 * ((N : ℝ) + 1))) := hle
        _ = ε / 2 := by field_simp [hpos]; ring
    linarith
/-- For separable normed spaces `Y` and `Z`, `(Y →L[ℝ] Z, strongOpTopology Y Z)` is separable. -/
theorem isSeparable_univ_strongOp [SeparableSpace Y] [SeparableSpace Z] :
    @IsSeparable (Y →L[ℝ] Z) (strongOpTopology Y Z) univ := by
  have hy_ : DenseRange (denseSeq Y) := denseRange_denseSeq Y
  have : SecondCountableTopology Z := UniformSpace.secondCountable_of_separable Z
  set B : ℕ → Set (Y →L[ℝ] Z) := fun N ↦ {T : Y →L[ℝ] Z | ‖T‖ ≤ (N : ℝ)}
  have huniv : (univ : Set (Y →L[ℝ] Z)) = ⋃ N : ℕ, B N :=
    Set.ext fun T ↦ ⟨fun _ ↦ mem_iUnion.mpr (exists_nat_ge ‖T‖), fun _ ↦ mem_univ T⟩
  rw [huniv]; refine @IsSeparable.iUnion (Y →L[ℝ] Z) (strongOpTopology Y Z) ℕ _ B fun N ↦ ?_
  let t₁ : TopologicalSpace (B N) := TopologicalSpace.induced Subtype.val (strongOpTopology Y Z)
  let ΦN : B N → (ℕ → Z) := fun T k ↦ T.1 (denseSeq Y k)
  have hsc : @SecondCountableTopology (B N) t₁ :=
    @Eq.subst (TopologicalSpace (B N)) (fun t ↦ @SecondCountableTopology (B N) t) _ _
      (induced_strongOp_opNormBall_eq (Y := Y) (Z := Z) hy_ N).symm
      (@TopologicalSpace.secondCountableTopology_induced (B N) (ℕ → Z) inferInstance _ ΦN)
  have himg := @IsSeparable.image (B N) t₁ (Y →L[ℝ] Z) (strongOpTopology Y Z) univ
    (@isSeparable_univ_of_separableSpace (B N) t₁
      (@TopologicalSpace.SecondCountableTopology.to_separableSpace (B N) t₁ hsc))
    Subtype.val (@continuous_induced_dom _ _ _ _)
  simpa only [image_univ, Subtype.range_coe] using himg
/-- For separable normed spaces `Y` and `Z`, `strongOpBorel Y Z` is generated by evaluations. -/
theorem strongOpBorel_eq_iSup_comap_eval [SeparableSpace Y] [SeparableSpace Z] :
    strongOpBorel Y Z =
      ⨆ y : Y, MeasurableSpace.comap (fun T : Y →L[ℝ] Z ↦ T y) (@borel Z inferInstance) := by
  let : MeasurableSpace Z := borel Z; have : BorelSpace Z := ⟨rfl⟩
  have : SecondCountableTopology Z := UniformSpace.secondCountable_of_separable Z
  set ℳ := ⨆ y : Y, MeasurableSpace.comap (fun T : Y →L[ℝ] Z ↦ T y) (borel Z)
  refine le_antisymm (fun E hE ↦ ?_) (iSup_le fun y ↦ (measurable_eval_strongOp y).comap_le)
  let : MeasurableSpace (Y →L[ℝ] Z) := ℳ; let y_ : ℕ → Y := denseSeq Y
  have hy_ : DenseRange y_ := denseRange_denseSeq Y
  set B : ℕ → Set (Y →L[ℝ] Z) := fun N ↦ {T : Y →L[ℝ] Z | ‖T‖ ≤ (N : ℝ)}
  have hBm : ∀ N : ℕ, MeasurableSet[ℳ] (B N) := fun N ↦
    (show B N = ⋂ k, (fun T : Y →L[ℝ] Z ↦ T (y_ k)) ⁻¹' Metric.closedBall 0 ((N : ℝ) * ‖y_ k‖) by
      ext T; simp only [B, Set.mem_ofPred_eq, mem_iInter, mem_preimage, Metric.mem_closedBall,
        dist_zero_right]
      refine ⟨fun hT k ↦ (T.le_opNorm (y_ k)).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _)),
        fun h ↦ T.opNorm_le_bound (Nat.cast_nonneg N) fun y ↦ ?_⟩
      have hs := closure_minimal (s := range y_) (t := {u | ‖T u‖ ≤ (N : ℝ) * ‖u‖})
        (by rintro _ ⟨k, rfl⟩; exact h k)
        (isClosed_le (continuous_norm.comp T.continuous) (continuous_const.mul continuous_norm))
      rw [hy_.closure_eq] at hs; exact hs (mem_univ y)) ▸ MeasurableSet.iInter fun k ↦ le_iSup
      (fun y : Y ↦ MeasurableSpace.comap (fun T : Y →L[ℝ] Z ↦ T y) (borel Z)) (y_ k) _
      ⟨Metric.closedBall 0 ((N : ℝ) * ‖y_ k‖), Metric.isClosed_closedBall.measurableSet, rfl⟩
  have hEN : ∀ N : ℕ, MeasurableSet[ℳ] (E ∩ B N) := fun N ↦ by
    let Φ : B N → (ℕ → Z) := fun T k ↦ T.1 (y_ k)
    have hbs : (strongOpBorel Y Z).comap (Subtype.val : B N → Y →L[ℝ] Z) =
        MeasurableSpace.pi.comap Φ := by
      rw [strongOpBorel_def, ← borel_comap, induced_strongOp_opNormBall_eq hy_ N, borel_comap,
        BorelSpace.measurable_eq (α := ℕ → Z)]
    have hΦm : @Measurable (B N) (ℕ → Z) (ℳ.comap Subtype.val) MeasurableSpace.pi Φ :=
      measurable_pi_iff.mpr fun k ↦ ((@comap_measurable _ _ (borel Z) (fun T : Y →L[ℝ] Z ↦
        T (y_ k))).mono (le_iSup (fun y : Y ↦ MeasurableSpace.comap (fun T : Y →L[ℝ] Z ↦ T y)
          (borel Z)) (y_ k)) le_rfl).comp (comap_measurable Subtype.val)
    rcases (hbs ▸ hΦm.comap_le : (strongOpBorel Y Z).comap _ ≤ ℳ.comap _) _ ⟨E, hE, rfl⟩ with
      ⟨F, hF, hFE⟩
    exact (show E ∩ B N = F ∩ B N by
      ext T; by_cases hTB : T ∈ B N
      · simpa [hTB] using (congr_arg (fun s : Set (B N) ↦ (⟨T, hTB⟩ : B N) ∈ s) hFE).symm
      · simp [hTB]) ▸ hF.inter (hBm N)
  exact (Set.ext fun T ↦ ⟨fun hT ↦ mem_iUnion.mpr (let ⟨N, hN⟩ := exists_nat_ge ‖T‖; ⟨N, hT, hN⟩),
    fun h ↦ (mem_iUnion.mp h).choose_spec.1⟩ : E = ⋃ N : ℕ, E ∩ B N) ▸ MeasurableSet.iUnion hEN
end SepSOT

/-! ### 3. Pointwise SOT random elements, operator evaluation, and Hilbert SOT adjoint -/
section SOTEval
variable {X Y Z : Type*}
/-- Point evaluation of an SOT random element is a norm random element
(Prop. B.1(a), ). -/
theorem IsSOTRandomElement.eval [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {f₀ : Ω → Y →L[ℝ] Z}
    (hf₀ : IsSOTRandomElement P f₀) (y : Y) : IsNormRandomElement P (fun ω ↦ f₀ ω y) :=
  isNormRandomElement_iff.mpr <|
    (isSOTRandomElement_iff.mp hf₀).comp_continuous (continuous_eval_strongOp y)
/-- Pointwise characterization of SOT random elements
(Prop. B.1(a), ). -/
theorem isSOTRandomElement_iff_forall_eval [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeparableSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [IsProbabilityMeasure P]
    [P.IsComplete] {f₀ : Ω → Y →L[ℝ] Z} :
    IsSOTRandomElement P f₀ ↔ ∀ y : Y, IsNormRandomElement P (f₀ · y) := by
  classical
  refine ⟨fun h y ↦ h.eval y, fun h ↦ ?_⟩
  let y_ : ℕ → Y := denseSeq Y; have hy_ : DenseRange y_ := denseRange_denseSeq Y
  choose Z_ hZ_s _ Ω_ hΩ_m hPΩ_ hm_ using fun k ↦ isAlmostSeparablyValued_iff.mp
    (isRandomElement_iff.mp (isNormRandomElement_iff.mp (h (y_ k)))).2
  let Zs : Submodule ℝ Z := Submodule.span ℝ (⋃ k : ℕ, Z_ k); let Z₀ := Zs.topologicalClosure
  have hZ₀_s : IsSeparable (Z₀ : Set Z) := by
    simpa [Z₀, Zs, Submodule.topologicalClosure_coe] using
      ((IsSeparable.iUnion hZ_s).span (R := ℝ)).closure
  let : SeparableSpace Z₀ := hZ₀_s.separableSpace; let Ω₀ : Set Ω := ⋂ k : ℕ, Ω_ k
  have hΩ₀_m : MeasurableSet Ω₀ := MeasurableSet.iInter hΩ_m
  have hΩ₀c : P Ω₀ᶜ = 0 := compl_iInter Ω_ ▸ measure_iUnion_null fun k ↦
    measure_compl_eq_zero_of_eq_one (hΩ_m k) (hPΩ_ k)
  have hmem : ∀ ω ∈ Ω₀, ∀ y : Y, f₀ ω y ∈ Z₀ := fun ω hω y ↦ by
    have hs := closure_minimal (s := range y_) (t := f₀ ω ⁻¹' (Z₀ : Set Z))
      (by rintro _ ⟨k, rfl⟩
          exact Zs.le_topologicalClosure
            (Submodule.subset_span (mem_iUnion.mpr ⟨k, hm_ k (mem_iInter.mp hω k)⟩)))
      (Zs.isClosed_topologicalClosure.preimage (f₀ ω).continuous)
    rw [hy_.closure_eq] at hs; exact hs (mem_univ y)
  let g : Ω → Y →L[ℝ] Z₀ := fun ω ↦ if hω : ω ∈ Ω₀ then (f₀ ω).codRestrict Z₀ (hmem ω hω) else 0
  let ι : (Y →L[ℝ] Z₀) → (Y →L[ℝ] Z) := (Z₀.subtypeL ∘L ·)
  let τ := strongOpTopology Y Z; let τ₀ := strongOpTopology Y Z₀
  have hι : Continuous[τ₀, τ] ι := by
    let : TopologicalSpace (Y →L[ℝ] Z₀) := τ₀
    rw [show τ = _ from strongOpTopology_def Y Z, continuous_iInf_rng]; intro y
    rw [continuous_induced_rng]
    exact Z₀.subtypeL.continuous.comp (continuous_eval_strongOp y)
  have hgm : @Measurable Ω (Y →L[ℝ] Z₀) mΩ (strongOpBorel Y Z₀) g := by
    rw [strongOpBorel_eq_iSup_comap_eval, measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun y ↦ ?_
    have hb : (@borel Z₀ inferInstance) = (@borel Z inferInstance).comap (Subtype.val : Z₀ → Z) :=
      borel_comap
    rw [hb, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    change @Measurable Ω Z mΩ (@borel Z inferInstance) (fun ω : Ω ↦ (g ω y : Z))
    rw [show (fun ω : Ω ↦ (g ω y : Z)) = Ω₀.indicator (fun ω ↦ f₀ ω y) by
      ext ω; by_cases hω : ω ∈ Ω₀ <;> simp [g, hω]]; let : MeasurableSpace Z := borel Z
    exact (isRandomElement_iff.mp (isNormRandomElement_iff.mp (h y))).1.indicator hΩ₀_m
  have hιgm : @Measurable Ω (Y →L[ℝ] Z) mΩ (@borel _ τ) (ι ∘ g) :=
    (@Continuous.borel_measurable _ _ τ₀ τ _ hι).comp (strongOpBorel_def Y Z₀ ▸ hgm)
  have hae : f₀ =ᵐ[P] (ι ∘ g) := (ae_iff.mpr hΩ₀c).mono fun ω hω ↦ by ext y; simp [ι, g, hω]
  let : MeasurableSpace (Y →L[ℝ] Z) := @borel _ τ
  refine isSOTRandomElement_iff.mpr <| isRandomElement_iff.mpr
    ⟨(hιgm.aemeasurable.congr hae.symm).nullMeasurable.measurable_of_complete,
      isAlmostSeparablyValued_iff.mpr ⟨closure[τ] (ι '' univ), @IsSeparable.closure _ τ _
        (@IsSeparable.image _ τ₀ _ τ univ isSeparable_univ_strongOp ι hι), @isClosed_closure _ τ _,
        Ω₀, hΩ₀_m, measure_eq_one_of_compl_zero hΩ₀_m hΩ₀c, fun ω hω ↦ ?_⟩⟩
  exact (show f₀ ω = ι (g ω) by ext y; simp [ι, g, hω]) ▸
    @subset_closure _ τ (ι '' univ) _ (mem_image_of_mem ι (mem_univ (g ω)))
/-- Every random element in `(Y →L[ℝ] Z, ‖·‖)` is also an SOT random element. -/
theorem IsNormRandomElement.isSOTRandomElement [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Ω → Y →L[ℝ] Z}
    (hf : IsNormRandomElement P f) : IsSOTRandomElement P f :=
  isSOTRandomElement_iff.mpr <|
    (isNormRandomElement_iff.mp hf).comp_continuous (τ₂ := strongOpTopology Y Z) (φ := id) <| by
      rw [strongOpTopology_def Y Z, continuous_iInf_rng]
      exact fun y ↦ continuous_induced_rng.mpr (ContinuousLinearMap.apply ℝ Z y).continuous
/-- Bochner strong measurability of pointwise operator-vector evaluation `ω ↦ g₁ ω (f₁ ω)`. -/
theorem aestronglyMeasurable_clm_apply [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {f₁ : Ω → X} {g₁ : Ω → X →L[ℝ] Y}
    (hf₁ : AEStronglyMeasurable[mΩ] f₁ P)
    (hg₁ : ∀ x : X, AEStronglyMeasurable[mΩ] (fun ω ↦ g₁ ω x) P) :
    AEStronglyMeasurable[mΩ] (fun ω ↦ g₁ ω (f₁ ω)) P := by
  classical
  let f' : Ω → X := hf₁.mk f₁; let fn : ℕ → SimpleFunc Ω X := hf₁.stronglyMeasurable_mk.approx
  have hfn : ∀ n : ℕ, AEStronglyMeasurable[mΩ] (fun ω ↦ g₁ ω (fn n ω)) P := fun n ↦
    (show (fun ω ↦ g₁ ω (fn n ω)) =
        fun ω ↦ ∑ x ∈ (fn n).range, ((fn n) ⁻¹' {x}).indicator (fun ω' ↦ g₁ ω' x) ω by
      ext ω; rw [Finset.sum_eq_single (fn n ω)]; · simp
      · exact fun x _ hx ↦ indicator_of_notMem (fun h : fn n ω = x ↦ hx h.symm) _
      · exact fun hnot ↦ absurd ((fn n).mem_range_self ω) hnot) ▸
      Finset.aestronglyMeasurable_fun_sum (fn n).range fun x _ ↦
        (hg₁ x).indicator ((fn n).measurableSet_fiber x)
  exact (aestronglyMeasurable_of_tendsto_ae atTop hfn (Eventually.of_forall fun ω ↦
    ((g₁ ω).continuous.tendsto (f' ω)).comp (hf₁.stronglyMeasurable_mk.tendsto_approx ω))).congr
    (hf₁.ae_eq_mk.mono fun _ hω ↦ by simp [f', ← hω])
/-- `InL0Sub` closure under pointwise application of a pointwise `InL0Sub` operator family. -/
theorem InL0Sub.clm_apply [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {G : MeasurableSpace Ω} {f : Ω → X}
    {T : Ω → X →L[ℝ] Y} (hf : InL0Sub P G f) (hT : ∀ x : X, InL0Sub P G (fun ω ↦ T ω x)) :
    InL0Sub P G (fun ω ↦ T ω (f ω)) :=
  inL0Sub_iff.mpr ⟨hf.hm, aestronglyMeasurable_clm_apply (mΩ := G) (P := P.trim hf.hm)
    (inL0Sub_iff.mp hf).2 fun x ↦ (inL0Sub_iff.mp (hT x)).2⟩
/-- Strong measurability of operator-vector evaluation
(Prop. B.1(b), ). -/
theorem IsSimpleApproxMeasurable.clm_apply [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [IsProbabilityMeasure P] [P.IsComplete]
    {f₁ : Ω → X} {g₁ : Ω → X →L[ℝ] Y} (hf₁ : IsSimpleApproxMeasurable P f₁)
    (hg₁ : ∀ x : X, IsSimpleApproxMeasurable P (fun ω ↦ g₁ ω x)) :
    IsSimpleApproxMeasurable P (fun ω ↦ g₁ ω (f₁ ω)) := by
  rw [isSimpleApproxMeasurable_iff_isNormRandomElement] at hf₁ ⊢
  exact isNormRandomElement_of_aestronglyMeasurable (aestronglyMeasurable_clm_apply
    hf₁.aestronglyMeasurable fun x ↦
      (isSimpleApproxMeasurable_iff_isNormRandomElement.mp (hg₁ x)).aestronglyMeasurable)
/-- Strong measurability of pointwise operator composition
(Prop. B.1(c), ). -/
theorem IsSimpleApproxMeasurable.clm_comp_eval [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [IsProbabilityMeasure P] [P.IsComplete] {f₂ : Ω → X →L[ℝ] Y} {g₂ : Ω → Y →L[ℝ] Z}
    (hf₂ : ∀ x : X, IsSimpleApproxMeasurable P (fun ω ↦ f₂ ω x))
    (hg₂ : ∀ y : Y, IsSimpleApproxMeasurable P (fun ω ↦ g₂ ω y)) (x' : X) :
    IsSimpleApproxMeasurable P (fun ω ↦ (g₂ ω ∘L f₂ ω) x') := (hf₂ x').clm_apply hg₂
end SOTEval

section HilbertAdjoint
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [IsProbabilityMeasure P]
  {T : Ω → X →L[ℝ] Y}
/-- For Hilbert SOT random elements `T`, `ω ↦ (T ω).adjoint y` lies in `L⁰(Ω, σ(T; τ_S); X)`. -/
theorem inL0Sub_adjoint_apply_of_isSOTRandomElement (hT : IsSOTRandomElement P T) (y : Y) :
    InL0Sub P (genSigma (strongOpTopology X Y) T) (fun ω ↦ (T ω).adjoint y) := by
  classical
  let τ := strongOpTopology X Y; set G : MeasurableSpace Ω := genSigma τ T
  let : MeasurableSpace Ω := mΩ
  rcases isRandomElement_iff.mp (isSOTRandomElement_iff.mp hT) with ⟨hTm, hsep⟩
  rcases isAlmostSeparablyValued_iff.mp hsep with ⟨U₀, ⟨D, hDc, hUs⟩, hUc, Ω₁, hΩ₁m, hPΩ₁, hm₁⟩
  have hm : G ≤ mΩ := by rw [show G = _ from genSigma_def τ T]; exact hTm.comap_le
  refine inL0Sub_iff.mpr ⟨hm, ?_⟩
  have hΩ₁n : Ω₁.Nonempty := nonempty_of_measure_ne_zero (μ := P) (hPΩ₁ ▸ one_ne_zero)
  have hDn : D.Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty.mp he, @closure_empty _ τ] at hUs
    exact hUs (hm₁ hΩ₁n.some_mem)
  obtain ⟨S, rfl⟩ := hDc.exists_eq_range hDn; set Ω₀ : Set Ω := T ⁻¹' U₀
  have hΩ₀G : MeasurableSet[G] Ω₀ := by
    rw [show G = _ from genSigma_def τ T]; exact ⟨U₀, isClosed_measurableSet_borel hUc, rfl⟩
  have hΩ₀c : (P.trim hm) Ω₀ᶜ = 0 := by
    rw [trim_measurableSet_eq hm hΩ₀G.compl]
    exact measure_mono_null (show Ω₀ᶜ ⊆ Ω₁ᶜ from fun _ hω h ↦ hω (hm₁ h))
      (measure_compl_eq_zero_of_eq_one hΩ₁m hPΩ₁)
  let W₀ : Submodule ℝ X := Submodule.span ℝ (range fun n : ℕ ↦ (S n).adjoint y)
  let W : Submodule ℝ X := W₀.topologicalClosure
  have : CompleteSpace W := W₀.isClosed_topologicalClosure.completeSpace_coe
  have hWs : IsSeparable (W : Set X) := by
    simpa [W, W₀, Submodule.topologicalClosure_coe] using
      (((countable_range fun n : ℕ ↦ (S n).adjoint y).isSeparable).span (R := ℝ)).closure
  let : SeparableSpace W := hWs.separableSpace
  have hic : ∀ u : X, Continuous[τ, inferInstance] (fun R : X →L[ℝ] Y ↦ ⟪R u, y⟫_ℝ) := fun u ↦
    @Continuous.comp _ _ _ τ inferInstance inferInstance _ _
      (continuous_inner.comp (continuous_id.prodMk continuous_const)) (continuous_eval_strongOp u)
  have hmem : ∀ ω ∈ Ω₀, (T ω).adjoint y ∈ W := fun ω hω ↦ by
    by_contra hz; set z : X := (T ω).adjoint y; set x₀ : X := z - W.starProjection z
    have hx₀ : x₀ ≠ 0 := fun h ↦ hz (sub_eq_zero.mp h ▸ W.starProjection_apply_mem z)
    have horth : x₀ ∈ Wᗮ := W.sub_starProjection_mem_orthogonal z
    have hT0 : ⟪T ω x₀, y⟫_ℝ = 0 := (@closure_minimal _ τ (range S)
      {R : X →L[ℝ] Y | ⟪R x₀, y⟫_ℝ = 0} (by
        rintro _ ⟨n, rfl⟩; change ⟪S n x₀, y⟫_ℝ = 0
        rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
        exact (Submodule.mem_orthogonal W x₀).mp horth _
          (W₀.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)))
      (@IsClosed.preimage _ _ τ _ _ (hic x₀) {(0 : ℝ)} isClosed_singleton)) (hUs hω)
    have hp0 : ⟪x₀, (W.starProjection z : X)⟫_ℝ = 0 := real_inner_comm (W.starProjection z : X) x₀ ▸
      (Submodule.mem_orthogonal W x₀).mp horth _ (W.starProjection_apply_mem z)
    have hTeq : ⟪T ω x₀, y⟫_ℝ = ‖x₀‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right]; change ⟪x₀, z⟫_ℝ = ‖x₀‖ ^ 2
      rw [show z = W.starProjection z + x₀ by simp [x₀], inner_add_right, hp0, zero_add,
        real_inner_self_eq_norm_sq]
    linarith [pow_pos (norm_pos_iff.mpr hx₀) 2]
  let g : Ω → X := fun ω ↦ if hω : ω ∈ Ω₀ then (T ω).adjoint y else 0
  have hga : AEStronglyMeasurable[G] g (P.trim hm) := by
    let : MeasurableSpace Ω := G
    have hW_mem : ∀ ω : Ω, g ω ∈ W := fun ω ↦ by by_cases hω : ω ∈ Ω₀ <;> simp [g, hω, hmem]
    let gW : Ω → W := fun ω ↦ ⟨g ω, hW_mem ω⟩
    have hgW : AEStronglyMeasurable[G] gW (P.trim hm) := by
      let : NormedAddCommGroup W := Submodule.normedAddCommGroup W
      let : InnerProductSpace ℝ W := Submodule.innerProductSpace W
      refine (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℝ)).mpr fun w ↦ ?_
      rw [show (fun ω : Ω ↦ ⟪w, gW ω⟫_ℝ) = Ω₀.indicator (fun ω ↦ ⟪T ω (w : X), y⟫_ℝ) by
        ext ω; by_cases hω : ω ∈ Ω₀ <;>
          simp [gW, g, hω, Submodule.coe_inner, ContinuousLinearMap.adjoint_inner_right]]
      exact ((BorelSpace.measurable_eq (α := ℝ) ▸ (@Continuous.borel_measurable _ _ τ _ _
        (hic w)).comp ((@comap_measurable Ω (X →L[ℝ] Y) (@borel _ τ) T).mono
          (genSigma_def _ T).symm.le le_rfl)).indicator hΩ₀G).aestronglyMeasurable
    exact continuous_subtype_val.comp_aestronglyMeasurable hgW
  exact hga.congr ((ae_iff (μ := P.trim hm)).mpr
    (measure_mono_null (show {ω | g ω ≠ (T ω).adjoint y} ⊆ Ω₀ᶜ from
      fun _ hω h ↦ hω (by simp [g, h])) hΩ₀c))
/-- Bochner `AEStronglyMeasurable` property of `ω ↦ (T ω).adjoint y` for Hilbert SOT operators. -/
theorem aestronglyMeasurable_adjoint_apply_of_isSOTRandomElement (hT : IsSOTRandomElement P T)
    (y : Y) : AEStronglyMeasurable[mΩ] (fun ω ↦ (T ω).adjoint y) P :=
  (inL0Sub_adjoint_apply_of_isSOTRandomElement hT y).aestronglyMeasurable
/-- For Hilbert SOT random elements `T`, `ω ↦ ((T ω).adjoint ∘L T ω) x` lies in `L⁰(σ(T; τ_S))`. -/
theorem inL0Sub_adjoint_comp_self_apply_of_isSOTRandomElement (hT : IsSOTRandomElement P T)
    (x : X) : InL0Sub P (genSigma (strongOpTopology X Y) T) (fun ω ↦ ((T ω).adjoint ∘L T ω) x) :=
  ((hT.eval x).inL0Sub_genSigma.mono (genSigma_eval_le_strongOp T x) ((genSigma_def _ T).symm ▸
    (isRandomElement_iff.mp (isSOTRandomElement_iff.mp hT)).1.comap_le)).clm_apply
    (inL0Sub_adjoint_apply_of_isSOTRandomElement hT)
/-- Bochner `AEStronglyMeasurable` property of `ω ↦ ((T ω).adjoint ∘L T ω) x`. -/
theorem aestronglyMeasurable_adjoint_comp_self_apply (hT : IsSOTRandomElement P T) (x : X) :
    AEStronglyMeasurable[mΩ] (fun ω ↦ ((T ω).adjoint ∘L T ω) x) P :=
  (inL0Sub_adjoint_comp_self_apply_of_isSOTRandomElement hT x).aestronglyMeasurable
end HilbertAdjoint

/-! ### 4. Operator-vector product `σ`-algebra (Prop. B.2) and Hilbert basis (Lemma B.2) -/
section ClmProd
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Unconditional `InL0Sub` form of operator-vector product measurability
(Prop. B.2, ). -/
theorem inL0Sub_clm_apply_of_isSOTRandomElement [IsProbabilityMeasure P] {f : Ω → X}
    {T : Ω → X →L[ℝ] Y} (hf : IsNormRandomElement P f) (hT : IsSOTRandomElement P T) :
    InL0Sub P ((⨆ x : X, genSigma (inferInstance : TopologicalSpace Y) (fun ω ↦ T ω x)) ⊔
      genSigma (inferInstance : TopologicalSpace X) f) (fun ω ↦ T ω (f ω)) :=
  have hm := sup_le (iSup_le fun x ↦ (hT.eval x).inL0Sub_genSigma.hm) hf.inL0Sub_genSigma.hm
  (hf.inL0Sub_genSigma.mono le_sup_right hm).clm_apply fun x ↦
    (hT.eval x).inL0Sub_genSigma.mono ((le_iSup (fun u : X ↦
      genSigma (inferInstance : TopologicalSpace Y) (fun ω ↦ T ω u)) x).trans le_sup_left) hm
/-- Strict Borel `@Measurable` form of operator-vector product measurability
(Prop. B.2, ). -/
theorem measurable_clm_apply_genSigma [SeparableSpace X] (f : Ω → X) (T : Ω → X →L[ℝ] Y) :
    @Measurable Ω Y ((⨆ x : X, genSigma (inferInstance : TopologicalSpace Y) (fun ω ↦ T ω x)) ⊔
      genSigma (inferInstance : TopologicalSpace X) f) (@borel Y inferInstance)
      (fun ω ↦ T ω (f ω)) := by
  classical
  set G := (⨆ x : X, genSigma (inferInstance : TopologicalSpace Y) (fun ω ↦ T ω x)) ⊔
    genSigma (inferInstance : TopologicalSpace X) f
  let : MeasurableSpace Ω := G; let : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩
  have hfG : Measurable f := (@comap_measurable Ω X (borel X) f).mono
    ((genSigma_def _ f).symm ▸ le_sup_right) le_rfl
  have hTG : ∀ x : X, Measurable (fun ω ↦ T ω x) := fun x ↦
    (@comap_measurable Ω Y (borel Y) (fun ω ↦ T ω x)).mono ((genSigma_def _ _).symm ▸
      (le_iSup (fun u : X ↦ genSigma (inferInstance : TopologicalSpace Y) (fun ω ↦ T ω u)) x).trans
        le_sup_left) le_rfl
  let : SeparableSpace (univ : Set X) := (isSeparable_univ_of_separableSpace X).separableSpace
  let fn : ℕ → SimpleFunc Ω X := SimpleFunc.approxOn f hfG univ 0 (mem_univ 0)
  have hfn : ∀ n : ℕ, Measurable (fun ω ↦ T ω (fn n ω)) := fun n B hB ↦
    (Set.ext fun ω ↦ ⟨fun h ↦ mem_iUnion₂.mpr ⟨fn n ω, (fn n).mem_range_self ω, rfl, h⟩, fun h ↦ by
      rcases mem_iUnion₂.mp h with ⟨x, _, hx, hBx⟩
      change fn n ω = x at hx; change T ω (fn n ω) ∈ B; rwa [hx]⟩ :
      (fun ω ↦ T ω (fn n ω)) ⁻¹' B = ⋃ x ∈ (fn n).range, (fn n ⁻¹' {x} ∩ (T · x) ⁻¹' B)) ▸
      Finset.measurableSet_biUnion (fn n).range fun x _ ↦
        ((fn n).measurableSet_fiber x).inter (hTG x hB)
  exact measurable_of_tendsto_metrizable hfn (tendsto_pi_nhds.mpr fun ω ↦
    ((T ω).continuous.tendsto (f ω)).comp (SimpleFunc.tendsto_approxOn hfG (mem_univ 0) (by simp)))
/-- Ambient sub-`σ`-algebra and Borel measurability of `ω ↦ T ω (f ω)`
(Prop. B.2, ). -/
theorem measurable_clm_apply_of_separable [SeparableSpace X] {f : Ω → X} {T : Ω → X →L[ℝ] Y}
    (hf : @Measurable Ω X mΩ (@borel X inferInstance) f)
    (hT : ∀ x : X, @Measurable Ω Y mΩ (@borel Y inferInstance) (fun ω ↦ T ω x)) :
    ((⨆ x : X, genSigma (inferInstance : TopologicalSpace Y) (fun ω ↦ T ω x)) ⊔
        genSigma (inferInstance : TopologicalSpace X) f) ≤ mΩ ∧
      @Measurable Ω Y ((⨆ x : X, genSigma (inferInstance : TopologicalSpace Y) (fun ω ↦ T ω x)) ⊔
        genSigma (inferInstance : TopologicalSpace X) f) (@borel Y inferInstance)
        (fun ω ↦ T ω (f ω)) :=
  ⟨sup_le (iSup_le fun x ↦ (genSigma_def _ _).symm ▸ (hT x).comap_le)
      ((genSigma_def _ f).symm ▸ hf.comap_le), measurable_clm_apply_genSigma f T⟩
end ClmProd

/-- Generated `σ`-algebra inclusion `σ(Tf; τ_N(Y)) ⊆ σ(T; τ_S(mathscr L(X, Y))) ∨ σ(f; τ_N(X))`
for operator-vector products (Prop. B.2, , eq. ). -/
theorem genSigma_clm_apply_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [SeparableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Ω → X) (T : Ω → X →L[ℝ] Y) :
    genSigma (inferInstance : TopologicalSpace Y) (fun ω ↦ T ω (f ω)) ≤
      genSigma (strongOpTopology X Y) T ⊔ genSigma (inferInstance : TopologicalSpace X) f := by
  rw [genSigma_def]
  exact (measurable_clm_apply_genSigma f T).comap_le.trans
    (sup_le_sup_right (iSup_le (genSigma_eval_le_strongOp T)) _)

/-- Characterization of the `σ`-algebra generated by a Hilbert-space-valued random element via
orthonormal basis coordinates (Lemma B.2, , eq. ). -/
theorem genSigma_eq_iSup_inner_hilbertBasis {Y ι : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [Countable ι] (b : HilbertBasis ι ℝ Y)
    (y : Ω → Y) :
    genSigma (inferInstance : TopologicalSpace Y) y =
      ⨆ j : ι, genSigma (inferInstance : TopologicalSpace ℝ) (fun ω ↦ ⟪y ω, b j⟫_ℝ) := by
  set ℳ : MeasurableSpace Ω :=
    ⨆ j : ι, genSigma (inferInstance : TopologicalSpace ℝ) (fun ω ↦ ⟪y ω, b j⟫_ℝ)
  refine le_antisymm ?_ (iSup_le fun j ↦ genSigma_comp_le
    (continuous_inner.comp (continuous_id.prodMk continuous_const)) y)
  rw [genSigma_def, ← measurable_iff_comap_le]
  let : MeasurableSpace Ω := ℳ
  have hinner_m : ∀ j : ι, Measurable (fun ω ↦ ⟪y ω, b j⟫_ℝ) := fun j ↦ by
    rw [BorelSpace.measurable_eq (α := ℝ)]
    exact (@comap_measurable Ω ℝ (@borel ℝ inferInstance) (fun ω ↦ ⟪y ω, b j⟫_ℝ)).mono
      ((genSigma_def _ _).symm ▸ le_iSup
        (fun i : ι ↦ genSigma (inferInstance : TopologicalSpace ℝ) (fun ω ↦ ⟪y ω, b i⟫_ℝ)) j)
      le_rfl
  have hball : ∀ (s : Y) (r : ℝ), 0 < r → MeasurableSet[ℳ] (y ⁻¹' Metric.ball s r) := by
    intro s r hr
    let fterm : ι → Ω → ℝ≥0∞ := fun j ω ↦ ENNReal.ofReal ((⟪y ω, b j⟫_ℝ - ⟪s, b j⟫_ℝ) ^ 2)
    have hterm : ∀ j : ι, Measurable (fterm j) := fun j ↦
      (((hinner_m j).sub measurable_const).pow_const 2).ennreal_ofReal
    let g : Ω → ℝ≥0∞ := fun ω ↦ ∑' j : ι, fterm j ω
    have hsum : ∀ t : Finset ι, Measurable (fun ω ↦ ∑ j ∈ t, fterm j ω) := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact measurable_const
      | @insert a t ha ih =>
        simp only [Finset.sum_insert ha]; exact (hterm a).add ih
    have hg : Measurable g := by
      have hgeq : g = fun ω ↦ ⨆ t : Finset ι, ∑ j ∈ t, fterm j ω :=
        funext fun ω ↦ tsum_eq_iSup_sum
      rw [hgeq]
      exact Measurable.iSup hsum
    have hpre : y ⁻¹' Metric.ball s r = g ⁻¹' Iio (ENNReal.ofReal (r ^ 2)) := by
      ext ω
      simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, mem_Iio, g, fterm]
      have hparseval : ENNReal.ofReal (‖y ω - s‖ ^ 2) =
          ∑' j : ι, ENNReal.ofReal ((⟪y ω, b j⟫_ℝ - ⟪s, b j⟫_ℝ) ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ← b.tsum_enorm_sq_inner (y ω - s)]
        refine tsum_congr fun j ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
          sq_abs, real_inner_comm, inner_sub_left]
      rw [← hparseval, ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hr),
        sq_lt_sq₀ (norm_nonneg _) hr.le]
    rw [hpre]
    exact hg measurableSet_Iio
  rcases ((countable_range b).isSeparable.span (R := ℝ)).closure with ⟨D, hDc, hDd⟩
  have hDdense : ∀ x : Y, x ∈ closure D := fun x ↦ hDd <| by
    rw [← Submodule.topologicalClosure_coe, b.dense_span]
    exact Submodule.mem_top
  refine measurable_generateFrom fun U hU ↦ ?_
  let I : Set (Y × ℚ) := {p | p.1 ∈ D ∧ 0 < p.2 ∧ Metric.ball p.1 (p.2 : ℝ) ⊆ U}
  have hIc : I.Countable := (hDc.prod (to_countable (univ : Set ℚ))).mono
    (show I ⊆ D ×ˢ (univ : Set ℚ) from fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
  have hUeq : U = ⋃ p ∈ I, Metric.ball p.1 (p.2 : ℝ) := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun p hp ↦ hp.2.2)
    obtain ⟨ε, hε, hballε⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
    obtain ⟨s, hsD, hxs⟩ := Metric.mem_closure_iff.mp (hDdense x) (q : ℝ) hq0
    refine mem_biUnion (show (s, q) ∈ I from ⟨hsD, Rat.cast_pos.mp hq0, fun z hz ↦ hballε ?_⟩) ?_
    · simp only [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z s x, dist_comm x s]
    · exact Metric.mem_ball.mpr hxs
  rw [hUeq, preimage_iUnion₂]
  exact MeasurableSet.biUnion hIc fun p hp ↦ hball p.1 (p.2 : ℝ) (Rat.cast_pos.mpr hp.2.1)

/-! ### 5. Conditional expectation, adaptedness, and conditional independence (App. B.2–B.3) -/
section CondExp
variable {G F₁ F₂ : MeasurableSpace Ω}
/-- If `{f_k, F_k}` is an adaptive sequence in a normed space, then `{‖f_k‖, F_k}` is a real-valued
adaptive sequence (App. B.2, `ZLCL-arXiv-2026-3-30.tex` L2324). -/
theorem IsAdaptiveSeq.norm {X : Type*} [NormedAddCommGroup X] {F : ℕ → MeasurableSpace Ω}
    {f : ℕ → Ω → X} (hf : IsAdaptiveSeq P F f) :
    IsAdaptiveSeq P F (fun k ω ↦ ‖f k ω‖) := by
  rcases isAdaptiveSeq_iff.mp hf with ⟨hF, hL0⟩
  refine isAdaptiveSeq_iff.mpr ⟨hF, fun k ↦ ?_⟩
  rcases inL0Sub_iff.mp (hL0 k) with ⟨hm, hmeas⟩
  exact inL0Sub_iff.mpr ⟨hm, hmeas.norm⟩
/-- Existence and a.e. uniqueness of `P[f | G]` in `L⁰(Ω, G; X) ∩ L¹(Ω; X)`
(Lemma B.3, ). -/
theorem existsUnique_condExp_inL0Sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hm : G ≤ mΩ) [SigmaFinite (P.trim hm)] {f : Ω → X} (hf : Integrable f P) :
    (InL0Sub P G (P[f | G]) ∧ Integrable (P[f | G]) P ∧
        (∀ F ∈ condIntDomain P G f ∩ condIntDomain P G (P[f | G]),
          ∫ ω in F, P[f | G] ω ∂P = ∫ ω in F, f ω ∂P) ∧
        ∀ A : Set Ω, MeasurableSet[G] A → ∫ ω in A, P[f | G] ω ∂P = ∫ ω in A, f ω ∂P) ∧
      ∀ g : Ω → X, InL0Sub P G g → Integrable g P →
        (∀ A : Set Ω, MeasurableSet[G] A → ∫ ω in A, g ω ∂P = ∫ ω in A, f ω ∂P) →
        g =ᵐ[P] P[f | G] := by
  let : MeasurableSpace Ω := mΩ
  have hset : ∀ A, MeasurableSet[G] A → ∫ ω in A, P[f | G] ω ∂P = ∫ ω in A, f ω ∂P :=
    fun _ hA ↦ setIntegral_condExp hm hf hA
  exact ⟨⟨inL0Sub_iff.mpr ⟨hm, (stronglyMeasurable_condExp (m := G)).aestronglyMeasurable⟩,
      integrable_condExp, fun F hF ↦ hset F (mem_condIntDomain_iff.mp hF.1).1, hset⟩,
    fun g hgL0 hgI hgeq ↦ ae_eq_condExp_of_forall_setIntegral_eq hm hf
      (fun _ _ _ ↦ hgI.integrableOn) (fun s hs _ ↦ hgeq s hs) hgL0.aestronglyMeasurable_of_le⟩
/-- Point evaluation commutes with Bochner mathematical expectation
(Prop. B.3, ). -/
theorem bochnerExpect_clm_apply {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Ω → Y →L[ℝ] Z} (hf : Integrable f P) (y : Y) :
    Integrable (fun ω ↦ f ω y) P ∧ bochnerExpect P (fun ω ↦ f ω y) = bochnerExpect P f y := by
  rw [bochnerExpect_apply, bochnerExpect_apply]
  exact ⟨(ContinuousLinearMap.apply ℝ Z y).integrable_comp hf,
    (ContinuousLinearMap.integral_apply hf y).symm⟩
/-- Norm random element version of operator evaluation under expectation
(Prop. B.3, ). -/
theorem bochnerExpect_clm_apply_isNormRandomElement {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : Ω → Y →L[ℝ] Z}
    (hf_elem : IsNormRandomElement P f) (hf : Integrable f P) (y : Y) :
    IsNormRandomElement P (fun ω ↦ f ω y) ∧ Integrable (fun ω ↦ f ω y) P ∧
      bochnerExpect P (fun ω ↦ f ω y) = bochnerExpect P f y :=
  ⟨hf_elem.isSOTRandomElement.eval y, bochnerExpect_clm_apply hf y⟩

private theorem condExp_clm_comp {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    (hm : G ≤ mΩ) [SigmaFinite (P.trim hm)] (L : E₁ →L[ℝ] E₂) {φ : Ω → E₁} (hφ : Integrable φ P) :
    P[fun ω ↦ L (φ ω) | G] =ᵐ[P] fun ω ↦ L (P[φ | G] ω) := by
  let : MeasurableSpace Ω := mΩ; have hc : Integrable (P[φ | G]) P := integrable_condExp; symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (L.integrable_comp hφ)
    (fun _ _ _ ↦ (L.integrable_comp hc).integrableOn) (fun s hs _ ↦ ?_)
    (L.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_condExp (m := G))).aestronglyMeasurable
  rw [L.integral_comp_comm hc.integrableOn, setIntegral_condExp hm hφ hs,
    (L.integral_comp_comm hφ.integrableOn).symm]
private theorem condExp_indicator_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [IsFiniteMeasure P] (hm : G ≤ mΩ) {B : Set Ω}
    (hB : MeasurableSet[mΩ] B) (x : X) :
    P[B.indicator (fun _ ↦ x) | G] =ᵐ[P] fun ω ↦ P[B.indicator (fun _ ↦ (1 : ℝ)) | G] ω • x := by
  let : MeasurableSpace Ω := mΩ; let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have heq : B.indicator (fun _ ↦ x) = fun ω ↦ L (B.indicator (fun _ ↦ (1 : ℝ)) ω) := by
    ext ω; by_cases hω : ω ∈ B <;> simp [L, hω]
  rw [heq]
  exact (condExp_clm_comp hm L ((integrable_const (1 : ℝ)).indicator hB)).mono fun _ h ↦ by
    simpa [L] using h
private theorem memLp_of_simpleFunc_sub {Y : Type*} [NormedAddCommGroup Y] [IsFiniteMeasure P]
    (hm : G ≤ mΩ) (s : @SimpleFunc Ω G Y) (p : ℝ≥0∞) : MemLp s p P := by
  let : MeasurableSpace Ω := mΩ
  have hs_asm : AEStronglyMeasurable (⇑s) P :=
    (@SimpleFunc.stronglyMeasurable Ω Y G _ s).mono hm |>.aestronglyMeasurable
  let C : ℝ := ∑ u ∈ @SimpleFunc.range Ω Y G s, ‖u‖
  refine MemLp.of_bound hs_asm C (Eventually.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (f := fun u : Y ↦ ‖u‖) (fun u _ ↦ norm_nonneg u)
    (@SimpleFunc.mem_range_self Ω Y G s ω)
private theorem exists_simpleFunc_tendsto_eLpNorm_trim {Y : Type*} [NormedAddCommGroup Y]
    {G : MeasurableSpace Ω} (P' : Measure Ω) {p : ℝ≥0∞} (hp : p ≠ ∞) {y' : Ω → Y}
    (hys : StronglyMeasurable[G] y')
    (hnt : (let : MeasurableSpace Ω := G; eLpNorm y' p P' < ∞)) :
    ∃ s : ℕ → @SimpleFunc Ω G Y,
      Tendsto (fun n ↦ let : MeasurableSpace Ω := G; eLpNorm (⇑(s n) - y') p P') atTop (𝓝 0) := by
  let : MeasurableSpace Ω := G
  let : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩
  let : SeparableSpace (insert (0 : Y) (range y') : Set Y) :=
    ((countable_singleton (0 : Y)).isSeparable.union hys.isSeparable_range).separableSpace
  have hym : Measurable y' := hys.measurable
  refine ⟨SimpleFunc.approxOn y' hym (insert 0 (range y')) 0 (mem_insert 0 (range y')), ?_⟩
  exact SimpleFunc.tendsto_approxOn_Lp_eLpNorm hym (mem_insert 0 (range y')) hp
    (Eventually.of_forall fun ω ↦ subset_closure (mem_insert_of_mem 0 (mem_range_self ω)))
    (by simpa [sub_zero] using hnt)
private theorem ae_eq_of_inL0Sub_indicator {Y Z : Type*} [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] [IsProbabilityMeasure P] {p : ℝ≥0∞} (hp : p ≠ ∞) {C₁ C₂ : ℝ≥0∞}
    (hC₁ : C₁ ≠ ∞) (hC₂ : C₂ ≠ ∞) (L₁ L₂ : (Ω → Y) → (Ω → Z))
    (ha₁ : ∀ u v, MemLp u p P → MemLp v p P → L₁ (u + v) =ᵐ[P] L₁ u + L₁ v)
    (ha₂ : ∀ u v, MemLp u p P → MemLp v p P → L₂ (u + v) =ᵐ[P] L₂ u + L₂ v)
    (hn₁ : ∀ w, MemLp w p P → eLpNorm (L₁ w) 1 P ≤ C₁ * eLpNorm w p P)
    (hn₂ : ∀ w, MemLp w p P → eLpNorm (L₂ w) 1 P ≤ C₂ * eLpNorm w p P)
    (hind : ∀ (c : Y) {B : Set Ω}, MeasurableSet[G] B →
      L₁ (B.indicator fun _ ↦ c) =ᵐ[P] L₂ (B.indicator fun _ ↦ c))
    {y : Ω → Y} (hyG : InL0Sub P G y) (hy : MemLp y p P) : L₁ y =ᵐ[P] L₂ y := by
  let : MeasurableSpace Ω := mΩ; let : MeasurableSpace Y := borel Y; have : BorelSpace Y := ⟨rfl⟩
  rcases inL0Sub_iff.mp hyG with ⟨hm, hyt⟩
  have hsimp : ∀ s : @SimpleFunc Ω G Y, L₁ s =ᵐ[P] L₂ s := fun s ↦ by
    induction s using SimpleFunc.induction with
    | @const c B hB =>
      rw [show ⇑(@SimpleFunc.piecewise Ω Y G B hB (@SimpleFunc.const Ω Y G c)
          (@SimpleFunc.const Ω Y G 0)) = B.indicator (fun _ ↦ c) by
        ext ω; by_cases hω : ω ∈ B <;> simp [SimpleFunc.coe_piecewise, Set.piecewise, hω]]
      exact hind c hB
    | @add f g _ hf hg =>
      have hfl := memLp_of_simpleFunc_sub (P := P) hm f p
      have hgl := memLp_of_simpleFunc_sub (P := P) hm g p
      exact (ha₁ f g hfl hgl).trans ((hf.add hg).trans (ha₂ f g hfl hgl).symm)
  let y' : Ω → Y := hyt.mk y; have hys : StronglyMeasurable[G] y' := hyt.stronglyMeasurable_mk
  have hya : y =ᵐ[P] y' := ae_eq_of_ae_eq_trim hyt.ae_eq_mk
  have hnt : (let : MeasurableSpace Ω := G; eLpNorm y' p (P.trim hm) < ∞) := by
    let : MeasurableSpace Ω := G
    rw [eLpNorm_trim hm hys, ← eLpNorm_congr_ae hya]; exact hy.eLpNorm_lt_top
  obtain ⟨s, htt⟩ := exists_simpleFunc_tendsto_eLpNorm_trim (P.trim hm) hp hys hnt
  have ht : Tendsto (fun n ↦ eLpNorm (⇑(s n) - y) p P) atTop (𝓝 0) := htt.congr fun n ↦ by
    dsimp only
    let : MeasurableSpace Ω := G
    rw [eLpNorm_trim hm ((@SimpleFunc.stronglyMeasurable Ω Y G _ (s n)).sub hys)]
    exact eLpNorm_congr_ae (hya.mono fun _ hω ↦ by simp [hω])
  have hc0 : Tendsto (fun n ↦ C₁ * eLpNorm (⇑(s n) - y) p P + C₂ * eLpNorm (⇑(s n) - y) p P)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (ENNReal.Tendsto.const_mul ht (Or.inr hC₁)).add (ENNReal.Tendsto.const_mul ht (Or.inr hC₂))
  have hsub {L : (Ω → Y) → (Ω → Z)}
      (ha : ∀ u v, MemLp u p P → MemLp v p P → L (u + v) =ᵐ[P] L u + L v) {u : Ω → Y}
      (hu : MemLp u p P) : L u - L y =ᵐ[P] L (u - y) := by
    have h := ha (u - y) y (hu.sub hy) hy; rw [sub_add_cancel] at h
    exact h.mono fun _ hω ↦ sub_eq_of_eq_add hω
  have hle : eLpNorm (L₁ y - L₂ y) 1 P ≤ 0 := ge_of_tendsto hc0 (Eventually.of_forall fun n ↦ by
    have hsl := memLp_of_simpleFunc_sub (P := P) hm (s n) p
    have h0 : eLpNorm (L₁ (s n) - L₂ (s n)) 1 P = 0 :=
      (eLpNorm_eq_zero_iff (f := L₁ (s n) - L₂ (s n)) (μ := P) one_ne_zero).mpr
        ((hsimp (s n)).mono fun _ hω ↦ by simp [hω])
    have htr : eLpNorm (L₁ y - L₂ y) 1 P ≤ eLpNorm (L₁ (s n) - L₁ y) 1 P +
        eLpNorm (L₁ (s n) - L₂ (s n)) 1 P + eLpNorm (L₂ (s n) - L₂ y) 1 P := by
      rw [show L₁ y - L₂ y = (L₁ y - L₁ (s n)) + (L₁ (s n) - L₂ (s n)) + (L₂ (s n) - L₂ y) by
        ext; simp only [Pi.sub_apply, Pi.add_apply]; abel]
      refine (eLpNorm_add_le le_rfl).trans ((add_le_add_left (eLpNorm_add_le le_rfl) _).trans ?_)
      rw [show L₁ y - L₁ (s n) = -(L₁ (s n) - L₁ y) by ext; simp, eLpNorm_neg]
    rw [h0, add_zero, eLpNorm_congr_ae (hsub ha₁ hsl), eLpNorm_congr_ae (hsub ha₂ hsl)] at htr
    exact htr.trans (add_le_add (hn₁ _ (hsl.sub hy)) (hn₂ _ (hsl.sub hy))))
  exact ((eLpNorm_eq_zero_iff (f := L₁ y - L₂ y) (μ := P) one_ne_zero).mp
    (nonpos_iff_eq_zero.mp hle)).mono fun _ hω ↦ sub_eq_zero.mp hω
private theorem eLpNorm_one_le_of_ae {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {u : Ω → E₁} {v : Ω → E₂} (hu : AEStronglyMeasurable[mΩ] u P)
    (hv : AEStronglyMeasurable[mΩ] v P) (h : ∀ᵐ ω ∂P, ‖u ω‖ ≤ ‖v ω‖) :
    eLpNorm u 1 P ≤ eLpNorm v 1 P := by
  let : MeasurableSpace Ω := mΩ
  rw [eLpNorm_one_eq_lintegral_eNorm hu, eLpNorm_one_eq_lintegral_eNorm hv]
  refine lintegral_mono_ae (h.mono fun ω hω ↦ ?_)
  rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hω
private theorem eLpNorm_one_clm_apply_le {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : Ω → Y →L[ℝ] Z} {u : Ω → Y}
    (hTa : ∀ y : Y, AEStronglyMeasurable[mΩ] (fun ω ↦ T ω y) P)
    (hTn : MemLp (fun ω ↦ ‖T ω‖) 2 P) (hu : MemLp u 2 P) :
    Integrable (fun ω ↦ T ω (u ω)) P ∧
      eLpNorm (fun ω ↦ T ω (u ω)) 1 P ≤ eLpNorm (fun ω ↦ ‖T ω‖) 2 P * eLpNorm u 2 P := by
  let : MeasurableSpace Ω := mΩ
  have h1 : eLpNorm (fun ω ↦ T ω (u ω)) 1 P ≤ eLpNorm (fun ω ↦ ‖T ω‖ • u ω) 1 P :=
    eLpNorm_one_le_of_ae (aestronglyMeasurable_clm_apply hu.aestronglyMeasurable hTa)
      (hTn.aestronglyMeasurable.smul hu.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]; exact (T ω).le_opNorm (u ω))
  have hb := h1.trans (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    hTn.aestronglyMeasurable hu.aestronglyMeasurable)
  have hu_asm := aestronglyMeasurable_clm_apply hu.aestronglyMeasurable hTa
  have hm1 : MemLp (fun ω ↦ T ω (u ω)) 1 P := by
    by_cases hp : eLpNorm (fun ω ↦ T ω (u ω)) 1 P = ⊤
    · exact absurd (le_of_eq_of_le hp.symm hb) (not_le_of_gt (ENNReal.mul_lt_top hTn.eLpNorm_lt_top
        hu.eLpNorm_lt_top))
    · exact memLp_iff.mpr (lt_top_iff_ne_top.mpr hp)
  exact ⟨memLp_one_iff_integrable.mp hm1, hb⟩
private theorem condExp_clm_add {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] (G : MeasurableSpace Ω)
    {T : Ω → Y →L[ℝ] Z} (hTa : ∀ y, AEStronglyMeasurable[mΩ] (fun ω ↦ T ω y) P)
    (hTn : MemLp (fun ω ↦ ‖T ω‖) 2 P) {u v : Ω → Y} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    P[fun ω ↦ T ω ((u + v) ω) | G] =ᵐ[P]
      P[fun ω ↦ T ω (u ω) | G] + P[fun ω ↦ T ω (v ω) | G] := by
  let : MeasurableSpace Ω := mΩ
  rw [show (fun ω ↦ T ω ((u + v) ω)) = (fun ω ↦ T ω (u ω)) + fun ω ↦ T ω (v ω) from
    funext fun ω ↦ map_add (T ω) (u ω) (v ω)]
  exact condExp_add (eLpNorm_one_clm_apply_le hTa hTn hu).1
    (eLpNorm_one_clm_apply_le hTa hTn hv).1 G
/-- Pull-out of a `G`-measurable `L²` vector argument
(Prop. B.4, ). -/
theorem condExp_clm_apply_ae {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] [IsProbabilityMeasure P]
    {f : Ω → Y →L[ℝ] Z} {y : Ω → Y} (hf : MemLp f 2 P) (hy : MemLp y 2 P) (hyG : InL0Sub P G y) :
    Integrable (fun ω ↦ f ω (y ω)) P ∧
      P[fun ω ↦ f ω (y ω) | G] =ᵐ[P] fun ω ↦ P[f | G] ω (y ω) := by
  let : MeasurableSpace Ω := mΩ; have hm : G ≤ mΩ := hyG.hm; have hfI := hf.integrable one_le_two
  let ev : Y → (Y →L[ℝ] Z) →L[ℝ] Z := ContinuousLinearMap.apply ℝ Z
  have hfe : ∀ u : Y, AEStronglyMeasurable[mΩ] (fun ω ↦ f ω u) P :=
    fun u ↦ (ev u).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine ⟨(eLpNorm_one_clm_apply_le hfe hf.norm hy).1, ?_⟩
  have hfG : MemLp (P[f | G]) 2 P := hf.condExp (m := G) one_le_two
  have hfGe : ∀ u : Y, AEStronglyMeasurable[mΩ] (fun ω ↦ P[f | G] ω u) P :=
    fun u ↦ (ev u).continuous.comp_aestronglyMeasurable hfG.aestronglyMeasurable
  refine ae_eq_of_inL0Sub_indicator (P := P) (p := 2) (by simp) hf.norm.eLpNorm_lt_top.ne
    hfG.norm.eLpNorm_lt_top.ne (fun u ↦ P[fun ω ↦ f ω (u ω) | G]) (fun u ω ↦ P[f | G] ω (u ω))
    (fun u v hu hv ↦ condExp_clm_add G hfe hf.norm hu hv)
    (fun u v _ _ ↦ Eventually.of_forall fun ω ↦ map_add (P[f | G] ω) (u ω) (v ω))
    (fun w hw ↦ (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans (eLpNorm_one_clm_apply_le hfe hf.norm
      hw).2) (fun w hw ↦ (eLpNorm_one_clm_apply_le hfGe hfG.norm hw).2) (fun c B hB ↦ ?_) hyG hy
  rw [show (fun ω ↦ f ω ((B.indicator fun _ ↦ c) ω)) = B.indicator (fun ω ↦ f ω c) by
      ext ω; by_cases h : ω ∈ B <;> simp [h],
    show (fun ω ↦ P[f | G] ω ((B.indicator fun _ ↦ c) ω)) = B.indicator (fun ω ↦ P[f | G] ω c) by
      ext ω; by_cases h : ω ∈ B <;> simp [h]]
  filter_upwards [condExp_indicator (m := G) ((ev c).integrable_comp hfI) hB,
    condExp_clm_comp hm (ev c) hfI] with ω h1 h2
  dsimp only [ev, ContinuousLinearMap.apply_apply] at h1 h2; rw [h1]
  by_cases h : ω ∈ B <;> simp [h, h2]

private theorem norm_condExp_indicator_one_le_one [IsProbabilityMeasure P] (hm : G ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[mΩ] A) :
    ∀ᵐ ω ∂P, ‖P[A.indicator (fun _ ↦ (1 : ℝ)) | G] ω‖ ≤ 1 := by
  let : MeasurableSpace Ω := mΩ; let iA : Ω → ℝ := A.indicator fun _ ↦ 1
  have h0 : 0 ≤ᵐ[P] P[iA | G] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have h1 : P[iA | G] ≤ᵐ[P] P[fun _ ↦ (1 : ℝ) | G] :=
    condExp_mono ((integrable_const (1 : ℝ)).indicator hA) (integrable_const (1 : ℝ))
      (Eventually.of_forall fun ω ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  have hc : P[fun _ ↦ (1 : ℝ) | G] =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_const (1 : ℝ))
      (fun _ _ _ ↦ integrableOn_const) (fun _ _ _ ↦ rfl)
      (@stronglyMeasurable_const Ω ℝ G _ 1).aestronglyMeasurable).symm
  filter_upwards [h0, h1, hc] with ω hω0 hω1 hωc
  exact (Real.norm_of_nonneg hω0).le.trans (hω1.trans (le_of_eq hωc))
private theorem integrable_smul_of_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ω → ℝ} {ψ : Ω → E} (hφ : AEStronglyMeasurable[mΩ] φ P) (hb : ∀ᵐ ω ∂P, ‖φ ω‖ ≤ 1)
    (hψ : Integrable ψ P) : Integrable (fun ω ↦ φ ω • ψ ω) P := by
  let : MeasurableSpace Ω := mΩ
  refine Integrable.mono' hψ.norm (hφ.smul hψ.1) (hb.mono fun ω hω ↦ ?_)
  rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hω
private theorem ae_eq_condExp_of_sup_rect [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hgm : AEStronglyMeasurable[m₁ ⊔ m₂] g P)
    (hrect : ∀ ⦃A B : Set Ω⦄, MeasurableSet[m₁] A → MeasurableSet[m₂] B →
      ∫ ω in A ∩ B, g ω ∂P = ∫ ω in A ∩ B, f ω ∂P) : g =ᵐ[P] P[f | m₁ ⊔ m₂] := by
  let : MeasurableSpace Ω := mΩ; have hs : m₁ ⊔ m₂ ≤ mΩ := sup_le hm₁ hm₂
  set S : Set (Set Ω) := {s | ∃ A B, MeasurableSet[m₁] A ∧ MeasurableSet[m₂] B ∧ s = A ∩ B}
  have hgen : m₁ ⊔ m₂ = MeasurableSpace.generateFrom S := le_antisymm
    (sup_le (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom ⟨A, univ, hA, .univ,
        (inter_univ A).symm⟩) (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨univ, B, .univ, hB, (univ_inter B).symm⟩))
    (MeasurableSpace.generateFrom_le (by rintro _ ⟨A, B, hA, hB, rfl⟩; exact
      ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ hA).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ hB)))
  have hpi : IsPiSystem S := by
    rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, by ext; simp; tauto⟩
  have huniv : ∫ ω, g ω ∂P = ∫ ω, f ω ∂P := by simpa using hrect .univ .univ
  refine ae_eq_condExp_of_forall_setIntegral_eq hs hf (fun _ _ _ ↦ hg.integrableOn)
    (fun M hM _ ↦ @MeasurableSpace.induction_on_inter Ω (m₁ ⊔ m₂)
      (fun s _ ↦ ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P) S hgen hpi (by simp)
      (by rintro _ ⟨A, B, hA, hB, rfl⟩; exact hrect hA hB) (fun t ht _ ↦ by
        linarith [integral_add_compl (hs _ ht) hg, integral_add_compl (hs _ ht) hf])
      (fun u hd hum hue ↦ ?_) M hM) hgm
  rw [integral_iUnion (fun n ↦ hs _ (hum n)) hd hg.integrableOn,
    integral_iUnion (fun n ↦ hs _ (hum n)) hd hf.integrableOn]; exact tsum_congr hue
private theorem setIntegral_rect_indep {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hind : Indep m₁ m₂ P) {A E B : Set Ω} {Z : Ω → ℝ} (hA : MeasurableSet[m₁] A)
    (hE : MeasurableSet[m₁] E) (hB : MeasurableSet[m₂] B) (hZ : StronglyMeasurable[m₂] Z) :
    ∫ ω in A ∩ B, E.indicator (fun _ ↦ (1 : ℝ)) ω * Z ω ∂P =
      (∫ _ in A ∩ E, (1 : ℝ) ∂P) * ∫ ω in B, Z ω ∂P := by
  let : MeasurableSpace Ω := mΩ
  set X : Ω → ℝ := (A ∩ E).indicator fun _ ↦ 1; set Y : Ω → ℝ := B.indicator Z
  have hX := (@stronglyMeasurable_const Ω ℝ m₁ _ 1).indicator (hA.inter hE)
  have hY : StronglyMeasurable[m₂] Y := hZ.indicator hB
  have hXY : IndepFun X Y P := (IndepFun_iff X Y P).mpr fun t1 t2 ht1 ht2 ↦
    (Indep_iff _ _ P).mp hind t1 t2 (hX.measurable.comap_le _ ht1) (hY.measurable.comap_le _ ht2)
  rw [← integral_indicator ((hm₁ _ hA).inter (hm₂ _ hB)),
    show (A ∩ B).indicator (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * Z ω) = X * Y by
      ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> by_cases h3 : ω ∈ E <;>
        simp [X, Y, h1, h2, h3],
    hXY.integral_mul_eq_mul_integral (hX.mono hm₁).aestronglyMeasurable
      (hY.mono hm₂).aestronglyMeasurable,
    integral_indicator ((hm₁ _ hA).inter (hm₁ _ hE)), integral_indicator (hm₂ _ hB)]
/-- Tail conditional independence for two independent families (Prop. B.5, ). -/
theorem condIndepTwo_tail_of_indep_sigma [IsProbabilityMeasure P] {F G : ℕ → MeasurableSpace Ω}
    (hF : ∀ i, F i ≤ mΩ) (hG : ∀ i, G i ≤ mΩ) (hind : Indep (⨆ i : ℕ, F i) (⨆ i : ℕ, G i) P)
    (k : ℕ) : CondIndepTwo P (⨆ i < k, (F i ⊔ G i)) (⨆ i ≥ k, F i) (⨆ i ≥ k, G i) := by
  set Fa := ⨆ i : ℕ, F i; set Ga := ⨆ i : ℕ, G i; let : MeasurableSpace Ω := mΩ
  set F₀ := ⨆ i < k, F i; set G₀ := ⨆ i < k, G i; set F₁ := ⨆ i ≥ k, F i; set G₁ := ⨆ i ≥ k, G i
  have hFa : Fa ≤ mΩ := iSup_le hF; have hGa : Ga ≤ mΩ := iSup_le hG
  have hF₀a : F₀ ≤ Fa := iSup₂_le fun i _ ↦ le_iSup F i
  have hG₀a : G₀ ≤ Ga := iSup₂_le fun i _ ↦ le_iSup G i
  have hF₁a : F₁ ≤ Fa := iSup₂_le fun i _ ↦ le_iSup F i
  have hG₁a : G₁ ≤ Ga := iSup₂_le fun i _ ↦ le_iSup G i
  have hF₀ : F₀ ≤ mΩ := hF₀a.trans hFa; have hG₀ : G₀ ≤ mΩ := hG₀a.trans hGa
  rw [show (⨆ i < k, (F i ⊔ G i)) = F₀ ⊔ G₀ from le_antisymm
    (iSup₂_le fun i hi ↦ sup_le (le_sup_of_le_left (le_iSup₂ (f := fun j (_ : j < k) ↦ F j) i hi))
      (le_sup_of_le_right (le_iSup₂ (f := fun j (_ : j < k) ↦ G j) i hi)))
    (sup_le (iSup₂_le fun i hi ↦ le_iSup₂_of_le i hi le_sup_left)
      (iSup₂_le fun i hi ↦ le_iSup₂_of_le i hi le_sup_right))]
  set Fk := F₀ ⊔ G₀; have hFk : Fk ≤ mΩ := sup_le hF₀ hG₀
  refine condIndepTwo_iff.mpr ⟨hFk, hF₁a.trans hFa, hG₁a.trans hGa, fun E D hE hD ↦ ?_⟩
  set e : Ω → ℝ := E.indicator fun _ ↦ 1; set d : Ω → ℝ := D.indicator fun _ ↦ 1
  have hEm : MeasurableSet[mΩ] E := (hF₁a.trans hFa) _ hE
  have hDm : MeasurableSet[mΩ] D := (hG₁a.trans hGa) _ hD
  have heI : Integrable e P := (integrable_const (1 : ℝ)).indicator hEm
  have hdI : Integrable d P := (integrable_const (1 : ℝ)).indicator hDm
  have hcgI : Integrable (P[d | G₀]) P := integrable_condExp
  have hcgS : StronglyMeasurable[G₀] (P[d | G₀]) := stronglyMeasurable_condExp
  have hcl1 : P[d | G₀] =ᵐ[P] P[d | Fk] := ae_eq_condExp_of_sup_rect hF₀ hG₀ hdI hcgI
    ((hcgS.mono (le_sup_right : G₀ ≤ Fk)).aestronglyMeasurable)
    (fun A B hA hB ↦ by
      have h1 := setIntegral_rect_indep (Z := P[d | G₀]) hFa hGa hind (hF₀a _ hA) .univ (hG₀a _ hB)
        (hcgS.mono hG₀a)
      have h2 := setIntegral_rect_indep (Z := d) hFa hGa hind (hF₀a _ hA) .univ (hG₀a _ hB)
        ((@stronglyMeasurable_const Ω ℝ Ga _ 1).indicator (hG₁a _ hD))
      simp only [indicator_univ, one_mul, inter_univ] at h1 h2
      rw [h1, setIntegral_condExp hG₀ hdI hB, ← h2])
  have hprI : Integrable (fun ω ↦ P[e | Fk] ω * P[d | Fk] ω) P :=
    integrable_smul_of_norm_le_one (mΩ := mΩ) (integrable_condExp : Integrable (P[e | Fk]) P).1
      (norm_condExp_indicator_one_le_one hFk hEm) integrable_condExp
  have hmI : Integrable (fun ω ↦ e ω * P[d | G₀] ω) P := Integrable.mono' hcgI.norm
    (heI.1.mul hcgI.1) (Eventually.of_forall fun ω ↦ by dsimp [e]; by_cases h : ω ∈ E <;> simp [h])
  have hpull : P[fun ω ↦ e ω * P[d | G₀] ω | Fk] =ᵐ[P] fun ω ↦ P[e | Fk] ω * P[d | G₀] ω :=
    condExp_smul_of_aestronglyMeasurable_right heI hmI
      ((hcgS.mono (le_sup_right : G₀ ≤ Fk)).aestronglyMeasurable)
  symm
  refine ae_eq_condExp_of_sup_rect hF₀ hG₀ ((integrable_const (1 : ℝ)).indicator (hEm.inter hDm))
    hprI ((stronglyMeasurable_condExp (m := Fk)).mul
      (stronglyMeasurable_condExp (m := Fk))).aestronglyMeasurable fun A B hA hB ↦ ?_
  have hAB : MeasurableSet[Fk] (A ∩ B) :=
    ((le_sup_left : F₀ ≤ Fk) _ hA).inter ((le_sup_right : G₀ ≤ Fk) _ hB)
  have hae : (fun ω ↦ P[e | Fk] ω * P[d | Fk] ω) =ᵐ[P] P[fun ω ↦ e ω * P[d | G₀] ω | Fk] := by
    filter_upwards [hcl1, hpull] with ω h1 h2; rw [← h1, h2]
  rw [setIntegral_congr_ae (hFk _ hAB) (hae.mono fun _ h _ ↦ h), setIntegral_condExp hFk hmI hAB,
    setIntegral_rect_indep (Z := P[d | G₀]) hFa hGa hind (hF₀a _ hA) (hF₁a _ hE) (hG₀a _ hB)
      (hcgS.mono hG₀a), setIntegral_condExp hG₀ hdI hB,
    ← setIntegral_rect_indep (Z := d) hFa hGa hind (hF₀a _ hA) (hF₁a _ hE) (hG₀a _ hB)
      ((@stronglyMeasurable_const Ω ℝ Ga _ 1).indicator (hG₁a _ hD))]
  refine setIntegral_congr_ae (hFk _ hAB) (Eventually.of_forall fun ω _ ↦ ?_)
  dsimp only [e, d]; by_cases h1 : ω ∈ E <;> by_cases h2 : ω ∈ D <;> simp [h1, h2]
/-- Tail conditional independence for independent sequences (Prop. B.5, ). -/
theorem condIndepTwo_tail_of_indep {X₁ X₂ : Type*} [IsProbabilityMeasure P]
    {τ₁ : TopologicalSpace X₁} {τ₂ : TopologicalSpace X₂} {f : ℕ → Ω → X₁} {g : ℕ → Ω → X₂}
    (hf : ∀ i, @Measurable Ω X₁ mΩ (@borel X₁ τ₁) (f i))
    (hg : ∀ i, @Measurable Ω X₂ mΩ (@borel X₂ τ₂) (g i))
    (hind : Indep (⨆ i : ℕ, genSigma τ₁ (f i)) (⨆ i : ℕ, genSigma τ₂ (g i)) P) (k : ℕ) :
    CondIndepTwo P (⨆ i < k, (genSigma τ₁ (f i) ⊔ genSigma τ₂ (g i)))
      (⨆ i ≥ k, genSigma τ₁ (f i)) (⨆ i ≥ k, genSigma τ₂ (g i)) :=
  condIndepTwo_tail_of_indep_sigma (fun i ↦ (genSigma_def _ _).symm ▸ (hf i).comap_le)
    (fun i ↦ (genSigma_def _ _).symm ▸ (hg i).comap_le) hind k

section CondIndepBanach
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [IsProbabilityMeasure P]
/-- Factorization `E[1_A f | G] = E[1_A | G] • E[f | G]` under `CondIndepTwo`
(Lemma B.4, ). -/
theorem condExp_indicator_mul_of_condIndepTwo {A : Set Ω} {f : Ω → X}
    (hCI : CondIndepTwo P G F₁ F₂) (hfF₁ : InL0Sub P F₁ f) (hA : MeasurableSet[F₂] A)
    (hf : Integrable f P) : P[A.indicator f | G] =ᵐ[P]
      fun ω ↦ P[A.indicator (fun _ ↦ (1 : ℝ)) | G] ω • P[f | G] ω := by
  let : MeasurableSpace Ω := mΩ; rcases condIndepTwo_iff.mp hCI with ⟨hm, hF₁_le, hF₂_le, hCI_ind⟩
  let iA : Ω → ℝ := A.indicator fun _ ↦ 1; have hAm : MeasurableSet[mΩ] A := hF₂_le _ hA
  have hbA := norm_condExp_indicator_one_le_one (P := P) hm hAm
  have hcAa := (integrable_condExp : Integrable (P[iA | G]) P).1
  refine ae_eq_of_inL0Sub_indicator (P := P) (p := 1) (by simp) (C₁ := 1) (C₂ := 1)
    (by simp) (by simp) (fun u ↦ P[A.indicator u | G]) (fun u ω ↦ P[iA | G] ω • P[u | G] ω)
    (fun u v hu hv ↦ by
      rw [show A.indicator (u + v) = A.indicator u + A.indicator v by
        ext ω; by_cases h : ω ∈ A <;> simp [h]]
      exact condExp_add ((memLp_one_iff_integrable.mp hu).indicator hAm)
        ((memLp_one_iff_integrable.mp hv).indicator hAm) G)
    (fun u v hu hv ↦ (condExp_add (memLp_one_iff_integrable.mp hu)
      (memLp_one_iff_integrable.mp hv) G).mono fun _ hω ↦ by simp [hω, smul_add])
    (fun w hw ↦ by
      rw [one_mul]; have hwI := memLp_one_iff_integrable.mp hw
      exact (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans (eLpNorm_one_le_of_ae
        (hwI.indicator hAm).1 hwI.1 (Eventually.of_forall fun ω ↦ by
          by_cases h : ω ∈ A <;> simp [h])))
    (fun w _ ↦ by
      rw [one_mul]; have hcw : Integrable (P[w | G]) P := integrable_condExp
      exact (eLpNorm_one_le_of_ae (u := P[iA | G] • P[w | G]) (hcAa.smul hcw.1) hcw.1
        (hbA.mono fun ω h ↦ by
          change ‖P[iA | G] ω • P[w | G] ω‖ ≤ ‖P[w | G] ω‖; rw [norm_smul]
          exact mul_le_of_le_one_left (norm_nonneg _) h)).trans
          (eLpNorm_condExp_le_eLpNorm _ le_rfl))
    (fun x B hB ↦ ?_) hfF₁ (memLp_one_iff_integrable.mpr hf)
  rw [show A.indicator (B.indicator fun _ ↦ x) = (B ∩ A).indicator (fun _ ↦ x) by
    ext ω; by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]]
  have hBm : MeasurableSet[mΩ] B := hF₁_le _ hB
  filter_upwards [condExp_indicator_const hm (hBm.inter hAm) x,
    condExp_indicator_const hm hBm x, hCI_ind hB hA] with ω h1 h2 h3
  rw [h1, h3, h2, mul_comm, mul_smul]
/-- Conditional expectation factorization `E[1_A f | G] = E[1_A | G] • E[f | G]`
(Lemma B.4, ). -/
theorem condExp_indicator_mul_of_condIndep {A : Set Ω} {f : Ω → X}
    (hf_elem : IsNormRandomElement P f) (hf : Integrable f P)
    (hCI : CondIndepElemTwo P G (inferInstance : TopologicalSpace X) f
      (inferInstance : TopologicalSpace ℝ) (A.indicator fun _ ↦ (1 : ℝ))) :
    P[A.indicator f | G] =ᵐ[P]
      fun ω ↦ P[A.indicator (fun _ ↦ (1 : ℝ)) | G] ω • P[f | G] ω := by
  refine condExp_indicator_mul_of_condIndepTwo (condIndepElemTwo_iff.mp hCI)
    hf_elem.inL0Sub_genSigma ?_ hf
  rw [genSigma_def]; exact ⟨{(1 : ℝ)}, isClosed_measurableSet_borel isClosed_singleton, by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]⟩
/-- Identity `E[T f | G] = E[T E[f | G] | G]` under `CondIndepTwo`
(Prop. B.6, ). -/
theorem condExp_clm_apply_of_condIndepTwo {T : Ω → X →L[ℝ] Y} {f : Ω → X}
    (hCI : CondIndepTwo P G F₁ F₂) (hTF₁ : ∀ x : X, InL0Sub P F₁ (fun ω ↦ T ω x))
    (hT_norm : MemLp (fun ω ↦ ‖T ω‖) 2 P) (hfF₂ : InL0Sub P F₂ f) (hf : MemLp f 2 P) :
    P[fun ω ↦ T ω (f ω) | G] =ᵐ[P] P[fun ω ↦ T ω (P[f | G] ω) | G] := by
  let : MeasurableSpace Ω := mΩ; rcases condIndepTwo_iff.mp hCI with ⟨hm, _, hF₂_le, _⟩
  have hTa : ∀ x : X, AEStronglyMeasurable[mΩ] (fun ω ↦ T ω x) P :=
    fun x ↦ (hTF₁ x).aestronglyMeasurable
  have hTx : ∀ x : X, Integrable (fun ω ↦ T ω x) P :=
    fun x ↦ (eLpNorm_one_clm_apply_le hTa hT_norm (memLp_const x)).1
  refine ae_eq_of_inL0Sub_indicator (P := P) (p := 2) (by simp)
    hT_norm.eLpNorm_lt_top.ne hT_norm.eLpNorm_lt_top.ne
    (fun u ↦ P[fun ω ↦ T ω (u ω) | G]) (fun u ↦ P[fun ω ↦ T ω (P[u | G] ω) | G])
    (fun u v hu hv ↦ condExp_clm_add G hTa hT_norm hu hv)
    (fun u v hu hv ↦ (condExp_congr_ae ((condExp_add (hu.integrable one_le_two)
        (hv.integrable one_le_two) G).mono fun ω hω ↦ by simp [hω, map_add])).trans
      (condExp_add (eLpNorm_one_clm_apply_le hTa hT_norm (hu.condExp (m := G) one_le_two)).1
        (eLpNorm_one_clm_apply_le hTa hT_norm (hv.condExp (m := G) one_le_two)).1 G))
    (fun w hw ↦ (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans
      (eLpNorm_one_clm_apply_le hTa hT_norm hw).2)
    (fun w hw ↦ (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans
      ((eLpNorm_one_clm_apply_le hTa hT_norm (hw.condExp (m := G) one_le_two)).2.trans
        (mul_le_mul_of_nonneg_left (eLpNorm_condExp_le_eLpNorm _ one_le_two) zero_le)))
    (fun x B hB ↦ ?_) hfF₂ hf
  have hBm : MeasurableSet[mΩ] B := hF₂_le _ hB
  rw [show (fun ω ↦ T ω ((B.indicator fun _ ↦ x) ω)) = B.indicator (fun ω ↦ T ω x) by
    ext ω; by_cases h : ω ∈ B <;> simp [h]]
  have hrhs : (fun ω ↦ T ω (P[B.indicator (fun _ ↦ x) | G] ω)) =ᵐ[P]
      fun ω ↦ P[B.indicator (fun _ ↦ (1 : ℝ)) | G] ω • T ω x :=
    (condExp_indicator_const hm hBm x).mono fun ω hω ↦ by simp only [hω, map_smul]
  have hsI := integrable_smul_of_norm_le_one (mΩ := mΩ)
    (integrable_condExp : Integrable (P[B.indicator (fun _ ↦ (1 : ℝ)) | G]) P).1
    (norm_condExp_indicator_one_le_one hm hBm) (hTx x)
  exact (condExp_indicator_mul_of_condIndepTwo hCI (hTF₁ x) hB (hTx x)).trans
    ((condExp_smul_of_aestronglyMeasurable_left
      (stronglyMeasurable_condExp (m := G)).aestronglyMeasurable hsI (hTx x)).symm.trans
      (condExp_congr_ae hrhs.symm))
/-- Conditional expectation identity `E[T f | G] = E[T E[f | G] | G]`
(Prop. B.6, ). -/
theorem condExp_clm_apply_of_condIndep {T : Ω → X →L[ℝ] Y} {f : Ω → X}
    (hT : IsSOTRandomElement P T) (hT_sq : Integrable (fun ω ↦ ‖T ω‖ ^ 2) P)
    (hf_elem : IsNormRandomElement P f) (hf : MemLp f 2 P)
    (hCI : CondIndepElemTwo P G (strongOpTopology X Y) T (inferInstance : TopologicalSpace X) f) :
    P[fun ω ↦ T ω (f ω) | G] =ᵐ[P] P[fun ω ↦ T ω (P[f | G] ω) | G] := by
  let : MeasurableSpace Ω := mΩ
  have hTm := (isRandomElement_iff.mp (isSOTRandomElement_iff.mp hT)).1
  have hTnm : Measurable (fun ω ↦ ‖T ω‖) := BorelSpace.measurable_eq (α := ℝ) ▸
    measurable_strongOp_opNorm.comp (strongOpBorel_def X Y ▸ hTm)
  exact condExp_clm_apply_of_condIndepTwo (condIndepElemTwo_iff.mp hCI)
    (fun x ↦ (hT.eval x).inL0Sub_genSigma.mono (genSigma_eval_le_strongOp T x)
      ((genSigma_def _ T).symm ▸ hTm.comap_le))
    ((memLp_two_iff_integrable_sq hTnm.aestronglyMeasurable).mpr hT_sq)
    hf_elem.inL0Sub_genSigma hf
end CondIndepBanach
end CondExp
end Papers.arxiv_2303_11789
