module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Chihara, "Proximal algorithm and
   calibrated cycles", arXiv:2312.11304, https://arxiv.org/abs/2312.11304v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.HodgeL2Representative
public import Papers.arxiv_2312_11304.Defs

import PaperLib.Analysis.InnerProductSpace.CalibrationCone
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Positive Currents, Transversal Forms, and Proposition 2.6

Formalizes the positive-currents and compactness half of §2.3 of Ryohei Chihara, *Proximal
algorithm and calibrated cycles* (`arXiv:2312.11304v1`, `main.tex:120–147`) under standard Lean
axioms on compact oriented Riemannian manifolds
`(M, g, o)` of dimension `m = k + l`:

1. **Positive `L²` forms and positive currents**: `positiveHodgeL2Cone`,
   `mem_positiveHodgeL2Cone_iff`, `mem_positiveHodgeL2Cone_iff_exists_roughForm`,
   `isClosed_positiveHodgeL2Cone`, `positiveCurrents`, `mem_positiveCurrents_iff`, and
   `currentOfHodgeL2_mem_positiveCurrents_of_mem`.
2. **Global continuous transversal form and integrability**: `exists_continuousForm_extend_point`,
   `exists_transversal_continuousForm`, and `integrable_topFormCoeff_wedge_hodgeL2SectionRep`.
3. **Proposition 2.6**: `isClosed_positiveCurrents` and
   `proposition_compactness` (weak-* closedness and compact convex cone structure of
   `positiveCurrents`).

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11304

open Bundle DifferentialForm ExteriorCalculus Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology

/-! ### Section 1: Positive `L²` Forms and Positive Currents -/

section PositiveCurrents

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ}

/-- Pointed cone of `L²` forms whose pointwise representative takes values almost everywhere in
`Λ.fiber x`. -/
def positiveHodgeL2Cone [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hlk : l + k = m) (Λ : ConeStructure I M l) : PointedCone ℝ (TauCeti.HodgeL2 o hlk) where
  carrier := {w | ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
                        manifoldMeasure I M), hodgeL2SectionRep o hlk w x ∈ Λ.fiber x}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    filter_upwards [hodgeL2SectionRep_zero o hlk] with x hx
    rw [hx]
    exact Submodule.zero_mem _
  add_mem' := by
    intro w₁ w₂ hw₁ hw₂
    rw [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢
    filter_upwards [hodgeL2SectionRep_add o hlk w₁ w₂, hw₁, hw₂] with x hx h1 h2
    rw [hx]
    exact (Λ.fiber x).add_mem h1 h2
  smul_mem' := by
    rintro ⟨c, hc⟩ w hw
    rw [Set.mem_ofPred_eq] at hw ⊢
    filter_upwards [hodgeL2SectionRep_smul o hlk c w, hw] with x hx h1
    change hodgeL2SectionRep o hlk (c • w) x ∈ Λ.fiber x
    rw [hx]
    exact (Λ.fiber x).smul_mem hc h1

theorem mem_positiveHodgeL2Cone_iff [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hlk : l + k = m) (Λ : ConeStructure I M l) (w : TauCeti.HodgeL2 o hlk) :
    w ∈ positiveHodgeL2Cone o hlk Λ ↔
      ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
              manifoldMeasure I M), hodgeL2SectionRep o hlk w x ∈ Λ.fiber x :=
  Iff.rfl

/-- Membership in `positiveHodgeL2Cone o hlk Λ` holds if and only if `hodgeL2SectionRep o hlk w`
agrees almost everywhere with a rough section taking values in `Λ.fiber x` everywhere. -/
theorem mem_positiveHodgeL2Cone_iff_exists_roughForm [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hlk : l + k = m) (Λ : ConeStructure I M l)
    (w : TauCeti.HodgeL2 o hlk) :
    w ∈ positiveHodgeL2Cone o hlk Λ ↔
      ∃ sec : TauCeti.RoughForm I M ℝ l,
        (∀ x : M, sec x ∈ Λ.fiber x) ∧
          ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
                    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
                  manifoldMeasure I M), sec x = hodgeL2SectionRep o hlk w x :=
  exists_roughForm_mem_cone_ae_eq_iff o hlk w (fun x ↦ Λ.fiber x)

private lemma hodgeL2SectionRep_sub_ae [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hlk : l + k = m) (u w : TauCeti.HodgeL2 o hlk) :
    ∀ᵐ x ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
            manifoldMeasure I M),
      hodgeL2SectionRep o hlk (u - w) x =
        hodgeL2SectionRep o hlk u x - hodgeL2SectionRep o hlk w x := by
  have hadd := hodgeL2SectionRep_add o hlk u (-w)
  have hneg := hodgeL2SectionRep_smul o hlk (-1 : ℝ) w
  rw [neg_one_smul] at hneg
  filter_upwards [hadd, hneg] with x h1 h2
  rw [sub_eq_add_neg, h1, h2, neg_one_smul, ← sub_eq_add_neg]

/-- `positiveHodgeL2Cone` is closed in the `L²` norm topology. -/
theorem isClosed_positiveHodgeL2Cone [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hlk : l + k = m) (Λ : ConeStructure I M l) :
    IsClosed (positiveHodgeL2Cone o hlk Λ : Set (TauCeti.HodgeL2 o hlk)) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsFiniteMeasure (manifoldMeasure I M) := isFiniteMeasure_manifoldMeasure
  refine isSeqClosed_iff_isClosed.mp fun u w hu hlim ↦ ?_
  have hex (j : ℕ) : ∃ n : ℕ, ‖u n - w‖ < (2 : ℝ)⁻¹ ^ (j + 2) :=
    (Metric.tendsto_atTop.mp hlim ((2 : ℝ)⁻¹ ^ (j + 2)) (by positivity)).imp
      fun N hN ↦ by simpa [dist_eq_norm] using hN N le_rfl
  choose idx hidx using hex
  let v : ℕ → TauCeti.HodgeL2 o hlk := fun j ↦ u (idx j)
  let μ := manifoldMeasure I M
  let f : ℕ → M → ℝ := fun j x ↦
    fiberEuclidNorm (TangentSpace I x) (hodgeL2SectionRep o hlk (v j - w) x)
  have hf_meas (j : ℕ) : AEStronglyMeasurable (f j) μ :=
    aestronglyMeasurable_fiberEuclidNorm_hodgeL2SectionRep o hlk (v j - w)
  have hf_int (j : ℕ) : Integrable (f j) μ :=
    integrable_fiberEuclidNorm_hodgeL2SectionRep o hlk (v j - w)
  have hsum_norm : Summable (fun j : ℕ ↦ ‖v j - w‖) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).comp_injective
      (add_left_injective 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ (hidx j).le
  have hsum_int : Summable (fun j : ℕ ↦ ∫ x, f j x ∂μ) :=
    (hsum_norm.mul_left (Real.sqrt (μ.real Set.univ))).of_nonneg_of_le
      (fun j ↦ integral_nonneg fun _ ↦ fiberEuclidNorm_nonneg _) fun j ↦ by
        simpa only [f, l1Norm_def] using l1Norm_le_sqrt_measure_mul_norm o hlk (v j - w)
  have hlt_top : ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (f j x)) ∂μ < ⊤ := by
    have heq0 : ∫⁻ x, (∑' j : ℕ, ENNReal.ofReal (f j x)) ∂μ =
        ∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ :=
      lintegral_tsum fun j ↦
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf_meas j).aemeasurable
    have heq : (∑' j : ℕ, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ) =
        ∑' j : ℕ, ENNReal.ofReal (∫ x, f j x ∂μ) := by
      congr 1; funext j
      exact (ofReal_integral_eq_lintegral_ofReal (hf_int j)
        (Eventually.of_forall fun _ ↦ fiberEuclidNorm_nonneg _)).symm
    rw [heq0, heq, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ integral_nonneg fun _ ↦
      fiberEuclidNorm_nonneg _) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hae_lt : ∀ᵐ x ∂μ, (∑' j : ℕ, ENNReal.ofReal (f j x)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun j ↦
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf_meas j).aemeasurable) hlt_top.ne
  rw [SetLike.mem_coe, mem_positiveHodgeL2Cone_iff]
  filter_upwards [hae_lt, ae_all_iff.mpr fun j ↦ hodgeL2SectionRep_sub_ae o hlk (v j) w,
    ae_all_iff.mpr fun j ↦ (mem_positiveHodgeL2Cone_iff o hlk Λ (u (idx j))).mp (hu (idx j))]
    with x hx_lt hx_sub hx_mem
  have hsum_x : Summable (fun j : ℕ ↦ f j x) := by
    set S : ℝ := (∑' j : ℕ, ENNReal.ofReal (f j x)).toReal
    refine summable_of_sum_range_le (c := S) (fun _ ↦ fiberEuclidNorm_nonneg _) fun N ↦ ?_
    refine (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
    rw [ENNReal.ofReal_toReal hx_lt.ne, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ fiberEuclidNorm_nonneg _)]
    exact sum_le_tsum (Finset.range N)
  have htend_x : Tendsto (fun j ↦ hodgeL2SectionRep o hlk (v j) x) atTop
      (𝓝 (hodgeL2SectionRep o hlk w x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hsum_x.tendsto_atTop_zero
    rw [← hx_sub j]
    exact opNorm_le_fiberEuclidNorm _
  exact (Λ.isClosed_fiber x).mem_of_tendsto htend_x (Eventually.of_forall hx_mem)

/-- The pointed cone of *positive currents* (`C`) associated with a cone structure `Λ`:
sequential weak-* limits of `L²` currents taking values a.e. in `Λ`. -/
def positiveCurrents [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (Λ : ConeStructure I M l) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
    PointedCone ℝ (CurrentSpace I M k) :=
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  { carrier := {T : CurrentSpace I M k |
      ∃ u : ℕ → TauCeti.HodgeL2 o hlk,
        (∀ i, u i ∈ positiveHodgeL2Cone o hlk Λ) ∧
          Filter.Tendsto (fun i ↦ currentOfHodgeL2 o hkl hlk (u i)) Filter.atTop (𝓝 T)}
    zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by
      simpa only [map_zero] using tendsto_const_nhds⟩
    add_mem' := by
      rintro T₁ T₂ ⟨u₁, hu₁, ht₁⟩ ⟨u₂, hu₂, ht₂⟩
      refine ⟨fun i ↦ u₁ i + u₂ i, fun i ↦ (positiveHodgeL2Cone o hlk Λ).add_mem (hu₁ i) (hu₂ i),
        ?_⟩
      simpa only [map_add] using ht₁.add ht₂
    smul_mem' := by
      rintro ⟨c, hc⟩ T ⟨u, hu, ht⟩
      rw [Set.mem_ofPred_eq]
      refine ⟨fun i ↦ c • u i, fun i ↦ (positiveHodgeL2Cone o hlk Λ).smul_mem hc (hu i), ?_⟩
      have hsm : (⟨c, hc⟩ : {r : ℝ // 0 ≤ r}) • T = c • T := rfl
      rw [hsm]
      simpa only [map_smul] using (tendsto_const_nhds (x := c)).smul ht }

theorem mem_positiveCurrents_iff [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (Λ : ConeStructure I M l)
    (T : (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
          CurrentSpace I M k)) :
    T ∈ positiveCurrents o hkl hlk Λ ↔
      let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
      ∃ u : ℕ → TauCeti.HodgeL2 o hlk,
        (∀ i, u i ∈ positiveHodgeL2Cone o hlk Λ) ∧
          Filter.Tendsto (fun i ↦ currentOfHodgeL2 o hkl hlk (u i)) Filter.atTop (𝓝 T) :=
  Iff.rfl

/-- Any `u ∈ positiveHodgeL2Cone o hlk Λ` defines a positive current `currentOfHodgeL2`. -/
theorem currentOfHodgeL2_mem_positiveCurrents_of_mem [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (Λ : ConeStructure I M l) {u : TauCeti.HodgeL2 o hlk}
    (hu : u ∈ positiveHodgeL2Cone o hlk Λ) :
    currentOfHodgeL2 o hkl hlk u ∈ positiveCurrents o hkl hlk Λ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact ⟨fun _ ↦ u, fun _ ↦ hu, tendsto_const_nhds⟩

end PositiveCurrents

/-! ### Section 2: Fiber Extension, Transversal Form, and Proposition 2.6 -/

section WedgeZeroLemmas

private lemma wedge_zero_left_alt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q : ℕ} (v : V [⋀^Fin q]→L[ℝ] ℝ) : (0 : V [⋀^Fin p]→L[ℝ] ℝ).wedge v = 0 := by
  rw [← zero_smul ℝ (0 : V [⋀^Fin p]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_left, zero_smul]

private lemma wedge_zero_right_alt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p q : ℕ} (α : V [⋀^Fin p]→L[ℝ] ℝ) : α.wedge (0 : V [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
  rw [← zero_smul ℝ (0 : V [⋀^Fin q]→L[ℝ] ℝ), ContinuousAlternatingMap.wedge_smul_right,
    zero_smul]

private lemma exists_form_topFormCoeff_wedge_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {d p q : ℕ} [Fact (Module.finrank ℝ V = d)] (o : Orientation ℝ V (Fin d))
    (hpq : p + q = Module.finrank ℝ V) (φ₀ : StrongDual ℝ (V [⋀^Fin q]→L[ℝ] ℝ)) :
    ∃ α₀ : V [⋀^Fin p]→L[ℝ] ℝ, ∀ v : V [⋀^Fin q]→L[ℝ] ℝ,
      topFormCoeff o hpq (α₀.wedge v) = φ₀ v := by
  let ψ : ⋀[ℝ]^q V →L[ℝ] ℝ :=
    φ₀.comp (TauCeti.alternatingFormEquiv V q).toLinearMap.toContinuousLinearMap
  let ξ : ⋀[ℝ]^q V := (InnerProductSpace.toDual ℝ (⋀[ℝ]^q V)).symm ψ
  refine ⟨invFormHodgeStar o hpq (TauCeti.alternatingFormEquiv V q ξ), fun v ↦ ?_⟩
  rw [topFormCoeff_invFormHodgeStar_wedge_eq_inner]
  have hv' : v = TauCeti.alternatingFormEquiv V q ((TauCeti.alternatingFormEquiv V q).symm v) :=
    ((TauCeti.alternatingFormEquiv V q).apply_symm_apply v).symm
  conv_lhs => rw [hv']
  conv_rhs => rw [hv']
  rw [TauCeti.alternatingFormInner_alternatingFormEquiv]
  exact InnerProductSpace.toDual_symm_apply

end WedgeZeroLemmas

section ExtendPoint

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [CompactSpace M] [T2Space M] {k : ℕ}

/-- Every covector `α₀` in the alternating cotangent fiber at `x₀ : M` extends to a global
continuous `k`-form `ψ` on `M` with `ψ x₀ = α₀`. -/
theorem exists_continuousForm_extend_point (x₀ : M)
    (α₀ : TangentSpace I x₀ [⋀^Fin k]→L[ℝ] ℝ) :
    ∃ ψ : ContinuousForm I M k, ψ x₀ = α₀ := by
  let Fk := E [⋀^Fin k]→L[ℝ] ℝ
  let Vk := fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ
  let eA := trivializationAt Fk Vk x₀
  have hx₀ : x₀ ∈ eA.baseSet := FiberBundle.mem_baseSet_trivializationAt Fk Vk x₀
  obtain ⟨W, hW_open, hx₀W, hclW⟩ := normal_exists_closure_subset
    (isClosed_singleton (x := x₀)) eA.open_baseSet (by simpa using hx₀)
  obtain ⟨η, hη0, hη1, _⟩ := exists_continuous_zero_one_of_isClosed
    hW_open.isClosed_compl isClosed_singleton (disjoint_compl_left.mono_right hx₀W)
  have htsup : tsupport η ⊆ eA.baseSet := (closure_minimal (fun y hy ↦ by
    by_contra hyW; exact hy (hη0 (fun hy' ↦ hyW (subset_closure hy'))))
    isClosed_closure).trans hclW
  let A₀ : Fk := eA.continuousLinearMapAt ℝ x₀ α₀
  have hcont : TauCeti.IsSmoothForm I 0 (fun y ↦ η y • eA.symmL ℝ y A₀) := by
    rw [TauCeti.isSmoothForm_def, contMDiff_zero_iff, continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ eA.baseSet
    · exact (((eA.continuousOn_symm.comp
        (continuousOn_id.prodMk (η.continuous.smul continuous_const).continuousOn)
        fun y hy ↦ ⟨hy, trivial⟩).congr fun y hy ↦ by
          congr 1; rw [← map_smul]; exact eA.symmL_apply hy (η y • A₀)).continuousAt
            (eA.open_baseSet.mem_nhds hx))
    · refine ((TauCeti.IsSmoothForm.zero (I := I) (M := M) (F := ℝ) (k := k)
          0).contMDiff.continuous.continuousAt).congr ?_
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds fun hmem ↦ hx (htsup hmem)]
        with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  refine ⟨⟨fun y ↦ η y • eA.symmL ℝ y A₀, hcont⟩, ?_⟩
  change η x₀ • eA.symmL ℝ x₀ A₀ = α₀
  rw [hη1 (mem_singleton x₀), Pi.one_apply, one_smul]
  exact eA.symmL_continuousLinearMapAt hx₀ α₀

end ExtendPoint

section UnitizeFiberNorm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {l : ℕ}

private lemma unitize_fiberEuclidNorm {x : M} {v : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ}
    (hv0 : v ≠ 0) :
    0 < fiberEuclidNorm (TangentSpace I x) v ∧
      fiberEuclidNorm (TangentSpace I x) ((fiberEuclidNorm (TangentSpace I x) v)⁻¹ • v) = 1 := by
  have hr : 0 < fiberEuclidNorm (TangentSpace I x) v :=
    lt_of_le_of_ne (fiberEuclidNorm_nonneg _) fun h0 ↦
      hv0 (fiberEuclidNorm_eq_zero_iff.mp h0.symm)
  exact ⟨hr, by
    rw [fiberEuclidNorm_smul, abs_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']⟩

end UnitizeFiberNorm

section TransversalAndCompactness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] [T2Space M] {m k l : ℕ}

private lemma exists_local_compact_fiber_cover (o : TauCeti.Manifold.Orientation I M (Fin m))
    (x₀ : M) :
    ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧
      ∃ K : Set (Bundle.TotalSpace (E [⋀^Fin l]→L[ℝ] ℝ)
        (fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ)),
        IsCompact K ∧ ∀ x ∈ closure W, ∀ v : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ,
          fiberEuclidNorm (TangentSpace I x) v = 1 →
            TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] ℝ) x v ∈ K := by
  let e := trivializationAt E (TangentSpace I) x₀
  let Fl := E [⋀^Fin l]→L[ℝ] ℝ
  let Vl := fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ
  let eAl := trivializationAt Fl Vl x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  obtain ⟨W, hW_open, hx₀W, hclW⟩ := normal_exists_closure_subset
    (isClosed_singleton (x := x₀)) e.open_baseSet (by simpa using hx₀)
  have hcl_Al : closure W ⊆ eAl.baseSet := hclW.trans fun y hy ↦ by
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
    exact ⟨hy, by simp [Bundle.Trivial.eq_trivialization]⟩
  let symmMk : M × Fl → Bundle.TotalSpace Fl Vl := fun q ↦ TotalSpace.mk' Fl q.1 (eAl.symm q.1 q.2)
  have hsymm_cont : ContinuousOn symmMk (closure W ×ˢ (Set.univ : Set Fl)) :=
    eAl.continuousOn_symm.mono fun q hq ↦ ⟨hcl_Al hq.1, trivial⟩
  by_cases hne : (Metric.sphere (0 : Fl) 1).Nonempty
  · have hprod_comp : IsCompact (closure W ×ˢ Metric.sphere (0 : Fl) 1) :=
      isClosed_closure.isCompact.prod (isCompact_sphere 0 1)
    have hprod_ne : (closure W ×ˢ Metric.sphere (0 : Fl) 1).Nonempty :=
      Set.Nonempty.prod ⟨x₀, subset_closure (hx₀W rfl)⟩ hne
    let g : M × Fl → ℝ := fun q ↦ fiberEuclidNorm (TangentSpace I q.1) (eAl.symm q.1 q.2)
    have hg_cont : ContinuousOn g (closure W ×ˢ Metric.sphere (0 : Fl) 1) :=
      ((continuous_totalSpace_fiberEuclidNorm (l := l) o).comp_continuousOn
        (hsymm_cont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))).congr fun _ _ ↦ rfl
    obtain ⟨q₀, hq₀, hq₀_min⟩ := hprod_comp.exists_isMinOn hprod_ne hg_cont
    have hr₀_pos : 0 < g q₀ := by
      refine lt_of_le_of_ne (fiberEuclidNorm_nonneg _) fun h0 ↦ ?_
      have hsymm0 : eAl.symmL ℝ q₀.1 q₀.2 = 0 := by
        rw [eAl.symmL_apply (hcl_Al hq₀.1)]
        exact fiberEuclidNorm_eq_zero_iff.mp h0.symm
      have hback := congrArg (eAl.continuousLinearMapAt ℝ q₀.1) hsymm0
      rw [eAl.continuousLinearMapAt_symmL (hcl_Al hq₀.1), map_zero] at hback
      have hnorm : ‖q₀.2‖ = 1 := by simpa using Metric.mem_sphere.mp hq₀.2
      simp [hback] at hnorm
    refine ⟨W, hW_open, hx₀W rfl,
      symmMk '' (closure W ×ˢ Metric.closedBall (0 : Fl) (g q₀)⁻¹), ?_, ?_⟩
    · exact (isClosed_closure.isCompact.prod (isCompact_closedBall 0 _)).image_of_continuousOn
        (hsymm_cont.mono (Set.prod_mono Subset.rfl (Set.subset_univ _)))
    · intro x hx v hv
      let A : Fl := eAl.continuousLinearMapAt ℝ x v
      have hAv : eAl.symmL ℝ x A = v := eAl.symmL_continuousLinearMapAt (hcl_Al hx) v
      have hA_ne : A ≠ 0 := fun hA0 ↦ by
        have hv0 : v = 0 := by rw [← hAv, hA0, map_zero]
        simp [hv0] at hv
      have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
      have hAsph : ‖A‖⁻¹ • A ∈ Metric.sphere (0 : Fl) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hA_pos.le),
          inv_mul_cancel₀ hA_pos.ne']
      have hmin : g q₀ ≤ g (x, ‖A‖⁻¹ • A) := hq₀_min (Set.mk_mem_prod hx hAsph)
      have hg_val : g (x, ‖A‖⁻¹ • A) = ‖A‖⁻¹ := by
        dsimp only [g]
        rw [← eAl.symmL_apply (R := ℝ) (hcl_Al hx) (‖A‖⁻¹ • A), map_smul, fiberEuclidNorm_smul,
          abs_of_nonneg (inv_nonneg.mpr hA_pos.le), hAv, hv, mul_one]
      rw [hg_val, ← le_inv_comm₀ hA_pos hr₀_pos] at hmin
      have hmk : symmMk (x, A) = TotalSpace.mk' Fl x v :=
        congrArg (TotalSpace.mk' Fl x) ((eAl.symmL_apply (R := ℝ) (hcl_Al hx) A).symm.trans hAv)
      exact ⟨(x, A), Set.mk_mem_prod hx (mem_closedBall_zero_iff.mpr hmin), hmk⟩
  · refine ⟨W, hW_open, hx₀W rfl, ∅, isCompact_empty, fun x hx v hv ↦ False.elim ?_⟩
    let A : Fl := eAl.continuousLinearMapAt ℝ x v
    have hAv : eAl.symmL ℝ x A = v := eAl.symmL_continuousLinearMapAt (hcl_Al hx) v
    have hA_ne : A ≠ 0 := fun hA0 ↦ by
      have : v = 0 := by rw [← hAv, hA0, map_zero]
      simp [this] at hv
    exact hne ⟨‖A‖⁻¹ • A, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA_ne)]⟩

private lemma exists_local_pos_continuousForm (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (Λ : ConeStructure I M l) (x₀ : M) :
    ∃ (U : Set M) (ψ : ContinuousForm I M k), IsOpen U ∧ x₀ ∈ U ∧
      ∀ x ∈ U, ∀ v ∈ Λ.fiber x, v ≠ 0 →
        let _ := o.fact_finrank_tangentSpace x
        0 < topFormCoeff (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((ψ x).wedge v) := by
  let _ := o.fact_finrank_tangentSpace x₀
  obtain ⟨φ₀, hφ₀_pos, -⟩ := (isCompactConvexCone_def _).mp (Λ.isCompactConvexCone_fiber x₀)
  obtain ⟨α₀, hα₀⟩ := exists_form_topFormCoeff_wedge_eq (o.orientationAt x₀)
    (hkl.trans (o.fact_finrank_tangentSpace x₀).out.symm) φ₀
  obtain ⟨ψ, hψ_at⟩ := exists_continuousForm_extend_point x₀ α₀
  obtain ⟨W, hW_open, hx₀W, K, hK_comp, hK_mem⟩ := exists_local_compact_fiber_cover (l := l) o x₀
  let Fl := E [⋀^Fin l]→L[ℝ] ℝ
  let Vl := fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ
  let B : Set (Bundle.TotalSpace Fl Vl) :=
    K ∩ {p | p.2 ∈ Λ.fiber p.1} ∩ {p | fiberEuclidNorm (TangentSpace I p.proj) p.2 = 1} ∩
      {p | let _ := o.fact_finrank_tangentSpace p.proj
        topFormCoeff (o.orientationAt p.proj)
          (hkl.trans (o.fact_finrank_tangentSpace p.proj).out.symm) ((ψ p.proj).wedge p.2) ≤ 0}
  have hB_comp : IsCompact B :=
    ((hK_comp.inter_right Λ.isClosed_totalSpace).inter_right
      (isClosed_singleton.preimage (continuous_totalSpace_fiberEuclidNorm (l := l) o))).inter_right
      (isClosed_Iic.preimage (continuous_totalSpace_topFormCoeff_wedge o hkl ψ))
  let Z : Set M := Bundle.TotalSpace.proj '' B
  have hZ_closed : IsClosed Z := (hB_comp.image (FiberBundle.continuous_proj Fl Vl)).isClosed
  have hx₀Z : x₀ ∉ Z := by
    rintro ⟨p, ⟨⟨⟨-, hpΛ⟩, hp_norm⟩, hp_le⟩, hp_proj⟩
    cases p with
    | mk proj snd =>
      dsimp only at hp_proj hpΛ hp_norm hp_le
      subst hp_proj
      have hne : snd ≠ 0 := fun h0 ↦ by simp [h0] at hp_norm
      have hpos : 0 < topFormCoeff (o.orientationAt proj)
          (hkl.trans (o.fact_finrank_tangentSpace proj).out.symm) ((ψ proj).wedge snd) := by
        rw [hψ_at, hα₀]; exact hφ₀_pos snd hpΛ hne
      exact not_lt_of_ge hp_le hpos
  refine ⟨W ∩ Zᶜ, ψ, hW_open.inter hZ_closed.isOpen_compl, ⟨hx₀W, hx₀Z⟩, fun x hx v hvΛ hv0 ↦ ?_⟩
  let _ := o.fact_finrank_tangentSpace x
  obtain ⟨hr_pos, hu_norm⟩ := unitize_fiberEuclidNorm hv0
  let r := fiberEuclidNorm (TangentSpace I x) v
  let u : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ := r⁻¹ • v
  have hnot_B : TotalSpace.mk' Fl x u ∉ B := fun hB ↦ hx.2 ⟨_, hB, rfl⟩
  have hu_pos : 0 < topFormCoeff (o.orientationAt x)
      (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((ψ x).wedge u) := by
    by_contra! hle
    exact hnot_B ⟨⟨⟨hK_mem x (subset_closure hx.1) u hu_norm,
      (Λ.fiber x).smul_mem (inv_nonneg.mpr hr_pos.le) hvΛ⟩, hu_norm⟩, hle⟩
  rw [ContinuousAlternatingMap.wedge_smul_right, topFormCoeff_smul] at hu_pos
  exact pos_of_mul_pos_right hu_pos (inv_nonneg.mpr hr_pos.le)

/-- **Global continuous transversal form**: for every cone structure `Λ` on a compact oriented
Riemannian manifold `M`, there exists `φ : ContinuousForm I M k` and constants `0 < c_lo ≤ c_hi`
such that `c_lo * |v| ≤ topFormCoeff (φ(x) ∧ v) ≤ c_hi * |v|` for all `x : M` and `v ∈ Λ(x)`. -/
theorem exists_transversal_continuousForm (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (Λ : ConeStructure I M l) :
    ∃ (φ : ContinuousForm I M k) (c_lo c_hi : ℝ), 0 < c_lo ∧ c_lo ≤ c_hi ∧
      (∀ (x : M) (v : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ), v ∈ Λ.fiber x →
        let _ := o.fact_finrank_tangentSpace x
        c_lo * fiberEuclidNorm (TangentSpace I x) v ≤
          topFormCoeff (o.orientationAt x)
            (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((φ x).wedge v) ∧
        topFormCoeff (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((φ x).wedge v) ≤
          c_hi * fiberEuclidNorm (TangentSpace I x) v) ∧
      (∀ (x : M) (v : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ), v ∈ Λ.fiber x → v ≠ 0 →
        let _ := o.fact_finrank_tangentSpace x
        0 < topFormCoeff (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((φ x).wedge v)) := by
  choose U ψ hU_open hxU hU_pos using fun x : M ↦ exists_local_pos_continuousForm o hkl Λ x
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩
  let N := s.card; let eqv : Fin N ≃ s := s.equivFin.symm; let c : Fin N → M := fun i ↦ (eqv i).1
  have hUc_cov : (Set.univ : Set M) ⊆ ⋃ i : Fin N, U (c i) := fun x hx ↦ by
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨eqv.symm ⟨y, hys⟩, by simpa [c] using hxy⟩
  obtain ⟨χ, hχ_sub, hχ_sum, hχ_nonneg, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact (fun i ↦ hU_open (c i)) isCompact_univ hUc_cov
  let φ : ContinuousForm I M k := ∑ i : Fin N, ContinuousForm.funSMul (χ i) (ψ (c i))
  have hφ_wedge (x : M) (v : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) :
      let _ := o.fact_finrank_tangentSpace x
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
          ((φ x).wedge v) =
        ∑ i : Fin N, χ i x * topFormCoeff (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (((ψ (c i)) x).wedge v) := by
    let _ := o.fact_finrank_tangentSpace x
    let L : (TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun α ↦ topFormCoeff (o.orientationAt x)
          (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (α.wedge v)
        map_add' := fun α₁ α₂ ↦ by
          rw [ContinuousAlternatingMap.wedge_add_left, topFormCoeff_add]
        map_smul' := fun r α ↦ by
          rw [ContinuousAlternatingMap.wedge_smul_left, topFormCoeff_smul]; rfl }
    have hsum_pt : φ x = ∑ i : Fin N, χ i x • (ψ (c i)) x := by
      dsimp only [φ]; rw [ContinuousForm.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ ContinuousForm.funSMul_apply _ _ _
    change L (φ x) = ∑ i : Fin N, χ i x * L ((ψ (c i)) x)
    rw [hsum_pt, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ L.map_smul (χ i x) ((ψ (c i)) x)
  have hφ_pos : ∀ (x : M) (v : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ),
      v ∈ Λ.fiber x → v ≠ 0 →
      let _ := o.fact_finrank_tangentSpace x
      0 < topFormCoeff (o.orientationAt x)
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((φ x).wedge v) := by
    intro x v hv hv0
    let _ := o.fact_finrank_tangentSpace x
    change 0 < topFormCoeff (o.orientationAt x)
      (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((φ x).wedge v)
    rw [hφ_wedge x v]
    have hex_i₀ : ∃ i₀ : Fin N, χ i₀ x ≠ 0 := by
      by_contra! h0
      have hsum1 : ∑ i : Fin N, χ i x = 1 := by simpa using hχ_sum (mem_univ x)
      have hs0 : ∑ i : Fin N, χ i x = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    have hterm_nn (i : Fin N) : 0 ≤ χ i x * topFormCoeff (o.orientationAt x)
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (((ψ (c i)) x).wedge v) := by
      by_cases hxi : χ i x = 0
      · rw [hxi, zero_mul]
      · exact mul_nonneg (hχ_nonneg i x).1
          ((hU_pos (c i) x (hχ_sub i (subset_closure hxi)) v hv hv0).le)
    have hterm_pos : 0 < χ i₀ x * topFormCoeff (o.orientationAt x)
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (((ψ (c i₀)) x).wedge v) :=
      mul_pos (lt_of_le_of_ne (hχ_nonneg i₀ x).1 (Ne.symm hi₀))
        (hU_pos (c i₀) x (hχ_sub i₀ (subset_closure hi₀)) v hv hv0)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := fun i : Fin N ↦ χ i x * topFormCoeff (o.orientationAt x)
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (((ψ (c i)) x).wedge v))
        (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
  choose W hW_open hxW K hK_comp hK_mem using
    fun x : M ↦ exists_local_compact_fiber_cover (l := l) o x
  obtain ⟨s', hs'⟩ :=
    isCompact_univ.elim_finite_subcover W hW_open fun x _ ↦ mem_iUnion.2 ⟨x, hxW x⟩
  let Fl := E [⋀^Fin l]→L[ℝ] ℝ
  let Vl := fun x : M ↦ TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ
  let S₁ : Set (Bundle.TotalSpace Fl Vl) :=
    {p | p.2 ∈ Λ.fiber p.1 ∧ fiberEuclidNorm (TangentSpace I p.proj) p.2 = 1}
  have hS₁_comp : IsCompact S₁ := by
    have hsub : S₁ ⊆ ⋃ y ∈ s', K y := fun p hp ↦ by
      obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.1 (hs' (mem_univ p.proj))
      exact mem_biUnion hy (hK_mem y p.proj (subset_closure hpy) p.2 hp.2)
    rw [show S₁ = (⋃ y ∈ s', K y) ∩
        ({p | p.2 ∈ Λ.fiber p.1} ∩ {p | fiberEuclidNorm (TangentSpace I p.proj) p.2 = 1}) from by
      ext p; exact ⟨fun hp ↦ ⟨hsub hp, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩]
    exact (s'.finite_toSet.isCompact_biUnion fun y _ ↦ hK_comp y).inter_right
      (Λ.isClosed_totalSpace.inter
        (isClosed_singleton.preimage (continuous_totalSpace_fiberEuclidNorm (l := l) o)))
  by_cases hS₁_ne : S₁.Nonempty
  · let f_top : Bundle.TotalSpace Fl Vl → ℝ := fun p ↦
      let _ := o.fact_finrank_tangentSpace p.proj
      topFormCoeff (o.orientationAt p.proj)
        (hkl.trans (o.fact_finrank_tangentSpace p.proj).out.symm) ((φ p.proj).wedge p.2)
    obtain ⟨p_min, hp_min, hmin⟩ :=
      hS₁_comp.exists_isMinOn hS₁_ne (continuous_totalSpace_topFormCoeff_wedge o hkl φ).continuousOn
    obtain ⟨p_max, hp_max, hmax⟩ :=
      hS₁_comp.exists_isMaxOn hS₁_ne (continuous_totalSpace_topFormCoeff_wedge o hkl φ).continuousOn
    have hp_min_ne : p_min.2 ≠ 0 := fun h0 ↦ by have h1 := hp_min.2; simp [h0] at h1
    refine ⟨φ, f_top p_min, f_top p_max, hφ_pos p_min.proj p_min.2 hp_min.1 hp_min_ne, hmin hp_max,
      fun x v hv ↦ ?_, hφ_pos⟩
    let _ := o.fact_finrank_tangentSpace x
    by_cases hv0 : v = 0
    · subst hv0
      change _ ≤ topFormCoeff (o.orientationAt x) _ ((φ x).wedge 0) ∧
        topFormCoeff (o.orientationAt x) _ ((φ x).wedge 0) ≤ _
      simp
    · obtain ⟨hr_pos, hu_norm⟩ := unitize_fiberEuclidNorm hv0
      let r := fiberEuclidNorm (TangentSpace I x) v
      let u : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ := r⁻¹ • v
      have hu_mem : TotalSpace.mk' Fl x u ∈ S₁ :=
        ⟨(Λ.fiber x).smul_mem (inv_nonneg.mpr hr_pos.le) hv, hu_norm⟩
      have hlo_u : f_top p_min ≤ f_top (TotalSpace.mk' Fl x u) := hmin hu_mem
      have hhi_u : f_top (TotalSpace.mk' Fl x u) ≤ f_top p_max := hmax hu_mem
      have hval_u : f_top (TotalSpace.mk' Fl x u) =
          r⁻¹ * topFormCoeff (o.orientationAt x)
            (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((φ x).wedge v) := by
        dsimp only [f_top, u]; rw [ContinuousAlternatingMap.wedge_smul_right, topFormCoeff_smul]
      rw [hval_u] at hlo_u hhi_u
      exact ⟨(mul_comm (f_top p_min) r).trans_le ((le_inv_mul_iff₀ hr_pos).mp hlo_u),
        ((inv_mul_le_iff₀ hr_pos).mp hhi_u).trans_eq (mul_comm r (f_top p_max))⟩
  · refine ⟨φ, 1, 1, zero_lt_one, le_rfl, fun x v hv ↦ ?_, hφ_pos⟩
    have hv0 : v = 0 := by
      by_contra hne
      obtain ⟨hr_pos, hu_norm⟩ := unitize_fiberEuclidNorm hne
      exact hS₁_ne ⟨TotalSpace.mk' Fl x ((fiberEuclidNorm (TangentSpace I x) v)⁻¹ • v),
        (Λ.fiber x).smul_mem (inv_nonneg.mpr hr_pos.le) hv, hu_norm⟩
    subst hv0
    let _ := o.fact_finrank_tangentSpace x
    change _ ≤ topFormCoeff (o.orientationAt x) _ ((φ x).wedge 0) ∧
      topFormCoeff (o.orientationAt x) _ ((φ x).wedge 0) ≤ _
    simp

end TransversalAndCompactness

section CompactnessProps

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ}

/-- Pointwise wedge product `x ↦ topFormCoeff ((ρ x).wedge (hodgeL2SectionRep o hlk w x))` is
integrable against `manifoldMeasure I M`. -/
theorem integrable_topFormCoeff_wedge_hodgeL2SectionRep [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hlk) :
    let _ : MeasurableSpace M := borel M
    Integrable (fun x ↦
      let _ := o.fact_finrank_tangentSpace x
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        ((ρ x).wedge (hodgeL2SectionRep o hlk w x)))
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
       manifoldMeasure I M) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let μ := manifoldMeasure I M
  obtain ⟨α, -, hlim⟩ := tendsto_hodgeL2SectionRep_ae o hlk w
  have haesm : AEStronglyMeasurable (fun x ↦
      let _ := o.fact_finrank_tangentSpace x
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        ((ρ x).wedge (hodgeL2SectionRep o hlk w x))) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x ↦
        let _ := o.fact_finrank_tangentSpace x
        topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
          ((ρ x).wedge ((α n).1 x))) (fun n ↦ ?_) ?_
    · have hcont : Continuous (fun x ↦
          let _ := o.fact_finrank_tangentSpace x
          topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
            ((ρ x).wedge ((α n).1 x))) :=
        ((continuous_totalSpace_topFormCoeff_wedge o hkl ρ).comp
          ((ContinuousForm.ofSmoothForm (α n)).isSmoothForm_zero.contMDiff.continuous)).congr
          fun x ↦ by dsimp only [Function.comp_apply]; rw [ContinuousForm.ofSmoothForm_apply]
      exact hcont.aestronglyMeasurable
    · filter_upwards [hlim] with x hx
      let _ := o.fact_finrank_tangentSpace x
      let L : (TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ topFormCoeff (o.orientationAt x)
            (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((ρ x).wedge v)
          map_add' := fun v₁ v₂ ↦ by
            rw [ContinuousAlternatingMap.wedge_add_right, topFormCoeff_add]
          map_smul' := fun r v ↦ by
            rw [ContinuousAlternatingMap.wedge_smul_right, topFormCoeff_smul]; simp }
      exact L.continuous_of_finiteDimensional.continuousAt.tendsto.comp hx
  refine ((integrable_massNorm_hodgeL2SectionRep o hlk w).const_mul ‖ρ‖).mono' haesm
    (Eventually.of_forall fun x ↦ ?_)
  let _ := o.fact_finrank_tangentSpace x
  rw [Real.norm_eq_abs]
  exact (Orientation.abs_topFormCoeff_wedge_le_comass_mul_massNorm (o.orientationAt x)
    (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (ρ x)
    (hodgeL2SectionRep o hlk w x)).trans
      (mul_le_mul_of_nonneg_right (ContinuousForm.opNorm_apply_le_norm ρ x)
        (ContinuousAlternatingMap.massNorm_nonneg _))

variable [T2Space M]

private lemma l1Norm_and_pairing_bounds_of_transversal [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (Λ : ConeStructure I M l) {φ : ContinuousForm I M k} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hbd : ∀ (x : M) (v : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ), v ∈ Λ.fiber x →
      let _ := o.fact_finrank_tangentSpace x
      c_lo * fiberEuclidNorm (TangentSpace I x) v ≤ topFormCoeff (o.orientationAt x)
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((φ x).wedge v) ∧
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        ((φ x).wedge v) ≤ c_hi * fiberEuclidNorm (TangentSpace I x) v)
    {u : TauCeti.HodgeL2 o hlk} (hu : u ∈ positiveHodgeL2Cone o hlk Λ) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
    c_lo * l1Norm o hlk u ≤ currentOfHodgeL2 o hkl hlk u φ ∧
      currentOfHodgeL2 o hkl hlk u φ ≤ c_hi * l1Norm o hlk u ∧
      ‖WeakDual.toStrongDual (currentOfHodgeL2 o hkl hlk u)‖ ≤
        (Real.sqrt (m.choose l) / c_lo) * currentOfHodgeL2 o hkl hlk u φ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hint_n := integrable_fiberEuclidNorm_hodgeL2SectionRep o hlk u
  have hint_t := integrable_topFormCoeff_wedge_hodgeL2SectionRep o hkl hlk φ u
  have hu' := (mem_positiveHodgeL2Cone_iff o hlk Λ u).mp hu
  have hlo : c_lo * l1Norm o hlk u ≤ currentOfHodgeL2 o hkl hlk u φ := by
    rw [currentOfHodgeL2_apply, continuousFormHodgePairing_eq_integral_hodgeL2SectionRep,
      l1Norm_def, ← integral_const_mul]
    exact integral_mono_ae (hint_n.const_mul _) hint_t (hu'.mono fun x hx ↦ (hbd x _ hx).1)
  have hhi : currentOfHodgeL2 o hkl hlk u φ ≤ c_hi * l1Norm o hlk u := by
    rw [currentOfHodgeL2_apply, continuousFormHodgePairing_eq_integral_hodgeL2SectionRep,
      l1Norm_def, ← integral_const_mul]
    exact integral_mono_ae hint_t (hint_n.const_mul _) (hu'.mono fun x hx ↦ (hbd x _ hx).2)
  have hnorm_strong : ‖WeakDual.toStrongDual (currentOfHodgeL2 o hkl hlk u)‖ ≤
      (Real.sqrt (m.choose l) / c_lo) * currentOfHodgeL2 o hkl hlk u φ := by
    have hK_nn : 0 ≤ Real.sqrt (m.choose l) / c_lo := by positivity
    have hφ_nn : 0 ≤ currentOfHodgeL2 o hkl hlk u φ :=
      (mul_nonneg hc_lo.le (l1Norm_nonneg o hlk u)).trans hlo
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_nn hφ_nn) fun ρ ↦ ?_
    change |currentOfHodgeL2 o hkl hlk u ρ| ≤
      (Real.sqrt (m.choose l) / c_lo) * currentOfHodgeL2 o hkl hlk u φ * ‖ρ‖
    rw [currentOfHodgeL2_apply]
    have h1 := abs_continuousFormHodgePairing_le_l1MassNorm o hkl hlk ρ u
    have h2 := l1MassNorm_le_sqrt_choose_mul_l1Norm o hlk u
    have hl1 : l1Norm o hlk u ≤ currentOfHodgeL2 o hkl hlk u φ / c_lo :=
      (le_div_iff₀ hc_lo).mpr (by simpa only [mul_comm] using hlo)
    calc |continuousFormHodgePairing o hkl hlk ρ u|
        ≤ ‖ρ‖ * l1MassNorm o hlk u := h1
      _ ≤ ‖ρ‖ * (Real.sqrt (m.choose l) * l1Norm o hlk u) := by gcongr
      _ ≤ ‖ρ‖ * (Real.sqrt (m.choose l) * (currentOfHodgeL2 o hkl hlk u φ / c_lo)) := by gcongr
      _ = (Real.sqrt (m.choose l) / c_lo) * currentOfHodgeL2 o hkl hlk u φ * ‖ρ‖ := by ring
  exact ⟨hlo, hhi, hnorm_strong⟩

private lemma norm_toStrongDual_le_of_transversal [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (Λ : ConeStructure I M l) {φ : ContinuousForm I M k} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (hbd : ∀ (x : M) (v : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ), v ∈ Λ.fiber x →
      let _ := o.fact_finrank_tangentSpace x
      c_lo * fiberEuclidNorm (TangentSpace I x) v ≤ topFormCoeff (o.orientationAt x)
        (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((φ x).wedge v) ∧
      topFormCoeff (o.orientationAt x) (hkl.trans (o.fact_finrank_tangentSpace x).out.symm)
        ((φ x).wedge v) ≤ c_hi * fiberEuclidNorm (TangentSpace I x) v)
    {T :
      let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
      CurrentSpace I M k} (hT : T ∈ positiveCurrents o hkl hlk Λ) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
    0 ≤ T φ ∧ ‖WeakDual.toStrongDual T‖ ≤ (Real.sqrt (m.choose l) / c_lo) * T φ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rcases hT with ⟨u, hu, ht⟩
  have hK_nn : 0 ≤ Real.sqrt (m.choose l) / c_lo := by positivity
  have hφ_lim : Tendsto (fun i ↦ currentOfHodgeL2 o hkl hlk (u i) φ) atTop (𝓝 (T φ)) :=
    (WeakDual.eval_continuous φ).continuousAt.tendsto.comp ht
  have hφ_nn : 0 ≤ T φ := ge_of_tendsto hφ_lim (Eventually.of_forall fun i ↦
    (mul_nonneg hc_lo.le (l1Norm_nonneg o hlk (u i))).trans
      (l1Norm_and_pairing_bounds_of_transversal o hkl hlk Λ hc_lo hbd (hu i)).1)
  refine ⟨hφ_nn, ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_nn hφ_nn) fun ρ ↦ ?_⟩
  change |T ρ| ≤ (Real.sqrt (m.choose l) / c_lo) * T φ * ‖ρ‖
  refine le_of_tendsto_of_tendsto
    (continuous_abs.continuousAt.tendsto.comp
      ((WeakDual.eval_continuous ρ).continuousAt.tendsto.comp ht))
    ((tendsto_const_nhds.mul hφ_lim).mul tendsto_const_nhds)
    (Eventually.of_forall fun i ↦ ?_)
  have hle : |currentOfHodgeL2 o hkl hlk (u i) ρ| ≤
      ‖WeakDual.toStrongDual (currentOfHodgeL2 o hkl hlk (u i))‖ * ‖ρ‖ :=
    (WeakDual.toStrongDual (currentOfHodgeL2 o hkl hlk (u i))).le_opNorm ρ
  exact hle.trans (mul_le_mul_of_nonneg_right
    (l1Norm_and_pairing_bounds_of_transversal o hkl hlk Λ hc_lo hbd (hu i)).2.2 (norm_nonneg ρ))

/-- The pointed cone of positive currents `positiveCurrents o hkl hlk Λ` is weak-* closed in
`CurrentSpace I M k`. -/
theorem isClosed_positiveCurrents [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (Λ : ConeStructure I M l) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
    IsClosed (positiveCurrents o hkl hlk Λ : Set (CurrentSpace I M k)) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  obtain ⟨φ, c_lo, c_hi, hc_lo, _, hbd, _⟩ := exists_transversal_continuousForm o hkl Λ
  let K : ℝ := Real.sqrt (m.choose l) / c_lo
  let H_pos : Set (CurrentSpace I M k) :=
    (fun u ↦ currentOfHodgeL2 o hkl hlk u) ''
      (positiveHodgeL2Cone o hlk Λ : Set (TauCeti.HodgeL2 o hlk))
  have hsub_clos : (positiveCurrents o hkl hlk Λ : Set (CurrentSpace I M k)) ⊆ closure H_pos :=
    fun _ ⟨u, hu, ht⟩ ↦ mem_closure_of_tendsto ht (Eventually.of_forall fun i ↦ ⟨u i, hu i, rfl⟩)
  rw [← closure_subset_iff_isClosed]
  intro T₀ hT₀
  have hT₀_H : T₀ ∈ closure H_pos := (closure_mono hsub_clos |>.trans_eq closure_closure) hT₀
  let V : Set (CurrentSpace I M k) := {T | T φ < T₀ φ + 1}
  have hT₀_HV : T₀ ∈ closure (H_pos ∩ V) := by
    rw [mem_closure_iff_nhds] at hT₀_H ⊢
    intro U hU
    obtain ⟨y, hy⟩ := hT₀_H (U ∩ V) (inter_mem hU
      ((isOpen_Iio.preimage (WeakDual.eval_continuous φ)).mem_nhds (lt_add_one (T₀ φ))))
    exact ⟨y, hy.1.1, hy.2, hy.1.2⟩
  have hHV_ball : H_pos ∩ V ⊆ {T : CurrentSpace I M k |
      WeakDual.toStrongDual T ∈ Metric.closedBall (0 : StrongCurrentSpace I M k)
        (K * max (T₀ φ + 1) 0)} := by
    rintro T ⟨⟨u, hu, rfl⟩, hTV⟩
    rw [Set.mem_ofPred_eq, mem_closedBall_zero_iff]
    exact (l1Norm_and_pairing_bounds_of_transversal o hkl hlk Λ hc_lo hbd hu).2.2.trans
      (mul_le_mul_of_nonneg_left (le_trans (le_of_lt hTV) (le_max_left _ _)) (by positivity))
  obtain ⟨s, hs_mem, hs_lim⟩ :=
    (mem_closure_weakDual_closedBall_iff_seq_limit hHV_ball).mp hT₀_HV
  choose u hu_mem hu_eq using fun i ↦ (hs_mem i).1
  exact ⟨u, hu_mem, by simpa only [hu_eq] using hs_lim⟩

/-- Compactness of positive currents: for any cone structure `Λ` on a compact oriented Riemannian
manifold `M`, `positiveCurrents o hkl hlk Λ` is weak-* closed and forms a compact convex cone in
`CurrentSpace I M k`. -/
theorem proposition_compactness [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (Λ : ConeStructure I M l) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
    IsClosed (positiveCurrents o hkl hlk Λ : Set (CurrentSpace I M k)) ∧
      IsCompactConvexCone
        (positiveCurrents o hkl hlk Λ : ConvexCone ℝ (CurrentSpace I M k)) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hclosed := isClosed_positiveCurrents o hkl hlk Λ
  refine ⟨hclosed, ?_⟩
  rw [isCompactConvexCone_def]
  obtain ⟨φ, c_lo, c_hi, hc_lo, _, hbd, _⟩ := exists_transversal_continuousForm o hkl Λ
  let K : ℝ := Real.sqrt (m.choose l) / c_lo
  refine ⟨currentEvalCLM φ, fun T hT hne ↦ ?_, ?_⟩
  · obtain ⟨hφ_nn, hns⟩ := norm_toStrongDual_le_of_transversal o hkl hlk Λ hc_lo hbd hT
    have hstr_ne : WeakDual.toStrongDual T ≠ 0 :=
      fun h0 ↦ hne (WeakDual.toStrongDual.injective (h0.trans (map_zero _).symm))
    have hpos_mul : 0 < K * T φ := (norm_pos_iff.mpr hstr_ne).trans_le hns
    rw [currentEvalCLM_apply]
    rcases eq_or_lt_of_le hφ_nn with h0 | hpos
    · rw [← h0, mul_zero] at hpos_mul; exact absurd hpos_mul (lt_irrefl 0)
    · exact hpos
  · have hslice_closed : IsClosed ({T : CurrentSpace I M k | currentEvalCLM φ T = 1} ∩
        (positiveCurrents o hkl hlk Λ : Set (CurrentSpace I M k))) :=
      (isClosed_singleton.preimage (currentEvalCLM φ).continuous).inter hclosed
    have hslice_sub : ({T : CurrentSpace I M k | currentEvalCLM φ T = 1} ∩
        (positiveCurrents o hkl hlk Λ : Set (CurrentSpace I M k))) ⊆
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongCurrentSpace I M k) K := by
      rintro T ⟨hT1, hTC⟩
      rw [Set.mem_preimage, mem_closedBall_zero_iff]
      have hns := (norm_toStrongDual_le_of_transversal o hkl hlk Λ hc_lo hbd hTC).2
      have hTeq : T φ = 1 := by simpa only [Set.mem_ofPred_eq, currentEvalCLM_apply] using hT1
      rwa [hTeq, mul_one] at hns
    exact (WeakDual.isCompact_closedBall (0 : StrongCurrentSpace I M k) K).of_isClosed_subset
      hslice_closed hslice_sub

end CompactnessProps

end Papers.arxiv_2312_11304

end
