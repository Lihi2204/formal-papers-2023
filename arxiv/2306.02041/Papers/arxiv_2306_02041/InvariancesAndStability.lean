module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Douzal and Ferdinand Jacobé de
   Naurois, "Continuous Convexity Measures", arXiv:2306.02041 (v1),
   https://arxiv.org/abs/2306.02041. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02041.Measures

import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Invariance Properties, Remoteness Stability, and Domain Degeneracy of Catalogued Measures

Geometric invariance properties, remoteness stability/instability, positive-volume evaluations,
and measure-zero domain degeneracy contrasts for `prob`, `env`, `maxdist`, `ce`, `ci`, and `cihi`
from Abel Douzal and Ferdinand Jacobé de Naurois, *Continuous Convexity Measures*
(arXiv:2306.02041v1).

## Main declarations

- Invariance suites (`isIsometryInvariant*`, `isNonzeroHomothetyInvariant*`,
  `isHomothetyInvariant*`, `isSimilarityInvariant*`, `isTranslationInvariant*`) for `prob`,
  `env`, `ce`, `ci`, and `maxdist`, plus `not_isHomothetyInvariant*_maxdist` and
  `not_isSimilarityInvariant*_maxdist`.
- Remoteness stability (`isRemotelyStable*_prob`, `isRemotelyStable*_ci`) and instability
  (`not_isRemotelyStable*_env`, `not_isRemotelyStable*_maxdist`, `not_isRemotelyStable*_ce`).
- Positive-volume evaluation (`euclidean_separatedCubes_two_eval`) and measure-zero domain
  degeneracy (`volume_eq_zero_of_subset_segment`, `euclidean_segment_degeneracy`,
  `euclidean_segment_domain_contrast`, `not_isStandardisedTwo*_{prob,env,ci}`).

## Source correspondence

`main_eng.tex`: Section 2.1 (lines 167–169), Section 4.1
(lines 304–313), Section 4.3 items 2–6 (lines 396–415), and Table 1 (lines 417–431).

## Formalization Notes

- Section 4.3, item 6 (line 413) vs line 396 & Table 1 (line 424): Table 1 marks $m_{\mathrm{CI}}$
  as remotely stable (consistent with line 396), whereas prose item 6 (line 413) contains a slip
  calling $m_{\mathrm{CI}}$ *"unstable by remoteness"*. Formalization proves `isRemotelyStable_ci`
  and `isRemotelyStableNontrivial_ci`.
- Section 4.1 item 5 / Section 4.3 line 425: Table 1 restricts only $m_{\mathrm{CI}}$ on domain
  size, whereas all four volume-ratio measures (`ci`, `prob`, `env`, `ce`) depend on nonzero
  denominators $\lambda(A)$ or $\lambda(\mathrm{co}(A))$ and collapse via $0/0 = 0$ on
  measure-zero subsets such as line segments in $\mathbb{R}^n$ ($n \ge 2$).
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
open scoped TopologicalSpace.NonemptyCompacts

namespace Papers.arxiv_2306_02041

namespace ConvexityMeasure

/-! ### Part 1: Private Scaling and Equivariance Helpers -/

private lemma volumeReal_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (c : ℝ) (s : Set E) :
    volume.real (c • s) = |c ^ Module.finrank ℝ E| * volume.real s := by
  simp only [measureReal_def, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

lemma volumeReal_vadd {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [MeasurableAdd E] [Measure.IsAddLeftInvariant (volume : Measure E)] (v : E) (s : Set E) :
    volume.real ((v + ·) '' s) = volume.real s := by
  have himg : (v + ·) '' s = v +ᵥ s := rfl
  rw [himg, measureReal_def, measure_vadd, ← measureReal_def]

private lemma sSup_mul_image {κ : ℝ} (hκ : 0 < κ) {X : Set ℝ} (hne : X.Nonempty)
    (hbdd : BddAbove X) : sSup ((fun x : ℝ ↦ κ * x) '' X) = κ * sSup X := by
  have hbdd_im : BddAbove ((fun x : ℝ ↦ κ * x) '' X) :=
    let ⟨M, hM⟩ := hbdd
    ⟨κ * M, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hx) hκ.le⟩
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hκ.le
  · rw [← le_div_iff₀' hκ]
    exact csSup_le hne fun x hx ↦ (le_div_iff₀' hκ).mpr (le_csSup hbdd_im ⟨x, hx, rfl⟩)

private noncomputable def smulAffineEquiv (E : Type*) [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (hc : c ≠ 0) : E ≃ᵃ[ℝ] E :=
  ({ toFun := (c • ·), invFun := (c⁻¹ • ·),
     left_inv := inv_smul_smul₀ hc, right_inv := smul_inv_smul₀ hc,
     map_add' := smul_add c, map_smul' := smul_comm c } : E ≃ₗ[ℝ] E).toAffineEquiv

private lemma segmentPairSet_map_affineEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E ≃ᵃ[ℝ] E) (A : Set E) :
    segmentPairSet (f '' A) = Prod.map f f '' segmentPairSet A := by
  have hsub : ∀ {x y : E}, segment ℝ (f x) (f y) ⊆ f '' A ↔ segment ℝ x y ⊆ A := fun {x y} ↦ by
    have hseg : f '' segment ℝ x y = segment ℝ (f x) (f y) :=
      _root_.image_segment ℝ f.toAffineMap x y
    rw [← hseg]; exact Set.image_subset_image_iff f.injective
  ext ⟨x, y⟩
  simp only [mem_segmentPairSet, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨f.symm x, f.symm y, ?_, f.apply_symm_apply x, f.apply_symm_apply y⟩, ?_⟩
  · refine hsub.mp ?_; rwa [f.apply_symm_apply, f.apply_symm_apply]
  · rintro ⟨x', y', h', rfl, rfl⟩; exact hsub.mpr h'

private lemma prod_restrict_segmentPairSet_map_measurableEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {A : NonemptyCompacts E} (e : E ≃ᵐ E) (he_cont : Continuous e)
    {α : ℝ≥0∞} (hαtop : α ≠ ⊤) (hmap : volume.map e = α • volume)
    (hpair : segmentPairSet (e '' (A : Set E)) = Prod.map e e '' segmentPairSet (A : Set E)) :
    ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E))).real
        (segmentPairSet (A : Set E)) =
      (α.toReal ^ 2) *
        ((volume.restrict (e '' (A : Set E))).prod (volume.restrict (e '' (A : Set E)))).real
          (segmentPairSet (e '' (A : Set E))) ∧
      volume.real (A : Set E) = α.toReal * volume.real (e '' (A : Set E)) := by
  have heA_comp : IsCompact (e '' (A : Set E)) := A.isCompact.image he_cont
  have heA_meas : MeasurableSet (e '' (A : Set E)) := heA_comp.isClosed.measurableSet
  have hrest : (volume.restrict (A : Set E)).map e = α • volume.restrict (e '' (A : Set E)) := by
    ext t ht
    rw [Measure.map_apply e.measurable ht, Measure.restrict_apply (e.measurable ht),
      smul_apply, smul_eq_mul, Measure.restrict_apply ht]
    have hinter : e ⁻¹' t ∩ (A : Set E) = e ⁻¹' (t ∩ e '' (A : Set E)) := by ext x; simp
    rw [hinter, ← Measure.map_apply e.measurable (ht.inter heA_meas), hmap, smul_apply, smul_eq_mul]
  have hvol_eq : volume (A : Set E) = α * volume (e '' (A : Set E)) := by
    simpa [Measure.map_apply e.measurable MeasurableSet.univ, Measure.restrict_apply_univ] using
      congrArg (fun μ : Measure E ↦ μ Set.univ) hrest
  have hfin_A : IsFiniteMeasure (volume.restrict (A : Set E)) :=
    ⟨by simpa [Measure.restrict_apply_univ] using A.isCompact.measure_lt_top (μ := volume)⟩
  have hfin_eA : IsFiniteMeasure (volume.restrict (e '' (A : Set E))) :=
    ⟨by simpa [Measure.restrict_apply_univ] using heA_comp.measure_lt_top (μ := volume)⟩
  have hfin_aeA : IsFiniteMeasure (α • volume.restrict (e '' (A : Set E))) :=
    ⟨by simpa [smul_apply, smul_eq_mul, Measure.restrict_apply_univ] using
      ENNReal.mul_lt_top hαtop.lt_top (heA_comp.measure_lt_top (μ := volume))⟩
  have hprod_map :
      ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E))).map (Prod.map e e) =
        (α * α) • ((volume.restrict (e '' (A : Set E))).prod
          (volume.restrict (e '' (A : Set E)))) := by
    rw [← Measure.map_prod_map _ _ e.measurable e.measurable, hrest, Measure.prod_smul_left,
      Measure.prod_smul_right, smul_smul]
  let Φ : E × E ≃ᵐ E × E := MeasurableEquiv.prodCongr e e
  have hprod_eq :
      ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E)))
          (segmentPairSet (A : Set E)) =
        (α * α) * ((volume.restrict (e '' (A : Set E))).prod
          (volume.restrict (e '' (A : Set E)))) (segmentPairSet (e '' (A : Set E))) := by
    calc ((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E)))
            (segmentPairSet (A : Set E))
        = (((volume.restrict (A : Set E)).prod (volume.restrict (A : Set E))).map Φ)
            (Φ '' segmentPairSet (A : Set E)) := by
          rw [Φ.map_apply, Set.preimage_image_eq _ Φ.injective]
      _ = (α * α) * ((volume.restrict (e '' (A : Set E))).prod
            (volume.restrict (e '' (A : Set E)))) (segmentPairSet (e '' (A : Set E))) := by
          rw [show (Φ : E × E → E × E) = Prod.map e e from rfl, hprod_map, ← hpair, smul_apply,
            smul_eq_mul]
  exact ⟨by simp only [measureReal_def, hprod_eq, ENNReal.toReal_mul, sq],
    by simp only [measureReal_def, hvol_eq, ENNReal.toReal_mul]⟩

private lemma prob_map_measurableEquiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (A : NonemptyCompacts E) (e : E ≃ᵐ E)
    (he_cont : Continuous e) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ⊤)
    (hmap : volume.map e = α • volume)
    (hpair : segmentPairSet (e '' (A : Set E)) = Prod.map e e '' segmentPairSet (A : Set E)) :
    prob (A.map e he_cont) = prob A := by
  obtain ⟨hnum, hden⟩ := prod_restrict_segmentPairSet_map_measurableEquiv e he_cont hαtop hmap hpair
  have ha_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  rw [prob_def, prob_def, NonemptyCompacts.coe_map, hnum, hden, mul_pow]
  exact (mul_div_mul_left _ _ (pow_ne_zero 2 ha_pos.ne')).symm

private lemma sSup_convex_volumeReal_map_affineEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] (f : E ≃ᵃ[ℝ] E) {κ : ℝ} (hκ : 0 < κ)
    (hvol : ∀ s : Set E, volume.real (f '' s) = κ * volume.real s) (T : Set E)
    (hne : ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ T}).Nonempty)
    (hbdd : BddAbove ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ T})) :
    sSup ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ f '' T}) =
      κ * sSup ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ T}) := by
  have himg : (fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ f '' T} =
      (fun x : ℝ ↦ κ * x) ''
        ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ T}) := by
    ext r; constructor
    · rintro ⟨S, ⟨hS_conv, hS_sub⟩, rfl⟩
      refine ⟨volume.real (f.symm '' S), ⟨f.symm '' S,
        ⟨hS_conv.affine_image f.symm.toAffineMap, fun _ ⟨y, hy, h⟩ ↦ ?_⟩, rfl⟩, ?_⟩
      · obtain ⟨z, hzT, hzy⟩ := hS_sub hy; simpa [← h, ← hzy] using hzT
      · have hS_eq : f '' (f.symm '' S) = S := by
          ext y; simp only [Set.mem_image, AffineEquiv.apply_symm_apply, exists_exists_and_eq_and,
            exists_eq_right]
        dsimp only; rw [← hvol (f.symm '' S), hS_eq]
    · rintro ⟨_, ⟨S, ⟨hS_conv, hS_sub⟩, rfl⟩, rfl⟩
      exact ⟨f '' S, ⟨hS_conv.affine_image f.toAffineMap, Set.image_mono hS_sub⟩, hvol S⟩
  rw [himg]; exact sSup_mul_image hκ hne hbdd

private lemma ce_map_affineEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (f : E ≃ᵃ[ℝ] E) (hf_cont : Continuous f) {κ : ℝ} (hκ : 0 < κ)
    (hvol : ∀ s : Set E, volume.real (f '' s) = κ * volume.real s) (A : NonemptyCompacts E) :
    ce (A.map f hf_cont) = ce A := by
  have hco : convexHull ℝ (f '' (A : Set E)) = f '' convexHull ℝ (A : Set E) :=
    (f.toAffineMap.image_convexHull (A : Set E)).symm
  have hsdiff : convexHull ℝ (f '' (A : Set E)) \ (f '' (A : Set E)) =
      f '' (convexHull ℝ (A : Set E) \ (A : Set E)) := by rw [hco, Set.image_sdiff f.injective]
  have hnum := sSup_convex_volumeReal_map_affineEquiv f hκ hvol
    (convexHull ℝ (A : Set E) \ (A : Set E)) (ce_num_nonempty A) (ce_num_bddAbove A)
  rw [ce_def, ce_def, NonemptyCompacts.coe_map, hsdiff, hnum, hco, hvol]
  exact mul_div_mul_left _ _ hκ.ne'

private lemma ci_map_affineEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    (f : E ≃ᵃ[ℝ] E) (hf_cont : Continuous f) {κ : ℝ} (hκ : 0 < κ)
    (hvol : ∀ s : Set E, volume.real (f '' s) = κ * volume.real s) (A : NonemptyCompacts E) :
    ci (A.map f hf_cont) = ci A := by
  have hnum := sSup_convex_volumeReal_map_affineEquiv f hκ hvol (A : Set E)
    (ci_num_nonempty A) (ci_num_bddAbove A)
  rw [ci_def, ci_def, NonemptyCompacts.coe_map, hnum, hvol]
  exact mul_div_mul_left _ _ hκ.ne'

private lemma env_map_affineEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (f : E ≃ᵃ[ℝ] E) (hf_cont : Continuous f) {κ : ℝ} (hκ : 0 < κ)
    (hvol : ∀ s : Set E, volume.real (f '' s) = κ * volume.real s) (A : NonemptyCompacts E) :
    env (A.map f hf_cont) = env A := by
  have hco : convexHull ℝ (f '' (A : Set E)) = f '' convexHull ℝ (A : Set E) :=
    (f.toAffineMap.image_convexHull (A : Set E)).symm
  rw [env_def, env_def, NonemptyCompacts.coe_map, hco, hvol, hvol]
  exact mul_div_mul_left _ _ hκ.ne'

private lemma isNonzeroHomothetyInvariant_of_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {m : NonemptyCompacts E → ℝ}
    (hm : ∀ (f : E ≃ᵃ[ℝ] E) (hf_cont : Continuous f) {κ : ℝ} (_ : 0 < κ),
      (∀ s : Set E, volume.real (f '' s) = κ * volume.real s) →
      ∀ A : NonemptyCompacts E, m (A.map f hf_cont) = m A) :
    IsNonzeroHomothetyInvariant m := fun A c hc ↦ by
  let f := smulAffineEquiv E c hc
  have hcont : Continuous f := continuous_const_smul c
  have hsmul : A.map f hcont = c • A := by
    apply NonemptyCompacts.ext; ext x; simp [f, smulAffineEquiv, Set.mem_smul_set]
  rw [← hsmul]
  exact hm f hcont (abs_pos.mpr (pow_ne_zero _ hc))
    (fun s ↦ by simpa [f, smulAffineEquiv, Set.image_smul] using volumeReal_smul c s) A

private lemma isTranslationInvariant_of_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [MeasurableAdd E] [Measure.IsAddLeftInvariant (volume : Measure E)]
    {m : NonemptyCompacts E → ℝ}
    (hm : ∀ (f : E ≃ᵃ[ℝ] E) (hf_cont : Continuous f) {κ : ℝ} (_ : 0 < κ),
      (∀ s : Set E, volume.real (f '' s) = κ * volume.real s) →
      ∀ A : NonemptyCompacts E, m (A.map f hf_cont) = m A) :
    IsTranslationInvariant m := fun A v ↦ by
  let f := AffineEquiv.constVAdd ℝ E v
  have hvadd : A.map f (continuous_const_add v) = CompactsOps.vadd v A := NonemptyCompacts.ext rfl
  rw [← hvadd]
  exact hm f (continuous_const_add v) one_pos
    (fun s ↦ by simpa [f, one_mul] using volumeReal_vadd v s) A

private lemma isIsometryInvariant_of_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] {m : NonemptyCompacts E → ℝ}
    (hm : ∀ (f : E ≃ᵃ[ℝ] E) (hf_cont : Continuous f) {κ : ℝ} (_ : 0 < κ),
      (∀ s : Set E, volume.real (f '' s) = κ * volume.real s) →
      ∀ A : NonemptyCompacts E, m (A.map f hf_cont) = m A) :
    IsIsometryInvariant m := fun A f ↦ by
  let aff := isometryToAffineEquiv f.isometry
  have hcoe : (aff : E → E) = f := coe_isometryToAffineEquiv f.isometry
  have hA : A.map aff.toAffineEquiv f.continuous = A.map f f.continuous := by
    apply NonemptyCompacts.ext; ext x; simp [aff]
  rw [← hA]
  exact hm aff.toAffineEquiv f.continuous one_pos
    (fun s ↦ by simpa [aff, hcoe, one_mul] using isometry_volumeReal_image f.isometry s) A

/-! ### Part 2: Invariance Suites for `prob`, `env`, `ce`, `ci`, and `maxdist` -/

section MeasureFunctionalInvariances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- `prob` is invariant under nonzero homotheties `c • A` (`c ≠ 0`). -/
theorem isNonzeroHomothetyInvariant_prob : IsNonzeroHomothetyInvariant (prob (E := E)) := by
  intro A c hc
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 c hc)).toMeasurableEquiv
  have he_coe : (e : E → E) = (c • ·) := funext fun x ↦ by simp [e]
  have hmap : A.map e (Homeomorph.smul (Units.mk0 c hc)).continuous = c • A := by
    apply NonemptyCompacts.ext; ext x; simp [he_coe, Set.mem_smul_set]
  rw [← hmap]
  refine prob_map_measurableEquiv_eq A e (Homeomorph.smul (Units.mk0 c hc)).continuous
    ?_ ENNReal.ofReal_ne_top (Measure.map_addHaar_smul volume hc)
    (by simpa [he_coe, Set.image_smul] using segmentPairSet_smul hc (A : Set E))
  simp [hc]

/-- `prob` is invariant under nonzero homotheties on `NontrivialCompacts E`. -/
theorem isNonzeroHomothetyInvariantNontrivial_prob :
    IsNonzeroHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ prob A.1) :=
  fun A c hc ↦ isNonzeroHomothetyInvariant_prob A.1 c hc

/-- `prob` is invariant under positive homotheties on `NonemptyCompacts E`. -/
theorem isHomothetyInvariant_prob : IsHomothetyInvariant (prob (E := E)) :=
  isNonzeroHomothetyInvariant_prob.isHomothetyInvariant

/-- `prob` is invariant under positive homotheties on `NontrivialCompacts E`. -/
theorem isHomothetyInvariantNontrivial_prob :
    IsHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ prob A.1) :=
  isHomothetyInvariant_prob.nontrivial

/-- `prob` is invariant under translations on `NonemptyCompacts E`. -/
theorem isTranslationInvariant_prob : IsTranslationInvariant (prob (E := E)) := fun A v ↦ by
  let e : E ≃ᵐ E := (Homeomorph.addLeft v).toMeasurableEquiv
  have hvadd : A.map e (Homeomorph.addLeft v).continuous = CompactsOps.vadd v A := by
    apply NonemptyCompacts.ext; simp [e]
  rw [← hvadd]
  exact prob_map_measurableEquiv_eq A e (Homeomorph.addLeft v).continuous one_ne_zero
    ENNReal.one_ne_top (by simpa [e] using (measurePreserving_add_left volume v).map_eq)
    (segmentPairSet_map_affineEquiv (AffineEquiv.constVAdd ℝ E v) (A : Set E))

/-- `prob` is invariant under translations on `NontrivialCompacts E`. -/
theorem isTranslationInvariantNontrivial_prob :
    IsTranslationInvariantNontrivial (fun A : NontrivialCompacts E ↦ prob A.1) :=
  fun A v ↦ isTranslationInvariant_prob A.1 v

/-- `env` is invariant under nonzero homotheties `c • A` (`c ≠ 0`). -/
theorem isNonzeroHomothetyInvariant_env : IsNonzeroHomothetyInvariant (env (E := E)) :=
  isNonzeroHomothetyInvariant_of_affine fun f hf _ hκ hvol A ↦ env_map_affineEquiv f hf hκ hvol A

/-- `env` is invariant under nonzero homotheties on `NontrivialCompacts E`. -/
theorem isNonzeroHomothetyInvariantNontrivial_env :
    IsNonzeroHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ env A.1) :=
  fun A c hc ↦ isNonzeroHomothetyInvariant_env A.1 c hc

/-- `env` is invariant under positive homotheties on `NonemptyCompacts E`. -/
theorem isHomothetyInvariant_env : IsHomothetyInvariant (env (E := E)) :=
  isNonzeroHomothetyInvariant_env.isHomothetyInvariant

/-- `env` is invariant under positive homotheties on `NontrivialCompacts E`. -/
theorem isHomothetyInvariantNontrivial_env :
    IsHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ env A.1) :=
  isHomothetyInvariant_env.nontrivial

/-- `ce` is invariant under nonzero homotheties `c • A` (`c ≠ 0`). -/
theorem isNonzeroHomothetyInvariant_ce : IsNonzeroHomothetyInvariant (ce (E := E)) :=
  isNonzeroHomothetyInvariant_of_affine fun f hf _ hκ hvol A ↦ ce_map_affineEquiv f hf hκ hvol A

/-- `ce` is invariant under nonzero homotheties on `NontrivialCompacts E`. -/
theorem isNonzeroHomothetyInvariantNontrivial_ce :
    IsNonzeroHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ ce A.1) :=
  fun A c hc ↦ isNonzeroHomothetyInvariant_ce A.1 c hc

/-- `ce` is invariant under positive homotheties on `NonemptyCompacts E`. -/
theorem isHomothetyInvariant_ce : IsHomothetyInvariant (ce (E := E)) :=
  isNonzeroHomothetyInvariant_ce.isHomothetyInvariant

/-- `ce` is invariant under positive homotheties on `NontrivialCompacts E`. -/
theorem isHomothetyInvariantNontrivial_ce :
    IsHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ ce A.1) :=
  isHomothetyInvariant_ce.nontrivial

/-- `ce` is invariant under translations on `NonemptyCompacts E`. -/
theorem isTranslationInvariant_ce : IsTranslationInvariant (ce (E := E)) :=
  isTranslationInvariant_of_affine fun f hf _ hκ hvol A ↦ ce_map_affineEquiv f hf hκ hvol A

/-- `ce` is invariant under translations on `NontrivialCompacts E`. -/
theorem isTranslationInvariantNontrivial_ce :
    IsTranslationInvariantNontrivial (fun A : NontrivialCompacts E ↦ ce A.1) :=
  fun A v ↦ isTranslationInvariant_ce A.1 v

/-- `ci` is invariant under nonzero homotheties `c • A` (`c ≠ 0`). -/
theorem isNonzeroHomothetyInvariant_ci : IsNonzeroHomothetyInvariant (ci (E := E)) :=
  isNonzeroHomothetyInvariant_of_affine fun f hf _ hκ hvol A ↦ ci_map_affineEquiv f hf hκ hvol A

/-- `ci` is invariant under nonzero homotheties on `NontrivialCompacts E`. -/
theorem isNonzeroHomothetyInvariantNontrivial_ci :
    IsNonzeroHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ ci A.1) :=
  fun A c hc ↦ isNonzeroHomothetyInvariant_ci A.1 c hc

/-- `ci` is invariant under positive homotheties on `NonemptyCompacts E`. -/
theorem isHomothetyInvariant_ci : IsHomothetyInvariant (ci (E := E)) :=
  isNonzeroHomothetyInvariant_ci.isHomothetyInvariant

/-- `ci` is invariant under positive homotheties on `NontrivialCompacts E`. -/
theorem isHomothetyInvariantNontrivial_ci :
    IsHomothetyInvariantNontrivial (fun A : NontrivialCompacts E ↦ ci A.1) :=
  isHomothetyInvariant_ci.nontrivial

end MeasureFunctionalInvariances

section MeasureFunctionalTranslationInvariances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [MeasurableAdd E] [Measure.IsAddLeftInvariant (volume (α := E))]

/-- `env` is invariant under translations on `NonemptyCompacts E`. -/
theorem isTranslationInvariant_env : IsTranslationInvariant (env (E := E)) :=
  isTranslationInvariant_of_affine fun f hf _ hκ hvol A ↦ env_map_affineEquiv f hf hκ hvol A

/-- `env` is invariant under translations on `NontrivialCompacts E`. -/
theorem isTranslationInvariantNontrivial_env :
    IsTranslationInvariantNontrivial (fun A : NontrivialCompacts E ↦ env A.1) :=
  fun A v ↦ isTranslationInvariant_env A.1 v

/-- `ci` is invariant under translations on `NonemptyCompacts E`. -/
theorem isTranslationInvariant_ci [IsFiniteMeasureOnCompacts (volume (α := E))] :
    IsTranslationInvariant (ci (E := E)) :=
  isTranslationInvariant_of_affine fun f hf _ hκ hvol A ↦ ci_map_affineEquiv f hf hκ hvol A

/-- `ci` is invariant under translations on `NontrivialCompacts E`. -/
theorem isTranslationInvariantNontrivial_ci [IsFiniteMeasureOnCompacts (volume (α := E))] :
    IsTranslationInvariantNontrivial (fun A : NontrivialCompacts E ↦ ci A.1) :=
  fun A v ↦ isTranslationInvariant_ci A.1 v

end MeasureFunctionalTranslationInvariances

section MeasureFunctionalInnerInvariances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- `prob` is invariant under all self-isometries on `NonemptyCompacts E`. -/
theorem isIsometryInvariant_prob : IsIsometryInvariant (prob (E := E)) := fun A f ↦ by
  let aff := isometryToAffineEquiv f.isometry
  let e : E ≃ᵐ E := aff.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : E → E) = f := coe_isometryToAffineEquiv f.isometry
  have hA : A.map e f.continuous = A.map f f.continuous := by
    apply NonemptyCompacts.ext; ext x; simp [he_coe]
  rw [← hA]
  exact prob_map_measurableEquiv_eq A e f.continuous one_ne_zero ENNReal.one_ne_top
    (by simpa [he_coe] using (isometry_measurePreserving f.isometry).map_eq)
    (segmentPairSet_map_affineIsometryEquiv aff (A : Set E))

/-- `prob` is invariant under all self-isometries on `NontrivialCompacts E`. -/
theorem isIsometryInvariantNontrivial_prob :
    IsIsometryInvariantNontrivial (fun A : NontrivialCompacts E ↦ prob A.1) :=
  isIsometryInvariant_prob.nontrivial

/-- `prob` is invariant under similarities on `NonemptyCompacts E`. -/
theorem isSimilarityInvariant_prob : IsSimilarityInvariant (prob (E := E)) :=
  ⟨isIsometryInvariant_prob, isHomothetyInvariant_prob⟩

/-- `prob` is invariant under similarities on `NontrivialCompacts E`. -/
theorem isSimilarityInvariantNontrivial_prob :
    IsSimilarityInvariantNontrivial (fun A : NontrivialCompacts E ↦ prob A.1) :=
  isSimilarityInvariant_prob.nontrivial

/-- `env` is invariant under all self-isometries on `NonemptyCompacts E`. -/
theorem isIsometryInvariant_env : IsIsometryInvariant (env (E := E)) :=
  isIsometryInvariant_of_affine fun f hf _ hκ hvol A ↦ env_map_affineEquiv f hf hκ hvol A

/-- `env` is invariant under all self-isometries on `NontrivialCompacts E`. -/
theorem isIsometryInvariantNontrivial_env :
    IsIsometryInvariantNontrivial (fun A : NontrivialCompacts E ↦ env A.1) :=
  isIsometryInvariant_env.nontrivial

/-- `env` is invariant under similarities on `NonemptyCompacts E`. -/
theorem isSimilarityInvariant_env : IsSimilarityInvariant (env (E := E)) :=
  ⟨isIsometryInvariant_env, isHomothetyInvariant_env⟩

/-- `env` is invariant under similarities on `NontrivialCompacts E`. -/
theorem isSimilarityInvariantNontrivial_env :
    IsSimilarityInvariantNontrivial (fun A : NontrivialCompacts E ↦ env A.1) :=
  isSimilarityInvariant_env.nontrivial

/-- `ce` is invariant under all self-isometries on `NonemptyCompacts E`. -/
theorem isIsometryInvariant_ce : IsIsometryInvariant (ce (E := E)) :=
  isIsometryInvariant_of_affine fun f hf _ hκ hvol A ↦ ce_map_affineEquiv f hf hκ hvol A

/-- `ce` is invariant under all self-isometries on `NontrivialCompacts E`. -/
theorem isIsometryInvariantNontrivial_ce :
    IsIsometryInvariantNontrivial (fun A : NontrivialCompacts E ↦ ce A.1) :=
  isIsometryInvariant_ce.nontrivial

/-- `ce` is invariant under similarities on `NonemptyCompacts E`. -/
theorem isSimilarityInvariant_ce : IsSimilarityInvariant (ce (E := E)) :=
  ⟨isIsometryInvariant_ce, isHomothetyInvariant_ce⟩

/-- `ce` is invariant under similarities on `NontrivialCompacts E`. -/
theorem isSimilarityInvariantNontrivial_ce :
    IsSimilarityInvariantNontrivial (fun A : NontrivialCompacts E ↦ ce A.1) :=
  isSimilarityInvariant_ce.nontrivial

/-- `ci` is invariant under all self-isometries on `NonemptyCompacts E`. -/
theorem isIsometryInvariant_ci : IsIsometryInvariant (ci (E := E)) :=
  isIsometryInvariant_of_affine fun f hf _ hκ hvol A ↦ ci_map_affineEquiv f hf hκ hvol A

/-- `ci` is invariant under all self-isometries on `NontrivialCompacts E`. -/
theorem isIsometryInvariantNontrivial_ci :
    IsIsometryInvariantNontrivial (fun A : NontrivialCompacts E ↦ ci A.1) :=
  isIsometryInvariant_ci.nontrivial

/-- `ci` is invariant under similarities on `NonemptyCompacts E`. -/
theorem isSimilarityInvariant_ci : IsSimilarityInvariant (ci (E := E)) :=
  ⟨isIsometryInvariant_ci, isHomothetyInvariant_ci⟩

/-- `ci` is invariant under similarities on `NontrivialCompacts E`. -/
theorem isSimilarityInvariantNontrivial_ci :
    IsSimilarityInvariantNontrivial (fun A : NontrivialCompacts E ↦ ci A.1) :=
  isSimilarityInvariant_ci.nontrivial

end MeasureFunctionalInnerInvariances

section MaxdistInvariances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `maxdist` is invariant under all isometric bijections `f : E ≃ᵢ E` on `NonemptyCompacts E`. -/
theorem isIsometryInvariant_maxdist : IsIsometryInvariant (maxdist (E := E)) := fun A f ↦ by
  rw [maxdist_def, maxdist_def, CompactsOps.convexHullCompacts_map_isometryEquiv f A,
    (NonemptyCompacts.isometry_map f.isometry).dist_eq]

/-- `maxdist` is invariant under all isometric bijections `f : E ≃ᵢ E` on `NontrivialCompacts E`.
-/
theorem isIsometryInvariantNontrivial_maxdist :
    IsIsometryInvariantNontrivial (fun A : NontrivialCompacts E ↦ maxdist A.1) :=
  isIsometryInvariant_maxdist.nontrivial

/-- `maxdist` is invariant under translations on `NonemptyCompacts E`. -/
theorem isTranslationInvariant_maxdist : IsTranslationInvariant (maxdist (E := E)) :=
  isIsometryInvariant_maxdist.isTranslationInvariant

/-- `maxdist` is invariant under translations on `NontrivialCompacts E`. -/
theorem isTranslationInvariantNontrivial_maxdist :
    IsTranslationInvariantNontrivial (fun A : NontrivialCompacts E ↦ maxdist A.1) :=
  isIsometryInvariantNontrivial_maxdist.isTranslationInvariant

end MaxdistInvariances

/-! ### Part 3: Failure of Homothety and Similarity Invariance for `maxdist` -/

section MaxdistNonHomothety

/-- Zero index `⟨0, hn⟩ : Fin n` for `1 ≤ n`. -/
def idx0 {n : ℕ} (hn : 1 ≤ n) : Fin n := ⟨0, hn⟩

/-- First standard basis vector in `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
noncomputable def unitVec {n : ℕ} (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (idx0 hn) (1 : ℝ)

/-- Definitional unfolding of `unitVec`. -/
theorem unitVec_def {n : ℕ} (hn : 1 ≤ n) :
    unitVec hn = EuclideanSpace.single (idx0 hn) (1 : ℝ) := rfl

lemma unitVec_ne_zero {n : ℕ} (hn : 1 ≤ n) : unitVec hn ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x (idx0 hn)) h; simp [unitVec] at h0

lemma unitVec_norm {n : ℕ} (hn : 1 ≤ n) : ‖unitVec hn‖ = 1 := by
  have hsq : ‖unitVec hn‖ ^ 2 = 1 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [unitVec]
  nlinarith [norm_nonneg (unitVec hn)]

lemma abs_coord_sub_le_dist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  have hsq : |x i - y i| ^ 2 ≤ dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, sq_abs]
    have hs := Finset.single_le_sum (f := fun j ↦ dist (x j) (y j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    rwa [Real.dist_eq, sq_abs] at hs
  exact le_of_sq_le_sq hsq dist_nonneg

/-- Two-point compact set `{0, e₀}` in `EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
noncomputable def twoPointBasisPair {n : ℕ} (hn : 1 ≤ n) :
    NonemptyCompacts (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨({0, unitVec hn} : Set (EuclideanSpace ℝ (Fin n))),
      (isCompact_singleton (x := unitVec hn)).insert 0⟩, ⟨0, Set.mem_insert 0 _⟩⟩

lemma twoPointBasisPair_nontrivial {n : ℕ} (hn : 1 ≤ n) :
    (twoPointBasisPair hn : Set (EuclideanSpace ℝ (Fin n))).Nontrivial :=
  ⟨0, Set.mem_insert 0 _, unitVec hn, Set.mem_insert_of_mem 0 rfl, (unitVec_ne_zero hn).symm⟩

lemma dist_twoPointBasisPair_convexHull {n : ℕ} (hn : 1 ≤ n) :
    dist (twoPointBasisPair hn) (CompactsOps.convexHullCompacts (twoPointBasisPair hn)) = 1 / 2 :=
        by
  have he₀ : ‖unitVec hn‖ = 1 := unitVec_norm hn
  have hco : (CompactsOps.convexHullCompacts (twoPointBasisPair hn) : Set (EuclideanSpace ℝ (Fin
      n))) =
      segment ℝ 0 (unitVec hn) := by
    rw [CompactsOps.coe_convexHullCompacts]; exact convexHull_pair 0 (unitVec hn)
  refine le_antisymm ?_ ?_
  · refine (NonemptyCompacts.dist_le_iff_exists (by norm_num)).mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · exact ⟨a, CompactsOps.subset_convexHullCompacts (twoPointBasisPair hn) ha, by simp⟩
    · rw [← SetLike.mem_coe, hco, segment_eq_image] at hb
      rcases hb with ⟨t, ht, rfl⟩; simp only [smul_zero, zero_add]
      by_cases ht_half : t ≤ 1 / 2
      · refine ⟨0, Set.mem_insert 0 _, ?_⟩
        rwa [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, he₀, mul_one]
      · refine ⟨unitVec hn, Set.mem_insert_of_mem 0 rfl, ?_⟩
        rw [dist_eq_norm, show unitVec hn - t • unitVec hn = (1 - t) • unitVec hn by
            rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2), he₀, mul_one]
        linarith
  · let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • unitVec hn
    have hmid_co : mid ∈ CompactsOps.convexHullCompacts (twoPointBasisPair hn) := by
      rw [← SetLike.mem_coe, hco, segment_eq_image]
      exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [mid]⟩
    have hinf_le : Metric.infDist mid (twoPointBasisPair hn : Set (EuclideanSpace ℝ (Fin n))) ≤
        dist (twoPointBasisPair hn) (CompactsOps.convexHullCompacts (twoPointBasisPair hn)) := by
      rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq]
      exact Metric.infDist_le_hausdorffDist_of_mem hmid_co
        (NonemptyCompacts.hausdorffEDist_ne_top _ _)
    refine le_trans ((Metric.le_infDist (twoPointBasisPair hn).nonempty).mpr fun a ha ↦ ?_) hinf_le
    rcases ha with rfl | rfl
    · rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), he₀, mul_one]
    · have hsub : mid - unitVec hn = (-1 / 2 : ℝ) • unitVec hn := by dsimp only [mid]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, he₀, mul_one]; norm_num

/-- For `1 ≤ n`, `maxdist` is not homothety-invariant on `EuclideanSpace ℝ (Fin n)`:
`maxdist {0, e₀} = 2 / 3` whereas `maxdist (2 • {0, e₀}) = 1 / 2`. -/
theorem not_isHomothetyInvariant_maxdist {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsHomothetyInvariant (maxdist (E := EuclideanSpace ℝ (Fin n))) := fun hhom ↦ by
  let A := twoPointBasisPair hn
  have h1 : maxdist A = 2 / 3 := by
    rw [maxdist_def, dist_twoPointBasisPair_convexHull hn]; norm_num
  have h2 : maxdist ((2 : ℝ) • A) = 1 / 2 := by
    rw [maxdist_def, CompactsOps.convexHullCompacts_smul, NonemptyCompacts.dist_smul,
      dist_twoPointBasisPair_convexHull hn]; norm_num
  linarith [hhom A 2 zero_lt_two]

/-- For `1 ≤ n`, `maxdist` is not homothety-invariant on
`NontrivialCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_isHomothetyInvariantNontrivial_maxdist {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsHomothetyInvariantNontrivial
      (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ maxdist A.1) := fun hhom ↦ by
  let A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨twoPointBasisPair hn, twoPointBasisPair_nontrivial hn⟩
  have h1 : maxdist A.1 = 2 / 3 := by
    rw [maxdist_def, dist_twoPointBasisPair_convexHull hn]; norm_num
  have h2 : maxdist (A.smul 2 (by norm_num : (2 : ℝ) ≠ 0)).1 = 1 / 2 := by
    rw [NontrivialCompacts.val_smul, maxdist_def, CompactsOps.convexHullCompacts_smul,
      NonemptyCompacts.dist_smul, dist_twoPointBasisPair_convexHull hn]; norm_num
  linarith [hhom A 2 zero_lt_two]

/-- For `1 ≤ n`, `maxdist` is not similarity-invariant on `EuclideanSpace ℝ (Fin n)`. -/
theorem not_isSimilarityInvariant_maxdist {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSimilarityInvariant (maxdist (E := EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ not_isHomothetyInvariant_maxdist hn h.2

/-- For `1 ≤ n`, `maxdist` is not similarity-invariant on
`NontrivialCompacts (EuclideanSpace ℝ (Fin n))`. -/
theorem not_isSimilarityInvariantNontrivial_maxdist {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSimilarityInvariantNontrivial
      (fun A : NontrivialCompacts (EuclideanSpace ℝ (Fin n)) ↦ maxdist A.1) :=
  fun h ↦ not_isHomothetyInvariantNontrivial_maxdist hn h.2

end MaxdistNonHomothety

/-! ### Part 4: Remoteness Stability of `prob` and `ci` -/

lemma isConnected_subset_of_subset_iUnion_disjoint_closed {X : Type*}
    [TopologicalSpace X] {k : ℕ} {T : Fin (k + 1) → Set X}
    (hclosed : ∀ i, IsClosed (T i)) (hdisj : Pairwise fun i j ↦ Disjoint (T i) (T j))
    {S : Set X} (hS_conn : IsConnected S) (hS_sub : S ⊆ ⋃ i, T i) : ∃ i, S ⊆ T i := by
  obtain ⟨x, hxS⟩ := hS_conn.nonempty
  obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hS_sub hxS)
  let U : Set X := T i₀
  let V : Set X := ⋃ j : {j : Fin (k + 1) // j ≠ i₀}, T j.1
  have hUV_disj : Disjoint U V := Set.disjoint_iUnion_right.mpr fun j ↦ hdisj j.2.symm
  have hS_UV : S ⊆ U ∪ V := fun y hy ↦ by
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (hS_sub hy)
    by_cases hij : j = i₀
    · exact Or.inl (by subst hij; exact hyj)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hij⟩, hyj⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS_conn.isPreconnected U V (hclosed i₀)
      (isClosed_iUnion_of_finite fun j ↦ hclosed j.1) hS_UV
      (by rw [hUV_disj.inter_eq, Set.inter_empty]) with hSU | hSV
  · exact ⟨i₀, hSU⟩
  · exfalso; exact (Set.disjoint_left.mp hUV_disj) hxi₀ (hSV hxS)

private lemma volumeReal_unionFin_vadd_eq_sum {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddLeftInvariant (volume (α := E))]
    [IsFiniteMeasureOnCompacts (volume (α := E))] {k : ℕ}
    (C : Fin (k + 1) → NonemptyCompacts E) (v : Fin (k + 1) → E)
    (hdisj : Pairwise fun i j ↦ Disjoint (CompactsOps.vadd (v i) (C i) : Set E) (CompactsOps.vadd
        (v j) (C j) : Set E)) :
    volume.real (CompactsOps.unionFin fun i ↦ CompactsOps.vadd (v i) (C i) : Set E) =
      ∑ i, volume.real (C i : Set E) := by
  let T : Fin (k + 1) → Set E := fun i ↦ (CompactsOps.vadd (v i) (C i) : Set E)
  have hU_eq : (CompactsOps.unionFin fun i ↦ CompactsOps.vadd (v i) (C i) : Set E) = ⋃ i, T i :=
    CompactsOps.coe_unionFin _
  have hvol_sum : volume (⋃ i, T i) = ∑ i, volume (T i) := by
    rw [measure_iUnion hdisj fun i ↦ (CompactsOps.vadd (v i) (C
        i)).isCompact.isClosed.measurableSet,
      tsum_fintype]
  rw [hU_eq, measureReal_def, hvol_sum,
    ENNReal.toReal_sum (fun i _ ↦ (CompactsOps.vadd (v i) (C i)).isCompact.measure_lt_top.ne)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def]
  simpa [T, CompactsOps.coe_vadd] using volumeReal_vadd (v i) (C i : Set E)

section RemotenessStabilityProb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma prob_unionFin_vadd_eq_of_pairwise_disjoint {k : ℕ}
    (C : Fin (k + 1) → NonemptyCompacts E) (v : Fin (k + 1) → E)
    (hdisj : Pairwise fun i j ↦ Disjoint (CompactsOps.vadd (v i) (C i) : Set E) (CompactsOps.vadd
        (v j) (C j) : Set E)) :
    prob (CompactsOps.unionFin fun i ↦ CompactsOps.vadd (v i) (C i)) =
      (∑ i, ((volume.restrict (C i : Set E)).prod (volume.restrict (C i : Set E))).real
        (segmentPairSet (C i : Set E))) / (∑ i, volume.real (C i : Set E)) ^ 2 := by
  let T : Fin (k + 1) → Set E := fun i ↦ (CompactsOps.vadd (v i) (C i) : Set E)
  let U : Set E := (CompactsOps.unionFin fun i ↦ CompactsOps.vadd (v i) (C i) : Set E)
  have hU_eq : U = ⋃ i, T i := CompactsOps.coe_unionFin _
  have hT_comp : ∀ i, IsCompact (T i) := fun i ↦ (CompactsOps.vadd (v i) (C i)).isCompact
  have hT_cl : ∀ i, IsClosed (T i) := fun i ↦ (hT_comp i).isClosed
  have hpair_eq : segmentPairSet U = ⋃ i, segmentPairSet (T i) := by
    ext ⟨x, y⟩; constructor
    · intro hxy; rw [mem_segmentPairSet, hU_eq] at hxy
      obtain ⟨i, hi⟩ := isConnected_subset_of_subset_iUnion_disjoint_closed hT_cl hdisj
        ⟨⟨x, left_mem_segment ℝ x y⟩, (convex_segment x y).isPreconnected⟩ hxy
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro hxy; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxy
      rw [mem_segmentPairSet, hU_eq]; exact hi.trans (Set.subset_iUnion T i)
  have hpair_disj : Pairwise fun i j ↦ Disjoint (segmentPairSet (T i)) (segmentPairSet (T j)) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun p hpi hpj ↦
      (Set.disjoint_left.mp (hdisj hij)) (hpi (left_mem_segment ℝ p.1 p.2))
        (hpj (left_mem_segment ℝ p.1 p.2))
  have hfin_U : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (CompactsOps.unionFin fun i ↦ CompactsOps.vadd (v i) (C i)).isCompact.measure_lt_top⟩
  have hnum_split : ((volume.restrict U).prod (volume.restrict U)) (segmentPairSet U) =
      ∑ i, ((volume.restrict U).prod (volume.restrict U)) (segmentPairSet (T i)) := by
    rw [hpair_eq, measure_iUnion hpair_disj fun i ↦ measurableSet_segmentPairSet (hT_cl i),
      tsum_fintype]
  have hnum_term : ∀ i, ((volume.restrict U).prod (volume.restrict U)) (segmentPairSet (T i)) =
      ((volume.restrict (T i)).prod (volume.restrict (T i))) (segmentPairSet (T i)) := fun i ↦ by
    have hfin_Ti : IsFiniteMeasure (volume.restrict (T i)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hT_comp i).measure_lt_top⟩
    have hsub : segmentPairSet (T i) ⊆ T i ×ˢ T i :=
      fun p hp ↦ ⟨hp (left_mem_segment ℝ p.1 p.2), hp (right_mem_segment ℝ p.1 p.2)⟩
    have hmp := measurableSet_segmentPairSet (hT_cl i)
    rw [Measure.prod_restrict, Measure.prod_restrict, Measure.restrict_apply hmp,
      Measure.restrict_apply hmp, Set.inter_eq_self_of_subset_left (hsub.trans
        (Set.prod_mono (hU_eq ▸ Set.subset_iUnion T i) (hU_eq ▸ Set.subset_iUnion T i))),
      Set.inter_eq_self_of_subset_left hsub]
  have hnum_shift : ∀ i,
      ((volume.restrict (T i)).prod (volume.restrict (T i))).real (segmentPairSet (T i)) =
        ((volume.restrict (C i : Set E)).prod (volume.restrict (C i : Set E))).real
          (segmentPairSet (C i : Set E)) := fun i ↦ by
    let e : E ≃ᵐ E := (Homeomorph.addLeft (v i)).toMeasurableEquiv
    have hTi_img : e '' (C i : Set E) = T i := by ext x; simp [e, T]
    simpa [hTi_img] using (prod_restrict_segmentPairSet_map_measurableEquiv e
      (continuous_const_add (v i)) ENNReal.one_ne_top
      (by simpa [e] using (measurePreserving_add_left volume (v i)).map_eq)
      (segmentPairSet_map_affineEquiv (AffineEquiv.constVAdd ℝ E (v i)) (C i : Set E))).1.symm
  have hnum_real : ((volume.restrict U).prod (volume.restrict U)).real (segmentPairSet U) =
      ∑ i, ((volume.restrict (C i : Set E)).prod (volume.restrict (C i : Set E))).real
        (segmentPairSet (C i : Set E)) := by
    simp only [measureReal_def, hnum_split,
      ENNReal.toReal_sum (fun i _ ↦ (measure_lt_top _ _).ne)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hnum_term i, ← measureReal_def, hnum_shift i, measureReal_def]
  rw [prob_def]
  change ((volume.restrict U).prod (volume.restrict U)).real (segmentPairSet U) /
      (volume.real U) ^ 2 = _
  rw [hnum_real, volumeReal_unionFin_vadd_eq_sum C v hdisj]

/-- `prob` is remotely stable on `NonemptyCompacts E`. -/
theorem isRemotelyStable_prob : IsRemotelyStable (prob (E := E)) :=
  isRemotelyStable_of_pairwise_disjoint fun C _ ↦
    ⟨(∑ i, ((volume.restrict (C i : Set E)).prod (volume.restrict (C i : Set E))).real
        (segmentPairSet (C i : Set E))) / (∑ i, volume.real (C i : Set E)) ^ 2,
      fun v hdisj ↦ prob_unionFin_vadd_eq_of_pairwise_disjoint C v hdisj⟩

/-- `prob` is remotely stable on `NontrivialCompacts E`. -/
theorem isRemotelyStableNontrivial_prob :
    IsRemotelyStableNontrivial (fun A : NontrivialCompacts E ↦ prob A.1) :=
  isRemotelyStableNontrivial_of_pairwise_disjoint
    (m := fun A : NontrivialCompacts E ↦ prob A.1) fun C _ ↦
    ⟨(∑ i, ((volume.restrict (C i : Set E)).prod (volume.restrict (C i : Set E))).real
        (segmentPairSet (C i : Set E))) / (∑ i, volume.real (C i : Set E)) ^ 2,
      fun v _ hdisj ↦ prob_unionFin_vadd_eq_of_pairwise_disjoint C v hdisj⟩

end RemotenessStabilityProb

section RemotenessStabilityCi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddLeftInvariant (volume (α := E))]
  [IsFiniteMeasureOnCompacts (volume (α := E))]

private lemma ci_unionFin_vadd_eq_of_pairwise_disjoint {k : ℕ}
    (C : Fin (k + 1) → NonemptyCompacts E) (v : Fin (k + 1) → E)
    (hdisj : Pairwise fun i j ↦ Disjoint (CompactsOps.vadd (v i) (C i) : Set E) (CompactsOps.vadd
        (v j) (C j) : Set E)) :
    ci (CompactsOps.unionFin fun i ↦ CompactsOps.vadd (v i) (C i)) =
      sSup (⋃ i, (fun S : Set E ↦ volume.real S) ''
        {S : Set E | Convex ℝ S ∧ S ⊆ (C i : Set E)}) /
        (∑ i, volume.real (C i : Set E)) := by
  let T : Fin (k + 1) → Set E := fun i ↦ (CompactsOps.vadd (v i) (C i) : Set E)
  let U : Set E := (CompactsOps.unionFin fun i ↦ CompactsOps.vadd (v i) (C i) : Set E)
  have hU_eq : U = ⋃ i, T i := CompactsOps.coe_unionFin _
  have hT_cl : ∀ i, IsClosed (T i) := fun i ↦ (CompactsOps.vadd (v i) (C i)).isCompact.isClosed
  have himg_eq :
      (fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ U} =
        ⋃ i, (fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ (C i : Set E)} := by
    ext r; constructor
    · rintro ⟨S, ⟨hS_conv, hS_sub⟩, rfl⟩
      rcases S.eq_empty_or_nonempty with rfl | hS_ne
      · exact Set.mem_iUnion.mpr ⟨0, ∅, ⟨convex_empty, Set.empty_subset _⟩, rfl⟩
      · obtain ⟨i, hi⟩ := isConnected_subset_of_subset_iUnion_disjoint_closed hT_cl hdisj
          (hS_conv.isConnected hS_ne) (hU_eq ▸ hS_sub)
        let S' : Set E := (AffineEquiv.constVAdd ℝ E (v i)).symm '' S
        have hS'_sub : S' ⊆ (C i : Set E) := fun _ ⟨y, hyS, h⟩ ↦ by
          obtain ⟨z, hzC, hzy⟩ := CompactsOps.mem_vadd.mp (hi hyS)
          simpa [← h, ← hzy] using hzC
        have hS_img : (v i + ·) '' S' = S := by ext y; simp [S']
        refine Set.mem_iUnion.mpr ⟨i, S',
          ⟨hS_conv.affine_image (AffineEquiv.constVAdd ℝ E (v i)).symm.toAffineMap, hS'_sub⟩, ?_⟩
        dsimp only; rw [← volumeReal_vadd (v i) S', hS_img]
    · intro hr; obtain ⟨i, S', ⟨hS'_conv, hS'_sub⟩, rfl⟩ := Set.mem_iUnion.mp hr
      refine ⟨(v i + ·) '' S',
        ⟨hS'_conv.affine_image (AffineEquiv.constVAdd ℝ E (v i)).toAffineMap, ?_⟩,
        volumeReal_vadd (v i) S'⟩
      rw [hU_eq]; exact (Set.image_mono hS'_sub).trans (Set.subset_iUnion T i)
  rw [ci_def]
  change sSup ((fun S : Set E ↦ volume.real S) '' {S : Set E | Convex ℝ S ∧ S ⊆ U}) /
      volume.real U = _
  rw [himg_eq, volumeReal_unionFin_vadd_eq_sum C v hdisj]

/-- `ci` is remotely stable on `NonemptyCompacts E`.
(Note: Table 1 in Section 4.3, line 424 of arXiv:2306.02041v1 marks $m_{\mathrm{CI}}$ as
remotely stable, consistent with Section 4.3 line 396, whereas prose item 6 on line 413 contains
a slip calling it unstable by remoteness.) -/
theorem isRemotelyStable_ci : IsRemotelyStable (ci (E := E)) :=
  isRemotelyStable_of_pairwise_disjoint fun C _ ↦
    ⟨sSup (⋃ i, (fun S : Set E ↦ volume.real S) ''
        {S : Set E | Convex ℝ S ∧ S ⊆ (C i : Set E)}) / (∑ i, volume.real (C i : Set E)),
      fun v hdisj ↦ ci_unionFin_vadd_eq_of_pairwise_disjoint C v hdisj⟩

/-- `ci` is remotely stable on `NontrivialCompacts E`.
(Note: consistent with Section 4.3 line 396 and Table 1 line 424 of arXiv:2306.02041v1; prose
item 6 on line 413 contains a slip calling $m_{\mathrm{CI}}$ unstable by remoteness.) -/
theorem isRemotelyStableNontrivial_ci :
    IsRemotelyStableNontrivial (fun A : NontrivialCompacts E ↦ ci A.1) :=
  isRemotelyStableNontrivial_of_pairwise_disjoint
    (m := fun A : NontrivialCompacts E ↦ ci A.1) fun C _ ↦
    ⟨sSup (⋃ i, (fun S : Set E ↦ volume.real S) ''
        {S : Set E | Convex ℝ S ∧ S ⊆ (C i : Set E)}) / (∑ i, volume.real (C i : Set E)),
      fun v _ hdisj ↦ ci_unionFin_vadd_eq_of_pairwise_disjoint C v hdisj⟩

end RemotenessStabilityCi

/-! ### Part 5: Separated Unit Cubes, Remoteness Instability, and Concrete Evaluations -/


end ConvexityMeasure

end Papers.arxiv_2306_02041
