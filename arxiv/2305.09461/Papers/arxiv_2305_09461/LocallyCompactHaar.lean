module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zunwei Fu, Zhongci Hang, "Sharp
   constants for a class of linear integral operators on higher-dimensional product spaces",
   arXiv:2305.09461, https://arxiv.org/abs/2305.09461. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.MeasureTheory.Measure.PiWithDensity

import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Locally compact topological groups, Haar measure, and the positive orthant

This module formalizes the topological-group and Haar-measure preliminaries from Section 2 of
Li–Fu–Hang (*Sharp constants for a class of linear integral operators on higher-dimensional
product spaces*, `arXiv:2305.09461`).

## Main declarations

* `locallyCompactSpace_iff_exists_compact_mem_nhds_one`: a topological group is locally compact
  if and only if its identity element has a compact neighborhood.
* `isTopologicalGroup_pi_iff`, `locallyCompactSpace_pi_iff`, and
  `locallyCompactSpace_and_isTopologicalGroup_pi_iff`: finite product characterization of
  locally compact (Hausdorff) topological groups.
* `exists_haarMeasure`, `exists_regular_haarMeasure`, `haarMeasure_unique_of_regular`,
  `haarMeasure_unique_secondCountable`, and `haarMeasure_exists_unique`: existence and uniqueness
  up to positive scaling of regular left Haar measure.
* `PosReal` and `expMulEquiv`: the positive reals `{x : ℝ // 0 < x}` as a locally compact
  multiplicative topological group isomorphic to `Multiplicative ℝ`.
* `multHaarPos` and `multHaarPi`: the Haar measures `dt / t` on `PosReal` and
  `dx₁ ⋯ dxₙ / (x₁ ⋯ xₙ)` on `Fin n → PosReal`, together with `σ`-finiteness, left-invariance,
  inversion invariance, and integral/density comparison lemmas.

## Source correspondence

* Section 2, Definitions 2–3 and Lemma `lem:main_3`:
  `locallyCompactSpace_iff_exists_compact_mem_nhds_one`.
* Section 2, Lemma `lem:main_4`: `locallyCompactSpace_and_isTopologicalGroup_pi_iff`,
  `locallyCompact_hausdorff_topologicalGroup_pi_iff`.
* Section 2, Lemma `lem:main_5`: `exists_haarMeasure`, `haarMeasure_unique_of_regular`,
  `haarMeasure_exists_unique`.
* Section 2, Lemma `lem:main_6`: `PosReal`, `multHaarPos`, `multHaarPi`, and their invariance,
  `σ`-finiteness, and density API.
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2305_09461

section TopologicalGroupPreliminaries

/-- A topological group is locally compact if and only if its identity element has a compact
neighborhood. (Holds without Hausdorff separation, hence in particular for Hausdorff topological
groups.) -/
@[to_additive
/-- A topological additive group is locally compact if and only if zero has a compact
neighborhood. -/]
theorem locallyCompactSpace_iff_exists_compact_mem_nhds_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    LocallyCompactSpace G ↔ ∃ K : Set G, IsCompact K ∧ K ∈ 𝓝 (1 : G) :=
  ⟨fun _ => exists_compact_mem_nhds (1 : G),
    fun ⟨_, hK, hmem⟩ => hK.locallyCompactSpace_of_mem_nhds_of_group hmem⟩

/-- A product of groups equipped with the product topology is a topological group if and only if
each factor is a topological group. -/
@[to_additive
/-- A product of additive groups equipped with the product topology is a topological additive
group if and only if each factor is a topological additive group. -/]
theorem isTopologicalGroup_pi_iff {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Group (X i)] :
    IsTopologicalGroup (∀ i, X i) ↔ ∀ i, IsTopologicalGroup (X i) := by
  refine ⟨fun h i => ?_, fun h => by have := h; infer_instance⟩
  classical
  let f : X i →* ∀ j, X j :=
    { toFun := Pi.mulSingle i
      map_one' := Pi.mulSingle_one i
      map_mul' := fun x y => Pi.mulSingle_mul i x y }
  have hf_cont : Continuous f := by
    refine continuous_pi fun j => ?_
    by_cases hji : j = i
    · subst hji
      convert continuous_id using 1
      ext x
      simp [f]
    · simpa [f, Pi.mulSingle_eq_of_ne hji] using continuous_const
  have hf_ind : Topology.IsInducing f := by
    refine Topology.IsInducing.of_comp hf_cont (continuous_apply i) ?_
    have hcomp : Function.eval i ∘ f = id := by
      ext x
      simp [f]
    simpa [hcomp] using Topology.IsInducing.id
  exact hf_ind.isTopologicalGroup f

/-- A product of nonempty topological spaces is Hausdorff if and only if each factor is
Hausdorff. -/
theorem t2Space_pi_iff {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)] :
    T2Space (∀ i, X i) ↔ ∀ i, T2Space (X i) := by
  refine ⟨fun h i => ?_, fun h => by have := h; infer_instance⟩
  classical
  let x₀ : ∀ j, X j := fun j => Classical.arbitrary (X j)
  let f : X i → ∀ j, X j := Function.update x₀ i
  have hf_cont : Continuous f := by
    refine continuous_pi fun j => ?_
    by_cases hji : j = i
    · subst hji
      convert continuous_id using 1
      ext x
      simp [f]
    · simpa [f, hji] using continuous_const
  have hf_ind : Topology.IsInducing f := by
    refine Topology.IsInducing.of_comp hf_cont (continuous_apply i) ?_
    have hcomp : Function.eval i ∘ f = id := by
      ext x
      simp [f]
    simpa [hcomp] using Topology.IsInducing.id
  have hf_emb : Topology.IsEmbedding f := ⟨hf_ind, Function.update_injective x₀ i⟩
  exact hf_emb.t2Space

/-- A finite product of nonempty topological spaces is locally compact if and only if each factor
is locally compact. -/
theorem locallyCompactSpace_pi_iff {ι : Type*} [Finite ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, Nonempty (X i)] :
    LocallyCompactSpace (∀ i, X i) ↔ ∀ i, LocallyCompactSpace (X i) := by
  refine ⟨fun _ i => ?_, fun h => by have := h; infer_instance⟩
  exact IsOpenQuotientMap.locallyCompactSpace
    ⟨Function.surjective_eval i, continuous_apply i, isOpenMap_eval i⟩

/-- A finite product of topological groups is a locally compact topological group if and only if
each factor is a locally compact topological group. -/
theorem locallyCompactSpace_and_isTopologicalGroup_pi_iff {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, Group (X i)] :
    (LocallyCompactSpace (∀ i, X i) ∧ IsTopologicalGroup (∀ i, X i)) ↔
      ∀ i, LocallyCompactSpace (X i) ∧ IsTopologicalGroup (X i) := by
  simp only [locallyCompactSpace_pi_iff, isTopologicalGroup_pi_iff, forall_and]

/-- Hausdorff variant of `locallyCompactSpace_and_isTopologicalGroup_pi_iff`: a finite product is
a locally compact Hausdorff topological group if and only if each factor is. -/
theorem locallyCompact_hausdorff_topologicalGroup_pi_iff {ι : Type*} [Finite ι]
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, Group (X i)] :
    (LocallyCompactSpace (∀ i, X i) ∧ IsTopologicalGroup (∀ i, X i) ∧ T2Space (∀ i, X i)) ↔
      ∀ i, LocallyCompactSpace (X i) ∧ IsTopologicalGroup (X i) ∧ T2Space (X i) := by
  simp only [locallyCompactSpace_pi_iff, isTopologicalGroup_pi_iff, t2Space_pi_iff, forall_and]

/-- Every locally compact topological group admits a Borel left Haar measure (which is positive on
nonempty open sets and left-invariant). -/
theorem exists_haarMeasure {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ μ.IsMulLeftInvariant ∧ μ.IsOpenPosMeasure := by
  let K₀ : PositiveCompacts G := Classical.arbitrary _
  refine ⟨Measure.haarMeasure K₀, Measure.isHaarMeasure_haarMeasure K₀,
    Measure.isMulLeftInvariant_haarMeasure K₀,
    (Measure.isHaarMeasure_haarMeasure K₀).toIsOpenPosMeasure⟩

/-- Every locally compact topological group admits a regular Borel left Haar measure. -/
theorem exists_regular_haarMeasure {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ μ.Regular ∧
      μ.IsMulLeftInvariant ∧ μ.IsOpenPosMeasure := by
  let K₀ : PositiveCompacts G := Classical.arbitrary _
  refine ⟨Measure.haarMeasure K₀, Measure.isHaarMeasure_haarMeasure K₀,
    Measure.regular_haarMeasure, Measure.isMulLeftInvariant_haarMeasure K₀,
    (Measure.isHaarMeasure_haarMeasure K₀).toIsOpenPosMeasure⟩

/-- Any two regular left Haar measures on a locally compact topological group agree up to a
positive scalar factor. -/
theorem haarMeasure_unique_of_regular {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ' μ : Measure G) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] [μ.Regular] [μ'.Regular] :
    ∃ c : ℝ≥0, 0 < c ∧ μ' = c • μ :=
  ⟨Measure.haarScalarFactor μ' μ, Measure.haarScalarFactor_pos_of_isHaarMeasure μ' μ,
    Measure.isMulLeftInvariant_eq_smul_of_regular μ' μ⟩

/-- Any two left Haar measures on a second-countable locally compact topological group agree up to
a positive scalar factor. -/
theorem haarMeasure_unique_secondCountable {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ' μ : Measure G) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μ' = c • μ :=
  ⟨Measure.haarScalarFactor μ' μ, Measure.haarScalarFactor_pos_of_isHaarMeasure μ' μ,
    Measure.isMulLeftInvariant_eq_smul μ' μ⟩

/-- Existence and uniqueness (up to a positive multiplicative constant) of regular left Haar
measure on a locally compact topological group. -/
theorem haarMeasure_exists_unique {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, μ.IsHaarMeasure ∧ μ.Regular ∧
      ∀ μ' : Measure G, μ'.IsHaarMeasure → μ'.Regular → ∃ c : ℝ≥0, 0 < c ∧ μ' = c • μ := by
  obtain ⟨μ, hμ, hreg, _, _⟩ := exists_regular_haarMeasure (G := G)
  exact ⟨μ, hμ, hreg, fun μ' hμ' hreg' => haarMeasure_unique_of_regular μ' μ⟩

end TopologicalGroupPreliminaries

section PositiveRealsHaar

/-- The multiplicative group `(0, ∞)` of positive real numbers. -/
abbrev PosReal : Type := {x : ℝ // 0 < x}

/-- Continuous multiplicative isomorphism `Multiplicative ℝ ≃ₜ* PosReal` given by `exp` and
`log`. -/
noncomputable def expMulEquiv : Multiplicative ℝ ≃ₜ* PosReal where
  toFun x := ⟨Real.exp (Multiplicative.toAdd x), Real.exp_pos _⟩
  invFun y := Multiplicative.ofAdd (Real.log y.1)
  left_inv x := by simp
  right_inv y := Subtype.ext (Real.exp_log y.2)
  map_mul' x y := Subtype.ext (Real.exp_add _ _)
  continuous_toFun := Real.continuous_exp.subtype_mk _
  continuous_invFun :=
    (Real.continuousOn_log.comp_continuous continuous_subtype_val fun y => y.2.ne')

@[simp]
theorem expMulEquiv_apply (x : Multiplicative ℝ) :
    expMulEquiv x = ⟨Real.exp (Multiplicative.toAdd x), Real.exp_pos _⟩ :=
  rfl

@[simp]
theorem coe_expMulEquiv_apply (x : Multiplicative ℝ) :
    (expMulEquiv x : ℝ) = Real.exp (Multiplicative.toAdd x) :=
  rfl

@[simp]
theorem expMulEquiv_symm_apply (y : PosReal) :
    expMulEquiv.symm y = Multiplicative.ofAdd (Real.log y.1) :=
  rfl

/-- `PosReal` is a topological group. -/
scoped instance instIsTopologicalGroupPosReal : IsTopologicalGroup PosReal where
  continuous_mul :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv :=
    (continuous_subtype_val.inv₀ fun x => x.2.ne').subtype_mk _

/-- `PosReal` is locally compact as an open subspace of `ℝ`. -/
scoped instance instLocallyCompactSpacePosReal : LocallyCompactSpace PosReal :=
  isOpen_Ioi.locallyCompactSpace

/-- `PosReal` is `σ`-compact, being homeomorphic to `ℝ` via `Real.expOrderIso`. -/
scoped instance instSigmaCompactSpacePosReal : SigmaCompactSpace PosReal :=
  Real.expOrderIso.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace

/-- The canonical Haar measure `dt / t` on `PosReal = (0, ∞)`. -/
noncomputable def multHaarPos : Measure PosReal :=
  TauCeti.multHaar.comap Subtype.val

/-- Unfolding lemma for `multHaarPos`. -/
theorem multHaarPos_def : multHaarPos = TauCeti.multHaar.comap Subtype.val :=
  rfl

private theorem measurableEmbedding_posReal :
    MeasurableEmbedding (Subtype.val : PosReal → ℝ) :=
  MeasurableEmbedding.subtype_coe measurableSet_Ioi

private theorem map_comap_posReal (μ : Measure ℝ) :
    (μ.comap (Subtype.val : PosReal → ℝ)).map Subtype.val = μ.restrict (Ioi 0) :=
  map_comap_subtype_coe measurableSet_Ioi μ

private theorem lintegral_comap_posReal (μ : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : PosReal, f x ∂(μ.comap (Subtype.val : PosReal → ℝ)) =
      ∫⁻ t in Ioi (0 : ℝ), f t ∂μ :=
  lintegral_subtype_comap measurableSet_Ioi f

private theorem integral_comap_posReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (f : ℝ → E) :
    ∫ x : PosReal, f x ∂(μ.comap (Subtype.val : PosReal → ℝ)) =
      ∫ t in Ioi (0 : ℝ), f t ∂μ :=
  integral_subtype_comap measurableSet_Ioi f

/-- Pushing `multHaarPos` forward to `ℝ` recovers `TauCeti.multHaar`. -/
theorem map_subtypeVal_multHaarPos : multHaarPos.map Subtype.val = TauCeti.multHaar := by
  rw [multHaarPos_def, map_comap_posReal,
    Measure.restrict_eq_self_of_ae_mem TauCeti.ae_pos_multHaar]

/-- The inclusion `Subtype.val : PosReal → ℝ` is measure-preserving from `multHaarPos` to
`TauCeti.multHaar`. -/
theorem measurePreserving_subtypeVal_multHaarPos :
    MeasurePreserving (Subtype.val : PosReal → ℝ) multHaarPos TauCeti.multHaar :=
  ⟨measurable_subtype_coe, map_subtypeVal_multHaarPos⟩

/-- `multHaarPos` is the pushforward of Lebesgue measure on `ℝ` under `t ↦ exp t`. -/
theorem map_exp_volume_eq_multHaarPos :
    (volume : Measure ℝ).map (fun t => (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) =
      multHaarPos := by
  ext s hs
  have hme := measurableEmbedding_posReal
  have himg : (fun t => (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) ⁻¹' s =
      Real.exp ⁻¹' (Subtype.val '' s) := by
    ext t
    refine ⟨fun hx => ⟨⟨Real.exp t, Real.exp_pos t⟩, hx, rfl⟩, fun ⟨y, hy, hyEq⟩ => ?_⟩
    have hsub : (⟨Real.exp t, Real.exp_pos t⟩ : PosReal) = y := Subtype.ext hyEq.symm
    change (⟨Real.exp t, Real.exp_pos t⟩ : PosReal) ∈ s
    exact hsub ▸ hy
  rw [map_apply (Real.continuous_exp.subtype_mk _).measurable hs, himg,
    multHaarPos_def, hme.comap_apply, ← TauCeti.map_volume_exp,
    map_apply Real.measurable_exp (hme.measurableSet_image.mpr hs)]

/-- `multHaarPos` is `σ`-finite. -/
instance instSigmaFiniteMultHaarPos : SigmaFinite multHaarPos := by
  rw [← map_exp_volume_eq_multHaarPos]
  exact Real.expOrderIso.toHomeomorph.toMeasurableEquiv.sigmaFinite_map

/-- `multHaarPos` is left-invariant under positive multiplication. -/
instance instIsMulLeftInvariantMultHaarPos : multHaarPos.IsMulLeftInvariant := by
  refine ⟨fun c => ?_⟩
  ext s hs
  have hme := measurableEmbedding_posReal
  have himg : Subtype.val '' ((c * ·) ⁻¹' s) = (c.1 * ·) ⁻¹' (Subtype.val '' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c * y, hy, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      refine ⟨c⁻¹ * y, ?_, ?_⟩
      · simpa [inv_mul_cancel_left] using hy
      · have hc : c.1 ≠ 0 := c.2.ne'
        dsimp only at hxy
        change (c.1)⁻¹ * y.1 = x
        rw [hxy, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [map_apply (measurable_const_mul c) hs, multHaarPos_def, hme.comap_apply, hme.comap_apply,
    himg, ← map_apply (measurable_const_mul c.1) (hme.measurableSet_image.mpr hs),
    TauCeti.map_multHaar_mul_left c.2]

/-- `multHaarPos` is a Haar measure on `PosReal`. -/
instance instIsHaarMeasureMultHaarPos : multHaarPos.IsHaarMeasure := by
  let K : Set PosReal := (Subtype.val : PosReal → ℝ) ⁻¹' Icc 1 (Real.exp 1)
  have hK_eq : K = Real.expOrderIso '' Icc 0 1 := by
    ext y
    constructor
    · intro hy
      refine ⟨Real.log y.1, ⟨Real.log_nonneg hy.1, ?_⟩, Subtype.ext (Real.exp_log y.2)⟩
      exact (Real.log_le_iff_le_exp y.2).mpr hy.2
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨Real.one_le_exp ht0, Real.exp_le_exp.mpr ht1⟩
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact isCompact_Icc.image Real.expOrderIso.toHomeomorph.continuous
  have hK_int : (interior K).Nonempty := by
    let U : Set PosReal := (Subtype.val : PosReal → ℝ) ⁻¹' Ioo (1 : ℝ) (Real.exp 1)
    have hopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
    have hsub : U ⊆ K := fun _ hx => Ioo_subset_Icc_self hx
    have hmem : (⟨Real.exp (1 / 2), Real.exp_pos _⟩ : PosReal) ∈ U :=
      ⟨Real.one_lt_exp_iff.mpr (by norm_num), Real.exp_lt_exp.mpr (by norm_num)⟩
    exact ⟨_, interior_maximal hsub hopen hmem⟩
  have hK_meas : multHaarPos K = 1 := by
    have himg : (Subtype.val : PosReal → ℝ) '' K = Icc (1 : ℝ) (Real.exp 1) := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, one_pos.trans_le hx.1⟩, hx, rfl⟩⟩
    rw [multHaarPos_def, measurableEmbedding_posReal.comap_apply, himg,
      TauCeti.multHaar_Icc_one_exp_one]
  exact isHaarMeasure_of_isCompact_nonempty_interior multHaarPos K hK_comp hK_int
    (hK_meas ▸ one_ne_zero) (hK_meas ▸ ENNReal.one_ne_top)

/-- `multHaarPos` is invariant under inversion. -/
instance instIsInvInvariantMultHaarPos : multHaarPos.IsInvInvariant :=
  IsHaarMeasure.isInvInvariant_of_regular multHaarPos

/-- Lower Lebesgue integration against `multHaarPos` agrees with integration against
`TauCeti.multHaar`. -/
theorem lintegral_multHaarPos_eq_multHaar (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : PosReal, f x ∂multHaarPos = ∫⁻ t : ℝ, f t ∂TauCeti.multHaar := by
  rw [multHaarPos_def, lintegral_comap_posReal,
    Measure.restrict_eq_self_of_ae_mem TauCeti.ae_pos_multHaar]

/-- Lower Lebesgue integration against `multHaarPos` is integration against `dt / t` over
`(0, ∞)`. -/
theorem lintegral_multHaarPos_eq (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : PosReal, f x ∂multHaarPos = ∫⁻ t in Ioi (0 : ℝ), f t / ENNReal.ofReal t := by
  rw [lintegral_multHaarPos_eq_multHaar, TauCeti.multHaar_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ measurable_inv.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [Pi.mul_apply, ENNReal.ofReal_inv_of_pos ht, mul_comm, div_eq_mul_inv]

/-- A function on `PosReal` is integrable with respect to `multHaarPos` if and only if it is
integrable with respect to `TauCeti.multHaar`. -/
theorem integrable_multHaarPos_iff_multHaar {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable (fun x : PosReal => f x) multHaarPos ↔ Integrable f TauCeti.multHaar := by
  have hcomp : (fun x : PosReal => f x) = f ∘ (Subtype.val : PosReal → ℝ) := rfl
  rw [hcomp, ← measurableEmbedding_posReal.integrable_map_iff, map_subtypeVal_multHaarPos]

/-- A function on `PosReal` is integrable with respect to `multHaarPos` if and only if
`t⁻¹ • f t` is integrable on `(0, ∞)`. -/
theorem integrable_multHaarPos_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    Integrable (fun x : PosReal => f x) multHaarPos ↔
      IntegrableOn (fun t : ℝ => t⁻¹ • f t) (Ioi 0) :=
  (integrable_multHaarPos_iff_multHaar f).trans TauCeti.integrable_multHaar_iff

/-- Bochner integration against `multHaarPos` agrees with integration against
`TauCeti.multHaar`. -/
theorem integral_multHaarPos_eq_multHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x : PosReal, f x ∂multHaarPos = ∫ t : ℝ, f t ∂TauCeti.multHaar := by
  rw [multHaarPos_def, integral_comap_posReal,
    Measure.restrict_eq_self_of_ae_mem TauCeti.ae_pos_multHaar]

/-- Bochner integration against `multHaarPos` is the Bochner integral of `t⁻¹ • f t` over
`(0, ∞)`. -/
theorem integral_multHaarPos_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ x : PosReal, f x ∂multHaarPos = ∫ t in Ioi (0 : ℝ), t⁻¹ • f t := by
  rw [integral_multHaarPos_eq_multHaar, TauCeti.integral_multHaar_eq_setIntegral]

/-- Left multiplication preserves `multHaarPos`. -/
theorem multHaarPos_map_mul_left (c : PosReal) : multHaarPos.map (c * ·) = multHaarPos :=
  map_mul_left_eq_self multHaarPos c

/-- Inversion preserves `multHaarPos`. -/
theorem multHaarPos_map_inv : multHaarPos.map Inv.inv = multHaarPos :=
  Measure.inv_eq_self multHaarPos

/-- Product Haar measure on `(0, ∞)^n = Fin n → PosReal`, given by the product of `n` copies of
`dt / t`. -/
noncomputable def multHaarPi (n : ℕ) : Measure (Fin n → PosReal) :=
  Measure.pi fun _ : Fin n => multHaarPos

/-- Unfolding lemma for `multHaarPi`. -/
theorem multHaarPi_def (n : ℕ) :
    multHaarPi n = Measure.pi fun _ : Fin n => multHaarPos :=
  rfl

/-- `multHaarPi n` is `σ`-finite. -/
instance instSigmaFiniteMultHaarPi (n : ℕ) : SigmaFinite (multHaarPi n) := by
  rw [multHaarPi_def]
  infer_instance

/-- `multHaarPi n` is a Haar measure on `Fin n → PosReal`. -/
instance instIsHaarMeasureMultHaarPi (n : ℕ) : (multHaarPi n).IsHaarMeasure := by
  rw [multHaarPi_def]
  infer_instance

/-- `multHaarPi n` is invariant under inversion. -/
instance instIsInvInvariantMultHaarPi (n : ℕ) : (multHaarPi n).IsInvInvariant := by
  rw [multHaarPi_def]
  infer_instance

/-- Part (1) of the `(0, ∞)^n` Haar-measure lemma: `PosReal` and `Fin n → PosReal` are
locally compact Hausdorff topological groups. -/
theorem posReal_and_pi_locallyCompact_topologicalGroup (n : ℕ) :
    LocallyCompactSpace PosReal ∧ IsTopologicalGroup PosReal ∧ T2Space PosReal ∧
      LocallyCompactSpace (Fin n → PosReal) ∧ IsTopologicalGroup (Fin n → PosReal) ∧
        T2Space (Fin n → PosReal) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Measurable equivalence between `Fin n → PosReal` and the positive orthant
`{x : Fin n → ℝ // ∀ i, 0 < x i}` in `ℝ^n`. -/
def posRealPiEquivOrthant (n : ℕ) :
    (Fin n → PosReal) ≃ᵐ {x : Fin n → ℝ // ∀ i, 0 < x i} where
  toFun x := ⟨fun i => (x i).1, fun i => (x i).2⟩
  invFun x i := ⟨x.1 i, x.2 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := Measurable.subtype_mk
    (measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    Measurable.subtype_mk ((measurable_pi_apply i).comp measurable_subtype_coe)

@[simp]
theorem posRealPiEquivOrthant_apply (n : ℕ) (x : Fin n → PosReal) :
    ((posRealPiEquivOrthant n x : {x : Fin n → ℝ // ∀ i, 0 < x i}) : Fin n → ℝ) =
      fun i => (x i : ℝ) :=
  rfl

@[simp]
theorem posRealPiEquivOrthant_symm_apply (n : ℕ) (x : {x : Fin n → ℝ // ∀ i, 0 < x i})
    (i : Fin n) :
    ((posRealPiEquivOrthant n).symm x i : ℝ) = x.1 i :=
  rfl

private theorem measurableSet_piPosOrthant (n : ℕ) :
    MeasurableSet (Set.pi univ fun _ : Fin n => Ioi (0 : ℝ)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

private theorem measurableEmbedding_toRealVec (n : ℕ) :
    MeasurableEmbedding (fun (x : Fin n → PosReal) (i : Fin n) => (x i : ℝ)) := by
  have heq : (fun (x : Fin n → PosReal) (i : Fin n) => (x i : ℝ)) =
      Subtype.val ∘ posRealPiEquivOrthant n := by
    ext x i
    rfl
  have hP : MeasurableSet {x : Fin n → ℝ | ∀ i : Fin n, 0 < x i} := by
    convert measurableSet_piPosOrthant n using 1
    ext x
    simp
  rw [heq]
  exact (MeasurableEmbedding.subtype_coe hP).comp (posRealPiEquivOrthant n).measurableEmbedding

/-- Pushing `multHaarPi n` forward to `Fin n → ℝ` gives the product of `n` copies of
`TauCeti.multHaar`. -/
theorem multHaarPi_map_toRealVec_eq_pi (n : ℕ) :
    (multHaarPi n).map (fun (x : Fin n → PosReal) (i : Fin n) => (x i : ℝ)) =
      Measure.pi fun _ : Fin n => TauCeti.multHaar := by
  let _ : SigmaFinite (multHaarPos.map Subtype.val) := by
    rw [map_subtypeVal_multHaarPos]
    infer_instance
  rw [multHaarPi_def, Measure.pi_map_pi fun _ => measurable_subtype_coe.aemeasurable]
  simp_rw [map_subtypeVal_multHaarPos]

/-- The coordinate inclusion `(Fin n → PosReal) → (Fin n → ℝ)` is measure-preserving from
`multHaarPi n` to `Measure.pi (fun _ => TauCeti.multHaar)`. -/
theorem measurePreserving_toRealVec_multHaarPi (n : ℕ) :
    MeasurePreserving (fun (x : Fin n → PosReal) (i : Fin n) => (x i : ℝ))
      (multHaarPi n) (Measure.pi fun _ : Fin n => TauCeti.multHaar) :=
  ⟨(measurableEmbedding_toRealVec n).measurable, multHaarPi_map_toRealVec_eq_pi n⟩

/-- Pushing `multHaarPi n` forward to `Fin n → ℝ` recovers Lebesgue measure on the positive orthant
with density `∏ i, x i⁻¹`. -/
theorem multHaarPi_map_toRealVec (n : ℕ) :
    (multHaarPi n).map (fun (x : Fin n → PosReal) (i : Fin n) => (x i : ℝ)) =
      (volume.restrict (Set.pi univ fun _ : Fin n => Ioi (0 : ℝ))).withDensity
        fun x => ENNReal.ofReal (∏ i : Fin n, (x i)⁻¹) := by
  rw [multHaarPi_map_toRealVec_eq_pi]
  simp_rw [TauCeti.multHaar_def]
  have hmeas : ∀ _ : Fin n, Measurable fun t : ℝ => ENNReal.ofReal t⁻¹ :=
    fun _ => measurable_inv.ennreal_ofReal
  rw [TauCeti.pi_withDensity _ hmeas, ← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_piPosOrthant n)] with x hx
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (x i)⁻¹ :=
    fun i _ => (inv_pos.mpr (hx i (mem_univ i))).le
  exact (ENNReal.ofReal_prod_of_nonneg hnonneg).symm

/-- Explicit density formula for `multHaarPi n` on measurable sets `A ⊆ Fin n → PosReal`. -/
theorem multHaarPi_apply (n : ℕ) {A : Set (Fin n → PosReal)} (hA : MeasurableSet A) :
    multHaarPi n A =
      ∫⁻ x in (fun (x : Fin n → PosReal) (i : Fin n) => (x i : ℝ)) '' A,
        (∏ i : Fin n, ENNReal.ofReal (x i))⁻¹ := by
  let toR : (Fin n → PosReal) → (Fin n → ℝ) := fun x i => (x i : ℝ)
  have hme := measurableEmbedding_toRealVec n
  have himg_meas : MeasurableSet (toR '' A) := hme.measurableSet_image.mpr hA
  have hsub : toR '' A ⊆ Set.pi univ fun _ : Fin n => Ioi (0 : ℝ) := by
    rintro _ ⟨y, _, rfl⟩ i _
    exact (y i).2
  have hmap : (multHaarPi n).map toR (toR '' A) = multHaarPi n A := by
    rw [map_apply hme.measurable himg_meas, hme.injective.preimage_image]
  rw [← hmap, multHaarPi_map_toRealVec,
    withDensity_apply _ himg_meas, restrict_restrict himg_meas, inter_eq_left.mpr hsub]
  refine setLIntegral_congr_fun himg_meas fun x hx => ?_
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i => hsub hx i (mem_univ i)
  have hprod_pos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ => hx_pos i
  rw [Finset.prod_inv_distrib, ENNReal.ofReal_inv_of_pos hprod_pos,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (hx_pos i).le]

/-- Lower Lebesgue integral of a function against `multHaarPi n` as an integral over `(0, ∞)^n`
against `dx / (x₁ ⋯ xₙ)`. -/
theorem lintegral_multHaarPi_eq (n : ℕ) (f : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x : Fin n → PosReal, f (fun i => (x i : ℝ)) ∂multHaarPi n =
      ∫⁻ x in Set.pi univ fun _ : Fin n => Ioi (0 : ℝ),
        f x / ∏ i : Fin n, ENNReal.ofReal (x i) := by
  let w : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (∏ i : Fin n, (x i)⁻¹)
  have hw_meas : Measurable w :=
    (Finset.measurable_prod _ fun i _ => measurable_inv.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [← (measurableEmbedding_toRealVec n).lintegral_map f, multHaarPi_map_toRealVec,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun (measurableSet_piPosOrthant n) fun x hx => ?_
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i => hx i (mem_univ i)
  have hprod_pos : 0 < ∏ i : Fin n, x i := Finset.prod_pos fun i _ => hx_pos i
  simp only [Pi.mul_apply, w, Finset.prod_inv_distrib, ENNReal.ofReal_inv_of_pos hprod_pos,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (hx_pos i).le, mul_comm, div_eq_mul_inv]

/-- Integrability with respect to `multHaarPi n` is equivalent to integrability on the positive
orthant with the density `∏ i, (x i)⁻¹`. -/
theorem integrable_multHaarPi_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : (Fin n → ℝ) → E) :
    Integrable (fun x : Fin n → PosReal => f (fun i => (x i : ℝ))) (multHaarPi n) ↔
      IntegrableOn (fun x : Fin n → ℝ => (∏ i : Fin n, (x i)⁻¹) • f x)
        (Set.pi univ fun _ : Fin n => Ioi (0 : ℝ)) := by
  let w : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (∏ i : Fin n, (x i)⁻¹)
  have hw_meas : Measurable w :=
    (Finset.measurable_prod _ fun i _ => measurable_inv.comp (measurable_pi_apply i)).ennreal_ofReal
  have hcomp : (fun x : Fin n → PosReal => f (fun i => (x i : ℝ))) =
      f ∘ fun (x : Fin n → PosReal) (i : Fin n) => (x i : ℝ) := rfl
  rw [hcomp, ← (measurableEmbedding_toRealVec n).integrable_map_iff, multHaarPi_map_toRealVec,
    integrable_withDensity_iff_integrable_smul' hw_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_piPosOrthant n)] with x hx
  have hnonneg : 0 ≤ ∏ i : Fin n, (x i)⁻¹ :=
    Finset.prod_nonneg fun i _ => (inv_pos.mpr (hx i (mem_univ i))).le
  rw [ENNReal.toReal_ofReal hnonneg]

/-- Bochner integral of a function against `multHaarPi n` as an integral over `(0, ∞)^n` with the
density `∏ i, (x i)⁻¹`. -/
theorem integral_multHaarPi_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : (Fin n → ℝ) → E) :
    ∫ x : Fin n → PosReal, f (fun i => (x i : ℝ)) ∂multHaarPi n =
      ∫ x in Set.pi univ fun _ : Fin n => Ioi (0 : ℝ),
        (∏ i : Fin n, (x i)⁻¹) • f x := by
  let w : (Fin n → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (∏ i : Fin n, (x i)⁻¹)
  have hw_meas : Measurable w :=
    (Finset.measurable_prod _ fun i _ => measurable_inv.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [← (measurableEmbedding_toRealVec n).integral_map f, multHaarPi_map_toRealVec,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_piPosOrthant n) fun x hx => ?_
  have hnonneg : 0 ≤ ∏ i : Fin n, (x i)⁻¹ :=
    Finset.prod_nonneg fun i _ => (inv_pos.mpr (hx i (mem_univ i))).le
  rw [ENNReal.toReal_ofReal hnonneg]

/-- Left multiplication by `c ∈ (0, ∞)^n` preserves `multHaarPi n`. -/
theorem multHaarPi_map_mul_left (n : ℕ) (c : Fin n → PosReal) :
    (multHaarPi n).map (c * ·) = multHaarPi n :=
  map_mul_left_eq_self (multHaarPi n) c

/-- Left translation `c * ·` preserves `multHaarPi n`-preimages of arbitrary sets. -/
theorem multHaarPi_preimage_mul_left (n : ℕ) (c : Fin n → PosReal)
    (A : Set (Fin n → PosReal)) :
    multHaarPi n ((c * ·) ⁻¹' A) = multHaarPi n A :=
  measure_preimage_mul (multHaarPi n) c A

/-- Left translation `c * ·` preserves `multHaarPi n`-images of arbitrary sets. -/
theorem multHaarPi_image_mul_left (n : ℕ) (c : Fin n → PosReal)
    (A : Set (Fin n → PosReal)) :
    multHaarPi n ((c * ·) '' A) = multHaarPi n A := by
  have himg : (c * ·) '' A = (c⁻¹ * ·) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [inv_mul_cancel_left] using hy
    · intro hx
      exact ⟨c⁻¹ * x, hx, by simp [mul_inv_cancel_left]⟩
  rw [himg, multHaarPi_preimage_mul_left]

/-- Coordinatewise inversion preserves `multHaarPi n`. -/
theorem multHaarPi_map_inv (n : ℕ) : (multHaarPi n).map Inv.inv = multHaarPi n :=
  Measure.inv_eq_self (multHaarPi n)

/-- Coordinatewise inversion preserves `multHaarPi n`-preimages of arbitrary sets. -/
theorem multHaarPi_preimage_inv (n : ℕ) (A : Set (Fin n → PosReal)) :
    multHaarPi n (Inv.inv ⁻¹' A) = multHaarPi n A :=
  Measure.measure_preimage_inv (multHaarPi n) A

/-- Coordinatewise inversion preserves `multHaarPi n`-images of arbitrary sets. -/
theorem multHaarPi_image_inv (n : ℕ) (A : Set (Fin n → PosReal)) :
    multHaarPi n (Inv.inv '' A) = multHaarPi n A := by
  rw [Set.image_eq_preimage_of_inverse inv_inv inv_inv, multHaarPi_preimage_inv]

/-- Pointwise set inversion preserves `multHaarPi n`. -/
theorem multHaarPi_inv_eq (n : ℕ) (A : Set (Fin n → PosReal)) :
    multHaarPi n A⁻¹ = multHaarPi n A :=
  multHaarPi_preimage_inv n A

end PositiveRealsHaar

end Papers.arxiv_2305_09461
