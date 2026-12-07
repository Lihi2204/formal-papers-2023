module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimo Marino, Doriano Brogioli,
   "Covariant Lyapunov vectors as global solutions of a partial differential equation on the
   phase space", arXiv:2301.12543v3, https://arxiv.org/abs/2301.12543, DOI:
   https://doi.org/10.1088/1751-8121/ae1f6d. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Homogeneous.Mautner
public import PaperLib.Dynamics.Homogeneous.SLParabolicHaar
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicSurface
public import Papers.arxiv_2301_12543.Foliation
public import Papers.arxiv_2301_12543.FoliationCompactConverse
public import Papers.arxiv_2301_12543.HadamardGutzwillerGeometry

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2301_12543.NormalizedField
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Ergodicity and Full Section 8 Witness on the Hadamard–Gutzwiller Surface

This module completes the formalization of Section 8 of Massimo Marino and Doriano Brogioli,
`arXiv:2301.12543v3` (`lyapunov.tex`, lines 1605–1676) under standard Lean axioms, building on the
quotient manifold `HadamardGutzwiller` and global CLF frame `(hgField, hgUnstableField,
hgStableField)` constructed in `Papers.arxiv_2301_12543.HadamardGutzwillerGeometry`.

## Main declarations

* `Papers.arxiv_2301_12543.hgSLSubgroup`, `Papers.arxiv_2301_12543.hgHomeoSLQuot`: discrete
  cocompact lattice `Γ₂̃ ≤ SL(2, ℝ)` and homogeneous identification
  `SL(2, ℝ) ⧸ hgSLSubgroup ≃ₜ HadamardGutzwiller` conjugating `flowOf hgField t` to left
  multiplication by `Dynamics.sl2Geodesic (-t / 2)`.
* `Papers.arxiv_2301_12543.hgFundDomain`, `Papers.arxiv_2301_12543.hgMeasure`,
  `Papers.arxiv_2301_12543.measurePreserving_flowOf_hgField`,
  `Papers.arxiv_2301_12543.isErgodicSemiflow_flowOf_hgField`: measurable fundamental domain with
  `0 < Measure.haar hgFundDomain < ∞`, Haar-induced invariant probability measure with open-set
  positivity, and geodesic-flow ergodicity via Moore–Mautner propagation.
* `Papers.arxiv_2301_12543.hgWeakUnstableFoliation`,
  `Papers.arxiv_2301_12543.hgWeakStableFoliation`,
  `Papers.arxiv_2301_12543.hadamardGutzwiller_section8_joint_witness`: weak foliations and full
  Section 8 witness verifying commutator-paired regular-octagon genus-2 uniformization, global PDEs,
  constant `b = λ`, Proposition 6.2 Rayleigh averages, and Propositions 7.1–7.3 foliations.

## Source correspondence

* Section 8 (`lyapunov.tex`, lines 1605–1676 of `arXiv:2301.12543v3`): `hgMeasure`,
  `isErgodicSemiflow_flowOf_hgField`, `hgWeakUnstableFoliation`, `hgWeakStableFoliation`,
  `hadamardGutzwiller_section8_joint_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12543

open Bundle Filter Function Matrix.SpecialLinearGroup MeasureTheory MulAction Set TauCeti
  TopologicalSpace
open scoped ContDiff Manifold MatrixGroups Pointwise RealInnerProductSpace Topology
open scoped Papers.arxiv_2301_12543

/-! ### 4. Homogeneous identification `SL(2, ℝ) ⧸ Γ₂̃ ≃ₜ HadamardGutzwiller`, Haar measure, and
ergodicity -/

section HomogeneousErgodicity

/-- Preimage of `hgSurfaceGroup` in `SL(2, ℝ)` under `SL(2, ℝ) → PSL(2, ℝ)`. -/
abbrev hgSLSubgroup : Subgroup SL(2, ℝ) :=
  hgSurfaceGroup.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))

scoped instance instLocallyCompactSpaceSL2Real : LocallyCompactSpace SL(2, ℝ) := by
  have _ : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private lemma continuous_pslMk_sl2 : Continuous (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) :=
  QuotientGroup.continuous_mk

scoped instance instDiscreteTopologyHGSLSubgroup : DiscreteTopology hgSLSubgroup := by
  have h1_open : IsOpen ({(1 : hgSurfaceGroup)} : Set hgSurfaceGroup) := isOpen_discrete _
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp h1_open
  have h1W : (1 : PSL(2, ℝ)) ∈ W := by
    have : (1 : hgSurfaceGroup) ∈ Subtype.val ⁻¹' W := hW_eq.symm ▸ rfl
    exact this
  let V : Set SL(2, ℝ) := (QuotientGroup.mk ⁻¹' W) ∩ {(-1 : SL(2, ℝ))}ᶜ
  have hV_open : IsOpen V :=
    (hW_open.preimage continuous_pslMk_sl2).inter isClosed_singleton.isOpen_compl
  have h1V : (1 : SL(2, ℝ)) ∈ V := by
    refine ⟨?_, ?_⟩
    · simpa using h1W
    · intro hneg
      have h00 := congrArg (fun A : SL(2, ℝ) ↦ A 0 0) hneg
      norm_num at h00
  have hpre : (Subtype.val : hgSLSubgroup → SL(2, ℝ)) ⁻¹' V = {(1 : hgSLSubgroup)} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, V, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨hgW, hgneg⟩
      have hg_psl_mem : (⟨(g : PSL(2, ℝ)), hg⟩ : hgSurfaceGroup) ∈ Subtype.val ⁻¹' W := hgW
      rw [hW_eq] at hg_psl_mem
      have hmk : (g : PSL(2, ℝ)) = (1 : SL(2, ℝ)) := congrArg Subtype.val hg_psl_mem
      rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hmk with hpos | hneg
      · subst hpos; rfl
      · exact absurd (neg_eq_iff_eq_neg.mp hneg.symm) hgneg
    · intro h
      obtain rfl : g = 1 := congrArg (fun x : hgSLSubgroup ↦ (x : SL(2, ℝ))) h
      exact h1V
  have h1_sing : IsOpen ({(1 : hgSLSubgroup)} : Set hgSLSubgroup) :=
    isOpen_induced_iff.mpr ⟨V, hV_open, hpre⟩
  exact discreteTopology_of_isOpen_singleton_one h1_sing

scoped instance instCountableHGSLSubgroup : Countable hgSLSubgroup := by
  have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have _ : SecondCountableTopology SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology
  have _ : SecondCountableTopology hgSLSubgroup :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨b, hb_cnt, -, hb_basis⟩ := TopologicalSpace.exists_countable_basis hgSLSubgroup
  have hsub : ∀ x : hgSLSubgroup, ({x} : Set hgSLSubgroup) ∈ b := fun x ↦ by
    obtain ⟨U, hUb, hxU, hUx⟩ := hb_basis.mem_nhds_iff.mp ((isOpen_discrete {x}).mem_nhds rfl)
    have : U = {x} := Set.Subset.antisymm hUx (Set.singleton_subset_iff.mpr hxU)
    rwa [← this]
  have _ : Countable b := Set.countable_coe_iff.mpr hb_cnt
  exact Function.Injective.countable (f := fun x : hgSLSubgroup ↦ (⟨{x}, hsub x⟩ : b))
    fun _ _ h ↦ by simpa using congrArg Subtype.val h

private lemma t2Space_slQuot (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] :
    T2Space (SL(2, ℝ) ⧸ Γ) := by
  have hΓ_closed : IsClosed (Γ : Set SL(2, ℝ)) := Subgroup.isClosed_of_discreteTopology
  have hopen := QuotientGroup.isOpenQuotientMap_mk (N := Γ)
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
  have hnotmem : g₁⁻¹ * g₂ ∉ (Γ : Set SL(2, ℝ)) := fun hmem ↦ hxy (QuotientGroup.eq.mpr hmem)
  have hnhds : (Γ : Set SL(2, ℝ))ᶜ ∈ nhds (g₁⁻¹ * g₂) := hΓ_closed.isOpen_compl.mem_nhds hnotmem
  have hcont : Continuous (fun p : SL(2, ℝ) × SL(2, ℝ) ↦ p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  obtain ⟨U₁, hU₁_nhds, U₂, hU₂_nhds, hU_sub⟩ :=
    mem_nhds_prod_iff.mp (hcont.continuousAt.preimage_mem_nhds hnhds)
  obtain ⟨O₁, hO₁_sub, hO₁_open, hg₁⟩ := mem_nhds_iff.mp hU₁_nhds
  obtain ⟨O₂, hO₂_sub, hO₂_open, hg₂⟩ := mem_nhds_iff.mp hU₂_nhds
  refine ⟨QuotientGroup.mk '' O₁, QuotientGroup.mk '' O₂,
    hopen.isOpenMap _ hO₁_open, hopen.isOpenMap _ hO₂_open,
    ⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, rfl⟩, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  exact hU_sub (show (a, b) ∈ U₁ ×ˢ U₂ from ⟨hO₁_sub ha, hO₂_sub hb⟩)
    (QuotientGroup.eq.mp hab.symm)

private lemma inj_nbhd_discrete {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
      ∀ g : G, InjOn (QuotientGroup.mk : G → G ⧸ Γ) ((g * ·) '' U) := by
  have h1_open : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp h1_open
  have h1W₀ : (1 : G) ∈ W₀ := by
    have : (1 : Γ) ∈ Subtype.val ⁻¹' W₀ := hW₀_eq.symm ▸ rfl
    exact this
  have hcont : Continuous (fun p : G × G ↦ p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  obtain ⟨U₁, U₂, hU₁, hU₂, h1U₁, h1U₂, hsub⟩ :=
    isOpen_prod_iff.mp (hW₀_open.preimage hcont) 1 1 (by simpa using h1W₀)
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨h1U₁, h1U₂⟩, ?_⟩
  rintro g _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hmk
  have hmem : (g * u₁)⁻¹ * (g * u₂) ∈ Γ := QuotientGroup.eq.mp hmk
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at hmem
  have huW : u₁⁻¹ * u₂ ∈ W₀ := hsub (show (u₁, u₂) ∈ U₁ ×ˢ U₂ from ⟨hu₁.1, hu₂.2⟩)
  have hW : (⟨u₁⁻¹ * u₂, hmem⟩ : Γ) ∈ Subtype.val ⁻¹' W₀ := huW
  rw [hW₀_eq] at hW
  exact congrArg (g * ·) (inv_mul_eq_one.mp (congrArg Subtype.val hW))

private lemma borelSpace_quot_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [hB : BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] :
    @BorelSpace (G ⧸ Γ) _ Quotient.instMeasurableSpace := by
  have hopen : IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ Γ) :=
    QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨U, hU_open, h1U, hinj_on⟩ := inj_nbhd_discrete Γ
  obtain ⟨t, ht_cnt, ht_dense⟩ := TopologicalSpace.exists_countable_dense G
  have hcover : (⋃ g ∈ t, (g * ·) '' U) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_image, mem_univ, iff_true]
    have hW_open : IsOpen ((fun y : G ↦ y⁻¹ * x) ⁻¹' U) :=
      hU_open.preimage (continuous_id.inv.mul continuous_const)
    have hW_ne : ((fun y : G ↦ y⁻¹ * x) ⁻¹' U).Nonempty := ⟨x, by simpa using h1U⟩
    obtain ⟨g, hgW, hgt⟩ := ht_dense.inter_open_nonempty _ hW_open hW_ne
    exact ⟨g, hgt, g⁻¹ * x, hgW, mul_inv_cancel_left g x⟩
  refine ⟨le_antisymm ?_ ?_⟩
  · intro A hA
    have hA_pre : MeasurableSet (QuotientGroup.mk ⁻¹' A) := measurableSet_quotient.mp hA
    have hdecomp : A = ⋃ g ∈ t, A ∩ QuotientGroup.mk '' ((g * ·) '' U) := by
      ext x
      constructor
      · intro hx
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
        have hmem : h ∈ ⋃ g ∈ t, (g * ·) '' U := hcover.symm ▸ trivial
        obtain ⟨g, hg, hhg⟩ := mem_iUnion₂.mp hmem
        exact mem_iUnion₂.mpr ⟨g, hg, hx, h, hhg, rfl⟩
      · intro hx
        obtain ⟨_, _, hxA, _⟩ := mem_iUnion₂.mp hx
        exact hxA
    rw [hdecomp]
    let m_q : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    refine @MeasurableSet.biUnion _ _ m_q _ _ ht_cnt fun g _ ↦ ?_
    let O : Set G := (g * ·) '' U
    have hO_open : IsOpen O := isOpenMap_mul_left g _ hU_open
    have hV_open : IsOpen (QuotientGroup.mk '' O) := hopen.isOpenMap _ hO_open
    let mO : MeasurableSpace G :=
      { MeasurableSet' := fun S ↦ @MeasurableSet _ m_q (QuotientGroup.mk '' (S ∩ O))
        measurableSet_empty := by simp
        measurableSet_compl := fun S hS ↦ by
          have hdiff : (QuotientGroup.mk : G → G ⧸ Γ) '' (Sᶜ ∩ O) =
              (QuotientGroup.mk '' O) \ (QuotientGroup.mk '' (S ∩ O)) := by
            ext y
            simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
            constructor
            · rintro ⟨x, ⟨hxS, hxO⟩, rfl⟩
              refine ⟨⟨x, hxO, rfl⟩, ?_⟩
              rintro ⟨z, ⟨hzS, hzO⟩, hzx⟩
              exact hxS ((hinj_on g hzO hxO hzx).symm ▸ hzS)
            · rintro ⟨⟨x, hxO, rfl⟩, hnot⟩
              refine ⟨x, ⟨fun hxS ↦ hnot ⟨x, ⟨hxS, hxO⟩, rfl⟩, hxO⟩, rfl⟩
          rw [hdiff]
          exact @MeasurableSet.diff _ m_q _ _
            (@MeasurableSpace.measurableSet_generateFrom _ _ _ hV_open) hS
        measurableSet_iUnion := fun f hf ↦ by
          have hun : (QuotientGroup.mk : G → G ⧸ Γ) '' ((⋃ i, f i) ∩ O) =
              ⋃ i, QuotientGroup.mk '' (f i ∩ O) := by
            rw [Set.iUnion_inter, Set.image_iUnion]
          rw [hun]
          exact @MeasurableSet.iUnion (G ⧸ Γ) ℕ m_q inferInstance
            (fun i ↦ QuotientGroup.mk '' (f i ∩ O)) hf }
    have hle : borel G ≤ mO := MeasurableSpace.generateFrom_le fun S hS ↦
      @MeasurableSpace.measurableSet_generateFrom _ _ _ (hopen.isOpenMap _ (hS.inter hO_open))
    have hpre_borel : @MeasurableSet G (borel G) (QuotientGroup.mk ⁻¹' A) := by
      rwa [← hB.measurable_eq]
    have hloc : @MeasurableSet _ m_q (QuotientGroup.mk '' ((QuotientGroup.mk ⁻¹' A) ∩ O)) :=
      hle _ hpre_borel
    rwa [Set.image_preimage_inter] at hloc
  · refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rw [measurableSet_quotient]
    exact (hs.preimage hopen.continuous).measurableSet

private lemma borelSpace_slQuot (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] :
    @BorelSpace (SL(2, ℝ) ⧸ Γ) _ Quotient.instMeasurableSpace :=
  have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have _ : SecondCountableTopology SL(2, ℝ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology
  borelSpace_quot_of_discrete Γ

scoped instance instT2SpaceSLQuot : T2Space (SL(2, ℝ) ⧸ hgSLSubgroup) :=
  t2Space_slQuot hgSLSubgroup

scoped instance instBorelSpaceSLQuot :
    @BorelSpace (SL(2, ℝ) ⧸ hgSLSubgroup) _ Quotient.instMeasurableSpace :=
  borelSpace_slQuot hgSLSubgroup

private lemma continuous_cayleyAlpha : Continuous cayleyAlpha := by
  have heq : cayleyAlpha = fun g : SL(2, ℝ) ↦
      ((g 0 0 + g 1 1 : ℝ) : ℂ) / 2 + Complex.I * (((g 0 1 - g 1 0 : ℝ) : ℂ) / 2) :=
    funext cayleyAlpha_def
  rw [heq]
  have hcentry : ∀ i j : Fin 2, Continuous fun g : SL(2, ℝ) ↦ g i j := fun i j ↦
    (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp continuous_subtype_val)
  fun_prop

private lemma continuous_cayleyBeta : Continuous cayleyBeta := by
  have heq : cayleyBeta = fun g : SL(2, ℝ) ↦
      ((g 0 0 - g 1 1 : ℝ) : ℂ) / 2 - Complex.I * (((g 0 1 + g 1 0 : ℝ) : ℂ) / 2) :=
    funext cayleyBeta_def
  rw [heq]
  have hcentry : ∀ i j : Fin 2, Continuous fun g : SL(2, ℝ) ↦ g i j := fun i j ↦
    (_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp continuous_subtype_val)
  fun_prop

private def poincareAngleEquivCircle : PoincareAngle ≃ₜ Circle := by
  let f : PoincareAngle → Circle := fun ϑ ↦
    ⟨poincareExpI ϑ, mem_sphere_zero_iff_norm.mpr (norm_poincareExpI ϑ)⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    refine (QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff).mpr ?_
    have hcomp : poincareExpI ∘ (QuotientAddGroup.mk : ℝ → PoincareAngle) =
        fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I) :=
      funext poincareExpI_toPoincareAngle
    rw [hcomp]
    fun_prop
  have hf_bij : Bijective f := by
    refine ⟨fun ϑ₁ ϑ₂ h ↦ ?_, fun c ↦ ?_⟩
    · obtain ⟨θ₁, rfl⟩ := Quotient.exists_rep ϑ₁
      obtain ⟨θ₂, rfl⟩ := Quotient.exists_rep ϑ₂
      have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        simpa [f] using congrArg Subtype.val h
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have him : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
        simpa [Complex.add_im, Complex.mul_im, mul_assoc] using congrArg Complex.im hk
      have hk' : θ₂ = θ₁ + (-k : ℤ) * (2 * Real.pi) := by
        push_cast
        linarith
      change toPoincareAngle θ₁ = toPoincareAngle θ₂
      exact (toPoincareAngle_eq_iff θ₁ θ₂).mpr ⟨-k, hk'⟩
    · refine ⟨toPoincareAngle (c : ℂ).arg, Subtype.ext ?_⟩
      change poincareExpI (toPoincareAngle (c : ℂ).arg) = (c : ℂ)
      rw [poincareExpI_toPoincareAngle]
      have hnorm : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
      have hmul := Complex.norm_mul_exp_arg_mul_I (c : ℂ)
      simpa [hnorm] using hmul
  let e : PoincareAngle ≃ Circle := Equiv.ofBijective f hf_bij
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hf_cont

private lemma poincareAngleEquivCircle_coe (ϑ : PoincareAngle) :
    ((poincareAngleEquivCircle ϑ : Circle) : ℂ) = poincareExpI ϑ := rfl

theorem continuous_poincareOrbitMap : Continuous poincareOrbitMap := by
  have heq : (fun g : SL(2, ℝ) ↦ (poincareOrbitMap g).ofWithMetric) = fun g : SL(2, ℝ) ↦
      (⟨cayleyMobius g 0,
          cayleyMobius_mem_poincareDiscOpen g (by rw [mem_poincareDiscOpen_iff]; simp)⟩,
        -cayleyAngleShift g 0) := by
    funext g
    rw [poincareOrbitMap_eq_poincareMk, ofWithMetric_poincareMk]
  have hcomp_cont : Continuous (fun g : SL(2, ℝ) ↦ (poincareOrbitMap g).ofWithMetric) := by
    rw [heq]
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      have hmob0 : (fun g : SL(2, ℝ) ↦ cayleyMobius g 0) =
          fun g ↦ cayleyBeta g / star (cayleyAlpha g) := by
        funext g
        simp [cayleyMobius_def, cayleyDenom_def]
      rw [hmob0]
      exact continuous_cayleyBeta.div (continuous_star.comp continuous_cayleyAlpha)
        fun g ↦ star_ne_zero.mpr (cayleyAlpha_ne_zero g)
    · let eC := poincareAngleEquivCircle
      let hang_pt : SL(2, ℝ) → Circle := fun g ↦
        ⟨cayleyAlpha g / star (cayleyAlpha g), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.star_def, Complex.norm_conj,
            div_self (norm_ne_zero_iff.mpr (cayleyAlpha_ne_zero g))])⟩
      have hang_eq : (fun g : SL(2, ℝ) ↦ -cayleyAngleShift g 0) = fun g ↦ eC.symm (hang_pt g) := by
        funext g
        apply eC.injective
        rw [eC.apply_symm_apply]
        apply Subtype.ext
        rw [poincareAngleEquivCircle_coe]
        change poincareExpI (-cayleyAngleShift g 0) = cayleyAlpha g / star (cayleyAlpha g)
        rw [cayleyAngleShift_def, cayleyDenom_def, mul_zero, zero_add, poincareExpI_neg,
          poincareExpI_toPoincareAngle]
        have hw : star (cayleyAlpha g) ≠ 0 := star_ne_zero.mpr (cayleyAlpha_ne_zero g)
        have harg := Complex.norm_mul_exp_arg_mul_I (star (cayleyAlpha g))
        have hunit : Complex.exp (((star (cayleyAlpha g)).arg : ℂ) * Complex.I) =
            star (cayleyAlpha g) / (‖star (cayleyAlpha g)‖ : ℂ) := by
          exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
            (by simpa [mul_comm] using harg)
        have hsq : Complex.exp (((2 * (star (cayleyAlpha g)).arg : ℝ) : ℂ) * Complex.I) =
            star (cayleyAlpha g) / cayleyAlpha g := by
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc,
            show (2 : ℂ) * (((star (cayleyAlpha g)).arg : ℂ) * Complex.I) =
              (((star (cayleyAlpha g)).arg : ℂ) * Complex.I) +
                (((star (cayleyAlpha g)).arg : ℂ) * Complex.I) by ring,
            Complex.exp_add, hunit]
          have hnsq : ((‖star (cayleyAlpha g)‖ : ℂ)) * ((‖star (cayleyAlpha g)‖ : ℂ)) =
              star (cayleyAlpha g) * cayleyAlpha g := by
            rw [Complex.star_def, Complex.norm_conj, ← sq, ← Complex.mul_conj', mul_comm]
          rw [div_mul_div_comm, hnsq, mul_div_mul_left _ _ hw]
        rw [hsq, Complex.star_def, map_div₀, starRingEnd_self_apply]
      rw [hang_eq]
      refine eC.symm.continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_cayleyAlpha.div (continuous_star.comp continuous_cayleyAlpha)
        fun g ↦ star_ne_zero.mpr (cayleyAlpha_ne_zero g)
  have hid : poincareOrbitMap = fun g ↦
      (TauCeti.WithMetric.homeomorph poincareDiscMetric).symm (poincareOrbitMap g).ofWithMetric :=
    funext fun g ↦ by
      rw [← TauCeti.WithMetric.coe_homeomorph (g := poincareDiscMetric),
        Homeomorph.symm_apply_apply]
  rw [hid]
  exact (TauCeti.WithMetric.homeomorph poincareDiscMetric).symm.continuous.comp hcomp_cont

/-- Compact subset of `SL(2, ℝ)` projecting onto `SL(2, ℝ) ⧸ hgSLSubgroup`. -/
def hgCompactCoverSL : Set SL(2, ℝ) :=
  {g : SL(2, ℝ) | poincareOrbitMap g⁻¹ ∈ hgCompactOctagonUTB}

theorem isCompact_hgCompactCoverSL : IsCompact hgCompactCoverSL := by
  have hne : hgCompactOctagonUTB.Nonempty := by
    have hx : hgProj poincareBase0 ∈ hgProj '' hgCompactOctagonUTB := by
      rw [hgProj_image_compactOctagonUTB]; trivial
    obtain ⟨p, hp, _⟩ := hx
    exact ⟨p, hp⟩
  have hcont_norm : Continuous fun p : PoincareDiscUTB ↦ ‖(p.ofWithMetric.1 : ℂ)‖ := by
    have h1 : Continuous fun p : PoincareDiscUTB ↦ p.ofWithMetric.1 := by
      refine continuous_fst.comp ?_
      rw [← TauCeti.WithMetric.coe_homeomorph (g := poincareDiscMetric)]
      exact (TauCeti.WithMetric.homeomorph poincareDiscMetric).continuous
    exact continuous_norm.comp (continuous_subtype_val.comp h1)
  obtain ⟨pmax, hpmax, hmax⟩ := isCompact_hgCompactOctagonUTB.exists_isMaxOn hne
    hcont_norm.continuousOn
  set R : ℝ := ‖(pmax.ofWithMetric.1 : ℂ)‖
  have hR_nonneg : 0 ≤ R := norm_nonneg _
  have hR_lt : R < 1 := (mem_poincareDiscOpen_iff _).mp pmax.ofWithMetric.1.2
  have h1subR : 0 < 1 - R ^ 2 := by nlinarith
  set C : ℝ := (1 - R ^ 2)⁻¹
  have hentry : ∀ g ∈ hgCompactCoverSL, ∀ i j : Fin 2, |g i j| ≤ 2 * Real.sqrt C :=
      fun g hg i j ↦ by
    set h := g⁻¹
    have hnorm_le : ‖((poincareOrbitMap h).ofWithMetric.1 : ℂ)‖ ≤ R := hmax hg
    have hmob : ((poincareOrbitMap h).ofWithMetric.1 : ℂ) =
        cayleyBeta h / star (cayleyAlpha h) := by
      rw [poincareOrbitMap_eq_poincareMk, ofWithMetric_poincareMk]
      simp [cayleyMobius_def, cayleyDenom_def]
    rw [hmob, norm_div, Complex.star_def, Complex.norm_conj] at hnorm_le
    have ha_pos : 0 < ‖cayleyAlpha h‖ := norm_pos_iff.mpr (cayleyAlpha_ne_zero h)
    have hba : ‖cayleyBeta h‖ ≤ R * ‖cayleyAlpha h‖ := (div_le_iff₀ ha_pos).mp hnorm_le
    have hsq_le : Complex.normSq (cayleyBeta h) ≤ R ^ 2 * Complex.normSq (cayleyAlpha h) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (cayleyBeta h)]
    have hsub := normSq_cayleyAlpha_sub_normSq_cayleyBeta h
    have ha_sq : Complex.normSq (cayleyAlpha h) ≤ C := by
      have : (1 - R ^ 2) * Complex.normSq (cayleyAlpha h) ≤ 1 := by linarith
      exact (le_inv_mul_iff₀ h1subR).mpr (by simpa [mul_comm] using this) |>.trans_eq (by ring)
    have hb_sq : Complex.normSq (cayleyBeta h) ≤ C := by
      have : Complex.normSq (cayleyBeta h) ≤ Complex.normSq (cayleyAlpha h) :=
        (normSq_cayleyBeta_lt_normSq_cayleyAlpha h).le
      exact this.trans ha_sq
    have ha_norm : ‖cayleyAlpha h‖ ≤ Real.sqrt C := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      exact Real.sqrt_le_sqrt ha_sq
    have hb_norm : ‖cayleyBeta h‖ ≤ Real.sqrt C := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      exact Real.sqrt_le_sqrt hb_sq
    have hre_a : |(cayleyAlpha h).re| ≤ Real.sqrt C :=
      (Complex.abs_re_le_norm _).trans ha_norm
    have him_a : |(cayleyAlpha h).im| ≤ Real.sqrt C :=
      (Complex.abs_im_le_norm _).trans ha_norm
    have hre_b : |(cayleyBeta h).re| ≤ Real.sqrt C :=
      (Complex.abs_re_le_norm _).trans hb_norm
    have him_b : |(cayleyBeta h).im| ≤ Real.sqrt C :=
      (Complex.abs_im_le_norm _).trans hb_norm
    have h00 : h 0 0 = (cayleyAlpha h).re + (cayleyBeta h).re := by
      simp [cayleyAlpha_def, cayleyBeta_def]; ring
    have h11 : h 1 1 = (cayleyAlpha h).re - (cayleyBeta h).re := by
      simp [cayleyAlpha_def, cayleyBeta_def]; ring
    have h01 : h 0 1 = (cayleyAlpha h).im - (cayleyBeta h).im := by
      simp [cayleyAlpha_def, cayleyBeta_def]; ring
    have h10 : h 1 0 = -(cayleyAlpha h).im - (cayleyBeta h).im := by
      simp [cayleyAlpha_def, cayleyBeta_def]; ring
    have hinv_mat : (g : Matrix (Fin 2) (Fin 2) ℝ) = (h : Matrix (Fin 2) (Fin 2) ℝ).adjugate := by
      have : g = h⁻¹ := (inv_inv g).symm
      rw [this, Matrix.SpecialLinearGroup.coe_inv]
    have hgij : g i j = (h : Matrix (Fin 2) (Fin 2) ℝ).adjugate i j := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M i j) hinv_mat
    fin_cases i <;> fin_cases j
    · rw [hgij, Matrix.adjugate_fin_two]
      change |h 1 1| ≤ 2 * Real.sqrt C
      rw [h11]; exact (abs_sub _ _).trans (by linarith [hre_a, hre_b])
    · rw [hgij, Matrix.adjugate_fin_two]
      change |-(h 0 1)| ≤ 2 * Real.sqrt C
      rw [abs_neg, h01]; exact (abs_sub _ _).trans (by linarith [him_a, him_b])
    · rw [hgij, Matrix.adjugate_fin_two]
      change |-(h 1 0)| ≤ 2 * Real.sqrt C
      rw [abs_neg, h10]; rw [show -(cayleyAlpha h).im - (cayleyBeta h).im =
        -((cayleyAlpha h).im + (cayleyBeta h).im) by ring, abs_neg]
      exact (abs_add_le _ _).trans (by linarith [him_a, him_b])
    · rw [hgij, Matrix.adjugate_fin_two]
      change |h 0 0| ≤ 2 * Real.sqrt C
      rw [h00]; exact (abs_add_le _ _).trans (by linarith [hre_a, hre_b])
  have hclosed_sl : IsClosed hgCompactCoverSL :=
    isCompact_hgCompactOctagonUTB.isClosed.preimage
      (continuous_poincareOrbitMap.comp continuous_inv)
  let box : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    Set.univ.pi fun _ : Fin 2 ↦ Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-(2 * Real.sqrt C))
      (2 * Real.sqrt C)
  have hcompact_box : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed_emb : Topology.IsClosedEmbedding (Subtype.val : SL(2, ℝ) →
      Matrix (Fin 2) (Fin 2) ℝ) :=
    (isClosed_eq (Continuous.matrix_det continuous_id)
      continuous_const).isClosedEmbedding_subtypeVal
  have hsub_compact : IsCompact ((Subtype.val : SL(2, ℝ) →
      Matrix (Fin 2) (Fin 2) ℝ) ⁻¹' box) :=
    hclosed_emb.isCompact_preimage hcompact_box
  refine hsub_compact.of_isClosed_subset hclosed_sl fun g hg i _ j _ ↦ ?_
  exact abs_le.mp (hentry g hg i j)

theorem quotientMk_image_hgCompactCoverSL :
    (QuotientGroup.mk '' hgCompactCoverSL : Set (SL(2, ℝ) ⧸ hgSLSubgroup)) = Set.univ := by
  ext x
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hmem : hgProj (poincareOrbitMap g⁻¹) ∈ hgProj '' hgCompactOctagonUTB := by
    rw [hgProj_image_compactOctagonUTB]; trivial
  obtain ⟨q, hq_oct, hq_proj⟩ := hmem
  obtain ⟨γ, hγ⟩ := (hgProj_eq_iff _ _).mp hq_proj
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (γ : PSL(2, ℝ))
  have hk_mem : k ∈ hgSLSubgroup := by
    change ((k : SL(2, ℝ)) : PSL(2, ℝ)) ∈ hgSurfaceGroup
    rw [hk]
    exact γ.2
  refine ⟨g * k⁻¹, ?_,
    QuotientGroup.eq.mpr (by simpa [mul_assoc] using hgSLSubgroup.inv_mem hk_mem)⟩
  change poincareOrbitMap (g * k⁻¹)⁻¹ ∈ hgCompactOctagonUTB
  rw [mul_inv_rev, inv_inv, poincareOrbitMap_mul]
  have hact : k • poincareOrbitMap g⁻¹ = q := by
    have h1 : γ • poincareOrbitMap g⁻¹ = q := hγ
    calc k • poincareOrbitMap g⁻¹ = ((k : SL(2, ℝ)) : PSL(2, ℝ)) • poincareOrbitMap g⁻¹ := by
          rw [psl_mk_smul_poincareDiscUTB]
      _ = (γ : PSL(2, ℝ)) • poincareOrbitMap g⁻¹ := by rw [hk]
      _ = γ • poincareOrbitMap g⁻¹ := rfl
      _ = q := h1
  rwa [hact]

scoped instance instCompactSpaceSLQuot : CompactSpace (SL(2, ℝ) ⧸ hgSLSubgroup) := by
  refine isCompact_univ_iff.mp ?_
  rw [← quotientMk_image_hgCompactCoverSL]
  exact isCompact_hgCompactCoverSL.image QuotientGroup.continuous_mk

/-- Quotient homeomorphism `SL(2, ℝ) ⧸ hgSLSubgroup ≃ₜ HadamardGutzwiller` conjugating the
geodesic flow `flowOf hgField t` to left multiplication by `Dynamics.sl2Geodesic (-t / 2)`. -/
def hgHomeoSLQuot : (SL(2, ℝ) ⧸ hgSLSubgroup) ≃ₜ HadamardGutzwiller := by
  let f : SL(2, ℝ) ⧸ hgSLSubgroup → HadamardGutzwiller :=
    Quotient.lift (fun g : SL(2, ℝ) ↦ hgProj (poincareOrbitMap g⁻¹))
      fun g₁ g₂ h ↦ by
        obtain ⟨k, hk, rfl⟩ := show ∃ k ∈ hgSLSubgroup, g₂ = g₁ * k from
          ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp h, (mul_inv_cancel_left g₁ g₂).symm⟩
        rw [mul_inv_rev, poincareOrbitMap_mul]
        let γ : hgSurfaceGroup := ⟨((k⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)),
          hgSurfaceGroup.inv_mem (by simpa using hk)⟩
        have hact : k⁻¹ • poincareOrbitMap g₁⁻¹ = γ • poincareOrbitMap g₁⁻¹ := by
          rw [hgSurfaceGroup_smul_def, psl_mk_smul_poincareDiscUTB]
        rw [hact, hgProj_smul]
  have hf_cont : Continuous f :=
    Continuous.quotient_lift
      (continuous_hgProj.comp (continuous_poincareOrbitMap.comp continuous_inv)) _
  have hf_bij : Bijective f := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective x₂
      obtain ⟨γ, hγ⟩ := (hgProj_eq_iff _ _).mp h
      obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (γ : PSL(2, ℝ))
      have hpo : poincareOrbitMap (k * g₂⁻¹) = poincareOrbitMap g₁⁻¹ := by
        rw [poincareOrbitMap_mul, ← psl_mk_smul_poincareDiscUTB, hk]
        exact hγ
      rcases (poincareOrbitMap_eq_iff (k * g₂⁻¹) g₁⁻¹).mp hpo with heq | heq
      · have hg_eq : g₁⁻¹ * g₂ = k := by
          have := congrArg (· * g₂) heq
          simpa [mul_assoc] using this
        refine QuotientGroup.eq.mpr ?_
        rw [hg_eq]
        change ((k : SL(2, ℝ)) : PSL(2, ℝ)) ∈ hgSurfaceGroup
        rw [hk]; exact γ.2
      · have hg_eq : g₁⁻¹ * g₂ = -k := by
          have := congrArg (· * g₂) heq
          simpa [mul_assoc, neg_mul] using this
        refine QuotientGroup.eq.mpr ?_
        rw [hg_eq]
        change (((-k : SL(2, ℝ)) : PSL(2, ℝ))) ∈ hgSurfaceGroup
        have hmk_neg : ((-k : SL(2, ℝ)) : PSL(2, ℝ)) = (k : PSL(2, ℝ)) :=
          Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mpr (Or.inr (neg_neg k).symm)
        rw [hmk_neg, hk]; exact γ.2
    · obtain ⟨p, rfl⟩ := hgProj_surjective y
      obtain ⟨g, rfl⟩ := poincareOrbitMap_surjective p
      exact ⟨QuotientGroup.mk g⁻¹, by change hgProj (poincareOrbitMap (g⁻¹)⁻¹) = _; simp⟩
  let e : (SL(2, ℝ) ⧸ hgSLSubgroup) ≃ HadamardGutzwiller := Equiv.ofBijective f hf_bij
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hf_cont

@[simp]
theorem hgHomeoSLQuot_mk (g : SL(2, ℝ)) :
    hgHomeoSLQuot (QuotientGroup.mk g) = hgProj (poincareOrbitMap g⁻¹) := by
  rw [hgHomeoSLQuot]; rfl

@[simp]
theorem hgHomeoSLQuot_geodesic_smul (t : ℝ) (x : SL(2, ℝ) ⧸ hgSLSubgroup) :
    hgHomeoSLQuot (Dynamics.sl2Geodesic (-t / 2) • x) =
      TauCeti.flowOf hgField t (hgHomeoSLQuot x) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have hsmul : Dynamics.sl2Geodesic (-t / 2) • (QuotientGroup.mk g : SL(2, ℝ) ⧸ hgSLSubgroup) =
      QuotientGroup.mk (Dynamics.sl2Geodesic (-t / 2) * g) := rfl
  rw [hsmul, hgHomeoSLQuot_mk, hgHomeoSLQuot_mk, mul_inv_rev, Dynamics.sl2Geodesic_inv, neg_div,
    neg_neg, flowOf_hgField_hgProj, flowOf_poincareGeodesicField_orbitMap]

private lemma exists_compact_open_inj_slQuot :
    ∃ U : Set SL(2, ℝ), IsOpen U ∧ (1 : SL(2, ℝ)) ∈ U ∧
      Measure.haar U ≠ 0 ∧ Measure.haar U ≠ (⊤ : ENNReal) ∧
      ∀ g : SL(2, ℝ), InjOn (QuotientGroup.mk : SL(2, ℝ) → SL(2, ℝ) ⧸ hgSLSubgroup)
        ((g * ·) '' U) := by
  obtain ⟨V, hV_open, h1V, hinj_V⟩ := inj_nbhd_discrete hgSLSubgroup
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : SL(2, ℝ))
  let U : Set SL(2, ℝ) := V ∩ interior K
  have hU_open : IsOpen U := hV_open.inter isOpen_interior
  have h1U : (1 : SL(2, ℝ)) ∈ U := ⟨h1V, mem_interior_iff_mem_nhds.mpr hK_nhds⟩
  have hU_pos : Measure.haar U ≠ 0 := (hU_open.measure_pos Measure.haar ⟨1, h1U⟩).ne'
  have hU_fin : Measure.haar U ≠ (⊤ : ENNReal) :=
    ((measure_mono (inter_subset_right.trans interior_subset)).trans_lt
      hK_comp.measure_lt_top).ne
  refine ⟨U, hU_open, h1U, hU_pos, hU_fin, fun g ↦ (hinj_V g).mono ?_⟩
  exact Set.image_mono Set.inter_subset_left

private lemma hgFundDomainExists :
    ∃ 𝓕 : Set SL(2, ℝ), MeasurableSet 𝓕 ∧
      IsFundamentalDomain hgSLSubgroup.op 𝓕 Measure.haar ∧
      Measure.haar 𝓕 ≠ 0 ∧ Measure.haar 𝓕 ≠ (⊤ : ENNReal) := by
  obtain ⟨U, hU_open, h1U, hU_pos, hU_fin, hinj_on⟩ := exists_compact_open_inj_slQuot
  have hcover_sl : hgCompactCoverSL ⊆ ⋃ g ∈ hgCompactCoverSL, (g * ·) '' U := fun g _ ↦
    mem_iUnion₂.mpr ⟨g, ‹_›, 1, h1U, mul_one g⟩
  obtain ⟨t_set, _, ht_fin, hcover⟩ := isCompact_hgCompactCoverSL.elim_finite_subcover_image
    (fun g _ ↦ isOpenMap_mul_left g _ hU_open) hcover_sl
  let t : Finset SL(2, ℝ) := ht_fin.toFinset
  have ht_ne : t.Nonempty := by
    by_contra h_emp
    rw [Finset.not_nonempty_iff_eq_empty] at h_emp
    have hx : hgCompactCoverSL.Nonempty := by
      have h1 : (QuotientGroup.mk 1 : SL(2, ℝ) ⧸ hgSLSubgroup) ∈
          QuotientGroup.mk '' hgCompactCoverSL := by
        rw [quotientMk_image_hgCompactCoverSL]; trivial
      obtain ⟨g, hg, _⟩ := h1
      exact ⟨g, hg⟩
    obtain ⟨g, hg⟩ := hx
    obtain ⟨g₀, hg₀t, _⟩ := mem_iUnion₂.mp (hcover hg)
    have hmem_t : g₀ ∈ t := ht_fin.mem_toFinset.mpr hg₀t
    rw [h_emp] at hmem_t
    exact Finset.notMem_empty g₀ hmem_t
  let n := t.card
  have hn : 0 < n := ht_ne.card_pos
  let e : Fin n ≃ t := t.equivFin.symm
  let gfn : Fin n → SL(2, ℝ) := fun i ↦ (e i : SL(2, ℝ))
  let O : Fin n → Set SL(2, ℝ) := fun i ↦ (gfn i * ·) '' U
  let V : Fin n → Set (SL(2, ℝ) ⧸ hgSLSubgroup) := fun i ↦ QuotientGroup.mk '' O i
  have hO_open : ∀ i, IsOpen (O i) := fun i ↦ isOpenMap_mul_left (gfn i) _ hU_open
  have hV_open : ∀ i, IsOpen (V i) := fun i ↦
    QuotientGroup.isOpenQuotientMap_mk.isOpenMap _ (hO_open i)
  have hV_cover : (⋃ i : Fin n, V i) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : x ∈ (QuotientGroup.mk '' hgCompactCoverSL : Set (SL(2, ℝ) ⧸ hgSLSubgroup)) := by
      rw [quotientMk_image_hgCompactCoverSL]; trivial
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨g₀, hg₀t, hg₀_mem⟩ := mem_iUnion₂.mp (hcover hg)
    let i : Fin n := t.equivFin ⟨g₀, ht_fin.mem_toFinset.mpr hg₀t⟩
    refine ⟨i, g, ?_, rfl⟩
    dsimp only [O, gfn, e, i]
    rw [Equiv.symm_apply_apply]
    exact hg₀_mem
  let A : Fin n → Set (SL(2, ℝ) ⧸ hgSLSubgroup) := fun i ↦ V i \ ⋃ j < i, V j
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    (hV_open i).measurableSet.diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hV_open j).measurableSet)
  have hA_disj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := fun i j hij ↦ by
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hij rfl
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hA_cover : (⋃ i : Fin n, A i) = Set.univ := by
    classical
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx : ∃ i : Fin n, x ∈ V i := mem_iUnion.mp (hV_cover.symm ▸ trivial)
    let P : ℕ → Prop := fun k ↦ ∃ hk : k < n, x ∈ V ⟨k, hk⟩
    have hP : ∃ k, P k := let ⟨i, hi⟩ := hx; ⟨i.1, i.2, hi⟩
    let i₀ := Nat.find hP
    obtain ⟨hi₀_lt, hi₀_mem⟩ := Nat.find_spec hP
    refine ⟨⟨i₀, hi₀_lt⟩, hi₀_mem, fun hmem ↦ ?_⟩
    obtain ⟨j, hj_lt, hj_mem⟩ := mem_iUnion₂.mp hmem
    exact Nat.find_min hP hj_lt ⟨j.2, hj_mem⟩
  let homeo : ∀ i : Fin n, O i ≃ₜ V i := fun i ↦
    { toFun := fun x ↦ ⟨QuotientGroup.mk x.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨y.2.choose, y.2.choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        let y : V i := ⟨QuotientGroup.mk x.1, x.1, x.2, rfl⟩
        exact hinj_on (gfn i) y.2.choose_spec.1 x.2 y.2.choose_spec.2
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec.2
      continuous_toFun :=
        (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        rw [continuous_def]
        intro W hW
        obtain ⟨W', hW'_open, hWW'⟩ := isOpen_induced_iff.mp hW
        have himg : ((fun y : V i ↦ (⟨y.2.choose, y.2.choose_spec.1⟩ : O i)) ⁻¹' W) =
            Subtype.val ⁻¹' (QuotientGroup.mk '' (O i ∩ W')) := by
          ext ⟨y, hy⟩
          simp only [mem_preimage, ← hWW']
          constructor
          · intro hW''
            exact ⟨hy.choose, ⟨hy.choose_spec.1, hW''⟩, hy.choose_spec.2⟩
          · rintro ⟨z, ⟨hzO, hzW⟩, hzy⟩
            have heq : hy.choose = z :=
              hinj_on (gfn i) hy.choose_spec.1 hzO (hy.choose_spec.2.trans hzy.symm)
            rwa [heq]
        rw [himg]
        exact (QuotientGroup.isOpenQuotientMap_mk.isOpenMap _
          ((hO_open i).inter hW'_open)).preimage continuous_subtype_val }
  let D : Fin n → Set SL(2, ℝ) := fun i ↦
    Subtype.val '' ((homeo i).symm '' ((Subtype.val : V i → SL(2, ℝ) ⧸ hgSLSubgroup) ⁻¹' A i))
  have hD_meas : ∀ i, MeasurableSet (D i) := fun i ↦ by
    have h1 : MeasurableSet ((Subtype.val : V i → SL(2, ℝ) ⧸ hgSLSubgroup) ⁻¹' A i) :=
      continuous_subtype_val.measurable (hA_meas i)
    have h2 : MeasurableSet ((homeo i).symm ''
        ((Subtype.val : V i → SL(2, ℝ) ⧸ hgSLSubgroup) ⁻¹' A i)) := by
      have himg : (homeo i).symm '' ((Subtype.val : V i → SL(2, ℝ) ⧸ hgSLSubgroup) ⁻¹' A i) =
          (homeo i) ⁻¹' ((Subtype.val : V i → SL(2, ℝ) ⧸ hgSLSubgroup) ⁻¹' A i) :=
        Equiv.image_symm_eq_preimage (homeo i).toEquiv _
      rw [himg]
      exact (homeo i).continuous.measurable h1
    exact ((hO_open i).isOpenEmbedding_subtypeVal.measurableEmbedding).measurableSet_image.mpr h2
  have hD_sub : ∀ i, D i ⊆ O i := by
    rintro i _ ⟨x, _, rfl⟩
    exact x.2
  have hD_quot : ∀ i (g : SL(2, ℝ)), g ∈ D i ↔ (g ∈ O i ∧ QuotientGroup.mk g ∈ A i) := by
    intro i g
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨((homeo i).symm y).2, ?_⟩
      have hmk : QuotientGroup.mk ((homeo i).symm y).1 = y.1 := by
        simpa [homeo] using congrArg Subtype.val ((homeo i).apply_symm_apply y)
      rwa [hmk]
    · rintro ⟨hgO, hgA⟩
      let y : V i := ⟨QuotientGroup.mk g, g, hgO, rfl⟩
      refine ⟨(homeo i).symm y, ⟨y, hgA, rfl⟩, ?_⟩
      exact congrArg Subtype.val ((homeo i).symm_apply_apply ⟨g, hgO⟩)
  let 𝓕 : Set SL(2, ℝ) := ⋃ i : Fin n, D i
  have h𝓕_meas : MeasurableSet 𝓕 := MeasurableSet.iUnion hD_meas
  have h_forall : ∀ g : SL(2, ℝ), ∃! γ : hgSLSubgroup.op, γ • g ∈ 𝓕 := fun g ↦ by
    have hx : (QuotientGroup.mk g : SL(2, ℝ) ⧸ hgSLSubgroup) ∈ ⋃ i : Fin n, A i :=
      hA_cover.symm ▸ trivial
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx
    obtain ⟨g₀, hg₀O, hg₀_eq⟩ := hi₀.1
    have hsame : (QuotientGroup.mk g₀ : SL(2, ℝ) ⧸ hgSLSubgroup) = QuotientGroup.mk g := hg₀_eq
    have hmem_k : g⁻¹ * g₀ ∈ hgSLSubgroup := QuotientGroup.eq.mp hsame.symm
    let γ₀ : hgSLSubgroup.op := ⟨MulOpposite.op (g⁻¹ * g₀), hmem_k⟩
    have hγ₀_smul : γ₀ • g = g₀ := by
      change g * (MulOpposite.op (g⁻¹ * g₀)).unop = g₀
      rw [MulOpposite.unop_op, mul_inv_cancel_left]
    have hg₀_D : g₀ ∈ D i₀ := (hD_quot i₀ g₀).mpr ⟨hg₀O, hg₀_eq ▸ hi₀⟩
    refine ⟨γ₀, mem_iUnion.mpr ⟨i₀, hγ₀_smul.symm ▸ hg₀_D⟩, fun γ hγ ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hγ
    have hj' := (hD_quot j (γ • g)).mp hj
    have hmk_eq : QuotientGroup.mk (γ • g) =
        (QuotientGroup.mk g : SL(2, ℝ) ⧸ hgSLSubgroup) := by
      change QuotientGroup.mk (g * γ.1.unop) = QuotientGroup.mk g
      exact QuotientGroup.eq.mpr (by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, Subgroup.inv_mem_iff]
        exact γ.2)
    rw [hmk_eq] at hj'
    have hji : j = i₀ := by
      by_contra hne
      exact (Set.disjoint_left.mp (hA_disj j i₀ hne)) hj'.2 hi₀
    subst hji
    have heq_pt : γ • g = g₀ := hinj_on (gfn j) hj'.1 hg₀O (hmk_eq.trans hg₀_eq.symm)
    have h_unop : γ.1.unop = g⁻¹ * g₀ := by
      have hsmul_eq : γ • g = g * γ.1.unop := rfl
      have hmul : g * γ.1.unop = g * (g⁻¹ * g₀) := by
        rw [← hsmul_eq, heq_pt, mul_inv_cancel_left]
      exact mul_left_cancel hmul
    exact Subtype.ext (MulOpposite.unop_injective h_unop)
  have h𝓕_fd : IsFundamentalDomain hgSLSubgroup.op 𝓕 Measure.haar :=
    ⟨h𝓕_meas.nullMeasurableSet, ae_of_all _ fun g ↦ (h_forall g).exists,
      fun {γ₁ γ₂} hne ↦ Disjoint.aedisjoint (Set.disjoint_left.mpr fun x ⟨g₁, hg₁, hx₁⟩
        ⟨g₂, hg₂, hx₂⟩ ↦ by
          have h1 : γ₁⁻¹ • x ∈ 𝓕 := by rw [← hx₁, inv_smul_smul]; exact hg₁
          have h2 : γ₂⁻¹ • x ∈ 𝓕 := by rw [← hx₂, inv_smul_smul]; exact hg₂
          exact hne (inv_injective ((h_forall x).unique h1 h2)))⟩
  have h𝓕_fin : Measure.haar 𝓕 ≠ (⊤ : ENNReal) := by
    have hsub : 𝓕 ⊆ ⋃ i : Fin n, O i := iUnion_mono hD_sub
    have hlt : (∑ i : Fin n, (Measure.haar : Measure SL(2, ℝ)) (O i)) < (⊤ : ENNReal) := by
      refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
      have hpre_O : O i = (fun x : SL(2, ℝ) ↦ (gfn i)⁻¹ * x) ⁻¹' U := by
        ext x
        simp only [O, mem_image, mem_preimage]
        exact ⟨fun ⟨y, hy, hxy⟩ ↦ by subst hxy; simpa using hy,
          fun hx ↦ ⟨(gfn i)⁻¹ * x, hx, mul_inv_cancel_left _ _⟩⟩
      have heq_m : (Measure.haar : Measure SL(2, ℝ)) (O i) = Measure.haar U := by
        rw [hpre_O, measure_preimage_mul]
      rw [heq_m]
      exact hU_fin.lt_top
    have hle_sum : (Measure.haar : Measure SL(2, ℝ)) (⋃ i : Fin n, O i) ≤
        ∑ i : Fin n, (Measure.haar : Measure SL(2, ℝ)) (O i) := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using
        measure_biUnion_finset_le (Finset.univ : Finset (Fin n)) O
    exact ((measure_mono hsub).trans hle_sum |>.trans_lt hlt).ne
  have h𝓕_pos : Measure.haar 𝓕 ≠ 0 := by
    intro hzero
    have hcover_all :
        (⋃ k : hgSLSubgroup, (fun g : SL(2, ℝ) ↦ g * (k : SL(2, ℝ))) ⁻¹' 𝓕) = Set.univ := by
      ext g
      simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
      obtain ⟨γ, hγ, -⟩ := h_forall g
      refine ⟨⟨γ.1.unop, γ.2⟩, ?_⟩
      exact hγ
    have _ : (Measure.haar : Measure SL(2, ℝ)).IsMulRightInvariant :=
      Dynamics.isMulRightInvariant_haar_slReal 2 Measure.haar
    have hpre_zero : ∀ k : hgSLSubgroup,
        Measure.haar ((fun g : SL(2, ℝ) ↦ g * (k : SL(2, ℝ))) ⁻¹' 𝓕) = 0 := fun k ↦ by
      rw [measure_preimage_mul_right, hzero]
    have huniv_zero : (Measure.haar : Measure SL(2, ℝ)) Set.univ = 0 := by
      refine le_antisymm ?_ bot_le
      calc (Measure.haar : Measure SL(2, ℝ)) Set.univ
          = Measure.haar
              (⋃ k : hgSLSubgroup, (fun g : SL(2, ℝ) ↦ g * (k : SL(2, ℝ))) ⁻¹' 𝓕) := by
            rw [hcover_all]
        _ ≤ ∑' k : hgSLSubgroup,
              Measure.haar ((fun g : SL(2, ℝ) ↦ g * (k : SL(2, ℝ))) ⁻¹' 𝓕) :=
            measure_iUnion_le _
        _ = 0 := by simp only [hpre_zero, tsum_zero]
    exact (isOpen_univ.measure_pos (Measure.haar : Measure SL(2, ℝ)) Set.univ_nonempty).ne'
      huniv_zero
  exact ⟨𝓕, h𝓕_meas, h𝓕_fd, h𝓕_pos, h𝓕_fin⟩

/-- Measurable fundamental domain in `SL(2, ℝ)` for the right action of `hgSLSubgroup`. -/
def hgFundDomain : Set SL(2, ℝ) := hgFundDomainExists.choose

theorem measurableSet_hgFundDomain : MeasurableSet hgFundDomain :=
  hgFundDomainExists.choose_spec.1

theorem isFundamentalDomain_hgFundDomain :
    IsFundamentalDomain hgSLSubgroup.op hgFundDomain Measure.haar :=
  hgFundDomainExists.choose_spec.2.1

theorem measure_haar_hgFundDomain_ne_zero : Measure.haar hgFundDomain ≠ 0 :=
  hgFundDomainExists.choose_spec.2.2.1

theorem measure_haar_hgFundDomain_ne_top : Measure.haar hgFundDomain ≠ (⊤ : ENNReal) :=
  hgFundDomainExists.choose_spec.2.2.2

/-- Normalized Haar-induced `SL(2, ℝ)`-invariant probability measure on `SL(2, ℝ) ⧸ hgSLSubgroup`.
-/
def hgQuotProbMeasure : Measure (SL(2, ℝ) ⧸ hgSLSubgroup) :=
  QuotientGroup.quotientProbMeasure hgSLSubgroup Measure.haar hgFundDomain

scoped instance instIsProbabilityMeasureHGQuotProbMeasure :
    IsProbabilityMeasure hgQuotProbMeasure :=
  QuotientGroup.isProbabilityMeasure_quotientProbMeasure
    measure_haar_hgFundDomain_ne_zero measure_haar_hgFundDomain_ne_top

/-- Normalized Liouville / Haar probability measure on `HadamardGutzwiller` induced from
`SL(2, ℝ) ⧸ hgSLSubgroup`. -/
def hgMeasure : Measure HadamardGutzwiller :=
  Measure.map hgHomeoSLQuot hgQuotProbMeasure

theorem isProbabilityMeasure_hgMeasure : IsProbabilityMeasure hgMeasure :=
  (Measure.isProbabilityMeasure_map_iff
    hgHomeoSLQuot.continuous.measurable.aemeasurable).mpr inferInstance

scoped instance instIsProbabilityMeasureHGMeasure : IsProbabilityMeasure hgMeasure :=
  isProbabilityMeasure_hgMeasure

theorem isOpenPosMeasure_hgMeasure : hgMeasure.IsOpenPosMeasure := by
  have _ : (Measure.haar : Measure SL(2, ℝ)).IsMulRightInvariant :=
    Dynamics.isMulRightInvariant_haar_slReal 2 Measure.haar
  have hopen_quot : hgQuotProbMeasure.IsOpenPosMeasure :=
    QuotientGroup.isOpenPosMeasure_quotientProbMeasure isFundamentalDomain_hgFundDomain
      measure_haar_hgFundDomain_ne_zero measure_haar_hgFundDomain_ne_top
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [hgMeasure, Measure.map_apply hgHomeoSLQuot.continuous.measurable hU.measurableSet]
  have hpre_open : IsOpen (hgHomeoSLQuot ⁻¹' U) := hU.preimage hgHomeoSLQuot.continuous
  obtain ⟨y, hy⟩ := hne
  have hpre_ne : (hgHomeoSLQuot ⁻¹' U).Nonempty := ⟨hgHomeoSLQuot.symm y, by simpa using hy⟩
  exact hopen_quot.open_pos _ hpre_open hpre_ne

scoped instance instIsOpenPosMeasureHGMeasure : hgMeasure.IsOpenPosMeasure :=
  isOpenPosMeasure_hgMeasure

private lemma innerRegularCompactLTTop_hgQuotProbMeasure :
    hgQuotProbMeasure.InnerRegularCompactLTTop := by
  have hν_eq : hgQuotProbMeasure = (Measure.haar hgFundDomain)⁻¹ •
      Measure.map (QuotientGroup.mk : SL(2, ℝ) → SL(2, ℝ) ⧸ hgSLSubgroup)
        ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) := by
    rw [hgQuotProbMeasure, QuotientGroup.quotientProbMeasure_of_ne_zero_ne_top
        measure_haar_hgFundDomain_ne_zero measure_haar_hgFundDomain_ne_top,
      QuotientGroup.quotientMeasure_def]
  have hzero := measure_haar_hgFundDomain_ne_zero
  have htop := measure_haar_hgFundDomain_ne_top
  refine ⟨fun {A} hA r hr ↦ ?_⟩
  have hA_meas : MeasurableSet A := hA.1
  have hA_pre : MeasurableSet (QuotientGroup.mk ⁻¹' A) := measurableSet_quotient.mp hA_meas
  have hpos_inv : (Measure.haar hgFundDomain)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr htop
  have hlt_inv : (Measure.haar hgFundDomain)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hzero
  have hr' : r * Measure.haar hgFundDomain <
      ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) (QuotientGroup.mk ⁻¹' A) := by
    rw [hν_eq, smul_apply, Measure.map_apply QuotientGroup.measurable_coe hA_meas,
      smul_eq_mul] at hr
    calc r * Measure.haar hgFundDomain
        < ((Measure.haar hgFundDomain)⁻¹ * ((Measure.haar : Measure SL(2, ℝ)).restrict
            hgFundDomain) (QuotientGroup.mk ⁻¹' A)) * Measure.haar hgFundDomain :=
          ENNReal.mul_lt_mul_left hzero htop hr
      _ = ((Measure.haar hgFundDomain)⁻¹ * Measure.haar hgFundDomain) *
            ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) (QuotientGroup.mk ⁻¹' A) := by
          ring
      _ = ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) (QuotientGroup.mk ⁻¹' A) := by
          rw [ENNReal.inv_mul_cancel hzero htop, one_mul]
  have hfin_pre : ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain)
      (QuotientGroup.mk ⁻¹' A) ≠ ⊤ :=
    ne_top_of_le_ne_top htop
      (by rw [Measure.restrict_apply hA_pre]; exact measure_mono inter_subset_right)
  obtain ⟨K, hK_sub, hK_comp, hK_gt⟩ := hA_pre.exists_lt_isCompact_of_ne_top
    (μ := (Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) hfin_pre hr'
  refine ⟨QuotientGroup.mk '' K, image_subset_iff.mpr hK_sub,
    hK_comp.image QuotientGroup.continuous_mk, ?_⟩
  have hle : ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) K ≤
      Measure.map (QuotientGroup.mk : SL(2, ℝ) → SL(2, ℝ) ⧸ hgSLSubgroup)
        ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) (QuotientGroup.mk '' K) :=
    (measure_mono (subset_preimage_image _ _)).trans
      (Measure.le_map_apply QuotientGroup.measurable_coe.aemeasurable _)
  rw [hν_eq, smul_apply, smul_eq_mul]
  calc r = r * (Measure.haar hgFundDomain * (Measure.haar hgFundDomain)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hzero htop, mul_one]
    _ = (r * Measure.haar hgFundDomain) * (Measure.haar hgFundDomain)⁻¹ := by ring
    _ < ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) K *
          (Measure.haar hgFundDomain)⁻¹ := ENNReal.mul_lt_mul_left hpos_inv hlt_inv hK_gt
    _ = (Measure.haar hgFundDomain)⁻¹ *
          ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) K := mul_comm _ _
    _ ≤ (Measure.haar hgFundDomain)⁻¹ *
          Measure.map (QuotientGroup.mk : SL(2, ℝ) → SL(2, ℝ) ⧸ hgSLSubgroup)
            ((Measure.haar : Measure SL(2, ℝ)).restrict hgFundDomain) (QuotientGroup.mk '' K) := by
        gcongr

/-- Measure preservation of the geodesic flow `TauCeti.flowOf hgField t` under `hgMeasure`. -/
theorem measurePreserving_flowOf_hgField (t : ℝ) :
    MeasurePreserving (TauCeti.flowOf hgField t) hgMeasure hgMeasure := by
  have _ : (Measure.haar : Measure SL(2, ℝ)).IsMulRightInvariant :=
    Dynamics.isMulRightInvariant_haar_slReal 2 Measure.haar
  have _ : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ hgSLSubgroup) hgQuotProbMeasure :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure isFundamentalDomain_hgFundDomain
  have hflow_cont : Continuous (TauCeti.flowOf hgField t) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hc : ContMDiffAt PoincareModel PoincareModel 1 (TauCeti.flowOf hgField t) x :=
      TauCeti.contMDiffAt_flowOf_comp le_rfl (contMDiff_hgField.of_le (by simp))
        contMDiffAt_const contMDiffAt_id (isCompleteVectorField_hgField.mem_flowDomain t x)
    exact hc.continuousAt
  refine ⟨hflow_cont.measurable, ?_⟩
  have hmp_sl : MeasurePreserving (Dynamics.sl2Geodesic (-t / 2) • ·)
      hgQuotProbMeasure hgQuotProbMeasure :=
    measurePreserving_smul (Dynamics.sl2Geodesic (-t / 2)) hgQuotProbMeasure
  have hcomm : TauCeti.flowOf hgField t ∘ hgHomeoSLQuot =
      hgHomeoSLQuot ∘ (Dynamics.sl2Geodesic (-t / 2) • ·) :=
    funext fun x ↦ (hgHomeoSLQuot_geodesic_smul t x).symm
  rw [hgMeasure, Measure.map_map hflow_cont.measurable hgHomeoSLQuot.continuous.measurable,
    hcomm, ← Measure.map_map hgHomeoSLQuot.continuous.measurable hmp_sl.measurable, hmp_sl.map_eq]

/-- Ergodicity of the geodesic flow `TauCeti.flowOf hgField` on `(HadamardGutzwiller, hgMeasure)`
via the planar `SL(2, ℝ)` Mautner phenomenon. -/
theorem isErgodicSemiflow_flowOf_hgField :
    MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf hgField) hgMeasure := by
  have _ : (Measure.haar : Measure SL(2, ℝ)).IsMulRightInvariant :=
    Dynamics.isMulRightInvariant_haar_slReal 2 Measure.haar
  have _ : SMulInvariantMeasure SL(2, ℝ) (SL(2, ℝ) ⧸ hgSLSubgroup) hgQuotProbMeasure :=
    QuotientGroup.smulInvariantMeasure_quotientProbMeasure isFundamentalDomain_hgFundDomain
  have _ : ErgodicSMul SL(2, ℝ) (SL(2, ℝ) ⧸ hgSLSubgroup) hgQuotProbMeasure :=
    QuotientGroup.ergodicSMul_quotientProbMeasure isFundamentalDomain_hgFundDomain
  have _ : hgQuotProbMeasure.InnerRegularCompactLTTop :=
    innerRegularCompactLTTop_hgQuotProbMeasure
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hinv
  let B : Set (SL(2, ℝ) ⧸ hgSLSubgroup) := hgHomeoSLQuot ⁻¹' A
  have hB : MeasurableSet B := hA.preimage hgHomeoSLQuot.continuous.measurable
  have hB_inv_pos : ((Dynamics.sl2Geodesic (-1 / 2) • ·) ⁻¹' B :
      Set (SL(2, ℝ) ⧸ hgSLSubgroup)) = B := by
    ext x
    change hgHomeoSLQuot (Dynamics.sl2Geodesic (-1 / 2) • x) ∈ A ↔ hgHomeoSLQuot x ∈ A
    rw [hgHomeoSLQuot_geodesic_smul]
    have h1 := Set.ext_iff.mp (hinv 1 zero_le_one) (hgHomeoSLQuot x)
    simpa using h1
  have hB_inv_neg : (((Dynamics.sl2Geodesic (-1 / 2))⁻¹ • ·) ⁻¹' B :
      Set (SL(2, ℝ) ⧸ hgSLSubgroup)) = B := by
    ext x
    change (Dynamics.sl2Geodesic (-1 / 2))⁻¹ • x ∈ B ↔ x ∈ B
    rw [← Set.ext_iff.mp hB_inv_pos ((Dynamics.sl2Geodesic (-1 / 2))⁻¹ • x)]
    change (Dynamics.sl2Geodesic (-1 / 2) • (Dynamics.sl2Geodesic (-1 / 2))⁻¹ • x ∈ B) ↔ x ∈ B
    rw [smul_inv_smul]
  let φ : Lp ℝ 2 hgQuotProbMeasure :=
    indicatorConstLp 2 hB (measure_ne_top _ _) (1 : ℝ)
  have hφ_geod : koopmanRep SL(2, ℝ) hgQuotProbMeasure ℝ ℝ (Dynamics.sl2Geodesic (-1 / 2)) φ =
      φ := by
    ext1
    refine (coeFn_koopmanRep (ν := hgQuotProbMeasure) (Dynamics.sl2Geodesic (-1 / 2)) φ).trans ?_
    have hae_ind : φ =ᵐ[hgQuotProbMeasure] B.indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hcomp_ind : (fun x ↦ φ ((Dynamics.sl2Geodesic (-1 / 2))⁻¹ • x)) =ᵐ[hgQuotProbMeasure]
        fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) ((Dynamics.sl2Geodesic (-1 / 2))⁻¹ • x) :=
      (measurePreserving_smul _ _).quasiMeasurePreserving.ae_eq_comp hae_ind
    have hswap : (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) ((Dynamics.sl2Geodesic (-1 / 2))⁻¹ • x))
        =ᵐ[hgQuotProbMeasure] B.indicator (fun _ ↦ (1 : ℝ)) := by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      change (((Dynamics.sl2Geodesic (-1 / 2))⁻¹ • ·) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) x =
        B.indicator (fun _ ↦ (1 : ℝ)) x
      rw [hB_inv_neg]
    exact hcomp_ind.trans (hswap.trans hae_ind.symm)
  have hφ_inv : φ ∈ (koopmanRep SL(2, ℝ) hgQuotProbMeasure ℝ ℝ).invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    exact Dynamics.sl2_apply_eq_self_of_sl2Geodesic_eq
      (isUnitary_koopmanRep SL(2, ℝ) hgQuotProbMeasure ℝ ℝ)
      (isJointlyContinuous_koopmanRep SL(2, ℝ) hgQuotProbMeasure ℝ ℝ)
      (by norm_num : (-1 / 2 : ℝ) ≠ 0) hφ_geod g
  obtain ⟨c, hc⟩ := ae_eq_const_of_mem_invariants_koopmanRep (ν := hgQuotProbMeasure) hφ_inv
  have hc_ind : B.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[hgQuotProbMeasure] const _ c :=
    indicatorConstLp_coeFn.symm.trans hc
  by_cases hB0 : hgQuotProbMeasure B = 0
  · left
    rwa [hgMeasure, Measure.map_apply hgHomeoSLQuot.continuous.measurable hA]
  · right
    have hc1 : c = 1 := by
      have hae' : ∀ᵐ x ∂hgQuotProbMeasure, B.indicator (fun _ ↦ (1 : ℝ)) x = c := hc_ind
      by_contra hne1
      apply hB0
      have hsub : B ⊆ {x | ¬ B.indicator (fun _ ↦ (1 : ℝ)) x = c} := fun x hx heq ↦
        hne1 (heq.symm.trans (Set.indicator_of_mem hx (fun _ ↦ (1 : ℝ))))
      exact measure_mono_null hsub (ae_iff.mp hae')
    rw [hc1] at hc_ind
    have hBc0 : hgQuotProbMeasure Bᶜ = 0 := by
      have hsub : Bᶜ ⊆ {x | ¬ B.indicator (fun _ ↦ (1 : ℝ)) x = 1} := fun x hx heq ↦
        one_ne_zero (heq.symm.trans (Set.indicator_of_notMem hx (fun _ ↦ (1 : ℝ))))
      exact measure_mono_null hsub (ae_iff.mp hc_ind)
    rwa [hgMeasure, Measure.map_apply hgHomeoSLQuot.continuous.measurable hA.compl]

end HomogeneousErgodicity

/-! ### 5. Smooth weak foliations and Section 8 joint witness -/

section WeakFoliationsAndWitness

local instance instIsManifoldHGPlus :
    IsManifold PoincareModel ((∞ : ℕ∞ω) + 1) HadamardGutzwiller :=
  IsManifold.of_le (n := ∞) (by simp)

private lemma hg_top_finrank :
    Module.finrank ℝ (ℂ × ℝ) = 2 + 1 := by
  have hc : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hr : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [Module.finrank_prod, hc, hr]

private lemma linearIndependent_hgPair (j : Fin 2) (x : HadamardGutzwiller) :
    LinearIndependent ℝ ![hgField x, ![hgUnstableField, hgStableField] j x] := by
  fin_cases j
  · exact linearIndependent_hgField_hgUnstableField x
  · exact linearIndependent_hgField_hgStableField x

/-- Smooth rank-two weak-unstable foliation on `HadamardGutzwiller` generated by
`(hgField, hgUnstableField)` via Proposition 7.1. -/
def hgWeakUnstableFoliation :
    TauCeti.Foliation PoincareModel (⊤ : ℕ∞)
      (⊤ : TopologicalSpace.Opens HadamardGutzwiller) 2 :=
  clfFoliation (U := (⊤ : TopologicalSpace.Opens HadamardGutzwiller)) (m := (∞ : ℕ∞ω)) (by simp)
    contMDiff_hgField isCompleteVectorField_hgField isCovariantLyapunovField_hgUnstableField
    isNondegenerateLyapunovExponentOn_hgUnstable contMDiff_hgUnstableField.contMDiffOn
    (fun x _ ↦ linearIndependent_hgPair 0 x)

/-- Smooth rank-two weak-stable foliation on `HadamardGutzwiller` generated by
`(hgField, hgStableField)` via Proposition 7.1. -/
def hgWeakStableFoliation :
    TauCeti.Foliation PoincareModel (⊤ : ℕ∞)
      (⊤ : TopologicalSpace.Opens HadamardGutzwiller) 2 :=
  clfFoliation (U := (⊤ : TopologicalSpace.Opens HadamardGutzwiller)) (m := (∞ : ℕ∞ω)) (by simp)
    contMDiff_hgField isCompleteVectorField_hgField isCovariantLyapunovField_hgStableField
    isNondegenerateLyapunovExponentOn_hgStable contMDiff_hgStableField.contMDiffOn
    (fun x _ ↦ linearIndependent_hgPair 1 x)

theorem hgWeakUnstableFoliation_distribution
    (x : (⊤ : TopologicalSpace.Opens HadamardGutzwiller)) :
    hgWeakUnstableFoliation.distribution x =
      Submodule.span ℝ (Set.range
        ![restrictVectorField (⊤ : TopologicalSpace.Opens HadamardGutzwiller) hgField x,
          restrictVectorField (⊤ : TopologicalSpace.Opens HadamardGutzwiller) hgUnstableField x]) :=
  clfFoliation_distribution (U := (⊤ : TopologicalSpace.Opens HadamardGutzwiller))
    (m := (∞ : ℕ∞ω)) (by simp) contMDiff_hgField isCompleteVectorField_hgField
    isCovariantLyapunovField_hgUnstableField isNondegenerateLyapunovExponentOn_hgUnstable
    contMDiff_hgUnstableField.contMDiffOn (fun x _ ↦ linearIndependent_hgPair 0 x) x

theorem hgWeakStableFoliation_distribution
    (x : (⊤ : TopologicalSpace.Opens HadamardGutzwiller)) :
    hgWeakStableFoliation.distribution x =
      Submodule.span ℝ (Set.range
        ![restrictVectorField (⊤ : TopologicalSpace.Opens HadamardGutzwiller) hgField x,
          restrictVectorField (⊤ : TopologicalSpace.Opens HadamardGutzwiller) hgStableField x]) :=
  clfFoliation_distribution (U := (⊤ : TopologicalSpace.Opens HadamardGutzwiller))
    (m := (∞ : ℕ∞ω)) (by simp) contMDiff_hgField isCompleteVectorField_hgField
    isCovariantLyapunovField_hgStableField isNondegenerateLyapunovExponentOn_hgStable
    contMDiff_hgStableField.contMDiffOn (fun x _ ↦ linearIndependent_hgPair 1 x) x

private lemma false_of_restrictVectorField_mem_span_pair
    {U : TopologicalSpace.Opens HadamardGutzwiller} {x₀ : U}
    {V₀ V₁ W : (x : HadamardGutzwiller) → TangentSpace PoincareModel x}
    (hmem : restrictVectorField U W x₀ ∈
      Submodule.span ℝ (Set.range ![restrictVectorField U V₀ x₀, restrictVectorField U V₁ x₀]))
    (h0 : inner ℝ (V₀ x₀.1) (W x₀.1) = 0)
    (h1 : inner ℝ (V₁ x₀.1) (W x₀.1) = 0)
    (hW_ne : ‖W x₀.1‖ ≠ 0) : False := by
  let eqv := TauCeti.Manifold.tangentSpaceOpenEquiv (I := PoincareModel) x₀
  have hrange : Set.range ![restrictVectorField U V₀ x₀, restrictVectorField U V₁ x₀] =
      {restrictVectorField U V₀ x₀, restrictVectorField U V₁ x₀} := by
    ext u
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [hrange, Submodule.mem_span_pair] at hmem
  obtain ⟨a, b, hab⟩ := hmem
  have hab' := congrArg eqv hab
  rw [map_add, map_smul, map_smul, restrictVectorField_apply, restrictVectorField_apply,
    restrictVectorField_apply, eqv.apply_symm_apply, eqv.apply_symm_apply,
    eqv.apply_symm_apply] at hab'
  have hin := congrArg (fun u ↦ inner ℝ u (W x₀.1)) hab'
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h0, h1,
    mul_zero, mul_zero, add_zero, real_inner_self_eq_norm_sq] at hin
  exact hW_ne (sq_eq_zero_iff.mp hin.symm)

/-- Complete joint witness for Section 8 of `arXiv:2301.12543v3` (`lyapunov.tex`, lines
1605–1676): Hadamard–Gutzwiller geodesic flow on the unit tangent bundle of the compact genus-2
commutator-paired regular-octagon hyperbolic surface `HyperbolicSurface 2`, simultaneously
realizing:
1. Genus-2 commutator-paired regular-octagon topological identification
   `CommPolygonQuotient 2 ≃ₜ HyperbolicSurface 2`, compact connectedness of
   `HadamardGutzwiller`, and 3-dimensional tangent fibers;
2. Smooth global CLFs `(hgField, hgUnstableField, hgStableField)` with exponents `(0, 1, -1)`
   and nondegenerate exponents `1` and `-1`, constant norms `(1, √2, √2)`, and pointwise PDEs
   `𝓛_F v_+ + v_+ = 0`, `𝓛_F v_- - v_- = 0` with constant `b = λ = ±1` everywhere;
3. Ergodic invariant probability measure `hgMeasure` positive on nonempty open sets;
4. Proposition 6.2 Rayleigh-quotient integrals (`1` and `-1`) and Hilbert–Schmidt upper bounds;
5. Proposition 7.1 weak foliations containing full trajectories, Propositions 7.2–7.3 converse
   identifications (`i₀ = 0` and `i₀ = 1`), and Section 7 `eq_foliation_ci` identity. -/
theorem hadamardGutzwiller_section8_joint_witness :
    Nonempty (CommPolygonQuotient 2 ≃ₜ HyperbolicSurface 2 le_rfl) ∧
    CompactSpace HadamardGutzwiller ∧
    ConnectedSpace HadamardGutzwiller ∧
    (∀ x : HadamardGutzwiller, ‖hgField x‖ = 1 ∧ ‖hgUnstableField x‖ = Real.sqrt 2 ∧
      ‖hgStableField x‖ = Real.sqrt 2) ∧
    IsCovariantLyapunovField PoincareModel hgField Set.univ hgField 0 ∧
    IsCovariantLyapunovField PoincareModel hgField Set.univ hgUnstableField 1 ∧
    IsCovariantLyapunovField PoincareModel hgField Set.univ hgStableField (-1) ∧
    IsNondegenerateLyapunovExponentOn PoincareModel hgField Set.univ 1 ∧
    IsNondegenerateLyapunovExponentOn PoincareModel hgField Set.univ (-1) ∧
    (∀ x : HadamardGutzwiller,
      HasFlowLieDerivAt PoincareModel hgField hgUnstableField x (-hgUnstableField x) ∧
      HasFlowLieDerivAt PoincareModel hgField hgStableField x (hgStableField x) ∧
      clfExponentField PoincareModel hgField hgUnstableField x = 1 ∧
      clfExponentField PoincareModel hgField hgStableField x = -1) ∧
    IsProbabilityMeasure hgMeasure ∧
    hgMeasure.IsOpenPosMeasure ∧
    MeasureTheory.IsErgodicSemiflow (TauCeti.flowOf hgField) hgMeasure ∧
    (1 = ⨍ x : HadamardGutzwiller,
      (metricLieDeriv PoincareModel hgField x (hgUnstableField x) (hgUnstableField x) /
        (2 * ‖hgUnstableField x‖ ^ 2)) ∂hgMeasure ∧
      -1 = ⨍ x : HadamardGutzwiller,
        (metricLieDeriv PoincareModel hgField x (hgStableField x) (hgStableField x) /
          (2 * ‖hgStableField x‖ ^ 2)) ∂hgMeasure) ∧
    (∃ i₀ : Fin 2, i₀ = 0 ∧
      ∀ x : (⊤ : TopologicalSpace.Opens HadamardGutzwiller),
        hgWeakUnstableFoliation.distribution x = Submodule.span ℝ (Set.range
          ![restrictVectorField (⊤ : TopologicalSpace.Opens HadamardGutzwiller) hgField x,
            restrictVectorField (⊤ : TopologicalSpace.Opens HadamardGutzwiller)
              (![hgUnstableField, hgStableField] i₀) x])) ∧
    (∃ i₀ : Fin 2, i₀ = 1 ∧
      ∀ x : (⊤ : TopologicalSpace.Opens HadamardGutzwiller),
        hgWeakStableFoliation.distribution x = Submodule.span ℝ (Set.range
          ![restrictVectorField (⊤ : TopologicalSpace.Opens HadamardGutzwiller) hgField x,
            restrictVectorField (⊤ : TopologicalSpace.Opens HadamardGutzwiller)
              (![hgUnstableField, hgStableField] i₀) x])) ∧
    (∀ x : HadamardGutzwiller, flowScalarLieDeriv hgField
      (fun _ ↦ Real.log |(Real.sqrt 2)⁻¹|) x =
      clfExponentField PoincareModel hgField hgUnstableField x - 1 ∧
      ⨍ y : HadamardGutzwiller,
        clfExponentField PoincareModel hgField hgUnstableField y ∂hgMeasure = 1) := by
  let U : TopologicalSpace.Opens HadamardGutzwiller := ⊤
  have hpde (x : HadamardGutzwiller) :
      HasFlowLieDerivAt PoincareModel hgField hgUnstableField x (-hgUnstableField x) ∧
      HasFlowLieDerivAt PoincareModel hgField hgStableField x (hgStableField x) ∧
      clfExponentField PoincareModel hgField hgUnstableField x = 1 ∧
      clfExponentField PoincareModel hgField hgStableField x = -1 := by
    have hu := hasFlowLieDerivAt_hgUnstableField x
    have hs := hasFlowLieDerivAt_hgStableField x
    refine ⟨by simpa [neg_smul] using hu, by simpa using hs, ?_, ?_⟩
    · exact (eq_clfExponentField_of_hasFlowLieDerivAt (b := fun _ ↦ (1 : ℝ)) contMDiff_hgField
        isCompleteVectorField_hgField isCovariantLyapunovField_hgUnstableField
        isNondegenerateLyapunovExponentOn_hgUnstable (mem_univ x)
        (by simpa [neg_smul] using hu)).symm
    · exact (eq_clfExponentField_of_hasFlowLieDerivAt (b := fun _ ↦ (-1 : ℝ)) contMDiff_hgField
        isCompleteVectorField_hgField isCovariantLyapunovField_hgStableField
        isNondegenerateLyapunovExponentOn_hgStable (mem_univ x)
        (by simpa [neg_smul] using hs)).symm
  have hq_u := prop_lyapunov_exponent_integral_of_compactSpace contMDiff_hgField
    measurePreserving_flowOf_hgField isErgodicSemiflow_flowOf_hgField
    (by simp : hgMeasure (univ : Set HadamardGutzwiller)ᶜ = 0)
    isCovariantLyapunovField_hgUnstableField isNondegenerateLyapunovExponentOn_hgUnstable
  have hq_s := prop_lyapunov_exponent_integral_of_compactSpace contMDiff_hgField
    measurePreserving_flowOf_hgField isErgodicSemiflow_flowOf_hgField
    (by simp : hgMeasure (univ : Set HadamardGutzwiller)ᶜ = 0)
    isCovariantLyapunovField_hgStableField isNondegenerateLyapunovExponentOn_hgStable
  have hnondeg : ∀ i : Fin 2,
      IsCovariantLyapunovField PoincareModel hgField (U : Set HadamardGutzwiller)
          (![hgUnstableField, hgStableField] i) (![1, -1] i) ∧
        IsNondegenerateLyapunovExponentOn PoincareModel hgField (U : Set HadamardGutzwiller)
          (![1, -1] i) := fun i ↦ by
    fin_cases i
    · exact ⟨isCovariantLyapunovField_hgUnstableField,
        isNondegenerateLyapunovExponentOn_hgUnstable⟩
    · exact ⟨isCovariantLyapunovField_hgStableField, isNondegenerateLyapunovExponentOn_hgStable⟩
  have hli : ∀ x ∈ (U : Set HadamardGutzwiller), LinearIndependent ℝ
      (Fin.cons (hgField x) (fun i : Fin 2 ↦ ![hgUnstableField, hgStableField] i x)) := by
    intro x _
    rw [show Fin.cons (hgField x) (fun i : Fin 2 ↦ ![hgUnstableField, hgStableField] i x) =
        ![hgField x, hgUnstableField x, hgStableField x] from funext fun i ↦ by
      fin_cases i <;> rfl]
    exact linearIndependent_hgFrame x
  have hconv_u : ∃ i₀ : Fin 2, i₀ = 0 ∧ ∀ x : U, hgWeakUnstableFoliation.distribution x =
      Submodule.span ℝ (Set.range ![restrictVectorField U hgField x,
        restrictVectorField U (![hgUnstableField, hgStableField] i₀) x]) := by
    obtain ⟨i₀, hi₀⟩ := prop_foliation_is_clf_foliation_of_compactSpace
      (μ := hgMeasure) ⟨hgProj poincareBase0, mem_univ _⟩ hgWeakUnstableFoliation hg_top_finrank
      contMDiff_hgField measurePreserving_flowOf_hgField isErgodicSemiflow_flowOf_hgField
      hnondeg hli (fun x t ↦ sameLeaf_clfFoliation_flowOf (U := U) (m := (∞ : ℕ∞ω)) (by simp)
        contMDiff_hgField isCompleteVectorField_hgField isCovariantLyapunovField_hgUnstableField
        isNondegenerateLyapunovExponentOn_hgUnstable contMDiff_hgUnstableField.contMDiffOn
        (fun x _ ↦ linearIndependent_hgPair 0 x) x t)
    refine ⟨i₀, ?_, hi₀⟩
    by_contra hne
    have hi1 : i₀ = 1 := by fin_cases i₀ <;> first | exact absurd rfl hne | rfl
    rw [hi1] at hi₀
    let x₀ : U := ⟨hgProj poincareBase0, mem_univ _⟩
    have hmem : restrictVectorField U hgUnstableField x₀ ∈
        Submodule.span ℝ (Set.range ![restrictVectorField U hgField x₀,
          restrictVectorField U (![hgUnstableField, hgStableField] 1) x₀]) := by
      rw [← hi₀ x₀, hgWeakUnstableFoliation_distribution]
      exact Submodule.subset_span ⟨1, rfl⟩
    have hframe := inner_hgFrame x₀.1
    exact false_of_restrictVectorField_mem_span_pair hmem hframe.2.2.2.1
      ((real_inner_comm _ _).trans hframe.2.2.2.2.2) (by
        rw [norm_hgUnstableField]; exact Real.sqrt_ne_zero'.mpr two_pos)
  have hconv_s : ∃ i₀ : Fin 2, i₀ = 1 ∧ ∀ x : U, hgWeakStableFoliation.distribution x =
      Submodule.span ℝ (Set.range ![restrictVectorField U hgField x,
        restrictVectorField U (![hgUnstableField, hgStableField] i₀) x]) := by
    obtain ⟨i₀, hi₀⟩ := prop_foliation_is_clf_foliation_of_compactSpace
      (μ := hgMeasure) ⟨hgProj poincareBase0, mem_univ _⟩ hgWeakStableFoliation hg_top_finrank
      contMDiff_hgField measurePreserving_flowOf_hgField isErgodicSemiflow_flowOf_hgField
      hnondeg hli (fun x t ↦ sameLeaf_clfFoliation_flowOf (U := U) (m := (∞ : ℕ∞ω)) (by simp)
        contMDiff_hgField isCompleteVectorField_hgField isCovariantLyapunovField_hgStableField
        isNondegenerateLyapunovExponentOn_hgStable contMDiff_hgStableField.contMDiffOn
        (fun x _ ↦ linearIndependent_hgPair 1 x) x t)
    refine ⟨i₀, ?_, hi₀⟩
    by_contra hne
    have hi0 : i₀ = 0 := by fin_cases i₀ <;> first | exact absurd rfl hne | rfl
    rw [hi0] at hi₀
    let x₀ : U := ⟨hgProj poincareBase0, mem_univ _⟩
    have hmem : restrictVectorField U hgStableField x₀ ∈
        Submodule.span ℝ (Set.range ![restrictVectorField U hgField x₀,
          restrictVectorField U (![hgUnstableField, hgStableField] 0) x₀]) := by
      rw [← hi₀ x₀, hgWeakStableFoliation_distribution]
      exact Submodule.subset_span ⟨1, rfl⟩
    have hframe := inner_hgFrame x₀.1
    exact false_of_restrictVectorField_mem_span_pair hmem hframe.2.2.2.2.1
      hframe.2.2.2.2.2 (by rw [norm_hgStableField]; exact Real.sqrt_ne_zero'.mpr two_pos)
  have hci : ∀ x : HadamardGutzwiller, flowScalarLieDeriv hgField
      (fun y ↦ Real.log |(Real.sqrt 2)⁻¹|) x =
      clfExponentField PoincareModel hgField hgUnstableField x - 1 ∧
      ⨍ y : HadamardGutzwiller,
        clfExponentField PoincareModel hgField hgUnstableField y ∂hgMeasure = 1 := by
    have hci_full := eq_foliation_ci_of_hasFlowLieDerivAt contMDiff_hgField
      isCompleteVectorField_hgField measurePreserving_flowOf_hgField
      isErgodicSemiflow_flowOf_hgField (by simp : hgMeasure (univ : Set HadamardGutzwiller)ᶜ = 0)
      isCovariantLyapunovField_hgUnstableField isNondegenerateLyapunovExponentOn_hgUnstable
      (c := fun _ ↦ (Real.sqrt 2)⁻¹) (β := fun _ ↦ (1 : ℝ))
      (fun x _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
          norm_hgUnstableField, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)])
      (fun x _ ↦ by
        have hg := hasFlowLieDerivAt_smul_gauge (b := fun _ ↦ (1 : ℝ))
          (a := fun _ ↦ (Real.sqrt 2)⁻¹)
          (by simpa only [neg_one_smul] using (hpde x).1)
          (hasFlowScalarLieDerivAt_iff.mpr (hasDerivAt_const (0 : ℝ) (Real.sqrt 2)⁻¹))
          (inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos))
        have h0 : flowScalarLieDeriv hgField
            (fun _ ↦ Real.log |(Real.sqrt 2)⁻¹|) x = 0 := by
          rw [flowScalarLieDeriv_apply]; simp
        simpa only [h0, sub_zero, neg_one_smul] using hg)
    have hlog_int : Integrable (fun x : HadamardGutzwiller ↦ Real.log ‖hgUnstableField x‖)
        hgMeasure := by
      simp_rw [norm_hgUnstableField]
      exact integrable_const _
    have hL_int : Integrable (flowScalarLieDeriv hgField
        (fun x : HadamardGutzwiller ↦ Real.log ‖hgUnstableField x‖)) hgMeasure := by
      have h0 : flowScalarLieDeriv hgField
          (fun x : HadamardGutzwiller ↦ Real.log ‖hgUnstableField x‖) = 0 := by
        funext x; rw [flowScalarLieDeriv_apply]; simp [norm_hgUnstableField]
      exact h0 ▸ integrable_zero _ _ _
    have havg := (hci_full.2.2.2.2 (integrable_const _) hlog_int hL_int).2.2.1
    exact fun x ↦ ⟨hci_full.2.1 x (mem_univ x), havg⟩
  exact ⟨⟨commPolygonQuotientHomeomorphHyperbolicSurface 2 le_rfl⟩,
    inferInstance, inferInstance,
    fun x ↦ ⟨norm_hgField x, norm_hgUnstableField x, norm_hgStableField x⟩,
    isCovariantLyapunovField_hgField,
    isCovariantLyapunovField_hgUnstableField,
    isCovariantLyapunovField_hgStableField,
    isNondegenerateLyapunovExponentOn_hgUnstable,
    isNondegenerateLyapunovExponentOn_hgStable,
    hpde, isProbabilityMeasure_hgMeasure, isOpenPosMeasure_hgMeasure,
    isErgodicSemiflow_flowOf_hgField, ⟨hq_u.2.2.1, hq_s.2.2.1⟩,
    hconv_u, hconv_s, hci⟩

end WeakFoliationsAndWitness

end Papers.arxiv_2301_12543

