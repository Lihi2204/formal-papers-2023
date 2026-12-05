module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhirayr Avetisyan, Abigail Brauer,
   Oderico-Benjamin Buran, Jimmy Morentin, Tianyi Wang, "Invariant Geometric Structures on
   Almost Abelian Lie Groups", arXiv:2308.09203, https://arxiv.org/abs/2308.09203. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Maps.OpenQuotient
public import Mathlib.Topology.Maps.Strict.Group
public import Papers.arxiv_2308_09203.NonexistenceKahler
public import Papers.arxiv_2308_09203.QuotientDescent
public import TauCeti.AlgebraicTopology.UniversalCover.Group
public import TauCeti.Geometry.Manifold.Instances.UniversalCover

import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Functor
import TauCeti.Geometry.Lie.Tangent.RestrictScalars
import TauCeti.Geometry.Lie.UniversalCover
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Monoid
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Quotient

/-!
# Generalization to Connected Complex Almost Abelian Lie Groups

Formalization under standard Lean axioms of Section 5 of `arXiv:2308.09203v1`
(`project_B-AMS.tex`, lines 806–890): right-invariant quotient descent, universal-cover presentation
and Lie-algebra equivalence for connected complex Lie groups, nonexistence of invariant Kähler
metrics on connected complex Lie groups with complex almost Abelian Lie algebra or covered by
`SimpConnAlmostAbelian ℵ`, sharp characterization on `SimpConnAlmostAbelian ℵ ⧸ Γ`, and concrete
non-vacuous quotient witnesses (`Heisenberg`, `Aff(1, ℂ)`, and Abelian torus).
-/

public section

open Bundle Function Manifold Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff Manifold Topology TauCeti.ComplexManifold

noncomputable section

namespace Papers.arxiv_2308_09203

/-! ### 1. Right-invariant quotient descent and `SimpConnAlmostAbelian ℵ ⧸ Γ` -/

section RightInvariantQuotient

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℂ, E) ∞ G]

/-- Every right-`G`-invariant Hermitian metric is right-`Γ`-invariant for any `Γ : Subgroup G`. -/
theorem isRightSubgroupInvariant_of_isRightInvariant (Γ : Subgroup G)
    {h' : HermitianMetric E G} (hh' : h'.IsRightInvariant) :
    h'.IsRightSubgroupInvariant Γ := by
  rw [HermitianMetric.isRightSubgroupInvariant_iff]
  exact fun γ _ ↦ HermitianMetric.isRightInvariant_iff.mp hh' γ

variable [IsTopologicalGroup G] (Γ : Subgroup G) [DiscreteTopology Γ] [Γ.Normal]

/-- Equivariance of `pullbackQuotientHermitianMetric Γ` under right translations. -/
theorem mpullback_mulRight_pullbackQuotientHermitianMetric (h : HermitianMetric E (G ⧸ Γ))
    (g : G) :
    (pullbackQuotientHermitianMetric Γ h).mpullback (· * g) (isLocalDiffeomorph_mulRight g) =
      pullbackQuotientHermitianMetric Γ
        (h.mpullback (· * QuotientGroup.mk (s := Γ) g)
          (isLocalDiffeomorph_mulRight (QuotientGroup.mk (s := Γ) g))) := by
  have heq : (QuotientGroup.mk (s := Γ)) ∘ (· * g) =
      (· * QuotientGroup.mk (s := Γ) g) ∘ (QuotientGroup.mk (s := Γ)) :=
    funext fun p ↦ QuotientGroup.mk_mul Γ p g
  rw [pullbackQuotientHermitianMetric_def, pullbackQuotientHermitianMetric_def,
    HermitianMetric.mpullback_mpullback, HermitianMetric.mpullback_mpullback]
  exact HermitianMetric.mpullback_congr heq _ _ h

/-- Pullback `q_Γ^* h` is right-`G`-invariant iff `h` is right-`(G ⧸ Γ)`-invariant. -/
theorem isRightInvariant_pullbackQuotientHermitianMetric_iff (h : HermitianMetric E (G ⧸ Γ)) :
    (pullbackQuotientHermitianMetric Γ h).IsRightInvariant ↔ h.IsRightInvariant := by
  rw [HermitianMetric.isRightInvariant_iff, HermitianMetric.isRightInvariant_iff]
  refine ⟨fun hR q ↦ ?_, fun hR g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply pullbackQuotientHermitianMetric_injective Γ
    rw [← mpullback_mulRight_pullbackQuotientHermitianMetric, hR g]
  · rw [mpullback_mulRight_pullbackQuotientHermitianMetric, hR (QuotientGroup.mk (s := Γ) g)]

/-- Descent `descendHermitianMetric Γ h' hh'` is right-invariant iff `h'` is right-invariant. -/
theorem isRightInvariant_descendHermitianMetric_iff (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) :
    (descendHermitianMetric Γ h' hh').IsRightInvariant ↔ h'.IsRightInvariant := by
  rw [← isRightInvariant_pullbackQuotientHermitianMetric_iff Γ,
    pullbackQuotient_descendHermitianMetric]

/-- Bi-invariance and Kähler compatibility under `descendHermitianMetric`. -/
theorem isLeftAndRightInvariant_descendHermitianMetric_iff (h' : HermitianMetric E G)
    (hh' : h'.IsRightSubgroupInvariant Γ) :
    ((descendHermitianMetric Γ h' hh').IsLeftInvariant ∧
        (descendHermitianMetric Γ h' hh').IsRightInvariant ∧
        (descendHermitianMetric Γ h' hh').IsKahler) ↔
      (h'.IsLeftInvariant ∧ h'.IsRightInvariant ∧ h'.IsKahler) := by
  rw [isLeftInvariant_descendHermitianMetric_iff, isRightInvariant_descendHermitianMetric_iff,
    isKahler_descendHermitianMetric_iff]

/-- Equivalence between right-invariant Hermitian metrics on `G ⧸ Γ` and `G`. -/
def rightInvariantHermitianMetricQuotientEquiv :
    {h : HermitianMetric E (G ⧸ Γ) // h.IsRightInvariant} ≃
      {h' : HermitianMetric E G // h'.IsRightInvariant} where
  toFun h := ⟨pullbackQuotientHermitianMetric Γ h.1,
    (isRightInvariant_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2⟩
  invFun h' := ⟨descendHermitianMetric Γ h'.1
      (isRightSubgroupInvariant_of_isRightInvariant Γ h'.2),
    (isRightInvariant_descendHermitianMetric_iff Γ h'.1 _).mpr h'.2⟩
  left_inv h := Subtype.ext (descendHermitianMetric_pullbackQuotient Γ h.1)
  right_inv h' := Subtype.ext (pullbackQuotient_descendHermitianMetric Γ h'.1 _)

/-- Equivalence between right-invariant Kähler metrics on `G ⧸ Γ` and `G`. -/
def rightInvariantKahlerMetricQuotientEquiv :
    {h : HermitianMetric E (G ⧸ Γ) // h.IsRightInvariant ∧ h.IsKahler} ≃
      {h' : HermitianMetric E G // h'.IsRightInvariant ∧ h'.IsKahler} where
  toFun h := ⟨pullbackQuotientHermitianMetric Γ h.1,
    (isRightInvariant_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2.1,
    (isKahler_pullbackQuotientHermitianMetric_iff Γ h.1).mpr h.2.2⟩
  invFun h' := ⟨descendHermitianMetric Γ h'.1
      (isRightSubgroupInvariant_of_isRightInvariant Γ h'.2.1),
    (isRightInvariant_descendHermitianMetric_iff Γ h'.1 _).mpr h'.2.1,
    (isKahler_descendHermitianMetric_iff Γ h'.1 _).mpr h'.2.2⟩
  left_inv h := Subtype.ext (descendHermitianMetric_pullbackQuotient Γ h.1)
  right_inv h' := Subtype.ext (pullbackQuotient_descendHermitianMetric Γ h'.1 _)

end RightInvariantQuotient

section SimpConnAlmostAbelianQuotient

/-- A discrete subgroup `Γ` of `SimpConnAlmostAbelian ℵ` is normal iff it is central. -/
theorem discrete_normal_iff_le_center_simpConnAlmostAbelian (ℵ : MultFunc)
    (Γ : Subgroup (SimpConnAlmostAbelian ℵ)) [DiscreteTopology Γ] :
    Γ.Normal ↔ Γ ≤ Subgroup.center (SimpConnAlmostAbelian ℵ) :=
  discrete_normal_iff_le_center Γ

/-- Proposition 5.3 Part 2 (`project_B-AMS.tex`, lines 872–889): `SimpConnAlmostAbelian ℵ ⧸ Γ`
admits no left-invariant Kähler metric when `IsAlmostAbelianMult ℵ`. -/
theorem not_exists_isLeftInvariant_isKahler_quotient {ℵ : MultFunc}
    (hℵ : IsAlmostAbelianMult ℵ) (Γ : Subgroup (SimpConnAlmostAbelian ℵ))
    [DiscreteTopology Γ] [Γ.Normal] :
    ¬ ∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ ⧸ Γ),
      h.IsLeftInvariant ∧ h.IsKahler := by
  rintro ⟨h, hL, hk⟩
  exact not_exists_isLeftInvariant_isKahler hℵ ⟨pullbackQuotientHermitianMetric Γ h,
    (isLeftInvariant_pullbackQuotientHermitianMetric_iff Γ h).mpr hL,
    (isKahler_pullbackQuotientHermitianMetric_iff Γ h).mpr hk⟩

/-- Right-invariant Proposition 5.3 Part 2 on `SimpConnAlmostAbelian ℵ ⧸ Γ`. -/
theorem not_exists_isRightInvariant_isKahler_quotient {ℵ : MultFunc}
    (hℵ : IsAlmostAbelianMult ℵ) (Γ : Subgroup (SimpConnAlmostAbelian ℵ))
    [DiscreteTopology Γ] [Γ.Normal] :
    ¬ ∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ ⧸ Γ),
      h.IsRightInvariant ∧ h.IsKahler := by
  rintro ⟨h, hR, hk⟩
  exact not_exists_isRightInvariant_isKahler hℵ ⟨pullbackQuotientHermitianMetric Γ h,
    (isRightInvariant_pullbackQuotientHermitianMetric_iff Γ h).mpr hR,
    (isKahler_pullbackQuotientHermitianMetric_iff Γ h).mpr hk⟩

private theorem exists_biinvariant_isKahler_of_not_isAlmostAbelianMult {ℵ : MultFunc}
    (hn : ¬ IsAlmostAbelianMult ℵ) :
    ∃ h' : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ),
      h'.IsLeftInvariant ∧ h'.IsRightInvariant ∧ h'.IsKahler := by
  classical
  have hj : jordanMatrix ℵ = 0 := not_ne_iff.mp (mt isAlmostAbelianMult_iff.mpr hn)
  exact ⟨hermitianMetricOfConstPosDef ℵ Matrix.PosDef.one,
    isLeftInvariant_hermitianMetricOfConstPosDef ℵ Matrix.PosDef.one,
    isRightInvariant_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero hj Matrix.PosDef.one,
    isKahler_hermitianMetricOfConstPosDef_of_jordanMatrix_eq_zero hj Matrix.PosDef.one⟩

/-- Sharp left-invariant characterization on `SimpConnAlmostAbelian ℵ ⧸ Γ`. -/
theorem exists_isLeftInvariant_isKahler_quotient_iff (ℵ : MultFunc)
    (Γ : Subgroup (SimpConnAlmostAbelian ℵ)) [DiscreteTopology Γ] [Γ.Normal] :
    (∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ ⧸ Γ),
      h.IsLeftInvariant ∧ h.IsKahler) ↔ ¬ IsAlmostAbelianMult ℵ := by
  refine ⟨fun hex hℵ ↦ not_exists_isLeftInvariant_isKahler_quotient hℵ Γ hex, fun hn ↦ ?_⟩
  obtain ⟨h', hL, _, hk⟩ := exists_biinvariant_isKahler_of_not_isAlmostAbelianMult hn
  exact ⟨descendHermitianMetric Γ h' (isRightSubgroupInvariant_of_isLeftInvariant Γ hL),
    (isLeftInvariant_descendHermitianMetric_iff Γ h' _).mpr hL,
    (isKahler_descendHermitianMetric_iff Γ h' _).mpr hk⟩

/-- Sharp right-invariant characterization on `SimpConnAlmostAbelian ℵ ⧸ Γ`. -/
theorem exists_isRightInvariant_isKahler_quotient_iff (ℵ : MultFunc)
    (Γ : Subgroup (SimpConnAlmostAbelian ℵ)) [DiscreteTopology Γ] [Γ.Normal] :
    (∃ h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ ⧸ Γ),
      h.IsRightInvariant ∧ h.IsKahler) ↔ ¬ IsAlmostAbelianMult ℵ := by
  refine ⟨fun hex hℵ ↦ not_exists_isRightInvariant_isKahler_quotient hℵ Γ hex, fun hn ↦ ?_⟩
  obtain ⟨h', _, hR, hk⟩ := exists_biinvariant_isKahler_of_not_isAlmostAbelianMult hn
  exact ⟨descendHermitianMetric Γ h' (isRightSubgroupInvariant_of_isRightInvariant Γ hR),
    (isRightInvariant_descendHermitianMetric_iff Γ h' _).mpr hR,
    (isKahler_descendHermitianMetric_iff Γ h' _).mpr hk⟩

/-- Explicit classification of left-invariant Hermitian metrics on any connected quotient
`SimpConnAlmostAbelian ℵ ⧸ Γ` by constant positive-definite Hermitian matrices
(`project_B-AMS.tex`, Abstract and Section 5). -/
def leftInvariantHermitianMetricQuotientEquivPosDef (ℵ : MultFunc)
    (Γ : Subgroup (SimpConnAlmostAbelian ℵ)) [DiscreteTopology Γ] [Γ.Normal] :
    {h : HermitianMetric ((Fin (multDim ℵ) → ℂ) × ℂ) (SimpConnAlmostAbelian ℵ ⧸ Γ) //
      h.IsLeftInvariant} ≃
      {H : Matrix (FrameIdx ℵ) (FrameIdx ℵ) ℂ // H.PosDef} :=
  (leftInvariantHermitianMetricQuotientEquivOfConnected Γ).trans
    (leftInvariantHermitianMetricEquivPosDef ℵ)

end SimpConnAlmostAbelianQuotient

/-! ### 2. Universal cover presentation, Lie algebra equivalence, and connected groups -/

private theorem isStrictMap_of_isCoveringMap {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [ConnectedSpace H]
    (p : G →ₜ* H) (hp : IsCoveringMap p) : IsStrictMap (p : G →* H) := by
  rw [MonoidHom.isStrictMap_iff_isOpenQuotientMap_rangeRestrict]
  have hsurj : Function.Surjective (p : G →* H) := hp.surjective
  let Φ : (p : G →* H).range ≃ₜ H :=
    (Homeomorph.setCongr (congrArg SetLike.coe (MonoidHom.range_eq_top.mpr hsurj))).trans
      (Homeomorph.Set.univ H)
  have hcomp : Φ ∘ (p : G →* H).rangeRestrict = p := rfl
  exact (Φ.comp_isOpenQuotientMap_iff).mp (hcomp ▸ hp.isOpenQuotientMap hsurj)

section UniversalCoverTopological

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [ConnectedSpace G]
  [LocallyPathConnectedSpace G] [TauCeti.SemilocallySimplyConnectedSpace G]

/-- Surjectivity of `TauCeti.UniversalCover.projHom`. -/
theorem surjective_universalCoverProjHom :
    Function.Surjective
      (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →ₜ* G) :=
  TauCeti.UniversalCover.isCoveringMap_projHom.surjective

/-- `TauCeti.UniversalCover.projHom` is an open quotient map. -/
theorem isOpenQuotientMap_universalCoverProjHom :
    IsOpenQuotientMap
      (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →ₜ* G) :=
  TauCeti.UniversalCover.isCoveringMap_projHom.isOpenQuotientMap surjective_universalCoverProjHom

/-- `TauCeti.UniversalCover.projHom` is a strict topological group homomorphism. -/
theorem isStrictMap_universalCoverProjHom :
    IsStrictMap
      (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G) :=
  isStrictMap_of_isCoveringMap _ TauCeti.UniversalCover.isCoveringMap_projHom

/-- Topological group isomorphism `(UniversalCover (1 : G) ⧸ ker projHom) ≃ₜ* G`. -/
def universalCoverQuotientContinuousMulEquiv :
    (TauCeti.UniversalCover (1 : G) ⧸
      (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G).ker) ≃ₜ*
      G :=
  ContinuousMulEquiv.quotientKerEquivOfSurjective
    (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G)
    isStrictMap_universalCoverProjHom surjective_universalCoverProjHom

@[simp]
theorem universalCoverQuotientContinuousMulEquiv_apply_mk (x : TauCeti.UniversalCover (1 : G)) :
    universalCoverQuotientContinuousMulEquiv (G := G) (QuotientGroup.mk x) = x.proj := by
  rw [universalCoverQuotientContinuousMulEquiv,
    ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk, MonoidHom.coe_ofClass,
    TauCeti.UniversalCover.coe_projHom]

@[simp]
theorem universalCoverQuotientContinuousMulEquiv_symm_apply (x : TauCeti.UniversalCover (1 : G)) :
    (universalCoverQuotientContinuousMulEquiv (G := G)).symm x.proj = QuotientGroup.mk x := by
  rw [← universalCoverQuotientContinuousMulEquiv_apply_mk (G := G) x,
    ContinuousMulEquiv.symm_apply_apply]

/-- Uniqueness of the simply connected covering group (`project_B-AMS.tex`, line 808). -/
theorem unique_simplyConnected_coveringGroup {E' : Type*} [Group E'] [TopologicalSpace E']
    [IsTopologicalGroup E'] [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E']
    (p : E' →ₜ* G) (hp : IsCoveringMap p) :
    ∃ e : E' ≃ₜ* TauCeti.UniversalCover (1 : G),
      TauCeti.UniversalCover.projHom.comp (e : E' →ₜ* TauCeti.UniversalCover (1 : G)) = p ∧
      (∀ f : E' →ₜ* TauCeti.UniversalCover (1 : G),
        TauCeti.UniversalCover.projHom.comp f = p → f = e) ∧
      Nonempty ((E' ⧸ (p : E' →* G).ker) ≃ₜ* G) :=
  ⟨hp.continuousMulEquivUniversalCover, hp.projHom_comp_continuousMulEquivUniversalCover,
    hp.continuousMulEquivUniversalCover_unique,
    ⟨ContinuousMulEquiv.quotientKerEquivOfSurjective (p : E' →* G)
      (isStrictMap_of_isCoveringMap p hp) hp.surjective⟩⟩

end UniversalCoverTopological

section UniversalCoverManifold

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [IsTopologicalGroup G]
  [LieGroup 𝓘(ℂ, E) ∞ G] [ConnectedSpace G]
  [LocallyPathConnectedSpace G] [TauCeti.SemilocallySimplyConnectedSpace G]

/-- Complex biholomorphism `(UniversalCover (1 : G) ⧸ ker projHom) ≃ₘ⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ G`. -/
def universalCoverQuotientDiffeomorph :
    Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E)
      (TauCeti.UniversalCover (1 : G) ⧸
        (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G).ker)
      G ∞ where
  toEquiv := (universalCoverQuotientContinuousMulEquiv (G := G)).toEquiv
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ⇑(universalCoverQuotientContinuousMulEquiv (G := G))
    rw [Subgroup.contMDiff_quotient_iff (I := 𝓘(ℂ, E)) (n := ∞) _ le_rfl,
      show (⇑(universalCoverQuotientContinuousMulEquiv (G := G)) ∘ QuotientGroup.mk) =
        TauCeti.UniversalCover.proj from
        funext (universalCoverQuotientContinuousMulEquiv_apply_mk (G := G))]
    exact TauCeti.UniversalCover.contMDiff_proj (1 : G)
  contMDiff_invFun := by
    have hsurj : Function.Surjective (TauCeti.UniversalCover.proj (x₀ := (1 : G))) := by
      simpa only [← TauCeti.UniversalCover.coe_projHom] using
        surjective_universalCoverProjHom (G := G)
    change ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      ⇑(universalCoverQuotientContinuousMulEquiv (G := G)).symm
    rw [← (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ∞)
      (1 : G)).contMDiff_comp_iff hsurj le_rfl,
      show (⇑(universalCoverQuotientContinuousMulEquiv (G := G)).symm ∘
        TauCeti.UniversalCover.proj) = QuotientGroup.mk from
        funext (universalCoverQuotientContinuousMulEquiv_symm_apply (G := G))]
    exact (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, E)) (n := ∞) _).contMDiff

@[simp]
theorem universalCoverQuotientDiffeomorph_apply
    (q : TauCeti.UniversalCover (1 : G) ⧸
      (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G).ker) :
    universalCoverQuotientDiffeomorph (E := E) (G := G) q =
      universalCoverQuotientContinuousMulEquiv (G := G) q := by rfl

@[simp]
theorem universalCoverQuotientDiffeomorph_symm_apply (g : G) :
    (universalCoverQuotientDiffeomorph (E := E) (G := G)).symm g =
      (universalCoverQuotientContinuousMulEquiv (G := G)).symm g := by rfl

theorem universalCoverQuotientDiffeomorph_apply_mk (x : TauCeti.UniversalCover (1 : G)) :
    universalCoverQuotientDiffeomorph (E := E) (G := G) (QuotientGroup.mk x) = x.proj :=
  universalCoverQuotientContinuousMulEquiv_apply_mk x

theorem universalCoverQuotientDiffeomorph_symm_apply_proj (x : TauCeti.UniversalCover (1 : G)) :
    (universalCoverQuotientDiffeomorph (E := E) (G := G)).symm x.proj = QuotientGroup.mk x :=
  universalCoverQuotientContinuousMulEquiv_symm_apply x

end UniversalCoverManifold

section UniversalCoverLieAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem coe_projHom_monoidHom (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ((TauCeti.UniversalCover.projHom (G := G) :
      TauCeti.UniversalCover (1 : G) →* G) : TauCeti.UniversalCover (1 : G) → G) =
      TauCeti.UniversalCover.proj := by
  ext x; simp only [MonoidHom.coe_ofClass, TauCeti.UniversalCover.coe_projHom]

private theorem restrictScalars_symm_lie {L : Type*} [LieRing L] (x y : L) :
    (RestrictScalars.addEquiv ℝ ℂ L).symm ⁅x, y⁆ =
      ⁅(RestrictScalars.addEquiv ℝ ℂ L).symm x, (RestrictScalars.addEquiv ℝ ℂ L).symm y⁆ := by
  apply (RestrictScalars.addEquiv ℝ ℂ L).injective
  rw [RestrictScalars.addEquiv_lie, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

/-- Real Lie algebra isomorphism induced by `TauCeti.UniversalCover.projHom`. -/
def realGroupLieAlgebraEquivProjHom {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace G] [ChartedSpace E G] [Group G] [IsTopologicalGroup G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [LocallyPathConnectedSpace G]
    [TauCeti.SemilocallySimplyConnectedSpace G] :
    GroupLieAlgebra 𝓘(ℝ, E) (TauCeti.UniversalCover (1 : G)) ≃ₗ⁅ℝ⁆
      GroupLieAlgebra 𝓘(ℝ, E) G :=
  let p : TauCeti.UniversalCover (1 : G) →* G :=
    (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G)
  have hcoe : (p : TauCeti.UniversalCover (1 : G) → G) = TauCeti.UniversalCover.proj :=
    coe_projHom_monoidHom G
  let φ : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (TauCeti.UniversalCover (1 : G)) G :=
    { toMonoidHom := p
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ⇑p
        rw [hcoe]; exact TauCeti.UniversalCover.contMDiff_proj (1 : G) }
  let hloc := TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (n := ∞) (1 : G) 1
  let e : GroupLieAlgebra 𝓘(ℝ, E) (TauCeti.UniversalCover (1 : G)) ≃L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, E) G := hloc.mfderivToContinuousLinearEquiv (by simp)
  { e.toLinearEquiv with
    map_lie' := by
      intro X Y
      have he : ∀ Z, e Z = p.groupLieAlgebraMap 𝓘(ℝ, E) 𝓘(ℝ, E) Z := fun Z ↦ by
        rw [MonoidHom.groupLieAlgebraMap_apply, mfderiv_congr hcoe]
        exact DFunLike.congr_fun (hloc.mfderivToContinuousLinearEquiv_coe (by simp)) Z
      change e ⁅X, Y⁆ = ⁅e X, e Y⁆
      rw [he ⁅X, Y⁆, he X, he Y]
      exact φ.groupLieAlgebraMap_lie X Y }

@[simp]
theorem realGroupLieAlgebraEquivProjHom_apply {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [IsTopologicalGroup G] [LieGroup 𝓘(ℝ, E) ∞ G] [LocallyPathConnectedSpace G]
    [TauCeti.SemilocallySimplyConnectedSpace G]
    (X : GroupLieAlgebra 𝓘(ℝ, E) (TauCeti.UniversalCover (1 : G))) :
    realGroupLieAlgebraEquivProjHom (E := E) (G := G) X =
      (TauCeti.UniversalCover.projHom (G := G) :
        TauCeti.UniversalCover (1 : G) →* G).groupLieAlgebraMap 𝓘(ℝ, E) 𝓘(ℝ, E) X := by
  let hloc := TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (n := ∞) (1 : G) 1
  rw [MonoidHom.groupLieAlgebraMap_apply, mfderiv_congr (coe_projHom_monoidHom G)]
  exact DFunLike.congr_fun (hloc.mfderivToContinuousLinearEquiv_coe (by simp)) X

section ComplexUniversalCoverLie

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [IsTopologicalGroup G]
  [LieGroup 𝓘(ℂ, E) ∞ G] [LocallyPathConnectedSpace G]
  [TauCeti.SemilocallySimplyConnectedSpace G]

/-- Complex Lie algebra isomorphism induced by `TauCeti.UniversalCover.projHom`. -/
def complexGroupLieAlgebraEquivProjHom :
    GroupLieAlgebra 𝓘(ℂ, E) (TauCeti.UniversalCover (1 : G)) ≃ₗ⁅ℂ⁆
      GroupLieAlgebra 𝓘(ℂ, E) G :=
  let hloc := TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ∞) (1 : G) 1
  let e : GroupLieAlgebra 𝓘(ℂ, E) (TauCeti.UniversalCover (1 : G)) ≃L[ℂ]
      GroupLieAlgebra 𝓘(ℂ, E) G := hloc.mfderivToContinuousLinearEquiv (by simp)
  { e.toLinearEquiv with
    map_lie' := by
      intro X Y
      let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
      let _ : LieGroup 𝓘(ℝ, E) ∞ (TauCeti.UniversalCover (1 : G)) :=
        LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
      let p : TauCeti.UniversalCover (1 : G) →* G :=
        (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G)
      have hcoe : (p : TauCeti.UniversalCover (1 : G) → G) = TauCeti.UniversalCover.proj :=
        coe_projHom_monoidHom G
      have hmd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) p 1 := by
        rw [hcoe]
        exact (TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℂ, E)) (n := ∞)
          (1 : G)).mdifferentiable (by simp) 1
      let φR : ContMDiffMonoidMorphism 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (TauCeti.UniversalCover (1 : G)) G :=
        { toMonoidHom := p
          contMDiff_toFun := by
            change ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ⇑p
            rw [hcoe]; exact TauCeti.UniversalCover.contMDiff_proj (I := 𝓘(ℝ, E)) (n := ∞) (1 : G) }
      have he : ∀ Z, e Z = p.groupLieAlgebraMap 𝓘(ℂ, E) 𝓘(ℂ, E) Z := fun Z ↦ by
        rw [MonoidHom.groupLieAlgebraMap_apply, mfderiv_congr hcoe]
        exact DFunLike.congr_fun (hloc.mfderivToContinuousLinearEquiv_coe (by simp)) Z
      have hφR : ∀ u v, p.groupLieAlgebraMap 𝓘(ℝ, E) 𝓘(ℝ, E) ⁅u, v⁆ =
          ⁅p.groupLieAlgebraMap 𝓘(ℝ, E) 𝓘(ℝ, E) u,
            p.groupLieAlgebraMap 𝓘(ℝ, E) 𝓘(ℝ, E) v⁆ := φR.groupLieAlgebraMap_lie
      change e ⁅X, Y⁆ = ⁅e X, e Y⁆
      rw [he ⁅X, Y⁆, he X, he Y]
      apply (RestrictScalars.addEquiv ℝ ℂ (GroupLieAlgebra 𝓘(ℂ, E) G)).symm.injective
      apply EquivLike.injective (TauCeti.Lie.restrictScalarsLieEquiv ℝ (A := ℂ) (E := E) (G := G))
      rw [TauCeti.Lie.restrictScalarsLieEquiv_groupLieAlgebraMap ℝ p hmd ⁅X, Y⁆,
        restrictScalars_symm_lie, LieEquiv.map_lie, hφR,
        ← TauCeti.Lie.restrictScalarsLieEquiv_groupLieAlgebraMap ℝ p hmd X,
        ← TauCeti.Lie.restrictScalarsLieEquiv_groupLieAlgebraMap ℝ p hmd Y,
        ← LieEquiv.map_lie, ← restrictScalars_symm_lie] }

@[simp]
theorem complexGroupLieAlgebraEquivProjHom_apply
    (X : GroupLieAlgebra 𝓘(ℂ, E) (TauCeti.UniversalCover (1 : G))) :
    complexGroupLieAlgebraEquivProjHom (E := E) (G := G) X =
      (TauCeti.UniversalCover.projHom (G := G) :
        TauCeti.UniversalCover (1 : G) →* G).groupLieAlgebraMap 𝓘(ℂ, E) 𝓘(ℂ, E) X := by
  let hloc := TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ∞) (1 : G) 1
  rw [MonoidHom.groupLieAlgebraMap_apply, mfderiv_congr (coe_projHom_monoidHom G)]
  exact DFunLike.congr_fun (hloc.mfderivToContinuousLinearEquiv_coe (by simp)) X

private theorem isComplexAlmostAbelianLieAlgebra_of_lieEquiv {𝔤₁ 𝔤₂ : Type*} [LieRing 𝔤₁]
    [LieAlgebra ℂ 𝔤₁] [LieRing 𝔤₂] [LieAlgebra ℂ 𝔤₂] (e : 𝔤₁ ≃ₗ⁅ℂ⁆ 𝔤₂)
    (h : IsComplexAlmostAbelianLieAlgebra 𝔤₁) : IsComplexAlmostAbelianLieAlgebra 𝔤₂ := by
  rw [isComplexAlmostAbelianLieAlgebra_iff] at h ⊢
  rcases h with ⟨hnab, I₁, hI₁, hdim⟩
  refine ⟨fun hab₂ ↦ hnab ⟨fun x y ↦ e.injective ?_⟩, ?_⟩
  · change e ⁅x, y⁆ = e 0; rw [LieEquiv.map_lie, map_zero]; exact hab₂.trivial _ _
  · let I₂ : LieIdeal ℂ 𝔤₂ :=
      { toSubmodule := I₁.toSubmodule.map (e : 𝔤₁ →ₗ[ℂ] 𝔤₂)
        lie_mem := by
          rintro z _ ⟨x, hx, rfl⟩
          exact ⟨⁅e.symm z, x⁆, I₁.lie_mem hx, by
            change e ⁅e.symm z, x⁆ = ⁅z, e x⁆; rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply]⟩ }
    refine ⟨I₂, ⟨fun ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ ↦ Subtype.ext ?_⟩, ?_⟩
    · change ⁅e x, e y⁆ = 0; rw [← LieEquiv.map_lie, ← map_zero e]
      exact congrArg (fun z ↦ e z) (congrArg Subtype.val (hI₁.trivial ⟨x, hx⟩ ⟨y, hy⟩))
    · rw [← (Submodule.Quotient.equiv I₁.toSubmodule I₂.toSubmodule
        e.toLinearEquiv rfl).finrank_eq, hdim]

/-- Transport of `IsComplexAlmostAbelianLieAlgebra` across a `ℂ`-Lie algebra isomorphism. -/
theorem isComplexAlmostAbelianLieAlgebra_iff_of_lieEquiv {𝔤₁ 𝔤₂ : Type*} [LieRing 𝔤₁]
    [LieAlgebra ℂ 𝔤₁] [LieRing 𝔤₂] [LieAlgebra ℂ 𝔤₂] (e : 𝔤₁ ≃ₗ⁅ℂ⁆ 𝔤₂) :
    IsComplexAlmostAbelianLieAlgebra 𝔤₁ ↔ IsComplexAlmostAbelianLieAlgebra 𝔤₂ :=
  ⟨isComplexAlmostAbelianLieAlgebra_of_lieEquiv e,
    isComplexAlmostAbelianLieAlgebra_of_lieEquiv e.symm⟩

/-- `GroupLieAlgebra 𝓘(ℂ, E) (UniversalCover (1 : G))` is complex almost Abelian iff `G`'s is. -/
theorem isComplexAlmostAbelianLieAlgebra_universalCover_iff :
    IsComplexAlmostAbelianLieAlgebra (GroupLieAlgebra 𝓘(ℂ, E) (TauCeti.UniversalCover (1 : G))) ↔
      IsComplexAlmostAbelianLieAlgebra (GroupLieAlgebra 𝓘(ℂ, E) G) :=
  isComplexAlmostAbelianLieAlgebra_iff_of_lieEquiv
    (complexGroupLieAlgebraEquivProjHom (E := E) (G := G))

end ComplexUniversalCoverLie

universe u v in
/-- Universal-cover presentation (`project_B-AMS.tex`, line 808): every connected complex Lie
group `G` is topologically isomorphic and biholomorphic to `G' ⧸ Γ` for a simply connected complex
Lie group `G'` with the same complex Lie algebra and a discrete central subgroup `Γ`. -/
theorem exists_simplyConnected_quotient_of_connected {E : Type u} {G : Type v}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    [ConnectedSpace G] :
    ∃ (G' : Type v) (_ : TopologicalSpace G') (_ : ChartedSpace E G') (_ : Group G')
      (_ : IsTopologicalGroup G') (_ : LieGroup 𝓘(ℂ, E) ∞ G') (_ : SimplyConnectedSpace G')
      (Γ : Subgroup G') (_ : DiscreteTopology Γ) (_ : Γ.Normal),
      Γ ≤ Subgroup.center G' ∧ Nonempty (G' ⧸ Γ ≃ₜ* G) ∧
      Nonempty (Diffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) (G' ⧸ Γ) G ∞) ∧
      Nonempty (GroupLieAlgebra 𝓘(ℂ, E) G' ≃ₗ⁅ℂ⁆ GroupLieAlgebra 𝓘(ℂ, E) G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ∞
  let _ : LocallyPathConnectedSpace G :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ, E) G
  let _ : TauCeti.SemilocallySimplyConnectedSpace G :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ, E) G
  refine ⟨TauCeti.UniversalCover (1 : G), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G).ker,
    inferInstance, inferInstance, TauCeti.UniversalCover.ker_projHom_le_center,
    ⟨universalCoverQuotientContinuousMulEquiv (G := G)⟩,
    ⟨universalCoverQuotientDiffeomorph (E := E) (G := G)⟩,
    ⟨complexGroupLieAlgebraEquivProjHom (E := E) (G := G)⟩⟩

end UniversalCoverLieAlgebra

section UniversalCoverPullbackAndGeneral

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section MonoidHomPullback

variable {E₁ E₂ G₁ G₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [TopologicalSpace G₁] [ChartedSpace E₁ G₁] [Group G₁] [LieGroup 𝓘(ℂ, E₁) ∞ G₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [TopologicalSpace G₂] [ChartedSpace E₂ G₂] [Group G₂] [LieGroup 𝓘(ℂ, E₂) ∞ G₂]

/-- Pullback along a surjective local biholomorphic homomorphism preserves left-invariance. -/
theorem isLeftInvariant_mpullback_of_monoidHom (p : G₁ →* G₂)
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ∞ p) (hsurj : Function.Surjective p)
    (h : HermitianMetric E₂ G₂) : (h.mpullback p hp).IsLeftInvariant ↔ h.IsLeftInvariant := by
  rw [HermitianMetric.isLeftInvariant_iff, HermitianMetric.isLeftInvariant_iff]
  have hinj := HermitianMetric.mpullback_injective_of_surjective hp hsurj
  have hcomm : ∀ g : G₁, (h.mpullback p hp).mpullback (g * ·) (isLocalDiffeomorph_mulLeft g) =
      (h.mpullback (p g * ·) (isLocalDiffeomorph_mulLeft (p g))).mpullback p hp := fun g ↦ by
    rw [HermitianMetric.mpullback_mpullback, HermitianMetric.mpullback_mpullback]
    exact HermitianMetric.mpullback_congr (funext fun x ↦ map_mul p g x) _ _ h
  refine ⟨fun hL y ↦ ?_, fun hL g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hsurj y; apply hinj; rw [← hcomm g, hL g]
  · rw [hcomm g, hL (p g)]

/-- Pullback along a surjective local biholomorphic homomorphism preserves right-invariance. -/
theorem isRightInvariant_mpullback_of_monoidHom (p : G₁ →* G₂)
    (hp : IsLocalDiffeomorph 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ∞ p) (hsurj : Function.Surjective p)
    (h : HermitianMetric E₂ G₂) : (h.mpullback p hp).IsRightInvariant ↔ h.IsRightInvariant := by
  rw [HermitianMetric.isRightInvariant_iff, HermitianMetric.isRightInvariant_iff]
  have hinj := HermitianMetric.mpullback_injective_of_surjective hp hsurj
  have hcomm : ∀ g : G₁, (h.mpullback p hp).mpullback (· * g) (isLocalDiffeomorph_mulRight g) =
      (h.mpullback (· * p g) (isLocalDiffeomorph_mulRight (p g))).mpullback p hp := fun g ↦ by
    rw [HermitianMetric.mpullback_mpullback, HermitianMetric.mpullback_mpullback]
    exact HermitianMetric.mpullback_congr (funext fun x ↦ map_mul p x g) _ _ h
  refine ⟨fun hR y ↦ ?_, fun hR g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := hsurj y; apply hinj; rw [← hcomm g, hR g]
  · rw [hcomm g, hR (p g)]

end MonoidHomPullback

section UniversalCoverPullback

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℂ, E) ∞ G] [LocallyPathConnectedSpace G]
  [TauCeti.SemilocallySimplyConnectedSpace G]

omit [LieGroup 𝓘(ℂ, E) ∞ G] in
private theorem isLocalDiffeomorph_projHom [IsTopologicalGroup G] :
    IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
      (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G) := by
  rw [coe_projHom_monoidHom G]
  exact TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ∞) (1 : G)

/-- Pullback of a Hermitian metric `h` on `G` along `TauCeti.UniversalCover.projHom`. -/
def pullbackUniversalCoverHermitianMetric (h : HermitianMetric E G) :
    HermitianMetric E (TauCeti.UniversalCover (1 : G)) :=
  h.mpullback TauCeti.UniversalCover.proj
    (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ∞) (1 : G))

theorem pullbackUniversalCoverHermitianMetric_def (h : HermitianMetric E G) :
    pullbackUniversalCoverHermitianMetric h =
      h.mpullback TauCeti.UniversalCover.proj
        (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ∞) (1 : G)) := by
  rfl

@[simp, grind =]
theorem pullbackUniversalCoverHermitianMetric_eval (h : HermitianMetric E G)
    (x : TauCeti.UniversalCover (1 : G)) (u w : TangentSpace 𝓘(ℝ, E) x) :
    (pullbackUniversalCoverHermitianMetric h).eval x u w =
      h.eval x.proj (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) TauCeti.UniversalCover.proj x u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) TauCeti.UniversalCover.proj x w) := by
  rw [pullbackUniversalCoverHermitianMetric_def, HermitianMetric.mpullback_eval]

variable [IsTopologicalGroup G] [ConnectedSpace G]

/-- Compatibility between `pullbackUniversalCoverHermitianMetric` and quotient pullback. -/
theorem pullbackUniversalCoverHermitianMetric_eq_pullbackQuotient (h : HermitianMetric E G) :
    pullbackUniversalCoverHermitianMetric h =
      pullbackQuotientHermitianMetric
        (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G).ker
        (h.mpullback (universalCoverQuotientDiffeomorph (E := E) (G := G))
          (universalCoverQuotientDiffeomorph (E := E) (G := G)).isLocalDiffeomorph) := by
  rw [pullbackUniversalCoverHermitianMetric_def, pullbackQuotientHermitianMetric_def,
    HermitianMetric.mpullback_mpullback]
  exact HermitianMetric.mpullback_congr
    (funext (universalCoverQuotientDiffeomorph_apply_mk (E := E) (G := G))).symm _ _ h

/-- Pullback to `UniversalCover (1 : G)` is right-`(ker projHom)`-invariant. -/
theorem isRightSubgroupInvariant_pullbackUniversalCoverHermitianMetric
    (h : HermitianMetric E G) :
    (pullbackUniversalCoverHermitianMetric h).IsRightSubgroupInvariant
      (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G).ker := by
  rw [pullbackUniversalCoverHermitianMetric_eq_pullbackQuotient]
  exact isRightSubgroupInvariant_pullbackQuotientHermitianMetric _ _

theorem isLeftInvariant_pullbackUniversalCoverHermitianMetric_iff (h : HermitianMetric E G) :
    (pullbackUniversalCoverHermitianMetric h).IsLeftInvariant ↔ h.IsLeftInvariant := by
  rw [pullbackUniversalCoverHermitianMetric_def,
    HermitianMetric.mpullback_congr (coe_projHom_monoidHom G).symm _ isLocalDiffeomorph_projHom]
  exact isLeftInvariant_mpullback_of_monoidHom
    (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G)
    isLocalDiffeomorph_projHom
    (by simpa [MonoidHom.coe_ofClass] using surjective_universalCoverProjHom (G := G)) h

theorem isRightInvariant_pullbackUniversalCoverHermitianMetric_iff (h : HermitianMetric E G) :
    (pullbackUniversalCoverHermitianMetric h).IsRightInvariant ↔ h.IsRightInvariant := by
  rw [pullbackUniversalCoverHermitianMetric_def,
    HermitianMetric.mpullback_congr (coe_projHom_monoidHom G).symm _ isLocalDiffeomorph_projHom]
  exact isRightInvariant_mpullback_of_monoidHom
    (TauCeti.UniversalCover.projHom (G := G) : TauCeti.UniversalCover (1 : G) →* G)
    isLocalDiffeomorph_projHom
    (by simpa [MonoidHom.coe_ofClass] using surjective_universalCoverProjHom (G := G)) h

theorem isKahler_pullbackUniversalCoverHermitianMetric_iff (h : HermitianMetric E G) :
    (pullbackUniversalCoverHermitianMetric h).IsKahler ↔ h.IsKahler := by
  rw [pullbackUniversalCoverHermitianMetric_def,
    HermitianMetric.isKahler_iff_isKahler_fundamentalForm,
    HermitianMetric.isKahler_iff_isKahler_fundamentalForm,
    HermitianMetric.fundamentalForm_mpullback]
  exact IsLocalDiffeomorph.isKahler_mpullback_iff
    (TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℂ, E)) (n := ∞) (1 : G))
    (by simpa only [← TauCeti.UniversalCover.coe_projHom] using
      surjective_universalCoverProjHom (G := G))

end UniversalCoverPullback

/-- Generalization of Theorem 1.1 (`project_B-AMS.tex`, Section 5): any complex Lie group `G`
whose complex Lie algebra is complex almost Abelian admits no left-invariant Kähler metric. -/
theorem not_exists_isLeftInvariant_isKahler_of_isComplexAlmostAbelian
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    (hG : IsComplexAlmostAbelianLieAlgebra (GroupLieAlgebra 𝓘(ℂ, E) G)) :
    ¬ ∃ h : HermitianMetric E G, h.IsLeftInvariant ∧ h.IsKahler := by
  rintro ⟨h, hL, hk⟩
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  exact (isComplexAlmostAbelianLieAlgebra_iff.mp hG).1
    (isLieAbelian_complexGroupLieAlgebra_of_isLeftInvariant_isKahler hL hk)

/-- Right-invariant generalization to any complex Lie group whose complex Lie algebra is complex
almost Abelian. -/
theorem not_exists_isRightInvariant_isKahler_of_isComplexAlmostAbelian
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    (hG : IsComplexAlmostAbelianLieAlgebra (GroupLieAlgebra 𝓘(ℂ, E) G)) :
    ¬ ∃ h : HermitianMetric E G, h.IsRightInvariant ∧ h.IsKahler := by
  rintro ⟨h, hR, hk⟩
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  exact not_exists_isLeftInvariant_isKahler_of_isComplexAlmostAbelian hG
    ⟨h.mpullback (Inv.inv : G → G) isLocalDiffeomorph_inv,
      hR.isLeftInvariant_mpullback_inv, hk.mpullback (Inv.inv : G → G) isLocalDiffeomorph_inv⟩

private theorem isLocalDiffeomorph_real_of_isCoveringMap
    {E₀ E G' G : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G'] [ChartedSpace E₀ G'] [Group G'] [LieGroup 𝓘(ℂ, E₀) ∞ G']
    [SimplyConnectedSpace G']
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    (p : G' →ₜ* G) (hp : IsCoveringMap p) :
    let _ : LieGroup 𝓘(ℝ, E₀) ∞ G' := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
    let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
    IsLocalDiffeomorph 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ p := by
  let _ : IsTopologicalGroup G' := topologicalGroup_of_lieGroup 𝓘(ℂ, E₀) ∞
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ∞
  let _ : LocallyPathConnectedSpace G' :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ, E₀) G'
  let _ : LocallyPathConnectedSpace G :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℂ, E) G
  let _ : TauCeti.SemilocallySimplyConnectedSpace G :=
    ModelWithCorners.semilocallySimplyConnectedSpace 𝓘(ℂ, E) G
  let _ : LieGroup 𝓘(ℝ, E₀) ∞ G' := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  let _ : LieGroup 𝓘(ℝ, E) ∞ (TauCeti.UniversalCover (1 : G)) :=
    LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  let e : G' ≃ₜ* TauCeti.UniversalCover (1 : G) := hp.continuousMulEquivUniversalCover
  let eDiff : G' ≃ₘ⟮𝓘(ℝ, E₀), 𝓘(ℝ, E)⟯ TauCeti.UniversalCover (1 : G) :=
    { toEquiv := e.toEquiv
      contMDiff_toFun := TauCeti.Lie.contMDiff_of_continuous_monoidHom
        (e : G' →ₜ* TauCeti.UniversalCover (1 : G)) e.continuous
      contMDiff_invFun := TauCeti.Lie.contMDiff_of_continuous_monoidHom
        (e.symm : TauCeti.UniversalCover (1 : G) →ₜ* G') e.symm.continuous }
  have hcomp : (p : G' → G) = TauCeti.UniversalCover.proj ∘ eDiff := funext fun x ↦ by
    change p x = (e x).proj; rw [← TauCeti.UniversalCover.coe_projHom]
    exact (hp.continuousMulEquivUniversalCover_apply_proj x).symm
  rw [hcomp]
  exact fun x ↦ (eDiff.isLocalDiffeomorph x).comp
    (hg := TauCeti.UniversalCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (n := ∞) (1 : G) _)

/-- Any holomorphic covering homomorphism from a simply connected finite-dimensional complex Lie
group `G'` to a finite-dimensional complex Lie group `G` is a local biholomorphism. -/
theorem isLocalDiffeomorph_of_isCoveringMap_contMDiff
    {E₀ E G' G : Type*} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G'] [ChartedSpace E₀ G'] [Group G'] [LieGroup 𝓘(ℂ, E₀) ∞ G']
    [SimplyConnectedSpace G']
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    (p : G' →ₜ* G) (hp : IsCoveringMap p) (hp_smooth : ContMDiff 𝓘(ℂ, E₀) 𝓘(ℂ, E) ∞ p) :
    IsLocalDiffeomorph 𝓘(ℂ, E₀) 𝓘(ℂ, E) ∞ p := by
  let _ : LieGroup 𝓘(ℝ, E₀) ∞ G' := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  let _ : FiniteDimensional ℂ E₀ := Module.Finite.right ℝ ℂ E₀
  let _ : FiniteDimensional ℂ E := Module.Finite.right ℝ ℂ E
  have hp_real : IsLocalDiffeomorph 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ p :=
    isLocalDiffeomorph_real_of_isCoveringMap p hp
  have hdimR : Module.finrank ℝ E₀ = Module.finrank ℝ E :=
    ((hp_real 1).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  have hdimC : Module.finrank ℂ E₀ = Module.finrank ℂ E := by
    have h0 := (Module.finrank_mul_finrank ℝ ℂ E₀).symm
    have h1 := (Module.finrank_mul_finrank ℝ ℂ E).symm
    rw [Complex.finrank_real_complex] at h0 h1; omega
  refine isLocalDiffeomorph_iff.mpr fun x ↦
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hp_smooth.contMDiffOn isOpen_univ
      (mem_univ x) BoundarylessManifold.isInteriorPoint (by simp) (fun v₁ v₂ hv ↦ ?_) hdimC
  have hmd : MDifferentiableAt 𝓘(ℂ, E₀) 𝓘(ℂ, E) p x := (hp_smooth.mdifferentiable (by simp)) x
  have hrs₁ := hmd.mfderiv_restrictScalarsSelf_apply ℝ
    ((RestrictScalars.addEquiv ℝ ℂ (TangentSpace 𝓘(ℂ, E₀) x)).symm v₁)
  have hrs₂ := hmd.mfderiv_restrictScalarsSelf_apply ℝ
    ((RestrictScalars.addEquiv ℝ ℂ (TangentSpace 𝓘(ℂ, E₀) x)).symm v₂)
  simp only [AddEquiv.apply_symm_apply] at hrs₁ hrs₂
  have hinjR : Function.Injective (mfderiv 𝓘(ℝ, E₀) 𝓘(ℝ, E) p x) :=
    ((hp_real x).isInvertible_mfderiv (by simp)).injective
  exact (RestrictScalars.addEquiv ℝ ℂ _).symm.injective
    ((TauCeti.tangentSpaceRestrictScalarsSelfLinearEquiv ℝ x).injective
      (hinjR (hrs₁.symm.trans (by rw [hv]; exact hrs₂))))

private theorem realLieAlgebra_abelian_of_covering_simpConnAlmostAbelian
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {ℵ : MultFunc} (p : SimpConnAlmostAbelian ℵ →ₜ* G) (hp : IsCoveringMap p)
    (hab : let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
      IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, E) G)) : ¬ IsAlmostAbelianMult ℵ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℂ, E) ∞
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  let E₀ := (Fin (multDim ℵ) → ℂ) × ℂ
  have hp_real : IsLocalDiffeomorph 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ p :=
    isLocalDiffeomorph_real_of_isCoveringMap p hp
  let dp : ContMDiffMonoidMorphism 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ (SimpConnAlmostAbelian ℵ) G :=
    { toMonoidHom := (p : SimpConnAlmostAbelian ℵ →* G)
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, E) ∞ ⇑(p : SimpConnAlmostAbelian ℵ →* G)
        rw [MonoidHom.coe_ofClass]; exact hp_real.contMDiff }
  have hdp_inj : Function.Injective (dp.toMonoidHom.groupLieAlgebraMap 𝓘(ℝ, E₀) 𝓘(ℝ, E)) := by
    intro u v huv
    rw [MonoidHom.groupLieAlgebraMap_apply, MonoidHom.groupLieAlgebraMap_apply,
      mfderiv_congr (MonoidHom.coe_ofClass p)] at huv
    exact ((hp_real 1).isInvertible_mfderiv (by simp)).injective huv
  have hab_simp : IsLieAbelian (GroupLieAlgebra 𝓘(ℝ, E₀) (SimpConnAlmostAbelian ℵ)) :=
    ⟨fun X Y ↦ hdp_inj (by rw [map_zero, dp.groupLieAlgebraMap_lie]; exact hab.trivial _ _)⟩
  have hab_alg : IsLieAbelian (AlmostAbelianLieAlg ℵ) := ⟨fun X Y ↦ by
    have hbr := congrArg (realGroupLieAlgebraEquiv ℵ)
      (hab_simp.trivial ((realGroupLieAlgebraEquiv ℵ).symm X)
        ((realGroupLieAlgebraEquiv ℵ).symm Y))
    rwa [LieEquiv.map_lie, LieEquiv.apply_symm_apply, LieEquiv.apply_symm_apply, map_zero] at hbr⟩
  rw [isLieAbelian_almostAbelianLieAlg_iff] at hab_alg
  exact isAlmostAbelianMult_iff.not.mpr (not_not.mpr hab_alg)

/-- Any finite-dimensional complex Lie group (in particular any connected one) covered by
`SimpConnAlmostAbelian ℵ` (`IsAlmostAbelianMult ℵ`) admits no left-invariant Kähler metric. -/
theorem not_exists_isLeftInvariant_isKahler_of_covering_simpConnAlmostAbelian
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {ℵ : MultFunc} (hℵ : IsAlmostAbelianMult ℵ)
    (p : SimpConnAlmostAbelian ℵ →ₜ* G) (hp : IsCoveringMap p) :
    ¬ ∃ h : HermitianMetric E G, h.IsLeftInvariant ∧ h.IsKahler := by
  rintro ⟨h, hL, hk⟩
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  exact realLieAlgebra_abelian_of_covering_simpConnAlmostAbelian p hp
    (isLieAbelian_groupLieAlgebra_of_isLeftInvariant_isKahler hL hk) hℵ

/-- Any finite-dimensional complex Lie group (in particular any connected one) covered by
`SimpConnAlmostAbelian ℵ` (`IsAlmostAbelianMult ℵ`) admits no right-invariant Kähler metric. -/
theorem not_exists_isRightInvariant_isKahler_of_covering_simpConnAlmostAbelian
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ∞ G]
    {ℵ : MultFunc} (hℵ : IsAlmostAbelianMult ℵ)
    (p : SimpConnAlmostAbelian ℵ →ₜ* G) (hp : IsCoveringMap p) :
    ¬ ∃ h : HermitianMetric E G, h.IsRightInvariant ∧ h.IsKahler := by
  rintro ⟨h, hR, hk⟩
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := LieGroup.restrictScalars_self (𝕜 := ℂ) ℝ
  exact realLieAlgebra_abelian_of_covering_simpConnAlmostAbelian p hp
    (isLieAbelian_groupLieAlgebra_of_isRightInvariant_isKahler hR hk) hℵ

end UniversalCoverPullbackAndGeneral

/-! ### 3. Concrete Non-Vacuous Witnesses -/

section ConcreteWitnesses

private theorem zpowers_mk_two_pi_I_ne_bot (ℵ : MultFunc) :
    Subgroup.zpowers (SimpConnAlmostAbelian.mk (ℵ := ℵ) 0 (2 * Real.pi * Complex.I)) ≠ ⊥ := by
  intro hbot
  have hmem : SimpConnAlmostAbelian.mk (ℵ := ℵ) 0 (2 * Real.pi * Complex.I) ∈
      Subgroup.zpowers (SimpConnAlmostAbelian.mk (ℵ := ℵ) 0 (2 * Real.pi * Complex.I)) :=
    Subgroup.mem_zpowers _
  rw [hbot, Subgroup.mem_bot] at hmem
  have hv := congrArg SimpConnAlmostAbelian.vert hmem
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at hv

/-- Multiplicity function for the 3-dimensional complex Heisenberg group (`multDim = 2`). -/
def heisenbergMult : MultFunc := Finsupp.single (0, 2) 1

@[simp]
theorem multDim_heisenbergMult : multDim heisenbergMult = 2 := by simp [heisenbergMult]

/-- `heisenbergMult` is almost Abelian (`jordanMatrix heisenbergMult ≠ 0`). -/
theorem isAlmostAbelianMult_heisenbergMult : IsAlmostAbelianMult heisenbergMult :=
  isAlmostAbelianMult_iff_exists.mpr
    ⟨0, 2, by norm_num, by simp [heisenbergMult], Or.inr (by norm_num)⟩

/-- Any discrete normal quotient of the complex Heisenberg group admits no left-invariant Kähler
metric. -/
theorem not_exists_isLeftInvariant_isKahler_quotient_heisenberg
    (Γ : Subgroup (SimpConnAlmostAbelian heisenbergMult)) [DiscreteTopology Γ] [Γ.Normal] :
    ¬ ∃ h : HermitianMetric ((Fin (multDim heisenbergMult) → ℂ) × ℂ)
        (SimpConnAlmostAbelian heisenbergMult ⧸ Γ), h.IsLeftInvariant ∧ h.IsKahler :=
  not_exists_isLeftInvariant_isKahler_quotient isAlmostAbelianMult_heisenbergMult Γ

/-- Any discrete normal quotient of the complex Heisenberg group admits no right-invariant Kähler
metric. -/
theorem not_exists_isRightInvariant_isKahler_quotient_heisenberg
    (Γ : Subgroup (SimpConnAlmostAbelian heisenbergMult)) [DiscreteTopology Γ] [Γ.Normal] :
    ¬ ∃ h : HermitianMetric ((Fin (multDim heisenbergMult) → ℂ) × ℂ)
        (SimpConnAlmostAbelian heisenbergMult ⧸ Γ), h.IsRightInvariant ∧ h.IsKahler :=
  not_exists_isRightInvariant_isKahler_quotient isAlmostAbelianMult_heisenbergMult Γ

/-- Multiplicity function for the universal cover of `Aff(1, ℂ)` (`multDim = 1`). -/
def affMult : MultFunc := Finsupp.single (1, 1) 1

@[simp]
theorem multDim_affMult : multDim affMult = 1 := by simp [affMult]

/-- `affMult` is almost Abelian. -/
theorem isAlmostAbelianMult_affMult : IsAlmostAbelianMult affMult :=
  isAlmostAbelianMult_iff_exists.mpr ⟨1, 1, le_rfl, by simp [affMult], Or.inl one_ne_zero⟩

/-- `jordanMatrix affMult` equals the `1 × 1` identity matrix. -/
theorem jordanMatrix_affMult : jordanMatrix affMult = 1 := by
  have hj : jordanMatrix affMult =
      (Matrix.upperJordanBlock 1 1).reindex
        (finCongr multDim_affMult.symm) (finCongr multDim_affMult.symm) :=
    jordanMatrix_single_one 1 1
  rw [hj]
  ext i j
  have hij : i = j := Fin.ext
    ((Nat.lt_one_iff.mp (i.isLt.trans_eq multDim_affMult)).trans
      (Nat.lt_one_iff.mp (j.isLt.trans_eq multDim_affMult)).symm)
  subst hij
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.upperJordanBlock_apply,
    Matrix.one_apply_eq]
  simp

/-- `expJ affMult (2 * π * i) = 1`. -/
theorem expJ_affMult_two_pi_I : expJ affMult (2 * Real.pi * Complex.I) = 1 := by
  let e : Fin (multDim affMult) ≃ Fin 1 := finCongr multDim_affMult
  have htr : (jordanMatrix affMult).trace = 1 := by
    rw [jordanMatrix_affMult, Matrix.trace_one, Fintype.card_fin, multDim_affMult]; norm_num
  have hdet : (expJ affMult (2 * Real.pi * Complex.I)).det = 1 := by
    rw [det_expJ, htr, mul_one, Complex.exp_two_pi_mul_I]
  have h00 : expJ affMult (2 * Real.pi * Complex.I) (e.symm 0) (e.symm 0) = 1 := by
    have h1 := Matrix.det_reindex_self e (expJ affMult (2 * Real.pi * Complex.I))
    rw [Matrix.det_fin_one, Matrix.reindex_apply, Matrix.submatrix_apply] at h1
    exact h1.trans hdet
  ext i j
  have hi : i = e.symm 0 := e.injective (Fin.eq_zero (e i))
  have hj : j = e.symm 0 := e.injective (Fin.eq_zero (e j))
  subst hi hj; simpa using h00

/-- Generator `[0, 2πi]` of a nontrivial discrete central subgroup of `SimpConnAlmostAbelian
affMult`. -/
def affGenerator : SimpConnAlmostAbelian affMult :=
  SimpConnAlmostAbelian.mk 0 (2 * Real.pi * Complex.I)

/-- Nontrivial discrete central subgroup `⟨[0, 2πi]⟩` inside `SimpConnAlmostAbelian affMult`. -/
def affDiscreteCentral : Subgroup (SimpConnAlmostAbelian affMult) :=
  Subgroup.zpowers affGenerator

theorem affDiscreteCentral_le_centralTorusSubgroup :
    affDiscreteCentral ≤ centralTorusSubgroup affMult := by
  rw [affDiscreteCentral, Subgroup.zpowers_le, mem_centralTorusSubgroup_iff]
  exact ⟨rfl, expJ_affMult_two_pi_I⟩

instance instNormalAffDiscreteCentral : affDiscreteCentral.Normal :=
  Subgroup.normal_of_le_center
    (affDiscreteCentral_le_centralTorusSubgroup.trans (centralTorusSubgroup_le_center affMult))

instance instDiscreteTopologyAffDiscreteCentral : DiscreteTopology affDiscreteCentral := by
  have _ : DiscreteTopology (centralTorusSubgroup affMult) :=
    discreteTopology_centralTorusSubgroup isAlmostAbelianMult_affMult
  exact DiscreteTopology.of_continuous_injective (continuous_subtype_val.subtype_mk _)
    (Subgroup.inclusion_injective affDiscreteCentral_le_centralTorusSubgroup)

theorem affDiscreteCentral_ne_bot : affDiscreteCentral ≠ ⊥ :=
  zpowers_mk_two_pi_I_ne_bot affMult

/-- Non-simply-connected quotient witness `SimpConnAlmostAbelian affMult ⧸ affDiscreteCentral`
(`Aff(1, ℂ)`) admits no left-invariant Kähler metric. -/
theorem not_exists_isLeftInvariant_isKahler_quotient_aff :
    ¬ ∃ h : HermitianMetric ((Fin (multDim affMult) → ℂ) × ℂ)
        (SimpConnAlmostAbelian affMult ⧸ affDiscreteCentral), h.IsLeftInvariant ∧ h.IsKahler :=
  not_exists_isLeftInvariant_isKahler_quotient isAlmostAbelianMult_affMult affDiscreteCentral

/-- Non-simply-connected quotient witness `SimpConnAlmostAbelian affMult ⧸ affDiscreteCentral`
admits no right-invariant Kähler metric. -/
theorem not_exists_isRightInvariant_isKahler_quotient_aff :
    ¬ ∃ h : HermitianMetric ((Fin (multDim affMult) → ℂ) × ℂ)
        (SimpConnAlmostAbelian affMult ⧸ affDiscreteCentral), h.IsRightInvariant ∧ h.IsKahler :=
  not_exists_isRightInvariant_isKahler_quotient isAlmostAbelianMult_affMult affDiscreteCentral

/-- Generator `[0, 2πi]` of a nontrivial discrete central subgroup of `SimpConnAlmostAbelian 0`. -/
def abelianGenerator : SimpConnAlmostAbelian 0 :=
  SimpConnAlmostAbelian.mk 0 (2 * Real.pi * Complex.I)

/-- Nontrivial discrete central subgroup `⟨[0, 2πi]⟩` inside `SimpConnAlmostAbelian 0`. -/
def abelianDiscreteCentral : Subgroup (SimpConnAlmostAbelian 0) :=
  Subgroup.zpowers abelianGenerator

theorem abelianDiscreteCentral_le_center :
    abelianDiscreteCentral ≤ Subgroup.center (SimpConnAlmostAbelian 0) := fun g _ ↦ by
  rw [mem_center_simpConnAlmostAbelian_iff]
  exact ⟨by simp, expJ_eq_one_of_jordanMatrix_eq_zero jordanMatrix_zero g.vert⟩

instance instNormalAbelianDiscreteCentral : abelianDiscreteCentral.Normal :=
  Subgroup.normal_of_le_center abelianDiscreteCentral_le_center

instance instDiscreteTopologyAbelianDiscreteCentral : DiscreteTopology abelianDiscreteCentral := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let U : Set (SimpConnAlmostAbelian 0) := {g | ‖g.vert‖ < 1}
  have hUopen : IsOpen U := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hv : ∀ n : ℤ, (abelianGenerator ^ n).vert = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    have hv_nat : ∀ k : ℕ, (abelianGenerator ^ k).vert = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, SimpConnAlmostAbelian.vert_mul, ih]; simp [abelianGenerator]; ring
    rintro (k | k)
    · simpa using hv_nat k
    · rw [zpow_negSucc, SimpConnAlmostAbelian.vert_inv, hv_nat (k + 1)]; push_cast; ring
  have hinter : ((↑) ⁻¹' U : Set abelianDiscreteCentral) = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff,
      Subgroup.coe_one]
    refine ⟨fun hnorm ↦ ?_, fun h1 ↦ by simp [h1]⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    by_cases hn : n = 0
    · subst hn; simp
    · exfalso
      rw [hv n, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hpi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
      nlinarith
  rw [← hinter]
  exact hUopen.preimage continuous_subtype_val

theorem abelianDiscreteCentral_ne_bot : abelianDiscreteCentral ≠ ⊥ :=
  zpowers_mk_two_pi_I_ne_bot 0

/-- Explicit bi-invariant Kähler metric on `SimpConnAlmostAbelian 0 ⧸ abelianDiscreteCentral`. -/
def abelianQuotientKahlerMetric :
    HermitianMetric ((Fin (multDim 0) → ℂ) × ℂ)
      (SimpConnAlmostAbelian 0 ⧸ abelianDiscreteCentral) :=
  descendHermitianMetric abelianDiscreteCentral
    (hermitianMetricOfConstPosDef 0 Matrix.PosDef.one)
    (isRightSubgroupInvariant_of_isLeftInvariant abelianDiscreteCentral
      (isLeftInvariant_hermitianMetricOfConstPosDef 0 Matrix.PosDef.one))

theorem abelianQuotientKahlerMetric_def :
    abelianQuotientKahlerMetric =
      descendHermitianMetric abelianDiscreteCentral
        (hermitianMetricOfConstPosDef 0 Matrix.PosDef.one)
        (isRightSubgroupInvariant_of_isLeftInvariant abelianDiscreteCentral
          (isLeftInvariant_hermitianMetricOfConstPosDef 0 Matrix.PosDef.one)) := by
  rfl

/-- `SimpConnAlmostAbelian 0 ⧸ abelianDiscreteCentral` admits a bi-invariant Kähler metric. -/
theorem isLeftAndRightInvariant_and_isKahler_abelianQuotientKahlerMetric :
    abelianQuotientKahlerMetric.IsLeftInvariant ∧
      abelianQuotientKahlerMetric.IsRightInvariant ∧
      abelianQuotientKahlerMetric.IsKahler := by
  rw [abelianQuotientKahlerMetric_def]
  exact ⟨(isLeftInvariant_descendHermitianMetric_iff _ _ _).mpr
      (isLeftInvariant_hermitianMetricOfConstPosDef 0 Matrix.PosDef.one),
    (isRightInvariant_descendHermitianMetric_iff _ _ _).mpr
      isRightInvariant_hermitianMetricOfConstPosDef_zero,
    (isKahler_descendHermitianMetric_iff _ _ _).mpr isKahler_hermitianMetricOfConstPosDef_zero⟩

/-- Standing-hypothesis non-vacuity witness: the complex tangent Lie algebra of the simply
connected 3-dimensional complex Heisenberg group is complex almost Abelian. -/
theorem isComplexAlmostAbelianLieAlgebra_groupLieAlgebra_heisenberg :
    IsComplexAlmostAbelianLieAlgebra
      (GroupLieAlgebra 𝓘(ℂ, (Fin (multDim heisenbergMult) → ℂ) × ℂ)
        (SimpConnAlmostAbelian heisenbergMult)) :=
  (isComplexAlmostAbelianLieAlgebra_iff_of_lieEquiv (lieAlgebraEquiv heisenbergMult)).mpr
    ((isComplexAlmostAbelianLieAlgebra_almostAbelianLieAlg_iff heisenbergMult).mpr
      isAlmostAbelianMult_heisenbergMult)

/-- Standing-hypothesis non-vacuity witness: the complex tangent Lie algebra of the universal
cover of `Aff(1, ℂ)` is complex almost Abelian. -/
theorem isComplexAlmostAbelianLieAlgebra_groupLieAlgebra_aff :
    IsComplexAlmostAbelianLieAlgebra
      (GroupLieAlgebra 𝓘(ℂ, (Fin (multDim affMult) → ℂ) × ℂ)
        (SimpConnAlmostAbelian affMult)) :=
  (isComplexAlmostAbelianLieAlgebra_iff_of_lieEquiv (lieAlgebraEquiv affMult)).mpr
    ((isComplexAlmostAbelianLieAlgebra_almostAbelianLieAlg_iff affMult).mpr
      isAlmostAbelianMult_affMult)

/-- Standing-hypothesis non-vacuity witness: the quotient projection from
`SimpConnAlmostAbelian affMult` onto `SimpConnAlmostAbelian affMult ⧸ affDiscreteCentral` is a
covering homomorphism. -/
theorem isCoveringMap_quotientMk_affDiscreteCentral :
    IsCoveringMap
      ({ toMonoidHom := QuotientGroup.mk' affDiscreteCentral
         continuous_toFun := continuous_quotient_mk' } :
        SimpConnAlmostAbelian affMult →ₜ* (SimpConnAlmostAbelian affMult ⧸ affDiscreteCentral)) :=
  (affDiscreteCentral.isQuotientCoveringMap
    (isDiscrete_iff_discreteTopology.mpr instDiscreteTopologyAffDiscreteCentral)).isCoveringMap

end ConcreteWitnesses

end Papers.arxiv_2308_09203

end
