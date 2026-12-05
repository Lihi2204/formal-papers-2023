module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Zemlyanoy, "Fine shape of
   metrizable spaces as a left fraction localization", arXiv:2311.11624,
   https://arxiv.org/abs/2311.11624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetractGluing
public import PaperLib.Topology.InfiniteDimensionalManifolds.DeformationNegligible
public import PaperLib.Topology.Metrizable.CylinderDeformation
public import PaperLib.Topology.Metrizable.Join
public import PaperLib.Topology.Metrizable.MappingCylinder
public import PaperLib.Topology.Metrizable.PartialCylinder
public import PaperLib.Topology.Metrizable.RelativeCylinder
public import Papers.arxiv_2311_11624.Approaching
public import Papers.arxiv_2311_11624.FineShape

import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absolute Retracts and FDR-Embeddings

This module formalizes §2.4 (*Absolute retracts*) and §3 Part 1 (Definition 3.1 through Lemma 3.6)
of Vladislav Zemlyanoy, *Fine shape of metrizable spaces as a left fraction localization*
(`arXiv:2311.11624`, `fSh_frac.tex`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Absolute retract properties** (§2.4): contractible polyhedra, `[0, 1]`, countable products,
   metrizable joins, mapping cylinders, closed unions and partial mapping cylinders, retracts and
   relative mapping cylinders, complements of deformation-negligible subsets, and closed
   additive deformation-negligible AR embeddings.
2. **FDR-embeddings** (Definition 3.1, Example 3.2): `FdrWitness`, `IsFdrEmbedding`, the induced
   fine shape inverse `FdrWitness.retractFineShapeHom` proving `IsFdrEmbedding.isFineShapeEquiv`,
   and the canonical example `X × {0} ⊆ X × [0, 1]`.
3. **Relative deformation-negligible homotopies** (Proposition 3.3, Corollary 3.4, Lemmas 3.5–3.6):
   extending a pushing homotopy from a closed subspace `L ⊆ M`, joint pushing homotopies for
   `(M, L)`, deformation-negligibility in partial and full mapping cylinders, and
   deformation-negligibility of the base subset in relative mapping cylinders.

Ambient AR replacement (Lemma 3.7, Corollary 3.8) and closure under composition (Proposition 3.10)
are formalized in `Papers.arxiv_2311_11624.FdrComposition`.

## Source correspondence

- `fSh_frac.tex:558-602` (§2.4, Prop. 2.18 `AR_props`): `ar_prop_contractible_polyhedron`,
  `ar_prop_unitInterval`, `ar_prop_countable_prod`, `ar_prop_join`, `ar_prop_mappingCylinder`,
  `ar_prop_closed_union`, `ar_prop_partialCylinder`, `ar_prop_retract`,
  `RelativeMetrizableCylinder.isAbsoluteRetractForMetrizable`, `ar_prop_compl_iff`,
  `ar_prop_closed_embedding`, `ar_prop_additive_negligible_embedding`
- `fSh_frac.tex:937-971` (Def. 3.1 `define_fdr`, Ex. 3.2 `fdr_examples`): `FdrWitness`,
  `IsFdrEmbedding`, `FdrWitness.retractFineShapeHom`, `IsFdrEmbedding.isFineShapeEquiv`,
  `inclProdZero`, `isFdrEmbedding_prod_zero`
- `fSh_frac.tex:977-1006` (Prop. 3.3 `H_extend`, Cor. 3.4 `single_H`): `h_extend_homotopy`,
  `exists_joint_deformation_homotopy`, `FdrWitness.exists_joint_homotopy`
- `fSh_frac.tex:1013-1101` (Lem. 3.5 `negl_mc`, Lem. 3.6 `rel_cyl_h_negl`):
  `isDeformationNegligible_partialCylinder_subspaceMap`,
  `isDeformationNegligible_cylinder_subspaceMap`, `rel_cyl_isDeformationNegligible`

## Formalization notes

None (in `fSh_frac.tex:1055-1056`, $H_{2s}$ and $H'_t(m)$ denote $H'_{2s}$ and $H'_t(l)$ as
confirmed in `fSh_frac.tex:1065`).
-/

public section

namespace Papers.arxiv_2311_11624

open Filter Function Metric Set Topology TopologicalSpace unitInterval

universe u v

/-! ### 1. §2.4 Absolute Retracts -/

/-- Proposition 2.18(1a): every contractible locally finite simplicial complex in a metrizable
real topological vector space is an absolute retract for metrizable spaces. -/
theorem ar_prop_contractible_polyhedron {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [MetrizableSpace E] (K : Geometry.SimplicialComplex ℝ E) [ContractibleSpace ↥K.space]
    (hlf : LocallyFinite
      (fun s : K.faces ↦ (Subtype.val : ↥K.space → E) ⁻¹' convexHull ℝ (s.1 : Set E))) :
    IsAbsoluteRetractForMetrizable ↥K.space :=
  Geometry.SimplicialComplex.isAbsoluteRetractForMetrizable_space K hlf

/-- Proposition 2.18(1b): the unit interval `[0, 1]` is an absolute retract for metrizable
spaces. -/
theorem ar_prop_unitInterval : IsAbsoluteRetractForMetrizable unitInterval :=
  isAbsoluteRetractForMetrizable_unitInterval

/-- Proposition 2.18(2): a countable product of absolute retracts for metrizable spaces is an
absolute retract for metrizable spaces. -/
theorem ar_prop_countable_prod {ι : Type*} [Countable ι] {Y : ι → Type u}
    [∀ i, TopologicalSpace (Y i)] (hY : ∀ i, IsAbsoluteRetractForMetrizable (Y i)) :
    IsAbsoluteRetractForMetrizable (∀ i, Y i) :=
  IsAbsoluteRetractForMetrizable.countable_pi hY

/-- Proposition 2.18(3a): the metrizable join of two absolute retracts is an absolute retract. -/
theorem ar_prop_join {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsAbsoluteRetractForMetrizable M) (hN : IsAbsoluteRetractForMetrizable N) :
    IsAbsoluteRetractForMetrizable (MetrizableJoin M N) :=
  MetrizableJoin.isAbsoluteRetractForMetrizable hM hN

/-- Proposition 2.18(3b): the metrizable mapping cylinder `MC(f)` of a continuous map `f : M → N`
between absolute retracts is an absolute retract. -/
theorem ar_prop_mappingCylinder {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsAbsoluteRetractForMetrizable M)
    (hN : IsAbsoluteRetractForMetrizable N) (f : C(M, N)) :
    IsAbsoluteRetractForMetrizable (MetrizableCylinder f) :=
  MetrizableCylinder.isAbsoluteRetractForMetrizable hM hN f

/-- Proposition 2.18(4a): a metrizable space covered by two closed AR subsets whose intersection
is an AR is itself an AR. -/
theorem ar_prop_closed_union {M : Type u} [TopologicalSpace M] [MetrizableSpace M]
    {M₁ M₂ : Set M} (hM₁_closed : IsClosed M₁) (hM₂_closed : IsClosed M₂)
    (hcov : M₁ ∪ M₂ = Set.univ) (h₁ : IsAbsoluteRetractForMetrizable ↥M₁)
    (h₂ : IsAbsoluteRetractForMetrizable ↥M₂) (h₁₂ : IsAbsoluteRetractForMetrizable ↥(M₁ ∩ M₂)) :
    IsAbsoluteRetractForMetrizable M :=
  isAbsoluteRetractForMetrizable_of_isClosed_union hM₁_closed hM₂_closed hcov h₁ h₂ h₁₂

/-- Proposition 2.18(4b): the partial metrizable mapping cylinder `MC_M(f)` of `f : L → N` is an
AR whenever `M`, `N`, `L` are ARs and `L` is closed in `M`. -/
theorem ar_prop_partialCylinder {M : Type u} {N : Type v} [TopologicalSpace M]
    [TopologicalSpace N] {L : Set M} (hL_closed : IsClosed L)
    (hM : IsAbsoluteRetractForMetrizable M) (hN : IsAbsoluteRetractForMetrizable N)
    (hL : IsAbsoluteRetractForMetrizable ↥L) (f : C(↥L, N)) :
    IsAbsoluteRetractForMetrizable (PartialMetrizableCylinder L f) :=
  PartialMetrizableCylinder.isAbsoluteRetractForMetrizable hL_closed hM hN hL f

/-- Proposition 2.18(5a): any retract of an absolute retract is an absolute retract. -/
theorem ar_prop_retract {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    (hY : IsAbsoluteRetractForMetrizable Y) (hXY : IsRetract X Y) :
    IsAbsoluteRetractForMetrizable X :=
  hY.of_retract hXY

/-- Proposition 2.18(5b): the relative metrizable mapping cylinder `MC(f|X)` is an AR whenever
`M` and `N` are ARs, `X` is closed in `M`, and `f|_X` is proper. -/
theorem RelativeMetrizableCylinder.isAbsoluteRetractForMetrizable {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (hM : IsAbsoluteRetractForMetrizable M)
    (hN : IsAbsoluteRetractForMetrizable N) (f : C(M, N)) {X : Set M} (hX : IsClosed X)
    (hfX : IsProperMap (X.domRestrict f)) :
    IsAbsoluteRetractForMetrizable
      (@RelativeMetrizableCylinder M N _ _ hM.metrizableSpace hN.metrizableSpace f X hX hfX) := by
  let : MetrizableSpace M := hM.metrizableSpace
  let : MetrizableSpace N := hN.metrizableSpace
  exact (MetrizableCylinder.isAbsoluteRetractForMetrizable hM hN f).of_retract
    (RelativeMetrizableCylinder.isRetract_cylinder f hX hfX)

/-- Proposition 2.18(6): for closed deformation-negligible `X ⊆ M`, `M` is an AR if and only if
`M \ X` is an AR. -/
theorem ar_prop_compl_iff {M : Type u} [TopologicalSpace M] [MetrizableSpace M] {X : Set M}
    (hX : IsDeformationNegligible X) :
    IsAbsoluteRetractForMetrizable M ↔ IsAbsoluteRetractForMetrizable ↥(Xᶜ) :=
  isAbsoluteRetractForMetrizable_iff_compl_of_isDeformationNegligible hX

/-- Proposition 2.18(7a): every metrizable space embeds as a closed subset of an AR. -/
theorem ar_prop_closed_embedding (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    ∃ (E : Type u) (_ : TopologicalSpace E) (e : X → E),
      IsAbsoluteRetractForMetrizable E ∧ Topology.IsClosedEmbedding e :=
  exists_isClosedEmbedding_ar X

/-- Proposition 2.18(7b): every metrizable space embeds as a closed additive
deformation-negligible subset of an AR. -/
theorem ar_prop_additive_negligible_embedding (X : Type u) [TopologicalSpace X]
    [MetrizableSpace X] :
    ∃ (M : Type u) (_ : TopologicalSpace M) (e : X → M),
      IsAbsoluteRetractForMetrizable M ∧ Topology.IsClosedEmbedding e ∧
        IsAdditiveDeformationNegligible (Set.range e) :=
  exists_closed_embedding_additive_deformation_negligible_ar X

/-! ### 2. §3 Definition 3.1 (FDR-Embeddings) and Example 3.2 -/

private lemma continuous_of_closed_cover {Z N : Type*} [TopologicalSpace Z] [TopologicalSpace N]
    {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (hcov : A ∪ B = Set.univ) {g : Z → N}
    (hgA : ContinuousOn g A) (hgB : ContinuousOn g B) : Continuous g := by
  rw [continuous_iff_isClosed]; intro K hK
  have heq : g ⁻¹' K = (A ∩ g ⁻¹' K) ∪ (B ∩ g ⁻¹' K) := by
    rw [← union_inter_distrib_right, hcov, univ_inter]
  exact heq ▸ (hgA.preimage_isClosed_of_isClosed hA hK).union
    (hgB.preimage_isClosed_of_isClosed hB hK)

/-- Witness data for an FDR-embedding $i : A \hookrightarrow X$ (Definition 3.1): an ambient AR
$M$ containing $X$ as a closed deformation-negligible subset, a closed AR subspace $L \subseteq M$
with $L \cap X = A$ and $A$ deformation-negligible in $L$, and an $(X \times [0,1]$-$X$-approaching
strong deformation retraction $\Phi$ of $M \setminus X$ onto $L \setminus A$. -/
structure FdrWitness {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] (i : C(A, X)) :
    Type (u + 1) where
  /-- The ambient metrizable absolute retract $M$. -/
  ambient : Type u
  /-- Topological structure on `ambient`. -/
  [instTop : TopologicalSpace ambient]
  /-- Metrizability of `ambient`. -/
  [instMetrizable : MetrizableSpace ambient]
  /-- Proof that `ambient` is an absolute retract for metrizable spaces. -/
  isAr : IsAbsoluteRetractForMetrizable ambient
  /-- Closed embedding $X \hookrightarrow M$. -/
  inclX : C(X, ambient)
  /-- Proof that `inclX` is a closed embedding. -/
  isClosedEmbedding_inclX : Topology.IsClosedEmbedding inclX
  /-- Proof that $X \subseteq M$ is closed and deformation-negligible. -/
  negX : IsDeformationNegligible (Set.range inclX)
  /-- Closed AR subspace $L \subseteq M$. -/
  subAr : Set ambient
  /-- Proof that `subAr` is closed in `ambient`. -/
  isClosed_subAr : IsClosed subAr
  /-- Proof that `subAr` is an absolute retract for metrizable spaces. -/
  isAr_subAr : IsAbsoluteRetractForMetrizable ↥subAr
  /-- Exact intersection condition $L \cap X = A$. -/
  subAr_inter_range : subAr ∩ Set.range inclX = Set.range (inclX.comp i)
  /-- Proof that $A \subseteq L$ is closed and deformation-negligible. -/
  negA : IsDeformationNegligible (Subtype.val ⁻¹' Set.range (inclX.comp i) : Set ↥subAr)
  /-- Approaching strong deformation retraction $\Phi : (M \setminus X) \times [0, 1] \to
  M \setminus X$. -/
  Phi : C(↥((Set.range inclX)ᶜ) × unitInterval, ↥((Set.range inclX)ᶜ))
  /-- Proof that `Phi` is $(X \times [0,1]$-$X$-approaching. -/
  approaching_Phi :
    IsApproachingMap ((Set.range inclX) ×ˢ (Set.univ : Set unitInterval)) (Set.range inclX)
      (Phi.comp ((complProdUnivHomeomorph (Set.range inclX)).symm :
        C(↥(((Set.range inclX) ×ˢ (Set.univ : Set unitInterval))ᶜ),
          ↥((Set.range inclX)ᶜ) × unitInterval)))
  /-- Initial condition $\Phi(m, 0) = m$. -/
  Phi_zero : ∀ m : ↥((Set.range inclX)ᶜ), Phi (m, 0) = m
  /-- Terminal condition $\Phi_1(M \setminus X) \subseteq L$. -/
  Phi_one_mem_subAr : ∀ m : ↥((Set.range inclX)ᶜ), (Phi (m, 1) : ambient) ∈ subAr
  /-- Strong deformation condition: $\Phi_t$ fixes $L \setminus A$ pointwise for all $t$. -/
  Phi_fixed : ∀ (m : ↥((Set.range inclX)ᶜ)) (t : unitInterval), (m : ambient) ∈ subAr →
    Phi (m, t) = m

/-- Ambient topological space instance for an `FdrWitness`. -/
scoped instance instTopologicalSpaceFdrWitness {A X : Type u} [TopologicalSpace A]
    [TopologicalSpace X] {i : C(A, X)} (w : FdrWitness i) : TopologicalSpace w.ambient :=
  w.instTop

/-- Ambient metrizable space instance for an `FdrWitness`. -/
scoped instance instMetrizableSpaceFdrWitness {A X : Type u} [TopologicalSpace A]
    [TopologicalSpace X] {i : C(A, X)} (w : FdrWitness i) : MetrizableSpace w.ambient :=
  w.instMetrizable

section FdrWitnessAPI

variable {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] {i : C(A, X)}

/-- The range of $\Phi_1$ inside `w.ambient` equals $L \setminus X = L \setminus A$. -/
theorem FdrWitness.range_Phi_one (w : FdrWitness i) :
    Set.range (fun m : ↥((Set.range w.inclX)ᶜ) ↦ (w.Phi (m, 1) : w.ambient)) =
      w.subAr ∩ (Set.range w.inclX)ᶜ := by
  ext z; constructor
  · rintro ⟨m, rfl⟩; exact ⟨w.Phi_one_mem_subAr m, (w.Phi (m, 1)).2⟩
  · rintro ⟨hzL, hzX⟩
    refine ⟨⟨z, hzX⟩, ?_⟩
    dsimp only; rw [w.Phi_fixed ⟨z, hzX⟩ 1 hzL]

/-- Every point `w.inclX (i a)` lies in `w.subAr`. -/
theorem FdrWitness.inclX_comp_mem_subAr (w : FdrWitness i) (a : A) :
    w.inclX (i a) ∈ w.subAr := by
  have h : w.inclX (i a) ∈ w.subAr ∩ Set.range w.inclX := by
    rw [w.subAr_inter_range]; exact ⟨a, rfl⟩
  exact h.1

/-- The `AmbientArEmbedding X` induced by an `FdrWitness i`. -/
abbrev FdrWitness.embX (w : FdrWitness i) : AmbientArEmbedding X where
  ambient := w.ambient
  isAr := w.isAr
  incl := w.inclX
  isClosedEmbedding_incl := w.isClosedEmbedding_inclX
  negligible := w.negX

/-- Ambient space of `w.embX`. -/
theorem FdrWitness.embX_ambient (w : FdrWitness i) : w.embX.ambient = w.ambient := by rfl

/-- Inclusion map of `w.embX`. -/
theorem FdrWitness.embX_incl (w : FdrWitness i) : w.embX.incl = w.inclX := by rfl

/-- The inclusion `A → ↥w.subAr` induced by `w : FdrWitness i`. -/
def FdrWitness.inclA (w : FdrWitness i) : C(A, ↥w.subAr) :=
  ⟨fun a ↦ ⟨w.inclX (i a), w.inclX_comp_mem_subAr a⟩,
    (w.inclX.continuous.comp i.continuous).subtype_mk _⟩

/-- Coercion of `w.inclA a` to `w.ambient`. -/
@[simp]
theorem FdrWitness.inclA_apply_coe (w : FdrWitness i) (a : A) :
    (w.inclA a : w.ambient) = w.inclX (i a) := by rfl

/-- Range of `w.inclA` in `↥w.subAr`. -/
theorem FdrWitness.range_inclA (w : FdrWitness i) :
    Set.range w.inclA = (Subtype.val ⁻¹' Set.range (w.inclX.comp i) : Set ↥w.subAr) := by
  ext ⟨z, hzL⟩; constructor
  · rintro ⟨a, ha⟩; exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩

/-- When `i` is a closed embedding, `w.inclA` is a closed embedding into `↥w.subAr`. -/
theorem FdrWitness.isClosedEmbedding_inclA (w : FdrWitness i)
    (hi : Topology.IsClosedEmbedding i) : Topology.IsClosedEmbedding w.inclA := by
  have hcomp : (Subtype.val : ↥w.subAr → w.ambient) ∘ w.inclA = w.inclX ∘ i := rfl
  have hce : Topology.IsClosedEmbedding (w.inclX ∘ i) := w.isClosedEmbedding_inclX.comp hi
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp (hcomp ▸ hce.isEmbedding), ?_⟩
  rw [w.range_inclA]
  exact hce.isClosed_range.preimage continuous_subtype_val

/-- The `AmbientArEmbedding A` into `↥w.subAr` induced by `w : FdrWitness i`. -/
abbrev FdrWitness.embA (w : FdrWitness i) (hi : Topology.IsClosedEmbedding i) :
    AmbientArEmbedding A where
  ambient := ↥w.subAr
  isAr := w.isAr_subAr
  incl := w.inclA
  isClosedEmbedding_incl := w.isClosedEmbedding_inclA hi
  negligible := by rw [w.range_inclA]; exact w.negA

/-- Ambient space of `w.embA hi`. -/
theorem FdrWitness.embA_ambient (w : FdrWitness i) (hi : Topology.IsClosedEmbedding i) :
    (w.embA hi).ambient = ↥w.subAr := by rfl

/-- Inclusion map of `w.embA hi`. -/
theorem FdrWitness.embA_incl (w : FdrWitness i) (hi : Topology.IsClosedEmbedding i) :
    (w.embA hi).incl = w.inclA := by rfl

/-- Exact preimage of `Set.range w.inclX` under `Subtype.val : ↥w.subAr → w.ambient`. -/
theorem FdrWitness.subtypeVal_preimage_range_inclX (w : FdrWitness i) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥w.subAr, w.ambient)) ⁻¹' Set.range w.inclX =
      Set.range w.inclA := by
  ext ⟨z, hzL⟩; rw [w.range_inclA]
  simp only [mem_preimage]
  constructor
  · intro hzX; rw [← w.subAr_inter_range]; exact ⟨hzL, hzX⟩
  · intro hzA; rw [← w.subAr_inter_range] at hzA; exact hzA.2

/-- Complement inclusion $L \setminus A \hookrightarrow M \setminus X$ extending `i`. -/
def FdrWitness.inclCompl (w : FdrWitness i) (hi : Topology.IsClosedEmbedding i) :
    C((w.embA hi).compl, w.embX.compl) :=
  restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩
    w.subtypeVal_preimage_range_inclX

/-- Coercion of `w.inclCompl hi z` to `w.ambient`. -/
@[simp]
theorem FdrWitness.inclCompl_apply_coe (w : FdrWitness i) (hi : Topology.IsClosedEmbedding i)
    (z : (w.embA hi).compl) : ((w.inclCompl hi z).1 : w.ambient) = z.1.1 :=
  restrictComplOfPreimage_apply_coe ⟨Subtype.val, continuous_subtype_val⟩
    w.subtypeVal_preimage_range_inclX z

/-- Terminal retraction $\Phi_1 : M \setminus X \to L \setminus A$ induced by `w.Phi`. -/
def FdrWitness.retractCompl (w : FdrWitness i) (hi : Topology.IsClosedEmbedding i) :
    C(w.embX.compl, (w.embA hi).compl) :=
  ⟨fun m ↦ ⟨⟨(w.Phi (m, 1) : w.ambient), w.Phi_one_mem_subAr m⟩, fun hA ↦ by
      have hX : (w.Phi (m, 1) : w.ambient) ∈ Set.range w.inclX := by
        have h' : (⟨(w.Phi (m, 1) : w.ambient), w.Phi_one_mem_subAr m⟩ : ↥w.subAr) ∈
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥w.subAr, w.ambient)) ⁻¹'
              Set.range w.inclX := by
          rw [w.subtypeVal_preimage_range_inclX]; exact hA
        exact h'
      exact (w.Phi (m, 1)).2 hX⟩,
    ((continuous_subtype_val.comp (w.Phi.continuous.comp
      (continuous_id.prodMk continuous_const))).subtype_mk _).subtype_mk _⟩

/-- Coercion of `w.retractCompl hi m` to `w.ambient`. -/
@[simp]
theorem FdrWitness.retractCompl_apply_coe (w : FdrWitness i) (hi : Topology.IsClosedEmbedding i)
    (m : w.embX.compl) : ((w.retractCompl hi m).1.1 : w.ambient) = (w.Phi (m, 1) : w.ambient) :=
  by rfl

/-- The terminal retraction $\Phi_1 : M \setminus X \to L \setminus A$ is approaching. -/
theorem FdrWitness.isApproachingMap_retractCompl (w : FdrWitness i)
    (hi : Topology.IsClosedEmbedding i) :
    IsApproachingMap (Set.range w.embX.incl) (Set.range (w.embA hi).incl)
      (w.retractCompl hi) := by
  rw [isApproachingMap_iff]
  intro u x hx hu
  have hseq := (isApproachingMap_comp_complProdUnivHomeomorph_symm_iff w.Phi).mp w.approaching_Phi
  obtain ⟨y, hyX, ns, hns, hlim⟩ := hseq u (fun _ ↦ 1) x hx hu
  have hyL : y ∈ w.subAr :=
    w.isClosed_subAr.mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ w.Phi_one_mem_subAr (u (ns k)))
  have hyA : (⟨y, hyL⟩ : ↥w.subAr) ∈ Set.range (w.embA hi).incl := by
    rw [w.range_inclA]; change y ∈ Set.range (w.inclX.comp i)
    rw [← w.subAr_inter_range]; exact ⟨hyL, hyX⟩
  refine ⟨⟨y, hyL⟩, hyA, ns, hns, ?_⟩
  rw [tendsto_subtype_rng]; exact hlim

/-- The fine shape morphism $[\Phi_1] : X \to A$ induced by `w : FdrWitness i`. -/
noncomputable def FdrWitness.retractFineShapeHom (w : FdrWitness i)
    (hi : Topology.IsClosedEmbedding i) : FineShapeHom X A :=
  FineShapeHom.mk ⟨w.embX, w.embA hi, w.retractCompl hi, w.isApproachingMap_retractCompl hi⟩

/-- Left inverse law $[\Phi_1] \circ [i]_{fSh} = \mathrm{id}_A$. -/
theorem FdrWitness.retractFineShapeHom_comp_induced (w : FdrWitness i)
    [MetrizableSpace A] [MetrizableSpace X] (hi : Topology.IsClosedEmbedding i) :
    FineShapeHom.comp (w.retractFineShapeHom hi) (inducedFineShape i) = FineShapeHom.id A := by
  have hind := inducedFineShape_eq_mk_of_extends i (w.embA hi) w.embX
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ ↦ rfl) w.subtypeVal_preimage_range_inclX
  rw [hind, FdrWitness.retractFineShapeHom, FineShapeHom.comp_mk_same_mid,
    ← FineShapeHom.mk_id_compl (w.embA hi), FineShapeHom.mk_eq_mk_iff,
    sameFineShapeClass_same_ambient_iff]
  have hfun : (w.retractCompl hi).comp
      (restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩
        w.subtypeVal_preimage_range_inclX) = ContinuousMap.id (w.embA hi).compl := by
    ext z
    have hcoe : ((restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩
        w.subtypeVal_preimage_range_inclX z : w.embX.compl) : w.ambient) = z.1.1 :=
      restrictComplOfPreimage_apply_coe _ _ z
    have hfix := w.Phi_fixed (restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩
        w.subtypeVal_preimage_range_inclX z) 1 (hcoe.symm ▸ z.1.2)
    simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, w.retractCompl_apply_coe]
    exact (congrArg Subtype.val hfix).trans hcoe
  rw [hfun]
  exact ApproachingHomotopic.refl (isApproachingMap_id _)

/-- Right inverse law $[i]_{fSh} \circ [\Phi_1] = \mathrm{id}_X$. -/
theorem FdrWitness.induced_comp_retractFineShapeHom (w : FdrWitness i)
    [MetrizableSpace A] [MetrizableSpace X] (hi : Topology.IsClosedEmbedding i) :
    FineShapeHom.comp (inducedFineShape i) (w.retractFineShapeHom hi) = FineShapeHom.id X := by
  have hind := inducedFineShape_eq_mk_of_extends i (w.embA hi) w.embX
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ ↦ rfl) w.subtypeVal_preimage_range_inclX
  rw [hind, FdrWitness.retractFineShapeHom, FineShapeHom.comp_mk_same_mid,
    ← FineShapeHom.mk_id_compl w.embX, FineShapeHom.mk_eq_mk_iff,
    sameFineShapeClass_same_ambient_iff]
  have hhom : ApproachingHomotopic (ContinuousMap.id w.embX.compl)
      ((restrictComplOfPreimage ⟨Subtype.val, continuous_subtype_val⟩
        w.subtypeVal_preimage_range_inclX).comp (w.retractCompl hi)) :=
    (approachingHomotopic_iff _ _).mpr ⟨ApproachingHomotopy.ofProd w.Phi
      ((isApproachingMap_comp_complProdUnivHomeomorph_symm_iff w.Phi).mp w.approaching_Phi)
      (fun m ↦ w.Phi_zero m)
      (fun m ↦ by
        apply Subtype.ext; dsimp only
        exact (w.retractCompl_apply_coe hi m).symm.trans
          (restrictComplOfPreimage_apply_coe ⟨Subtype.val, continuous_subtype_val⟩
            w.subtypeVal_preimage_range_inclX (w.retractCompl hi m)).symm)⟩
  exact hhom.symm

end FdrWitnessAPI

/-- Definition 3.1: a continuous map `i : C(A, X)` is an *FDR-embedding* (embedding of a fine
shape strong deformation retract) if `i` is a closed embedding admitting an `FdrWitness i`. -/
def IsFdrEmbedding {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] (i : C(A, X)) : Prop :=
  Topology.IsClosedEmbedding i ∧ Nonempty (FdrWitness i)

/-- Unapplied definitional equation for `IsFdrEmbedding`. -/
theorem isFdrEmbedding_def {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] (i : C(A, X)) :
    IsFdrEmbedding i = (Topology.IsClosedEmbedding i ∧ Nonempty (FdrWitness i)) := by rfl

/-- Characterization of `IsFdrEmbedding`. -/
@[simp, grind =]
theorem isFdrEmbedding_iff {A X : Type u} [TopologicalSpace A] [TopologicalSpace X] (i : C(A, X)) :
    IsFdrEmbedding i ↔ Topology.IsClosedEmbedding i ∧ Nonempty (FdrWitness i) := Iff.rfl

/-- Every FDR-embedding is a closed embedding. -/
theorem IsFdrEmbedding.isClosedEmbedding {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    {i : C(A, X)} (hi : IsFdrEmbedding i) : Topology.IsClosedEmbedding i := hi.1

/-- Every FDR-embedding is a fine shape equivalence (Definition 3.1). -/
theorem IsFdrEmbedding.isFineShapeEquiv {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [MetrizableSpace A] [MetrizableSpace X] {i : C(A, X)} (hi : IsFdrEmbedding i) :
    IsFineShapeEquiv i := by
  obtain ⟨hce, ⟨w⟩⟩ := hi
  exact (isFineShapeEquiv_iff i).mpr ⟨w.retractFineShapeHom hce,
    w.retractFineShapeHom_comp_induced hce, w.induced_comp_retractFineShapeHom hce⟩

/-- The canonical inclusion $X \hookrightarrow X \times [0, 1]$, $x \mapsto (x, 0)$. -/
def inclProdZero (X : Type u) [TopologicalSpace X] : C(X, X × unitInterval) :=
  ⟨fun x ↦ (x, 0), continuous_id.prodMk continuous_const⟩

/-- Evaluation of `inclProdZero`. -/
@[simp]
theorem inclProdZero_apply {X : Type u} [TopologicalSpace X] (x : X) :
    inclProdZero X x = (x, (0 : unitInterval)) := by rfl

/-- Example 3.2: for every metrizable space `X`, the inclusion $X \times \{0\} \subset
X \times [0, 1]$ is an FDR-embedding. -/
theorem isFdrEmbedding_prod_zero (X : Type u) [TopologicalSpace X] [MetrizableSpace X] :
    IsFdrEmbedding (inclProdZero X) := by
  have hce : Topology.IsClosedEmbedding (inclProdZero X) := by
    refine ⟨⟨Topology.IsInducing.of_comp (inclProdZero X).continuous continuous_fst
      (by exact Topology.IsInducing.id), fun _ _ h ↦ congrArg Prod.fst h⟩, ?_⟩
    have hrg : Set.range (inclProdZero X) = (Set.univ : Set X) ×ˢ ({(0 : unitInterval)}) := by
      ext ⟨x, s⟩; simp [inclProdZero, eq_comm]
    rw [hrg]; exact isClosed_univ.prod isClosed_singleton
  obtain ⟨E⟩ := AmbientArEmbedding.exists X
  let inclX : C(X × unitInterval, E.ambient × unitInterval) :=
    ⟨fun p ↦ (E.incl p.1, p.2), (E.incl.continuous.comp continuous_fst).prodMk continuous_snd⟩
  have hiX : Topology.IsClosedEmbedding inclX :=
    E.isClosedEmbedding_incl.prodMap Topology.IsClosedEmbedding.id
  have hrgX : Set.range inclX = Set.range E.incl ×ˢ (Set.univ : Set unitInterval) := by
    ext ⟨m, s⟩; simp [inclX]
  have hnegX : IsDeformationNegligible (Set.range inclX) := by
    rw [hrgX]; exact E.negligible.prod_unitInterval
  let subAr : Set (E.ambient × unitInterval) :=
    (Set.univ : Set E.ambient) ×ˢ ({(0 : unitInterval)} : Set unitInterval)
  have hsub_cl : IsClosed subAr := isClosed_univ.prod isClosed_singleton
  let eSub : E.ambient ≃ₜ ↥subAr :=
    { toFun := fun m ↦ ⟨(m, 0), ⟨mem_univ m, rfl⟩⟩
      invFun := fun p ↦ p.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨m, s⟩, ⟨_, hs⟩⟩ ↦ Subtype.ext (Prod.ext rfl hs.symm)
      continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
      continuous_invFun := continuous_fst.comp continuous_subtype_val }
  have hsub_ar : IsAbsoluteRetractForMetrizable ↥subAr := E.isAr.of_homeomorph eSub
  have hinter : subAr ∩ Set.range inclX = Set.range (inclX.comp (inclProdZero X)) := by
    ext ⟨m, s⟩; rw [hrgX]; simp [subAr, inclX, eq_comm, and_comm]
  have hnegA : IsDeformationNegligible
      (Subtype.val ⁻¹' Set.range (inclX.comp (inclProdZero X)) : Set ↥subAr) := by
    have himg : eSub '' Set.range E.incl =
        (Subtype.val ⁻¹' Set.range (inclX.comp (inclProdZero X)) : Set ↥subAr) := by
      ext ⟨⟨m, s⟩, ⟨_, hs⟩⟩; simp only [mem_image, mem_range, mem_preimage, eSub]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, h⟩; exact ⟨x, congrArg Subtype.val h⟩
      · rintro ⟨x, hx⟩
        exact ⟨E.incl x, ⟨x, rfl⟩, Subtype.ext (by simpa [inclX] using hx)⟩
    rw [← himg]; exact E.negligible.of_homeomorph eSub
  let Phi : C(↥((Set.range inclX)ᶜ) × unitInterval, ↥((Set.range inclX)ᶜ)) :=
    ⟨fun p ↦ ⟨(p.1.1.1, σ p.2 * p.1.1.2), fun hmem ↦ by
        have hm : (p.1.1.1, σ p.2 * p.1.1.2) ∈
            Set.range E.incl ×ˢ (Set.univ : Set unitInterval) := hrgX ▸ hmem
        have hp1 : p.1.1 ∈ Set.range E.incl ×ˢ (Set.univ : Set unitInterval) :=
          ⟨hm.1, mem_univ _⟩
        rw [← hrgX] at hp1
        exact p.1.2 hp1⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_symm.comp continuous_snd).mul
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))).subtype_mk _⟩
  have happr : IsApproachingMap ((Set.range inclX) ×ˢ (Set.univ : Set unitInterval))
      (Set.range inclX) (Phi.comp ((complProdUnivHomeomorph (Set.range inclX)).symm :
        C(↥(((Set.range inclX) ×ˢ (Set.univ : Set unitInterval))ᶜ),
          ↥((Set.range inclX)ᶜ) × unitInterval))) := by
    rw [isApproachingMap_comp_complProdUnivHomeomorph_symm_iff]
    intro m t x hx hm
    obtain ⟨s₀, ns, hns, hs₀⟩ :=
      CompactSpace.tendsto_subseq (fun k ↦ σ (t k) * (m k).1.2)
    have hm1 : Tendsto (fun k ↦ (m (ns k)).1.1) atTop (𝓝 x.1) :=
      (continuous_fst.continuousAt.tendsto.comp hm).comp hns.tendsto_atTop
    refine ⟨(x.1, s₀), ?_, ns, hns, ?_⟩
    · rw [hrgX] at hx ⊢; exact ⟨hx.1, mem_univ s₀⟩
    · rw [nhds_prod_eq]; exact hm1.prodMk hs₀
  refine ⟨hce, ⟨⟨E.ambient × unitInterval, E.isAr.prod isAbsoluteRetractForMetrizable_unitInterval,
    inclX, hiX, hnegX, subAr, hsub_cl, hsub_ar, hinter, hnegA, Phi, happr, ?_, ?_, ?_⟩⟩⟩
  · intro ⟨⟨m, s⟩, h⟩; apply Subtype.ext; apply Prod.ext <;> simp [Phi]
  · intro ⟨⟨m, s⟩, h⟩; simp [Phi, subAr]
  · intro ⟨⟨m, s⟩, h⟩ t ⟨_, hs⟩
    have hs0 : s = 0 := mem_singleton_iff.mp hs
    subst hs0; apply Subtype.ext; apply Prod.ext <;> simp [Phi]

/-! ### 3. Proposition 3.3 and Corollary 3.4 (Extending Pushing Homotopies) -/

/-- Proposition 3.3 (`H_extend`): given an AR `M`, closed subsets `L X ⊆ M`, a pushing homotopy
`H` for `X ⊆ M`, and a pushing homotopy `G` for `L ∩ X ⊆ L`, there exists a pushing homotopy
`F` for `X ⊆ M` extending `G` on `L × [0, 1]`. -/
theorem h_extend_homotopy {M : Type*} [TopologicalSpace M] [MetrizableSpace M]
    (hM : IsAbsoluteRetractForMetrizable M) {L X : Set M} (hL : IsClosed L)
    (H : C(M × unitInterval, M)) (hH0 : ∀ m : M, H (m, 0) = m)
    (hHpos : ∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (G : C(↥L × unitInterval, ↥L)) (hG0 : ∀ l : ↥L, G (l, 0) = l)
    (hGpos : ∀ (l : ↥L) (t : unitInterval), 0 < (t : ℝ) → (G (l, t) : M) ∉ L ∩ X) :
    ∃ F : C(M × unitInterval, M),
      (∀ m : M, F (m, 0) = m) ∧
      (∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → F (m, t) ∉ X) ∧
      (∀ (l : ↥L) (t : unitInterval), F (l.1, t) = (G (l, t) : M)) := by
  classical
  let B : Set (M × unitInterval) :=
    (Set.univ : Set M) ×ˢ ({(0 : unitInterval)} : Set unitInterval) ∪
      L ×ˢ (Set.univ : Set unitInterval)
  have hB : IsClosed B := (isClosed_univ.prod isClosed_singleton).union (hL.prod isClosed_univ)
  have hmemL : ∀ p : ↥B, p.1.2 ≠ 0 → p.1.1 ∈ L := fun p hp0 ↦ by
    rcases p.2 with ⟨_, h0⟩ | ⟨hl, _⟩
    · exact False.elim (hp0 (mem_singleton_iff.mp h0))
    · exact hl
  let gFun : ↥B → M := fun p ↦
    if hp0 : p.1.2 = 0 then p.1.1 else (G (⟨p.1.1, hmemL p hp0⟩, p.1.2) : M)
  have hg_zero : ∀ p : ↥B, p.1.2 = 0 → gFun p = p.1.1 := fun p h0 ↦ by
    dsimp [gFun]; split_ifs; rfl
  have hg_L : ∀ (p : ↥B) (hl : p.1.1 ∈ L), gFun p = (G (⟨p.1.1, hl⟩, p.1.2) : M) := fun p hl ↦ by
    dsimp [gFun]; split_ifs with hp0
    · rw [hp0, hG0]
    · rfl
  let B₀ : Set ↥B := {p | p.1.2 = 0}
  let BL : Set ↥B := {p | p.1.1 ∈ L}
  have hB₀ : IsClosed B₀ :=
    isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hBL : IsClosed BL := hL.preimage (continuous_fst.comp continuous_subtype_val)
  have hcov : B₀ ∪ BL = Set.univ := Set.ext fun p ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
    rcases p.2 with ⟨_, h0⟩ | ⟨hl, _⟩
    · exact Or.inl (mem_singleton_iff.mp h0)
    · exact Or.inr hl⟩
  have hgB₀ : ContinuousOn gFun B₀ :=
    (continuous_fst.comp continuous_subtype_val).continuousOn.congr hg_zero
  have hgBL : ContinuousOn gFun BL := continuousOn_iff_continuous_domRestrict.mpr <|
    (continuous_subtype_val.comp (G.continuous.comp
      (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
        fun q : ↥BL ↦ q.2).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))))).congr
      fun q ↦ (hg_L q.1 q.2).symm
  obtain ⟨F', hF'⟩ := hM.exists_extension hB
    ⟨gFun, continuous_of_closed_cover hB₀ hBL hcov hgB₀ hgBL⟩
  obtain ⟨h, hh⟩ := exists_continuous_eq_zero_iff_of_isClosed hB
  let F : C(M × unitInterval, M) := H.comp (F'.prodMk h)
  have hF_B : ∀ p : ↥B, F p.1 = gFun p := fun p ↦ by
    change H (F' p.1, h p.1) = gFun p
    rw [(hh p.1).mpr p.2, hH0]; exact congrFun (congrArg DFunLike.coe hF') p
  have hF0 : ∀ m : M, F (m, 0) = m := fun m ↦
    (hF_B ⟨(m, 0), Or.inl ⟨mem_univ m, rfl⟩⟩).trans (hg_zero _ rfl)
  have hFL : ∀ (l : ↥L) (t : unitInterval), F (l.1, t) = (G (l, t) : M) := fun l t ↦
    (hF_B ⟨(l.1, t), Or.inr ⟨l.2, mem_univ t⟩⟩).trans (hg_L _ l.2)
  refine ⟨F, hF0, fun m t ht hmX ↦ ?_, hFL⟩
  by_cases hpB : (m, t) ∈ B
  · rcases hpB with ⟨_, h0⟩ | ⟨hl, _⟩
    · exact ht.ne' (congrArg Subtype.val (mem_singleton_iff.mp h0))
    · rw [hFL ⟨m, hl⟩ t] at hmX
      exact hGpos ⟨m, hl⟩ t ht ⟨(G (⟨m, hl⟩, t)).2, hmX⟩
  · have hne : h (m, t) ≠ 0 := fun h0 ↦ hpB ((hh (m, t)).mp h0)
    exact hHpos (F' (m, t)) (h (m, t))
      (lt_of_le_of_ne (h (m, t)).2.1 fun h0 ↦ hne (Subtype.ext h0.symm)) hmX

/-- Corollary 3.4 (`single_H`, pair form): if `X` is deformation-negligible in an AR `M`, `L ⊆ M`
is closed, and `L ∩ X` is deformation-negligible in `L`, then a single homotopy `H : M × I → M`
pushes `M` off `X` while preserving `L`. -/
theorem exists_joint_deformation_homotopy {M : Type*} [TopologicalSpace M] [MetrizableSpace M]
    (hM : IsAbsoluteRetractForMetrizable M) {L X : Set M} (hL : IsClosed L)
    (hX : IsDeformationNegligible X)
    (hA : IsDeformationNegligible (Subtype.val ⁻¹' X : Set ↥L)) :
    ∃ H : C(M × unitInterval, M),
      (∀ m : M, H (m, 0) = m) ∧
      (∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X) ∧
      (∀ (l : ↥L) (t : unitInterval), H (l.1, t) ∈ L) := by
  obtain ⟨H, hH0, hHpos⟩ := hX.exists_homotopy
  obtain ⟨G, hG0, hGpos⟩ := hA.exists_homotopy
  obtain ⟨F, hF0, hFpos, hFL⟩ := h_extend_homotopy hM hL H hH0 hHpos G hG0
    fun l t ht hmem ↦ hGpos l t ht hmem.2
  exact ⟨F, hF0, hFpos, fun l t ↦ (hFL l t) ▸ (G (l, t)).2⟩

/-- Corollary 3.4 (`single_H`, FDR-witness form): every `w : FdrWitness i` admits a single pushing
homotopy `H : w.ambient × I → w.ambient` pushing `w.ambient` off `Set.range w.inclX` while
preserving `w.subAr`. -/
theorem FdrWitness.exists_joint_homotopy {A X : Type u} [TopologicalSpace A] [TopologicalSpace X]
    {i : C(A, X)} (w : FdrWitness i) :
    ∃ H : C(w.ambient × unitInterval, w.ambient),
      (∀ m : w.ambient, H (m, 0) = m) ∧
      (∀ (m : w.ambient) (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ Set.range w.inclX) ∧
      (∀ (l : ↥w.subAr) (t : unitInterval), H (l.1, t) ∈ w.subAr) := by
  have hpre : (Subtype.val ⁻¹' Set.range w.inclX : Set ↥w.subAr) =
      (Subtype.val ⁻¹' Set.range (w.inclX.comp i) : Set ↥w.subAr) := by
    rw [← w.range_inclA]; exact w.subtypeVal_preimage_range_inclX
  exact exists_joint_deformation_homotopy w.isAr w.isClosed_subAr w.negX (hpre ▸ w.negA)

/-! ### 4. Lemmas 3.5 and 3.6 (Deformation-Negligibility in Mapping Cylinders) -/

private lemma exists_slowed_homotopy {M N : Type*} [MetricSpace M] [MetricSpace N]
    {X L : Set M} (hL : IsClosed L) (H : C(M × unitInterval, M))
    (hH0 : ∀ m : M, H (m, 0) = m)
    (hHpos : ∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hHL : ∀ (l : ↥L) (t : unitInterval), H (l.1, t) ∈ L) (f : C(↥L, N)) :
    ∃ (H' : C(M × unitInterval, M))
      (_ : ∀ m : M, H' (m, 0) = m)
      (_ : ∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → H' (m, t) ∉ X)
      (hH'L : ∀ (l : ↥L) (t : unitInterval), H' (l.1, t) ∈ L),
      ∀ (l : ↥L) (t : unitInterval), dist (f ⟨H' (l.1, t), hH'L l t⟩) (f l) ≤ (t : ℝ) := by
  classical
  let C₁ : Set (M × unitInterval × unitInterval) := {q | q.2.1 = 0}
  let ιL : ↥L × unitInterval × unitInterval → M × unitInterval × unitInterval :=
    fun q ↦ (q.1.1, q.2.1, q.2.2)
  have hιL : Topology.IsClosedEmbedding ιL :=
    hL.isClosedEmbedding_subtypeVal.prodMap Topology.IsClosedEmbedding.id
  let HL : C(↥L × unitInterval, ↥L) :=
    ⟨fun p ↦ ⟨H (p.1.1, p.2), hHL p.1 p.2⟩,
      (H.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _⟩
  let D : Set (↥L × unitInterval × unitInterval) :=
    {q | (q.2.1 : ℝ) ≤ dist (f (HL (q.1, q.2.2))) (f q.1)}
  have hD : IsClosed D := isClosed_le
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    ((f.continuous.comp (HL.continuous.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).dist
      (f.continuous.comp continuous_fst))
  let C : Set (M × unitInterval × unitInterval) := C₁ ∪ ιL '' D
  have hC : IsClosed C :=
    (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).union
      (hιL.isClosedMap _ hD)
  have hC_zero : ∀ m : M, (m, (0 : unitInterval), (0 : unitInterval)) ∈ C := fun _ ↦ Or.inl rfl
  have hinf_le : ∀ (m : M) (t : unitInterval), Metric.infDist (m, t, (0 : unitInterval)) C ≤ t :=
    fun m t ↦ (Metric.infDist_le_dist_of_mem (hC_zero m)).trans <| by
      simp [Prod.dist_eq, Subtype.dist_eq, abs_of_nonneg t.2.1, t.2.1]
  let δ : C(M × unitInterval, unitInterval) :=
    ⟨fun p ↦ ⟨Metric.infDist (p.1, p.2, (0 : unitInterval)) C / 2,
        div_nonneg Metric.infDist_nonneg (by norm_num),
        by linarith [hinf_le p.1 p.2, p.2.2.2]⟩,
      ((Metric.continuous_infDist_pt (s := C)).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)) |>.div_const 2).subtype_mk
        _⟩
  let H' : C(M × unitInterval, M) := H.comp (ContinuousMap.fst.prodMk δ)
  have hδ0 : ∀ m : M, δ (m, 0) = 0 := fun m ↦ Subtype.ext <| by
    change Metric.infDist (m, (0 : unitInterval), (0 : unitInterval)) C / 2 = 0
    rw [Metric.infDist_zero_of_mem (hC_zero m), zero_div]
  have hδ_pos : ∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → 0 < (δ (m, t) : ℝ) := fun m t ht ↦ by
    have hnot : (m, t, (0 : unitInterval)) ∉ C := by
      rintro (h0 | ⟨⟨l, t', p'⟩, hmem, heq⟩)
      · exact ht.ne' (congrArg Subtype.val h0)
      · have htt : t' = t := congrArg (fun q ↦ q.2.1) heq
        have hp0 : p' = 0 := congrArg (fun q ↦ q.2.2) heq
        subst htt; subst hp0
        have hHL0 : HL (l, 0) = l := Subtype.ext (hH0 l.1)
        simp only [D, mem_ofPred_eq, hHL0, dist_self] at hmem
        linarith
    have hpos : 0 < Metric.infDist (m, t, (0 : unitInterval)) C :=
      lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
        hnot ((hC.mem_iff_infDist_zero ⟨_, hC_zero m⟩).mpr h0.symm)
    change 0 < Metric.infDist (m, t, (0 : unitInterval)) C / 2; linarith
  refine ⟨H', fun m ↦ by change H (m, δ (m, 0)) = m; rw [hδ0 m, hH0 m],
    fun m t ht ↦ hHpos m (δ (m, t)) (hδ_pos m t ht),
    fun l t ↦ hHL l (δ (l.1, t)), fun l t ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmemC : (l.1, t, δ (l.1, t)) ∈ C := Or.inr ⟨(l, t, δ (l.1, t)), hlt.le, rfl⟩
  have hdist : Metric.infDist (l.1, t, (0 : unitInterval)) C ≤ (δ (l.1, t) : ℝ) :=
    (Metric.infDist_le_dist_of_mem hmemC).trans <| by
      simp [Prod.dist_eq, Subtype.dist_eq, abs_of_nonneg (δ (l.1, t)).2.1, (δ (l.1, t)).2.1]
  have hinf0 : Metric.infDist (l.1, t, (0 : unitInterval)) C = 0 := by
    have hnonneg := Metric.infDist_nonneg (x := (l.1, t, (0 : unitInterval))) (s := C)
    change _ ≤ Metric.infDist (l.1, t, (0 : unitInterval)) C / 2 at hdist
    linarith
  have hδz : δ (l.1, t) = 0 :=
    Subtype.ext (by change Metric.infDist _ C / 2 = 0; rw [hinf0]; norm_num)
  have hH'eq : H' (l.1, t) = l.1 := by change H (l.1, δ (l.1, t)) = l.1; rw [hδz, hH0 l.1]
  have hfeq : f ⟨H' (l.1, t), hHL l (δ (l.1, t))⟩ = f l := congrArg f (Subtype.ext hH'eq)
  rw [hfeq, dist_self] at hlt; linarith [t.2.1]

/-- Lemma 3.5 (`negl_mc`, partial mapping cylinder form): if `Y ⊆ N` is deformation-negligible,
`X, L ⊆ M` are closed, `H` pushes `M` off `X` while preserving `L`, and `f : L → N` satisfies
`f ⁻¹' Y = Subtype.val ⁻¹' X`, then the image of $MC_X(f|_{L \cap X})$ is deformation-negligible
in $MC_M(f)$. -/
theorem isDeformationNegligible_partialCylinder_subspaceMap {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    {Y : Set N} (hY : IsDeformationNegligible Y) {X L : Set M} (hX : IsClosed X)
    (hL : IsClosed L) (H : C(M × unitInterval, M)) (hH0 : ∀ m : M, H (m, 0) = m)
    (hHpos : ∀ (m : M) (t : unitInterval), 0 < (t : ℝ) → H (m, t) ∉ X)
    (hHL : ∀ (l : ↥L) (t : unitInterval), H (l.1, t) ∈ L) (f : C(↥L, N))
    (hf_pre : f ⁻¹' Y = (Subtype.val ⁻¹' X : Set ↥L)) :
    IsDeformationNegligible
      (Set.range (PartialMetrizableCylinder.subspaceMap X Y L f
        fun l hl ↦ by rw [← mem_preimage, hf_pre]; exact hl)) := by
  classical
  let : MetricSpace M := metrizableSpaceMetric M
  let : MetricSpace N := metrizableSpaceMetric N
  have hfXY : ∀ l : ↥L, l.1 ∈ X → f l ∈ Y := fun l hl ↦ by rw [← mem_preimage, hf_pre]; exact hl
  have hcl : IsClosed (Set.range (PartialMetrizableCylinder.subspaceMap X Y L f hfXY)) :=
    (PartialMetrizableCylinder.isClosedEmbedding_subspaceMap hX hY.isClosed L f hfXY).isClosed_range
  obtain ⟨G, hG0, hGpos⟩ := hY.exists_homotopy
  obtain ⟨H', hH'0, hH'pos, hH'L, hH'dist⟩ := exists_slowed_homotopy hL H hH0 hHpos hHL f
  let H'L : C(↥L × unitInterval, ↥L) :=
    ⟨fun p ↦ ⟨H' (p.1.1, p.2), hH'L p.1 p.2⟩,
      (H'.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)).subtype_mk _⟩
  let clampI (r : ℝ) : unitInterval := ⟨max 0 (min r 1), le_max_left _ _,
    max_le zero_le_one (min_le_right _ _)⟩
  have hclamp_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampI r : ℝ) = r := by
    simp [clampI, min_eq_left h1, max_eq_right h0]
  let Ffun : PartialMetrizableCylinder L f × unitInterval → PartialMetrizableCylinder L f :=
    fun p ↦
      if h0 : p.1.height = 0 then
        match p.1.toJoin with
        | MetrizableJoin.right n => PartialMetrizableCylinder.mkBase (G (n, p.2))
        | _ => p.1
      else if h1 : p.1.height = 1 then
        match p.1.toJoin with
        | MetrizableJoin.left m => PartialMetrizableCylinder.mkTop (H' (m, p.2))
        | _ => p.1
      else
        match p.1.toJoin with
        | MetrizableJoin.mid m _ _ =>
          if hmL : m ∈ L then
            if hle : 2 * (p.1.height : ℝ) ≤ (p.2 : ℝ) then
              PartialMetrizableCylinder.mkBase
                (G (f (H'L (⟨m, hmL⟩, clampI (2 * (p.1.height : ℝ)))),
                  clampI ((p.2 : ℝ) - 2 * (p.1.height : ℝ))))
            else
              PartialMetrizableCylinder.mkPair (H'L (⟨m, hmL⟩, p.2))
                (clampI ((2 * (p.1.height : ℝ) - (p.2 : ℝ)) / (2 - (p.2 : ℝ))))
          else p.1
        | _ => p.1
  have hF_top (m : M) (t : unitInterval) :
      Ffun (PartialMetrizableCylinder.mkTop m, t) =
        PartialMetrizableCylinder.mkTop (H' (m, t)) := by
    simp [Ffun, PartialMetrizableCylinder.height_mkTop, PartialMetrizableCylinder.toJoin_mkTop]
  have hF_base (n : N) (t : unitInterval) :
      Ffun (PartialMetrizableCylinder.mkBase n, t) =
        PartialMetrizableCylinder.mkBase (G (n, t)) := by
    simp [Ffun, PartialMetrizableCylinder.height_mkBase, PartialMetrizableCylinder.toJoin_mkBase]
  have hF_cyl (l : ↥L) (s : Set.Ioc (0 : ℝ) 1) (t : unitInterval) :
      Ffun (PartialMetrizableCylinder.mkCyl l s, t) =
        if 2 * s.1 ≤ (t : ℝ) then
          PartialMetrizableCylinder.mkBase
            (G (f (H'L (l, clampI (2 * s.1))), clampI ((t : ℝ) - 2 * s.1)))
        else
          PartialMetrizableCylinder.mkPair (H'L (l, t))
            (clampI ((2 * s.1 - (t : ℝ)) / (2 - (t : ℝ)))) := by
    by_cases hs1 : s.1 = 1
    · have hgt : ¬ 2 * s.1 ≤ (t : ℝ) := by linarith [t.2.2]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt h),
        PartialMetrizableCylinder.mkCyl_of_eq_one l hs1, hF_top]
      have hdiv : (2 * s.1 - (t : ℝ)) / (2 - (t : ℝ)) = 1 := by
        rw [hs1, mul_one]; exact div_self (by linarith [t.2.2])
      have hc1 : clampI ((2 * s.1 - (t : ℝ)) / (2 - (t : ℝ))) = 1 :=
        Subtype.ext (by rw [hdiv]; exact hclamp_eq zero_le_one le_rfl)
      rw [hc1, PartialMetrizableCylinder.mkPair_one]; rfl
    · have hlt : s.1 < 1 := lt_of_le_of_ne (mem_Ioc.mp s.2).2 hs1
      have hs0 : (PartialMetrizableCylinder.mkCyl (L := L) (f := f) l s).height ≠ 0 := by
        intro h0
        have h0' : s.1 = 0 := by
          simpa [PartialMetrizableCylinder.height_mkCyl] using congrArg Subtype.val h0
        exact (mem_Ioc.mp s.2).1.ne' h0'
      have hs1' : (PartialMetrizableCylinder.mkCyl (L := L) (f := f) l s).height ≠ 1 := by
        intro h1
        have h1' : s.1 = 1 := by
          simpa [PartialMetrizableCylinder.height_mkCyl] using congrArg Subtype.val h1
        exact hs1 h1'
      dsimp only [Ffun]
      rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hs0 h),
        dite_eq_right_iff.mpr fun h ↦ False.elim (hs1' h),
        PartialMetrizableCylinder.toJoin_mkCyl_of_lt hlt]
      simp [PartialMetrizableCylinder.height_mkCyl, l.2]
  have hF0 : ∀ z : PartialMetrizableCylinder L f, Ffun (z, 0) = z := fun z ↦ by
    induction z using PartialMetrizableCylinder.ind with
    | top m => rw [hF_top, hH'0]
    | base n => rw [hF_base, hG0]
    | cyl l s hs =>
      rw [hF_cyl, ite_eq_right_iff.mpr fun h ↦ by
        simp only [Icc.coe_zero] at h; linarith [(mem_Ioc.mp s.2).1]]
      have hdiv : (2 * s.1 - ((0 : unitInterval) : ℝ)) / (2 - ((0 : unitInterval) : ℝ)) = s.1 := by
        simp
      have hc : clampI ((2 * s.1 - ((0 : unitInterval) : ℝ)) / (2 - ((0 : unitInterval) : ℝ))) =
          ⟨s.1, (mem_Ioc.mp s.2).1.le, (mem_Ioc.mp s.2).2⟩ :=
        Subtype.ext (by rw [hdiv]; exact hclamp_eq (mem_Ioc.mp s.2).1.le (mem_Ioc.mp s.2).2)
      rw [hc, PartialMetrizableCylinder.mkPair_of_pos _ (mem_Ioc.mp s.2).1]
      exact congrArg (fun l' ↦ PartialMetrizableCylinder.mkCyl l' s) (Subtype.ext (hH'0 l.1))
  have hFpos : ∀ (z : PartialMetrizableCylinder L f) (t : unitInterval), 0 < (t : ℝ) →
      Ffun (z, t) ∉ Set.range (PartialMetrizableCylinder.subspaceMap X Y L f hfXY) := by
    intro z t ht hmem
    rw [PartialMetrizableCylinder.mem_range_subspaceMap_iff] at hmem
    induction z using PartialMetrizableCylinder.ind with
    | top m =>
      rw [hF_top] at hmem
      rcases hmem with ⟨x, hx, heq⟩ | ⟨y, _, heq⟩ | ⟨l, s, hl, heq⟩
      · exact hH'pos m t ht ((PartialMetrizableCylinder.mkTop_inj.mp heq).symm ▸ hx)
      · exact PartialMetrizableCylinder.mkTop_ne_mkBase _ _ heq
      · exact hH'pos m t ht ((PartialMetrizableCylinder.mkCyl_eq_mkTop_iff.mp heq.symm).1 ▸ hl)
    | base n =>
      rw [hF_base] at hmem
      rcases hmem with ⟨x, _, heq⟩ | ⟨y, hy, heq⟩ | ⟨l, s, _, heq⟩
      · exact PartialMetrizableCylinder.mkTop_ne_mkBase _ _ heq.symm
      · exact hGpos n t ht ((PartialMetrizableCylinder.mkBase_inj.mp heq).symm ▸ hy)
      · exact PartialMetrizableCylinder.mkCyl_ne_mkBase _ _ _ heq.symm
    | cyl l s hs =>
      rw [hF_cyl] at hmem; split_ifs at hmem with hle
      · rcases hmem with ⟨x, _, heq⟩ | ⟨y, hy, heq⟩ | ⟨l', s', _, heq⟩
        · exact PartialMetrizableCylinder.mkTop_ne_mkBase _ _ heq.symm
        · have hGmem : G (f (H'L (l, clampI (2 * s.1))), clampI ((t : ℝ) - 2 * s.1)) ∈ Y :=
            (PartialMetrizableCylinder.mkBase_inj.mp heq).symm ▸ hy
          by_cases hlt : 2 * s.1 < (t : ℝ)
          · have hdt : 0 < (clampI ((t : ℝ) - 2 * s.1) : ℝ) := by
              rw [hclamp_eq (by linarith) (by linarith [(mem_Ioc.mp s.2).1, t.2.2])]; linarith
            exact hGpos _ _ hdt hGmem
          · have heq' : 2 * s.1 = (t : ℝ) := le_antisymm hle (not_lt.mp hlt)
            have hc0 : clampI ((t : ℝ) - 2 * s.1) = 0 :=
              Subtype.ext (by rw [heq', sub_self]; exact hclamp_eq le_rfl zero_le_one)
            rw [hc0, hG0] at hGmem
            have h2s : 0 < (clampI (2 * s.1) : ℝ) := by
              rw [hclamp_eq (by linarith [(mem_Ioc.mp s.2).1]) (by linarith [t.2.2])]
              linarith [(mem_Ioc.mp s.2).1]
            have hXmem : (H'L (l, clampI (2 * s.1)) : M) ∈ X := by
              have : H'L (l, clampI (2 * s.1)) ∈ f ⁻¹' Y := hGmem
              rw [hf_pre] at this; exact this
            exact hH'pos l.1 (clampI (2 * s.1)) h2s hXmem
        · exact PartialMetrizableCylinder.mkCyl_ne_mkBase _ _ _ heq.symm
      · have hpos : 0 < (clampI ((2 * s.1 - (t : ℝ)) / (2 - (t : ℝ))) : ℝ) := by
          have hd0 : 0 < (2 * s.1 - (t : ℝ)) / (2 - (t : ℝ)) :=
            div_pos (by linarith) (by linarith [t.2.2])
          have hd1 : (2 * s.1 - (t : ℝ)) / (2 - (t : ℝ)) ≤ 1 :=
            (div_le_one (by linarith [t.2.2])).mpr (by linarith [(mem_Ioc.mp s.2).2])
          rw [hclamp_eq hd0.le hd1]; exact hd0
        rw [PartialMetrizableCylinder.mkPair_of_pos _ hpos] at hmem
        rcases hmem with ⟨x, hx, heq⟩ | ⟨y, _, heq⟩ | ⟨l', s', hl', heq⟩
        · have hxeq : H' (l.1, t) = x := (PartialMetrizableCylinder.mkCyl_eq_mkTop_iff.mp heq).1
          exact hH'pos l.1 t ht (hxeq.symm ▸ hx)
        · exact PartialMetrizableCylinder.mkCyl_ne_mkBase _ _ _ heq
        · have hleq : H' (l.1, t) = l'.1 :=
            congrArg Subtype.val (PartialMetrizableCylinder.mkCyl_inj.mp heq).1
          exact hH'pos l.1 t ht (hleq.symm ▸ hl')
  have hF_height_le (z : PartialMetrizableCylinder L f) (t : unitInterval) :
      ((Ffun (z, t)).height : ℝ) ≤ (z.height : ℝ) := by
    induction z using PartialMetrizableCylinder.ind with
    | top m => simp [hF_top]
    | base n => simp [hF_base]
    | cyl l s hs =>
      rw [hF_cyl, PartialMetrizableCylinder.height_mkCyl]; split_ifs with hle
      · rw [PartialMetrizableCylinder.height_mkBase, Icc.coe_zero]; exact (mem_Ioc.mp s.2).1.le
      · rw [PartialMetrizableCylinder.height_mkPair]
        have hd0 : 0 ≤ (2 * s.1 - (t : ℝ)) / (2 - (t : ℝ)) :=
          div_nonneg (by linarith) (by linarith [t.2.2])
        have hd1 : (2 * s.1 - (t : ℝ)) / (2 - (t : ℝ)) ≤ 1 :=
          (div_le_one (by linarith [t.2.2])).mpr (by linarith [(mem_Ioc.mp s.2).2])
        rw [hclamp_eq hd0 hd1, div_le_iff₀ (by linarith [t.2.2])]
        have hmul : s.1 * (t : ℝ) ≤ 1 * (t : ℝ) :=
          mul_le_mul_of_nonneg_right (mem_Ioc.mp s.2).2 t.2.1
        linarith
  have hF_cont : Continuous Ffun := by
    rw [continuous_iff_seqContinuous]
    intro p ⟨q1, q2⟩ hp
    have hz : Tendsto (fun k ↦ (p k).1) atTop (𝓝 q1) :=
      continuous_fst.continuousAt.tendsto.comp hp
    have ht : Tendsto (fun k ↦ (p k).2) atTop (𝓝 q2) :=
      continuous_snd.continuousAt.tendsto.comp hp
    have htR : Tendsto (fun k ↦ ((p k).2 : ℝ)) atTop (𝓝 (q2 : ℝ)) :=
      continuous_subtype_val.continuousAt.tendsto.comp ht
    have hFp (k : ℕ) : (Ffun ∘ p) k = Ffun ((p k).1, (p k).2) := rfl
    induction q1 using PartialMetrizableCylinder.ind with
    | top m =>
      rw [PartialMetrizableCylinder.tendsto_mkTop_iff_seq] at hz
      have hgt : ∀ᶠ k in atTop, (1 / 2 : ℝ) < ((p k).1.height : ℝ) :=
        hz.1.eventually (Ioi_mem_nhds (by norm_num))
      rw [hF_top, PartialMetrizableCylinder.tendsto_mkTop_iff_seq]
      refine ⟨?_, ?_⟩
      · have hfrac : Tendsto (fun k ↦ (2 * ((p k).1.height : ℝ) - ((p k).2 : ℝ)) /
            (2 - ((p k).2 : ℝ))) atTop (𝓝 ((2 * (1 : ℝ) - (q2 : ℝ)) / (2 - (q2 : ℝ)))) :=
          ((tendsto_const_nhds.mul hz.1).sub htR).div
            (tendsto_const_nhds.sub htR) (by linarith [q2.2.2])
        have h1 : (2 * (1 : ℝ) - (q2 : ℝ)) / (2 - (q2 : ℝ)) = 1 := by
          rw [mul_one]; exact div_self (by linarith [q2.2.2])
        rw [h1] at hfrac
        refine hfrac.congr' (hgt.mono fun k hk ↦ ?_)
        dsimp only; rw [hFp]
        induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
        | top mk =>
          rw [hF_top, PartialMetrizableCylinder.height_mkTop,
            PartialMetrizableCylinder.height_mkTop, Icc.coe_one, mul_one]
          have hne : (2 : ℝ) - ((p k).2 : ℝ) ≠ 0 := by linarith [(p k).2.2.2]
          exact div_self hne
        | base nk =>
          exfalso; rw [hpk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
          linarith
        | cyl lk sk hsk =>
          rw [hpk, PartialMetrizableCylinder.height_mkCyl] at hk
          rw [hF_cyl, ite_eq_right_iff.mpr fun h ↦ by linarith [(p k).2.2.2],
            PartialMetrizableCylinder.height_mkCyl, PartialMetrizableCylinder.height_mkPair]
          exact (hclamp_eq (div_nonneg (by linarith [(p k).2.2.2]) (by linarith [(p k).2.2.2]))
            ((div_le_one (by linarith [(p k).2.2.2])).mpr (by linarith [(mem_Ioc.mp sk.2).2]))).symm
      · have hHlim : Tendsto (fun k ↦ H' ((p k).1.toJoin.leftProj m, (p k).2)) atTop
            (𝓝 (H' (m, q2))) := H'.continuous.continuousAt.tendsto.comp (hz.2.prodMk_nhds ht)
        refine hHlim.congr' (hgt.mono fun k hk ↦ ?_)
        dsimp only; rw [hFp]
        induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
        | top mk =>
          rw [hF_top, PartialMetrizableCylinder.toJoin_mkTop, MetrizableJoin.leftProj_left,
            PartialMetrizableCylinder.toJoin_mkTop, MetrizableJoin.leftProj_left]
        | base nk =>
          exfalso; rw [hpk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
          linarith
        | cyl lk sk hsk =>
          rw [hpk, PartialMetrizableCylinder.height_mkCyl] at hk
          have hpos : 0 < (clampI ((2 * sk.1 - ((p k).2 : ℝ)) / (2 - ((p k).2 : ℝ))) : ℝ) := by
            rw [hclamp_eq (div_nonneg (by linarith [(p k).2.2.2]) (by linarith [(p k).2.2.2]))
              ((div_le_one (by linarith [(p k).2.2.2])).mpr (by linarith [(mem_Ioc.mp sk.2).2]))]
            exact div_pos (by linarith [(p k).2.2.2]) (by linarith [(p k).2.2.2])
          rw [hF_cyl, ite_eq_right_iff.mpr fun h ↦ by linarith [(p k).2.2.2],
            PartialMetrizableCylinder.mkPair_of_pos _ hpos,
            PartialMetrizableCylinder.leftProj_mkCyl, PartialMetrizableCylinder.leftProj_mkCyl]
          rfl
    | base n =>
      rw [PartialMetrizableCylinder.tendsto_mkBase_iff_seq] at hz
      rw [hF_base, PartialMetrizableCylinder.tendsto_mkBase_iff_seq]
      refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz.1
        (fun k ↦ (Ffun (p k)).height.2.1) (fun k ↦ hF_height_le (p k).1 (p k).2), ?_⟩
      have hlt1 : ∀ᶠ k in atTop, ((p k).1.height : ℝ) < 1 :=
        hz.1.eventually (Iio_mem_nhds zero_lt_one)
      rw [Metric.tendsto_atTop]; intro ε hε
      have hGcont : ContinuousAt (fun x : N × unitInterval ↦ G x) (n, q2) :=
        G.continuous.continuousAt
      obtain ⟨δG, hδG, hGball⟩ := Metric.continuousAt_iff.mp hGcont ε hε
      have hev_r : ∀ᶠ k in atTop,
          dist ((p k).1.toJoin.rightProj n) n < min (δG / 2) (ε / 2) :=
        eventually_atTop.mpr (Metric.tendsto_atTop.mp hz.2 (min (δG / 2) (ε / 2))
          (lt_min (half_pos hδG) (half_pos hε)))
      have hev_h : ∀ᶠ k in atTop, ((p k).1.height : ℝ) < min (δG / 4) (ε / 4) :=
        hz.1.eventually (Iio_mem_nhds (lt_min (by positivity) (by positivity)))
      have hev_t : ∀ᶠ k in atTop, dist (p k).2 q2 < δG / 2 :=
        eventually_atTop.mpr (Metric.tendsto_atTop.mp ht (δG / 2) (half_pos hδG))
      have hev_branch : ∀ᶠ k in atTop,
          (q2 : ℝ) = 0 ∨ 2 * ((p k).1.height : ℝ) ≤ ((p k).2 : ℝ) := by
        by_cases hq0 : (q2 : ℝ) = 0
        · exact Eventually.of_forall fun _ ↦ Or.inl hq0
        · have hqpos : 0 < (q2 : ℝ) := lt_of_le_of_ne q2.2.1 (Ne.symm hq0)
          have ht_gt : ∀ᶠ k in atTop, (q2 : ℝ) / 2 < ((p k).2 : ℝ) :=
            htR.eventually (Ioi_mem_nhds (by linarith))
          have hh_lt : ∀ᶠ k in atTop, ((p k).1.height : ℝ) < (q2 : ℝ) / 4 :=
            hz.1.eventually (Iio_mem_nhds (by positivity))
          filter_upwards [ht_gt, hh_lt] with k htk hhk
          exact Or.inr (by linarith)
      have hall := (hlt1.and (hev_r.and (hev_h.and (hev_t.and hev_branch))))
      rw [eventually_atTop] at hall
      obtain ⟨K, hK⟩ := hall
      refine ⟨K, fun k hk ↦ ?_⟩
      obtain ⟨hlt1k, hrk, hhk, htk, hbk⟩ := hK k hk
      rw [hFp]
      induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
      | top mk =>
        exfalso; rw [hpk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hlt1k
        exact lt_irrefl 1 hlt1k
      | base nk =>
        rw [hpk, PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.rightProj_right] at hrk
        rw [hF_base, PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.rightProj_right]
        exact hGball (max_lt (lt_of_lt_of_le hrk ((min_le_left _ _).trans (by linarith)))
          (lt_of_lt_of_le htk (by linarith)))
      | cyl lk sk hsk =>
        rw [hpk, PartialMetrizableCylinder.height_mkCyl] at hhk hbk hlt1k
        rw [hpk, PartialMetrizableCylinder.rightProj_mkCyl_of_lt n hsk] at hrk
        rw [hF_cyl]; split_ifs with hle
        · rw [PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.rightProj_right]
          have h2s_eq : (clampI (2 * sk.1) : ℝ) = 2 * sk.1 :=
            hclamp_eq (by linarith [(mem_Ioc.mp sk.2).1]) (by linarith [(p k).2.2.2])
          have hdt_eq : (clampI (((p k).2 : ℝ) - 2 * sk.1) : ℝ) = ((p k).2 : ℝ) - 2 * sk.1 :=
            hclamp_eq (by linarith) (by linarith [(mem_Ioc.mp sk.2).1, (p k).2.2.2])
          have hd1 : dist (f (H'L (lk, clampI (2 * sk.1)))) n < δG := by
            have hdist : dist (f (H'L (lk, clampI (2 * sk.1)))) (f lk) ≤
                (clampI (2 * sk.1) : ℝ) := hH'dist lk (clampI (2 * sk.1))
            calc dist (f (H'L (lk, clampI (2 * sk.1)))) n
                ≤ dist (f (H'L (lk, clampI (2 * sk.1)))) (f lk) + dist (f lk) n :=
                  dist_triangle _ _ _
              _ ≤ (clampI (2 * sk.1) : ℝ) + dist (f lk) n := by linarith
              _ = 2 * sk.1 + dist (f lk) n := by rw [h2s_eq]
              _ < δG := by
                  have h1 : sk.1 < δG / 4 := lt_of_lt_of_le hhk (min_le_left _ _)
                  have h2 : dist (f lk) n < δG / 2 := lt_of_lt_of_le hrk (min_le_left _ _)
                  linarith
          have hd2 : dist (clampI (((p k).2 : ℝ) - 2 * sk.1)) q2 < δG := by
            rw [Subtype.dist_eq, hdt_eq]
            have ht' : |((p k).2 : ℝ) - (q2 : ℝ)| < δG / 2 := by
              simpa [Subtype.dist_eq, Real.dist_eq] using htk
            have h1 : sk.1 < δG / 4 := lt_of_lt_of_le hhk (min_le_left _ _)
            have h2 : 0 < sk.1 := (mem_Ioc.mp sk.2).1
            rw [Real.dist_eq, abs_lt]; rw [abs_lt] at ht'; constructor <;> linarith
          exact hGball (max_lt hd1 hd2)
        · have hq0 : (q2 : ℝ) = 0 := hbk.resolve_right hle
          have hq0' : q2 = 0 := Subtype.ext hq0
          rw [hq0', hG0]
          have hpos : 0 < (clampI ((2 * sk.1 - ((p k).2 : ℝ)) / (2 - ((p k).2 : ℝ))) : ℝ) := by
            rw [hclamp_eq (div_nonneg (by linarith) (by linarith [(p k).2.2.2]))
              ((div_le_one (by linarith [(p k).2.2.2])).mpr (by linarith [(mem_Ioc.mp sk.2).2]))]
            exact div_pos (by linarith) (by linarith [(p k).2.2.2])
          have hlt1' : (clampI ((2 * sk.1 - ((p k).2 : ℝ)) / (2 - ((p k).2 : ℝ))) : ℝ) < 1 := by
            rw [hclamp_eq (div_nonneg (by linarith) (by linarith [(p k).2.2.2]))
              ((div_le_one (by linarith [(p k).2.2.2])).mpr (by linarith [(mem_Ioc.mp sk.2).2]))]
            exact (div_lt_one (by linarith [(p k).2.2.2])).mpr (by linarith)
          rw [PartialMetrizableCylinder.mkPair_of_pos _ hpos,
            PartialMetrizableCylinder.rightProj_mkCyl_of_lt _ hlt1']
          have hdist : dist (f (H'L (lk, (p k).2))) (f lk) ≤ ((p k).2 : ℝ) := hH'dist lk (p k).2
          calc dist (f (H'L (lk, (p k).2))) n
              ≤ dist (f (H'L (lk, (p k).2))) (f lk) + dist (f lk) n := dist_triangle _ _ _
            _ ≤ ((p k).2 : ℝ) + dist (f lk) n := by linarith
            _ < 2 * sk.1 + dist (f lk) n := by linarith
            _ < ε := by
                have h1 : sk.1 < ε / 4 := lt_of_lt_of_le hhk (min_le_right _ _)
                have h2 : dist (f lk) n < ε / 2 := lt_of_lt_of_le hrk (min_le_right _ _)
                linarith
    | cyl l s hs =>
      rw [PartialMetrizableCylinder.tendsto_mkCyl_iff_seq hs] at hz
      have hIoo : ∀ᶠ k in atTop, ((p k).1.height : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        hz.1.eventually (isOpen_Ioo.mem_nhds ⟨(mem_Ioc.mp s.2).1, hs⟩)
      let lseq : ℕ → ↥L := fun k ↦
        if hk : (p k).1.toJoin.leftProj l.1 ∈ L then ⟨(p k).1.toJoin.leftProj l.1, hk⟩ else l
      have hl_mem : ∀ᶠ k in atTop, (p k).1.toJoin.leftProj l.1 ∈ L := by
        filter_upwards [hIoo] with k hk
        induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
        | top mk => exfalso; rw [hpk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hk
                    exact hk.2.ne rfl
        | base nk => exfalso; rw [hpk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
                     exact hk.1.ne' rfl
        | cyl lk sk _ => rw [PartialMetrizableCylinder.leftProj_mkCyl]; exact lk.2
      have hl_tend : Tendsto lseq atTop (𝓝 l) := by
        rw [tendsto_subtype_rng]
        refine hz.2.congr' (hl_mem.mono fun k hk ↦ ?_)
        dsimp [lseq]; split_ifs; rfl
      have hclamp_cont : Continuous clampI :=
        (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
      rcases lt_trichotomy (2 * s.1) (q2 : ℝ) with hlt | heq | hgt
      · have hev : ∀ᶠ k in atTop, 2 * ((p k).1.height : ℝ) ≤ ((p k).2 : ℝ) := by
          have hsub : Tendsto (fun k ↦ ((p k).2 : ℝ) - 2 * ((p k).1.height : ℝ)) atTop
              (𝓝 ((q2 : ℝ) - 2 * s.1)) := htR.sub (tendsto_const_nhds.mul hz.1)
          exact (hsub.eventually (Ioi_mem_nhds (a := (0 : ℝ)) (by linarith))).mono
            fun _ hk ↦ by linarith
        rw [hF_cyl, ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt.le)]
        have hlim : Tendsto (fun k ↦ PartialMetrizableCylinder.mkBase (L := L) (f := f)
            (G (f (H'L (lseq k, clampI (2 * ((p k).1.height : ℝ)))),
              clampI (((p k).2 : ℝ) - 2 * ((p k).1.height : ℝ))))) atTop
            (𝓝 (PartialMetrizableCylinder.mkBase
              (G (f (H'L (l, clampI (2 * s.1))), clampI ((q2 : ℝ) - 2 * s.1))))) :=
          PartialMetrizableCylinder.continuous_mkBase.continuousAt.tendsto.comp <|
            G.continuous.continuousAt.tendsto.comp <|
              ((f.continuous.continuousAt.tendsto.comp <| H'L.continuous.continuousAt.tendsto.comp
                (hl_tend.prodMk_nhds (hclamp_cont.continuousAt.tendsto.comp
                  (tendsto_const_nhds.mul hz.1)))).prodMk_nhds
                (hclamp_cont.continuousAt.tendsto.comp (htR.sub (tendsto_const_nhds.mul hz.1))))
        refine hlim.congr' ((hIoo.and hev).mono fun k ⟨hk, hlek⟩ ↦ ?_)
        rw [hFp]
        induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
        | top mk => exfalso; rw [hpk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hk
                    exact hk.2.ne rfl
        | base nk => exfalso; rw [hpk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
                     exact hk.1.ne' rfl
        | cyl lk sk _ =>
          rw [hpk, PartialMetrizableCylinder.height_mkCyl] at hlek
          have hlseq : lseq k = lk := by
            apply Subtype.ext; dsimp [lseq]
            rw [hpk, PartialMetrizableCylinder.leftProj_mkCyl]
            split_ifs with hmem
            · rfl
            · exact absurd lk.2 hmem
          rw [hF_cyl, ite_eq_left_iff.mpr fun h ↦ False.elim (h hlek),
            PartialMetrizableCylinder.height_mkCyl, hlseq]
      · rw [hF_cyl, ite_eq_left_iff.mpr fun h ↦ False.elim (h heq.le)]
        have hc0 : clampI ((q2 : ℝ) - 2 * s.1) = 0 :=
          Subtype.ext (by rw [heq, sub_self]; exact hclamp_eq le_rfl zero_le_one)
        have h2s : clampI (2 * s.1) = q2 :=
          Subtype.ext (by rw [heq]; exact hclamp_eq q2.2.1 q2.2.2)
        rw [hc0, hG0, h2s, PartialMetrizableCylinder.tendsto_mkBase_iff_seq]
        refine ⟨?_, ?_⟩
        · have hmax : Tendsto (fun k ↦ max (0 : ℝ) ((2 * ((p k).1.height : ℝ) - ((p k).2 : ℝ)) /
              (2 - ((p k).2 : ℝ)))) atTop (𝓝 (max (0 : ℝ) ((2 * s.1 - (q2 : ℝ)) /
              (2 - (q2 : ℝ))))) :=
            tendsto_const_nhds.max (((tendsto_const_nhds.mul hz.1).sub htR).div
              (tendsto_const_nhds.sub htR) (by linarith [q2.2.2]))
          rw [heq, sub_self, zero_div, max_self] at hmax
          refine hmax.congr' (hIoo.mono fun k hk ↦ ?_)
          dsimp only; rw [hFp]
          induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
          | top mk => exfalso; rw [hpk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hk
                      exact hk.2.ne rfl
          | base nk =>
            exfalso; rw [hpk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
            exact hk.1.ne' rfl
          | cyl lk sk _ =>
            rw [hF_cyl, PartialMetrizableCylinder.height_mkCyl]
            split_ifs with hle
            · rw [PartialMetrizableCylinder.height_mkBase, Icc.coe_zero]
              exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith)
                (by linarith [(p k).2.2.2]))
            · rw [PartialMetrizableCylinder.height_mkPair]
              have hd0 : 0 ≤ (2 * sk.1 - ((p k).2 : ℝ)) / (2 - ((p k).2 : ℝ)) :=
                div_nonneg (by linarith) (by linarith [(p k).2.2.2])
              have hd1 : (2 * sk.1 - ((p k).2 : ℝ)) / (2 - ((p k).2 : ℝ)) ≤ 1 :=
                (div_le_one (by linarith [(p k).2.2.2])).mpr (by linarith [(mem_Ioc.mp sk.2).2])
              rw [hclamp_eq hd0 hd1, max_eq_right hd0]
        · have hbr1 : Tendsto (fun k ↦ G (f (H'L (lseq k, clampI (2 * ((p k).1.height : ℝ)))),
              clampI (((p k).2 : ℝ) - 2 * ((p k).1.height : ℝ)))) atTop
              (𝓝 (f (H'L (l, q2)))) := by
            have h := G.continuous.continuousAt.tendsto.comp <|
              ((f.continuous.continuousAt.tendsto.comp <| H'L.continuous.continuousAt.tendsto.comp
                (hl_tend.prodMk_nhds (hclamp_cont.continuousAt.tendsto.comp
                  ((tendsto_const_nhds (x := (2 : ℝ))).mul hz.1)))).prodMk_nhds
                (hclamp_cont.continuousAt.tendsto.comp
                  (htR.sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hz.1))))
            rwa [hc0, h2s, hG0] at h
          have hbr2 : Tendsto (fun k ↦ f (H'L (lseq k, (p k).2))) atTop (𝓝 (f (H'L (l, q2)))) :=
            f.continuous.continuousAt.tendsto.comp <|
              H'L.continuous.continuousAt.tendsto.comp (hl_tend.prodMk_nhds ht)
          rw [_root_.tendsto_nhds]; intro U hopen hU
          filter_upwards [hIoo, hbr1.eventually (hopen.mem_nhds hU),
            hbr2.eventually (hopen.mem_nhds hU)] with k hk hU1 hU2
          rw [Set.mem_preimage, hFp]
          induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
          | top mk => exfalso; rw [hpk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hk
                      exact hk.2.ne rfl
          | base nk =>
            exfalso; rw [hpk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
            exact hk.1.ne' rfl
          | cyl lk sk hsk =>
            have hlseq : lseq k = lk := by
              apply Subtype.ext; dsimp [lseq]
              rw [hpk, PartialMetrizableCylinder.leftProj_mkCyl]
              split_ifs with hmem
              · rfl
              · exact absurd lk.2 hmem
            rw [hpk, PartialMetrizableCylinder.height_mkCyl, hlseq] at hU1
            rw [hlseq] at hU2
            rw [hF_cyl]; split_ifs with hle
            · rw [PartialMetrizableCylinder.toJoin_mkBase, MetrizableJoin.rightProj_right]
              exact hU1
            · have hpos :
                  0 < (clampI ((2 * sk.1 - ((p k).2 : ℝ)) / (2 - ((p k).2 : ℝ))) : ℝ) := by
                rw [hclamp_eq (div_nonneg (by linarith) (by linarith [(p k).2.2.2]))
                  ((div_le_one (by linarith [(p k).2.2.2])).mpr
                    (by linarith [(mem_Ioc.mp sk.2).2]))]
                exact div_pos (by linarith) (by linarith [(p k).2.2.2])
              have hlt1' :
                  (clampI ((2 * sk.1 - ((p k).2 : ℝ)) / (2 - ((p k).2 : ℝ))) : ℝ) < 1 := by
                rw [hclamp_eq (div_nonneg (by linarith) (by linarith [(p k).2.2.2]))
                  ((div_le_one (by linarith [(p k).2.2.2])).mpr
                    (by linarith [(mem_Ioc.mp sk.2).2]))]
                exact (div_lt_one (by linarith [(p k).2.2.2])).mpr (by linarith)
              rw [PartialMetrizableCylinder.mkPair_of_pos _ hpos,
                PartialMetrizableCylinder.rightProj_mkCyl_of_lt _ hlt1']
              exact hU2
      · have hev : ∀ᶠ k in atTop, ((p k).2 : ℝ) < 2 * ((p k).1.height : ℝ) := by
          have hsub : Tendsto (fun k ↦ 2 * ((p k).1.height : ℝ) - ((p k).2 : ℝ)) atTop
              (𝓝 (2 * s.1 - (q2 : ℝ))) := (tendsto_const_nhds.mul hz.1).sub htR
          exact (hsub.eventually (Ioi_mem_nhds (a := (0 : ℝ)) (by linarith))).mono
            fun _ hk ↦ by linarith
        have hpos0 : 0 < (clampI ((2 * s.1 - (q2 : ℝ)) / (2 - (q2 : ℝ))) : ℝ) := by
          rw [hclamp_eq (div_nonneg (by linarith) (by linarith [q2.2.2]))
            ((div_le_one (by linarith [q2.2.2])).mpr (by linarith [(mem_Ioc.mp s.2).2]))]
          exact div_pos (by linarith) (by linarith [q2.2.2])
        have hlt0 : (clampI ((2 * s.1 - (q2 : ℝ)) / (2 - (q2 : ℝ))) : ℝ) < 1 := by
          rw [hclamp_eq (div_nonneg (by linarith) (by linarith [q2.2.2]))
            ((div_le_one (by linarith [q2.2.2])).mpr (by linarith [(mem_Ioc.mp s.2).2]))]
          exact (div_lt_one (by linarith [q2.2.2])).mpr (by linarith)
        rw [hF_cyl, ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hgt) h),
          PartialMetrizableCylinder.mkPair_of_pos _ hpos0,
          PartialMetrizableCylinder.tendsto_mkCyl_iff_seq hlt0]
        refine ⟨?_, ?_⟩
        · have hfrac : Tendsto (fun k ↦ (clampI ((2 * ((p k).1.height : ℝ) - ((p k).2 : ℝ)) /
              (2 - ((p k).2 : ℝ))) : ℝ)) atTop
              (𝓝 (clampI ((2 * s.1 - (q2 : ℝ)) / (2 - (q2 : ℝ))) : ℝ)) :=
            continuous_subtype_val.continuousAt.tendsto.comp <|
              hclamp_cont.continuousAt.tendsto.comp <|
                ((tendsto_const_nhds.mul hz.1).sub htR).div
                  (tendsto_const_nhds.sub htR) (by linarith [q2.2.2])
          refine hfrac.congr' ((hIoo.and hev).mono fun k ⟨hk, hgtk⟩ ↦ ?_)
          dsimp only; rw [hFp]
          induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
          | top mk => exfalso; rw [hpk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hk
                      exact hk.2.ne rfl
          | base nk =>
            exfalso; rw [hpk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
            exact hk.1.ne' rfl
          | cyl lk sk _ =>
            rw [hpk, PartialMetrizableCylinder.height_mkCyl] at hgtk
            rw [hF_cyl, ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hgtk) h),
              PartialMetrizableCylinder.height_mkCyl, PartialMetrizableCylinder.height_mkPair]
        · have hHlim : Tendsto (fun k ↦ (H'L (lseq k, (p k).2) : M)) atTop
              (𝓝 (H'L (l, q2) : M)) :=
            continuous_subtype_val.continuousAt.tendsto.comp <|
              H'L.continuous.continuousAt.tendsto.comp (hl_tend.prodMk_nhds ht)
          refine hHlim.congr' ((hIoo.and hev).mono fun k ⟨hk, hgtk⟩ ↦ ?_)
          dsimp only; rw [hFp]
          induction hpk : (p k).1 using PartialMetrizableCylinder.ind with
          | top mk => exfalso; rw [hpk, PartialMetrizableCylinder.height_mkTop, Icc.coe_one] at hk
                      exact hk.2.ne rfl
          | base nk =>
            exfalso; rw [hpk, PartialMetrizableCylinder.height_mkBase, Icc.coe_zero] at hk
            exact hk.1.ne' rfl
          | cyl lk sk _ =>
            rw [hpk, PartialMetrizableCylinder.height_mkCyl] at hgtk
            have hlseq : lseq k = lk := by
              apply Subtype.ext; dsimp [lseq]
              rw [hpk, PartialMetrizableCylinder.leftProj_mkCyl]
              split_ifs with hmem
              · rfl
              · exact absurd lk.2 hmem
            have hposk :
                0 < (clampI ((2 * sk.1 - ((p k).2 : ℝ)) / (2 - ((p k).2 : ℝ))) : ℝ) := by
              rw [hclamp_eq (div_nonneg (by linarith) (by linarith [(p k).2.2.2]))
                ((div_le_one (by linarith [(p k).2.2.2])).mpr (by linarith [(mem_Ioc.mp sk.2).2]))]
              exact div_pos (by linarith) (by linarith [(p k).2.2.2])
            rw [hF_cyl, ite_eq_right_iff.mpr fun h ↦ False.elim ((not_le.mpr hgtk) h),
              PartialMetrizableCylinder.mkPair_of_pos _ hposk,
              PartialMetrizableCylinder.leftProj_mkCyl, hlseq]
  exact (isDeformationNegligible_iff _).mpr ⟨hcl, ⟨Ffun, hF_cont⟩, hF0, hFpos⟩

/-- Lemma 3.5 (`negl_mc`, full mapping cylinder form): if `X ⊆ M` and `Y ⊆ N` are closed
deformation-negligible subsets and `f : C(M, N)` satisfies `f ⁻¹' Y = X`, then the image of
$MC(f|_X)$ in $MC(f)$ is deformation-negligible. -/
theorem isDeformationNegligible_cylinder_subspaceMap {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    {X : Set M} (hX : IsDeformationNegligible X) {Y : Set N} (hY : IsDeformationNegligible Y)
    (f : C(M, N)) (hf_pre : f ⁻¹' Y = X) :
    IsDeformationNegligible
      (Set.range (MetrizableCylinder.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥X, M))
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Y, N))
        (g := f)
        (f := ⟨fun x : ↥X ↦ ⟨f x.1, by rw [← mem_preimage, hf_pre]; exact x.2⟩,
          (f.continuous.comp continuous_subtype_val).subtype_mk _⟩)
        (by ext x; rfl))) := by
  obtain ⟨H, hH0, hHpos⟩ := hX.exists_homotopy
  have hfmem : ∀ x : ↥X, f x.1 ∈ Y := fun x ↦ by rw [← mem_preimage, hf_pre]; exact x.2
  let fSub : C(↥X, ↥Y) := ⟨fun x : ↥X ↦ ⟨f x.1, hfmem x⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk hfmem⟩
  let fU : C(↥(Set.univ : Set M), N) :=
    f.comp (Homeomorph.Set.univ M : C(↥(Set.univ : Set M), M))
  have hfU_pre : fU ⁻¹' Y = (Subtype.val ⁻¹' X : Set ↥(Set.univ : Set M)) := by
    ext ⟨m, _⟩; change f m ∈ Y ↔ m ∈ X; rw [← mem_preimage, hf_pre]
  have hnegP := isDeformationNegligible_partialCylinder_subspaceMap hY hX.isClosed isClosed_univ
    H hH0 hHpos (fun _ _ ↦ mem_univ _) fU hfU_pre
  have himg : PartialMetrizableCylinder.univHomeomorph f ''
      Set.range (PartialMetrizableCylinder.subspaceMap X Y (Set.univ : Set M) fU
        fun l hl ↦ by rw [← mem_preimage, hfU_pre]; exact hl) =
      Set.range (MetrizableCylinder.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥X, M))
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Y, N))
        (g := f) (f := fSub) (by ext x; rfl)) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      rw [PartialMetrizableCylinder.mem_range_subspaceMap_iff] at hw
      rcases hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨l, s, hl, rfl⟩
      · exact ⟨MetrizableCylinder.mkTop ⟨x, hx⟩, by
          rw [MetrizableCylinder.map_mkTop, PartialMetrizableCylinder.univHomeomorph_mkTop]; rfl⟩
      · exact ⟨MetrizableCylinder.mkBase ⟨y, hy⟩, by
          rw [MetrizableCylinder.map_mkBase, PartialMetrizableCylinder.univHomeomorph_mkBase]; rfl⟩
      · exact ⟨MetrizableCylinder.mkCyl ⟨l.1, hl⟩ s, by
          rw [MetrizableCylinder.map_mkCyl, PartialMetrizableCylinder.univHomeomorph_mkCyl]; rfl⟩
    · rintro ⟨w, rfl⟩
      induction w using MetrizableCylinder.ind with
      | base y =>
        refine ⟨PartialMetrizableCylinder.mkBase y.1, ?_, by
          rw [PartialMetrizableCylinder.univHomeomorph_mkBase, MetrizableCylinder.map_mkBase]; rfl⟩
        rw [PartialMetrizableCylinder.mem_range_subspaceMap_iff]
        exact Or.inr (Or.inl ⟨y.1, y.2, rfl⟩)
      | cyl x s =>
        refine ⟨PartialMetrizableCylinder.mkCyl ⟨x.1, mem_univ _⟩ s, ?_, by
          rw [PartialMetrizableCylinder.univHomeomorph_mkCyl, MetrizableCylinder.map_mkCyl]; rfl⟩
        rw [PartialMetrizableCylinder.mem_range_subspaceMap_iff]
        exact Or.inr (Or.inr ⟨⟨x.1, mem_univ _⟩, s, x.2, rfl⟩)
  rw [← himg]; exact hnegP.of_homeomorph (PartialMetrizableCylinder.univHomeomorph f)

/-- Lemma 3.6 (`rel_cyl_h_negl`): if `f : C(M, N)`, `X ⊆ M` and `Y ⊆ N` are closed with
`f ⁻¹' Y = X`, `f|_X` is proper, and `Y` is deformation-negligible in `N`, then `Y` (embedded
via `mkBase`) is deformation-negligible in the relative mapping cylinder `MC(f|X)`. -/
theorem rel_cyl_isDeformationNegligible {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [MetrizableSpace M] [MetrizableSpace N]
    (f : C(M, N)) {X : Set M} {Y : Set N} (hX : IsClosed X)
    (hfX : IsProperMap (X.domRestrict f)) (hY : IsDeformationNegligible Y)
    (hpre : f ⁻¹' Y = X) :
    IsDeformationNegligible
      (RelativeMetrizableCylinder.mkBase (f := f) (hX := hX) (hfX := hfX) '' Y) :=
  RelativeMetrizableCylinder.isDeformationNegligible_image_mkBase hY hpre

end Papers.arxiv_2311_11624
