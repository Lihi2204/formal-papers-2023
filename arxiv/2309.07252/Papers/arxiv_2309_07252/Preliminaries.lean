module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dagur Asgeirsson, "Towards solid abelian groups: A formal proof of Nöbeling's theorem",
arXiv:2309.07252, https://arxiv.org/abs/2309.07252 (published in 15th International Conference on
Interactive Theorem Proving (ITP 2024), DOI: 10.4230/LIPIcs.ITP.2024.6). Original paper copyright
(c) 2023 Dagur Asgeirsson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Condensed.Solid
public import Mathlib.Topology.Category.Profinite.CofilteredLimit
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Separation.Regular

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Preliminaries for Nöbeling's Theorem and Condensed Motivation

This module formalizes the motivational condensed-mathematics characterizations and the order-,
linear-algebra-, and topology-theoretic prerequisites used in the proof of Nöbeling's theorem
(`nobeling.tex`, Sections 2, 3, and 5.3).

## Main declarations

- `Papers.arxiv_2309_07252.continuousMapIntLinearEquiv`: canonical $\mathbb{Z}$-linear equivalence
  $C(S, \mathbb{Z}) \simeq_{\mathbb{Z}} \mathrm{LocallyConstant}\; S\; \mathbb{Z}$ for any
  topological space $S$ (where $\mathbb{Z}$ carries its discrete topology).
- `Papers.arxiv_2309_07252.condensedSet_isDiscrete_iff_colimit`,
  `Papers.arxiv_2309_07252.condensedMod_isDiscrete_iff_colimit`: discreteness characterization
  for condensed sets and condensed $R$-modules via colimits over cofiltered limits of finite
  discrete spaces.
- `Papers.arxiv_2309_07252.isSolid_iff_unique_extension`: Definition `\label{def:solid}` —
  characterization of solid condensed $R$-modules (`CondensedMod.IsSolid`) by unique extension
  of morphisms $R[S] \to A$ along $R[S] \to R[S]^{\solid}$ for every profinite space $S$.
- `Papers.arxiv_2309_07252.directed_of_monotone_sup`: Lemma `\label{directed_of_sup}` — a monotone
  map from a join-semilattice into a preorder is directed.
- `Papers.arxiv_2309_07252.isFiltered_preorder_iff_nonempty_directed`,
  `Papers.arxiv_2309_07252.isFiltered_finset`: filteredness of nonempty directed preorders and
  of the poset of finite subsets `Finset α`.
- `Papers.arxiv_2309_07252.linearIndepOn_iUnion_of_directed_subsets`:
  Lemma `\label{linearIndependent_iUnion_of_directed}` — directed union of linearly independent
  subsets is linearly independent.
- `Papers.arxiv_2309_07252.linearIndependent_leftExact_diagram`:
  Lemma `\label{linearIndependent_leftExact}` — linear independence across a left-exact sequence
  of modules.
- `Papers.arxiv_2309_07252.cantor_intersection_directed`: Theorem `\label{cantor_inter}` —
  Cantor's intersection theorem for a nonempty directed family of nonempty compact closed sets.
- `Papers.arxiv_2309_07252.profinite_hasBasis_clopen`,
  `Papers.arxiv_2309_07252.profinite_totallySeparated`: basis of clopen sets and total separation
  of profinite spaces.
- `Papers.arxiv_2309_07252.continuous_map_from_cofiltered_limit_factors`:
  Lemma `\label{jointly_surjective}` — any continuous map from a cofiltered limit of profinite
  spaces to a discrete topological space factors through one of the components.
- `Papers.arxiv_2309_07252.locallyConstant_piecewise_covered`: piecewise gluing of locally
  constant maps on a subset covered by two closed subsets, with left and right restriction laws.

## Source correspondence

All references are to `nobeling.tex` (`arXiv:2309.07252`):
- Section 2 (`\label{sec:motivation}`, lines 145–163, `\label{def:solid}`):
  `condensedSet_isDiscrete_iff_colimit`, `condensedMod_isDiscrete_iff_colimit`,
  `isSolid_iff_unique_extension`.
- Section 3.1 (lines 178–205, `\label{directed_of_sup}`):
  `directed_of_monotone_sup`, `isFiltered_preorder_iff_nonempty_directed`, `isFiltered_finset`.
- Section 3.2 (lines 209–230, `\label{linearIndependent_iUnion_of_directed}`,
  `\label{linearIndependent_leftExact}`):
  `linearIndepOn_iUnion_of_directed_subsets`, `linearIndependent_leftExact_diagram`.
- Section 3.3 (lines 234–240, `\label{cantor_inter}`): `cantor_intersection_directed`.
- Section 3.4 (lines 244–270, `\label{jointly_surjective}`):
  `profinite_hasBasis_clopen`, `profinite_totallySeparated`,
  `continuous_map_from_cofiltered_limit_factors`.
- Section 5 (`\label{sec:formalisation}`, `\label{subsec:piecewise}`, lines 694–702, 783–829):
  `continuousMapIntLinearEquiv`, `locallyConstant_piecewise_covered`.
-/

@[expose] public section

open CategoryTheory Limits

namespace Papers.arxiv_2309_07252

section ContinuousLocallyConstant

/-- Canonical $\mathbb{Z}$-linear equivalence between continuous maps $C(S, \mathbb{Z})$
(where $\mathbb{Z}$ has the discrete topology) and locally constant maps $S \to \mathbb{Z}$. -/
def continuousMapIntLinearEquiv (S : Type*) [TopologicalSpace S] :
    C(S, ℤ) ≃ₗ[ℤ] LocallyConstant S ℤ where
  toFun f := ⟨f, (IsLocallyConstant.iff_continuous f).mpr f.continuous⟩
  invFun f := ⟨f, f.continuous⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `continuousMapIntLinearEquiv` on a continuous map. -/
@[simp, grind =]
lemma continuousMapIntLinearEquiv_apply {S : Type*} [TopologicalSpace S]
    (f : C(S, ℤ)) (x : S) :
    continuousMapIntLinearEquiv S f x = f x := rfl

/-- Evaluation of the inverse of `continuousMapIntLinearEquiv` on a locally constant map. -/
@[simp, grind =]
lemma continuousMapIntLinearEquiv_symm_apply {S : Type*} [TopologicalSpace S]
    (f : LocallyConstant S ℤ) (x : S) :
    (continuousMapIntLinearEquiv S).symm f x = f x := rfl

end ContinuousLocallyConstant

section Motivation

universe u

/-- A condensed set $X$ is discrete if and only if for every profinite space
$S = \varprojlim_i S_i$ (expressed as the cofiltered limit of its discrete quotients), the
natural cocone $\varinjlim_i X(S_i) \to X(S)$ is a colimit cocone. -/
theorem condensedSet_isDiscrete_iff_colimit (X : CondensedSet.{u}) :
    X.IsDiscrete ↔ ∀ S : Profinite.{u},
      Nonempty (IsColimit <| (profiniteToCompHaus.op ⋙ X.obj).mapCocone S.asLimitCone.op) :=
  (CondensedSet.isDiscrete_tfae X).out 1 7

/-- A condensed $R$-module $M$ is discrete if and only if for every profinite space
$S = \varprojlim_i S_i$ (expressed as the cofiltered limit of its discrete quotients), the
natural cocone $\varinjlim_i M(S_i) \to M(S)$ is a colimit cocone. -/
theorem condensedMod_isDiscrete_iff_colimit (R : Type (u + 1)) [Ring R] (M : CondensedMod.{u} R) :
    M.IsDiscrete ↔ ∀ S : Profinite.{u},
      Nonempty (IsColimit <| (profiniteToCompHaus.op ⋙ M.obj).mapCocone S.asLimitCone.op) :=
  (CondensedMod.isDiscrete_tfae R M).out 1 7

/-- A condensed $R$-module $A$ is solid (`CondensedMod.IsSolid`) if and only if for every
profinite space $S$ and every morphism $f : R[S] \to A$, there exists a unique morphism
$g : R[S]^{\solid} \to A$ factoring $f$ through the solidification map $R[S] \to R[S]^{\solid}$. -/
theorem isSolid_iff_unique_extension (R : Type (u + 1)) [Ring R] (A : CondensedMod.{u} R) :
    A.IsSolid ↔ ∀ (S : Profinite.{u}) (f : (Condensed.profiniteFree R).obj S ⟶ A),
      ∃! g : (Condensed.profiniteSolid R).obj S ⟶ A,
        (Condensed.profiniteSolidification R).app S ≫ g = f := by
  constructor
  · intro hA S f
    have hbij : Function.Bijective
        ((yoneda.obj A).map ((Condensed.profiniteSolidification R).app S).op) :=
      (isIso_iff_bijective _).mp (hA.isIso_solidification_map S)
    obtain ⟨g, hg⟩ := hbij.2 f
    refine ⟨g, hg, fun g' hg' ↦ hbij.1 ?_⟩
    exact hg'.trans hg.symm
  · intro h
    refine ⟨fun S ↦ (isIso_iff_bijective _).mpr ⟨?_, ?_⟩⟩
    · intro g₁ g₂ heq
      obtain ⟨g, _, huniq⟩ := h S ((Condensed.profiniteSolidification R).app S ≫ g₁)
      exact (huniq g₁ rfl).trans (huniq g₂ heq.symm).symm
    · intro f
      obtain ⟨g, hg, _⟩ := h S f
      exact ⟨g, hg⟩

end Motivation

section OrderTheory

/-- A monotone map from a join-semilattice into a preorder is directed. -/
theorem directed_of_monotone_sup {α β : Type*} [SemilatticeSup α] [Preorder β]
    {f : α → β} (hf : Monotone f) : Directed (· ≤ ·) f :=
  hf.directed_le

/-- A preorder (viewed as a thin category) is filtered if and only if it is nonempty and
directed. -/
theorem isFiltered_preorder_iff_nonempty_directed (α : Type*) [Preorder α] :
    IsFiltered α ↔ Nonempty α ∧ Directed (· ≤ ·) (id : α → α) := by
  constructor
  · intro h
    refine ⟨h.nonempty, fun a b ↦ ?_⟩
    obtain ⟨c, hac, hbc, _⟩ := IsFilteredOrEmpty.cocone_objs a b
    exact ⟨c, leOfHom hac, leOfHom hbc⟩
  · rintro ⟨hne, hdir⟩
    have : IsDirectedOrder α := ⟨fun a b ↦ hdir a b⟩
    exact isFiltered_of_directed_le_nonempty α

/-- The poset of finite subsets of any type is filtered. -/
theorem isFiltered_finset (α : Type*) : IsFiltered (Finset α) :=
  inferInstance

end OrderTheory

section LinearIndependence

/-- If $(X_i)_{i \in I}$ is a directed family of linearly independent subsets of an $R$-module
(directed under subset inclusion), then their union $\bigcup_i X_i$ is linearly independent. -/
theorem linearIndepOn_iUnion_of_directed_subsets {R M ι : Type*} [Ring R]
    [AddCommGroup M] [Module R M] {s : ι → Set M}
    (hdir : Directed (· ⊆ ·) s) (hind : ∀ i, LinearIndepOn R id (s i)) :
    LinearIndepOn R id (⋃ i, s i) :=
  linearIndepOn_iUnion_of_directed hdir hind

/-- Given a left-exact sequence $0 \to N \xrightarrow{f} M \xrightarrow{g} P$ of $R$-modules and
a commutative diagram with $u \circ \mathrm{inl} = f \circ v$ and $g \circ u \circ \mathrm{inr} =
w$, if $v$ and $w$ are linearly independent, then $u$ is linearly independent. -/
theorem linearIndependent_leftExact_diagram {ι ι' R : Type*} [Ring R]
    {S : ShortComplex (ModuleCat R)} (hS : S.Exact) [Mono S.f]
    {v : ι → S.X₁} {u : ι ⊕ ι' → S.X₂} {w : ι' → S.X₃}
    (huv : u ∘ Sum.inl = S.f ∘ v) (huw : S.g ∘ u ∘ Sum.inr = w)
    (hv : LinearIndependent R v) (hw : LinearIndependent R w) :
    LinearIndependent R u :=
  ModuleCat.linearIndependent_leftExact hS hv (huw.symm ▸ hw) inferInstance huv

end LinearIndependence

section TopologyPreliminaries

/-- Cantor's intersection theorem: if $(Z_i)_{i \in I}$ is a nonempty family of nonempty, closed,
and compact subsets of a topological space $X$ directed with respect to $\supseteq$, then
$\bigcap_{i \in I} Z_i$ is nonempty. -/
theorem cantor_intersection_directed {X ι : Type*} [TopologicalSpace X] [Nonempty ι]
    (Z : ι → Set X) (hdir : Directed (· ⊇ ·) Z) (hne : ∀ i, (Z i).Nonempty)
    (hclosed : ∀ i, IsClosed (Z i)) (hcompact : ∀ i, IsCompact (Z i)) :
    (⋂ i, Z i).Nonempty :=
  IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Z hdir hne hcompact hclosed

/-- Every profinite space has a topological basis consisting of its clopen subsets. -/
theorem profinite_hasBasis_clopen (S : Profinite) :
    TopologicalSpace.IsTopologicalBasis {U : Set S | IsClopen U} :=
  isTopologicalBasis_isClopen

/-- Every profinite space is totally separated: distinct points can be separated by clopen
sets. -/
theorem profinite_totallySeparated (S : Profinite) : TotallySeparatedSpace S :=
  inferInstance

section CofilteredLimit

universe u v w

/-- Any continuous map from a cofiltered limit of profinite spaces to a discrete topological
space factors through one of the components of the limit cone. -/
theorem continuous_map_from_cofiltered_limit_factors {J : Type v} [SmallCategory J]
    [IsCofiltered J] {F : J ⥤ Profinite.{max u v}} (C : Cone F) (hC : IsLimit C)
    {α : Type w} [TopologicalSpace α] [DiscreteTopology α] (f : C(C.pt, α)) :
    ∃ (j : J) (g : C(F.obj j, α)), f = g.comp (C.π.app j).hom.hom := by
  let f' : LocallyConstant C.pt α := ⟨f, (IsLocallyConstant.iff_continuous f).mpr f.continuous⟩
  obtain ⟨j, g', hg'⟩ := Profinite.exists_locallyConstant.{u, v, w} C hC f'
  refine ⟨j, ⟨g', g'.continuous⟩, ?_⟩
  ext x
  exact DFunLike.congr_fun hg' x

end CofilteredLimit

end TopologyPreliminaries

section PiecewiseLocallyConstant

/-- Piecewise gluing of locally constant maps on a subset $C_0 \subseteq C_1 \cup C_2$ covered
by closed subsets $C_1, C_2$ of a topological space $X$, together with its left and right
restriction identities. -/
theorem locallyConstant_piecewise_covered {X Z : Type*} [TopologicalSpace X]
    {C₀ C₁ C₂ : Set X} (h₀ : C₀ ⊆ C₁ ∪ C₂) (h₁ : IsClosed C₁) (h₂ : IsClosed C₂)
    (f₁ : LocallyConstant C₁ Z) (f₂ : LocallyConstant C₂ Z)
    (hf : ∀ x (hx : x ∈ C₁ ∩ C₂), f₁ ⟨x, hx.1⟩ = f₂ ⟨x, hx.2⟩) :
    ∃ f : LocallyConstant C₀ Z,
      (∀ (x : C₀) (hx : x.val ∈ C₁), f x = f₁ ⟨x.val, hx⟩) ∧
      (∀ (x : C₀) (hx : x.val ∈ C₂), f x = f₂ ⟨x.val, hx⟩) := by
  classical
  exact ⟨LocallyConstant.piecewise' h₀ h₁ h₂ f₁ f₂ hf,
    fun x hx ↦ LocallyConstant.piecewise'_apply_left h₀ h₁ h₂ f₁ f₂ hf x hx,
    fun x hx ↦ LocallyConstant.piecewise'_apply_right h₀ h₁ h₂ f₁ f₂ hf x hx⟩

end PiecewiseLocallyConstant

end Papers.arxiv_2309_07252
