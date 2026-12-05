module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dagur Asgeirsson, "Towards solid abelian groups: A formal proof of Nöbeling's theorem",
arXiv:2309.07252, https://arxiv.org/abs/2309.07252 (published in 15th International Conference on
Interactive Theorem Proving (ITP 2024), DOI: 10.4230/LIPIcs.ITP.2024.6). Original paper copyright
(c) 2023 Dagur Asgeirsson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.Category.Profinite.AsLimit
public import Mathlib.Topology.Category.Profinite.Extend

import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Characterization of Profinite Spaces as Cofiltered Limits of Finite Discrete Spaces

This module formalizes Section 6 (`\ref{sec:condensed_mathlib}`) of
`nobeling.tex` (`arXiv:2309.07252`), proving Theorem
`\label{profinite-profinite}`: a topological space $X$ is profinite (compact, Hausdorff, and
totally disconnected) if and only if $X$ is homeomorphic to a cofiltered limit in `TopCat` of
finite discrete spaces. It also records the right Kan extension limit formula for the identity
functor on `Profinite` mentioned in the same section.

## Main declarations

- `Papers.arxiv_2309_07252.IsCofilteredLimitOfFiniteDiscrete`: predicate asserting that a
  topological space $X$ is homeomorphic to the limit in `TopCat` of a diagram $F : J \to
  \mathrm{FintypeCat}$ (viewed in `TopCat` with the discrete topology) indexed by a small
  cofiltered category $J$.
- `Papers.arxiv_2309_07252.isCofilteredLimitOfFiniteDiscrete_def`,
  `Papers.arxiv_2309_07252.isCofilteredLimitOfFiniteDiscrete_iff`: unfolding lemmas for
  `IsCofilteredLimitOfFiniteDiscrete`.
- `Papers.arxiv_2309_07252.isCofilteredLimitOfFiniteDiscrete_of_profinite`: every profinite
  space (compact, Hausdorff, totally disconnected) is a cofiltered limit of finite discrete
  spaces (via `Profinite.asLimitCone`).
- `Papers.arxiv_2309_07252.profinite_of_isCofilteredLimitOfFiniteDiscrete`: any topological
  space homeomorphic to a cofiltered limit of finite discrete spaces in `TopCat` is compact,
  Hausdorff, and totally disconnected (since `Profinite` has all limits and `Profinite.toTopCat`
  preserves them).
- `Papers.arxiv_2309_07252.profinite_iff_isCofilteredLimitOfFiniteDiscrete`:
  Theorem `\label{profinite-profinite}` — a topological space is profinite if and only if it can
  be written as a cofiltered limit of finite discrete spaces.
- `Papers.arxiv_2309_07252.profiniteAsLimitStructuredArrow`: every profinite space $S$ is the
  limit of `StructuredArrow.proj S FintypeCat.toProfinite ⋙ FintypeCat.toProfinite`, realizing
  the pointwise right Kan extension formula for $\mathrm{id}_{\mathrm{Profinite}}$ along
  `FintypeCat.toProfinite`.

## Source correspondence

All references are to `nobeling.tex` (`arXiv:2309.07252`):
- Section 3.4 Remark (lines 256–258) and Section 6 Theorem `\label{profinite-profinite}`
  (lines 852–856): `IsCofilteredLimitOfFiniteDiscrete`,
  `isCofilteredLimitOfFiniteDiscrete_of_profinite`,
  `profinite_of_isCofilteredLimitOfFiniteDiscrete`,
  `profinite_iff_isCofilteredLimitOfFiniteDiscrete`.
- Section 6 right Kan extension limit formula (line 858):
  `profiniteAsLimitStructuredArrow`.
-/

@[expose] public section

open CategoryTheory Limits

namespace Papers.arxiv_2309_07252

universe u

/-- A topological space $X$ can be written as a cofiltered limit of finite discrete spaces if
there exist a small cofiltered category $J$, a functor $F : J \to \mathrm{FintypeCat}$, and a
limit cone over $F \circ \mathrm{toProfinite} \circ \mathrm{toTopCat}$ in `TopCat` whose cone
point is homeomorphic to $X$. -/
def IsCofilteredLimitOfFiniteDiscrete (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
    (F : J ⥤ FintypeCat.{u})
    (c : Cone (F ⋙ FintypeCat.toProfinite ⋙ Profinite.toTopCat)),
    Nonempty (IsLimit c) ∧ Nonempty (X ≃ₜ c.pt)

/-- Definitional unfolding of `IsCofilteredLimitOfFiniteDiscrete`. -/
lemma isCofilteredLimitOfFiniteDiscrete_def (X : Type u) [TopologicalSpace X] :
    IsCofilteredLimitOfFiniteDiscrete X =
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
        (F : J ⥤ FintypeCat.{u})
        (c : Cone (F ⋙ FintypeCat.toProfinite ⋙ Profinite.toTopCat)),
        Nonempty (IsLimit c) ∧ Nonempty (X ≃ₜ c.pt) := rfl

/-- Equivalence unfolding `IsCofilteredLimitOfFiniteDiscrete`. -/
@[simp, grind =]
lemma isCofilteredLimitOfFiniteDiscrete_iff (X : Type u) [TopologicalSpace X] :
    IsCofilteredLimitOfFiniteDiscrete X ↔
      ∃ (J : Type u) (_ : SmallCategory J) (_ : IsCofiltered J)
        (F : J ⥤ FintypeCat.{u})
        (c : Cone (F ⋙ FintypeCat.toProfinite ⋙ Profinite.toTopCat)),
        Nonempty (IsLimit c) ∧ Nonempty (X ≃ₜ c.pt) := Iff.rfl

/-- Every profinite space (compact, Hausdorff, totally disconnected) can be written as a
cofiltered limit of finite discrete spaces in `TopCat` (namely over its poset of discrete
quotients). -/
theorem isCofilteredLimitOfFiniteDiscrete_of_profinite (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] :
    IsCofilteredLimitOfFiniteDiscrete X := by
  let S : Profinite.{u} := Profinite.of X
  refine ⟨DiscreteQuotient S, inferInstance, inferInstance, S.fintypeDiagram,
    Profinite.toTopCat.mapCone S.asLimitCone,
    ⟨isLimitOfPreserves Profinite.toTopCat S.asLimit⟩, ⟨Homeomorph.refl X⟩⟩

/-- Every topological space homeomorphic to a cofiltered limit of finite discrete spaces in
`TopCat` is compact, Hausdorff, and totally disconnected (hence profinite). -/
theorem profinite_of_isCofilteredLimitOfFiniteDiscrete (X : Type u) [TopologicalSpace X]
    (h : IsCofilteredLimitOfFiniteDiscrete X) :
    CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X := by
  rcases h with ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩
  let D : J ⥤ Profinite.{u} := F ⋙ FintypeCat.toProfinite
  let cP : Cone D := Profinite.limitCone.{u, u} D
  have hcP_top : IsLimit (Profinite.toTopCat.mapCone cP) :=
    isLimitOfPreserves Profinite.toTopCat (Profinite.limitConeIsLimit.{u, u} D)
  let iso : c.pt ≅ Profinite.toTopCat.obj cP.pt :=
    hc.conePointUniqueUpToIso hcP_top
  let e' : X ≃ₜ cP.pt := e.trans (TopCat.homeoOfIso iso)
  have hcomp : CompactSpace X := e'.symm.compactSpace
  have ht2 : T2Space X := e'.isEmbedding.t2Space
  have htd : TotallyDisconnectedSpace X := by
    refine ⟨fun s _ hs ↦ ?_⟩
    have himg : (e' '' s).Subsingleton :=
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (e' '' s) (Set.subset_univ _)
        (hs.image e' e'.continuous.continuousOn)
    intro x hx y hy
    exact e'.injective (himg ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
  exact ⟨hcomp, ht2, htd⟩

/-- A topological space is profinite (compact, Hausdorff, and totally disconnected) if and only
if it can be written as a cofiltered limit of finite discrete spaces. -/
theorem profinite_iff_isCofilteredLimitOfFiniteDiscrete (X : Type u) [TopologicalSpace X] :
    (CompactSpace X ∧ T2Space X ∧ TotallyDisconnectedSpace X) ↔
      IsCofilteredLimitOfFiniteDiscrete X := by
  constructor
  · rintro ⟨hcomp, ht2, htd⟩
    exact isCofilteredLimitOfFiniteDiscrete_of_profinite X
  · exact profinite_of_isCofilteredLimitOfFiniteDiscrete X

/-- Every profinite space $S$ is the limit of `StructuredArrow.proj S FintypeCat.toProfinite
⋙ FintypeCat.toProfinite`, giving the pointwise right Kan extension limit formula for the
identity functor on `Profinite` along `FintypeCat.toProfinite`. -/
noncomputable def profiniteAsLimitStructuredArrow (S : Profinite.{u}) :
    IsLimit S.asLimitCone' :=
  S.asLimit'

end Papers.arxiv_2309_07252
