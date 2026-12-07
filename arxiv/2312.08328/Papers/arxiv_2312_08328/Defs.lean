module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Clontz, "Non-Hausdorff $T_1$
   Properties", arXiv:2312.08328 (v2), https://arxiv.org/abs/2312.08328. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Convenient.WeakHausdorff
public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.Separation.KHausdorff
public import PaperLib.Topology.Separation.LocallyHausdorff
public import PaperLib.Topology.Separation.NowhereLocallyCompact
public import PaperLib.Topology.Separation.RetractClosed
public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.WithTopology

import Mathlib.Topology.Order.Compact

/-!
# Definitions and Counterexample Spaces for Non-Hausdorff $T_1$ Properties

This module establishes the shared definitions, canonical carrier characterizations, and
counterexample topological spaces for the Lean 4 formalization of Steven Clontz,
*Non-Hausdorff $T_1$ Properties* (`arXiv:2312.08328v2`), proved under standard Lean axioms.

Every general separation property studied in `arXiv:2312.08328v2` is stated directly on its
canonical `Mathlib` or `PaperLib` typeclass (`T2Space`, `TopologicalSpace.K1HausdorffSpace`,
`TopologicalSpace.KCSpace`, `UWeakHausdorffSpace` / `WeakHausdorffSpace`,
`TopologicalSpace.UK2HausdorffSpace` / `TopologicalSpace.K2HausdorffSpace`,
`TopologicalSpace.USSpace`, `T1Space`, `TopologicalSpace.IsRCSpace`,
`TopologicalSpace.IsSemiHausdorffSpace`, `TopologicalSpace.IsLocallyHausdorff`,
`TopologicalSpace.IsAnticompactSpace`, `TopologicalSpace.IsHyperconnectedSpace`,
`TopologicalSpace.IsSemiregularSpace`, and `TopologicalSpace.IsNowhereLocallyCompactSpace`).
Alongside those canonical typeclasses, this module constructs the concrete spaces and parameterized
space operations introduced across `content.tex`:

1. `CocountableSpace α` and `SpaceS17` (the cocountable topology on an uncountable set, S17).
2. `SpaceS29` (`OnePoint ℚ`, S29) and `SpaceS31` (`OnePoint ℚ × OnePoint ℚ`, S31).
3. `SpaceS97` (Steen--Seebach Counterexample #99 on $\omega^2 \cup \{\infty_x, \infty_y\}$, S97).
4. `ArensFort` (the Arens--Fort space $\omega^2 \cup \{z\}$, S23) and `SpaceS165`
   (`OnePoint ArensFort`, S165).
5. `DoublePoint X x₀` (doubling a point $x_0$ of $X$), `OmegaOneSucc` (a `Type 0` homeomorphic
   order-isomorphic copy of $[0, \omega_1]$), and `SpaceS37` (`DoublePoint OmegaOneSucc`, S37).
6. `SpaceS192` (Marshall Williams's space $[0, \infty) \cup \{\infty_1, \infty_2\}$, S192).
7. `SpaceS185` (the row/column coarsening of S97 on $\omega^2 \cup \{\infty_x, \infty_y\}$, S185).
8. `SeqCone X` ($(X \times \omega) \cup \{\infty\}$) and `SpaceS186` (`SeqCone SpaceS97`, S186).

## Main declarations

- `Papers.arxiv_2312_08328.CocountableSpace`, `Papers.arxiv_2312_08328.SpaceS17`,
  `Papers.arxiv_2312_08328.SpaceS29`, `Papers.arxiv_2312_08328.SpaceS31`.
- `Papers.arxiv_2312_08328.SpaceS97`, `Papers.arxiv_2312_08328.SpaceS97.isOpen_iff`.
- `Papers.arxiv_2312_08328.ArensFort`, `Papers.arxiv_2312_08328.ArensFort.isOpen_iff`,
  `Papers.arxiv_2312_08328.SpaceS165`.
- `Papers.arxiv_2312_08328.DoublePoint`, `Papers.arxiv_2312_08328.DoublePoint.isOpen_iff`,
  `Papers.arxiv_2312_08328.OmegaOneSucc`, `Papers.arxiv_2312_08328.SpaceS37`.
- `Papers.arxiv_2312_08328.SpaceS192`, `Papers.arxiv_2312_08328.SpaceS192.isOpen_iff`.
- `Papers.arxiv_2312_08328.SpaceS185`, `Papers.arxiv_2312_08328.SpaceS185.isOpen_iff`.
- `Papers.arxiv_2312_08328.SeqCone`, `Papers.arxiv_2312_08328.SeqCone.isOpen_iff`,
  `Papers.arxiv_2312_08328.SpaceS186`.

## Source correspondence

- `content.tex:122-131`: `CocountableSpace`, `SpaceS17`.
- `content.tex:138-154`, `content.tex:311-322`:
  `SpaceS29`, `SpaceS31`.
- `content.tex:156-179`: `SpaceS97`, `SpaceS97.isOpen_iff`.
- `content.tex:327-355` (`\label{S23}`, S165): `ArensFort`, `ArensFort.isOpen_iff`, `SpaceS165`.
- `content.tex:433-441`, `content.tex:686-702`:
  `DoublePoint`, `DoublePoint.isOpen_iff`, `OmegaOneSucc`, `SpaceS37`.
- `content.tex:531-562` (S192): `SpaceS192`, `SpaceS192.isOpen_iff`.
- `content.tex:773-801`: `SpaceS185`, `SpaceS185.isOpen_iff`.
- `content.tex:860-884` (S186): `SeqCone`, `SeqCone.isOpen_iff`, `SpaceS186`.
-/

public section

namespace Papers.arxiv_2312_08328

open Filter Set TopologicalSpace Topology
open scoped OnePoint

/-! ### 1. Cocountable Spaces (S17) and Rational Compactifications (S29, S31) -/

/-- A type $\alpha$ equipped with its cocountable topology (`cocountableTopology α`), where a
subset is open if and only if it is empty or its complement is countable. -/
abbrev CocountableSpace (α : Type*) : Type _ :=
  WithTopology α (cocountableTopology α)

/-- Counterexample S17: the cocountable topology on the uncountable set $\mathbb{R}$. -/
abbrev SpaceS17 : Type := CocountableSpace ℝ

/-- Open-set characterization for `CocountableSpace α`. -/
theorem CocountableSpace.isOpen_iff {α : Type*} {U : Set (CocountableSpace α)} :
    IsOpen U ↔ U = ∅ ∨ Uᶜ.Countable := by
  rw [WithTopology.isOpen_iff, isOpen_cocountableTopology_iff]
  let e : CocountableSpace α ≃ α := WithTopology.equiv α (cocountableTopology α)
  constructor
  · rintro (hemp | hcnt)
    · left
      ext x
      constructor
      · intro hxU
        have hx : e x ∈ WithTopology.toTopology (cocountableTopology α) ⁻¹' U := by
          change e.symm (e x) ∈ U
          rwa [e.symm_apply_apply]
        rw [hemp] at hx
        exact hx
      · rintro ⟨⟩
    · right
      have himg : Uᶜ = e.symm '' (WithTopology.toTopology (cocountableTopology α) ⁻¹' U)ᶜ := by
        ext x
        refine ⟨fun hx ↦ ⟨e x, fun hmem ↦ hx ?_, e.symm_apply_apply x⟩,
          fun ⟨a, ha, hax⟩ ↦ hax ▸ ha⟩
        have hmem' : e.symm (e x) ∈ U := hmem
        rwa [e.symm_apply_apply] at hmem'
      exact himg ▸ hcnt.image e.symm
  · rintro (rfl | hcnt)
    · exact Or.inl rfl
    · exact Or.inr (hcnt.preimage (WithTopology.toTopology_injective _))

/-- Closed-set characterization for `CocountableSpace α`. -/
theorem CocountableSpace.isClosed_iff {α : Type*} {F : Set (CocountableSpace α)} :
    IsClosed F ↔ F = Set.univ ∨ F.Countable := by
  rw [← isOpen_compl_iff, CocountableSpace.isOpen_iff, compl_empty_iff, compl_compl]

/-- Counterexample S29: the Alexandroff one-point compactification `OnePoint ℚ` of the rationals. -/
abbrev SpaceS29 : Type := OnePoint ℚ

/-- Counterexample S31: the square `OnePoint ℚ × OnePoint ℚ` of the one-point compactification of
the rationals. -/
abbrev SpaceS31 : Type := OnePoint ℚ × OnePoint ℚ

/-! ### 2. Steen--Seebach Counterexample #99 (S97) -/

/-- Carrier of Steen--Seebach Counterexample #99 (S97): $\omega^2 \cup \{\infty_x, \infty_y\}$,
where `grid c r` represents column `c` and row `r` of $\omega^2$. -/
inductive SpaceS97 : Type
  /-- Discrete grid point `(col, row)` in $\omega^2$. -/
  | grid (col row : ℕ) : SpaceS97
  /-- Horizontal point at infinity $\infty_x$, whose neighborhoods contain cofinitely many points
  in every row. -/
  | inftyX : SpaceS97
  /-- Vertical point at infinity $\infty_y$, whose neighborhoods contain cofinitely many entire
  rows. -/
  | inftyY : SpaceS97
  deriving DecidableEq

/-- `SpaceS97` is nontrivial. -/
instance SpaceS97.instNontrivial : Nontrivial SpaceS97 :=
  ⟨⟨SpaceS97.inftyX, SpaceS97.inftyY, by decide⟩⟩

/-- Topology on `SpaceS97`: points of $\omega^2$ are isolated, neighborhoods of `inftyX` omit at
most finitely many elements from each row, and neighborhoods of `inftyY` omit at most finitely
many entire rows. -/
instance SpaceS97.instTopologicalSpace : TopologicalSpace SpaceS97 where
  IsOpen U :=
    (SpaceS97.inftyX ∈ U → ∀ r : ℕ, {c : ℕ | SpaceS97.grid c r ∉ U}.Finite) ∧
      (SpaceS97.inftyY ∈ U → {r : ℕ | ∃ c : ℕ, SpaceS97.grid c r ∉ U}.Finite)
  isOpen_univ := ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun hx r ↦ ?_, fun hy ↦ ?_⟩
    · refine ((hU.1 hx.1 r).union (hV.1 hx.2 r)).subset fun c hc ↦ ?_
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      exact hc ⟨not_not.mp hnot.1, not_not.mp hnot.2⟩
    · refine ((hU.2 hy.1).union (hV.2 hy.2)).subset fun r ⟨c, hc⟩ ↦ ?_
      by_cases hcU : SpaceS97.grid c r ∈ U
      · exact Or.inr ⟨c, fun hcV ↦ hc ⟨hcU, hcV⟩⟩
      · exact Or.inl ⟨c, hcU⟩
  isOpen_sUnion S hS := by
    refine ⟨fun ⟨U, hUS, hxU⟩ r ↦ ?_, fun ⟨U, hUS, hyU⟩ ↦ ?_⟩
    · exact (hS U hUS).1 hxU r |>.subset fun c hc hcU ↦ hc ⟨U, hUS, hcU⟩
    · exact (hS U hUS).2 hyU |>.subset fun r ⟨c, hc⟩ ↦ ⟨c, fun hcU ↦ hc ⟨U, hUS, hcU⟩⟩

/-- Open-set characterization for `SpaceS97`. -/
@[simp]
theorem SpaceS97.isOpen_iff {U : Set SpaceS97} :
    IsOpen U ↔
      (SpaceS97.inftyX ∈ U → ∀ r : ℕ, {c : ℕ | SpaceS97.grid c r ∉ U}.Finite) ∧
        (SpaceS97.inftyY ∈ U → {r : ℕ | ∃ c : ℕ, SpaceS97.grid c r ∉ U}.Finite) :=
  Iff.rfl

/-- Every grid singleton `{grid c r}` in `SpaceS97` is open. -/
theorem SpaceS97.isOpen_singleton_grid (c r : ℕ) : IsOpen ({SpaceS97.grid c r} : Set SpaceS97) := by
  simp

/-! ### 3. The Arens--Fort Space (S23) and Its One-Point Compactification (S165) -/

/-- Carrier of the Arens--Fort space (S23): $\omega^2 \cup \{z\}$, where `grid c r` represents
column `c` and row `r` of $\omega^2$ and `z` is the non-isolated point. -/
inductive ArensFort : Type
  /-- Discrete grid point `(col, row)` in $\omega^2$. -/
  | grid (col row : ℕ) : ArensFort
  /-- Distinguished non-isolated point $z$, whose neighborhoods contain cofinitely many points in
  cofinitely many columns. -/
  | z : ArensFort
  deriving DecidableEq

/-- `ArensFort` is nontrivial. -/
instance ArensFort.instNontrivial : Nontrivial ArensFort :=
  ⟨⟨ArensFort.grid 0 0, ArensFort.z, by decide⟩⟩

/-- Topology on `ArensFort`: points of $\omega^2$ are isolated, and a subset containing `z` is open
if and only if for all but finitely many columns `c`, all but finitely many points of column `c`
belong to the subset. -/
instance ArensFort.instTopologicalSpace : TopologicalSpace ArensFort where
  IsOpen U := ArensFort.z ∈ U → {c : ℕ | {r : ℕ | ArensFort.grid c r ∉ U}.Infinite}.Finite
  isOpen_univ _ := by simp [Set.finite_empty]
  isOpen_inter U V hU hV hz := by
    refine ((hU hz.1).union (hV hz.2)).subset fun c hc ↦ ?_
    have hc' : {r : ℕ | ArensFort.grid c r ∉ U ∩ V}.Infinite := hc
    have hsub : {r : ℕ | ArensFort.grid c r ∉ U ∩ V} =
        {r : ℕ | ArensFort.grid c r ∉ U} ∪ {r : ℕ | ArensFort.grid c r ∉ V} := by
      ext r
      change ArensFort.grid c r ∉ U ∩ V ↔
        ArensFort.grid c r ∉ U ∨ ArensFort.grid c r ∉ V
      rw [Set.mem_inter_iff]
      tauto
    rw [hsub, Set.infinite_union] at hc'
    exact hc'
  isOpen_sUnion S hS := by
    rintro ⟨U, hUS, hzU⟩
    exact (hS U hUS hzU).subset fun c hc ↦
      Set.Infinite.mono (s := {r : ℕ | ArensFort.grid c r ∉ ⋃₀ S})
        (fun r hr hrU ↦ hr ⟨U, hUS, hrU⟩) hc

/-- Open-set characterization for `ArensFort`. -/
@[simp]
theorem ArensFort.isOpen_iff {U : Set ArensFort} :
    IsOpen U ↔
      (ArensFort.z ∈ U → {c : ℕ | {r : ℕ | ArensFort.grid c r ∉ U}.Infinite}.Finite) :=
  Iff.rfl

/-- Every grid singleton `{grid c r}` in `ArensFort` is open. -/
theorem ArensFort.isOpen_singleton_grid (c r : ℕ) :
    IsOpen ({ArensFort.grid c r} : Set ArensFort) := by
  simp

/-- Counterexample S165: the Alexandroff one-point compactification `OnePoint ArensFort` of the
Arens--Fort space. -/
abbrev SpaceS165 : Type := OnePoint ArensFort

/-! ### 4. Point-Doubling Construction and `[0, ω₁]` with a Doubled Top Point (S37) -/

/-- The space $X' = X \cup \{x'\}$ obtained from $X$ by adjoining a duplicate `dup` of a point
`x₀ : X`. -/
inductive DoublePoint (X : Type*) (x₀ : X) : Type _
  /-- Original point of $X$. -/
  | orig (x : X) : DoublePoint X x₀
  /-- Duplicate point $x'$ mirroring punctured neighborhoods of `x₀`. -/
  | dup : DoublePoint X x₀

/-- `DoublePoint.orig` is injective. -/
theorem DoublePoint.orig_injective {X : Type*} {x₀ : X} :
    Function.Injective (DoublePoint.orig (X := X) (x₀ := x₀)) :=
  fun _ _ h ↦ DoublePoint.orig.inj h

/-- `DoublePoint X x₀` is nontrivial. -/
instance DoublePoint.instNontrivial {X : Type*} {x₀ : X} : Nontrivial (DoublePoint X x₀) :=
  ⟨⟨DoublePoint.orig x₀, DoublePoint.dup, fun h ↦ by cases h⟩⟩

/-- Topology on `DoublePoint X x₀` generated by the open subsets of $X$ together with sets of the
form `{dup} ∪ orig '' (U \ {x₀})` for open neighborhoods $U$ of `x₀` in $X$. -/
instance DoublePoint.instTopologicalSpace (X : Type*) [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (DoublePoint X x₀) :=
  TopologicalSpace.generateFrom
    ({W : Set (DoublePoint X x₀) | ∃ V : Set X, IsOpen V ∧ W = DoublePoint.orig '' V} ∪
      {W : Set (DoublePoint X x₀) | ∃ U : Set X,
        IsOpen U ∧ x₀ ∈ U ∧ W = insert DoublePoint.dup (DoublePoint.orig '' (U \ {x₀}))})

/-- Open-set characterization for `DoublePoint X x₀` when $X$ is a $T_1$-space. -/
theorem DoublePoint.isOpen_iff {X : Type*} [TopologicalSpace X] [T1Space X] {x₀ : X}
    {W : Set (DoublePoint X x₀)} :
    IsOpen W ↔
      IsOpen ((DoublePoint.orig ⁻¹' W) \ {x₀}) ∧
        (DoublePoint.orig x₀ ∈ W →
          ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ DoublePoint.orig ⁻¹' W) ∧
        (DoublePoint.dup ∈ W →
          ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ U \ {x₀} ⊆ DoublePoint.orig ⁻¹' W) := by
  classical
  constructor
  · intro hW
    induction hW with
    | basic S hS =>
      rcases hS with ⟨V, hVo, rfl⟩ | ⟨U, hUo, hx₀U, rfl⟩
      · have hpre : (DoublePoint.orig (x₀ := x₀)) ⁻¹' (DoublePoint.orig '' V) = V :=
          Set.preimage_image_eq V (DoublePoint.orig_injective (x₀ := x₀))
        refine ⟨by rw [hpre]; exact hVo.sdiff isClosed_singleton, fun hx ↦ ?_, fun hd ↦ ?_⟩
        · exact ⟨V, hVo, hpre ▸ hx, hpre.symm.subset⟩
        · rcases hd with ⟨_, _, ⟨⟩⟩
      · have hpre : (DoublePoint.orig (x₀ := x₀)) ⁻¹'
            (insert DoublePoint.dup (DoublePoint.orig '' (U \ {x₀}))) = U \ {x₀} := by
          ext y
          simp [DoublePoint.orig_injective.eq_iff]
        refine ⟨by rw [hpre]; exact (hUo.sdiff isClosed_singleton).sdiff isClosed_singleton,
          fun hx ↦ ?_, fun _ ↦ ⟨U, hUo, hx₀U, hpre.symm.subset⟩⟩
        have hx' : x₀ ∈ U \ {x₀} := hpre ▸ hx
        exact False.elim (hx'.2 rfl)
    | univ =>
      exact ⟨isOpen_univ.sdiff isClosed_singleton,
        fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, Set.subset_univ _⟩,
        fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, Set.subset_univ _⟩⟩
    | inter S₁ S₂ _ _ ih₁ ih₂ =>
      refine ⟨by
          have heq : (DoublePoint.orig ⁻¹' (S₁ ∩ S₂)) \ {x₀} =
              ((DoublePoint.orig ⁻¹' S₁) \ {x₀}) ∩ ((DoublePoint.orig ⁻¹' S₂) \ {x₀}) := by
            ext y
            simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff]
            tauto
          exact heq ▸ ih₁.1.inter ih₂.1,
        fun hx ↦ ?_, fun hd ↦ ?_⟩
      · obtain ⟨V₁, hV₁o, hx₁, hsub₁⟩ := ih₁.2.1 hx.1
        obtain ⟨V₂, hV₂o, hx₂, hsub₂⟩ := ih₂.2.1 hx.2
        exact ⟨V₁ ∩ V₂, hV₁o.inter hV₂o, ⟨hx₁, hx₂⟩, Set.inter_subset_inter hsub₁ hsub₂⟩
      · obtain ⟨U₁, hU₁o, hx₁, hsub₁⟩ := ih₁.2.2 hd.1
        obtain ⟨U₂, hU₂o, hx₂, hsub₂⟩ := ih₂.2.2 hd.2
        refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ⟨hx₁, hx₂⟩, fun y hy ↦
          ⟨hsub₁ ⟨hy.1.1, hy.2⟩, hsub₂ ⟨hy.1.2, hy.2⟩⟩⟩
    | sUnion 𝒜 _ ih =>
      refine ⟨by
          have heq : (DoublePoint.orig ⁻¹' (⋃₀ 𝒜)) \ {x₀} =
              ⋃ S ∈ 𝒜, ((DoublePoint.orig ⁻¹' S) \ {x₀}) := by
            ext y
            simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_sUnion, Set.mem_iUnion,
              Set.mem_singleton_iff]
            exact ⟨fun ⟨⟨S, hS𝒜, hyS⟩, hyx⟩ ↦ ⟨S, hS𝒜, hyS, hyx⟩,
              fun ⟨S, hS𝒜, hyS, hyx⟩ ↦ ⟨⟨S, hS𝒜, hyS⟩, hyx⟩⟩
          exact heq ▸ isOpen_biUnion fun S hS𝒜 ↦ (ih S hS𝒜).1,
        fun ⟨S, hS𝒜, hxS⟩ ↦ ?_, fun ⟨S, hS𝒜, hdS⟩ ↦ ?_⟩
      · obtain ⟨V, hVo, hxV, hsub⟩ := (ih S hS𝒜).2.1 hxS
        exact ⟨V, hVo, hxV, hsub.trans (Set.preimage_mono (Set.subset_sUnion_of_mem hS𝒜))⟩
      · obtain ⟨U, hUo, hxU, hsub⟩ := (ih S hS𝒜).2.2 hdS
        exact ⟨U, hUo, hxU, hsub.trans (Set.preimage_mono (Set.subset_sUnion_of_mem hS𝒜))⟩
  · rintro ⟨hpunc, horig, hdup⟩
    have hgen_orig : ∀ V : Set X, IsOpen V → IsOpen (DoublePoint.orig (x₀ := x₀) '' V) :=
      fun V hVo ↦ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨V, hVo, rfl⟩)
    have hgen_dup : ∀ U : Set X, IsOpen U → x₀ ∈ U →
        IsOpen (insert DoublePoint.dup (DoublePoint.orig (x₀ := x₀) '' (U \ {x₀}))) :=
      fun U hUo hxU ↦ TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨U, hUo, hxU, rfl⟩)
    let W₀ : Set (DoublePoint X x₀) := DoublePoint.orig '' ((DoublePoint.orig ⁻¹' W) \ {x₀})
    let W₁ : Set (DoublePoint X x₀) :=
      if hx : DoublePoint.orig x₀ ∈ W then
        DoublePoint.orig '' (Classical.choose (horig hx))
      else ∅
    let W₂ : Set (DoublePoint X x₀) :=
      if hd : DoublePoint.dup ∈ W then
        insert DoublePoint.dup (DoublePoint.orig '' ((Classical.choose (hdup hd)) \ {x₀}))
      else ∅
    have hW₀o : IsOpen W₀ := hgen_orig _ hpunc
    have hW₁o : IsOpen W₁ := by
      dsimp only [W₁]
      split_ifs with hx
      · exact hgen_orig _ (Classical.choose_spec (horig hx)).1
      · exact isOpen_empty
    have hW₂o : IsOpen W₂ := by
      dsimp only [W₂]
      split_ifs with hd
      · have hspec := Classical.choose_spec (hdup hd)
        exact hgen_dup _ hspec.1 hspec.2.1
      · exact isOpen_empty
    have heq : W = (W₀ ∪ W₁) ∪ W₂ := by
      ext z
      rcases z with y | _
      · constructor
        · intro hyW
          by_cases hyx : y = x₀
          · subst hyx
            have hspec := Classical.choose_spec (horig hyW)
            refine Or.inl (Or.inr ?_)
            dsimp only [W₁]
            split_ifs
            exact ⟨y, hspec.2.1, rfl⟩
          · exact Or.inl (Or.inl ⟨y, ⟨hyW, hyx⟩, rfl⟩)
        · rintro ((⟨y', hy', hy'eq⟩ | h₁) | h₂)
          · rw [← DoublePoint.orig_injective hy'eq]
            exact hy'.1
          · dsimp only [W₁] at h₁
            split_ifs at h₁ with hx
            · obtain ⟨y', hy', hy'eq⟩ := h₁
              rw [← DoublePoint.orig_injective hy'eq]
              exact (Classical.choose_spec (horig hx)).2.2 hy'
            · cases h₁
          · dsimp only [W₂] at h₂
            split_ifs at h₂ with hd
            · rcases h₂ with h_abs | ⟨y', hy', hy'eq⟩
              · cases h_abs
              · rw [← DoublePoint.orig_injective hy'eq]
                exact (Classical.choose_spec (hdup hd)).2.2 hy'
            · cases h₂
      · constructor
        · intro hdW
          exact Or.inr (by dsimp only [W₂]; split_ifs; exact Set.mem_insert _ _)
        · rintro ((⟨_, _, ⟨⟩⟩ | h₁) | h₂)
          · dsimp only [W₁] at h₁
            split_ifs at h₁ with hx
            · rcases h₁ with ⟨_, _, ⟨⟩⟩
            · cases h₁
          · dsimp only [W₂] at h₂
            split_ifs at h₂ with hd
            · exact hd
            · cases h₂
    exact heq ▸ (hW₀o.union hW₁o).union hW₂o

/-- A `Type 0` carrier order-isomorphic and homeomorphic to the closed ordinal interval
`[0, ω₁]` (`Set.Iic (Ordinal.omega.{0} 1)`), constructed via `Ordinal.small_Iic_omega_one`. -/
structure OmegaOneSucc : Type where
  /-- Underlying `Shrink.{0}` element of `Set.Iic (Ordinal.omega.{0} 1)`. -/
  toShrink : @Shrink.{0} (Set.Iic (Ordinal.omega.{0} 1)) Ordinal.small_Iic_omega_one

/-- Canonical bijection between `OmegaOneSucc` and `Set.Iic (Ordinal.omega.{0} 1)`. -/
noncomputable def OmegaOneSucc.equivIic : OmegaOneSucc ≃ Set.Iic (Ordinal.omega.{0} 1) :=
  { toFun := fun x ↦ (@equivShrink.{0} _ Ordinal.small_Iic_omega_one).symm x.toShrink
    invFun := fun y ↦ ⟨@equivShrink.{0} _ Ordinal.small_Iic_omega_one y⟩
    left_inv := fun ⟨x⟩ ↦ by simp
    right_inv := fun y ↦ by simp }

/-- Linear order on `OmegaOneSucc` transported from `[0, ω₁]`. -/
noncomputable instance OmegaOneSucc.instLinearOrder : LinearOrder OmegaOneSucc :=
  LinearOrder.lift' OmegaOneSucc.equivIic OmegaOneSucc.equivIic.injective

/-- Order isomorphism between `OmegaOneSucc` and `Set.Iic (Ordinal.omega.{0} 1)`. -/
noncomputable def OmegaOneSucc.orderIsoIic : OmegaOneSucc ≃o Set.Iic (Ordinal.omega.{0} 1) :=
  { OmegaOneSucc.equivIic with map_rel_iff' := Iff.rfl }

/-- Order topology on `OmegaOneSucc`. -/
noncomputable instance OmegaOneSucc.instTopologicalSpace : TopologicalSpace OmegaOneSucc :=
  Preorder.topology OmegaOneSucc

/-- `OmegaOneSucc` carries its `OrderTopology`. -/
instance OmegaOneSucc.instOrderTopology : OrderTopology OmegaOneSucc := ⟨rfl⟩

/-- Homeomorphism between `OmegaOneSucc` and `Set.Iic (Ordinal.omega.{0} 1)`. -/
noncomputable def OmegaOneSucc.homeomorphIic : OmegaOneSucc ≃ₜ Set.Iic (Ordinal.omega.{0} 1) :=
  OmegaOneSucc.orderIsoIic.toHomeomorph

/-- `OmegaOneSucc` is compact. -/
instance OmegaOneSucc.instCompactSpace : CompactSpace OmegaOneSucc :=
  OmegaOneSucc.homeomorphIic.symm.compactSpace

/-- `OmegaOneSucc` is Hausdorff (`T2Space`). -/
instance OmegaOneSucc.instT2Space : T2Space OmegaOneSucc := inferInstance

/-- Top element $\omega_1$ of `OmegaOneSucc`. -/
noncomputable def OmegaOneSucc.topPt : OmegaOneSucc :=
  OmegaOneSucc.orderIsoIic.symm ⟨Ordinal.omega.{0} 1, Set.mem_Iic.mpr le_rfl⟩

/-- Every element of `OmegaOneSucc` is `≤ OmegaOneSucc.topPt`. -/
theorem OmegaOneSucc.le_topPt (x : OmegaOneSucc) : x ≤ OmegaOneSucc.topPt := by
  rw [← OmegaOneSucc.orderIsoIic.le_iff_le]
  dsimp only [OmegaOneSucc.topPt]
  rw [OrderIso.apply_symm_apply]
  exact Subtype.mk_le_mk.mpr (Set.mem_Iic.mp (OmegaOneSucc.orderIsoIic x).2)

/-- Counterexample S37: the ordinal space $(\omega_1 + 1) \cup \{\omega_1'\}$ obtained by doubling
the top point $\omega_1$ of `OmegaOneSucc`. -/
noncomputable abbrev SpaceS37 : Type := DoublePoint OmegaOneSucc OmegaOneSucc.topPt

/-! ### 5. Marshall Williams's Space $[0, \infty) \cup \{\infty_1, \infty_2\}$ (S192) -/

/-- Carrier of Marshall Williams's space (S192): $[0, \infty) \cup \{\infty_1, \infty_2\}$. -/
inductive SpaceS192 : Type
  /-- Finite point in $[0, \infty)$. -/
  | real (x : Set.Ici (0 : ℝ)) : SpaceS192
  /-- First point at infinity $\infty_1$, whose basic neighborhoods avoid even integers
  $2\mathbb{Z}$. -/
  | infty1 : SpaceS192
  /-- Second point at infinity $\infty_2$, whose basic neighborhoods avoid odd integers
  $2\mathbb{Z} + 1$. -/
  | infty2 : SpaceS192

/-- `SpaceS192.real` is injective. -/
theorem SpaceS192.real_injective : Function.Injective SpaceS192.real :=
  fun _ _ h ↦ SpaceS192.real.inj h

/-- `SpaceS192` is nontrivial. -/
instance SpaceS192.instNontrivial : Nontrivial SpaceS192 :=
  ⟨⟨SpaceS192.infty1, SpaceS192.infty2, fun h ↦ by cases h⟩⟩

/-- Topology on `SpaceS192`: $[0, \infty)$ is an open Euclidean subspace, neighborhoods of
`infty1` contain $\{\infty_1\} \cup ((a, \infty) \setminus 2\mathbb{Z})$ for some $a \ge 0$, and
neighborhoods of `infty2` contain $\{\infty_2\} \cup ((a, \infty) \setminus (2\mathbb{Z} + 1))$
for some $a \ge 0$. -/
instance SpaceS192.instTopologicalSpace : TopologicalSpace SpaceS192 where
  IsOpen U :=
    IsOpen (SpaceS192.real ⁻¹' U) ∧
      (SpaceS192.infty1 ∈ U →
        ∃ a : ℝ, 0 ≤ a ∧ ∀ (x : Set.Ici (0 : ℝ)), a < x.1 →
          (∀ k : ℤ, x.1 ≠ 2 * (k : ℝ)) → SpaceS192.real x ∈ U) ∧
      (SpaceS192.infty2 ∈ U →
        ∃ a : ℝ, 0 ≤ a ∧ ∀ (x : Set.Ici (0 : ℝ)), a < x.1 →
          (∀ k : ℤ, x.1 ≠ 2 * (k : ℝ) + 1) → SpaceS192.real x ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ trivial⟩,
    fun _ ↦ ⟨0, le_rfl, fun _ _ _ ↦ trivial⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · obtain ⟨aU, haU, hsubU⟩ := hU.2.1 h1.1
      obtain ⟨aV, haV, hsubV⟩ := hV.2.1 h1.2
      refine ⟨max aU aV, le_max_of_le_left haU, fun x hx hpar ↦
        ⟨hsubU x (lt_of_le_of_lt (le_max_left _ _) hx) hpar,
          hsubV x (lt_of_le_of_lt (le_max_right _ _) hx) hpar⟩⟩
    · obtain ⟨aU, haU, hsubU⟩ := hU.2.2 h2.1
      obtain ⟨aV, haV, hsubV⟩ := hV.2.2 h2.2
      refine ⟨max aU aV, le_max_of_le_left haU, fun x hx hpar ↦
        ⟨hsubU x (lt_of_le_of_lt (le_max_left _ _) hx) hpar,
          hsubV x (lt_of_le_of_lt (le_max_right _ _) hx) hpar⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨by
        rw [Set.preimage_sUnion]
        exact isOpen_biUnion fun U hUS ↦ (hS U hUS).1,
      fun ⟨U, hUS, h1U⟩ ↦ ?_, fun ⟨U, hUS, h2U⟩ ↦ ?_⟩
    · obtain ⟨a, ha, hsub⟩ := (hS U hUS).2.1 h1U
      exact ⟨a, ha, fun x hx hpar ↦ ⟨U, hUS, hsub x hx hpar⟩⟩
    · obtain ⟨a, ha, hsub⟩ := (hS U hUS).2.2 h2U
      exact ⟨a, ha, fun x hx hpar ↦ ⟨U, hUS, hsub x hx hpar⟩⟩

/-- Open-set characterization for `SpaceS192`. -/
@[simp]
theorem SpaceS192.isOpen_iff {U : Set SpaceS192} :
    IsOpen U ↔
      IsOpen (SpaceS192.real ⁻¹' U) ∧
        (SpaceS192.infty1 ∈ U →
          ∃ a : ℝ, 0 ≤ a ∧ ∀ (x : Set.Ici (0 : ℝ)), a < x.1 →
            (∀ k : ℤ, x.1 ≠ 2 * (k : ℝ)) → SpaceS192.real x ∈ U) ∧
        (SpaceS192.infty2 ∈ U →
          ∃ a : ℝ, 0 ≤ a ∧ ∀ (x : Set.Ici (0 : ℝ)), a < x.1 →
            (∀ k : ℤ, x.1 ≠ 2 * (k : ℝ) + 1) → SpaceS192.real x ∈ U) :=
  Iff.rfl

/-! ### 6. Coarsened Grid Space $\omega^2 \cup \{\infty_x, \infty_y\}$ (S185) -/

/-- Carrier of Counterexample S185: $\omega^2 \cup \{\infty_x, \infty_y\}$ with `grid col row`. -/
inductive SpaceS185 : Type
  /-- Discrete grid point `(col, row)` in $\omega^2$. -/
  | grid (col row : ℕ) : SpaceS185
  /-- Horizontal point at infinity $\infty_x$, whose neighborhoods contain cofinitely many entire
  columns. -/
  | inftyX : SpaceS185
  /-- Vertical point at infinity $\infty_y$, whose neighborhoods contain cofinitely many entire
  rows. -/
  | inftyY : SpaceS185
  deriving DecidableEq

/-- `SpaceS185` is nontrivial. -/
instance SpaceS185.instNontrivial : Nontrivial SpaceS185 :=
  ⟨⟨SpaceS185.inftyX, SpaceS185.inftyY, by decide⟩⟩

/-- Topology on `SpaceS185`: $\omega^2$ is discrete, neighborhoods of `inftyX` contain all but
finitely many columns, and neighborhoods of `inftyY` contain all but finitely many rows. -/
instance SpaceS185.instTopologicalSpace : TopologicalSpace SpaceS185 where
  IsOpen U :=
    (SpaceS185.inftyX ∈ U → {c : ℕ | ∃ r : ℕ, SpaceS185.grid c r ∉ U}.Finite) ∧
      (SpaceS185.inftyY ∈ U → {r : ℕ | ∃ c : ℕ, SpaceS185.grid c r ∉ U}.Finite)
  isOpen_univ := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
    · refine ((hU.1 hx.1).union (hV.1 hx.2)).subset fun c ⟨r, hc⟩ ↦ ?_
      by_cases hcU : SpaceS185.grid c r ∈ U
      · exact Or.inr ⟨r, fun hcV ↦ hc ⟨hcU, hcV⟩⟩
      · exact Or.inl ⟨r, hcU⟩
    · refine ((hU.2 hy.1).union (hV.2 hy.2)).subset fun r ⟨c, hc⟩ ↦ ?_
      by_cases hcU : SpaceS185.grid c r ∈ U
      · exact Or.inr ⟨c, fun hcV ↦ hc ⟨hcU, hcV⟩⟩
      · exact Or.inl ⟨c, hcU⟩
  isOpen_sUnion S hS := by
    refine ⟨fun ⟨U, hUS, hxU⟩ ↦ ?_, fun ⟨U, hUS, hyU⟩ ↦ ?_⟩
    · exact (hS U hUS).1 hxU |>.subset fun c ⟨r, hc⟩ ↦ ⟨r, fun hcU ↦ hc ⟨U, hUS, hcU⟩⟩
    · exact (hS U hUS).2 hyU |>.subset fun r ⟨c, hc⟩ ↦ ⟨c, fun hcU ↦ hc ⟨U, hUS, hcU⟩⟩

/-- Open-set characterization for `SpaceS185`. -/
@[simp]
theorem SpaceS185.isOpen_iff {U : Set SpaceS185} :
    IsOpen U ↔
      (SpaceS185.inftyX ∈ U → {c : ℕ | ∃ r : ℕ, SpaceS185.grid c r ∉ U}.Finite) ∧
        (SpaceS185.inftyY ∈ U → {r : ℕ | ∃ c : ℕ, SpaceS185.grid c r ∉ U}.Finite) :=
  Iff.rfl

/-- Every grid singleton `{grid c r}` in `SpaceS185` is open. -/
theorem SpaceS185.isOpen_singleton_grid (c r : ℕ) :
    IsOpen ({SpaceS185.grid c r} : Set SpaceS185) := by
  simp

/-! ### 7. Sequential Tail Cone $(X \times \omega) \cup \{\infty\}$ and Space S186 -/

/-- Carrier of $(X \times \omega) \cup \{\infty\}$ (`SeqCone X`), adjoining a tail point `infty`
to the countable discrete sum $X \times \mathbb{N}$. -/
inductive SeqCone (X : Type*) : Type _
  /-- Finite-level point $(x, n) \in X \times \mathbb{N}$. -/
  | elem (x : X) (n : ℕ) : SeqCone X
  /-- Tail point $\infty$ whose neighborhoods contain $X \times \{n \mid N \le n\}$. -/
  | infty : SeqCone X

/-- `SeqCone X` is nontrivial whenever $X$ is nonempty. -/
instance SeqCone.instNontrivial {X : Type*} [Nonempty X] : Nontrivial (SeqCone X) :=
  let ⟨x₀⟩ := ‹Nonempty X›
  ⟨⟨SeqCone.elem x₀ 0, SeqCone.infty, fun h ↦ by cases h⟩⟩

/-- Topology on `SeqCone X`: $X \times \mathbb{N}$ is open with the product topology (`ℕ` discrete),
and neighborhoods of `infty` contain $X \times \{n \in \mathbb{N} \mid N \le n\}$ for some $N$. -/
instance SeqCone.instTopologicalSpace (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (SeqCone X) where
  IsOpen U :=
    (∀ n : ℕ, IsOpen {x : X | SeqCone.elem x n ∈ U}) ∧
      (SeqCone.infty ∈ U → ∃ N : ℕ, ∀ (x : X) (n : ℕ), N ≤ n → SeqCone.elem x n ∈ U)
  isOpen_univ := ⟨fun _ ↦ isOpen_univ, fun _ ↦ ⟨0, fun _ _ _ ↦ trivial⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun n ↦ (hU.1 n).inter (hV.1 n), fun hinf ↦ ?_⟩
    obtain ⟨NU, hNU⟩ := hU.2 hinf.1
    obtain ⟨NV, hNV⟩ := hV.2 hinf.2
    exact ⟨max NU NV, fun x n hn ↦
      ⟨hNU x n (le_trans (le_max_left _ _) hn), hNV x n (le_trans (le_max_right _ _) hn)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun n ↦ ?_, fun ⟨U, hUS, hinfU⟩ ↦ ?_⟩
    · have heq : {x : X | SeqCone.elem x n ∈ ⋃₀ S} =
          ⋃ U ∈ S, {x : X | SeqCone.elem x n ∈ U} := by
        ext x
        simp
      exact heq ▸ isOpen_biUnion fun U hUS ↦ (hS U hUS).1 n
    · obtain ⟨N, hN⟩ := (hS U hUS).2 hinfU
      exact ⟨N, fun x n hn ↦ ⟨U, hUS, hN x n hn⟩⟩

/-- Open-set characterization for `SeqCone X`. -/
@[simp]
theorem SeqCone.isOpen_iff {X : Type*} [TopologicalSpace X] {U : Set (SeqCone X)} :
    IsOpen U ↔
      (∀ n : ℕ, IsOpen {x : X | SeqCone.elem x n ∈ U}) ∧
        (SeqCone.infty ∈ U → ∃ N : ℕ, ∀ (x : X) (n : ℕ), N ≤ n → SeqCone.elem x n ∈ U) :=
  Iff.rfl

/-- Counterexample S186: `(SpaceS97 × ℕ) ∪ {∞}` (`SeqCone SpaceS97`). -/
abbrev SpaceS186 : Type := SeqCone SpaceS97

end Papers.arxiv_2312_08328
