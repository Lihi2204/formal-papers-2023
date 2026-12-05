module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Cyclic Domination Partition and Lazy Propagation Invariants for 2D Skip Orthogonal Lists

This module develops the cyclic domination partition theory and lazy-propagation invariant
preservation for 2D Skip Orthogonal Lists in `arXiv:2310.18446v1` under standard Lean axioms:

1. **1D and 2D Cyclic Domination Partition**: self-domination, level membership, existence and
   uniqueness of the dominating parent at every non-empty level `ℓ` on a finite non-empty
   `CircularOrder` (`existsUnique_dominates1D`, `existsUnique_dominates2D`), adjacent-level
   domination transitivity (`dominates1D_trans_succ`, `dominates2D_trans_succ`), and the disjoint
   partition of `S × S` into domination cones indexed by `skipOrthogonalLayer h ℓ`.
2. **Lazy Propagation Invariant Preservation**: top-layer range addition `applyTopLayerRangeAdd`
   preserving `IsLazyConsistent` under uniform cost shifts `C p + val`, exactness of the
   top-layer global minimum query `globalMinQuery_eq_inf`, and invariant preservation under
   single-node downward lazy tag propagation `pushDownLayer`.
3. **Non-Degenerate Intended-Domain Witness (`ZMod 4`)**: concrete 3-level Skip Orthogonal List
   with height profile `![0, 1, 2, 1]`, non-constant cost matrix, non-zero lazy tags, verified
   `IsLazyConsistent`, and positive/negative `dominates2D` witnesses.

## Main declarations

- `Papers.arxiv_2310_18446.dominates1D_self`, `Papers.arxiv_2310_18446.dominates2D_self`,
  `Papers.arxiv_2310_18446.existsUnique_dominates1D`,
  `Papers.arxiv_2310_18446.existsUnique_dominates2D`,
  `Papers.arxiv_2310_18446.dominates1D_trans_succ`,
  `Papers.arxiv_2310_18446.dominates2D_trans_succ`,
  `Papers.arxiv_2310_18446.dominates2D_disjoint`,
  `Papers.arxiv_2310_18446.iUnion_dominates2D_eq_univ`
- `Papers.arxiv_2310_18446.applyTopLayerRangeAdd`,
  `Papers.arxiv_2310_18446.IsLazyConsistent.applyTopLayerRangeAdd`,
  `Papers.arxiv_2310_18446.globalMinQuery`,
  `Papers.arxiv_2310_18446.globalMinQuery_eq_inf`,
  `Papers.arxiv_2310_18446.pushDownLayer`,
  `Papers.arxiv_2310_18446.IsLazyConsistent.pushDownLayer`
- `Papers.arxiv_2310_18446.witnessHeight`, `Papers.arxiv_2310_18446.witnessCost`,
  `Papers.arxiv_2310_18446.witnessSkipList`,
  `Papers.arxiv_2310_18446.isLazyConsistent_witnessSkipList`

## Source correspondence

- `body.tex` (`arXiv:2310.18446v1`): cyclic domination partition, ancestor tag accumulation, and
  `IsLazyConsistent` preservation.
- `appendix.tex` (lines 384–393, Range Update and Query) and
  `body.tex`: top-layer range addition `applyTopLayerRangeAdd` and
  top-layer global minimum query `globalMinQuery`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Order.Circular
open scoped BigOperators

/-! ### 1. Cyclic Domination Partition in 1D and 2D -/

section DominationBasics

variable {S : Type*} [CircularOrder S]

/-- Every key in `skipLevelSet h ℓ` dominates itself at level `ℓ`. -/
theorem dominates1D_self {h : S → ℕ} {ℓ : ℕ} {u : S} (hu : u ∈ skipLevelSet h ℓ) :
    dominates1D h ℓ u u :=
  dominates1D_iff.mpr ⟨mem_skipLevelSet_iff.mp hu, Or.inl rfl⟩

/-- Every node in `skipOrthogonalLayer h ℓ` dominates itself at level `ℓ`. -/
theorem dominates2D_self {h : S → ℕ} {ℓ : ℕ} {x : S × S} (hx : x ∈ skipOrthogonalLayer h ℓ) :
    dominates2D h ℓ x x :=
  dominates2D_iff_dominates1D.mpr
    ⟨dominates1D_self (mem_skipLevelSet_iff.mpr (mem_skipOrthogonalLayer_iff.mp hx).1),
     dominates1D_self (mem_skipLevelSet_iff.mpr (mem_skipOrthogonalLayer_iff.mp hx).2)⟩

/-- Any key dominating another at level `ℓ` belongs to `skipLevelSet h ℓ`. -/
theorem mem_skipLevelSet_of_dominates1D {h : S → ℕ} {ℓ : ℕ} {u₁ u₂ : S}
    (hdom : dominates1D h ℓ u₁ u₂) : u₁ ∈ skipLevelSet h ℓ :=
  mem_skipLevelSet_iff.mpr (dominates1D_iff.mp hdom).1

/-- Any node dominating another at level `ℓ` belongs to `skipOrthogonalLayer h ℓ`. -/
theorem mem_skipOrthogonalLayer_of_dominates2D {h : S → ℕ} {ℓ : ℕ} {y x : S × S}
    (hdom : dominates2D h ℓ y x) : y ∈ skipOrthogonalLayer h ℓ :=
  mem_skipOrthogonalLayer_iff.mpr
    ⟨(dominates2D_iff.mp hdom).1.1, (dominates2D_iff.mp hdom).1.2⟩

/-- Whenever `u₁ ≠ u₂`, the endpoint `u₂` belongs to `circularArcAfter u₁ u₂`. -/
theorem right_mem_circularArcAfter {u₁ u₂ : S} (hne : u₁ ≠ u₂) :
    u₂ ∈ circularArcAfter u₁ u₂ :=
  mem_circularArcAfter_iff.mpr ⟨btw_refl_right u₁ u₂, hne.symm⟩

/-- At level `0`, 1D domination reduces to equality. -/
theorem dominates1D_zero {h : S → ℕ} {u₁ u₂ : S} :
    dominates1D h 0 u₁ u₂ ↔ u₁ = u₂ := by
  rw [dominates1D_iff]
  refine ⟨fun ⟨_, hor⟩ ↦ ?_, fun heq ↦ ⟨Nat.zero_le _, Or.inl heq⟩⟩
  rcases hor with rfl | hall
  · rfl
  · by_contra hne
    exact Nat.not_lt_zero _ (hall u₂ (right_mem_circularArcAfter hne))

/-- At level `0`, 2D domination reduces to equality. -/
theorem dominates2D_zero {h : S → ℕ} {y x : S × S} :
    dominates2D h 0 y x ↔ y = x := by
  rw [dominates2D_iff_dominates1D, dominates1D_zero, dominates1D_zero, Prod.ext_iff]

/-- Characterization of `circularArcAfter u₁ u₂` in terms of the basepoint cut at `u₂` whenever
`u₁ ≠ u₂`: an element `u` lies in the clockwise half-open arc after `u₁` up to `u₂` iff `u = u₂`
or `u₁` strictly precedes `u` in `cutLT u₂`. -/
private lemma mem_circularArcAfter_iff_eq_or_cutLT {u₁ u₂ u : S} (hne : u₁ ≠ u₂) :
    u ∈ circularArcAfter u₁ u₂ ↔ u = u₂ ∨ cutLT u₂ u₁ u := by
  rw [mem_circularArcAfter_iff]
  rcases eq_or_ne u u₂ with rfl | hu₂
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨btw_refl_right u₁ u, hne.symm⟩⟩
  · constructor
    · rintro ⟨hbtw, hun⟩
      refine Or.inr ?_
      have hcutLE : cutLE u₂ u₁ u := (cutLE_iff_btw hu₂).mpr hbtw.cyclic_right
      rcases cutLE_iff.mp hcutLE with rfl | hlt
      · exact absurd rfl hun
      · exact hlt
    · rintro (rfl | hlt)
      · exact absurd rfl hu₂
      · have hbtw : btw u₁ u u₂ := ((cutLE_iff_btw hu₂).mp (Or.inr hlt)).cyclic_left
        have hun : u ≠ u₁ := fun heq ↦ cutLT_irrefl u₂ u₁ (heq ▸ hlt)
        exact ⟨hbtw, hun⟩

/-- Characterization of `dominates1D h ℓ u₁ u₂` via `BasepointCut u₂` when `u₂ ∉ skipLevelSet h ℓ`:
`u₁` dominates `u₂` at level `ℓ` iff `u₁ ∈ skipLevelSet h ℓ` and no element `u ∈ skipLevelSet h ℓ`
satisfies `cutLT u₂ u₁ u`. -/
private lemma dominates1D_iff_basepointCut {h : S → ℕ} {ℓ : ℕ} {u₁ u₂ : S}
    (hu₂ : u₂ ∉ skipLevelSet h ℓ) :
    dominates1D h ℓ u₁ u₂ ↔
      u₁ ∈ skipLevelSet h ℓ ∧ ∀ u ∈ skipLevelSet h ℓ, ¬ cutLT u₂ u₁ u := by
  rw [dominates1D_iff, mem_skipLevelSet_iff]
  have hu₂_lt : h u₂ < ℓ := Nat.lt_of_not_ge (fun hge ↦ hu₂ (mem_skipLevelSet_iff.mpr hge))
  constructor
  · rintro ⟨hu₁, rfl | hall⟩
    · exact absurd (mem_skipLevelSet_iff.mpr hu₁) hu₂
    · have hne : u₁ ≠ u₂ := fun heq ↦ hu₂ (mem_skipLevelSet_iff.mpr (heq ▸ hu₁))
      refine ⟨hu₁, fun u hu hlt ↦ ?_⟩
      have hmem : u ∈ circularArcAfter u₁ u₂ :=
        (mem_circularArcAfter_iff_eq_or_cutLT hne).mpr (Or.inr hlt)
      exact Nat.not_lt_of_ge (mem_skipLevelSet_iff.mp hu) (hall u hmem)
  · rintro ⟨hu₁, hmax⟩
    have hne : u₁ ≠ u₂ := fun heq ↦ hu₂ (mem_skipLevelSet_iff.mpr (heq ▸ hu₁))
    refine ⟨hu₁, Or.inr fun u hmem ↦ ?_⟩
    rcases (mem_circularArcAfter_iff_eq_or_cutLT hne).mp hmem with rfl | hlt
    · exact hu₂_lt
    · exact Nat.lt_of_not_ge fun hge ↦ hmax u (mem_skipLevelSet_iff.mpr hge) hlt

end DominationBasics

section FiniteDominationPartition

variable {S : Type*} [CircularOrder S]

/-- Existence and uniqueness of the 1D dominating parent at level `ℓ`: whenever
`(skipLevelSet h ℓ).Nonempty` on a finite `CircularOrder S`, every `u₂ : S` is dominated at level
`ℓ` by a unique `u₁ : S`. -/
theorem existsUnique_dominates1D [Finite S] {h : S → ℕ} {ℓ : ℕ}
    (hne : (skipLevelSet h ℓ).Nonempty) (u₂ : S) :
    ∃! u₁ : S, dominates1D h ℓ u₁ u₂ := by
  classical
  cases nonempty_fintype S
  let : Fintype (BasepointCut u₂) := Fintype.ofEquiv S (BasepointCut.equiv u₂).symm
  by_cases hu₂ : u₂ ∈ skipLevelSet h ℓ
  · refine ⟨u₂, dominates1D_self hu₂, fun u₁ hdom ↦ ?_⟩
    by_contra hne12
    have hmem : u₂ ∈ circularArcAfter u₁ u₂ := right_mem_circularArcAfter hne12
    rcases (dominates1D_iff.mp hdom).2 with heq | hall
    · exact hne12 heq
    · exact Nat.not_lt_of_ge (mem_skipLevelSet_iff.mp hu₂) (hall u₂ hmem)
  · let F : Finset (BasepointCut u₂) :=
      Finset.univ.filter fun x : BasepointCut u₂ ↦ x.toVal ∈ skipLevelSet h ℓ
    have hF : F.Nonempty := by
      obtain ⟨s₀, hs₀⟩ := hne
      exact ⟨BasepointCut.ofCut u₂ s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₀⟩⟩
    let m : BasepointCut u₂ := F.max' hF
    have hm_mem : m.toVal ∈ skipLevelSet h ℓ := (Finset.mem_filter.mp (F.max'_mem hF)).2
    refine ⟨m.toVal, ?_, ?_⟩
    · refine (dominates1D_iff_basepointCut hu₂).mpr ⟨hm_mem, fun u hu hlt ↦ ?_⟩
      have hx_mem : BasepointCut.ofCut u₂ u ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      have hle : BasepointCut.ofCut u₂ u ≤ m := F.le_max' _ hx_mem
      exact (cutLT_iff_cutLE_and_not_cutLE.mp hlt).2 hle
    · intro u₁ hdom
      obtain ⟨hu₁, hmax⟩ := (dominates1D_iff_basepointCut hu₂).mp hdom
      have hx₁_mem : BasepointCut.ofCut u₂ u₁ ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩
      have hle₁ : BasepointCut.ofCut u₂ u₁ ≤ m := F.le_max' _ hx₁_mem
      have hle₂ : m ≤ BasepointCut.ofCut u₂ u₁ :=
        not_cutLT_iff_cutLE.mp (hmax m.toVal hm_mem)
      exact congrArg BasepointCut.toVal (le_antisymm hle₁ hle₂)

/-- Existence and uniqueness of the 2D dominating parent at level `ℓ`: whenever
`(skipOrthogonalLayer h ℓ).Nonempty` on a finite `CircularOrder S`, every `x : S × S` is dominated
at level `ℓ` by a unique `y : S × S`. -/
theorem existsUnique_dominates2D [Finite S] {h : S → ℕ} {ℓ : ℕ}
    (hne : (skipOrthogonalLayer h ℓ).Nonempty) (x : S × S) :
    ∃! y : S × S, dominates2D h ℓ y x := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hne1 : (skipLevelSet h ℓ).Nonempty :=
    ⟨y₀.1, mem_skipLevelSet_iff.mpr (mem_skipOrthogonalLayer_iff.mp hy₀).1⟩
  obtain ⟨u₁, hu₁, hu₁_uniq⟩ := existsUnique_dominates1D hne1 x.1
  obtain ⟨v₁, hv₁, hv₁_uniq⟩ := existsUnique_dominates1D hne1 x.2
  refine ⟨(u₁, v₁), dominates2D_iff_dominates1D.mpr ⟨hu₁, hv₁⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := dominates2D_iff_dominates1D.mp hy
  exact Prod.ext (hu₁_uniq y.1 hy1) (hv₁_uniq y.2 hy2)

/-- Adjacent-level 1D domination transitivity: if `u₁` dominates `u₂` at level `ℓ + 1` and `u₂`
dominates `u₃` at level `ℓ`, then `u₁` dominates `u₃` at level `ℓ + 1`. -/
theorem dominates1D_trans_succ {h : S → ℕ} {ℓ : ℕ} {u₁ u₂ u₃ : S}
    (h₁ : dominates1D h (ℓ + 1) u₁ u₂) (h₂ : dominates1D h ℓ u₂ u₃) :
    dominates1D h (ℓ + 1) u₁ u₃ := by
  obtain ⟨hu₁_ht, hor₁⟩ := dominates1D_iff.mp h₁
  obtain ⟨_, hor₂⟩ := dominates1D_iff.mp h₂
  rw [dominates1D_iff]
  refine ⟨hu₁_ht, ?_⟩
  rcases eq_or_ne u₁ u₃ with rfl | hne13
  · exact Or.inl rfl
  refine Or.inr fun u hmem ↦ ?_
  rcases eq_or_ne u₁ u₂ with rfl | hne12
  · have h2 : ∀ w ∈ circularArcAfter u₁ u₃, h w < ℓ := hor₂.resolve_left hne13
    exact Nat.lt_succ_of_lt (h2 u hmem)
  rcases eq_or_ne u₂ u₃ with rfl | hne23
  · have h1 : ∀ w ∈ circularArcAfter u₁ u₂, h w < ℓ + 1 := hor₁.resolve_left hne12
    exact h1 u hmem
  have h1 : ∀ w ∈ circularArcAfter u₁ u₂, h w < ℓ + 1 := hor₁.resolve_left hne12
  have h2 : ∀ w ∈ circularArcAfter u₂ u₃, h w < ℓ := hor₂.resolve_left hne23
  rcases eq_or_ne u u₂ with heq_u | hu_ne2
  · rw [heq_u]
    exact h1 u₂ (right_mem_circularArcAfter hne12)
  rcases cutLT_trichotomous u₃ u₂ u with h2u | heq | hu2
  · have hmem23 : u ∈ circularArcAfter u₂ u₃ :=
      (mem_circularArcAfter_iff_eq_or_cutLT hne23).mpr (Or.inr h2u)
    exact Nat.lt_succ_of_lt (h2 u hmem23)
  · exact absurd heq.symm hu_ne2
  · rcases (mem_circularArcAfter_iff_eq_or_cutLT hne13).mp hmem with heq3 | h1u
    · rw [heq3]
      exact Nat.lt_succ_of_lt (h2 u₃ (right_mem_circularArcAfter hne23))
    · have hu_ne1 : u ≠ u₁ := (mem_circularArcAfter_iff.mp hmem).2
      have hsbtw : sbtw u₁ u u₂ := sbtw_of_cutLT_trans h1u hu2
      exact h1 u (mem_circularArcAfter_iff.mpr ⟨hsbtw.btw, hu_ne1⟩)

/-- Adjacent-level 2D domination transitivity: if `y` dominates `x` at level `ℓ + 1` and `x`
dominates `z` at level `ℓ`, then `y` dominates `z` at level `ℓ + 1`. -/
theorem dominates2D_trans_succ {h : S → ℕ} {ℓ : ℕ} {y x z : S × S}
    (h₁ : dominates2D h (ℓ + 1) y x) (h₂ : dominates2D h ℓ x z) :
    dominates2D h (ℓ + 1) y z := by
  obtain ⟨hyx1, hyx2⟩ := dominates2D_iff_dominates1D.mp h₁
  obtain ⟨hxz1, hxz2⟩ := dominates2D_iff_dominates1D.mp h₂
  exact dominates2D_iff_dominates1D.mpr
    ⟨dominates1D_trans_succ hyx1 hxz1, dominates1D_trans_succ hyx2 hxz2⟩

/-- Factorization of level-`ℓ + 1` domination through the unique level-`ℓ` dominating parent. -/
theorem dominates2D_succ_iff_exists_dominates2D [Finite S] {h : S → ℕ} {ℓ : ℕ} {y z : S × S} :
    dominates2D h (ℓ + 1) y z ↔
      ∃ x ∈ skipOrthogonalLayer h ℓ, dominates2D h (ℓ + 1) y x ∧ dominates2D h ℓ x z := by
  refine ⟨fun hyz ↦ ?_, fun ⟨x, _, hyx, hxz⟩ ↦ dominates2D_trans_succ hyx hxz⟩
  have hy_succ : y ∈ skipOrthogonalLayer h (ℓ + 1) := mem_skipOrthogonalLayer_of_dominates2D hyz
  have hy_cur : y ∈ skipOrthogonalLayer h ℓ := by
    rw [mem_skipOrthogonalLayer_iff] at hy_succ ⊢
    exact ⟨Nat.le_of_succ_le hy_succ.1, Nat.le_of_succ_le hy_succ.2⟩
  obtain ⟨x, hxz, _⟩ := existsUnique_dominates2D ⟨y, hy_cur⟩ z
  have hx_cur : x ∈ skipOrthogonalLayer h ℓ := mem_skipOrthogonalLayer_of_dominates2D hxz
  obtain ⟨y', hy'x, _⟩ := existsUnique_dominates2D ⟨y, hy_succ⟩ x
  have hy'z : dominates2D h (ℓ + 1) y' z := dominates2D_trans_succ hy'x hxz
  have hy_eq : y' = y := (existsUnique_dominates2D ⟨y, hy_succ⟩ z).unique hy'z hyz
  exact ⟨x, hx_cur, hy_eq ▸ hy'x, hxz⟩

/-- Distinct keys in `skipOrthogonalLayer h ℓ` have disjoint 2D domination cones at level `ℓ`. -/
theorem dominates2D_disjoint [Finite S] {h : S → ℕ} {ℓ : ℕ} {y₁ y₂ : S × S} (hne : y₁ ≠ y₂) :
    Disjoint {z : S × S | dominates2D h ℓ y₁ z} {z : S × S | dominates2D h ℓ y₂ z} := by
  refine Set.disjoint_left.mpr fun z h₁ h₂ ↦ hne ?_
  have hy₁ : y₁ ∈ skipOrthogonalLayer h ℓ := mem_skipOrthogonalLayer_of_dominates2D h₁
  exact (existsUnique_dominates2D ⟨y₁, hy₁⟩ z).unique h₁ h₂

/-- When `skipOrthogonalLayer h ℓ` is non-empty, the level-`ℓ` domination cones cover `S × S`. -/
theorem iUnion_dominates2D_eq_univ [Finite S] {h : S → ℕ} {ℓ : ℕ}
    (hne : (skipOrthogonalLayer h ℓ).Nonempty) :
    (⋃ y ∈ skipOrthogonalLayer h ℓ, {z : S × S | dominates2D h ℓ y z}) = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨y, hy, _⟩ := existsUnique_dominates2D hne z
  exact Set.mem_iUnion₂.mpr ⟨y, mem_skipOrthogonalLayer_of_dominates2D hy, hy⟩

/-- Higher-level domination is invariant along lower-level domination: if `x` dominates `z` at
level `ℓ`, then `x` and `z` have identical dominating ancestors at every level `ℓ' ≥ ℓ`. -/
theorem dominates2D_iff_of_dominates2D_of_le [Finite S] {h : S → ℕ} {ℓ ℓ' : ℕ} {x z : S × S}
    (hxz : dominates2D h ℓ x z) (hle : ℓ ≤ ℓ') (y : S × S) :
    dominates2D h ℓ' y x ↔ dominates2D h ℓ' y z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k generalizing y with
  | zero =>
    rw [Nat.add_zero]
    have hx_mem : x ∈ skipOrthogonalLayer h ℓ := mem_skipOrthogonalLayer_of_dominates2D hxz
    refine ⟨fun hyx ↦ ?_, fun hyz ↦ ?_⟩
    · have hy_eq : y = x :=
        (existsUnique_dominates2D ⟨x, hx_mem⟩ x).unique hyx (dominates2D_self hx_mem)
      exact hy_eq ▸ hxz
    · have hy_eq : y = x :=
        (existsUnique_dominates2D ⟨x, hx_mem⟩ z).unique hyz hxz
      rw [hy_eq]
      exact dominates2D_self hx_mem
  | succ k ih =>
    rw [← Nat.add_assoc, dominates2D_succ_iff_exists_dominates2D,
      dominates2D_succ_iff_exists_dominates2D]
    exact exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih w

/-- Two nodes in a parent-child domination relation at level `ℓ` share the exact same
`ancestorTagSum` at level `ℓ`. -/
theorem ancestorTagSum_eq_of_dominates2D [Fintype S] [Nonempty S] (L : AugmentedSkipList S)
    {ℓ : ℕ} {x z : S × S} (hxz : dominates2D L.height ℓ x z) :
    ancestorTagSum L ℓ x = ancestorTagSum L ℓ z := by
  classical
  rw [ancestorTagSum_def, ancestorTagSum_def]
  refine Finset.sum_congr rfl fun ℓ' hℓ' ↦ ?_
  have hle : ℓ ≤ ℓ' := le_of_lt (Finset.mem_Ioc.mp hℓ').1
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact dominates2D_iff_of_dominates2D_of_le hxz hle y

end FiniteDominationPartition

/-! ### 2. Lazy Propagation Operations and Invariant Preservation -/

section LazyPropagation

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Top-layer range addition (`\label{eqn:rangeadd}`, `appendix.tex:391`): adds `val` to both
`L.tag` and `L.minValue` at every top-layer node `(skipTopLevel L.height, y)` with
`y ∈ skipOrthogonalLayer L.height (skipTopLevel L.height)`, leaving other fields unchanged. -/
def applyTopLayerRangeAdd (L : AugmentedSkipList S) (val : ℝ) : AugmentedSkipList S where
  height := L.height
  tag ℓ y := if ℓ = skipTopLevel L.height ∧ ℓ ≤ L.height y.1 ∧ ℓ ≤ L.height y.2 then
    L.tag ℓ y + val else L.tag ℓ y
  minValue ℓ y := if ℓ = skipTopLevel L.height ∧ ℓ ≤ L.height y.1 ∧ ℓ ≤ L.height y.2 then
    L.minValue ℓ y + val else L.minValue ℓ y
  minIndex := L.minIndex
  child := L.child
  parent := L.parent

/-- Definitional equation for `applyTopLayerRangeAdd`. -/
lemma applyTopLayerRangeAdd_def (L : AugmentedSkipList S) (val : ℝ) :
    applyTopLayerRangeAdd L val =
      { height := L.height
        tag := fun ℓ y ↦
          if ℓ = skipTopLevel L.height ∧ ℓ ≤ L.height y.1 ∧ ℓ ≤ L.height y.2 then
            L.tag ℓ y + val else L.tag ℓ y
        minValue := fun ℓ y ↦
          if ℓ = skipTopLevel L.height ∧ ℓ ≤ L.height y.1 ∧ ℓ ≤ L.height y.2 then
            L.minValue ℓ y + val else L.minValue ℓ y
        minIndex := L.minIndex
        child := L.child
        parent := L.parent } := by rfl

@[simp]
theorem applyTopLayerRangeAdd_height (L : AugmentedSkipList S) (val : ℝ) :
    (applyTopLayerRangeAdd L val).height = L.height := by
  rw [applyTopLayerRangeAdd_def]

@[simp]
theorem applyTopLayerRangeAdd_minIndex (L : AugmentedSkipList S) (val : ℝ) :
    (applyTopLayerRangeAdd L val).minIndex = L.minIndex := by
  rw [applyTopLayerRangeAdd_def]

@[simp]
theorem applyTopLayerRangeAdd_child (L : AugmentedSkipList S) (val : ℝ) :
    (applyTopLayerRangeAdd L val).child = L.child := by
  rw [applyTopLayerRangeAdd_def]

@[simp]
theorem applyTopLayerRangeAdd_parent (L : AugmentedSkipList S) (val : ℝ) :
    (applyTopLayerRangeAdd L val).parent = L.parent := by
  rw [applyTopLayerRangeAdd_def]

/-- Evaluation of `(applyTopLayerRangeAdd L val).tag` at a top-layer node. -/
@[simp]
theorem applyTopLayerRangeAdd_tag_top (L : AugmentedSkipList S) (val : ℝ) {y : S × S}
    (hy : y ∈ skipOrthogonalLayer L.height (skipTopLevel L.height)) :
    (applyTopLayerRangeAdd L val).tag (skipTopLevel L.height) y =
      L.tag (skipTopLevel L.height) y + val := by
  rw [applyTopLayerRangeAdd_def]
  obtain ⟨h1, h2⟩ := mem_skipOrthogonalLayer_iff.mp hy
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨rfl, h1, h2⟩ hnot

/-- Evaluation of `(applyTopLayerRangeAdd L val).tag` away from the top layer. -/
@[simp]
theorem applyTopLayerRangeAdd_tag_of_ne (L : AugmentedSkipList S) (val : ℝ) {ℓ : ℕ}
    (hℓ : ℓ ≠ skipTopLevel L.height) (y : S × S) :
    (applyTopLayerRangeAdd L val).tag ℓ y = L.tag ℓ y := by
  rw [applyTopLayerRangeAdd_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hℓ

/-- Evaluation of `(applyTopLayerRangeAdd L val).minValue` at a top-layer node. -/
@[simp]
theorem applyTopLayerRangeAdd_minValue_top (L : AugmentedSkipList S) (val : ℝ) {y : S × S}
    (hy : y ∈ skipOrthogonalLayer L.height (skipTopLevel L.height)) :
    (applyTopLayerRangeAdd L val).minValue (skipTopLevel L.height) y =
      L.minValue (skipTopLevel L.height) y + val := by
  rw [applyTopLayerRangeAdd_def]
  obtain ⟨h1, h2⟩ := mem_skipOrthogonalLayer_iff.mp hy
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨rfl, h1, h2⟩ hnot

/-- Evaluation of `(applyTopLayerRangeAdd L val).minValue` away from the top layer. -/
@[simp]
theorem applyTopLayerRangeAdd_minValue_of_ne (L : AugmentedSkipList S) (val : ℝ) {ℓ : ℕ}
    (hℓ : ℓ ≠ skipTopLevel L.height) (y : S × S) :
    (applyTopLayerRangeAdd L val).minValue ℓ y = L.minValue ℓ y := by
  rw [applyTopLayerRangeAdd_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hℓ

/-- Non-emptiness of `skipOrthogonalLayer h (skipTopLevel h)` on a finite non-empty key set. -/
theorem skipOrthogonalLayer_top_nonempty (h : S → ℕ) :
    (skipOrthogonalLayer h (skipTopLevel h)).Nonempty := by
  obtain ⟨s₀, hs₀⟩ := exists_eq_skipTopLevel h
  exact ⟨(s₀, s₀), mem_skipOrthogonalLayer_iff.mpr ⟨hs₀.ge, hs₀.ge⟩⟩

/-- Finite set of top-layer nodes `L_{skipTopLevel h}` for global minimum queries. -/
def skipTopLayerFinset (h : S → ℕ) : Finset (S × S) :=
  Finset.univ.filter fun y : S × S ↦ skipTopLevel h ≤ h y.1 ∧ skipTopLevel h ≤ h y.2

/-- Definitional equation for `skipTopLayerFinset`. -/
lemma skipTopLayerFinset_def (h : S → ℕ) :
    skipTopLayerFinset h =
      Finset.univ.filter fun y : S × S ↦ skipTopLevel h ≤ h y.1 ∧ skipTopLevel h ≤ h y.2 := by
  rfl

@[simp, grind =]
theorem mem_skipTopLayerFinset_iff {h : S → ℕ} {y : S × S} :
    y ∈ skipTopLayerFinset h ↔ y ∈ skipOrthogonalLayer h (skipTopLevel h) := by
  rw [skipTopLayerFinset_def, Finset.mem_filter, mem_skipOrthogonalLayer_iff]
  simp

/-- `skipTopLayerFinset h` is always non-empty. -/
theorem skipTopLayerFinset_nonempty (h : S → ℕ) : (skipTopLayerFinset h).Nonempty := by
  obtain ⟨y, hy⟩ := skipOrthogonalLayer_top_nonempty h
  exact ⟨y, mem_skipTopLayerFinset_iff.mpr hy⟩

/-- Global minimum query over all top-layer nodes in
`skipOrthogonalLayer L.height (skipTopLevel L.height)`. -/
def globalMinQuery (L : AugmentedSkipList S) : ℝ :=
  (skipTopLayerFinset L.height).inf' (skipTopLayerFinset_nonempty L.height)
    (L.minValue (skipTopLevel L.height))

/-- Definitional equation for `globalMinQuery`. -/
lemma globalMinQuery_def (L : AugmentedSkipList S) :
    globalMinQuery L =
      (skipTopLayerFinset L.height).inf' (skipTopLayerFinset_nonempty L.height)
        (L.minValue (skipTopLevel L.height)) := by rfl

section CircularLazyPropagation

variable [CircularOrder S]

private lemma ancestorTagSum_applyTopLayerRangeAdd_of_lt (L : AugmentedSkipList S) (val : ℝ)
    {ℓ : ℕ} (hlt : ℓ < skipTopLevel L.height) (x : S × S) :
    ancestorTagSum (applyTopLayerRangeAdd L val) ℓ x = ancestorTagSum L ℓ x + val := by
  classical
  set T := skipTopLevel L.height
  rw [ancestorTagSum_def, ancestorTagSum_def]
  simp only [applyTopLayerRangeAdd_height]
  have hT_mem : T ∈ Finset.Ioc ℓ T := Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩
  rw [← Finset.add_sum_erase _ _ hT_mem, ← Finset.add_sum_erase _ _ hT_mem]
  have herase :
      (∑ ℓ' ∈ (Finset.Ioc ℓ T).erase T,
        ∑ y ∈ Finset.univ.filter (fun y : S × S ↦ dominates2D L.height ℓ' y x),
          (applyTopLayerRangeAdd L val).tag ℓ' y) =
      ∑ ℓ' ∈ (Finset.Ioc ℓ T).erase T,
        ∑ y ∈ Finset.univ.filter (fun y : S × S ↦ dominates2D L.height ℓ' y x),
          L.tag ℓ' y := by
    refine Finset.sum_congr rfl fun ℓ' hℓ' ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    exact applyTopLayerRangeAdd_tag_of_ne L val (Finset.ne_of_mem_erase hℓ') y
  obtain ⟨y₀, hy₀, hy₀_uniq⟩ :=
    existsUnique_dominates2D (skipOrthogonalLayer_top_nonempty L.height) x
  have hfilter :
      (Finset.univ.filter fun y : S × S ↦ dominates2D L.height T y x) = {y₀} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy ↦ hy₀_uniq y hy, fun heq ↦ heq ▸ hy₀⟩
  rw [herase, hfilter, Finset.sum_singleton, Finset.sum_singleton,
    applyTopLayerRangeAdd_tag_top L val (mem_skipOrthogonalLayer_of_dominates2D hy₀)]
  ring

/-- Top-layer range addition `applyTopLayerRangeAdd L val` preserves `IsLazyConsistent` under
the uniform cost shift `fun p ↦ C p + val`. -/
theorem IsLazyConsistent.applyTopLayerRangeAdd {L : AugmentedSkipList S} {C : S × S → ℝ}
    (hL : IsLazyConsistent L C) (val : ℝ) :
    IsLazyConsistent (Papers.arxiv_2310_18446.applyTopLayerRangeAdd L val)
      (fun p ↦ C p + val) := by
  rw [isLazyConsistent_def] at hL ⊢
  obtain ⟨hchild, hparent, hmin⟩ := hL
  refine ⟨hchild, hparent, fun ℓ x hx ↦ ?_⟩
  obtain ⟨hdom, hval, hle⟩ := hmin ℓ x hx
  simp only [applyTopLayerRangeAdd_minIndex]
  refine ⟨hdom, ?_, fun z hz ↦ add_le_add_left (hle z hz) val⟩
  have hℓ_le : ℓ ≤ skipTopLevel L.height :=
    (mem_skipOrthogonalLayer_iff.mp hx).1.trans (le_skipTopLevel L.height x.1)
  rcases Nat.eq_or_lt_of_le hℓ_le with heq | hlt
  · subst heq
    rw [applyTopLayerRangeAdd_minValue_top L val hx, ancestorTagSum_def]
    rw [ancestorTagSum_def] at hval
    simp only [applyTopLayerRangeAdd_height, Finset.Ioc_self, Finset.sum_empty] at hval ⊢
    linarith
  · rw [applyTopLayerRangeAdd_minValue_of_ne L val (Nat.ne_of_lt hlt) x,
      ancestorTagSum_applyTopLayerRangeAdd_of_lt L val hlt x]
    linarith

/-- Under `IsLazyConsistent L C`, `globalMinQuery L` equals the exact global minimum of `C`
over `S × S`. -/
theorem globalMinQuery_eq_inf {L : AugmentedSkipList S} {C : S × S → ℝ}
    (hL : IsLazyConsistent L C) :
    globalMinQuery L = Finset.univ.inf' Finset.univ_nonempty C := by
  rw [isLazyConsistent_def] at hL
  obtain ⟨_, _, hmin⟩ := hL
  set T := skipTopLevel L.height
  have htop_eq : ∀ y ∈ skipTopLayerFinset L.height, L.minValue T y = C (L.minIndex T y) := by
    intro y hy
    obtain ⟨_, hval, _⟩ := hmin T y (mem_skipTopLayerFinset_iff.mp hy)
    rw [ancestorTagSum_def, Finset.Ioc_self, Finset.sum_empty, add_zero] at hval
    exact hval
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty C fun z _ ↦ ?_
    obtain ⟨y, hyz, _⟩ := existsUnique_dominates2D (skipOrthogonalLayer_top_nonempty L.height) z
    have hy_mem : y ∈ skipTopLayerFinset L.height :=
      mem_skipTopLayerFinset_iff.mpr (mem_skipOrthogonalLayer_of_dominates2D hyz)
    obtain ⟨_, _, hle⟩ := hmin T y (mem_skipTopLayerFinset_iff.mp hy_mem)
    calc
      globalMinQuery L ≤ L.minValue T y := Finset.inf'_le _ hy_mem
      _ = C (L.minIndex T y) := htop_eq y hy_mem
      _ ≤ C z := hle z hyz
  · refine Finset.le_inf' (skipTopLayerFinset_nonempty L.height) _ fun y hy ↦ ?_
    rw [htop_eq y hy]
    exact Finset.inf'_le C (Finset.mem_univ _)

end CircularLazyPropagation

end LazyPropagation

section PushDown

variable {S : Type*} [CircularOrder S]

/-- Single-node downward lazy propagation: pushes the unpropagated tag `L.tag ℓ y` at node `(ℓ, y)`
(`ℓ > 0`) down to all dominated children `(ℓ - 1, x)` at level `ℓ - 1`, adding `L.tag ℓ y` to
their `tag` and `minValue` attributes and resetting `tag ℓ y` to `0`. -/
def pushDownLayer (L : AugmentedSkipList S) (ℓ : ℕ) (y : S × S) : AugmentedSkipList S := by
  classical
  exact
    { height := L.height
      tag := fun ℓ' w ↦
        if ℓ' = ℓ ∧ w = y then 0
        else if ℓ' = ℓ - 1 ∧ dominates2D L.height ℓ y w then L.tag (ℓ - 1) w + L.tag ℓ y
        else L.tag ℓ' w
      minValue := fun ℓ' w ↦
        if ℓ' = ℓ - 1 ∧ dominates2D L.height ℓ y w then L.minValue (ℓ - 1) w + L.tag ℓ y
        else L.minValue ℓ' w
      minIndex := L.minIndex
      child := L.child
      parent := L.parent }

/-- Definitional equation for `pushDownLayer`. -/
lemma pushDownLayer_def (L : AugmentedSkipList S) (ℓ : ℕ) (y : S × S) :
    pushDownLayer L ℓ y = by
      classical
      exact
        { height := L.height
          tag := fun ℓ' w ↦
            if ℓ' = ℓ ∧ w = y then 0
            else if ℓ' = ℓ - 1 ∧ dominates2D L.height ℓ y w then L.tag (ℓ - 1) w + L.tag ℓ y
            else L.tag ℓ' w
          minValue := fun ℓ' w ↦
            if ℓ' = ℓ - 1 ∧ dominates2D L.height ℓ y w then L.minValue (ℓ - 1) w + L.tag ℓ y
            else L.minValue ℓ' w
          minIndex := L.minIndex
          child := L.child
          parent := L.parent } := by rfl

@[simp]
theorem pushDownLayer_height (L : AugmentedSkipList S) (ℓ : ℕ) (y : S × S) :
    (pushDownLayer L ℓ y).height = L.height := by
  rw [pushDownLayer_def]

@[simp]
theorem pushDownLayer_minIndex (L : AugmentedSkipList S) (ℓ : ℕ) (y : S × S) :
    (pushDownLayer L ℓ y).minIndex = L.minIndex := by
  rw [pushDownLayer_def]

@[simp]
theorem pushDownLayer_child (L : AugmentedSkipList S) (ℓ : ℕ) (y : S × S) :
    (pushDownLayer L ℓ y).child = L.child := by
  rw [pushDownLayer_def]

@[simp]
theorem pushDownLayer_parent (L : AugmentedSkipList S) (ℓ : ℕ) (y : S × S) :
    (pushDownLayer L ℓ y).parent = L.parent := by
  rw [pushDownLayer_def]

private lemma pushDownLayer_tag_self (L : AugmentedSkipList S) (ℓ : ℕ) (y : S × S) :
    (pushDownLayer L ℓ y).tag ℓ y = 0 := by
  rw [pushDownLayer_def]
  simp

private lemma pushDownLayer_tag_pred_of_dom (L : AugmentedSkipList S) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {y w : S × S} (hdom : dominates2D L.height ℓ y w) :
    (pushDownLayer L ℓ y).tag (ℓ - 1) w = L.tag (ℓ - 1) w + L.tag ℓ y := by
  rw [pushDownLayer_def]
  dsimp only
  split_ifs with h1 h2
  · omega
  · rfl
  · exact absurd ⟨rfl, hdom⟩ h2

private lemma pushDownLayer_tag_of_ne (L : AugmentedSkipList S) {ℓ ℓ' : ℕ} (h1 : ℓ' ≠ ℓ)
    (h2 : ℓ' ≠ ℓ - 1) (y w : S × S) :
    (pushDownLayer L ℓ y).tag ℓ' w = L.tag ℓ' w := by
  rw [pushDownLayer_def]
  dsimp only
  split_ifs with ha hb
  · exact absurd ha.1 h1
  · exact absurd hb.1 h2
  · rfl

private lemma pushDownLayer_tag_pred_of_not_dom (L : AugmentedSkipList S) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {y w : S × S} (hnot : ¬ dominates2D L.height ℓ y w) :
    (pushDownLayer L ℓ y).tag (ℓ - 1) w = L.tag (ℓ - 1) w := by
  rw [pushDownLayer_def]
  dsimp only
  split_ifs with ha hb
  · omega
  · exact absurd hb.2 hnot
  · rfl

private lemma pushDownLayer_tag_top_of_ne (L : AugmentedSkipList S) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {y w : S × S} (hw : w ≠ y) :
    (pushDownLayer L ℓ y).tag ℓ w = L.tag ℓ w := by
  rw [pushDownLayer_def]
  dsimp only
  split_ifs with ha hb
  · exact absurd ha.2 hw
  · omega
  · rfl

private lemma pushDownLayer_minValue_pred_of_dom (L : AugmentedSkipList S) (ℓ : ℕ)
    {y w : S × S} (hdom : dominates2D L.height ℓ y w) :
    (pushDownLayer L ℓ y).minValue (ℓ - 1) w = L.minValue (ℓ - 1) w + L.tag ℓ y := by
  rw [pushDownLayer_def]
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, hdom⟩ h

private lemma pushDownLayer_minValue_of_not (L : AugmentedSkipList S) {ℓ ℓ' : ℕ} {y w : S × S}
    (hnot : ¬ (ℓ' = ℓ - 1 ∧ dominates2D L.height ℓ y w)) :
    (pushDownLayer L ℓ y).minValue ℓ' w = L.minValue ℓ' w := by
  classical
  rw [pushDownLayer_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

/-- Single-node downward lazy propagation `pushDownLayer L ℓ y` (`0 < ℓ`,
`y ∈ skipOrthogonalLayer L.height ℓ`) preserves `IsLazyConsistent L C`. -/
theorem IsLazyConsistent.pushDownLayer [Fintype S] [Nonempty S] {L : AugmentedSkipList S}
    {C : S × S → ℝ} (hL : IsLazyConsistent L C) {ℓ : ℕ} (hℓ : 0 < ℓ) {y : S × S}
    (hy : y ∈ skipOrthogonalLayer L.height ℓ) :
    IsLazyConsistent (Papers.arxiv_2310_18446.pushDownLayer L ℓ y) C := by
  classical
  rw [isLazyConsistent_def] at hL ⊢
  obtain ⟨hchild, hparent, hmin⟩ := hL
  set T := skipTopLevel L.height
  have hℓ_le_T : ℓ ≤ T := (mem_skipOrthogonalLayer_iff.mp hy).1.trans (le_skipTopLevel L.height y.1)
  have hpred_lt : ℓ - 1 < ℓ := Nat.sub_lt hℓ Nat.zero_lt_one
  refine ⟨hchild, hparent, fun ℓ₀ z hz ↦ ?_⟩
  obtain ⟨hdom, hval, hle⟩ := hmin ℓ₀ z hz
  simp only [pushDownLayer_minIndex]
  refine ⟨hdom, ?_, hle⟩
  rcases le_or_gt ℓ ℓ₀ with hge | hlt
  · have hmin_eq : (Papers.arxiv_2310_18446.pushDownLayer L ℓ y).minValue ℓ₀ z =
        L.minValue ℓ₀ z :=
      pushDownLayer_minValue_of_not L fun h ↦ by have := h.1; omega
    have hsum_eq : ancestorTagSum (Papers.arxiv_2310_18446.pushDownLayer L ℓ y) ℓ₀ z =
        ancestorTagSum L ℓ₀ z := by
      simp only [ancestorTagSum_def, pushDownLayer_height]
      refine Finset.sum_congr rfl fun ℓ' hℓ' ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      have hℓ'_gt : ℓ < ℓ' := lt_of_le_of_lt hge (Finset.mem_Ioc.mp hℓ').1
      exact pushDownLayer_tag_of_ne L (Nat.ne_of_gt hℓ'_gt) (by omega) y w
    rw [hmin_eq, hsum_eq, hval]
  · have hle_pred : ℓ₀ ≤ ℓ - 1 := Nat.le_sub_one_of_lt hlt
    have hℓ_mem : ℓ ∈ Finset.Ioc ℓ₀ T := Finset.mem_Ioc.mpr ⟨hlt, hℓ_le_T⟩
    obtain ⟨w₀, hw₀, hw₀_uniq⟩ := existsUnique_dominates2D ⟨y, hy⟩ z
    have hfilter_ℓ :
        (Finset.univ.filter fun w : S × S ↦ dominates2D L.height ℓ w z) = {w₀} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hw ↦ hw₀_uniq w hw, fun heq ↦ heq ▸ hw₀⟩
    rcases Nat.eq_or_lt_of_le hle_pred with rfl | hlt_pred
    · have herase :
          (∑ ℓ' ∈ (Finset.Ioc (ℓ - 1) T).erase ℓ,
            ∑ w ∈ Finset.univ.filter (fun w : S × S ↦ dominates2D L.height ℓ' w z),
              (Papers.arxiv_2310_18446.pushDownLayer L ℓ y).tag ℓ' w) =
          ∑ ℓ' ∈ (Finset.Ioc (ℓ - 1) T).erase ℓ,
            ∑ w ∈ Finset.univ.filter (fun w : S × S ↦ dominates2D L.height ℓ' w z),
              L.tag ℓ' w := by
        refine Finset.sum_congr rfl fun ℓ' hℓ' ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        have hℓ'_gt : ℓ - 1 < ℓ' := (Finset.mem_Ioc.mp (Finset.mem_of_mem_erase hℓ')).1
        exact pushDownLayer_tag_of_ne L (Finset.ne_of_mem_erase hℓ') (Nat.ne_of_gt hℓ'_gt) y w
      have hval' :
          L.minValue (ℓ - 1) z +
            (L.tag ℓ w₀ +
              ∑ ℓ' ∈ (Finset.Ioc (ℓ - 1) T).erase ℓ,
                ∑ w ∈ Finset.univ.filter (fun w : S × S ↦ dominates2D L.height ℓ' w z),
                  L.tag ℓ' w) = C (L.minIndex (ℓ - 1) z) := by
        rw [ancestorTagSum_def] at hval
        change L.minValue (ℓ - 1) z +
          ∑ ℓ' ∈ Finset.Ioc (ℓ - 1) T,
            ∑ w ∈ Finset.univ.filter (fun w : S × S ↦ dominates2D L.height ℓ' w z),
              L.tag ℓ' w = C (L.minIndex (ℓ - 1) z) at hval
        rw [← Finset.add_sum_erase _ _ hℓ_mem, hfilter_ℓ, Finset.sum_singleton] at hval
        exact hval
      by_cases hyz : dominates2D L.height ℓ y z
      · have hw₀_eq : w₀ = y := (hw₀_uniq y hyz).symm
        rw [pushDownLayer_minValue_pred_of_dom L ℓ hyz]
        simp only [ancestorTagSum_def, pushDownLayer_height]
        rw [← Finset.add_sum_erase _ _ hℓ_mem, hfilter_ℓ, Finset.sum_singleton, hw₀_eq,
          pushDownLayer_tag_self, herase]
        rw [hw₀_eq] at hval'
        linarith
      · have hw₀_ne : w₀ ≠ y := fun heq ↦ hyz (heq ▸ hw₀)
        rw [pushDownLayer_minValue_of_not L fun h ↦ hyz h.2]
        simp only [ancestorTagSum_def, pushDownLayer_height]
        rw [← Finset.add_sum_erase _ _ hℓ_mem, hfilter_ℓ, Finset.sum_singleton,
          pushDownLayer_tag_top_of_ne L hℓ hw₀_ne, herase]
        exact hval'
    · have hpred_mem : ℓ - 1 ∈ Finset.Ioc ℓ₀ T :=
        Finset.mem_Ioc.mpr ⟨hlt_pred, le_trans (Nat.sub_le ℓ 1) hℓ_le_T⟩
      have hℓ_mem_erase : ℓ ∈ (Finset.Ioc ℓ₀ T).erase (ℓ - 1) :=
        Finset.mem_erase.mpr ⟨Nat.ne_of_gt hpred_lt, hℓ_mem⟩
      have hy_pred : y ∈ skipOrthogonalLayer L.height (ℓ - 1) := by
        rw [mem_skipOrthogonalLayer_iff] at hy ⊢
        exact ⟨le_trans (Nat.sub_le ℓ 1) hy.1, le_trans (Nat.sub_le ℓ 1) hy.2⟩
      obtain ⟨x₀, hx₀, hx₀_uniq⟩ := existsUnique_dominates2D ⟨y, hy_pred⟩ z
      have hfilter_pred :
          (Finset.univ.filter fun w : S × S ↦ dominates2D L.height (ℓ - 1) w z) = {x₀} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hw ↦ hx₀_uniq w hw, fun heq ↦ heq ▸ hx₀⟩
      have hequiv : dominates2D L.height ℓ y x₀ ↔ w₀ = y := by
        refine ⟨fun hyx₀ ↦ (hw₀_uniq y ?_).symm, fun heq ↦ ?_⟩
        · have hyx₀' : dominates2D L.height ((ℓ - 1) + 1) y x₀ := by rwa [Nat.sub_add_cancel hℓ]
          have hsucc := dominates2D_trans_succ hyx₀' hx₀
          rwa [Nat.sub_add_cancel hℓ] at hsucc
        · have hyz : dominates2D L.height ((ℓ - 1) + 1) y z := by
            rw [Nat.sub_add_cancel hℓ]
            exact heq ▸ hw₀
          obtain ⟨x', _, hyx', hx'z⟩ := dominates2D_succ_iff_exists_dominates2D.mp hyz
          have hx'_eq : x' = x₀ := (existsUnique_dominates2D ⟨y, hy_pred⟩ z).unique hx'z hx₀
          rw [Nat.sub_add_cancel hℓ] at hyx'
          exact hx'_eq ▸ hyx'
      have herase :
          (∑ ℓ' ∈ ((Finset.Ioc ℓ₀ T).erase (ℓ - 1)).erase ℓ,
            ∑ w ∈ Finset.univ.filter (fun w : S × S ↦ dominates2D L.height ℓ' w z),
              (Papers.arxiv_2310_18446.pushDownLayer L ℓ y).tag ℓ' w) =
          ∑ ℓ' ∈ ((Finset.Ioc ℓ₀ T).erase (ℓ - 1)).erase ℓ,
            ∑ w ∈ Finset.univ.filter (fun w : S × S ↦ dominates2D L.height ℓ' w z),
              L.tag ℓ' w := by
        refine Finset.sum_congr rfl fun ℓ' hℓ' ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        exact pushDownLayer_tag_of_ne L (Finset.ne_of_mem_erase hℓ')
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hℓ')) y w
      have hval' :
          L.minValue ℓ₀ z +
            (L.tag (ℓ - 1) x₀ +
              (L.tag ℓ w₀ +
                ∑ ℓ' ∈ ((Finset.Ioc ℓ₀ T).erase (ℓ - 1)).erase ℓ,
                  ∑ w ∈ Finset.univ.filter (fun w : S × S ↦ dominates2D L.height ℓ' w z),
                    L.tag ℓ' w)) = C (L.minIndex ℓ₀ z) := by
        rw [ancestorTagSum_def] at hval
        change L.minValue ℓ₀ z +
          ∑ ℓ' ∈ Finset.Ioc ℓ₀ T,
            ∑ w ∈ Finset.univ.filter (fun w : S × S ↦ dominates2D L.height ℓ' w z),
              L.tag ℓ' w = C (L.minIndex ℓ₀ z) at hval
        rw [← Finset.add_sum_erase _ _ hpred_mem, ← Finset.add_sum_erase _ _ hℓ_mem_erase,
          hfilter_pred, hfilter_ℓ, Finset.sum_singleton, Finset.sum_singleton] at hval
        exact hval
      rw [pushDownLayer_minValue_of_not L fun h ↦ Nat.ne_of_lt hlt_pred h.1]
      simp only [ancestorTagSum_def, pushDownLayer_height]
      rw [← Finset.add_sum_erase _ _ hpred_mem, ← Finset.add_sum_erase _ _ hℓ_mem_erase,
        hfilter_pred, hfilter_ℓ, Finset.sum_singleton, Finset.sum_singleton, herase]
      by_cases hyx₀ : dominates2D L.height ℓ y x₀
      · have hw₀_eq : w₀ = y := hequiv.mp hyx₀
        rw [pushDownLayer_tag_pred_of_dom L hℓ hyx₀, hw₀_eq, pushDownLayer_tag_self]
        rw [hw₀_eq] at hval'
        linarith
      · have hw₀_ne : w₀ ≠ y := fun heq ↦ hyx₀ (hequiv.mpr heq)
        rw [pushDownLayer_tag_pred_of_not_dom L hℓ hyx₀,
          pushDownLayer_tag_top_of_ne L hℓ hw₀_ne]
        exact hval'

end PushDown

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witness (`ZMod 4`) -/

section ZModFourWitness

/-- Non-constant 3-level height profile `![0, 1, 2, 1]` on `ZMod 4`. -/
def witnessHeight : ZMod 4 → ℕ := ![0, 1, 2, 1]

/-- Non-constant cost matrix `(u, v) ↦ u.val + 2 * v.val` on `ZMod 4 × ZMod 4`. -/
def witnessCost (x : ZMod 4 × ZMod 4) : ℝ :=
  (x.1.val : ℝ) + 2 * (x.2.val : ℝ)

private def witnessParent1D (u : ZMod 4) : ZMod 4 :=
  if u = 0 then 3 else u

private def witnessMinCoord1D (u : ZMod 4) : ZMod 4 :=
  if u = 3 then 0 else u

/-- Concrete augmented 2D Skip Orthogonal List on `ZMod 4` with 3 distinct levels `0, 1, 2`,
non-constant cost matrix `witnessCost`, and non-zero lazy tags at levels `1` and `2`. -/
def witnessSkipList : AugmentedSkipList (ZMod 4) where
  height := witnessHeight
  tag ℓ y :=
    if ℓ = 2 ∧ y = (2, 2) then 1
    else if ℓ = 1 ∧ y = (3, 3) then 2
    else 0
  minValue ℓ x :=
    if ℓ = 2 then 0
    else if ℓ = 1 then witnessCost (witnessMinCoord1D x.1, witnessMinCoord1D x.2) - 1
    else witnessCost x -
      (1 + if witnessParent1D x.1 = 3 ∧ witnessParent1D x.2 = 3 then 2 else 0)
  minIndex ℓ x :=
    if ℓ = 2 then (0, 0)
    else if ℓ = 1 then (witnessMinCoord1D x.1, witnessMinCoord1D x.2)
    else x
  child ℓ x := if ℓ = 0 then none else some (ℓ - 1, x)
  parent ℓ x :=
    if ℓ = 0 then some (witnessParent1D x.1, witnessParent1D x.2)
    else if ℓ = 1 then some (2, 2)
    else none

private lemma zmod4_btw_iff (a b c : ZMod 4) :
    btw a b c ↔
      a.val ≤ b.val ∧ b.val ≤ c.val ∨
      b.val ≤ c.val ∧ c.val ≤ a.val ∨
      c.val ≤ a.val ∧ a.val ≤ b.val :=
  Iff.rfl

private lemma witnessHeight_top : skipTopLevel witnessHeight = 2 := by
  rw [skipTopLevel_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun u _ ↦ ?_
    fin_cases u <;> decide
  · exact Finset.le_sup' witnessHeight (Finset.mem_univ (2 : ZMod 4))

private lemma witness_dominates1D_two (u : ZMod 4) :
    dominates1D witnessHeight 2 2 u := by
  rw [dominates1D_iff]
  simp only [mem_circularArcAfter_iff, zmod4_btw_iff]
  revert u
  decide

private lemma witness_dominates2D_two (x : ZMod 4 × ZMod 4) :
    dominates2D witnessHeight 2 (2, 2) x :=
  dominates2D_iff_dominates1D.mpr ⟨witness_dominates1D_two x.1, witness_dominates1D_two x.2⟩

private lemma witness_dominates1D_one_iff (u₁ u₂ : ZMod 4) :
    dominates1D witnessHeight 1 u₁ u₂ ↔ u₁ = witnessParent1D u₂ := by
  rw [dominates1D_iff]
  simp only [mem_circularArcAfter_iff, zmod4_btw_iff]
  revert u₁ u₂
  decide

private lemma witness_dominates2D_one_iff (y x : ZMod 4 × ZMod 4) :
    dominates2D witnessHeight 1 y x ↔ y = (witnessParent1D x.1, witnessParent1D x.2) := by
  rw [dominates2D_iff_dominates1D, witness_dominates1D_one_iff, witness_dominates1D_one_iff,
    Prod.ext_iff]

private lemma witness_ancestorTagSum (ℓ : ℕ) (x : ZMod 4 × ZMod 4) :
    ancestorTagSum witnessSkipList ℓ x =
      if 2 ≤ ℓ then 0
      else if ℓ = 1 then 1
      else 1 + if witnessParent1D x.1 = 3 ∧ witnessParent1D x.2 = 3 then 2 else 0 := by
  classical
  rw [ancestorTagSum_def]
  change ∑ ℓ' ∈ Finset.Ioc ℓ (skipTopLevel witnessHeight),
    ∑ y ∈ Finset.univ.filter (fun y : ZMod 4 × ZMod 4 ↦ dominates2D witnessHeight ℓ' y x),
      witnessSkipList.tag ℓ' y = _
  rw [witnessHeight_top]
  by_cases hge2 : 2 ≤ ℓ
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hge2 hnot, Finset.Ioc_eq_empty_of_le hge2,
      Finset.sum_empty]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge2]
    by_cases h1 : ℓ = 1
    · subst h1
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]
      have hfilter2 :
          (Finset.univ.filter fun y : ZMod 4 × ZMod 4 ↦ dominates2D witnessHeight 2 y x) =
            {(2, 2)} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hy ↦ ?_, fun heq ↦ heq ▸ witness_dominates2D_two x⟩
        have hne2 : (skipOrthogonalLayer witnessHeight 2).Nonempty :=
          ⟨(2, 2), mem_skipOrthogonalLayer_of_dominates2D (witness_dominates2D_two x)⟩
        exact (existsUnique_dominates2D hne2 x).unique hy (witness_dominates2D_two x)
      have hIoc : Finset.Ioc 1 2 = {2} := by decide
      rw [hIoc, Finset.sum_singleton, hfilter2, Finset.sum_singleton]
      simp only [witnessSkipList, and_self, ↓reduceIte]
    · have hℓ0 : ℓ = 0 := by omega
      subst hℓ0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have hfilter2 :
          (Finset.univ.filter fun y : ZMod 4 × ZMod 4 ↦ dominates2D witnessHeight 2 y x) =
            {(2, 2)} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun hy ↦ ?_, fun heq ↦ heq ▸ witness_dominates2D_two x⟩
        have hne2 : (skipOrthogonalLayer witnessHeight 2).Nonempty :=
          ⟨(2, 2), mem_skipOrthogonalLayer_of_dominates2D (witness_dominates2D_two x)⟩
        exact (existsUnique_dominates2D hne2 x).unique hy (witness_dominates2D_two x)
      have hfilter1 :
          (Finset.univ.filter fun y : ZMod 4 × ZMod 4 ↦ dominates2D witnessHeight 1 y x) =
            {(witnessParent1D x.1, witnessParent1D x.2)} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          witness_dominates2D_one_iff]
      have hIoc : Finset.Ioc 0 2 = {1, 2} := by decide
      rw [hIoc, Finset.sum_pair (by omega), hfilter1, hfilter2, Finset.sum_singleton,
        Finset.sum_singleton]
      simp only [witnessSkipList, ↓reduceIte, true_and, and_true, Prod.mk.injEq,
        (by decide : (1 : ℕ) ≠ 2), false_and]
      split_ifs <;> ring

/-- Positive 2D domination benchmark on `ZMod 4`: at level `2`, node `(2, 2)` dominates `(0, 1)`. -/
theorem witness_dominates2D_level2_pos :
    dominates2D witnessHeight 2 (2, 2) (0, 1) :=
  witness_dominates2D_two (0, 1)

/-- Positive 2D domination benchmark on `ZMod 4`: at level `1`, node `(3, 1)` dominates `(0, 1)`. -/
theorem witness_dominates2D_level1_pos :
    dominates2D witnessHeight 1 (3, 1) (0, 1) :=
  (witness_dominates2D_one_iff (3, 1) (0, 1)).mpr (by decide)

/-- Negative 2D domination benchmark on `ZMod 4`: at level `1`, node `(1, 1)` does not dominate
`(0, 1)` because key `2` of height `2 ≥ 1` separates `1` and `0`. -/
theorem witness_not_dominates2D_level1_neg :
    ¬ dominates2D witnessHeight 1 (1, 1) (0, 1) := by
  rw [witness_dominates2D_one_iff]
  decide

private lemma witnessHeight_le_two (u : ZMod 4) : witnessHeight u ≤ 2 := by
  revert u; decide

private lemma witness_mem_layer_one_iff (u : ZMod 4) :
    1 ≤ witnessHeight u ↔ u = 1 ∨ u = 2 ∨ u = 3 := by
  revert u; decide

private lemma witness_parent_minCoord_eq (u : ZMod 4) (hu : u = 1 ∨ u = 2 ∨ u = 3) :
    witnessParent1D (witnessMinCoord1D u) = u := by
  revert u; decide

private lemma witness_minCoord_le_of_parent (u z : ZMod 4) (hu : u = 1 ∨ u = 2 ∨ u = 3)
    (hz : u = witnessParent1D z) : (witnessMinCoord1D u).val ≤ z.val := by
  revert u z; decide

/-- The concrete 3-level Skip Orthogonal List `witnessSkipList` satisfies `IsLazyConsistent`
with respect to `witnessCost`. -/
theorem isLazyConsistent_witnessSkipList :
    IsLazyConsistent witnessSkipList witnessCost := by
  rw [isLazyConsistent_def]
  change (∀ ℓ (x : ZMod 4 × ZMod 4), x ∈ skipOrthogonalLayer witnessHeight ℓ →
      witnessSkipList.child ℓ x = if ℓ = 0 then none else some (ℓ - 1, x)) ∧
    (∀ ℓ (x : ZMod 4 × ZMod 4), x ∈ skipOrthogonalLayer witnessHeight ℓ →
      ((ℓ < skipTopLevel witnessHeight → ∃ y, witnessSkipList.parent ℓ x = some y ∧
          dominates2D witnessHeight (ℓ + 1) y x) ∧
       (skipTopLevel witnessHeight ≤ ℓ → witnessSkipList.parent ℓ x = none))) ∧
    (∀ ℓ (x : ZMod 4 × ZMod 4), x ∈ skipOrthogonalLayer witnessHeight ℓ →
      dominates2D witnessHeight ℓ x (witnessSkipList.minIndex ℓ x) ∧
      witnessSkipList.minValue ℓ x + ancestorTagSum witnessSkipList ℓ x =
        witnessCost (witnessSkipList.minIndex ℓ x) ∧
      ∀ z : ZMod 4 × ZMod 4, dominates2D witnessHeight ℓ x z →
        witnessCost (witnessSkipList.minIndex ℓ x) ≤ witnessCost z)
  rw [witnessHeight_top]
  refine ⟨fun _ _ _ ↦ rfl, ?_, ?_⟩
  · intro ℓ x hx
    have hℓ_le : ℓ ≤ 2 :=
      (mem_skipOrthogonalLayer_iff.mp hx).1.trans (witnessHeight_le_two x.1)
    refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
    · interval_cases ℓ
      · refine ⟨(witnessParent1D x.1, witnessParent1D x.2), rfl, ?_⟩
        exact (witness_dominates2D_one_iff _ x).mpr rfl
      · exact ⟨(2, 2), rfl, witness_dominates2D_two x⟩
    · have : ℓ = 2 := by omega
      subst this
      rfl
  · intro ℓ x hx
    have hℓ_le : ℓ ≤ 2 :=
      (mem_skipOrthogonalLayer_iff.mp hx).1.trans (witnessHeight_le_two x.1)
    rw [witness_ancestorTagSum]
    interval_cases ℓ
    · refine ⟨dominates2D_self hx, ?_, fun z hz ↦ ?_⟩
      · simp only [witnessSkipList, ↓reduceIte, (by decide : ¬ 2 ≤ 0), (by decide : (0 : ℕ) ≠ 1),
          (by decide : (0 : ℕ) ≠ 2)]
        ring
      · rw [dominates2D_zero] at hz
        subst hz
        exact le_rfl
    · have hx1 : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 :=
        (witness_mem_layer_one_iff x.1).mp (mem_skipOrthogonalLayer_iff.mp hx).1
      have hx2 : x.2 = 1 ∨ x.2 = 2 ∨ x.2 = 3 :=
        (witness_mem_layer_one_iff x.2).mp (mem_skipOrthogonalLayer_iff.mp hx).2
      refine ⟨?_, ?_, ?_⟩
      · rw [witness_dominates2D_one_iff]
        simp only [witnessSkipList, ↓reduceIte, (by decide : (1 : ℕ) ≠ 2)]
        exact Prod.ext (witness_parent_minCoord_eq x.1 hx1).symm
          (witness_parent_minCoord_eq x.2 hx2).symm
      · simp only [witnessSkipList, ↓reduceIte, (by decide : ¬ 2 ≤ 1), (by decide : (1 : ℕ) ≠ 2)]
        ring
      · intro z hz
        rw [witness_dominates2D_one_iff] at hz
        simp only [witnessSkipList, witnessCost, ↓reduceIte, (by decide : (1 : ℕ) ≠ 2)]
        rcases Prod.ext_iff.mp hz with ⟨hz1, hz2⟩
        have hle1 : ((witnessMinCoord1D x.1).val : ℝ) ≤ (z.1.val : ℝ) :=
          Nat.cast_le.mpr (witness_minCoord_le_of_parent x.1 z.1 hx1 hz1)
        have hle2 : ((witnessMinCoord1D x.2).val : ℝ) ≤ (z.2.val : ℝ) :=
          Nat.cast_le.mpr (witness_minCoord_le_of_parent x.2 z.2 hx2 hz2)
        linarith
    · have hx_eq : x = (2, 2) := by
        obtain ⟨h1, h2⟩ := mem_skipOrthogonalLayer_iff.mp hx
        rcases x with ⟨u, v⟩
        fin_cases u <;> fin_cases v <;> revert h1 h2 <;> decide
      subst hx_eq
      refine ⟨witness_dominates2D_two (0, 0), ?_, fun z _ ↦ ?_⟩
      · simp only [witnessSkipList, witnessCost, ↓reduceIte, le_rfl]
        norm_num
      · simp only [witnessSkipList, witnessCost, ↓reduceIte]
        have h1 : (0 : ℝ) ≤ (z.1.val : ℝ) := Nat.cast_nonneg _
        have h2 : (0 : ℝ) ≤ (z.2.val : ℝ) := Nat.cast_nonneg _
        change ((0 : ZMod 4).val : ℝ) + 2 * ((0 : ZMod 4).val : ℝ) ≤ _
        simp only [ZMod.val_zero, Nat.cast_zero]
        linarith

/-- Evaluating `globalMinQuery` on `witnessSkipList` returns the exact global minimum `0` of
`witnessCost`. -/
theorem globalMinQuery_witnessSkipList :
    globalMinQuery witnessSkipList = 0 := by
  rw [globalMinQuery_eq_inf isLazyConsistent_witnessSkipList]
  refine le_antisymm ?_ ?_
  · calc
      Finset.univ.inf' Finset.univ_nonempty witnessCost ≤ witnessCost (0, 0) :=
        Finset.inf'_le witnessCost (Finset.mem_univ (0, 0))
      _ = 0 := by
        simp only [witnessCost, ZMod.val_zero, Nat.cast_zero]
        norm_num
  · refine Finset.le_inf' Finset.univ_nonempty witnessCost fun z _ ↦ ?_
    simp only [witnessCost]
    have h1 : (0 : ℝ) ≤ (z.1.val : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (z.2.val : ℝ) := Nat.cast_nonneg _
    linarith

end ZModFourWitness

end Papers.arxiv_2310_18446
