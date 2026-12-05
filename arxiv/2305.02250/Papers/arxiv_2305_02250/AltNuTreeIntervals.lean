module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière, "On
   linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2305_02250.ColumnOrder
public import Papers.arxiv_2305_02250.DeltaNuTrees
public import Papers.arxiv_2305_02250.NuTamariIntervals

/-!
# Left and Right Intervals, $L$-Configurations, and Counting in Alt $\nu$-Tamari Trees

Given a fixed lattice path $\nu = (\nu_0, \dots, \nu_n)$ and an increment vector
$\delta = (\delta_1, \dots, \delta_n)$ (`w : Fin n → ℕ` with `hw : IsIncrementVec ν w`), this
module formalizes Sections 5.0, 5.1, and 5.4 of Ceballos and Chenevière, *"On linear intervals in
the alt $\nu$-Tamari lattices"* (`arXiv:2305.02250v1`,
`alt-nu-tamari.tex`, lines 982–1079 and 1423–1482):

- **Left and right intervals in $\mathrm{Tam}^{\mathrm{tr}}_\nu(\delta)$
  (`IsWeightNuTreeLeftInterval`, `IsWeightNuTreeRightInterval`,
  `weightNuTreeTamari_isLinearInterval_iff`)**: defines left and right intervals of
  `WeightNuTreeTamari ν w hw` via `NuTreeTamari (checkNu ν w)`, proves forward linearity, cover
  characterizations (`ℓ = 1`), `2 ≤ ℓ` disjointness, and Proposition 5.2.
- **Horizontal $L$-configurations & left-interval counting (`WeightHorizontalL`,
  `addWeightHorizontalL`, `weightNuTree_isLeftInterval_iff_horizontalL`, `leftIntervalEquivRowGe`,
  `card_leftIntervals_bottom_eq`)**: proves Lemma 5.4 and
  Proposition 5.5, establishing a bijection between left
  intervals of length `ℓ ≥ 1` with bottom element `⟨T⟩` and indices `i : Fin n` satisfying
  `ℓ ≤ T.rowCount i.castSucc`.
- **Vertical $L$-configurations & right-interval counting (`WeightVerticalL`,
  `subWeightVerticalL`, `weightNuTree_isRightInterval_iff_verticalL`,
  `rightIntervalEquivReducedColGe`, `card_rightIntervals_top_eq`)**: formalizes vertical
  $L$-configurations constrained inside `weightFerrersFinset ν w`, proves Lemma 5.14 and
  Proposition 5.15, establishing a bijection between right intervals of length `ℓ ≥ 1` with top
  element `⟨T⟩` and reduced-column indices `i : Fin (NuPath.eastCount ν)` satisfying
  `ℓ ≤ T.reducedColCount i`.

## Main declarations

- `Papers.arxiv_2305_02250.IsWeightNuTreeLeftInterval`,
  `Papers.arxiv_2305_02250.IsWeightNuTreeRightInterval`,
  `Papers.arxiv_2305_02250.weightNuTreeTamari_isLinearInterval_iff`,
  `Papers.arxiv_2305_02250.not_isWeightNuTreeLeftInterval_and_isWeightNuTreeRightInterval`.
- `Papers.arxiv_2305_02250.WeightHorizontalL`,
  `Papers.arxiv_2305_02250.addWeightHorizontalL`,
  `Papers.arxiv_2305_02250.weightNuTree_isLeftInterval_iff_horizontalL`,
  `Papers.arxiv_2305_02250.leftIntervalEquivRowGe`,
  `Papers.arxiv_2305_02250.card_leftIntervals_bottom_eq`.
- `Papers.arxiv_2305_02250.WeightVerticalL`,
  `Papers.arxiv_2305_02250.subWeightVerticalL`,
  `Papers.arxiv_2305_02250.weightNuTree_isRightInterval_iff_verticalL`,
  `Papers.arxiv_2305_02250.rightIntervalEquivReducedColGe`,
  `Papers.arxiv_2305_02250.card_rightIntervals_top_eq`.

## Source correspondence

Anchored to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`):
- Section 5.0 (lines 982–999) and :
  `IsWeightNuTreeLeftInterval`, `IsWeightNuTreeRightInterval`,
  `weightNuTreeTamari_isLinearInterval_iff`.
- Section 5.1 (lines 1028–1079), , and
  : `WeightHorizontalL`, `addWeightHorizontalL`,
  `weightNuTree_isLeftInterval_iff_horizontalL`, `leftIntervalEquivRowGe`,
  `card_leftIntervals_bottom_eq`.
- Section 5.4 (lines 1423–1482), , and
  : `WeightVerticalL`, `subWeightVerticalL`,
  `weightNuTree_isRightInterval_iff_verticalL`, `rightIntervalEquivReducedColGe`,
  `card_rightIntervals_top_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Order Finset

/-! ### Private Helpers -/

section Helpers

private lemma mem_rectFinset_nw {p r u : ℕ × ℕ} (hx : p.1 ≤ r.1) (hy : r.2 ≤ p.2) :
    u ∈ rectFinset p r ↔ p.1 ≤ u.1 ∧ u.1 ≤ r.1 ∧ r.2 ≤ u.2 ∧ u.2 ≤ p.2 := by
  rw [mem_rectFinset, min_eq_left hx, max_eq_right hx, min_eq_right hy, max_eq_left hy]

private lemma incompatible_of_lt_check {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (T : NuTree ν) {p q : ℕ × ℕ} (hp : p ∈ T.nodes) (hq : q ∈ T.nodes)
    (hx : p.1 < q.1) (hy : p.2 < q.2) (hbr : IsFerrersPoint ν (q.1, p.2)) : False := by
  have hincomp := (nuIncompatible_iff_corners (T.mem_ferrersFinset hp)
    (T.mem_ferrersFinset hq)).mpr ⟨Or.inl ⟨hx, hy⟩, by
      rw [max_eq_right hx.le, min_eq_left hy.le]; exact hbr⟩
  exact T.compatible hp hq hincomp

private lemma isLinearInterval_Icc_iff {α : Type*} [PartialOrder α] {c d : α}
    (x y : Set.Icc c d) (ℓ : ℕ) :
    Order.IsLinearInterval x y ℓ ↔ Order.IsLinearInterval x.1 y.1 ℓ := by
  rw [Order.isLinearInterval_iff, Order.isLinearInterval_iff]
  have himg : Set.Icc x.1 y.1 = Subtype.val '' Set.Icc x y := by
    ext z; simp only [Set.mem_Icc, Set.mem_image, Subtype.exists]
    refine ⟨fun ⟨hxz, hzy⟩ ↦ ⟨z, ⟨x.2.1.trans hxz, hzy.trans y.2.2⟩, ⟨hxz, hzy⟩, rfl⟩, ?_⟩
    rintro ⟨z, _, ⟨hxz, hzy⟩, rfl⟩; exact ⟨hxz, hzy⟩
  have hchain : IsChain (· ≤ ·) (Set.Icc x y) ↔ IsChain (· ≤ ·) (Set.Icc x.1 y.1) := by
    rw [himg]
    refine ⟨fun h u hu v hv hne ↦ ?_, fun h a ha b hb hne ↦
      h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ fun heq ↦ hne (Subtype.ext heq)⟩
    rcases hu with ⟨a, ha, rfl⟩; rcases hv with ⟨b, hb, rfl⟩
    exact h ha hb fun heq ↦ hne (congrArg Subtype.val heq)
  have hcard : Nat.card (Set.Icc x y) = Nat.card (Set.Icc x.1 y.1) := by
    rw [himg, Nat.card_image_of_injective Subtype.val_injective]
  rw [hchain, hcard]; rfl

private lemma tamariLE_of_mem_weightFerrersFinset {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} {T₀ : NuTree (checkNu ν w)}
    (hsub : T₀.nodes ⊆ weightFerrersFinset ν w) {T₁ : NuTree (checkNu ν w)}
    (hle : NuTree.TamariLE T₀ T₁) : T₁.nodes ⊆ weightFerrersFinset ν w := by
  rw [NuTree.tamariLE_def] at hle
  induction hle with
  | refl => exact hsub
  | tail _ hstep ih => exact NuTree.mem_weightFerrersFinset_of_rotationStep ih hstep

end Helpers

/-! ### Section 5.0: Left and Right Intervals in `WeightNuTreeTamari` -/

section AltNuTreeLinearIntervals

/-- An interval `[x, y]` in `WeightNuTreeTamari ν w hw` is a *left interval* of length `ℓ` if
`[⟨x.tree.toNuTree⟩, ⟨y.tree.toNuTree⟩]` is a left interval of length `ℓ` in
`NuTreeTamari (checkNu ν w)`. -/
@[expose] def IsWeightNuTreeLeftInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) : Prop :=
  IsNuTreeLeftInterval (⟨x.tree.toNuTree⟩ : NuTreeTamari (checkNu ν w)) ⟨y.tree.toNuTree⟩ ℓ

/-- Definitional expansion of `IsWeightNuTreeLeftInterval`. -/
theorem isWeightNuTreeLeftInterval_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    IsWeightNuTreeLeftInterval x y ℓ =
      IsNuTreeLeftInterval (⟨x.tree.toNuTree⟩ : NuTreeTamari (checkNu ν w))
        ⟨y.tree.toNuTree⟩ ℓ := rfl

/-- Characterization of `IsWeightNuTreeLeftInterval`. -/
@[simp] theorem isWeightNuTreeLeftInterval_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    IsWeightNuTreeLeftInterval x y ℓ ↔
      IsNuTreeLeftInterval (⟨x.tree.toNuTree⟩ : NuTreeTamari (checkNu ν w))
        ⟨y.tree.toNuTree⟩ ℓ := Iff.rfl

/-- An interval `[x, y]` in `WeightNuTreeTamari ν w hw` is a *right interval* of length `ℓ` if
`[⟨x.tree.toNuTree⟩, ⟨y.tree.toNuTree⟩]` is a right interval of length `ℓ` in
`NuTreeTamari (checkNu ν w)`. -/
@[expose] def IsWeightNuTreeRightInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) : Prop :=
  IsNuTreeRightInterval (⟨x.tree.toNuTree⟩ : NuTreeTamari (checkNu ν w)) ⟨y.tree.toNuTree⟩ ℓ

/-- Definitional expansion of `IsWeightNuTreeRightInterval`. -/
theorem isWeightNuTreeRightInterval_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    IsWeightNuTreeRightInterval x y ℓ =
      IsNuTreeRightInterval (⟨x.tree.toNuTree⟩ : NuTreeTamari (checkNu ν w))
        ⟨y.tree.toNuTree⟩ ℓ := rfl

/-- Characterization of `IsWeightNuTreeRightInterval`. -/
@[simp] theorem isWeightNuTreeRightInterval_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    IsWeightNuTreeRightInterval x y ℓ ↔
      IsNuTreeRightInterval (⟨x.tree.toNuTree⟩ : NuTreeTamari (checkNu ν w))
        ⟨y.tree.toNuTree⟩ ℓ := Iff.rfl

/-- Computable decidability of `NuTreeRotationStepAt`. -/
instance instDecidableNuTreeRotationStepAt {n : ℕ} {ν : Fin (n + 1) → ℕ}
    (T T' : NuTree ν) (q : ℕ × ℕ) : Decidable (NuTreeRotationStepAt T T' q) :=
  decidable_of_iff
    (∃ p ∈ T.nodes, ∃ r ∈ T.nodes, q ∈ T.nodes ∧ p.1 = q.1 ∧ q.2 < p.2 ∧ r.2 = q.2 ∧
      q.1 < r.1 ∧ T.nodes ∩ rectFinset p r ⊆ {p, q, r} ∧
      T'.nodes = insert (r.1, p.2) (T.nodes.erase q))
    (by
      rw [nuTreeRotationStepAt_def]
      exact ⟨fun ⟨p, hp, r, hr, h⟩ ↦ ⟨p, r, hp, h.1, hr, h.2⟩,
        fun ⟨p, r, hp, hq, hr, h⟩ ↦ ⟨p, hp, r, hr, hq, h⟩⟩)

/-- Computable decidability of `IsWeightNuTreeLeftInterval`. -/
instance instDecidableIsWeightNuTreeLeftInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    Decidable (IsWeightNuTreeLeftInterval x y ℓ) := by
  let P : Prop :=
    1 ≤ ℓ ∧ ∃ (q : Fin (ℓ + 1) → { u // u ∈ x.tree.toNuTree.nodes }),
      ((∀ k, (q k).1.2 = (q 0).1.2) ∧
      (∀ a b : Fin (ℓ + 1), a < b → (q a).1.1 < (q b).1.1) ∧
      (∀ u ∈ x.tree.toNuTree.nodes, u.2 = (q 0).1.2 → (q 0).1.1 ≤ u.1 →
        u.1 ≤ (q (Fin.last ℓ)).1.1 → u ∈ Finset.univ.image (fun k ↦ (q k).1))) ∧
      ∃ (Tseq : Fin (ℓ + 1) → NuTree (checkNu ν w)),
        Tseq 0 = x.tree.toNuTree ∧ Tseq (Fin.last ℓ) = y.tree.toNuTree ∧
        ∀ m : Fin ℓ, NuTreeRotationStepAt (Tseq m.castSucc) (Tseq m.succ) (q m.castSucc).1
  have : Decidable P :=
    @instDecidableAnd _ _ inferInstance
      (@Fintype.decidableExistsFintype _ _ (fun _ ↦ inferInstance) inferInstance)
  exact decidable_of_iff P (by
    rw [isWeightNuTreeLeftInterval_iff]
    constructor
    · rintro ⟨hℓ, q, ⟨h2, hmono, hconsec⟩, Tseq, h0, hl, hstep⟩
      exact ⟨hℓ, fun k ↦ (q k).1, Tseq, fun k ↦ (q k).2, h2, fun a b hab ↦ hmono a b hab,
        hconsec, h0, hl, hstep⟩
    · rintro ⟨hℓ, q, Tseq, hmem, h2, hmono, hconsec, h0, hl, hstep⟩
      exact ⟨hℓ, fun k ↦ ⟨q k, hmem k⟩, ⟨h2, fun a b hab ↦ hmono hab, hconsec⟩,
        Tseq, h0, hl, hstep⟩)

/-- Computable decidability of `IsWeightNuTreeRightInterval`. -/
instance instDecidableIsWeightNuTreeRightInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    Decidable (IsWeightNuTreeRightInterval x y ℓ) := by
  let P : Prop :=
    1 ≤ ℓ ∧ ∃ (q : Fin (ℓ + 1) → { u // u ∈ x.tree.toNuTree.nodes }),
      ((∀ k, (q k).1.1 = (q 0).1.1) ∧
      (∀ a b : Fin (ℓ + 1), a < b → (q a).1.2 < (q b).1.2) ∧
      (∀ u ∈ x.tree.toNuTree.nodes, u.1 = (q 0).1.1 → (q 0).1.2 ≤ u.2 →
        u.2 ≤ (q (Fin.last ℓ)).1.2 → u ∈ Finset.univ.image (fun k ↦ (q k).1))) ∧
      ∃ (Tseq : Fin (ℓ + 1) → NuTree (checkNu ν w)),
        Tseq 0 = x.tree.toNuTree ∧ Tseq (Fin.last ℓ) = y.tree.toNuTree ∧
        ∀ m : Fin ℓ, NuTreeRotationStepAt (Tseq m.castSucc) (Tseq m.succ) (q m.castSucc).1
  have : Decidable P :=
    @instDecidableAnd _ _ inferInstance
      (@Fintype.decidableExistsFintype _ _ (fun _ ↦ inferInstance) inferInstance)
  exact decidable_of_iff P (by
    rw [isWeightNuTreeRightInterval_iff]
    constructor
    · rintro ⟨hℓ, q, ⟨h1, hmono, hconsec⟩, Tseq, h0, hl, hstep⟩
      exact ⟨hℓ, fun k ↦ (q k).1, Tseq, fun k ↦ (q k).2, h1, fun a b hab ↦ hmono a b hab,
        hconsec, h0, hl, hstep⟩
    · rintro ⟨hℓ, q, Tseq, hmem, h1, hmono, hconsec, h0, hl, hstep⟩
      exact ⟨hℓ, fun k ↦ ⟨q k, hmem k⟩, ⟨h1, fun a b hab ↦ hmono hab, hconsec⟩,
        Tseq, h0, hl, hstep⟩)

/-- `[x, y]` is a linear interval of length `ℓ` in `WeightNuTreeTamari ν w hw` iff its image is
a linear interval of length `ℓ` in `NuTreeTamari (checkNu ν w)`. -/
theorem weightNuTreeTamari_isLinearInterval_iff_toNuTree {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    Order.IsLinearInterval x y ℓ ↔
      Order.IsLinearInterval (⟨x.tree.toNuTree⟩ : NuTreeTamari (checkNu ν w))
        ⟨y.tree.toNuTree⟩ ℓ := by
  rw [← (WeightNuTreeTamari.orderIsoIccCheckNu hw).isLinearInterval_iff x y ℓ,
    isLinearInterval_Icc_iff]
  rfl

/-- Every left interval of length `ℓ` in `WeightNuTreeTamari ν w hw` is a linear interval of
length `ℓ`. -/
theorem IsWeightNuTreeLeftInterval.isLinearInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {x y : WeightNuTreeTamari ν w hw} {ℓ : ℕ}
    (h : IsWeightNuTreeLeftInterval x y ℓ) : Order.IsLinearInterval x y ℓ :=
  (weightNuTreeTamari_isLinearInterval_iff_toNuTree x y ℓ).mpr
    (IsNuTreeLeftInterval.isLinearInterval ((isWeightNuTreeLeftInterval_iff x y ℓ).mp h))

/-- Every right interval of length `ℓ` in `WeightNuTreeTamari ν w hw` is a linear interval of
length `ℓ`. -/
theorem IsWeightNuTreeRightInterval.isLinearInterval {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {x y : WeightNuTreeTamari ν w hw} {ℓ : ℕ}
    (h : IsWeightNuTreeRightInterval x y ℓ) : Order.IsLinearInterval x y ℓ :=
  (weightNuTreeTamari_isLinearInterval_iff_toNuTree x y ℓ).mpr
    (IsNuTreeRightInterval.isLinearInterval ((isWeightNuTreeRightInterval_iff x y ℓ).mp h))

/-- Disjointness of left and right intervals of length `ℓ ≥ 2` in `WeightNuTreeTamari ν w hw`. -/
theorem not_isWeightNuTreeLeftInterval_and_isWeightNuTreeRightInterval {n : ℕ}
    {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {x y : WeightNuTreeTamari ν w hw} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ¬ (IsWeightNuTreeLeftInterval x y ℓ ∧ IsWeightNuTreeRightInterval x y ℓ) :=
  not_isNuTreeLeftInterval_and_isNuTreeRightInterval hℓ

/-- Covering relations in `WeightNuTreeTamari ν w hw` coincide with left intervals of length `1`.
-/
theorem covBy_iff_isWeightNuTreeLeftInterval_one {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {x y : WeightNuTreeTamari ν w hw} :
    x ⋖ y ↔ IsWeightNuTreeLeftInterval x y 1 := by
  rw [← Order.isLinearInterval_one_iff, weightNuTreeTamari_isLinearInterval_iff_toNuTree,
    Order.isLinearInterval_one_iff, covBy_iff_isNuTreeLeftInterval_one]; rfl

/-- Covering relations in `WeightNuTreeTamari ν w hw` coincide with right intervals of length `1`.
-/
theorem covBy_iff_isWeightNuTreeRightInterval_one {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {x y : WeightNuTreeTamari ν w hw} :
    x ⋖ y ↔ IsWeightNuTreeRightInterval x y 1 := by
  rw [← Order.isLinearInterval_one_iff, weightNuTreeTamari_isLinearInterval_iff_toNuTree,
    Order.isLinearInterval_one_iff, covBy_iff_isNuTreeRightInterval_one]; rfl

/-- Complete classification of nontrivial linear intervals (`1 ≤ ℓ`) in `WeightNuTreeTamari ν w hw`
(Proposition 5.2, ): `[x, y]` is a linear interval of length
`ℓ` iff it is either a left interval or a right interval of length `ℓ`. -/
theorem weightNuTreeTamari_isLinearInterval_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {x y : WeightNuTreeTamari ν w hw} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Order.IsLinearInterval x y ℓ ↔
      IsWeightNuTreeLeftInterval x y ℓ ∨ IsWeightNuTreeRightInterval x y ℓ := by
  rw [weightNuTreeTamari_isLinearInterval_iff_toNuTree, nuTreeTamari_isLinearInterval_iff hℓ]; rfl

end AltNuTreeLinearIntervals

/-! ### Section 5.1: Horizontal $L$-Configurations and Left-Interval Counting -/

section WeightHorizontalLSec

/-- A horizontal $L$-configuration of length `ℓ ≥ 1` in a $(\delta, \nu)$-tree
`T : WeightNuTree ν w hw`: top-left corner `p ∈ T.nodes` and `ℓ + 1` strictly left-to-right bottom
nodes `q 0, ..., q ℓ ∈ T.nodes` in row `(q 0).2 < p.2` with `p.1 = (q 0).1` and no other nodes of
`T` in `rectFinset p (q (Fin.last ℓ))`. -/
@[ext]
structure WeightHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (ℓ : ℕ) where
  /-- Length positivity `1 ≤ ℓ`. -/ pos : 1 ≤ ℓ
  /-- Top-left corner `p` of the bounding rectangle. -/ p : ℕ × ℕ
  /-- Bottom row sequence `q 0, ..., q ℓ` ordered strictly from left to right. -/
  q : Fin (ℓ + 1) → ℕ × ℕ
  /-- `p` belongs to `T.nodes`. -/ p_mem : p ∈ T.nodes
  /-- Every `q k` belongs to `T.nodes`. -/ q_mem : ∀ k, q k ∈ T.nodes
  /-- `p` lies in the same column as `q 0`. -/ p_fst : p.1 = (q 0).1
  /-- All `q k` lie in the same row `(q 0).2`. -/ q_snd : ∀ k, (q k).2 = (q 0).2
  /-- `p` lies strictly above `q 0`. -/ lt_p_snd : (q 0).2 < p.2
  /-- Horizontal coordinates `(q k).1` are strictly increasing. -/
  strictMono_fst : StrictMono (fun k : Fin (ℓ + 1) ↦ (q k).1)
  /-- `T.nodes` intersects `rectFinset p (q (Fin.last ℓ))` in `{p, q 0, ..., q ℓ}`. -/
  inter_rect_eq : T.nodes ∩ rectFinset p (q (Fin.last ℓ)) = insert p (Finset.univ.image q)

namespace WeightHorizontalL

/-- Convert `L : WeightHorizontalL T ℓ` to `NuTreeHorizontalL T.toNuTree ℓ`. -/
@[expose] def toNuTreeHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {ℓ : ℕ}
    (L : WeightHorizontalL T ℓ) : NuTreeHorizontalL T.toNuTree ℓ where
  pos := L.pos
  p := L.p
  q := L.q
  p_mem := L.p_mem
  q_mem := L.q_mem
  p_fst := L.p_fst
  q_snd := L.q_snd
  lt_p_snd := L.lt_p_snd
  strictMono_fst := L.strictMono_fst
  inter_rect_eq := L.inter_rect_eq

/-- Convert `L : NuTreeHorizontalL T.toNuTree ℓ` back to `WeightHorizontalL T ℓ`. -/
@[expose] def ofNuTreeHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {ℓ : ℕ}
    (L : NuTreeHorizontalL T.toNuTree ℓ) : WeightHorizontalL T ℓ where
  pos := L.pos
  p := L.p
  q := L.q
  p_mem := L.p_mem
  q_mem := L.q_mem
  p_fst := L.p_fst
  q_snd := L.q_snd
  lt_p_snd := L.lt_p_snd
  strictMono_fst := L.strictMono_fst
  inter_rect_eq := L.inter_rect_eq

/-- Equivalence between `WeightHorizontalL T ℓ` and `NuTreeHorizontalL T.toNuTree ℓ`. -/
def equivNuTreeHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (ℓ : ℕ) :
    WeightHorizontalL T ℓ ≃ NuTreeHorizontalL T.toNuTree ℓ where
  toFun := toNuTreeHorizontalL
  invFun := ofNuTreeHorizontalL
  left_inv _ := rfl
  right_inv _ := rfl

/-- Row index `i : Fin n` of the bottom side of `L : WeightHorizontalL T ℓ`. -/
@[expose] def rowIdx {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {T : WeightNuTree ν w hw} {ℓ : ℕ} (L : WeightHorizontalL T ℓ) : Fin n :=
  ⟨(L.q 0).2, by have := T.toNuTree.snd_le L.p_mem; have := L.lt_p_snd; omega⟩

@[simp] theorem val_rowIdx {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {ℓ : ℕ} (L : WeightHorizontalL T ℓ) :
    L.rowIdx.1 = (L.q 0).2 := rfl

end WeightHorizontalL

/-- The $(\delta, \nu)$-tree $T + L$ obtained by rotating `q 0, ..., q (ℓ - 1)` of
`L : WeightHorizontalL T ℓ` in order. -/
def addWeightHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightHorizontalL T ℓ) : WeightNuTree ν w hw :=
  (WeightNuTree.equivSubtypeNuTree hw).symm
    ⟨addNuTreeHorizontalL T.toNuTree L.toNuTreeHorizontalL, by
      have hlin : IsNuTreeLeftInterval (⟨T.toNuTree⟩ : NuTreeTamari (checkNu ν w))
          ⟨addNuTreeHorizontalL T.toNuTree L.toNuTreeHorizontalL⟩ ℓ :=
        (isNuTreeLeftInterval_iff_horizontalL _ _ _).mpr ⟨L.toNuTreeHorizontalL, rfl⟩
      exact tamariLE_of_mem_weightFerrersFinset T.subset_weightFerrersFinset
        (NuTreeTamari.le_iff.mp hlin.isLinearInterval.le)⟩

/-- `toNuTree` of `addWeightHorizontalL T L` equals `addNuTreeHorizontalL T.toNuTree
L.toNuTreeHorizontalL`. -/
@[simp] theorem toNuTree_addWeightHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightHorizontalL T ℓ) :
    (addWeightHorizontalL T L).toNuTree =
      addNuTreeHorizontalL T.toNuTree L.toNuTreeHorizontalL :=
  WeightNuTree.toNuTree_equivSubtypeNuTree_symm hw _

/-- Row counts of `addWeightHorizontalL T L`: row `(L.q 0).2` decreases by `ℓ`, row `L.p.2`
increases by `ℓ`, and all other rows are unchanged. -/
theorem rowCount_addWeightHorizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightHorizontalL T ℓ) :
    ℓ ≤ T.rowCount L.rowIdx.castSucc ∧
      ∀ y : Fin (n + 1),
        (addWeightHorizontalL T L).rowCount y =
          if y.1 = (L.q 0).2 then T.rowCount y - ℓ
          else if y.1 = L.p.2 then T.rowCount y + ℓ else T.rowCount y := by
  have h := rowCount_addNuTreeHorizontalL T.toNuTree L.toNuTreeHorizontalL
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [← WeightNuTree.rowCount_toNuTree]; exact h.1
  · rw [← WeightNuTree.rowCount_toNuTree, toNuTree_addWeightHorizontalL,
      ← WeightNuTree.rowCount_toNuTree]
    exact h.2 y

/-- Lemma 5.4: `[x, y]` is a left interval of length `ℓ` in
`WeightNuTreeTamari ν w hw` iff `y.tree = addWeightHorizontalL x.tree L` for some
`L : WeightHorizontalL x.tree ℓ`. -/
theorem weightNuTree_isLeftInterval_iff_horizontalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    IsWeightNuTreeLeftInterval x y ℓ ↔
      ∃ L : WeightHorizontalL x.tree ℓ, y.tree = addWeightHorizontalL x.tree L := by
  rw [isWeightNuTreeLeftInterval_iff, isNuTreeLeftInterval_iff_horizontalL]
  constructor
  · rintro ⟨L, hy⟩
    refine ⟨WeightHorizontalL.ofNuTreeHorizontalL L,
      WeightNuTree.toNuTree_injective hw ?_⟩
    rw [toNuTree_addWeightHorizontalL]; exact hy
  · rintro ⟨L, hy⟩
    exact ⟨L.toNuTreeHorizontalL, by rw [← toNuTree_addWeightHorizontalL, hy]⟩

private lemma horizontalL_rowIdx_eq_of_add_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L₁ L₂ : WeightHorizontalL T ℓ)
    (heq : addWeightHorizontalL T L₁ = addWeightHorizontalL T L₂) :
    L₁.rowIdx = L₂.rowIdx := by
  obtain ⟨hge1, hrc1⟩ := rowCount_addWeightHorizontalL T L₁
  obtain ⟨_, hrc2⟩ := rowCount_addWeightHorizontalL T L₂
  have h1 := hrc1 L₁.rowIdx.castSucc
  have h2 := hrc2 L₁.rowIdx.castSucc
  rw [heq] at h1
  have hpos := L₁.pos
  have h1_lt : (addWeightHorizontalL T L₂).rowCount L₁.rowIdx.castSucc <
      T.rowCount L₁.rowIdx.castSucc := by
    simp only [Fin.val_castSucc, WeightHorizontalL.val_rowIdx, ite_true] at h1; omega
  rw [h2] at h1_lt
  by_cases heq_row : (L₁.rowIdx.castSucc : Fin (n + 1)).1 = (L₂.q 0).2
  · exact Fin.ext heq_row
  · split_ifs at h1_lt <;> omega

private lemma horizontalL_q_fst_leftmost {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightHorizontalL T ℓ) {u : ℕ × ℕ} (hu : u ∈ T.nodes)
    (huy : u.2 = (L.q 0).2) : (L.q 0).1 ≤ u.1 := by
  by_contra hlt; push Not at hlt
  exact incompatible_of_lt_check T.toNuTree hu L.p_mem (L.p_fst ▸ hlt) (huy ▸ L.lt_p_snd)
    (Combinatorics.mem_ferrersFinset.mp (T.toNuTree.mem_ferrersFinset
      (by rw [L.p_fst, huy]; exact L.q_mem 0)))

/-- A `WeightHorizontalL T ℓ` is uniquely determined by its bottom row index `L.rowIdx`. -/
theorem horizontalL_unique_of_rowIdx {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L₁ L₂ : WeightHorizontalL T ℓ) (hrow : L₁.rowIdx = L₂.rowIdx) : L₁ = L₂ := by
  have hq0y : (L₁.q 0).2 = (L₂.q 0).2 := congrArg Fin.val hrow
  have hq_eq : L₁.q = L₂.q := by
    suffices h : ∀ (k : ℕ) (hk : k < ℓ + 1),
        L₁.q ⟨k, hk⟩ = L₂.q ⟨k, hk⟩ from funext fun k ↦ h k.1 k.isLt
    intro k hk; induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hy_eq : (L₁.q ⟨k, hk⟩).2 = (L₂.q ⟨k, hk⟩).2 :=
        (L₁.q_snd _).trans (hq0y.trans (L₂.q_snd _).symm)
      suffices hx : (L₁.q ⟨k, hk⟩).1 = (L₂.q ⟨k, hk⟩).1 from Prod.ext hx hy_eq
      have hsub12 : (L₁.q ⟨k, hk⟩).1 ≤ (L₂.q ⟨k, hk⟩).1 := by
        rcases k with _ | k'
        · exact horizontalL_q_fst_leftmost T L₁ (L₂.q_mem 0) hq0y.symm
        · by_contra hlt; push Not at hlt
          have hlo : (L₁.q 0).1 ≤ (L₂.q ⟨k' + 1, hk⟩).1 :=
            horizontalL_q_fst_leftmost T L₁ (L₂.q_mem _) ((L₂.q_snd _).trans hq0y.symm)
          have hmem : L₂.q ⟨k' + 1, hk⟩ ∈ T.nodes ∩ rectFinset L₁.p (L₁.q (Fin.last ℓ)) :=
            mem_inter.mpr ⟨L₂.q_mem _, (mem_rectFinset_nw
              (L₁.p_fst.trans_le (L₁.strictMono_fst.monotone (Fin.zero_le (Fin.last ℓ))))
              ((L₁.q_snd (Fin.last ℓ)).trans_le L₁.lt_p_snd.le)).mpr
              ⟨L₁.p_fst.trans_le hlo,
                hlt.le.trans (L₁.strictMono_fst.monotone (Fin.le_last _)),
                by rw [L₁.q_snd, L₂.q_snd, hq0y],
                by rw [L₂.q_snd, ← hq0y]; exact L₁.lt_p_snd.le⟩⟩
          rw [L₁.inter_rect_eq, mem_insert, mem_image] at hmem
          rcases hmem with hp | ⟨j, _, hj⟩
          · have := congrArg Prod.snd hp; rw [L₂.q_snd, ← hq0y] at this
            have := L₁.lt_p_snd; omega
          · have hjx : (L₁.q j).1 < (L₁.q ⟨k' + 1, hk⟩).1 := (congrArg Prod.fst hj).trans_lt hlt
            have hj_lt : j.1 < k' + 1 := L₁.strictMono_fst.lt_iff_lt.mp hjx
            have hih := ih j.1 hj_lt (by omega)
            have h2_lt : (L₂.q ⟨j.1, by omega⟩).1 < (L₂.q ⟨k' + 1, hk⟩).1 :=
              L₂.strictMono_fst (Fin.lt_def.mpr hj_lt)
            rw [← hih, hj] at h2_lt; exact lt_irrefl _ h2_lt
      have hsub21 : (L₂.q ⟨k, hk⟩).1 ≤ (L₁.q ⟨k, hk⟩).1 := by
        rcases k with _ | k'
        · exact horizontalL_q_fst_leftmost T L₂ (L₁.q_mem 0) hq0y
        · by_contra hlt; push Not at hlt
          have hlo : (L₂.q 0).1 ≤ (L₁.q ⟨k' + 1, hk⟩).1 :=
            horizontalL_q_fst_leftmost T L₂ (L₁.q_mem _) ((L₁.q_snd _).trans hq0y)
          have hmem : L₁.q ⟨k' + 1, hk⟩ ∈ T.nodes ∩ rectFinset L₂.p (L₂.q (Fin.last ℓ)) :=
            mem_inter.mpr ⟨L₁.q_mem _, (mem_rectFinset_nw
              (L₂.p_fst.trans_le (L₂.strictMono_fst.monotone (Fin.zero_le (Fin.last ℓ))))
              ((L₂.q_snd (Fin.last ℓ)).trans_le L₂.lt_p_snd.le)).mpr
              ⟨L₂.p_fst.trans_le hlo,
                hlt.le.trans (L₂.strictMono_fst.monotone (Fin.le_last _)),
                by rw [L₂.q_snd, L₁.q_snd, hq0y],
                by rw [L₁.q_snd, hq0y]; exact L₂.lt_p_snd.le⟩⟩
          rw [L₂.inter_rect_eq, mem_insert, mem_image] at hmem
          rcases hmem with hp | ⟨j, _, hj⟩
          · have := congrArg Prod.snd hp; rw [L₁.q_snd, hq0y] at this
            have := L₂.lt_p_snd; omega
          · have hjx : (L₂.q j).1 < (L₂.q ⟨k' + 1, hk⟩).1 := (congrArg Prod.fst hj).trans_lt hlt
            have hj_lt : j.1 < k' + 1 := L₂.strictMono_fst.lt_iff_lt.mp hjx
            have hih := ih j.1 hj_lt (by omega)
            have h1_lt : (L₁.q ⟨j.1, by omega⟩).1 < (L₁.q ⟨k' + 1, hk⟩).1 :=
              L₁.strictMono_fst (Fin.lt_def.mpr hj_lt)
            rw [hih, hj] at h1_lt; exact lt_irrefl _ h1_lt
      exact le_antisymm hsub12 hsub21
  have hp_eq : L₁.p = L₂.p := by
    have hpx : L₁.p.1 = L₂.p.1 :=
      L₁.p_fst.trans ((congrArg (fun q ↦ (q 0).1) hq_eq).trans L₂.p_fst.symm)
    suffices hpy : L₁.p.2 = L₂.p.2 from Prod.ext hpx hpy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : L₁.p ∈ T.nodes ∩ rectFinset L₂.p (L₂.q (Fin.last ℓ)) :=
        mem_inter.mpr ⟨L₁.p_mem, (mem_rectFinset_nw
          (L₂.p_fst.trans_le (L₂.strictMono_fst.monotone (Fin.zero_le _)))
          ((L₂.q_snd _).trans_le L₂.lt_p_snd.le)).mpr
          ⟨hpx.symm.le,
            hpx.le.trans (L₂.p_fst.trans_le (L₂.strictMono_fst.monotone (Fin.zero_le _))),
            (L₂.q_snd _).trans_le (hq0y ▸ L₁.lt_p_snd.le), hlt.le⟩⟩
      rw [L₂.inter_rect_eq, mem_insert, mem_image] at hmem
      rcases hmem with hp | ⟨j, _, hj⟩
      · exact hlt.ne (congrArg Prod.snd hp)
      · have := congrArg Prod.snd hj; rw [L₂.q_snd] at this; have := L₁.lt_p_snd; omega
    · have hmem : L₂.p ∈ T.nodes ∩ rectFinset L₁.p (L₁.q (Fin.last ℓ)) :=
        mem_inter.mpr ⟨L₂.p_mem, (mem_rectFinset_nw
          (L₁.p_fst.trans_le (L₁.strictMono_fst.monotone (Fin.zero_le _)))
          ((L₁.q_snd _).trans_le L₁.lt_p_snd.le)).mpr
          ⟨hpx.le,
            hpx.symm.le.trans (L₁.p_fst.trans_le (L₁.strictMono_fst.monotone (Fin.zero_le _))),
            (L₁.q_snd _).trans_le (hq0y.symm ▸ L₂.lt_p_snd.le), hlt.le⟩⟩
      rw [L₁.inter_rect_eq, mem_insert, mem_image] at hmem
      rcases hmem with hp | ⟨j, _, hj⟩
      · exact hlt.ne (congrArg Prod.snd hp)
      · have := congrArg Prod.snd hj; rw [L₁.q_snd] at this; have := L₂.lt_p_snd; omega
  exact WeightHorizontalL.ext hp_eq hq_eq

/-- Injectivity of `addWeightHorizontalL T` in `L : WeightHorizontalL T ℓ`. -/
theorem addWeightHorizontalL_inj {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ} :
    Function.Injective (addWeightHorizontalL T (ℓ := ℓ)) :=
  fun _ _ heq ↦ horizontalL_unique_of_rowIdx T _ _ (horizontalL_rowIdx_eq_of_add_eq T _ _ heq)

/-- Existence of a horizontal $L$-configuration `L : WeightHorizontalL T ℓ` in row `i : Fin n`
whenever `1 ≤ ℓ` and `ℓ ≤ T.rowCount i.castSucc`. -/
theorem exists_horizontalL_of_rowCount_ge {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin n)
    (hi : ℓ ≤ T.rowCount i.castSucc) :
    ∃ L : WeightHorizontalL T ℓ, L.rowIdx = i := by
  let xs : Finset ℕ := (T.rowFinset i.castSucc).image Prod.fst
  have hxs_card : ℓ + 1 ≤ xs.card := by
    have hinj : Set.InjOn Prod.fst (T.rowFinset i.castSucc : Set (ℕ × ℕ)) := fun p hp q hq h ↦ by
      rw [mem_coe, WeightNuTree.rowFinset_def, mem_filter] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
    rw [card_image_of_injOn hinj, T.card_rowFinset]; omega
  let emb : Fin xs.card ↪o ℕ := xs.orderEmbOfFin rfl
  have hemb_range : Set.range emb = (xs : Set ℕ) := Finset.range_orderEmbOfFin xs rfl
  let q : Fin (ℓ + 1) → ℕ × ℕ := fun k ↦ (emb ⟨k.1, by omega⟩, i.1)
  have hq_mem : ∀ k, q k ∈ T.nodes := fun k ↦ by
    have hmem := xs.orderEmbOfFin_mem rfl ⟨k.1, by omega⟩
    rcases mem_image.mp hmem with ⟨u, hu, hux⟩
    rw [WeightNuTree.rowFinset_def, mem_filter] at hu
    exact (Prod.ext hux hu.2 : u = q k) ▸ hu.1
  have hq_snd : ∀ k, (q k).2 = (q 0).2 := fun _ ↦ rfl
  have hq_mono : StrictMono (fun k : Fin (ℓ + 1) ↦ (q k).1) :=
    fun _ _ h ↦ emb.strictMono (Fin.lt_def.mpr h)
  have hq_leftmost : ∀ u ∈ T.nodes, u.2 = i.1 → (q 0).1 ≤ u.1 := fun u hu huy ↦ by
    have hux : u.1 ∈ xs := mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, huy⟩, rfl⟩
    obtain ⟨idx, hidx⟩ := Set.mem_range.mp (hemb_range.symm ▸ (mem_coe.mpr hux))
    rw [← hidx]; exact emb.monotone (show (⟨0, by omega⟩ : Fin xs.card) ≤ idx from Nat.zero_le _)
  have hcand_ne : (T.nodes.filter fun u ↦ u.1 = (q 0).1 ∧ i.1 < u.2).Nonempty := by
    let sLeft : Finset (ℕ × ℕ) := T.nodes.filter fun z ↦ z.1 < (q 0).1 ∧ i.1 < z.2
    let yStar : ℕ := if hs : sLeft.Nonempty then (sLeft.image Prod.snd).min' (hs.image _) else n
    have hyStar_gt : i.1 < yStar := by
      by_cases hs : sLeft.Nonempty
      · simp only [yStar, hs, ↓reduceDIte]
        obtain ⟨w0, hw0, hwy⟩ := mem_image.mp ((sLeft.image Prod.snd).min'_mem (hs.image _))
        exact hwy ▸ (mem_filter.mp hw0).2.2
      · simp only [yStar, hs, ↓reduceDIte]; exact i.isLt
    have hyStar_le : yStar ≤ n := by
      by_cases hs : sLeft.Nonempty
      · simp only [yStar, hs, ↓reduceDIte]
        obtain ⟨w0, hw0, hwy⟩ := mem_image.mp ((sLeft.image Prod.snd).min'_mem (hs.image _))
        exact hwy ▸ T.toNuTree.snd_le (mem_filter.mp hw0).1
      · simp only [yStar, hs, ↓reduceDIte]; exact le_rfl
    have hq0_wf := (isWeightFerrersPoint_iff ν w _).mp
      (mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset (hq_mem 0)))
    have hq0_fer := Combinatorics.mem_ferrersFinset.mp (T.toNuTree.mem_ferrersFinset (hq_mem 0))
    have hyStar_wf : ((q 0).1, yStar) ∈ weightFerrersFinset ν w := by
      refine mem_weightFerrersFinset.mpr ⟨hyStar_le, ?_, ?_⟩
      · exact (antitone_leftProfile ν w (Fin.mk_le_mk.mpr hyStar_gt.le)).trans hq0_wf.2.1
      · exact (hq0_fer.mono_up hyStar_gt.le hyStar_le).2
    have hyStar_mem : ((q 0).1, yStar) ∈ T.nodes := by
      by_contra hnot
      obtain ⟨z, hz, hincomp⟩ := T.isMaximal.exists_incompatible_of_notMem hyStar_wf hnot
      rcases (nuIncompatible_iff_corners (T.toNuTree.mem_ferrersFinset hz)
        (weightFerrersFinset_subset_ferrersFinset ν w hyStar_wf)).mp hincomp.symm with
        ⟨hord, hbr⟩
      rcases hord with ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩
      · change z.1 < (q 0).1 at hzx; change z.2 < yStar at hzy
        rcases lt_trichotomy z.2 i.1 with hzi | hzi | hzi
        · rw [max_eq_right hzx.le, min_eq_left hzy.le] at hbr
          exact incompatible_of_lt_check T.toNuTree hz (hq_mem 0) hzx hzi hbr
        · have := hq_leftmost z hz hzi; omega
        · have hz_left : z ∈ sLeft := mem_filter.mpr ⟨hz, hzx, hzi⟩
          have hs : sLeft.Nonempty := ⟨z, hz_left⟩
          have hmin : yStar ≤ z.2 := by
            simp only [yStar, hs, ↓reduceDIte]
            exact (sLeft.image Prod.snd).min'_le z.2 (mem_image.mpr ⟨z, hz_left, rfl⟩)
          omega
      · change (q 0).1 < z.1 at hzx; change yStar < z.2 at hzy
        by_cases hs : sLeft.Nonempty
        · obtain ⟨w0, hw0, hwy⟩ := mem_image.mp ((sLeft.image Prod.snd).min'_mem (hs.image _))
          have hw0_f := mem_filter.mp hw0
          have hw0_y : w0.2 = yStar := by simp only [yStar, hs, ↓reduceDIte]; exact hwy
          rw [max_eq_left hzx.le, min_eq_right hzy.le] at hbr
          exact incompatible_of_lt_check T.toNuTree hw0_f.1 hz (hw0_f.2.1.trans hzx)
            (hw0_y ▸ hzy) (hw0_y ▸ hbr)
        · have hy_n : yStar = n := by simp only [yStar, hs, ↓reduceDIte]
          have := T.toNuTree.snd_le hz; omega
    exact ⟨((q 0).1, yStar), mem_filter.mpr ⟨hyStar_mem, rfl, hyStar_gt⟩⟩
  let cand : Finset (ℕ × ℕ) := T.nodes.filter fun u ↦ u.1 = (q 0).1 ∧ i.1 < u.2
  let ys : Finset ℕ := cand.image Prod.snd
  have hys_ne : ys.Nonempty := hcand_ne.image Prod.snd
  let py : ℕ := ys.min' hys_ne
  obtain ⟨p, hp_cand, hp_snd⟩ := mem_image.mp (ys.min'_mem hys_ne)
  rw [mem_filter] at hp_cand
  have hp_mem : p ∈ T.nodes := hp_cand.1
  have hp_fst : p.1 = (q 0).1 := hp_cand.2.1
  have hp_lt : (q 0).2 < p.2 := hp_snd ▸ hp_cand.2.2
  have hp_min : ∀ u ∈ T.nodes, u.1 = (q 0).1 → i.1 < u.2 → p.2 ≤ u.2 := fun u hu hux huy ↦
    hp_snd ▸ ys.min'_le u.2 (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, hux, huy⟩, rfl⟩)
  have hrect : T.nodes ∩ rectFinset p (q (Fin.last ℓ)) = insert p (Finset.univ.image q) := by
    refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rcases mem_inter.mp hu with ⟨huT, hur⟩
      rcases (mem_rectFinset_nw (hp_fst.trans_le (hq_mono.monotone (Fin.zero_le (Fin.last ℓ))))
        hp_lt.le).mp hur with ⟨hux1, hux2, huy1, huy2⟩
      have huy1' : i.1 ≤ u.2 := huy1
      by_cases hu_y0 : u.2 = i.1
      · have hu_xs : u.1 ∈ xs := mem_image.mpr ⟨u, mem_filter.mpr ⟨huT, hu_y0⟩, rfl⟩
        obtain ⟨idx, hidx⟩ := Set.mem_range.mp (hemb_range.symm ▸ (mem_coe.mpr hu_xs))
        have hidx_le : idx.1 ≤ ℓ := by
          have : emb idx ≤ emb ⟨ℓ, by omega⟩ := by rwa [hidx]
          exact Fin.le_def.mp (emb.le_iff_le.mp this)
        exact mem_insert_of_mem (mem_image.mpr ⟨⟨idx.1, by omega⟩, mem_univ _,
          Prod.ext hidx hu_y0.symm⟩)
      · by_cases hu_x0 : u.1 = (q 0).1
        · have hle := hp_min u huT hu_x0 (by omega)
          exact mem_insert.mpr (Or.inl (Prod.ext (hu_x0.trans hp_fst.symm)
            (le_antisymm huy2 hle)))
        · have hlt_x : (q 0).1 < u.1 := by omega
          have hlt_y : (q 0).2 < u.2 := by dsimp [q]; omega
          have hfer := (Combinatorics.mem_ferrersFinset.mp
            (T.toNuTree.mem_ferrersFinset (hq_mem (Fin.last ℓ)))).mono_left hux2
          exact (incompatible_of_lt_check T.toNuTree (hq_mem 0) huT hlt_x hlt_y hfer).elim
    · simp only [mem_insert, mem_image, mem_univ, true_and] at hu
      rcases hu with rfl | ⟨k, rfl⟩
      · exact mem_inter.mpr ⟨hp_mem, left_mem_rectFinset _ _⟩
      · exact mem_inter.mpr ⟨hq_mem k, (mem_rectFinset_nw
          (hp_fst.trans_le (hq_mono.monotone (Fin.zero_le (Fin.last ℓ)))) hp_lt.le).mpr
          ⟨hp_fst.trans_le (hq_mono.monotone (Fin.zero_le k)),
            hq_mono.monotone (Fin.le_last k), le_rfl, hp_lt.le⟩⟩
  exact ⟨⟨hℓ, p, q, hp_mem, hq_mem, hp_fst, hq_snd, hp_lt, hq_mono, hrect⟩, rfl⟩

/-- Bijection (Proposition 5.5, ): for `1 ≤ ℓ`,
left intervals of length `ℓ` with bottom element `⟨T⟩` in `WeightNuTreeTamari ν w hw` correspond
bijectively to row indices `i : Fin n` (`0 ≤ i ≤ n - 1`) with `ℓ ≤ T.rowCount i.castSucc`. -/
noncomputable def leftIntervalEquivRowGe {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    { y : WeightNuTreeTamari ν w hw // IsWeightNuTreeLeftInterval ⟨T⟩ y ℓ } ≃
      { i : Fin n // ℓ ≤ T.rowCount i.castSucc } where
  toFun y :=
    let L := Classical.choose ((weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩ y.1 ℓ).mp y.2)
    ⟨L.rowIdx, (rowCount_addWeightHorizontalL T L).1⟩
  invFun i :=
    let L := Classical.choose (exists_horizontalL_of_rowCount_ge T hℓ i.1 i.2)
    ⟨⟨addWeightHorizontalL T L⟩, (weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩ _ ℓ).mpr ⟨L, rfl⟩⟩
  left_inv y := by
    dsimp only
    let L := Classical.choose ((weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩ y.1 ℓ).mp y.2)
    have hL : y.1.tree = addWeightHorizontalL T L :=
      Classical.choose_spec ((weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩ y.1 ℓ).mp y.2)
    let L' := Classical.choose
      (exists_horizontalL_of_rowCount_ge T hℓ L.rowIdx (rowCount_addWeightHorizontalL T L).1)
    have hL' : L'.rowIdx = L.rowIdx :=
      Classical.choose_spec
        (exists_horizontalL_of_rowCount_ge T hℓ L.rowIdx (rowCount_addWeightHorizontalL T L).1)
    exact Subtype.ext (WeightNuTreeTamari.ext
      ((congrArg (addWeightHorizontalL T) (horizontalL_unique_of_rowIdx T L' L hL')).trans
        hL.symm))
  right_inv i := by
    dsimp only
    let L := Classical.choose (exists_horizontalL_of_rowCount_ge T hℓ i.1 i.2)
    have hL : L.rowIdx = i.1 :=
      Classical.choose_spec (exists_horizontalL_of_rowCount_ge T hℓ i.1 i.2)
    let h_int : IsWeightNuTreeLeftInterval ⟨T⟩ ⟨addWeightHorizontalL T L⟩ ℓ :=
      (weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩ _ ℓ).mpr ⟨L, rfl⟩
    let L' := Classical.choose
      ((weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩ ⟨addWeightHorizontalL T L⟩ ℓ).mp h_int)
    have hL' : addWeightHorizontalL T L = addWeightHorizontalL T L' :=
      Classical.choose_spec
        ((weightNuTree_isLeftInterval_iff_horizontalL ⟨T⟩ ⟨addWeightHorizontalL T L⟩ ℓ).mp h_int)
    exact Subtype.ext ((horizontalL_rowIdx_eq_of_add_eq T L' L hL'.symm).trans hL)

/-- Proposition 5.5: for `1 ≤ ℓ`, the number of left
intervals of length `ℓ` with bottom element `⟨T⟩` in `WeightNuTreeTamari ν w hw` equals
`|{ i : Fin n | ℓ ≤ T.rowCount i.castSucc }|`. -/
theorem card_leftIntervals_bottom_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun y : WeightNuTreeTamari ν w hw ↦
        IsWeightNuTreeLeftInterval ⟨T⟩ y ℓ).card =
      (Finset.univ.filter fun i : Fin n ↦ ℓ ≤ T.rowCount i.castSucc).card := by
  have h1 := Fintype.card_subtype
    (fun y : WeightNuTreeTamari ν w hw ↦ IsWeightNuTreeLeftInterval ⟨T⟩ y ℓ)
  have h2 := Fintype.card_subtype (fun i : Fin n ↦ ℓ ≤ T.rowCount i.castSucc)
  rw [← h1, ← h2]
  exact Fintype.card_congr (leftIntervalEquivRowGe T hℓ)

end WeightHorizontalLSec

/-! ### Section 5.4: Vertical $L$-Configurations and Right-Interval Counting -/

section WeightVerticalLSec

/-- A vertical $L$-configuration of length `ℓ ≥ 1` in a $(\delta, \nu)$-tree
`T : WeightNuTree ν w hw`: top-left corner `p ∈ T.nodes` and `ℓ + 1` strictly top-to-bottom
right-hand nodes `q' 0, ..., q' ℓ ∈ T.nodes` in column `(q' 0).1 > p.1` with `(q' 0).2 = p.2`,
`rectFinset p (q' (Fin.last ℓ)) ⊆ weightFerrersFinset ν w`, and no other nodes of `T` in
`rectFinset p (q' (Fin.last ℓ))`. -/
@[ext]
structure WeightVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) (ℓ : ℕ) where
  /-- Length positivity `1 ≤ ℓ`. -/ pos : 1 ≤ ℓ
  /-- Top-left corner `p` of the bounding rectangle. -/ p : ℕ × ℕ
  /-- Right column sequence `q' 0, ..., q' ℓ` ordered strictly from top to bottom. -/
  q' : Fin (ℓ + 1) → ℕ × ℕ
  /-- `p` belongs to `T.nodes`. -/ p_mem : p ∈ T.nodes
  /-- Every `q' k` belongs to `T.nodes`. -/ q'_mem : ∀ k, q' k ∈ T.nodes
  /-- `q' 0` lies in the same row as `p`. -/ q'_zero_snd : (q' 0).2 = p.2
  /-- All `q' k` lie in the same column `(q' 0).1`. -/ q'_fst : ∀ k, (q' k).1 = (q' 0).1
  /-- `p` lies strictly left of `q' 0`. -/ p_fst_lt : p.1 < (q' 0).1
  /-- Vertical coordinates `(q' k).2` are strictly decreasing. -/
  strictAnti_snd : StrictAnti (fun k : Fin (ℓ + 1) ↦ (q' k).2)
  /-- The bounding rectangle is contained in `weightFerrersFinset ν w`. -/
  rect_subset : rectFinset p (q' (Fin.last ℓ)) ⊆ weightFerrersFinset ν w
  /-- `T.nodes` intersects `rectFinset p (q' (Fin.last ℓ))` in `{p, q' 0, ..., q' ℓ}`. -/
  inter_rect_eq : T.nodes ∩ rectFinset p (q' (Fin.last ℓ)) = insert p (Finset.univ.image q')

namespace WeightVerticalL

/-- Convert `L : WeightVerticalL T ℓ` to `NuTreeVerticalL T.toNuTree ℓ`. -/
@[expose] def toNuTreeVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) : NuTreeVerticalL T.toNuTree ℓ where
  pos := L.pos
  p := L.p
  q' := L.q'
  p_mem := L.p_mem
  q'_mem := L.q'_mem
  q'_zero_snd := L.q'_zero_snd
  q'_fst := L.q'_fst
  p_fst_lt := L.p_fst_lt
  strictAnti_snd := L.strictAnti_snd
  rect_subset := L.rect_subset.trans (weightFerrersFinset_subset_ferrersFinset ν w)
  inter_rect_eq := L.inter_rect_eq

/-- Every `L.q' k` of `L : WeightVerticalL T ℓ` is a relevant point of `weightFerrersFinset ν w`.
-/
theorem isRelevantPoint_q' {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) (k : Fin (ℓ + 1)) : IsRelevantPoint ν w (L.q' k) := by
  have hmem_rect : (L.p.1, (L.q' k).2) ∈ rectFinset L.p (L.q' (Fin.last ℓ)) :=
    (mem_rectFinset_nw (L.q'_fst _ ▸ L.p_fst_lt.le)
      (L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _))).mpr
      ⟨le_rfl, L.q'_fst _ ▸ L.p_fst_lt.le, L.strictAnti_snd.antitone (Fin.le_last k),
        L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le k)⟩
  rcases mem_weightFerrersFinset.mp (L.rect_subset hmem_rect) with ⟨hk2, hklo, _⟩
  exact (isRelevantPoint_iff ν w _).mpr
    ⟨mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset (L.q'_mem k)), fun _ ↦
      hklo.trans_lt (L.p_fst_lt.trans_eq (L.q'_fst k).symm)⟩

/-- `1 ≤ (L.q' 0).1` and `(L.q' 0).1 - 1 < NuPath.eastCount ν`. -/
theorem q'0_pos {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) : 1 ≤ (L.q' 0).1 ∧ (L.q' 0).1 - 1 < NuPath.eastCount ν := by
  have h := verticalL_q'0_pos L.toNuTreeVerticalL
  rwa [eastCount_checkNu hw] at h

/-- Reduced-column order index `i : Fin (NuPath.eastCount ν)` of the right column of
`L : WeightVerticalL T ℓ`. -/
def reducedColIdx {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) : Fin (NuPath.eastCount ν) :=
  (reducedColOrder ν w).symm ⟨(L.q' 0).1 - 1, L.q'0_pos.2⟩

@[simp] theorem reducedColOrder_reducedColIdx {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {T : WeightNuTree ν w hw} {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) :
    (reducedColOrder ν w L.reducedColIdx).1 + 1 = (L.q' 0).1 := by
  have hp := L.q'0_pos.1
  dsimp [reducedColIdx]; rw [Equiv.apply_symm_apply]; dsimp; omega

end WeightVerticalL

/-- The $(\delta, \nu)$-tree $T - L$ obtained by rotating down `q' 0, ..., q' (ℓ - 1)` of
`L : WeightVerticalL T ℓ` in order. -/
def subWeightVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) : WeightNuTree ν w hw :=
  (WeightNuTree.equivSubtypeNuTree hw).symm
    ⟨subNuTreeVerticalL T.toNuTree L.toNuTreeVerticalL, by
      intro u hu
      change u ∈ subNuTreeVerticalLNodes T.toNuTree L.toNuTreeVerticalL ℓ at hu
      rw [subNuTreeVerticalLNodes_def] at hu
      rcases mem_union.mp hu with hu1 | hu2
      · exact T.subset_weightFerrersFinset (mem_sdiff.mp hu1).1
      · rcases mem_image.mp hu2 with ⟨k, _, rfl⟩
        exact L.rect_subset ((mem_rectFinset_nw (L.q'_fst _ ▸ L.p_fst_lt.le)
          (L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _))).mpr
          ⟨le_rfl, L.q'_fst _ ▸ L.p_fst_lt.le,
            L.strictAnti_snd.antitone (Fin.le_last k.succ),
            L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le k.succ)⟩)⟩

/-- `toNuTree` of `subWeightVerticalL T L` equals `subNuTreeVerticalL T.toNuTree
L.toNuTreeVerticalL`. -/
@[simp] theorem toNuTree_subWeightVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) :
    (subWeightVerticalL T L).toNuTree =
      subNuTreeVerticalL T.toNuTree L.toNuTreeVerticalL :=
  WeightNuTree.toNuTree_equivSubtypeNuTree_symm hw _

/-- Reduced column counts of `subWeightVerticalL T L`: `L.reducedColIdx` strictly decreases by
`ℓ`, and every other reduced column is nondecreasing. -/
theorem reducedColCount_subWeightVerticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) :
    ℓ ≤ T.reducedColCount L.reducedColIdx ∧
      (subWeightVerticalL T L).reducedColCount L.reducedColIdx =
        T.reducedColCount L.reducedColIdx - ℓ ∧
      ∀ j : Fin (NuPath.eastCount ν), j ≠ L.reducedColIdx →
        T.reducedColCount j ≤ (subWeightVerticalL T L).reducedColCount j := by
  let S_del : Finset (ℕ × ℕ) :=
    (Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < ℓ).image L.q'
  have hS_del_sub : S_del ⊆ T.reducedColFinset L.reducedColIdx := by
    intro u hu; rcases mem_image.mp hu with ⟨k, _, rfl⟩
    exact (T.mem_reducedColFinset _ _).mpr ⟨L.q'_mem k,
      (L.q'_fst k).trans L.reducedColOrder_reducedColIdx.symm, L.isRelevantPoint_q' k⟩
  have hS_del_card : S_del.card = ℓ := by
    rw [card_image_of_injOn fun a _ b _ hab ↦
      L.strictAnti_snd.injective (congrArg Prod.snd hab)]
    have hflt : (Finset.univ.filter fun k : Fin (ℓ + 1) ↦ k.1 < ℓ) =
        Finset.univ.image Fin.castSucc := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hflt, card_image_of_injective _ (Fin.castSucc_injective ℓ), card_univ, Fintype.card_fin]
  have hlast_not : L.q' (Fin.last ℓ) ∉ S_del := fun hmem ↦ by
    rcases mem_image.mp hmem with ⟨k, hk, hkq⟩
    have h1 := congrArg Fin.val (L.strictAnti_snd.injective (congrArg Prod.snd hkq))
    have h2 : k.1 < ℓ := (mem_filter.mp hk).2
    have h3 : (Fin.last ℓ).1 = ℓ := rfl; omega
  have hcard_ge : ℓ + 1 ≤ (T.reducedColFinset L.reducedColIdx).card := by
    have hsub : insert (L.q' (Fin.last ℓ)) S_del ⊆ T.reducedColFinset L.reducedColIdx :=
      insert_subset_iff.mpr ⟨(T.mem_reducedColFinset _ _).mpr ⟨L.q'_mem _,
        (L.q'_fst _).trans L.reducedColOrder_reducedColIdx.symm, L.isRelevantPoint_q' _⟩,
        hS_del_sub⟩
    simpa [card_insert_of_notMem hlast_not, hS_del_card] using Finset.card_le_card hsub
  have hle : ℓ ≤ T.reducedColCount L.reducedColIdx := by
    have := T.card_reducedColFinset L.reducedColIdx; omega
  have hcol_eq : (subWeightVerticalL T L).reducedColFinset L.reducedColIdx =
      T.reducedColFinset L.reducedColIdx \ S_del := by
    ext u; simp only [WeightNuTree.mem_reducedColFinset, mem_sdiff]
    change u ∈ subNuTreeVerticalLNodes T.toNuTree L.toNuTreeVerticalL ℓ ∧ _ ↔ _
    rw [subNuTreeVerticalLNodes_def]
    constructor
    · rintro ⟨hu, hux, hrel⟩
      rcases mem_union.mp hu with h1 | h2
      · rcases mem_sdiff.mp h1 with ⟨huT, hun⟩
        exact ⟨⟨huT, hux, hrel⟩, fun hm ↦ hun hm⟩
      · rcases mem_image.mp h2 with ⟨k, _, rfl⟩
        dsimp at hux; rw [L.reducedColOrder_reducedColIdx] at hux
        exact absurd hux L.p_fst_lt.ne
    · rintro ⟨⟨huT, hux, hrel⟩, hun⟩
      exact ⟨mem_union_left _ (mem_sdiff.mpr ⟨huT, fun hm ↦ hun hm⟩), hux, hrel⟩
  have heq_card : (subWeightVerticalL T L).reducedColCount L.reducedColIdx =
      T.reducedColCount L.reducedColIdx - ℓ := by
    have c1 := T.card_reducedColFinset L.reducedColIdx
    have c2 := (subWeightVerticalL T L).card_reducedColFinset L.reducedColIdx
    rw [hcol_eq, card_sdiff_of_subset hS_del_sub, hS_del_card] at c2; omega
  refine ⟨hle, heq_card, fun j hj ↦ ?_⟩
  have hsub : T.reducedColFinset j ⊆ (subWeightVerticalL T L).reducedColFinset j := by
    intro u hu; rw [WeightNuTree.mem_reducedColFinset] at hu ⊢
    refine ⟨?_, hu.2⟩
    change u ∈ subNuTreeVerticalLNodes T.toNuTree L.toNuTreeVerticalL ℓ
    rw [subNuTreeVerticalLNodes_def]
    refine mem_union_left _ (mem_sdiff.mpr ⟨hu.1, fun hmem ↦ ?_⟩)
    rcases mem_image.mp hmem with ⟨k, _, rfl⟩
    have hfst := (hu.2.1.symm.trans (L.q'_fst k)).trans L.reducedColOrder_reducedColIdx.symm
    exact hj ((reducedColOrder ν w).injective (Fin.ext (by omega)))
  have c1 := T.card_reducedColFinset j
  have c2 := (subWeightVerticalL T L).card_reducedColFinset j
  have := Finset.card_le_card hsub; omega

/-- Lemma 5.14: `[x, y]` is a right interval of length `ℓ` in
`WeightNuTreeTamari ν w hw` iff `x.tree = subWeightVerticalL y.tree L` for some
`L : WeightVerticalL y.tree ℓ`. -/
theorem weightNuTree_isRightInterval_iff_verticalL {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (x y : WeightNuTreeTamari ν w hw) (ℓ : ℕ) :
    IsWeightNuTreeRightInterval x y ℓ ↔
      ∃ L : WeightVerticalL y.tree ℓ, x.tree = subWeightVerticalL y.tree L := by
  rw [isWeightNuTreeRightInterval_iff, isNuTreeRightInterval_iff_verticalL]
  constructor
  · rintro ⟨L, hx⟩
    have hbl_mem : (L.p.1, (L.q' (Fin.last ℓ)).2) ∈ x.tree.nodes := by
      rw [← WeightNuTree.nodes_toNuTree]
      change (L.p.1, (L.q' (Fin.last ℓ)).2) ∈
        (⟨x.tree.toNuTree⟩ : NuTreeTamari (checkNu ν w)).tree.nodes
      rw [hx]
      change (L.p.1, (L.q' (Fin.last ℓ)).2) ∈ subNuTreeVerticalLNodes y.tree.toNuTree L ℓ
      rw [subNuTreeVerticalLNodes_def]
      refine mem_union_right _ (mem_image.mpr ⟨⟨ℓ - 1, Nat.sub_lt L.pos Nat.one_pos⟩,
        mem_filter.mpr ⟨mem_univ _, Nat.sub_lt L.pos Nat.one_pos⟩, ?_⟩)
      have hpos := L.pos
      exact Prod.ext rfl (congrArg (fun idx ↦ (L.q' idx).2) (Fin.ext (by simp; omega)))
    have hbl_wf := mem_weightFerrersFinset.mp (x.tree.mem_weightFerrersFinset hbl_mem)
    have hrect_sub : rectFinset L.p (L.q' (Fin.last ℓ)) ⊆ weightFerrersFinset ν w := fun u hu ↦ by
      have hu_fer := Combinatorics.mem_ferrersFinset.mp (L.rect_subset hu)
      rcases (mem_rectFinset_nw (L.q'_fst _ ▸ L.p_fst_lt.le)
        (L.q'_zero_snd ▸ L.strictAnti_snd.antitone (Fin.zero_le _))).mp hu with
        ⟨hux1, _, huy1, _⟩
      rcases (isWeightFerrersPoint_iff ν w _).mp hbl_wf with ⟨_, hlo, _⟩
      refine mem_weightFerrersFinset.mpr ⟨hu_fer.1, ?_, hu_fer.2⟩
      exact (antitone_leftProfile ν w (Fin.mk_le_mk.mpr huy1)).trans (hlo.trans hux1)
    let L' : WeightVerticalL y.tree ℓ :=
      { pos := L.pos, p := L.p, q' := L.q', p_mem := L.p_mem, q'_mem := L.q'_mem,
        q'_zero_snd := L.q'_zero_snd, q'_fst := L.q'_fst, p_fst_lt := L.p_fst_lt,
        strictAnti_snd := L.strictAnti_snd, rect_subset := hrect_sub,
        inter_rect_eq := L.inter_rect_eq }
    refine ⟨L', WeightNuTree.toNuTree_injective hw ?_⟩
    rw [toNuTree_subWeightVerticalL]; exact hx
  · rintro ⟨L, hx⟩
    exact ⟨L.toNuTreeVerticalL, by rw [← toNuTree_subWeightVerticalL, hx]⟩

private lemma verticalL_reducedColIdx_eq_of_sub_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L₁ L₂ : WeightVerticalL T ℓ)
    (heq : subWeightVerticalL T L₁ = subWeightVerticalL T L₂) :
    L₁.reducedColIdx = L₂.reducedColIdx := by
  obtain ⟨hge1, hrc1, _⟩ := reducedColCount_subWeightVerticalL T L₁
  obtain ⟨_, _, hrc2⟩ := reducedColCount_subWeightVerticalL T L₂
  have hpos := L₁.pos
  have hlt : (subWeightVerticalL T L₂).reducedColCount L₁.reducedColIdx <
      T.reducedColCount L₁.reducedColIdx := by
    rw [← heq, hrc1]; omega
  by_contra hne
  exact (hlt.not_ge (hrc2 L₁.reducedColIdx hne))

private lemma verticalL_q'_topmost {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L : WeightVerticalL T ℓ) {u : ℕ × ℕ} (hu : u ∈ T.nodes)
    (hux : u.1 = (L.q' 0).1) : u.2 ≤ (L.q' 0).2 := by
  by_contra hlt; push Not at hlt
  exact incompatible_of_lt_check T.toNuTree L.p_mem hu (hux ▸ L.p_fst_lt) (L.q'_zero_snd ▸ hlt)
    (Combinatorics.mem_ferrersFinset.mp (T.toNuTree.mem_ferrersFinset
      (by rw [hux, ← L.q'_zero_snd]; exact L.q'_mem 0)))

/-- A `WeightVerticalL T ℓ` is uniquely determined by its reduced column index `L.reducedColIdx`.
-/
theorem verticalL_unique_of_reducedColIdx {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ}
    (L₁ L₂ : WeightVerticalL T ℓ) (hcol : L₁.reducedColIdx = L₂.reducedColIdx) : L₁ = L₂ := by
  have hq0x : (L₁.q' 0).1 = (L₂.q' 0).1 :=
    L₁.reducedColOrder_reducedColIdx.symm.trans
      (congrArg (fun j ↦ (reducedColOrder ν w j).1 + 1) hcol |>.trans
        L₂.reducedColOrder_reducedColIdx)
  have hq_eq : L₁.q' = L₂.q' := by
    suffices h : ∀ (k : ℕ) (hk : k < ℓ + 1),
        L₁.q' ⟨k, hk⟩ = L₂.q' ⟨k, hk⟩ from funext fun k ↦ h k.1 k.isLt
    intro k hk; induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hx_eq : (L₁.q' ⟨k, hk⟩).1 = (L₂.q' ⟨k, hk⟩).1 :=
        (L₁.q'_fst _).trans (hq0x.trans (L₂.q'_fst _).symm)
      suffices hy : (L₁.q' ⟨k, hk⟩).2 = (L₂.q' ⟨k, hk⟩).2 from Prod.ext hx_eq hy
      have hge12 : (L₂.q' ⟨k, hk⟩).2 ≤ (L₁.q' ⟨k, hk⟩).2 := by
        rcases k with _ | k'
        · exact verticalL_q'_topmost T L₁ (L₂.q'_mem 0) hq0x.symm
        · by_contra hlt; push Not at hlt
          have hhi : (L₂.q' ⟨k' + 1, hk⟩).2 ≤ (L₁.q' 0).2 :=
            verticalL_q'_topmost T L₁ (L₂.q'_mem _) ((L₂.q'_fst _).trans hq0x.symm)
          have hmem : L₂.q' ⟨k' + 1, hk⟩ ∈ T.nodes ∩ rectFinset L₁.p (L₁.q' (Fin.last ℓ)) :=
            mem_inter.mpr ⟨L₂.q'_mem _, (mem_rectFinset_nw
              (L₁.q'_fst (Fin.last ℓ) ▸ L₁.p_fst_lt.le)
              (L₁.q'_zero_snd ▸ L₁.strictAnti_snd.antitone (Fin.zero_le (Fin.last ℓ)))).mpr
              ⟨by rw [L₂.q'_fst, ← hq0x]; exact L₁.p_fst_lt.le,
                by rw [L₁.q'_fst, L₂.q'_fst, hq0x],
                (L₁.strictAnti_snd.antitone (Fin.le_last _)).trans hlt.le,
                L₁.q'_zero_snd ▸ hhi⟩⟩
          rw [L₁.inter_rect_eq, mem_insert, mem_image] at hmem
          rcases hmem with hp | ⟨j, _, hj⟩
          · have := congrArg Prod.fst hp; rw [L₂.q'_fst, ← hq0x] at this
            exact L₁.p_fst_lt.ne' this
          · have hjy : (L₁.q' ⟨k' + 1, hk⟩).2 < (L₁.q' j).2 := (congrArg Prod.snd hj) ▸ hlt
            have hj_lt : j.1 < k' + 1 := L₁.strictAnti_snd.lt_iff_gt.mp hjy
            have hih := ih j.1 hj_lt (by omega)
            have h2_gt : (L₂.q' ⟨k' + 1, hk⟩).2 < (L₂.q' ⟨j.1, by omega⟩).2 :=
              L₂.strictAnti_snd (Fin.lt_def.mpr hj_lt)
            rw [← hih, hj] at h2_gt; exact lt_irrefl _ h2_gt
      have hge21 : (L₁.q' ⟨k, hk⟩).2 ≤ (L₂.q' ⟨k, hk⟩).2 := by
        rcases k with _ | k'
        · exact verticalL_q'_topmost T L₂ (L₁.q'_mem 0) hq0x
        · by_contra hlt; push Not at hlt
          have hhi : (L₁.q' ⟨k' + 1, hk⟩).2 ≤ (L₂.q' 0).2 :=
            verticalL_q'_topmost T L₂ (L₁.q'_mem _) ((L₁.q'_fst _).trans hq0x)
          have hmem : L₁.q' ⟨k' + 1, hk⟩ ∈ T.nodes ∩ rectFinset L₂.p (L₂.q' (Fin.last ℓ)) :=
            mem_inter.mpr ⟨L₁.q'_mem _, (mem_rectFinset_nw
              (L₂.q'_fst (Fin.last ℓ) ▸ L₂.p_fst_lt.le)
              (L₂.q'_zero_snd ▸ L₂.strictAnti_snd.antitone (Fin.zero_le (Fin.last ℓ)))).mpr
              ⟨by rw [L₁.q'_fst, hq0x]; exact L₂.p_fst_lt.le,
                by rw [L₂.q'_fst, L₁.q'_fst, hq0x],
                (L₂.strictAnti_snd.antitone (Fin.le_last _)).trans hlt.le,
                L₂.q'_zero_snd ▸ hhi⟩⟩
          rw [L₂.inter_rect_eq, mem_insert, mem_image] at hmem
          rcases hmem with hp | ⟨j, _, hj⟩
          · have := congrArg Prod.fst hp; rw [L₁.q'_fst, hq0x] at this
            exact L₂.p_fst_lt.ne' this
          · have hjy : (L₂.q' ⟨k' + 1, hk⟩).2 < (L₂.q' j).2 := (congrArg Prod.snd hj) ▸ hlt
            have hj_lt : j.1 < k' + 1 := L₂.strictAnti_snd.lt_iff_gt.mp hjy
            have hih := ih j.1 hj_lt (by omega)
            have h1_gt : (L₁.q' ⟨k' + 1, hk⟩).2 < (L₁.q' ⟨j.1, by omega⟩).2 :=
              L₁.strictAnti_snd (Fin.lt_def.mpr hj_lt)
            rw [hih, hj] at h1_gt; exact lt_irrefl _ h1_gt
      exact le_antisymm hge21 hge12
  have hp_eq : L₁.p = L₂.p := by
    have hpy : L₁.p.2 = L₂.p.2 :=
      L₁.q'_zero_snd.symm.trans (congrArg (fun q ↦ (q 0).2) hq_eq |>.trans L₂.q'_zero_snd)
    suffices hpx : L₁.p.1 = L₂.p.1 from Prod.ext hpx hpy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : L₂.p ∈ T.nodes ∩ rectFinset L₁.p (L₁.q' (Fin.last ℓ)) :=
        mem_inter.mpr ⟨L₂.p_mem, (mem_rectFinset_nw
          (L₁.q'_fst _ ▸ L₁.p_fst_lt.le)
          (L₁.q'_zero_snd ▸ L₁.strictAnti_snd.antitone (Fin.zero_le _))).mpr
          ⟨hlt.le, L₁.q'_fst _ ▸ (hq0x ▸ L₂.p_fst_lt.le),
            by rw [← hpy, ← L₁.q'_zero_snd]; exact L₁.strictAnti_snd.antitone (Fin.zero_le _),
            hpy.symm.le⟩⟩
      rw [L₁.inter_rect_eq, mem_insert, mem_image] at hmem
      rcases hmem with hp | ⟨j, _, hj⟩
      · exact hlt.ne (congrArg Prod.fst hp).symm
      · have := congrArg Prod.fst hj; rw [L₁.q'_fst, hq0x] at this; have := L₂.p_fst_lt; omega
    · have hmem : L₁.p ∈ T.nodes ∩ rectFinset L₂.p (L₂.q' (Fin.last ℓ)) :=
        mem_inter.mpr ⟨L₁.p_mem, (mem_rectFinset_nw
          (L₂.q'_fst _ ▸ L₂.p_fst_lt.le)
          (L₂.q'_zero_snd ▸ L₂.strictAnti_snd.antitone (Fin.zero_le _))).mpr
          ⟨hlt.le, L₂.q'_fst _ ▸ (hq0x.symm ▸ L₁.p_fst_lt.le),
            by rw [hpy, ← L₂.q'_zero_snd]; exact L₂.strictAnti_snd.antitone (Fin.zero_le _),
            hpy.le⟩⟩
      rw [L₂.inter_rect_eq, mem_insert, mem_image] at hmem
      rcases hmem with hp | ⟨j, _, hj⟩
      · exact hlt.ne (congrArg Prod.fst hp).symm
      · have := congrArg Prod.fst hj; rw [L₂.q'_fst, ← hq0x] at this; have := L₁.p_fst_lt; omega
  exact WeightVerticalL.ext hp_eq hq_eq

/-- Injectivity of `subWeightVerticalL T` in `L : WeightVerticalL T ℓ`. -/
theorem subWeightVerticalL_inj {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ} :
    Function.Injective (subWeightVerticalL T (ℓ := ℓ)) :=
  fun _ _ heq ↦ verticalL_unique_of_reducedColIdx T _ _
    (verticalL_reducedColIdx_eq_of_sub_eq T _ _ heq)

/-- Existence of a vertical $L$-configuration `L : WeightVerticalL T ℓ` in reduced column
`i : Fin (NuPath.eastCount ν)` whenever `1 ≤ ℓ` and `ℓ ≤ T.reducedColCount i`. -/
theorem exists_verticalL_of_reducedColCount_ge {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (i : Fin (NuPath.eastCount ν)) (hi : ℓ ≤ T.reducedColCount i) :
    ∃ L : WeightVerticalL T ℓ, L.reducedColIdx = i := by
  let xCol : ℕ := (reducedColOrder ν w i).1 + 1
  let ys : Finset ℕ := (T.reducedColFinset i).image Prod.snd
  have hys_card : ℓ + 1 ≤ ys.card := by
    have hinj : Set.InjOn Prod.snd (T.reducedColFinset i : Set (ℕ × ℕ)) := fun p hp q hq h ↦ by
      rw [mem_coe, WeightNuTree.mem_reducedColFinset] at hp hq
      exact Prod.ext (hp.2.1.trans hq.2.1.symm) h
    rw [card_image_of_injOn hinj, T.card_reducedColFinset]; omega
  let emb : Fin ys.card ↪o ℕ := ys.orderEmbOfFin rfl
  have hemb_range : Set.range emb = (ys : Set ℕ) := Finset.range_orderEmbOfFin ys rfl
  let q' : Fin (ℓ + 1) → ℕ × ℕ := fun k ↦ (xCol, emb ⟨ys.card - 1 - k.1, by omega⟩)
  have hq'_mem : ∀ k, q' k ∈ T.nodes := fun k ↦ by
    have hmem := ys.orderEmbOfFin_mem rfl ⟨ys.card - 1 - k.1, by omega⟩
    rcases mem_image.mp hmem with ⟨u, hu, huy⟩
    rw [WeightNuTree.mem_reducedColFinset] at hu
    exact (Prod.ext hu.2.1 huy : u = q' k) ▸ hu.1
  have hq'_rel : ∀ k, IsRelevantPoint ν w (q' k) := fun k ↦ by
    have hmem := ys.orderEmbOfFin_mem rfl ⟨ys.card - 1 - k.1, by omega⟩
    rcases mem_image.mp hmem with ⟨u, hu, huy⟩
    rw [WeightNuTree.mem_reducedColFinset] at hu
    exact (Prod.ext hu.2.1 huy : u = q' k) ▸ hu.2.2
  have hq'_fst : ∀ k, (q' k).1 = (q' 0).1 := fun _ ↦ rfl
  have hq'_anti : StrictAnti (fun k : Fin (ℓ + 1) ↦ (q' k).2) := fun k₁ k₂ hk ↦
    emb.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have hq'_topmost : ∀ u ∈ T.nodes, u.1 = xCol → (q' (Fin.last ℓ)).2 ≤ u.2 →
      ∃ k, u = q' k := fun u hu hux huy ↦ by
    rcases (isRelevantPoint_iff ν w _).mp (hq'_rel (Fin.last ℓ)) with ⟨hwf_l, hrel_l⟩
    have hu_wf := mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hu)
    have hrel_u : IsRelevantPoint ν w u := (isRelevantPoint_iff ν w u).mpr ⟨hu_wf, fun hu2 ↦ by
      have hl2 := ((isWeightFerrersPoint_iff ν w _).mp hwf_l).1
      have hle : leftProfile ν w ⟨u.2, Nat.lt_succ_of_le hu2⟩ ≤
          leftProfile ν w ⟨(q' (Fin.last ℓ)).2, Nat.lt_succ_of_le hl2⟩ :=
        antitone_leftProfile ν w (Fin.mk_le_mk.mpr huy)
      exact hle.trans_lt (hux ▸ hrel_l hl2)⟩
    have hu_ys : u.2 ∈ ys :=
      mem_image.mpr ⟨u, (T.mem_reducedColFinset i u).mpr ⟨hu, hux, hrel_u⟩, rfl⟩
    obtain ⟨idx, hidx⟩ := Set.mem_range.mp (hemb_range.symm ▸ (mem_coe.mpr hu_ys))
    have hge_idx : ys.card - 1 - ℓ ≤ idx.1 := by
      have : emb ⟨ys.card - 1 - ℓ, by omega⟩ ≤ emb idx := by rwa [hidx]
      exact Fin.le_def.mp (emb.le_iff_le.mp this)
    refine ⟨⟨ys.card - 1 - idx.1, by omega⟩, Prod.ext hux ?_⟩
    dsimp [q']; rw [← hidx]; congr 1; exact Fin.ext (by dsimp; omega)
  have hno_above : ∀ u ∈ T.nodes, u.1 = xCol → u.2 ≤ (q' 0).2 := fun u hu hux ↦ by
    by_contra hlt; push Not at hlt
    have hle_last : (q' (Fin.last ℓ)).2 ≤ u.2 :=
      (hq'_anti.antitone (Fin.zero_le (Fin.last ℓ))).trans hlt.le
    obtain ⟨k, rfl⟩ := hq'_topmost u hu hux hle_last
    have := hq'_anti.antitone (Fin.zero_le k); omega
  let ql_y : Fin (n + 1) :=
    ⟨(q' (Fin.last ℓ)).2, Nat.lt_succ_of_le (T.toNuTree.snd_le (hq'_mem (Fin.last ℓ)))⟩
  let x0 : ℕ := leftProfile ν w ql_y
  have hx0_lt : x0 < xCol :=
    ((isRelevantPoint_iff ν w _).mp (hq'_rel (Fin.last ℓ))).2
      (T.toNuTree.snd_le (hq'_mem (Fin.last ℓ)))
  have hq0_y : (q' 0).2 ≤ n := T.toNuTree.snd_le (hq'_mem 0)
  have hle_y0 : ql_y ≤ ⟨(q' 0).2, Nat.lt_succ_of_le hq0_y⟩ :=
    Fin.mk_le_mk.mpr (hq'_anti.antitone (Fin.zero_le _))
  have hcand_ne : (T.nodes.filter fun u ↦ u.2 = (q' 0).2 ∧ x0 ≤ u.1 ∧ u.1 < xCol).Nonempty := by
    let sAbove : Finset (ℕ × ℕ) :=
      T.nodes.filter fun z ↦ x0 < z.1 ∧ z.1 < xCol ∧ (q' 0).2 < z.2
    let xStar : ℕ :=
      if hs : sAbove.Nonempty then (sAbove.image Prod.fst).max' (hs.image _) else x0
    have hxStar_ge : x0 ≤ xStar := by
      by_cases hs : sAbove.Nonempty
      · simp only [xStar, hs, ↓reduceDIte]
        obtain ⟨w0, hw0, hwx⟩ := mem_image.mp ((sAbove.image Prod.fst).max'_mem (hs.image _))
        exact hwx ▸ (mem_filter.mp hw0).2.1.le
      · simp only [xStar, hs, ↓reduceDIte]; exact le_rfl
    have hxStar_lt : xStar < xCol := by
      by_cases hs : sAbove.Nonempty
      · simp only [xStar, hs, ↓reduceDIte]
        obtain ⟨w0, hw0, hwx⟩ := mem_image.mp ((sAbove.image Prod.fst).max'_mem (hs.image _))
        exact hwx ▸ (mem_filter.mp hw0).2.2.1
      · simp only [xStar, hs, ↓reduceDIte]; exact hx0_lt
    have hq0_wf := (isWeightFerrersPoint_iff ν w _).mp
      (mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset (hq'_mem 0)))
    have hxStar_wf : (xStar, (q' 0).2) ∈ weightFerrersFinset ν w :=
      mem_weightFerrersFinset.mpr ⟨hq0_y,
        (antitone_leftProfile ν w hle_y0).trans hxStar_ge, hxStar_lt.le.trans hq0_wf.2.2⟩
    have hxStar_mem : (xStar, (q' 0).2) ∈ T.nodes := by
      by_contra hnot
      obtain ⟨z, hz, hincomp⟩ := T.isMaximal.exists_incompatible_of_notMem hxStar_wf hnot
      rcases (nuIncompatible_iff_corners (T.toNuTree.mem_ferrersFinset hz)
        (weightFerrersFinset_subset_ferrersFinset ν w hxStar_wf)).mp hincomp.symm with
        ⟨hord, hbr⟩
      rcases hord with ⟨hzx, hzy⟩ | ⟨hzx, hzy⟩
      · change z.1 < xStar at hzx; change z.2 < (q' 0).2 at hzy
        by_cases hs : sAbove.Nonempty
        · obtain ⟨w0, hw0, hwx⟩ := mem_image.mp ((sAbove.image Prod.fst).max'_mem (hs.image _))
          have hw0_f := mem_filter.mp hw0
          have hw0_x : w0.1 = xStar := by simp only [xStar, hs, ↓reduceDIte]; exact hwx
          rw [max_eq_right hzx.le, min_eq_left hzy.le] at hbr
          exact incompatible_of_lt_check T.toNuTree hz hw0_f.1 (hw0_x.symm ▸ hzx)
            (hzy.trans hw0_f.2.2.2) (hw0_x.symm ▸ hbr)
        · have hx_eq : xStar = x0 := by simp only [xStar, hs, ↓reduceDIte]
          rw [hx_eq] at hzx
          rcases le_or_gt z.2 ql_y.1 with hz_le | hz_gt
          · have hz_wf := (isWeightFerrersPoint_iff ν w _).mp
              (mem_weightFerrersFinset.mp (T.mem_weightFerrersFinset hz))
            have hle_lp : x0 ≤ z.1 :=
              (antitone_leftProfile ν w (Fin.mk_le_mk.mpr hz_le)).trans hz_wf.2.1
            omega
          · have hbr_fer : IsFerrersPoint (checkNu ν w) (xCol, z.2) :=
              (Combinatorics.mem_ferrersFinset.mp
                (T.toNuTree.mem_ferrersFinset (hq'_mem (Fin.last ℓ)))).mono_up
                hz_gt.le (hzy.le.trans hq0_y)
            exact incompatible_of_lt_check T.toNuTree hz (hq'_mem 0)
              (hzx.trans hx0_lt) hzy hbr_fer
      · change xStar < z.1 at hzx; change (q' 0).2 < z.2 at hzy
        rw [max_eq_left hzx.le, min_eq_right hzy.le] at hbr
        rcases lt_trichotomy z.1 xCol with hzx_lt | hzx_eq | hzx_gt
        · have hz_ab : z ∈ sAbove := mem_filter.mpr ⟨hz, hxStar_ge.trans_lt hzx, hzx_lt, hzy⟩
          have hs : sAbove.Nonempty := ⟨z, hz_ab⟩
          have hmax : z.1 ≤ xStar := by
            simp only [xStar, hs, ↓reduceDIte]
            exact (sAbove.image Prod.fst).le_max' z.1 (mem_image.mpr ⟨z, hz_ab, rfl⟩)
          omega
        · have := hno_above z hz hzx_eq; omega
        · exact incompatible_of_lt_check T.toNuTree (hq'_mem 0) hz hzx_gt hzy hbr
    exact ⟨(xStar, (q' 0).2), mem_filter.mpr ⟨hxStar_mem, rfl, hxStar_ge, hxStar_lt⟩⟩
  let cand : Finset (ℕ × ℕ) :=
    T.nodes.filter fun u ↦ u.2 = (q' 0).2 ∧ x0 ≤ u.1 ∧ u.1 < xCol
  let xs_l : Finset ℕ := cand.image Prod.fst
  have hxs_ne : xs_l.Nonempty := hcand_ne.image Prod.fst
  let px : ℕ := xs_l.max' hxs_ne
  obtain ⟨p, hp_cand, hp_fst⟩ := mem_image.mp (xs_l.max'_mem hxs_ne)
  rw [mem_filter] at hp_cand
  have hp_mem : p ∈ T.nodes := hp_cand.1
  have hq0_snd : (q' 0).2 = p.2 := hp_cand.2.1.symm
  have hp_x0 : x0 ≤ p.1 := hp_fst ▸ hp_cand.2.2.1
  have hp_lt : p.1 < (q' 0).1 := hp_fst ▸ hp_cand.2.2.2
  have hp_max : ∀ u ∈ T.nodes, u.2 = p.2 → u.1 < xCol → u.1 ≤ p.1 := fun u hu huy hux ↦ by
    by_cases hu0 : x0 ≤ u.1
    · exact hp_fst ▸ xs_l.le_max' u.1
        (mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, huy.trans hq0_snd.symm, hu0, hux⟩, rfl⟩)
    · omega
  have hrect_sub : rectFinset p (q' (Fin.last ℓ)) ⊆ weightFerrersFinset ν w := fun u hu ↦ by
    rcases (mem_rectFinset_nw (hq'_fst _ ▸ hp_lt.le)
      (hq0_snd ▸ hq'_anti.antitone (Fin.zero_le _))).mp hu with ⟨hux1, hux2, huy1, huy2⟩
    have hql_fer := Combinatorics.mem_ferrersFinset.mp
      (T.toNuTree.mem_ferrersFinset (hq'_mem (Fin.last ℓ)))
    have hp_fer := Combinatorics.mem_ferrersFinset.mp (T.toNuTree.mem_ferrersFinset hp_mem)
    refine mem_weightFerrersFinset.mpr ⟨huy2.trans hp_fer.1, ?_, ?_⟩
    · exact (antitone_leftProfile ν w (Fin.mk_le_mk.mpr huy1)).trans (hp_x0.trans hux1)
    · have := hql_fer.mono hux2 huy1 (huy2.trans hp_fer.1); exact this.2
  have hrect : T.nodes ∩ rectFinset p (q' (Fin.last ℓ)) = insert p (Finset.univ.image q') := by
    refine Subset.antisymm (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rcases mem_inter.mp hu with ⟨huT, hur⟩
      rcases (mem_rectFinset_nw (hq'_fst _ ▸ hp_lt.le)
        (hq0_snd ▸ hq'_anti.antitone (Fin.zero_le _))).mp hur with ⟨hux1, hux2, huy1, huy2⟩
      change u.1 ≤ xCol at hux2
      by_cases hu_xcol : u.1 = xCol
      · obtain ⟨k, rfl⟩ := hq'_topmost u huT hu_xcol huy1
        exact mem_insert_of_mem (mem_image.mpr ⟨k, mem_univ _, rfl⟩)
      · by_cases hu_yp : u.2 = p.2
        · exact mem_insert.mpr (Or.inl (Prod.ext (le_antisymm (hp_max u huT hu_yp (by omega)) hux1)
            hu_yp))
        · have hfer : IsFerrersPoint (checkNu ν w) ((q' 0).1, u.2) :=
            (Combinatorics.mem_ferrersFinset.mp
              (T.toNuTree.mem_ferrersFinset (hq'_mem (Fin.last ℓ)))).mono_up
              huy1 (huy2.trans (T.toNuTree.snd_le hp_mem))
          exact (incompatible_of_lt_check T.toNuTree huT (hq'_mem 0)
            (by dsimp [q']; omega) (by rw [hq0_snd]; omega) hfer).elim
    · simp only [mem_insert, mem_image, mem_univ, true_and] at hu
      rcases hu with rfl | ⟨k, rfl⟩
      · exact mem_inter.mpr ⟨hp_mem, left_mem_rectFinset _ _⟩
      · exact mem_inter.mpr ⟨hq'_mem k, (mem_rectFinset_nw (hq'_fst _ ▸ hp_lt.le)
          (hq0_snd ▸ hq'_anti.antitone (Fin.zero_le _))).mpr
          ⟨hq'_fst k ▸ hp_lt.le, (hq'_fst k).trans_le (hq'_fst _).symm.le,
            hq'_anti.antitone (Fin.le_last k), hq0_snd ▸ hq'_anti.antitone (Fin.zero_le k)⟩⟩
  refine ⟨⟨hℓ, p, q', hp_mem, hq'_mem, hq0_snd, hq'_fst, hp_lt, hq'_anti, hrect_sub, hrect⟩, ?_⟩
  ext1; dsimp [WeightVerticalL.reducedColIdx]
  have hsub : (⟨(q' 0).1 - 1, by dsimp [q', xCol]; omega⟩ : Fin (NuPath.eastCount ν)) =
      reducedColOrder ν w i :=
    Fin.ext (by simp [q', xCol])
  exact congrArg Fin.val ((congrArg (reducedColOrder ν w).symm hsub).trans
    (Equiv.symm_apply_apply _ i))

/-- Bijection (Proposition 5.15, ): for `1 ≤ ℓ`,
right intervals of length `ℓ` with top element `⟨T⟩` in `WeightNuTreeTamari ν w hw` correspond
bijectively to reduced-column indices `i : Fin (NuPath.eastCount ν)` with
`ℓ ≤ T.reducedColCount i`. -/
noncomputable def rightIntervalEquivReducedColGe {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    { x : WeightNuTreeTamari ν w hw // IsWeightNuTreeRightInterval x ⟨T⟩ ℓ } ≃
      { i : Fin (NuPath.eastCount ν) // ℓ ≤ T.reducedColCount i } where
  toFun x :=
    let L := Classical.choose ((weightNuTree_isRightInterval_iff_verticalL x.1 ⟨T⟩ ℓ).mp x.2)
    ⟨L.reducedColIdx, (reducedColCount_subWeightVerticalL T L).1⟩
  invFun i :=
    let L := Classical.choose (exists_verticalL_of_reducedColCount_ge T hℓ i.1 i.2)
    ⟨⟨subWeightVerticalL T L⟩, (weightNuTree_isRightInterval_iff_verticalL _ ⟨T⟩ ℓ).mpr ⟨L, rfl⟩⟩
  left_inv x := by
    dsimp only
    let L := Classical.choose ((weightNuTree_isRightInterval_iff_verticalL x.1 ⟨T⟩ ℓ).mp x.2)
    have hL : x.1.tree = subWeightVerticalL T L :=
      Classical.choose_spec ((weightNuTree_isRightInterval_iff_verticalL x.1 ⟨T⟩ ℓ).mp x.2)
    let L' := Classical.choose
      (exists_verticalL_of_reducedColCount_ge T hℓ L.reducedColIdx
        (reducedColCount_subWeightVerticalL T L).1)
    have hL' : L'.reducedColIdx = L.reducedColIdx :=
      Classical.choose_spec
        (exists_verticalL_of_reducedColCount_ge T hℓ L.reducedColIdx
          (reducedColCount_subWeightVerticalL T L).1)
    exact Subtype.ext (WeightNuTreeTamari.ext
      ((congrArg (subWeightVerticalL T) (verticalL_unique_of_reducedColIdx T L' L hL')).trans
        hL.symm))
  right_inv i := by
    dsimp only
    let L := Classical.choose (exists_verticalL_of_reducedColCount_ge T hℓ i.1 i.2)
    have hL : L.reducedColIdx = i.1 :=
      Classical.choose_spec (exists_verticalL_of_reducedColCount_ge T hℓ i.1 i.2)
    let h_int : IsWeightNuTreeRightInterval ⟨subWeightVerticalL T L⟩ ⟨T⟩ ℓ :=
      (weightNuTree_isRightInterval_iff_verticalL _ ⟨T⟩ ℓ).mpr ⟨L, rfl⟩
    let L' := Classical.choose
      ((weightNuTree_isRightInterval_iff_verticalL ⟨subWeightVerticalL T L⟩ ⟨T⟩ ℓ).mp h_int)
    have hL' : subWeightVerticalL T L = subWeightVerticalL T L' :=
      Classical.choose_spec
        ((weightNuTree_isRightInterval_iff_verticalL ⟨subWeightVerticalL T L⟩ ⟨T⟩ ℓ).mp h_int)
    exact Subtype.ext ((verticalL_reducedColIdx_eq_of_sub_eq T L' L hL'.symm).trans hL)

/-- Proposition 5.15: for `1 ≤ ℓ`, the number of right
intervals of length `ℓ` with top element `⟨T⟩` in `WeightNuTreeTamari ν w hw` equals
`|{ i : Fin (NuPath.eastCount ν) | ℓ ≤ T.reducedColCount i }|`. -/
theorem card_rightIntervals_top_eq {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} (T : WeightNuTree ν w hw) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Finset.univ.filter fun x : WeightNuTreeTamari ν w hw ↦
        IsWeightNuTreeRightInterval x ⟨T⟩ ℓ).card =
      (Finset.univ.filter fun i : Fin (NuPath.eastCount ν) ↦ ℓ ≤ T.reducedColCount i).card := by
  have h1 := Fintype.card_subtype
    (fun x : WeightNuTreeTamari ν w hw ↦ IsWeightNuTreeRightInterval x ⟨T⟩ ℓ)
  have h2 := Fintype.card_subtype
    (fun i : Fin (NuPath.eastCount ν) ↦ ℓ ≤ T.reducedColCount i)
  rw [← h1, ← h2]
  exact Fintype.card_congr (rightIntervalEquivReducedColGe T hℓ)

end WeightVerticalLSec

end Papers.arxiv_2305_02250
