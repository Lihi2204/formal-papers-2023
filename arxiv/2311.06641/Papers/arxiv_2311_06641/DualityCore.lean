module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "Best Complete
   Approximations of Preference Relations", arXiv:2311.06641 (v1),
   https://arxiv.org/abs/2311.06641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06641.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Duality Core: Top-Difference Formula, Completion-Index Identity, and Chain-Cover Bound

This module formalizes Lemma 3, the duality identity relating top-difference distance and the
complete index over completions, and an index upper bound for partial orders covered by chains,
from Nishimura and Ok, "Best Complete Approximations of Preference Relations"
(`arXiv:2311.06641v1`, Section 4.2 and Appendix), using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_06641.completeIndex_empty`,
  `Papers.arxiv_2311_06641.preorderIndex_empty`: zero index on empty types.
- `Papers.arxiv_2311_06641.alphaCount`, `Papers.arxiv_2311_06641.alphaCount_def`,
  `Papers.arxiv_2311_06641.alphaCount_eq_card`: the non-dominance count
  $\alpha_x(R, Q) = |\{a \in X \setminus \{x\} \mid \neg (a \succ_R x) \wedge
  \neg (a \succ_Q x)\}|$.
- `Papers.arxiv_2311_06641.two_pow_alphaCount_add_one_le`,
  `Papers.arxiv_2311_06641.topDiffDist_eq_sum_strictUpSet`: **Lemma 3** (`main.tex` lines
  1263–1273, Appendix lines 2706–2779), generalized to arbitrary binary relations $R, Q$.
- `Papers.arxiv_2311_06641.alphaCount_of_isCompletion`,
  `Papers.arxiv_2311_06641.two_mul_topDiffDist_add_completeIndex`,
  `Papers.arxiv_2311_06641.topDiffDist_le_iff_completeIndex_le`: duality identities between
  top-difference distance to completions and the complete index (`main.tex` lines 1288–1330).
- `Papers.arxiv_2311_06641.preorderIndex_lt_two_pow_of_chainCover`: strict upper bound
  $\mathbb{I}(R) < 2^{k + |Y|}$ for any partial order $R$ covered by $k \ge 1$ chains.

## Source correspondence

- `main.tex` (Lemma 3, lines 1263–1273; Appendix, lines 2706–2779):
  `alphaCount`, `two_pow_alphaCount_add_one_le`, `topDiffDist_eq_sum_strictUpSet`.
- `main.tex` (Section 4.2, lines 1288–1330):
  `alphaCount_of_isCompletion`, `two_mul_topDiffDist_add_completeIndex`,
  `topDiffDist_le_iff_completeIndex_le`.
- Reusable chain-cover index estimate for later upper bounds:
  `preorderIndex_lt_two_pow_of_chainCover`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2311_06641

open Finset
open scoped symmDiff

section EmptyIndex

/-- The complete index on an empty type is zero. -/
lemma completeIndex_empty {X : Type*} [Fintype X] [IsEmpty X] (R : X → X → Prop) :
    completeIndex R = 0 := by
  rw [completeIndex_def, Fintype.sum_empty]

/-- The preorder index on an empty type is zero. -/
lemma preorderIndex_empty {X : Type*} [Fintype X] [IsEmpty X] (R : X → X → Prop) :
    preorderIndex R = 0 := by
  have hR : IsPreorder X R :=
    { refl := fun x ↦ IsEmpty.elim ‹_› x
      trans := fun x ↦ IsEmpty.elim ‹_› x }
  have hle := (preorderIndex_bounds hR).2
  rw [Fintype.card_eq_zero, zero_mul] at hle
  exact Nat.eq_zero_of_le_zero hle

end EmptyIndex

section Lemma3

/-- The count $\alpha_x(R, Q)$ of elements $a \in X \setminus \{x\}$ such that neither
$a \succ_R x$ nor $a \succ_Q x$ holds. -/
noncomputable def alphaCount {X : Type*} [Fintype X] (R Q : X → X → Prop) (x : X) : ℕ :=
  (@Finset.filter X
    (fun a : X ↦ a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart Q a x)
    (Classical.decPred _) Finset.univ).card

/-- Definitional equality expanding `alphaCount`. -/
lemma alphaCount_def {X : Type*} [Fintype X] (R Q : X → X → Prop) (x : X) :
    alphaCount R Q x =
      (@Finset.filter X
        (fun a : X ↦ a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart Q a x)
        (Classical.decPred _) Finset.univ).card := (rfl)

/-- Characterization of `alphaCount` as the cardinality of the filtered finset for any
`DecidablePred` instance. -/
lemma alphaCount_eq_card {X : Type*} [Fintype X] (R Q : X → X → Prop) (x : X)
    [DecidablePred fun a : X ↦ a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart Q a x] :
    alphaCount R Q x =
      (Finset.univ.filter fun a : X ↦
        a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart Q a x).card := by
  rw [alphaCount_def]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Symmetry of `alphaCount` in its two relation arguments. -/
lemma alphaCount_comm {X : Type*} [Fintype X] (R Q : X → X → Prop) (x : X) :
    alphaCount R Q x = alphaCount Q R x := by
  classical
  simp only [alphaCount_eq_card]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

private noncomputable def alphaSet {X : Type*} [Fintype X] (R Q : X → X → Prop)
    (x : X) : Finset X := by
  classical
  exact Finset.univ.filter fun a : X ↦
    a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart Q a x

private lemma mem_alphaSet_iff {X : Type*} [Fintype X] {R Q : X → X → Prop} {x a : X} :
    a ∈ alphaSet R Q x ↔ a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart Q a x := by
  classical
  unfold alphaSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma card_alphaSet {X : Type*} [Fintype X] (R Q : X → X → Prop) (x : X) :
    (alphaSet R Q x).card = alphaCount R Q x := by
  classical
  rw [alphaCount_eq_card]
  congr 1

private noncomputable def strictOnlySecondSet {X : Type*} [Fintype X] (R Q : X → X → Prop)
    (x : X) : Finset X := by
  classical
  exact Finset.univ.filter fun a : X ↦
    a ≠ x ∧ ¬ Order.StrictPart R a x ∧ Order.StrictPart Q a x

private lemma mem_strictOnlySecondSet_iff {X : Type*} [Fintype X] {R Q : X → X → Prop} {x a : X} :
    a ∈ strictOnlySecondSet R Q x ↔
      a ≠ x ∧ ¬ Order.StrictPart R a x ∧ Order.StrictPart Q a x := by
  classical
  unfold strictOnlySecondSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma disjoint_alphaSet_strictOnlySecondSet {X : Type*} [Fintype X]
    (R Q : X → X → Prop) (x : X) :
    Disjoint (alphaSet R Q x) (strictOnlySecondSet R Q x) := by
  rw [Finset.disjoint_left]
  intro a ha hc
  exact (mem_alphaSet_iff.mp ha).2.2 (mem_strictOnlySecondSet_iff.mp hc).2.2

private lemma alphaCount_add_card_strictOnlySecondSet {X : Type*} [Fintype X]
    (R Q : X → X → Prop) (x : X) :
    alphaCount R Q x + (strictOnlySecondSet R Q x).card =
      Fintype.card X - (strictUpSet R x).card - 1 := by
  classical
  have hunion :
      alphaSet R Q x ∪ strictOnlySecondSet R Q x = Finset.univ.erase x \ strictUpSet R x := by
    ext a
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
      and_true, mem_alphaSet_iff, mem_strictOnlySecondSet_iff, mem_strictUpSet_iff]
    tauto
  have hsub : strictUpSet R x ⊆ Finset.univ.erase x := by
    intro a ha
    refine Finset.mem_erase.mpr ⟨fun hax ↦ ?_, Finset.mem_univ a⟩
    subst hax
    exact Order.strictPart_irrefl R a (mem_strictUpSet_iff.mp ha)
  have hcard :
      (alphaSet R Q x ∪ strictOnlySecondSet R Q x).card =
        (alphaSet R Q x).card + (strictOnlySecondSet R Q x).card :=
    Finset.card_union_of_disjoint (disjoint_alphaSet_strictOnlySecondSet R Q x)
  rw [← card_alphaSet R Q x, ← hcard, hunion, Finset.card_sdiff_of_subset hsub,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  exact Nat.sub_right_comm (Fintype.card X) 1 (strictUpSet R x).card

private lemma card_filter_mem_sdiff_maximalElements {X : Type*} [Fintype X] [DecidableEq X]
    (R Q : X → X → Prop) (x : X) :
    (Finset.univ.filter fun S : Finset X ↦
      x ∈ maximalElements S R ∧ x ∉ maximalElements S Q).card =
        2 ^ alphaCount R Q x * (2 ^ (strictOnlySecondSet R Q x).card - 1) := by
  classical
  let F : Finset (Finset X) :=
    Finset.univ.filter fun S : Finset X ↦ x ∈ maximalElements S R ∧ x ∉ maximalElements S Q
  let P : Finset (Finset X × Finset X) :=
    (alphaSet R Q x).powerset ×ˢ ((strictOnlySecondSet R Q x).powerset.erase ∅)
  have hdisj := disjoint_alphaSet_strictOnlySecondSet R Q x
  have hbij : F.card = P.card := by
    refine Finset.card_bij
      (fun S _ ↦ ((S.erase x) ∩ alphaSet R Q x, (S.erase x) ∩ strictOnlySecondSet R Q x))
      ?_ ?_ ?_
    · intro S hS
      have hmem := (Finset.mem_filter.mp hS).2
      obtain ⟨hxS, hmaxR⟩ := mem_maximalElements_iff.mp hmem.1
      have hnotQ : ∃ a ∈ S, Order.StrictPart Q a x := by
        by_contra h
        push Not at h
        exact hmem.2 (mem_maximalElements_iff.mpr ⟨hxS, h⟩)
      obtain ⟨a, haS, haQ⟩ := hnotQ
      have hax : a ≠ x := fun h ↦ Order.strictPart_irrefl Q x (h ▸ haQ)
      have ha_mem : a ∈ (S.erase x) ∩ strictOnlySecondSet R Q x :=
        Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hax, haS⟩,
          mem_strictOnlySecondSet_iff.mpr ⟨hax, hmaxR a haS, haQ⟩⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_erase.mpr ⟨Finset.Nonempty.ne_empty ⟨a, ha_mem⟩,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩
    · intro S₁ h₁ S₂ h₂ heq
      have hrecon (S : Finset X) (hS : S ∈ F) :
          S = insert x (((S.erase x) ∩ alphaSet R Q x) ∪
            ((S.erase x) ∩ strictOnlySecondSet R Q x)) := by
        obtain ⟨hxS, hmaxR⟩ := mem_maximalElements_iff.mp (Finset.mem_filter.mp hS).2.1
        ext y
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_erase,
          mem_alphaSet_iff, mem_strictOnlySecondSet_iff]
        constructor
        · intro hyS
          by_cases hyx : y = x
          · exact Or.inl hyx
          · refine Or.inr ?_
            by_cases hyQ : Order.StrictPart Q y x
            · exact Or.inr ⟨⟨hyx, hyS⟩, hyx, hmaxR y hyS, hyQ⟩
            · exact Or.inl ⟨⟨hyx, hyS⟩, hyx, hmaxR y hyS, hyQ⟩
        · rintro (rfl | ⟨⟨_, hyS⟩, _⟩ | ⟨⟨_, hyS⟩, _⟩)
          · exact hxS
          · exact hyS
          · exact hyS
      rw [hrecon S₁ h₁, hrecon S₂ h₂]
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      dsimp only at hfst hsnd
      rw [hfst, hsnd]
    · rintro ⟨K, L⟩ hKL
      obtain ⟨hKp, hLp⟩ := Finset.mem_product.mp hKL
      have hKA : K ⊆ alphaSet R Q x := Finset.mem_powerset.mp hKp
      obtain ⟨hLne, hLCp⟩ := Finset.mem_erase.mp hLp
      have hLC : L ⊆ strictOnlySecondSet R Q x := Finset.mem_powerset.mp hLCp
      let S : Finset X := insert x (K ∪ L)
      have hxKL : x ∉ K ∪ L := by
        intro hx
        rcases Finset.mem_union.mp hx with hxK | hxL
        · exact (mem_alphaSet_iff.mp (hKA hxK)).1 rfl
        · exact (mem_strictOnlySecondSet_iff.mp (hLC hxL)).1 rfl
      have hS_erase : S.erase x = K ∪ L := Finset.erase_insert hxKL
      have hS_mem : S ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ⟨?_, ?_⟩⟩
        · refine mem_maximalElements_iff.mpr ⟨Finset.mem_insert_self x (K ∪ L), fun a haS ↦ ?_⟩
          rcases Finset.mem_insert.mp haS with rfl | haKL
          · exact Order.strictPart_irrefl R a
          · rcases Finset.mem_union.mp haKL with haK | haL
            · exact (mem_alphaSet_iff.mp (hKA haK)).2.1
            · exact (mem_strictOnlySecondSet_iff.mp (hLC haL)).2.1
        · intro hmaxQ
          obtain ⟨a, haL⟩ := Finset.nonempty_iff_ne_empty.mpr hLne
          have haS : a ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right K haL)
          exact (mem_maximalElements_iff.mp hmaxQ).2 a haS
            (mem_strictOnlySecondSet_iff.mp (hLC haL)).2.2
      refine ⟨S, hS_mem, Prod.ext ?_ ?_⟩
      · rw [hS_erase]
        ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨haK | haL, haA⟩
          · exact haK
          · exact False.elim (Finset.disjoint_left.mp hdisj haA (hLC haL))
        · intro haK
          exact ⟨Or.inl haK, hKA haK⟩
      · rw [hS_erase]
        ext a
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨haK | haL, haC⟩
          · exact False.elim (Finset.disjoint_left.mp hdisj (hKA haK) haC)
          · exact haL
        · intro haL
          exact ⟨Or.inr haL, hLC haL⟩
  rw [hbij]
  simp only [P, Finset.card_product, Finset.card_powerset,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset _), card_alphaSet]

/-- Non-negativity bound ensuring that the summand in Lemma 3 has a non-negative `ℕ`
difference: $2^{\alpha_x(R, Q) + 1} \le 2^{|X| - |x^{\uparrow, \succ_Q}| - 1} +
2^{|X| - |x^{\uparrow, \succ_R}| - 1}$. -/
lemma two_pow_alphaCount_add_one_le {X : Type*} [Fintype X] (R Q : X → X → Prop) (x : X) :
    2 ^ (alphaCount R Q x + 1) ≤
      2 ^ (Fintype.card X - (strictUpSet Q x).card - 1) +
        2 ^ (Fintype.card X - (strictUpSet R x).card - 1) := by
  have hR : alphaCount R Q x ≤ Fintype.card X - (strictUpSet R x).card - 1 := by
    rw [← alphaCount_add_card_strictOnlySecondSet R Q x]
    exact Nat.le_add_right _ _
  have hQ : alphaCount R Q x ≤ Fintype.card X - (strictUpSet Q x).card - 1 := by
    rw [alphaCount_comm R Q x, ← alphaCount_add_card_strictOnlySecondSet Q R x]
    exact Nat.le_add_right _ _
  have hpowR : 2 ^ alphaCount R Q x ≤ 2 ^ (Fintype.card X - (strictUpSet R x).card - 1) :=
    Nat.pow_le_pow_right (by omega) hR
  have hpowQ : 2 ^ alphaCount R Q x ≤ 2 ^ (Fintype.card X - (strictUpSet Q x).card - 1) :=
    Nat.pow_le_pow_right (by omega) hQ
  have hsucc : 2 ^ (alphaCount R Q x + 1) = 2 ^ alphaCount R Q x + 2 ^ alphaCount R Q x := by
    rw [pow_succ]
    omega
  omega

/-- **Lemma 3** (`main.tex` lines 1263–1273, Appendix lines 2706–2779): explicit formula for the
top-difference distance $D(R, Q)$ in terms of strict up-sets and $\alpha_x(R, Q)$, valid for
arbitrary binary relations $R, Q$ on a finite type $X$. -/
theorem topDiffDist_eq_sum_strictUpSet {X : Type*} [Fintype X] (R Q : X → X → Prop) :
    topDiffDist R Q =
      ∑ x : X,
        (2 ^ (Fintype.card X - (strictUpSet Q x).card - 1) +
          2 ^ (Fintype.card X - (strictUpSet R x).card - 1) -
            2 ^ (alphaCount R Q x + 1)) := by
  classical
  rw [topDiffDist_eq_sum]
  have hswap :
      (∑ S : Finset X, topDiffOn S R Q) =
        ∑ x : X, ∑ S : Finset X,
          if x ∈ maximalElements S R ∆ maximalElements S Q then 1 else 0 := by
    calc
      (∑ S : Finset X, topDiffOn S R Q) =
          ∑ S : Finset X, ∑ x : X,
            if x ∈ maximalElements S R ∆ maximalElements S Q then 1 else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [topDiffOn_eq_card_symmDiff, ← Finset.card_filter]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      _ = ∑ x : X, ∑ S : Finset X,
            if x ∈ maximalElements S R ∆ maximalElements S Q then 1 else 0 := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpart :
      (∑ S : Finset X, if x ∈ maximalElements S R ∆ maximalElements S Q then 1 else 0) =
        (Finset.univ.filter fun S : Finset X ↦
          x ∈ maximalElements S R ∧ x ∉ maximalElements S Q).card +
        (Finset.univ.filter fun S : Finset X ↦
          x ∈ maximalElements S Q ∧ x ∉ maximalElements S R).card := by
    rw [← Finset.card_filter]
    have hdisj :
        Disjoint
          (Finset.univ.filter fun S : Finset X ↦
            x ∈ maximalElements S R ∧ x ∉ maximalElements S Q)
          (Finset.univ.filter fun S : Finset X ↦
            x ∈ maximalElements S Q ∧ x ∉ maximalElements S R) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.1
    have hunion :
        (Finset.univ.filter fun S : Finset X ↦
          x ∈ maximalElements S R ∆ maximalElements S Q) =
        (Finset.univ.filter fun S : Finset X ↦
          x ∈ maximalElements S R ∧ x ∉ maximalElements S Q) ∪
        (Finset.univ.filter fun S : Finset X ↦
          x ∈ maximalElements S Q ∧ x ∉ maximalElements S R) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and,
        Finset.mem_symmDiff]
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  rw [hpart, card_filter_mem_sdiff_maximalElements R Q x,
    card_filter_mem_sdiff_maximalElements Q R x, alphaCount_comm Q R x]
  set α := alphaCount R Q x
  set c := (strictOnlySecondSet R Q x).card
  set b := (strictOnlySecondSet Q R x).card
  have hc : α + c = Fintype.card X - (strictUpSet R x).card - 1 :=
    alphaCount_add_card_strictOnlySecondSet R Q x
  have hb : α + b = Fintype.card X - (strictUpSet Q x).card - 1 := by
    simpa [α, b, alphaCount_comm R Q x] using alphaCount_add_card_strictOnlySecondSet Q R x
  have h1c : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  have h1b : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hmul_c : 2 ^ α * (2 ^ c - 1) = 2 ^ (α + c) - 2 ^ α := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
  have hmul_b : 2 ^ α * (2 ^ b - 1) = 2 ^ (α + b) - 2 ^ α := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add]
  have hle_c : 2 ^ α ≤ 2 ^ (α + c) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right α c)
  have hle_b : 2 ^ α ≤ 2 ^ (α + b) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right α b)
  have hsucc : 2 ^ (α + 1) = 2 ^ α + 2 ^ α := by
    rw [pow_succ]
    omega
  rw [hmul_c, hmul_b, hc, hb] at *
  omega

end Lemma3

section DualityIdentities

/-- For any completion $R'$ of $R$, $\alpha_x(R, R') + 1 = |x^{\downarrow, R'}|$. -/
lemma alphaCount_of_isCompletion {X : Type*} [Fintype X] {R R' : X → X → Prop}
    (hcomp : IsCompletion R R') (x : X) :
    alphaCount R R' x + 1 = (downSet R' x).card := by
  classical
  have hfilt :
      (Finset.univ.filter fun a : X ↦
        a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart R' a x) =
        (downSet R' x).erase x := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mem_downSet_iff]
    constructor
    · rintro ⟨hax, _, hnot'⟩
      exact ⟨hax, hcomp.isPreferenceRel.not_strictPart_iff.mp hnot'⟩
    · rintro ⟨hax, hrx⟩
      have hnot' : ¬ Order.StrictPart R' a x := hcomp.isPreferenceRel.not_strictPart_iff.mpr hrx
      exact ⟨hax, fun hr ↦ hnot' (hcomp.strictPart_le a x hr), hnot'⟩
  rw [alphaCount_eq_card, hfilt,
    Finset.card_erase_of_mem (mem_downSet_iff.mpr (hcomp.isPreferenceRel.refl x))]
  have h1 : 1 ≤ (downSet R' x).card := one_le_card_downSet hcomp.isPreferenceRel.stdRefl x
  omega

/-- Duality identity relating top-difference distance to a completion $R'$ and the complete index
of $R'$ (`main.tex` lines 1288–1330):
$2 D(R, R') + \mathbb{I}(R') = 2 \sum_{x \in X} 2^{|X| - |x^{\uparrow, \succ_R}| - 1}$. -/
theorem two_mul_topDiffDist_add_completeIndex {X : Type*} [Fintype X] {R R' : X → X → Prop}
    (hcomp : IsCompletion R R') :
    2 * topDiffDist R R' + completeIndex R' =
      2 * ∑ x : X, 2 ^ (Fintype.card X - (strictUpSet R x).card - 1) := by
  rw [topDiffDist_eq_sum_strictUpSet R R', completeIndex_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hcard := card_downSet_add_card_strictUpSet hcomp.isPreferenceRel x
  have h1 : 1 ≤ (downSet R' x).card := one_le_card_downSet hcomp.isPreferenceRel.stdRefl x
  have halpha := alphaCount_of_isCompletion hcomp x
  have hle := two_pow_alphaCount_add_one_le R R' x
  have hdown_sub : Fintype.card X - (strictUpSet R' x).card - 1 = (downSet R' x).card - 1 := by
    omega
  have hpow :
      2 ^ (alphaCount R R' x + 1) =
        2 * 2 ^ (Fintype.card X - (strictUpSet R' x).card - 1) := by
    rw [halpha, hdown_sub, ← pow_succ']
    congr 1
    omega
  rw [score_def, ← halpha, hpow]
  omega

/-- For any two completions $R_1, R_2$ of $R$, $D(R, R_1) \le D(R, R_2) \iff
\mathbb{I}(R_2) \le \mathbb{I}(R_1)$. -/
theorem topDiffDist_le_iff_completeIndex_le {X : Type*} [Fintype X]
    {R R₁ R₂ : X → X → Prop} (h₁ : IsCompletion R R₁) (h₂ : IsCompletion R R₂) :
    topDiffDist R R₁ ≤ topDiffDist R R₂ ↔ completeIndex R₂ ≤ completeIndex R₁ := by
  have heq1 := two_mul_topDiffDist_add_completeIndex h₁
  have heq2 := two_mul_topDiffDist_add_completeIndex h₂
  omega

end DualityIdentities

section ChainCoverBound

private lemma sum_score_le_of_chain_aux :
    ∀ (n : ℕ) {Y : Type*} [Fintype Y] {R R' : Y → Y → Prop}
      (_hR : IsPartialOrder Y R) (_hcomp : IsCompletion R R') (S : Finset Y),
      S.card = n →
      (∀ a ∈ S, ∀ b ∈ S, Comparable R a b) →
      ∑ y ∈ S, score R' y ≤
        2 ^ (Fintype.card Y + 1) - 2 ^ (Fintype.card Y + 1 - n)
  | 0, Y, _, R, R', _hR, _hcomp, S, hcard, _ => by
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    simp
  | n + 1, Y, _, R, R', hR, hcomp, S, hcard, hchain => by
    classical
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hflip : IsPreorder Y (flip R) :=
      { refl := fun y ↦ @Std.Refl.refl Y R hR.toRefl y
        trans := fun _ _ _ h1 h2 ↦ @IsTrans.trans Y R hR.toIsTrans _ _ _ h2 h1 }
    obtain ⟨m, hm⟩ := maximalElements_nonempty hflip hne
    obtain ⟨hmS, hmin⟩ := mem_maximalElements_iff.mp hm
    have hm_le : ∀ y ∈ S, R y m := by
      intro y hyS
      rcases comparable_iff.mp (hchain y hyS m hmS) with hym | hmy
      · exact hym
      · have hnot : ¬ Order.StrictPart (flip R) y m := hmin y hyS
        by_contra hnot_ym
        exact hnot ⟨hmy, hnot_ym⟩
    have hsub_up : S.erase m ⊆ strictUpSet R' m := by
      intro y hy
      obtain ⟨hym_ne, hyS⟩ := Finset.mem_erase.mp hy
      have hym : R y m := hm_le y hyS
      have hnot_my : ¬ R m y := fun hmy ↦ hym_ne (hR.antisymm y m hym hmy)
      exact mem_strictUpSet_iff.mpr (hcomp.strictPart_le y m ⟨hym, hnot_my⟩)
    have hcard_erase : (S.erase m).card = n := by
      rw [Finset.card_erase_of_mem hmS, hcard]
      omega
    have hcard_up : n ≤ (strictUpSet R' m).card :=
      hcard_erase ▸ Finset.card_le_card hsub_up
    have hcard_Y : n + 1 ≤ Fintype.card Y := by
      rw [← hcard]
      exact Finset.card_le_univ S
    have hdown_sum := card_downSet_add_card_strictUpSet hcomp.isPreferenceRel m
    have hscore_m : score R' m ≤ 2 ^ (Fintype.card Y - n) := by
      rw [score_def]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hIH :=
      sum_score_le_of_chain_aux n hR hcomp (S.erase m) hcard_erase fun a ha b hb ↦
        hchain a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hsplit : ∑ y ∈ S, score R' y = score R' m + ∑ y ∈ S.erase m, score R' y := by
      rw [← Finset.add_sum_erase S (score R') hmS]
    have hpow_succ :
        2 ^ (Fintype.card Y + 1 - n) =
          2 ^ (Fintype.card Y - n) + 2 ^ (Fintype.card Y - n) := by
      have hexp : Fintype.card Y + 1 - n = (Fintype.card Y - n) + 1 := by omega
      rw [hexp, pow_succ]
      omega
    have hpow_le : 2 ^ (Fintype.card Y + 1 - n) ≤ 2 ^ (Fintype.card Y + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hexp2 : Fintype.card Y + 1 - (n + 1) = Fintype.card Y - n := by omega
    rw [hsplit, hexp2]
    rw [hpow_succ] at hIH hpow_le
    omega

private lemma two_mul_le_two_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h2 : 2 ≤ 2 ^ (m + 1) := by
        calc
          2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ] at *
      omega

/-- **Chain-Cover Index Bound**: if a finite partial order $(Y, R)$ is covered by $k \ge 1$
$R$-chains, then $\mathbb{I}(R) < 2^{k + |Y|}$. -/
theorem preorderIndex_lt_two_pow_of_chainCover {Y : Type*} [Fintype Y] {R : Y → Y → Prop}
    (hR : IsPartialOrder Y R) {k : ℕ} (hk : 1 ≤ k) (C : Fin k → Finset Y)
    (hcov : ∀ y : Y, ∃ j : Fin k, y ∈ C j)
    (hchain : ∀ j : Fin k, ∀ a ∈ C j, ∀ b ∈ C j, Comparable R a b) :
    preorderIndex R < 2 ^ (k + Fintype.card Y) := by
  classical
  by_cases hempty : IsEmpty Y
  · rw [preorderIndex_empty R]
    exact Nat.two_pow_pos _
  · rw [not_isEmpty_iff] at hempty
    have hcardY : 1 ≤ Fintype.card Y := Fintype.card_pos
    obtain ⟨R', hcomp, heq⟩ := exists_isCompletion_completeIndex_eq hR.toIsPreorder
    rw [← heq]
    let D : Fin k → Finset Y := fun j ↦ C j \ (Finset.univ.filter (· < j)).biUnion C
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) D := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro y hyi hyj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact (Finset.mem_sdiff.mp hyj).2 <| Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩, (Finset.mem_sdiff.mp hyi).1⟩
      · exact (Finset.mem_sdiff.mp hyi).2 <| Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, (Finset.mem_sdiff.mp hyj).1⟩
    have huniv : (Finset.univ : Finset (Fin k)).biUnion D = Finset.univ := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      let Sy : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ y ∈ C j
      have hSy : Sy.Nonempty :=
        let ⟨j, hj⟩ := hcov y
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := Sy.min' hSy
      refine ⟨j₀, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Sy.min'_mem hSy)).2, fun hbi ↦ ?_⟩⟩
      obtain ⟨i, hi, hyCi⟩ := Finset.mem_biUnion.mp hbi
      exact absurd (Sy.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyCi⟩))
        (not_le_of_gt (Finset.mem_filter.mp hi).2)
    have hsplit : completeIndex R' = ∑ j : Fin k, ∑ y ∈ D j, score R' y := by
      rw [completeIndex_def, ← huniv,
        Finset.sum_biUnion ((Finset.coe_univ (α := Fin k)).symm ▸ hdisj)]
    have hDj_bound : ∀ j : Fin k, ∑ y ∈ D j, score R' y ≤ 2 ^ (Fintype.card Y + 1) - 2 := by
      intro j
      have hchainD : ∀ a ∈ D j, ∀ b ∈ D j, Comparable R a b := fun a ha b hb ↦
        hchain j a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb)
      have hle := sum_score_le_of_chain_aux (D j).card hR hcomp (D j) rfl hchainD
      have hDj_card : (D j).card ≤ Fintype.card Y := Finset.card_le_univ (D j)
      have h2le : 2 ≤ 2 ^ (Fintype.card Y + 1 - (D j).card) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2)
          (by omega : 1 ≤ Fintype.card Y + 1 - (D j).card)
      omega
    have hsum_le : completeIndex R' ≤ k * (2 ^ (Fintype.card Y + 1) - 2) := by
      rw [hsplit]
      calc
        (∑ j : Fin k, ∑ y ∈ D j, score R' y) ≤ ∑ _j : Fin k, (2 ^ (Fintype.card Y + 1) - 2) :=
          Finset.sum_le_sum fun j _ ↦ hDj_bound j
        _ = k * (2 ^ (Fintype.card Y + 1) - 2) := by simp
    have hA4 : 4 ≤ 2 ^ (Fintype.card Y + 1) := by
      change 2 ^ 2 ≤ 2 ^ (Fintype.card Y + 1)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hlt_kA : k * (2 ^ (Fintype.card Y + 1) - 2) < k * 2 ^ (Fintype.card Y + 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hkA_eq : k * 2 ^ (Fintype.card Y + 1) = (2 * k) * 2 ^ Fintype.card Y := by
      rw [pow_succ', ← mul_assoc, mul_comm k 2]
    have hle_pow : (2 * k) * 2 ^ Fintype.card Y ≤ 2 ^ (k + Fintype.card Y) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (two_mul_le_two_pow k)
    exact (hsum_le.trans_lt hlt_kA).trans_le (hkA_eq ▸ hle_pow)

end ChainCoverBound

end Papers.arxiv_2311_06641
