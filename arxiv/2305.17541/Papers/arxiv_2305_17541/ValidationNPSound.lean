module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Bichoupan,
   "Minimal Posets with Prescribed Maximal Chain Cardinalities",
   arXiv:2305.17541 (v1), https://arxiv.org/abs/2305.17541.
   Original paper copyright (c) 2023 Todd Bichoupan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2305_17541.MaximalChains
public import Papers.arxiv_2305_17541.ValidationNPVerifier

import Mathlib.Algebra.Polynomial.Coeff
import Papers.arxiv_2305_17541.AdjacencyCounting
import Papers.arxiv_2305_17541.TrivialBounds

/-!
# Soundness of `verifyValidation` via Compressed Poset Expansion

This module proves the soundness direction (`exists_poset_of_verifyValidation`) for the
polynomial-time witness verifier `verifyValidation` of Bichoupan (`arXiv:2305.17541v1`, Section 7):
any pair `(xs, w)` accepted by `verifyValidation` encodes an instance `t :: as` with `1 ≤ t`, `as`
nonempty of positive integers, and a finite poset `P` with `|P| ≤ t` and
`maxChainCardMultiset P = Multiset.ofList as` constructed by subdividing each weighted spine arc of
the compressed witness into a chain of `wt - 1` internal vertices.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_17541

open Finset Function Relation
open scoped Matrix Polynomial

private structure ExpandedVert (k : ℕ) (spine weights : List ℕ) where
  val : Fin k ⊕ Σ i : Fin (spine.length - 1), Fin (weights.getD i.1 0 - 1)
  deriving DecidableEq

private def expandedVertEquiv (k : ℕ) (spine weights : List ℕ) :
    ExpandedVert k spine weights ≃
      Fin k ⊕ Σ i : Fin (spine.length - 1), Fin (weights.getD i.1 0 - 1) where
  toFun := ExpandedVert.val
  invFun := ExpandedVert.mk
  left_inv | ⟨_⟩ => rfl
  right_inv _ := rfl

@[instance_reducible]
private def instFintypeExpandedVert (k : ℕ) (spine weights : List ℕ) :
    Fintype (ExpandedVert k spine weights) :=
  Fintype.ofEquiv _ (expandedVertEquiv k spine weights).symm

private abbrev evInl {k : ℕ} {spine weights : List ℕ} (u : Fin k) :
    ExpandedVert k spine weights :=
  ⟨Sum.inl u⟩

private abbrev evInr {k : ℕ} {spine weights : List ℕ}
    (i : Fin (spine.length - 1)) (j : Fin (weights.getD i.1 0 - 1)) :
    ExpandedVert k spine weights :=
  ⟨Sum.inr ⟨i, j⟩⟩

private lemma card_expandedVert (k : ℕ) (spine weights : List ℕ)
    (hlen : weights.length = spine.length - 1) (hpos : ∀ wt ∈ weights, 1 ≤ wt) :
    let _ := instFintypeExpandedVert k spine weights
    Fintype.card (ExpandedVert k spine weights) + weights.length = k + weights.sum := by
  let _ := instFintypeExpandedVert k spine weights
  dsimp only
  rw [Fintype.card_congr (expandedVertEquiv k spine weights),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hlen_fin : weights.length = ∑ _ : Fin (spine.length - 1), 1 := by simp [hlen]
  rw [hlen_fin, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  have hwt_pos : ∀ i : Fin (spine.length - 1), 1 ≤ weights.getD i.1 0 := fun i ↦ by
    have hi : i.1 < weights.length := by rw [hlen]; exact i.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hpos _ (List.getElem_mem hi)
  have hsum : ∑ i : Fin (spine.length - 1), weights.getD i.1 0 = weights.sum := by
    trans ∑ i : Fin weights.length, weights[i]
    · refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by rw [hlen]; exact i.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, by rw [← hlen]; exact b.2⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
      have hi : i.1 < weights.length := by rw [hlen]; exact i.2
      simp [List.getD_eq_getElem?_getD, hi]
    · exact Fin.sum_univ_getElem weights
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := hwt_pos i; omega

private lemma spine_lt_chain (k : ℕ) (adjBits : List Bool) (spine : List ℕ)
    (hsp_lt : ∀ u ∈ spine, u < k)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0) :
    ∀ {i j : ℕ}, i < j → j < spine.length →
      witLe k adjBits (spine.getD i 0) (spine.getD j 0) = true ∧
        spine.getD i 0 ≠ spine.getD j 0 := by
  have hs_lt : ∀ m < spine.length, spine.getD m 0 < k := fun m hm ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    exact hsp_lt _ (List.getElem_mem hm)
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hji : i = j
    · subst hji; exact hstep i (by omega)
    · have ⟨hle1, hne1⟩ := ih (by omega) (by omega)
      have ⟨hle2, hne2⟩ := hstep j (by omega)
      have hle := htr _ (hs_lt i (by omega)) _ (hs_lt j (by omega)) _ (hs_lt (j + 1) hj) hle1 hle2
      refine ⟨hle, fun heq ↦ ?_⟩
      exact hne1 (ha _ (hs_lt i (by omega)) _ (hs_lt j (by omega)) hle1 (heq ▸ hle2))

private def expLe (k : ℕ) (adjBits : List Bool) (spine weights : List ℕ) :
    ExpandedVert k spine weights → ExpandedVert k spine weights → Prop
  | ⟨Sum.inl u⟩, ⟨Sum.inl v⟩ => witLe k adjBits u.1 v.1 = true
  | ⟨Sum.inl u⟩, ⟨Sum.inr ⟨i, _⟩⟩ => witLe k adjBits u.1 (spine.getD i.1 0) = true
  | ⟨Sum.inr ⟨i, _⟩⟩, ⟨Sum.inl v⟩ => witLe k adjBits (spine.getD (i.1 + 1) 0) v.1 = true
  | ⟨Sum.inr ⟨i₁, j₁⟩⟩, ⟨Sum.inr ⟨i₂, j₂⟩⟩ => (i₁ = i₂ ∧ j₁.1 ≤ j₂.1) ∨ i₁.1 < i₂.1

@[instance_reducible]
private def mkExpandedPartialOrder (k : ℕ) (adjBits : List Bool) (spine weights : List ℕ)
    (hsp_lt : ∀ u ∈ spine, u < k)
    (hr : ∀ u < k, witLe k adjBits u u = true)
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0) :
    PartialOrder (ExpandedVert k spine weights) where
  le := expLe k adjBits spine weights
  le_refl x := by
    rcases x with ⟨u | ⟨i, j⟩⟩
    · exact hr u.1 u.2
    · exact Or.inl ⟨rfl, le_rfl⟩
  le_antisymm x y hxy hyx := by
    have hs_lt : ∀ m < spine.length, spine.getD m 0 < k := fun m hm ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      exact hsp_lt _ (List.getElem_mem hm)
    rcases x with ⟨u | ⟨i₁, j₁⟩⟩ <;> rcases y with ⟨v | ⟨i₂, j₂⟩⟩
    · exact congrArg evInl (Fin.ext (ha u.1 u.2 v.1 v.2 hxy hyx))
    · have hs1 := htr _ (hs_lt (i₂.1 + 1) (by omega)) _ u.2 _ (hs_lt i₂.1 (by omega)) hyx hxy
      have ⟨hs2, hne⟩ := hstep i₂.1 i₂.2
      exact absurd (ha _ (hs_lt i₂.1 (by omega)) _ (hs_lt (i₂.1 + 1) (by omega)) hs2 hs1) hne
    · have hs1 := htr _ (hs_lt (i₁.1 + 1) (by omega)) _ v.2 _ (hs_lt i₁.1 (by omega)) hxy hyx
      have ⟨hs2, hne⟩ := hstep i₁.1 i₁.2
      exact absurd (ha _ (hs_lt i₁.1 (by omega)) _ (hs_lt (i₁.1 + 1) (by omega)) hs2 hs1) hne
    · rcases hxy with ⟨rfl, h1⟩ | h1 <;> rcases hyx with ⟨heq, h2⟩ | h2
      · exact congrArg (evInr i₁) (Fin.ext (Nat.le_antisymm h1 h2))
      · omega
      · omega
      · omega
  le_trans x y z hxy hyz := by
    have hs_lt : ∀ m < spine.length, spine.getD m 0 < k := fun m hm ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
      exact hsp_lt _ (List.getElem_mem hm)
    rcases x with ⟨u | ⟨i₁, j₁⟩⟩ <;> rcases y with ⟨v | ⟨i₂, j₂⟩⟩ <;>
        rcases z with ⟨w | ⟨i₃, j₃⟩⟩
    · exact htr u.1 u.2 v.1 v.2 w.1 w.2 hxy hyz
    · exact htr u.1 u.2 v.1 v.2 _ (hs_lt i₃.1 (by omega)) hxy hyz
    · have ⟨hs, _⟩ := hstep i₂.1 i₂.2
      exact htr u.1 u.2 _ (hs_lt (i₂.1 + 1) (by omega)) w.1 w.2
        (htr u.1 u.2 _ (hs_lt i₂.1 (by omega)) _ (hs_lt (i₂.1 + 1) (by omega)) hxy hs) hyz
    · rcases hyz with ⟨rfl, _⟩ | hlt
      · exact hxy
      · have ⟨hs, _⟩ := spine_lt_chain k adjBits spine hsp_lt htr ha hstep hlt (by omega)
        exact htr u.1 u.2 _ (hs_lt i₂.1 (by omega)) _ (hs_lt i₃.1 (by omega)) hxy hs
    · exact htr _ (hs_lt (i₁.1 + 1) (by omega)) v.1 v.2 w.1 w.2 hxy hyz
    · have hle := htr _ (hs_lt (i₁.1 + 1) (by omega)) v.1 v.2 _ (hs_lt i₃.1 (by omega)) hxy hyz
      refine Or.inr ?_; by_contra hnot
      have ⟨hs, hne⟩ := spine_lt_chain k adjBits spine hsp_lt htr ha hstep
        (show i₃.1 < i₁.1 + 1 by omega) (by omega)
      exact hne (ha _ (hs_lt i₃.1 (by omega)) _ (hs_lt (i₁.1 + 1) (by omega)) hs hle)
    · rcases hxy with ⟨rfl, _⟩ | hlt
      · exact hyz
      · have ⟨hs, _⟩ := spine_lt_chain k adjBits spine hsp_lt htr ha hstep
          (show i₁.1 + 1 < i₂.1 + 1 by omega) (by omega)
        exact htr _ (hs_lt (i₁.1 + 1) (by omega)) _ (hs_lt (i₂.1 + 1) (by omega)) w.1 w.2 hs hyz
    · rcases hxy with ⟨rfl, h1⟩ | h1 <;> rcases hyz with ⟨rfl, h2⟩ | h2
      · exact Or.inl ⟨rfl, h1.trans h2⟩
      · exact Or.inr h2
      · exact Or.inr h1
      · exact Or.inr (h1.trans h2)

private lemma expanded_minimal_iff {k : ℕ} {adjBits : List Bool} {spine weights : List ℕ}
    (hsp_lt : ∀ u ∈ spine, u < k) (hr : ∀ u < k, witLe k adjBits u u = true)
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0)
    (x : ExpandedVert k spine weights) :
    let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
    Minimal ⊤ x ↔ ∃ u : Fin k, x = evInl u ∧ witIsMin k adjBits u.1 = true := by
  let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
  have hs_lt : ∀ m < spine.length, spine.getD m 0 < k := fun m hm ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    exact hsp_lt _ (List.getElem_mem hm)
  rcases x with ⟨u | ⟨i, j⟩⟩
  · simp only [witIsMin_iff]
    constructor
    · intro hmin
      refine ⟨u, rfl, fun z hz ⟨hle, hne⟩ ↦ ?_⟩
      have heq := hmin.eq_of_le trivial (show evInl ⟨z, hz⟩ ≤ evInl u from hle)
      exact hne (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val heq)))
    · rintro ⟨u', hu', hmin⟩
      have hu_eq : u' = u :=
        Fin.ext (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val hu'))).symm
      rw [hu_eq] at hmin
      refine ⟨trivial, fun y _ hyx ↦ ?_⟩
      rcases y with ⟨z | ⟨i, j⟩⟩
      · have hle : witLe k adjBits z.1 u.1 = true := hyx
        by_cases heq : z.1 = u.1
        · exact show evInl u ≤ evInl z from by
            change witLe k adjBits u.1 z.1 = true; rw [← heq]; exact hr z.1 z.2
        · exact absurd ⟨hle, heq⟩ (hmin z.1 z.2)
      · have hle : witLe k adjBits (spine.getD (i.1 + 1) 0) u.1 = true := hyx
        have ⟨hs, hne⟩ := hstep i.1 i.2
        have hle' := htr _ (hs_lt i.1 (by omega)) _ (hs_lt (i.1 + 1) (by omega)) u.1 u.2 hs hle
        have hne' : spine.getD i.1 0 ≠ u.1 := fun heq ↦ by
          rw [← heq] at hle
          exact hne (ha _ (hs_lt i.1 (by omega)) _ (hs_lt (i.1 + 1) (by omega)) hs hle)
        exact absurd ⟨hle', hne'⟩ (hmin _ (hs_lt i.1 (by omega)))
  · constructor
    · intro hmin
      have hcontr := hmin.eq_of_le trivial
        (show evInl ⟨spine.getD i.1 0, hs_lt i.1 (by omega)⟩ ≤ evInr i j from
          hr _ (hs_lt i.1 (by omega)))
      cases hcontr
    · rintro ⟨u, hu, _⟩; cases hu

private lemma expanded_maximal_iff {k : ℕ} {adjBits : List Bool} {spine weights : List ℕ}
    (hsp_lt : ∀ u ∈ spine, u < k) (hr : ∀ u < k, witLe k adjBits u u = true)
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0)
    (x : ExpandedVert k spine weights) :
    let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
    Maximal ⊤ x ↔ ∃ v : Fin k, x = evInl v ∧ witIsMax k adjBits v.1 = true := by
  let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
  have hs_lt : ∀ m < spine.length, spine.getD m 0 < k := fun m hm ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    exact hsp_lt _ (List.getElem_mem hm)
  rcases x with ⟨v | ⟨i, j⟩⟩
  · simp only [witIsMax_iff]
    constructor
    · intro hmax
      refine ⟨v, rfl, fun z hz ⟨hle, hne⟩ ↦ ?_⟩
      have heq := hmax.eq_of_le trivial (show evInl v ≤ evInl ⟨z, hz⟩ from hle)
      exact hne (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val heq)))
    · rintro ⟨v', hv', hmax⟩
      have hv_eq : v' = v :=
        Fin.ext (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val hv'))).symm
      rw [hv_eq] at hmax
      refine ⟨trivial, fun y _ hxy ↦ ?_⟩
      rcases y with ⟨z | ⟨i, j⟩⟩
      · have hle : witLe k adjBits v.1 z.1 = true := hxy
        by_cases heq : v.1 = z.1
        · exact show evInl z ≤ evInl v from by
            change witLe k adjBits z.1 v.1 = true; rw [heq]; exact hr z.1 z.2
        · exact absurd ⟨hle, heq⟩ (hmax z.1 z.2)
      · have hle : witLe k adjBits v.1 (spine.getD i.1 0) = true := hxy
        have ⟨hs, hne⟩ := hstep i.1 i.2
        have hle' := htr v.1 v.2 _ (hs_lt i.1 (by omega)) _ (hs_lt (i.1 + 1) (by omega)) hle hs
        have hne' : v.1 ≠ spine.getD (i.1 + 1) 0 := fun heq ↦ by
          rw [heq] at hle
          exact hne (ha _ (hs_lt i.1 (by omega)) _ (hs_lt (i.1 + 1) (by omega)) hs hle)
        exact absurd ⟨hle', hne'⟩ (hmax _ (hs_lt (i.1 + 1) (by omega)))
  · constructor
    · intro hmax
      have hcontr := hmax.eq_of_le trivial
        (show evInr i j ≤ evInl ⟨spine.getD (i.1 + 1) 0, hs_lt (i.1 + 1) (by omega)⟩ from
          hr _ (hs_lt (i.1 + 1) (by omega)))
      cases hcontr
    · rintro ⟨v, hv, _⟩; cases hv

private lemma expanded_covBy_specs {k : ℕ} {adjBits : List Bool} {spine weights : List ℕ}
    (hsp_lt : ∀ u ∈ spine, u < k) (hr : ∀ u < k, witLe k adjBits u u = true)
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0) :
    let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
    (∀ u v : Fin k, (evInl u : ExpandedVert k spine weights) ⋖ evInl v ↔
      witLe k adjBits u.1 v.1 = true ∧ u.1 ≠ v.1 ∧
        (∀ z < k, ¬ (witLe k adjBits u.1 z = true ∧ u.1 ≠ z ∧
          witLe k adjBits z v.1 = true ∧ z ≠ v.1)) ∧
        ∀ i : Fin (spine.length - 1),
          ¬ (spine.getD i.1 0 = u.1 ∧ spine.getD (i.1 + 1) 0 = v.1 ∧
            2 ≤ weights.getD i.1 0)) ∧
    (∀ (u : Fin k) (i : Fin (spine.length - 1)) (j : Fin (weights.getD i.1 0 - 1)),
      evInl u ⋖ evInr i j ↔ u.1 = spine.getD i.1 0 ∧ j.1 = 0) ∧
    (∀ (i₁ : Fin (spine.length - 1)) (j₁ : Fin (weights.getD i₁.1 0 - 1))
       (i₂ : Fin (spine.length - 1)) (j₂ : Fin (weights.getD i₂.1 0 - 1)),
      (evInr i₁ j₁ : ExpandedVert k spine weights) ⋖ evInr i₂ j₂ ↔
        i₁ = i₂ ∧ j₂.1 = j₁.1 + 1) ∧
    (∀ (i : Fin (spine.length - 1)) (j : Fin (weights.getD i.1 0 - 1)) (v : Fin k),
      evInr i j ⋖ evInl v ↔
        j.1 + 1 = weights.getD i.1 0 - 1 ∧ v.1 = spine.getD (i.1 + 1) 0) := by
  let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
  have hs_lt : ∀ m < spine.length, spine.getD m 0 < k := fun m hm ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    exact hsp_lt _ (List.getElem_mem hm)
  refine ⟨fun u v ↦ ?_, fun u i j ↦ ?_, fun i₁ j₁ i₂ j₂ ↦ ?_, fun i j v ↦ ?_⟩
  · rw [covBy_iff_Ioo_eq]
    constructor
    · rintro ⟨hlt, hIoo⟩
      have hne : u.1 ≠ v.1 := fun heq ↦ hlt.ne (congrArg evInl (Fin.ext heq))
      refine ⟨hlt.1, hne, fun z hz ⟨h1, h2, h3, h4⟩ ↦ ?_, fun i ⟨hsu, hsv, hwt⟩ ↦ ?_⟩
      · have hmem : evInl ⟨z, hz⟩ ∈ Set.Ioo (evInl u) (evInl v) :=
          ⟨lt_of_le_of_ne (show (evInl u : ExpandedVert k spine weights) ≤ evInl ⟨z, hz⟩ from h1)
             (fun heq ↦ h2 (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val heq)))),
           lt_of_le_of_ne (show (evInl ⟨z, hz⟩ : ExpandedVert k spine weights) ≤ evInl v from h3)
             (fun heq ↦ h4 (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val heq))))⟩
        rw [hIoo] at hmem; exact hmem
      · have h0 : 0 < weights.getD i.1 0 - 1 := by omega
        have hmem : evInr i ⟨0, h0⟩ ∈ Set.Ioo (evInl u) (evInl v) :=
          ⟨lt_of_le_of_ne (show (evInl u : ExpandedVert k spine weights) ≤ evInr i ⟨0, h0⟩ from
              show witLe k adjBits u.1 (spine.getD i.1 0) = true from hsu ▸ hr u.1 u.2)
              (by intro h; cases h),
           lt_of_le_of_ne (show (evInr i ⟨0, h0⟩ : ExpandedVert k spine weights) ≤ evInl v from
              show witLe k adjBits (spine.getD (i.1 + 1) 0) v.1 = true from hsv ▸ hr v.1 v.2)
              (by intro h; cases h)⟩
        rw [hIoo] at hmem; exact hmem
    · rintro ⟨huv, hne, hcov, hnosp⟩
      refine ⟨lt_of_le_of_ne (show (evInl u : ExpandedVert k spine weights) ≤ evInl v from huv)
          (fun h ↦ hne (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val h)))),
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
      rcases z with ⟨w | ⟨i, j⟩⟩
      · exact hcov w.1 w.2 ⟨hz.1.1, fun h ↦ hz.1.ne (congrArg evInl (Fin.ext h)),
          hz.2.1, fun h ↦ hz.2.ne (congrArg evInl (Fin.ext h))⟩
      · have h1 : witLe k adjBits u.1 (spine.getD i.1 0) = true := hz.1.1
        have h2 : witLe k adjBits (spine.getD (i.1 + 1) 0) v.1 = true := hz.2.1
        have ⟨hs, hne_s⟩ := hstep i.1 i.2
        have hsu : spine.getD i.1 0 = u.1 := by
          by_contra hne'
          exact hcov _ (hs_lt i.1 (by omega))
            ⟨h1, Ne.symm hne', htr _ (hs_lt i.1 (by omega)) _ (hs_lt (i.1 + 1) (by omega))
              v.1 v.2 hs h2,
             fun heq ↦ by
               rw [← heq] at h2
               exact hne_s (ha _ (hs_lt i.1 (by omega)) _ (hs_lt (i.1 + 1) (by omega)) hs h2)⟩
        have hsv : spine.getD (i.1 + 1) 0 = v.1 := by
          by_contra hne'
          exact hcov _ (hs_lt (i.1 + 1) (by omega))
            ⟨htr u.1 u.2 _ (hs_lt i.1 (by omega)) _ (hs_lt (i.1 + 1) (by omega)) h1 hs,
             fun heq ↦ by
               rw [heq] at h1
               exact hne_s (ha _ (hs_lt i.1 (by omega)) _ (hs_lt (i.1 + 1) (by omega)) hs h1),
             h2, hne'⟩
        have hwt2 : 2 ≤ weights.getD i.1 0 := by have := j.2; omega
        exact hnosp i ⟨hsu, hsv, hwt2⟩
  · rw [covBy_iff_Ioo_eq]
    constructor
    · rintro ⟨hlt, hIoo⟩
      have h1 : witLe k adjBits u.1 (spine.getD i.1 0) = true := hlt.1
      have hsu : u.1 = spine.getD i.1 0 := by
        by_contra hne
        have hmem : evInl ⟨spine.getD i.1 0, hs_lt i.1 (by omega)⟩ ∈
            Set.Ioo (evInl u) (evInr i j) :=
          ⟨lt_of_le_of_ne (show (evInl u : ExpandedVert k spine weights) ≤
              evInl ⟨spine.getD i.1 0, hs_lt i.1 (by omega)⟩ from h1)
             (fun h ↦ hne (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val h)))),
           lt_of_le_of_ne (show (evInl ⟨spine.getD i.1 0, hs_lt i.1 (by omega)⟩ :
              ExpandedVert k spine weights) ≤ evInr i j from hr _ (hs_lt i.1 (by omega)))
             (by intro h; cases h)⟩
        rw [hIoo] at hmem; exact hmem
      have hj0 : j.1 = 0 := by
        by_contra hj
        have h0 : 0 < weights.getD i.1 0 - 1 := by have := j.2; omega
        have hmem : evInr i ⟨0, h0⟩ ∈ Set.Ioo (evInl u) (evInr i j) :=
          ⟨lt_of_le_of_ne (show (evInl u : ExpandedVert k spine weights) ≤ evInr i ⟨0, h0⟩ from h1)
             (by intro h; cases h),
           lt_of_le_of_ne (show (evInr i ⟨0, h0⟩ : ExpandedVert k spine weights) ≤ evInr i j from
              Or.inl ⟨rfl, Nat.zero_le _⟩) (fun h ↦ hj (by
             have := congrArg (fun x : ExpandedVert k spine weights ↦
               match x.val with | Sum.inr p => p.2.1 | Sum.inl _ => 0) h
             exact this.symm))⟩
        rw [hIoo] at hmem; exact hmem
      exact ⟨hsu, hj0⟩
    · rintro ⟨hsu, hj0⟩
      refine ⟨lt_of_le_of_ne (show (evInl u : ExpandedVert k spine weights) ≤ evInr i j from
          show witLe k adjBits u.1 (spine.getD i.1 0) = true from hsu ▸ hr u.1 u.2)
          (by intro h; cases h),
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
      rcases z with ⟨w | ⟨i', j'⟩⟩
      · have heq : w.1 = u.1 := ha w.1 w.2 u.1 u.2 (hsu ▸ hz.2.1) hz.1.1
        exact hz.1.ne (congrArg evInl (Fin.ext heq.symm))
      · rcases hz.2.1 with ⟨rfl, hj'⟩ | hi'
        · have hne : j'.1 ≠ j.1 := fun heq ↦ hz.2.ne (congrArg (evInr i') (Fin.ext heq))
          omega
        · have ⟨hs, hne⟩ := spine_lt_chain k adjBits spine hsp_lt htr ha hstep hi' (by omega)
          have h1 : witLe k adjBits (spine.getD i.1 0) (spine.getD i'.1 0) = true := hsu ▸ hz.1.1
          exact hne (ha _ (hs_lt i'.1 (by omega)) _ (hs_lt i.1 (by omega)) hs h1)
  · rw [covBy_iff_Ioo_eq]
    constructor
    · rintro ⟨hlt, hIoo⟩
      rcases hlt.1 with ⟨rfl, hj⟩ | hi
      · have hltj : j₁.1 < j₂.1 := lt_of_le_of_ne hj fun heq ↦
          hlt.ne (congrArg (evInr i₁) (Fin.ext heq))
        refine ⟨rfl, ?_⟩; by_contra hne
        have hj1 : j₁.1 + 1 < weights.getD i₁.1 0 - 1 := by have := j₂.2; omega
        have hmem : evInr i₁ ⟨j₁.1 + 1, hj1⟩ ∈ Set.Ioo (evInr i₁ j₁) (evInr i₁ j₂) :=
          ⟨lt_of_le_of_ne (show (evInr i₁ j₁ : ExpandedVert k spine weights) ≤
              evInr i₁ ⟨j₁.1 + 1, hj1⟩ from Or.inl ⟨rfl, by dsimp only; omega⟩) (fun h ↦ by
             have := congrArg (fun x : ExpandedVert k spine weights ↦
               match x.val with | Sum.inr p => p.2.1 | Sum.inl _ => 0) h
             dsimp only at this; omega),
           lt_of_le_of_ne (show (evInr i₁ ⟨j₁.1 + 1, hj1⟩ : ExpandedVert k spine weights) ≤
              evInr i₁ j₂ from Or.inl ⟨rfl, by dsimp only; omega⟩) (fun h ↦ by
             have := congrArg (fun x : ExpandedVert k spine weights ↦
               match x.val with | Sum.inr p => p.2.1 | Sum.inl _ => 0) h
             dsimp only at this; omega)⟩
        rw [hIoo] at hmem; exact hmem
      · have hmem : evInl ⟨spine.getD (i₁.1 + 1) 0, hs_lt (i₁.1 + 1) (by omega)⟩ ∈
            Set.Ioo (evInr i₁ j₁) (evInr i₂ j₂) := by
          refine ⟨lt_of_le_of_ne (show (evInr i₁ j₁ : ExpandedVert k spine weights) ≤
              evInl ⟨spine.getD (i₁.1 + 1) 0, hs_lt (i₁.1 + 1) (by omega)⟩ from
              hr _ (hs_lt (i₁.1 + 1) (by omega))) (by intro h; cases h),
            lt_of_le_of_ne (show (evInl ⟨spine.getD (i₁.1 + 1) 0, hs_lt (i₁.1 + 1) (by omega)⟩ :
              ExpandedVert k spine weights) ≤ evInr i₂ j₂ from ?_) (by intro h; cases h)⟩
          by_cases heq : i₁.1 + 1 = i₂.1
          · change witLe k adjBits (spine.getD (i₁.1 + 1) 0) (spine.getD i₂.1 0) = true
            rw [heq]
            exact hr _ (hs_lt i₂.1 (by omega))
          · exact (spine_lt_chain k adjBits spine hsp_lt htr ha hstep
              (show i₁.1 + 1 < i₂.1 by omega) (by omega)).1
        rw [hIoo] at hmem; exact (Set.notMem_empty _ hmem).elim
    · rintro ⟨rfl, hj⟩
      refine ⟨lt_of_le_of_ne (show (evInr i₁ j₁ : ExpandedVert k spine weights) ≤ evInr i₁ j₂ from
          Or.inl ⟨rfl, by omega⟩) (fun h ↦ by
        have := congrArg (fun x : ExpandedVert k spine weights ↦
          match x.val with | Sum.inr p => p.2.1 | Sum.inl _ => 0) h
        dsimp only at this; omega), Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
      rcases z with ⟨w | ⟨i', j'⟩⟩
      · have h1 : witLe k adjBits (spine.getD (i₁.1 + 1) 0) w.1 = true := hz.1.1
        have h2 : witLe k adjBits w.1 (spine.getD i₁.1 0) = true := hz.2.1
        have ⟨hs, hne⟩ := hstep i₁.1 i₁.2
        have h3 := htr _ (hs_lt (i₁.1 + 1) (by omega)) w.1 w.2 _ (hs_lt i₁.1 (by omega)) h1 h2
        exact hne (ha _ (hs_lt i₁.1 (by omega)) _ (hs_lt (i₁.1 + 1) (by omega)) hs h3)
      · rcases hz.1.1 with ⟨rfl, h1⟩ | h1 <;> rcases hz.2.1 with ⟨h2eq, h2⟩ | h2
        · have hne1 : j₁.1 ≠ j'.1 := fun heq ↦
            hz.1.ne (congrArg (evInr i₁) (Fin.ext heq))
          have hne2 : j'.1 ≠ j₂.1 := fun heq ↦
            hz.2.ne (congrArg (evInr i₁) (Fin.ext heq))
          omega
        · omega
        · rw [h2eq] at h1; omega
        · omega
  · rw [covBy_iff_Ioo_eq]
    constructor
    · rintro ⟨hlt, hIoo⟩
      have h1 : witLe k adjBits (spine.getD (i.1 + 1) 0) v.1 = true := hlt.1
      have hj_last : j.1 + 1 = weights.getD i.1 0 - 1 := by
        by_contra hj
        have hj1 : j.1 + 1 < weights.getD i.1 0 - 1 := by have := j.2; omega
        have hmem : evInr i ⟨j.1 + 1, hj1⟩ ∈ Set.Ioo (evInr i j) (evInl v) :=
          ⟨lt_of_le_of_ne (show (evInr i j : ExpandedVert k spine weights) ≤
              evInr i ⟨j.1 + 1, hj1⟩ from Or.inl ⟨rfl, by dsimp only; omega⟩) (fun h ↦ by
             have := congrArg (fun x : ExpandedVert k spine weights ↦
               match x.val with | Sum.inr p => p.2.1 | Sum.inl _ => 0) h
             dsimp only at this; omega),
           lt_of_le_of_ne (show (evInr i ⟨j.1 + 1, hj1⟩ : ExpandedVert k spine weights) ≤
              evInl v from h1) (by intro h; cases h)⟩
        rw [hIoo] at hmem; exact hmem
      have hsv : v.1 = spine.getD (i.1 + 1) 0 := by
        by_contra hne
        have hmem : evInl ⟨spine.getD (i.1 + 1) 0, hs_lt (i.1 + 1) (by omega)⟩ ∈
            Set.Ioo (evInr i j) (evInl v) :=
          ⟨lt_of_le_of_ne (show (evInr i j : ExpandedVert k spine weights) ≤
              evInl ⟨spine.getD (i.1 + 1) 0, hs_lt (i.1 + 1) (by omega)⟩ from
              hr _ (hs_lt (i.1 + 1) (by omega))) (by intro h; cases h),
           lt_of_le_of_ne (show (evInl ⟨spine.getD (i.1 + 1) 0, hs_lt (i.1 + 1) (by omega)⟩ :
              ExpandedVert k spine weights) ≤ evInl v from h1)
             (fun h ↦ hne (congrArg Fin.val (Sum.inl.inj (congrArg ExpandedVert.val h))).symm)⟩
        rw [hIoo] at hmem; exact hmem
      exact ⟨hj_last, hsv⟩
    · rintro ⟨hj_last, hsv⟩
      refine ⟨lt_of_le_of_ne (show (evInr i j : ExpandedVert k spine weights) ≤ evInl v from
          show witLe k adjBits (spine.getD (i.1 + 1) 0) v.1 = true from hsv ▸ hr v.1 v.2)
          (by intro h; cases h),
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_⟩
      rcases z with ⟨w | ⟨i', j'⟩⟩
      · have heq : w.1 = v.1 := ha w.1 w.2 v.1 v.2 hz.2.1 (hsv ▸ hz.1.1)
        exact hz.2.ne (congrArg evInl (Fin.ext heq))
      · rcases hz.1.1 with ⟨rfl, hj'⟩ | hi'
        · have hne : j.1 ≠ j'.1 := fun heq ↦
            hz.1.ne (congrArg (evInr i) (Fin.ext heq))
          omega
        · have ⟨hs, hne⟩ := spine_lt_chain k adjBits spine hsp_lt htr ha hstep hi' (by omega)
          have h1 : witLe k adjBits (spine.getD (i'.1 + 1) 0) (spine.getD (i.1 + 1) 0) = true :=
            hsv ▸ hz.2.1
          have h2 : witLe k adjBits (spine.getD i.1 0) (spine.getD (i'.1 + 1) 0) = true :=
            (spine_lt_chain k adjBits spine hsp_lt htr ha hstep (show i.1 < i'.1 + 1 by omega)
              (by omega)).1
          have ⟨hs2, hne2⟩ := spine_lt_chain k adjBits spine hsp_lt htr ha hstep
            (show i.1 + 1 < i'.1 + 1 by omega) (by omega)
          exact hne2 (ha _ (hs_lt (i.1 + 1) (by omega)) _ (hs_lt (i'.1 + 1) (by omega)) hs2 h1)

private def witDigraph (k : ℕ) (adjBits : List Bool) (spine : List ℕ) : Digraph (Fin k) where
  Adj u v := witHasEdge k adjBits spine u.1 v.1 = true

private def witWalkWeight (spine weights : List ℕ) {k : ℕ} {adjBits : List Bool} :
    {u v : Fin k} → TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (t := w) (x := z) p _ =>
    witWalkWeight spine weights p + witEdgeWeight spine weights w.1 z.1

private lemma witDigraph_adj_lt {k : ℕ} {adjBits : List Bool} {spine : List ℕ}
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0)
    {u v : Fin k} (hadj : (witDigraph k adjBits spine).Adj u v) :
    witLe k adjBits u.1 v.1 = true ∧ u.1 ≠ v.1 := by
  have h := (witHasEdge_iff k adjBits spine u.1 v.1).mp hadj
  rcases h with ⟨i, hi, hu, hv⟩ | ⟨h1, h2, _⟩
  · rw [← hu, ← hv]; exact hstep i hi
  · exact ⟨h1, h2⟩

private lemma witDigraph_isAcyclic {k : ℕ} {adjBits : List Bool} {spine : List ℕ}
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0) :
    (witDigraph k adjBits spine).IsAcyclic := by
  intro u p
  have hreach : ∀ {a b : Fin k},
      Relation.TransGen (witDigraph k adjBits spine).Adj a b →
        witLe k adjBits a.1 b.1 = true ∧ a.1 ≠ b.1 := by
    intro a b hab
    induction hab with
    | single h => exact witDigraph_adj_lt hstep h
    | @tail b c _ hbc ih =>
      have ⟨h2, hne2⟩ := witDigraph_adj_lt hstep hbc
      refine ⟨htr _ a.2 _ b.2 _ c.2 ih.1 h2, fun heq ↦ ?_⟩
      rw [heq] at ih
      exact hne2 (ha _ b.2 _ c.2 h2 ih.1)
  exact (hreach p).2 rfl

private lemma witWalk_length_lt {k : ℕ} {adjBits : List Bool} {spine : List ℕ}
    (hacyc : (witDigraph k adjBits spine).IsAcyclic) {u v : Fin k}
    (p : TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom u v) : p.length < k := by
  have hnd : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp (hacyc.isPath_arrowWalk p)
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length _ ⟨(witDigraph k adjBits spine).AdjHom⟩ u v p
  have hle : p.vertices.length ≤ Fintype.card (Fin k) := hnd.length_le_card
  simp only [Fintype.card_fin] at hle
  omega

private lemma polyMatrix_fixedPoint_formula {k : ℕ}
    (A_wit M_mat : Matrix (Fin k) (Fin k) (Polynomial ℕ))
    (hpow : A_wit ^ k = 0) (hfp : M_mat = 1 + A_wit * M_mat) :
    M_mat = ∑ r ∈ Finset.range k, A_wit ^ r := by
  have hiter : ∀ r : ℕ, M_mat = (∑ j ∈ Finset.range r, A_wit ^ j) + A_wit ^ r * M_mat := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      conv_lhs => rw [ih]
      rw [Finset.sum_range_succ, add_assoc]
      congr 1
      calc A_wit ^ r * M_mat
        _ = A_wit ^ r * (1 + A_wit * M_mat) := by conv_lhs => rw [hfp]
        _ = A_wit ^ r + A_wit ^ (r + 1) * M_mat := by
            rw [mul_add, mul_one, ← mul_assoc, ← pow_succ]
  have h := hiter k
  rw [hpow, Matrix.zero_mul, add_zero] at h
  exact h

private lemma witAdjMatrix_pow_apply_eq_sum (k : ℕ) (adjBits : List Bool) (spine weights : List ℕ)
    (r : ℕ) (u v : Fin k) :
    let A_wit : Matrix (Fin k) (Fin k) (Polynomial ℕ) :=
      fun x y ↦ if witHasEdge k adjBits spine x.1 y.1 = true then
        Polynomial.monomial (witEdgeWeight spine weights x.1 y.1) 1 else 0
    (A_wit ^ r) u v = ∑ p ∈ (witDigraph k adjBits spine).finsetWalkLength r u v,
      Polynomial.monomial (witWalkWeight spine weights p) 1 := by
  classical
  dsimp only
  set A_wit : Matrix (Fin k) (Fin k) (Polynomial ℕ) :=
    fun x y ↦ if witHasEdge k adjBits spine x.1 y.1 = true then
      Polynomial.monomial (witEdgeWeight spine weights x.1 y.1) 1 else 0
  induction r generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      rw [Matrix.one_apply_eq, (witDigraph k adjBits spine).finsetWalkLength_zero_self]
      simp [witWalkWeight]
    · rw [Matrix.one_apply_ne huv, Digraph.finsetWalkLength_zero_of_ne _ huv]
      simp
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply, Digraph.finsetWalkLength_succ]
    rw [@Finset.sum_biUnion _ _ _ _ _
      (fun a b ↦ @Quiver.Path.instDecidableEq (Fin k) { Hom := (witDigraph k adjBits spine).AdjHom }
        (fun x y ↦ Classical.propDecidable (x = y))
        (fun _ _ x y ↦ Classical.propDecidable (x = y)) u v a b)]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [ih u w]
      by_cases hwv : (witDigraph k adjBits spine).Adj w v
      · have h_if : A_wit w v = Polynomial.monomial (witEdgeWeight spine weights w.1 v.1) 1 := by
          simp [A_wit, show witHasEdge k adjBits spine w.1 v.1 = true from hwv]
        rw [h_if]
        split_ifs
        rw [Finset.sum_mul, Finset.sum_map]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change Polynomial.monomial (witWalkWeight spine weights p) 1 *
            Polynomial.monomial (witEdgeWeight spine weights w.1 v.1) 1 =
          Polynomial.monomial (witWalkWeight spine weights (p.cons ⟨hwv⟩)) 1
        rw [witWalkWeight, Polynomial.monomial_mul_monomial, mul_one]
      · have h_if : A_wit w v = 0 := by simp [A_wit, Bool.eq_false_iff.mpr hwv]
        rw [h_if]
        split_ifs
        rw [Finset.sum_empty, mul_zero]
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      split_ifs at hp₁ with hw₁
      · split_ifs at hp₂ with hw₂
        · simp only [Finset.mem_map] at hp₁ hp₂
          rcases hp₁ with ⟨q₁, _, hq₁⟩; rcases hp₂ with ⟨q₂, _, hq₂⟩
          have htl := congrArg (@Quiver.Path.toList _ ⟨(witDigraph k adjBits spine).AdjHom⟩ u v)
            (hq₁.trans hq₂.symm)
          change w₁ :: @Quiver.Path.toList _ ⟨(witDigraph k adjBits spine).AdjHom⟩ u w₁ q₁ =
            w₂ :: @Quiver.Path.toList _ ⟨(witDigraph k adjBits spine).AdjHom⟩ u w₂ q₂ at htl
          exact hne (List.cons_eq_cons.mp htl).1
        · exact (Finset.notMem_empty p hp₂).elim
      · exact (Finset.notMem_empty p hp₁).elim

private lemma witAdjMatrix_pow_k_eq_zero (k : ℕ) (adjBits : List Bool) (spine weights : List ℕ)
    (hacyc : (witDigraph k adjBits spine).IsAcyclic) :
    let A_wit : Matrix (Fin k) (Fin k) (Polynomial ℕ) :=
      fun x y ↦ if witHasEdge k adjBits spine x.1 y.1 = true then
        Polynomial.monomial (witEdgeWeight spine weights x.1 y.1) 1 else 0
    A_wit ^ k = 0 := by
  dsimp only
  apply Matrix.ext
  intro u v
  simp only [Matrix.zero_apply]
  rw [witAdjMatrix_pow_apply_eq_sum k adjBits spine weights k u v]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Digraph.mem_finsetWalkLength_iff] at hp
  exact absurd hp (witWalk_length_lt hacyc p).ne

private lemma arrowWalk_eq_of_vertices {V : Type*} {D : Digraph V} {u v : V}
    {p₁ p₂ : TauCeti.ArrowWalk D.AdjHom u v} (h : p₁.vertices = p₂.vertices) : p₁ = p₂ :=
  TauCeti.ArrowWalk.vertices_injective h

private lemma arrowWalk_length_nil {V : Type*} {D : Digraph V} (u : V) :
    TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk D.AdjHom u u) = 0 :=
  rfl

private lemma arrowWalk_length_cons {V : Type*} {D : Digraph V} {u v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) :
    TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons p e) = TauCeti.ArrowWalk.length p + 1 :=
  rfl

private lemma arrowWalk_vertices_ne_nil {V : Type*} {D : Digraph V} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) : q.vertices ≠ [] := by
  cases q <;> simp

private lemma arrowWalk_vertices_head? {V : Type*} {D : Digraph V} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) : q.vertices.head? = some u := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction q with
  | nil => simp
  | cons q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.head?_append_of_ne_nil _ (arrowWalk_vertices_ne_nil q), ih]

private lemma arrowWalk_vertices_length {V : Type*} {D : Digraph V} {u v : V}
    (q : TauCeti.ArrowWalk D.AdjHom u v) : q.vertices.length = q.length + 1 :=
  @Quiver.Path.vertices_length _ ⟨D.AdjHom⟩ u v q

private def arrowWalkAppend {V : Type*} {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∀ {w : V}, TauCeti.ArrowWalk D.AdjHom v w → TauCeti.ArrowWalk D.AdjHom u w
  | _, .nil _ => p
  | _, .cons q e => (arrowWalkAppend p q).cons e

private lemma arrowWalkAppend_length {V : Type*} {D : Digraph V} {u v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (q : TauCeti.ArrowWalk D.AdjHom v w) :
    (arrowWalkAppend p q).length = p.length + q.length := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction q with
  | nil => simp [arrowWalkAppend]
  | cons q e ih =>
    dsimp only [TauCeti.ArrowWalk.length] at ih ⊢
    rw [arrowWalkAppend, Quiver.Path.length_cons, Quiver.Path.length_cons, ih]
    omega

private lemma arrowWalkAppend_vertices {V : Type*} {D : Digraph V} {u v w : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (q : TauCeti.ArrowWalk D.AdjHom v w) :
    (arrowWalkAppend p q).vertices = p.vertices ++ q.vertices.tail := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction q with
  | nil => simp [arrowWalkAppend]
  | cons q e ih =>
    simp only [arrowWalkAppend, TauCeti.ArrowWalk.vertices_cons, ih, List.concat_eq_append]
    rw [List.tail_append_of_ne_nil (arrowWalk_vertices_ne_nil q), List.append_assoc]

private noncomputable def expandEdgeWalk {k : ℕ} {adjBits : List Bool} {spine weights : List ℕ}
    (hsp_lt : ∀ u ∈ spine, u < k) (hr : ∀ u < k, witLe k adjBits u u = true)
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0)
    (hwt_pos : ∀ wt ∈ weights, 1 ≤ wt) (hwt_len : weights.length = spine.length - 1)
    (hsp_wt : ∀ i < spine.length - 1, 2 ≤ weights.getD i 0 ∨
      ∀ z < k, ¬ (witLe k adjBits (spine.getD i 0) z = true ∧ spine.getD i 0 ≠ z ∧
        witLe k adjBits z (spine.getD (i + 1) 0) = true ∧ z ≠ spine.getD (i + 1) 0))
    {u v : Fin k} (hadj : (witDigraph k adjBits spine).Adj u v) :
    let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
    {q : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
      (evInl u) (evInl v) //
      q.length = witEdgeWeight spine weights u.1 v.1 ∧
      ∀ x ∈ q.vertices.tail.dropLast, ∃ i j, x = evInr i j} := by
  classical
  let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
  have hcov := @expanded_covBy_specs k adjBits spine weights hsp_lt hr ha htr hstep
  have hinj : ∀ i < spine.length - 1, ∀ j < spine.length - 1,
      spine.getD i 0 = spine.getD j 0 → i = j := by
    intro i hi j hj heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (spine_lt_chain k adjBits spine hsp_lt htr ha hstep hij (by omega)).2
    · rfl
    · exact absurd heq.symm (spine_lt_chain k adjBits spine hsp_lt htr ha hstep hji (by omega)).2
  by_cases hsp : ∃ i < spine.length - 1, spine.getD i 0 = u.1 ∧ spine.getD (i + 1) 0 = v.1
  · let i := Classical.choose hsp
    have hi_spec := Classical.choose_spec hsp
    have hi : i < spine.length - 1 := hi_spec.1
    have hu_eq : spine.getD i 0 = u.1 := hi_spec.2.1
    have hv_eq : spine.getD (i + 1) 0 = v.1 := hi_spec.2.2
    have hweq : witEdgeWeight spine weights u.1 v.1 = weights.getD i 0 := by
      rw [← hu_eq, ← hv_eq]; exact witEdgeWeight_of_spine hinj hi
    have hwtp : 1 ≤ weights.getD i 0 := by
      have hiw : i < weights.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
      exact hwt_pos _ (List.getElem_mem hiw)
    by_cases hwt2 : 2 ≤ weights.getD i 0
    · let iFin : Fin (spine.length - 1) := ⟨i, hi⟩
      have hwalk : ∀ m (hm : m < weights.getD i 0 - 1),
          ∃ q : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
            (evInl u) (evInr iFin ⟨m, hm⟩),
            q.length = m + 1 ∧ ∀ x ∈ q.vertices.tail, ∃ i' j', x = evInr i' j' := by
        intro m
        induction m with
        | zero =>
          intro hm0
          have h0 : evInl u ⋖ evInr iFin ⟨0, hm0⟩ :=
            (hcov.2.1 u iFin ⟨0, hm0⟩).mpr ⟨hu_eq.symm, rfl⟩
          exact ⟨TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (evInl u)) ⟨h0⟩, by
            rw [arrowWalk_length_cons, arrowWalk_length_nil], fun x hx ↦ by
            simp only [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
              List.concat_eq_append, List.singleton_append, List.tail_cons,
              List.mem_singleton] at hx
            subst hx; exact ⟨iFin, ⟨0, hm0⟩, rfl⟩⟩
        | succ m ih =>
          intro hm1_lt
          obtain ⟨q', hq'len, hq'mem⟩ := ih (by omega)
          have hm_fin : m < weights.getD iFin.1 0 - 1 := by dsimp only [iFin]; omega
          have hm1_fin : m + 1 < weights.getD iFin.1 0 - 1 := hm1_lt
          have hm1 : evInr iFin ⟨m, hm_fin⟩ ⋖ evInr iFin ⟨m + 1, hm1_fin⟩ :=
            (hcov.2.2.1 iFin ⟨m, hm_fin⟩ iFin ⟨m + 1, hm1_fin⟩).mpr ⟨rfl, rfl⟩
          refine ⟨TauCeti.ArrowWalk.cons q' ⟨hm1⟩, by
            rw [arrowWalk_length_cons, hq'len], fun x hx ↦ ?_⟩
          rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at hx
          have htail : (q'.vertices ++ [evInr iFin ⟨m + 1, hm1_fin⟩]).tail =
              q'.vertices.tail ++ [evInr iFin ⟨m + 1, hm1_fin⟩] :=
            List.tail_append_of_ne_nil (arrowWalk_vertices_ne_nil q')
          rw [htail, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · exact hq'mem x hx'
          · exact ⟨iFin, ⟨m + 1, hm1_fin⟩, rfl⟩
      have hm_lt : weights.getD i 0 - 2 < weights.getD i 0 - 1 := by omega
      let q' := Classical.choose (hwalk (weights.getD i 0 - 2) hm_lt)
      have hq' := Classical.choose_spec (hwalk (weights.getD i 0 - 2) hm_lt)
      have hlast : evInr iFin ⟨weights.getD i 0 - 2, hm_lt⟩ ⋖ evInl v :=
        (hcov.2.2.2 iFin ⟨weights.getD i 0 - 2, hm_lt⟩ v).mpr
          ⟨by dsimp only [iFin]; omega, hv_eq.symm⟩
      refine ⟨TauCeti.ArrowWalk.cons q' ⟨hlast⟩, by
        rw [arrowWalk_length_cons, hweq, hq'.1]; omega, fun x hx ↦ ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append] at hx
      rw [List.tail_append_of_ne_nil (arrowWalk_vertices_ne_nil q'), List.dropLast_concat] at hx
      exact hq'.2 x hx
    · have hwt1 : weights.getD i 0 = 1 := by omega
      have hcov_sp : ∀ z < k, ¬ (witLe k adjBits (spine.getD i 0) z = true ∧ spine.getD i 0 ≠ z ∧
          witLe k adjBits z (spine.getD (i + 1) 0) = true ∧ z ≠ spine.getD (i + 1) 0) :=
        (hsp_wt i hi).resolve_left (by omega)
      have ⟨hle_sp, hne_sp⟩ := hstep i hi
      have hcov_uv : evInl u ⋖ evInl v := (hcov.1 u v).mpr
        ⟨hu_eq ▸ hv_eq ▸ hle_sp, hu_eq ▸ hv_eq ▸ hne_sp, fun z hz ↦ hu_eq ▸ hv_eq ▸ hcov_sp z hz,
         fun j ⟨hj1, hj2, hjwt⟩ ↦ by
           have : j.1 = i := hinj j.1 j.2 i hi (hj1.trans hu_eq.symm)
           rw [this] at hjwt; omega⟩
      refine ⟨TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (evInl u)) ⟨hcov_uv⟩, by
        rw [arrowWalk_length_cons, arrowWalk_length_nil, hweq, hwt1],
        fun x hx ↦ by simp at hx⟩
  · have hweq : witEdgeWeight spine weights u.1 v.1 = 1 :=
      witEdgeWeight_of_not_spine spine weights u.1 v.1 hsp
    have hcov_edge := ((witHasEdge_iff k adjBits spine u.1 v.1).mp hadj).resolve_left hsp
    have hcov_uv : evInl u ⋖ evInl v := (hcov.1 u v).mpr
      ⟨hcov_edge.1, hcov_edge.2.1, hcov_edge.2.2, fun i ⟨h1, h2, _⟩ ↦ hsp ⟨i.1, i.2, h1, h2⟩⟩
    refine ⟨TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (evInl u)) ⟨hcov_uv⟩, by
      rw [arrowWalk_length_cons, arrowWalk_length_nil, hweq],
      fun x hx ↦ by simp at hx⟩

private noncomputable def expWalk {k : ℕ} {adjBits : List Bool} {spine weights : List ℕ}
    (hsp_lt : ∀ u ∈ spine, u < k) (hr : ∀ u < k, witLe k adjBits u u = true)
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0)
    (hwt_pos : ∀ wt ∈ weights, 1 ≤ wt) (hwt_len : weights.length = spine.length - 1)
    (hsp_wt : ∀ i < spine.length - 1, 2 ≤ weights.getD i 0 ∨
      ∀ z < k, ¬ (witLe k adjBits (spine.getD i 0) z = true ∧ spine.getD i 0 ≠ z ∧
        witLe k adjBits z (spine.getD (i + 1) 0) = true ∧ z ≠ spine.getD (i + 1) 0)) :
    ∀ {a b : Fin k}, TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom a b →
    let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
    TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom (evInl a) (evInl b)
  | a, _, .nil _ => TauCeti.ArrowWalk.nil (evInl a)
  | _, _, .cons p e =>
    arrowWalkAppend (expWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt p)
      (expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt e.1).1

private lemma expanded_walk_bij {k : ℕ} {adjBits : List Bool} {spine weights : List ℕ}
    (hsp_lt : ∀ u ∈ spine, u < k) (hr : ∀ u < k, witLe k adjBits u u = true)
    (ha : ∀ u < k, ∀ v < k, witLe k adjBits u v = true → witLe k adjBits v u = true → u = v)
    (htr : ∀ u < k, ∀ v < k, ∀ z < k,
      witLe k adjBits u v = true → witLe k adjBits v z = true → witLe k adjBits u z = true)
    (hstep : ∀ i < spine.length - 1,
      witLe k adjBits (spine.getD i 0) (spine.getD (i + 1) 0) = true ∧
        spine.getD i 0 ≠ spine.getD (i + 1) 0)
    (hwt_pos : ∀ wt ∈ weights, 1 ≤ wt) (hwt_len : weights.length = spine.length - 1)
    (hsp_wt : ∀ i < spine.length - 1, 2 ≤ weights.getD i 0 ∨
      ∀ z < k, ¬ (witLe k adjBits (spine.getD i 0) z = true ∧ spine.getD i 0 ≠ z ∧
        witLe k adjBits z (spine.getD (i + 1) 0) = true ∧ z ≠ spine.getD (i + 1) 0))
    (u v : Fin k) (d : ℕ) :
    let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
    let _ := instFintypeExpandedVert k spine weights
    Fintype.card {p : Σ r : Fin k, {p : TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom u v //
      p.length = r.1} // witWalkWeight spine weights p.2.1 = d} =
    Fintype.card {q : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
      (evInl u) (evInl v) // q.length = d} := by
  classical
  let _ := mkExpandedPartialOrder k adjBits spine weights hsp_lt hr ha htr hstep
  let _ := instFintypeExpandedVert k spine weights
  have hacyc := witDigraph_isAcyclic ha htr hstep
  have hcov := @expanded_covBy_specs k adjBits spine weights hsp_lt hr ha htr hstep
  have hinj : ∀ i₁ < spine.length - 1, ∀ j₁ < spine.length - 1,
      spine.getD i₁ 0 = spine.getD j₁ 0 → i₁ = j₁ := fun i₁ hi₁ j₁ hj₁ heq ↦ by
    rcases lt_trichotomy i₁ j₁ with hlt | rfl | hgt
    · exact absurd heq (spine_lt_chain k adjBits spine hsp_lt htr ha hstep hlt (by omega)).2
    · rfl
    · exact absurd heq.symm (spine_lt_chain k adjBits spine hsp_lt htr ha hstep hgt (by omega)).2
  let expW : ∀ {a b : Fin k},
      TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom a b →
      TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
        (evInl a) (evInl b) :=
    expWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt
  have expW_len : ∀ {a b : Fin k} (p : TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom a b),
      (expW p).length = witWalkWeight spine weights p := by
    intro a b p
    induction p with
    | nil =>
      simp only [expW, expWalk, witWalkWeight]
      rfl
    | @cons w z p e ih =>
      dsimp only [expW] at ih
      simp only [expW, expWalk, witWalkWeight]
      rw [arrowWalkAppend_length, ih,
        (expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt e.1).2.1]
  let projectInl (l : List (ExpandedVert k spine weights)) : List (Fin k) :=
    l.filterMap fun x ↦ match x.val with | Sum.inl w => some w | Sum.inr _ => none
  have hproject_edge : ∀ {a b : Fin k} (hadj : (witDigraph k adjBits spine).Adj a b),
      projectInl (expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt hadj).1.vertices =
        [a, b] := by
    intro a b hadj
    set seg := expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt hadj
    have hne : seg.1.vertices ≠ [] := arrowWalk_vertices_ne_nil seg.1
    cases hv : seg.1.vertices with
    | nil => exact absurd hv hne
    | cons hd tl =>
      have hhd : hd = evInl a := by
        have hhead := arrowWalk_vertices_head? seg.1
        rw [hv, List.head?_cons] at hhead
        exact Option.some.inj hhead
      subst hhd
      have htl_ne : tl ≠ [] := by
        intro hnil
        have hlen1 : seg.1.vertices.length = 1 := by simp [hv, hnil]
        have hlen2 : seg.1.vertices.length = seg.1.length + 1 := arrowWalk_vertices_length seg.1
        have hpos_wt : 1 ≤ seg.1.length := by
          rw [seg.2.1]
          have h := (witHasEdge_iff k adjBits spine a.1 b.1).mp hadj
          rcases h with ⟨i, hi, ha_eq, hb_eq⟩ | ⟨_, _, _⟩
          · have hiw : i < weights.length := by omega
            rw [← ha_eq, ← hb_eq, witEdgeWeight_of_spine hinj hi,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
            exact hwt_pos _ (List.getElem_mem hiw)
          · by_cases hsp : ∃ i < spine.length - 1,
                spine.getD i 0 = a.1 ∧ spine.getD (i + 1) 0 = b.1
            · obtain ⟨i, hi, ha_eq, hb_eq⟩ := hsp
              have hiw : i < weights.length := by omega
              rw [← ha_eq, ← hb_eq, witEdgeWeight_of_spine hinj hi,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
              exact hwt_pos _ (List.getElem_mem hiw)
            · rw [witEdgeWeight_of_not_spine spine weights a.1 b.1 hsp]
        omega
      have hsplit := List.dropLast_append_getLast htl_ne
      have hlast_eq : tl.getLast htl_ne = evInl b := by
        have hgl := @TauCeti.ArrowWalk.vertices_getLast? _ (coveringDigraph _).AdjHom
          (evInl a) (evInl b) seg.1
        rw [hv, ← hsplit, ← List.cons_append, List.getLast?_concat] at hgl
        exact Option.some.inj hgl
      have hmid : ∀ x ∈ tl.dropLast, ∃ i j, x = evInr i j := fun x hx ↦
        seg.2.2 x (by rw [hv, List.tail_cons]; exact hx)
      have hflt : tl.dropLast.filterMap (fun x : ExpandedVert k spine weights ↦
          match x.val with | Sum.inl w => some w | Sum.inr _ => none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x hx
        obtain ⟨i, j, rfl⟩ := hmid x hx
        rfl
      have htl_eq : tl = tl.dropLast ++ [evInl b] := by rw [← hlast_eq]; exact hsplit.symm
      rw [show projectInl (evInl a :: tl) = a :: projectInl tl by rfl, htl_eq]
      simp only [projectInl, List.filterMap_append, hflt, List.nil_append]
      rfl
  have hproject : ∀ {a b : Fin k} (p : TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom a b),
      projectInl (expW p).vertices = p.vertices := by
    intro a b p
    induction p with
    | nil =>
      simp only [expW, expWalk, TauCeti.ArrowWalk.vertices_nil, projectInl]
      rfl
    | @cons w z p e ih =>
      dsimp only [expW] at ih
      simp only [expW, expWalk]
      rw [arrowWalkAppend_vertices]
      set seg := (expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt e.1).1
      have hne_seg : seg.vertices ≠ [] := arrowWalk_vertices_ne_nil seg
      cases hv_seg : seg.vertices with
      | nil => exact absurd hv_seg hne_seg
      | cons hd tl =>
        have hhd : hd = evInl w := by
          have hhead := arrowWalk_vertices_head? seg
          rw [hv_seg, List.head?_cons] at hhead
          exact Option.some.inj hhead
        have hpe := hproject_edge e.1
        rw [hv_seg, hhd] at hpe
        have hpe' : projectInl tl = [z] := by
          simpa [projectInl] using congrArg List.tail hpe
        rw [List.tail_cons, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
        have hfa :
            projectInl ((expWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt p).vertices ++ tl) =
              projectInl (expWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt p).vertices ++
                projectInl tl :=
          List.filterMap_append ..
        rw [hfa, ih, hpe']
  have hexp_inj : ∀ {a b : Fin k}
      {p₁ p₂ : TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom a b},
      expW p₁ = expW p₂ → p₁ = p₂ := by
    intro a b p₁ p₂ h
    apply TauCeti.ArrowWalk.vertices_injective
    have hv := congrArg (fun q ↦ projectInl q.vertices) h
    rwa [hproject p₁, hproject p₂] at hv
  have hexp_surj : ∀ (n : ℕ) (a b : Fin k)
      (q : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
        (evInl a) (evInl b)),
      q.length ≤ n →
        ∃ p : TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom a b, expW p = q := by
    intro n
    induction n with
    | zero =>
      intro a b q hq
      cases q with
      | nil => exact ⟨TauCeti.ArrowWalk.nil a, by simp only [expW, expWalk]⟩
      | @cons _ _ q' e =>
        rw [arrowWalk_length_cons] at hq
        omega
    | succ n ih =>
      intro a b q hq
      cases q with
      | nil => exact ⟨TauCeti.ArrowWalk.nil a, by simp only [expW, expWalk]⟩
      | @cons x _ q₁ e₁ =>
        rcases x with ⟨w | ⟨i, j⟩⟩
        · have hcov_wv : evInl w ⋖ evInl b := e₁.1
          have hadj_wb : (witDigraph k adjBits spine).Adj w b := by
            change witHasEdge k adjBits spine w.1 b.1 = true
            rw [witHasEdge_iff]
            have hc := (hcov.1 w b).mp hcov_wv
            exact Or.inr ⟨hc.1, hc.2.1, hc.2.2.1⟩
          have hq1_le : TauCeti.ArrowWalk.length q₁ ≤ n := by
            rw [arrowWalk_length_cons] at hq
            omega
          obtain ⟨p₁, hp₁⟩ := ih a w q₁ hq1_le
          have hweq : witEdgeWeight spine weights w.1 b.1 = 1 := by
            by_cases hsp : ∃ i < spine.length - 1,
                spine.getD i 0 = w.1 ∧ spine.getD (i + 1) 0 = b.1
            · obtain ⟨i, hi, hw_eq, hb_eq⟩ := hsp
              rw [← hw_eq, ← hb_eq, witEdgeWeight_of_spine hinj hi]
              have hnot2 : ¬ 2 ≤ weights.getD i 0 := fun h2 ↦
                ((hcov.1 w b).mp hcov_wv).2.2.2 ⟨i, hi⟩ ⟨hw_eq, hb_eq, h2⟩
              have hiw : i < weights.length := by omega
              have h1 : 1 ≤ weights.getD i 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
                exact hwt_pos _ (List.getElem_mem hiw)
              omega
            · exact witEdgeWeight_of_not_spine spine weights w.1 b.1 hsp
          refine ⟨TauCeti.ArrowWalk.cons p₁ ⟨hadj_wb⟩, arrowWalk_eq_of_vertices ?_⟩
          simp only [expW, expWalk]
          dsimp only [expW] at hp₁
          rw [arrowWalkAppend_vertices, hp₁]
          set hseg := expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt hadj_wb
          have hlen_seg : hseg.1.length = 1 := by rw [hseg.2.1, hweq]
          cases hsg : hseg.1 with
          | nil =>
            rw [hsg, arrowWalk_length_nil] at hlen_seg
            omega
          | @cons y _ q_nil e_last =>
            have h0 : TauCeti.ArrowWalk.length q_nil = 0 := by
              rw [hsg, arrowWalk_length_cons] at hlen_seg
              omega
            cases q_nil with
            | nil =>
              rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
                TauCeti.ArrowWalk.vertices_cons]
              simp
            | @cons _ _ q'' e'' =>
              rw [arrowWalk_length_cons] at h0
              omega
        · have hcov_end := (hcov.2.2.2 i j b).mp e₁.1
          have hpeel : ∀ (m : ℕ) (j' : Fin (weights.getD i.1 0 - 1)), j'.1 = m →
              ∀ (r : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
                (evInl a) (evInr i j')),
                ∃ (u_sp : Fin k)
                  (r₀ : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
                    (evInl a) (evInl u_sp))
                  (r₁ : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
                    (evInl u_sp) (evInr i j')),
                  u_sp.1 = spine.getD i.1 0 ∧
                    r₀.length + m + 1 = r.length ∧ r = arrowWalkAppend r₀ r₁ := by
            intro m
            induction m with
            | zero =>
              intro j' hj' r
              cases r with
              | @cons y _ r₀ e₀ =>
                rcases y with ⟨u_sp | ⟨i', j''⟩⟩
                · have hcu := (hcov.2.1 u_sp i j').mp e₀.1
                  refine ⟨u_sp, r₀, TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (evInl u_sp)) e₀,
                    hcu.1, by
                      change TauCeti.ArrowWalk.length r₀ + 0 + 1 =
                        TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons r₀ e₀)
                      rw [arrowWalk_length_cons],
                    arrowWalk_eq_of_vertices ?_⟩
                  rw [arrowWalkAppend_vertices]
                  simp only [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
                    List.concat_eq_append, List.singleton_append, List.tail_cons]
                · have hc' := (hcov.2.2.1 i' j'' i j').mp e₀.1
                  omega
            | succ m ih_m =>
              intro j' hj' r
              cases r with
              | @cons y _ r' e' =>
                rcases y with ⟨u' | ⟨i', j''⟩⟩
                · have hc' := (hcov.2.1 u' i j').mp e'.1
                  omega
                · have hc' := (hcov.2.2.1 i' j'' i j').mp e'.1
                  obtain rfl : i' = i := hc'.1
                  obtain ⟨u_sp, r₀, r₁, hu_sp, hlen_r, hr_eq⟩ := ih_m j'' (by omega) r'
                  refine ⟨u_sp, r₀, TauCeti.ArrowWalk.cons r₁ e', hu_sp, by
                    change TauCeti.ArrowWalk.length r₀ + (m + 1) + 1 =
                      TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons r' e')
                    rw [arrowWalk_length_cons]; omega,
                    arrowWalk_eq_of_vertices ?_⟩
                  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, hr_eq,
                    arrowWalkAppend_vertices, arrowWalkAppend_vertices,
                    TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                    List.tail_append_of_ne_nil (arrowWalk_vertices_ne_nil r₁), List.append_assoc]
          obtain ⟨u_sp, r₀, r₁, hu_sp, hlen_r, hq1_eq⟩ := hpeel j.1 j rfl q₁
          have hadj_sp : (witDigraph k adjBits spine).Adj u_sp b := by
            change witHasEdge k adjBits spine u_sp.1 b.1 = true
            rw [witHasEdge_iff]
            exact Or.inl ⟨i.1, i.2, hu_sp.symm, hcov_end.2.symm⟩
          have hr₀_len : r₀.length ≤ n := by
            rw [arrowWalk_length_cons] at hq
            change r₀.length + j.1 + 1 = TauCeti.ArrowWalk.length q₁ at hlen_r
            omega
          obtain ⟨p₀, hp₀⟩ := ih a u_sp r₀ hr₀_len
          have hwt_sp : witEdgeWeight spine weights u_sp.1 b.1 = weights.getD i.1 0 := by
            rw [hu_sp, hcov_end.2, witEdgeWeight_of_spine hinj i.2]
          have hseg_eq : TauCeti.ArrowWalk.cons r₁ e₁ =
              (expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt hadj_sp).1 := by
            have hwalk_le : ∀ {x y : ExpandedVert k spine weights}
                (p : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom x y),
                x ≤ y := by
              intro x y p
              induction p with
              | nil => exact le_rfl
              | @cons _ _ p' e' ih' => exact ih'.trans e'.1.lt.le
            set seg := (expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt hadj_sp).1
            have h_len_seg : seg.length = weights.getD i.1 0 :=
              (expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt
                hadj_sp).2.1.trans hwt_sp
            have huniq_step : ∀ {m : ℕ} (j' : Fin (weights.getD i.1 0 - 1)), j'.1 = m →
                ∀ (w₁ w₂ : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
                  (evInl u_sp) (evInr i j')), w₁ = w₂ := by
              intro m
              induction m with
              | zero =>
                intro j' hj' w₁ w₂
                cases w₁ with
                | @cons y₁ _ z₁ e₁' =>
                  cases w₂ with
                  | @cons y₂ _ z₂ e₂' =>
                    have hy₁ : y₁ = evInl u_sp := by
                      rcases y₁ with ⟨u₁ | ⟨i₁, j₁⟩⟩
                      · have h1 := ((hcov.2.1 u₁ i j').mp e₁'.1).1
                        have heq_u : u₁ = u_sp := Fin.ext (h1.trans hu_sp.symm)
                        rw [heq_u]
                      · have := (hcov.2.2.1 i₁ j₁ i j').mp e₁'.1; omega
                    have hy₂ : y₂ = evInl u_sp := by
                      rcases y₂ with ⟨u₂ | ⟨i₂, j₂⟩⟩
                      · have h2 := ((hcov.2.1 u₂ i j').mp e₂'.1).1
                        have heq_u : u₂ = u_sp := Fin.ext (h2.trans hu_sp.symm)
                        rw [heq_u]
                      · have := (hcov.2.2.1 i₂ j₂ i j').mp e₂'.1; omega
                    subst hy₁; subst hy₂
                    cases z₁ with
                    | nil =>
                      cases z₂ with
                      | nil => exact arrowWalk_eq_of_vertices rfl
                      | cons z₂' e_c =>
                        exact absurd ((hwalk_le z₂').trans_lt e_c.1.lt) (lt_irrefl _)
                    | cons z₁' e_c =>
                      exact absurd ((hwalk_le z₁').trans_lt e_c.1.lt) (lt_irrefl _)
              | succ m ih_m =>
                intro j' hj' w₁ w₂
                cases w₁ with
                | @cons y₁ _ z₁ e₁' =>
                  cases w₂ with
                  | @cons y₂ _ z₂ e₂' =>
                    rcases y₁ with ⟨u₁ | ⟨i₁, j₁⟩⟩
                    · have := (hcov.2.1 u₁ i j').mp e₁'.1; omega
                    · rcases y₂ with ⟨u₂ | ⟨i₂, j₂⟩⟩
                      · have := (hcov.2.1 u₂ i j').mp e₂'.1; omega
                      · have h1 := (hcov.2.2.1 i₁ j₁ i j').mp e₁'.1
                        have h2 := (hcov.2.2.1 i₂ j₂ i j').mp e₂'.1
                        have hi₁ : i₁ = i := h1.1
                        have hi₂ : i₂ = i := h2.1
                        subst hi₁; subst hi₂
                        have hj12 : j₁ = j₂ := Fin.ext (by omega)
                        subst hj12
                        have hz := ih_m j₁ (by omega) z₁ z₂
                        subst hz
                        exact arrowWalk_eq_of_vertices (by simp)
            cases hsg : seg with
            | nil =>
              have hpos_wt : 1 ≤ weights.getD i.1 0 := by
                have hiw : i.1 < weights.length := by omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw, Option.getD_some]
                exact hwt_pos _ (List.getElem_mem hiw)
              rw [hsg, arrowWalk_length_nil] at h_len_seg
              omega
            | @cons y_s _ q_s e_s =>
              rcases y_s with ⟨u_s | ⟨i_s, j_s⟩⟩
              · rw [hsg, arrowWalk_length_cons] at h_len_seg
                have hle_wt : 2 ≤ weights.getD i.1 0 := by omega
                exfalso
                have hq_nil : u_s = u_sp := by
                  cases hqs : q_s with
                  | nil => rfl
                  | @cons _ _ q_s' e_s' =>
                    exfalso
                    have hmem := (expandEdgeWalk hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt
                        hadj_sp).2.2
                      (evInl u_s) (by
                        change (evInl u_s) ∈ seg.vertices.tail.dropLast
                        rw [hsg, hqs, TauCeti.ArrowWalk.vertices_cons,
                          TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                          List.concat_eq_append]
                        have hne_q := arrowWalk_vertices_ne_nil q_s'
                        rw [List.tail_append_of_ne_nil (List.append_ne_nil_of_left_ne_nil hne_q _),
                          List.dropLast_concat, List.tail_append_of_ne_nil hne_q]
                        exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
                    obtain ⟨_, _, hc⟩ := hmem; cases hc
                exact ((hcov.1 u_s b).mp e_s.1).2.2.2 i
                  ⟨hu_sp.symm.trans (congrArg Fin.val hq_nil.symm), hcov_end.2.symm, hle_wt⟩
              · have hcs := (hcov.2.2.2 i_s j_s b).mp e_s.1
                have hi_eq : i_s = i := by
                  rcases lt_trichotomy i_s.1 i.1 with h1 | h2 | h3
                  · exact absurd (hcs.2.symm.trans hcov_end.2)
                      (spine_lt_chain k adjBits spine hsp_lt htr ha hstep
                        (show i_s.1 + 1 < i.1 + 1 by omega) (by omega)).2
                  · exact Fin.ext h2
                  · exact absurd (hcov_end.2.symm.trans hcs.2)
                      (spine_lt_chain k adjBits spine hsp_lt htr ha hstep
                        (show i.1 + 1 < i_s.1 + 1 by omega) (by omega)).2
                subst hi_eq
                have hj_eq : j = j_s := Fin.ext (by omega)
                subst hj_eq
                have hq_eq := huniq_step j rfl r₁ q_s
                subst hq_eq
                exact arrowWalk_eq_of_vertices (by simp)
          refine ⟨TauCeti.ArrowWalk.cons p₀ ⟨hadj_sp⟩, arrowWalk_eq_of_vertices ?_⟩
          simp only [expW, expWalk]
          dsimp only [expW] at hp₀
          rw [arrowWalkAppend_vertices, hp₀, ← hseg_eq, hq1_eq,
            TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
            TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
            arrowWalkAppend_vertices,
            List.tail_append_of_ne_nil (arrowWalk_vertices_ne_nil r₁), List.append_assoc]
  let fwd : {p : Σ r : Fin k, {p : TauCeti.ArrowWalk (witDigraph k adjBits spine).AdjHom u v //
      p.length = r.1} // witWalkWeight spine weights p.2.1 = d} →
      {q : TauCeti.ArrowWalk (coveringDigraph (ExpandedVert k spine weights)).AdjHom
        (evInl u) (evInl v) // q.length = d} :=
    fun ⟨⟨_, p, _⟩, hp_d⟩ ↦ ⟨expW p, by rw [expW_len, hp_d]⟩
  refine Fintype.card_of_bijective (f := fwd) ⟨?_, ?_⟩
  · rintro ⟨⟨r₁, p₁, h1⟩, hw1⟩ ⟨⟨r₂, p₂, h2⟩, hw2⟩ hfeq
    have hq_eq : expW p₁ = expW p₂ := congrArg Subtype.val hfeq
    have hp_eq := hexp_inj hq_eq
    subst hp_eq
    have hr_eq : r₁ = r₂ := Fin.ext (h1.symm.trans h2)
    subst hr_eq
    rfl
  · rintro ⟨q, hqd⟩
    obtain ⟨p, hpq⟩ := hexp_surj q.length u v q le_rfl
    have hplen : p.length < k := witWalk_length_lt hacyc p
    have hp_wt : witWalkWeight spine weights p = d := by rw [← expW_len, hpq, hqd]
    exact ⟨⟨⟨⟨p.length, hplen⟩, p, rfl⟩, hp_wt⟩, Subtype.ext hpq⟩

/-- **Soundness of `verifyValidation`**: any instance-witness pair `(xs, w)` accepted by
`verifyValidation` guarantees the existence of a finite poset `P` of cardinality `≤ t` whose
multiset of maximal chain cardinalities equals `Multiset.ofList as` (with `xs = t :: as`). -/
theorem exists_poset_of_verifyValidation (xs : List ℕ) (w : ValidationWitness)
    (h : verifyValidation (xs, w) = true) :
    ∃ (t : ℕ) (as : List ℕ), xs = t :: as ∧
      1 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ 1 ≤ t ∧
      ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P),
        Fintype.card P ≤ t ∧ maxChainCardMultiset P = Multiset.ofList as := by
  rw [verifyValidation_eq_true_iff] at h
  obtain ⟨t, as, rfl, has_len, has_pos, ht, hbranch⟩ := h
  refine ⟨t, as, rfl, has_len, has_pos, ht, ?_⟩
  rcases hbranch with htriv | ⟨hk1, hk3, hr, ha, htr, hsp1, hspk, hsp_lt, hwt_len, hwt_b,
      hcard_b, hmin, hmax, hsteps, hpt_len, hpt_prop, hfp, hcnt⟩
  · have hS : Multiset.ofList as ≠ 0 := by
      intro heq
      rw [Multiset.coe_eq_zero] at heq
      subst heq
      simp at has_len
    obtain ⟨P, hPO, hFT, hPcard, hPms⟩ :=
      exists_poset_card_eq_sup_add_card_sub_one hS fun x hx ↦ has_pos x hx
    refine ⟨P, hPO, hFT, by rw [hPms]; simp only [Multiset.coe_card]; omega, hPcard⟩
  · have hstep : ∀ i < w.2.2.1.length - 1,
        witLe w.1 w.2.1 (w.2.2.1.getD i 0) (w.2.2.1.getD (i + 1) 0) = true ∧
          w.2.2.1.getD i 0 ≠ w.2.2.1.getD (i + 1) 0 := fun i hi ↦
      ⟨(hsteps i hi).1, (hsteps i hi).2.1⟩
    have hwt_pos : ∀ wt ∈ w.2.2.2.1, 1 ≤ wt := fun wt hwt ↦ (hwt_b wt hwt).1
    have hsp_wt : ∀ i < w.2.2.1.length - 1, 2 ≤ w.2.2.2.1.getD i 0 ∨
        ∀ z < w.1, ¬ (witLe w.1 w.2.1 (w.2.2.1.getD i 0) z = true ∧ w.2.2.1.getD i 0 ≠ z ∧
          witLe w.1 w.2.1 z (w.2.2.1.getD (i + 1) 0) = true ∧ z ≠ w.2.2.1.getD (i + 1) 0) :=
      fun i hi ↦ (hsteps i hi).2.2
    let hPO := mkExpandedPartialOrder w.1 w.2.1 w.2.2.1 w.2.2.2.1 hsp_lt hr ha htr hstep
    let hFT := instFintypeExpandedVert w.1 w.2.2.1 w.2.2.2.1
    have hNE : Nonempty (ExpandedVert w.1 w.2.2.1 w.2.2.2.1) := ⟨evInl ⟨0, hk1⟩⟩
    refine ⟨ExpandedVert w.1 w.2.2.1 w.2.2.2.1, hPO, hFT, ?_, ?_⟩
    · have hcard := card_expandedVert w.1 w.2.2.1 w.2.2.2.1 hwt_len hwt_pos
      omega
    · refine Multiset.ext.mpr fun a ↦ ?_
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · rw [Multiset.count_eq_zero.mpr fun h0 ↦
            (Nat.ne_of_gt (pos_of_mem_maxChainCardMultiset h0)) rfl,
          Multiset.count_eq_zero.mpr fun h0 ↦ by have := has_pos 0 h0; omega]
      · rw [count_maxChainCardMultiset_eq_sum_coveringAdjMatrix_pow,
          ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
          Multiset.coe_count, ← hcnt a ha_pos]
        let M_mat : Matrix (Fin w.1) (Fin w.1) (Polynomial ℕ) :=
          fun u v ↦ sparseListToPoly (w.2.2.2.2.getD (u.1 * w.1 + v.1) [])
        let A_wit : Matrix (Fin w.1) (Fin w.1) (Polynomial ℕ) :=
          fun x y ↦ if witHasEdge w.1 w.2.1 w.2.2.1 x.1 y.1 = true then
            Polynomial.monomial (witEdgeWeight w.2.2.1 w.2.2.2.1 x.1 y.1) 1 else 0
        have hfp_mat : M_mat = 1 + A_wit * M_mat := by
          apply Matrix.ext
          intro u v
          have huv := hfp u.1 u.2 v.1 v.2
          rw [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
          dsimp only [M_mat, A_wit]
          rw [Fin.sum_univ_eq_sum_range (f := fun x ↦
            (if witHasEdge w.1 w.2.1 w.2.2.1 u.1 x = true then
              Polynomial.monomial (witEdgeWeight w.2.2.1 w.2.2.2.1 u.1 x) 1 else 0) *
            sparseListToPoly (w.2.2.2.2.getD (x * w.1 + v.1) []))]
          convert huv using 2
          · simp [Fin.ext_iff]
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> simp
        have hacyc := witDigraph_isAcyclic ha htr hstep
        have hpow_k := witAdjMatrix_pow_k_eq_zero w.1 w.2.1 w.2.2.1 w.2.2.2.1 hacyc
        have hm_sum := polyMatrix_fixedPoint_formula A_wit M_mat hpow_k hfp_mat
        have hcoeff_eq : ∀ (u v : Fin w.1) (d : ℕ),
            (M_mat u v).coeff d =
              ((coveringAdjMatrix (ExpandedVert w.1 w.2.2.1 w.2.2.2.1) ℕ) ^ d)
                (evInl u) (evInl v) := by
          intro u v d
          have hsum_c : ∀ {ι : Type} (s : Finset ι) (f : ι → Polynomial ℕ),
              (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
            intro ι s f; classical induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
          have mat_sum_apply : ∀ {ι : Type} (s : Finset ι)
              (f : ι → Matrix (Fin w.1) (Fin w.1) ℕ[X]) (u' v' : Fin w.1),
              (∑ i ∈ s, f i) u' v' = ∑ i ∈ s, (f i) u' v' := by
            intro ι s f u' v'; classical induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha]
          rw [hm_sum, mat_sum_apply (Finset.range w.1) (fun c ↦ A_wit ^ c) u v]
          rw [hsum_c (Finset.range w.1) (fun c ↦ (A_wit ^ c) u v)]
          have hterm : ∀ r : ℕ,
              ((A_wit ^ r) u v).coeff d =
                Fintype.card {p : {p : TauCeti.ArrowWalk
                  (witDigraph w.1 w.2.1 w.2.2.1).AdjHom u v // p.length = r} //
                  witWalkWeight w.2.2.1 w.2.2.2.1 p.1 = d} := by
            intro r
            classical
            rw [witAdjMatrix_pow_apply_eq_sum, hsum_c]
            simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
            rw [← Finset.card_filter, ← Fintype.card_coe]
            let e :
                {p : TauCeti.ArrowWalk (witDigraph w.1 w.2.1 w.2.2.1).AdjHom u v //
                  p ∈ (witDigraph w.1 w.2.1 w.2.2.1).finsetWalkLength r u v} ≃
                {p : TauCeti.ArrowWalk (witDigraph w.1 w.2.1 w.2.2.1).AdjHom u v //
                  p.length = r} :=
              Equiv.subtypeEquivRight fun _ ↦ Digraph.mem_finsetWalkLength_iff
            exact Fintype.card_congr
              { toFun := fun p ↦
                  ⟨e ⟨p.1, (Finset.mem_filter.mp p.2).1⟩, (Finset.mem_filter.mp p.2).2⟩
                invFun := fun p ↦ ⟨(e.symm p.1).1, Finset.mem_filter.mpr ⟨(e.symm p.1).2, p.2⟩⟩
                left_inv := fun _ ↦ by ext; rfl
                right_inv := fun _ ↦ by ext; rfl }
          simp_rw [hterm]
          rw [← Fin.sum_univ_eq_sum_range, ← Fintype.card_sigma]
          have hsig :
              Fintype.card (Σ r : Fin w.1,
                {p : {p : TauCeti.ArrowWalk (witDigraph w.1 w.2.1 w.2.2.1).AdjHom u v //
                  p.length = r.1} // witWalkWeight w.2.2.1 w.2.2.2.1 p.1 = d}) =
              Fintype.card {p : Σ r : Fin w.1,
                {p : TauCeti.ArrowWalk (witDigraph w.1 w.2.1 w.2.2.1).AdjHom u v //
                  p.length = r.1} // witWalkWeight w.2.2.1 w.2.2.2.1 p.2.1 = d} :=
            Fintype.card_congr
              { toFun := fun ⟨r, p, hp⟩ ↦ ⟨⟨r, p⟩, hp⟩
                invFun := fun ⟨⟨r, p⟩, hp⟩ ↦ ⟨r, p, hp⟩
                left_inv := fun ⟨_, _, _⟩ ↦ rfl
                right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
          rw [hsig, expanded_walk_bij hsp_lt hr ha htr hstep hwt_pos hwt_len hsp_wt u v d]
          rw [coveringAdjMatrix_def]
          exact ((coveringDigraph
            (ExpandedVert w.1 w.2.2.1 w.2.2.2.1)).adjMatrix_pow_apply_nat_eq_card
              d (evInl u) (evInl v)).symm
        classical
        have hmin_eq : minimalElements (ExpandedVert w.1 w.2.2.1 w.2.2.2.1) =
            ((Finset.univ : Finset (Fin w.1)).filter fun u ↦
              witIsMin w.1 w.2.1 u.1 = true).image evInl := by
          ext x
          have hmin_iff :
              Minimal ⊤ x ↔ ∃ u : Fin w.1, x = evInl u ∧ witIsMin w.1 w.2.1 u.1 = true :=
            expanded_minimal_iff hsp_lt hr ha htr hstep x
          rw [mem_minimalElements_iff, Finset.mem_image, hmin_iff]
          exact ⟨fun ⟨u, hx, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, hx.symm⟩,
            fun ⟨u, hu, hx⟩ ↦ ⟨u, hx.symm, (Finset.mem_filter.mp hu).2⟩⟩
        have hmax_eq : maximalElements (ExpandedVert w.1 w.2.2.1 w.2.2.2.1) =
            ((Finset.univ : Finset (Fin w.1)).filter fun v ↦
              witIsMax w.1 w.2.1 v.1 = true).image evInl := by
          ext y
          have hmax_iff :
              Maximal ⊤ y ↔ ∃ v : Fin w.1, y = evInl v ∧ witIsMax w.1 w.2.1 v.1 = true :=
            expanded_maximal_iff hsp_lt hr ha htr hstep y
          rw [mem_maximalElements_iff, Finset.mem_image, hmax_iff]
          exact ⟨fun ⟨v, hy, hv⟩ ↦ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, hy.symm⟩,
            fun ⟨v, hv, hy⟩ ↦ ⟨v, hy.symm, (Finset.mem_filter.mp hv).2⟩⟩
        rw [hmin_eq, hmax_eq, Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by cases h; rfl))]
        trans ∑ u : Fin w.1, if witIsMin w.1 w.2.1 u.1 = true then
            ∑ v : Fin w.1, if witIsMax w.1 w.2.1 v.1 = true then
              (M_mat u v).coeff (a - 1) else 0 else 0
        · rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_image (fun a _ b _ h ↦ Fin.ext (by cases h; rfl)), ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ ↦ (hcoeff_eq u v (a - 1)).symm
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          split_ifs with hu
          · rw [← Fin.sum_univ_eq_sum_range]
          · rfl

end Papers.arxiv_2305_17541
