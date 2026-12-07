/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v2), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.MoveNeighborhoods

import Mathlib.Tactic.Linarith

/-!
# Move-Two-to-One Neighborhood

Formalization of Section 6.2.3 (Move-Two-to-One Neighborhood, `sn-article.tex:400-402`) of
da Silva, Borges, and Schouery, *Fast Neighborhood Search Heuristics for the Colored Bin Packing
Problem* (`arXiv:2310.04471v2`), verified under standard Lean axioms:

1. **Validity and tight-color characterization**: `IsValidMoveTwoToOne`, `isValidMoveTwoToOne_iff`,
   `isValidMoveTwoToOne_symm`, `IsValidMoveTwoToOne.to_isPattern_insert`,
   `resCap_moveTwoToOne_dst`, and `isValidMoveTwoToOne_iff_tightColorOver` via
   `hasNonAdjColorPerm_insert_insert_iff`.
2. **Move execution, bin count, and dominance**: `applyMoveTwoToOne`,
   `applyMoveTwoToOne_bins_def`, `applyMoveTwoToOne_bins_length` (accounting uniformly for all four
   singleton cases of `B(i)` and `B(j)`), and fixed-pair residual-capacity dominance
   `applyMoveTwoToOne_dominance_of_resCap_le` and `applyMoveTwoToOne_dominance_of_resCap_lt`.
3. **Quadratic-time algorithm via `auxMoveOverAlg`**: `moveTwoToOneFast`,
   `bestMoveTwoToOnePacking`, `moveTwoToOneFastSteps`, global optimality `moveTwoToOneFast_correct`,
   and the two-sided `Θ(n^2)` work bounds `moveTwoToOneFast_steps_ge`
   (`(Fintype.card ι) ^ 2 ≤ 4 * moveTwoToOneFastSteps inst S`), `moveTwoToOneFast_steps_le`
   (`≤ 6 * (Fintype.card ι) ^ 2`), and `moveTwoToOneFast_steps_theta`.

## Main declarations

- `Papers.arxiv_2310_04471.IsValidMoveTwoToOne`,
  `Papers.arxiv_2310_04471.isValidMoveTwoToOne_iff`,
  `Papers.arxiv_2310_04471.isValidMoveTwoToOne_symm`,
  `Papers.arxiv_2310_04471.IsValidMoveTwoToOne.to_isPattern_insert`,
  `Papers.arxiv_2310_04471.resCap_moveTwoToOne_dst`,
  `Papers.arxiv_2310_04471.isValidMoveTwoToOne_iff_tightColorOver`.
- `Papers.arxiv_2310_04471.applyMoveTwoToOne`,
  `Papers.arxiv_2310_04471.applyMoveTwoToOne_bins_def`,
  `Papers.arxiv_2310_04471.applyMoveTwoToOne_bins_length`,
  `Papers.arxiv_2310_04471.applyMoveTwoToOne_dominance_of_resCap_le`,
  `Papers.arxiv_2310_04471.applyMoveTwoToOne_dominance_of_resCap_lt`.
- `Papers.arxiv_2310_04471.moveTwoToOneFast`,
  `Papers.arxiv_2310_04471.bestMoveTwoToOnePacking`,
  `Papers.arxiv_2310_04471.moveTwoToOneFastSteps`,
  `Papers.arxiv_2310_04471.moveTwoToOneFast_correct`,
  `Papers.arxiv_2310_04471.moveTwoToOneFast_steps_le`,
  `Papers.arxiv_2310_04471.moveTwoToOneFast_steps_ge`,
  `Papers.arxiv_2310_04471.moveTwoToOneFast_steps_theta`.

## Source correspondence

- `sn-article.tex:400-402` (Section 6.2.3, Move-Two-to-One Neighborhood): all definitions,
  dominance theorems, quadratic algorithm via `auxMoveOverAlg`, and complexity bound.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section MoveTwoToOneValidity

variable {ι κ : Type*} [Fintype ι]

private lemma not_mem_binOf_of_ne'' {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) : j ∉ binOf S i := fun hj ↦
  hne ((binOf_eq_binOf_iff S j i).mpr hj).symm

private lemma ne_of_binOf_ne'' {inst : CBPPInstance ι κ} {S : CBPPPacking inst} {i j : ι}
    (hne : binOf S i ≠ binOf S j) : i ≠ j := fun heq ↦
  hne (heq ▸ rfl)

private lemma not_mem_of_ne_binOf {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {B : Finset ι} {i : ι} (hB : B ∈ S.bins) (hBi : B ≠ binOf S i) : i ∉ B := fun hi ↦
  hBi (eq_binOf_of_mem hB hi)

/-- Validity predicate for a Move-Two-to-One move `(i, j, B)` in packing `S`: items `i` and `j`
belong to distinct bins, `B ∈ S.bins` is distinct from both `B(i)` and `B(j)`, the sum
`w_i + w_j` fits in `resCap B`, and removing `i` from `B(i)`, removing `j` from `B(j)`, and
inserting `i, j` into `B` all preserve `HasNonAdjColorPerm`. -/
def IsValidMoveTwoToOne [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i j : ι) (B : Finset ι) : Prop :=
  binOf S i ≠ binOf S j ∧
  B ∈ S.bins ∧
  B ≠ binOf S i ∧
  B ≠ binOf S j ∧
  inst.weight i + inst.weight j ≤ inst.resCap B ∧
  ((binOf S i).erase i).HasNonAdjColorPerm inst.color ∧
  ((binOf S j).erase j).HasNonAdjColorPerm inst.color ∧
  (insert j (insert i B)).HasNonAdjColorPerm inst.color

/-- Unfolding characterization of `IsValidMoveTwoToOne`. -/
theorem isValidMoveTwoToOne_iff [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i j : ι) (B : Finset ι) :
    IsValidMoveTwoToOne inst S i j B ↔
      binOf S i ≠ binOf S j ∧
      B ∈ S.bins ∧
      B ≠ binOf S i ∧
      B ≠ binOf S j ∧
      inst.weight i + inst.weight j ≤ inst.resCap B ∧
      ((binOf S i).erase i).HasNonAdjColorPerm inst.color ∧
      ((binOf S j).erase j).HasNonAdjColorPerm inst.color ∧
      (insert j (insert i B)).HasNonAdjColorPerm inst.color := by
  rw [IsValidMoveTwoToOne]

/-- Symmetry of `IsValidMoveTwoToOne` in the two moved items `i` and `j`. -/
theorem isValidMoveTwoToOne_symm [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B : Finset ι}
    (h : IsValidMoveTwoToOne inst S i j B) :
    IsValidMoveTwoToOne inst S j i B := by
  rw [isValidMoveTwoToOne_iff] at h ⊢
  refine ⟨h.1.symm, h.2.1, h.2.2.2.1, h.2.2.1, ?_, h.2.2.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  · linarith [h.2.2.2.2.1]
  · rw [Finset.insert_comm]
    exact h.2.2.2.2.2.2.2

/-- Residual capacity of the intermediate single-insertion bin `insert i B`. -/
theorem resCap_insert_bin [DecidableEq ι] {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i : ι} {B : Finset ι} (hB : B ∈ S.bins) (hBi : B ≠ binOf S i) :
    inst.resCap (insert i B) = inst.resCap B - inst.weight i := by
  have hiB : i ∉ B := not_mem_of_ne_binOf hB hBi
  rw [CBPPInstance.resCap_apply, CBPPInstance.resCap_apply, Finset.sum_insert hiB]
  ring

/-- Residual capacity of the destination bin `insert j (insert i B)` after Move-Two-to-One. -/
theorem resCap_moveTwoToOne_dst [DecidableEq ι] {inst : CBPPInstance ι κ} {S : CBPPPacking inst}
    {i j : ι} {B : Finset ι} (hij : binOf S i ≠ binOf S j) (hB : B ∈ S.bins)
    (hBi : B ≠ binOf S i) (hBj : B ≠ binOf S j) :
    inst.resCap (insert j (insert i B)) = inst.resCap B - (inst.weight i + inst.weight j) := by
  have hiB : i ∉ B := not_mem_of_ne_binOf hB hBi
  have hjB : j ∉ insert i B := by
    rw [Finset.mem_insert]
    rintro (rfl | hj)
    · exact hij rfl
    · exact not_mem_of_ne_binOf hB hBj hj
  rw [CBPPInstance.resCap_apply, CBPPInstance.resCap_apply,
    Finset.sum_insert hjB, Finset.sum_insert hiB]
  ring

/-- A valid Move-Two-to-One move produces a valid CBPP pattern `insert j (insert i B)`. -/
theorem IsValidMoveTwoToOne.to_isPattern_insert [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B : Finset ι}
    (h : IsValidMoveTwoToOne inst S i j B) :
    inst.IsPattern (insert j (insert i B)) := by
  rw [isValidMoveTwoToOne_iff] at h
  rw [CBPPInstance.isPattern_iff]
  refine ⟨?_, h.2.2.2.2.2.2.2⟩
  have hres := resCap_moveTwoToOne_dst h.1 h.2.1 h.2.2.1 h.2.2.2.1
  rw [CBPPInstance.resCap_apply] at hres
  linarith [h.2.2.2.2.1]

/-- Generalized tight-color characterization of `IsValidMoveTwoToOne`: when `B(i) ≠ B(j)`,
`B ∈ S.bins \ {B(i), B(j)}`, and both `i, j` are removable, `(i, j, B)` is valid iff `w_j` fits
into `insert i B` and `tightColorOver (insert i B) inst.color ≠ some (inst.color j)`. -/
theorem isValidMoveTwoToOne_iff_tightColorOver [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B : Finset ι} (hij : binOf S i ≠ binOf S j)
    (hB : B ∈ S.bins) (hBi : B ≠ binOf S i) (hBj : B ≠ binOf S j)
    (hremi : ((binOf S i).erase i).HasNonAdjColorPerm inst.color)
    (hremj : ((binOf S j).erase j).HasNonAdjColorPerm inst.color) :
    IsValidMoveTwoToOne inst S i j B ↔
      inst.weight j ≤ inst.resCap (insert i B) ∧
        tightColorOver (insert i B) inst.color ≠ some (inst.color j) := by
  have hiB : i ∉ B := not_mem_of_ne_binOf hB hBi
  have hjB : j ∉ insert i B := by
    rw [Finset.mem_insert]
    rintro (rfl | hj)
    · exact hij rfl
    · exact not_mem_of_ne_binOf hB hBj hj
  have hpermB : B.HasNonAdjColorPerm inst.color := (S.valid B hB).2
  have hres : inst.resCap (insert i B) = inst.resCap B - inst.weight i :=
    resCap_insert_bin hB hBi
  rw [isValidMoveTwoToOne_iff,
    hasNonAdjColorPerm_insert_insert_iff hpermB hiB hjB]
  constructor
  · rintro ⟨_, _, _, _, hcap, _, _, htight⟩
    exact ⟨by linarith, htight⟩
  · rintro ⟨hcap, htight⟩
    exact ⟨hij, hB, hBi, hBj, by linarith, hremi, hremj, htight⟩

end MoveTwoToOneValidity

section MoveTwoToOneExecutionAndDominance

variable {ι κ : Type*} [Fintype ι]

private lemma pairwise_filterMap' {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop}
    (f : α → Option β) :
    ∀ {l : List α}, l.Pairwise R →
      (∀ a ∈ l, ∀ b ∈ l, R a b → ∀ a' ∈ f a, ∀ b' ∈ f b, R' a' b') →
      (l.filterMap f).Pairwise R'
  | [], _, _ => List.Pairwise.nil
  | a :: t, hp, hrel => by
    rw [List.pairwise_cons] at hp
    have htail : (t.filterMap f).Pairwise R' := pairwise_filterMap' f hp.2
      fun u hu v hv huv u' hu' v' hv' ↦
        hrel u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) huv u' hu' v' hv'
    cases hfa : f a with
    | none => simpa [List.filterMap_cons, hfa] using htail
    | some a' =>
      simp only [List.filterMap_cons, hfa, List.pairwise_cons]
      refine ⟨fun b' hb' ↦ ?_, htail⟩
      rcases List.mem_filterMap.mp hb' with ⟨b, hb, hfb⟩
      exact hrel a List.mem_cons_self b (List.mem_cons_of_mem a hb) (hp.1 b hb) a' hfa b' hfb

private lemma length_filterMap_add_countP {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length + l.countP (fun x ↦ (f x).isNone) = l.length
  | [] => rfl
  | a :: t => by
    have ih := length_filterMap_add_countP f t
    cases hfa : f a <;> simp [hfa] <;> omega

private lemma countP_or_of_disjoint {α : Type*} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, ¬ (p x = true ∧ q x = true)) →
      l.countP (fun x ↦ p x || q x) = l.countP p + l.countP q
  | [], _ => rfl
  | a :: t, hdisj => by
    have ih := countP_or_of_disjoint p q t fun x hx ↦ hdisj x (List.mem_cons_of_mem a hx)
    have ha := hdisj a List.mem_cons_self
    cases hpa : p a <;> cases hqa : q a <;> simp [hpa, hqa] at ha ⊢ <;> omega

private lemma countP_eq_one_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    (p : α → Bool) {x₀ : α} (hx₀ : x₀ ∈ l) (hpx : p x₀ = true)
    (hother : ∀ x ∈ l, x ≠ x₀ → p x = false) :
    l.countP p = 1 := by
  induction l with
  | nil => simp at hx₀
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx₀ with rfl | hxt
    · have hzero : t.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        simp only [Bool.not_eq_true]
        exact hother x (List.mem_cons_of_mem x₀ hx) fun heq ↦ hnd.1 (heq ▸ hx)
      simp [hpx, hzero]
    · have ha_ne : a ≠ x₀ := fun heq ↦ hnd.1 (heq ▸ hxt)
      have hpa : p a = false := hother a List.mem_cons_self ha_ne
      have iht := ih hnd.2 hxt fun x hx hne ↦ hother x (List.mem_cons_of_mem a hx) hne
      simp [hpa, iht]

private lemma filterMap_eq_self {α : Type*} (f : α → Option α) :
    ∀ l : List α, (∀ x ∈ l, f x = some x) → l.filterMap f = l
  | [], _ => rfl
  | a :: t, h => by
    simp [h a List.mem_cons_self,
      filterMap_eq_self f t fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private lemma perm_four_erase {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {a b c d : α} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    L.Perm ([a, b, c, d] ++ (((L.erase a).erase b).erase c).erase d) ∧
      a ∉ (((L.erase a).erase b).erase c).erase d ∧
      b ∉ (((L.erase a).erase b).erase c).erase d ∧
      c ∉ (((L.erase a).erase b).erase c).erase d ∧
      d ∉ (((L.erase a).erase b).erase c).erase d := by
  have hb1 : b ∈ L.erase a := (List.mem_erase_of_ne hab.symm).mpr hb
  have hc2 : c ∈ (L.erase a).erase b :=
    (List.mem_erase_of_ne hbc.symm).mpr ((List.mem_erase_of_ne hac.symm).mpr hc)
  have hd3 : d ∈ ((L.erase a).erase b).erase c :=
    (List.mem_erase_of_ne hcd.symm).mpr
      ((List.mem_erase_of_ne hbd.symm).mpr ((List.mem_erase_of_ne had.symm).mpr hd))
  have p1 : L.Perm (a :: L.erase a) := List.perm_cons_erase ha
  have p2 : (L.erase a).Perm (b :: (L.erase a).erase b) := List.perm_cons_erase hb1
  have p3 : ((L.erase a).erase b).Perm (c :: ((L.erase a).erase b).erase c) :=
    List.perm_cons_erase hc2
  have p4 : (((L.erase a).erase b).erase c).Perm
      (d :: (((L.erase a).erase b).erase c).erase d) := List.perm_cons_erase hd3
  have hp : L.Perm ([a, b, c, d] ++ (((L.erase a).erase b).erase c).erase d) := by
    refine p1.trans ((p2.cons a).trans ?_)
    refine (p3.cons b |>.cons a).trans ?_
    exact p4.cons c |>.cons b |>.cons a
  have hnd1 : (L.erase a).Nodup := hnd.erase a
  have hnd2 : ((L.erase a).erase b).Nodup := hnd1.erase b
  have hnd3 : (((L.erase a).erase b).erase c).Nodup := hnd2.erase c
  refine ⟨hp, ?_, ?_, ?_, hnd3.not_mem_erase⟩
  · intro h; exact hnd.not_mem_erase
      (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase h)))
  · intro h; exact hnd1.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase h))
  · intro h; exact hnd2.not_mem_erase (List.mem_of_mem_erase h)

/-- Execute a valid Move-Two-to-One move `(i, j, B)` on packing `S`: remove `i` from `B(i)`
(deleting the bin if empty), remove `j` from `B(j)` (deleting the bin if empty), and insert
`i, j` into `B`. -/
noncomputable def applyMoveTwoToOne [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i j : ι) (B : Finset ι) (h : IsValidMoveTwoToOne inst S i j B) :
    CBPPPacking inst :=
  let hv := (isValidMoveTwoToOne_iff inst S i j B).mp h
  let Bi' := (binOf S i).erase i
  let Bj' := (binOf S j).erase j
  let B' := insert j (insert i B)
  let f : Finset ι → Option (Finset ι) := fun B₀ ↦
    if B₀ = binOf S i then if Bi'.Nonempty then some Bi' else none
    else if B₀ = binOf S j then if Bj'.Nonempty then some Bj' else none
    else if B₀ = B then some B'
    else some B₀
  { bins := S.bins.filterMap f
    nonempty := by
      intro B₁ hB₁
      rcases List.mem_filterMap.mp hB₁ with ⟨B₀, hB₀, hfb⟩
      dsimp only [f] at hfb
      by_cases hi : B₀ = binOf S i
      · rw [ite_eq_left hi] at hfb
        split_ifs at hfb with hne
        cases Option.some.inj hfb
        exact hne
      · rw [ite_eq_right hi] at hfb
        by_cases hj : B₀ = binOf S j
        · rw [ite_eq_left hj] at hfb
          split_ifs at hfb with hne
          cases Option.some.inj hfb
          exact hne
        · rw [ite_eq_right hj] at hfb
          by_cases hB0 : B₀ = B
          · rw [ite_eq_left hB0] at hfb
            cases Option.some.inj hfb
            exact ⟨j, Finset.mem_insert_self _ _⟩
          · rw [ite_eq_right hB0] at hfb
            cases Option.some.inj hfb
            exact S.nonempty B₁ hB₀
    pairwiseDisjoint := by
      refine pairwise_filterMap' f S.pairwiseDisjoint ?_
      intro B₁ hB₁ B₂ hB₂ hdisj B₁' h1 B₂' h2
      have hne12 : B₁ ≠ B₂ := by
        intro heq; subst heq
        obtain ⟨x, hx⟩ := S.nonempty B₁ hB₁
        exact Finset.disjoint_left.mp hdisj hx hx
      have hsub : ∀ B₀ ∈ S.bins, ∀ B₀', f B₀ = some B₀' → ∀ x ∈ B₀',
          (B₀ = B ∧ (x = j ∨ x = i)) ∨ (x ∈ B₀ ∧ x ≠ i ∧ x ≠ j) := by
        intro B₀ hB₀ B₀' hfb x hx
        dsimp only [f] at hfb
        by_cases hi : B₀ = binOf S i
        · rw [ite_eq_left hi] at hfb
          split_ifs at hfb
          cases Option.some.inj hfb
          refine Or.inr ⟨hi ▸ Finset.mem_of_mem_erase hx, Finset.ne_of_mem_erase hx, ?_⟩
          intro hxj; subst hxj
          exact not_mem_binOf_of_ne'' hv.1 (Finset.mem_of_mem_erase hx)
        · rw [ite_eq_right hi] at hfb
          by_cases hj : B₀ = binOf S j
          · rw [ite_eq_left hj] at hfb
            split_ifs at hfb
            cases Option.some.inj hfb
            refine Or.inr ⟨hj ▸ Finset.mem_of_mem_erase hx, ?_, Finset.ne_of_mem_erase hx⟩
            intro hxi; subst hxi
            exact not_mem_binOf_of_ne'' hv.1.symm (Finset.mem_of_mem_erase hx)
          · rw [ite_eq_right hj] at hfb
            by_cases hB0 : B₀ = B
            · rw [ite_eq_left hB0] at hfb
              cases Option.some.inj hfb
              rcases Finset.mem_insert.mp hx with rfl | hx1
              · exact Or.inl ⟨hB0, Or.inl rfl⟩
              · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                · exact Or.inl ⟨hB0, Or.inr rfl⟩
                · refine Or.inr ⟨hB0 ▸ hx2, ?_, ?_⟩
                  · intro hxi; subst hxi; exact hi (hB0 ▸ eq_binOf_of_mem hv.2.1 hx2)
                  · intro hxj; subst hxj; exact hj (hB0 ▸ eq_binOf_of_mem hv.2.1 hx2)
            · rw [ite_eq_right hB0] at hfb
              cases Option.some.inj hfb
              refine Or.inr ⟨hx, ?_, ?_⟩
              · intro hxi; subst hxi; exact hi (eq_binOf_of_mem hB₀ hx)
              · intro hxj; subst hxj; exact hj (eq_binOf_of_mem hB₀ hx)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases hsub B₁ hB₁ B₁' h1 x hx1 with ⟨h1B, hxj1 | hxi1⟩ | ⟨hx1B, hxi1, hxj1⟩ <;>
      rcases hsub B₂ hB₂ B₂' h2 x hx2 with ⟨h2B, hxj2 | hxi2⟩ | ⟨hx2B, hxi2, hxj2⟩
      · exact hne12 (h1B.trans h2B.symm)
      · exact hne12 (h1B.trans h2B.symm)
      · exact hxj2 hxj1
      · exact hne12 (h1B.trans h2B.symm)
      · exact hne12 (h1B.trans h2B.symm)
      · exact hxi2 hxi1
      · exact hxj1 hxj2
      · exact hxi1 hxi2
      · exact Finset.disjoint_left.mp hdisj hx1B hx2B
    cover := by
      intro x
      by_cases hxj : x = j
      · subst hxj
        refine ⟨B', List.mem_filterMap.mpr ⟨B, hv.2.1, ?_⟩, Finset.mem_insert_self _ _⟩
        dsimp only [f]
        rw [ite_eq_right hv.2.2.1, ite_eq_right hv.2.2.2.1, ite_eq_left rfl]
      · by_cases hxi : x = i
        · subst hxi
          refine ⟨B', List.mem_filterMap.mpr ⟨B, hv.2.1, ?_⟩,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          dsimp only [f]
          rw [ite_eq_right hv.2.2.1, ite_eq_right hv.2.2.2.1, ite_eq_left rfl]
        · by_cases hbi : binOf S x = binOf S i
          · have hxBi : x ∈ Bi' := Finset.mem_erase.mpr ⟨hxi, hbi ▸ mem_binOf S x⟩
            refine ⟨Bi', List.mem_filterMap.mpr ⟨binOf S i, binOf_mem_bins S i, ?_⟩, hxBi⟩
            dsimp only [f]
            rw [ite_eq_left rfl, ite_eq_left ⟨x, hxBi⟩]
          · by_cases hbj : binOf S x = binOf S j
            · have hxBj : x ∈ Bj' := Finset.mem_erase.mpr ⟨hxj, hbj ▸ mem_binOf S x⟩
              refine ⟨Bj', List.mem_filterMap.mpr ⟨binOf S j, binOf_mem_bins S j, ?_⟩, hxBj⟩
              dsimp only [f]
              rw [ite_eq_right hv.1.symm, ite_eq_left rfl, ite_eq_left ⟨x, hxBj⟩]
            · by_cases hbB : binOf S x = B
              · refine ⟨B', List.mem_filterMap.mpr ⟨B, hv.2.1, ?_⟩,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hbB ▸ mem_binOf S x))⟩
                dsimp only [f]
                rw [ite_eq_right hv.2.2.1, ite_eq_right hv.2.2.2.1, ite_eq_left rfl]
              · refine ⟨binOf S x, List.mem_filterMap.mpr ⟨binOf S x, binOf_mem_bins S x, ?_⟩,
                  mem_binOf S x⟩
                dsimp only [f]
                rw [ite_eq_right hbi, ite_eq_right hbj, ite_eq_right hbB]
    valid := by
      intro B₁ hB₁
      rcases List.mem_filterMap.mp hB₁ with ⟨B₀, hB₀, hfb⟩
      dsimp only [f] at hfb
      by_cases hi : B₀ = binOf S i
      · rw [ite_eq_left hi] at hfb
        split_ifs at hfb
        cases Option.some.inj hfb
        rw [CBPPInstance.isPattern_iff]
        refine ⟨?_, hv.2.2.2.2.2.1⟩
        have hsub : ∑ x ∈ (binOf S i).erase i, inst.weight x ≤
            ∑ x ∈ binOf S i, inst.weight x := by
          rw [Finset.sum_erase_eq_sub (mem_binOf S i)]
          linarith [inst.hweight_pos i]
        exact hsub.trans (S.valid (binOf S i) (binOf_mem_bins S i)).1
      · rw [ite_eq_right hi] at hfb
        by_cases hj : B₀ = binOf S j
        · rw [ite_eq_left hj] at hfb
          split_ifs at hfb
          cases Option.some.inj hfb
          rw [CBPPInstance.isPattern_iff]
          refine ⟨?_, hv.2.2.2.2.2.2.1⟩
          have hsub : ∑ x ∈ (binOf S j).erase j, inst.weight x ≤
              ∑ x ∈ binOf S j, inst.weight x := by
            rw [Finset.sum_erase_eq_sub (mem_binOf S j)]
            linarith [inst.hweight_pos j]
          exact hsub.trans (S.valid (binOf S j) (binOf_mem_bins S j)).1
        · rw [ite_eq_right hj] at hfb
          by_cases hB0 : B₀ = B
          · rw [ite_eq_left hB0] at hfb
            cases Option.some.inj hfb
            exact h.to_isPattern_insert
          · rw [ite_eq_right hB0] at hfb
            cases Option.some.inj hfb
            exact S.valid B₁ hB₀ }

/-- Definitional formula for the bin list of `applyMoveTwoToOne`. -/
theorem applyMoveTwoToOne_bins_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i j : ι) (B : Finset ι) (h : IsValidMoveTwoToOne inst S i j B) :
    (applyMoveTwoToOne inst S i j B h).bins =
      S.bins.filterMap fun B₀ ↦
        if B₀ = binOf S i then
          if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
        else if B₀ = binOf S j then
          if ((binOf S j).erase j).Nonempty then some ((binOf S j).erase j) else none
        else if B₀ = B then some (insert j (insert i B))
        else some B₀ := by
  rw [applyMoveTwoToOne]

/-- Exact bin count after `applyMoveTwoToOne`, uniformly handling all four singleton cases of
`B(i)` and `B(j)`. -/
theorem applyMoveTwoToOne_bins_length [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i j : ι) (B : Finset ι) (h : IsValidMoveTwoToOne inst S i j B) :
    (applyMoveTwoToOne inst S i j B h).bins.length =
      S.bins.length - (if (binOf S i).card = 1 then 1 else 0) -
        (if (binOf S j).card = 1 then 1 else 0) := by
  have hv := (isValidMoveTwoToOne_iff inst S i j B).mp h
  rw [applyMoveTwoToOne_bins_def]
  let f : Finset ι → Option (Finset ι) := fun B₀ ↦
    if B₀ = binOf S i then
      if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
    else if B₀ = binOf S j then
      if ((binOf S j).erase j).Nonempty then some ((binOf S j).erase j) else none
    else if B₀ = B then some (insert j (insert i B))
    else some B₀
  have hsum := length_filterMap_add_countP f S.bins
  have hci : ((binOf S i).erase i).Nonempty ↔ (binOf S i).card ≠ 1 := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero,
      Finset.card_erase_of_mem (mem_binOf S i)]
    have hpos : 1 ≤ (binOf S i).card := Finset.card_pos.mpr ⟨i, mem_binOf S i⟩
    omega
  have hcj : ((binOf S j).erase j).Nonempty ↔ (binOf S j).card ≠ 1 := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero,
      Finset.card_erase_of_mem (mem_binOf S j)]
    have hpos : 1 ≤ (binOf S j).card := Finset.card_pos.mpr ⟨j, mem_binOf S j⟩
    omega
  let pi : Finset ι → Bool := fun B₀ ↦ decide (B₀ = binOf S i ∧ (binOf S i).card = 1)
  let pj : Finset ι → Bool := fun B₀ ↦ decide (B₀ = binOf S j ∧ (binOf S j).card = 1)
  have heq_pred : (fun x ↦ (f x).isNone) = (fun x ↦ pi x || pj x) := by
    funext B₀
    dsimp only [f, pi, pj]
    by_cases hi : B₀ = binOf S i
    · have hij' : B₀ ≠ binOf S j := hi ▸ hv.1
      rw [ite_eq_left hi]
      by_cases hc1 : (binOf S i).card = 1
      · have hnot : ¬ ((binOf S i).erase i).Nonempty := hci.not.mpr (not_not.mpr hc1)
        simp [hnot, hi, hc1]
      · have hne : ((binOf S i).erase i).Nonempty := hci.mpr hc1
        simp [hne, hij', hc1]
    · rw [ite_eq_right hi]
      by_cases hj : B₀ = binOf S j
      · rw [ite_eq_left hj]
        by_cases hc1 : (binOf S j).card = 1
        · have hnot : ¬ ((binOf S j).erase j).Nonempty := hcj.not.mpr (not_not.mpr hc1)
          simp [hnot, hj, hc1]
        · have hne : ((binOf S j).erase j).Nonempty := hcj.mpr hc1
          simp [hne, hi, hc1]
      · rw [ite_eq_right hj]
        split_ifs <;> simp [hi, hj]
  have hcnt_or : S.bins.countP (fun x ↦ pi x || pj x) =
      S.bins.countP pi + S.bins.countP pj := by
    refine countP_or_of_disjoint pi pj S.bins ?_
    rintro B₀ _ ⟨h1, h2⟩
    simp only [pi, pj, decide_eq_true_eq] at h1 h2
    exact hv.1 (h1.1.symm.trans h2.1)
  have hcnt_i : S.bins.countP pi = if (binOf S i).card = 1 then 1 else 0 := by
    by_cases hc1 : (binOf S i).card = 1
    · rw [ite_eq_left hc1]
      refine countP_eq_one_of_nodup S.nodup pi (binOf_mem_bins S i) (by simp [pi, hc1]) ?_
      intro B₀ _ hne
      simp [pi, hne]
    · rw [ite_eq_right hc1, List.countP_eq_zero]
      intro B₀ _
      simp [pi, hc1]
  have hcnt_j : S.bins.countP pj = if (binOf S j).card = 1 then 1 else 0 := by
    by_cases hc1 : (binOf S j).card = 1
    · rw [ite_eq_left hc1]
      refine countP_eq_one_of_nodup S.nodup pj (binOf_mem_bins S j) (by simp [pj, hc1]) ?_
      intro B₀ _ hne
      simp [pj, hne]
    · rw [ite_eq_right hc1, List.countP_eq_zero]
      intro B₀ _
      simp [pj, hc1]
  rw [heq_pred, hcnt_or, hcnt_i, hcnt_j] at hsum
  dsimp only [f] at hsum
  omega

private lemma applyMoveTwoToOne_res_perm_pair [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B₁ B₂ : Finset ι}
    (h₁ : IsValidMoveTwoToOne inst S i j B₁) (h₂ : IsValidMoveTwoToOne inst S i j B₂)
    (hne : B₁ ≠ B₂) :
    let fij : Finset ι → Option (Finset ι) := fun B₀ ↦
      if B₀ = binOf S i then
        if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
      else if B₀ = binOf S j then
        if ((binOf S j).erase j).Nonempty then some ((binOf S j).erase j) else none
      else some B₀
    let rest := (((S.bins.erase (binOf S i)).erase (binOf S j)).erase B₁).erase B₂
    let C := (([binOf S i, binOf S j].filterMap fij) ++ rest).map inst.resCap
    ((applyMoveTwoToOne inst S i j B₁ h₁).bins.map inst.resCap).Perm
      ([inst.resCap B₁ - (inst.weight i + inst.weight j), inst.resCap B₂] ++ C) ∧
    ((applyMoveTwoToOne inst S i j B₂ h₂).bins.map inst.resCap).Perm
      ([inst.resCap B₁, inst.resCap B₂ - (inst.weight i + inst.weight j)] ++ C) := by
  dsimp only
  have hv₁ := (isValidMoveTwoToOne_iff inst S i j B₁).mp h₁
  have hv₂ := (isValidMoveTwoToOne_iff inst S i j B₂).mp h₂
  obtain ⟨hp4, hni, hnj, hn1, hn2⟩ := perm_four_erase S.nodup
    (binOf_mem_bins S i) (binOf_mem_bins S j) hv₁.2.1 hv₂.2.1
    hv₁.1 hv₁.2.2.1.symm hv₂.2.2.1.symm hv₁.2.2.2.1.symm hv₂.2.2.2.1.symm hne
  let fij : Finset ι → Option (Finset ι) := fun B₀ ↦
    if B₀ = binOf S i then
      if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
    else if B₀ = binOf S j then
      if ((binOf S j).erase j).Nonempty then some ((binOf S j).erase j) else none
    else some B₀
  let rest := (((S.bins.erase (binOf S i)).erase (binOf S j)).erase B₁).erase B₂
  let f₁ : Finset ι → Option (Finset ι) := fun B₀ ↦
    if B₀ = binOf S i then
      if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
    else if B₀ = binOf S j then
      if ((binOf S j).erase j).Nonempty then some ((binOf S j).erase j) else none
    else if B₀ = B₁ then some (insert j (insert i B₁))
    else some B₀
  let f₂ : Finset ι → Option (Finset ι) := fun B₀ ↦
    if B₀ = binOf S i then
      if ((binOf S i).erase i).Nonempty then some ((binOf S i).erase i) else none
    else if B₀ = binOf S j then
      if ((binOf S j).erase j).Nonempty then some ((binOf S j).erase j) else none
    else if B₀ = B₂ then some (insert j (insert i B₂))
    else some B₀
  have hf1_ij : [binOf S i, binOf S j].filterMap f₁ = [binOf S i, binOf S j].filterMap fij := by
    simp only [List.filterMap_cons, List.filterMap_nil, f₁, fij, hv₁.1.symm, ↓reduceIte]
  have hf2_ij : [binOf S i, binOf S j].filterMap f₂ = [binOf S i, binOf S j].filterMap fij := by
    simp only [List.filterMap_cons, List.filterMap_nil, f₂, fij, hv₁.1.symm, ↓reduceIte]
  have hf1_B : [B₁, B₂].filterMap f₁ = [insert j (insert i B₁), B₂] := by
    simp [f₁, hv₁.2.2.1, hv₁.2.2.2.1, hv₂.2.2.1, hv₂.2.2.2.1, hne.symm]
  have hf2_B : [B₁, B₂].filterMap f₂ = [B₁, insert j (insert i B₂)] := by
    simp [f₂, hv₁.2.2.1, hv₁.2.2.2.1, hv₂.2.2.1, hv₂.2.2.2.1, hne]
  have hf1_rest : rest.filterMap f₁ = rest := by
    refine filterMap_eq_self f₁ rest fun B₀ hB₀ ↦ ?_
    have hi' : B₀ ≠ binOf S i := fun e ↦ hni (by subst e; exact hB₀)
    have hj' : B₀ ≠ binOf S j := fun e ↦ hnj (by subst e; exact hB₀)
    have h1' : B₀ ≠ B₁ := fun e ↦ hn1 (by subst e; exact hB₀)
    simp [f₁, hi', hj', h1']
  have hf2_rest : rest.filterMap f₂ = rest := by
    refine filterMap_eq_self f₂ rest fun B₀ hB₀ ↦ ?_
    have hi' : B₀ ≠ binOf S i := fun e ↦ hni (by subst e; exact hB₀)
    have hj' : B₀ ≠ binOf S j := fun e ↦ hnj (by subst e; exact hB₀)
    have h2' : B₀ ≠ B₂ := fun e ↦ hn2 (by subst e; exact hB₀)
    simp [f₂, hi', hj', h2']
  constructor
  · have hpm := hp4.filterMap f₁
    have hbins1 : (applyMoveTwoToOne inst S i j B₁ h₁).bins = S.bins.filterMap f₁ :=
      applyMoveTwoToOne_bins_def inst S i j B₁ h₁
    rw [← hbins1] at hpm
    have hsplit : ([binOf S i, binOf S j, B₁, B₂] ++ rest).filterMap f₁ =
        [binOf S i, binOf S j].filterMap fij ++ ([insert j (insert i B₁), B₂] ++ rest) := by
      have hcat : [binOf S i, binOf S j, B₁, B₂] ++ rest =
          [binOf S i, binOf S j] ++ ([B₁, B₂] ++ rest) := rfl
      rw [hcat, List.filterMap_append, List.filterMap_append, hf1_ij, hf1_B, hf1_rest]
    rw [hsplit] at hpm
    have hcomm : ([binOf S i, binOf S j].filterMap fij ++
        ([insert j (insert i B₁), B₂] ++ rest)).Perm
        ([insert j (insert i B₁), B₂] ++ ([binOf S i, binOf S j].filterMap fij ++ rest)) :=
      List.perm_append_comm_assoc _ _ _
    have hres := (hpm.trans hcomm).map inst.resCap
    rw [List.map_append, List.map_cons, List.map_cons, List.map_nil,
      resCap_moveTwoToOne_dst hv₁.1 hv₁.2.1 hv₁.2.2.1 hv₁.2.2.2.1] at hres
    exact hres
  · have hpm := hp4.filterMap f₂
    have hbins2 : (applyMoveTwoToOne inst S i j B₂ h₂).bins = S.bins.filterMap f₂ :=
      applyMoveTwoToOne_bins_def inst S i j B₂ h₂
    rw [← hbins2] at hpm
    have hsplit : ([binOf S i, binOf S j, B₁, B₂] ++ rest).filterMap f₂ =
        [binOf S i, binOf S j].filterMap fij ++ ([B₁, insert j (insert i B₂)] ++ rest) := by
      have hcat : [binOf S i, binOf S j, B₁, B₂] ++ rest =
          [binOf S i, binOf S j] ++ ([B₁, B₂] ++ rest) := rfl
      rw [hcat, List.filterMap_append, List.filterMap_append, hf2_ij, hf2_B, hf2_rest]
    rw [hsplit] at hpm
    have hcomm : ([binOf S i, binOf S j].filterMap fij ++
        ([B₁, insert j (insert i B₂)] ++ rest)).Perm
        ([B₁, insert j (insert i B₂)] ++ ([binOf S i, binOf S j].filterMap fij ++ rest)) :=
      List.perm_append_comm_assoc _ _ _
    have hres := (hpm.trans hcomm).map inst.resCap
    rw [List.map_append, List.map_cons, List.map_cons, List.map_nil,
      resCap_moveTwoToOne_dst hv₂.1 hv₂.2.1 hv₂.2.2.1 hv₂.2.2.2.1] at hres
    exact hres

/-- **Fixed-pair strict residual-capacity dominance (`Section 6.2.3`)**: for fixed `(i, j)`
and two valid destination bins `B₁, B₂` with `inst.resCap B₁ < inst.resCap B₂`, moving `(i, j)` to
`B₁` strictly improves `objH` over moving `(i, j)` to `B₂`, uniformly across all four singleton
cases of `B(i)` and `B(j)`. -/
theorem applyMoveTwoToOne_dominance_of_resCap_lt [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B₁ B₂ : Finset ι}
    (h₁ : IsValidMoveTwoToOne inst S i j B₁) (h₂ : IsValidMoveTwoToOne inst S i j B₂)
    (hlt : inst.resCap B₁ < inst.resCap B₂) :
    objH inst (applyMoveTwoToOne inst S i j B₁ h₁) <
      objH inst (applyMoveTwoToOne inst S i j B₂ h₂) := by
  have hne : B₁ ≠ B₂ := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  obtain ⟨hp₁, hp₂⟩ := applyMoveTwoToOne_res_perm_pair h₁ h₂ hne
  rw [objH_lt_iff_of_perm_append hp₁ hp₂ (by simp),
    lex_mergeSort_pair_iff_of_sum_eq (by ring)]
  have hpos : 0 < inst.weight i + inst.weight j :=
    add_pos (inst.hweight_pos i) (inst.hweight_pos j)
  have hmin : inst.resCap B₁ - (inst.weight i + inst.weight j) <
      min (inst.resCap B₁) (inst.resCap B₂ - (inst.weight i + inst.weight j)) :=
    lt_min (by linarith) (by linarith)
  exact lt_of_le_of_lt (min_le_left _ _) hmin

/-- **Fixed-pair residual-capacity dominance (`Section 6.2.3`)**: for fixed `(i, j)` and two
valid destination bins `B₁, B₂` with `inst.resCap B₁ ≤ inst.resCap B₂`, moving `(i, j)` to `B₁`
achieves at least as good an `objH` value as moving `(i, j)` to `B₂`, uniformly across all four
singleton cases of `B(i)` and `B(j)`. -/
theorem applyMoveTwoToOne_dominance_of_resCap_le [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B₁ B₂ : Finset ι}
    (h₁ : IsValidMoveTwoToOne inst S i j B₁) (h₂ : IsValidMoveTwoToOne inst S i j B₂)
    (hle : inst.resCap B₁ ≤ inst.resCap B₂) :
    objH inst (applyMoveTwoToOne inst S i j B₁ h₁) ≤
      objH inst (applyMoveTwoToOne inst S i j B₂ h₂) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact le_of_lt (applyMoveTwoToOne_dominance_of_resCap_lt h₁ h₂ hlt)
  · by_cases hB : B₁ = B₂
    · subst hB
      exact le_of_eq (congrArg (objH inst) (CBPPPacking.ext rfl))
    · obtain ⟨hp₁, hp₂⟩ := applyMoveTwoToOne_res_perm_pair h₁ h₂ hB
      refine le_of_not_gt ?_
      rw [objH_lt_iff_of_perm_append hp₂ hp₁ (by simp),
        lex_mergeSort_pair_iff_of_sum_eq (by ring), heq]
      have hpos : 0 < inst.weight i + inst.weight j :=
        add_pos (inst.hweight_pos i) (inst.hweight_pos j)
      have heq_min : min (inst.resCap B₂) (inst.resCap B₂ - (inst.weight i + inst.weight j)) =
          min (inst.resCap B₂ - (inst.weight i + inst.weight j)) (inst.resCap B₂) :=
        min_comm _ _
      rw [heq_min]
      exact lt_irrefl _

end MoveTwoToOneExecutionAndDominance

section MoveTwoToOneAlgorithm

variable {ι κ : Type*} [Fintype ι]

/-- Removable items of `S` sorted in non-increasing order of weight. -/
noncomputable def sortedRemItems (inst : CBPPInstance ι κ) (S : CBPPPacking inst) : List ι := by
  classical
  exact ((Finset.univ : Finset ι).toList.filter
    fun i ↦ decide (IsRemovableItem inst S i)).mergeSort
      (fun a b ↦ decide (inst.weight b ≤ inst.weight a))

/-- Definitional formula for `sortedRemItems`. -/
theorem sortedRemItems_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    sortedRemItems inst S = (by
      classical
      exact ((Finset.univ : Finset ι).toList.filter
        fun i ↦ decide (IsRemovableItem inst S i)).mergeSort
          (fun a b ↦ decide (inst.weight b ≤ inst.weight a))) := by
  rw [sortedRemItems]

private lemma sortedRemItems_pairwise (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (sortedRemItems inst S).Pairwise (fun a b ↦ inst.weight b ≤ inst.weight a) := by
  classical
  rw [sortedRemItems_def]
  have hp : (((Finset.univ : Finset ι).toList.filter
      fun i ↦ decide (IsRemovableItem inst S i)).mergeSort
        (fun a b ↦ decide (inst.weight b ≤ inst.weight a))).Pairwise
      (fun a b ↦ decide (inst.weight b ≤ inst.weight a) = true) := by
    refine List.pairwise_mergeSort ?_ ?_ _
    · intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  exact hp.imp fun h ↦ decide_eq_true_eq.mp h

private lemma sortedRemItems_mem_iff (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i : ι) :
    i ∈ sortedRemItems inst S ↔ IsRemovableItem inst S i := by
  classical
  rw [sortedRemItems_def, (List.mergeSort_perm _ _).mem_iff, List.mem_filter]
  simp

private lemma sortedRemItems_length_le (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    (sortedRemItems inst S).length ≤ Fintype.card ι := by
  classical
  rw [sortedRemItems_def, (List.mergeSort_perm _ _).length_eq]
  refine (List.length_filter_le _ _).trans ?_
  rw [Finset.length_toList, Finset.card_univ]

/-- Bins of `S` other than `B(i)` sorted in non-increasing order of residual capacity. -/
noncomputable def sortedOtherBins (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) : List (Finset ι) := by
  classical
  exact (S.bins.filter fun B ↦ decide (B ≠ binOf S i)).mergeSort
    (fun A B ↦ decide (inst.resCap B ≤ inst.resCap A))

/-- Definitional formula for `sortedOtherBins`. -/
theorem sortedOtherBins_def (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) :
    sortedOtherBins inst S i = (by
      classical
      exact (S.bins.filter fun B ↦ decide (B ≠ binOf S i)).mergeSort
        (fun A B ↦ decide (inst.resCap B ≤ inst.resCap A))) := by
  rw [sortedOtherBins]

private lemma sortedOtherBins_pairwise (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) :
    (sortedOtherBins inst S i).Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A) := by
  classical
  rw [sortedOtherBins_def]
  have hp : ((S.bins.filter fun B ↦ decide (B ≠ binOf S i)).mergeSort
      (fun A B ↦ decide (inst.resCap B ≤ inst.resCap A))).Pairwise
      (fun A B ↦ decide (inst.resCap B ≤ inst.resCap A) = true) := by
    refine List.pairwise_mergeSort ?_ ?_ _
    · intro A B C hAB hBC
      simp only [decide_eq_true_eq] at hAB hBC ⊢
      exact le_trans hBC hAB
    · intro A B
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
  exact hp.imp fun h ↦ decide_eq_true_eq.mp h

private lemma sortedOtherBins_mem_iff (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) (B : Finset ι) :
    B ∈ sortedOtherBins inst S i ↔ B ∈ S.bins ∧ B ≠ binOf S i := by
  classical
  rw [sortedOtherBins_def, (List.mergeSort_perm _ _).mem_iff, List.mem_filter]
  simp

private lemma sortedOtherBins_nodup (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) : (sortedOtherBins inst S i).Nodup := by
  classical
  rw [sortedOtherBins_def]
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (S.nodup.filter _)

private lemma sortedOtherBins_length_le (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) : (sortedOtherBins inst S i).length ≤ Fintype.card ι := by
  classical
  rw [sortedOtherBins_def, (List.mergeSort_perm _ _).length_eq]
  exact (List.length_filter_le _ _).trans S.length_le_card

/-- Temporary bin list `B' := sortedOtherBins.map (insert i ·)` for item `i`. -/
noncomputable def tempBins [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) : List (Finset ι) :=
  (sortedOtherBins inst S i).map (insert i ·)

/-- Definitional formula for `tempBins`. -/
theorem tempBins_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) (i : ι) :
    tempBins inst S i = (sortedOtherBins inst S i).map (insert i ·) := by
  rw [tempBins]

private lemma tempBins_length [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) : (tempBins inst S i).length = (sortedOtherBins inst S i).length := by
  rw [tempBins_def, List.length_map]

private lemma tempBins_pairwise [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) : (tempBins inst S i).Pairwise (fun A B ↦ inst.resCap B ≤ inst.resCap A) := by
  rw [tempBins_def, List.pairwise_map]
  refine (sortedOtherBins_pairwise inst S i).imp_of_mem ?_
  intro A B hA hB hle
  obtain ⟨hA_mem, hA_ne⟩ := (sortedOtherBins_mem_iff inst S i A).mp hA
  obtain ⟨hB_mem, hB_ne⟩ := (sortedOtherBins_mem_iff inst S i B).mp hB
  rw [resCap_insert_bin hA_mem hA_ne, resCap_insert_bin hB_mem hB_ne]
  linarith

/-- Excluded 1-based bin index for `auxMoveOverAlg` when scanning temporary bins formed from `i`:
returns the 1-based index of `B(j)` in `sortedOtherBins inst S i`, or `0` if `B(j) = B(i)`. -/
noncomputable def moveTwoToOneExcl [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i j : ι) : ℕ :=
  if binOf S j = binOf S i then 0 else (sortedOtherBins inst S i).idxOf (binOf S j) + 1

/-- Definitional formula for `moveTwoToOneExcl`. -/
theorem moveTwoToOneExcl_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i j : ι) :
    moveTwoToOneExcl inst S i j =
      if binOf S j = binOf S i then 0 else (sortedOtherBins inst S i).idxOf (binOf S j) + 1 := by
  rw [moveTwoToOneExcl]

private lemma moveTwoToOneExcl_eq_iff [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r ≤ (sortedOtherBins inst S i).length) :
    r = moveTwoToOneExcl inst S i j ↔
      (sortedOtherBins inst S i)[r - 1]'(by omega) = binOf S j := by
  rw [moveTwoToOneExcl_def]
  by_cases hji : binOf S j = binOf S i
  · rw [ite_eq_left hji]
    have hne : ((sortedOtherBins inst S i)[r - 1]'(by omega)) ≠ binOf S i :=
      ((sortedOtherBins_mem_iff inst S i _).mp (List.getElem_mem _)).2
    exact ⟨fun h ↦ by omega, fun h ↦ False.elim (hne (h.trans hji))⟩
  · rw [ite_eq_right hji]
    have hmem : binOf S j ∈ sortedOtherBins inst S i :=
      (sortedOtherBins_mem_iff inst S i _).mpr ⟨binOf_mem_bins S j, hji⟩
    have hidx := List.idxOf_lt_length_of_mem hmem
    have hget : (sortedOtherBins inst S i)[(sortedOtherBins inst S i).idxOf (binOf S j)]'hidx =
        binOf S j := List.getElem_idxOf hidx
    constructor
    · intro h
      have hsub : r - 1 = (sortedOtherBins inst S i).idxOf (binOf S j) := by omega
      calc (sortedOtherBins inst S i)[r - 1]'(by omega)
          = (sortedOtherBins inst S i)[(sortedOtherBins inst S i).idxOf (binOf S j)]'hidx := by
            congr 1
        _ = binOf S j := hget
    · intro heq
      have hinj := (List.Nodup.getElem_inj_iff (sortedOtherBins_nodup inst S i)).mp
        (heq.trans hget.symm)
      omega

/-- Candidate `(i, j, B)` triples generated for a fixed item `i` via `auxMoveOverAlg` on
`sortedRemItems inst S` and `tempBins inst S i`. -/
noncomputable def moveTwoToOneForItem [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (i : ι) : List (ι × ι × Finset ι) :=
  (auxMoveOverAlgMoves inst (sortedRemItems inst S) (tempBins inst S i)
    (moveTwoToOneExcl inst S i)).filterMap fun p ↦
      if binOf S p.1 = binOf S i ∨ p.2 = 0 then none
      else ((sortedOtherBins inst S i)[p.2 - 1]?).map fun B ↦ (i, p.1, B)

/-- Definitional formula for `moveTwoToOneForItem`. -/
theorem moveTwoToOneForItem_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (i : ι) :
    moveTwoToOneForItem inst S i =
      (auxMoveOverAlgMoves inst (sortedRemItems inst S) (tempBins inst S i)
        (moveTwoToOneExcl inst S i)).filterMap fun p ↦
          if binOf S p.1 = binOf S i ∨ p.2 = 0 then none
          else ((sortedOtherBins inst S i)[p.2 - 1]?).map fun B ↦ (i, p.1, B) := by
  rw [moveTwoToOneForItem]

/-- Objective value of a candidate Move-Two-to-One triple `(i, j, B)`, defaulting to `objH inst S`
if the triple is invalid. -/
noncomputable def moveTwoToOneObj [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (t : ι × ι × Finset ι) : ℕ ×ₗ List ℝ := by
  classical
  exact if h : IsValidMoveTwoToOne inst S t.1 t.2.1 t.2.2 then
    objH inst (applyMoveTwoToOne inst S t.1 t.2.1 t.2.2 h)
  else objH inst S

/-- Definitional formula for `moveTwoToOneObj`. -/
theorem moveTwoToOneObj_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst)
    (t : ι × ι × Finset ι) :
    moveTwoToOneObj inst S t = (by
      classical
      exact if h : IsValidMoveTwoToOne inst S t.1 t.2.1 t.2.2 then
        objH inst (applyMoveTwoToOne inst S t.1 t.2.1 t.2.2 h)
      else objH inst S) := by
  rw [moveTwoToOneObj]

/-- Evaluation of `moveTwoToOneObj` on a valid triple. -/
@[simp]
theorem moveTwoToOneObj_of_valid [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B : Finset ι} (h : IsValidMoveTwoToOne inst S i j B) :
    moveTwoToOneObj inst S (i, j, B) = objH inst (applyMoveTwoToOne inst S i j B h) := by
  classical
  rw [moveTwoToOneObj_def]
  simp [h]

/-- Select a candidate triple minimizing `moveTwoToOneObj` from a list. -/
noncomputable def bestMoveTwoToOneOfList [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : List (ι × ι × Finset ι) → Option (ι × ι × Finset ι)
  | [] => none
  | t :: ts =>
    match bestMoveTwoToOneOfList inst S ts with
    | none => some t
    | some u =>
      by
        classical
        exact if moveTwoToOneObj inst S t ≤ moveTwoToOneObj inst S u then some t else some u

/-- Characterization of `bestMoveTwoToOneOfList` returning `none` (iff the candidate list is
empty). -/
@[simp]
theorem bestMoveTwoToOneOfList_nil [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (L : List (ι × ι × Finset ι)) :
    bestMoveTwoToOneOfList inst S L = none ↔ L = [] := by
  induction L with
  | nil => simp [bestMoveTwoToOneOfList]
  | cons t ts _ =>
    simp only [bestMoveTwoToOneOfList, List.cons_ne_nil, iff_false]
    cases bestMoveTwoToOneOfList inst S ts with
    | none => simp
    | some u =>
      classical
      dsimp only
      split_ifs <;> simp

/-- Evaluation of `bestMoveTwoToOneOfList` on a cons when the tail yields `none`. -/
theorem bestMoveTwoToOneOfList_cons_none [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (t : ι × ι × Finset ι) {ts : List (ι × ι × Finset ι)}
    (h : bestMoveTwoToOneOfList inst S ts = none) :
    bestMoveTwoToOneOfList inst S (t :: ts) = some t := by
  rw [bestMoveTwoToOneOfList, h]

/-- Evaluation of `bestMoveTwoToOneOfList` on a cons when the tail yields `some u`. -/
theorem bestMoveTwoToOneOfList_cons_some [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) (t : ι × ι × Finset ι) {ts : List (ι × ι × Finset ι)}
    {u : ι × ι × Finset ι} (h : bestMoveTwoToOneOfList inst S ts = some u) :
    bestMoveTwoToOneOfList inst S (t :: ts) = (by
      classical
      exact if moveTwoToOneObj inst S t ≤ moveTwoToOneObj inst S u then some t else some u) := by
  rw [bestMoveTwoToOneOfList, h]

private lemma bestMoveTwoToOneOfList_mem [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {L : List (ι × ι × Finset ι)} {t : ι × ι × Finset ι}
    (h : bestMoveTwoToOneOfList inst S L = some t) : t ∈ L := by
  induction L generalizing t with
  | nil => simp [bestMoveTwoToOneOfList] at h
  | cons a as ih =>
    simp only [bestMoveTwoToOneOfList] at h
    cases hb : bestMoveTwoToOneOfList inst S as with
    | none =>
      rw [hb] at h
      cases Option.some.inj h
      exact List.mem_cons_self
    | some u =>
      rw [hb] at h
      classical
      dsimp only at h
      split_ifs at h
      · cases Option.some.inj h
        exact List.mem_cons_self
      · cases Option.some.inj h
        exact List.mem_cons_of_mem a (ih hb)

private lemma bestMoveTwoToOneOfList_le [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {L : List (ι × ι × Finset ι)} {t : ι × ι × Finset ι}
    (h : bestMoveTwoToOneOfList inst S L = some t) :
    ∀ u ∈ L, moveTwoToOneObj inst S t ≤ moveTwoToOneObj inst S u := by
  induction L generalizing t with
  | nil => simp [bestMoveTwoToOneOfList] at h
  | cons a as ih =>
    simp only [bestMoveTwoToOneOfList] at h
    cases hb : bestMoveTwoToOneOfList inst S as with
    | none =>
      rw [hb] at h
      have hnil := (bestMoveTwoToOneOfList_nil inst S as).mp hb
      cases Option.some.inj h
      subst hnil
      intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      exact le_rfl
    | some r =>
      rw [hb] at h
      have hr := ih hb
      classical
      dsimp only at h
      split_ifs at h with hle
      · cases Option.some.inj h
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact le_rfl
        · exact hle.trans (hr u hu')
      · cases Option.some.inj h
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact le_of_lt (lt_of_not_ge hle)
        · exact hr u hu'

/-- `Θ(n^2)` Move-Two-to-One neighborhood algorithm (Section 6.2.3): for each removable
item `i`, constructs `tempBins i` and runs `auxMoveOverAlg` over `sortedRemItems`, returning a
best valid Move-Two-to-One triple under `objH`. -/
noncomputable def moveTwoToOneFast [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : Option (ι × ι × Finset ι) :=
  bestMoveTwoToOneOfList inst S ((sortedRemItems inst S).flatMap (moveTwoToOneForItem inst S))

/-- Definitional formula for `moveTwoToOneFast`. -/
theorem moveTwoToOneFast_def [DecidableEq ι] (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    moveTwoToOneFast inst S =
      bestMoveTwoToOneOfList inst S
        ((sortedRemItems inst S).flatMap (moveTwoToOneForItem inst S)) := by
  rw [moveTwoToOneFast]

/-- Resulting packing after applying the best-improving Move-Two-to-One move from `moveTwoToOneFast`
(or leaving `S` unchanged if no valid move improves `objH`). -/
noncomputable def bestMoveTwoToOnePacking [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : CBPPPacking inst := by
  classical
  exact (moveTwoToOneFast inst S).elim S fun t ↦
    if h : IsValidMoveTwoToOne inst S t.1 t.2.1 t.2.2 then
      if objH inst (applyMoveTwoToOne inst S t.1 t.2.1 t.2.2 h) < objH inst S then
        applyMoveTwoToOne inst S t.1 t.2.1 t.2.2 h
      else S
    else S

/-- Definitional formula for `bestMoveTwoToOnePacking`. -/
theorem bestMoveTwoToOnePacking_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    bestMoveTwoToOnePacking inst S = (by
      classical
      exact (moveTwoToOneFast inst S).elim S fun t ↦
        if h : IsValidMoveTwoToOne inst S t.1 t.2.1 t.2.2 then
          if objH inst (applyMoveTwoToOne inst S t.1 t.2.1 t.2.2 h) < objH inst S then
            applyMoveTwoToOne inst S t.1 t.2.1 t.2.2 h
          else S
        else S) := by
  rw [bestMoveTwoToOnePacking]

/-- Total operational steps across all `auxMoveOverAlg` invocations in `moveTwoToOneFast`. -/
noncomputable def moveTwoToOneFastSteps [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) : ℕ :=
  ((sortedRemItems inst S).map fun i ↦
    (auxMoveOverAlg inst (sortedRemItems inst S) (tempBins inst S i)
      (moveTwoToOneExcl inst S i)).totalSteps).sum

/-- Definitional formula for `moveTwoToOneFastSteps`. -/
theorem moveTwoToOneFastSteps_def [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    moveTwoToOneFastSteps inst S =
      ((sortedRemItems inst S).map fun i ↦
        (auxMoveOverAlg inst (sortedRemItems inst S) (tempBins inst S i)
          (moveTwoToOneExcl inst S i)).totalSteps).sum := by
  rw [moveTwoToOneFastSteps]

private lemma moveTwoToOneForItem_sound [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B : Finset ι}
    (hi_rem : i ∈ sortedRemItems inst S)
    (hmem : (i, j, B) ∈ moveTwoToOneForItem inst S i) :
    IsValidMoveTwoToOne inst S i j B := by
  rw [moveTwoToOneForItem_def, List.mem_filterMap] at hmem
  rcases hmem with ⟨⟨j', r⟩, hmv, hfm⟩
  dsimp only at hfm
  by_cases hbad : binOf S j' = binOf S i ∨ r = 0
  · rw [ite_eq_left hbad] at hfm; cases hfm
  · rw [ite_eq_right hbad] at hfm
    push Not at hbad
    obtain ⟨B', hB'_get, hB'_eq⟩ := Option.map_eq_some_iff.mp hfm
    cases hB'_eq
    have hrm := (auxMoveOverAlgMoves_mem_iff inst (sortedRemItems_pairwise inst S)
      (tempBins_pairwise inst S i) (moveTwoToOneExcl inst S i)).mp hmv
    have hj_mem : j ∈ sortedRemItems inst S := hrm.1
    have hr_eq : r = auxMoveOverOne inst (tempBins inst S i) (moveTwoToOneExcl inst S i) j :=
      hrm.2.1
    have hr1 : 1 ≤ r := hrm.2.2
    have hcorr := auxMoveOverOne_correct inst (tempBins_pairwise inst S i)
      (moveTwoToOneExcl inst S i) j
    dsimp only at hcorr
    have hr_len : r ≤ (sortedOtherBins inst S i).length := by
      rw [← tempBins_length inst S i, hr_eq]
      exact hcorr.1
    have hget : (sortedOtherBins inst S i)[r - 1]'(by omega) = B := by
      have hopt : (sortedOtherBins inst S i)[r - 1]? =
          some ((sortedOtherBins inst S i)[r - 1]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      rw [hopt] at hB'_get
      exact Option.some.inj hB'_get
    have hv := hcorr.2.1 (hr_eq ▸ hr1)
    have hB_mem : B ∈ S.bins ∧ B ≠ binOf S i :=
      (sortedOtherBins_mem_iff inst S i B).mp (hget ▸ List.getElem_mem _)
    have hne_excl : r ≠ moveTwoToOneExcl inst S i j := by rw [hr_eq]; exact hv.1
    have hB_j : B ≠ binOf S j := fun heq ↦ hne_excl
      ((moveTwoToOneExcl_eq_iff hr1 hr_len).mpr (hget.trans heq))
    have hrem_i : ((binOf S i).erase i).HasNonAdjColorPerm inst.color := by
      have := (sortedRemItems_mem_iff inst S i).mp hi_rem
      rwa [isRemovableItem_def] at this
    have hrem_j : ((binOf S j).erase j).HasNonAdjColorPerm inst.color := by
      have := (sortedRemItems_mem_iff inst S j).mp hj_mem
      rwa [isRemovableItem_def] at this
    refine (isValidMoveTwoToOne_iff_tightColorOver (Ne.symm hbad.1)
      hB_mem.1 hB_mem.2 hB_j hrem_i hrem_j).mpr ⟨?_, ?_⟩
    · have htmp : (tempBins inst S i)[auxMoveOverOne inst (tempBins inst S i)
          (moveTwoToOneExcl inst S i) j - 1]'(by
          have := auxMoveOverOne_le_length inst (tempBins inst S i)
            (moveTwoToOneExcl inst S i) j; omega) = insert i B := by
        rw [← hget]
        simp [tempBins_def, hr_eq]
      rw [← htmp]
      exact hv.2.1
    · have htmp : (tempBins inst S i)[auxMoveOverOne inst (tempBins inst S i)
          (moveTwoToOneExcl inst S i) j - 1]'(by
          have := auxMoveOverOne_le_length inst (tempBins inst S i)
            (moveTwoToOneExcl inst S i) j; omega) = insert i B := by
        rw [← hget]
        simp [tempBins_def, hr_eq]
      rw [← htmp]
      exact hv.2.2

private lemma moveTwoToOneForItem_dom [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i j : ι} {B : Finset ι}
    (h : IsValidMoveTwoToOne inst S i j B) :
    ∃ B₀ : Finset ι, ∃ h₀ : IsValidMoveTwoToOne inst S i j B₀,
      (i, j, B₀) ∈ moveTwoToOneForItem inst S i ∧
      objH inst (applyMoveTwoToOne inst S i j B₀ h₀) ≤
        objH inst (applyMoveTwoToOne inst S i j B h) := by
  have hv := (isValidMoveTwoToOne_iff inst S i j B).mp h
  have hi_rem : i ∈ sortedRemItems inst S := by
    refine (sortedRemItems_mem_iff inst S i).mpr ?_
    rw [isRemovableItem_def]
    exact hv.2.2.2.2.2.1
  have hj_rem : j ∈ sortedRemItems inst S := by
    refine (sortedRemItems_mem_iff inst S j).mpr ?_
    rw [isRemovableItem_def]
    exact hv.2.2.2.2.2.2.1
  have hB_other : B ∈ sortedOtherBins inst S i :=
    (sortedOtherBins_mem_iff inst S i B).mpr ⟨hv.2.1, hv.2.2.1⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hB_other
  have hk1 : 1 ≤ k + 1 := by omega
  have hk2 : k + 1 ≤ (tempBins inst S i).length := by
    rw [tempBins_length]; omega
  have hk_ne : k + 1 ≠ moveTwoToOneExcl inst S i j := by
    intro heq
    have hBj := (moveTwoToOneExcl_eq_iff hk1 (by omega)).mp heq
    simp only [Nat.add_sub_cancel, hk_eq] at hBj
    exact hv.2.2.2.1 hBj
  have htc_iff := (isValidMoveTwoToOne_iff_tightColorOver hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
    hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1).mp h
  have htmp_k : (tempBins inst S i)[(k + 1) - 1]'(by omega) = insert i B := by
    simp [tempBins_def, hk_eq]
  have hcorr := auxMoveOverOne_correct inst (tempBins_pairwise inst S i)
    (moveTwoToOneExcl inst S i) j
  dsimp only at hcorr
  set r := auxMoveOverOne inst (tempBins inst S i) (moveTwoToOneExcl inst S i) j
  have hkr : k + 1 ≤ r := hcorr.2.2.1 (k + 1) hk1 hk2 hk_ne (htmp_k ▸ htc_iff.1)
    (htmp_k ▸ htc_iff.2)
  have hr1 : 1 ≤ r := le_trans hk1 hkr
  have hr_len : r ≤ (sortedOtherBins inst S i).length := by
    rw [← tempBins_length inst S i]; exact hcorr.1
  set B₀ := (sortedOtherBins inst S i)[r - 1]'(by omega)
  have hmem_mv : (j, r) ∈ auxMoveOverAlgMoves inst (sortedRemItems inst S)
      (tempBins inst S i) (moveTwoToOneExcl inst S i) :=
    (auxMoveOverAlgMoves_mem_iff inst (sortedRemItems_pairwise inst S)
      (tempBins_pairwise inst S i) (moveTwoToOneExcl inst S i)).mpr ⟨hj_rem, rfl, hr1⟩
  have hmem_for : (i, j, B₀) ∈ moveTwoToOneForItem inst S i := by
    rw [moveTwoToOneForItem_def, List.mem_filterMap]
    refine ⟨(j, r), hmem_mv, ?_⟩
    have hne_ji : binOf S j ≠ binOf S i := hv.1.symm
    have hnot : ¬ (binOf S j = binOf S i ∨ r = 0) := by push Not; exact ⟨hne_ji, by omega⟩
    dsimp only
    rw [ite_eq_right hnot, List.getElem?_eq_getElem (by omega)]
    rfl
  have h₀ : IsValidMoveTwoToOne inst S i j B₀ := moveTwoToOneForItem_sound hi_rem hmem_for
  have hres_le : inst.resCap B₀ ≤ inst.resCap B := by
    rw [← hk_eq]
    rcases eq_or_lt_of_le hkr with heq | hlt
    · have : r - 1 = k := by omega
      simp [B₀, this]
    · exact (List.pairwise_iff_getElem.mp (sortedOtherBins_pairwise inst S i))
        k (r - 1) hk_lt (by omega) (by omega)
  exact ⟨B₀, h₀, hmem_for, applyMoveTwoToOne_dominance_of_resCap_le h₀ h hres_le⟩

private lemma mem_moveTwoToOneForItem_fst [DecidableEq ι] {inst : CBPPInstance ι κ}
    {S : CBPPPacking inst} {i : ι} {t : ι × ι × Finset ι}
    (ht : t ∈ moveTwoToOneForItem inst S i) : t.1 = i := by
  rw [moveTwoToOneForItem_def, List.mem_filterMap] at ht
  rcases ht with ⟨⟨j', r⟩, _, hp⟩
  dsimp only at hp
  by_cases hbad : binOf S j' = binOf S i ∨ r = 0
  · rw [ite_eq_left hbad] at hp; cases hp
  · rw [ite_eq_right hbad] at hp
    obtain ⟨B, _, rfl⟩ := Option.map_eq_some_iff.mp hp
    rfl

/-- **Global Optimality of `moveTwoToOneFast` (`Section 6.2.3`)**:
1. `moveTwoToOneFast inst S = none` iff no valid Move-Two-to-One move exists.
2. Whenever `moveTwoToOneFast inst S = some (i*, j*, B*)`, `(i*, j*, B*)` is valid and achieves
   the minimum `objH` among all valid Move-Two-to-One moves.
3. `bestMoveTwoToOnePacking inst S` satisfies `objH ≤ objH inst S`, and strictly improves `objH`
   iff some valid Move-Two-to-One move strictly improves `objH`. -/
theorem moveTwoToOneFast_correct [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    (moveTwoToOneFast inst S = none ↔ ∀ i j : ι, ∀ B : Finset ι,
      ¬ IsValidMoveTwoToOne inst S i j B) ∧
    (∀ i' j' : ι, ∀ B' : Finset ι, moveTwoToOneFast inst S = some (i', j', B') →
      ∃ h' : IsValidMoveTwoToOne inst S i' j' B',
        ∀ i j : ι, ∀ B : Finset ι, ∀ h : IsValidMoveTwoToOne inst S i j B,
          objH inst (applyMoveTwoToOne inst S i' j' B' h') ≤
            objH inst (applyMoveTwoToOne inst S i j B h)) ∧
    (objH inst (bestMoveTwoToOnePacking inst S) ≤ objH inst S ∧
      (objH inst (bestMoveTwoToOnePacking inst S) < objH inst S ↔
        ∃ i j B, ∃ h : IsValidMoveTwoToOne inst S i j B,
          objH inst (applyMoveTwoToOne inst S i j B h) < objH inst S)) := by
  set L := (sortedRemItems inst S).flatMap (moveTwoToOneForItem inst S)
  have hL_valid : ∀ t ∈ L, IsValidMoveTwoToOne inst S t.1 t.2.1 t.2.2 := by
    intro t ht
    rw [List.mem_flatMap] at ht
    rcases ht with ⟨i, hi, hfor⟩
    rcases t with ⟨i₀, j₀, B₀⟩
    have heq : i₀ = i := mem_moveTwoToOneForItem_fst hfor
    subst heq
    exact moveTwoToOneForItem_sound hi hfor
  have hnone : moveTwoToOneFast inst S = none ↔
      ∀ i j : ι, ∀ B : Finset ι, ¬ IsValidMoveTwoToOne inst S i j B := by
    rw [moveTwoToOneFast_def, bestMoveTwoToOneOfList_nil]
    constructor
    · intro hnil i j B hval
      obtain ⟨B₀, _, hmem0, _⟩ := moveTwoToOneForItem_dom hval
      have hi_rem : i ∈ sortedRemItems inst S := (sortedRemItems_mem_iff inst S i).mpr
        (by
          rw [isRemovableItem_def]
          exact ((isValidMoveTwoToOne_iff inst S i j B).mp hval).2.2.2.2.2.1)
      have hmemL : (i, j, B₀) ∈ L := List.mem_flatMap.mpr ⟨i, hi_rem, hmem0⟩
      change L = [] at hnil
      rw [hnil] at hmemL
      simp at hmemL
    · intro hno
      cases hL : L with
      | nil => exact hL
      | cons t ts =>
        have ht := hL_valid t (hL ▸ List.mem_cons_self)
        exact False.elim (hno t.1 t.2.1 t.2.2 ht)
  have hsome : ∀ i' j' : ι, ∀ B' : Finset ι, moveTwoToOneFast inst S = some (i', j', B') →
      ∃ h' : IsValidMoveTwoToOne inst S i' j' B',
        ∀ i j : ι, ∀ B : Finset ι, ∀ h : IsValidMoveTwoToOne inst S i j B,
          objH inst (applyMoveTwoToOne inst S i' j' B' h') ≤
            objH inst (applyMoveTwoToOne inst S i j B h) := by
    intro i' j' B' hfast
    rw [moveTwoToOneFast_def] at hfast
    have hmem' := bestMoveTwoToOneOfList_mem hfast
    have h' : IsValidMoveTwoToOne inst S i' j' B' := hL_valid (i', j', B') hmem'
    refine ⟨h', fun i j B h ↦ ?_⟩
    obtain ⟨B₀, h₀, hmem0, hdom⟩ := moveTwoToOneForItem_dom h
    have hi_rem : i ∈ sortedRemItems inst S := (sortedRemItems_mem_iff inst S i).mpr
      (by rw [isRemovableItem_def]; exact ((isValidMoveTwoToOne_iff inst S i j B).mp h).2.2.2.2.2.1)
    have hmemL : (i, j, B₀) ∈ L := List.mem_flatMap.mpr ⟨i, hi_rem, hmem0⟩
    have hbest := bestMoveTwoToOneOfList_le hfast (i, j, B₀) hmemL
    rw [moveTwoToOneObj_of_valid h', moveTwoToOneObj_of_valid h₀] at hbest
    exact hbest.trans hdom
  refine ⟨hnone, hsome, ?_⟩
  classical
  rw [bestMoveTwoToOnePacking_def]
  cases hf : moveTwoToOneFast inst S with
  | none =>
    simp only [Option.elim_none]
    refine ⟨le_rfl, ⟨fun hlt ↦ False.elim (lt_irrefl _ hlt), ?_⟩⟩
    rintro ⟨i, j, B, h, _⟩
    exact False.elim ((hnone.mp hf) i j B h)
  | some t =>
    rcases t with ⟨i', j', B'⟩
    obtain ⟨h', hmin⟩ := hsome i' j' B' hf
    simp only [Option.elim_some]
    rw [dite_eq_left h']
    split_ifs with himp
    · refine ⟨le_of_lt himp, ⟨fun _ ↦ ⟨i', j', B', h', himp⟩, fun _ ↦ himp⟩⟩
    · refine ⟨le_rfl, ⟨fun hlt ↦ False.elim (lt_irrefl _ hlt), ?_⟩⟩
      rintro ⟨i, j, B, h, hlt⟩
      exact False.elim (himp (lt_of_le_of_lt (hmin i j B h) hlt))

/-- Nonnegativity/monotonicity corollary: `bestMoveTwoToOnePacking` never worsens `objH`. -/
theorem bestMoveTwoToOnePacking_objH_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    objH inst (bestMoveTwoToOnePacking inst S) ≤ objH inst S :=
  (moveTwoToOneFast_correct inst S).2.2.1

private lemma list_sum_map_le {α : Type*} (f : α → ℕ) (M : ℕ) :
    ∀ L : List α, (∀ x ∈ L, f x ≤ M) → (L.map f).sum ≤ L.length * M
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := list_sum_map_le f M xs fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- **Quadratic time complexity (Section 6.2.3)**: `moveTwoToOneFastSteps` executes at
most `6 * (Fintype.card ι) ^ 2` (`Θ(n^2)`) operational steps. -/
theorem moveTwoToOneFast_steps_le [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    moveTwoToOneFastSteps inst S ≤ 6 * (Fintype.card ι) ^ 2 := by
  rw [moveTwoToOneFastSteps_def]
  have hsum : ((sortedRemItems inst S).map fun i ↦
      (auxMoveOverAlg inst (sortedRemItems inst S) (tempBins inst S i)
        (moveTwoToOneExcl inst S i)).totalSteps).sum ≤
      (sortedRemItems inst S).length * (6 * Fintype.card ι) := by
    refine list_sum_map_le _ (6 * Fintype.card ι) (sortedRemItems inst S) fun i _ ↦ ?_
    have h1 := auxMoveOverAlg_steps_le inst (sortedRemItems inst S) (tempBins inst S i)
      (moveTwoToOneExcl inst S i)
    have h2 := sortedRemItems_length_le inst S
    have h3 : (tempBins inst S i).length ≤ Fintype.card ι := by
      rw [tempBins_length]
      exact sortedOtherBins_length_le inst S i
    omega
  have hlen := sortedRemItems_length_le inst S
  calc
    ((sortedRemItems inst S).map fun i ↦
      (auxMoveOverAlg inst (sortedRemItems inst S) (tempBins inst S i)
        (moveTwoToOneExcl inst S i)).totalSteps).sum
      ≤ (sortedRemItems inst S).length * (6 * Fintype.card ι) := hsum
    _ ≤ Fintype.card ι * (6 * Fintype.card ι) := Nat.mul_le_mul_right _ hlen
    _ = 6 * (Fintype.card ι) ^ 2 := by ring

private lemma list_sum_map_ge {α : Type*} (f : α → ℕ) (M : ℕ) :
    ∀ L : List α, (∀ x ∈ L, M ≤ f x) → L.length * M ≤ (L.map f).sum
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have ih := list_sum_map_ge f M xs fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private lemma bin_card_le_two_mul_removable [DecidableEq ι] (inst : CBPPInstance ι κ)
    (B S : Finset ι) (hperm : B.HasNonAdjColorPerm inst.color)
    (hS : ∀ x, x ∈ S ↔ x ∈ B ∧ (B.erase x).HasNonAdjColorPerm inst.color) :
    B.card ≤ 2 * S.card := by
  classical
  cases ht : B.tightColor inst.color with
  | some g =>
    have hsub : B.filter (fun x ↦ inst.color x = g) ⊆ S := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact (hS x).mpr ⟨hx.1, Finset.hasNonAdjColorPerm_erase_of_eq_tightColor hx.1 (hx.2 ▸ ht)⟩
    have hcard := (Finset.tightColor_eq_some_iff).mp ht
    have hle := Finset.card_le_card hsub
    omega
  | none =>
    have hsub : B ⊆ S := by
      intro x hx
      refine (hS x).mpr ⟨hx, ?_⟩
      rw [Finset.hasNonAdjColorPerm_iff]
      intro g
      have h1 := (Finset.hasNonAdjColorPerm_iff B inst.color).mp hperm g
      have h2 := (Finset.tightColor_eq_none_iff.mp ht) g
      have h3 : ((B.erase x).filter fun i ↦ inst.color i = g).card ≤
          (B.filter fun i ↦ inst.color i = g).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have h4 : (B.erase x).card + 1 = B.card := by
        rw [Finset.card_erase_of_mem hx]; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx⟩)
      omega
    have hle := Finset.card_le_card hsub
    omega

private lemma list_disjoint_sum_card_le {α : Type*} (U : Finset α) :
    ∀ L : List (Finset α), L.Pairwise Disjoint → (∀ A ∈ L, A ⊆ U) →
      (L.map Finset.card).sum ≤ U.card
  | [], _, _ => by simp
  | A :: L, hp, hsub => by
    classical
    rw [List.pairwise_cons] at hp
    have ih := list_disjoint_sum_card_le (U \ A) L hp.2 fun B hB ↦
      Finset.subset_sdiff.mpr ⟨hsub B (List.mem_cons_of_mem A hB), (hp.1 B hB).symm⟩
    have hA : A ⊆ U := hsub A List.mem_cons_self
    have hcard : (U \ A).card + A.card = U.card := by
      rw [Finset.card_sdiff_of_subset hA]; exact Nat.sub_add_cancel (Finset.card_le_card hA)
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma list_foldr_union_card_le {α : Type*} [DecidableEq α] :
    ∀ L : List (Finset α),
      (L.foldr (fun A B : Finset α ↦ A ∪ B) ∅).card ≤ (L.map Finset.card).sum
  | [] => by simp
  | A :: L => by
    simp only [List.map_cons, List.sum_cons]
    change (A ∪ L.foldr (fun A B : Finset α ↦ A ∪ B) ∅).card ≤ _
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (list_foldr_union_card_le L) _)

private lemma mem_foldr_union_of_mem {α : Type*} [DecidableEq α] {x : α} :
    ∀ {L : List (Finset α)}, (∃ B ∈ L, x ∈ B) →
      x ∈ L.foldr (fun A B : Finset α ↦ A ∪ B) ∅
  | [], ⟨_, hB, _⟩ => by simp at hB
  | A :: L, ⟨B, hB, hxB⟩ => by
    change x ∈ A ∪ L.foldr (fun A B : Finset α ↦ A ∪ B) ∅
    rw [Finset.mem_union]
    rcases List.mem_cons.mp hB with rfl | hmem
    · exact Or.inl hxB
    · exact Or.inr (mem_foldr_union_of_mem ⟨B, hmem, hxB⟩)

private lemma sortedRemItems_length_ge (inst : CBPPInstance ι κ) (S : CBPPPacking inst) :
    Fintype.card ι ≤ 2 * (sortedRemItems inst S).length := by
  classical
  let f : Finset ι → Finset ι := fun B ↦ B.filter fun x ↦ (B.erase x).HasNonAdjColorPerm inst.color
  let remSet : Finset ι := Finset.univ.filter fun i ↦ IsRemovableItem inst S i
  have hcov : (Finset.univ : Finset ι) ⊆ S.bins.foldr (fun A B : Finset ι ↦ A ∪ B) ∅ :=
    fun i _ ↦ mem_foldr_union_of_mem (S.cover i)
  have hcard_univ : Fintype.card ι ≤ (S.bins.map Finset.card).sum := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card hcov).trans (list_foldr_union_card_le S.bins)
  have htwo : (S.bins.map Finset.card).sum ≤ 2 * (S.bins.map (fun B ↦ (f B).card)).sum := by
    have hgen : ∀ L : List (Finset ι), (∀ B ∈ L, B.HasNonAdjColorPerm inst.color) →
        (L.map Finset.card).sum ≤ 2 * (L.map (fun B ↦ (f B).card)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons B bs ih =>
        have hB := bin_card_le_two_mul_removable inst B (f B) (hL B List.mem_cons_self)
          fun x ↦ Finset.mem_filter
        have ib := ih fun C hC ↦ hL C (List.mem_cons_of_mem B hC)
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hgen S.bins fun B hB ↦ (S.valid B hB).2
  have hdisj : (S.bins.map f).Pairwise Disjoint := by
    rw [List.pairwise_map]
    exact S.pairwiseDisjoint.imp fun h ↦
      h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsub : ∀ A ∈ S.bins.map f, A ⊆ remSet := by
    intro A hA x hx
    rcases List.mem_map.mp hA with ⟨B, hB, rfl⟩
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [isRemovableItem_def, ← eq_binOf_of_mem hB hx.1]
    exact hx.2
  have hsum_rem : (S.bins.map (fun B ↦ (f B).card)).sum ≤ remSet.card := by
    have hmap : S.bins.map (fun B ↦ (f B).card) = (S.bins.map f).map Finset.card := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact list_disjoint_sum_card_le remSet (S.bins.map f) hdisj hsub
  have hlen_rem : remSet.card = (sortedRemItems inst S).length := by
    rw [sortedRemItems_def, (List.mergeSort_perm _ _).length_eq]
    have hperm : (Finset.univ.toList.filter fun i ↦ decide (IsRemovableItem inst S i)).Perm
        remSet.toList := by
      refine (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
        (Finset.nodup_toList _)).mpr fun x ↦ ?_
      simp [remSet]
    rw [hperm.length_eq, Finset.length_toList]
  omega

/-- Matching quadratic `Ω(n^2)` lower bound (Section 6.2.3):
`(Fintype.card ι) ^ 2 ≤ 4 * moveTwoToOneFastSteps inst S`. -/
theorem moveTwoToOneFast_steps_ge [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    (Fintype.card ι) ^ 2 ≤ 4 * moveTwoToOneFastSteps inst S := by
  rw [moveTwoToOneFastSteps_def]
  have hsum : (sortedRemItems inst S).length * (sortedRemItems inst S).length ≤
      ((sortedRemItems inst S).map fun i ↦
        (auxMoveOverAlg inst (sortedRemItems inst S) (tempBins inst S i)
          (moveTwoToOneExcl inst S i)).totalSteps).sum := by
    refine list_sum_map_ge _ (sortedRemItems inst S).length (sortedRemItems inst S) fun i _ ↦ ?_
    have h1 := auxMoveOverAlg_steps_ge inst (sortedRemItems inst S) (tempBins inst S i)
      (moveTwoToOneExcl inst S i)
    omega
  have hhalf := sortedRemItems_length_ge inst S
  nlinarith

/-- Combined two-sided `Θ(n^2)` step bound for `moveTwoToOneFast` (`sn-article.tex:401`). -/
theorem moveTwoToOneFast_steps_theta [DecidableEq ι] (inst : CBPPInstance ι κ)
    (S : CBPPPacking inst) :
    (Fintype.card ι) ^ 2 ≤ 4 * moveTwoToOneFastSteps inst S ∧
      moveTwoToOneFastSteps inst S ≤ 6 * (Fintype.card ι) ^ 2 :=
  ⟨moveTwoToOneFast_steps_ge inst S, moveTwoToOneFast_steps_le inst S⟩

end MoveTwoToOneAlgorithm

end Papers.arxiv_2310_04471
