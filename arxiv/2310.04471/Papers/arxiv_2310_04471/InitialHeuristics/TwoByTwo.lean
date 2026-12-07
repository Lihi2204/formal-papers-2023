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

public import Papers.arxiv_2310_04471.InitialHeuristics.BestFit

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two-by-Two Heuristic for the Colored Bin Packing Problem

Formalization of Section 5.5 (Algorithm 3, `alg:TwoByTwo`) of da Silva, Borges, and Schouery,
*Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem* (`arXiv:2310.04471v2`):

1. **Evaluation (`twoByTwoScore`)**: zero-guarded objective, nonnegativity, and Color-Class
   Decomposition (`twoByTwo_colorClass_card_eq`, `twoByTwoScore_le_iff_of_colorClass`).
2. **Algorithm 3 (`twoByTwoMoveScore`, `twoByTwoFillBin`, `twoByTwoBins`, `twoByTwoPacking`)**:
   greedily inserts 1 or 2 items per move, returning a feasible `CBPPPacking`.
3. **Complexity (`twoByTwoFillStats`, `twoByTwoStats`)**: at most `Fintype.card ι` outer bins and
   inner moves, and two-sided `Θ(n^2)` evaluation bounds
   `(Fintype.card ι) ^ 2 ≤ st.2.2 ≤ 5 * (Fintype.card ι) ^ 2` (`twoByTwoStats_ge`,
   `twoByTwoStats_univ_le`, `twoByTwoStats_univ_theta`, `sn-article.tex:255`).

## Main declarations

- `Papers.arxiv_2310_04471.twoByTwoScore`, `twoByTwoScore_def`, `twoByTwoScore_eq_of_pos`,
  `twoByTwoScore_nonneg`, `twoByTwo_colorClass_card_eq`, `twoByTwoScore_le_iff_of_colorClass`,
  `twoByTwoScore_lt_iff_of_colorClass`, `twoByTwoMoveScore`, `twoByTwoFillBin`,
  `twoByTwoFillBin_invariant`, `twoByTwoBins`, `twoByTwoBins_packInv`, `twoByTwoPacking`,
  `twoByTwoFillStats`, `twoByTwoFillStats_spec`, `twoByTwoStats`, `twoByTwoStats_le`,
  `twoByTwoStats_ge`, `twoByTwoStats_univ_le`, `twoByTwoStats_univ_theta`
  (all in `namespace Papers.arxiv_2310_04471`).

## Source correspondence

- `sn-article.tex:249-293` (Section 5.5, `alg:TwoByTwo`): `twoByTwoScore`,
  `twoByTwo_colorClass_card_eq`, `twoByTwoScore_le_iff_of_colorClass`, `twoByTwoFillBin`,
  `twoByTwoBins`, `twoByTwoPacking`, and the `Θ(n^2)` bounds (`sn-article.tex:255`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section Section5_5_TwoByTwo

/-- Two-by-Two evaluation function `f` (`Section 5.5`):
`((res - wi - wj) / W)^2 + |S^{ij}| * (|S_g^{ij}| / |S^{ij}| - |S_g^0| / |S^0|)^2`
with zero-guarded divisions returning `0` when `W = 0` or `sCard = 0` or `s0Card = 0`. -/
@[expose] noncomputable def twoByTwoScore (W res wi wj : ℝ)
    (sCard sgCard s0Card sg0Card : ℕ) : ℝ :=
  (if W = 0 then 0 else ((res - wi - wj) / W) ^ 2) +
    (if sCard = 0 ∨ s0Card = 0 then 0
     else (sCard : ℝ) * ((sgCard : ℝ) / (sCard : ℝ) - (sg0Card : ℝ) / (s0Card : ℝ)) ^ 2)

/-- Definitional formula for `twoByTwoScore`. -/
theorem twoByTwoScore_def (W res wi wj : ℝ) (sCard sgCard s0Card sg0Card : ℕ) :
    twoByTwoScore W res wi wj sCard sgCard s0Card sg0Card =
      (if W = 0 then 0 else ((res - wi - wj) / W) ^ 2) +
        (if sCard = 0 ∨ s0Card = 0 then 0
         else (sCard : ℝ) * ((sgCard : ℝ) / (sCard : ℝ) - (sg0Card : ℝ) / (s0Card : ℝ)) ^ 2) :=
  rfl

/-- Unfolding formula for `twoByTwoScore` under strictly positive denominators. -/
theorem twoByTwoScore_eq_of_pos {W res wi wj : ℝ} {sCard sgCard s0Card sg0Card : ℕ}
    (hW : 0 < W) (hs : 0 < sCard) (hs0 : 0 < s0Card) :
    twoByTwoScore W res wi wj sCard sgCard s0Card sg0Card =
      ((res - wi - wj) / W) ^ 2 +
        (sCard : ℝ) * ((sgCard : ℝ) / (sCard : ℝ) - (sg0Card : ℝ) / (s0Card : ℝ)) ^ 2 := by
  rw [twoByTwoScore_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hW.ne' h),
    ite_eq_right_iff.mpr fun h ↦ False.elim (by omega)]

/-- `twoByTwoScore` is always nonnegative. -/
theorem twoByTwoScore_nonneg (W res wi wj : ℝ) (sCard sgCard s0Card sg0Card : ℕ) :
    0 ≤ twoByTwoScore W res wi wj sCard sgCard s0Card sg0Card := by
  rw [twoByTwoScore_def]
  exact add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity)

/-- **Color-Class Decomposition Cardinality Lemma (`Section 5.5`)**:
fixing a color-class pair `(S₁, S₂) ∈ {(S_g, S_g), (S_g, S_o), (S_o, S_g), (S_o, S_o)}` keeps
both `|S \ {i, j}|` and `|(S \ {i, j}) ∩ S_g|` constant over all distinct `i ∈ S₁`, `j ∈ S₂`. -/
theorem twoByTwo_colorClass_card_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (c : ι → κ) (g : κ) (S₁ S₂ : Finset ι)
    (hS₁ : S₁ = S.filter (fun x ↦ c x = g) ∨ S₁ = S.filter (fun x ↦ c x ≠ g))
    (hS₂ : S₂ = S.filter (fun x ↦ c x = g) ∨ S₂ = S.filter (fun x ↦ c x ≠ g))
    {i j i' j' : ι} (hi : i ∈ S₁) (hj : j ∈ S₂) (hne : i ≠ j)
    (hi' : i' ∈ S₁) (hj' : j' ∈ S₂) (hne' : i' ≠ j') :
    ((S.erase i).erase j).card = ((S.erase i').erase j').card ∧
      (((S.erase i).erase j).filter fun x ↦ c x = g).card =
        (((S.erase i').erase j').filter fun x ↦ c x = g).card := by
  have mem_S : ∀ {A : Finset ι} {x : ι},
      (A = S.filter (fun y ↦ c y = g) ∨ A = S.filter (fun y ↦ c y ≠ g)) → x ∈ A → x ∈ S :=
    fun hA hx ↦ by rcases hA with rfl | rfl <;> exact (Finset.mem_filter.mp hx).1
  refine ⟨by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, mem_S hS₂ hj⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne'.symm, mem_S hS₂ hj'⟩),
    Finset.card_erase_of_mem (mem_S hS₁ hi), Finset.card_erase_of_mem (mem_S hS₁ hi')], ?_⟩
  let Sg := S.filter fun x ↦ c x = g
  have hnot : ∀ {x : ι}, x ∈ S.filter (fun y ↦ c y ≠ g) → x ∉ Sg := fun hx hm ↦
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hm).2
  have hfilt_er : ∀ a b : ι,
      ((S.erase a).erase b).filter (fun x ↦ c x = g) = (Sg.erase a).erase b :=
    fun a b ↦ by ext x; simp only [Finset.mem_filter, Finset.mem_erase, Sg]; tauto
  rw [hfilt_er i j, hfilt_er i' j']
  rcases hS₁ with rfl | rfl <;> rcases hS₂ with rfl | rfl
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hj⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne'.symm, hj'⟩),
      Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hi']
  · rw [Finset.erase_eq_of_notMem (fun h ↦ hnot hj (Finset.mem_erase.mp h).2),
      Finset.erase_eq_of_notMem (fun h ↦ hnot hj' (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem hi, Finset.card_erase_of_mem hi']
  · rw [Finset.erase_eq_of_notMem (hnot hi), Finset.erase_eq_of_notMem (hnot hi'),
      Finset.card_erase_of_mem hj, Finset.card_erase_of_mem hj']
  · rw [Finset.erase_eq_of_notMem (hnot hi), Finset.erase_eq_of_notMem (hnot hj),
      Finset.erase_eq_of_notMem (hnot hi'), Finset.erase_eq_of_notMem (hnot hj')]

/-- **Color-Class Decomposition Order Theorem (`Section 5.5`)**:
within a fixed color-class block `(S₁, S₂) ∈ {(S_g, S_g), (S_g, S_o), (S_o, S_g), (S_o, S_o)}`,
comparing `twoByTwoScore` over pairs fitting into residual capacity `res` is equivalent to
comparing `w i' + w j' ≤ w i + w j`. -/
theorem twoByTwoScore_le_iff_of_colorClass {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {W res : ℝ} (hW : 0 < W) (w : ι → ℝ) (S : Finset ι) (c : ι → κ) (g : κ)
    (s0Card sg0Card : ℕ) (S₁ S₂ : Finset ι)
    (hS₁ : S₁ = S.filter (fun x ↦ c x = g) ∨ S₁ = S.filter (fun x ↦ c x ≠ g))
    (hS₂ : S₂ = S.filter (fun x ↦ c x = g) ∨ S₂ = S.filter (fun x ↦ c x ≠ g))
    {i j i' j' : ι} (hi : i ∈ S₁) (hj : j ∈ S₂) (hne : i ≠ j)
    (hi' : i' ∈ S₁) (hj' : j' ∈ S₂) (hne' : i' ≠ j')
    (hfit : w i + w j ≤ res) (hfit' : w i' + w j' ≤ res) :
    twoByTwoScore W res (w i) (w j) ((S.erase i).erase j).card
        (((S.erase i).erase j).filter fun x ↦ c x = g).card s0Card sg0Card ≤
      twoByTwoScore W res (w i') (w j') ((S.erase i').erase j').card
        (((S.erase i').erase j').filter fun x ↦ c x = g).card s0Card sg0Card ↔
      w i' + w j' ≤ w i + w j := by
  obtain ⟨hc1, hc2⟩ :=
    twoByTwo_colorClass_card_eq S c g S₁ S₂ hS₁ hS₂ hi hj hne hi' hj' hne'
  rw [twoByTwoScore_def, twoByTwoScore_def, hc1, hc2]
  simp only [ite_eq_right_iff.mpr fun h ↦ False.elim (hW.ne' h), add_le_add_iff_right]
  have ha : 0 ≤ (res - w i - w j) / W := div_nonneg (by linarith) hW.le
  have hb : 0 ≤ (res - w i' - w j') / W := div_nonneg (by linarith) hW.le
  have hsq : ((res - w i - w j) / W) ^ 2 ≤ ((res - w i' - w j') / W) ^ 2 ↔
      (res - w i - w j) / W ≤ (res - w i' - w j') / W :=
    ⟨fun h ↦ by nlinarith, fun h ↦ sq_le_sq' (by linarith) h⟩
  rw [hsq, div_le_div_iff_of_pos_right hW]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict order version of `twoByTwoScore_le_iff_of_colorClass`. -/
theorem twoByTwoScore_lt_iff_of_colorClass {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {W res : ℝ} (hW : 0 < W) (w : ι → ℝ) (S : Finset ι) (c : ι → κ) (g : κ)
    (s0Card sg0Card : ℕ) (S₁ S₂ : Finset ι)
    (hS₁ : S₁ = S.filter (fun x ↦ c x = g) ∨ S₁ = S.filter (fun x ↦ c x ≠ g))
    (hS₂ : S₂ = S.filter (fun x ↦ c x = g) ∨ S₂ = S.filter (fun x ↦ c x ≠ g))
    {i j i' j' : ι} (hi : i ∈ S₁) (hj : j ∈ S₂) (hne : i ≠ j)
    (hi' : i' ∈ S₁) (hj' : j' ∈ S₂) (hne' : i' ≠ j')
    (hfit : w i + w j ≤ res) (hfit' : w i' + w j' ≤ res) :
    twoByTwoScore W res (w i) (w j) ((S.erase i).erase j).card
        (((S.erase i).erase j).filter fun x ↦ c x = g).card s0Card sg0Card <
      twoByTwoScore W res (w i') (w j') ((S.erase i').erase j').card
        (((S.erase i').erase j').filter fun x ↦ c x = g).card s0Card sg0Card ↔
      w i' + w j' < w i + w j := by
  rw [lt_iff_not_ge, lt_iff_not_ge, twoByTwoScore_le_iff_of_colorClass hW w S c g s0Card sg0Card
    S₁ S₂ hS₁ hS₂ hi' hj' hne' hi hj hne hfit' hfit]

/-- Move score in Algorithm 3 (`twoByTwoScore` for single-item and two-item insertions). -/
@[expose] noncomputable def twoByTwoMoveScore {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) (g : κ) :
    Sum ι (ι × ι) → ℝ := by
  classical
  exact fun mv ↦ match mv with
    | Sum.inl i =>
      let rem' := rem.erase i
      twoByTwoScore inst.capacity (inst.resCap Bbar) (inst.weight i) 0
        rem'.card (rem'.filter fun x ↦ inst.color x = g).card s0Card sg0Card
    | Sum.inr (i, j) =>
      let rem' := (rem.erase i).erase j
      twoByTwoScore inst.capacity (inst.resCap Bbar) (inst.weight i) (inst.weight j)
        rem'.card (rem'.filter fun x ↦ inst.color x = g).card s0Card sg0Card

private noncomputable def twoByTwoBestMove {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) (g : κ) :
    Option (Sum ι (ι × ι)) := by
  classical
  exact listArgminBy? (twoByTwoMoveScore inst s0Card sg0Card Bbar rem g)
    ((rem.toList.filterMap fun i ↦
        if i ∉ Bbar ∧ inst.IsPattern (insert i Bbar) then some (Sum.inl i) else none) ++
      (rem.toList.flatMap fun i ↦ (rem.erase i).toList.filterMap fun j ↦
        if i ∉ Bbar ∧ j ∉ Bbar ∧ inst.IsPattern (insert j (insert i Bbar))
        then some (Sum.inr (i, j)) else none))

private lemma twoByTwoBestMove_inl_spec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {s0Card sg0Card : ℕ} {Bbar rem : Finset ι} {g : κ} {i : ι}
    (h : twoByTwoBestMove inst s0Card sg0Card Bbar rem g = some (Sum.inl i)) :
    i ∈ rem ∧ i ∉ Bbar ∧ inst.IsPattern (insert i Bbar) := by
  classical
  rw [twoByTwoBestMove] at h
  rcases List.mem_append.mp (listArgminBy_mem _ h) with h1 | h2
  · rcases List.mem_filterMap.mp h1 with ⟨i', hi', heq⟩
    split_ifs at heq with hcond; cases Option.some.inj heq
    exact ⟨Finset.mem_toList.mp hi', hcond.1, hcond.2⟩
  · rcases List.mem_flatMap.mp h2 with ⟨a, _, ha⟩
    rcases List.mem_filterMap.mp ha with ⟨b, _, hb⟩; split_ifs at hb; simp at hb

private lemma twoByTwoBestMove_inr_spec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {inst : CBPPInstance ι κ} {s0Card sg0Card : ℕ} {Bbar rem : Finset ι} {g : κ} {i j : ι}
    (h : twoByTwoBestMove inst s0Card sg0Card Bbar rem g = some (Sum.inr (i, j))) :
    i ∈ rem ∧ j ∈ rem.erase i ∧ i ∉ Bbar ∧ j ∉ Bbar ∧
      inst.IsPattern (insert j (insert i Bbar)) := by
  classical
  rw [twoByTwoBestMove] at h
  rcases List.mem_append.mp (listArgminBy_mem _ h) with h1 | h2
  · rcases List.mem_filterMap.mp h1 with ⟨a, _, ha⟩; split_ifs at ha; simp at ha
  · rcases List.mem_flatMap.mp h2 with ⟨i', hi', hi'_fm⟩
    rcases List.mem_filterMap.mp hi'_fm with ⟨j', hj', hj'_eq⟩
    split_ifs at hj'_eq with hcond; cases Option.some.inj hj'_eq
    exact ⟨Finset.mem_toList.mp hi', Finset.mem_toList.mp hj', hcond.1, hcond.2.1, hcond.2.2⟩

/-- Inner bin-filling loop of Two-by-Two (`Section 5.5`, Algorithm 3): greedily adds 1 or 2 items
from `rem` to `Bbar` minimizing `twoByTwoScore` until no valid move remains. -/
noncomputable def twoByTwoFillBin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) :
    Finset ι × Finset ι :=
  if _hrem : rem.Nonempty then match mostFreqColor rem inst.color with
    | none => (Bbar, rem)
    | some g => match twoByTwoBestMove inst s0Card sg0Card Bbar rem g with
      | none => (Bbar, rem)
      | some (Sum.inl i) => if _hi : i ∈ rem then
          twoByTwoFillBin inst s0Card sg0Card (insert i Bbar) (rem.erase i) else (Bbar, rem)
      | some (Sum.inr (i, j)) => if _hij : i ∈ rem ∧ j ∈ rem.erase i then
          twoByTwoFillBin inst s0Card sg0Card (insert j (insert i Bbar))
            ((rem.erase i).erase j) else (Bbar, rem)
  else (Bbar, rem)
termination_by rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem _hi
  · exact lt_trans (Finset.card_erase_lt_of_mem _hij.2) (Finset.card_erase_lt_of_mem _hij.1)

/-- Loop invariant for `twoByTwoFillBin`. -/
theorem twoByTwoFillBin_invariant {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι)
    (hne : Bbar.Nonempty) (hpat : inst.IsPattern Bbar) (hdisj : Disjoint Bbar rem) :
    let res := twoByTwoFillBin inst s0Card sg0Card Bbar rem
    res.1.Nonempty ∧ inst.IsPattern res.1 ∧ Disjoint res.1 res.2 ∧
      res.1 ∪ res.2 = Bbar ∪ rem ∧ Bbar ⊆ res.1 := by
  dsimp only; rw [twoByTwoFillBin]
  split_ifs with hrem
  · cases hmf : mostFreqColor rem inst.color with
    | none => simp [hne, hpat, hdisj]
    | some g =>
      dsimp only
      cases hmin : twoByTwoBestMove inst s0Card sg0Card Bbar rem g with
      | none => simp [hne, hpat, hdisj]
      | some mv =>
        cases mv with
        | inl i =>
          obtain ⟨hi_rem, _, hpat'⟩ := twoByTwoBestMove_inl_spec hmin
          dsimp only; rw [dite_eq_left hi_rem]
          have ih := twoByTwoFillBin_invariant inst s0Card sg0Card (insert i Bbar) (rem.erase i)
            ⟨i, Finset.mem_insert_self i _⟩ hpat' (Finset.disjoint_insert_left.mpr
              ⟨Finset.notMem_erase i rem, hdisj.mono_right (Finset.erase_subset _ _)⟩)
          exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1.trans (by
            ext x; by_cases hxi : x = i <;> simp [hxi, hi_rem]),
            (Finset.subset_insert i Bbar).trans ih.2.2.2.2⟩
        | inr p =>
          rcases p with ⟨i, j⟩
          obtain ⟨hi_rem, hj_er, _, _, hpat'⟩ := twoByTwoBestMove_inr_spec hmin
          dsimp only; rw [dite_eq_left ⟨hi_rem, hj_er⟩]
          have ih := twoByTwoFillBin_invariant inst s0Card sg0Card (insert j (insert i Bbar))
            ((rem.erase i).erase j) ⟨j, Finset.mem_insert_self j _⟩ hpat'
            (Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase j _,
              Finset.disjoint_insert_left.mpr ⟨fun hm ↦ Finset.notMem_erase i rem
                (Finset.mem_erase.mp hm).2,
                hdisj.mono_right ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩⟩)
          exact ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1.trans (by
            ext x; by_cases hxj : x = j <;> by_cases hxi : x = i <;>
              simp [hxj, hxi, (Finset.mem_erase.mp hj_er).2, hi_rem]),
            ((Finset.subset_insert i Bbar).trans (Finset.subset_insert j _)).trans ih.2.2.2.2⟩
  · simp [hne, hpat, hdisj]
termination_by rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem hi_rem
  · exact lt_trans (Finset.card_erase_lt_of_mem hj_er) (Finset.card_erase_lt_of_mem hi_rem)

/-- Bin list produced by Two-by-Two (`Section 5.5`, Algorithm 3). -/
noncomputable def twoByTwoBins {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ)
    (bins : List (Finset ι)) (rem : Finset ι) : List (Finset ι) :=
  if _hrem : rem.Nonempty then match mostFreqColor rem inst.color with
    | none => bins
    | some g => match listArgminBy?
        (fun i ↦ twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl i)) rem.toList with
      | none => bins
      | some i₀ =>
        let res := twoByTwoFillBin inst s0Card sg0Card {i₀} (rem.erase i₀)
        if _hdec : res.2.card < rem.card then
          twoByTwoBins inst s0Card sg0Card (bins ++ [res.1]) res.2
        else bins
  else bins
termination_by rem.card
decreasing_by exact _hdec

/-- `twoByTwoBins` preserves `PackInv` down to the empty remaining set. -/
theorem twoByTwoBins_packInv {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) :
    ∀ (bins : List (Finset ι)) (rem : Finset ι), PackInv inst bins rem →
      PackInv inst (twoByTwoBins inst s0Card sg0Card bins rem) ∅ := by
  intro bins rem hinv
  rw [twoByTwoBins]
  split_ifs with hrem
  · cases hmf : mostFreqColor rem inst.color with
    | none =>
      exfalso; obtain ⟨g, hg⟩ := mostFreqColor_eq_some_of_nonempty (c := inst.color) hrem
      rw [hmf] at hg; cases hg
    | some g =>
      dsimp only
      cases hi_eq : listArgminBy?
          (fun i ↦ twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl i)) rem.toList with
      | none =>
        exfalso; obtain ⟨x, hx⟩ := hrem
        have hm : x ∈ rem.toList := Finset.mem_toList.mpr hx
        simp [(listArgminBy_eq_none_iff _ _).mp hi_eq] at hm
      | some i₀ =>
        dsimp only
        have hi₀_rem : i₀ ∈ rem := Finset.mem_toList.mp (listArgminBy_mem _ hi_eq)
        have hfill := twoByTwoFillBin_invariant inst s0Card sg0Card {i₀} (rem.erase i₀)
          ⟨i₀, Finset.mem_singleton_self i₀⟩ (CBPPInstance.isPattern_singleton inst i₀) (by simp)
        dsimp only at hfill
        let res := twoByTwoFillBin inst s0Card sg0Card {i₀} (rem.erase i₀)
        have hunion : res.1 ∪ res.2 = rem := hfill.2.2.2.1.trans (by
          ext x; by_cases hxi : x = i₀ <;> simp [hxi, hi₀_rem])
        have h2_eq : rem \ res.1 = res.2 := by
          ext x; simp only [Finset.mem_sdiff, ← hunion, Finset.mem_union]
          exact ⟨fun ⟨h, hn⟩ ↦ h.elim (False.elim ∘ hn) id,
            fun h ↦ ⟨Or.inr h, fun h1 ↦ Finset.disjoint_left.mp hfill.2.2.1 h1 h⟩⟩
        have hdec : res.2.card < rem.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ hunion ▸ Finset.mem_union_right _ hx, fun heq ↦ Finset.disjoint_left.mp
            hfill.2.2.1 (hfill.2.2.2.2 (Finset.mem_singleton_self i₀))
            (by rw [heq]; exact hi₀_rem)⟩)
        rw [dite_eq_left hdec]
        have hinv' := packInv_append hinv hfill.1 (fun x hx ↦ hunion ▸ Finset.mem_union_left _ hx)
          hfill.2.1
        rw [h2_eq] at hinv'
        exact twoByTwoBins_packInv inst s0Card sg0Card (bins ++ [res.1]) res.2 hinv'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hrem] at hinv; exact hinv
termination_by _ rem _ => rem.card

/-- Two-by-Two heuristic (`Section 5.5`, Algorithm 3), returning a feasible `CBPPPacking inst`. -/
@[expose] noncomputable def twoByTwoPacking {ι κ : Type*} [Fintype ι] (inst : CBPPInstance ι κ) :
    CBPPPacking inst := by
  classical
  let S0 : Finset ι := Finset.univ
  let sg0Card : ℕ := match mostFreqColor S0 inst.color with
    | none => 0
    | some g0 => (S0.filter fun x ↦ inst.color x = g0).card
  exact packInvToPacking (twoByTwoBins_packInv inst S0.card sg0Card [] S0 (packInv_empty inst))

section Complexity

/-- Pair `(innerMoves, evalWork)` tracking inner item-addition moves and `O(|rem|)` candidate
evaluations (1-item scan plus 4 color-class passes) executed by `twoByTwoFillBin`. -/
noncomputable def twoByTwoFillStats {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) : ℕ × ℕ :=
  if _hrem : rem.Nonempty then match mostFreqColor rem inst.color with
    | none => (0, 5 * rem.card)
    | some g => match twoByTwoBestMove inst s0Card sg0Card Bbar rem g with
      | none => (0, 5 * rem.card)
      | some (Sum.inl i) => if _hi : i ∈ rem then
          let s := twoByTwoFillStats inst s0Card sg0Card (insert i Bbar) (rem.erase i)
          (1 + s.1, 5 * rem.card + s.2) else (0, 5 * rem.card)
      | some (Sum.inr (i, j)) => if _hij : i ∈ rem ∧ j ∈ rem.erase i then
          let s := twoByTwoFillStats inst s0Card sg0Card (insert j (insert i Bbar))
            ((rem.erase i).erase j)
          (1 + s.1, 5 * rem.card + s.2) else (0, 5 * rem.card)
  else (0, 0)
termination_by rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem _hi
  · exact lt_trans (Finset.card_erase_lt_of_mem _hij.2) (Finset.card_erase_lt_of_mem _hij.1)

/-- Cardinality-descent and quadratic evaluation invariant for `twoByTwoFillBin`: inner moves
satisfy `moves + res.2.card ≤ rem.card` and evaluations telescope against `5 * rem.card ^ 2`. -/
theorem twoByTwoFillStats_spec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) :
    let st := twoByTwoFillStats inst s0Card sg0Card Bbar rem
    let rem' := (twoByTwoFillBin inst s0Card sg0Card Bbar rem).2
    st.1 + rem'.card ≤ rem.card ∧ st.2 + 5 * rem'.card ^ 2 ≤ 5 * rem.card ^ 2 + 5 * rem'.card := by
  dsimp only; rw [twoByTwoFillStats, twoByTwoFillBin]
  split_ifs with hrem
  · cases hmf : mostFreqColor rem inst.color with
    | none => dsimp only; omega
    | some g =>
      dsimp only
      cases hmin : twoByTwoBestMove inst s0Card sg0Card Bbar rem g with
      | none => dsimp only; omega
      | some mv =>
        cases mv with
        | inl i =>
          obtain ⟨hi, _, _⟩ := twoByTwoBestMove_inl_spec hmin
          dsimp only; rw [dite_eq_left hi, dite_eq_left hi]
          have ih := twoByTwoFillStats_spec inst s0Card sg0Card (insert i Bbar) (rem.erase i)
          obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨i, hi⟩).ne'
          have her : (rem.erase i).card = r0 := by rw [Finset.card_erase_of_mem hi, hr0]; rfl
          dsimp only at ih; rw [her] at ih; rw [hr0]; constructor <;> nlinarith
        | inr p =>
          rcases p with ⟨i, j⟩
          obtain ⟨hi, hj, _, _, _⟩ := twoByTwoBestMove_inr_spec hmin
          dsimp only; rw [dite_eq_left ⟨hi, hj⟩, dite_eq_left ⟨hi, hj⟩]
          have ih := twoByTwoFillStats_spec inst s0Card sg0Card (insert j (insert i Bbar))
            ((rem.erase i).erase j)
          obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨i, hi⟩).ne'
          have her : ((rem.erase i).erase j).card ≤ r0 := by
            have := Finset.card_erase_lt_of_mem hj; have := Finset.card_erase_of_mem hi; omega
          dsimp only at ih; rw [hr0]; constructor <;> nlinarith
  · simp [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hrem)]
termination_by rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem hi
  · exact lt_trans (Finset.card_erase_lt_of_mem hj) (Finset.card_erase_lt_of_mem hi)

/-- Triple `(outerBins, totalMoves, evalWork)` tracking outer bin iterations, total item-addition
moves, and candidate evaluations across `twoByTwoBins inst s0Card sg0Card bins rem`. -/
noncomputable def twoByTwoStats {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ)
    (bins : List (Finset ι)) (rem : Finset ι) : ℕ × ℕ × ℕ :=
  if _hrem : rem.Nonempty then match mostFreqColor rem inst.color with
    | none => (0, 0, 0)
    | some g => match listArgminBy?
        (fun i ↦ twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl i)) rem.toList with
      | none => (0, 0, 0)
      | some i₀ =>
        let res := twoByTwoFillBin inst s0Card sg0Card {i₀} (rem.erase i₀)
        let fill := twoByTwoFillStats inst s0Card sg0Card {i₀} (rem.erase i₀)
        if _hdec : res.2.card < rem.card then
          let tail := twoByTwoStats inst s0Card sg0Card (bins ++ [res.1]) res.2
          (1 + tail.1, (1 + fill.1) + tail.2.1, (rem.card + fill.2) + tail.2.2)
        else (0, 0, 0)
  else (0, 0, 0)
termination_by rem.card
decreasing_by exact _hdec

/-- Inductive step and quadratic evaluation bound for `twoByTwoBins`: starting from `rem`, at most
`rem.card` bin iterations and `rem.card` total moves occur, with `≤ 5 * rem.card ^ 2`
evaluations. -/
theorem twoByTwoStats_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) :
    ∀ (bins : List (Finset ι)) (rem : Finset ι),
      let st := twoByTwoStats inst s0Card sg0Card bins rem
      st.1 ≤ rem.card ∧ st.2.1 ≤ rem.card ∧ st.2.2 ≤ 5 * rem.card ^ 2 := by
  intro bins rem; dsimp only; rw [twoByTwoStats]
  split_ifs with hrem
  · cases hmf : mostFreqColor rem inst.color with
    | none => simp
    | some g =>
      dsimp only
      cases hi_eq : listArgminBy?
          (fun i ↦ twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl i)) rem.toList with
      | none => simp
      | some i₀ =>
        dsimp only
        by_cases hdec : (twoByTwoFillBin inst s0Card sg0Card {i₀} (rem.erase i₀)).2.card < rem.card
        · rw [dite_eq_left hdec]
          have hi₀ : i₀ ∈ rem := Finset.mem_toList.mp (listArgminBy_mem _ hi_eq)
          have ih := twoByTwoStats_le inst s0Card sg0Card
            (bins ++ [(twoByTwoFillBin inst s0Card sg0Card {i₀} (rem.erase i₀)).1])
            (twoByTwoFillBin inst s0Card sg0Card {i₀} (rem.erase i₀)).2
          have hfill := twoByTwoFillStats_spec inst s0Card sg0Card {i₀} (rem.erase i₀)
          obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨i₀, hi₀⟩).ne'
          have her : (rem.erase i₀).card = r0 := by rw [Finset.card_erase_of_mem hi₀, hr0]; rfl
          dsimp only at ih hfill; rw [her] at hfill; rw [hr0]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
        · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hdec h)]; simp
  · simp
termination_by _ rem => rem.card

/-- **Two-by-Two complexity bound (`sn-article.tex:255`, Algorithm 3)**: `twoByTwoBins` terminates
in at most `Fintype.card ι` bin iterations and `Fintype.card ι` total inner moves (each bin using
at most `Fintype.card ι` inner moves), performing at most `5 * (Fintype.card ι) ^ 2` (`Θ(n^2)`)
total move evaluations. -/
theorem twoByTwoStats_univ_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) :
    let st := twoByTwoStats inst s0Card sg0Card [] Finset.univ
    st.1 ≤ Fintype.card ι ∧ st.2.1 ≤ Fintype.card ι ∧ st.2.2 ≤ 5 * (Fintype.card ι) ^ 2 := by
  simpa [Finset.card_univ] using twoByTwoStats_le inst s0Card sg0Card [] Finset.univ

private lemma twoByTwoFillStats_ge_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) (Bbar rem : Finset ι) :
    let st := twoByTwoFillStats inst s0Card sg0Card Bbar rem
    let rem' := (twoByTwoFillBin inst s0Card sg0Card Bbar rem).2
    rem.card ^ 2 ≤ st.2 + rem'.card ^ 2 ∧
      (rem.Nonempty → rem.card ^ 2 + rem.card ≤ st.2 + rem'.card ^ 2) := by
  dsimp only; rw [twoByTwoFillStats, twoByTwoFillBin]
  split_ifs with hrem
  · cases hmf : mostFreqColor rem inst.color with
    | none =>
      exfalso; obtain ⟨g, hg⟩ := mostFreqColor_eq_some_of_nonempty (c := inst.color) hrem
      rw [hmf] at hg; cases hg
    | some g =>
      dsimp only
      cases hmin : twoByTwoBestMove inst s0Card sg0Card Bbar rem g with
      | none =>
        dsimp only; have hpos := Finset.card_pos.mpr hrem
        refine ⟨by nlinarith, fun _ ↦ by nlinarith⟩
      | some mv =>
        cases mv with
        | inl i =>
          obtain ⟨hi, _, _⟩ := twoByTwoBestMove_inl_spec hmin
          dsimp only; rw [dite_eq_left hi, dite_eq_left hi]
          have ih := twoByTwoFillStats_ge_aux inst s0Card sg0Card (insert i Bbar) (rem.erase i)
          obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨i, hi⟩).ne'
          have her : (rem.erase i).card = r0 := by rw [Finset.card_erase_of_mem hi, hr0]; rfl
          dsimp only at ih; rw [her] at ih; rw [hr0]
          refine ⟨by nlinarith [ih.1], fun _ ↦ by nlinarith [ih.1]⟩
        | inr p =>
          rcases p with ⟨i, j⟩
          obtain ⟨hi, hj, _, _, _⟩ := twoByTwoBestMove_inr_spec hmin
          dsimp only; rw [dite_eq_left ⟨hi, hj⟩, dite_eq_left ⟨hi, hj⟩]
          have ih := twoByTwoFillStats_ge_aux inst s0Card sg0Card (insert j (insert i Bbar))
            ((rem.erase i).erase j)
          obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨i, hi⟩).ne'
          have hjer : (rem.erase i).Nonempty := ⟨j, hj⟩
          obtain ⟨r1, hr1⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hjer).ne'
          have her2 : ((rem.erase i).erase j).card = r1 := by
            rw [Finset.card_erase_of_mem hj, hr1]; rfl
          have hrr : r0 = r1 + 1 := by
            have := Finset.card_erase_of_mem hi; omega
          dsimp only at ih; rw [her2] at ih; rw [hr0, hrr]
          refine ⟨by nlinarith [ih.1], fun _ ↦ by nlinarith [ih.1]⟩
  · simp [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hrem)]
termination_by rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem hi
  · exact lt_trans (Finset.card_erase_lt_of_mem hj) (Finset.card_erase_lt_of_mem hi)

/-- Matching quadratic evaluation lower bound for `twoByTwoBins`: starting from `rem`,
`twoByTwoStats` performs at least `rem.card ^ 2` evaluations. -/
theorem twoByTwoStats_ge {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) :
    ∀ (bins : List (Finset ι)) (rem : Finset ι),
      rem.card ^ 2 ≤ (twoByTwoStats inst s0Card sg0Card bins rem).2.2 := by
  intro bins rem; rw [twoByTwoStats]
  split_ifs with hrem
  · cases hmf : mostFreqColor rem inst.color with
    | none =>
      exfalso; obtain ⟨g, hg⟩ := mostFreqColor_eq_some_of_nonempty (c := inst.color) hrem
      rw [hmf] at hg; cases hg
    | some g =>
      dsimp only
      cases hi_eq : listArgminBy?
          (fun i ↦ twoByTwoMoveScore inst s0Card sg0Card ∅ rem g (Sum.inl i)) rem.toList with
      | none =>
        exfalso; obtain ⟨x, hx⟩ := hrem
        have hm : x ∈ rem.toList := Finset.mem_toList.mpr hx
        simp [(listArgminBy_eq_none_iff _ _).mp hi_eq] at hm
      | some i₀ =>
        dsimp only
        have hi₀_rem : i₀ ∈ rem := Finset.mem_toList.mp (listArgminBy_mem _ hi_eq)
        have hfill := twoByTwoFillBin_invariant inst s0Card sg0Card {i₀} (rem.erase i₀)
          ⟨i₀, Finset.mem_singleton_self i₀⟩ (CBPPInstance.isPattern_singleton inst i₀) (by simp)
        dsimp only at hfill
        let res := twoByTwoFillBin inst s0Card sg0Card {i₀} (rem.erase i₀)
        have hunion : res.1 ∪ res.2 = rem := hfill.2.2.2.1.trans (by
          ext x; by_cases hxi : x = i₀ <;> simp [hxi, hi₀_rem])
        have hdec : res.2.card < rem.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx ↦ hunion ▸ Finset.mem_union_right _ hx, fun heq ↦ Finset.disjoint_left.mp
            hfill.2.2.1 (hfill.2.2.2.2 (Finset.mem_singleton_self i₀))
            (by rw [heq]; exact hi₀_rem)⟩)
        rw [dite_eq_left hdec]
        have ih := twoByTwoStats_ge inst s0Card sg0Card (bins ++ [res.1]) res.2
        have hge := twoByTwoFillStats_ge_aux inst s0Card sg0Card {i₀} (rem.erase i₀)
        dsimp only at hge
        obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨i₀, hi₀_rem⟩).ne'
        have her : (rem.erase i₀).card = r0 := by rw [Finset.card_erase_of_mem hi₀_rem, hr0]; rfl
        rw [her] at hge
        rcases eq_or_ne r0 0 with rfl | _
        · rw [hr0]; dsimp only; simp only [Nat.succ_eq_add_one, zero_add, one_pow]; omega
        · have hne_er : (rem.erase i₀).Nonempty := Finset.card_pos.mp (by omega)
          have hge2 := hge.2 hne_er
          have hle : res.2.card ^ 2 ≤
              (twoByTwoStats inst s0Card sg0Card (bins ++ [res.1]) res.2).2.2 := ih
          dsimp only; rw [hr0]
          change (r0 + 1) ^ 2 ≤
            (r0 + 1 + (twoByTwoFillStats inst s0Card sg0Card {i₀} (rem.erase i₀)).2) +
              (twoByTwoStats inst s0Card sg0Card (bins ++ [res.1]) res.2).2.2
          nlinarith
  · simp [Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hrem)]
termination_by _ rem => rem.card

/-- Combined two-sided `Θ(n^2)` evaluation bound for `twoByTwoBins` (`sn-article.tex:255`,
Algorithm 3). -/
theorem twoByTwoStats_univ_theta {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (inst : CBPPInstance ι κ) (s0Card sg0Card : ℕ) :
    let st := twoByTwoStats inst s0Card sg0Card [] Finset.univ
    (Fintype.card ι) ^ 2 ≤ st.2.2 ∧ st.2.2 ≤ 5 * (Fintype.card ι) ^ 2 :=
  ⟨by simpa [Finset.card_univ] using twoByTwoStats_ge inst s0Card sg0Card [] Finset.univ,
   (twoByTwoStats_univ_le inst s0Card sg0Card).2.2⟩

end Complexity
end Section5_5_TwoByTwo
end Papers.arxiv_2310_04471
