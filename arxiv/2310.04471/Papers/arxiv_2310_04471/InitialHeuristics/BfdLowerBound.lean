/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan F. F. da Silva, Yulle G. F. Borges,
   Rafael C. S. Schouery, "Fast Neighborhood Search Heuristics for the Colored Bin Packing
   Problem", arXiv:2310.04471 (v1), https://arxiv.org/abs/2310.04471. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04471.InitialHeuristics.BestFit

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worst-Case Lower-Bound Instance for Best Fit Decreasing

Formalization of the BFD lower-bound construction from Section 5.2 of da Silva, Borges, and
Schouery, *Fast Neighborhood Search Heuristics for the Colored Bin Packing Problem*
(`arXiv:2310.04471v1`):

1. **Lower-bound CBPP instance (`bfdBadInstance`)**: for `1 ≤ m`, an instance on `n = 2 * m`
   items of bin capacity `W = 3 * m` with `m` items of weight `2`, color `0` and `m` items of
   weight `1`, color `1`.
2. **Optimal 1-bin packing (`bfdBadInstance_opt_one`)**: all `2 * m` items fit into a single
   valid CBPP bin (`OPT = 1`).
3. **BFD worst-case bin count (`bfdBadInstance_bfd_eq`)**: Best Fit Decreasing places each of the
   `m` heavy color-`0` items in a separate bin and then assigns at most two light color-`1` items
   per bin, using `m = n / 2` bins.

## Main declarations

- `Papers.arxiv_2310_04471.bfdBadInstance`,
  `Papers.arxiv_2310_04471.bfdBadInstance_card_lt`,
  `Papers.arxiv_2310_04471.bfdBadInstance_card_ge`,
  `Papers.arxiv_2310_04471.bfdBadInstance_sum_weights`.
- `Papers.arxiv_2310_04471.bfdBadInstance_opt_one`,
  `Papers.arxiv_2310_04471.bfdBadInstance_bfd_eq`.

## Source correspondence

- `sn-article.tex:195-199` (Section 5.2): `bfdBadInstance`, `bfdBadInstance_opt_one`,
  `bfdBadInstance_bfd_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04471

open Optimization

section BfdLowerBound

/-- Lower-bound CBPP instance (`Section 5.2`) for `1 ≤ m`: `n = 2 * m` items, bin capacity
`W = 3 * m`, `m` items of weight `2` and color `0`, and `m` items of weight `1` and color `1`. -/
@[expose] def bfdBadInstance (m : ℕ) (hm : 1 ≤ m) : CBPPInstance (Fin (2 * m)) ℕ where
  capacity := 3 * (m : ℝ)
  hcap := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  weight := fun i ↦ if i.1 < m then 2 else 1
  hweight_pos := fun i ↦ by split_ifs <;> norm_num
  hweight_le := fun i ↦ by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    split_ifs <;> linarith
  color := fun i ↦ if i.1 < m then 0 else 1

/-- Definitional projection for capacity of `bfdBadInstance`. -/
@[simp]
theorem bfdBadInstance_capacity (m : ℕ) (hm : 1 ≤ m) :
    (bfdBadInstance m hm).capacity = 3 * (m : ℝ) :=
  rfl

/-- Definitional projection for weights of `bfdBadInstance`. -/
@[simp]
theorem bfdBadInstance_weight (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m)) :
    (bfdBadInstance m hm).weight i = if i.1 < m then 2 else 1 :=
  rfl

/-- Definitional projection for colors of `bfdBadInstance`. -/
@[simp]
theorem bfdBadInstance_color (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m)) :
    (bfdBadInstance m hm).color i = if i.1 < m then 0 else 1 :=
  rfl

/-- Exactly `m` items of `bfdBadInstance m hm` satisfy `i.1 < m`. -/
theorem bfdBadInstance_card_lt (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m))).filter fun i : Fin (2 * m) ↦ i.1 < m).card = m := by
  have heq : (Finset.univ : Finset (Fin (2 * m))).filter (fun i : Fin (2 * m) ↦ i.1 < m) =
      Finset.image (fun j : Fin m ↦ ⟨j.1, by omega⟩) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_image_of_injective _ fun a b hab ↦ Fin.ext (Fin.mk.inj hab)]
  simp

/-- Exactly `m` items of `bfdBadInstance m hm` satisfy `m ≤ i.1`. -/
theorem bfdBadInstance_card_ge (m : ℕ) :
    ((Finset.univ : Finset (Fin (2 * m))).filter fun i : Fin (2 * m) ↦ m ≤ i.1).card = m := by
  have hpart : ((Finset.univ : Finset (Fin (2 * m))).filter fun i : Fin (2 * m) ↦ i.1 < m).card +
      ((Finset.univ : Finset (Fin (2 * m))).filter fun i : Fin (2 * m) ↦ m ≤ i.1).card =
      (Finset.univ : Finset (Fin (2 * m))).card := by
    simpa only [not_lt] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun i : Fin (2 * m) ↦ i.1 < m)
  rw [bfdBadInstance_card_lt m, Finset.card_fin] at hpart
  omega

/-- The total weight of all `2 * m` items in `bfdBadInstance m hm` equals `3 * m`. -/
theorem bfdBadInstance_sum_weights (m : ℕ) (hm : 1 ≤ m) :
    (∑ i : Fin (2 * m), (bfdBadInstance m hm).weight i) = 3 * (m : ℝ) := by
  have hsplit : (∑ i : Fin (2 * m), (bfdBadInstance m hm).weight i) =
      (∑ _i ∈ (Finset.univ : Finset (Fin (2 * m))).filter (fun i : Fin (2 * m) ↦ i.1 < m),
        (2 : ℝ)) +
      (∑ _i ∈ (Finset.univ : Finset (Fin (2 * m))).filter (fun i : Fin (2 * m) ↦ ¬ i.1 < m),
        (1 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun i : Fin (2 * m) ↦ i.1 < m)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have hge : ((Finset.univ : Finset (Fin (2 * m))).filter (fun i : Fin (2 * m) ↦ ¬ i.1 < m)).card =
      m := by
    simpa only [not_lt] using bfdBadInstance_card_ge m
  rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    bfdBadInstance_card_lt m, hge]
  ring

/-- `bfdBadInstance m hm` admits a 1-bin optimal CBPP packing (`OPT = 1`). -/
theorem bfdBadInstance_opt_one (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : CBPPPacking (bfdBadInstance m hm),
      S.bins.length = 1 ∧ ∀ T : CBPPPacking (bfdBadInstance m hm), 1 ≤ T.bins.length := by
  classical
  let inst := bfdBadInstance m hm
  have hpat : inst.IsPattern Finset.univ := by
    rw [CBPPInstance.isPattern_iff, Finset.hasNonAdjColorPerm_iff]
    refine ⟨(bfdBadInstance_sum_weights m hm).le, fun g ↦ ?_⟩
    by_cases hg0 : g = 0
    · subst hg0
      have hfilt : (Finset.univ : Finset (Fin (2 * m))).filter (fun i ↦ inst.color i = 0) =
          Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < m := by
        ext i; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, bfdBadInstance_color, inst]
        by_cases h : i.1 < m <;> simp [h]
      rw [hfilt, bfdBadInstance_card_lt m, Finset.card_fin]; omega
    · by_cases hg1 : g = 1
      · subst hg1
        have hfilt : (Finset.univ : Finset (Fin (2 * m))).filter (fun i ↦ inst.color i = 1) =
            Finset.univ.filter fun i : Fin (2 * m) ↦ m ≤ i.1 := by
          ext i; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, bfdBadInstance_color, inst]
          by_cases h : i.1 < m <;> simp [h]; omega
        rw [hfilt, bfdBadInstance_card_ge m, Finset.card_fin]; omega
      · have hfilt : (Finset.univ : Finset (Fin (2 * m))).filter (fun i ↦ inst.color i = g) =
            ∅ := by
          ext i; rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, bfdBadInstance_color, Finset.notMem_empty,
            iff_false, inst]
          split_ifs <;> simp [Ne.symm hg0, Ne.symm hg1]
        rw [hfilt, Finset.card_empty]; omega
  refine ⟨
    { bins := [Finset.univ]
      nonempty := fun B hB ↦ by
        rw [List.mem_singleton] at hB; exact hB ▸ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      pairwiseDisjoint := List.pairwise_singleton _ _
      cover := fun i ↦ ⟨Finset.univ, List.mem_singleton.mpr rfl, Finset.mem_univ i⟩
      valid := fun B hB ↦ by rw [List.mem_singleton] at hB; exact hB ▸ hpat }, rfl, fun T ↦ ?_⟩
  obtain ⟨B, hB, _⟩ := T.cover ⟨0, by omega⟩
  exact List.length_pos_of_mem hB

private lemma bfdBadInstance_order_split (m : ℕ) (hm : 1 ≤ m)
    (order : List (Fin (2 * m)))
    (hperm : order.Perm (Finset.univ : Finset (Fin (2 * m))).toList)
    (hsort : order.Pairwise fun a b ↦
      (bfdBadInstance m hm).weight b ≤ (bfdBadInstance m hm).weight a) :
    (∀ x ∈ order.take m, x.1 < m) ∧ (∀ x ∈ order.drop m, m ≤ x.1) := by
  have hlen : order.length = 2 * m := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_fin]
  have hnod : order.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have h1 : ∀ x ∈ order.take m, x.1 < m := by
    by_contra hnot
    push Not at hnot
    obtain ⟨x, hx_mem, hx_ge⟩ := hnot
    obtain ⟨k, hk_lt, hxk⟩ := List.getElem_of_mem hx_mem
    have hk_len : k < m := by
      have : k < (order.take m).length := hk_lt
      rw [List.length_take, hlen] at this; omega
    rw [List.getElem_take] at hxk
    have hge_drop : ∀ y ∈ order.drop k, m ≤ y.1 := by
      intro y hy
      obtain ⟨r, hr_lt, hyr⟩ := List.getElem_of_mem hy
      rw [List.getElem_drop] at hyr
      subst hyr
      by_cases hr0 : r = 0
      · subst hr0; simpa [hxk] using hx_ge
      · have hkr_lt : k + r < order.length := by
          have : r < (order.drop k).length := hr_lt
          rw [List.length_drop] at this; omega
        have hw_le := (List.pairwise_iff_getElem.mp hsort) k (k + r) (by omega) hkr_lt (by omega)
        rw [hxk, bfdBadInstance_weight, bfdBadInstance_weight] at hw_le
        have hwx : (if x.1 < m then (2 : ℝ) else 1) = 1 :=
          ite_eq_right_iff.mpr fun h ↦ absurd hx_ge (not_le_of_gt h)
        rw [hwx] at hw_le
        by_contra hlt
        simp only [not_le] at hlt
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hw_le
        norm_num at hw_le
    have hsub : (order.drop k).toFinset ⊆
        (Finset.univ : Finset (Fin (2 * m))).filter (fun y : Fin (2 * m) ↦ m ≤ y.1) := by
      intro y hy; rw [List.mem_toFinset] at hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge_drop y hy⟩
    have hcard_le := Finset.card_le_card hsub
    rw [bfdBadInstance_card_ge m,
      List.toFinset_card_of_nodup (hnod.sublist (List.drop_sublist k order)),
      List.length_drop, hlen] at hcard_le
    omega
  refine ⟨h1, fun x hx ↦ ?_⟩
  have htake_sub : (order.take m).toFinset ⊆
      (Finset.univ : Finset (Fin (2 * m))).filter (fun y : Fin (2 * m) ↦ y.1 < m) := by
    intro y hy; rw [List.mem_toFinset] at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, h1 y hy⟩
  have hcard_eq : (order.take m).toFinset.card =
      ((Finset.univ : Finset (Fin (2 * m))).filter (fun y : Fin (2 * m) ↦ y.1 < m)).card := by
    rw [List.toFinset_card_of_nodup (hnod.sublist (List.take_sublist m order)),
      List.length_take, hlen, bfdBadInstance_card_lt]
    omega
  have htake_eq := Finset.eq_of_subset_of_card_le htake_sub (le_of_eq hcard_eq.symm)
  by_contra hlt
  simp only [not_le] at hlt
  have hx_take : x ∈ order.take m := by
    rw [← List.mem_toFinset, htake_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩
  have hnod' : (order.take m ++ order.drop m).Nodup := by
    simpa only [List.take_append_drop] using hnod
  exact (List.nodup_append.mp hnod').2.2 x hx_take x hx rfl

private lemma bfdBadInstance_phase1 (m : ℕ) (hm : 1 ≤ m) :
    ∀ (L : List (Fin (2 * m))) (bins : List (Finset (Fin (2 * m)))),
      (∀ x ∈ L, x.1 < m) →
      (∀ B ∈ bins, ∃ x : Fin (2 * m), x.1 < m ∧ B = {x}) →
      let bins' := L.foldl (bestFitStep (bfdBadInstance m hm)) bins
      bins'.length = bins.length + L.length ∧
        (∀ B ∈ bins', ∃ x : Fin (2 * m), x.1 < m ∧ B = {x})
  | [], bins, _, hbins => by simpa using hbins
  | a :: t, bins, hL, hbins => by
    have ha : a.1 < m := hL a List.mem_cons_self
    have hnone : bestFitBin (bfdBadInstance m hm) bins a = none := by
      rw [bestFitBin_eq_none_iff]
      intro B hB
      obtain ⟨x, hx, rfl⟩ := hbins B hB
      refine Or.inr (Or.inr ?_)
      rw [Finset.tightColor_singleton, bfdBadInstance_color, bfdBadInstance_color,
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]
    have hstep : bestFitStep (bfdBadInstance m hm) bins a = bins ++ [{a}] := by
      rw [bestFitStep_def, hnone]
    have hbins' : ∀ B ∈ bins ++ [{a}], ∃ x : Fin (2 * m), x.1 < m ∧ B = {x} := fun B hB ↦ by
      rcases List.mem_append.mp hB with hB' | hB'
      · exact hbins B hB'
      · rw [List.mem_singleton] at hB'; exact ⟨a, ha, hB'⟩
    have ih := bfdBadInstance_phase1 m hm t (bins ++ [{a}])
      (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)) hbins'
    dsimp only at ih ⊢
    rw [List.foldl_cons, hstep, ih.1, List.length_append, List.length_singleton, List.length_cons]
    exact ⟨by omega, ih.2⟩

private lemma bfdBadInstance_phase2 (m : ℕ) (hm : 1 ≤ m) :
    ∀ (L : List (Fin (2 * m))) (bins : List (Finset (Fin (2 * m))))
      (P : Finset (Fin (2 * m))),
      L.Nodup → (∀ x ∈ L, x ∉ P) → (∀ x ∈ L, m ≤ x.1) →
      bins.length = m → L.length + (P.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card = m →
      (∀ B ∈ bins, B.Nonempty) → bins.Pairwise Disjoint → (∀ B ∈ bins, B ⊆ P) →
      (∀ B ∈ bins, (bfdBadInstance m hm).IsPattern B) →
      (∀ B ∈ bins, (B.filter fun x : Fin (2 * m) ↦ x.1 < m).card = 1 ∧
        (B.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card ≤ 2) →
      (L.foldl (bestFitStep (bfdBadInstance m hm)) bins).length = m
  | [], bins, _, _, _, _, hlen, _, _, _, _, _, _ => by simpa using hlen
  | a :: t, bins, P, hnod, hfresh, hge, hlen, hcnt, hne, hdisj, hsub, hval, hcard => by
    rw [List.nodup_cons] at hnod
    have haP : a ∉ P := hfresh a List.mem_cons_self
    have ha_ge : m ≤ a.1 := hge a List.mem_cons_self
    have ha_lt : ¬ a.1 < m := by omega
    have hP_lt : (P.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card < m := by
      simp only [List.length_cons] at hcnt; omega
    have hex_bin : ∃ B ∈ bins, (B.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card < 2 := by
      by_contra hnone
      push Not at hnone
      have hsub_sum : ∀ L' : List (Finset (Fin (2 * m))), ∀ Q : Finset (Fin (2 * m)),
          L'.Pairwise Disjoint → (∀ B ∈ L', B ⊆ Q) →
          (∀ B ∈ L', 2 ≤ (B.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card) →
          2 * L'.length ≤ (Q.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card := by
        intro L' Q hd hs hc
        induction L' generalizing Q with
        | nil => simp
        | cons B₀ L₀ ih =>
          rw [List.pairwise_cons] at hd
          have ih' := ih (Q \ B₀) hd.2 (fun C hC ↦ Finset.subset_sdiff.mpr ⟨hs C
            (List.mem_cons_of_mem B₀ hC), (hd.1 C hC).symm⟩) (fun C hC ↦ hc C
            (List.mem_cons_of_mem B₀ hC))
          have hpart_Q : ((Q \ B₀).filter fun x : Fin (2 * m) ↦ m ≤ x.1).card +
              (B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card ≤
              (Q.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card := by
            have hdisj_QB : Disjoint ((Q \ B₀).filter fun x : Fin (2 * m) ↦ m ≤ x.1)
                (B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2
                (Finset.mem_filter.mp hx2).1
            rw [← Finset.card_union_of_disjoint hdisj_QB]
            exact Finset.card_le_card (Finset.union_subset
              (Finset.filter_subset_filter _ Finset.sdiff_subset)
              (Finset.filter_subset_filter _ (hs B₀ List.mem_cons_self)))
          have hc0 := hc B₀ List.mem_cons_self
          simp only [List.length_cons]; omega
      have h2m := hsub_sum bins P hdisj hsub hnone
      rw [hlen] at h2m; omega
    obtain ⟨B₀, hB₀_mem, hB₀_lt2⟩ := hex_bin
    have hB₀_c := hcard B₀ hB₀_mem
    have haB₀ : a ∉ B₀ := fun haB ↦ haP (hsub B₀ hB₀_mem haB)
    have hB₀_sum_wt : (∑ x ∈ B₀, (bfdBadInstance m hm).weight x) =
        2 + ((B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card : ℝ) := by
      have hpart : B₀.filter (fun x : Fin (2 * m) ↦ x.1 < m) ∪
          B₀.filter (fun x : Fin (2 * m) ↦ m ≤ x.1) = B₀ := by
        ext x; by_cases hx : x ∈ B₀ <;> simp [hx]; omega
      have hdisj_f : Disjoint (B₀.filter fun x : Fin (2 * m) ↦ x.1 < m)
          (B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      conv_lhs => rw [← hpart, Finset.sum_union hdisj_f]
      have hs1 : (∑ x ∈ B₀.filter (fun x : Fin (2 * m) ↦ x.1 < m),
          (bfdBadInstance m hm).weight x) = 2 := by
        calc (∑ x ∈ B₀.filter (fun x : Fin (2 * m) ↦ x.1 < m), (bfdBadInstance m hm).weight x)
            = ∑ _x ∈ B₀.filter (fun x : Fin (2 * m) ↦ x.1 < m), (2 : ℝ) :=
              Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
          _ = 2 := by rw [Finset.sum_const, hB₀_c.1]; norm_num
      have hs2 : (∑ x ∈ B₀.filter (fun x : Fin (2 * m) ↦ m ≤ x.1),
          (bfdBadInstance m hm).weight x) =
          ((B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card : ℝ) := by
        calc (∑ x ∈ B₀.filter (fun x : Fin (2 * m) ↦ m ≤ x.1), (bfdBadInstance m hm).weight x)
            = ∑ _x ∈ B₀.filter (fun x : Fin (2 * m) ↦ m ≤ x.1), (1 : ℝ) :=
              Finset.sum_congr rfl fun x hx ↦ by
                have hxm := (Finset.mem_filter.mp hx).2; simp [show ¬ x.1 < m by omega]
          _ = ((B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hs1, hs2]
    have hw_fit : (bfdBadInstance m hm).weight a ≤ (bfdBadInstance m hm).resCap B₀ := by
      rw [CBPPInstance.resCap_apply, bfdBadInstance_capacity, bfdBadInstance_weight,
        ite_eq_right_iff.mpr (fun h ↦ False.elim (ha_lt h)), hB₀_sum_wt]
      by_cases hm1 : m = 1
      · subst hm1
        have hsub_P := Finset.card_le_card (Finset.filter_subset_filter
          (fun x : Fin (2 * 1) ↦ 1 ≤ x.1) (hsub B₀ hB₀_mem))
        have hk0 : (B₀.filter fun x : Fin (2 * 1) ↦ 1 ≤ x.1).card = 0 := by omega
        rw [hk0]; norm_num
      · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
        have hk1 : ((B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card : ℝ) ≤ 1 := by
          exact_mod_cast (by omega : (B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card ≤ 1)
        linarith
    have htight_ne : B₀.tightColor (bfdBadInstance m hm).color ≠
        some ((bfdBadInstance m hm).color a) := by
      rw [bfdBadInstance_color, ite_eq_right_iff.mpr (fun h ↦ False.elim (ha_lt h)),
        ne_eq, Finset.tightColor_eq_some_iff]
      have hcard_B₀ : B₀.card = (B₀.filter fun x : Fin (2 * m) ↦ x.1 < m).card +
          (B₀.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card := by
        simpa only [not_lt] using (Finset.card_filter_add_card_filter_not
          (s := B₀) (p := fun x : Fin (2 * m) ↦ x.1 < m)).symm
      have hfilt1 : B₀.filter (fun x : Fin (2 * m) ↦ (bfdBadInstance m hm).color x = 1) =
          B₀.filter (fun x : Fin (2 * m) ↦ m ≤ x.1) := by
        ext x; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [bfdBadInstance_color]
        by_cases h : x.1 < m <;> simp [h]; omega
      rw [hfilt1, hcard_B₀, hB₀_c.1]; omega
    obtain ⟨B₁, hB₁_eq⟩ : ∃ B₁, bestFitBin (bfdBadInstance m hm) bins a = some B₁ := by
      cases hres : bestFitBin (bfdBadInstance m hm) bins a with
      | some B₁ => exact ⟨B₁, rfl⟩
      | none =>
        rcases (bestFitBin_eq_none_iff.mp hres) B₀ hB₀_mem with hi | hlt | ht
        · exact False.elim (haB₀ hi)
        · exact False.elim (not_lt_of_ge hw_fit hlt)
        · exact False.elim (htight_ne ht)
    obtain ⟨hB₁_mem, haB₁, hw₁, htight₁, _⟩ := bestFitBin_spec hB₁_eq
    have hstep : bestFitStep (bfdBadInstance m hm) bins a =
        replaceBin bins B₁ (insert a B₁) := by
      rw [bestFitStep_def, hB₁_eq]
    have hins_eq : insert a B₁ = B₁ ∪ {a} := by ext x; simp
    have hpat_ins : (bfdBadInstance m hm).IsPattern (insert a B₁) :=
      (isPattern_insert_iff (hval B₁ hB₁_mem) haB₁).mpr ⟨hw₁, htight₁⟩
    have hinv_rep : (∀ B ∈ replaceBin bins B₁ (insert a B₁), B.Nonempty) ∧
        (replaceBin bins B₁ (insert a B₁)).Pairwise Disjoint ∧
        (∀ B ∈ replaceBin bins B₁ (insert a B₁), B ⊆ insert a P) ∧
        (∀ B ∈ replaceBin bins B₁ (insert a B₁), (bfdBadInstance m hm).IsPattern B) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro B hB; rw [replaceBin_mem_iff] at hB
        rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
        · exact ⟨a, Finset.mem_insert_self a B₁⟩
        · exact hne B hB'
      · rw [hins_eq, replaceBin_def, List.pairwise_map]
        refine hdisj.imp_of_mem fun {A B} hA hB hAB ↦ ?_
        have hne_AB : A ≠ B := fun heq ↦ by
          subst heq; obtain ⟨x, hx⟩ := hne A hA; exact Finset.disjoint_left.mp hAB hx hx
        have hK : ∀ C ∈ bins, Disjoint {a} C := fun C hC ↦
          Finset.disjoint_singleton_left.mpr fun hm ↦ haP (hsub C hC hm)
        by_cases hA1 : A = B₁ <;> by_cases hB1 : B = B₁
        · exact False.elim (hne_AB (hA1.trans hB1.symm))
        · rw [ite_eq_left_iff.mpr (fun hm ↦ False.elim (hm hA1)),
            ite_eq_right_iff.mpr (fun hm ↦ False.elim (hB1 hm))]
          rw [hA1] at hAB
          exact Finset.disjoint_union_left.mpr ⟨hAB, hK B hB⟩
        · rw [ite_eq_right_iff.mpr (fun hm ↦ False.elim (hA1 hm)),
            ite_eq_left_iff.mpr (fun hm ↦ False.elim (hm hB1))]
          rw [hB1] at hAB
          exact Finset.disjoint_union_right.mpr ⟨hAB, (hK A hA).symm⟩
        · rw [ite_eq_right_iff.mpr (fun hm ↦ False.elim (hA1 hm)),
            ite_eq_right_iff.mpr (fun hm ↦ False.elim (hB1 hm))]
          exact hAB
      · intro B hB; rw [replaceBin_mem_iff] at hB
        rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
        · exact Finset.insert_subset_insert a (hsub B₁ hB₁_mem)
        · exact (hsub B hB').trans (Finset.subset_insert a P)
      · intro B hB; rw [replaceBin_mem_iff] at hB
        rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
        · exact hpat_ins
        · exact hval B hB'
    have hfresh' : ∀ x ∈ t, x ∉ insert a P := fun x hx hxins ↦
      (Finset.mem_insert.mp hxins).elim (fun h ↦ hnod.1 (h ▸ hx))
        (hfresh x (List.mem_cons_of_mem a hx))
    have hcnt' : t.length + ((insert a P).filter fun x : Fin (2 * m) ↦ m ≤ x.1).card = m := by
      have hfilt_ins : (insert a P).filter (fun x : Fin (2 * m) ↦ m ≤ x.1) =
          insert a (P.filter fun x : Fin (2 * m) ↦ m ≤ x.1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hx, hm⟩ ↦ hx.elim (fun h ↦ Or.inl h) (fun hxP ↦ Or.inr ⟨hxP, hm⟩),
          fun hx ↦ hx.elim (fun h ↦ ⟨Or.inl h, h ▸ ha_ge⟩) fun ⟨hxP, hm⟩ ↦ ⟨Or.inr hxP, hm⟩⟩
      rw [hfilt_ins, Finset.card_insert_of_notMem fun h ↦ haP (Finset.mem_filter.mp h).1]
      simp only [List.length_cons] at hcnt; omega
    have hcard' : ∀ B ∈ replaceBin bins B₁ (insert a B₁),
        (B.filter fun x : Fin (2 * m) ↦ x.1 < m).card = 1 ∧
          (B.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card ≤ 2 := fun B hB ↦ by
      rw [replaceBin_mem_iff] at hB
      rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
      · have hfilt_lt : (insert a B₁).filter (fun x : Fin (2 * m) ↦ x.1 < m) =
            B₁.filter (fun x : Fin (2 * m) ↦ x.1 < m) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hx, hxm⟩ ↦ ⟨hx.elim (fun h ↦ False.elim (ha_lt (h ▸ hxm))) id, hxm⟩,
            fun ⟨hx, hxm⟩ ↦ ⟨Or.inr hx, hxm⟩⟩
        have hc0 : ((insert a B₁).filter fun x : Fin (2 * m) ↦ x.1 < m).card = 1 := by
          rw [hfilt_lt]; exact (hcard B₁ hB₁_mem).1
        have hcol1 := (Finset.hasNonAdjColorPerm_iff (insert a B₁)
          (bfdBadInstance m hm).color).mp hpat_ins.2 1
        have hfilt1 : (insert a B₁).filter (fun x : Fin (2 * m) ↦
              (bfdBadInstance m hm).color x = 1) =
            (insert a B₁).filter (fun x : Fin (2 * m) ↦ m ≤ x.1) := by
          ext x; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [bfdBadInstance_color]
          by_cases h : x.1 < m <;> simp [h]; omega
        have hpart_ins : ((insert a B₁).filter fun x : Fin (2 * m) ↦ x.1 < m).card +
            ((insert a B₁).filter fun x : Fin (2 * m) ↦ m ≤ x.1).card =
            (insert a B₁).card := by
          simpa only [not_lt] using Finset.card_filter_add_card_filter_not
            (s := insert a B₁) (p := fun x : Fin (2 * m) ↦ x.1 < m)
        rw [hfilt1] at hcol1; exact ⟨hc0, by omega⟩
      · exact hcard B hB'
    simpa [List.foldl_cons, hstep] using bfdBadInstance_phase2 m hm t
      (replaceBin bins B₁ (insert a B₁)) (insert a P) hnod.2 hfresh'
      (fun x hx ↦ hge x (List.mem_cons_of_mem a hx)) (by rw [replaceBin_length, hlen])
      hcnt' hinv_rep.1 hinv_rep.2.1 hinv_rep.2.2.1 hinv_rep.2.2.2 hcard'

/-- On `bfdBadInstance m hm` (`2 * m` items, `OPT = 1`), BFD uses `m = n / 2` bins. -/
theorem bfdBadInstance_bfd_eq (m : ℕ) (hm : 1 ≤ m) :
    (bfdPacking (bfdBadInstance m hm)).bins.length = m := by
  classical
  rw [bfdPacking_def, bestFitPackingFromOrder_bins_eq]
  let inst := bfdBadInstance m hm
  let order := bfdOrder inst
  have hperm := bfdOrder_perm inst
  have hnod : order.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsplit := bfdBadInstance_order_split m hm order hperm (bfdOrder_pairwise inst)
  have hlen : order.length = 2 * m := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_fin]
  have htake_len : (order.take m).length = m := by rw [List.length_take, hlen]; omega
  have hdrop_len : (order.drop m).length = m := by rw [List.length_drop, hlen]; omega
  have hnod_td : (order.take m ++ order.drop m).Nodup := by
    simpa only [List.take_append_drop] using hnod
  have hp1 := bfdBadInstance_phase1 m hm (order.take m) [] hsplit.1 (by simp)
  have hcard1 : ∀ B ∈ (order.take m).foldl (bestFitStep inst) [],
      (B.filter fun x : Fin (2 * m) ↦ x.1 < m).card = 1 ∧
        (B.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card ≤ 2 := fun B hB ↦ by
    obtain ⟨x, hx, rfl⟩ := hp1.2 B hB
    have hf1 : ({x} : Finset (Fin (2 * m))).filter (fun y : Fin (2 * m) ↦ y.1 < m) = {x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hx⟩⟩
    have hf2 : ({x} : Finset (Fin (2 * m))).filter (fun y : Fin (2 * m) ↦ m ≤ y.1) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]; rintro rfl; omega
    rw [hf1, hf2]; simp
  have hP_ge : ((order.take m).toFinset.filter fun x : Fin (2 * m) ↦ m ≤ x.1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx; rw [List.mem_toFinset] at hx; exact Nat.not_le_of_lt (hsplit.1 x hx)
  have hfold_eq : order.foldl (bestFitStep inst) [] =
      (order.drop m).foldl (bestFitStep inst) ((order.take m).foldl (bestFitStep inst) []) := by
    conv_lhs => rw [← List.take_append_drop m order, List.foldl_append]
  have htake_sub : ∀ (L : List (Fin (2 * m))) (bins : List (Finset (Fin (2 * m))))
      (P : Finset (Fin (2 * m))),
      L.Nodup → (∀ x ∈ L, x ∉ P) → (∀ B ∈ bins, B.Nonempty) → bins.Pairwise Disjoint →
      (∀ B ∈ bins, B ⊆ P) → (∀ B ∈ bins, inst.IsPattern B) →
      let bins' := L.foldl (bestFitStep inst) bins
      (∀ B ∈ bins', B.Nonempty) ∧ bins'.Pairwise Disjoint ∧
        (∀ B ∈ bins', B ⊆ P ∪ L.toFinset) ∧ (∀ B ∈ bins', inst.IsPattern B) := by
    intro L
    induction L with
    | nil => intro bins P _ _ hne hd hs hv; simpa using ⟨hne, hd, hs, hv⟩
    | cons a t ih =>
      intro bins P hnod hfr hne hd hs hv
      rw [List.nodup_cons] at hnod
      have haP := hfr a List.mem_cons_self
      have hstep : (∀ B ∈ bestFitStep inst bins a, B.Nonempty) ∧
          (bestFitStep inst bins a).Pairwise Disjoint ∧
          (∀ B ∈ bestFitStep inst bins a, B ⊆ insert a P) ∧
          (∀ B ∈ bestFitStep inst bins a, inst.IsPattern B) := by
        rw [bestFitStep_def]
        cases hfit : bestFitBin inst bins a with
        | some B₀ =>
          dsimp only
          obtain ⟨hB₀_mem, hiB₀, hw, htight, _⟩ := bestFitBin_spec hfit
          have hins : insert a B₀ = B₀ ∪ {a} := by ext x; simp
          have hK : ∀ B ∈ bins, Disjoint {a} B := fun B hB ↦
            Finset.disjoint_singleton_left.mpr fun hm ↦ haP (hs B hB hm)
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro B hB; rw [replaceBin_mem_iff] at hB
            rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
            · exact ⟨a, Finset.mem_insert_self a B₀⟩
            · exact hne B hB'
          · rw [hins, replaceBin_def, List.pairwise_map]
            refine hd.imp_of_mem fun {A B} hA hB hAB ↦ ?_
            have hne_AB : A ≠ B := fun heq ↦ by
              subst heq; obtain ⟨x, hx⟩ := hne A hA; exact Finset.disjoint_left.mp hAB hx hx
            by_cases hA1 : A = B₀ <;> by_cases hB1 : B = B₀
            · exact False.elim (hne_AB (hA1.trans hB1.symm))
            · rw [ite_eq_left_iff.mpr (fun hm ↦ False.elim (hm hA1)),
                ite_eq_right_iff.mpr (fun hm ↦ False.elim (hB1 hm))]
              rw [hA1] at hAB
              exact Finset.disjoint_union_left.mpr ⟨hAB, hK B hB⟩
            · rw [ite_eq_right_iff.mpr (fun hm ↦ False.elim (hA1 hm)),
                ite_eq_left_iff.mpr (fun hm ↦ False.elim (hm hB1))]
              rw [hB1] at hAB
              exact Finset.disjoint_union_right.mpr ⟨hAB, (hK A hA).symm⟩
            · rw [ite_eq_right_iff.mpr (fun hm ↦ False.elim (hA1 hm)),
                ite_eq_right_iff.mpr (fun hm ↦ False.elim (hB1 hm))]
              exact hAB
          · intro B hB; rw [replaceBin_mem_iff] at hB
            rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
            · exact Finset.insert_subset_insert a (hs B₀ hB₀_mem)
            · exact (hs B hB').trans (Finset.subset_insert a P)
          · intro B hB; rw [replaceBin_mem_iff] at hB
            rcases hB with ⟨rfl, _⟩ | ⟨hB', _⟩
            · exact (isPattern_insert_iff (hv B₀ hB₀_mem) hiB₀).mpr ⟨hw, htight⟩
            · exact hv B hB'
        | none =>
          dsimp only
          refine ⟨?_, List.pairwise_append.mpr ⟨hd, List.pairwise_singleton _ _,
              fun B hB C hC ↦ ?_⟩, ?_, ?_⟩
          · intro B hB; rcases List.mem_append.mp hB with hB' | hB'
            · exact hne B hB'
            · rw [List.mem_singleton] at hB'; exact hB' ▸ ⟨a, Finset.mem_singleton_self a⟩
          · rw [List.mem_singleton] at hC; subst hC
            exact Finset.disjoint_singleton_right.mpr fun hm ↦ haP (hs B hB hm)
          · intro B hB; rcases List.mem_append.mp hB with hB' | hB'
            · exact (hs B hB').trans (Finset.subset_insert a P)
            · rw [List.mem_singleton] at hB'; subst hB'
              exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a P)
          · intro B hB; rcases List.mem_append.mp hB with hB' | hB'
            · exact hv B hB'
            · rw [List.mem_singleton] at hB'; exact hB' ▸ CBPPInstance.isPattern_singleton inst a
      have ih' := ih (bestFitStep inst bins a) (insert a P) hnod.2
        (fun x hx hm ↦ (Finset.mem_insert.mp hm).elim (fun h ↦ hnod.1 (h ▸ hx))
          (hfr x (List.mem_cons_of_mem a hx)))
        hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2
      have hunion : insert a P ∪ t.toFinset = P ∪ (a :: t).toFinset := by
        ext x; simp [Finset.mem_insert, Finset.mem_union]
      simpa [List.foldl_cons, hunion] using ih'
  have h1_inv := htake_sub (order.take m) [] ∅ (List.nodup_append.mp hnod_td).1
    (by simp) (by simp) List.Pairwise.nil (by simp) (by simp)
  dsimp only at h1_inv
  have hp1_len : ((order.take m).foldl (bestFitStep inst) []).length = m := by
    have := hp1.1; rw [List.length_nil, zero_add, htake_len] at this; exact this
  have hP_fresh : ∀ x ∈ order.drop m, x ∉ (∅ ∪ (order.take m).toFinset) := fun x hx hm ↦ by
    simp only [Finset.empty_union, List.mem_toFinset] at hm
    exact (List.nodup_append.mp hnod_td).2.2 x hm x hx rfl
  have hres := bfdBadInstance_phase2 m hm (order.drop m)
    ((order.take m).foldl (bestFitStep inst) []) (∅ ∪ (order.take m).toFinset)
    (List.nodup_append.mp hnod_td).2.1 hP_fresh hsplit.2 hp1_len
    (by simp [hdrop_len, hP_ge]) h1_inv.1 h1_inv.2.1 h1_inv.2.2.1 h1_inv.2.2.2 hcard1
  change (order.foldl (bestFitStep inst) []).length = m
  rw [hfold_eq]
  exact hres

end BfdLowerBound

end Papers.arxiv_2310_04471
