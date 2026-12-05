/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emanuele Viola, "New Sampling Lower Bounds
   via the Separator", lipics-ccc-2023-26, DOI: https://doi.org/10.4230/LIPIcs.CCC.2023.26.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2023_26.Defs
public import Papers.lipics_ccc_2023_26.EntropyAndComets

import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Helpers for CMPred Lower Bounds and Hierarchies

This module provides shared PMF, decision-tree (`dtreeReadList`), `CMPred` block-color formula,
membership-preserving comet-finding (`lemma_21_mem`), and bit-encoding utilities used in
`CMPredAndHierarchies`.
-/

public section

namespace Papers.lipics_ccc_2023_26

open scoped BigOperators Cslib.Probability.PMF
open PaperLib.CellProbe Cslib.Probability.PMF

/-! ### 1. General PMF and Decision-Tree Helpers -/

theorem dist_map_eq_of_injective {α β : Type*} [Fintype α] [Fintype β]
    (P Q : PMF α) {f : α → β} (hf : Function.Injective f) :
    dist (P.map f) (Q.map f) = dist P Q := by
  classical
  let : Nonempty α := ⟨P.support_nonempty.choose⟩
  let g : β → α := Function.invFun f
  have hle₁ : dist (P.map f) (Q.map f) ≤ dist P Q := dist_map_le P Q f
  have hgf : (fun x => g (f x)) = id := funext (Function.leftInverse_invFun hf)
  have hP : (P.map f).map g = P := by
    rw [PMF.map_comp]
    change P.map (fun x => g (f x)) = P
    rw [hgf, PMF.map_id]
  have hQ : (Q.map f).map g = Q := by
    rw [PMF.map_comp]
    change Q.map (fun x => g (f x)) = Q
    rw [hgf, PMF.map_id]
  have hle₂ : dist P Q ≤ dist (P.map f) (Q.map f) := by
    conv_lhs => rw [← hP, ← hQ]
    exact dist_map_le (P.map f) (Q.map f) g
  exact le_antisymm hle₁ hle₂

theorem uniformOfFintype_map_eq_uniformOfFinset {α β : Type*} [Fintype α] [Nonempty α]
    [Finite β] [DecidableEq β] (f : α → β) (hf : Function.Injective f) :
    let S : Finset β := Finset.univ.image f
    have hS : S.Nonempty :=
      ⟨f (Classical.arbitrary α), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    (uniformOfFintype α).map f = uniformOfFinset S hS := by
  classical
  let := Fintype.ofFinite β
  intro S hS
  ext y
  rw [PMF.map_apply, uniformOfFinset_apply]
  have hcard : S.card = Fintype.card α := by
    simpa [S] using Finset.card_image_of_injective Finset.univ hf
  by_cases hy : y ∈ S
  · simp only [hy, ↓reduceIte]
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    rw [tsum_eq_single a]
    · simp [uniformOfFintype_apply, hcard]
    · intro b hb
      have hne : f a ≠ f b := fun h => hb (hf h).symm
      simp [hne]
  · simp only [hy, ↓reduceIte]
    rw [tsum_fintype]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : y ≠ f a := fun h => hy (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))
    simp [hne]

theorem minEntropy_map_of_injective {α β : Type*} [Finite α]
    (P : PMF α) {f : α → β} (hf : Function.Injective f) :
    minEntropy (P.map f) = minEntropy P := by
  classical
  let : Nonempty α := ⟨P.support_nonempty.choose⟩
  let := Fintype.ofFinite α
  refine le_antisymm ?_ ?_
  · rw [le_minEntropy_iff]
    intro a
    have ha : P a = (P.map f) (f a) := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro b hb
        have hne : f a ≠ f b := fun h => hb (hf h).symm
        simp [hne]
    rw [ha]
    exact toReal_apply_le_rpow_neg_minEntropy (P.map f) (f a)
  · rw [le_minEntropy_iff]
    intro b
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      have ha : (P.map f) (f a) = P a := by
        rw [PMF.map_apply, tsum_eq_single a]
        · simp
        · intro c hc
          have hne : f a ≠ f c := fun h => hc (hf h).symm
          simp [hne]
      rw [ha]
      exact toReal_apply_le_rpow_neg_minEntropy P a
    · have hz : (P.map f) b = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : b ≠ f a := fun h => hb ⟨a, h.symm⟩
        simp [hne]
      rw [hz, ENNReal.toReal_zero]
      positivity

theorem isEpsIndep_map {α₁ α₂ β₁ β₂ : Type*} [Fintype α₁] [Fintype α₂]
    [Fintype β₁] [Fintype β₂] (joint : PMF (α₁ × α₂)) (f : α₁ → β₁) (g : α₂ → β₂)
    {ε : ℝ} (h : IsEpsIndep joint ε) :
    IsEpsIndep (joint.map fun p => (f p.1, g p.2)) ε := by
  rw [isEpsIndep_iff] at h ⊢
  let P := (joint.map Prod.fst).bind fun a => (joint.map Prod.snd).map (a, ·)
  have hmapP : P.map (fun p : α₁ × α₂ => (f p.1, g p.2)) =
      ((joint.map fun p => (f p.1, g p.2)).map Prod.fst).bind fun b₁ =>
        ((joint.map fun p => (f p.1, g p.2)).map Prod.snd).map (b₁, ·) := by
    have h1 : (joint.map fun p => (f p.1, g p.2)).map Prod.fst = (joint.map Prod.fst).map f := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    have h2 : (joint.map fun p => (f p.1, g p.2)).map Prod.snd = (joint.map Prod.snd).map g := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [h1, h2, PMF.bind_map]
    simp only [P, PMF.map_bind]
    congr 1
    funext a
    simp only [Function.comp_apply, PMF.map_comp]
    rfl
  rw [← hmapP]
  exact (dist_map_le joint P (fun p => (f p.1, g p.2))).trans h

theorem dist_pure_uniformOfFinset_ge {α : Type*} [Fintype α]
    (y : α) (S : Finset α) (hS : S.Nonempty) :
    1 - 1 / (S.card : ℝ) ≤ dist (PMF.pure y) (uniformOfFinset S hS) := by
  classical
  have hmin := sum_min_toReal (PMF.pure y) (uniformOfFinset S hS)
  have hsum : ∑ x : α, min ((PMF.pure y) x).toReal ((uniformOfFinset S hS) x).toReal ≤
      1 / (S.card : ℝ) := by
    have hterm : ∀ x : α, min ((PMF.pure y) x).toReal ((uniformOfFinset S hS) x).toReal ≤
        if x = y then 1 / (S.card : ℝ) else 0 := fun x => by
      by_cases hx : x = y
      · subst hx
        simp only [↓reduceIte, uniformOfFinset_apply]
        refine (min_le_right _ _).trans ?_
        split_ifs
        · simp
        · positivity
      · simp [PMF.pure_apply, hx]
    calc ∑ x : α, min ((PMF.pure y) x).toReal ((uniformOfFinset S hS) x).toReal
        ≤ ∑ x : α, (if x = y then 1 / (S.card : ℝ) else 0) := Finset.sum_le_sum fun x _ => hterm x
      _ = 1 / (S.card : ℝ) := by simp
  linarith

/-- Build a decision tree reading all indices in `addrs` and applying `f` to the accumulated
oracle. -/
def dtreeReadList {I A O : Type*} [DecidableEq I]
    (addrs : List I) (f : (I → A) → O) (oracle : I → A) : DTree I A O :=
  match addrs with
  | [] => .leaf (f oracle)
  | a :: rest => .node a fun val => dtreeReadList rest f (Function.update oracle a val)

theorem dtreeReadList_depth_le {I A O : Type*} [Fintype A] [DecidableEq I]
    (addrs : List I) (f : (I → A) → O) (oracle : I → A) :
    (dtreeReadList addrs f oracle).depth ≤ addrs.length := by
  induction addrs generalizing oracle with
  | nil => simp [dtreeReadList]
  | cons a rest ih =>
    simp only [dtreeReadList, DTree.depth_node, List.length_cons]
    have hsup : (Finset.univ.sup fun val =>
        (dtreeReadList rest f (Function.update oracle a val)).depth) ≤ rest.length :=
      Finset.sup_le fun val _ => ih (Function.update oracle a val)
    omega

private theorem dtreeReadList_eval_aux {I A O : Type*} [DecidableEq I]
    (addrs seen : List I) (f : (I → A) → O) (oracle x : I → A)
    (hseen : ∀ s ∈ seen, oracle s = x s)
    (hf : ∀ oracle', (∀ a ∈ addrs ++ seen, oracle' a = x a) → f oracle' = f x) :
    (dtreeReadList addrs f oracle).eval x = f x := by
  induction addrs generalizing seen oracle with
  | nil =>
    simp only [List.nil_append] at hf
    simp only [dtreeReadList, DTree.eval_leaf]
    exact hf oracle hseen
  | cons a rest ih =>
    simp only [dtreeReadList, DTree.eval_node]
    refine ih (a :: seen) (Function.update oracle a (x a)) ?_ ?_
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs_seen
      · simp
      · by_cases hsa : s = a
        · subst hsa; simp
        · simp [Function.update_of_ne hsa, hseen s hs_seen]
    · intro oracle' hor
      refine hf oracle' fun b hb => hor b ?_
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      rcases hb with (rfl | hrest) | hseen'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hrest
      · exact Or.inr (Or.inr hseen')

theorem dtreeReadList_eval {I A O : Type*} [DecidableEq I]
    (addrs : List I) (f : (I → A) → O) (oracle x : I → A)
    (hf : ∀ oracle', (∀ a ∈ addrs, oracle' a = x a) → f oracle' = f x) :
    (dtreeReadList addrs f oracle).eval x = f x :=
  dtreeReadList_eval_aux addrs [] f oracle x (fun _ h => by simp at h)
    (fun o ho => hf o (by simpa using ho))

/-! ### 2. Membership-Preserving Comet-Finding Lemma -/

private theorem two_mul_add_five_le_pow_four' (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    2 * ℓ + 5 ≤ ℓ ^ 4 := by
  rcases eq_or_lt_of_le hℓ with rfl | h3
  · norm_num
  · calc 2 * ℓ + 5 ≤ 2 * ℓ + 2 * ℓ := by omega
      _ = 4 * ℓ := by ring
      _ ≤ (ℓ * ℓ * ℓ) * ℓ := Nat.mul_le_mul_right ℓ (by nlinarith)
      _ = ℓ ^ 4 := by ring

private theorem sort_strict' {A : Finset ℕ} {p q : ℕ}
    (hp : p < (A.sort (· ≤ ·)).length) (hq : q < (A.sort (· ≤ ·)).length) (hpq : p < q) :
    (A.sort (· ≤ ·))[p] < (A.sort (· ≤ ·))[q] := by
  have hle : (A.sort (· ≤ ·))[p] ≤ (A.sort (· ≤ ·))[q] :=
    List.pairwise_iff_getElem.mp (A.pairwise_sort (· ≤ ·)) p q hp hq hpq
  have hne : (A.sort (· ≤ ·))[p] ≠ (A.sort (· ≤ ·))[q] :=
    (List.nodup_iff_injective_getElem.mp (A.sort_nodup (· ≤ ·))).ne
      (Fin.ne_of_lt (show (⟨p, hp⟩ : Fin _) < ⟨q, hq⟩ from hpq))
  exact lt_of_le_of_ne hle hne

/-- Variant of `lemma_21` additionally recording that all three vertices of each comet belong to
`A`. -/
theorem lemma_21_mem {m ℓ b c : ℕ} (hℓ : 2 ≤ ℓ) (hm_log : Nat.clog 2 m ≤ ℓ)
    (hb : b ≤ ℓ) (hc : c ≤ ℓ) (hm_lb : ℓ ^ (b + c + 8) ≤ m) {A : Finset ℕ}
    (hAm : ∀ x ∈ A, x < m) (hA : (m : ℝ) / (ℓ : ℝ) ^ b ≤ (A.card : ℝ)) :
    ∃ (n h : ℕ) (cs : Fin n → ℕ × ℕ × ℕ),
      h ≤ b + c + 4 ∧
      (m : ℝ) / (ℓ : ℝ) ^ (b + c + 8) ≤ (n : ℝ) ∧
      CometsDisjoint cs ∧
      ∀ u : Fin n,
        (cs u).1 ∈ A ∧ (cs u).2.1 ∈ A ∧ (cs u).2.2 ∈ A ∧
        IsComet (ℓ ^ c) (cs u).1 (cs u).2.1 (cs u).2.2 ∧
        (cs u).2.2 < m ∧
        ℓ ^ h ≤ (cs u).2.2 - (cs u).2.1 ∧
        (cs u).2.2 - (cs u).2.1 ≤ ℓ ^ (h + 1) := by
  classical
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  let d : ℕ := ℓ ^ c
  have hd_pos : 1 ≤ d := Nat.one_le_pow _ _ (by omega)
  let L : ℕ := d * Nat.clog 2 m + 2
  have hL_pos : 0 < L := by omega
  have hL_le : L ≤ ℓ ^ (c + 2) := by
    have h1 : d * Nat.clog 2 m ≤ ℓ ^ c * ℓ := Nat.mul_le_mul_left d hm_log
    have h2 : ℓ ^ c * ℓ = ℓ ^ (c + 1) := (pow_succ ℓ c).symm
    have h3 : 2 ≤ ℓ ^ (c + 1) := le_trans hℓ (Nat.le_self_pow (by omega) ℓ)
    have h4 : L ≤ 2 * ℓ ^ (c + 1) := by omega
    have h5 : 2 * ℓ ^ (c + 1) ≤ ℓ * ℓ ^ (c + 1) := Nat.mul_le_mul_right _ hℓ
    have h6 : ℓ * ℓ ^ (c + 1) = ℓ ^ (c + 2) := by ring
    exact h4.trans (h5.trans_eq h6)
  let s : List ℕ := A.sort (· ≤ ·)
  have hs_len : s.length = A.card := A.length_sort (· ≤ ·)
  let q₀ : ℕ := A.card / L
  have hdiv_ge : (64 : ℝ) ≤ (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2) := by
    have hm_r : (ℓ : ℝ) ^ (b + c + 8) ≤ (m : ℝ) := by exact_mod_cast hm_lb
    have hpow6 : (64 : ℝ) ≤ (ℓ : ℝ) ^ 6 := by
      have : (2 : ℝ) ^ 6 ≤ (ℓ : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num)
        (by exact_mod_cast hℓ) 6
      linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
    calc (64 : ℝ) ≤ (ℓ : ℝ) ^ 6 := hpow6
      _ = (ℓ : ℝ) ^ (b + c + 8) / (ℓ : ℝ) ^ (b + c + 2) := by
          rw [show b + c + 8 = (b + c + 2) + 6 by omega, pow_add, mul_div_cancel_left₀ _
            (pow_ne_zero _ hℓ_pos.ne')]
      _ ≤ (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2) :=
          div_le_div_of_nonneg_right hm_r (by positivity)
  have hq₀_lb : (63 / 64 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) ≤ (q₀ : ℝ) := by
    have hA_div : (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2) ≤ (A.card : ℝ) / (L : ℝ) := by
      have hLr : (L : ℝ) ≤ (ℓ : ℝ) ^ (c + 2) := by exact_mod_cast hL_le
      calc (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)
        _ = ((m : ℝ) / (ℓ : ℝ) ^ b) / (ℓ : ℝ) ^ (c + 2) := by
            rw [div_div, ← pow_add, add_assoc]
        _ ≤ (A.card : ℝ) / (ℓ : ℝ) ^ (c + 2) :=
            div_le_div_of_nonneg_right hA (by positivity)
        _ ≤ (A.card : ℝ) / (L : ℝ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hL_pos) hLr
    have hmod : A.card < L * q₀ + L := by
      have h1 := Nat.div_add_mod A.card L
      have h2 := Nat.mod_lt A.card hL_pos
      change L * q₀ + A.card % L = A.card at h1
      omega
    have hq_real : (A.card : ℝ) / (L : ℝ) - 1 < (q₀ : ℝ) := by
      have hcast : (A.card : ℝ) < (L : ℝ) * (q₀ : ℝ) + (L : ℝ) := by exact_mod_cast hmod
      have hLr_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hLr_pos]
      linarith
    linarith
  have hblock : ∀ t : Fin q₀, ∃ i j k idx_i idx_k,
      IsComet d i j k ∧
      i ∈ A ∧ j ∈ A ∧ k ∈ A ∧
      t.1 * L ≤ idx_i ∧ idx_i < idx_k ∧ idx_k < (t.1 + 1) * L ∧
      idx_k < s.length ∧
      (∀ (hi : idx_i < s.length), s[idx_i] = i) ∧
      (∀ (hk : idx_k < s.length), s[idx_k] = k) := by
    intro t
    have hbound : (t.1 + 1) * L ≤ s.length := by
      rw [hs_len]
      exact (Nat.mul_le_mul_right L t.2).trans (Nat.div_mul_le_self A.card L)
    have hf_lt : ∀ r : Fin L, t.1 * L + r.1 < s.length := fun r => by
      have hr : r.1 < L := r.2
      exact lt_of_lt_of_le (by nlinarith) hbound
    let fIdx : Fin L → ℕ := fun r => s[t.1 * L + r.1]'(hf_lt r)
    have hfIdx_inj : Function.Injective fIdx := by
      intro r₁ r₂ heq
      rcases lt_trichotomy r₁.1 r₂.1 with hlt | heq' | hgt
      · exact absurd heq (ne_of_lt (sort_strict' (hf_lt r₁) (hf_lt r₂) (by omega)))
      · exact Fin.ext heq'
      · exact absurd heq.symm (ne_of_lt (sort_strict' (hf_lt r₂) (hf_lt r₁) (by omega)))
    let B : Finset ℕ := Finset.univ.image fIdx
    have hB_sub : B ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact (A.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hB_card : d * Nat.clog 2 m + 2 ≤ B.card := by
      rw [Finset.card_image_of_injective _ hfIdx_inj, Finset.card_fin]
    obtain ⟨i, hiB, j, hjB, k, hkB, hcomet⟩ :=
      exists_comet_of_card hd_pos (fun x hx => hAm x (hB_sub hx)) hB_card
    rcases Finset.mem_image.mp hiB with ⟨ri, _, rfl⟩
    rcases Finset.mem_image.mp hkB with ⟨rk, _, rfl⟩
    have hri_lt_rk : ri.1 < rk.1 := by
      have hlt : fIdx ri < fIdx rk := hcomet.1.trans hcomet.2.1
      by_contra hge
      rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with heq | hgt
      · have : ri = rk := Fin.ext heq.symm
        subst this
        exact lt_irrefl _ hlt
      · exact lt_asymm hlt (sort_strict' (hf_lt rk) (hf_lt ri) (by omega))
    have hrk_lt : t.1 * L + rk.1 < (t.1 + 1) * L := by
      have : rk.1 < L := rk.2
      nlinarith
    refine ⟨fIdx ri, j, fIdx rk, t.1 * L + ri.1, t.1 * L + rk.1,
      hcomet, hB_sub hiB, hB_sub hjB, hB_sub hkB,
      Nat.le_add_right _ _, by omega, hrk_lt, hf_lt rk, fun _ => rfl, fun _ => rfl⟩
  choose fi fj fk hidx_i hidx_k hcomet_t hfiA hfjA hfkA hle_i hik hlt_k hk_len hsi hsk using hblock
  have hi_len : ∀ t : Fin q₀, hidx_i t < s.length := fun t => (hik t).trans (hk_len t)
  have hmono_comets : ∀ {t₁ t₂ : Fin q₀}, t₁ < t₂ → fk t₁ < fi t₂ := by
    intro t₁ t₂ ht
    have hlt_idx : hidx_k t₁ < hidx_i t₂ := by
      have h1 : hidx_k t₁ < (t₁.1 + 1) * L := hlt_k t₁
      have h2 : (t₁.1 + 1) * L ≤ t₂.1 * L := Nat.mul_le_mul_right L ht
      have h3 : t₂.1 * L ≤ hidx_i t₂ := hle_i t₂
      omega
    rw [← hsk t₁ (hk_len t₁), ← hsi t₂ (hi_len t₂)]
    exact sort_strict' (hk_len t₁) (hi_len t₂) hlt_idx
  have hdisj_all : ∀ a b : Fin q₀, a ≠ b →
      Disjoint (Finset.Icc (fi a) (fk a)) (Finset.Icc (fi b) (fk b)) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_Icc] at hxa hxb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have := hmono_comets hlt; omega
    · have := hmono_comets hgt; omega
  have hsum_k_sub_j : ∑ t : Fin q₀, 2 * (fk t - fj t) ≤ m := by
    have hsum_Icc : ∑ t : Fin q₀, (fk t - fi t) ≤ m := by
      have hlen_le : ∑ t : Fin q₀, (Finset.Icc (fi t) (fk t)).card ≤ (Finset.range m).card := by
        rw [← Finset.card_biUnion]
        · refine Finset.card_le_card fun x hx => ?_
          rcases Finset.mem_biUnion.mp hx with ⟨t, _, hxt⟩
          simp only [Finset.mem_Icc] at hxt
          simp only [Finset.mem_range]
          exact lt_of_le_of_lt hxt.2 (hAm _ (hfkA t))
        · intro a _ b _ hab
          exact hdisj_all a b hab
      rw [Finset.card_range] at hlen_le
      have hle1 : ∑ t : Fin q₀, (fk t - fi t) ≤
          ∑ t : Fin q₀, (Finset.Icc (fi t) (fk t)).card := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Nat.card_Icc]; omega
      exact hle1.trans hlen_le
    refine (Finset.sum_le_sum fun t _ => ?_).trans hsum_Icc
    have hc := hcomet_t t
    have h2 : fk t - fj t ≤ fj t - fi t :=
      (Nat.le_mul_of_pos_left (fk t - fj t) hd_pos).trans hc.2.2
    have h3 : fk t - fi t = (fk t - fj t) + (fj t - fi t) := by
      have := hc.1; have := hc.2.1; omega
    omega
  let G : Finset (Fin q₀) := Finset.univ.filter fun t => fk t - fj t ≤ ℓ ^ (b + c + 4)
  have hG_card : (55 / 64 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) ≤ (G.card : ℝ) := by
    let B : Finset (Fin q₀) := Finset.univ \ G
    have hB_sum : (B.card : ℝ) * (2 * (ℓ : ℝ) ^ (b + c + 4)) ≤ (m : ℝ) := by
      have hB_nat : B.card * (2 * ℓ ^ (b + c + 4)) ≤ m := by
        calc B.card * (2 * ℓ ^ (b + c + 4))
          _ = ∑ _t ∈ B, (2 * ℓ ^ (b + c + 4)) := by simp
          _ ≤ ∑ t ∈ B, 2 * (fk t - fj t) := Finset.sum_le_sum fun t ht => by
              simp only [B, G, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
                true_and, not_le] at ht
              omega
          _ ≤ ∑ t : Fin q₀, 2 * (fk t - fj t) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ B)
          _ ≤ m := hsum_k_sub_j
      exact_mod_cast hB_nat
    have hB_le : (B.card : ℝ) ≤ (1 / 8 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) := by
      have hpow2 : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
        have : (2 : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hℓ) 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      have hdenom : (8 : ℝ) * (ℓ : ℝ) ^ (b + c + 2) ≤ 2 * (ℓ : ℝ) ^ (b + c + 4) := by
        have hpow_eq : (ℓ : ℝ) ^ (b + c + 4) = (ℓ : ℝ) ^ (b + c + 2) * (ℓ : ℝ) ^ 2 := by
          rw [show b + c + 4 = (b + c + 2) + 2 by omega, pow_add]
        rw [hpow_eq]; nlinarith [pow_nonneg hℓ_pos.le (b + c + 2)]
      calc (B.card : ℝ) ≤ (m : ℝ) / (2 * (ℓ : ℝ) ^ (b + c + 4)) :=
            (le_div_iff₀ (by positivity)).mpr hB_sum
        _ ≤ (m : ℝ) / (8 * (ℓ : ℝ) ^ (b + c + 2)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) hdenom
        _ = (1 / 8 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) := by ring
    have hsplit : G.card + B.card = q₀ := by
      have := Finset.card_sdiff_add_card_inter Finset.univ G
      simpa [B, Finset.inter_univ, add_comm] using this
    have hsplit_r : (G.card : ℝ) + (B.card : ℝ) = (q₀ : ℝ) := by exact_mod_cast hsplit
    linarith
  have hG_part : G = (Finset.range (b + c + 5)).biUnion
      (fun h => G.filter fun t => Nat.log ℓ (fk t - fj t) = h) := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro ht
      have hle : fk t - fj t ≤ ℓ ^ (b + c + 4) := (Finset.mem_filter.mp ht).2
      have hlt : fk t - fj t < ℓ ^ (b + c + 5) := by
        have hpos_pow : 0 < ℓ ^ (b + c + 4) := pow_pos (by omega) _
        have hlt_mul : ℓ ^ (b + c + 4) < ℓ ^ (b + c + 4) * ℓ :=
          lt_mul_of_one_lt_right hpos_pow (by omega)
        rw [← pow_succ] at hlt_mul
        exact lt_of_le_of_lt hle hlt_mul
      have hlog_lt : Nat.log ℓ (fk t - fj t) < b + c + 5 :=
        (Nat.log_lt_iff_lt_pow (by omega) (by have := (hcomet_t t).2.1; omega)).mpr hlt
      exact ⟨Nat.log ℓ (fk t - fj t), hlog_lt, ht, rfl⟩
    · rintro ⟨_, _, ht, _⟩
      exact ht
  have hex_h : ∃ h ∈ Finset.range (b + c + 5),
      G.card ≤ (b + c + 5) * (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card := by
    by_contra hnone_h
    push Not at hnone_h
    have hsum_lt : ∑ h ∈ Finset.range (b + c + 5),
        (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card < G.card := by
      have h1 : (b + c + 5) * (∑ h ∈ Finset.range (b + c + 5),
          (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card) < (b + c + 5) * G.card := by
        calc (b + c + 5) * (∑ h ∈ Finset.range (b + c + 5),
              (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card)
          _ = ∑ h ∈ Finset.range (b + c + 5),
              (b + c + 5) * (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card := by
              rw [Finset.mul_sum]
          _ < ∑ _h ∈ Finset.range (b + c + 5), G.card :=
              Finset.sum_lt_sum_of_nonempty (by simp) fun h hh => hnone_h h hh
          _ = (b + c + 5) * G.card := by simp
      exact Nat.lt_of_mul_lt_mul_left h1
    have hcard_le : G.card ≤ ∑ h ∈ Finset.range (b + c + 5),
        (G.filter fun t => Nat.log ℓ (fk t - fj t) = h).card := by
      conv_lhs => rw [hG_part]
      exact Finset.card_biUnion_le
    omega
  obtain ⟨h, hh_range, hh_card⟩ := hex_h
  let Gh := G.filter fun t => Nat.log ℓ (fk t - fj t) = h
  have hh_le : h ≤ b + c + 4 := by
    have := Finset.mem_range.mp hh_range
    omega
  have hn_lb : (m : ℝ) / (ℓ : ℝ) ^ (b + c + 8) ≤ (Gh.card : ℝ) := by
    have hbc_le : ((b + c + 5 : ℕ) : ℝ) ≤ (ℓ : ℝ) ^ 4 := by
      have h1 : b + c + 5 ≤ 2 * ℓ + 5 := by omega
      exact_mod_cast h1.trans (two_mul_add_five_le_pow_four' ℓ hℓ)
    have hbc_le' : ((b : ℝ) + (c : ℝ) + 5) ≤ (ℓ : ℝ) ^ 4 := by exact_mod_cast hbc_le
    have h55 : (1 : ℝ) ≤ (55 / 64 : ℝ) * (ℓ : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
        have : (2 : ℝ) ^ 2 ≤ (ℓ : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hℓ) 2
        linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
      linarith
    have hGh_r : (G.card : ℝ) ≤ ((b : ℝ) + (c : ℝ) + 5) * (Gh.card : ℝ) := by exact_mod_cast hh_card
    have hG_le : (55 / 64 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) ≤
        (ℓ : ℝ) ^ 4 * (Gh.card : ℝ) :=
      hG_card.trans (hGh_r.trans (mul_le_mul_of_nonneg_right hbc_le' (Nat.cast_nonneg _)))
    have hmul : (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2) ≤ (ℓ : ℝ) ^ 6 * (Gh.card : ℝ) := by
      calc (m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)
        _ ≤ (55 / 64 : ℝ) * (ℓ : ℝ) ^ 2 * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2)) :=
            le_mul_of_one_le_left (by positivity) h55
        _ = (ℓ : ℝ) ^ 2 * ((55 / 64 : ℝ) * ((m : ℝ) / (ℓ : ℝ) ^ (b + c + 2))) := by ring
        _ ≤ (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) ^ 4 * (Gh.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hG_le (by positivity)
        _ = (ℓ : ℝ) ^ 6 * (Gh.card : ℝ) := by ring
    rw [show b + c + 8 = (b + c + 2) + 6 by omega, pow_add, ← div_div]
    exact (div_le_iff₀' (by positivity : (0 : ℝ) < (ℓ : ℝ) ^ 6)).mpr hmul
  let e : Fin Gh.card ≃ Gh := (Gh.equivFin).symm
  let cs : Fin Gh.card → ℕ × ℕ × ℕ := fun u => (fi (e u).1, fj (e u).1, fk (e u).1)
  refine ⟨Gh.card, h, cs, hh_le, hn_lb, ?_, ?_⟩
  · change ∀ a b : Fin Gh.card, a ≠ b →
        Disjoint (Finset.Icc (cs a).1 (cs a).2.2) (Finset.Icc (cs b).1 (cs b).2.2)
    intro a b hab
    exact hdisj_all (e a).1 (e b).1 (fun heq => hab (e.injective (Subtype.ext heq)))
  · intro u
    have hu_mem : (e u).1 ∈ Gh := (e u).2
    have hu_log : Nat.log ℓ (fk (e u).1 - fj (e u).1) = h := (Finset.mem_filter.mp hu_mem).2
    have hc := hcomet_t (e u).1
    have hpos_kj : fk (e u).1 - fj (e u).1 ≠ 0 := by have := hc.2.1; omega
    refine ⟨hfiA (e u).1, hfjA (e u).1, hfkA (e u).1, hc, hAm _ (hfkA (e u).1), ?_, ?_⟩
    · rw [← hu_log]; exact Nat.pow_log_le_self ℓ hpos_kj
    · rw [← hu_log]; exact (Nat.lt_pow_succ_log_self (by omega : 1 < ℓ) _).le

/-! ### 3. Bit-Encoding Helpers -/

/-- Encode a `CMOut` symbol as 2 Boolean bits. -/
@[expose]
def cmOutToBits : CMOut → Fin 2 → Bool
  | .hatO => ![false, false]
  | .hatStar => ![false, true]
  | .O => ![true, false]
  | .star => ![true, true]

/-- Decode 2 Boolean bits back into `CMOut`. -/
@[expose]
def bitsToCMOut (b : Fin 2 → Bool) : CMOut :=
  match b 0, b 1 with
  | false, false => .hatO
  | false, true => .hatStar
  | true, false => .O
  | true, true => .star

/-- Equivalence between `CMOut` and `Fin 2 → Bool`. -/
def cmOutEquivBits : CMOut ≃ (Fin 2 → Bool) where
  toFun := cmOutToBits
  invFun := bitsToCMOut
  left_inv x := by cases x <;> rfl
  right_inv b := by
    funext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl <;> cases h0 : b 0 <;> cases h1 : b 1 <;>
      simp [cmOutToBits, bitsToCMOut, h0, h1]

/-- Encode a vector of `r` `CMOut` values into `2 * r` Boolean bits. -/
@[expose]
def encodeCMOutRow {r : ℕ} (row : Fin r → CMOut) : Fin (2 * r) → Bool :=
  fun k => cmOutToBits (row ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩) ⟨k.1 % 2,
    Nat.mod_lt _ (by omega)⟩

/-- Decode `2 * r` Boolean bits back into `Fin r → CMOut`. -/
@[expose]
def decodeCMOutRow {r : ℕ} (bits : Fin (2 * r) → Bool) : Fin r → CMOut :=
  fun i => bitsToCMOut fun t => bits ⟨2 * i.1 + t.1, by omega⟩

/-- Equivalence between `Fin r → CMOut` and `Fin (2 * r) → Bool`. -/
def cmOutRowEquivBits (r : ℕ) : (Fin r → CMOut) ≃ (Fin (2 * r) → Bool) where
  toFun := encodeCMOutRow
  invFun := decodeCMOutRow
  left_inv row := by
    funext i
    simp only [decodeCMOutRow, encodeCMOutRow]
    have h0 : (2 * i.1 + (0 : Fin 2).1) / 2 = i.1 := by omega
    have h1 : (2 * i.1 + (0 : Fin 2).1) % 2 = 0 := by omega
    have h2 : (2 * i.1 + (1 : Fin 2).1) / 2 = i.1 := by omega
    have h3 : (2 * i.1 + (1 : Fin 2).1) % 2 = 1 := by omega
    have heq : (fun t : Fin 2 =>
        cmOutToBits (row ⟨(2 * i.1 + t.1) / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
          ⟨(2 * i.1 + t.1) % 2, Nat.mod_lt _ (by omega)⟩) =
        cmOutToBits (row i) := by
      funext t
      have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
      rcases ht with rfl | rfl
      · congr 1
        · exact congrArg row (Fin.ext h0)
        · exact Fin.ext h1
      · congr 1
        · exact congrArg row (Fin.ext h2)
        · exact Fin.ext h3
    rw [heq]
    exact cmOutEquivBits.left_inv (row i)
  right_inv bits := by
    funext k
    simp only [encodeCMOutRow, decodeCMOutRow]
    let i : Fin r := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    let t : Fin 2 := ⟨k.1 % 2, Nat.mod_lt _ (by omega)⟩
    have heq : cmOutToBits (bitsToCMOut fun s => bits ⟨2 * i.1 + s.1, by omega⟩) t =
        bits ⟨2 * i.1 + t.1, by omega⟩ := by
      change (cmOutEquivBits (cmOutEquivBits.symm fun s => bits ⟨2 * i.1 + s.1, by omega⟩)) t = _
      rw [cmOutEquivBits.apply_symm_apply]
    rw [heq]
    exact congrArg bits (Fin.ext (by dsimp [i, t]; omega))

theorem decodeCMOutRow_encodeCMOutRow (r : ℕ) (row : Fin r → CMOut) :
    decodeCMOutRow (encodeCMOutRow row) = row :=
  (cmOutRowEquivBits r).left_inv row

/-- Decode `k` Boolean bits (little-endian) as an integer `< 2 ^ k`. -/
def bitsToNat : (k : ℕ) → (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => 0
  | k + 1, b =>
    let rest := bitsToNat k (Fin.tail b)
    ⟨(if b 0 then 1 else 0) + 2 * rest.1, by
      have hr : rest.1 < 2 ^ k := rest.2
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
      split_ifs <;> omega⟩

/-- Encode an integer `< 2 ^ k` into `k` Boolean bits (little-endian). -/
def natToBits : (k : ℕ) → Fin (2 ^ k) → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, n =>
    Fin.cons (decide (n.1 % 2 = 1)) (natToBits k ⟨n.1 / 2, by
      have hn : n.1 < 2 ^ (k + 1) := n.2
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
      omega⟩)

/-- Equivalence between `Fin (2 ^ k)` and `Fin k → Bool`. -/
def finTwoPowEquivBits (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) where
  toFun := natToBits k
  invFun := bitsToNat k
  left_inv n := by
    induction k with
    | zero =>
      ext
      have hn : n.1 < 2 ^ 0 := n.2
      omega
    | succ k ih =>
      simp only [natToBits, bitsToNat, Fin.tail_cons, Fin.cons_zero]
      have hn_lt : n.1 / 2 < 2 ^ k := by
        have hn : n.1 < 2 ^ (k + 1) := n.2
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
        omega
      have hih := ih ⟨n.1 / 2, hn_lt⟩
      have hval := congrArg Fin.val hih
      dsimp only at hval
      ext
      dsimp only
      rw [hval]
      rcases Nat.mod_two_eq_zero_or_one n.1 with hmod | hmod <;> simp [hmod] <;> omega
  right_inv b := by
    induction k with
    | zero =>
      funext i; exact Fin.elim0 i
    | succ k ih =>
      simp only [bitsToNat, natToBits]
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        by_cases hb0 : b 0 = true <;> simp [hb0]
      · simp only [Fin.cons_succ]
        have hdiv : ((if b 0 then 1 else 0) + 2 * (bitsToNat k (Fin.tail b)).1) / 2 =
            (bitsToNat k (Fin.tail b)).1 := by
          split_ifs <;> omega
        have hlt : ((if b 0 then 1 else 0) + 2 * (bitsToNat k (Fin.tail b)).1) / 2 < 2 ^ k := by
          have hr : (bitsToNat k (Fin.tail b)).1 < 2 ^ k := (bitsToNat k (Fin.tail b)).2
          omega
        have hfin : (⟨((if b 0 then 1 else 0) + 2 * (bitsToNat k (Fin.tail b)).1) / 2, hlt⟩ :
            Fin (2 ^ k)) = bitsToNat k (Fin.tail b) := Fin.ext hdiv
        rw [hfin]
        exact congrFun (ih (Fin.tail b)) j

theorem bitsToNat_natToBits (k : ℕ) (n : Fin (2 ^ k)) :
    bitsToNat k (natToBits k n) = n :=
  (finTwoPowEquivBits k).left_inv n

/-! ### 4. CMPred Block Formula and Color Helpers -/

theorem cmPred_piMatrixOfChoice_injective {r m w : ℕ} (hw : 1 ≤ w) (hm : w ^ r ∣ m) :
    Function.Injective (fun ch : PiBlockChoice r m w => cmPred (piMatrixOfChoice hw ch)) := by
  intro ch₁ ch₂ heq
  apply piMatrixOfChoice_injective hw hm
  have hinv := congrArg cmPredInv heq
  simpa [cmPredInv_cmPred] using hinv

theorem card_piBlockChoice_ge {r m w : ℕ} (hw : 2 ≤ w) (hr : 1 ≤ r) :
    2 ^ (m / w) ≤ Fintype.card (PiBlockChoice r m w) := by
  have hcard : Fintype.card (PiBlockChoice r m w) =
      ∏ i : Fin r, (w ^ (i.1 + 1) * 2) ^ (m / w ^ (i.1 + 1)) := by
    change Fintype.card ((i : Fin r) → Fin (m / w ^ (i.1 + 1)) → Fin (w ^ (i.1 + 1)) × Bool) = _
    simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  rw [hcard]
  have hpos_term : ∀ i : Fin r, 1 ≤ (w ^ (i.1 + 1) * 2) ^ (m / w ^ (i.1 + 1)) := fun i =>
    Nat.one_le_pow _ _ (Nat.mul_pos (pow_pos (by omega) _) (by omega))
  let i0 : Fin r := ⟨0, hr⟩
  have hle_single : (w ^ (i0.1 + 1) * 2) ^ (m / w ^ (i0.1 + 1)) ≤
      ∏ i : Fin r, (w ^ (i.1 + 1) * 2) ^ (m / w ^ (i.1 + 1)) :=
    Finset.single_le_prod (f := fun i : Fin r => (w ^ (i.1 + 1) * 2) ^ (m / w ^ (i.1 + 1)))
      (fun i _ => hpos_term i) (Finset.mem_univ i0)
  have hpow2 : 2 ^ (m / w) ≤ (w ^ (i0.1 + 1) * 2) ^ (m / w ^ (i0.1 + 1)) := by
    simp only [i0, zero_add, pow_one]
    exact Nat.pow_le_pow_left (by omega) (m / w)
  exact hpow2.trans hle_single

theorem depth_zero_outputPMF_eq_pure {m w : ℕ} {Out : Type*}
    (f : DepthQForest m w Out 0) :
    f.outputPMF = PMF.pure (f.eval fun _ _ => false) := by
  have heval : ∀ x y : ℕ → Word w, f.eval x = f.eval y := by
    intro x y
    funext i
    have hd : (f.trees i).depth = 0 := Nat.le_zero.mp (f.depth_le i)
    cases ht : f.trees i with
    | leaf o => simp [ht]
    | node addr br =>
      rw [ht, DTree.depth_node] at hd
      omega
  rw [f.outputPMF_eq_map_uniform le_rfl]
  have hconst : (fun x : Fin f.supportBound → Word w => f.eval (extendFin (fun _ => false) x)) =
      Function.const _ (f.eval (fun _ _ => false)) :=
    funext fun x => heval _ _
  rw [hconst, PMF.map_const]

theorem cmOutColor_cmPred_eq_of_no_hit {r m : ℕ} (M : Fin r → Fin m → CMIn)
    (i : Fin r) {j k : Fin m} (hjk : j < k)
    (hex : ∃ j₀ : Fin m, j₀ ≤ j ∧ M i j₀ ≠ .dash)
    (hno : ∀ j' : Fin m, j < j' → j' ≤ k → M i j' = .dash) :
    cmOutColor (cmPred M i j) = cmOutColor (cmPred M i k) := by
  let S_j := Finset.univ.filter fun j' : Fin m => j' < j ∧ M i j' ≠ .dash
  let S_k := Finset.univ.filter fun j' : Fin m => j' < k ∧ M i j' ≠ .dash
  have hk_dash : M i k = .dash := hno k hjk le_rfl
  have hSk_ne : S_k.Nonempty := by
    obtain ⟨j₀, hj₀_le, hj₀_ne⟩ := hex
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hj₀_le hjk, hj₀_ne⟩⟩
  have hSk_max_le : S_k.max' hSk_ne ≤ j := by
    by_contra hgt
    push Not at hgt
    have hmem := Finset.max'_mem S_k hSk_ne
    simp only [S_k, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hmem.2 (hno _ hgt hmem.1.le)
  have hcol_k : cmOutColor (cmPred M i k) = decide (M i (S_k.max' hSk_ne) = .hatStar) := by
    rw [cmPred_of_dash M i k hk_dash]
    dsimp only
    rw [dite_eq_left hSk_ne]
    split_ifs with hs
    · simp only [cmOutColor_star]
      exact (decide_eq_true hs).symm
    · simp only [cmOutColor_O]
      exact (decide_eq_false hs).symm
  cases hj_dash : M i j with
  | hatO =>
    have hmax : S_k.max' hSk_ne = j := by
      refine le_antisymm hSk_max_le ?_
      exact Finset.le_max' S_k j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, by simp [hj_dash]⟩)
    rw [hcol_k, hmax, hj_dash, cmPred_of_hatO M i j hj_dash]
    simp
  | hatStar =>
    have hmax : S_k.max' hSk_ne = j := by
      refine le_antisymm hSk_max_le ?_
      exact Finset.le_max' S_k j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk, by simp [hj_dash]⟩)
    rw [hcol_k, hmax, hj_dash, cmPred_of_hatStar M i j hj_dash]
    simp
  | dash =>
    have hSj_eq_Sk : S_j = S_k := by
      ext j'
      simp only [S_j, S_k, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hj', hne⟩
        exact ⟨hj'.trans hjk, hne⟩
      · rintro ⟨hk', hne⟩
        refine ⟨?_, hne⟩
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact hne hj_dash
        · exact hne (hno j' hgt hk'.le)
    have hSj_ne : S_j.Nonempty := hSj_eq_Sk ▸ hSk_ne
    have hmax_eq : S_j.max' hSj_ne = S_k.max' hSk_ne := by congr 1
    have hcol_j : cmOutColor (cmPred M i j) = decide (M i (S_j.max' hSj_ne) = .hatStar) := by
      rw [cmPred_of_dash M i j hj_dash]
      dsimp only
      rw [dite_eq_left hSj_ne]
      split_ifs with hs
      · simp only [cmOutColor_star]
        exact (decide_eq_true hs).symm
      · simp only [cmOutColor_O]
        exact (decide_eq_false hs).symm
    rw [hcol_j, hcol_k, hmax_eq]

private theorem piMatrixOfChoice_mem_block {r m w : ℕ} (hw : 1 ≤ w) (ch : PiBlockChoice r m w)
    (i : Fin r) (b : Fin (m / w ^ (i.1 + 1))) (hdiv : w ^ (i.1 + 1) ∣ m) :
    let L := w ^ (i.1 + 1)
    let pos := (ch i b).1.1
    ∃ hj : b.1 * L + pos < m,
      piMatrixOfChoice hw ch i ⟨b.1 * L + pos, hj⟩ =
        if (ch i b).2 then .hatStar else .hatO := by
  intro L pos
  have hL : 0 < L := pow_pos (by omega) _
  have hmul : (m / L) * L = m := Nat.div_mul_cancel hdiv
  have hj : b.1 * L + pos < m := by
    calc b.1 * L + pos < b.1 * L + L := Nat.add_lt_add_left (ch i b).1.2 _
      _ = (b.1 + 1) * L := by ring
      _ ≤ (m / L) * L := Nat.mul_le_mul_right L b.2
      _ = m := hmul
  refine ⟨hj, ?_⟩
  have hdiv_j : (b.1 * L + pos) / L = b.1 := by
    rw [Nat.mul_comm b.1 L, Nat.mul_add_div hL, Nat.div_eq_of_lt (ch i b).1.2, add_zero]
  have hmod_j : (b.1 * L + pos) % L = pos := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (ch i b).1.2]
  have hb_lt : (b.1 * L + pos) / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
    change (b.1 * L + pos) / L < m / L
    rw [hdiv_j]; exact b.2
  rw [piMatrixOfChoice_apply_lt hw ch i ⟨b.1 * L + pos, hj⟩ hb_lt]
  have hfin : (⟨(b.1 * L + pos) / w ^ (i.1 + 1), hb_lt⟩ : Fin (m / w ^ (i.1 + 1))) = b :=
    Fin.ext hdiv_j
  rw [hfin]
  change (if (ch i b).1.1 = (b.1 * L + pos) % L then _ else _) = _
  rw [hmod_j]
  simp [pos]

theorem cmOutColor_cmPred_piMatrixOfChoice_formula
    {r m w : ℕ} (hw : 1 ≤ w) (i : Fin r) (hdiv : w ^ (i.1 + 1) ∣ m)
    (ch : PiBlockChoice r m w) (j : Fin m) (hL_le : w ^ (i.1 + 1) ≤ j.1) :
    let L := w ^ (i.1 + 1)
    let hbj_lt : j.1 / L < m / L := Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_div_cancel' hdiv]; exact j.2)
    let b : Fin (m / L) := ⟨j.1 / L, hbj_lt⟩
    let b_prev : Fin (m / L) := ⟨j.1 / L - 1, by
      have h1 : 1 ≤ j.1 / L := Nat.div_pos hL_le (pow_pos (by omega) _)
      omega⟩
    cmOutColor (cmPred (piMatrixOfChoice hw ch) i j) =
      if (ch i b).1.1 ≤ j.1 % L then (ch i b).2 else (ch i b_prev).2 := by
  intro L hbj_lt b b_prev
  have hL_pos : 0 < L := pow_pos (by omega) _
  have hbj_pos : 1 ≤ j.1 / L := Nat.div_pos hL_le hL_pos
  have hmem_prev :
      piMatrixOfChoice hw ch i ⟨b_prev.1 * L + (ch i b_prev).1.1,
        (piMatrixOfChoice_mem_block hw ch i b_prev hdiv).1⟩ ≠ .dash := by
    rw [(piMatrixOfChoice_mem_block hw ch i b_prev hdiv).2]
    split_ifs <;> simp
  have hlt_prev : b_prev.1 * L + (ch i b_prev).1.1 < j.1 := by
    calc b_prev.1 * L + (ch i b_prev).1.1
      _ < b_prev.1 * L + L := Nat.add_lt_add_left (ch i b_prev).1.2 _
      _ = (b_prev.1 + 1) * L := by ring
      _ = (j.1 / L) * L := by congr 1; simp [b_prev]; omega
      _ ≤ j.1 := Nat.div_mul_le_self j.1 L
  let M := piMatrixOfChoice hw ch
  let pos_b := b.1 * L + (ch i b).1.1
  have hpos_b_mem := piMatrixOfChoice_mem_block hw ch i b hdiv
  let pos_prev := b_prev.1 * L + (ch i b_prev).1.1
  have hpos_prev_mem := piMatrixOfChoice_mem_block hw ch i b_prev hdiv
  have hdiv_mod : b.1 * L + j.1 % L = j.1 := by
    have h1 := Nat.div_add_mod j.1 L
    change L * b.1 + j.1 % L = j.1 at h1
    linarith [mul_comm L b.1]
  by_cases hle : (ch i b).1.1 ≤ j.1 % L
  · rw [ite_eq_left hle]
    have hpos_le : pos_b ≤ j.1 := by
      calc pos_b = b.1 * L + (ch i b).1.1 := rfl
        _ ≤ b.1 * L + j.1 % L := Nat.add_le_add_left hle _
        _ = j.1 := hdiv_mod
    rcases eq_or_lt_of_le hpos_le with heq | hlt
    · have hj_fin : j = ⟨pos_b, hpos_b_mem.1⟩ := Fin.ext heq.symm
      rw [hj_fin]
      have hM := hpos_b_mem.2
      change piMatrixOfChoice hw ch i ⟨pos_b, hpos_b_mem.1⟩ =
        if (ch i b).2 then .hatStar else .hatO at hM
      cases hcb : (ch i b).2
      · rw [hcb, ite_eq_right (by decide)] at hM
        rw [cmPred_of_hatO _ _ _ hM]
        simp
      · rw [hcb, ite_eq_left rfl] at hM
        rw [cmPred_of_hatStar _ _ _ hM]
        simp
    · have hj_dash : M i j = .dash := by
        have hlt' : j.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := hbj_lt
        change M i j = .dash
        dsimp only [M]
        rw [piMatrixOfChoice_apply_lt hw ch i j hlt']
        have hfin_b : (⟨j.1 / w ^ (i.1 + 1), hlt'⟩ : Fin (m / w ^ (i.1 + 1))) = b := rfl
        rw [hfin_b]
        have hne : (ch i b).1.1 ≠ j.1 % w ^ (i.1 + 1) := by
          change (ch i b).1.1 ≠ j.1 % L
          omega
        rw [ite_eq_right hne]
      let S := Finset.univ.filter fun j' : Fin m => j' < j ∧ M i j' ≠ .dash
      have hS_ne : S.Nonempty := ⟨⟨pos_b, hpos_b_mem.1⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt, by
          have hM := hpos_b_mem.2
          change M i ⟨pos_b, hpos_b_mem.1⟩ = _ at hM
          rw [hM]; split_ifs <;> simp⟩⟩
      have hmax : S.max' hS_ne = ⟨pos_b, hpos_b_mem.1⟩ := by
        refine le_antisymm ?_ (Finset.le_max' S _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hlt, by
            have hM := hpos_b_mem.2
            change M i ⟨pos_b, hpos_b_mem.1⟩ = _ at hM
            rw [hM]; split_ifs <;> simp⟩))
        refine Finset.max'_le S hS_ne _ fun j' hj' => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
        change j'.1 ≤ pos_b
        by_contra hgt
        push Not at hgt
        have hj'_ge : b.1 * L ≤ j'.1 := le_trans (Nat.le_add_right _ _) hgt.le
        have hj'_lt_next : j'.1 < (b.1 + 1) * L := by
          have : j.1 < (b.1 + 1) * L := by
            rw [← hdiv_mod, add_mul, one_mul]
            exact Nat.add_lt_add_left (Nat.mod_lt _ hL_pos) _
          exact lt_of_lt_of_le hj'.1 this.le
        have hj'_div : j'.1 / L = b.1 :=
          Nat.div_eq_of_lt_le hj'_ge (by linarith)
        have hdiv_lt' : j'.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
          change j'.1 / L < m / L; rw [hj'_div]; exact b.2
        have hM_j' : M i j' =
            if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).1.1 = j'.1 % w ^ (i.1 + 1) then
              (if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).2 then .hatStar else .hatO)
            else .dash :=
          piMatrixOfChoice_apply_lt hw ch i j' hdiv_lt'
        rw [hM_j'] at hj'
        have hfin' : (⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩ : Fin (m / w ^ (i.1 + 1))) = b :=
          Fin.ext hj'_div
        rw [hfin'] at hj'
        by_cases hmod_eq : (ch i b).1.1 = j'.1 % w ^ (i.1 + 1)
        · have hmod := Nat.div_add_mod j'.1 L
          change L * (j'.1 / L) + j'.1 % w ^ (i.1 + 1) = j'.1 at hmod
          rw [hj'_div, ← hmod_eq, mul_comm L b.1] at hmod
          omega
        · rw [ite_eq_right hmod_eq] at hj'
          exact hj'.2 rfl
      rw [cmPred_of_dash _ i j hj_dash]
      dsimp only
      rw [dite_eq_left hS_ne]
      change cmOutColor
        (if M i (S.max' hS_ne) = .hatStar then .star else .O) = _
      rw [hmax]
      have hM := hpos_b_mem.2
      change M i ⟨pos_b, hpos_b_mem.1⟩ =
        if (ch i b).2 then .hatStar else .hatO at hM
      rw [hM]
      cases hcb : (ch i b).2 <;> simp
  · rw [ite_eq_right hle]
    have hj_dash : M i j = .dash := by
      have hlt' : j.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := hbj_lt
      change piMatrixOfChoice hw ch i j = .dash
      rw [piMatrixOfChoice_apply_lt hw ch i j hlt']
      have hfin_b : (⟨j.1 / w ^ (i.1 + 1), hlt'⟩ : Fin (m / w ^ (i.1 + 1))) = b := rfl
      rw [hfin_b]
      have hne : (ch i b).1.1 ≠ j.1 % w ^ (i.1 + 1) := by
        change (ch i b).1.1 ≠ j.1 % L
        omega
      rw [ite_eq_right hne]
    let S := Finset.univ.filter fun j' : Fin m => j' < j ∧ M i j' ≠ .dash
    have hS_ne : S.Nonempty := ⟨⟨pos_prev, hpos_prev_mem.1⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hlt_prev, hmem_prev⟩⟩
    have hmax : S.max' hS_ne = ⟨pos_prev, hpos_prev_mem.1⟩ := by
      refine le_antisymm ?_ (Finset.le_max' S _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt_prev, hmem_prev⟩))
      refine Finset.max'_le S hS_ne _ fun j' hj' => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      change j'.1 ≤ pos_prev
      by_contra hgt
      push Not at hgt
      have hj'_ge_b : b.1 * L ≤ j'.1 := by
        by_contra hlt_b
        push Not at hlt_b
        have hj'_ge_prev : b_prev.1 * L ≤ j'.1 := le_trans (Nat.le_add_right _ _) hgt.le
        have hj'_div : j'.1 / L = b_prev.1 := by
          have h1 : b_prev.1 * L + L = b.1 * L := by
            dsimp only [b_prev, b]
            rw [← Nat.succ_mul]
            congr 1
            omega
          exact Nat.div_eq_of_lt_le hj'_ge_prev (by rw [add_mul, one_mul, h1]; exact hlt_b)
        have hdiv_lt' : j'.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
          change j'.1 / L < m / L; rw [hj'_div]; exact b_prev.2
        have hM_j' : M i j' =
            if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).1.1 = j'.1 % w ^ (i.1 + 1) then
              (if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).2 then .hatStar else .hatO)
            else .dash :=
          piMatrixOfChoice_apply_lt hw ch i j' hdiv_lt'
        rw [hM_j'] at hj'
        have hfin' : (⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩ : Fin (m / w ^ (i.1 + 1))) = b_prev :=
          Fin.ext hj'_div
        rw [hfin'] at hj'
        by_cases hmod_eq : (ch i b_prev).1.1 = j'.1 % w ^ (i.1 + 1)
        · have hmod := Nat.div_add_mod j'.1 L
          change L * (j'.1 / L) + j'.1 % w ^ (i.1 + 1) = j'.1 at hmod
          rw [hj'_div, ← hmod_eq, mul_comm L b_prev.1] at hmod
          omega
        · rw [ite_eq_right hmod_eq] at hj'
          exact hj'.2 rfl
      have hj'_div : j'.1 / L = b.1 := by
        have hj'_lt : j'.1 < (b.1 + 1) * L := by
          have : j.1 < (b.1 + 1) * L := by
            rw [← hdiv_mod, add_mul, one_mul]
            exact Nat.add_lt_add_left (Nat.mod_lt _ hL_pos) _
          exact lt_of_lt_of_le hj'.1 this.le
        exact Nat.div_eq_of_lt_le hj'_ge_b hj'_lt
      have hdiv_lt' : j'.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := by
        change j'.1 / L < m / L; rw [hj'_div]; exact b.2
      have hM_j' : M i j' =
          if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).1.1 = j'.1 % w ^ (i.1 + 1) then
            (if (ch i ⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩).2 then .hatStar else .hatO)
          else .dash :=
        piMatrixOfChoice_apply_lt hw ch i j' hdiv_lt'
      rw [hM_j'] at hj'
      have hfin' : (⟨j'.1 / w ^ (i.1 + 1), hdiv_lt'⟩ : Fin (m / w ^ (i.1 + 1))) = b :=
        Fin.ext hj'_div
      rw [hfin'] at hj'
      by_cases hmod_eq : (ch i b).1.1 = j'.1 % w ^ (i.1 + 1)
      · have hmod := Nat.div_add_mod j'.1 L
        change L * (j'.1 / L) + j'.1 % w ^ (i.1 + 1) = j'.1 at hmod
        rw [hj'_div, ← hmod_eq, mul_comm L b.1] at hmod
        have hj'_lt_j : j'.1 < j.1 := hj'.1
        omega
      · rw [ite_eq_right hmod_eq] at hj'
        exact hj'.2 rfl
    rw [cmPred_of_dash _ i j hj_dash]
    dsimp only
    rw [dite_eq_left hS_ne]
    change cmOutColor (if M i (S.max' hS_ne) = .hatStar then .star else .O) = _
    rw [hmax]
    have hM := hpos_prev_mem.2
    change M i ⟨pos_prev, hpos_prev_mem.1⟩ =
      if (ch i b_prev).2 then .hatStar else .hatO at hM
    rw [hM]
    cases hcb : (ch i b_prev).2 <;> simp

theorem cmOutColor_cmPred_piMatrixOfChoice_eq_of_block_vals
    {r m w : ℕ} (hw : 1 ≤ w) (i : Fin r) (hdiv : w ^ (i.1 + 1) ∣ m)
    (ch₁ ch₂ : PiBlockChoice r m w) (j : Fin m) (hL_le : w ^ (i.1 + 1) ≤ j.1)
    (hb0 : ch₁ i ⟨j.1 / w ^ (i.1 + 1), Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_div_cancel' hdiv]; exact j.2)⟩ =
      ch₂ i ⟨j.1 / w ^ (i.1 + 1), Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_div_cancel' hdiv]; exact j.2)⟩)
    (hb1 : ch₁ i ⟨j.1 / w ^ (i.1 + 1) - 1,
        (Nat.sub_le _ _).trans_lt (Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_div_cancel' hdiv]; exact j.2))⟩ =
      ch₂ i ⟨j.1 / w ^ (i.1 + 1) - 1,
        (Nat.sub_le _ _).trans_lt (Nat.div_lt_of_lt_mul (by
          rw [Nat.mul_div_cancel' hdiv]; exact j.2))⟩) :
    cmOutColor (cmPred (piMatrixOfChoice hw ch₁) i j) =
      cmOutColor (cmPred (piMatrixOfChoice hw ch₂) i j) := by
  rw [cmOutColor_cmPred_piMatrixOfChoice_formula hw i hdiv ch₁ j hL_le,
    cmOutColor_cmPred_piMatrixOfChoice_formula hw i hdiv ch₂ j hL_le, hb0, hb1]

/-- Embed a blockwise choice on row `i` and subset `I` into `PiBlockChoice r m w`. -/
@[expose]
def rowBlockInsert {r m w : ℕ} (hw : 1 ≤ w) (i : Fin r)
    (I : Finset (Fin (m / w ^ (i.1 + 1))))
    (z : I → Fin (w ^ (i.1 + 1)) × Bool) : PiBlockChoice r m w :=
  fun i' b' =>
    if hi' : i' = i then by
      subst hi'
      exact if hb' : b' ∈ I then z ⟨b', hb'⟩ else (⟨0, pow_pos (by omega) _⟩, false)
    else (⟨0, pow_pos (by omega) _⟩, false)

@[simp]
theorem rowBlockInsert_self {r m w : ℕ} (hw : 1 ≤ w) (i : Fin r)
    (I : Finset (Fin (m / w ^ (i.1 + 1))))
    (z : I → Fin (w ^ (i.1 + 1)) × Bool)
    (b' : Fin (m / w ^ (i.1 + 1))) (hb' : b' ∈ I) :
    rowBlockInsert hw i I z i b' = z ⟨b', hb'⟩ := by
  simp [rowBlockInsert, hb']

theorem cmOutColor_uniform_block_prob {r m w : ℕ} (hw : 1 ≤ w) (i : Fin r)
    [NeZero (w ^ (i.1 + 1))]
    (hdiv : w ^ (i.1 + 1) ∣ m) (j : Fin m) (hL_le : w ^ (i.1 + 1) ≤ j.1)
    {I : Finset (Fin (m / w ^ (i.1 + 1)))}
    (hb0 : ⟨j.1 / w ^ (i.1 + 1), Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_div_cancel' hdiv]; exact j.2)⟩ ∈ I)
    (hb1 : ⟨j.1 / w ^ (i.1 + 1) - 1,
      (Nat.sub_le _ _).trans_lt (Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_div_cancel' hdiv]; exact j.2))⟩ ∈ I) :
    let L := w ^ (i.1 + 1)
    let U := uniformOfFintype ((b : I) → Fin L × Bool)
    U.map (fun z => cmOutColor (cmPred (piMatrixOfChoice hw (rowBlockInsert hw i I z)) i j)) =
      uniformOfFintype Bool := by
  classical
  intro L U
  let flip : ((b : I) → Fin L × Bool) ≃ ((b : I) → Fin L × Bool) :=
    { toFun := fun z x => ((z x).1, !(z x).2)
      invFun := fun z x => ((z x).1, !(z x).2)
      left_inv := fun z => by funext x; ext <;> simp
      right_inv := fun z => by funext x; ext <;> simp }
  let g : ((b : I) → Fin L × Bool) → Bool :=
    fun z => cmOutColor (cmPred (piMatrixOfChoice hw (rowBlockInsert hw i I z)) i j)
  have hflip : ∀ z, g (flip z) = ! g z := by
    intro z
    simp only [g]
    rw [cmOutColor_cmPred_piMatrixOfChoice_formula hw i hdiv
        (rowBlockInsert hw i I (flip z)) j hL_le,
      cmOutColor_cmPred_piMatrixOfChoice_formula hw i hdiv (rowBlockInsert hw i I z) j hL_le]
    have hflip_fst : ∀ x, (flip z x).1 = (z x).1 := fun _ => rfl
    have hflip_snd : ∀ x, (flip z x).2 = !(z x).2 := fun _ => rfl
    simp only [rowBlockInsert_self, hb0, hb1, hflip_fst, hflip_snd]
    split_ifs <;> simp
  have hmap_flip : (U.map g).map Bool.not = U.map g := by
    rw [PMF.map_comp]
    have hcomp : Bool.not ∘ g = g ∘ flip := funext fun z => (hflip z).symm
    rw [hcomp, ← PMF.map_comp, uniformOfFintype_map_equiv flip]
  have htrue : (U.map g) true = (U.map g) false := by
    have h := congrArg (fun p : PMF Bool => p false) hmap_flip
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool] at h
    simpa using h
  have hsum : (U.map g) true + (U.map g) false = 1 := by
    simpa [tsum_fintype, Fintype.sum_bool] using (U.map g).tsum_coe
  ext c
  rw [uniformOfFintype_apply, Fintype.card_bool]
  have hhalf : (U.map g) true = (2 : ENNReal)⁻¹ := by
    have h2 : (2 : ENNReal) * (U.map g) true = 1 := by
      rw [← htrue, ← two_mul] at hsum; exact hsum
    have hmul := congrArg ((2 : ENNReal)⁻¹ * ·) h2
    rwa [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, mul_one] at hmul
  change (U.map g) c = _
  cases c
  · rw [← htrue, hhalf]; norm_num
  · rw [hhalf]; norm_num

theorem cmOutColor_uniform_block_neq_le {r m w : ℕ} (hw : 1 ≤ w) (i : Fin r)
    [NeZero (w ^ (i.1 + 1))]
    (hdiv : w ^ (i.1 + 1) ∣ m) (j k : Fin m) (hjk : j < k)
    (hL_le : w ^ (i.1 + 1) ≤ j.1)
    {I : Finset (Fin (m / w ^ (i.1 + 1)))}
    (hI_sub : ∀ b' : Fin (m / w ^ (i.1 + 1)),
      j.1 / w ^ (i.1 + 1) ≤ b'.1 → b'.1 ≤ k.1 / w ^ (i.1 + 1) → b' ∈ I) :
    let L := w ^ (i.1 + 1)
    let U := uniformOfFintype ((b : I) → Fin L × Bool)
    ∑ z ∈ Finset.univ.filter (fun z =>
        cmOutColor (cmPred (piMatrixOfChoice hw (rowBlockInsert hw i I z)) i j) ≠
          cmOutColor (cmPred (piMatrixOfChoice hw (rowBlockInsert hw i I z)) i k)),
      (U z).toReal ≤ (I.card : ℝ) * ((k.1 - j.1 : ℕ) : ℝ) / (L : ℝ) := by
  classical
  intro L U
  have hL_pos : 0 < L := pow_pos (by omega) _
  have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  let Bad := Finset.univ.filter fun z : (b : I) → Fin L × Bool =>
    cmOutColor (cmPred (piMatrixOfChoice hw (rowBlockInsert hw i I z)) i j) ≠
      cmOutColor (cmPred (piMatrixOfChoice hw (rowBlockInsert hw i I z)) i k)
  let Hit (b' : I) : Finset ((b : I) → Fin L × Bool) :=
    Finset.univ.filter fun z => j.1 < b'.1.1 * L + (z b').1.1 ∧
      b'.1.1 * L + (z b').1.1 ≤ k.1
  have hBad_sub : Bad ⊆ Finset.univ.biUnion Hit := by
    intro z hz
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hex : ∃ j₀ : Fin m, j₀ ≤ j ∧
        piMatrixOfChoice hw (rowBlockInsert hw i I z) i j₀ ≠ .dash := by
      have hbj_pos : 1 ≤ j.1 / L := Nat.div_pos hL_le hL_pos
      have hbj_lt : j.1 / L < m / L := Nat.div_lt_of_lt_mul (by
        dsimp only [L]; rw [Nat.mul_div_cancel' hdiv]; exact j.2)
      let bp : Fin (m / L) := ⟨j.1 / L - 1, by omega⟩
      have hmem := piMatrixOfChoice_mem_block hw (rowBlockInsert hw i I z) i bp hdiv
      refine ⟨⟨bp.1 * L + (rowBlockInsert hw i I z i bp).1.1, hmem.1⟩, ?_, ?_⟩
      · change bp.1 * L + (rowBlockInsert hw i I z i bp).1.1 ≤ j.1
        exact le_of_lt (calc bp.1 * L + (rowBlockInsert hw i I z i bp).1.1
          _ < bp.1 * L + L := Nat.add_lt_add_left (rowBlockInsert hw i I z i bp).1.2 _
          _ = (bp.1 + 1) * L := by ring
          _ = (j.1 / L) * L := by congr 1; simp [bp]; omega
          _ ≤ j.1 := Nat.div_mul_le_self j.1 L)
      · rw [hmem.2]; split_ifs <;> simp
    have hhit : ∃ j' : Fin m, j < j' ∧ j' ≤ k ∧
        piMatrixOfChoice hw (rowBlockInsert hw i I z) i j' ≠ .dash := by
      by_contra hno
      push Not at hno
      exact hz (cmOutColor_cmPred_eq_of_no_hit _ i hjk hex hno)
    obtain ⟨j', hj'_gt, hj'_le, hj'_ne⟩ := hhit
    have hbj_lt : j'.1 / L < m / L := Nat.div_lt_of_lt_mul (by
      dsimp only [L]; rw [Nat.mul_div_cancel' hdiv]; exact j'.2)
    let b' : Fin (m / L) := ⟨j'.1 / L, hbj_lt⟩
    have hb'_mem : b' ∈ I :=
      hI_sub b' (Nat.div_le_div_right hj'_gt.le) (Nat.div_le_div_right hj'_le)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Hit, Finset.mem_filter]
    refine ⟨⟨b', hb'_mem⟩, ?_⟩
    have hlt' : j'.1 / w ^ (i.1 + 1) < m / w ^ (i.1 + 1) := hbj_lt
    rw [piMatrixOfChoice_apply_lt hw (rowBlockInsert hw i I z) i j' hlt'] at hj'_ne
    have hfin_b : (⟨j'.1 / w ^ (i.1 + 1), hlt'⟩ : Fin (m / w ^ (i.1 + 1))) = b' := rfl
    rw [hfin_b] at hj'_ne
    have hpos_eq : (rowBlockInsert hw i I z i b').1.1 = j'.1 % L := by
      by_contra hne
      dsimp only [L] at hne
      exact hj'_ne (by rw [ite_eq_right hne])
    have hch_eq : (rowBlockInsert hw i I z i b').1.1 = (z ⟨b', hb'_mem⟩).1.1 := by
      simp [rowBlockInsert_self, hb'_mem]
    have hj'_eq : j'.1 = b'.1 * L + (z ⟨b', hb'_mem⟩).1.1 := by
      have h1 := Nat.div_add_mod j'.1 L
      rw [← hpos_eq, hch_eq] at h1
      change L * b'.1 + (z ⟨b', hb'_mem⟩).1.1 = j'.1 at h1
      linarith [mul_comm L b'.1]
    rw [← hj'_eq]
    exact ⟨hj'_gt, hj'_le⟩
  have hHit_card : ∀ b' : I,
      ((Hit b').card : ℝ) / (Fintype.card ((b : I) → Fin L × Bool) : ℝ) ≤
        ((k.1 - j.1 : ℕ) : ℝ) / (L : ℝ) := by
    intro b'
    let P_set : Finset (Fin L) := Finset.univ.filter fun p : Fin L =>
      j.1 < b'.1.1 * L + p.1 ∧ b'.1.1 * L + p.1 ≤ k.1
    have hP_card : P_set.card ≤ k.1 - j.1 := by
      have hinj : ∀ p₁ (hp₁ : p₁ ∈ P_set) p₂ (hp₂ : p₂ ∈ P_set),
          (⟨b'.1.1 * L + p₁.1 - (j.1 + 1), by
            have hp := (Finset.mem_filter.mp hp₁).2
            omega⟩ : Fin (k.1 - j.1)) =
          ⟨b'.1.1 * L + p₂.1 - (j.1 + 1), by
            have hp := (Finset.mem_filter.mp hp₂).2
            omega⟩ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [P_set, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext (by omega)
      have hle := Finset.card_le_card_of_injOn (fun p =>
        if hp : p ∈ P_set then (⟨b'.1.1 * L + p.1 - (j.1 + 1), by
          have hp' := (Finset.mem_filter.mp hp).2
          omega⟩ : Fin (k.1 - j.1)) else ⟨0, Nat.sub_pos_of_lt hjk⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          dsimp only at heq
          rw [dite_eq_left (Finset.mem_coe.mp hp₁), dite_eq_left (Finset.mem_coe.mp hp₂)] at heq
          exact hinj p₁ hp₁ p₂ hp₂ heq)
      simpa using hle
    have : Nonempty I := ⟨b'⟩
    have : Nonempty (Fin L × Bool) := ⟨⟨0, hL_pos⟩, false⟩
    let split : ((b : I) → Fin L × Bool) ≃ Fin L × (Bool × ((b : {x : I // x ≠ b'}) →
      Fin L × Bool)) :=
      { toFun := fun z => ((z b').1, (z b').2, fun x => z x.1)
        invFun := fun t b => if hb : b = b' then (t.1, t.2.1) else t.2.2 ⟨b, hb⟩
        left_inv := fun z => by funext b; by_cases hb : b = b' <;> simp [hb]
        right_inv := fun t => by
          refine Prod.ext (by simp) (Prod.ext (by simp) (funext fun x => ?_))
          simp [x.2] }
    have hHit_eq : (Hit b').card = P_set.card * (2 * Fintype.card ((b : {x : I // x ≠ b'}) →
      Fin L × Bool)) := by
      have hbij : (Hit b').card =
          (P_set ×ˢ (Finset.univ : Finset (Bool × ((b : {x : I // x ≠ b'}) →
            Fin L × Bool)))).card := by
        refine Finset.card_bij (fun z _ => split z) ?_ ?_ ?_
        · intro z hz
          simp only [Hit, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, P_set,
            Finset.mem_filter, split]
          exact hz
        · intro z₁ _ z₂ _ heq
          exact split.injective heq
        · intro t ht
          simp only [Finset.mem_product, Finset.mem_univ, true_and, and_true, P_set,
            Finset.mem_filter] at ht
          refine ⟨split.symm t, ?_, split.apply_symm_apply t⟩
          simp only [Hit, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [split] using ht
      rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
    have hcard_tot : Fintype.card ((b : I) → Fin L × Bool) =
        L * (2 * Fintype.card ((b : {x : I // x ≠ b'}) → Fin L × Bool)) := by
      rw [Fintype.card_congr split, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
    rw [hHit_eq, hcard_tot]
    push_cast
    have hne0 : (2 : ℝ) * (Fintype.card ((b : {x : I // x ≠ b'}) → Fin L × Bool) : ℝ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [mul_div_mul_right _ _ hne0]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hP_card) hL_R.le
  have hterm_U : ∀ z : (b : I) → Fin L × Bool,
      (U z).toReal = (Fintype.card ((b : I) → Fin L × Bool) : ℝ)⁻¹ := fun z => by
    simp [U, uniformOfFintype_apply]
  calc ∑ z ∈ Bad, (U z).toReal
      = (Bad.card : ℝ) / (Fintype.card ((b : I) → Fin L × Bool) : ℝ) := by
          simp_rw [hterm_U, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ (((Finset.univ.biUnion Hit).card : ℝ) /
          (Fintype.card ((b : I) → Fin L × Bool) : ℝ)) := by
          gcongr
    _ ≤ (∑ b' : I, (Hit b').card : ℝ) / (Fintype.card ((b : I) → Fin L × Bool) : ℝ) := by
          gcongr
          exact_mod_cast Finset.card_biUnion_le
    _ = ∑ b' : I, ((Hit b').card : ℝ) / (Fintype.card ((b : I) → Fin L × Bool) : ℝ) := by
          rw [Finset.sum_div]
    _ ≤ ∑ _b' : I, ((k.1 - j.1 : ℕ) : ℝ) / (L : ℝ) :=
          Finset.sum_le_sum fun b' _ => hHit_card b'
    _ = (I.card : ℝ) * ((k.1 - j.1 : ℕ) : ℝ) / (L : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

end Papers.lipics_ccc_2023_26
