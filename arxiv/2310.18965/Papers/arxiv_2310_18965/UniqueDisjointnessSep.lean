module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Yamakami, "Power of Counting by
   Nonuniform Families of Polynomial-Size Finite Automata", arXiv:2310.18965v1,
   https://arxiv.org/abs/2310.18965, DOI: https://doi.org/10.1016/j.ic.2025.105372. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18965.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.CommunicationComplexity.UniqueDisjointness

/-!
# Theorem 4.4 (`co-1U ⊈ 1N`) and Consequence `1D ≠ 1N`

This module formalizes **Theorem 4.4 (`counting-nfa-2023-web-posting-ver01.tex:933`)** via the
unique-intersection promise family `L_UI` over `Fin 3` (`0`, `1`, `#`) and the Kaibel–Weltge
rectangle covering lower bound from
`PaperLib.Computability.CommunicationComplexity.UniqueDisjointness`. It also records the
immediate consequence `1D ≠ 1N` (used in Lemma 3.2) and the compiling formalization note showing
that the paper's `co-L_U` witness in lines 939–941 lies in `1D ⊆ 1N`.
-/

public section

open Finset
open PaperLib

namespace Papers.arxiv_2310_18965

/-! ### 1. Bit-subset encoding over `Fin 3` (`0 = 0`, `1 = 1`, `2 = #`) -/

/-- Encode a subset `s : Finset (Fin n)` as a binary string of length `n` over `Fin 3`
using symbols `0` and `1`. -/
def subsetToBits {n : ℕ} (s : Finset (Fin n)) : List (Fin 3) :=
  (List.finRange n).map fun i ↦ if i ∈ s then (1 : Fin 3) else 0

lemma length_subsetToBits {n : ℕ} (s : Finset (Fin n)) :
    (subsetToBits s).length = n := by
  simp [subsetToBits]

lemma getElem_subsetToBits {n : ℕ} (s : Finset (Fin n)) (i : ℕ) (hi : i < n) :
    (subsetToBits s)[i]'(by rw [length_subsetToBits]; exact hi) =
      if (⟨i, hi⟩ : Fin n) ∈ s then (1 : Fin 3) else 0 := by
  simp [subsetToBits]

lemma subsetToBits_eq_map {n : ℕ} (s : Finset (Fin n)) :
    subsetToBits s = (List.finRange n).map fun i ↦ if i ∈ s then (1 : Fin 3) else 0 := by rfl

lemma mem_subsetToBits_eq_zero_or_one {n : ℕ} (s : Finset (Fin n)) {c : Fin 3}
    (hc : c ∈ subsetToBits s) : c = 0 ∨ c = 1 := by
  simp only [subsetToBits, List.mem_map] at hc
  rcases hc with ⟨_, _, rfl⟩
  split_ifs <;> simp

lemma two_notMem_subsetToBits {n : ℕ} (s : Finset (Fin n)) : (2 : Fin 3) ∉ subsetToBits s := by
  intro h
  rcases mem_subsetToBits_eq_zero_or_one s h with h0 | h1
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)

lemma zip_subsetToBits_filter_card {n : ℕ} (a b : Finset (Fin n)) :
    (((subsetToBits a).zip (subsetToBits b)).filter fun p ↦ p.1 = 1 ∧ p.2 = 1).length =
      (a ∩ b).card := by
  have hzip : (subsetToBits a).zip (subsetToBits b) =
      (List.finRange n).map fun i ↦
        (if i ∈ a then (1 : Fin 3) else 0, if i ∈ b then 1 else 0) := by
    have haux : ∀ l : List (Fin n),
        (l.map fun i ↦ if i ∈ a then (1 : Fin 3) else 0).zip
          (l.map fun i ↦ if i ∈ b then (1 : Fin 3) else 0) =
        l.map fun i ↦ (if i ∈ a then (1 : Fin 3) else 0, if i ∈ b then 1 else 0) := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih => simp [ih]
    simpa [subsetToBits] using haux (List.finRange n)
  rw [hzip, List.filter_map, List.length_map]
  simp only [Function.comp_def]
  have hflt : ((List.finRange n).filter fun i ↦
      decide ((if i ∈ a then (1 : Fin 3) else 0) = 1 ∧
        (if i ∈ b then (1 : Fin 3) else 0) = 1)) =
      (List.finRange n).filter fun i ↦ decide (i ∈ a ∩ b) := by
    congr 1; funext i
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha, hb, Finset.mem_inter]
  rw [hflt]
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have htoFinset : ((List.finRange n).filter fun i ↦ decide (i ∈ a ∩ b)).toFinset = a ∩ b := by
    ext i; simp
  rw [← List.toFinset_card_of_nodup (hnodup.filter _), htoFinset]

/-- Unique-intersection promise family `L_UI` over `Fin 3`:
yes-instances are `u # v` with `|u ∩ v| = 1`, no-instances are `u # v` with `u ∩ v = ∅`. -/
@[expose] def uniqueInterFamily : PromiseFamily (Fin 3) := fun n ↦
  { yes := { w | ∃ a b : Finset (Fin n), w = subsetToBits a ++ [2] ++ subsetToBits b ∧
        (a ∩ b).card = 1 }
    no := { w | ∃ a b : Finset (Fin n), w = subsetToBits a ++ [2] ++ subsetToBits b ∧
        Disjoint a b }
    disjoint := by
      rw [Set.disjoint_left]
      rintro w ⟨a₁, b₁, hw₁, hcard⟩ ⟨a₂, b₂, hw₂, hdisj⟩
      have hlen₁ : (subsetToBits a₁).length = (subsetToBits a₂).length := by
        rw [length_subsetToBits, length_subsetToBits]
      have heq_pre : subsetToBits a₁ = subsetToBits a₂ := by
        have h := hw₁.symm.trans hw₂
        rw [List.append_assoc, List.append_assoc] at h
        exact (List.append_inj h hlen₁).1
      have heq_suf : subsetToBits b₁ = subsetToBits b₂ := by
        have h := hw₁.symm.trans hw₂
        rw [List.append_assoc, List.append_assoc] at h
        have h2 := (List.append_inj h hlen₁).2
        exact List.cons.inj h2 |>.2
      have ha : a₁ = a₂ := by
        ext i
        have h := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) heq_pre
        rw [List.getElem?_eq_getElem (by rw [length_subsetToBits]; exact i.isLt),
          List.getElem?_eq_getElem (by rw [length_subsetToBits]; exact i.isLt),
          getElem_subsetToBits (hi := i.isLt), getElem_subsetToBits (hi := i.isLt)] at h
        have h := Option.some.inj h
        by_cases h1 : i ∈ a₁ <;> by_cases h2 : i ∈ a₂ <;> simp_all
      have hb : b₁ = b₂ := by
        ext i
        have h := congrArg (fun l : List (Fin 3) ↦ l[i.val]?) heq_suf
        rw [List.getElem?_eq_getElem (by rw [length_subsetToBits]; exact i.isLt),
          List.getElem?_eq_getElem (by rw [length_subsetToBits]; exact i.isLt),
          getElem_subsetToBits (hi := i.isLt), getElem_subsetToBits (hi := i.isLt)] at h
        have h := Option.some.inj h
        by_cases h1 : i ∈ b₁ <;> by_cases h2 : i ∈ b₂ <;> simp_all
      subst ha hb
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hcard
      omega }

/-! ### 2. `uniqueInterFamily ∈ Class1U (Fin 3)` -/

/-- State type for the `(2n + 3)`-state unambiguous 1nfa solving `uniqueInterFamily n`. -/
private inductive UIState (n : ℕ) where
  | init
  | leftScan (pos : Fin n) (guess : Fin n)
  | rightScan (pos : Fin n) (guess : Fin n)
  | waitEnd (guess : Fin n)
  | acc (guess : Fin n)
  deriving DecidableEq

private def uiStateEquiv (n : ℕ) :
    UIState n ≃ Unit ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n ⊕ Fin n where
  toFun := fun
    | .init => Sum.inl ()
    | .leftScan p g => Sum.inr (Sum.inl (p, g))
    | .rightScan p g => Sum.inr (Sum.inr (Sum.inl (p, g)))
    | .waitEnd g => Sum.inr (Sum.inr (Sum.inr (Sum.inl g)))
    | .acc g => Sum.inr (Sum.inr (Sum.inr (Sum.inr g)))
  invFun := fun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl (p, g)) => .leftScan p g
    | Sum.inr (Sum.inr (Sum.inl (p, g))) => .rightScan p g
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl g))) => .waitEnd g
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr g))) => .acc g
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _) <;> rfl

private instance instFintypeUIState (n : ℕ) : Fintype (UIState n) :=
  Fintype.ofEquiv _ (uiStateEquiv n).symm

/-- The `(2 * n ^ 2 + 2 * n + 1)`-state 1nfa recognizing the unique-intersection family
`uniqueInterFamily n`. -/
noncomputable def uiNFA (n : ℕ) : OneNFA (Fin 3) :=
  let accS : Finset (UIState n) := Finset.univ.image UIState.acc
  let deltaS : UIState n → Endmarked (Fin 3) → Finset (UIState n) := fun s a ↦
    match s with
    | .acc _ => ∅
    | .init =>
      match a with
      | .left =>
        if h : 0 < n then
          Finset.univ.image fun g : Fin n ↦ UIState.leftScan ⟨0, h⟩ g
        else ∅
      | _ => ∅
    | .leftScan pos g =>
      match a with
      | .sym (0 : Fin 3) =>
        if pos = g then ∅
        else if h : pos.val + 1 < n then {.leftScan ⟨pos.val + 1, h⟩ g}
        else {.waitEnd g}
      | .sym (1 : Fin 3) =>
        if h : pos.val + 1 < n then {.leftScan ⟨pos.val + 1, h⟩ g}
        else {.waitEnd g}
      | _ => ∅
    | .waitEnd g =>
      match a with
      | .sym (2 : Fin 3) =>
        if h : 0 < n then {.rightScan ⟨0, h⟩ g} else ∅
      | _ => ∅
    | .rightScan pos g =>
      match a with
      | .sym (0 : Fin 3) =>
        if pos = g then ∅
        else if h : pos.val + 1 < n then {.rightScan ⟨pos.val + 1, h⟩ g}
        else {.acc g}
      | .sym (1 : Fin 3) =>
        if h : pos.val + 1 < n then {.rightScan ⟨pos.val + 1, h⟩ g}
        else {.acc g}
      | _ => ∅
  OneNFA.ofFintype UIState.init accS ∅ (Finset.disjoint_empty_right _) deltaS

lemma uiNFA_sc (n : ℕ) : (uiNFA n).sc = 2 * n ^ 2 + 2 * n + 1 := by
  rw [uiNFA, OneNFA.sc_ofFintype, Fintype.card_congr (uiStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
  ring

lemma uiNFA_acceptCount (n : ℕ) (a b : Finset (Fin n)) :
    (uiNFA n).acceptCount (subsetToBits a ++ [2] ++ subsetToBits b) = (a ∩ b).card := by
  rw [uiNFA, OneNFA.acceptCount_ofFintype]
  let accS : Finset (UIState n) := Finset.univ.image UIState.acc
  let deltaS : UIState n → Endmarked (Fin 3) → Finset (UIState n) := fun s ch ↦
    match s with
    | .acc _ => ∅
    | .init =>
      match ch with
      | .left =>
        if h : 0 < n then
          Finset.univ.image fun g : Fin n ↦ UIState.leftScan ⟨0, h⟩ g
        else ∅
      | _ => ∅
    | .leftScan pos g =>
      match ch with
      | .sym (0 : Fin 3) =>
        if pos = g then ∅
        else if h : pos.val + 1 < n then {.leftScan ⟨pos.val + 1, h⟩ g}
        else {.waitEnd g}
      | .sym (1 : Fin 3) =>
        if h : pos.val + 1 < n then {.leftScan ⟨pos.val + 1, h⟩ g}
        else {.waitEnd g}
      | _ => ∅
    | .waitEnd g =>
      match ch with
      | .sym (2 : Fin 3) =>
        if h : 0 < n then {.rightScan ⟨0, h⟩ g} else ∅
      | _ => ∅
    | .rightScan pos g =>
      match ch with
      | .sym (0 : Fin 3) =>
        if pos = g then ∅
        else if h : pos.val + 1 < n then {.rightScan ⟨pos.val + 1, h⟩ g}
        else {.acc g}
      | .sym (1 : Fin 3) =>
        if h : pos.val + 1 < n then {.rightScan ⟨pos.val + 1, h⟩ g}
        else {.acc g}
      | _ => ∅
  have hright : ∀ (g : Fin n) (k : ℕ) (hk : k ≤ n) (rest : List (Endmarked (Fin 3))),
      ∀ (hpos : k < n),
      nfaCountFrom accS ∅ deltaS accS (.rightScan ⟨k, hpos⟩ g)
        (((List.finRange n).drop k).map (fun i ↦ Endmarked.sym (if i ∈ b then 1 else 0)) ++ rest) =
      if k ≤ g.val → g ∈ b then 1 else 0 := by
    intro g k hk rest
    obtain ⟨m, hm⟩ : ∃ m, n - k = m := ⟨n - k, rfl⟩
    induction m generalizing k with
    | zero => intro hpos; omega
    | succ m ih =>
      intro hpos
      have hdrop : (List.finRange n).drop k = ⟨k, hpos⟩ :: (List.finRange n).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hpos])]
        simp
      rw [hdrop, List.map_cons, List.cons_append]
      have hnh : (UIState.rightScan ⟨k, hpos⟩ g) ∉ accS := by
        simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro x hx; cases hx
      rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
      by_cases hkb : (⟨k, hpos⟩ : Fin n) ∈ b
      · have hds : deltaS (.rightScan ⟨k, hpos⟩ g) (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ b
            then 1 else 0)) =
            if h : k + 1 < n then {.rightScan ⟨k + 1, h⟩ g} else {.acc g} := by
          simp [deltaS, hkb]
        rw [hds]
        by_cases hlt : k + 1 < n
        · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
          rw [ih (k + 1) (by omega) (by omega) hlt]
          by_cases hkg : k = g.val
          · have hge : g = ⟨k, hpos⟩ := Fin.ext hkg.symm
            subst hge; simp [hkb]
          · have h1 : (k + 1 ≤ g.val) ↔ (k ≤ g.val) := by omega
            simp [h1]
        · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
          have hacc : UIState.acc g ∈ accS := Finset.mem_image_of_mem _ (Finset.mem_univ g)
          rw [nfaCountFrom_of_mem_acc hacc]
          have hglt := g.isLt
          by_cases hle : k ≤ g.val
          · have heq : g = ⟨k, hpos⟩ := Fin.ext (show g.val = k by omega)
            subst heq; simp [hacc, hkb]
          · simp [hacc, hle]
      · have hds : deltaS (.rightScan ⟨k, hpos⟩ g) (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ b
            then 1 else 0)) =
            if (⟨k, hpos⟩ : Fin n) = g then ∅
            else if h : k + 1 < n then {.rightScan ⟨k + 1, h⟩ g} else {.acc g} := by
          simp [deltaS, hkb]
        rw [hds]
        by_cases heq : (⟨k, hpos⟩ : Fin n) = g
        · subst heq
          simp only [↓reduceIte, Finset.sum_empty, hkb, le_refl, true_implies]
        · simp only [heq, ↓reduceIte]
          by_cases hlt : k + 1 < n
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [ih (k + 1) (by omega) (by omega) hlt]
            have hkg : k ≠ g.val := fun h ↦ heq (Fin.ext h)
            have h1 : (k + 1 ≤ g.val) ↔ (k ≤ g.val) := by omega
            simp [h1]
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            have hacc : UIState.acc g ∈ accS := Finset.mem_image_of_mem _ (Finset.mem_univ g)
            rw [nfaCountFrom_of_mem_acc hacc]
            have hglt := g.isLt
            have hnotle : ¬ (k ≤ g.val) := fun h ↦ heq (Fin.ext (show k = g.val by omega))
            simp [hacc, hnotle]
  have hwait : ∀ (g : Fin n),
      nfaCountFrom accS ∅ deltaS accS (.waitEnd g)
        (Endmarked.sym 2 :: ((subsetToBits b).map Endmarked.sym ++ [.right])) =
      if g ∈ b then 1 else 0 := by
    intro g
    have hnh : (UIState.waitEnd g) ∉ accS := by
      simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro x hx; cases hx
    rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
    have hpos : 0 < n := Fin.pos g
    have hds : deltaS (.waitEnd g) (.sym 2) = {.rightScan ⟨0, hpos⟩ g} := by
      simp [deltaS, hpos]
    rw [hds, Finset.sum_singleton]
    have hsub : (subsetToBits b).map Endmarked.sym ++ [.right] =
        ((List.finRange n).drop 0).map (fun i ↦ Endmarked.sym (if i ∈ b then 1 else 0)) ++
          [.right] := by
      simp [subsetToBits]
    rw [hsub, hright g 0 (Nat.zero_le n) [.right] hpos]
    simp
  have hleft : ∀ (g : Fin n) (k : ℕ) (hk : k ≤ n) (hpos : k < n),
      nfaCountFrom accS ∅ deltaS accS (.leftScan ⟨k, hpos⟩ g)
        (((List.finRange n).drop k).map (fun i ↦ Endmarked.sym (if i ∈ a then 1 else 0)) ++
          (Endmarked.sym 2 :: ((subsetToBits b).map Endmarked.sym ++ [.right]))) =
      if (k ≤ g.val → g ∈ a) ∧ g ∈ b then 1 else 0 := by
    intro g k hk
    obtain ⟨m, hm⟩ : ∃ m, n - k = m := ⟨n - k, rfl⟩
    induction m generalizing k with
    | zero => intro hpos; omega
    | succ m ih =>
      intro hpos
      have hdrop : (List.finRange n).drop k = ⟨k, hpos⟩ :: (List.finRange n).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hpos])]
        simp
      rw [hdrop, List.map_cons, List.cons_append]
      have hnh : (UIState.leftScan ⟨k, hpos⟩ g) ∉ accS := by
        simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro x hx; cases hx
      rw [nfaCountFrom_cons_of_not_halt hnh (Finset.notMem_empty _)]
      by_cases hka : (⟨k, hpos⟩ : Fin n) ∈ a
      · have hds : deltaS (.leftScan ⟨k, hpos⟩ g) (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ a
            then 1 else 0)) =
            if h : k + 1 < n then {.leftScan ⟨k + 1, h⟩ g} else {.waitEnd g} := by
          simp [deltaS, hka]
        rw [hds]
        by_cases hlt : k + 1 < n
        · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
          rw [ih (k + 1) (by omega) (by omega) hlt]
          by_cases hkg : k = g.val
          · have hge : g = ⟨k, hpos⟩ := Fin.ext hkg.symm
            subst hge; simp [hka]
          · have h1 : (k + 1 ≤ g.val) ↔ (k ≤ g.val) := by omega
            simp [h1]
        · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
          have hdrop_nil : (List.finRange n).drop (k + 1) = [] :=
            List.drop_eq_nil_iff.mpr (by rw [List.length_finRange]; omega)
          rw [hdrop_nil, List.map_nil, List.nil_append, hwait g]
          have hglt := g.isLt
          by_cases hle : k ≤ g.val
          · have heq : g = ⟨k, hpos⟩ := Fin.ext (show g.val = k by omega)
            subst heq; simp [hka]
          · simp [hle]
      · have hds : deltaS (.leftScan ⟨k, hpos⟩ g) (Endmarked.sym (if (⟨k, hpos⟩ : Fin n) ∈ a
            then 1 else 0)) =
            if (⟨k, hpos⟩ : Fin n) = g then ∅
            else if h : k + 1 < n then {.leftScan ⟨k + 1, h⟩ g} else {.waitEnd g} := by
          simp [deltaS, hka]
        rw [hds]
        by_cases heq : (⟨k, hpos⟩ : Fin n) = g
        · subst heq
          simp only [↓reduceIte, Finset.sum_empty, hka, le_refl, true_implies, false_and]
        · simp only [heq, ↓reduceIte]
          by_cases hlt : k + 1 < n
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            rw [ih (k + 1) (by omega) (by omega) hlt]
            have hkg : k ≠ g.val := fun h ↦ heq (Fin.ext h)
            have h1 : (k + 1 ≤ g.val) ↔ (k ≤ g.val) := by omega
            simp [h1]
          · simp only [hlt, ↓reduceDIte, Finset.sum_singleton]
            have hdrop_nil : (List.finRange n).drop (k + 1) = [] :=
              List.drop_eq_nil_iff.mpr (by rw [List.length_finRange]; omega)
            rw [hdrop_nil, List.map_nil, List.nil_append, hwait g]
            have hglt := g.isLt
            have hnotle : ¬ (k ≤ g.val) := fun h ↦ heq (Fin.ext (show k = g.val by omega))
            simp [hnotle]
  have hend : endmarked (subsetToBits a ++ [2] ++ subsetToBits b) =
      Endmarked.left ::
        (((List.finRange n).drop 0).map (fun i ↦ Endmarked.sym (if i ∈ a then 1 else 0)) ++
          (Endmarked.sym 2 :: ((subsetToBits b).map Endmarked.sym ++ [.right]))) := by
    simp [endmarked_eq_cons, subsetToBits, List.append_assoc]
  rw [hend]
  have hinit_nh : UIState.init ∉ accS := by
    simp only [accS, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx; cases hx
  rw [nfaCountFrom_cons_of_not_halt hinit_nh (Finset.notMem_empty _)]
  by_cases h0 : 0 < n
  · have hds : deltaS .init .left =
        Finset.univ.image fun g : Fin n ↦ UIState.leftScan ⟨0, h0⟩ g := by
      simp [deltaS, h0]
    change ∑ q' ∈ deltaS .init .left, _ = _
    rw [hds]
    rw [Finset.sum_image (by intro x _ y _ h; exact (UIState.leftScan.inj h).2)]
    have hsum : ∑ g : Fin n, nfaCountFrom accS ∅ deltaS accS (.leftScan ⟨0, h0⟩ g)
        (((List.finRange n).drop 0).map (fun i ↦ Endmarked.sym (if i ∈ a then 1 else 0)) ++
          (Endmarked.sym 2 :: ((subsetToBits b).map Endmarked.sym ++ [.right]))) =
        ∑ g : Fin n, if g ∈ a ∩ b then 1 else 0 := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [hleft g 0 (Nat.zero_le n) h0]
      simp [Finset.mem_inter]
    rw [hsum, Finset.sum_boole]
    apply congrArg Finset.card
    ext x; simp [Finset.mem_inter]
  · have hn0 : n = 0 := by omega
    subst hn0
    have hds : deltaS .init .left = ∅ := by simp [deltaS]
    change ∑ q' ∈ deltaS .init .left, _ = _
    rw [hds, Finset.sum_empty, Finset.eq_empty_of_isEmpty a]
    simp

lemma uniqueInterFamily_mem_Class1U : uniqueInterFamily ∈ Class1U (Fin 3) := by
  rw [mem_Class1U_iff_oneNFA]
  refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 1,
    uiNFA, ?_, ?_⟩
  · intro n
    rw [uiNFA_sc]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, le_refl]
  · intro n
    refine ⟨?_, ?_⟩
    · rintro w ⟨a, b, rfl, hcard⟩
      rw [uiNFA_acceptCount, hcard]
    · rintro w ⟨a, b, rfl, hdisj⟩
      rw [uiNFA_acceptCount, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]

/-! ### 3. `coFamily uniqueInterFamily ∉ Class1N (Fin 3)` via Kaibel–Weltge -/

private lemma exists_state_of_acceptCount_pos {Sym : Type*} (M : OneNFA Sym)
    (u v : List Sym) (hpos : 0 < M.acceptCount (u ++ v)) :
    ∃ q : Fin M.numStates,
      (0 < nfaCountFrom M.acc M.rej M.delta M.acc q (v.map Endmarked.sym ++ [.right])) ∧
      (∀ v' : List Sym,
        0 < nfaCountFrom M.acc M.rej M.delta M.acc q (v'.map Endmarked.sym ++ [.right]) →
        0 < M.acceptCount (u ++ v')) := by
  -- Use our reachability factorization from nfaCountFrom_append_eq_sum
  let pre := Endmarked.left :: u.map Endmarked.sym
  let suf := v.map Endmarked.sym ++ [Endmarked.right]
  have hsum : ∀ (cur : Fin M.numStates) (w₁ w₂ : List (Endmarked Sym)),
      0 < nfaCountFrom M.acc M.rej M.delta M.acc cur (w₁ ++ w₂) ↔
      ∃ q : Fin M.numStates,
        (∀ w₃, 0 < nfaCountFrom M.acc M.rej M.delta M.acc q w₃ →
          0 < nfaCountFrom M.acc M.rej M.delta M.acc cur (w₁ ++ w₃)) ∧
        0 < nfaCountFrom M.acc M.rej M.delta M.acc q w₂ := by
    intro cur w₁ w₂
    constructor
    · induction w₁ generalizing cur with
      | nil =>
        intro h
        exact ⟨cur, fun _ hw ↦ hw, h⟩
      | cons a ws ih =>
        intro h
        by_cases hhalt : cur ∈ M.acc ∨ cur ∈ M.rej
        · rcases hhalt with ha | hr
          · refine ⟨cur, fun w₃ _ ↦ ?_, ?_⟩
            · rw [nfaCountFrom_of_mem_acc ha]; simp [ha]
            · rw [nfaCountFrom_of_mem_acc ha]; simp [ha]
          · rw [nfaCountFrom_of_mem_rej hr] at h
            have hna : cur ∉ M.acc := Finset.disjoint_right.mp M.disjoint_acc_rej hr
            simp [hna] at h
        · simp only [List.cons_append] at h
          rw [nfaCountFrom_cons_of_not_halt (fun x ↦ hhalt (Or.inl x))
            (fun x ↦ hhalt (Or.inr x))] at h
          obtain ⟨next, hnext, hpos_next⟩ :=
            Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h)
          rcases ih next (Nat.pos_of_ne_zero hpos_next) with ⟨q, hq_lift, hq_pos⟩
          refine ⟨q, fun w₃ hw₃ ↦ ?_, hq_pos⟩
          simp only [List.cons_append]
          rw [nfaCountFrom_cons_of_not_halt (fun x ↦ hhalt (Or.inl x)) (fun x ↦ hhalt (Or.inr x))]
          exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨next, hnext, hq_lift w₃ hw₃⟩
    · rintro ⟨q, hlift, hq⟩
      exact hlift w₂ hq
  have hend : endmarked (u ++ v) = pre ++ suf := endmarked_append u v
  rw [OneNFA.acceptCount_eq_nfaCountFrom, hend] at hpos
  rcases (hsum M.start pre suf).mp hpos with ⟨q, hlift, hq⟩
  refine ⟨q, hq, fun v' hv' ↦ ?_⟩
  have hend' : endmarked (u ++ v') = pre ++ (v'.map Endmarked.sym ++ [Endmarked.right]) :=
    endmarked_append u v'
  rw [OneNFA.acceptCount_eq_nfaCountFrom, hend']
  exact hlift _ hv'

/-- Every 1nfa solving `(coFamily uniqueInterFamily) n` has at least `(3/2)^n` states
(i.e. `3 ^ n ≤ M.sc * 2 ^ n`). -/
lemma three_pow_le_sc_mul_two_pow_of_solves_co_uniqueInter {n : ℕ} {M : OneNFA (Fin 3)}
    (hsol : M.Solves ((coFamily uniqueInterFamily) n)) :
    3 ^ n ≤ M.sc * 2 ^ n := by
  classical
  let A : Fin M.numStates → Finset (Finset (Fin n)) := fun q ↦
    Finset.univ.filter fun a ↦
      ∃ b : Finset (Fin n),
        0 < nfaCountFrom M.acc M.rej M.delta M.acc q
          ((subsetToBits b).map Endmarked.sym ++ [.right]) ∧
        ∀ v' : List (Fin 3),
          0 < nfaCountFrom M.acc M.rej M.delta M.acc q (v'.map Endmarked.sym ++ [.right]) →
          0 < M.acceptCount ((subsetToBits a ++ [2]) ++ v')
  let B : Fin M.numStates → Finset (Finset (Fin n)) := fun q ↦
    Finset.univ.filter fun b ↦
      0 < nfaCountFrom M.acc M.rej M.delta M.acc q ((subsetToBits b).map Endmarked.sym ++ [.right])
  have havoid : ∀ q ∈ (Finset.univ : Finset (Fin M.numStates)),
      PaperLib.CommunicationComplexity.AvoidsUnitIntersection (A q) (B q) := by
    intro q _ a ha b hb
    rcases (Finset.mem_filter.mp ha).2 with ⟨_, _, hlift⟩
    have hb_pos := (Finset.mem_filter.mp hb).2
    have hacc := hlift (subsetToBits b) hb_pos
    intro hcard1
    have hno : (subsetToBits a ++ [2]) ++ subsetToBits b ∈ ((coFamily uniqueInterFamily) n).no :=
      ⟨a, b, rfl, hcard1⟩
    have hzero := hsol.2 _ hno
    omega
  have hcover : ∀ a b : Finset (Fin n), Disjoint a b →
      ∃ q ∈ (Finset.univ : Finset (Fin M.numStates)), a ∈ A q ∧ b ∈ B q := by
    intro a b hdisj
    have hyes : (subsetToBits a ++ [2]) ++ subsetToBits b ∈ ((coFamily uniqueInterFamily) n).yes :=
      ⟨a, b, rfl, hdisj⟩
    have hpos := hsol.1 _ hyes
    rcases exists_state_of_acceptCount_pos M (subsetToBits a ++ [2]) (subsetToBits b) hpos with
      ⟨q, hqb, hlift⟩
    exact ⟨q, Finset.mem_univ q,
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, b, hqb, hlift⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hqb⟩⟩
  have h := PaperLib.CommunicationComplexity.three_pow_le_card_mul_two_pow_of_cover havoid hcover
  simpa [OneNFA.sc_eq_numStates] using h

private lemma exists_poly_lt_three_div_two_pow (p : Polynomial ℕ) :
    ∃ n : ℕ, p.eval n * 2 ^ n < 3 ^ n := by
  -- Simple upper bound: p.eval n ≤ C * (n + 1)^d, and (n + 1)^d * 2^n < 3^n for large n.
  -- Prove by bounding (3 / 2)^n against any polynomial over ℝ or ℕ.
  -- Over ℕ: for any d, ∃ C, ∀ n, (n + 1)^d * 2^n < ... easier: prove by induction on d that
  -- ∀ C d, ∃ n, C * (n + 1) ^ d * 2 ^ n < 3 ^ n!
  have hpoly_le : ∃ C d : ℕ, ∀ n : ℕ, p.eval n ≤ C * (n + 1) ^ d := by
    let d := p.natDegree
    refine ⟨(Finset.range (d + 1)).sum (fun i ↦ p.coeff i), d, fun n ↦ ?_⟩
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (d + 1), p.coeff i * n ^ i
        ≤ ∑ i ∈ Finset.range (d + 1), p.coeff i * (n + 1) ^ d := by
          refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
          have hlt : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) hlt)
      _ = (∑ i ∈ Finset.range (d + 1), p.coeff i) * (n + 1) ^ d :=
          (Finset.sum_mul _ _ _).symm
  have hgrow : ∀ (d C : ℕ), ∃ n : ℕ, C * (n + 1) ^ d * 2 ^ n < 3 ^ n := by
    intro d
    induction d with
    | zero =>
      intro C
      -- Need C * 2^n < 3^n; pick n = 3 * C + 1, wait: (3/2)^n ≥ 1 + n/2, so 3^n > C * 2^n
      have hlin : ∀ m : ℕ, (m + 2) * 2 ^ m ≤ 2 * 3 ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ihm =>
          have h1 : (m + 3) * 2 ^ (m + 1) = 2 * (m + 2) * 2 ^ m + 2 * 2 ^ m := by ring
          have h2 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by omega) m
          have h3 : 2 * 3 ^ (m + 1) = 3 * (2 * 3 ^ m) := by ring
          nlinarith
      refine ⟨2 * C, ?_⟩
      have := hlin (2 * C)
      have hpos : 0 < 2 ^ (2 * C) := pow_pos (by norm_num) _
      nlinarith
    | succ d _ =>
      intro C
      have hpow2 : ∀ (e : ℕ) (K : ℕ), ∃ k : ℕ, K * (2 * k + 1) ^ e < 2 ^ k := by
        intro e
        induction e with
        | zero =>
          intro K
          refine ⟨K, ?_⟩
          simp only [pow_zero, mul_one]
          exact Nat.lt_two_pow_self
        | succ e ihe =>
          intro K
          obtain ⟨m, hm⟩ := ihe (K * 2 ^ (e + 2))
          refine ⟨2 * m, ?_⟩
          have hlin : 2 * m + 1 ≤ 2 ^ (m + 1) := by
            clear hm
            induction m with
            | zero => norm_num
            | succ t iht =>
              have h1 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := pow_succ' 2 (t + 1)
              have h2 : 2 ≤ 2 ^ (t + 1) := by
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ t + 1 by omega)
                simpa using this
              omega
          have hstep1 : 2 * (2 * m) + 1 ≤ 2 * (2 * m + 1) := by omega
          have hstep2 : (2 * (2 * m) + 1) ^ (e + 1) ≤ (2 * (2 * m + 1)) ^ (e + 1) :=
            Nat.pow_le_pow_left hstep1 _
          have hstep3 : (2 * (2 * m + 1)) ^ (e + 1) =
              2 ^ (e + 1) * (2 * m + 1) ^ e * (2 * m + 1) := by
            rw [mul_pow, pow_succ]
            ring
          have hstep4 : K * (2 * (2 * m) + 1) ^ (e + 1) ≤
              (K * 2 ^ (e + 2)) * (2 * m + 1) ^ e * 2 ^ m := by
            calc K * (2 * (2 * m) + 1) ^ (e + 1)
                ≤ K * (2 ^ (e + 1) * (2 * m + 1) ^ e * (2 * m + 1)) := by
                  rw [← hstep3]; exact Nat.mul_le_mul_left K hstep2
              _ ≤ K * (2 ^ (e + 1) * (2 * m + 1) ^ e * 2 ^ (m + 1)) := by
                  refine Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ hlin)
              _ = (K * 2 ^ (e + 2)) * (2 * m + 1) ^ e * 2 ^ m := by ring
          have hstep5 : (K * 2 ^ (e + 2)) * (2 * m + 1) ^ e * 2 ^ m < 2 ^ m * 2 ^ m :=
            Nat.mul_lt_mul_of_pos_right hm (pow_pos (by norm_num) m)
          have hstep6 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
          omega
      obtain ⟨k, hk⟩ := hpow2 (d + 1) C
      refine ⟨2 * k, ?_⟩
      have h1 : C * (2 * k + 1) ^ (d + 1) * 4 ^ k < 2 ^ k * 4 ^ k :=
        Nat.mul_lt_mul_of_pos_right hk (pow_pos (by norm_num) k)
      have h2 : 2 ^ k * 4 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
      have h3 : 8 ^ k ≤ 9 ^ k := Nat.pow_le_pow_left (by omega) k
      have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
      have h5 : 9 ^ k = 3 ^ (2 * k) := by rw [pow_mul]; norm_num
      calc C * (2 * k + 1) ^ (d + 1) * 2 ^ (2 * k)
          = C * (2 * k + 1) ^ (d + 1) * 4 ^ k := by rw [h4]
        _ < 2 ^ k * 4 ^ k := h1
        _ = 8 ^ k := h2
        _ ≤ 9 ^ k := h3
        _ = 3 ^ (2 * k) := h5
  rcases hpoly_le with ⟨C, d, hCd⟩
  obtain ⟨n, hn⟩ := hgrow d C
  exact ⟨n, lt_of_le_of_lt (Nat.mul_le_mul_right _ (hCd n)) hn⟩

/-- **Theorem 4.4 (`counting-nfa-2023-web-posting-ver01.tex:933`)**: `co-1U ⊈ 1N`. -/
theorem theorem_4_4_separate_co_oneu :
    ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym),
      ¬ (coClass (Class1U Sym) ⊆ Class1N Sym) := by
  refine ⟨Fin 3, inferInstance, inferInstance, fun hsub ↦ ?_⟩
  have hmem : coFamily uniqueInterFamily ∈ Class1N (Fin 3) :=
    hsub uniqueInterFamily_mem_Class1U
  rw [mem_Class1N_iff_oneNFA] at hmem
  rcases hmem with ⟨p, M, hsc, hsol⟩
  obtain ⟨n, hn⟩ := exists_poly_lt_three_div_two_pow p
  have hlow := three_pow_le_sc_mul_two_pow_of_solves_co_uniqueInter (hsol n)
  have hup := Nat.mul_le_mul_right (2 ^ n) (hsc n)
  omega

/-- Immediate consequence of Theorem 4.4: `1D ≠ 1N` (since `1D = co-1D ⊆ co-1U` and
`co-1U ⊈ 1N`). -/
theorem oneD_ne_oneN :
    ∃ (Sym : Type) (_ : Fintype Sym) (_ : Nonempty Sym), Class1D Sym ≠ Class1N Sym := by
  rcases theorem_4_4_separate_co_oneu with ⟨Sym, hF, hN, hnot⟩
  refine ⟨Sym, hF, hN, fun heq ↦ hnot ?_⟩
  intro L hL
  -- If 1D = 1N, wait: we need co-1U ⊆ 1N; for 1D = 1N, use 1U ⊆ 1N and co-1U ⊆ co-1N = co-1D = 1D =
  -- 1N!
  have h1 : L ∈ coClass (Class1N Sym) := by
    have : coFamily L ∈ Class1U Sym := hL
    exact Class1U_subset_Class1N this
  rw [← heq, ← Class1D_eq_coClass_Class1D, heq] at h1
  exact h1

/-! ### 4. Formalization Note: the paper's `co-L_U` witness (line 939) lies in `1D` -/

/-- The modular-sum 1dfa showing that the paper's `co-L_U` promise family (lines 939–941), whose
yes-instances have equal blocks in `B_n(n, n)` and whose no-instances differ in a unique block,
is solved by a `2(n+1) + 2`-state 1dfa (comparing total `1`-counts modulo `n + 1`). -/
noncomputable def modSumOneDFA (m : ℕ) (hm : 0 < m) : OneNFA (Fin 3) :=
  -- States: Fin m (phase 1) ⊕ Fin m (phase 2) ⊕ Bool (halting: true = acc, false = rej)
  let Q := Fin m ⊕ Fin m ⊕ Bool
  let deltaS : Q → Endmarked (Fin 3) → Finset Q := fun s a ↦
    match s with
    | Sum.inr (Sum.inr _) => ∅
    | Sum.inl r =>
      match a with
      | .left => {Sum.inl r}
      | .sym (0 : Fin 3) => {Sum.inl r}
      | .sym (1 : Fin 3) => {Sum.inl ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩}
      | .sym (2 : Fin 3) => {Sum.inr (Sum.inl r)}
      | .right => {Sum.inr (Sum.inr false)}
    | Sum.inr (Sum.inl r) =>
      match a with
      | .sym (0 : Fin 3) => {Sum.inr (Sum.inl r)}
      | .sym (1 : Fin 3) => {Sum.inr (Sum.inl ⟨(r.val + m - 1) % m, Nat.mod_lt _ hm⟩)}
      | .right => {Sum.inr (Sum.inr (decide (r.val = 0)))}
      | _ => {Sum.inr (Sum.inr false)}
  OneNFA.ofFintype (Sum.inl ⟨0, hm⟩)
    {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)}
    (by simp)
    deltaS

/-- Count of occurrences of symbol `1 : Fin 3` in a string `w : List (Fin 3)`. -/
def countOnes (w : List (Fin 3)) : ℕ := w.count 1

/-- Formalization note witness for Theorem 4.4 (lines 939–941): any promise problem where
yes-instances `u # v` satisfy `countOnes u = countOnes v` and no-instances `u # v` satisfy
`0 < |countOnes u - countOnes v| < m` (in particular `co-L_U` with `m = n + 1` where blocks
lie in `[0, n]`) is solved by the `(2m + 2)`-state 1dfa `modSumOneDFA m`. -/
theorem modSumOneDFA_solves_uniqueBlockDiff (m : ℕ) (hm : 0 < m)
    (Q : Cslib.Complexity.PromiseProblem (List (Fin 3)))
    (hyes : ∀ w ∈ Q.yes, ∃ u v : List (Fin 3),
      2 ∉ u ∧ 2 ∉ v ∧ w = u ++ [2] ++ v ∧ countOnes u = countOnes v)
    (hno : ∀ w ∈ Q.no, ∃ u v : List (Fin 3),
      2 ∉ u ∧ 2 ∉ v ∧ w = u ++ [2] ++ v ∧
      countOnes u ≠ countOnes v ∧
      Int.natAbs ((countOnes u : ℤ) - (countOnes v : ℤ)) < m) :
    (modSumOneDFA m hm).SolvesDet Q := by
  -- Deterministic + exact residue tracking
  let QT := Fin m ⊕ Fin m ⊕ Bool
  let deltaS : QT → Endmarked (Fin 3) → Finset QT := fun s a ↦
    match s with
    | Sum.inr (Sum.inr _) => ∅
    | Sum.inl r =>
      match a with
      | .left => {Sum.inl r}
      | .sym (0 : Fin 3) => {Sum.inl r}
      | .sym (1 : Fin 3) => {Sum.inl ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩}
      | .sym (2 : Fin 3) => {Sum.inr (Sum.inl r)}
      | .right => {Sum.inr (Sum.inr false)}
    | Sum.inr (Sum.inl r) =>
      match a with
      | .sym (0 : Fin 3) => {Sum.inr (Sum.inl r)}
      | .sym (1 : Fin 3) => {Sum.inr (Sum.inl ⟨(r.val + m - 1) % m, Nat.mod_lt _ hm⟩)}
      | .right => {Sum.inr (Sum.inr (decide (r.val = 0)))}
      | _ => {Sum.inr (Sum.inr false)}
  have hdet : (modSumOneDFA m hm).IsOneDFA := by
    intro q hqa hqr a
    refine OneNFA.card_delta_ofFintype_eq (Sum.inl ⟨0, hm⟩)
      {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} (by simp) deltaS 1 ?_ q hqa hqr a
    intro s hsa hsr a'
    rcases s with r | (r | b)
    · cases a' with
      | left => simp [deltaS]
      | right => simp [deltaS]
      | sym c => fin_cases c <;> simp [deltaS]
    · cases a' with
      | left => simp [deltaS]
      | right => simp [deltaS]
      | sym c => fin_cases c <;> simp [deltaS]
    · cases b
      · exact absurd rfl (Finset.mem_singleton.not.mp hsr)
      · exact absurd rfl (Finset.mem_singleton.not.mp hsa)
  have hphase2 : ∀ (v : List (Fin 3)) (h2 : (2 : Fin 3) ∉ v) (r : Fin m) (b : Bool),
      nfaCountFrom {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} deltaS
        {Sum.inr (Sum.inr b)} (Sum.inr (Sum.inl r)) (v.map Endmarked.sym ++ [.right]) =
      if decide ((r.val + m - countOnes v % m) % m = 0) = b then 1 else 0 := by
    intro v
    induction v with
    | nil =>
      intro _ r b
      have hnh1 : (Sum.inr (Sum.inl r) : QT) ∉ ({Sum.inr (Sum.inr true)} : Finset QT) := by simp
      have hnh2 : (Sum.inr (Sum.inl r) : QT) ∉ ({Sum.inr (Sum.inr false)} : Finset QT) := by simp
      simp only [List.map_nil, List.nil_append]
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      have hds : deltaS (Sum.inr (Sum.inl r)) .right = {Sum.inr (Sum.inr (decide (r.val = 0)))} :=
        rfl
      rw [hds, Finset.sum_singleton, nfaCountFrom_nil_eq]
      have hmod0 : (r.val + m - countOnes [] % m) % m = r.val := by
        simp [countOnes, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      rw [hmod0]
      cases b <;> cases decide (r.val = 0) <;> simp
    | cons c cs ih =>
      intro h2 r b
      have hc2 : c ≠ 2 := fun h ↦ h2 (by simp [h])
      have hcs2 : (2 : Fin 3) ∉ cs := fun h ↦ h2 (by simp [h])
      simp only [List.map_cons, List.cons_append]
      have hnh1 : (Sum.inr (Sum.inl r) : QT) ∉ ({Sum.inr (Sum.inr true)} : Finset QT) := by simp
      have hnh2 : (Sum.inr (Sum.inl r) : QT) ∉ ({Sum.inr (Sum.inr false)} : Finset QT) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      rcases c with ⟨cv, hcv⟩
      match cv, hcv with
      | 0, hcv' =>
        have h0 : (⟨0, hcv'⟩ : Fin 3) = 0 := rfl
        rw [h0]
        have hds : deltaS (Sum.inr (Sum.inl r)) (.sym 0) = {Sum.inr (Sum.inl r)} := rfl
        have hco : countOnes ((0 : Fin 3) :: cs) = countOnes cs := by simp [countOnes]
        rw [hds, Finset.sum_singleton, ih hcs2 r b, hco]
      | 1, hcv' =>
        have h1 : (⟨1, hcv'⟩ : Fin 3) = 1 := rfl
        rw [h1]
        have hds : deltaS (Sum.inr (Sum.inl r)) (.sym 1) =
            {Sum.inr (Sum.inl ⟨(r.val + m - 1) % m, Nat.mod_lt _ hm⟩)} := rfl
        rw [hds, Finset.sum_singleton, ih hcs2 _ b]
        have hstep : (((r.val + m - 1) % m + m - countOnes cs % m) % m) =
            ((r.val + m - countOnes ((1 : Fin 3) :: cs) % m) % m) := by
          have hco : countOnes ((1 : Fin 3) :: cs) = countOnes cs + 1 := by
            simp [countOnes]
          rw [hco]
          have hlt1 : countOnes cs % m < m := Nat.mod_lt _ hm
          have hr : r.val < m := r.isLt
          have hstep1 : (r.val + m - 1) % m = if r.val = 0 then m - 1 else r.val - 1 := by
            split_ifs with hr0
            · rw [hr0]; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)]
            · have heq : r.val + m - 1 = m + (r.val - 1) := by omega
              rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          have hstep2 : (countOnes cs + 1) % m =
              if countOnes cs % m + 1 < m then countOnes cs % m + 1 else 0 := by
            by_cases hm1 : m = 1
            · subst hm1; simp only [Nat.mod_one, zero_add, lt_self_iff_false, ↓reduceIte]
            · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · have heq : countOnes cs % m + 1 = m := by omega
                rw [heq, Nat.mod_self]
          rw [hstep1, hstep2]
          by_cases hr0 : r.val = 0 <;> by_cases hc : countOnes cs % m + 1 < m
          · simp only [hr0, hc, ↓reduceIte]
            have heq : m - 1 + m - countOnes cs % m =
                m + (0 + m - (countOnes cs % m + 1)) := by omega
            rw [heq, Nat.add_mod_left]
          · simp only [hr0, hc, ↓reduceIte]
            have hcm : countOnes cs % m = m - 1 := by omega
            rw [hcm]
            have heq1 : m - 1 + m - (m - 1) = m := by omega
            have heq2 : 0 + m - 0 = m := by omega
            rw [heq1, heq2]
          · simp only [hr0, hc, ↓reduceIte]
            congr 1; omega
          · simp only [hr0, hc, ↓reduceIte]
            have hcm : countOnes cs % m = m - 1 := by omega
            rw [hcm]
            have heq1 : r.val - 1 + m - (m - 1) = r.val := by omega
            have heq2 : r.val + m - 0 = r.val + m := by omega
            rw [heq1, heq2, Nat.add_mod_right]
        rw [hstep]
      | 2, _ => exact absurd rfl hc2
  have hphase1 : ∀ (target : Finset QT) (u : List (Fin 3)) (h2 : (2 : Fin 3) ∉ u) (r : Fin m)
      (rest : List (Endmarked (Fin 3))),
      nfaCountFrom {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} deltaS
        target (Sum.inl r) (u.map Endmarked.sym ++ rest) =
      nfaCountFrom {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} deltaS
        target (Sum.inl ⟨(r.val + countOnes u) % m, Nat.mod_lt _ hm⟩) rest := by
    intro target u
    induction u with
    | nil =>
      intro _ r rest
      simp [countOnes, Nat.mod_eq_of_lt r.isLt]
    | cons c cs ih =>
      intro h2 r rest
      have hc2 : c ≠ 2 := fun h ↦ h2 (by simp [h])
      have hcs2 : (2 : Fin 3) ∉ cs := fun h ↦ h2 (by simp [h])
      simp only [List.map_cons, List.cons_append]
      have hnh1 : (Sum.inl r : QT) ∉ ({Sum.inr (Sum.inr true)} : Finset QT) := by simp
      have hnh2 : (Sum.inl r : QT) ∉ ({Sum.inr (Sum.inr false)} : Finset QT) := by simp
      rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
      rcases c with ⟨cv, hcv⟩
      match cv, hcv with
      | 0, hcv' =>
        have h0 : (⟨0, hcv'⟩ : Fin 3) = 0 := rfl
        rw [h0]
        have hds : deltaS (Sum.inl r) (.sym 0) = {Sum.inl r} := rfl
        have hco : countOnes ((0 : Fin 3) :: cs) = countOnes cs := by simp [countOnes]
        rw [hds, Finset.sum_singleton, ih hcs2 r rest, hco]
      | 1, hcv' =>
        have h1 : (⟨1, hcv'⟩ : Fin 3) = 1 := rfl
        rw [h1]
        have hds : deltaS (Sum.inl r) (.sym 1) =
            {Sum.inl ⟨(r.val + 1) % m, Nat.mod_lt _ hm⟩} := rfl
        rw [hds, Finset.sum_singleton, ih hcs2 _ rest]
        have hco : countOnes ((1 : Fin 3) :: cs) = countOnes cs + 1 := by simp [countOnes]
        rw [hco]
        congr 1; apply congrArg Sum.inl; apply Fin.ext
        dsimp only
        rw [Nat.mod_add_mod]
        congr 1; ring
      | 2, _ => exact absurd rfl hc2
  have hrun : ∀ (u v : List (Fin 3)) (h2u : (2 : Fin 3) ∉ u) (h2v : (2 : Fin 3) ∉ v) (b : Bool),
      nfaCountFrom {Sum.inr (Sum.inr true)} {Sum.inr (Sum.inr false)} deltaS
        {Sum.inr (Sum.inr b)} (Sum.inl ⟨0, hm⟩) (endmarked (u ++ [2] ++ v)) =
      if decide ((countOnes u % m + m - countOnes v % m) % m = 0) = b then 1 else 0 := by
    intro u v h2u h2v b
    have hend : endmarked (u ++ [2] ++ v) =
        Endmarked.left ::
          (u.map Endmarked.sym ++ (Endmarked.sym 2 :: (v.map Endmarked.sym ++ [.right]))) := by
      simp [endmarked_eq_cons, List.map_append, List.append_assoc]
    rw [hend]
    have hnh1 : (Sum.inl ⟨0, hm⟩ : QT) ∉ ({Sum.inr (Sum.inr true)} : Finset QT) := by simp
    have hnh2 : (Sum.inl ⟨0, hm⟩ : QT) ∉ ({Sum.inr (Sum.inr false)} : Finset QT) := by simp
    rw [nfaCountFrom_cons_of_not_halt hnh1 hnh2]
    have hds0 : deltaS (Sum.inl ⟨0, hm⟩) .left = {Sum.inl ⟨0, hm⟩} := rfl
    rw [hds0, Finset.sum_singleton]
    rw [hphase1 {Sum.inr (Sum.inr b)} u h2u ⟨0, hm⟩]
    simp only [zero_add]
    have hnh1' : (Sum.inl ⟨countOnes u % m, Nat.mod_lt _ hm⟩ : QT) ∉
        ({Sum.inr (Sum.inr true)} : Finset QT) := by simp
    have hnh2' : (Sum.inl ⟨countOnes u % m, Nat.mod_lt _ hm⟩ : QT) ∉
        ({Sum.inr (Sum.inr false)} : Finset QT) := by simp
    rw [nfaCountFrom_cons_of_not_halt hnh1' hnh2']
    have hds2 : deltaS (Sum.inl ⟨countOnes u % m, Nat.mod_lt _ hm⟩) (.sym 2) =
        {Sum.inr (Sum.inl ⟨countOnes u % m, Nat.mod_lt _ hm⟩)} := rfl
    rw [hds2, Finset.sum_singleton]
    exact hphase2 v h2v ⟨countOnes u % m, Nat.mod_lt _ hm⟩ b
  refine ⟨hdet, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rcases hyes w hw with ⟨u, v, h2u, h2v, rfl, hcnt⟩
    rw [modSumOneDFA, OneNFA.acceptCount_ofFintype, hrun u v h2u h2v true, hcnt]
    simp
  · rcases hno w hw with ⟨u, v, h2u, h2v, rfl, hne, hdiff⟩
    rw [modSumOneDFA, OneNFA.rejectCount_ofFintype, hrun u v h2u h2v false]
    have hneq_mod : countOnes u % m ≠ countOnes v % m := by
      intro hmod
      have hsub_dvd : (m : ℤ) ∣ ((countOnes u : ℤ) - (countOnes v : ℤ)) :=
        ⟨(countOnes u / m : ℕ) - (countOnes v / m : ℕ), by
          have ha : (m : ℤ) * (countOnes u / m : ℕ) + (countOnes u % m : ℕ) = countOnes u := by
            exact_mod_cast Nat.div_add_mod (countOnes u) m
          have hb : (m : ℤ) * (countOnes v / m : ℕ) + (countOnes v % m : ℕ) = countOnes v := by
            exact_mod_cast Nat.div_add_mod (countOnes v) m
          rw [hmod] at ha
          rw [mul_sub]; linarith⟩
      have hdvd_nat : m ∣ Int.natAbs ((countOnes u : ℤ) - (countOnes v : ℤ)) :=
        Int.natCast_dvd.mp hsub_dvd
      have hpos_abs : 0 < Int.natAbs ((countOnes u : ℤ) - (countOnes v : ℤ)) := by
        have : (countOnes u : ℤ) - (countOnes v : ℤ) ≠ 0 := by omega
        exact Int.natAbs_pos.mpr this
      have hle := Nat.le_of_dvd hpos_abs hdvd_nat
      omega
    have hnz : (countOnes u % m + m - countOnes v % m) % m ≠ 0 := by
      have hu : countOnes u % m < m := Nat.mod_lt _ hm
      have hv : countOnes v % m < m := Nat.mod_lt _ hm
      intro h0
      by_cases hle : countOnes v % m ≤ countOnes u % m
      · have hval : countOnes u % m + m - countOnes v % m =
        m + (countOnes u % m - countOnes v % m) := by
          omega
        rw [hval, Nat.add_mod_left] at h0
        have : countOnes u % m - countOnes v % m = 0 := by
          rwa [Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · have hval : countOnes u % m + m - countOnes v % m < m := by omega
        rw [Nat.mod_eq_of_lt hval] at h0
        omega
    simp [hnz]

end Papers.arxiv_2310_18965
