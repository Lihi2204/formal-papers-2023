module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.MvpOutcome
public import PaperLib.Combinatorics.ParkingFunction.Excess
public import Papers.arxiv_2309_11788.Defs
public import Papers.arxiv_2309_11788.BoundsEnumeration
public import Papers.arxiv_2309_11788.NonCrossing

import Papers.arxiv_2309_11788.Subgraphs
import Papers.arxiv_2309_11788.NonCrossingBijection
import Mathlib.Tactic.FinCases

/-!
# Split Permutation Shift Map `psiNearDec` and Forward Validity

This module formalizes the piecewise shift map `psiNearDec` from Section 6 of Selig and Zhu:

* the piecewise shift map `psiNearDec` sending valid `1`-subgraphs of `Combinatorics.decPerm n`
  to valid `1`-subgraphs of `splitLeftTwoPerm n` (`n ≥ 3`);
* the shifted-block simulation lemmas and the forward validity theorem
  `psiNearDec_mem_validOneSubgraphs`;
* the concrete `n = 8` example together with the observation that the
  resulting parking function is not a Motzkin parking function (`prefCount p 1 = 3`).

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 6 (definition of `\Psi`, forward direction of
  `\label{thm:neardec_Motzkin}`, and the non-Motzkin parking function remark).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788
/-! ### The piecewise shift map `psiNearDec` -/

/-- The bijection `Ψ` mapping valid `1`-subgraphs of `Combinatorics.decPerm n` to valid
`1`-subgraphs of `splitLeftTwoPerm n _` (`n ≥ 3`): fixes subgraphs omitting `(n - 2, n - 1)`,
replaces `(n - 2, n - 1)` by `(n - 3, n - 2), (n - 3, n - 1)` when `n - 3` has no left-neighbor,
and when `(i, n - 3)` is present replaces `(i, n - 3), (n - 2, n - 1)` by `(i, n - 2), (i, n - 1)`
while shifting all nested edges between `i` and `n - 3` right by `1`. -/
def psiNearDec {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  let u : Fin n := ⟨n - 3, by omega⟩
  let v : Fin n := ⟨n - 2, by omega⟩
  let w : Fin n := ⟨n - 1, by omega⟩
  let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i, u) ∈ S
  if (v, w) ∉ S then S
  else if hL : L.Nonempty then
    let i := L.min' hL
    let S_i := S.filter fun e : Fin n × Fin n ↦ i < e.1 ∧ e.2 < u
    let S'_i := S_i.image fun e : Fin n × Fin n ↦
      if h : e.1.1 + 1 < n ∧ e.2.1 + 1 < n then (⟨e.1.1 + 1, h.1⟩, ⟨e.2.1 + 1, h.2⟩) else e
    ((S \ (S_i ∪ {(i, u), (v, w)})) ∪ S'_i) ∪ {(i, v), (i, w)}
  else (S.erase (v, w)) ∪ {(u, v), (u, w)}

/-- Definitional unfolding of `psiNearDec`. -/
theorem psiNearDec_def {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n × Fin n)) :
    psiNearDec hn S =
      let u : Fin n := ⟨n - 3, by omega⟩
      let v : Fin n := ⟨n - 2, by omega⟩
      let w : Fin n := ⟨n - 1, by omega⟩
      let L : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i, u) ∈ S
      if (v, w) ∉ S then S
      else if hL : L.Nonempty then
        let i := L.min' hL
        let S_i := S.filter fun e : Fin n × Fin n ↦ i < e.1 ∧ e.2 < u
        let S'_i := S_i.image fun e : Fin n × Fin n ↦
          if h : e.1.1 + 1 < n ∧ e.2.1 + 1 < n then (⟨e.1.1 + 1, h.1⟩, ⟨e.2.1 + 1, h.2⟩) else e
        ((S \ (S_i ∪ {(i, u), (v, w)})) ∪ S'_i) ∪ {(i, v), (i, w)}
      else (S.erase (v, w)) ∪ {(u, v), (u, w)} := by
  rfl

/-- Case 1 of `psiNearDec`: if `(n - 2, n - 1) ∉ S`, then `psiNearDec hn S = S`. -/
theorem psiNearDec_of_not_mem {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hvw : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ S) :
    psiNearDec hn S = S := by
  rw [psiNearDec_def]
  dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hvw h]

/-- Case 2 of `psiNearDec`: if `(n - 2, n - 1) ∈ S` and no edge ends at `n - 3`, then
`psiNearDec hn S = (S.erase (v, w)) ∪ {(u, v), (u, w)}`. -/
theorem psiNearDec_of_isolated {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hvw : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ S)
    (hiso : ∀ i : Fin n, (i, ⟨n - 3, by omega⟩) ∉ S) :
    psiNearDec hn S =
      (S.erase (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)) ∪
        {(⟨n - 3, by omega⟩, ⟨n - 2, by omega⟩), (⟨n - 3, by omega⟩, ⟨n - 1, by omega⟩)} := by
  rw [psiNearDec_def]
  dsimp only
  have hnot : ¬ (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ S := not_not.mpr hvw
  have hemp : ¬ (Finset.univ.filter fun i : Fin n ↦ (i, ⟨n - 3, by omega⟩) ∈ S).Nonempty := by
    rintro ⟨i, hi⟩
    exact hiso i (Finset.mem_filter.mp hi).2
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, dite_eq_right hemp]

/-- Case 3 of `psiNearDec`: if `S` is a `1`-subgraph of `Combinatorics.decPerm n` containing
`(n - 2, n - 1)` and `(i, n - 3)`, then `psiNearDec hn S` shifts `S_i` right by `1` and replaces
`(i, n - 3), (n - 2, n - 1)` with `(i, n - 2), (i, n - 1)`. -/
theorem psiNearDec_of_mem_left {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsOneSubgraph (Combinatorics.decPerm n) S)
    (hvw : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ S)
    {i : Fin n} (hiu : (i, ⟨n - 3, by omega⟩) ∈ S) :
    psiNearDec hn S =
      ((S \ ((S.filter fun e : Fin n × Fin n ↦ i < e.1 ∧ e.2 < ⟨n - 3, by omega⟩) ∪
        {(i, ⟨n - 3, by omega⟩), (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩)})) ∪
        ((S.filter fun e : Fin n × Fin n ↦ i < e.1 ∧ e.2 < ⟨n - 3, by omega⟩).image
          fun e : Fin n × Fin n ↦
            if h : e.1.1 + 1 < n ∧ e.2.1 + 1 < n then
              (⟨e.1.1 + 1, h.1⟩, ⟨e.2.1 + 1, h.2⟩)
            else e)) ∪
        {(i, ⟨n - 2, by omega⟩), (i, ⟨n - 1, by omega⟩)} := by
  rw [psiNearDec_def]
  dsimp only
  have hnot : ¬ (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∉ S := not_not.mpr hvw
  have hL : (Finset.univ.filter fun j : Fin n ↦ (j, ⟨n - 3, by omega⟩) ∈ S).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiu⟩⟩
  have hmin : (Finset.univ.filter fun j : Fin n ↦ (j, ⟨n - 3, by omega⟩) ∈ S).min' hL = i := by
    have hm := (Finset.mem_filter.mp (Finset.min'_mem _ hL)).2
    exact hS.eq_of_mem hm hiu
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, dite_eq_left hL, hmin]

/-! ### Structural relations between `splitLeftTwoPerm` and `Combinatorics.decPerm` -/

/-- `splitLeftTwoPerm n` equals swapping spots `0` and `1` composed with `decPerm n`. -/
theorem splitLeftTwoPerm_eq_swap_mul_decPerm (n : ℕ) (hn : 3 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    splitLeftTwoPerm n (by omega) = Equiv.swap (0 : Fin n) 1 * Combinatorics.decPerm n := by
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  ext k; simp only [Equiv.Perm.mul_apply]
  by_cases hk : k.1 < n - 2
  · rw [splitLeftTwoPerm_apply_of_lt (by omega) hk]
    have hd : (Combinatorics.decPerm n k).1 = n - 1 - k.1 := Combinatorics.decPerm_apply k
    have h0 : Combinatorics.decPerm n k ≠ 0 := Fin.ext_iff.not.mpr (by rw [hd]; simp; omega)
    have h1 : Combinatorics.decPerm n k ≠ 1 := Fin.ext_iff.not.mpr (by rw [hd, h1v]; omega)
    rw [Equiv.swap_apply_of_ne_of_ne h0 h1, hd]
  · have hk_ge : n - 2 ≤ k.1 := le_of_not_gt hk
    rw [splitLeftTwoPerm_apply_of_ge (by omega) hk_ge]
    have := k.2
    rcases (by omega : k.1 = n - 2 ∨ k.1 = n - 1) with h2 | h1
    · have hdc : Combinatorics.decPerm n k = 1 :=
        Fin.ext (by rw [Combinatorics.decPerm_apply, h1v]; omega)
      rw [hdc, Equiv.swap_apply_right, Fin.val_zero, h2]; omega
    · have hdc : Combinatorics.decPerm n k = 0 :=
        Fin.ext (by rw [Combinatorics.decPerm_apply, Fin.val_zero]; omega)
      rw [hdc, Equiv.swap_apply_left, h1v, h1]; omega

/-- Preferences under `splitLeftTwoPerm n` agree with `decPerm n` after swapping cars `0` and
`1`. -/
theorem subToPF_splitLeftTwoPerm_eq (n : ℕ) (hn : 3 ≤ n)
    (S : Finset (Fin n × Fin n)) :
    have : NeZero n := ⟨by omega⟩
    subToPF (splitLeftTwoPerm n (by omega)) S =
      subToPF (Combinatorics.decPerm n) S ∘ Equiv.swap (0 : Fin n) 1 := by
  have : NeZero n := ⟨by omega⟩
  funext c; rw [Function.comp_apply, subToPF_def, subToPF_def]
  have hsymm : (splitLeftTwoPerm n (by omega)).symm c =
      (Combinatorics.decPerm n).symm (Equiv.swap (0 : Fin n) 1 c) := by
    rw [Equiv.symm_apply_eq, splitLeftTwoPerm_eq_swap_mul_decPerm n hn]; simp [decPerm_decPerm]
  dsimp only; rw [hsymm]

/-- `splitLeftTwoPerm n` maps spot `n - 2` to car `0`. -/
theorem splitLeftTwoPerm_apply_v {n : ℕ} (hn : 3 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    splitLeftTwoPerm n (by omega) ⟨n - 2, by omega⟩ = 0 := by
  have : NeZero n := ⟨by omega⟩
  refine Fin.ext ((splitLeftTwoPerm_apply_of_ge (by omega) le_rfl).trans ?_); simp

/-- `splitLeftTwoPerm n` maps spot `n - 1` to car `1`. -/
theorem splitLeftTwoPerm_apply_w {n : ℕ} (hn : 3 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    splitLeftTwoPerm n (by omega) ⟨n - 1, by omega⟩ = 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  refine Fin.ext ((splitLeftTwoPerm_apply_of_ge (by omega) (by dsimp; omega)).trans ?_)
  rw [h1v]; dsimp; omega

/-- For cars `c ≥ 2`, `(splitLeftTwoPerm n).symm c` is spot `n - 1 - c`. -/
theorem splitLeftTwoPerm_symm_of_two_le {n : ℕ} (hn : 3 ≤ n) {c : Fin n}
    (hc : 2 ≤ c.1) :
    (splitLeftTwoPerm n (by omega)).symm c = ⟨n - 1 - c.1, by omega⟩ := by
  apply (splitLeftTwoPerm n (by omega)).symm_apply_eq.mpr
  refine Fin.ext (Eq.symm ((splitLeftTwoPerm_apply_of_lt (by omega) (by dsimp; omega)).trans ?_))
  have := c.2; dsimp; omega

/-! ### Prefix helpers, two-step prefix, and shifted-block simulation -/

/-- Congruence of `mvpParkPrefix` along an equality of prefix lengths. -/
theorem mvpParkPrefix_congr_sp {n : ℕ} {p : Fin n → Fin n} {k₁ k₂ : ℕ}
    {hk₁ : k₁ ≤ n} {hk₂ : k₂ ≤ n} (h : k₁ = k₂) :
    Combinatorics.mvpParkPrefix p k₁ hk₁ = Combinatorics.mvpParkPrefix p k₂ hk₂ := by
  subst h; rfl

/-- One-step unfolding of `mvpParkPrefix` at `k + (d + 1)`. -/
theorem mvpParkPrefix_add_succ_sp {n : ℕ} {p : Fin n → Fin n} {k d : ℕ}
    {hk : k + (d + 1) ≤ n} :
    Combinatorics.mvpParkPrefix p (k + (d + 1)) hk =
      (Combinatorics.mvpParkPrefix p (k + d) (Nat.le_of_succ_le hk)).bind fun spots ↦
        Combinatorics.mvpParkStep spots ⟨k + d, hk⟩ (p ⟨k + d, hk⟩) :=
  Combinatorics.mvpParkPrefix_succ p (k + d) hk

/-- A car parked at spot `s` stays there while no arriving car prefers `s`. -/
theorem mvpParkPrefix_stay_sp {n : ℕ} {p : Fin n → Fin n} {k₁ k₂ : ℕ}
    {hk₁ : k₁ ≤ n} {hk₂ : k₂ ≤ n} {spots₁ spots₂ : Fin n → Option (Fin n)} {s c : Fin n}
    (h1 : Combinatorics.mvpParkPrefix p k₁ hk₁ = some spots₁)
    (hs : spots₁ s = some c) (hle : k₁ ≤ k₂)
    (h2 : Combinatorics.mvpParkPrefix p k₂ hk₂ = some spots₂)
    (hno : ∀ t : Fin n, k₁ ≤ t.1 → t.1 < k₂ → p t ≠ s) :
    spots₂ s = some c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing spots₂ with
  | zero => exact Option.some.inj (h2.symm.trans h1) ▸ hs
  | succ d ih =>
    rw [mvpParkPrefix_add_succ_sp, Option.bind_eq_some_iff] at h2
    obtain ⟨prev, hprev, hstep⟩ := h2
    exact mvpParkStep_eq_some_of_ne hstep
      (ih (Nat.le_add_right k₁ d) hprev fun t ht1 ht2 ↦ hno t ht1 (Nat.lt_succ_of_lt ht2))
      (Ne.symm (hno ⟨k₁ + d, hk₂⟩ (Nat.le_add_right k₁ d) (Nat.lt_succ_self _)))

/-- Two-step MVP prefix when cars `0` and `1` both prefer spot `i ≤ n - 3`. -/
theorem mvpParkPrefix_two_of_eq {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Fin n}
    {i : Fin n} (hi : i.1 ≤ n - 3) (hp0 : p ⟨0, by omega⟩ = i) (hp1 : p ⟨1, by omega⟩ = i) :
    have : NeZero n := ⟨by omega⟩
    Combinatorics.mvpParkPrefix p 2 (by omega) =
      some fun s ↦
        if s = i then some 1 else if s = ⟨i.1 + 1, by omega⟩ then some 0 else none := by
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hsp1 : Combinatorics.mvpParkPrefix p 1 (by omega) =
      some (Function.update (fun _ ↦ none) i (some 0)) := by
    rw [Combinatorics.mvpParkPrefix_succ, Combinatorics.mvpParkPrefix_zero, Option.bind_some,
      hp0, mvpParkStep_eq_some_iff]
    exact Or.inl ⟨rfl, rfl⟩
  rw [Combinatorics.mvpParkPrefix_succ, hsp1, Option.bind_some, hp1, mvpParkStep_eq_some_iff]
  refine Or.inr ⟨0, ⟨i.1 + 1, by omega⟩, by simp, Fin.lt_def.mpr (by dsimp; omega),
    by rw [Function.update_of_ne (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega)))],
    fun t ht1 ht2 ↦ by rw [Fin.lt_def] at ht1 ht2; dsimp at ht2; omega, funext fun s ↦ ?_⟩
  by_cases hs1 : s = ⟨i.1 + 1, by omega⟩
  · rw [hs1, Function.update_self]
    simp [Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega : i.1 < (⟨i.1 + 1, by omega⟩ : Fin n).1))]
  · rw [Function.update_of_ne hs1]
    by_cases hsi : s = i
    · rw [hsi]; simp [show (⟨1, by omega⟩ : Fin n) = 1 from Fin.ext h1v.symm]
    · rw [Function.update_of_ne hsi, Function.update_of_ne hsi]; simp [hsi, hs1]

/-- Restriction of `subToPF (splitLeftTwoPerm n) T` to a contiguous block of spots. -/
theorem subToPF_splitLeftTwoPerm_block {n k₀ s₀ m : ℕ} (hn : 3 ≤ n)
    (_hk₀ : k₀ + m ≤ n) (hs₀ : s₀ + m ≤ n - 2) (hsum : k₀ + s₀ + m = n)
    {T : Finset (Fin n × Fin n)} (hT1 : IsOneSubgraph (splitLeftTwoPerm n (by omega)) T)
    (hno_cross : ∀ (a : Fin n) (y : Fin m), (a, ⟨s₀ + y.1, by omega⟩) ∈ T → s₀ ≤ a.1) :
    let emb : Fin m → Fin n := fun y ↦ ⟨s₀ + y.1, by omega⟩
    let Δ : Finset (Fin m × Fin m) := Finset.univ.filter fun e ↦ (emb e.1, emb e.2) ∈ T
    IsOneSubgraph (Combinatorics.decPerm m) Δ ∧
      ∀ c₀ : Fin m,
        subToPF (splitLeftTwoPerm n (by omega)) T ⟨k₀ + c₀.1, by omega⟩ =
          ⟨s₀ + (subToPF (Combinatorics.decPerm m) Δ c₀).1, by omega⟩ := by
  intro emb Δ
  have hΔ1 : IsOneSubgraph (Combinatorics.decPerm m) Δ := by
    rw [isOneSubgraph_iff]
    refine ⟨fun e he ↦ mem_invSet_decPerm.mpr ?_,
      fun y ↦ Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ ?_⟩
    · have hlt : (emb e.1).1 < (emb e.2).1 := hT1.lt_of_mem (Finset.mem_filter.mp he).2
      dsimp [emb] at hlt; exact Fin.lt_def.mpr (by omega)
    · rw [Finset.mem_filter] at h₁ h₂
      have heq_fst := hT1.eq_of_mem (Finset.mem_filter.mp h₁.1).2
        ((h₁.2.trans h₂.2.symm) ▸ (Finset.mem_filter.mp h₂.1).2)
      refine Prod.ext (Fin.ext ?_) (h₁.2.trans h₂.2.symm)
      have := congrArg Fin.val heq_fst; dsimp [emb] at this; omega
  refine ⟨hΔ1, fun c₀ ↦ ?_⟩
  let y : Fin m := Combinatorics.decPerm m c₀
  have hy_c : Combinatorics.decPerm m y = c₀ := decPerm_decPerm c₀
  have hy_n : splitLeftTwoPerm n (by omega) (emb y) = ⟨k₀ + c₀.1, by omega⟩ := by
    refine Fin.ext ((splitLeftTwoPerm_apply_of_lt (by omega)
      (by dsimp [emb]; have := y.2; omega)).trans ?_)
    have hy1 : y.1 = m - 1 - c₀.1 := Combinatorics.decPerm_apply c₀
    have := c₀.2; dsimp [emb]; omega
  rw [← hy_n, ← hy_c]
  by_cases hex : ∃ a₀ : Fin m, (a₀, y) ∈ Δ
  · obtain ⟨a₀, ha₀⟩ := hex
    apply Fin.ext
    dsimp only [emb]
    rw [subToPF_apply_of_mem hT1 (Finset.mem_filter.mp ha₀).2, subToPF_apply_of_mem hΔ1 ha₀]
  · push Not at hex
    have hno : ∀ a : Fin n, (a, emb y) ∉ T := fun a ha ↦ by
      have hsa : s₀ ≤ a.1 := hno_cross a y ha
      have halt : a.1 < s₀ + y.1 := hT1.lt_of_mem ha
      have := y.2
      exact hex ⟨a.1 - s₀, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Fin.ext (by dsimp [emb]; omega) : emb ⟨a.1 - s₀, by omega⟩ = a).symm ▸ ha⟩)
    apply Fin.ext
    dsimp only [emb]
    rw [subToPF_apply_of_not_mem (π := splitLeftTwoPerm n (by omega)) hno,
      subToPF_apply_of_not_mem (π := Combinatorics.decPerm m) hex]

private theorem embS_inj {n m s₀ : ℕ} (hs₀ : s₀ + m ≤ n) :
    Function.Injective (fun y : Fin m ↦ (⟨s₀ + y.1, by omega⟩ : Fin n)) :=
  fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private theorem embS_ne_out {n m s₀ : ℕ} (hs₀ : s₀ + m ≤ n) {s : Fin n}
    (hs : s.1 < s₀ ∨ s₀ + m ≤ s.1) (y : Fin m) : s ≠ ⟨s₀ + y.1, by omega⟩ := fun h ↦ by
  have := congrArg Fin.val h; dsimp at this; have := y.2; omega

/-- Updating a shifted block spot agrees with updating the unshifted block state. -/
theorem update_shift_in {n m k₀ s₀ : ℕ} (hk₀ : k₀ + m ≤ n) (hs₀ : s₀ + m ≤ n)
    {prev : Fin n → Option (Fin n)} {prev₀ : Fin m → Option (Fin m)}
    (hprev : ∀ y : Fin m, prev ⟨s₀ + y.1, by omega⟩ =
      (prev₀ y).map fun c : Fin m ↦ (⟨k₀ + c.1, by omega⟩ : Fin n))
    (y₀ c₀ : Fin m) :
    ∀ y : Fin m,
      Function.update prev ⟨s₀ + y₀.1, by omega⟩ (some ⟨k₀ + c₀.1, by omega⟩)
        ⟨s₀ + y.1, by omega⟩ =
        (Function.update prev₀ y₀ (some c₀) y).map fun c : Fin m ↦
          (⟨k₀ + c.1, by omega⟩ : Fin n) := fun y ↦ by
  by_cases hy : y = y₀
  · subst hy; simp
  · rw [Function.update_of_ne ((embS_inj hs₀).ne hy), Function.update_of_ne hy, hprev y]

/-- Updating a spot inside a shifted block leaves spots outside the block unchanged. -/
theorem update_shift_out {n m s₀ : ℕ} (hs₀ : s₀ + m ≤ n)
    {prev spots_init : Fin n → Option (Fin n)}
    (hprev : ∀ s : Fin n, (s.1 < s₀ ∨ s₀ + m ≤ s.1) → prev s = spots_init s)
    (y₀ : Fin m) (val : Option (Fin n)) :
    ∀ s : Fin n, (s.1 < s₀ ∨ s₀ + m ≤ s.1) →
      Function.update prev ⟨s₀ + y₀.1, by omega⟩ val s = spots_init s := fun s hs ↦ by
  rw [Function.update_of_ne (embS_ne_out hs₀ hs y₀), hprev s hs]

private theorem mvpParkPrefix_shift_block {n m k₀ s₀ : ℕ} (hk₀ : k₀ + m ≤ n) (hs₀ : s₀ + m ≤ n)
    {p : Fin n → Fin n} {p₀ : Fin m → Fin m} {spots_init : Fin n → Option (Fin n)}
    (hinit : Combinatorics.mvpParkPrefix p k₀ (by omega) = some spots_init)
    (hblock_empty : ∀ y : Fin m, spots_init ⟨s₀ + y.1, by omega⟩ = none)
    (hp_block : ∀ c₀ : Fin m, p ⟨k₀ + c₀.1, by omega⟩ = ⟨s₀ + (p₀ c₀).1, by omega⟩) :
    ∀ (k : ℕ) (hk : k ≤ m) {spots₀ : Fin m → Option (Fin m)},
      Combinatorics.mvpParkPrefix p₀ k hk = some spots₀ →
      ∃ spots : Fin n → Option (Fin n),
        Combinatorics.mvpParkPrefix p (k₀ + k) (by omega) = some spots ∧
        (∀ y : Fin m, spots ⟨s₀ + y.1, by omega⟩ =
          (spots₀ y).map fun c : Fin m ↦ ⟨k₀ + c.1, by omega⟩) ∧
        (∀ s : Fin n, (s.1 < s₀ ∨ s₀ + m ≤ s.1) → spots s = spots_init s)
  | 0, _, _, h0 => by
    rw [Combinatorics.mvpParkPrefix_zero, Option.some.injEq] at h0; subst h0
    exact ⟨spots_init, hinit, fun y ↦ by simpa using hblock_empty y, fun _ _ ↦ rfl⟩
  | k + 1, hk, spots₀, hsucc => by
    rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at hsucc
    obtain ⟨prev₀, hprev₀, hstep₀⟩ := hsucc
    obtain ⟨prev, hprev, hprev_in, hprev_out⟩ := mvpParkPrefix_shift_block
      hk₀ hs₀ hinit hblock_empty hp_block k (Nat.le_of_succ_le hk) hprev₀
    let c₀ : Fin m := ⟨k, hk⟩
    rw [mvpParkStep_eq_some_iff] at hstep₀
    rcases hstep₀ with ⟨hnone₀, rfl⟩ | ⟨b₀, t₀, hsome₀, hlt₀, ht₀_none, hbet₀, rfl⟩
    · refine ⟨Function.update prev ⟨s₀ + (p₀ c₀).1, by omega⟩ (some ⟨k₀ + c₀.1, by omega⟩),
        ?_, update_shift_in hk₀ hs₀ hprev_in (p₀ c₀) c₀,
        update_shift_out hs₀ hprev_out (p₀ c₀) _⟩
      rw [mvpParkPrefix_add_succ_sp, hprev, Option.bind_some]
      change Combinatorics.mvpParkStep prev ⟨k₀ + c₀.1, by omega⟩ (p ⟨k₀ + c₀.1, by omega⟩) = _
      rw [hp_block c₀, mvpParkStep_eq_some_iff]
      exact Or.inl ⟨by rw [hprev_in, hnone₀]; rfl, rfl⟩
    · refine ⟨Function.update
          (Function.update prev ⟨s₀ + (p₀ c₀).1, by omega⟩ (some ⟨k₀ + c₀.1, by omega⟩))
          ⟨s₀ + t₀.1, by omega⟩ (some ⟨k₀ + b₀.1, by omega⟩),
        ?_, update_shift_in hk₀ hs₀ (update_shift_in hk₀ hs₀ hprev_in (p₀ c₀) c₀) t₀ b₀,
        update_shift_out hs₀ (update_shift_out hs₀ hprev_out (p₀ c₀) _) t₀ _⟩
      rw [mvpParkPrefix_add_succ_sp, hprev, Option.bind_some]
      change Combinatorics.mvpParkStep prev ⟨k₀ + c₀.1, by omega⟩ (p ⟨k₀ + c₀.1, by omega⟩) = _
      rw [hp_block c₀, mvpParkStep_eq_some_iff]
      refine Or.inr ⟨⟨k₀ + b₀.1, by omega⟩, ⟨s₀ + t₀.1, by omega⟩,
        by rw [hprev_in, hsome₀]; rfl, Fin.lt_def.mpr (Nat.add_lt_add_left hlt₀ s₀),
        by rw [hprev_in, ht₀_none]; rfl, fun t ht1 ht2 ↦ ?_, rfl⟩
      have ht1' : s₀ + (p₀ ⟨k, hk⟩).1 < t.1 := ht1
      have ht2' : t.1 < s₀ + t₀.1 := ht2
      have := t₀.2
      let u : Fin m := ⟨t.1 - s₀, by omega⟩
      rw [show t = (⟨s₀ + u.1, by omega⟩ : Fin n) from Fin.ext (by dsimp [u]; omega), hprev_in u]
      exact fun hm ↦ hbet₀ u (Fin.lt_def.mpr (by dsimp [u]; omega))
        (Fin.lt_def.mpr (by dsimp [u]; omega)) (Option.map_eq_none_iff.mp hm)

/-! ### Forward direction: `psiNearDec` preserves validity -/

/-- Edge dichotomy for a non-crossing matching containing `(n - 2, n - 1)`. -/
theorem psiNearDec_mem_of_lt {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsNonCrossingMatching S) (hvw : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ S)
    {i : Fin n}
    (hi_spec : (∀ j : Fin n, (j, ⟨n - 3, by omega⟩) ∉ S) ∧ i = ⟨n - 3, by omega⟩ ∨
      (i, ⟨n - 3, by omega⟩) ∈ S) :
    ∀ e ∈ S, e = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∨ e = (i, ⟨n - 3, by omega⟩) ∨
      e.2 < i ∨ (i < e.1 ∧ e.2 < ⟨n - 3, by omega⟩) := by
  have hS_iff := isNonCrossingMatching_iff.mp hS
  let u : Fin n := ⟨n - 3, by omega⟩
  let v : Fin n := ⟨n - 2, by omega⟩
  let w : Fin n := ⟨n - 1, by omega⟩
  intro e he
  by_cases he_vw : e = (v, w)
  · exact Or.inl he_vw
  · have hdisj_vw := hS_iff.2.1 e he (v, w) hvw he_vw
    have : e.2.1 ≠ n - 2 := fun h ↦ hdisj_vw.2.2.1 (Fin.ext h)
    have : e.2.1 ≠ n - 1 := fun h ↦ hdisj_vw.2.2.2 (Fin.ext h)
    have := e.2.2
    have he2_le_u : e.2 ≤ u := Fin.le_def.mpr (by dsimp [u]; omega)
    rcases hi_spec with ⟨hiso, rfl⟩ | hiu
    · exact Or.inr (Or.inr (Or.inl (lt_of_le_of_ne he2_le_u
        fun h ↦ by rcases e with ⟨a, b⟩; dsimp at h; subst h; exact hiso a he)))
    · by_cases he_iu : e = (i, u)
      · exact Or.inr (Or.inl he_iu)
      · have hdisj_iu := hS_iff.2.1 e he (i, u) hiu he_iu
        have he2_lt_u : e.2 < u := lt_of_le_of_ne he2_le_u hdisj_iu.2.2.2
        rcases lt_or_gt_of_ne hdisj_iu.2.2.1 with hlt_i | hgt_i
        · exact Or.inr (Or.inr (Or.inl hlt_i))
        · have hi_lt_e1 : i < e.1 := by
            by_contra hnot
            exact hS_iff.2.2 e he (i, u) hiu
              ⟨lt_of_le_of_ne (le_of_not_gt hnot) hdisj_iu.1, hgt_i, he2_lt_u⟩
          exact Or.inr (Or.inr (Or.inr ⟨hi_lt_e1, he2_lt_u⟩))

/-- Membership characterization for `psiNearDec` in Cases 2 and 3. -/
theorem psiNearDec_case23_mem_iff {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsNonCrossingMatching S) (hvw : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ S)
    {i : Fin n} (hi_le : i ≤ ⟨n - 3, by omega⟩)
    (hi_spec : (∀ j : Fin n, (j, ⟨n - 3, by omega⟩) ∉ S) ∧ i = ⟨n - 3, by omega⟩ ∨
      (i, ⟨n - 3, by omega⟩) ∈ S)
    {e : Fin n × Fin n} :
    e ∈ psiNearDec hn S ↔
      (e ∈ S ∧ e.2 < i) ∨
      (∃ a b : Fin n, i < a ∧ b < ⟨n - 3, by omega⟩ ∧ (a, b) ∈ S ∧
        e.1.1 = a.1 + 1 ∧ e.2.1 = b.1 + 1) ∨
      e = (i, ⟨n - 2, by omega⟩) ∨ e = (i, ⟨n - 1, by omega⟩) := by
  have hS_iff := isNonCrossingMatching_iff.mp hS
  have hdecomp := psiNearDec_mem_of_lt hn hS hvw hi_spec
  rcases hi_spec with ⟨hiso, hiu_eq⟩ | hiu
  · rw [psiNearDec_of_isolated hn hvw hiso]
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro (⟨hne, heS⟩ | rfl | rfl)
      · rcases hdecomp e heS with he | he | hlt | ⟨h1, h2⟩
        · exact absurd he hne
        · subst he; exact absurd heS (hiso _)
        · exact Or.inl ⟨heS, hlt⟩
        · exact absurd (hiu_eq ▸ lt_trans h1 (lt_trans (hS_iff.1 e heS) h2)) (lt_irrefl _)
      · exact Or.inr (Or.inr (Or.inl (by rw [hiu_eq])))
      · exact Or.inr (Or.inr (Or.inr (by rw [hiu_eq])))
    · rintro (⟨heS, hlt⟩ | ⟨a, b, ha, hb, hab, _⟩ | rfl | rfl)
      · exact Or.inl ⟨fun heq ↦ by
          rw [heq, hiu_eq] at hlt; change n - 1 < n - 3 at hlt; omega, heS⟩
      · exact absurd (hiu_eq ▸ lt_trans ha (lt_trans (hS_iff.1 (a, b) hab) hb)) (lt_irrefl _)
      · exact Or.inr (Or.inl (by rw [hiu_eq]))
      · exact Or.inr (Or.inr (by rw [hiu_eq]))
  · rw [psiNearDec_of_mem_left hn hS.isOneSubgraph_decPerm hvw hiu]
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ((⟨heS, hnot⟩ | ⟨e₀, ⟨he₀S, ha, hb⟩, he₀_eq⟩) | rfl | rfl)
      · rcases hdecomp e heS with rfl | rfl | hlt | ⟨h1, h2⟩
        · exact absurd (Or.inr (Or.inr rfl)) hnot
        · exact absurd (Or.inr (Or.inl rfl)) hnot
        · exact Or.inl ⟨heS, hlt⟩
        · exact absurd (Or.inl ⟨heS, h1, h2⟩) hnot
      · have : e₀.1.1 < e₀.2.1 := hS_iff.1 e₀ he₀S; have : e₀.2.1 < n - 3 := hb
        rw [dite_eq_left (by omega : e₀.1.1 + 1 < n ∧ e₀.2.1 + 1 < n)] at he₀_eq
        exact Or.inr (Or.inl ⟨e₀.1, e₀.2, ha, hb, he₀S,
          (congrArg Fin.val (congrArg Prod.fst he₀_eq)).symm,
          (congrArg Fin.val (congrArg Prod.snd he₀_eq)).symm⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (⟨heS, hlt⟩ | ⟨a, b, ha, hb, hab, he1, he2⟩ | rfl | rfl)
      · refine Or.inl (Or.inl ⟨heS, ?_⟩)
        rintro (⟨_, h1, _⟩ | hiu_eq | hvw_eq)
        · exact absurd (lt_trans (lt_trans h1 (hS_iff.1 e heS)) hlt) (lt_irrefl i)
        · rw [hiu_eq] at hlt; exact absurd (lt_of_le_of_lt hi_le hlt) (lt_irrefl _)
        · rw [hvw_eq] at hlt; have : n - 1 < i.1 := hlt; have : i.1 ≤ n - 3 := hi_le; omega
      · refine Or.inl (Or.inr ⟨(a, b), ⟨hab, ha, hb⟩, ?_⟩)
        have : a.1 < b.1 := hS_iff.1 (a, b) hab; have : b.1 < n - 3 := hb
        rw [dite_eq_left (by change a.1 + 1 < n ∧ b.1 + 1 < n; omega)]
        exact Prod.ext (Fin.ext he1.symm) (Fin.ext he2.symm)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- In Cases 2 and 3, `psiNearDec` produces a `1`-subgraph of `splitLeftTwoPerm n`. -/
theorem psiNearDec_case23_isOneSubgraph {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsNonCrossingMatching S) (hvw : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ S)
    {i : Fin n} (hi_le : i ≤ ⟨n - 3, by omega⟩)
    (hi_spec : (∀ j : Fin n, (j, ⟨n - 3, by omega⟩) ∉ S) ∧ i = ⟨n - 3, by omega⟩ ∨
      (i, ⟨n - 3, by omega⟩) ∈ S) :
    IsOneSubgraph (splitLeftTwoPerm n (by omega)) (psiNearDec hn S) := by
  have hS_iff := isNonCrossingMatching_iff.mp hS
  have h1 := hS.isOneSubgraph_decPerm
  have hmem := fun {e : Fin n × Fin n} ↦
    psiNearDec_case23_mem_iff hn hS hvw hi_le hi_spec (e := e)
  rw [isOneSubgraph_iff]
  refine ⟨fun e he ↦ (invSet_splitLeftTwoPerm (by omega)).mpr ?_,
    fun s ↦ Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ ?_⟩
  · have : i.1 ≤ n - 3 := hi_le
    rcases hmem.mp he with ⟨heS, hlt⟩ | ⟨a, b, _, hb, hab, he1, he2⟩ | rfl | rfl
    · have : e.1.1 < e.2.1 := hS_iff.1 e heS; have : e.2.1 < i.1 := hlt
      exact ⟨by omega, by omega⟩
    · have : a.1 < b.1 := hS_iff.1 (a, b) hab; have : b.1 < n - 3 := hb
      exact ⟨Fin.lt_def.mpr (by omega), by omega⟩
    · exact ⟨Fin.lt_def.mpr (by dsimp; omega), by dsimp; omega⟩
    · exact ⟨Fin.lt_def.mpr (by dsimp; omega), by dsimp; omega⟩
  · rw [Finset.mem_filter] at h₁ h₂
    have he_snd : e₁.2 = e₂.2 := h₁.2.trans h₂.2.symm
    rcases hmem.mp h₁.1 with ⟨he₁, hlt₁⟩ | ⟨a₁, b₁, ha₁, hb₁, hab₁, he₁1, he₁2⟩ | rfl | rfl <;>
      rcases hmem.mp h₂.1 with ⟨he₂, hlt₂⟩ | ⟨a₂, b₂, ha₂, hb₂, hab₂, he₂1, he₂2⟩ | rfl | rfl
    all_goals first
      | rfl
      | exact Prod.ext (h1.eq_of_mem he₁ (he_snd ▸ he₂)) he_snd
      | (have hbeq : b₁ = b₂ := Fin.ext (by have := congrArg Fin.val he_snd; omega)
         subst hbeq; exact Prod.ext (Fin.ext (by rw [he₁1, he₂1, h1.eq_of_mem hab₁ hab₂])) he_snd)
      | (have hsnd := congrArg Fin.val he_snd; try dsimp only at hsnd
         try (have : a₁.1 < b₁.1 := hS_iff.1 (a₁, b₁) hab₁
              have : i.1 < a₁.1 := ha₁; have : b₁.1 < n - 3 := hb₁)
         try (have : a₂.1 < b₂.1 := hS_iff.1 (a₂, b₂) hab₂
              have : i.1 < a₂.1 := ha₂; have : b₂.1 < n - 3 := hb₂)
         try (have : e₁.2.1 < i.1 := hlt₁)
         try (have : e₂.2.1 < i.1 := hlt₂)
         have : i.1 ≤ n - 3 := hi_le; omega)

private theorem shift_decPerm_block {n k₀ s_src s₀ m : ℕ} (hn : 3 ≤ n)
    (hk₀ : k₀ + m ≤ n) (hs_src : s_src + m ≤ n - 2) (hs₀ : s₀ + m ≤ n - 2)
    (hsum : k₀ + s₀ + m = n)
    {S T : Finset (Fin n × Fin n)} (hS : IsNonCrossingMatching S)
    (hT1 : IsOneSubgraph (splitLeftTwoPerm n (by omega)) T)
    (hΔ_eq : (Finset.univ.filter fun e : Fin m × Fin m ↦
        ((⟨s₀ + e.1.1, by omega⟩ : Fin n), (⟨s₀ + e.2.1, by omega⟩ : Fin n)) ∈ T) =
      Finset.univ.filter fun e : Fin m × Fin m ↦
        ((⟨s_src + e.1.1, by omega⟩ : Fin n), (⟨s_src + e.2.1, by omega⟩ : Fin n)) ∈ S)
    (hno_cross : ∀ (a : Fin n) (y : Fin m), (a, ⟨s₀ + y.1, by omega⟩) ∈ T → s₀ ≤ a.1)
    {spots_init : Fin n → Option (Fin n)}
    (hinit : Combinatorics.mvpParkPrefix (subToPF (splitLeftTwoPerm n (by omega)) T)
      k₀ (by omega) = some spots_init)
    (hblock_empty : ∀ y : Fin m, spots_init ⟨s₀ + y.1, by omega⟩ = none) :
    ∃ spots : Fin n → Option (Fin n),
      Combinatorics.mvpParkPrefix (subToPF (splitLeftTwoPerm n (by omega)) T)
        (k₀ + m) hk₀ = some spots ∧
      (∀ y : Fin m, spots ⟨s₀ + y.1, by omega⟩ =
        some ⟨k₀ + (Combinatorics.decPerm m y).1, by omega⟩) ∧
      (∀ s : Fin n, (s.1 < s₀ ∨ s₀ + m ≤ s.1) → spots s = spots_init s) := by
  let Δ := Finset.univ.filter fun e : Fin m × Fin m ↦
    ((⟨s_src + e.1.1, by omega⟩ : Fin n), (⟨s_src + e.2.1, by omega⟩ : Fin n)) ∈ S
  have hΔ_val : IsValidOneSubgraph (Combinatorics.decPerm m) Δ := by
    rw [← mem_validOneSubgraphs, validOneSubgraphs_decPerm_eq, mem_nonCrossingMatchings]
    exact isNonCrossingMatching_preimage (f := fun y : Fin m ↦ (⟨s_src + y.1, by omega⟩ : Fin n))
      (fun _ _ h ↦ Nat.add_lt_add_left h _) hS
  obtain ⟨_, hp_block⟩ := subToPF_splitLeftTwoPerm_block hn hk₀ hs₀ hsum hT1 hno_cross
  have hp_block' : ∀ c₀ : Fin m, subToPF (splitLeftTwoPerm n (by omega)) T ⟨k₀ + c₀.1, by omega⟩ =
      ⟨s₀ + (subToPF (Combinatorics.decPerm m) Δ c₀).1, by omega⟩ := fun c₀ ↦ by
    apply Fin.ext; have hb := congrArg Fin.val (hp_block c₀); dsimp only at hb ⊢; rwa [hΔ_eq] at hb
  have hp_final : Combinatorics.mvpParkPrefix (subToPF (Combinatorics.decPerm m) Δ) m le_rfl =
      some fun y ↦ some (Combinatorics.decPerm m y) := by
    have h := mvpParkPrefix_n_eq_some (isParkingFunction_subToPF hΔ_val.isOneSubgraph)
    rwa [hΔ_val.mvpOutcome] at h
  obtain ⟨spots, hsp, h_in, h_out⟩ :=
    mvpParkPrefix_shift_block hk₀ (by omega) hinit hblock_empty hp_block' m le_rfl hp_final
  exact ⟨spots, hsp, fun y ↦ by simpa using h_in y, h_out⟩

private theorem psiNearDec_case23_valid {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsNonCrossingMatching S) (hvw : (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) ∈ S)
    {i : Fin n} (hi_le : i ≤ ⟨n - 3, by omega⟩)
    (hi_spec : (∀ j : Fin n, (j, ⟨n - 3, by omega⟩) ∉ S) ∧ i = ⟨n - 3, by omega⟩ ∨
      (i, ⟨n - 3, by omega⟩) ∈ S) :
    psiNearDec hn S ∈ validOneSubgraphs (splitLeftTwoPerm n (by omega)) := by
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  have hi_val_le : i.1 ≤ n - 3 := hi_le
  have hS_iff := isNonCrossingMatching_iff.mp hS
  let v : Fin n := ⟨n - 2, by omega⟩
  let w : Fin n := ⟨n - 1, by omega⟩
  let π' := splitLeftTwoPerm n (by omega)
  have hv0 : π' v = ⟨0, by omega⟩ := splitLeftTwoPerm_apply_v hn
  have hw1 : π' w = ⟨1, by omega⟩ := (splitLeftTwoPerm_apply_w hn).trans (Fin.ext h1v)
  let T := psiNearDec hn S
  have hT1 : IsOneSubgraph π' T := psiNearDec_case23_isOneSubgraph hn hS hvw hi_le hi_spec
  have hmem := fun {e : Fin n × Fin n} ↦
    psiNearDec_case23_mem_iff hn hS hvw hi_le hi_spec (e := e)
  let p := subToPF π' T
  have hp0 : p ⟨0, by omega⟩ = i := by
    rw [← hv0]; exact subToPF_apply_of_mem hT1 (hmem.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have hp1 : p ⟨1, by omega⟩ = i := by
    rw [← hw1]; exact subToPF_apply_of_mem hT1 (hmem.mpr (Or.inr (Or.inr (Or.inr rfl))))
  have hpi : p (π' i) = i := subToPF_apply_of_not_mem fun a ha ↦ by
    rcases hmem.mp ha with ⟨_, hlt⟩ | ⟨a₀, b, ha₀, _, hab, _, he2⟩ | heq | heq
    · exact lt_irrefl i hlt
    · have : a₀.1 < b.1 := hS_iff.1 (a₀, b) hab; have : i.1 < a₀.1 := ha₀
      have : i.1 = b.1 + 1 := he2; omega
    · have : i.1 = n - 2 := congrArg Fin.val (congrArg Prod.snd heq); omega
    · have : i.1 = n - 1 := congrArg Fin.val (congrArg Prod.snd heq); omega
  let spots₂ : Fin n → Option (Fin n) :=
    fun s ↦ if s = i then some 1 else if s = ⟨i.1 + 1, by omega⟩ then some 0 else none
  have hsp2 : Combinatorics.mvpParkPrefix p 2 (by omega) = some spots₂ :=
    mvpParkPrefix_two_of_eq hn hi_val_le hp0 hp1
  have hspots₂_ge : ∀ t : Fin n, i.1 + 2 ≤ t.1 → spots₂ t = none := fun t ht ↦ by
    simp [spots₂, Fin.ne_of_gt (Fin.lt_def.mpr (by omega : i.1 < t.1)),
      Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega : (⟨i.1 + 1, by omega⟩ : Fin n).1 < t.1))]
  let spots_ci : Fin n → Option (Fin n) := fun s ↦
    if s = i then some 1 else if i < s ∧ s ≤ v then some (π' s) else none
  have hsp_ci : Combinatorics.mvpParkPrefix p (n - 1 - i.1) (by omega) = some spots_ci := by
    rcases eq_or_lt_of_le hi_le with hiu_eq | hi_lt_u
    · have hi_val : i.1 = n - 3 := congrArg Fin.val hiu_eq
      rw [mvpParkPrefix_congr_sp (hk₂ := by omega) (by omega : n - 1 - i.1 = 2),
        hsp2, Option.some.injEq]
      funext s
      by_cases hsi : s = i
      · rw [hsi]; simp [spots₂, spots_ci]
      · by_cases hsv : s = v
        · have hi1_v : (⟨i.1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by dsimp [v]; omega)
          have hvi : v ≠ i := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [v]; omega))
          rw [hsv]; dsimp only [spots₂, spots_ci]; rw [hi1_v]
          simp [hvi, Fin.lt_def.mpr (by dsimp [v]; omega : i.1 < v.1), hv0]
        · have hnot : ¬ (i < s ∧ s ≤ v) := fun ⟨h1', h2'⟩ ↦ hsv (Fin.ext (by
            have : i.1 < s.1 := h1'; have : s.1 ≤ n - 2 := h2'; dsimp [v]; omega))
          have hne_i1 : s ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦
            hsv (Fin.ext (by have := congrArg Fin.val h; dsimp [v] at *; omega))
          simp [spots₂, spots_ci, hsi, hne_i1, hnot]
    · have hi_lt : i.1 < n - 3 := hi_lt_u
      let k_i : ℕ := n - 4 - i.1
      have hΔ₁_eq : (Finset.univ.filter fun e : Fin k_i × Fin k_i ↦
            ((⟨i.1 + 2 + e.1.1, by omega⟩ : Fin n),
             (⟨i.1 + 2 + e.2.1, by omega⟩ : Fin n)) ∈ T) =
          Finset.univ.filter fun e : Fin k_i × Fin k_i ↦
            ((⟨i.1 + 1 + e.1.1, by omega⟩ : Fin n),
             (⟨i.1 + 1 + e.2.1, by omega⟩ : Fin n)) ∈ S := by
        ext ⟨a₁, b₁⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hT ↦ ?_, fun hS_mem ↦ ?_⟩
        · rcases hmem.mp hT with ⟨_, hlt⟩ | ⟨a₀, b₀, _, _, hab₀, he1, he2⟩ | heq | heq
          · have : (⟨i.1 + 2 + b₁.1, by omega⟩ : Fin n).1 < i.1 := hlt; dsimp at this; omega
          · change i.1 + 2 + a₁.1 = a₀.1 + 1 at he1; change i.1 + 2 + b₁.1 = b₀.1 + 1 at he2
            rwa [← (Fin.ext (by dsimp; omega) : a₀ = ⟨i.1 + 1 + a₁.1, by omega⟩),
              ← (Fin.ext (by dsimp; omega) : b₀ = ⟨i.1 + 1 + b₁.1, by omega⟩)]
          · have := congrArg Fin.val (congrArg Prod.snd heq); dsimp at this; omega
          · have := congrArg Fin.val (congrArg Prod.snd heq); dsimp at this; omega
        · have hlt_ab : (⟨i.1 + 1 + a₁.1, by omega⟩ : Fin n).1 <
              (⟨i.1 + 1 + b₁.1, by omega⟩ : Fin n).1 := hS_iff.1 _ hS_mem
          dsimp only at hlt_ab; have := b₁.2
          exact hmem.mpr (Or.inr (Or.inl ⟨⟨i.1 + 1 + a₁.1, by omega⟩, ⟨i.1 + 1 + b₁.1, by omega⟩,
            Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega), hS_mem,
            by dsimp; omega, by dsimp; omega⟩))
      have hno_cross₁ : ∀ (a : Fin n) (y : Fin k_i),
          (a, ⟨i.1 + 2 + y.1, by omega⟩) ∈ T → i.1 + 2 ≤ a.1 := fun a y ha ↦ by
        rcases hmem.mp ha with ⟨_, hlt⟩ | ⟨a₀, _, ha₀, _, _, he1, _⟩ | heq | heq
        · have : (⟨i.1 + 2 + y.1, by omega⟩ : Fin n).1 < i.1 := hlt; dsimp at this; omega
        · have : i.1 < a₀.1 := ha₀; dsimp only at he1; omega
        · have := congrArg Fin.val (congrArg Prod.snd heq); dsimp at this; omega
        · have := congrArg Fin.val (congrArg Prod.snd heq); dsimp at this; omega
      obtain ⟨spots_mid, hsp_mid, hmid_in, hmid_out⟩ :=
        shift_decPerm_block hn (k₀ := 2) (s_src := i.1 + 1) (s₀ := i.1 + 2) (m := k_i)
          (by omega) (by omega) (by omega) (by omega) hS hT1 hΔ₁_eq hno_cross₁ hsp2
          (fun y ↦ hspots₂_ge _ (by dsimp; omega))
      have hmid_i1 : spots_mid ⟨i.1 + 1, by omega⟩ = some 0 := by
        rw [hmid_out ⟨i.1 + 1, by omega⟩ (Or.inl (by dsimp; omega))]
        have hne_i1 : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ i :=
          Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega))
        simp [spots₂, hne_i1]
      have hmid_v : spots_mid v = none := by
        rw [hmid_out v (Or.inr (by dsimp [v, k_i]; omega))]
        exact hspots₂_ge v (by dsimp [v]; omega)
      let ci1_car : Fin n := ⟨2 + k_i, by omega⟩
      have hci1_car : π' ⟨i.1 + 1, by omega⟩ = ci1_car := Fin.ext <|
        (splitLeftTwoPerm_apply_of_lt (by omega) (by dsimp; omega)).trans
          (by dsimp [ci1_car, k_i]; omega)
      have hp_ci1 : p ci1_car = ⟨i.1 + 1, by omega⟩ := by
        rw [← hci1_car]; refine subToPF_apply_of_not_mem fun a ha ↦ ?_
        rcases hmem.mp ha with ⟨_, hlt⟩ | ⟨a₀, b₀, ha₀, _, hab₀, _, he2⟩ | heq | heq
        · exact absurd hlt (not_lt_of_ge (by change i.1 ≤ i.1 + 1; omega))
        · have : i.1 < a₀.1 := ha₀; have : a₀.1 < b₀.1 := hS_iff.1 (a₀, b₀) hab₀
          dsimp only at he2; omega
        · have : i.1 + 1 = n - 2 := congrArg Fin.val (congrArg Prod.snd heq); omega
        · have : i.1 + 1 = n - 1 := congrArg Fin.val (congrArg Prod.snd heq); omega
      rw [← mvpParkPrefix_congr_sp (hk₁ := by omega)
          (by dsimp [k_i]; omega : 2 + k_i + 1 = n - 1 - i.1),
        Combinatorics.mvpParkPrefix_succ, hsp_mid, Option.bind_some, hp_ci1,
        mvpParkStep_eq_some_iff]
      refine Or.inr ⟨0, v, hmid_i1, Fin.lt_def.mpr (by dsimp [v]; omega), hmid_v,
        fun t ht1 ht2 ↦ ?_, funext fun s ↦ ?_⟩
      · have : i.1 + 1 < t.1 := ht1; have : t.1 < n - 2 := ht2
        let y : Fin k_i := ⟨t.1 - (i.1 + 2), by dsimp [k_i]; omega⟩
        rw [← (Fin.ext (by dsimp [y]; omega) : (⟨i.1 + 2 + y.1, by omega⟩ : Fin n) = t),
          hmid_in y]
        simp
      · by_cases hsv : s = v
        · have hvi : v ≠ i := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [v]; omega))
          rw [hsv, Function.update_self]; dsimp only [spots_ci]
          simp [hvi, Fin.lt_def.mpr (by dsimp [v]; omega : i.1 < v.1), hv0]
        · rw [Function.update_of_ne hsv]
          by_cases hsi1 : s = ⟨i.1 + 1, by omega⟩
          · have h1' : i < ⟨i.1 + 1, by omega⟩ := Fin.lt_def.mpr (by dsimp; omega)
            rw [hsi1, Function.update_self]
            simp [spots_ci, ne_of_gt h1', h1',
              show (⟨i.1 + 1, by omega⟩ : Fin n) ≤ v from by change i.1 + 1 ≤ n - 2; omega,
              hci1_car, ci1_car]
          · rw [Function.update_of_ne hsi1]
            by_cases hsi : s = i
            · rw [hsi, hmid_out i (Or.inl (by omega))]; simp [spots₂, spots_ci]
            · by_cases hmid_rng : i.1 + 2 ≤ s.1 ∧ s.1 ≤ n - 3
              · let y : Fin k_i := ⟨s.1 - (i.1 + 2), by dsimp [k_i]; omega⟩
                have hmid_s := hmid_in y
                rw [(Fin.ext (by dsimp [y]; omega) : (⟨i.1 + 2 + y.1, by omega⟩ : Fin n) = s)]
                  at hmid_s
                rw [hmid_s]; dsimp only [spots_ci]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsi,
                  ite_eq_left_iff.mpr fun h ↦
                    absurd ⟨Fin.lt_def.mpr (by omega), by change s.1 ≤ n - 2; omega⟩ h,
                  Option.some.injEq]
                refine Fin.ext ?_
                have hdec := Combinatorics.decPerm_apply y
                rw [splitLeftTwoPerm_apply_of_lt (by omega) (by omega)]
                dsimp [y, k_i] at hdec ⊢; omega
              · have hnot : ¬ (i < s ∧ s ≤ v) := fun ⟨h1', h2'⟩ ↦ hmid_rng ⟨by
                  have : i.1 < s.1 := h1'; have : s.1 ≠ i.1 + 1 := fun h ↦ hsi1 (Fin.ext h); omega,
                  by have : s.1 ≤ n - 2 := h2'; have : s.1 ≠ n - 2 := fun h ↦
                    hsv (Fin.ext (by dsimp [v]; omega)); omega⟩
                dsimp only [spots_ci]
                rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsi,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
                  hmid_out s (by dsimp [k_i]; omega)]
                simp [spots₂, hsi, hsi1]
  let ci_car : Fin n := ⟨n - 1 - i.1, by omega⟩
  have hci_car : π' i = ci_car := Fin.ext (splitLeftTwoPerm_apply_of_lt (by omega) (by omega))
  let spots_ni : Fin n → Option (Fin n) := fun s ↦ if i ≤ s then some (π' s) else none
  have hsp_ni : Combinatorics.mvpParkPrefix p (n - i.1) (by omega) = some spots_ni := by
    rw [← mvpParkPrefix_congr_sp (hk₁ := by omega) (by omega : n - 1 - i.1 + 1 = n - i.1),
      Combinatorics.mvpParkPrefix_succ, hsp_ci, Option.bind_some]
    change Combinatorics.mvpParkStep spots_ci ci_car (p ci_car) = some spots_ni
    rw [← hci_car, hpi, mvpParkStep_eq_some_iff]
    have hne_wi : w ≠ i := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [w]; omega))
    have hnot_wv : ¬ (i < w ∧ w ≤ v) := fun h ↦
      not_le_of_gt (show v < w from Fin.lt_def.mpr (by dsimp [v, w]; omega)) h.2
    refine Or.inr ⟨1, w, by simp [spots_ci], Fin.lt_def.mpr (by dsimp [w]; omega),
      by simp [spots_ci, hne_wi, hnot_wv],
      fun t ht1 ht2 ↦ ?_, funext fun s ↦ ?_⟩
    · have : t.1 < n - 1 := ht2
      simp [spots_ci, ne_of_gt ht1, ht1, show t ≤ v by change t.1 ≤ n - 2; omega]
    · by_cases hsw : s = w
      · rw [hsw, Function.update_self]; dsimp only [spots_ni]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.le_def.mpr (by dsimp [w]; omega)) h,
          hw1, Option.some.injEq]
        exact Fin.ext h1v.symm
      · rw [Function.update_of_ne hsw]
        by_cases hsi : s = i
        · rw [hsi, Function.update_self]; simp [spots_ni, hci_car]
        · rw [Function.update_of_ne hsi]
          by_cases his : i ≤ s
          · have hsv : s ≤ v := by
              have : s.1 ≠ n - 1 := fun h ↦ hsw (Fin.ext (by dsimp [w]; omega))
              have := s.2; change s.1 ≤ n - 2; omega
            simp [spots_ci, spots_ni, hsi, his, lt_of_le_of_ne his (Ne.symm hsi), hsv]
          · simp only [spots_ci, spots_ni, hsi, his, ↓reduceIte,
              not_lt_of_ge (le_of_not_ge his), false_and]
  have hΔ₂_eq : (Finset.univ.filter fun e : Fin i.1 × Fin i.1 ↦
        ((⟨0 + e.1.1, by omega⟩ : Fin n), (⟨0 + e.2.1, by omega⟩ : Fin n)) ∈ T) =
      Finset.univ.filter fun e : Fin i.1 × Fin i.1 ↦
        ((⟨0 + e.1.1, by omega⟩ : Fin n), (⟨0 + e.2.1, by omega⟩ : Fin n)) ∈ S := by
    ext ⟨a₂, b₂⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hT ↦ ?_, fun hS_mem ↦ hmem.mpr (Or.inl ⟨hS_mem, by change 0 + b₂.1 < i.1; omega⟩)⟩
    rcases hmem.mp hT with ⟨hS_mem, _⟩ | ⟨a₀, b₀, ha₀, _, hab₀, _, he2⟩ | heq | heq
    · exact hS_mem
    · have : a₀.1 < b₀.1 := hS_iff.1 (a₀, b₀) hab₀; have : i.1 < a₀.1 := ha₀
      have : b₂.1 < i.1 := b₂.2; change 0 + b₂.1 = b₀.1 + 1 at he2; omega
    · have := congrArg Fin.val (congrArg Prod.snd heq); dsimp at this; omega
    · have := congrArg Fin.val (congrArg Prod.snd heq); dsimp at this; omega
  obtain ⟨spots_n, hsp_n, hn_in, hn_out⟩ :=
    shift_decPerm_block hn (k₀ := n - i.1) (s_src := 0) (s₀ := 0) (m := i.1)
      (by omega) (by omega) (by omega) (by omega) hS hT1 hΔ₂_eq (fun _ _ _ ↦ Nat.zero_le _) hsp_ni
      fun y ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (not_le_of_gt (Fin.lt_def.mpr (by dsimp; omega)))
  rw [mem_validOneSubgraphs, isValidOneSubgraph_iff]
  refine ⟨hT1, ?_⟩
  rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, Combinatorics.mvpParkProcess_def,
    ← mvpParkPrefix_congr_sp (hk₁ := by omega) (by omega : n - i.1 + i.1 = n),
    hsp_n, Option.some.injEq]
  funext s
  by_cases hsi : s.1 < i.1
  · let x : Fin i.1 := ⟨s.1, hsi⟩
    have hn_s := hn_in x
    rw [(Fin.ext (by simp [x]) : (⟨0 + x.1, by omega⟩ : Fin n) = s)] at hn_s
    rw [hn_s, Option.some.injEq]; refine Fin.ext ?_
    have hdec := Combinatorics.decPerm_apply x
    rw [splitLeftTwoPerm_apply_of_lt (by omega) (by omega)]; dsimp [x] at hdec ⊢; omega
  · have his : i ≤ s := le_of_not_gt hsi
    rw [hn_out s (Or.inr (by simpa using Fin.le_def.mp his))]
    exact ite_eq_left_iff.mpr fun h ↦ absurd his h

/-- Distinct preferences at cars `0` and `1` make `p` injective on `{0, 1}`. -/
theorem injective_le_one_of_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) {p : Fin n → Fin n}
    (hne : p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩) :
    ∀ a ≤ (1 : Fin n), ∀ b ≤ (1 : Fin n), p a = p b → a = b := by
  have h1v : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  intro a ha b hb hab
  have ha1 : a.1 ≤ 1 := h1v ▸ (Fin.le_def.mp ha : a.1 ≤ (1 : Fin n).1)
  have hb1 : b.1 ≤ 1 := h1v ▸ (Fin.le_def.mp hb : b.1 ≤ (1 : Fin n).1)
  rcases (by omega : a.1 = 0 ∨ a.1 = 1) with ha0 | ha1' <;>
    rcases (by omega : b.1 = 0 ∨ b.1 = 1) with hb0 | hb1'
  · exact Fin.ext (ha0.trans hb0.symm)
  · exact absurd ((congrArg p (Fin.ext ha0.symm)).trans
      (hab.trans (congrArg p (Fin.ext hb1')))) hne
  · exact absurd ((congrArg p (Fin.ext hb0.symm)).trans
      (hab.symm.trans (congrArg p (Fin.ext ha1')))) hne
  · exact Fin.ext (ha1'.trans hb1'.symm)

/-- For every `n ≥ 3`, `psiNearDec hn` maps `validOneSubgraphs (Combinatorics.decPerm n)` into
`validOneSubgraphs (splitLeftTwoPerm n _)`. -/
theorem psiNearDec_mem_validOneSubgraphs {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : S ∈ validOneSubgraphs (Combinatorics.decPerm n)) :
    psiNearDec hn S ∈ validOneSubgraphs (splitLeftTwoPerm n (by omega)) := by
  have : NeZero n := ⟨by omega⟩
  have hS_nc : IsNonCrossingMatching S := by
    rwa [validOneSubgraphs_decPerm_eq, mem_nonCrossingMatchings] at hS
  have hS_iff := isNonCrossingMatching_iff.mp hS_nc
  let u : Fin n := ⟨n - 3, by omega⟩
  let v : Fin n := ⟨n - 2, by omega⟩
  let w : Fin n := ⟨n - 1, by omega⟩
  by_cases hvw : (v, w) ∈ S
  · by_cases hex : ∃ i : Fin n, (i, u) ∈ S
    · obtain ⟨i, hiu⟩ := hex
      exact psiNearDec_case23_valid hn hS_nc hvw (le_of_lt (hS_iff.1 _ hiu)) (Or.inr hiu)
    · push Not at hex
      exact psiNearDec_case23_valid hn hS_nc hvw le_rfl (Or.inl ⟨hex, rfl⟩)
  · rw [psiNearDec_of_not_mem hn hvw]
    rw [mem_validOneSubgraphs, isValidOneSubgraph_iff] at hS ⊢
    rcases hS with ⟨hS1, hSout⟩
    have hT1 : IsOneSubgraph (splitLeftTwoPerm n (by omega)) S := by
      rw [isOneSubgraph_iff] at hS1 ⊢
      refine ⟨fun e he ↦ (invSet_splitLeftTwoPerm (by omega)).mpr
        ⟨mem_invSet_decPerm.mp (hS1.1 he),
          fun ⟨h1, h2⟩ ↦ hvw ((Prod.ext (Fin.ext h1) (Fin.ext h2) : e = (v, w)) ▸ he)⟩, hS1.2⟩
    refine ⟨hT1, ?_⟩
    rw [subToPF_splitLeftTwoPerm_eq n hn S]
    let p := subToPF (Combinatorics.decPerm n) S
    have hp_ne : p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩ := by
      have h0 : (Combinatorics.decPerm n) w = ⟨0, by omega⟩ :=
        Fin.ext (by rw [Combinatorics.decPerm_apply]; dsimp [w]; omega)
      have h1 : (Combinatorics.decPerm n) v = ⟨1, by omega⟩ :=
        Fin.ext (by rw [Combinatorics.decPerm_apply]; dsimp [v]; omega)
      by_cases hexw : ∃ a : Fin n, (a, w) ∈ S
      · obtain ⟨a, haw⟩ := hexw
        have hav : a ≠ v := fun h ↦ hvw (h ▸ haw)
        have ha_lt_v : a < v := Fin.lt_def.mpr (by
          have : a.1 < n - 1 := hS_iff.1 _ haw
          have : a.1 ≠ n - 2 := fun h ↦ hav (Fin.ext h)
          dsimp [v]; omega)
        have hp0_eq : p ⟨0, by omega⟩ = a := by
          dsimp only [p]; rw [← h0]; exact subToPF_apply_of_mem hS1 haw
        by_cases hexv : ∃ b : Fin n, (b, v) ∈ S
        · obtain ⟨b, hbv⟩ := hexv
          have hp1_eq : p ⟨1, by omega⟩ = b := by
            dsimp only [p]; rw [← h1]; exact subToPF_apply_of_mem hS1 hbv
          rw [hp0_eq, hp1_eq]
          exact (hS_iff.2.1 _ haw _ hbv fun h ↦ by
            have hv_w := congrArg Fin.val (congrArg Prod.snd h); dsimp [v, w] at hv_w; omega).1
        · push Not at hexv
          have hp1_eq : p ⟨1, by omega⟩ = v := by
            dsimp only [p]; rw [← h1]; exact subToPF_apply_of_not_mem hexv
          rw [hp0_eq, hp1_eq]; exact ne_of_lt ha_lt_v
      · push Not at hexw
        have hp0_eq : p ⟨0, by omega⟩ = w := by
          dsimp only [p]; rw [← h0]; exact subToPF_apply_of_not_mem hexw
        have hp1_le : p ⟨1, by omega⟩ ≤ v := by
          dsimp only [p]; rw [← h1]; exact subToPF_apply_le hS1 v
        rw [hp0_eq]
        exact ne_of_gt (lt_of_le_of_lt hp1_le (Fin.lt_def.mpr (by dsimp [v, w]; omega)))
    rw [Combinatorics.mvpOutcome?_comp_swap_of_injective_le (Fin.zero_le 1)
        (injective_le_one_of_ne hn hp_ne),
      show p = subToPF (Combinatorics.decPerm n) S from rfl, hSout, Option.map_some,
      ← splitLeftTwoPerm_eq_swap_mul_decPerm n hn]

/-! ### Paper Example 6.2 -/

/-- Paper Example 6.2: for `n = 8` and `S = {(1, 5), (2, 3), (6, 7)}` (`1`-indexed `(2, 6),
(3, 4), (7, 8)`), `S` is a valid `1`-subgraph of `Combinatorics.decPerm 8`,
`psiNearDec (by decide) S = {(1, 6), (1, 7), (3, 4)}`, its preference vector under
`splitLeftTwoPerm 8` is `![1, 1, 5, 3, 3, 2, 1, 0]` (`1`-indexed `(2, 2, 6, 4, 4, 3, 2, 1)`),
it is valid for `splitLeftTwoPerm 8`, and `prefCount p 1 = 3` (so it is not a Motzkin parking
function). -/
theorem example_dec_split_8 :
    let S : Finset (Fin 8 × Fin 8) := {(1, 5), (2, 3), (6, 7)}
    let S' : Finset (Fin 8 × Fin 8) := {(1, 6), (1, 7), (3, 4)}
    let p : Fin 8 → Fin 8 := ![1, 1, 5, 3, 3, 2, 1, 0]
    S ∈ validOneSubgraphs (Combinatorics.decPerm 8) ∧
    psiNearDec (by decide) S = S' ∧
    subToPF (splitLeftTwoPerm 8 (by decide)) (psiNearDec (by decide) S) = p ∧
    psiNearDec (by decide) S ∈ validOneSubgraphs (splitLeftTwoPerm 8 (by decide)) ∧
    Combinatorics.prefCount p 1 = 3 := by
  intro S S' p
  have hS_nc : IsNonCrossingMatching S := by
    rw [isNonCrossingMatching_iff]
    refine ⟨by decide, fun e₁ h₁ e₂ h₂ hne ↦ ?_, fun e₁ h₁ e₂ h₂ ↦ ?_⟩
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> decide
  have hS_val : S ∈ validOneSubgraphs (Combinatorics.decPerm 8) := by
    rw [validOneSubgraphs_decPerm_eq, mem_nonCrossingMatchings]; exact hS_nc
  have hpsi : psiNearDec (by decide) S = S' := by
    rw [psiNearDec_of_mem_left (by decide) hS_nc.isOneSubgraph_decPerm (i := 1)
      (by decide) (by decide)]; decide
  have hpi :
      ⇑(splitLeftTwoPerm 8 (by decide)) = (![7, 6, 5, 4, 3, 2, 0, 1] : Fin 8 → Fin 8) := by
    funext x; fin_cases x <;> apply Fin.ext <;> first
      | (rw [splitLeftTwoPerm_apply_of_lt (by decide) (by decide)]; decide)
      | (rw [splitLeftTwoPerm_apply_of_ge (by decide) (by decide)]; decide)
  have hpf : subToPF (splitLeftTwoPerm 8 (by decide)) (psiNearDec (by decide) S) = p := by
    rw [hpsi]; funext c
    have hinv : (splitLeftTwoPerm 8 (by decide)).symm c =
        (![6, 7, 5, 4, 3, 2, 1, 0] : Fin 8 → Fin 8) c :=
      (splitLeftTwoPerm 8 (by decide)).symm_apply_eq.mpr (by fin_cases c <;> rw [hpi] <;> rfl)
    rw [subToPF_def]; dsimp only; rw [hinv]; fin_cases c <;> decide
  exact ⟨hS_val, hpsi, hpf, psiNearDec_mem_validOneSubgraphs (by decide) hS_val, by decide⟩


end Papers.arxiv_2309_11788
