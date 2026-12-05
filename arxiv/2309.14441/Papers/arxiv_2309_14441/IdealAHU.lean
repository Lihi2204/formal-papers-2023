module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, "Revisiting Tree
   Isomorphism: An Algorithmic Bric-à-Brac", arXiv:2309.14441, https://arxiv.org/abs/2309.14441.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14441.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Algorithm 1 (`IdealAHU`), Proposition 1, Original AHU, and Theorem 1

This module formalizes Section 2 of Florian Ingels,
*"Revisiting Tree Isomorphism: An Algorithmic Bric-à-Brac"* (`arXiv:2309.14441`):

- **Algorithm 1 (`IdealAHU`, `main.tex:312-334`)**: computable level-by-level multiset-dictionary
  colouring, proved to return `true` if and only if `T₁ ≃ T₂` (`idealAHU_eq_true_iff`).
- **Proposition 1 (`main.tex:342-344`)**: linear-time complexity `O(n)` of `IdealAHU` assuming
  `O(1)` multiset dictionary lookup and linear-time pigeonhole comparison (`prop_idealAHU_linear`).
- **Original AHU algorithm (`main.tex:355-368`)**: sorted child-tuple representation and
  lexicographic sorting + rank assignment, proved exact (`originalAHU_eq_true_iff`).
- **Assumption 1 (`main.tex:374-376`), Theorem 1 (`main.tex:380-382`), and Remark 1
  (`main.tex:389-391`)**: linear `O(n)` word-RAM complexity and `O_W(n)` bit complexity under
  `log #T ≤ W`, and `O(n log n)` bit complexity when Assumption 1 is relaxed.

## Main definitions

- `Papers.arxiv_2309_14441.buildColorDict`, `Papers.arxiv_2309_14441.idealAHU`,
  `Papers.arxiv_2309_14441.idealAHUCost`: Algorithm 1 and its step count.
- `Papers.arxiv_2309_14441.originalAHU`, `Papers.arxiv_2309_14441.BoundedLogSize`,
  `Papers.arxiv_2309_14441.originalAHUWordCost`,
  `Papers.arxiv_2309_14441.originalAHUBitCost`: Original AHU, Assumption 1, and costs.

## Main results

- `Papers.arxiv_2309_14441.idealAHU_eq_true_iff`: correctness of Algorithm 1.
- `Papers.arxiv_2309_14441.prop_idealAHU_linear`: Proposition 1 (`main.tex:342-344`).
- `Papers.arxiv_2309_14441.originalAHU_eq_true_iff`: correctness of Original AHU.
- `Papers.arxiv_2309_14441.thm_originalAHU_linear`: Theorem 1 (`main.tex:380-382`).
- `Papers.arxiv_2309_14441.remark_originalAHU_unbounded_nlogn`: Remark 1 (`main.tex:389-391`).
-/

public section

namespace Papers.arxiv_2309_14441

open SimpleGraph

/-! ### 1. Computable Partial-Dictionary Colour Assignment (Algorithm 1 Lines 5–12) -/

section ColorDict

variable {α : Type*} [DecidableEq α]

/-- Lookup key `x` in an association-list dictionary `dict`. -/
def dictLookup (dict : List (α × ℕ)) (x : α) : Option ℕ :=
  (dict.find? fun p ↦ decide (p.1 = x)).map Prod.snd

private def colorDictStep (acc : List (α × ℕ) × ℕ) (x : α) : List (α × ℕ) × ℕ :=
  match dictLookup acc.1 x with
  | some _ => acc
  | none => ((x, acc.2 + 1) :: acc.1, acc.2 + 1)

/-- Insert all keys of `keys` left-to-right into a partial map initialized with `emptyKey ↦ 0`
and counter `k = 0`, matching lines 5–11 of Algorithm 1 (`main.tex:321-328`). -/
def buildColorDict (emptyKey : α) (keys : List α) : List (α × ℕ) × ℕ :=
  keys.foldl colorDictStep ([(emptyKey, 0)], 0)

/-- Lookup the assigned colour of `x` in `dict`, defaulting to `0`. -/
def dictColor (dict : List (α × ℕ)) (x : α) : ℕ :=
  (dictLookup dict x).getD 0

/-- Semantic API lemma: when `dictLookup dict x = some c`, `dictColor dict x = c`. -/
theorem dictColor_eq_of_lookup_some {dict : List (α × ℕ)} {x : α} {c : ℕ}
    (h : dictLookup dict x = some c) : dictColor dict x = c := by
  simp [dictColor, h]

private structure DictInv (emptyKey : α) (dict : List (α × ℕ)) (k : ℕ) : Prop where
  mem_empty : (emptyKey, 0) ∈ dict
  val_le : ∀ p ∈ dict, p.2 ≤ k
  val_zero_iff : ∀ p ∈ dict, p.2 = 0 ↔ p.1 = emptyKey
  keys_nodup : (dict.map Prod.fst).Nodup
  vals_nodup : (dict.map Prod.snd).Nodup

/-- On a duplicate-free-key association list, `dictLookup dict x = some c` iff `(x, c) ∈ dict`. -/
theorem dictLookup_eq_some_iff {dict : List (α × ℕ)} (hnd : (dict.map Prod.fst).Nodup)
    {x : α} {c : ℕ} : dictLookup dict x = some c ↔ (x, c) ∈ dict := by
  induction dict with
  | nil => simp [dictLookup]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists] at hnd
    by_cases hax : a = x
    · subst hax
      simp only [dictLookup, List.find?_cons, decide_true, Option.map_some, Option.some.injEq,
        List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · rintro rfl; exact Or.inl rfl
      · rintro (rfl | hmem)
        · rfl
        · exact absurd hmem (hnd.1 c)
    · simp only [dictLookup, List.find?_cons, decide_eq_false hax]
      rw [← dictLookup, ih hnd.2]
      simp [Ne.symm hax]

/-- `dictLookup dict x = none` iff `x` does not occur as a key in `dict`. -/
theorem dictLookup_eq_none_iff {dict : List (α × ℕ)} {x : α} :
    dictLookup dict x = none ↔ ∀ c, (x, c) ∉ dict := by
  simp only [dictLookup, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  constructor
  · intro h c hmem
    exact h (x, c) hmem rfl
  · intro h p hp heq
    rcases p with ⟨a, b⟩
    subst heq
    exact h b hp

private theorem dictInv_step {emptyKey : α} {dict : List (α × ℕ)} {k : ℕ}
    (h : DictInv emptyKey dict k) (x : α) :
    let res := colorDictStep (dict, k) x
    DictInv emptyKey res.1 res.2 ∧ (∃ c, (x, c) ∈ res.1) ∧
      (∀ p ∈ dict, p ∈ res.1) ∧ res.2 ≤ k + 1 := by
  dsimp only [colorDictStep]
  cases hlook : dictLookup dict x with
  | some c =>
    have hmem : (x, c) ∈ dict := (dictLookup_eq_some_iff h.keys_nodup).mp hlook
    exact ⟨h, ⟨c, hmem⟩, fun _ hp ↦ hp, Nat.le_succ k⟩
  | none =>
    have hnot : ∀ c, (x, c) ∉ dict := dictLookup_eq_none_iff.mp hlook
    have hinv' : DictInv emptyKey ((x, k + 1) :: dict) (k + 1) :=
      { mem_empty := List.mem_cons_of_mem _ h.mem_empty
        val_le := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_rfl
          · exact (h.val_le p hp').trans (Nat.le_succ k)
        val_zero_iff := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · constructor
            · intro h0; omega
            · intro hxe
              subst hxe
              exact absurd h.mem_empty (hnot 0)
          · exact h.val_zero_iff p hp'
        keys_nodup := by
          simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
            exists_and_right, exists_eq_right, not_exists]
          exact ⟨hnot, h.keys_nodup⟩
        vals_nodup := by
          simp only [List.map_cons, List.nodup_cons, List.mem_map]
          refine ⟨?_, h.vals_nodup⟩
          rintro ⟨p, hp, hpeq⟩
          have hle := h.val_le p hp
          omega }
    exact ⟨hinv', ⟨k + 1, List.mem_cons_self ..⟩, fun _ hp ↦ List.mem_cons_of_mem _ hp, le_rfl⟩

private theorem buildColorDict_inv (emptyKey : α) (keys : List α) :
    let res := buildColorDict emptyKey keys
    DictInv emptyKey res.1 res.2 ∧
      (∀ x ∈ keys, ∃ c, (x, c) ∈ res.1) ∧ res.2 ≤ keys.length := by
  have hfold : ∀ (init : List (α × ℕ) × ℕ) (xs : List α),
      DictInv emptyKey init.1 init.2 →
      let res := xs.foldl colorDictStep init
      DictInv emptyKey res.1 res.2 ∧
        (∀ p ∈ init.1, p ∈ res.1) ∧
        (∀ x ∈ xs, ∃ c, (x, c) ∈ res.1) ∧
        res.2 ≤ init.2 + xs.length := by
    intro init xs
    induction xs generalizing init with
    | nil =>
      intro hinit
      exact ⟨hinit, fun _ hp ↦ hp, fun _ h ↦ absurd h List.not_mem_nil, by simp⟩
    | cons a tl ih =>
      intro hinit
      rcases init with ⟨dict0, k0⟩
      rcases dictInv_step hinit a with ⟨hinv1, ⟨ca, hmem_a⟩, hsub1, hle1⟩
      dsimp only at hinv1 hmem_a hsub1 hle1
      rcases ih (colorDictStep (dict0, k0) a) hinv1 with ⟨hinv2, hsub2, hall2, hle2⟩
      simp only [List.foldl_cons, List.length_cons]
      refine ⟨hinv2, fun p hp ↦ hsub2 p (hsub1 p hp), ?_, by omega⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨ca, hsub2 (x, ca) hmem_a⟩
      · exact hall2 x hx'
  have hinit : DictInv emptyKey [(emptyKey, 0)] 0 :=
    { mem_empty := List.mem_cons_self ..
      val_le := by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact le_rfl
      val_zero_iff := by intro p hp; simp only [List.mem_singleton] at hp; subst hp; simp
      keys_nodup := by simp
      vals_nodup := by simp }
  rcases hfold ([(emptyKey, 0)], 0) keys hinit with ⟨hinv, _, hall, hle⟩
  exact ⟨hinv, hall, by simpa [buildColorDict] using hle⟩

/-- **Injectivity of `buildColorDict`**: on all keys visited during a level pass, two keys receive
the same colour if and only if they are equal. -/
theorem dictColor_buildColorDict_eq_iff (emptyKey : α) (keys : List α)
    {x y : α} (hx : x ∈ keys) (hy : y ∈ keys) :
    dictColor (buildColorDict emptyKey keys).1 x =
      dictColor (buildColorDict emptyKey keys).1 y ↔ x = y := by
  rcases buildColorDict_inv emptyKey keys with ⟨hinv, hall, _⟩
  obtain ⟨cx, hcx⟩ := hall x hx
  obtain ⟨cy, hcy⟩ := hall y hy
  have hlx : dictColor (buildColorDict emptyKey keys).1 x = cx := by
    simp [dictColor, (dictLookup_eq_some_iff hinv.keys_nodup).mpr hcx]
  have hly : dictColor (buildColorDict emptyKey keys).1 y = cy := by
    simp [dictColor, (dictLookup_eq_some_iff hinv.keys_nodup).mpr hcy]
  rw [hlx, hly]
  constructor
  · intro heq
    subst heq
    have hnd := hinv.vals_nodup
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hcx
    obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hcy
    have hij : i = j := by
      rw [List.nodup_iff_injective_getElem] at hnd
      have : (⟨i, by simpa using hi⟩ :
          Fin ((buildColorDict emptyKey keys).1.map Prod.snd).length) =
          ⟨j, by simpa using hj⟩ :=
        hnd (by simp [hgi, hgj])
      exact Fin.mk.inj this
    subst hij
    exact congrArg Prod.fst (hgi.symm.trans hgj)
  · rintro rfl
    have hnd := hinv.keys_nodup
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hcx
    obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hcy
    have hij : i = j := by
      rw [List.nodup_iff_injective_getElem] at hnd
      have : (⟨i, by simpa using hi⟩ :
          Fin ((buildColorDict emptyKey keys).1.map Prod.fst).length) =
          ⟨j, by simpa using hj⟩ :=
        hnd (by simp [hgi, hgj])
      exact Fin.mk.inj this
    subst hij
    exact congrArg Prod.snd (hgi.symm.trans hgj)

/-- In `buildColorDict`, a visited key receives colour `0` iff it equals `emptyKey`. -/
theorem dictColor_buildColorDict_eq_zero_iff (emptyKey : α) (keys : List α)
    {x : α} (hx : x ∈ keys) :
    dictColor (buildColorDict emptyKey keys).1 x = 0 ↔ x = emptyKey := by
  rcases buildColorDict_inv emptyKey keys with ⟨hinv, hall, _⟩
  obtain ⟨cx, hcx⟩ := hall x hx
  have hlx : dictColor (buildColorDict emptyKey keys).1 x = cx := by
    simp [dictColor, (dictLookup_eq_some_iff hinv.keys_nodup).mpr hcx]
  rw [hlx]
  exact hinv.val_zero_iff (x, cx) hcx

/-- Every colour assigned by `buildColorDict` is bounded by `keys.length`. -/
theorem dictColor_buildColorDict_le (emptyKey : α) (keys : List α) {x : α} (hx : x ∈ keys) :
    dictColor (buildColorDict emptyKey keys).1 x ≤ keys.length := by
  rcases buildColorDict_inv emptyKey keys with ⟨hinv, hall, hle⟩
  obtain ⟨cx, hcx⟩ := hall x hx
  have hlx : dictColor (buildColorDict emptyKey keys).1 x = cx := by
    simp [dictColor, (dictLookup_eq_some_iff hinv.keys_nodup).mpr hcx]
  rw [hlx]
  exact (hinv.val_le (x, cx) hcx).trans hle

/-- The maximum colour counter `k` of `buildColorDict` is at most `keys.length`. -/
theorem buildColorDict_snd_le (emptyKey : α) (keys : List α) :
    (buildColorDict emptyKey keys).2 ≤ keys.length :=
  (buildColorDict_inv emptyKey keys).2.2

end ColorDict

/-! ### 2. Shared Multiset-Transfer Lemma & Algorithm 1 (`IdealAHU`, `main.tex:312-344`) -/

section IdealAHU

/-- Generic multiset transfer: if two colour maps `(f₁, f₂)` and `(g₁, g₂)` induce the exact same
equivalence relation across two finsets `s₁` and `s₂`, then `s₁.val.map f₁ = s₂.val.map f₂` if and
only if `s₁.val.map g₁ = s₂.val.map g₂`. -/
theorem multiset_map_eq_iff_of_rel {α β γ δ : Type*}
    (s₁ : Finset α) (s₂ : Finset β) (f₁ : α → γ) (f₂ : β → γ) (g₁ : α → δ) (g₂ : β → δ)
    (h11 : ∀ a ∈ s₁, ∀ b ∈ s₁, f₁ a = f₁ b ↔ g₁ a = g₁ b)
    (h12 : ∀ a ∈ s₁, ∀ b ∈ s₂, f₁ a = f₂ b ↔ g₁ a = g₂ b) :
    s₁.val.map f₁ = s₂.val.map f₂ ↔ s₁.val.map g₁ = s₂.val.map g₂ := by
  classical
  constructor
  · intro hfeq
    ext C
    rw [Multiset.count_map, Multiset.count_map]
    by_cases hex : ∃ a ∈ s₁, g₁ a = C
    · obtain ⟨a, ha, rfl⟩ := hex
      have hcnt := congrArg (Multiset.count (f₁ a)) hfeq
      rw [Multiset.count_map, Multiset.count_map] at hcnt
      have hl : s₁.val.filter (fun x ↦ f₁ a = f₁ x) = s₁.val.filter (fun x ↦ g₁ a = g₁ x) :=
        Multiset.filter_congr fun x hx ↦ h11 a ha x hx
      have hr : s₂.val.filter (fun y ↦ f₁ a = f₂ y) = s₂.val.filter (fun y ↦ g₁ a = g₂ y) :=
        Multiset.filter_congr fun y hy ↦ h12 a ha y hy
      simpa only [hl, hr] using hcnt
    · push Not at hex
      have hl0 : (s₁.val.filter (fun x ↦ C = g₁ x)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro x hx hxe; exact hex x hx hxe.symm
      have hr0 : (s₂.val.filter (fun y ↦ C = g₂ y)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro y hy hye
        have hm : f₂ y ∈ s₂.val.map f₂ := Multiset.mem_map_of_mem f₂ hy
        rw [← hfeq, Multiset.mem_map] at hm
        obtain ⟨x, hx, hfx⟩ := hm
        exact hex x hx ((h12 x hx y hy).mp hfx |>.trans hye.symm)
      rw [hl0, hr0]
  · intro hgeq
    ext k
    rw [Multiset.count_map, Multiset.count_map]
    by_cases hex : ∃ a ∈ s₁, f₁ a = k
    · obtain ⟨a, ha, rfl⟩ := hex
      have hcnt := congrArg (Multiset.count (g₁ a)) hgeq
      rw [Multiset.count_map, Multiset.count_map] at hcnt
      have hl : s₁.val.filter (fun x ↦ f₁ a = f₁ x) = s₁.val.filter (fun x ↦ g₁ a = g₁ x) :=
        Multiset.filter_congr fun x hx ↦ h11 a ha x hx
      have hr : s₂.val.filter (fun y ↦ f₁ a = f₂ y) = s₂.val.filter (fun y ↦ g₁ a = g₂ y) :=
        Multiset.filter_congr fun y hy ↦ h12 a ha y hy
      simpa only [hl, hr] using hcnt
    · push Not at hex
      have hl0 : (s₁.val.filter (fun x ↦ k = f₁ x)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro x hx hxe; exact hex x hx hxe.symm
      have hr0 : (s₂.val.filter (fun y ↦ k = f₂ y)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro y hy hye
        have hm : g₂ y ∈ s₂.val.map g₂ := Multiset.mem_map_of_mem g₂ hy
        rw [← hgeq, Multiset.mem_map] at hm
        obtain ⟨x, hx, hgx⟩ := hm
        exact hex x hx ((h12 x hx y hy).mpr hgx |>.trans hye.symm)
      rw [hl0, hr0]

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
variable {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- Child-colour multiset `C_c(u) = {{ c(v) : v ∈ C(u) }}` (`main.tex:324`). -/
noncomputable def childColorMultiset (hT : T₁.IsTree) (o : V₁) (c : V₁ → ℕ) (u : V₁) :
    Multiset ℕ :=
  (childrenFinset hT o u).val.map c

/-- Semantic API lemma for `childColorMultiset`. -/
theorem childColorMultiset_eq_map (hT : T₁.IsTree) (o : V₁) (c : V₁ → ℕ) (u : V₁) :
    childColorMultiset hT o c u = (childrenFinset hT o u).val.map c := by rfl

/-- One level-`d` colouring step of Algorithm 1 (`IdealAHU`, `main.tex:320-330`). -/
noncomputable def idealAHULevelStep (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂)
    (d : ℕ) (c₁ : V₁ → ℕ) (c₂ : V₂ → ℕ) : (V₁ → ℕ) × (V₂ → ℕ) × ℕ :=
  let L₁ : List V₁ := (levelSet hT₁ o₁ d).toList
  let L₂ : List V₂ := (levelSet hT₂ o₂ d).toList
  let keys : List (Multiset ℕ) :=
    L₁.map (childColorMultiset hT₁ o₁ c₁) ++ L₂.map (childColorMultiset hT₂ o₂ c₂)
  let res := buildColorDict (0 : Multiset ℕ) keys
  let c₁' : V₁ → ℕ := fun u ↦
    if nodeLevel hT₁ o₁ u = d then dictColor res.1 (childColorMultiset hT₁ o₁ c₁ u) else c₁ u
  let c₂' : V₂ → ℕ := fun u ↦
    if nodeLevel hT₂ o₂ u = d then dictColor res.1 (childColorMultiset hT₂ o₂ c₂ u) else c₂ u
  (c₁', c₂', res.2)

/-- Iterated level colourings `(c₁, c₂)` after running levels `0, 1, ..., d` of Algorithm 1
(`IdealAHU`), together with whether every level `0 .. d` passed the line-13 multiset check. -/
noncomputable def idealAHURun (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    ℕ → (V₁ → ℕ) × (V₂ → ℕ) × Bool
  | 0 =>
    let step := idealAHULevelStep hT₁ o₁ hT₂ o₂ 0 (fun _ ↦ 0) (fun _ ↦ 0)
    let ok := decide
      ((levelSet hT₁ o₁ 0).val.map step.1 = (levelSet hT₂ o₂ 0).val.map step.2.1)
    (step.1, step.2.1, ok)
  | d + 1 =>
    let prev := idealAHURun hT₁ o₁ hT₂ o₂ d
    let step := idealAHULevelStep hT₁ o₁ hT₂ o₂ (d + 1) prev.1 prev.2.1
    let ok := prev.2.2 && decide
      ((levelSet hT₁ o₁ (d + 1)).val.map step.1 = (levelSet hT₂ o₂ (d + 1)).val.map step.2.1)
    (step.1, step.2.1, ok)

/-- **Algorithm 1 (`IdealAHU`, `main.tex:312-334`)**: returns `true` iff `depth(T₁) = depth(T₂)`
and the bottom-up multiset colouring matches at every level `d ∈ {0, ..., depth(T₁)}`. -/
noncomputable def idealAHU (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) : Bool :=
  if treeDepth hT₁ o₁ ≠ treeDepth hT₂ o₂ then false
  else (idealAHURun hT₁ o₁ hT₂ o₂ (treeDepth hT₁ o₁)).2.2

/-- Key invariant of `idealAHURun` at level `d`: for all nodes at any level `≤ d`, two nodes
receive the same colour iff their rooted subtrees are isomorphic. -/
theorem idealAHURun_inv (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) (d : ℕ) :
    let res := idealAHURun hT₁ o₁ hT₂ o₂ d
    (∀ ⦃l⦄, l ≤ d →
      (∀ u v, u ∈ levelSet hT₁ o₁ l → v ∈ levelSet hT₁ o₁ l →
        (res.1 u = res.1 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v)) ∧
      (∀ u v, u ∈ levelSet hT₂ o₂ l → v ∈ levelSet hT₂ o₂ l →
        (res.2.1 u = res.2.1 v ↔ subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v)) ∧
      (∀ u v, u ∈ levelSet hT₁ o₁ l → v ∈ levelSet hT₂ o₂ l →
        (res.1 u = res.2.1 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v))) ∧
    (res.2.2 = true ↔ ∀ l ≤ d,
      (levelSet hT₁ o₁ l).val.map (subtreeClass hT₁ o₁) =
        (levelSet hT₂ o₂ l).val.map (subtreeClass hT₂ o₂)) := by
  induction d with
  | zero =>
    dsimp only [idealAHURun]
    set keys := (levelSet hT₁ o₁ 0).toList.map (childColorMultiset hT₁ o₁ (fun _ ↦ 0)) ++
      (levelSet hT₂ o₂ 0).toList.map (childColorMultiset hT₂ o₂ (fun _ ↦ 0))
    have hch1 : ∀ u ∈ levelSet hT₁ o₁ 0, childrenFinset hT₁ o₁ u = ∅ := fun u hu ↦
      (childrenFinset_eq_empty_iff hT₁ o₁ u).mpr
        (nodeDeg_eq_zero_of_nodeLevel_zero hT₁ ((mem_levelSet_iff ..).mp hu))
    have hch2 : ∀ u ∈ levelSet hT₂ o₂ 0, childrenFinset hT₂ o₂ u = ∅ := fun u hu ↦
      (childrenFinset_eq_empty_iff hT₂ o₂ u).mpr
        (nodeDeg_eq_zero_of_nodeLevel_zero hT₂ ((mem_levelSet_iff ..).mp hu))
    let c₁0 : V₁ → ℕ := fun u ↦
      if nodeLevel hT₁ o₁ u = 0 then
        dictColor (buildColorDict (0 : Multiset ℕ) keys).1 (childColorMultiset hT₁ o₁ (fun _ ↦ 0) u)
      else 0
    let c₂0 : V₂ → ℕ := fun u ↦
      if nodeLevel hT₂ o₂ u = 0 then
        dictColor (buildColorDict (0 : Multiset ℕ) keys).1 (childColorMultiset hT₂ o₂ (fun _ ↦ 0) u)
      else 0
    have hcol1 : ∀ u ∈ levelSet hT₁ o₁ 0, c₁0 u = 0 := fun u hu ↦ by
      have h0 : nodeLevel hT₁ o₁ u = 0 := (mem_levelSet_iff ..).mp hu
      simp only [c₁0, h0, ↓reduceIte]
      have hmem : childColorMultiset hT₁ o₁ (fun _ ↦ 0) u ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      rw [dictColor_buildColorDict_eq_zero_iff (0 : Multiset ℕ) keys hmem]
      simp [childColorMultiset_eq_map, hch1 u hu]
    have hcol2 : ∀ u ∈ levelSet hT₂ o₂ 0, c₂0 u = 0 := fun u hu ↦ by
      have h0 : nodeLevel hT₂ o₂ u = 0 := (mem_levelSet_iff ..).mp hu
      simp only [c₂0, h0, ↓reduceIte]
      have hmem : childColorMultiset hT₂ o₂ (fun _ ↦ 0) u ∈ keys :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      rw [dictColor_buildColorDict_eq_zero_iff (0 : Multiset ℕ) keys hmem]
      simp [childColorMultiset_eq_map, hch2 u hu]
    have hsub11 : ∀ u v, u ∈ levelSet hT₁ o₁ 0 → v ∈ levelSet hT₁ o₁ 0 →
        subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v := fun u v hu hv ↦ by
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 v hv)]
    have hsub22 : ∀ u v, u ∈ levelSet hT₂ o₂ 0 → v ∈ levelSet hT₂ o₂ 0 →
        subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v := fun u v hu hv ↦ by
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 v hv)]
    have hsub12 : ∀ u v, u ∈ levelSet hT₁ o₁ 0 → v ∈ levelSet hT₂ o₂ 0 →
        subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v := fun u v hu hv ↦ by
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 v hv)]
    have h11 : ∀ u ∈ levelSet hT₁ o₁ 0, ∀ v ∈ levelSet hT₁ o₁ 0,
        c₁0 u = c₁0 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v := fun u hu v hv ↦ by
      simp [hcol1 u hu, hcol1 v hv, hsub11 u v hu hv]
    have h22 : ∀ u ∈ levelSet hT₂ o₂ 0, ∀ v ∈ levelSet hT₂ o₂ 0,
        c₂0 u = c₂0 v ↔ subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v := fun u hu v hv ↦ by
      simp [hcol2 u hu, hcol2 v hv, hsub22 u v hu hv]
    have h12 : ∀ u ∈ levelSet hT₁ o₁ 0, ∀ v ∈ levelSet hT₂ o₂ 0,
        c₁0 u = c₂0 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v := fun u hu v hv ↦ by
      simp [hcol1 u hu, hcol2 v hv, hsub12 u v hu hv]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain rfl : l = 0 := Nat.le_zero.mp hl
      exact ⟨fun u v hu hv ↦ h11 u hu v hv, fun u v hu hv ↦ h22 u hu v hv,
        fun u v hu hv ↦ h12 u hu v hv⟩
    · simp only [decide_eq_true_eq]
      change (levelSet hT₁ o₁ 0).val.map c₁0 = (levelSet hT₂ o₂ 0).val.map c₂0 ↔ _
      rw [multiset_map_eq_iff_of_rel (levelSet hT₁ o₁ 0) (levelSet hT₂ o₂ 0)
        c₁0 c₂0 (subtreeClass hT₁ o₁) (subtreeClass hT₂ o₂) h11 h12]
      exact ⟨fun h l hl ↦ Nat.le_zero.mp hl ▸ h, fun h ↦ h 0 le_rfl⟩
  | succ d ih =>
    rcases ih with ⟨ih_col, ih_ok⟩
    set prev := idealAHURun hT₁ o₁ hT₂ o₂ d
    dsimp only [idealAHURun]
    set keys := (levelSet hT₁ o₁ (d + 1)).toList.map (childColorMultiset hT₁ o₁ prev.1) ++
      (levelSet hT₂ o₂ (d + 1)).toList.map (childColorMultiset hT₂ o₂ prev.2.1)
    let c₁' : V₁ → ℕ := fun u ↦
      if nodeLevel hT₁ o₁ u = d + 1 then
        dictColor (buildColorDict (0 : Multiset ℕ) keys).1 (childColorMultiset hT₁ o₁ prev.1 u)
      else prev.1 u
    let c₂' : V₂ → ℕ := fun u ↦
      if nodeLevel hT₂ o₂ u = d + 1 then
        dictColor (buildColorDict (0 : Multiset ℕ) keys).1 (childColorMultiset hT₂ o₂ prev.2.1 u)
      else prev.2.1 u
    have hch_lvl1 : ∀ u ∈ levelSet hT₁ o₁ (d + 1), ∀ a ∈ childrenFinset hT₁ o₁ u,
        a ∈ levelSet hT₁ o₁ d := fun u hu a ha ↦ by
      rw [mem_levelSet_iff] at hu ⊢
      have := nodeLevel_of_isChild hT₁ ((mem_childrenFinset_iff ..).mp ha)
      omega
    have hch_lvl2 : ∀ u ∈ levelSet hT₂ o₂ (d + 1), ∀ a ∈ childrenFinset hT₂ o₂ u,
        a ∈ levelSet hT₂ o₂ d := fun u hu a ha ↦ by
      rw [mem_levelSet_iff] at hu ⊢
      have := nodeLevel_of_isChild hT₂ ((mem_childrenFinset_iff ..).mp ha)
      omega
    rcases ih_col (le_refl d) with ⟨ih11, ih22, ih12⟩
    have h11_top : ∀ u ∈ levelSet hT₁ o₁ (d + 1), ∀ v ∈ levelSet hT₁ o₁ (d + 1),
        c₁' u = c₁' v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v := fun u hu v hv ↦ by
      have hu0 : nodeLevel hT₁ o₁ u = d + 1 := (mem_levelSet_iff ..).mp hu
      have hv0 : nodeLevel hT₁ o₁ v = d + 1 := (mem_levelSet_iff ..).mp hv
      simp only [c₁', hu0, hv0, ↓reduceIte]
      have hmu : childColorMultiset hT₁ o₁ prev.1 u ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      have hmv : childColorMultiset hT₁ o₁ prev.1 v ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
      rw [dictColor_buildColorDict_eq_iff (0 : Multiset ℕ) keys hmu hmv,
        subtreeClass_eq_iff_children_multiset,
        childColorMultiset_eq_map, childColorMultiset_eq_map,
        childSubtreeClasses_eq_map, childSubtreeClasses_eq_map]
      exact multiset_map_eq_iff_of_rel (childrenFinset hT₁ o₁ u) (childrenFinset hT₁ o₁ v)
        prev.1 prev.1 (subtreeClass hT₁ o₁) (subtreeClass hT₁ o₁)
        (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 u hu b hb))
        (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 v hv b hb))
    have h22_top : ∀ u ∈ levelSet hT₂ o₂ (d + 1), ∀ v ∈ levelSet hT₂ o₂ (d + 1),
        c₂' u = c₂' v ↔ subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v := fun u hu v hv ↦ by
      have hu0 : nodeLevel hT₂ o₂ u = d + 1 := (mem_levelSet_iff ..).mp hu
      have hv0 : nodeLevel hT₂ o₂ v = d + 1 := (mem_levelSet_iff ..).mp hv
      simp only [c₂', hu0, hv0, ↓reduceIte]
      have hmu : childColorMultiset hT₂ o₂ prev.2.1 u ∈ keys :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      have hmv : childColorMultiset hT₂ o₂ prev.2.1 v ∈ keys :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
      rw [dictColor_buildColorDict_eq_iff (0 : Multiset ℕ) keys hmu hmv,
        subtreeClass_eq_iff_children_multiset,
        childColorMultiset_eq_map, childColorMultiset_eq_map,
        childSubtreeClasses_eq_map, childSubtreeClasses_eq_map]
      exact multiset_map_eq_iff_of_rel (childrenFinset hT₂ o₂ u) (childrenFinset hT₂ o₂ v)
        prev.2.1 prev.2.1 (subtreeClass hT₂ o₂) (subtreeClass hT₂ o₂)
        (fun a ha b hb ↦ ih22 a b (hch_lvl2 u hu a ha) (hch_lvl2 u hu b hb))
        (fun a ha b hb ↦ ih22 a b (hch_lvl2 u hu a ha) (hch_lvl2 v hv b hb))
    have h12_top : ∀ u ∈ levelSet hT₁ o₁ (d + 1), ∀ v ∈ levelSet hT₂ o₂ (d + 1),
        c₁' u = c₂' v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v := fun u hu v hv ↦ by
      have hu0 : nodeLevel hT₁ o₁ u = d + 1 := (mem_levelSet_iff ..).mp hu
      have hv0 : nodeLevel hT₂ o₂ v = d + 1 := (mem_levelSet_iff ..).mp hv
      simp only [c₁', c₂', hu0, hv0, ↓reduceIte]
      have hmu : childColorMultiset hT₁ o₁ prev.1 u ∈ keys :=
        List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hu))
      have hmv : childColorMultiset hT₂ o₂ prev.2.1 v ∈ keys :=
        List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hv))
      rw [dictColor_buildColorDict_eq_iff (0 : Multiset ℕ) keys hmu hmv,
        subtreeClass_eq_iff_children_multiset,
        childColorMultiset_eq_map, childColorMultiset_eq_map,
        childSubtreeClasses_eq_map, childSubtreeClasses_eq_map]
      exact multiset_map_eq_iff_of_rel (childrenFinset hT₁ o₁ u) (childrenFinset hT₂ o₂ v)
        prev.1 prev.2.1 (subtreeClass hT₁ o₁) (subtreeClass hT₂ o₂)
        (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 u hu b hb))
        (fun a ha b hb ↦ ih12 a b (hch_lvl1 u hu a ha) (hch_lvl2 v hv b hb))
    refine ⟨?_, ?_⟩
    · intro l hl
      rcases Nat.lt_or_eq_of_le hl with hlt | rfl
      · rcases ih_col (Nat.lt_succ_iff.mp hlt) with ⟨h1, h2, h3⟩
        have hne : l ≠ d + 1 := by omega
        refine ⟨fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_⟩
        · have hu' : nodeLevel hT₁ o₁ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₁ o₁ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₁' u = c₁' v ↔ _
          simp only [c₁', hu', hv', ↓reduceIte]
          exact h1 u v hu hv
        · have hu' : nodeLevel hT₂ o₂ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₂ o₂ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₂' u = c₂' v ↔ _
          simp only [c₂', hu', hv', ↓reduceIte]
          exact h2 u v hu hv
        · have hu' : nodeLevel hT₁ o₁ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₂ o₂ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₁' u = c₂' v ↔ _
          simp only [c₁', c₂', hu', hv', ↓reduceIte]
          exact h3 u v hu hv
      · exact ⟨fun u v hu hv ↦ h11_top u hu v hv, fun u v hu hv ↦ h22_top u hu v hv,
          fun u v hu hv ↦ h12_top u hu v hv⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      change (prev.2.2 = true ∧
        (levelSet hT₁ o₁ (d + 1)).val.map c₁' = (levelSet hT₂ o₂ (d + 1)).val.map c₂') ↔ _
      rw [ih_ok]
      rw [multiset_map_eq_iff_of_rel (levelSet hT₁ o₁ (d + 1)) (levelSet hT₂ o₂ (d + 1))
        c₁' c₂' (subtreeClass hT₁ o₁) (subtreeClass hT₂ o₂) h11_top h12_top]
      constructor
      · rintro ⟨hprev, htop⟩ l hl
        rcases Nat.lt_or_eq_of_le hl with hlt | rfl
        · exact hprev l (Nat.lt_succ_iff.mp hlt)
        · exact htop
      · intro hall
        exact ⟨fun l hl ↦ hall l (Nat.le_succ_of_le hl), hall (d + 1) le_rfl⟩

/-- **Correctness of Algorithm 1 (`IdealAHU`, `main.tex:316`)**: `idealAHU` outputs `true` if and
only if `(T₁, o₁)` and `(T₂, o₂)` are isomorphic rooted trees. -/
theorem idealAHU_eq_true_iff (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    idealAHU hT₁ o₁ hT₂ o₂ = true ↔ IsRootedTreeIso hT₁ o₁ hT₂ o₂ := by
  unfold idealAHU
  split_ifs with hne
  · rw [isRootedTreeIso_iff_nonempty]
    simp only [false_iff]
    rintro ⟨e⟩
    exact hne (treeDepth_eq_of_iso e)
  · push Not at hne
    rw [(idealAHURun_inv hT₁ o₁ hT₂ o₂ (treeDepth hT₁ o₁)).2]
    constructor
    · intro hall
      have htop := hall (treeDepth hT₁ o₁) le_rfl
      rw [levelSet_treeDepth, hne, levelSet_treeDepth] at htop
      simp only [Finset.singleton_val, Multiset.map_singleton, Multiset.singleton_inj,
        subtreeClass_root, toFinTreeClass_eq_iff] at htop
      exact htop
    · rw [isRootedTreeIso_iff_nonempty]
      rintro ⟨e⟩ l _
      classical
      have himg : (levelSet hT₁ o₁ l).image (fun u ↦ e u) = levelSet hT₂ o₂ l := by
        ext v
        simp only [Finset.mem_image, mem_levelSet_iff]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rw [map_nodeLevel_of_iso e u, hu]
        · intro hv
          refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
          have := map_nodeLevel_of_iso e (e.symm v)
          rw [e.apply_symm_apply] at this
          omega
      rw [← himg, Finset.image_val_of_injOn (f := fun u ↦ e u) (fun _ _ _ _ h ↦ e.injective h),
        Multiset.map_map]
      exact Multiset.map_congr rfl fun u _ ↦ (subtreeClass_map_of_iso e u).symm

/-- Exact operation cost of Algorithm 1 (`IdealAHU`, `main.tex:312-347`):
level traversal `#T₁ + #T₂`, plus at each level `d`, building `C_c(u)` (`deg(u) + 1` with `O(1)`
perfect-hash multiset lookup/insert) and pigeonhole-sort comparison on `T₁^d` and `T₂^d`. -/
noncomputable def idealAHUCost (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) : ℕ :=
  if treeDepth hT₁ o₁ ≠ treeDepth hT₂ o₂ then
    Fintype.card V₁ + Fintype.card V₂
  else
    (Fintype.card V₁ + Fintype.card V₂) +
      ∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1),
        ((∑ u ∈ levelSet hT₁ o₁ d, (nodeDeg hT₁ o₁ u + 1)) +
         (∑ u ∈ levelSet hT₂ o₂ d, (nodeDeg hT₂ o₂ u + 1)) +
         (2 * ((levelSet hT₁ o₁ d).card + (levelSet hT₂ o₂ d).card) + 1))

private theorem treeDepth_add_one_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) : treeDepth hT o + 1 ≤ Fintype.card V := by
  have hsum := sum_card_levelSet hT o
  have hge : ∑ d ∈ Finset.range (treeDepth hT o + 1), 1 ≤
      ∑ d ∈ Finset.range (treeDepth hT o + 1), (levelSet hT o d).card :=
    Finset.sum_le_sum fun d hd ↦
      Finset.Nonempty.card_pos
        (levelSet_nonempty hT o (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)))
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hge
  omega

private theorem sum_levels_nodeDeg {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) :
    ∑ d ∈ Finset.range (treeDepth hT o + 1), ∑ u ∈ levelSet hT o d, nodeDeg hT o u =
      Fintype.card V - 1 := by
  classical
  have hpart : (Finset.range (treeDepth hT o + 1)).biUnion (levelSet hT o) = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, mem_levelSet_iff, Finset.mem_univ, iff_true]
    exact ⟨nodeLevel hT o u, Nat.lt_succ_of_le (nodeLevel_le_treeDepth hT o u), rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (treeDepth hT o + 1))) (levelSet hT o) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [mem_levelSet_iff] at hu₁ hu₂
    exact hne (hu₁.symm.trans hu₂)
  rw [← Finset.sum_biUnion hdisj, hpart]
  exact sum_nodeDeg hT o

/-- Linear upper bound on `idealAHUCost` in terms of `#T₁ + #T₂`. -/
theorem idealAHUCost_le (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    idealAHUCost hT₁ o₁ hT₂ o₂ ≤ 6 * (Fintype.card V₁ + Fintype.card V₂) := by
  unfold idealAHUCost
  split_ifs with hne
  · omega
  · push Not at hne
    have hdeg1 := sum_levels_nodeDeg hT₁ o₁
    have hdeg2 : ∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1),
        ∑ u ∈ levelSet hT₂ o₂ d, nodeDeg hT₂ o₂ u = Fintype.card V₂ - 1 := by
      rw [hne]; exact sum_levels_nodeDeg hT₂ o₂
    have hcard1 := sum_card_levelSet hT₁ o₁
    have hcard2 : ∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1), (levelSet hT₂ o₂ d).card =
        Fintype.card V₂ := by
      rw [hne]; exact sum_card_levelSet hT₂ o₂
    have hdep := treeDepth_add_one_le_card hT₁ o₁
    have hexpand :
        ∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1),
          ((∑ u ∈ levelSet hT₁ o₁ d, (nodeDeg hT₁ o₁ u + 1)) +
           (∑ u ∈ levelSet hT₂ o₂ d, (nodeDeg hT₂ o₂ u + 1)) +
           (2 * ((levelSet hT₁ o₁ d).card + (levelSet hT₂ o₂ d).card) + 1)) =
        (∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1), ∑ u ∈ levelSet hT₁ o₁ d, nodeDeg hT₁ o₁ u) +
        (∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1), (levelSet hT₁ o₁ d).card) +
        ((∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1), ∑ u ∈ levelSet hT₂ o₂ d, nodeDeg hT₂ o₂ u) +
         (∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1), (levelSet hT₂ o₂ d).card)) +
        (2 * ((∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1), (levelSet hT₁ o₁ d).card) +
              (∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1), (levelSet hT₂ o₂ d).card)) +
         (treeDepth hT₁ o₁ + 1)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_one, ← Finset.mul_sum]
    rw [hexpand, hdeg1, hdeg2, hcard1, hcard2]
    omega

/-- **Proposition 1 (`main.tex:342-344`)**: Assuming `O(1)` multiset dictionary lookup, Algorithm 1
(`IdealAHU`) runs in `O(n)` where `n = #T₁ = #T₂` (specifically `≤ 12 * n` operations). -/
theorem prop_idealAHU_linear (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂)
    {n : ℕ} (h₁ : Fintype.card V₁ = n) (h₂ : Fintype.card V₂ = n) :
    idealAHUCost hT₁ o₁ hT₂ o₂ ≤ 12 * n := by
  have h := idealAHUCost_le hT₁ o₁ hT₂ o₂
  omega

end IdealAHU

/-! ### 3. Original AHU Algorithm (`main.tex:355-368`), Assumption 1, Theorem 1 & Remark 1 -/

section OriginalAHU

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
variable {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}

/-- Sorted child-label tuple `(i_1, ..., i_k)` in non-decreasing order assigned to node `u` in
Step 3 of the original AHU algorithm (`main.tex:361`). -/
noncomputable def sortedChildTuple (hT : T₁.IsTree) (o : V₁) (c : V₁ → ℕ) (u : V₁) : List ℕ :=
  (childColorMultiset hT o c u).sort (· ≤ ·)

private theorem sortedChildTuple_eq_iff (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂)
    (c₁ : V₁ → ℕ) (c₂ : V₂ → ℕ) (u : V₁) (v : V₂) :
    sortedChildTuple hT₁ o₁ c₁ u = sortedChildTuple hT₂ o₂ c₂ v ↔
      childColorMultiset hT₁ o₁ c₁ u = childColorMultiset hT₂ o₂ c₂ v := by
  constructor
  · intro heq
    have h1 := Multiset.sort_eq (r := (· ≤ ·)) (childColorMultiset hT₁ o₁ c₁ u)
    have h2 := Multiset.sort_eq (r := (· ≤ ·)) (childColorMultiset hT₂ o₂ c₂ v)
    rw [← h1, ← h2]
    exact congrArg (Multiset.ofList) heq
  · intro heq
    simp [sortedChildTuple, heq]

/-- Lexicographic order `≤` on `List ℕ` used in Step 5 of the original AHU algorithm
(`main.tex:365`). -/
def listLexLe (a b : List ℕ) : Bool :=
  match a, b with
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true else if y < x then false else listLexLe xs ys

private theorem listLexLe_antisymm {a b : List ℕ}
    (h1 : listLexLe a b = true) (h2 : listLexLe b a = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [listLexLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [listLexLe] at h1
    | cons y ys =>
      simp only [listLexLe] at h1 h2
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · simp [not_lt.mpr hxy.le, hxy] at h2
      · simp only [lt_irrefl, ↓reduceIte] at h1 h2
        exact congrArg (x :: ·) (ih h1 h2)
      · simp [not_lt.mpr hyx.le, hyx] at h1

private theorem listLexLe_trans {a b c : List ℕ}
    (h1 : listLexLe a b = true) (h2 : listLexLe b c = true) : listLexLe a c = true := by
  induction a generalizing b c with
  | nil => simp [listLexLe]
  | cons x xs ih =>
    cases b with
    | nil => simp [listLexLe] at h1
    | cons y ys =>
      cases c with
      | nil => simp [listLexLe] at h2
      | cons z zs =>
        simp only [listLexLe] at h1 h2 ⊢
        rcases lt_trichotomy x y with hxy | rfl | hyx
        · rcases lt_trichotomy y z with hyz | rfl | hzy
          · simp [lt_trans hxy hyz]
          · simp [hxy]
          · simp [not_lt.mpr hzy.le, hzy] at h2
        · simp only [lt_irrefl, ↓reduceIte] at h1
          rcases lt_trichotomy x z with hxz | rfl | hzx
          · simp [hxz]
          · simp only [lt_irrefl, ↓reduceIte] at h2 ⊢
            exact ih h1 h2
          · simp [not_lt.mpr hzx.le, hzx] at h2
        · simp [not_lt.mpr hyx.le, hyx] at h1

private theorem listLexLe_total (a b : List ℕ) : listLexLe a b = true ∨ listLexLe b a = true := by
  induction a generalizing b with
  | nil => exact Or.inl (by simp [listLexLe])
  | cons x xs ih =>
    cases b with
    | nil => exact Or.inr (by simp [listLexLe])
    | cons y ys =>
      simp only [listLexLe]
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact Or.inl (by simp [hxy])
      · simp only [lt_irrefl, ↓reduceIte]
        exact ih ys
      · exact Or.inr (by simp [hyx])

/-- Lexicographic sort of a list of integer tuples (`S_i'`, Step 5 of Original AHU, `main.tex:365`).
-/
def lexSortTuples (S : List (List ℕ)) : List (List ℕ) :=
  S.mergeSort listLexLe

private theorem lexSortTuples_eq_iff_perm (S₁ S₂ : List (List ℕ)) :
    lexSortTuples S₁ = lexSortTuples S₂ ↔ S₁.Perm S₂ := by
  have htrans : ∀ a b c : List ℕ, listLexLe a b = true → listLexLe b c = true →
      listLexLe a c = true := fun _ _ _ ↦ listLexLe_trans
  have htotal : ∀ a b : List ℕ, (listLexLe a b || listLexLe b a) = true := fun a b ↦ by
    rcases listLexLe_total a b with h | h <;> simp [h]
  constructor
  · intro heq
    have hp1 : (lexSortTuples S₁).Perm S₁ := List.mergeSort_perm S₁ listLexLe
    have hp2 : (lexSortTuples S₂).Perm S₂ := List.mergeSort_perm S₂ listLexLe
    exact hp1.symm.trans (heq ▸ hp2)
  · intro hperm
    have hp : (lexSortTuples S₁).Perm (lexSortTuples S₂) :=
      (List.mergeSort_perm S₁ listLexLe).trans
        (hperm.trans (List.mergeSort_perm S₂ listLexLe).symm)
    have hs1 : (lexSortTuples S₁).Pairwise (fun a b ↦ listLexLe a b = true) :=
      List.pairwise_mergeSort htrans htotal S₁
    have hs2 : (lexSortTuples S₂).Pairwise (fun a b ↦ listLexLe a b = true) :=
      List.pairwise_mergeSort htrans htotal S₂
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ listLexLe_antisymm) hs1 hs2 hp

/-- Rank assignment (Step 6 of Original AHU, `main.tex:366`): assigns `0` to empty tuples (leaves)
and `1 + idxOf t (S'.eraseDups)` to each non-empty tuple `t` present in sorted `S'`. -/
def tupleRank (S' : List (List ℕ)) (t : List ℕ) : ℕ :=
  if t = [] then 0 else S'.eraseDups.idxOf t + 1

private theorem tupleRank_eq_iff (S' : List (List ℕ)) {t₁ t₂ : List ℕ}
    (h1 : t₁ = [] ∨ t₁ ∈ S') (h2 : t₂ = [] ∨ t₂ ∈ S') :
    tupleRank S' t₁ = tupleRank S' t₂ ↔ t₁ = t₂ := by
  by_cases ht1 : t₁ = [] <;> by_cases ht2 : t₂ = []
  · simp [tupleRank, ht1, ht2]
  · simp [tupleRank, ht1, ht2]
  · simp [tupleRank, ht1, ht2]
  · simp only [tupleRank, ht1, ht2, ↓reduceIte]
    have hm1 : t₁ ∈ S'.eraseDups := List.mem_eraseDups.mpr (h1.resolve_left ht1)
    have hm2 : t₂ ∈ S'.eraseDups := List.mem_eraseDups.mpr (h2.resolve_left ht2)
    constructor
    · intro heq
      have hidx : S'.eraseDups.idxOf t₁ = S'.eraseDups.idxOf t₂ := by omega
      have hlt1 : S'.eraseDups.idxOf t₁ < S'.eraseDups.length := List.idxOf_lt_length_of_mem hm1
      have hlt2 : S'.eraseDups.idxOf t₂ < S'.eraseDups.length := List.idxOf_lt_length_of_mem hm2
      rw [← List.getElem_idxOf hlt1, ← List.getElem_idxOf hlt2]
      congr 1
    · rintro rfl; rfl

/-- Iterated level execution of the original AHU algorithm (Steps 1–6, `main.tex:355-366`),
tracking `(c₁, c₂, ok)` up to level `d`. -/
noncomputable def originalAHURun (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    ℕ → (V₁ → ℕ) × (V₂ → ℕ) × Bool
  | 0 => (fun _ ↦ 0, fun _ ↦ 0, true)
  | d + 1 =>
    let prev := originalAHURun hT₁ o₁ hT₂ o₂ d
    let nonLeaves₁ : List V₁ :=
      ((levelSet hT₁ o₁ (d + 1)).filter fun u ↦ nodeDeg hT₁ o₁ u ≠ 0).toList
    let nonLeaves₂ : List V₂ :=
      ((levelSet hT₂ o₂ (d + 1)).filter fun u ↦ nodeDeg hT₂ o₂ u ≠ 0).toList
    let S₁' := lexSortTuples (nonLeaves₁.map (sortedChildTuple hT₁ o₁ prev.1))
    let S₂' := lexSortTuples (nonLeaves₂.map (sortedChildTuple hT₂ o₂ prev.2.1))
    let ok := prev.2.2 && decide (S₁' = S₂')
    let c₁' : V₁ → ℕ := fun u ↦
      if nodeLevel hT₁ o₁ u = d + 1 then tupleRank S₁' (sortedChildTuple hT₁ o₁ prev.1 u)
      else prev.1 u
    let c₂' : V₂ → ℕ := fun u ↦
      if nodeLevel hT₂ o₂ u = d + 1 then tupleRank S₂' (sortedChildTuple hT₂ o₂ prev.2.1 u)
      else prev.2.1 u
    (c₁', c₂', ok)

/-- **Original AHU algorithm (`main.tex:355-368`)**: checks equal depth, runs Steps 1–6 up to
`D(T₁)`, and checks whether the roots receive the same integer (Step 7). -/
noncomputable def originalAHU (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) : Bool :=
  if treeDepth hT₁ o₁ ≠ treeDepth hT₂ o₂ then false
  else
    let res := originalAHURun hT₁ o₁ hT₂ o₂ (treeDepth hT₁ o₁)
    res.2.2 && decide (res.1 o₁ = res.2.1 o₂)

/-- Correctness of `originalAHURun`: whenever `ok = true` at level `d`, two nodes at any level
`l ≤ d` receive equal integers iff their rooted subtrees are isomorphic. -/
theorem originalAHURun_inv (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) (d : ℕ) :
    let res := originalAHURun hT₁ o₁ hT₂ o₂ d
    (res.2.2 = true → ∀ ⦃l⦄, l ≤ d →
      (∀ u v, u ∈ levelSet hT₁ o₁ l → v ∈ levelSet hT₁ o₁ l →
        (res.1 u = res.1 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₁ o₁ v)) ∧
      (∀ u v, u ∈ levelSet hT₂ o₂ l → v ∈ levelSet hT₂ o₂ l →
        (res.2.1 u = res.2.1 v ↔ subtreeClass hT₂ o₂ u = subtreeClass hT₂ o₂ v)) ∧
      (∀ u v, u ∈ levelSet hT₁ o₁ l → v ∈ levelSet hT₂ o₂ l →
        (res.1 u = res.2.1 v ↔ subtreeClass hT₁ o₁ u = subtreeClass hT₂ o₂ v))) ∧
    (IsRootedTreeIso hT₁ o₁ hT₂ o₂ → res.2.2 = true) := by
  induction d with
  | zero =>
    dsimp only [originalAHURun]
    have hch1 : ∀ u ∈ levelSet hT₁ o₁ 0, childrenFinset hT₁ o₁ u = ∅ := fun u hu ↦
      (childrenFinset_eq_empty_iff hT₁ o₁ u).mpr
        (nodeDeg_eq_zero_of_nodeLevel_zero hT₁ ((mem_levelSet_iff ..).mp hu))
    have hch2 : ∀ u ∈ levelSet hT₂ o₂ 0, childrenFinset hT₂ o₂ u = ∅ := fun u hu ↦
      (childrenFinset_eq_empty_iff hT₂ o₂ u).mpr
        (nodeDeg_eq_zero_of_nodeLevel_zero hT₂ ((mem_levelSet_iff ..).mp hu))
    refine ⟨?_, fun _ ↦ rfl⟩
    intro _ l hl
    obtain rfl : l = 0 := Nat.le_zero.mp hl
    refine ⟨fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_⟩
    · simp only [true_iff]
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 v hv)]
    · simp only [true_iff]
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 v hv)]
    · simp only [true_iff]
      rw [subtreeClass_eq_iff_children_multiset,
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₁ (hch1 u hu),
        childSubtreeClasses_eq_zero_of_childrenFinset_eq_empty hT₂ (hch2 v hv)]
  | succ d ih =>
    rcases ih with ⟨ih_col, ih_iso⟩
    set prev := originalAHURun hT₁ o₁ hT₂ o₂ d
    dsimp only [originalAHURun]
    set nl₁ := ((levelSet hT₁ o₁ (d + 1)).filter fun u ↦ nodeDeg hT₁ o₁ u ≠ 0).toList
    set nl₂ := ((levelSet hT₂ o₂ (d + 1)).filter fun u ↦ nodeDeg hT₂ o₂ u ≠ 0).toList
    set S₁' := lexSortTuples (nl₁.map (sortedChildTuple hT₁ o₁ prev.1))
    set S₂' := lexSortTuples (nl₂.map (sortedChildTuple hT₂ o₂ prev.2.1))
    let c₁' : V₁ → ℕ := fun u ↦
      if nodeLevel hT₁ o₁ u = d + 1 then tupleRank S₁' (sortedChildTuple hT₁ o₁ prev.1 u)
      else prev.1 u
    let c₂' : V₂ → ℕ := fun u ↦
      if nodeLevel hT₂ o₂ u = d + 1 then tupleRank S₂' (sortedChildTuple hT₂ o₂ prev.2.1 u)
      else prev.2.1 u
    have hch_lvl1 : ∀ u ∈ levelSet hT₁ o₁ (d + 1), ∀ a ∈ childrenFinset hT₁ o₁ u,
        a ∈ levelSet hT₁ o₁ d := fun u hu a ha ↦ by
      rw [mem_levelSet_iff] at hu ⊢
      have := nodeLevel_of_isChild hT₁ ((mem_childrenFinset_iff ..).mp ha)
      omega
    have hch_lvl2 : ∀ u ∈ levelSet hT₂ o₂ (d + 1), ∀ a ∈ childrenFinset hT₂ o₂ u,
        a ∈ levelSet hT₂ o₂ d := fun u hu a ha ↦ by
      rw [mem_levelSet_iff] at hu ⊢
      have := nodeLevel_of_isChild hT₂ ((mem_childrenFinset_iff ..).mp ha)
      omega
    have hmem_or_nil1 : ∀ u ∈ levelSet hT₁ o₁ (d + 1),
        sortedChildTuple hT₁ o₁ prev.1 u = [] ∨ sortedChildTuple hT₁ o₁ prev.1 u ∈ S₁' := by
      intro u hu
      by_cases hdeg : nodeDeg hT₁ o₁ u = 0
      · left
        have hemp : childrenFinset hT₁ o₁ u = ∅ := (childrenFinset_eq_empty_iff hT₁ o₁ u).mpr hdeg
        simp [sortedChildTuple, childColorMultiset_eq_map, hemp]
      · right
        have hu_nl : u ∈ nl₁ := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hu, hdeg⟩)
        exact (List.mergeSort_perm _ listLexLe).symm.subset (List.mem_map_of_mem hu_nl)
    have hmem_or_nil2 : ∀ u ∈ levelSet hT₂ o₂ (d + 1),
        sortedChildTuple hT₂ o₂ prev.2.1 u = [] ∨ sortedChildTuple hT₂ o₂ prev.2.1 u ∈ S₂' := by
      intro u hu
      by_cases hdeg : nodeDeg hT₂ o₂ u = 0
      · left
        have hemp : childrenFinset hT₂ o₂ u = ∅ := (childrenFinset_eq_empty_iff hT₂ o₂ u).mpr hdeg
        simp [sortedChildTuple, childColorMultiset_eq_map, hemp]
      · right
        have hu_nl : u ∈ nl₂ := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hu, hdeg⟩)
        exact (List.mergeSort_perm _ listLexLe).symm.subset (List.mem_map_of_mem hu_nl)
    refine ⟨?_, ?_⟩
    · intro hok l hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨hprev_ok, hSeq⟩
      rcases Nat.lt_or_eq_of_le hl with hlt | rfl
      · rcases ih_col hprev_ok (Nat.lt_succ_iff.mp hlt) with ⟨h1, h2, h3⟩
        have hne : l ≠ d + 1 := by omega
        refine ⟨fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_⟩
        · have hu' : nodeLevel hT₁ o₁ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₁ o₁ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₁' u = c₁' v ↔ _
          simp only [c₁', hu', hv', ↓reduceIte]
          exact h1 u v hu hv
        · have hu' : nodeLevel hT₂ o₂ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₂ o₂ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₂' u = c₂' v ↔ _
          simp only [c₂', hu', hv', ↓reduceIte]
          exact h2 u v hu hv
        · have hu' : nodeLevel hT₁ o₁ u ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hu]; exact hne
          have hv' : nodeLevel hT₂ o₂ v ≠ d + 1 := by rw [(mem_levelSet_iff ..).mp hv]; exact hne
          change c₁' u = c₂' v ↔ _
          simp only [c₁', c₂', hu', hv', ↓reduceIte]
          exact h3 u v hu hv
      · rcases ih_col hprev_ok le_rfl with ⟨ih11, ih22, ih12⟩
        refine ⟨fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_, fun u v hu hv ↦ ?_⟩
        · have hu0 : nodeLevel hT₁ o₁ u = d + 1 := (mem_levelSet_iff ..).mp hu
          have hv0 : nodeLevel hT₁ o₁ v = d + 1 := (mem_levelSet_iff ..).mp hv
          change c₁' u = c₁' v ↔ _
          simp only [c₁', hu0, hv0, ↓reduceIte]
          rw [tupleRank_eq_iff S₁' (hmem_or_nil1 u hu) (hmem_or_nil1 v hv),
            sortedChildTuple_eq_iff, subtreeClass_eq_iff_children_multiset,
            childColorMultiset_eq_map, childColorMultiset_eq_map,
            childSubtreeClasses_eq_map, childSubtreeClasses_eq_map]
          exact multiset_map_eq_iff_of_rel (childrenFinset hT₁ o₁ u) (childrenFinset hT₁ o₁ v)
            prev.1 prev.1 (subtreeClass hT₁ o₁) (subtreeClass hT₁ o₁)
            (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 u hu b hb))
            (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 v hv b hb))
        · have hu0 : nodeLevel hT₂ o₂ u = d + 1 := (mem_levelSet_iff ..).mp hu
          have hv0 : nodeLevel hT₂ o₂ v = d + 1 := (mem_levelSet_iff ..).mp hv
          change c₂' u = c₂' v ↔ _
          simp only [c₂', hu0, hv0, ↓reduceIte, ← hSeq]
          rw [tupleRank_eq_iff S₁' (hSeq ▸ hmem_or_nil2 u hu) (hSeq ▸ hmem_or_nil2 v hv),
            sortedChildTuple_eq_iff, subtreeClass_eq_iff_children_multiset,
            childColorMultiset_eq_map, childColorMultiset_eq_map,
            childSubtreeClasses_eq_map, childSubtreeClasses_eq_map]
          exact multiset_map_eq_iff_of_rel (childrenFinset hT₂ o₂ u) (childrenFinset hT₂ o₂ v)
            prev.2.1 prev.2.1 (subtreeClass hT₂ o₂) (subtreeClass hT₂ o₂)
            (fun a ha b hb ↦ ih22 a b (hch_lvl2 u hu a ha) (hch_lvl2 u hu b hb))
            (fun a ha b hb ↦ ih22 a b (hch_lvl2 u hu a ha) (hch_lvl2 v hv b hb))
        · have hu0 : nodeLevel hT₁ o₁ u = d + 1 := (mem_levelSet_iff ..).mp hu
          have hv0 : nodeLevel hT₂ o₂ v = d + 1 := (mem_levelSet_iff ..).mp hv
          change c₁' u = c₂' v ↔ _
          simp only [c₁', c₂', hu0, hv0, ↓reduceIte, ← hSeq]
          rw [tupleRank_eq_iff S₁' (hmem_or_nil1 u hu) (hSeq ▸ hmem_or_nil2 v hv),
            sortedChildTuple_eq_iff, subtreeClass_eq_iff_children_multiset,
            childColorMultiset_eq_map, childColorMultiset_eq_map,
            childSubtreeClasses_eq_map, childSubtreeClasses_eq_map]
          exact multiset_map_eq_iff_of_rel (childrenFinset hT₁ o₁ u) (childrenFinset hT₂ o₂ v)
            prev.1 prev.2.1 (subtreeClass hT₁ o₁) (subtreeClass hT₂ o₂)
            (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 u hu b hb))
            (fun a ha b hb ↦ ih12 a b (hch_lvl1 u hu a ha) (hch_lvl2 v hv b hb))
    · intro hiso
      have hprev_ok : prev.2.2 = true := ih_iso hiso
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hprev_ok, ?_⟩
      rw [lexSortTuples_eq_iff_perm, ← Multiset.coe_eq_coe]
      rw [isRootedTreeIso_iff_nonempty] at hiso
      rcases hiso with ⟨e⟩
      rcases ih_col hprev_ok le_rfl with ⟨ih11, ih22, ih12⟩
      classical
      have hnl_img : ((levelSet hT₁ o₁ (d + 1)).filter fun u ↦ nodeDeg hT₁ o₁ u ≠ 0).image
          (fun u ↦ e u) = (levelSet hT₂ o₂ (d + 1)).filter fun v ↦ nodeDeg hT₂ o₂ v ≠ 0 := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, mem_levelSet_iff]
        constructor
        · rintro ⟨u, ⟨hu, hdu⟩, rfl⟩
          refine ⟨by rw [map_nodeLevel_of_iso e u, hu], ?_⟩
          intro hd2
          apply hdu
          rw [← isLeaf_iff_nodeDeg_eq_zero] at hd2 ⊢
          exact (e.map_isLeaf_iff).mp hd2
        · rintro ⟨hv, hdv⟩
          refine ⟨e.symm v, ⟨?_, ?_⟩, e.apply_symm_apply v⟩
          · have := map_nodeLevel_of_iso e (e.symm v)
            rw [e.apply_symm_apply] at this
            omega
          · intro hd1
            apply hdv
            rw [← isLeaf_iff_nodeDeg_eq_zero] at hd1 ⊢
            have := (e.map_isLeaf_iff (v := e.symm v)).mpr hd1
            rwa [e.apply_symm_apply] at this
      have hmap_eq : ∀ u ∈ levelSet hT₁ o₁ (d + 1),
          sortedChildTuple hT₁ o₁ prev.1 u = sortedChildTuple hT₂ o₂ prev.2.1 (e u) := by
        intro u hu
        have heu : e u ∈ levelSet hT₂ o₂ (d + 1) := by
          rw [mem_levelSet_iff] at hu ⊢
          rw [map_nodeLevel_of_iso e u, hu]
        rw [sortedChildTuple_eq_iff, childColorMultiset_eq_map, childColorMultiset_eq_map,
          multiset_map_eq_iff_of_rel (childrenFinset hT₁ o₁ u) (childrenFinset hT₂ o₂ (e u))
            prev.1 prev.2.1 (subtreeClass hT₁ o₁) (subtreeClass hT₂ o₂)
            (fun a ha b hb ↦ ih11 a b (hch_lvl1 u hu a ha) (hch_lvl1 u hu b hb))
            (fun a ha b hb ↦ ih12 a b (hch_lvl1 u hu a ha) (hch_lvl2 (e u) heu b hb)),
          ← childSubtreeClasses_eq_map, ← childSubtreeClasses_eq_map,
          ← subtreeClass_eq_iff_children_multiset]
        exact (subtreeClass_map_of_iso e u).symm
      change Multiset.map (sortedChildTuple hT₁ o₁ prev.1) (nl₁ : Multiset V₁) =
        Multiset.map (sortedChildTuple hT₂ o₂ prev.2.1) (nl₂ : Multiset V₂)
      have hcoe1 : (nl₁ : Multiset V₁) =
          ((levelSet hT₁ o₁ (d + 1)).filter fun u ↦ nodeDeg hT₁ o₁ u ≠ 0).val :=
        Finset.coe_toList _
      have hcoe2 : (nl₂ : Multiset V₂) =
          ((levelSet hT₂ o₂ (d + 1)).filter fun v ↦ nodeDeg hT₂ o₂ v ≠ 0).val :=
        Finset.coe_toList _
      rw [hcoe1, hcoe2, ← hnl_img,
        Finset.image_val_of_injOn (f := fun u ↦ e u) (fun _ _ _ _ h ↦ e.injective h),
        Multiset.map_map]
      exact Multiset.map_congr rfl fun u hu ↦
        hmap_eq u (Finset.mem_filter.mp hu).1

/-- **Correctness of Original AHU (`main.tex:355-368`)**: `originalAHU` returns `true` iff
`(T₁, o₁)` and `(T₂, o₂)` are isomorphic rooted trees. -/
theorem originalAHU_eq_true_iff (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    originalAHU hT₁ o₁ hT₂ o₂ = true ↔ IsRootedTreeIso hT₁ o₁ hT₂ o₂ := by
  unfold originalAHU
  split_ifs with hne
  · rw [isRootedTreeIso_iff_nonempty]
    simp only [false_iff]
    rintro ⟨e⟩
    exact hne (treeDepth_eq_of_iso e)
  · push Not at hne
    rcases originalAHURun_inv hT₁ o₁ hT₂ o₂ (treeDepth hT₁ o₁) with ⟨hinv, hiso⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hok, hroot⟩
      have h12 := (hinv hok le_rfl).2.2 o₁ o₂
        (by simp [levelSet_treeDepth]) (by rw [hne]; simp [levelSet_treeDepth])
      rw [h12, subtreeClass_root, subtreeClass_root, toFinTreeClass_eq_iff] at hroot
      exact hroot
    · intro h
      have hok := hiso h
      refine ⟨hok, ?_⟩
      have h12 := (hinv hok le_rfl).2.2 o₁ o₂
        (by simp [levelSet_treeDepth]) (by rw [hne]; simp [levelSet_treeDepth])
      rw [h12, subtreeClass_root, subtreeClass_root, toFinTreeClass_eq_iff]
      exact h

/-- **Assumption 1 (`main.tex:374-376`)**: bounded logarithmic tree size `log #T ≤ W` (e.g.
`#T < 2^{64}` on a 64-bit word machine corresponds to `W = 64 * log 2`). -/
def BoundedLogSize (W : ℝ) (V : Type*) [Fintype V] : Prop :=
  Real.log (Fintype.card V : ℝ) ≤ W

/-- Semantic API lemma: `BoundedLogSize W V` iff `Real.log (Fintype.card V : ℝ) ≤ W`. -/
theorem boundedLogSize_iff (W : ℝ) (V : Type*) [Fintype V] :
    BoundedLogSize W V ↔ Real.log (Fintype.card V : ℝ) ≤ W := by rfl

/-- Word-operation cost of Original AHU (`main.tex:380-387`): level traversal plus radix-sorting
the variable-length tuple sequences `S₁, S₂` at each level `d`. -/
noncomputable def originalAHUWordCost (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    ℕ :=
  if treeDepth hT₁ o₁ ≠ treeDepth hT₂ o₂ then
    Fintype.card V₁ + Fintype.card V₂
  else
    (Fintype.card V₁ + Fintype.card V₂) +
      ∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1),
        (2 * (∑ u ∈ levelSet hT₁ o₁ d, nodeDeg hT₁ o₁ u) +
         2 * (∑ u ∈ levelSet hT₂ o₂ d, nodeDeg hT₂ o₂ u) +
         (levelSet hT₁ o₁ d).card + (levelSet hT₂ o₂ d).card)

/-- Bit-operation cost of Original AHU when integers in `{0, ..., max #T₁ #T₂}` are manipulated
as bit sequences of length `bitLen (max #T₁ #T₂)` (`main.tex:386, 390`). -/
noncomputable def originalAHUBitCost (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) : ℕ :=
  bitLen (max (Fintype.card V₁) (Fintype.card V₂)) * originalAHUWordCost hT₁ o₁ hT₂ o₂

/-- Linear word-RAM bound for Original AHU: `originalAHUWordCost ≤ 4 * (#T₁ + #T₂)`. -/
theorem originalAHUWordCost_le (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂) :
    originalAHUWordCost hT₁ o₁ hT₂ o₂ ≤ 4 * (Fintype.card V₁ + Fintype.card V₂) := by
  unfold originalAHUWordCost
  split_ifs with hne
  · omega
  · push Not at hne
    have hdeg1 := sum_levels_nodeDeg hT₁ o₁
    have hdeg2 : ∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1),
        ∑ u ∈ levelSet hT₂ o₂ d, nodeDeg hT₂ o₂ u = Fintype.card V₂ - 1 := by
      rw [hne]; exact sum_levels_nodeDeg hT₂ o₂
    have hcard1 := sum_card_levelSet hT₁ o₁
    have hcard2 : ∑ d ∈ Finset.range (treeDepth hT₁ o₁ + 1), (levelSet hT₂ o₂ d).card =
        Fintype.card V₂ := by
      rw [hne]; exact sum_card_levelSet hT₂ o₂
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdeg1, hdeg2, hcard1, hcard2]
    omega

/-- **Theorem 1 (`main.tex:380-382`)**: Under Assumption 1 (`BoundedLogSize W` with `1 ≤ W`),
Original AHU runs in `O(n)` where `n = #T₁ = #T₂`: `≤ 8 * n` word operations and `≤ 24 * W * n`
bit operations. -/
theorem thm_originalAHU_linear (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂)
    {n : ℕ} (h₁ : Fintype.card V₁ = n) (h₂ : Fintype.card V₂ = n)
    {W : ℝ} (hW : 1 ≤ W) (hb₁ : BoundedLogSize W V₁) :
    originalAHUWordCost hT₁ o₁ hT₂ o₂ ≤ 8 * n ∧
      (originalAHUBitCost hT₁ o₁ hT₂ o₂ : ℝ) ≤ 24 * W * (n : ℝ) := by
  have hw : originalAHUWordCost hT₁ o₁ hT₂ o₂ ≤ 8 * n := by
    have := originalAHUWordCost_le hT₁ o₁ hT₂ o₂
    omega
  refine ⟨hw, ?_⟩
  rw [originalAHUBitCost, h₁, h₂, max_self, Nat.cast_mul]
  have hbit : (bitLen n : ℝ) ≤ 3 * W := by
    have h1 := bitLen_le_three_mul_logPos n
    have hlog : logPos (n : ℝ) ≤ W := by
      rw [logPos_eq_max]
      exact max_le hW (by rw [← h₁]; exact hb₁)
    linarith
  have hw_real : (originalAHUWordCost hT₁ o₁ hT₂ o₂ : ℝ) ≤ 8 * (n : ℝ) := by exact_mod_cast hw
  calc (bitLen n : ℝ) * (originalAHUWordCost hT₁ o₁ hT₂ o₂ : ℝ)
      ≤ (3 * W) * (8 * (n : ℝ)) :=
        mul_le_mul hbit hw_real (Nat.cast_nonneg _) (by positivity)
    _ = 24 * W * (n : ℝ) := by ring

/-- **Remark 1 (`main.tex:389-391`)**: When Assumption 1 is relaxed (counting bit operations on
integers up to `n`), Original AHU runs in `O(n log n)` (`≤ 24 * n * logPos n`). -/
theorem remark_originalAHU_unbounded_nlogn (hT₁ : T₁.IsTree) (o₁ : V₁) (hT₂ : T₂.IsTree) (o₂ : V₂)
    {n : ℕ} (h₁ : Fintype.card V₁ = n) (h₂ : Fintype.card V₂ = n) :
    (originalAHUBitCost hT₁ o₁ hT₂ o₂ : ℝ) ≤ 24 * (n : ℝ) * logPos (n : ℝ) := by
  have hw : (originalAHUWordCost hT₁ o₁ hT₂ o₂ : ℝ) ≤ 8 * (n : ℝ) := by
    have := originalAHUWordCost_le hT₁ o₁ hT₂ o₂
    exact_mod_cast (by omega : originalAHUWordCost hT₁ o₁ hT₂ o₂ ≤ 8 * n)
  rw [originalAHUBitCost, h₁, h₂, max_self, Nat.cast_mul]
  have hbit := bitLen_le_three_mul_logPos n
  calc (bitLen n : ℝ) * (originalAHUWordCost hT₁ o₁ hT₂ o₂ : ℝ)
      ≤ (3 * logPos (n : ℝ)) * (8 * (n : ℝ)) :=
        mul_le_mul hbit hw (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) (logPos_pos _).le)
    _ = 24 * (n : ℝ) * logPos (n : ℝ) := by ring

end OriginalAHU

end Papers.arxiv_2309_14441
