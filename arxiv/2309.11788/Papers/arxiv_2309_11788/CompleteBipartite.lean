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
public import Papers.arxiv_2309_11788.Defs
public import Papers.arxiv_2309_11788.Subgraphs
public import Papers.arxiv_2309_11788.BipartiteShift

import Mathlib.Tactic.Ring

/-!
# Enumeration of the Complete Bipartite MVP Fibre `bipartPerm m 2`

This module classifies all `1`-subgraphs of `SimpleGraph.inversionGraph (bipartPerm m 2)` having an
edge incident to vertex `0`, characterizes validity for the doubleton configurations (crossing,
non-crossing, and both edges at `0`) via parity of the alternating-flip tail in MVP parking,
and proves the exact closed-form enumeration `(validOneSubgraphs (bipartPerm m 2)).card =
m + 1 + (m + 1) ^ 2 / 2` and `(Combinatorics.mvpFibre (bipartPerm m 2)).card =
m + 1 + (m + 1) ^ 2 / 2`. All proofs use only standard Lean axioms.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Evaluations and `1`-subgraph helpers for `bipartPerm m 2` -/

private theorem bipartPerm_two_apply_m (m : ℕ) :
    bipartPerm m 2 ⟨m, by omega⟩ = 0 := by
  apply Fin.ext
  rw [bipartPerm_apply_of_ge (by dsimp; omega)]
  simp

private theorem bipartPerm_two_apply_m_add_one (m : ℕ) :
    bipartPerm m 2 ⟨m + 1, by omega⟩ = 1 := by
  apply Fin.ext
  rw [bipartPerm_apply_of_ge (by dsimp; omega)]
  simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)]

private theorem zero_ne_one_fin {m : ℕ} : (0 : Fin (m + 2)) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at hv

private theorem bipartPerm_two_apply_lt {m : ℕ} {k : Fin (m + 2)} (hk : k.1 < m) :
    bipartPerm m 2 k = ⟨k.1 + 2, by omega⟩ := by
  apply Fin.ext
  rw [bipartPerm_apply_of_lt hk]
  dsimp
  omega

private theorem subToPF_bipartPerm_two_of_two_le {m : ℕ}
    {S : Finset (Fin (m + 2) × Fin (m + 2))} (hS : IsOneSubgraph (bipartPerm m 2) S)
    {c : Fin (m + 2)} (hc : 2 ≤ c.1) :
    subToPF (bipartPerm m 2) S c = ⟨c.1 - 2, by omega⟩ := by
  let k : Fin (m + 2) := ⟨c.1 - 2, by omega⟩
  have hk_lt : k.1 < m := by
    have := c.2
    dsimp [k]
    omega
  have hc_eq : c = bipartPerm m 2 k := by
    rw [bipartPerm_two_apply_lt hk_lt]
    apply Fin.ext
    dsimp [k]
    omega
  have hnone : ∀ j : Fin (m + 2), (j, k) ∉ S := by
    intro j hj
    have hge := (isOneSubgraph_bipartPerm_iff.mp hS).1 (j, k) hj |>.2
    exact not_le_of_gt hk_lt hge
  conv_lhs => rw [hc_eq]
  exact subToPF_apply_of_not_mem hnone

private theorem isOneSubgraph_bipartPerm_two_of_subset_pair {m : ℕ} {j₀ j₁ : Fin (m + 2)}
    (hj₀ : j₀.1 < m) (hj₁ : j₁.1 < m) {S : Finset (Fin (m + 2) × Fin (m + 2))}
    (hsub : S ⊆ {(j₀, ⟨m, by omega⟩), (j₁, ⟨m + 1, by omega⟩)}) :
    IsOneSubgraph (bipartPerm m 2) S := by
  rw [isOneSubgraph_bipartPerm_iff]
  refine ⟨fun e he ↦ ?_, fun i _ ↦ ?_⟩
  · have hm := hsub he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact ⟨hj₀, le_rfl⟩
    · exact ⟨hj₁, by dsimp; omega⟩
  · rw [Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rw [Finset.mem_filter] at he₁ he₂
    have hm₁ := hsub he₁.1
    have hm₂ := hsub he₂.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · rfl
    · exact absurd (congrArg Fin.val (he₁.2.trans he₂.2.symm)) (by simp)
    · exact absurd (congrArg Fin.val (he₁.2.trans he₂.2.symm)) (by simp)
    · rfl

/-! ### Classification of `1`-subgraphs of `bipartPerm m 2` incident to `0` -/

/-- The singleton `{(0, ⟨m, _⟩)}` is a valid `1`-subgraph of `bipartPerm m 2` for `1 ≤ m`. -/
theorem isValidOneSubgraph_bipartPerm_two_singleton_left {m : ℕ} (hm : 1 ≤ m) :
    IsValidOneSubgraph (bipartPerm m 2) {(0, ⟨m, by omega⟩)} := by
  refine isValidOneSubgraph_of_isHorizSeparated ?_ (isHorizSeparated_singleton _)
  exact isOneSubgraph_bipartPerm_two_of_subset_pair (j₀ := 0) (j₁ := 0) hm hm
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))

/-- The singleton `{(0, ⟨m + 1, _⟩)}` is a valid `1`-subgraph of `bipartPerm m 2` for `1 ≤ m`. -/
theorem isValidOneSubgraph_bipartPerm_two_singleton_right {m : ℕ} (hm : 1 ≤ m) :
    IsValidOneSubgraph (bipartPerm m 2) {(0, ⟨m + 1, by omega⟩)} := by
  refine isValidOneSubgraph_of_isHorizSeparated ?_ (isHorizSeparated_singleton _)
  exact isOneSubgraph_bipartPerm_two_of_subset_pair (j₀ := 0) (j₁ := 0) hm hm
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

/-- Classification of all `1`-subgraphs of `bipartPerm m 2` (`1 ≤ m`) that contain an edge
incident to vertex `0`. -/
theorem mem_oneSubgraphs_bipartPerm_two_zero_incident_iff {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin (m + 2) × Fin (m + 2))} :
    (S ∈ oneSubgraphs (bipartPerm m 2) ∧ ∃ e ∈ S, e.1 = 0) ↔
      S = {(0, ⟨m, by omega⟩)} ∨
        S = {(0, ⟨m + 1, by omega⟩)} ∨
        S = {(0, ⟨m, by omega⟩), (0, ⟨m + 1, by omega⟩)} ∨
        ∃ j : Fin (m + 2), 1 ≤ j.1 ∧ j.1 < m ∧
          (S = {(0, ⟨m, by omega⟩), (j, ⟨m + 1, by omega⟩)} ∨
           S = {(0, ⟨m + 1, by omega⟩), (j, ⟨m, by omega⟩)}) := by
  let v₀ : Fin (m + 2) := ⟨m, by omega⟩
  let v₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
  constructor
  · rintro ⟨hS_mem, e₀, he₀, he₀_fst⟩
    have hS : IsOneSubgraph (bipartPerm m 2) S := mem_oneSubgraphs.mp hS_mem
    have hsub := (isOneSubgraph_bipartPerm_iff.mp hS).1
    have hS_snd : ∀ e ∈ S, e.2 = v₀ ∨ e.2 = v₁ := by
      intro e he
      have hge := (hsub e he).2
      have hlt := e.2.2
      by_cases hem : e.2.1 = m
      · exact Or.inl (Fin.ext hem)
      · exact Or.inr (Fin.ext (by dsimp [v₁]; omega))
    by_cases hex₀ : ∃ j₀ : Fin (m + 2), (j₀, v₀) ∈ S <;>
      by_cases hex₁ : ∃ j₁ : Fin (m + 2), (j₁, v₁) ∈ S
    · obtain ⟨j₀, hj₀⟩ := hex₀
      obtain ⟨j₁, hj₁⟩ := hex₁
      have hj₀_lt : j₀.1 < m := (hsub _ hj₀).1
      have hj₁_lt : j₁.1 < m := (hsub _ hj₁).1
      have hS_eq : S = {(j₀, v₀), (j₁, v₁)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro hab
          rcases hS_snd (a, b) hab with rfl | rfl
          · exact Or.inl ⟨hS.eq_of_mem hab hj₀, rfl⟩
          · exact Or.inr ⟨hS.eq_of_mem hab hj₁, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> assumption
      have he₀_mem : e₀ ∈ ({(j₀, v₀), (j₁, v₁)} : Finset (Fin (m + 2) × Fin (m + 2))) :=
        hS_eq ▸ he₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₀_mem
      have h0 : j₀ = 0 ∨ j₁ = 0 := by
        rcases he₀_mem with h | h
        · exact Or.inl (congrArg Prod.fst h |>.symm.trans he₀_fst)
        · exact Or.inr (congrArg Prod.fst h |>.symm.trans he₀_fst)
      rcases h0 with rfl | rfl
      · by_cases hj₁0 : j₁ = 0
        · subst hj₁0
          exact Or.inr (Or.inr (Or.inl hS_eq))
        · have hj₁_ge : 1 ≤ j₁.1 := Nat.pos_of_ne_zero fun h ↦ hj₁0 (Fin.ext h)
          exact Or.inr (Or.inr (Or.inr ⟨j₁, hj₁_ge, hj₁_lt, Or.inl hS_eq⟩))
      · by_cases hj₀0 : j₀ = 0
        · subst hj₀0
          exact Or.inr (Or.inr (Or.inl hS_eq))
        · have hj₀_ge : 1 ≤ j₀.1 := Nat.pos_of_ne_zero fun h ↦ hj₀0 (Fin.ext h)
          rw [Finset.pair_comm] at hS_eq
          exact Or.inr (Or.inr (Or.inr ⟨j₀, hj₀_ge, hj₀_lt, Or.inr hS_eq⟩))
    · obtain ⟨j₀, hj₀⟩ := hex₀
      push Not at hex₁
      have hS_eq : S = {(j₀, v₀)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun hab ↦ ?_, ?_⟩
        · rcases hS_snd (a, b) hab with rfl | rfl
          · exact ⟨hS.eq_of_mem hab hj₀, rfl⟩
          · exact absurd hab (hex₁ a)
        · rintro ⟨rfl, rfl⟩; exact hj₀
      have hj₀0 : j₀ = 0 :=
        (congrArg Prod.fst (Finset.mem_singleton.mp (hS_eq ▸ he₀))).symm.trans he₀_fst
      subst hj₀0; exact Or.inl hS_eq
    · obtain ⟨j₁, hj₁⟩ := hex₁
      push Not at hex₀
      have hS_eq : S = {(j₁, v₁)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun hab ↦ ?_, ?_⟩
        · rcases hS_snd (a, b) hab with rfl | rfl
          · exact absurd hab (hex₀ a)
          · exact ⟨hS.eq_of_mem hab hj₁, rfl⟩
        · rintro ⟨rfl, rfl⟩; exact hj₁
      have hj₁0 : j₁ = 0 :=
        (congrArg Prod.fst (Finset.mem_singleton.mp (hS_eq ▸ he₀))).symm.trans he₀_fst
      subst hj₁0; exact Or.inr (Or.inl hS_eq)
    · push Not at hex₀ hex₁
      rcases hS_snd e₀ he₀ with h2 | h2
      · exact absurd (by simpa [← h2] using he₀) (hex₀ e₀.1)
      · exact absurd (by simpa [← h2] using he₀) (hex₁ e₀.1)
  · rintro (rfl | rfl | rfl | ⟨j, _, hjm, rfl | rfl⟩)
    · exact ⟨mem_oneSubgraphs.mpr (isOneSubgraph_bipartPerm_two_of_subset_pair (j₀ := 0) (j₁ := 0)
        hm hm (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))),
        (0, v₀), Finset.mem_singleton_self _, rfl⟩
    · exact ⟨mem_oneSubgraphs.mpr (isOneSubgraph_bipartPerm_two_of_subset_pair (j₀ := 0) (j₁ := 0)
        hm hm (Finset.singleton_subset_iff.mpr
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
        (0, v₁), Finset.mem_singleton_self _, rfl⟩
    · exact ⟨mem_oneSubgraphs.mpr (isOneSubgraph_bipartPerm_two_of_subset_pair hm hm
        (Finset.Subset.refl _)), (0, v₀), Finset.mem_insert_self _ _, rfl⟩
    · exact ⟨mem_oneSubgraphs.mpr (isOneSubgraph_bipartPerm_two_of_subset_pair hm hjm
        (Finset.Subset.refl _)), (0, v₀), Finset.mem_insert_self _ _, rfl⟩
    · exact ⟨mem_oneSubgraphs.mpr (isOneSubgraph_bipartPerm_two_of_subset_pair (j₀ := j) (j₁ := 0)
        hjm hm (by rw [Finset.pair_comm])), (0, v₁), Finset.mem_insert_self _ _, rfl⟩

/-! ### Unified alternating-flip tail and doubleton prefix helpers -/

private theorem mvpParkPrefix_congr {n : ℕ} {p : Fin n → Fin n} {k₁ k₂ : ℕ}
    {hk₁ : k₁ ≤ n} {hk₂ : k₂ ≤ n} (h : k₁ = k₂) :
    Combinatorics.mvpParkPrefix p k₁ hk₁ = Combinatorics.mvpParkPrefix p k₂ hk₂ := by
  subst h
  rfl

private theorem mvpParkPrefix_alternating_tail {m : ℕ} {p : Fin (m + 2) → Fin (m + 2)}
    {t : ℕ} (ht2 : 2 ≤ t) (htm : t ≤ m + 2) (a b : Fin (m + 2))
    {spots₀ : Fin (m + 2) → Option (Fin (m + 2))}
    (hinit : Combinatorics.mvpParkPrefix p t htm = some spots₀)
    (hlt : ∀ (s : Fin (m + 2)) (_ : s.1 < t - 2), spots₀ s = some ⟨s.1 + 2, by omega⟩)
    (ha : spots₀ ⟨t - 2, by omega⟩ = some a)
    (hb : spots₀ ⟨t - 1, by omega⟩ = some b)
    (hnone : ∀ s : Fin (m + 2), t ≤ s.1 → spots₀ s = none)
    (hptail : ∀ c : Fin (m + 2), t ≤ c.1 → p c = ⟨c.1 - 2, by omega⟩) :
    ∀ (r : ℕ) (hr : t + r ≤ m + 2),
      ∃ spots : Fin (m + 2) → Option (Fin (m + 2)),
        Combinatorics.mvpParkPrefix p (t + r) hr = some spots ∧
        (∀ (s : Fin (m + 2)) (_ : s.1 < t + r - 2), spots s = some ⟨s.1 + 2, by omega⟩) ∧
        spots ⟨t + r - 2, by omega⟩ = some (if Even r then a else b) ∧
        spots ⟨t + r - 1, by omega⟩ = some (if Even r then b else a) ∧
        (∀ s : Fin (m + 2), t + r ≤ s.1 → spots s = none)
  | 0, hr => by
    refine ⟨spots₀, hinit, hlt, ?_, ?_, hnone⟩
    · simpa using ha
    · simpa using hb
  | r + 1, hr => by
    have htr : t + r ≤ m + 2 := Nat.le_of_succ_le hr
    obtain ⟨prev, hprev, hlt_p, ha_p, hb_p, hnone_p⟩ :=
      mvpParkPrefix_alternating_tail ht2 htm a b hinit hlt ha hb hnone hptail r htr
    let car : Fin (m + 2) := ⟨t + r, hr⟩
    let pref : Fin (m + 2) := ⟨t + r - 2, by omega⟩
    let s₀ : Fin (m + 2) := ⟨t + r, hr⟩
    have hpc : p car = pref := by
      rw [hptail car (by dsimp [car]; omega)]
    let bumped : Fin (m + 2) := if Even r then a else b
    have hpref_occ : prev pref = some bumped := ha_p
    have hs₀_none : prev s₀ = none := hnone_p s₀ (by dsimp [s₀]; omega)
    have hbet : ∀ u : Fin (m + 2), pref < u → u < s₀ → prev u ≠ none := by
      intro u hpu hus
      have h1 : t + r - 2 < u.1 := hpu
      have h2 : u.1 < t + r := hus
      have hu_eq : u = ⟨t + r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hu_eq, hb_p]
      simp
    have hstep : Combinatorics.mvpParkStep prev car (p car) =
        some (Function.update (Function.update prev pref (some car)) s₀ (some bumped)) := by
      rw [hpc, mvpParkStep_eq_some_iff]
      exact Or.inr ⟨bumped, s₀, hpref_occ, Fin.lt_def.mpr (by dsimp [pref, s₀]; omega),
        hs₀_none, hbet, rfl⟩
    let spots := Function.update (Function.update prev pref (some car)) s₀ (some bumped)
    have hpref_next : Combinatorics.mvpParkPrefix p (t + (r + 1)) hr = some spots := by
      change Combinatorics.mvpParkPrefix p ((t + r) + 1) hr = some spots
      rw [Combinatorics.mvpParkPrefix_succ, hprev, Option.bind_some]
      exact hstep
    refine ⟨spots, hpref_next, fun s hs ↦ ?_, ?_, ?_, fun s hs ↦ ?_⟩
    · have hne₀ : s ≠ s₀ := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [s₀]; omega))
      by_cases hsp : s = pref
      · subst hsp
        dsimp [spots]
        rw [Function.update_of_ne hne₀, Function.update_self]
        exact congrArg some (Fin.ext (by dsimp [car, pref]; omega))
      · dsimp [spots]
        rw [Function.update_of_ne hne₀, Function.update_of_ne hsp]
        exact hlt_p s (by
          have hv : s.1 ≠ pref.1 := fun h ↦ hsp (Fin.ext h)
          dsimp [pref] at hv
          omega)
    · have hidx : (⟨t + (r + 1) - 2, by omega⟩ : Fin (m + 2)) = ⟨t + r - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hne₀ : (⟨t + r - 1, by omega⟩ : Fin (m + 2)) ≠ s₀ :=
        Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [s₀]; omega))
      have hnep : (⟨t + r - 1, by omega⟩ : Fin (m + 2)) ≠ pref :=
        Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [pref]; omega))
      dsimp [spots]
      rw [hidx, Function.update_of_ne hne₀, Function.update_of_ne hnep, hb_p]
      by_cases hre : Even r <;> simp [Nat.even_add_one, hre]
    · change spots s₀ = some (if Even (r + 1) then b else a)
      dsimp [spots]
      rw [Function.update_self]
      by_cases hre : Even r <;> simp [bumped, Nat.even_add_one, hre]
    · have hne₀ : s ≠ s₀ := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [s₀]; omega))
      have hnep : s ≠ pref := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [pref]; omega))
      dsimp [spots]
      rw [Function.update_of_ne hne₀, Function.update_of_ne hnep]
      exact hnone_p s (by omega)

private theorem mvpOutcome?_eq_bipartPerm_two_iff_tail {m : ℕ} {p : Fin (m + 2) → Fin (m + 2)}
    {t : ℕ} (ht2 : 2 ≤ t) (htm : t ≤ m + 2) (a b : Fin (m + 2))
    {spots₀ : Fin (m + 2) → Option (Fin (m + 2))}
    (hinit : Combinatorics.mvpParkPrefix p t htm = some spots₀)
    (hlt : ∀ (s : Fin (m + 2)) (_ : s.1 < t - 2), spots₀ s = some ⟨s.1 + 2, by omega⟩)
    (ha : spots₀ ⟨t - 2, by omega⟩ = some a)
    (hb : spots₀ ⟨t - 1, by omega⟩ = some b)
    (hnone : ∀ s : Fin (m + 2), t ≤ s.1 → spots₀ s = none)
    (hptail : ∀ c : Fin (m + 2), t ≤ c.1 → p c = ⟨c.1 - 2, by omega⟩) :
    Combinatorics.mvpOutcome? p = some (bipartPerm m 2) ↔
      (if Even (m + 2 - t) then a else b) = 0 ∧
        (if Even (m + 2 - t) then b else a) = 1 := by
  obtain ⟨spots, hpref, hlt_f, ha_f, hb_f, _⟩ :=
    mvpParkPrefix_alternating_tail ht2 htm a b hinit hlt ha hb hnone hptail (m + 2 - t) (by omega)
  have hproc : Combinatorics.mvpParkProcess p = some spots := by
    rw [Combinatorics.mvpParkProcess_def]
    exact (mvpParkPrefix_congr (by omega : m + 2 = t + (m + 2 - t))).trans hpref
  rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, hproc, Option.some.injEq]
  have hm_eq : (⟨t + (m + 2 - t) - 2, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hm1_eq : (⟨t + (m + 2 - t) - 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hm_eq] at ha_f
  rw [hm1_eq] at hb_f
  constructor
  · intro heq
    have h1 := congrFun heq ⟨m, by omega⟩
    have h2 := congrFun heq ⟨m + 1, by omega⟩
    rw [ha_f, bipartPerm_two_apply_m, Option.some.injEq] at h1
    rw [hb_f, bipartPerm_two_apply_m_add_one, Option.some.injEq] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hsm : s.1 < m
    · rw [hlt_f s (by omega), bipartPerm_two_apply_lt hsm]
    · have hs_ge : m ≤ s.1 := le_of_not_gt hsm
      have hs_lt : s.1 < m + 2 := s.2
      by_cases hsem : s.1 = m
      · have hs : s = ⟨m, by omega⟩ := Fin.ext hsem
        rw [hs, ha_f, bipartPerm_two_apply_m, h1]
      · have hs : s = ⟨m + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hs, hb_f, bipartPerm_two_apply_m_add_one, h2]

private theorem mvpParkPrefix_twoedges_prefix {m : ℕ} {p : Fin (m + 2) → Fin (m + 2)}
    {j : Fin (m + 2)} (hjm : j.1 < m) (a b : Fin (m + 2))
    (hp2 : ∀ (d : ℕ) (_ : d < j.1 - 1), p ⟨2 + d, by omega⟩ = ⟨d, by omega⟩)
    {spots₂ : Fin (m + 2) → Option (Fin (m + 2))}
    (h2 : Combinatorics.mvpParkPrefix p 2 (by omega) = some spots₂)
    (hs0 : spots₂ 0 = some a) (hsj : spots₂ j = some b)
    (hsnone : ∀ s : Fin (m + 2), s ≠ 0 → s ≠ j → spots₂ s = none) :
    ∀ (d : ℕ) (hd : d ≤ j.1 - 1),
      ∃ spots : Fin (m + 2) → Option (Fin (m + 2)),
        Combinatorics.mvpParkPrefix p (2 + d) (by omega) = some spots ∧
        (∀ (s : Fin (m + 2)) (_ : s.1 < d), spots s = some ⟨s.1 + 2, by omega⟩) ∧
        spots ⟨d, by omega⟩ = some a ∧
        spots j = some b ∧
        (∀ s : Fin (m + 2), d < s.1 → s ≠ j → spots s = none)
  | 0, _ => by
    refine ⟨spots₂, h2, fun s hs ↦ absurd hs (Nat.not_lt_zero _), hs0, hsj, fun s hs hne ↦ ?_⟩
    exact hsnone s (Fin.ne_of_gt (Fin.lt_def.mpr hs)) hne
  | d + 1, hd => by
    have hd_lt : d < j.1 - 1 := Nat.lt_of_succ_le hd
    obtain ⟨prev, hprev, hlt_p, ha_p, hb_p, hnone_p⟩ :=
      mvpParkPrefix_twoedges_prefix hjm a b hp2 h2 hs0 hsj hsnone d (Nat.le_of_succ_le hd)
    let car : Fin (m + 2) := ⟨2 + d, by omega⟩
    let pref : Fin (m + 2) := ⟨d, by omega⟩
    let s₀ : Fin (m + 2) := ⟨d + 1, by omega⟩
    have hpc : p car = pref := hp2 d hd_lt
    have hs₀_ne_j : s₀ ≠ j := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [s₀]; omega))
    have hs₀_none : prev s₀ = none := hnone_p s₀ (by dsimp [s₀]; omega) hs₀_ne_j
    have hbet : ∀ u : Fin (m + 2), pref < u → u < s₀ → prev u ≠ none := by
      intro u hpu hus
      have h1 : d < u.1 := hpu
      have h2' : u.1 < d + 1 := hus
      omega
    have hstep : Combinatorics.mvpParkStep prev car (p car) =
        some (Function.update (Function.update prev pref (some car)) s₀ (some a)) := by
      rw [hpc, mvpParkStep_eq_some_iff]
      exact Or.inr ⟨a, s₀, ha_p, Fin.lt_def.mpr (by dsimp [pref, s₀]; omega), hs₀_none, hbet, rfl⟩
    let spots := Function.update (Function.update prev pref (some car)) s₀ (some a)
    have hpref_next : Combinatorics.mvpParkPrefix p (2 + (d + 1)) (by omega) = some spots := by
      change Combinatorics.mvpParkPrefix p ((2 + d) + 1) _ = some spots
      rw [Combinatorics.mvpParkPrefix_succ, hprev, Option.bind_some]
      exact hstep
    refine ⟨spots, hpref_next, fun s hs ↦ ?_, ?_, ?_, fun s hs hne ↦ ?_⟩
    · have hne₀ : s ≠ s₀ := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [s₀]; omega))
      by_cases hsp : s = pref
      · subst hsp
        dsimp [spots]
        rw [Function.update_of_ne hne₀, Function.update_self]
        exact congrArg some (Fin.ext (by dsimp [car, pref]; omega))
      · dsimp [spots]
        rw [Function.update_of_ne hne₀, Function.update_of_ne hsp]
        exact hlt_p s (by
          have hv : s.1 ≠ pref.1 := fun h ↦ hsp (Fin.ext h)
          dsimp [pref] at hv
          omega)
    · dsimp [spots]
      exact Function.update_self _ _ _
    · have hjp : j ≠ pref := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [pref]; omega))
      dsimp [spots]
      rw [Function.update_of_ne hs₀_ne_j.symm, Function.update_of_ne hjp, hb_p]
    · have hne₀ : s ≠ s₀ := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [s₀]; omega))
      have hnep : s ≠ pref := Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [pref]; omega))
      dsimp [spots]
      rw [Function.update_of_ne hne₀, Function.update_of_ne hnep]
      exact hnone_p s (by omega) hne

private theorem mvpParkPrefix_twoedges_distinct_init {m : ℕ} {p : Fin (m + 2) → Fin (m + 2)}
    {pref₀ pref₁ : Fin (m + 2)} (hne : pref₀ ≠ pref₁) (hp0 : p 0 = pref₀) (hp1 : p 1 = pref₁) :
    let spots₂ :=
      Function.update
        (Function.update (fun _ : Fin (m + 2) ↦ (none : Option (Fin (m + 2)))) pref₀ (some 0))
        pref₁ (some 1)
    Combinatorics.mvpParkPrefix p 2 (by omega) = some spots₂ ∧
      spots₂ pref₀ = some 0 ∧ spots₂ pref₁ = some 1 ∧
      ∀ s : Fin (m + 2), s ≠ pref₀ → s ≠ pref₁ → spots₂ s = none := by
  intro spots₂
  let spots₁ := Function.update (fun _ : Fin (m + 2) ↦ (none : Option (Fin (m + 2))))
    pref₀ (some 0)
  have hstep0 : Combinatorics.mvpParkStep (fun _ : Fin (m + 2) ↦ none) 0 (p 0) =
      some spots₁ := by
    rw [hp0, mvpParkStep_eq_some_iff]
    exact Or.inl ⟨rfl, rfl⟩
  have h1 : Combinatorics.mvpParkPrefix p 1 (by omega) = some spots₁ := by
    rw [Combinatorics.mvpParkPrefix_succ, Combinatorics.mvpParkPrefix_zero, Option.bind_some]
    exact hstep0
  have hs₁_none : spots₁ pref₁ = none := by
    dsimp [spots₁]
    rw [Function.update_of_ne hne.symm]
  have hstep1 : Combinatorics.mvpParkStep spots₁ 1 (p 1) = some spots₂ := by
    rw [hp1, mvpParkStep_eq_some_iff]
    exact Or.inl ⟨hs₁_none, rfl⟩
  have h2 : Combinatorics.mvpParkPrefix p 2 (by omega) = some spots₂ := by
    rw [Combinatorics.mvpParkPrefix_succ, h1, Option.bind_some]
    exact hstep1
  refine ⟨h2, ?_, ?_, fun s hs0 hs1 ↦ ?_⟩
  · dsimp [spots₂, spots₁]
    rw [Function.update_of_ne hne, Function.update_self]
  · dsimp [spots₂]
    exact Function.update_self _ _ _
  · dsimp [spots₂, spots₁]
    rw [Function.update_of_ne hs1, Function.update_of_ne hs0]

/-! ### Doubleton validity characterizations -/

private theorem isValidOneSubgraph_bipartPerm_two_of_two_spots {m : ℕ}
    {S : Finset (Fin (m + 2) × Fin (m + 2))} (hS1 : IsOneSubgraph (bipartPerm m 2) S)
    {j : Fin (m + 2)} (hj1 : 1 ≤ j.1) (hjm : j.1 < m) (a b : Fin (m + 2))
    {spots₂ : Fin (m + 2) → Option (Fin (m + 2))}
    (h2 : Combinatorics.mvpParkPrefix (subToPF (bipartPerm m 2) S) 2 (by omega) = some spots₂)
    (hs0 : spots₂ 0 = some a) (hsj : spots₂ j = some b)
    (hsnone : ∀ s : Fin (m + 2), s ≠ 0 → s ≠ j → spots₂ s = none) :
    IsValidOneSubgraph (bipartPerm m 2) S ↔
      (if Even (m + j.1 + 1) then a else b) = 0 ∧
        (if Even (m + j.1 + 1) then b else a) = 1 := by
  let p := subToPF (bipartPerm m 2) S
  have hptail_all : ∀ c : Fin (m + 2), 2 ≤ c.1 →
      subToPF (bipartPerm m 2) S c = ⟨c.1 - 2, by omega⟩ :=
    fun c hc ↦ subToPF_bipartPerm_two_of_two_le hS1 hc
  obtain ⟨spots₀, hinit, hlt, ha, hb, hnone⟩ :=
    mvpParkPrefix_twoedges_prefix hjm a b
      (fun d _ ↦ by
        rw [hptail_all ⟨2 + d, by omega⟩ (by dsimp; omega)]
        exact Fin.ext (by dsimp; omega))
      h2 hs0 hsj hsnone (j.1 - 1) le_rfl
  have hinit' : Combinatorics.mvpParkPrefix p (j.1 + 1) (by omega) = some spots₀ :=
    (mvpParkPrefix_congr (by omega : j.1 + 1 = 2 + (j.1 - 1))).trans hinit
  have hlt' : ∀ (s : Fin (m + 2)) (_ : s.1 < (j.1 + 1) - 2),
      spots₀ s = some ⟨s.1 + 2, by omega⟩ :=
    fun s hs ↦ hlt s (by omega)
  have ha' : spots₀ ⟨(j.1 + 1) - 2, by omega⟩ = some a := by
    simpa [show (⟨(j.1 + 1) - 2, by omega⟩ : Fin (m + 2)) = ⟨j.1 - 1, by omega⟩ from
      Fin.ext (by dsimp; omega)] using ha
  have hb' : spots₀ ⟨(j.1 + 1) - 1, by omega⟩ = some b := by
    simpa [show (⟨(j.1 + 1) - 1, by omega⟩ : Fin (m + 2)) = j from Fin.ext rfl] using hb
  have hnone' : ∀ s : Fin (m + 2), j.1 + 1 ≤ s.1 → spots₀ s = none := fun s hs ↦
    hnone s (by omega) (Fin.ne_of_gt (Fin.lt_def.mpr (by omega)))
  have htail := mvpOutcome?_eq_bipartPerm_two_iff_tail (t := j.1 + 1) (by omega) (by omega)
    a b hinit' hlt' ha' hb' hnone' (fun c hc ↦ hptail_all c (by omega))
  have heven : Even (m + 2 - (j.1 + 1)) ↔ Even (m + j.1 + 1) := by
    rw [show m + j.1 + 1 = (m + 2 - (j.1 + 1)) + 2 * j.1 from by omega]
    simp [Nat.even_add]
  rw [isValidOneSubgraph_iff, htail]
  constructor
  · rintro ⟨_, hmvp⟩
    by_cases he : Even (m + 2 - (j.1 + 1))
    · simp only [he, ↓reduceIte, heven.mp he] at hmvp ⊢
      exact hmvp
    · have hne : ¬ Even (m + j.1 + 1) := fun h ↦ he (heven.mpr h)
      simp only [he, ↓reduceIte, hne] at hmvp ⊢
      exact hmvp
  · intro hcond
    refine ⟨hS1, ?_⟩
    by_cases he : Even (m + j.1 + 1)
    · simp only [he, ↓reduceIte, heven.mpr he] at hcond ⊢
      exact hcond
    · have hne : ¬ Even (m + 2 - (j.1 + 1)) := fun h ↦ he (heven.mp h)
      simp only [he, ↓reduceIte, hne] at hcond ⊢
      exact hcond

/-- The non-crossing doubleton `{(0, ⟨m, _⟩), (j, ⟨m + 1, _⟩)}` (`1 ≤ j < m`) is a valid
`1`-subgraph of `bipartPerm m 2` if and only if `m + j + 1` is even. -/
theorem isValidOneSubgraph_bipartPerm_two_noncrossing {m : ℕ} (j : Fin (m + 2))
    (hj1 : 1 ≤ j.1) (hjm : j.1 < m) :
    IsValidOneSubgraph (bipartPerm m 2) {(0, ⟨m, by omega⟩), (j, ⟨m + 1, by omega⟩)} ↔
      Even (m + j.1 + 1) := by
  let S : Finset (Fin (m + 2) × Fin (m + 2)) :=
    {(0, ⟨m, by omega⟩), (j, ⟨m + 1, by omega⟩)}
  have hS1 : IsOneSubgraph (bipartPerm m 2) S :=
    isOneSubgraph_bipartPerm_two_of_subset_pair (j₀ := 0) (j₁ := j)
      (by simp; omega) hjm (Finset.Subset.refl _)
  have hp0 : subToPF (bipartPerm m 2) S 0 = 0 := by
    conv_lhs => rw [← bipartPerm_two_apply_m m]
    exact subToPF_apply_of_mem hS1 (Finset.mem_insert_self _ _)
  have hp1 : subToPF (bipartPerm m 2) S 1 = j := by
    conv_lhs => rw [← bipartPerm_two_apply_m_add_one m]
    exact subToPF_apply_of_mem hS1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hjne : (0 : Fin (m + 2)) ≠ j :=
    Fin.ne_of_lt (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
  obtain ⟨h2, hs0, hsj, hsnone⟩ := mvpParkPrefix_twoedges_distinct_init hjne hp0 hp1
  rw [isValidOneSubgraph_bipartPerm_two_of_two_spots hS1 hj1 hjm 0 1 h2 hs0 hsj hsnone]
  by_cases he : Even (m + j.1 + 1) <;> simp [he, zero_ne_one_fin.symm]

/-- The crossing doubleton `{(0, ⟨m + 1, _⟩), (j, ⟨m, _⟩)}` (`1 ≤ j < m`) is a valid
`1`-subgraph of `bipartPerm m 2` if and only if `m + j + 1` is odd. -/
theorem isValidOneSubgraph_bipartPerm_two_crossing {m : ℕ} (j : Fin (m + 2))
    (hj1 : 1 ≤ j.1) (hjm : j.1 < m) :
    IsValidOneSubgraph (bipartPerm m 2) {(0, ⟨m + 1, by omega⟩), (j, ⟨m, by omega⟩)} ↔
      Odd (m + j.1 + 1) := by
  let S : Finset (Fin (m + 2) × Fin (m + 2)) :=
    {(0, ⟨m + 1, by omega⟩), (j, ⟨m, by omega⟩)}
  have hS1 : IsOneSubgraph (bipartPerm m 2) S := by
    refine isOneSubgraph_bipartPerm_two_of_subset_pair (j₀ := j) (j₁ := 0)
      hjm (by simp; omega) ?_
    rw [Finset.pair_comm]
  have hp0 : subToPF (bipartPerm m 2) S 0 = j := by
    conv_lhs => rw [← bipartPerm_two_apply_m m]
    exact subToPF_apply_of_mem hS1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hp1 : subToPF (bipartPerm m 2) S 1 = 0 := by
    conv_lhs => rw [← bipartPerm_two_apply_m_add_one m]
    exact subToPF_apply_of_mem hS1 (Finset.mem_insert_self _ _)
  have hjne : j ≠ (0 : Fin (m + 2)) :=
    Fin.ne_of_gt (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
  obtain ⟨h2, hsj, hs0, hsnone⟩ := mvpParkPrefix_twoedges_distinct_init hjne hp0 hp1
  rw [isValidOneSubgraph_bipartPerm_two_of_two_spots hS1 hj1 hjm 1 0 h2 hs0 hsj
    (fun s h0 hj ↦ hsnone s hj h0)]
  by_cases he : Even (m + j.1 + 1)
  · simp [he, zero_ne_one_fin.symm, Nat.not_odd_iff_even.mpr he]
  · simp [he, Nat.not_even_iff_odd.mp he]

/-- For each `j` with `1 ≤ j < m`, exactly one of the non-crossing pair
`{(0, ⟨m, _⟩), (j, ⟨m + 1, _⟩)}` and the crossing pair `{(0, ⟨m + 1, _⟩), (j, ⟨m, _⟩)}` is a
valid `1`-subgraph of `bipartPerm m 2`. -/
theorem isValidOneSubgraph_bipartPerm_two_noncrossing_iff_not_crossing {m : ℕ}
    (j : Fin (m + 2)) (hj1 : 1 ≤ j.1) (hjm : j.1 < m) :
    IsValidOneSubgraph (bipartPerm m 2) {(0, ⟨m, by omega⟩), (j, ⟨m + 1, by omega⟩)} ↔
      ¬ IsValidOneSubgraph (bipartPerm m 2) {(0, ⟨m + 1, by omega⟩), (j, ⟨m, by omega⟩)} := by
  rw [isValidOneSubgraph_bipartPerm_two_noncrossing j hj1 hjm,
    isValidOneSubgraph_bipartPerm_two_crossing j hj1 hjm, Nat.not_odd_iff_even]

/-- The doubleton `{(0, ⟨m, _⟩), (0, ⟨m + 1, _⟩)}` (`1 ≤ m`) is a valid `1`-subgraph of
`bipartPerm m 2` if and only if `m` is odd. -/
theorem isValidOneSubgraph_bipartPerm_two_both_zero {m : ℕ} (hm : 1 ≤ m) :
    IsValidOneSubgraph (bipartPerm m 2) {(0, ⟨m, by omega⟩), (0, ⟨m + 1, by omega⟩)} ↔
      Odd m := by
  let S : Finset (Fin (m + 2) × Fin (m + 2)) :=
    {(0, ⟨m, by omega⟩), (0, ⟨m + 1, by omega⟩)}
  have hS1 : IsOneSubgraph (bipartPerm m 2) S :=
    isOneSubgraph_bipartPerm_two_of_subset_pair (j₀ := 0) (j₁ := 0)
      (by simp; omega) (by simp; omega) (Finset.Subset.refl _)
  let p := subToPF (bipartPerm m 2) S
  have hp0 : p 0 = 0 := by
    dsimp [p]
    conv_lhs => rw [← bipartPerm_two_apply_m m]
    exact subToPF_apply_of_mem hS1 (Finset.mem_insert_self _ _)
  have hp1 : p 1 = 0 := by
    dsimp [p]
    conv_lhs => rw [← bipartPerm_two_apply_m_add_one m]
    exact subToPF_apply_of_mem hS1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hptail_all : ∀ c : Fin (m + 2), 2 ≤ c.1 → p c = ⟨c.1 - 2, by omega⟩ :=
    fun c hc ↦ subToPF_bipartPerm_two_of_two_le hS1 hc
  have h0_eq' : (0 : Fin (m + 2)) = ⟨0, by omega⟩ := Fin.ext rfl
  have h1_eq' : (1 : Fin (m + 2)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)])
  let spots₁ := Function.update (fun _ : Fin (m + 2) ↦ (none : Option (Fin (m + 2)))) 0 (some 0)
  have h1 : Combinatorics.mvpParkPrefix p 1 (by omega) = some spots₁ := by
    rw [Combinatorics.mvpParkPrefix_succ, Combinatorics.mvpParkPrefix_zero, Option.bind_some,
      ← h0_eq', hp0, mvpParkStep_eq_some_iff]
    exact Or.inl ⟨rfl, rfl⟩
  let spots₂ := Function.update (Function.update spots₁ 0 (some 1)) 1 (some 0)
  have h01_lt : (0 : Fin (m + 2)) < 1 :=
    Fin.lt_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)])
  have hs₁_0 : spots₁ 0 = some 0 := Function.update_self _ _ _
  have hs₁_1 : spots₁ 1 = none := Function.update_of_ne (ne_of_gt h01_lt) _ _
  have hbet : ∀ u : Fin (m + 2), 0 < u → u < 1 → spots₁ u ≠ none := by
    intro u h0u hu1
    have h1' : (0 : ℕ) < u.1 := h0u
    have h2' : u.1 < (1 : Fin (m + 2)).1 := hu1
    rw [Fin.val_one] at h2'
    omega
  have h2 : Combinatorics.mvpParkPrefix p 2 (by omega) = some spots₂ := by
    rw [Combinatorics.mvpParkPrefix_succ, h1, Option.bind_some, ← h1_eq', hp1,
      mvpParkStep_eq_some_iff]
    exact Or.inr ⟨0, 1, hs₁_0, h01_lt, hs₁_1, hbet, rfl⟩
  have ha : spots₂ ⟨2 - 2, by omega⟩ = some 1 := by
    rw [show (⟨2 - 2, by omega⟩ : Fin (m + 2)) = 0 from Fin.ext rfl]
    dsimp [spots₂]
    rw [Function.update_of_ne (ne_of_lt h01_lt), Function.update_self]
  have hb : spots₂ ⟨2 - 1, by omega⟩ = some 0 := by
    rw [show (⟨2 - 1, by omega⟩ : Fin (m + 2)) = 1 from h1_eq'.symm]
    dsimp [spots₂]
    exact Function.update_self _ _ _
  have hnone : ∀ s : Fin (m + 2), 2 ≤ s.1 → spots₂ s = none := by
    intro s hs
    have hne1 : s ≠ 1 := Fin.ne_of_gt (Fin.lt_def.mpr (by rw [Fin.val_one]; omega))
    have hne0 : s ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr (by rw [Fin.val_zero]; omega))
    dsimp [spots₂, spots₁]
    rw [Function.update_of_ne hne1, Function.update_of_ne hne0, Function.update_of_ne hne0]
  have htail := mvpOutcome?_eq_bipartPerm_two_iff_tail (t := 2) le_rfl (by omega)
    (1 : Fin (m + 2)) 0 h2 (fun s hs ↦ absurd hs (Nat.not_lt_zero _)) ha hb hnone
    (fun c hc ↦ hptail_all c hc)
  rw [isValidOneSubgraph_iff]
  have hm_eq : m + 2 - 2 = m := by omega
  rw [hm_eq] at htail
  constructor
  · rintro ⟨_, hmvp⟩
    rw [htail] at hmvp
    by_cases he : Even m
    · simp [he, zero_ne_one_fin.symm] at hmvp
    · exact Nat.not_even_iff_odd.mp he
  · intro ho
    refine ⟨hS1, htail.mpr ?_⟩
    simp [Nat.not_even_iff_odd.mpr ho]

/-! ### Enumeration of `validOneSubgraphs (bipartPerm m 2)` and `mvpFibre (bipartPerm m 2)` -/

/-- Exact count of valid `1`-subgraphs of `bipartPerm (m + 1) 2` having an edge incident to `0`. -/
theorem card_validOneSubgraphs_bipartPerm_two_zero_incident (m : ℕ) :
    ((validOneSubgraphs (bipartPerm (m + 1) 2)).filter fun S ↦ ∃ e ∈ S, e.1 = 0).card =
      m + 2 + if Odd (m + 1) then 1 else 0 := by
  let v₀ : Fin (m + 3) := ⟨m + 1, by omega⟩
  let v₁ : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hv01 : v₀ ≠ v₁ := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [v₀, v₁]; omega))
  let sL : Finset (Fin (m + 3) × Fin (m + 3)) := {(0, v₀)}
  let sR : Finset (Fin (m + 3) × Fin (m + 3)) := {(0, v₁)}
  let sB : Finset (Fin (m + 3) × Fin (m + 3)) := {(0, v₀), (0, v₁)}
  let J : Finset (Fin (m + 3)) := Finset.univ.filter fun j ↦ 1 ≤ j.1 ∧ j.1 < m + 1
  let twoOneZero (j : Fin (m + 3)) : Finset (Fin (m + 3) × Fin (m + 3)) :=
    if Even (m + 1 + j.1 + 1) then {(0, v₀), (j, v₁)} else {(0, v₁), (j, v₀)}
  let base : Finset (Finset (Fin (m + 3) × Fin (m + 3))) := {sL, sR} ∪ J.image twoOneZero
  have hsLR : sL ≠ sR := fun h ↦ by
    have hmem : (0, v₀) ∈ sR := h ▸ Finset.mem_singleton_self (0, v₀)
    rw [Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact hv01 hmem.2
  have htwo_card : ∀ j ∈ J, (twoOneZero j).card = 2 := by
    intro j _
    dsimp [twoOneZero]
    split_ifs
    · exact Finset.card_pair fun h ↦ hv01 (congrArg Prod.snd h)
    · exact Finset.card_pair fun h ↦ hv01 (congrArg Prod.snd h).symm
  have hdisj : Disjoint ({sL, sR} : Finset (Finset (Fin (m + 3) × Fin (m + 3))))
      (J.image twoOneZero) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rw [Finset.mem_image] at hS2
    obtain ⟨j, hj, rfl⟩ := hS2
    have hc2 := htwo_card j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS1
    rcases hS1 with h | h <;> rw [h] at hc2 <;> simp [sL, sR] at hc2
  have hinj : Set.InjOn twoOneZero (J : Set (Fin (m + 3))) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
    rcases hj₂ with ⟨_, hj2_ge, _⟩
    dsimp [twoOneZero] at heq
    split_ifs at heq with h1 h2 h2
    · have hmem : (j₁, v₁) ∈ ({(0, v₀), (j₂, v₁)} : Finset (Fin (m + 3) × Fin (m + 3))) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hv⟩ | ⟨hje, _⟩ <;> [exact absurd hv.symm hv01; exact hje]
    · have hmem : (0, v₀) ∈ ({(0, v₁), (j₂, v₀)} : Finset (Fin (m + 3) × Fin (m + 3))) :=
        heq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hv⟩ | ⟨h0j, _⟩
      · exact absurd hv hv01
      · have hj2_0 : j₂.1 = 0 := by simpa using congrArg Fin.val h0j.symm
        omega
    · have hmem : (0, v₁) ∈ ({(0, v₀), (j₂, v₁)} : Finset (Fin (m + 3) × Fin (m + 3))) :=
        heq ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hv⟩ | ⟨h0j, _⟩
      · exact absurd hv.symm hv01
      · have hj2_0 : j₂.1 = 0 := by simpa using congrArg Fin.val h0j.symm
        omega
    · have hmem : (j₁, v₀) ∈ ({(0, v₁), (j₂, v₀)} : Finset (Fin (m + 3) × Fin (m + 3))) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, hv⟩ | ⟨hje, _⟩ <;> [exact absurd hv hv01; exact hje]
  have hJ_card : J.card = m := by
    symm
    conv_lhs => rw [← Finset.card_range m]
    refine Finset.card_bij
      (fun k hk ↦ (⟨k + 1, by rw [Finset.mem_range] at hk; omega⟩ : Fin (m + 3))) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩
    · intro a _ b _ h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨j.1 - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
  have hbase_card : base.card = m + 2 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hsLR,
      Finset.card_image_of_injOn hinj, hJ_card]
    omega
  have hsB_notMem : sB ∉ base := by
    intro hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h1 | h2
    · have hc : sB.card = 2 := Finset.card_pair fun h ↦ hv01 (congrArg Prod.snd h)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with h | h <;> rw [h] at hc <;> simp [sL, sR] at hc
    · rw [Finset.mem_image] at h2
      obtain ⟨j, hj, heq⟩ := h2
      rw [Finset.mem_filter] at hj
      dsimp [twoOneZero] at heq
      split_ifs at heq
      · have hm' : (j, v₁) ∈ sB := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [sB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm'
        rcases hm' with ⟨_, hv⟩ | ⟨hj0, _⟩
        · exact hv01 hv.symm
        · have hjval : j.1 = 0 := by simpa using congrArg Fin.val hj0
          omega
      · have hm' : (j, v₀) ∈ sB := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [sB, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm'
        rcases hm' with ⟨hj0, _⟩ | ⟨_, hv⟩
        · have hjval : j.1 = 0 := by simpa using congrArg Fin.val hj0
          omega
        · exact hv01 hv
  have hbase_sub : base ⊆
      (validOneSubgraphs (bipartPerm (m + 1) 2)).filter fun S ↦ ∃ e ∈ S, e.1 = 0 := by
    intro S hS
    rw [Finset.mem_filter, mem_validOneSubgraphs]
    rw [Finset.mem_union] at hS
    rcases hS with h1 | h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · exact ⟨isValidOneSubgraph_bipartPerm_two_singleton_left (Nat.succ_pos m),
          (0, v₀), Finset.mem_singleton_self _, rfl⟩
      · exact ⟨isValidOneSubgraph_bipartPerm_two_singleton_right (Nat.succ_pos m),
          (0, v₁), Finset.mem_singleton_self _, rfl⟩
    · rw [Finset.mem_image] at h2
      obtain ⟨j, hj, rfl⟩ := h2
      rw [Finset.mem_filter] at hj
      dsimp [twoOneZero]
      split_ifs with he
      · refine ⟨(isValidOneSubgraph_bipartPerm_two_noncrossing j hj.2.1 hj.2.2).mpr he,
          (0, v₀), Finset.mem_insert_self _ _, rfl⟩
      · refine ⟨(isValidOneSubgraph_bipartPerm_two_crossing j hj.2.1 hj.2.2).mpr
          (Nat.not_even_iff_odd.mp he), (0, v₁), Finset.mem_insert_self _ _, rfl⟩
  have hmem_F (S : Finset (Fin (m + 3) × Fin (m + 3))) :
      S ∈ (validOneSubgraphs (bipartPerm (m + 1) 2)).filter (fun S ↦ ∃ e ∈ S, e.1 = 0) ↔
        S ∈ base ∨ (S = sB ∧ Odd (m + 1)) := by
    rw [Finset.mem_filter, mem_validOneSubgraphs]
    constructor
    · rintro ⟨hval, hex⟩
      have hcls := (mem_oneSubgraphs_bipartPerm_two_zero_incident_iff (Nat.succ_pos m)).mp
        ⟨mem_oneSubgraphs.mpr hval.isOneSubgraph, hex⟩
      rcases hcls with rfl | rfl | rfl | ⟨j, hj1, hjm, rfl | rfl⟩
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
      · exact Or.inl (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · exact Or.inr ⟨rfl, (isValidOneSubgraph_bipartPerm_two_both_zero (Nat.succ_pos m)).mp hval⟩
      · have he := (isValidOneSubgraph_bipartPerm_two_noncrossing j hj1 hjm).mp hval
        refine Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, ?_⟩))
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hjm⟩
        · simp [twoOneZero, he, v₀, v₁]
      · have ho := (isValidOneSubgraph_bipartPerm_two_crossing j hj1 hjm).mp hval
        refine Or.inl (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, ?_⟩))
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1, hjm⟩
        · simp [twoOneZero, Nat.not_even_iff_odd.mpr ho, v₀, v₁]
    · rintro (hmem | ⟨rfl, hodd⟩)
      · simpa [Finset.mem_filter, mem_validOneSubgraphs] using hbase_sub hmem
      · exact ⟨(isValidOneSubgraph_bipartPerm_two_both_zero (Nat.succ_pos m)).mpr hodd,
          (0, v₀), Finset.mem_insert_self _ _, rfl⟩
  by_cases hodd : Odd (m + 1)
  · have hset :
        ((validOneSubgraphs (bipartPerm (m + 1) 2)).filter fun S ↦ ∃ e ∈ S, e.1 = 0) =
          insert sB base := by
      ext S
      rw [hmem_F, Finset.mem_insert]
      simp [hodd, or_comm]
    rw [hset, Finset.card_insert_of_notMem hsB_notMem, hbase_card]
    simp [hodd]
  · have hset :
        ((validOneSubgraphs (bipartPerm (m + 1) 2)).filter fun S ↦ ∃ e ∈ S, e.1 = 0) = base := by
      ext S
      rw [hmem_F]
      simp [hodd]
    rw [hset, hbase_card]
    simp [hodd]

/-- Closed-form enumeration of valid `1`-subgraphs of `bipartPerm m 2`:
`|(validOneSubgraphs (bipartPerm m 2))| = m + 1 + (m + 1) ^ 2 / 2`. -/
theorem card_validOneSubgraphs_bipartPerm_two (m : ℕ) :
    (validOneSubgraphs (bipartPerm m 2)).card = m + 1 + (m + 1) ^ 2 / 2 := by
  induction m with
  | zero =>
    have hb0 : bipartPerm 0 2 = 1 := by
      ext i
      rw [Equiv.Perm.coe_one, id_eq, bipartPerm_apply_of_ge (Nat.zero_le _), Nat.sub_zero]
    have hset : validOneSubgraphs (bipartPerm 0 2) = {∅} := by
      ext S
      rw [mem_validOneSubgraphs, Finset.mem_singleton]
      constructor
      · intro hval
        have hsub := hval.isOneSubgraph.subset_invSet
        rw [hb0, invSet_one, Finset.subset_empty] at hsub
        exact hsub
      · rintro rfl
        exact isValidOneSubgraph_empty _
    rw [hset, Finset.card_singleton]
    decide
  | succ m ih =>
    rw [card_validOneSubgraphs_bipartPerm_two_eq, ih,
      card_validOneSubgraphs_bipartPerm_two_zero_incident]
    rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hnot : ¬ Odd (m + 1) := Nat.not_odd_iff_even.mpr ⟨k, hk⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      have hsq1 : (m + 1) ^ 2 = 2 * (2 * k ^ 2) := by
        rw [hk]
        ring
      have hsq2 : (m + 1 + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by
        rw [hk]
        ring
      rw [hsq1, hsq2, Nat.mul_div_right _ (by decide),
        Nat.mul_add_div (by decide : 0 < 2)]
      omega
    · have hodd : Odd (m + 1) := ⟨k, hk⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
      have hsq1 : (m + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by
        rw [hk]
        ring
      have hsq2 : (m + 1 + 1) ^ 2 = 2 * (2 * (k + 1) ^ 2) := by
        rw [hk]
        ring
      have hkk : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      rw [hsq1, hsq2, Nat.mul_add_div (by decide : 0 < 2),
        Nat.mul_div_right _ (by decide), hkk]
      omega

/-- Closed-form enumeration of the MVP outcome fibre of `bipartPerm m 2`:
`|(Combinatorics.mvpFibre (bipartPerm m 2))| = m + 1 + (m + 1) ^ 2 / 2`. -/
theorem card_mvpFibre_bipartPerm_two (m : ℕ) :
    (Combinatorics.mvpFibre (bipartPerm m 2)).card = m + 1 + (m + 1) ^ 2 / 2 := by
  rw [card_mvpFibre_eq_card_validOneSubgraphs, card_validOneSubgraphs_bipartPerm_two]

end Papers.arxiv_2309_11788
