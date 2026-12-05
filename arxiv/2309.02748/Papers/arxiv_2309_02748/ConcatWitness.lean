module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galina Jirásková, "Operations on Boolean
   and Alternating Finite Automata", arXiv:2309.02748, https://arxiv.org/abs/2309.02748, DOI:
   https://doi.org/10.4204/EPTCS.386.1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02748.StarWitness

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concatenation Tightness Witness for Theorem 11 (`2 ≤ m`, `1 ≤ n`)

Formalizes the binary tightness witness for concatenation on AFAs (`main.tex:579-604`):

* **Theorem 11 (tightness, `2 ≤ m`, `1 ≤ n`)** (`thm_concat_afa_tight`): pairing a cyclic
  `2^n`-state DFA (with `2^(n - 1)` accepting states) and Palmovský's `2^m`-state DFA `palDFA`
  (with `2^(m - 1)` accepting states), the subset DFA `concatDFA` for `(K * L).reverse` reaches
  every valid state except `(0, {2^m - 1})`, all valid states are pairwise distinguishable, and the
  number of reachable accepting states strictly exceeds `2^(2^m + n - 1)`. Hence every AFA for
  `K * L` has at least `2^m + n + 1` states, and every BFA for `K * L` has at least `2^m + n`
  states. (At `m = 1`, `thm_concat_afa_one_state_bound` in `Operations.lean` proves `2^1 + n` AFA
  states suffice, while `ConcatOneWitness.lean` completes Theorem 10 BFA tightness at `m = 1`.)
-/

public section

namespace Papers.arxiv_2309_02748

universe u

section ConcatPalWitness

variable {α : Type u}

private theorem dfa_eval_append {σ : Type*} (M : DFA α σ) (u v : List α) :
    M.eval (u ++ v) = M.evalFrom (M.eval u) v := by
  rw [DFA.eval, DFA.evalFrom_of_append, ← DFA.eval]

/-- Cyclic `M`-state DFA (`M ≥ 2`) where `a` increments modulo `M`, all other letters act as the
identity, and the accepting states are `{ M / 2, ..., M - 1 }`. -/
private noncomputable def cycDFA (a : α) (M : ℕ) (hM : 2 ≤ M) : DFA α (Fin M) where
  step q sym := by
    classical
    exact if sym = a then ⟨(q.val + 1) % M, Nat.mod_lt _ (by omega)⟩ else q
  start := ⟨0, by omega⟩
  accept := { q | M / 2 ≤ q.val }

private theorem cycDFA_step_a {a : α} {M : ℕ} (hM : 2 ≤ M) (q : Fin M) :
    (cycDFA a M hM).step q a = ⟨(q.val + 1) % M, Nat.mod_lt _ (by omega)⟩ := by
  classical simp [cycDFA]

private theorem cycDFA_step_b {a b : α} (hab : b ≠ a) {M : ℕ} (hM : 2 ≤ M) (q : Fin M) :
    (cycDFA a M hM).step q b = q := by
  classical simp [cycDFA, hab]

private theorem cycDFA_accept_card {a : α} {M : ℕ} (hM : 2 ≤ M) (heven : M % 2 = 0) :
    Nat.card (cycDFA a M hM).accept = M / 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  let e : (cycDFA a M hM).accept ≃ Fin (M / 2) :=
    { toFun := fun q ↦ ⟨q.1.val - M / 2, by
        have hlt := q.1.isLt
        have hge : M / 2 ≤ q.1.val := q.2
        omega⟩
      invFun := fun i ↦ ⟨⟨M / 2 + i.val, by have := i.isLt; omega⟩, by
        change M / 2 ≤ M / 2 + i.val; omega⟩
      left_inv := fun ⟨⟨q, hq⟩, hge⟩ ↦ by
        ext
        change M / 2 + (q - M / 2) = q
        change M / 2 ≤ q at hge
        omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext
        change M / 2 + i - M / 2 = i
        omega }
  rw [Fintype.card_congr e, Fintype.card_fin]

private abbrev CPState (a : α) (M : ℕ) (hM : 2 ≤ M) (N : ℕ) (hN : 4 ≤ N) :=
  { p : Fin M × Set (Fin N) // p.1 ∈ (cycDFA a M hM).accept → (palDFA a N hN).start ∈ p.2 }

private noncomputable abbrev cpDFA (a : α) (M : ℕ) (hM : 2 ≤ M) (N : ℕ) (hN : 4 ≤ N) :
    DFA α (CPState a M hM N hN) :=
  concatDFA (cycDFA a M hM) (palDFA a N hN)

private def predM {M : ℕ} (hM : 2 ≤ M) (q : Fin M) : Fin M :=
  ⟨(q.val + M - 1) % M, Nat.mod_lt _ (by omega)⟩

private theorem predM_step_a {a : α} {M : ℕ} (hM : 2 ≤ M) (q : Fin M) :
    (cycDFA a M hM).step (predM hM q) a = q := by
  rw [cycDFA_step_a]
  ext
  change ((q.val + M - 1) % M + 1) % M = q.val
  have hq := q.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show q.val + M - 1 + 1 = q.val + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

private theorem cpDFA_step_a_fst {a : α} {M : ℕ} (hM : 2 ≤ M) {N : ℕ} (hN : 4 ≤ N)
    (st : CPState a M hM N hN) :
    ((cpDFA a M hM N hN).step st a).1.1 =
      ⟨(st.1.1.val + 1) % M, Nat.mod_lt _ (by omega)⟩ := by
  rw [concatDFA_step_fst, cycDFA_step_a]

private theorem cpDFA_step_a_snd {a : α} {M : ℕ} (hM : 2 ≤ M) {N : ℕ} (hN : 4 ≤ N)
    (st : CPState a M hM N hN) (r : Fin N) :
    r ∈ ((cpDFA a M hM N hN).step st a).1.2 ↔
      (∃ s ∈ st.1.2, (⟨(s.val + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = r) ∨
      (M / 2 ≤ (st.1.1.val + 1) % M ∧ r.val = 0) := by
  rw [concatDFA_step_snd]
  have h1 : ∀ s : Fin N, (palDFA a N hN).step s a =
      ⟨(s.val + 1) % N, Nat.mod_lt _ (by omega)⟩ := fun s ↦ palDFA_step_a hN s
  have h2 : (cycDFA a M hM).step st.1.1 a ∈ (cycDFA a M hM).accept ↔
      M / 2 ≤ (st.1.1.val + 1) % M := by
    rw [cycDFA_step_a]; rfl
  have h3 : r = (palDFA a N hN).start ↔ r.val = 0 := by
    rw [palDFA_start, Fin.ext_iff]
  simp only [h1, h2, h3]

private theorem cpDFA_step_b {a b : α} (hab : b ≠ a) {M : ℕ} (hM : 2 ≤ M) {N : ℕ} (hN : 4 ≤ N)
    (st : CPState a M hM N hN) :
    ((cpDFA a M hM N hN).step st b).1 =
      (st.1.1, (fun s ↦ (palDFA a N hN).step s b) '' st.1.2) := by
  apply Prod.ext
  · rw [concatDFA_step_fst, cycDFA_step_b hab]
  · ext r
    rw [concatDFA_step_snd, cycDFA_step_b hab]
    simp only [Set.mem_image]
    constructor
    · rintro (h | ⟨hacc, rfl⟩)
      · exact h
      · refine ⟨(palDFA a N hN).start, st.2 hacc, ?_⟩
        rw [palDFA_start, palDFA_step_b hab]; simp
    · exact Or.inl

private theorem cpDFA_evalFrom_b_rep {a b : α} (hab : b ≠ a) {M : ℕ} (hM : 2 ≤ M)
    {N : ℕ} (hN : 4 ≤ N) (st : CPState a M hM N hN) (k : ℕ) :
    ((cpDFA a M hM N hN).evalFrom st (List.replicate k b)).1 =
      (st.1.1, (fun s ↦ (palDFA a N hN).evalFrom s (List.replicate k b)) '' st.1.2) := by
  induction k generalizing st with
  | zero =>
    simp [DFA.evalFrom_nil]
  | succ k ih =>
    rw [List.replicate_succ, DFA.evalFrom_cons, ih, cpDFA_step_b hab]
    apply Prod.ext
    · rfl
    · ext r
      simp only [Set.mem_image]
      constructor
      · rintro ⟨t, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨(palDFA a N hN).step s b, ⟨s, hs, rfl⟩, rfl⟩

/-- Unified transition lemma for reachability: given `S = ({0}? ∪ {N-1}? ∪ T)` with
`T ⊆ {1, ..., N - 2}` nonempty and `t₁ = min T`, `d = t₁ - 1`, reading `[a] ++ b^d` from the
shifted preimage `(predM q, U)` lands exactly at `(q, S)`. -/
private theorem cpDFA_step_a_b_rep {a b : α} (hab : b ≠ a) {M : ℕ} (hM : 2 ≤ M)
    {N : ℕ} (hN : 4 ≤ N) (q : Fin M) (T S U : Finset (Fin N))
    (hT_ne : T.Nonempty) (hT_bounds : ∀ x ∈ T, 1 ≤ x.val ∧ x.val ≤ N - 2)
    (hasZero hasLast : Bool)
    (hS_spec : ∀ r : Fin N, r ∈ S ↔
      (r.val = 0 ∧ hasZero = true) ∨ (r.val = N - 1 ∧ hasLast = true) ∨ r ∈ T)
    (hacc_zero : M / 2 ≤ q.val → hasZero = true)
    (hU_sub : ∀ u ∈ U,
      (∃ x ∈ T, u.val = x.val - (T.min' hT_ne).val) ∨
      (hasLast = true ∧ u.val = N - 2) ∨
      (hasZero = true ∧ q.val < M / 2 ∧ u.val = N - 1))
    (hU_T : ∀ x, ∀ hx : x ∈ T, (⟨x.val - (T.min' hT_ne).val, by
      have := (hT_bounds x hx).2; omega⟩ : Fin N) ∈ U)
    (hU_last : hasLast = true → (⟨N - 2, by omega⟩ : Fin N) ∈ U)
    (hU_zero : hasZero = true → q.val < M / 2 → (⟨N - 1, by omega⟩ : Fin N) ∈ U)
    (st : CPState a M hM N hN) (hst : st.1 = (predM hM q, (U : Set (Fin N)))) :
    ((cpDFA a M hM N hN).evalFrom st
      ([a] ++ List.replicate ((T.min' hT_ne).val - 1) b)).1 = (q, (S : Set (Fin N))) := by
  let t₁ := T.min' hT_ne
  let d := t₁.val - 1
  have ht₁_mem : t₁ ∈ T := Finset.min'_mem T hT_ne
  have ht₁_bounds := hT_bounds t₁ ht₁_mem
  have hmin_le : ∀ x ∈ T, t₁.val ≤ x.val := fun x hx ↦ Finset.min'_le T x hx
  have hstep_a_fst : ((cpDFA a M hM N hN).step st a).1.1 = q := by
    rw [concatDFA_step_fst, show st.1.1 = predM hM q from congrArg Prod.fst hst, predM_step_a]
  have hstep_a_snd : ∀ y : Fin N, y ∈ ((cpDFA a M hM N hN).step st a).1.2 ↔
      (y.val = 0 ∧ hasZero = true) ∨ (y.val = N - 1 ∧ hasLast = true) ∨
      (∃ x ∈ T, y.val = x.val - d) := by
    intro y
    rw [cpDFA_step_a_snd]
    have hq_mod : (st.1.1.val + 1) % M = q.val := by
      have := congrArg Fin.val hstep_a_fst
      rw [cpDFA_step_a_fst] at this
      exact this
    rw [hq_mod, show st.1.2 = (U : Set (Fin N)) from congrArg Prod.snd hst]
    constructor
    · rintro (⟨u, hu, hu_eq⟩ | ⟨hacc, hy0⟩)
      · have hu_val : (u.val + 1) % N = y.val := congrArg Fin.val hu_eq
        rcases hU_sub u hu with ⟨x, hx, hux⟩ | ⟨hl, hu2⟩ | ⟨hz, _, hu1⟩
        · right; right
          have hx_b := hT_bounds x hx
          have hle := hmin_le x hx
          refine ⟨x, hx, ?_⟩
          have hmod : (u.val + 1) % N = u.val + 1 := Nat.mod_eq_of_lt (by omega)
          omega
        · right; left
          have hmod : (u.val + 1) % N = N - 1 := by
            rw [hu2, show N - 2 + 1 = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          exact ⟨by omega, hl⟩
        · left
          have hmod : (u.val + 1) % N = 0 := by
            rw [hu1, show N - 1 + 1 = N by omega, Nat.mod_self]
          exact ⟨by omega, hz⟩
      · exact Or.inl ⟨hy0, hacc_zero hacc⟩
    · rintro (⟨hy0, hz⟩ | ⟨hyl, hl⟩ | ⟨x, hx, hyx⟩)
      · by_cases hacc : M / 2 ≤ q.val
        · exact Or.inr ⟨hacc, hy0⟩
        · left
          refine ⟨⟨N - 1, by omega⟩, hU_zero hz (by omega), ?_⟩
          ext; change (N - 1 + 1) % N = y.val
          rw [show N - 1 + 1 = N by omega, Nat.mod_self, hy0]
      · left
        refine ⟨⟨N - 2, by omega⟩, hU_last hl, ?_⟩
        ext; change (N - 2 + 1) % N = y.val
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · left
        have hx_b := hT_bounds x hx
        have hle := hmin_le x hx
        refine ⟨⟨x.val - t₁.val, by omega⟩, hU_T x hx, ?_⟩
        ext; change (x.val - t₁.val + 1) % N = y.val
        rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [DFA.evalFrom_of_append, DFA.evalFrom_singleton, cpDFA_evalFrom_b_rep hab, hstep_a_fst]
  apply Prod.ext
  · rfl
  · ext r
    simp only [Set.mem_image, Finset.mem_coe, hS_spec]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (hstep_a_snd y).mp hy with ⟨hy0, hz⟩ | ⟨hyl, hl⟩ | ⟨x, hx, hyx⟩
      · left
        have hy' : y = ⟨0, by omega⟩ := Fin.ext hy0
        rw [hy', palDFA_evalFrom_b_rep_zero hab]
        exact ⟨rfl, hz⟩
      · right; left
        have hy' : y = ⟨N - 1, by omega⟩ := Fin.ext hyl
        rw [hy', palDFA_evalFrom_b_rep_last hab]
        exact ⟨rfl, hl⟩
      · right; right
        have hx_b := hT_bounds x hx
        have hle := hmin_le x hx
        rw [palDFA_evalFrom_b_rep_mid hab hN y d (by omega) (by omega)]
        have hEq : (⟨y.val + d, by omega⟩ : Fin N) = x := by
          ext; change y.val + d = x.val; omega
        rw [hEq]
        exact hx
    · rintro (⟨hr0, hz⟩ | ⟨hrl, hl⟩ | hrT)
      · refine ⟨⟨0, by omega⟩, (hstep_a_snd _).mpr (Or.inl ⟨rfl, hz⟩), ?_⟩
        rw [palDFA_evalFrom_b_rep_zero hab]; exact Fin.ext hr0.symm
      · refine ⟨⟨N - 1, by omega⟩, (hstep_a_snd _).mpr (Or.inr (Or.inl ⟨rfl, hl⟩)), ?_⟩
        rw [palDFA_evalFrom_b_rep_last hab]; exact Fin.ext hrl.symm
      · have hr_b := hT_bounds r hrT
        have hle := hmin_le r hrT
        refine ⟨⟨r.val - d, by omega⟩, (hstep_a_snd _).mpr (Or.inr (Or.inr ⟨r, hrT, rfl⟩)), ?_⟩
        rw [palDFA_evalFrom_b_rep_mid hab hN _ d (by change 1 ≤ r.val - d; omega)
          (by change r.val - d + d ≤ N - 2; omega)]
        ext; change r.val - d + d = r.val; omega

/-- Factored shifted-preimage step for `cpDFA_reachable`: given `S` with nonempty interior
`T := (S.erase 0).erase (N - 1)`, builds a valid preimage `U` (containing `0`) of controlled size
(`S.card - 1` when `0 ∈ S ∧ M / 2 ≤ q`, and `S.card` otherwise) that steps to `(q, S)` via
`[a] ++ b^d`. -/
private theorem cpDFA_shift_preimage {a b : α} (hab : b ≠ a) {M : ℕ} (hM : 2 ≤ M)
    {N : ℕ} (hN : 4 ≤ N) (q : Fin M) (S : Finset (Fin N))
    (hvalid : M / 2 ≤ q.val → (⟨0, by omega⟩ : Fin N) ∈ S)
    (hT_ne : ((S.erase ⟨0, by omega⟩).erase ⟨N - 1, by omega⟩).Nonempty) :
    ∃ (U : Finset (Fin N)) (d : ℕ),
      (⟨0, by omega⟩ : Fin N) ∈ U ∧
      (U.card = if (⟨0, by omega⟩ : Fin N) ∈ S ∧ M / 2 ≤ q.val then S.card - 1 else S.card) ∧
      ∀ st : CPState a M hM N hN, st.1 = (predM hM q, (U : Set (Fin N))) →
        ((cpDFA a M hM N hN).evalFrom st ([a] ++ List.replicate d b)).1 =
          (q, (S : Set (Fin N))) := by
  classical
  let zN : Fin N := ⟨0, by omega⟩
  let lastN : Fin N := ⟨N - 1, by omega⟩
  let T : Finset (Fin N) := (S.erase zN).erase lastN
  have hT_bounds : ∀ x ∈ T, 1 ≤ x.val ∧ x.val ≤ N - 2 := by
    intro x hx
    have h1 : x ≠ lastN := (Finset.mem_erase.mp hx).1
    have h2 : x ≠ zN := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    have hlt := x.isLt
    have h1' : x.val ≠ N - 1 := fun h ↦ h1 (Fin.ext h)
    have h2' : x.val ≠ 0 := fun h ↦ h2 (Fin.ext h)
    omega
  let t₁ := T.min' hT_ne
  let f : Fin N → Fin N := fun x ↦ ⟨x.val - t₁.val, by have := x.isLt; omega⟩
  let U₀ : Finset (Fin N) := T.image f ∪ (if lastN ∈ S then {⟨N - 2, by omega⟩} else ∅)
  let addLast : Bool := decide (zN ∈ S ∧ q.val < M / 2)
  let U : Finset (Fin N) := if addLast = true then insert lastN U₀ else U₀
  have hinj : Set.InjOn f (T : Set (Fin N)) := by
    intro x hx y hy hxy
    have h1 := Finset.min'_le T x hx
    have h2 := Finset.min'_le T y hy
    have hv : x.val - t₁.val = y.val - t₁.val := congrArg Fin.val hxy
    exact Fin.ext (by omega)
  have hT_img : (T.image f).card = T.card := Finset.card_image_of_injOn hinj
  have hN2_not : (⟨N - 2, by omega⟩ : Fin N) ∉ T.image f := by
    simp only [Finset.mem_image]
    rintro ⟨x, hx, hfx⟩
    have hxb := hT_bounds x hx
    have ht1b := hT_bounds t₁ (Finset.min'_mem T hT_ne)
    have hv : x.val - t₁.val = N - 2 := congrArg Fin.val hfx
    omega
  have hlast_not : lastN ∉ U₀ := by
    dsimp [U₀]
    simp only [Finset.mem_union, Finset.mem_image, not_or]
    constructor
    · rintro ⟨x, hx, hfx⟩
      have hxb := hT_bounds x hx
      have ht1b := hT_bounds t₁ (Finset.min'_mem T hT_ne)
      have hv : x.val - t₁.val = N - 1 := congrArg Fin.val hfx
      omega
    · split_ifs
      · rw [Finset.mem_singleton]
        intro h
        have hv : N - 1 = N - 2 := congrArg Fin.val h
        omega
      · exact Finset.notMem_empty _
  have hU0_card : U₀.card = T.card + (if lastN ∈ S then 1 else 0) := by
    dsimp [U₀]
    by_cases hl : lastN ∈ S
    · simp only [hl, ↓reduceIte]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hN2_not),
        Finset.card_singleton, hT_img]
    · simp only [hl, ↓reduceIte, Finset.union_empty, hT_img, Nat.add_zero]
  have hS_decomp : S.card = T.card + (if zN ∈ S then 1 else 0) + (if lastN ∈ S then 1 else 0) := by
    have h1 : (S.erase zN).card + (if zN ∈ S then 1 else 0) = S.card := by
      by_cases hz : zN ∈ S
      · simp only [hz, ↓reduceIte]
        exact Finset.card_erase_add_one hz
      · simp only [hz, ↓reduceIte, Finset.erase_eq_of_notMem hz, Nat.add_zero]
    have h2 : T.card + (if lastN ∈ S then 1 else 0) = (S.erase zN).card := by
      dsimp [T]
      by_cases hl : lastN ∈ S
      · have hl' : lastN ∈ S.erase zN :=
          Finset.mem_erase.mpr ⟨by intro h; have : N - 1 = 0 := congrArg Fin.val h; omega, hl⟩
        simp only [hl, ↓reduceIte]
        exact Finset.card_erase_add_one hl'
      · have hl' : lastN ∉ S.erase zN := fun h ↦ hl (Finset.mem_erase.mp h).2
        simp only [hl, ↓reduceIte, Finset.erase_eq_of_notMem hl', Nat.add_zero]
    omega
  have hzU0 : zN ∈ U₀ := by
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨t₁, Finset.min'_mem T hT_ne, ?_⟩
    ext; change t₁.val - t₁.val = 0; omega
  have hzU : zN ∈ U := by
    dsimp [U]
    split_ifs
    · exact Finset.mem_insert_of_mem hzU0
    · exact hzU0
  have hU_card : U.card = if zN ∈ S ∧ M / 2 ≤ q.val then S.card - 1 else S.card := by
    dsimp only [U, addLast]
    split_ifs with h1 h2 h2
    · rw [decide_eq_true_eq] at h1; omega
    · rw [decide_eq_true_eq] at h1
      rw [Finset.card_insert_of_notMem hlast_not]
      simp only [h1.1, ↓reduceIte] at hS_decomp; omega
    · simp only [h2.1, ↓reduceIte] at hS_decomp; omega
    · by_cases hz : zN ∈ S
      · exfalso
        have hqlt : q.val < M / 2 := by
          by_contra hge; exact h2 ⟨hz, by omega⟩
        exact h1 (decide_eq_true ⟨hz, hqlt⟩)
      · simp only [hz, ↓reduceIte] at hS_decomp; omega
  refine ⟨U, t₁.val - 1, hzU, hU_card, fun st hst ↦ ?_⟩
  exact cpDFA_step_a_b_rep hab hM hN q T S U hT_ne hT_bounds
    (decide (zN ∈ S)) (decide (lastN ∈ S))
    (fun r ↦ by
      simp only [decide_eq_true_eq]
      constructor
      · intro hr
        by_cases hr0 : r.val = 0
        · have heq : r = zN := Fin.ext hr0
          exact Or.inl ⟨hr0, heq ▸ hr⟩
        by_cases hrl : r.val = N - 1
        · have heq : r = lastN := Fin.ext hrl
          exact Or.inr (Or.inl ⟨hrl, heq ▸ hr⟩)
        · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨fun h ↦ hrl (congrArg Fin.val h),
            Finset.mem_erase.mpr ⟨fun h ↦ hr0 (congrArg Fin.val h), hr⟩⟩))
      · rintro (⟨hr0, hz⟩ | ⟨hrl, hl⟩ | hrT)
        · have heq : r = zN := Fin.ext hr0; exact heq ▸ hz
        · have heq : r = lastN := Fin.ext hrl; exact heq ▸ hl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hrT).2).2)
    (fun hacc ↦ decide_eq_true (hvalid hacc))
    (fun u hu ↦ by
      have hu_cases : (addLast = true ∧ u = lastN) ∨ u ∈ U₀ := by
        dsimp [U] at hu
        split_ifs at hu with hadd
        · rcases Finset.mem_insert.mp hu with rfl | h0
          · exact Or.inl ⟨hadd, rfl⟩
          · exact Or.inr h0
        · exact Or.inr hu
      rcases hu_cases with ⟨hadd, rfl⟩ | hu0
      · have hpair : zN ∈ S ∧ q.val < M / 2 := of_decide_eq_true hadd
        exact Or.inr (Or.inr ⟨decide_eq_true hpair.1, hpair.2, rfl⟩)
      · rcases Finset.mem_union.mp hu0 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
          exact Or.inl ⟨x, hx, rfl⟩
        · split_ifs at h2 with hl
          · rw [Finset.mem_singleton] at h2
            exact Or.inr (Or.inl ⟨decide_eq_true hl, congrArg Fin.val h2⟩)
          · exact absurd h2 (Finset.notMem_empty _))
    (fun x hx ↦ by
      have h0 : f x ∈ U₀ := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      dsimp [U]; split_ifs
      · exact Finset.mem_insert_of_mem h0
      · exact h0)
    (fun hl ↦ by
      have hl' : lastN ∈ S := of_decide_eq_true hl
      have h0 : (⟨N - 2, by omega⟩ : Fin N) ∈ U₀ := by
        apply Finset.mem_union_right
        simp only [hl', ↓reduceIte]
        exact Finset.mem_singleton_self _
      dsimp [U]; split_ifs
      · exact Finset.mem_insert_of_mem h0
      · exact h0)
    (fun hz hqlt ↦ by
      have hadd : addLast = true := decide_eq_true ⟨of_decide_eq_true hz, hqlt⟩
      dsimp [U]; simp only [hadd, ↓reduceIte]
      exact Finset.mem_insert_self _ _)
    st hst

/-- Helper: if `S` is not `∅`, `{0}`, `{N - 1}`, or `{0, N - 1}`, then
`(S.erase 0).erase (N - 1)` is nonempty. -/
private theorem erase_zero_last_nonempty {N : ℕ} (hN : 4 ≤ N) (S : Finset (Fin N))
    (h0 : S ≠ ∅) (h1 : S ≠ {⟨0, by omega⟩}) (h2 : S ≠ {⟨N - 1, by omega⟩})
    (h3 : S ≠ {⟨0, by omega⟩, ⟨N - 1, by omega⟩}) :
    ((S.erase ⟨0, by omega⟩).erase ⟨N - 1, by omega⟩).Nonempty := by
  let zN : Fin N := ⟨0, by omega⟩
  let lastN : Fin N := ⟨N - 1, by omega⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsub : ∀ r ∈ S, r = zN ∨ r = lastN := by
    intro r hr
    by_contra h
    push Not at h
    have : r ∈ (S.erase zN).erase lastN :=
      Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hr⟩⟩
    rw [hempty] at this
    exact Finset.notMem_empty _ this
  by_cases hz : zN ∈ S <;> by_cases hl : lastN ∈ S
  · apply h3; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hsub r, fun h ↦ h.elim (fun h1 ↦ h1 ▸ hz) (fun h2 ↦ h2 ▸ hl)⟩
  · apply h1; ext r; simp only [Finset.mem_singleton]
    exact ⟨fun hr ↦ (hsub r hr).resolve_right (fun h ↦ hl (h ▸ hr)), fun h ↦ h ▸ hz⟩
  · apply h2; ext r; simp only [Finset.mem_singleton]
    exact ⟨fun hr ↦ (hsub r hr).resolve_left (fun h ↦ hz (h ▸ hr)), fun h ↦ h ▸ hl⟩
  · apply h0; ext r; simp only [Finset.notMem_empty, iff_false]
    intro hr; exact (hsub r hr).elim (fun h1 ↦ hz (h1 ▸ hr)) (fun h2 ↦ hl (h2 ▸ hr))

/-- Complete constructive reachability for `cpDFA`: every valid state `(q, S)` except
`(0, {N - 1})` is reachable from the start state. -/
private theorem cpDFA_reachable {a b : α} (hab : b ≠ a) {M : ℕ} (hM : 2 ≤ M) (hMeven : M % 2 = 0)
    {N : ℕ} (hN : 4 ≤ N) (st : CPState a M hM N hN)
    (hne : st.1 ≠ (⟨0, by omega⟩, {⟨N - 1, by omega⟩})) :
    ∃ w : List α, (cpDFA a M hM N hN).eval w = st := by
  classical
  let D := cpDFA a M hM N hN
  let zM : Fin M := ⟨0, by omega⟩
  let zN : Fin N := ⟨0, by omega⟩
  let lastN : Fin N := ⟨N - 1, by omega⟩
  let Reach (q : Fin M) (S : Finset (Fin N)) : Prop :=
    ∃ w : List α, (D.eval w).1 = (q, (S : Set (Fin N)))
  -- Base 1: `(q, ∅)` for `q < M / 2`
  have hBase1 : ∀ q : Fin M, q.val < M / 2 → Reach q ∅ := by
    suffices h : ∀ k : ℕ, (hk : k < M / 2) → Reach ⟨k, by omega⟩ ∅ by
      intro q hq; exact h q.val hq
    intro k hk
    induction k with
    | zero =>
      refine ⟨[], ?_⟩
      apply Prod.ext
      · rw [DFA.eval_nil, concatDFA_start_fst]; rfl
      · ext r
        rw [DFA.eval_nil, concatDFA_start_snd]
        simp only [Finset.coe_empty, Set.mem_empty_iff_false, iff_false, not_and]
        intro hacc
        change M / 2 ≤ 0 at hacc; omega
    | succ k ih =>
      rcases ih (by omega) with ⟨w, hw⟩
      refine ⟨w ++ [a], ?_⟩
      rw [DFA.eval_append_singleton]
      apply Prod.ext
      · rw [cpDFA_step_a_fst, show (D.eval w).1.1 = ⟨k, by omega⟩ from congrArg Prod.fst hw]
        ext; change (k + 1) % M = k + 1; exact Nat.mod_eq_of_lt (by omega)
      · ext r
        rw [cpDFA_step_a_snd, show (D.eval w).1.1 = ⟨k, by omega⟩ from congrArg Prod.fst hw,
          show (D.eval w).1.2 = ∅ from by simpa using congrArg Prod.snd hw]
        simp only [Set.mem_empty_iff_false, false_and, exists_false, false_or, Finset.coe_empty,
          iff_false, not_and]
        intro hacc
        change M / 2 ≤ (k + 1) % M at hacc
        rw [Nat.mod_eq_of_lt (by omega)] at hacc; omega
  -- Base 2: `(q, {0})` for all `q : Fin M`
  have hBase2_half : Reach ⟨M / 2, by omega⟩ {zN} := by
    rcases hBase1 ⟨M / 2 - 1, by omega⟩ (by change M / 2 - 1 < M / 2; omega) with ⟨w, hw⟩
    refine ⟨w ++ [a], ?_⟩
    rw [DFA.eval_append_singleton]
    have hfst : (D.eval w).1.1 = ⟨M / 2 - 1, by omega⟩ := congrArg Prod.fst hw
    have hsnd : (D.eval w).1.2 = ∅ := by simpa using congrArg Prod.snd hw
    apply Prod.ext
    · rw [cpDFA_step_a_fst, hfst]
      ext; change (M / 2 - 1 + 1) % M = M / 2
      rw [show M / 2 - 1 + 1 = M / 2 by omega, Nat.mod_eq_of_lt (by omega)]
    · ext r
      rw [cpDFA_step_a_snd, hfst, hsnd]
      simp only [Set.mem_empty_iff_false, false_and, exists_false, false_or, Finset.coe_singleton,
        Set.mem_singleton_iff]
      rw [show M / 2 - 1 + 1 = M / 2 by omega, Nat.mod_eq_of_lt (by omega)]
      exact ⟨fun ⟨_, h0⟩ ↦ Fin.ext h0, fun hr ↦ ⟨le_refl _, congrArg Fin.val hr⟩⟩
  have hBase2_step : ∀ q : Fin M, Reach q {zN} →
      Reach ⟨(q.val + 1) % M, Nat.mod_lt _ (by omega)⟩ {zN} := by
    intro q ⟨w, hw⟩
    refine ⟨w ++ ([a] ++ List.replicate (N - 2) b), ?_⟩
    rw [dfa_eval_append, DFA.evalFrom_of_append, DFA.evalFrom_singleton,
      cpDFA_evalFrom_b_rep hab]
    have hfst : (D.eval w).1.1 = q := congrArg Prod.fst hw
    have hsnd : (D.eval w).1.2 = {zN} := by simpa using congrArg Prod.snd hw
    apply Prod.ext
    · rw [cpDFA_step_a_fst, hfst]
    · ext r
      simp only [Set.mem_image, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro ⟨s, hs, rfl⟩
        rw [cpDFA_step_a_snd, hfst, hsnd] at hs
        rw [palDFA_evalFrom_b_collapse hab]
        rcases hs with ⟨t, rfl, rfl⟩ | ⟨_, hs0⟩
        · have hne_last : (0 + 1) % N ≠ N - 1 := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp [hne_last, zN]
        · have hne_last : s.val ≠ N - 1 := by omega
          simp [hne_last, zN]
      · rintro rfl
        refine ⟨⟨1, by omega⟩, ?_, ?_⟩
        · rw [cpDFA_step_a_snd, hfst, hsnd]
          left; refine ⟨zN, rfl, ?_⟩
          ext; change (0 + 1) % N = 1; exact Nat.mod_eq_of_lt (by omega)
        · rw [palDFA_evalFrom_b_collapse hab]
          have hne_last : (1 : ℕ) ≠ N - 1 := by omega
          simp [hne_last, zN]
  have hBase2 : ∀ q : Fin M, Reach q {zN} := by
    have hiter : ∀ j : ℕ, Reach ⟨(M / 2 + j) % M, Nat.mod_lt _ (by omega)⟩ {zN} := by
      intro j
      induction j with
      | zero =>
        simpa [Nat.mod_eq_of_lt (by omega : M / 2 < M)] using hBase2_half
      | succ j ih =>
        have hstep := hBase2_step _ ih
        have heq : (⟨(((M / 2 + j) % M + 1) % M), Nat.mod_lt _ (by omega)⟩ : Fin M) =
            ⟨(M / 2 + (j + 1)) % M, Nat.mod_lt _ (by omega)⟩ := by
          ext; change ((M / 2 + j) % M + 1) % M = (M / 2 + (j + 1)) % M
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rwa [heq] at hstep
    intro q
    have h := hiter ((q.val + M - M / 2) % M)
    have heq : (⟨(M / 2 + (q.val + M - M / 2) % M) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = q := by
      ext; change (M / 2 + (q.val + M - M / 2) % M) % M = q.val
      have hq := q.isLt
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show M / 2 + (q.val + M - M / 2) = q.val + M by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hq]
    rwa [heq] at h
  -- Base 3: `(q, {0, N - 1})` for all `q : Fin M`
  have hBase3_half : Reach ⟨M / 2, by omega⟩ {zN, lastN} := by
    let p : Fin M := predM hM ⟨M / 2 - 1, by omega⟩
    rcases hBase2 p with ⟨w, hw⟩
    refine ⟨w ++ ([a] ++ List.replicate (N - 3) b ++ [a]), ?_⟩
    rw [dfa_eval_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append,
      DFA.evalFrom_singleton, DFA.evalFrom_singleton]
    have hfst : (D.eval w).1.1 = p := congrArg Prod.fst hw
    have hsnd : (D.eval w).1.2 = {zN} := by simpa using congrArg Prod.snd hw
    have hp1 : (D.step (D.eval w) a).1.1 = ⟨M / 2 - 1, by omega⟩ := by
      rw [concatDFA_step_fst, hfst, predM_step_a]
    have hp1_val : (p.val + 1) % M = M / 2 - 1 := by
      have := congrArg Fin.val hp1
      rw [cpDFA_step_a_fst, hfst] at this
      exact this
    have hp1_snd : ∀ y : Fin N, y ∈ (D.step (D.eval w) a).1.2 ↔ y = ⟨1, by omega⟩ := by
      intro y
      rw [cpDFA_step_a_snd, hfst, hsnd, hp1_val]
      constructor
      · rintro (⟨s, rfl, rfl⟩ | ⟨hacc, _⟩)
        · ext; change (0 + 1) % N = 1; exact Nat.mod_eq_of_lt (by omega)
        · omega
      · rintro rfl
        left; refine ⟨zN, rfl, ?_⟩
        ext; change (0 + 1) % N = 1; exact Nat.mod_eq_of_lt (by omega)
    set st2 := D.evalFrom (D.step (D.eval w) a) (List.replicate (N - 3) b)
    have hst2_fst : st2.1.1 = ⟨M / 2 - 1, by omega⟩ := by
      have := congrArg Prod.fst (cpDFA_evalFrom_b_rep hab hM hN (D.step (D.eval w) a) (N - 3))
      rw [hp1] at this; exact this
    have hst2_snd : ∀ y : Fin N, y ∈ st2.1.2 ↔ y = ⟨N - 2, by omega⟩ := by
      intro y
      have h := congrArg Prod.snd (cpDFA_evalFrom_b_rep hab hM hN (D.step (D.eval w) a) (N - 3))
      change y ∈ st2.1.2 ↔ _
      rw [h]
      simp only [Set.mem_image, hp1_snd, exists_eq_left]
      rw [palDFA_evalFrom_b_rep_mid hab hN ⟨1, by omega⟩ (N - 3) (by simp) (by simp; omega)]
      constructor
      · intro heq; rw [← heq]; ext; change 1 + (N - 3) = N - 2; omega
      · rintro rfl; ext; change 1 + (N - 3) = N - 2; omega
    change (D.step st2 a).1 = _
    apply Prod.ext
    · rw [cpDFA_step_a_fst, hst2_fst]
      ext; change (M / 2 - 1 + 1) % M = M / 2
      rw [show M / 2 - 1 + 1 = M / 2 by omega, Nat.mod_eq_of_lt (by omega)]
    · ext r
      rw [cpDFA_step_a_snd, hst2_fst]
      simp only [hst2_snd, exists_eq_left, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      have hmodM : (M / 2 - 1 + 1) % M = M / 2 := by
        rw [show M / 2 - 1 + 1 = M / 2 by omega, Nat.mod_eq_of_lt (by omega)]
      have hmodN : (⟨(N - 2 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = lastN := by
        ext; change (N - 2 + 1) % N = N - 1
        rw [show N - 2 + 1 = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hmodM, hmodN]
      constructor
      · rintro (rfl | ⟨_, hr0⟩)
        · exact Or.inr rfl
        · exact Or.inl (Fin.ext hr0)
      · rintro (rfl | rfl)
        · exact Or.inr ⟨le_refl _, rfl⟩
        · exact Or.inl rfl
  have hBase3_from_01 : ∀ (st1 : CPState a M hM N hN) (q : Fin M),
      st1.1.1 = predM hM q → (∀ y : Fin N, y ∈ st1.1.2 ↔ y = ⟨1, by omega⟩ ∨ y = zN) →
      ((D.evalFrom st1 (List.replicate (N - 3) b ++ [a] ++ List.replicate (N - 2) b)).1) =
        (q, (({zN, lastN} : Finset (Fin N)) : Set (Fin N))) := by
    intro st1 q hst1_fst hst1_snd
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    set st2 := D.evalFrom st1 (List.replicate (N - 3) b)
    have hst2_fst : st2.1.1 = predM hM q := by
      have h := congrArg Prod.fst (cpDFA_evalFrom_b_rep hab hM hN st1 (N - 3))
      change st2.1.1 = st1.1.1 at h; rw [h, hst1_fst]
    have hst2_snd : ∀ y : Fin N, y ∈ st2.1.2 ↔ y = ⟨N - 2, by omega⟩ ∨ y = zN := by
      intro y
      have h := congrArg Prod.snd (cpDFA_evalFrom_b_rep hab hM hN st1 (N - 3))
      change y ∈ st2.1.2 ↔ _
      rw [h]; simp only [Set.mem_image, hst1_snd]
      constructor
      · rintro ⟨s, rfl | rfl, rfl⟩
        · left
          rw [palDFA_evalFrom_b_rep_mid hab hN ⟨1, by omega⟩ (N - 3) (by simp) (by simp; omega)]
          ext; change 1 + (N - 3) = N - 2; omega
        · right; exact palDFA_evalFrom_b_rep_zero hab hN (N - 3)
      · rintro (rfl | rfl)
        · refine ⟨⟨1, by omega⟩, Or.inl rfl, ?_⟩
          rw [palDFA_evalFrom_b_rep_mid hab hN ⟨1, by omega⟩ (N - 3) (by simp) (by simp; omega)]
          ext; change 1 + (N - 3) = N - 2; omega
        · exact ⟨zN, Or.inr rfl, palDFA_evalFrom_b_rep_zero hab hN (N - 3)⟩
    set st3 := D.step st2 a
    have hst3_fst : st3.1.1 = q := by rw [concatDFA_step_fst, hst2_fst, predM_step_a]
    have hst3_has1 : (⟨1, by omega⟩ : Fin N) ∈ st3.1.2 := by
      rw [cpDFA_step_a_snd]
      left; refine ⟨zN, (hst2_snd _).mpr (Or.inr rfl), ?_⟩
      ext; change (0 + 1) % N = 1; exact Nat.mod_eq_of_lt (by omega)
    have hst3_hasLast : lastN ∈ st3.1.2 := by
      rw [cpDFA_step_a_snd]
      left; refine ⟨⟨N - 2, by omega⟩, (hst2_snd _).mpr (Or.inl rfl), ?_⟩
      ext; change (N - 2 + 1) % N = N - 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [cpDFA_evalFrom_b_rep hab, hst3_fst]
    apply Prod.ext
    · rfl
    · ext s
      simp only [Set.mem_image, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, _, rfl⟩
        rw [palDFA_evalFrom_b_collapse hab]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · refine ⟨⟨1, by omega⟩, hst3_has1, ?_⟩
          rw [palDFA_evalFrom_b_collapse hab]
          have hne_last : (1 : ℕ) ≠ N - 1 := by omega
          simp [hne_last, zN]
        · exact ⟨lastN, hst3_hasLast, palDFA_evalFrom_b_rep_last hab hN (N - 2)⟩
  have hBase3_pred_ge : ∀ q : Fin M, M / 2 ≤ (predM hM q).val → Reach q {zN, lastN} := by
    intro q hpred
    let p := predM hM (predM hM q)
    rcases hBase2 p with ⟨w, hw⟩
    refine ⟨w ++ ([a] ++ (List.replicate (N - 3) b ++ [a] ++ List.replicate (N - 2) b)), ?_⟩
    rw [dfa_eval_append, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    have hfst : (D.eval w).1.1 = p := congrArg Prod.fst hw
    have hsnd : (D.eval w).1.2 = {zN} := by simpa using congrArg Prod.snd hw
    have hp1 : (D.step (D.eval w) a).1.1 = predM hM q := by
      rw [concatDFA_step_fst, hfst, predM_step_a]
    have hp1_val : (p.val + 1) % M = (predM hM q).val := by
      have := congrArg Fin.val hp1; rw [cpDFA_step_a_fst, hfst] at this; exact this
    refine hBase3_from_01 (D.step (D.eval w) a) q hp1 fun y ↦ ?_
    rw [cpDFA_step_a_snd, hfst, hsnd, hp1_val]
    constructor
    · rintro (⟨s, rfl, rfl⟩ | ⟨_, hy0⟩)
      · left; ext; change (0 + 1) % N = 1; exact Nat.mod_eq_of_lt (by omega)
      · right; exact Fin.ext hy0
    · rintro (rfl | rfl)
      · left; refine ⟨zN, rfl, ?_⟩
        ext; change (0 + 1) % N = 1; exact Nat.mod_eq_of_lt (by omega)
      · right; exact ⟨hpred, rfl⟩
  have hBase3_step2 : ∀ r : Fin M, Reach r {zN, lastN} →
      Reach ⟨(r.val + 2) % M, Nat.mod_lt _ (by omega)⟩ {zN, lastN} := by
    intro r ⟨w, hw⟩
    let q' : Fin M := ⟨(r.val + 2) % M, Nat.mod_lt _ (by omega)⟩
    refine ⟨w ++ ([a] ++ (List.replicate (N - 3) b ++ [a] ++ List.replicate (N - 2) b)), ?_⟩
    rw [dfa_eval_append, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    have hfst : (D.eval w).1.1 = r := congrArg Prod.fst hw
    have hsnd : (D.eval w).1.2 = {zN, lastN} := by simpa using congrArg Prod.snd hw
    have hp1 : (D.step (D.eval w) a).1.1 = predM hM q' := by
      rw [cpDFA_step_a_fst, hfst]
      ext; change (r.val + 1) % M = ((r.val + 2) % M + M - 1) % M
      have hrlt := r.isLt
      have h1 : (r.val + 2) % M + M - 1 = (r.val + 2) % M + (M - 1) := by omega
      conv_rhs =>
        rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show r.val + 2 + (M - 1) = (r.val + 1) + M by omega, Nat.add_mod_right]
    refine hBase3_from_01 (D.step (D.eval w) a) q' hp1 fun y ↦ ?_
    rw [cpDFA_step_a_snd, hfst, hsnd]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨s, rfl | rfl, rfl⟩ | ⟨_, hy0⟩)
      · left; ext; change (0 + 1) % N = 1; exact Nat.mod_eq_of_lt (by omega)
      · right; ext; change (N - 1 + 1) % N = 0
        rw [show N - 1 + 1 = N by omega, Nat.mod_self]
      · right; exact Fin.ext hy0
    · rintro (rfl | rfl)
      · left; refine ⟨zN, Or.inl rfl, ?_⟩
        ext; change (0 + 1) % N = 1; exact Nat.mod_eq_of_lt (by omega)
      · left; refine ⟨lastN, Or.inr rfl, ?_⟩
        ext; change (N - 1 + 1) % N = 0
        rw [show N - 1 + 1 = N by omega, Nat.mod_self]
  have hBase3 : ∀ q : Fin M, Reach q {zN, lastN} := by
    have hge : ∀ q : Fin M, M / 2 ≤ q.val → Reach q {zN, lastN} := by
      intro q hq
      by_cases heq : q.val = M / 2
      · rw [show q = ⟨M / 2, by omega⟩ from Fin.ext heq]; exact hBase3_half
      · apply hBase3_pred_ge
        change M / 2 ≤ (q.val + M - 1) % M
        have hlt := q.isLt
        have hsub : q.val + M - 1 = (q.val - 1) + M := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hzero : Reach zM {zN, lastN} := by
      apply hBase3_pred_ge
      change M / 2 ≤ (0 + M - 1) % M
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hlt : ∀ j : ℕ, ∀ q : Fin M, q.val = j → q.val < M / 2 → Reach q {zN, lastN} := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro q hqj hqlt
        rcases j with _ | _ | j
        · rw [show q = zM from Fin.ext hqj]; exact hzero
        · have h4 : 4 ≤ M := by omega
          have hM1 := hge ⟨M - 1, by omega⟩ (by change M / 2 ≤ M - 1; omega)
          have hstep := hBase3_step2 ⟨M - 1, by omega⟩ hM1
          have heq : (⟨(M - 1 + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = q := by
            ext; change (M - 1 + 2) % M = q.val
            rw [show M - 1 + 2 = 1 + M by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), hqj]
          rwa [heq] at hstep
        · have hprev := ih j (by omega) ⟨j, by omega⟩ rfl (by change j < M / 2; omega)
          have hstep := hBase3_step2 ⟨j, by omega⟩ hprev
          have heq : (⟨(j + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = q := by
            ext; change (j + 2) % M = q.val
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          rwa [heq] at hstep
    intro q
    by_cases hq : M / 2 ≤ q.val
    · exact hge q hq
    · exact hlt q.val q rfl (by omega)
  -- Main strong induction on `S.card` using `cpDFA_shift_preimage`
  have hMain : ∀ k : ℕ, ∀ S : Finset (Fin N), S.card = k → ∀ q : Fin M,
      (M / 2 ≤ q.val → zN ∈ S) → (q ≠ zM ∨ S ≠ {lastN}) → Reach q S := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hZero_ge : ∀ S : Finset (Fin N), S.card = k → zN ∈ S →
          ∀ q : Fin M, M / 2 ≤ q.val → Reach q S := by
        intro S hSk hzS q hq
        by_cases hS1 : S = {zN}
        · rw [hS1]; exact hBase2 q
        by_cases hS2 : S = {zN, lastN}
        · rw [hS2]; exact hBase3 q
        have hS0 : S ≠ ∅ := Finset.ne_empty_of_mem hzS
        have hSL : S ≠ {lastN} := fun h ↦ by
          rw [h, Finset.mem_singleton] at hzS
          have hv : (0 : ℕ) = N - 1 := congrArg Fin.val hzS; omega
        have hT_ne := erase_zero_last_nonempty hN S hS0 hS1 hSL hS2
        obtain ⟨U, d, hzU, hU_card, hU_step⟩ :=
          cpDFA_shift_preimage hab hM hN q S (fun _ ↦ hzS) hT_ne
        change U.card = if zN ∈ S ∧ M / 2 ≤ q.val then S.card - 1 else S.card at hU_card
        simp only [hzS, hq, and_self, ↓reduceIte] at hU_card
        have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨zN, hzS⟩
        have hU_lt : U.card < k := by omega
        have hU_ne : U ≠ {lastN} := fun h ↦ by
          rw [h, Finset.mem_singleton] at hzU
          have hv : (0 : ℕ) = N - 1 := congrArg Fin.val hzU; omega
        rcases ih U.card hU_lt U rfl (predM hM q) (fun _ ↦ hzU) (Or.inr hU_ne) with ⟨w, hw⟩
        exact ⟨w ++ ([a] ++ List.replicate d b), by
          rw [dfa_eval_append]; exact hU_step (D.eval w) hw⟩
      have hZero_lt : ∀ j : ℕ, ∀ q : Fin M, q.val = j → q.val < M / 2 →
          ∀ S : Finset (Fin N), S.card = k → zN ∈ S → Reach q S := by
        intro j
        induction j with
        | zero =>
          intro q hqj hqlt S hSk hzS
          by_cases hS1 : S = {zN}
          · rw [hS1]; exact hBase2 q
          by_cases hS2 : S = {zN, lastN}
          · rw [hS2]; exact hBase3 q
          have hSL : S ≠ {lastN} := fun h ↦ by
            rw [h, Finset.mem_singleton] at hzS
            have hv : (0 : ℕ) = N - 1 := congrArg Fin.val hzS; omega
          have hT_ne := erase_zero_last_nonempty hN S (Finset.ne_empty_of_mem hzS) hS1 hSL hS2
          obtain ⟨U, d, hzU, hU_card, hU_step⟩ :=
            cpDFA_shift_preimage hab hM hN q S (fun _ ↦ hzS) hT_ne
          change U.card = if zN ∈ S ∧ M / 2 ≤ q.val then S.card - 1 else S.card at hU_card
          have hnot : ¬(zN ∈ S ∧ M / 2 ≤ q.val) := by omega
          simp only [hnot, ↓reduceIte] at hU_card
          have hpred_ge : M / 2 ≤ (predM hM q).val := by
            change M / 2 ≤ (q.val + M - 1) % M
            rw [hqj, Nat.mod_eq_of_lt (by omega)]; omega
          rcases hZero_ge U (hU_card.trans hSk) hzU (predM hM q) hpred_ge with ⟨w, hw⟩
          exact ⟨w ++ ([a] ++ List.replicate d b), by
            rw [dfa_eval_append]; exact hU_step (D.eval w) hw⟩
        | succ j ihj =>
          intro q hqj hqlt S hSk hzS
          by_cases hS1 : S = {zN}
          · rw [hS1]; exact hBase2 q
          by_cases hS2 : S = {zN, lastN}
          · rw [hS2]; exact hBase3 q
          have hSL : S ≠ {lastN} := fun h ↦ by
            rw [h, Finset.mem_singleton] at hzS
            have hv : (0 : ℕ) = N - 1 := congrArg Fin.val hzS; omega
          have hT_ne := erase_zero_last_nonempty hN S (Finset.ne_empty_of_mem hzS) hS1 hSL hS2
          obtain ⟨U, d, hzU, hU_card, hU_step⟩ :=
            cpDFA_shift_preimage hab hM hN q S (fun _ ↦ hzS) hT_ne
          change U.card = if zN ∈ S ∧ M / 2 ≤ q.val then S.card - 1 else S.card at hU_card
          have hnot : ¬(zN ∈ S ∧ M / 2 ≤ q.val) := by omega
          simp only [hnot, ↓reduceIte] at hU_card
          have hpred_val : (predM hM q).val = j := by
            change (q.val + M - 1) % M = j
            rw [hqj, show j + 1 + M - 1 = j + M by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rcases ihj (predM hM q) hpred_val (by omega) U (hU_card.trans hSk) hzU with ⟨w, hw⟩
          exact ⟨w ++ ([a] ++ List.replicate d b), by
            rw [dfa_eval_append]; exact hU_step (D.eval w) hw⟩
      have hZero_all : ∀ S : Finset (Fin N), S.card = k → zN ∈ S → ∀ q : Fin M, Reach q S := by
        intro S hSk hzS q
        by_cases hq : M / 2 ≤ q.val
        · exact hZero_ge S hSk hzS q hq
        · exact hZero_lt q.val q rfl (by omega) S hSk hzS
      have hNoZero_ne_last : ∀ S : Finset (Fin N), S.card = k → zN ∉ S → S ≠ ∅ →
          S ≠ {lastN} → ∀ q : Fin M, q.val < M / 2 → Reach q S := by
        intro S hSk hnzS hne0 hneL q hqlt
        have hS1 : S ≠ {zN} := fun h ↦ hnzS (h ▸ Finset.mem_singleton_self _)
        have hS2 : S ≠ {zN, lastN} := fun h ↦ hnzS (h ▸ Finset.mem_insert_self _ _)
        have hT_ne := erase_zero_last_nonempty hN S hne0 hS1 hneL hS2
        obtain ⟨U, d, hzU, hU_card, hU_step⟩ :=
          cpDFA_shift_preimage hab hM hN q S (fun hacc ↦ absurd hacc (by omega)) hT_ne
        change U.card = if zN ∈ S ∧ M / 2 ≤ q.val then S.card - 1 else S.card at hU_card
        have hnot : ¬(zN ∈ S ∧ M / 2 ≤ q.val) := fun h ↦ hnzS h.1
        simp only [hnot, ↓reduceIte] at hU_card
        rcases hZero_all U (hU_card.trans hSk) hzU (predM hM q) with ⟨w, hw⟩
        exact ⟨w ++ ([a] ++ List.replicate d b), by
          rw [dfa_eval_append]; exact hU_step (D.eval w) hw⟩
      intro S hSk q hvalid hnotbad
      by_cases hzS : zN ∈ S
      · exact hZero_all S hSk hzS q
      · have hqlt : q.val < M / 2 := by
          by_contra hge
          exact hzS (hvalid (by omega))
        by_cases hS0 : S = ∅
        · rw [hS0]; exact hBase1 q hqlt
        by_cases hSL : S = {lastN}
        · have hqne0 : q ≠ zM := hnotbad.resolve_right (not_not.mpr hSL)
          have hqpos : 1 ≤ q.val := by
            have : q.val ≠ 0 := fun h ↦ hqne0 (Fin.ext h)
            omega
          have hpred_lt : (predM hM q).val < M / 2 := by
            change (q.val + M - 1) % M < M / 2
            have hsub : q.val + M - 1 = (q.val - 1) + M := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          have hS'card : ({⟨N - 2, by omega⟩} : Finset (Fin N)).card = k := by
            rw [Finset.card_singleton]; rw [hSL, Finset.card_singleton] at hSk; exact hSk
          have hS'nz : zN ∉ ({⟨N - 2, by omega⟩} : Finset (Fin N)) := by
            rw [Finset.mem_singleton]
            intro h
            have hv : (0 : ℕ) = N - 2 := congrArg Fin.val h; omega
          have hS'neL : ({⟨N - 2, by omega⟩} : Finset (Fin N)) ≠ {lastN} := by
            intro h
            have : (⟨N - 2, by omega⟩ : Fin N) ∈ ({lastN} : Finset (Fin N)) := by
              rw [← h]; exact Finset.mem_singleton_self _
            rw [Finset.mem_singleton] at this
            have hv : N - 2 = N - 1 := congrArg Fin.val this; omega
          rcases hNoZero_ne_last {⟨N - 2, by omega⟩} hS'card hS'nz
            (Finset.singleton_ne_empty _) hS'neL (predM hM q) hpred_lt with ⟨w, hw⟩
          refine ⟨w ++ [a], ?_⟩
          rw [DFA.eval_append_singleton, hSL]
          have hfst : (D.eval w).1.1 = predM hM q := congrArg Prod.fst hw
          have hsnd : (D.eval w).1.2 = {⟨N - 2, by omega⟩} := by
            simpa using congrArg Prod.snd hw
          have hqstep : (D.step (D.eval w) a).1.1 = q := by
            rw [concatDFA_step_fst, hfst, predM_step_a]
          have hqmod : ((predM hM q).val + 1) % M = q.val := by
            have := congrArg Fin.val hqstep
            rw [cpDFA_step_a_fst, hfst] at this; exact this
          apply Prod.ext
          · exact hqstep
          · ext r
            rw [cpDFA_step_a_snd, hfst, hsnd, hqmod]
            simp only [Set.mem_singleton_iff, exists_eq_left, Finset.coe_singleton]
            constructor
            · rintro (rfl | ⟨hacc, _⟩)
              · ext; change (N - 2 + 1) % N = N - 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · omega
            · rintro rfl
              left; ext; change (N - 2 + 1) % N = N - 1; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · exact hNoZero_ne_last S hSk hzS hS0 hSL q hqlt
  let S : Finset (Fin N) := st.1.2.toFinset
  have hS_coe : (S : Set (Fin N)) = st.1.2 := Set.coe_toFinset st.1.2
  have hvalid : M / 2 ≤ st.1.1.val → zN ∈ S := fun hq ↦ by
    rw [Set.mem_toFinset]
    have h0 : (palDFA a N hN).start ∈ st.1.2 := st.2 hq
    have hstart : (palDFA a N hN).start = zN := palDFA_start hN
    exact hstart ▸ h0
  have hnotbad : st.1.1 ≠ zM ∨ S ≠ {lastN} := by
    by_contra h
    push Not at h
    apply hne
    apply Prod.ext h.1
    rw [← hS_coe, h.2, Finset.coe_singleton]
  rcases hMain S.card S rfl st.1.1 hvalid hnotbad with ⟨w, hw⟩
  refine ⟨w, Subtype.ext ?_⟩
  rw [hw, hS_coe]

/-- Testing membership of a single element `x ∈ st.1.2` in `cpDFA` using
`w_x = a^(N - 1 - x) ++ b^(N - 2)` (valid for all `x : Fin N` and all `st`). -/
private theorem cpDFA_test_mem {a b : α} (hab : b ≠ a) {M : ℕ} (hM : 2 ≤ M)
    {N : ℕ} (hN : 4 ≤ N) (st : CPState a M hM N hN) (x : Fin N) :
    (cpDFA a M hM N hN).evalFrom st
        (List.replicate (N - 1 - x.val) a ++ List.replicate (N - 2) b) ∈
      (cpDFA a M hM N hN).accept ↔ x ∈ st.1.2 := by
  let D := cpDFA a M hM N hN
  let lastN : Fin N := ⟨N - 1, by omega⟩
  have ha_sub : ∀ (k : ℕ), k ≤ N - 1 → ∀ r : Fin N,
      r ∈ (D.evalFrom st (List.replicate k a)).1.2 →
        (∃ s ∈ st.1.2, (s.val + k) % N = r.val) ∨ r.val < k := by
    intro k hk
    induction k with
    | zero =>
      intro r hr
      left; exact ⟨r, hr, by simp [Nat.mod_eq_of_lt r.isLt]⟩
    | succ k ih =>
      intro r hr
      have hrep : List.replicate (k + 1) a = List.replicate k a ++ [a] := by
        rw [List.replicate_add, List.replicate_one]
      rw [hrep, DFA.evalFrom_of_append, DFA.evalFrom_singleton, cpDFA_step_a_snd] at hr
      rcases hr with ⟨s', hs', hs'eq⟩ | ⟨_, hr0⟩
      · have hs'val : (s'.val + 1) % N = r.val := congrArg Fin.val hs'eq
        rcases ih (by omega) s' hs' with ⟨s, hs, hsk⟩ | hs'lt
        · left
          refine ⟨s, hs, ?_⟩
          rw [← hs'val, ← hsk]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        · right
          rw [← hs'val, Nat.mod_eq_of_lt (by omega)]; omega
      · right; omega
  have ha_sup : ∀ (k : ℕ) (s : Fin N), s ∈ st.1.2 →
      (⟨(s.val + k) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) ∈
        (D.evalFrom st (List.replicate k a)).1.2 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hEq : (⟨(s.val + 0) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = s := by
        ext; change (s.val + 0) % N = s.val; simp [Nat.mod_eq_of_lt s.isLt]
      rw [hEq]; exact hs
    | succ k ih =>
      intro s hs
      have hrep : List.replicate (k + 1) a = List.replicate k a ++ [a] := by
        rw [List.replicate_add, List.replicate_one]
      rw [hrep, DFA.evalFrom_of_append, DFA.evalFrom_singleton, cpDFA_step_a_snd]
      left
      refine ⟨⟨(s.val + k) % N, Nat.mod_lt _ (by omega)⟩, ih s hs, ?_⟩
      ext; change ((s.val + k) % N + 1) % N = (s.val + (k + 1)) % N
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hlast_iff : lastN ∈ (D.evalFrom st (List.replicate (N - 1 - x.val) a)).1.2 ↔
      x ∈ st.1.2 := by
    constructor
    · intro h
      rcases ha_sub (N - 1 - x.val) (by omega) lastN h with ⟨s, hs, hmod⟩ | hlt
      · have hs_lt := s.isLt
        have hx_lt := x.isLt
        change (s.val + (N - 1 - x.val)) % N = N - 1 at hmod
        have hEq : s = x := by
          ext
          by_cases hle : s.val + (N - 1 - x.val) < N
          · rw [Nat.mod_eq_of_lt hle] at hmod; omega
          · have hsub : s.val + (N - 1 - x.val) = (s.val + (N - 1 - x.val) - N) + N := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        rwa [← hEq]
      · change N - 1 < N - 1 - x.val at hlt; omega
    · intro hx
      have h := ha_sup (N - 1 - x.val) x hx
      have hEq : (⟨(x.val + (N - 1 - x.val)) % N, Nat.mod_lt _ (by omega)⟩ : Fin N) = lastN := by
        ext; change (x.val + (N - 1 - x.val)) % N = N - 1
        have hx_lt := x.isLt
        rw [show x.val + (N - 1 - x.val) = N - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rwa [hEq] at h
  rw [DFA.evalFrom_of_append, concatDFA_mem_accept]
  have hb := congrArg Prod.snd (cpDFA_evalFrom_b_rep hab hM hN
    (D.evalFrom st (List.replicate (N - 1 - x.val) a)) (N - 2))
  change (∃ r ∈ (D.evalFrom _ (List.replicate (N - 2) b)).1.2, _) ↔ _
  rw [hb]
  simp only [Set.mem_image, palDFA_mem_accept]
  constructor
  · rintro ⟨r, ⟨s, hs, rfl⟩, hracc⟩
    rw [palDFA_evalFrom_b_collapse hab] at hracc
    split_ifs at hracc with hslast
    · have hsEq : s = lastN := Fin.ext hslast
      exact hlast_iff.mp (hsEq ▸ hs)
    · change N / 2 ≤ 0 at hracc; omega
  · intro hx
    refine ⟨lastN, ⟨lastN, hlast_iff.mpr hx, palDFA_evalFrom_b_rep_last hab hN (N - 2)⟩, ?_⟩
    change N / 2 ≤ N - 1; omega

/-- Pairwise distinguishability of ALL distinct valid states in `cpDFA`. -/
private theorem cpDFA_distinguishable {a b : α} (hab : b ≠ a) {M : ℕ} (hM : 2 ≤ M)
    (hMeven : M % 2 = 0) {N : ℕ} (hN : 4 ≤ N) {st₁ st₂ : CPState a M hM N hN} (hne : st₁ ≠ st₂) :
    ∃ u : List α,
      ((cpDFA a M hM N hN).evalFrom st₁ u ∈ (cpDFA a M hM N hN).accept) ↔
      ((cpDFA a M hM N hN).evalFrom st₂ u ∉ (cpDFA a M hM N hN).accept) := by
  let D := cpDFA a M hM N hN
  by_cases hS : st₁.1.2 = st₂.1.2
  · have hqne : st₁.1.1 ≠ st₂.1.1 := fun hq ↦ hne (Subtype.ext (Prod.ext hq hS))
    have hsep : ∃ s : ℕ, M / 2 ≤ (st₁.1.1.val + s) % M ∧ (st₂.1.1.val + s) % M < M / 2 := by
      let q₁ := st₁.1.1
      let q₂ := st₂.1.1
      have h1 := q₁.isLt; have h2 := q₂.isLt
      have hne_val : q₁.val ≠ q₂.val := fun h ↦ hqne (Fin.ext h)
      let d := (q₂.val + M - q₁.val) % M
      have hd_pos : 1 ≤ d := by
        dsimp [d]
        by_cases hle : q₁.val ≤ q₂.val
        · have hsub : q₂.val + M - q₁.val = (q₂.val - q₁.val) + M := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hd_lt : d < M := Nat.mod_lt _ (by omega)
      by_cases hlt : d < M / 2
      · refine ⟨M - q₂.val, ?_, ?_⟩
        · have hm1 : (q₁.val + (M - q₂.val)) % M = M - d := by
            dsimp [d]
            by_cases hle : q₁.val ≤ q₂.val
            · have hsub : q₂.val + M - q₁.val = (q₂.val - q₁.val) + M := by omega
              rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
              omega
            · have hd_eq : (q₂.val + M - q₁.val) % M = q₂.val + M - q₁.val :=
                Nat.mod_eq_of_lt (by omega)
              have hsub : q₁.val + (M - q₂.val) = (q₁.val - q₂.val) + M := by omega
              rw [hd_eq, hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              omega
          rw [hm1]; omega
        · rw [show q₂.val + (M - q₂.val) = M by omega, Nat.mod_self]; omega
      · refine ⟨M / 2 + M - q₁.val, ?_, ?_⟩
        · rw [show q₁.val + (M / 2 + M - q₁.val) = M / 2 + M by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        · have hm2 : (q₂.val + (M / 2 + M - q₁.val)) % M = M / 2 + d - M := by
            have hmod : (q₂.val + (M / 2 + M - q₁.val)) % M = (M / 2 + d) % M := by
              dsimp [d]
              rw [Nat.add_mod (M / 2), Nat.mod_mod, ← Nat.add_mod,
                show q₂.val + (M / 2 + M - q₁.val) = M / 2 + (q₂.val + M - q₁.val) by omega]
            rw [hmod]
            have hsub : M / 2 + d = (M / 2 + d - M) + M := by omega
            conv_lhs => rw [hsub]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hm2]; omega
    rcases hsep with ⟨s, hs1, hs2⟩
    let r₀ := (s + M - 2) % M
    let u : List α := List.replicate r₀ a ++ List.replicate (N - 2) b ++ [a] ++
      List.replicate (N - 2) b ++ [a] ++ (List.replicate (N - 1) a ++ List.replicate (N - 2) b)
    have hu_spec : ∀ st : CPState a M hM N hN,
        D.evalFrom st u ∈ D.accept ↔ M / 2 ≤ (st.1.1.val + s) % M := by
      intro st
      have hfst_a_rep : ∀ (st' : CPState a M hM N hN) (k : ℕ),
          (D.evalFrom st' (List.replicate k a)).1.1 =
            ⟨(st'.1.1.val + k) % M, Nat.mod_lt _ (by omega)⟩ := by
        intro st' k
        induction k generalizing st' with
        | zero => ext; simp [Nat.mod_eq_of_lt st'.1.1.isLt]
        | succ k ih =>
          rw [List.replicate_succ, DFA.evalFrom_cons, ih, cpDFA_step_a_fst]
          ext; change ((st'.1.1.val + 1) % M + k) % M = (st'.1.1.val + (k + 1)) % M
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      dsimp [u]
      rw [DFA.evalFrom_of_append]
      have htest := cpDFA_test_mem hab hM hN
        (D.evalFrom st (List.replicate r₀ a ++ List.replicate (N - 2) b ++ [a] ++
          List.replicate (N - 2) b ++ [a])) ⟨0, by omega⟩
      simp only [Nat.sub_zero] at htest
      rw [htest]
      set t1 := D.evalFrom st (List.replicate r₀ a)
      set t2 := D.evalFrom t1 (List.replicate (N - 2) b)
      set t3 := D.step t2 a
      set t4 := D.evalFrom t3 (List.replicate (N - 2) b)
      have heval_eq : D.evalFrom st (List.replicate r₀ a ++ List.replicate (N - 2) b ++ [a] ++
          List.replicate (N - 2) b ++ [a]) = D.step t4 a := by
        simp only [t1, t2, t3, t4, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
      rw [heval_eq]
      have ht2_sub : ∀ r ∈ t2.1.2, r.val = 0 ∨ r.val = N - 1 := by
        intro r hr
        have hb := congrArg Prod.snd (cpDFA_evalFrom_b_rep hab hM hN t1 (N - 2))
        change r ∈ t2.1.2 at hr
        rw [hb] at hr
        rcases hr with ⟨y, _, rfl⟩
        dsimp only
        rw [palDFA_evalFrom_b_collapse hab]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      have ht3_sub : ∀ r ∈ t3.1.2, r.val = 0 ∨ r.val = 1 := by
        intro r hr
        rw [cpDFA_step_a_snd] at hr
        rcases hr with ⟨y, hy, rfl⟩ | ⟨_, hr0⟩
        · rcases ht2_sub y hy with hy0 | hyl
          · right; change (y.val + 1) % N = 1; rw [hy0, Nat.mod_eq_of_lt (by omega)]
          · left; change (y.val + 1) % N = 0
            rw [hyl, show N - 1 + 1 = N by omega, Nat.mod_self]
        · exact Or.inl hr0
      have ht4_sub : ∀ r ∈ t4.1.2, r.val = 0 := by
        intro r hr
        have hb := congrArg Prod.snd (cpDFA_evalFrom_b_rep hab hM hN t3 (N - 2))
        change r ∈ t4.1.2 at hr
        rw [hb] at hr
        rcases hr with ⟨y, hy, rfl⟩
        dsimp only
        rw [palDFA_evalFrom_b_collapse hab]
        have hne_last : y.val ≠ N - 1 := by
          rcases ht3_sub y hy with h | h <;> omega
        simp [hne_last]
      have ht4_fst : (t4.1.1.val + 1) % M = (st.1.1.val + s) % M := by
        have h1 : t1.1.1.val = (st.1.1.val + r₀) % M := congrArg Fin.val (hfst_a_rep st r₀)
        have h2 : t2.1.1 = t1.1.1 := by
          have h := congrArg Prod.fst (cpDFA_evalFrom_b_rep hab hM hN t1 (N - 2))
          exact h
        have h3 : t3.1.1.val = (t2.1.1.val + 1) % M := congrArg Fin.val (cpDFA_step_a_fst hM hN t2)
        have h4 : t4.1.1 = t3.1.1 := by
          have h := congrArg Prod.fst (cpDFA_evalFrom_b_rep hab hM hN t3 (N - 2))
          exact h
        rw [h4, h3, h2, h1]
        have hstep1 : ((st.1.1.val + r₀) % M + 1) % M = (st.1.1.val + r₀ + 1) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hstep1]
        have hstep2 : ((st.1.1.val + r₀ + 1) % M + 1) % M = (st.1.1.val + r₀ + 2) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hstep2]
        have hmod2 : (r₀ + 2) % M = s % M := by
          dsimp [r₀]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show s + M - 2 + 2 = s + M by omega, Nat.add_mod_right]
        rw [show st.1.1.val + r₀ + 2 = st.1.1.val + (r₀ + 2) by omega,
          Nat.add_mod st.1.1.val, hmod2, ← Nat.add_mod]
      rw [cpDFA_step_a_snd, ht4_fst]
      constructor
      · rintro (⟨y, hy, hy0⟩ | ⟨hacc, _⟩)
        · exfalso
          have hv := congrArg Fin.val hy0
          change (y.val + 1) % N = 0 at hv
          rw [ht4_sub y hy, Nat.mod_eq_of_lt (by omega)] at hv
          omega
        · exact hacc
      · intro hacc
        exact Or.inr ⟨hacc, rfl⟩
    refine ⟨u, ?_⟩
    rw [hu_spec st₁, hu_spec st₂]
    exact ⟨fun _ h ↦ absurd h (by omega), fun _ ↦ hs1⟩
  · have hex : ∃ x : Fin N, (x ∈ st₁.1.2 ∧ x ∉ st₂.1.2) ∨ (x ∈ st₂.1.2 ∧ x ∉ st₁.1.2) := by
      by_contra hall
      push Not at hall
      apply hS
      ext x
      exact ⟨fun h ↦ (hall x).1 h, fun h ↦ (hall x).2 h⟩
    rcases hex with ⟨x, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · refine ⟨List.replicate (N - 1 - x.val) a ++ List.replicate (N - 2) b, ?_⟩
      rw [cpDFA_test_mem hab, cpDFA_test_mem hab]
      exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · refine ⟨List.replicate (N - 1 - x.val) a ++ List.replicate (N - 2) b, ?_⟩
      rw [cpDFA_test_mem hab, cpDFA_test_mem hab]
      exact ⟨fun h ↦ absurd h h1, fun hn ↦ absurd h2 hn⟩

/-- Clean helper: number of `Finset (Fin N)` containing an element `≥ k` is `2^N - 2^k`. -/
private theorem card_finset_exists_ge {N k : ℕ} (hk : k ≤ N) :
    Fintype.card { S : Finset (Fin N) // ∃ r ∈ S, k ≤ r.val } + 2 ^ k = 2 ^ N := by
  classical
  let emb : Fin k ↪ Fin N :=
    ⟨fun i ↦ ⟨i.val, by have := i.isLt; omega⟩,
      fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f : Finset (Fin k) → { S : Finset (Fin N) // ¬∃ r ∈ S, k ≤ r.val } :=
    fun T ↦ ⟨T.map emb, by
      push Not; intro r hr
      rcases Finset.mem_map.mp hr with ⟨i, _, rfl⟩
      exact i.isLt⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun T₁ T₂ h ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
    · have hmap : T₁.map emb = T₂.map emb := congrArg Subtype.val h
      exact (Finset.map_inj.mp hmap)
    · let T : Finset (Fin k) := Finset.univ.filter fun i ↦ emb i ∈ S
      refine ⟨T, Subtype.ext ?_⟩
      ext r
      simp only [f, T, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hr
        have hrlt : r.val < k := by push Not at hS; exact hS r hr
        refine ⟨⟨r.val, hrlt⟩, ?_, rfl⟩
        exact hr
  have hcompl : Fintype.card { S : Finset (Fin N) // ¬∃ r ∈ S, k ≤ r.val } = 2 ^ k := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_finset, Fintype.card_fin]
  have htot := Fintype.card_subtype_compl (p := fun S : Finset (Fin N) ↦ ∃ r ∈ S, k ≤ r.val)
  have hle := Fintype.card_subtype_le (fun S : Finset (Fin N) ↦ ∃ r ∈ S, k ≤ r.val)
  rw [Fintype.card_finset, Fintype.card_fin] at htot hle
  omega

/-- **Theorem 11 (tightness, `2 ≤ m`, `1 ≤ n`)** (`main.tex:579-604`): over any binary alphabet
(`|Σ| ≥ 2`), for all `2 ≤ m` and `1 ≤ n`, there exist an `m`-state AFA language `K` and an
`n`-state AFA language `L` such that every AFA accepting `K * L` has at least `2^m + n + 1` states
(and consequently every BFA accepting `K * L` has at least `2^m + n` states). -/
theorem thm_concat_afa_tight {α : Type u} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ K L : Language α, HasAFA K m ∧ HasAFA L n ∧
      (∀ k, HasAFA (K * L) k → 2 ^ m + n + 1 ≤ k) ∧
      (∀ k, HasBFA (K * L) k → 2 ^ m + n ≤ k) := by
  classical
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab'⟩ := exists_pair_ne α
  have hab : b ≠ a := Ne.symm hab'
  let M := 2 ^ n
  let N := 2 ^ m
  have hM : 2 ≤ M := by
    dsimp [M]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hN : 4 ≤ N := by
    dsimp [N]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  have hM_pow : M = 2 * 2 ^ (n - 1) := by
    dsimp [M]; conv_lhs => rw [← Nat.sub_add_cancel hn, Nat.pow_succ, Nat.mul_comm]
  have hN_pow : N = 2 * 2 ^ (m - 1) := by
    dsimp [N]; conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.pow_succ, Nat.mul_comm]
  have hMeven : M % 2 = 0 := by omega
  have hNeven : N % 2 = 0 := by omega
  let A := cycDFA a M hM
  let B := palDFA a N hN
  let K : Language α := B.accepts.reverse
  let L : Language α := A.accepts.reverse
  have hK : HasAFA K m := by
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (by omega)
    have hdfa : HasDFAWithFinal K.reverse (2 ^ m) (2 ^ (m - 1)) := by
      rw [Language.reverse_reverse]
      refine hasDFAWithFinal_iff.mpr ⟨Fin N, inferInstance, inferInstance, B,
        Fintype.card_fin N, ?_, rfl⟩
      rw [palDFA_accept_card hN hNeven]; omega
    simpa only [Language.reverse_reverse] using co_dfa_to_afa (by omega) hdfa
  have hL : HasAFA L n := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp (by omega)
    have hdfa : HasDFAWithFinal L.reverse (2 ^ n) (2 ^ (n - 1)) := by
      rw [Language.reverse_reverse]
      refine hasDFAWithFinal_iff.mpr ⟨Fin M, inferInstance, inferInstance, A,
        Fintype.card_fin M, ?_, rfl⟩
      rw [cycDFA_accept_card hM hMeven]; omega
    simpa only [Language.reverse_reverse] using co_dfa_to_afa hn hdfa
  let D := cpDFA a M hM N hN
  have hKL_rev : (K * L).reverse = D.accepts := by
    rw [Language.reverse_mul, Language.reverse_reverse, Language.reverse_reverse]
    exact (concatDFA_accepts A B).symm
  -- Enumerate all valid accepting pairs except `(0, {N - 1})`
  let AccSub := { S : Finset (Fin N) // ∃ r ∈ S, N / 2 ≤ r.val }
  let AccSubZ := { S : Finset (Fin N) // (⟨0, by omega⟩ : Fin N) ∈ S ∧ ∃ r ∈ S, N / 2 ≤ r.val }
  let ValidAcc :=
    ({ q : Fin M // q.val < M / 2 } × AccSub) ⊕ ({ q : Fin M // M / 2 ≤ q.val } × AccSubZ)
  let bad : ValidAcc := Sum.inl (⟨⟨0, by omega⟩, by change 0 < M / 2; omega⟩,
    ⟨{⟨N - 1, by omega⟩}, ⟨⟨N - 1, by omega⟩, Finset.mem_singleton_self _, by
      change N / 2 ≤ N - 1; omega⟩⟩)
  let GoodAcc := { x : ValidAcc // x ≠ bad }
  let toState : GoodAcc → CPState a M hM N hN := fun x ↦
    match x.1 with
    | Sum.inl (q, S) => ⟨(q.1, (S.1 : Set (Fin N))), fun hacc ↦ absurd hacc (by
        have := q.2; change ¬(M / 2 ≤ q.1.val); omega)⟩
    | Sum.inr (q, S) => ⟨(q.1, (S.1 : Set (Fin N))), fun _ ↦ by
        rw [palDFA_start, Finset.mem_coe]; exact S.2.1⟩
  have htoState_inj : Function.Injective toState := by
    intro x y hxy
    apply Subtype.ext
    rcases hx : x.1 with ⟨q₁, S₁⟩ | ⟨q₁, S₁⟩ <;> rcases hy : y.1 with ⟨q₂, S₂⟩ | ⟨q₂, S₂⟩
    · simp only [toState, hx, hy, Subtype.mk.injEq, Prod.mk.injEq, Finset.coe_inj] at hxy
      rw [Sum.inl.injEq, Prod.mk.injEq]
      exact ⟨Subtype.ext hxy.1, Subtype.ext hxy.2⟩
    · simp only [toState, hx, hy, Subtype.mk.injEq, Prod.mk.injEq] at hxy
      have h1 := q₁.2; have h2 := q₂.2; rw [hxy.1] at h1; omega
    · simp only [toState, hx, hy, Subtype.mk.injEq, Prod.mk.injEq] at hxy
      have h1 := q₁.2; have h2 := q₂.2; rw [hxy.1] at h1; omega
    · simp only [toState, hx, hy, Subtype.mk.injEq, Prod.mk.injEq, Finset.coe_inj] at hxy
      rw [Sum.inr.injEq, Prod.mk.injEq]
      exact ⟨Subtype.ext hxy.1, Subtype.ext hxy.2⟩
  have htoState_acc : ∀ x : GoodAcc, toState x ∈ D.accept := by
    intro x
    rw [concatDFA_mem_accept]
    rcases hx : x.1 with ⟨q, S⟩ | ⟨q, S⟩
    · simp only [toState, hx]
      rcases S.2 with ⟨r, hr, hge⟩
      exact ⟨r, Finset.mem_coe.mpr hr, (palDFA_mem_accept hN r).mpr hge⟩
    · simp only [toState, hx]
      rcases S.2.2 with ⟨r, hr, hge⟩
      exact ⟨r, Finset.mem_coe.mpr hr, (palDFA_mem_accept hN r).mpr hge⟩
  have htoState_ne : ∀ x : GoodAcc, (toState x).1 ≠ (⟨0, by omega⟩, {⟨N - 1, by omega⟩}) := by
    intro x hEq
    rcases hx : x.1 with ⟨q, S⟩ | ⟨q, S⟩
    · apply x.2
      rw [hx]
      simp only [toState, hx, Prod.mk.injEq] at hEq
      have hq : q = ⟨⟨0, by omega⟩, by change 0 < M / 2; omega⟩ := Subtype.ext hEq.1
      have hS : S.1 = {⟨N - 1, by omega⟩} := by
        rw [← Finset.coe_inj, Finset.coe_singleton]; exact hEq.2
      exact congrArg Sum.inl (Prod.ext hq (Subtype.ext hS))
    · simp only [toState, hx, Prod.mk.injEq] at hEq
      have hq := q.2; rw [hEq.1] at hq; change M / 2 ≤ 0 at hq; omega
  have hreach : ∀ x : GoodAcc, ∃ w : List α, D.eval w = toState x := fun x ↦
    cpDFA_reachable hab hM hMeven hN (toState x) (htoState_ne x)
  choose ws hws using hreach
  have hmem : ∀ x : GoodAcc, ws x ∈ (K * L).reverse := by
    intro x; rw [hKL_rev, DFA.mem_accepts, hws x]; exact htoState_acc x
  have hdist : Pairwise fun x y : GoodAcc ↦
      (K * L).reverse.leftQuotient (ws x) ≠ (K * L).reverse.leftQuotient (ws y) := by
    intro x y hne heq
    have hst_ne : toState x ≠ toState y := fun h ↦ hne (htoState_inj h)
    rcases cpDFA_distinguishable hab hM hMeven hN hst_ne with ⟨u, hu⟩
    have hiff : u ∈ (K * L).reverse.leftQuotient (ws x) ↔
        u ∈ (K * L).reverse.leftQuotient (ws y) := by rw [heq]
    simp only [Language.mem_leftQuotient, hKL_rev, DFA.mem_accepts, dfa_eval_append, hws] at hiff
    by_cases hx : D.evalFrom (toState x) u ∈ D.accept
    · exact hu.mp hx (hiff.mp hx)
    · exact hx (hu.mpr fun hy ↦ hx (hiff.mpr hy))
  -- Cardinality lower bound: `2 ^ (2 ^ m + n - 1) < Fintype.card GoodAcc`
  have hcard_AccSub : Fintype.card AccSub + 2 ^ (N / 2) = 2 ^ N :=
    card_finset_exists_ge (by omega)
  have hcard_AccSubZ : Fintype.card AccSubZ + 2 ^ (N / 2 - 1) = 2 ^ (N - 1) := by
    let emb : Fin (N - 1) ↪ Fin N :=
      ⟨fun i ↦ ⟨i.val + 1, by have := i.isLt; omega⟩,
        fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let g : { T : Finset (Fin (N - 1)) // ∃ i ∈ T, N / 2 - 1 ≤ i.val } → AccSubZ :=
      fun T ↦ ⟨insert ⟨0, by omega⟩ (T.1.map emb), Finset.mem_insert_self _ _, by
        rcases T.2 with ⟨i, hi, hge⟩
        exact ⟨emb i, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i, hi, rfl⟩),
          by change N / 2 ≤ i.val + 1; omega⟩⟩
    have hbij : Function.Bijective g := by
      refine ⟨fun T₁ T₂ h ↦ ?_, fun ⟨S, hz, hacc⟩ ↦ ?_⟩
      · apply Subtype.ext
        have hEq : insert (⟨0, by omega⟩ : Fin N) (T₁.1.map emb) =
            insert ⟨0, by omega⟩ (T₂.1.map emb) := congrArg Subtype.val h
        have hnot : ∀ T : Finset (Fin (N - 1)), (⟨0, by omega⟩ : Fin N) ∉ T.map emb := by
          intro T hmem
          rcases Finset.mem_map.mp hmem with ⟨i, _, hi⟩
          have hv : i.val + 1 = 0 := congrArg Fin.val hi; omega
        have hmap : T₁.1.map emb = T₂.1.map emb := by
          ext r
          by_cases hr0 : r = ⟨0, by omega⟩
          · subst hr0
            exact ⟨fun h1 ↦ absurd h1 (hnot T₁.1), fun h2 ↦ absurd h2 (hnot T₂.1)⟩
          · have hr : r ∈ insert (⟨0, by omega⟩ : Fin N) (T₁.1.map emb) ↔
                r ∈ insert ⟨0, by omega⟩ (T₂.1.map emb) := by rw [hEq]
            rw [Finset.mem_insert, Finset.mem_insert] at hr
            exact ⟨fun h1 ↦ (hr.mp (Or.inr h1)).resolve_left hr0,
              fun h2 ↦ (hr.mpr (Or.inr h2)).resolve_left hr0⟩
        exact Finset.map_inj.mp hmap
      · let T : Finset (Fin (N - 1)) := Finset.univ.filter fun i ↦ emb i ∈ S
        have hTacc : ∃ i ∈ T, N / 2 - 1 ≤ i.val := by
          rcases hacc with ⟨r, hr, hge⟩
          have hrpos : 1 ≤ r.val := by omega
          refine ⟨⟨r.val - 1, by have := r.isLt; omega⟩, ?_, by change N / 2 - 1 ≤ r.val - 1; omega⟩
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          have hEq : emb ⟨r.val - 1, by have := r.isLt; omega⟩ = r := by
            ext; change r.val - 1 + 1 = r.val; omega
          rwa [hEq]
        refine ⟨⟨T, hTacc⟩, Subtype.ext ?_⟩
        ext r
        simp only [g, T, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact hz
          · exact hi
        · intro hr
          by_cases hr0 : r = ⟨0, by omega⟩
          · exact Or.inl hr0
          · right
            have hv : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
            have hEq : emb ⟨r.val - 1, by have := r.isLt; omega⟩ = r := by
              ext; change r.val - 1 + 1 = r.val; omega
            exact ⟨⟨r.val - 1, by have := r.isLt; omega⟩, by rwa [hEq], hEq⟩
    rw [← Fintype.card_of_bijective hbij]
    exact card_finset_exists_ge (by omega)
  have hcard_qLt : Fintype.card { q : Fin M // q.val < M / 2 } = M / 2 := by
    let e : { q : Fin M // q.val < M / 2 } ≃ Fin (M / 2) :=
      { toFun := fun q ↦ ⟨q.1.val, q.2⟩
        invFun := fun i ↦ ⟨⟨i.val, by have := i.isLt; omega⟩, i.isLt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard_qGe : Fintype.card { q : Fin M // M / 2 ≤ q.val } = M / 2 := by
    let e : { q : Fin M // M / 2 ≤ q.val } ≃ Fin (M / 2) :=
      { toFun := fun q ↦ ⟨q.1.val - M / 2, by have := q.1.isLt; have := q.2; omega⟩
        invFun := fun i ↦ ⟨⟨M / 2 + i.val, by have := i.isLt; omega⟩, by dsimp; omega⟩
        left_inv := fun ⟨⟨q, _⟩, hge⟩ ↦ by
          ext; change M / 2 + (q - M / 2) = q; change M / 2 ≤ q at hge; omega
        right_inv := fun ⟨i, _⟩ ↦ by ext; change M / 2 + i - M / 2 = i; omega }
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard_Valid : Fintype.card ValidAcc =
      (M / 2) * Fintype.card AccSub + (M / 2) * Fintype.card AccSubZ := by
    dsimp [ValidAcc]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hcard_qLt, hcard_qGe]
  have hcard_Good : Fintype.card GoodAcc + 1 = Fintype.card ValidAcc := by
    dsimp [GoodAcc]
    have h1 := Fintype.card_subtype_compl (p := fun x : ValidAcc ↦ x = bad)
    have h2 : Fintype.card { x : ValidAcc // x = bad } = 1 := Fintype.card_subtype_eq bad
    have hpos : 1 ≤ Fintype.card ValidAcc := Fintype.card_pos_iff.mpr ⟨bad⟩
    rw [h2] at h1
    omega
  have hcard_gt : 2 ^ (2 ^ m + n - 1) < Fintype.card GoodAcc := by
    have hpow_half : 2 ^ (N / 2) = 2 * 2 ^ (N / 2 - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N / 2), Nat.pow_succ, Nat.mul_comm]
    have hpow_N : 2 ^ N = 2 * 2 ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.pow_succ, Nat.mul_comm]
    have hpow_N1 : 2 ^ (N - 1) = 4 * 2 ^ (N - 3) := by
      rw [show N - 1 = (N - 3) + 2 by omega, Nat.pow_add]; ring
    have hle_half : 2 ^ (N / 2 - 1) ≤ 2 ^ (N - 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hge_3 : 3 * 2 ^ (N - 3) ≤ Fintype.card AccSubZ := by omega
    have hge_6 : 6 * 2 ^ (N - 3) ≤ Fintype.card AccSub := by omega
    have hge_9 : (M / 2) * (9 * 2 ^ (N - 3)) ≤ Fintype.card ValidAcc := by
      rw [hcard_Valid, show (M / 2) * (9 * 2 ^ (N - 3)) =
        (M / 2) * (6 * 2 ^ (N - 3)) + (M / 2) * (3 * 2 ^ (N - 3)) by ring]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hge_6) (Nat.mul_le_mul_left _ hge_3)
    have hpow_target : 2 ^ (2 ^ m + n - 1) = (M / 2) * (8 * 2 ^ (N - 3)) := by
      have hMhalf : M / 2 = 2 ^ (n - 1) := by omega
      have h8 : 8 * 2 ^ (N - 3) = 2 ^ N := by
        conv_rhs => rw [show N = (N - 3) + 3 by omega, Nat.pow_add]
        ring
      rw [hMhalf, h8, ← Nat.pow_add, show (n - 1) + N = 2 ^ m + n - 1 by dsimp [N]; omega]
    have h2_le : 2 ≤ (M / 2) * 2 ^ (N - 3) := by
      have h1 : 1 ≤ M / 2 := by omega
      have h2 : 2 ≤ 2 ^ (N - 3) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (N - 3) := Nat.pow_le_pow_right (by omega) (by omega)
      calc 2 = 1 * 2 := by ring
        _ ≤ (M / 2) * 2 ^ (N - 3) := Nat.mul_le_mul h1 h2
    have hsplit : (M / 2) * (9 * 2 ^ (N - 3)) =
        (M / 2) * (8 * 2 ^ (N - 3)) + (M / 2) * 2 ^ (N - 3) := by ring
    omega
  refine ⟨K, L, hK, hL, ?_, ?_⟩
  · intro k hk
    rcases hasAFA_iff.mp hk with ⟨σ, _, _, M_afa, hAFA, hMcard, hMacc⟩
    rw [← hMcard]
    exact afa_card_ge_of_rev_final_leftQuotient (by omega) M_afa hAFA hMacc ws hmem hdist hcard_gt
  · intro k hk
    rcases hasBFA_iff.mp hk with ⟨σ, _, _, M_bfa, hMcard, hMacc⟩
    rw [← hMcard]
    exact bfa_card_ge_of_rev_leftQuotient (by omega) M_bfa hMacc ws hdist hcard_gt

end ConcatPalWitness

end Papers.arxiv_2309_02748
