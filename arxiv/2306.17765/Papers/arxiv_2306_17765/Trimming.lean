module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hari Govind V K, Isabel Garcia-Contreras,
   Sharon Shoham, Arie Gurfinkel, "Speculative SAT Modulo SAT", arXiv:2306.17765,
   https://arxiv.org/abs/2306.17765. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17765.ModDRUP
import Mathlib.Tactic.IntervalCases

/-!
# Trimming Modular DRUP Proofs

This module formalizes backward trimming of modular DRUP proofs from Section 4.1
(Algorithm 2 `alg:smstrim`, `main.tex:662-699`, and Theorem 4, `main.tex:726-728`) of
*Speculative SAT Modulo SAT* (`arXiv:2306.17765`).

## Main definitions

* `trimModDRUP`: computable backward modular DRUP trimmer (repaired Algorithm 2) initializing
  `M_s = ∅`, `M_m = {⊥}`, rolling back active clauses across deletions before checking relevance,
  and marking core clauses via `chkRup`.
* `trimModDRUPLiteralSwapped`: literal Algorithm 2 initialization `M_s = {⊥}, M_m = ∅`
  (`main.tex:669`).
* `trimModDRUPLiteralDelAfterSkip`: literal Algorithm 2 ordering that skips unmarked steps before
  reviving deleted clauses (`main.tex:671-676`).

## Main results

* `trimModDRUP_valid` (Theorem 4, `main.tex:726-728`): trimming a strict valid modular DRUP proof
  of `Φ_s ∧ Φ_m` produces a deletion-free strict valid modular DRUP proof of `Φ_s ∧ Φ_m` that is
  a sublist of the input proof (preserving `CopyOverInterface`).
* `smstrim_literal_swapped_init_counterexample`, `smstrim_literal_del_order_counterexample`:
  compiling counterexamples showing why the two typographical inversions in Algorithm 2
  (`main.tex:669` and `main.tex:671-676`) must be corrected for Theorem 4 to hold.
-/

public section

namespace Papers.arxiv_2306_17765

open Cslib.Logic.PL

section Trimming

variable {V : Type*} [DecidableEq V]

/-- Select the marked-clause list for module `idx`. -/
@[expose] def markedFor (Ms Mm : CNF V) : ModuleIdx → CNF V
  | .s => Ms
  | .m => Mm

/-- Backward loop of Algorithm 2 (`alg:smstrim`, repaired): processes `π[k-1], ..., π[0]`,
maintaining marked relevant clauses `(Ms, Mm)` and building the trimmed proof `acc` in forward
order. Deletions are rolled back implicitly by querying `modActiveClauses (π.take k)` and are
never emitted into `acc`. -/
@[expose] def trimModDRUPAux (π : List (ModDRUPStep V)) :
    ℕ → CNF V → CNF V → List (ModDRUPStep V) → List (ModDRUPStep V)
  | 0, _, _, acc => acc
  | k + 1, Ms, Mm, acc =>
    match π[k]? with
    | none => acc
    | some step =>
      match step with
      | .del _ _ =>
        trimModDRUPAux π k Ms Mm acc
      | .asserted idx c =>
        if c ∈ markedFor Ms Mm idx then
          trimModDRUPAux π k Ms Mm (step :: acc)
        else
          trimModDRUPAux π k Ms Mm acc
      | .rup idx c =>
        if c ∈ markedFor Ms Mm idx then
          let core := (chkRup (modActiveClauses (π.take k) idx) c).getD []
          match idx with
          | .s => trimModDRUPAux π k (core ++ Ms) Mm (step :: acc)
          | .m => trimModDRUPAux π k Ms (core ++ Mm) (step :: acc)
        else
          trimModDRUPAux π k Ms Mm acc
      | .cp src dst c =>
        if c ∈ markedFor Ms Mm dst then
          match src with
          | .s => trimModDRUPAux π k (c :: Ms) Mm (step :: acc)
          | .m => trimModDRUPAux π k Ms (c :: Mm) (step :: acc)
        else
          trimModDRUPAux π k Ms Mm acc

/-- Computable modular DRUP proof trimmer (repaired Algorithm 2, `main.tex:662-699`), initialized
with `M_s = ∅` and `M_m = {⊥}`. -/
@[expose] def trimModDRUP (π : List (ModDRUPStep V)) : List (ModDRUPStep V) :=
  trimModDRUPAux π π.length [] [[]] []

private structure TrimInv (π : List (ModDRUPStep V)) (k : ℕ) (Ms Mm : CNF V)
    (acc : List (ModDRUPStep V)) : Prop where
  noDel : ∀ s ∈ acc, s.isDel = false
  sublist : acc.Sublist (π.drop k)
  rup_ok : ∀ (j : ℕ) (hj : j < acc.length) (idx : ModuleIdx) (c : Clause V),
    acc[j] = .rup idx c →
    ∃ K : CNF V,
      (∀ d ∈ K, (d ∈ markedFor Ms Mm idx ∧ d ∈ modActiveClauses (π.take k) idx) ∨
        d ∈ modActiveClauses (acc.take j) idx) ∧
      IsRUP K c
  cp_ok : ∀ (j : ℕ) (hj : j < acc.length) (src dst : ModuleIdx) (c : Clause V),
    acc[j] = .cp src dst c →
    (c ∈ markedFor Ms Mm src ∧ c ∈ modActiveClauses (π.take k) src) ∨
      c ∈ modActiveClauses (acc.take j) src

private theorem mem_modActiveClauses_cons_of_noDel (s : ModDRUPStep V)
    (acc : List (ModDRUPStep V)) (idx : ModuleIdx) (c : Clause V)
    (h : c ∈ modActiveClauses acc idx) :
    c ∈ modActiveClauses (s :: acc) idx := by
  rw [mem_modActiveClauses_iff] at h ⊢
  obtain ⟨j, hj, hadd, hnodel⟩ := h
  refine ⟨j + 1, by simp; omega, ?_, fun k hk hlt => ?_⟩
  · simpa using hadd
  · cases k with
    | zero => omega
    | succ k' =>
      have hk' : k' < acc.length := by simp at hk; omega
      simpa using hnodel k' hk' (by omega)

private theorem mem_modActiveClauses_cons_head (s : ModDRUPStep V) (acc : List (ModDRUPStep V))
    (hnoDel : ∀ t ∈ acc, t.isDel = false) (idx : ModuleIdx) (c : Clause V)
    (hadd : s = .asserted idx c ∨ s = .rup idx c ∨ ∃ src, s = .cp src idx c) :
    c ∈ modActiveClauses (s :: acc) idx := by
  rw [mem_modActiveClauses_iff]
  refine ⟨0, by simp, ?_, fun k hk hlt => ?_⟩
  · simpa using hadd
  · cases k with
    | zero => omega
    | succ k' =>
      intro hdel
      have hk' : k' < acc.length := by simp at hk; omega
      have hmem : acc[k'] ∈ acc := List.getElem_mem hk'
      have hnd := hnoDel _ hmem
      simp only [List.getElem_cons_succ] at hdel
      rw [hdel] at hnd
      simp only [ModDRUPStep.isDel_del, Bool.true_eq_false] at hnd

private theorem mem_modActiveClauses_take_cons_of_step {π : List (ModDRUPStep V)} {k : ℕ}
    (hk : k < π.length) {idx : ModuleIdx} {d : Clause V}
    (hact : d ∈ modActiveClauses (π.take (k + 1)) idx) :
    (π[k] = .asserted idx d ∨ π[k] = .rup idx d ∨ ∃ src, π[k] = .cp src idx d) ∨
      d ∈ modActiveClauses (π.take k) idx := by
  rw [List.take_succ_eq_append_getElem hk, modActiveClauses_append_singleton] at hact
  cases hstep : π[k] with
  | asserted i c =>
    rw [hstep] at hact
    by_cases hi : i = idx
    · subst hi
      simp only [modActiveStep_asserted, ↓reduceIte, List.mem_cons] at hact
      rcases hact with rfl | htail
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr htail
    · simp only [modActiveStep_asserted, hi, ↓reduceIte] at hact
      exact Or.inr hact
  | rup i c =>
    rw [hstep] at hact
    by_cases hi : i = idx
    · subst hi
      simp only [modActiveStep_rup, ↓reduceIte, List.mem_cons] at hact
      rcases hact with rfl | htail
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr htail
    · simp only [modActiveStep_rup, hi, ↓reduceIte] at hact
      exact Or.inr hact
  | cp src dst c =>
    rw [hstep] at hact
    by_cases hi : dst = idx
    · subst hi
      simp only [modActiveStep_cp, ↓reduceIte, List.mem_cons] at hact
      rcases hact with rfl | htail
      · exact Or.inl (Or.inr (Or.inr ⟨src, rfl⟩))
      · exact Or.inr htail
    · simp only [modActiveStep_cp, hi, ↓reduceIte] at hact
      exact Or.inr hact
  | del i c =>
    rw [hstep] at hact
    by_cases hi : i = idx
    · subst hi
      simp only [modActiveStep_del, ↓reduceIte, List.mem_filter] at hact
      exact Or.inr hact.1
    · simp only [modActiveStep_del, hi, ↓reduceIte] at hact
      exact Or.inr hact

private theorem trimInv_skip {π : List (ModDRUPStep V)} {k : ℕ} (hk : k < π.length)
    {Ms Mm : CNF V} {acc : List (ModDRUPStep V)}
    (hinv : TrimInv π (k + 1) Ms Mm acc)
    (hskip : ∀ idx d, d ∈ markedFor Ms Mm idx →
      ¬ (π[k] = .asserted idx d ∨ π[k] = .rup idx d ∨ ∃ src, π[k] = .cp src idx d)) :
    TrimInv π k Ms Mm acc where
  noDel := hinv.noDel
  sublist := by
    rw [List.drop_eq_getElem_cons hk]
    exact List.Sublist.cons _ hinv.sublist
  rup_ok j hj idx c hstep := by
    obtain ⟨K, hK, hrup⟩ := hinv.rup_ok j hj idx c hstep
    refine ⟨K, fun d hd => ?_, hrup⟩
    rcases hK d hd with ⟨hm, hact⟩ | hacc
    · rcases mem_modActiveClauses_take_cons_of_step hk hact with hadd | hprev
      · exact absurd hadd (hskip idx d hm)
      · exact Or.inl ⟨hm, hprev⟩
    · exact Or.inr hacc
  cp_ok j hj src dst c hstep := by
    rcases hinv.cp_ok j hj src dst c hstep with ⟨hm, hact⟩ | hacc
    · rcases mem_modActiveClauses_take_cons_of_step hk hact with hadd | hprev
      · exact absurd hadd (hskip src c hm)
      · exact Or.inl ⟨hm, hprev⟩
    · exact Or.inr hacc

private theorem trimInv_keep {π : List (ModDRUPStep V)} {k : ℕ} (hk : k < π.length)
    {Ms Mm Ms' Mm' : CNF V} {acc : List (ModDRUPStep V)}
    (hinv : TrimInv π (k + 1) Ms Mm acc)
    (hmono : ∀ idx d, d ∈ markedFor Ms Mm idx → d ∈ markedFor Ms' Mm' idx)
    (hnoDelStep : π[k].isDel = false)
    (hhead_rup : ∀ idx c, π[k] = .rup idx c →
      ∃ K : CNF V,
        (∀ d ∈ K, d ∈ markedFor Ms' Mm' idx ∧ d ∈ modActiveClauses (π.take k) idx) ∧
        IsRUP K c)
    (hhead_cp : ∀ src dst c, π[k] = .cp src dst c →
      c ∈ markedFor Ms' Mm' src ∧ c ∈ modActiveClauses (π.take k) src) :
    TrimInv π k Ms' Mm' (π[k] :: acc) where
  noDel s hs := by
    cases hs with
    | head => exact hnoDelStep
    | tail _ hst => exact hinv.noDel s hst
  sublist := by
    rw [List.drop_eq_getElem_cons hk]
    exact List.Sublist.cons_cons _ hinv.sublist
  rup_ok j hj idx c hstep := by
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hstep
      obtain ⟨K, hK, hrup⟩ := hhead_rup idx c hstep
      exact ⟨K, fun d hd => Or.inl (hK d hd), hrup⟩
    | succ j' =>
      have hj' : j' < acc.length := by simp at hj; omega
      simp only [List.getElem_cons_succ] at hstep
      obtain ⟨K, hK, hrup⟩ := hinv.rup_ok j' hj' idx c hstep
      refine ⟨K, fun d hd => ?_, hrup⟩
      rcases hK d hd with ⟨hm, hact⟩ | hacc
      · rcases mem_modActiveClauses_take_cons_of_step hk hact with hadd | hprev
        · right
          simp only [List.take_succ_cons]
          exact mem_modActiveClauses_cons_head π[k] (acc.take j')
            (fun t ht => hinv.noDel t (List.mem_of_mem_take ht)) idx d hadd
        · exact Or.inl ⟨hmono idx d hm, hprev⟩
      · right
        simp only [List.take_succ_cons]
        exact mem_modActiveClauses_cons_of_noDel π[k] (acc.take j') idx d hacc
  cp_ok j hj src dst c hstep := by
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero] at hstep
      exact Or.inl (hhead_cp src dst c hstep)
    | succ j' =>
      have hj' : j' < acc.length := by simp at hj; omega
      simp only [List.getElem_cons_succ] at hstep
      rcases hinv.cp_ok j' hj' src dst c hstep with ⟨hm, hact⟩ | hacc
      · rcases mem_modActiveClauses_take_cons_of_step hk hact with hadd | hprev
        · right
          simp only [List.take_succ_cons]
          exact mem_modActiveClauses_cons_head π[k] (acc.take j')
            (fun t ht => hinv.noDel t (List.mem_of_mem_take ht)) src c hadd
        · exact Or.inl ⟨hmono src c hm, hprev⟩
      · right
        simp only [List.take_succ_cons]
        exact mem_modActiveClauses_cons_of_noDel π[k] (acc.take j') src c hacc

private theorem trimModDRUPAux_inv {π : List (ModDRUPStep V)}
    (hvalid : ValidModDRUPStrict π) :
    ∀ k ≤ π.length, ∀ Ms Mm acc,
      TrimInv π k Ms Mm acc →
      TrimInv π 0 [] [] (trimModDRUPAux π k Ms Mm acc) := by
  intro k
  induction k with
  | zero =>
    intro _ Ms Mm acc hinv
    simpa [trimModDRUPAux] using
      ({ noDel := hinv.noDel
         sublist := hinv.sublist
         rup_ok := fun j hj idx c hstep => by
           obtain ⟨K, hK, hrup⟩ := hinv.rup_ok j hj idx c hstep
           refine ⟨K, fun d hd => ?_, hrup⟩
           rcases hK d hd with ⟨_, hact⟩ | hacc
           · simp at hact
           · exact Or.inr hacc
         cp_ok := fun j hj src dst c hstep => by
           rcases hinv.cp_ok j hj src dst c hstep with ⟨_, hact⟩ | hacc
           · simp at hact
           · exact Or.inr hacc } : TrimInv π 0 [] [] acc)
  | succ k ih =>
    intro hk Ms Mm acc hinv
    have hlt : k < π.length := Nat.lt_of_succ_le hk
    rw [trimModDRUPAux, List.getElem?_eq_getElem hlt]
    dsimp only
    cases hstep : π[k] with
    | del idx c =>
      apply ih (Nat.le_of_lt hlt)
      refine trimInv_skip hlt hinv ?_
      intro i d _ hadd
      rw [hstep] at hadd
      rcases hadd with h1 | h2 | ⟨_, h3⟩
      · cases h1
      · cases h2
      · cases h3
    | asserted idx c =>
      by_cases hm : c ∈ markedFor Ms Mm idx
      · simp only [hm, ↓reduceIte]
        rw [← hstep]
        apply ih (Nat.le_of_lt hlt)
        refine trimInv_keep hlt hinv (fun _ _ h => h) (by rw [hstep]; rfl) ?_ ?_
        · intro _ _ h; rw [hstep] at h; cases h
        · intro _ _ _ h; rw [hstep] at h; cases h
      · simp only [hm, ↓reduceIte]
        apply ih (Nat.le_of_lt hlt)
        refine trimInv_skip hlt hinv ?_
        intro i d hmd hadd
        rw [hstep] at hadd
        rcases hadd with h1 | h2 | ⟨_, h3⟩
        · cases h1; exact hm hmd
        · cases h2
        · cases h3
    | rup idx c =>
      by_cases hm : c ∈ markedFor Ms Mm idx
      · simp only [hm, ↓reduceIte]
        have hrup : IsRUP (modActiveClauses (π.take k) idx) c :=
          hvalid.rup_valid k hlt idx c hstep
        obtain ⟨K, hKval, hKsub, hKrup⟩ := chkRup_complete hrup
        simp only [hKval, Option.getD_some]
        cases idx with
        | s =>
          rw [← hstep]
          apply ih (Nat.le_of_lt hlt)
          refine trimInv_keep hlt hinv ?_ (by rw [hstep]; rfl) ?_ ?_
          · intro i d hd
            cases i
            · exact hd
            · simp only [markedFor, List.mem_append]; exact Or.inr hd
          · intro i c' hEq
            rw [hstep] at hEq; cases hEq
            exact ⟨K, fun d hd => ⟨by simp [markedFor, hd], hKsub d hd⟩, hKrup⟩
          · intro _ _ _ h; rw [hstep] at h; cases h
        | m =>
          rw [← hstep]
          apply ih (Nat.le_of_lt hlt)
          refine trimInv_keep hlt hinv ?_ (by rw [hstep]; rfl) ?_ ?_
          · intro i d hd
            cases i
            · simp only [markedFor, List.mem_append]; exact Or.inr hd
            · exact hd
          · intro i c' hEq
            rw [hstep] at hEq; cases hEq
            exact ⟨K, fun d hd => ⟨by simp [markedFor, hd], hKsub d hd⟩, hKrup⟩
          · intro _ _ _ h; rw [hstep] at h; cases h
      · simp only [hm, ↓reduceIte]
        apply ih (Nat.le_of_lt hlt)
        refine trimInv_skip hlt hinv ?_
        intro i d hmd hadd
        rw [hstep] at hadd
        rcases hadd with h1 | h2 | ⟨_, h3⟩
        · cases h1
        · cases h2; exact hm hmd
        · cases h3
    | cp src dst c =>
      by_cases hm : c ∈ markedFor Ms Mm dst
      · simp only [hm, ↓reduceIte]
        have hmem : c ∈ modActiveClauses (π.take k) src :=
          hvalid.cp_mem k hlt src dst c hstep
        cases src with
        | s =>
          rw [← hstep]
          apply ih (Nat.le_of_lt hlt)
          refine trimInv_keep hlt hinv ?_ (by rw [hstep]; rfl) ?_ ?_
          · intro i d hd
            cases i
            · exact hd
            · simp only [markedFor, List.mem_cons]; exact Or.inr hd
          · intro _ _ h; rw [hstep] at h; cases h
          · intro s' d' c' hEq
            rw [hstep] at hEq; cases hEq
            exact ⟨by simp [markedFor], hmem⟩
        | m =>
          rw [← hstep]
          apply ih (Nat.le_of_lt hlt)
          refine trimInv_keep hlt hinv ?_ (by rw [hstep]; rfl) ?_ ?_
          · intro i d hd
            cases i
            · simp only [markedFor, List.mem_cons]; exact Or.inr hd
            · exact hd
          · intro _ _ h; rw [hstep] at h; cases h
          · intro s' d' c' hEq
            rw [hstep] at hEq; cases hEq
            exact ⟨by simp [markedFor], hmem⟩
      · simp only [hm, ↓reduceIte]
        apply ih (Nat.le_of_lt hlt)
        refine trimInv_skip hlt hinv ?_
        intro i d hmd hadd
        rw [hstep] at hadd
        rcases hadd with h1 | h2 | ⟨_, h3⟩
        · cases h1
        · cases h2
        · cases h3; exact hm hmd

private theorem trimModDRUPAux_suffix (π : List (ModDRUPStep V)) :
    ∀ k Ms Mm acc, ∃ pref, trimModDRUPAux π k Ms Mm acc = pref ++ acc := by
  intro k
  induction k with
  | zero => intro _ _ acc; exact ⟨[], rfl⟩
  | succ k ih =>
    intro Ms Mm acc
    rw [trimModDRUPAux]
    cases hget : π[k]? with
    | none => exact ⟨[], rfl⟩
    | some step =>
      dsimp only
      cases step with
      | del _ _ => exact ih Ms Mm acc
      | asserted idx c =>
        dsimp only
        split
        · obtain ⟨p, hp⟩ := ih Ms Mm (.asserted idx c :: acc)
          exact ⟨p ++ [.asserted idx c], by simpa [List.append_assoc] using hp⟩
        · exact ih Ms Mm acc
      | rup idx c =>
        dsimp only
        split
        · cases idx with
          | s =>
            obtain ⟨p, hp⟩ := ih _ Mm (.rup .s c :: acc)
            exact ⟨p ++ [.rup .s c], by simpa [List.append_assoc] using hp⟩
          | m =>
            obtain ⟨p, hp⟩ := ih Ms _ (.rup .m c :: acc)
            exact ⟨p ++ [.rup .m c], by simpa [List.append_assoc] using hp⟩
        · exact ih Ms Mm acc
      | cp src dst c =>
        dsimp only
        split
        · cases src with
          | s =>
            obtain ⟨p, hp⟩ := ih _ Mm (.cp .s dst c :: acc)
            exact ⟨p ++ [.cp .s dst c], by simpa [List.append_assoc] using hp⟩
          | m =>
            obtain ⟨p, hp⟩ := ih Ms _ (.cp .m dst c :: acc)
            exact ⟨p ++ [.cp .m dst c], by simpa [List.append_assoc] using hp⟩
        · exact ih Ms Mm acc

private theorem trimModDRUP_ends_with_last {π : List (ModDRUPStep V)}
    (hvalid : ValidModDRUPStrict π) :
    ∃ pref, trimModDRUP π = pref ++ [π.getLast hvalid.nonempty] := by
  have hpos : 0 < π.length := List.length_pos_iff.2 hvalid.nonempty
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hlt : k < π.length := by omega
  have hlast_eq : π[k] = π.getLast hvalid.nonempty := by
    rw [List.getLast_eq_getElem hvalid.nonempty]
    congr 1; omega
  unfold trimModDRUP
  rw [hk, trimModDRUPAux, List.getElem?_eq_getElem hlt]
  dsimp only
  rcases hvalid.last_empty with hrup | hcp
  · have hEq : π[k] = .rup .m [] := hlast_eq.trans hrup
    rw [hEq, hrup]
    simp only [markedFor, List.mem_singleton, ↓reduceIte]
    exact trimModDRUPAux_suffix π k [] _ [.rup .m []]
  · have hEq : π[k] = .cp .s .m [] := hlast_eq.trans hcp
    rw [hEq, hcp]
    simp only [markedFor, List.mem_singleton, ↓reduceIte]
    exact trimModDRUPAux_suffix π k [[]] [[]] [.cp .s .m []]

private theorem trimInv_init (π : List (ModDRUPStep V)) :
    TrimInv π π.length [] [[]] [] where
  noDel _ h := by simp at h
  sublist := by simp
  rup_ok _ hj := by simp at hj
  cp_ok _ hj := by simp at hj

/-- The trimmed proof is a sublist of the original modular DRUP proof. -/
theorem trimModDRUP_sublist {π : List (ModDRUPStep V)} (hvalid : ValidModDRUPStrict π) :
    (trimModDRUP π).Sublist π := by
  have hfin := trimModDRUPAux_inv hvalid π.length (Nat.le_refl _) [] [[]] [] (trimInv_init π)
  simpa [trimModDRUP] using hfin.sublist

/-- The trimmed proof contains no deletion steps (`main.tex:702, 720, 794`). -/
theorem trimModDRUP_noDel {π : List (ModDRUPStep V)} (hvalid : ValidModDRUPStrict π) :
    ∀ s ∈ trimModDRUP π, s.isDel = false :=
  (trimModDRUPAux_inv hvalid π.length (Nat.le_refl _) [] [[]] [] (trimInv_init π)).noDel

/-- Trimming preserves interface-only copy steps. -/
theorem trimModDRUP_copyOverInterface {I : V → Prop} {π : List (ModDRUPStep V)}
    (hvalid : ValidModDRUPStrict π) (hI : CopyOverInterface I π) :
    CopyOverInterface I (trimModDRUP π) := by
  intro src dst c hc
  exact hI src dst c ((trimModDRUP_sublist hvalid).subset hc)

/-- **Theorem 4** (`main.tex:726-728`): If `π` is a strict valid modular DRUP proof for
`Φ_s ∧ Φ_m`, then the trimmed proof `trimModDRUP π` (repaired Algorithm 2) is also a strict valid
modular DRUP proof for `Φ_s ∧ Φ_m` (and contains no deletion steps). -/
theorem trimModDRUP_valid {Φs Φm : CNF V} {π : List (ModDRUPStep V)}
    (hproof : IsStrictModDRUPProofOf Φs Φm π) :
    IsStrictModDRUPProofOf Φs Φm (trimModDRUP π) := by
  have hfin := trimModDRUPAux_inv hproof.valid π.length (Nat.le_refl _) [] [[]] [] (trimInv_init π)
  obtain ⟨pref, hpref⟩ := trimModDRUP_ends_with_last hproof.valid
  have hne : trimModDRUP π ≠ [] := by
    rw [hpref]; exact List.append_ne_nil_of_right_ne_nil _ (by simp)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, hne, ?_⟩
    · intro j hj idx c hstep
      obtain ⟨K, hK, hrup⟩ := hfin.rup_ok j hj idx c hstep
      refine hrup.mono fun d hd => ?_
      rcases hK d hd with ⟨_, hbot⟩ | hacc
      · simp at hbot
      · exact hacc
    · intro j hj src dst c hstep
      rcases hfin.cp_ok j hj src dst c hstep with ⟨_, hbot⟩ | hacc
      · simp at hbot
      · exact hacc
    · have hgetLast : (trimModDRUP π).getLast hne = π.getLast hproof.valid.nonempty := by
        simp [hpref]
      rw [hgetLast]
      exact hproof.valid.last_empty
  · intro c hc
    rw [mem_modAsserted_iff] at hc
    exact hproof.asserted_s c (mem_modAsserted_iff.2 (hfin.sublist.subset hc))
  · intro c hc
    rw [mem_modAsserted_iff] at hc
    exact hproof.asserted_m c (mem_modAsserted_iff.2 (hfin.sublist.subset hc))

/-! ### Case-1 Counterexamples for Literal Algorithm 2 (`main.tex:669, 671-676`) -/

/-- Literal Algorithm 2 initialization from `main.tex:669` (`M_s, M_m ← {⊥}, ∅`). -/
@[expose] def trimModDRUPLiteralSwapped (π : List (ModDRUPStep V)) : List (ModDRUPStep V) :=
  trimModDRUPAux π π.length [[]] [] []

/-- Counterexample showing that the literal swapped initialization `M_s = {⊥}, M_m = ∅` on
`main.tex:669` produces the empty sequence (which is not a valid modular DRUP proof) on a valid
proof ending in `(rup, m, [])`. -/
theorem smstrim_literal_swapped_init_counterexample :
    ∃ (Φs Φm : CNF ℕ) (π : List (ModDRUPStep ℕ)),
      IsStrictModDRUPProofOf Φs Φm π ∧ ¬ ValidModDRUP (trimModDRUPLiteralSwapped π) := by
  let Φs : CNF ℕ := []
  let Φm : CNF ℕ := [[(0, true)], [(0, false)]]
  let π : List (ModDRUPStep ℕ) :=
    [.asserted .m [(0, true)], .asserted .m [(0, false)], .rup .m []]
  refine ⟨Φs, Φm, π, ?_, ?_⟩
  · refine ⟨⟨?_, ?_, by decide, Or.inl rfl⟩, ?_, ?_⟩
    · intro i hi idx c hstep
      have hi' : i < 3 := hi
      interval_cases i
      · simp [π] at hstep
      · simp [π] at hstep
      · simp only [π, List.getElem_cons_succ, List.getElem_cons_zero,
          ModDRUPStep.rup.injEq] at hstep
        rcases hstep with ⟨rfl, rfl⟩
        change IsRUP (modActiveClauses (π.take 2) .m) []
        refine .unit (c := [(0, true)]) (l := (0, true)) (by decide) (by decide) (by decide) ?_
        exact .conflict (c := [(0, false)]) (by decide)
          (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
              subst hl; simp [Std.Sat.Literal.negate])
    · intro i hi src dst c hstep
      have hi' : i < 3 := hi
      interval_cases i <;> simp [π] at hstep
    · intro c hc; rw [mem_modAsserted_iff] at hc; simp [π] at hc
    · intro c hc
      rw [mem_modAsserted_iff] at hc
      simp only [π, List.mem_cons, List.not_mem_nil, or_false, ModDRUPStep.asserted.injEq,
        reduceCtorEq, true_and] at hc
      rcases hc with rfl | rfl <;> simp [Φm]
  · intro hvalid
    have hempty : trimModDRUPLiteralSwapped π = [] := by decide
    exact hvalid.nonempty hempty

/-- Explicit backward state machine mirroring `main.tex:671-676`, where `if cls ∉ M_idx then
continue` precedes `if type = del then Revive(cls); continue`. Returns `none` if `chkRup` fails
during backward validation. -/
@[expose] def trimModDRUPLiteralDelLoop (Ss Sm Ms Mm : CNF V)
    (acc : List (ModDRUPStep V)) : List (ModDRUPStep V) → Option (List (ModDRUPStep V))
  | [] => some acc
  | step :: rest =>
    match step with
    | .del idx c =>
      -- Literal main.tex:671-676: skips unmarked deletions without reviving `c` in `S_idx`!
      if c ∉ markedFor Ms Mm idx then
        trimModDRUPLiteralDelLoop Ss Sm Ms Mm acc rest
      else
        match idx with
        | .s => trimModDRUPLiteralDelLoop (c :: Ss) Sm Ms Mm acc rest
        | .m => trimModDRUPLiteralDelLoop Ss (c :: Sm) Ms Mm acc rest
    | .asserted idx c =>
      if c ∉ markedFor Ms Mm idx then
        trimModDRUPLiteralDelLoop Ss Sm Ms Mm acc rest
      else
        trimModDRUPLiteralDelLoop Ss Sm Ms Mm (step :: acc) rest
    | .rup idx c =>
      if c ∉ markedFor Ms Mm idx then
        trimModDRUPLiteralDelLoop Ss Sm Ms Mm acc rest
      else
        let db := (match idx with | .s => Ss | .m => Sm).filter (· != c)
        match chkRup db c with
        | none => none
        | some core =>
          match idx with
          | .s => trimModDRUPLiteralDelLoop db Sm (core ++ Ms) Mm (step :: acc) rest
          | .m => trimModDRUPLiteralDelLoop Ss db Ms (core ++ Mm) (step :: acc) rest
    | .cp src dst c =>
      if c ∉ markedFor Ms Mm dst then
        trimModDRUPLiteralDelLoop Ss Sm Ms Mm acc rest
      else
        match dst, src with
        | .s, .s =>
          trimModDRUPLiteralDelLoop (Ss.filter (· != c)) Sm (c :: Ms) Mm (step :: acc) rest
        | .s, .m =>
          trimModDRUPLiteralDelLoop (Ss.filter (· != c)) Sm Ms (c :: Mm) (step :: acc) rest
        | .m, .s =>
          trimModDRUPLiteralDelLoop Ss (Sm.filter (· != c)) (c :: Ms) Mm (step :: acc) rest
        | .m, .m =>
          trimModDRUPLiteralDelLoop Ss (Sm.filter (· != c)) Ms (c :: Mm) (step :: acc) rest

/-- Counterexample showing that checking `cls ∉ M_idx` before reviving `del` steps
(`main.tex:671-676`) fails backward `chkRup` validation on a valid modular DRUP proof where a
clause is deleted after being used to derive an earlier RUP clause. -/
theorem smstrim_literal_del_order_counterexample :
    ∃ (Φs Φm : CNF ℕ) (π : List (ModDRUPStep ℕ)),
      IsStrictModDRUPProofOf Φs Φm π ∧
      trimModDRUPLiteralDelLoop (modActiveClauses π .s) (modActiveClauses π .m)
        [] [[]] [] π.reverse = none := by
  let Φs : CNF ℕ := []
  let Φm : CNF ℕ := [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false)]]
  let π : List (ModDRUPStep ℕ) :=
    [ .asserted .m [(0, true), (1, true)],
      .asserted .m [(0, true), (1, false)],
      .asserted .m [(0, false)],
      .rup .m [(0, true)],
      .del .m [(0, true), (1, true)],
      .rup .m [] ]
  refine ⟨Φs, Φm, π, ?_, by decide⟩
  refine ⟨⟨?_, ?_, by decide, Or.inl rfl⟩, ?_, ?_⟩
  · intro i hi idx c hstep
    have hi' : i < 6 := hi
    interval_cases i
    · simp [π] at hstep
    · simp [π] at hstep
    · simp [π] at hstep
    · simp only [π, List.getElem_cons_succ, List.getElem_cons_zero,
        ModDRUPStep.rup.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      change IsRUP (modActiveClauses (π.take 3) .m) [(0, true)]
      refine .unit (c := [(0, true), (1, true)]) (l := (1, true)) (by decide) (by decide) ?_ ?_
      · intro l' hl' hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
        rcases hl' with rfl | rfl
        · simp [Std.Sat.Literal.negate]
        · exact absurd rfl hne
      · exact .conflict (c := [(0, true), (1, false)]) (by decide) (by
          intro l hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp [Std.Sat.Literal.negate])
    · simp [π] at hstep
    · simp only [π, List.getElem_cons_succ, List.getElem_cons_zero,
        ModDRUPStep.rup.injEq] at hstep
      rcases hstep with ⟨rfl, rfl⟩
      change IsRUP (modActiveClauses (π.take 5) .m) []
      refine .unit (c := [(0, true)]) (l := (0, true)) (by decide) (by decide) (by decide) ?_
      exact .conflict (c := [(0, false)]) (by decide)
        (by intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            subst hl; simp [Std.Sat.Literal.negate])
  · intro i hi src dst c hstep
    have hi' : i < 6 := hi
    interval_cases i <;> simp [π] at hstep
  · intro c hc; rw [mem_modAsserted_iff] at hc; simp [π] at hc
  · intro c hc
    rw [mem_modAsserted_iff] at hc
    simp only [π, List.mem_cons, List.not_mem_nil, or_false, ModDRUPStep.asserted.injEq,
      reduceCtorEq, true_and] at hc
    rcases hc with rfl | rfl | rfl <;> simp [Φm]

end Trimming

end Papers.arxiv_2306_17765
