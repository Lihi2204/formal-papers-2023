module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Forgetting 1-Limited Automata", arXiv:2307.16700, https://arxiv.org/abs/2307.16700, DOI:
   https://doi.org/10.4204/EPTCS.388.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2307_16700.Defs
public import Papers.arxiv_2307_16700.Landau

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Relation
import Papers.arxiv_2307_16700.Fooling
import Papers.arxiv_2307_16700.SweepDivisibility

/-!
# End-Marked `(n + 1)`-State Sweeping `ForgettingLA` Construction

When an end-marker symbol `none : Option α` is appended to words over `α`, the first sweep of a
forgetting 1-limited automaton can turn left on reading the marker symbol (overwriting it with `Z`)
without ever colliding with transitions on the right tape end-marker `◁`. Consequently, whenever
`primePowSum ℓ ≤ n`, the entire prime-power divisibility tail fits inside `Fin (n + 1)` via a
single embedding of `SweepTailState (primePowerList ℓ)`, yielding a genuine `(n + 1)`-state
forgetting 1-limited automaton (deterministic whenever the first-sweep automaton is deterministic).

This supplies exact `(n + 1)`-state witness languages for Corollaries 2 and 4 of
`arXiv:2307.16700`, together with lower-bound lifting lemmas for one-way DFAs and NFAs.

## Main results

- `fla_marked_inter_len`: `(n + 1)`-state `ForgettingLA (Option α) (Fin (n + 1))` accepting
  `w.map some ++ [none]` iff `w ∈ A.accepts ∧ ℓ ∣ w.length` whenever `primePowSum ℓ ≤ n`.
- `marked_dfa_card_ge`: lifts any `1DFA` pairwise-distinguishable prefix family across end-marking.
- `marked_nfa_card_ge`: lifts any `1NFA` extended fooling set across end-marking.
-/

public section

namespace Papers.arxiv_2307_16700

variable {α : Type*}

private lemma mod_succ_eq_one_iff_dvd {d m : ℕ} (hd : 1 < d) :
    (m + 1) % d = 1 ↔ d ∣ m := by
  constructor
  · intro h
    have hlt : m % d < d := Nat.mod_lt m (by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt hd] at h
    by_cases htop : m % d + 1 = d
    · rw [htop, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      exact Nat.dvd_of_mod_eq_zero (by omega)
  · rintro ⟨k, rfl⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd]

/-- **End-marked `(n + 1)`-state `ForgettingLA` construction**: given `n > 0`, `ℓ > 0` with
`primePowSum ℓ ≤ n`, and a single-start single-accept `1NFA` `A` on `Fin n`, there exists a
forgetting 1-limited automaton `M` over `Option α` with `n + 1` states (deterministic whenever `A`
is deterministic) such that for every `w : List α`,
`(w.map some ++ [none]) ∈ M.accepts ↔ w ∈ A.accepts ∧ ℓ ∣ w.length`. -/
theorem fla_marked_inter_len {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (hsum : primePowSum ℓ ≤ n)
    (A : NFA α (Fin n)) (hstart : A.start = {⟨0, hn⟩}) (hacc : A.accept = {⟨0, hn⟩}) :
    ∃ M : ForgettingLA (Option α) (Fin (n + 1)),
      ((∀ q a, (A.step q a).Subsingleton) → M.IsDeterministic) ∧
      ∀ w : List α,
        (w.map some ++ [none]) ∈ M.accepts ↔ w ∈ A.accepts ∧ ℓ ∣ w.length := by
  classical
  let ds := primePowerList ℓ
  let r := ds.length
  have hr_eq : r = ℓ.primeFactors.card := primePowerList_length ℓ
  have hsum_eq : ds.sum = primePowSum ℓ := primePowerList_sum ℓ
  have hds_gt1 : ∀ i : Fin r, 1 < ds[i.val] := fun i =>
    primePowerList_gt_one (List.getElem_mem i.isLt)
  have hds_pos : ∀ i : Fin r, 0 < ds[i.val] := fun i => lt_trans Nat.zero_lt_one (hds_gt1 i)
  let nextMod (i : Fin r) (j : Fin ds[i.val]) : Fin ds[i.val] :=
    ⟨(j.val + 1) % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩
  let zeroFin (i : Fin r) : Fin ds[i.val] := ⟨0, hds_pos i⟩
  by_cases hr0 : r = 0
  · have hℓ1 : ℓ = 1 := by
      have hpf : ℓ.primeFactors = ∅ := Finset.card_eq_zero.mp (hr_eq.symm.trans hr0)
      have hprod := Nat.prod_factorization_pow_eq_self hℓ.ne'
      rw [Nat.prod_factorization_eq_prod_primeFactors, hpf, Finset.prod_empty] at hprod
      exact hprod.symm
    let M : ForgettingLA (Option α) (Fin (n + 1)) :=
      { start := ⟨0, by omega⟩
        accept := {⟨n, by omega⟩}
        δ := fun q sym => match sym with
          | .input (some a) =>
            if hq : q.val < n then
              { p | ∃ q' ∈ A.step ⟨q.val, hq⟩ a, p = (⟨q'.val, by omega⟩, .right) }
            else ∅
          | .input none => if q.val = 0 then { (⟨n, by omega⟩, .right) } else ∅
          | .rend => if q.val = n then { (⟨n, by omega⟩, .right) } else ∅
          | .lend => ∅
          | .forgot => ∅ }
    have hdet : (∀ q a, (A.step q a).Subsingleton) → M.IsDeterministic := by
      intro hAdet
      rw [ForgettingLA.isDeterministic_iff]
      intro q sym
      cases sym with
      | input o =>
        cases o with
        | none =>
          dsimp only [M]; split_ifs
          · exact Set.subsingleton_singleton
          · exact Set.subsingleton_empty
        | some a =>
          dsimp only [M]; split_ifs with hq
          · rintro p₁ ⟨q₁, h1, rfl⟩ p₂ ⟨q₂, h2, rfl⟩
            rw [hAdet ⟨q.val, hq⟩ a h1 h2]
          · exact Set.subsingleton_empty
      | rend =>
        dsimp only [M]; split_ifs
        · exact Set.subsingleton_singleton
        · exact Set.subsingleton_empty
      | lend => exact Set.subsingleton_empty
      | forgot => exact Set.subsingleton_empty
    refine ⟨M, hdet, ?_⟩
    intro w
    set u : List (Option α) := w.map some ++ [none]
    have hu_len : u.length = w.length + 1 := by simp [u]
    have hu_get_lt : ∀ {j : ℕ} (hj : j < w.length),
        u[j]'(by omega) = some (w[j]'hj) := by
      intro j hj
      dsimp only [u]
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]
    have hu_get_end : u[w.length]'(by omega) = none := by
      simp [u]
    rw [ForgettingLA.mem_accepts, NFA.mem_accepts, hacc]
    simp only [hℓ1, one_dvd, and_true, Set.mem_singleton_iff, exists_eq_left]
    have hfirst_inv : ∀ (T : ℕ) (run : M.Run u T),
        run.cfg 0 = M.initCfg u →
        (∀ s : Fin T, (run.cfg s.castSucc).pos ≤ w.length) →
        ∀ t (ht : t ≤ T), t ≤ w.length ∧
          ∃ q : Fin n,
            run.cfg ⟨t, Nat.lt_succ_of_le ht⟩ = ⟨⟨q.val, by omega⟩, t + 1, frozenTape u t⟩ ∧
            q ∈ A.eval (w.take t) := by
      intro T run h0 hstay t
      induction t with
      | zero =>
        intro _
        refine ⟨Nat.zero_le _, ⟨0, hn⟩, ?_, ?_⟩
        · rw [show run.cfg ⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ = M.initCfg u from h0]
          exact FConfig.ext (ForgettingLA.initCfg_state M u) (ForgettingLA.initCfg_pos M u)
            ((ForgettingLA.initCfg_tape M u).trans (initTape_eq_frozenTape_zero u))
        · simp [NFA.eval, hstart]
      | succ t iht =>
        intro ht
        obtain ⟨htw, q, hcfg_t, hq_eval⟩ := iht (by omega)
        have hpos_le : (run.cfg (⟨t, by omega⟩ : Fin T).castSucc).pos ≤ w.length :=
          hstay ⟨t, by omega⟩
        change (run.cfg ⟨t, by omega⟩).pos ≤ w.length at hpos_le
        rw [hcfg_t] at hpos_le; dsimp only at hpos_le
        obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp (run.step_valid ⟨t, by omega⟩)
        rw [ForgettingLA.stepDir_iff] at hsd
        obtain ⟨-, hδ, hmv, hupd⟩ := hsd
        have hcfg_cast : run.cfg (⟨t, by omega⟩ : Fin T).castSucc =
            ⟨⟨q.val, by omega⟩, t + 1, frozenTape u t⟩ := hcfg_t
        rw [hcfg_cast] at hδ hmv hupd; dsimp only at hδ hmv hupd
        rw [frozenTape_of_gt u (by omega) (by omega)] at hδ
        have hidx : t + 1 - 1 = t := by omega
        have hsym_eq : u[t + 1 - 1]'(by omega) = some (w[t]'(by omega)) := by
          simpa [hidx] using hu_get_lt (by omega : t < w.length)
        rw [hsym_eq] at hδ
        dsimp only [M] at hδ; rw [dite_eq_left q.isLt] at hδ
        obtain ⟨q', hq'_step, heq⟩ := hδ
        have hst_eq : (run.cfg (⟨t, by omega⟩ : Fin T).succ).state = ⟨q'.val, by omega⟩ :=
          (Prod.mk.inj heq).1
        have hd_eq : d = .right := (Prod.mk.inj heq).2
        subst hd_eq; dsimp only at hmv
        rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ u (by omega)] at hupd
        refine ⟨hpos_le, q', FConfig.ext hst_eq hmv hupd, ?_⟩
        have htake : w.take (t + 1) = w.take t ++ [w[t]'(by omega)] :=
          List.take_succ_eq_append_getElem hpos_le
        have hstep_app : A.eval (w.take t ++ [w[t]'(by omega)]) =
            A.stepSet (A.eval (w.take t)) (w[t]'(by omega)) := by
          rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl
        rw [htake, hstep_app, NFA.mem_stepSet]
        exact ⟨q, hq_eval, hq'_step⟩
    constructor
    · rintro ⟨c, hreach, hacc_c⟩
      obtain ⟨T, run, hr0, hrlast⟩ := ForgettingLA.reaches_iff_exists_run.mp hreach
      have hacc_pos : c.pos = u.length + 2 := (ForgettingLA.isAccepting_iff.mp hacc_c).1
      have hstart_pos : (run.cfg 0).pos ≤ w.length + 1 := by
        rw [hr0, ForgettingLA.initCfg_pos]; omega
      have hend_pos : w.length + 1 ≤ (run.cfg (Fin.last T)).pos := by
        rw [hrlast, hacc_pos]; omega
      obtain ⟨t₀, ht₀_pos, ht₀_stay⟩ := run.exists_first_reach hstart_pos hend_pos
      let r_pref : M.Run u t₀.val :=
        ⟨fun i => run.cfg ⟨i.val, by omega⟩, fun s => run.step_valid ⟨s.val, by omega⟩⟩
      obtain ⟨_, q, hcfg0, hq_eval⟩ := hfirst_inv t₀.val r_pref hr0
        (fun s => ht₀_stay ⟨s.val, by omega⟩ s.isLt) t₀.val le_rfl
      have hcfg0' : run.cfg t₀ = ⟨⟨q.val, by omega⟩, t₀.val + 1, frozenTape u t₀.val⟩ := hcfg0
      have ht0_eq : t₀.val = w.length := by
        have := congrArg FConfig.pos hcfg0'; dsimp only at this; rw [ht₀_pos] at this; omega
      have hlt_T : t₀.val < T := by
        by_contra hge
        have hlast_eq : t₀ = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
        rw [hlast_eq, hrlast, hacc_pos] at ht₀_pos; omega
      obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp (run.step_valid ⟨t₀.val, hlt_T⟩)
      rw [ForgettingLA.stepDir_iff] at hsd
      have hδ := hsd.2.1
      have hcast : run.cfg (⟨t₀.val, hlt_T⟩ : Fin T).castSucc =
          ⟨⟨q.val, by omega⟩, w.length + 1, frozenTape u w.length⟩ := by
        change run.cfg t₀ = _; rw [hcfg0', ht0_eq]
      rw [hcast] at hδ; dsimp only at hδ
      rw [frozenTape_of_gt u (by omega) (by omega)] at hδ
      have hsym_end : u[w.length + 1 - 1]'(by omega) = none := by simpa using hu_get_end
      rw [hsym_end] at hδ
      dsimp only [M] at hδ; split_ifs at hδ with hq0
      · have hq_eq : q = ⟨0, hn⟩ := Fin.ext hq0
        rw [ht0_eq, List.take_length, hq_eq] at hq_eval
        exact hq_eval
      · exact hδ.elim
    · intro hmem
      have hA_eval : ⟨0, hn⟩ ∈ A.eval (w.take w.length) := by simpa [NFA.eval] using hmem
      obtain ⟨seq, h0, hlast, hvalid⟩ :=
        (nfa_eval_eq_of_singleton_start hn hstart w w.length le_rfl ⟨0, hn⟩).mp hA_eval
      have hreach_k : ∀ j (hj : j ≤ w.length),
          M.Reaches u (M.initCfg u)
            ⟨⟨(seq ⟨j, by omega⟩).val, by omega⟩, j + 1, frozenTape u j⟩ := by
        intro j
        induction j with
        | zero =>
          intro _
          have hinit_eq : (⟨⟨(seq ⟨0, by omega⟩).val, by omega⟩, 0 + 1, frozenTape u 0⟩ :
              FConfig (Option α) (Fin (n + 1))) = M.initCfg u :=
            FConfig.ext
              (by rw [ForgettingLA.initCfg_state]
                  exact Fin.ext (by dsimp only; exact congrArg Fin.val h0))
              (ForgettingLA.initCfg_pos M u).symm
              ((initTape_eq_frozenTape_zero u).symm.trans (ForgettingLA.initCfg_tape M u).symm)
          rw [hinit_eq]
        | succ j ihj =>
          intro hj
          refine .tail (ihj (by omega)) (ForgettingLA.step_iff.mpr
            ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
          · dsimp only; rw [frozenTape_of_gt u (by omega) (by omega)]
            have hsym_eq : u[j + 1 - 1]'(by omega) = some (w[j]'(by omega)) := by
              simpa using hu_get_lt (by omega : j < w.length)
            rw [hsym_eq]; dsimp only [M]; rw [dite_eq_left (seq ⟨j, by omega⟩).isLt]
            exact ⟨seq ⟨j + 1, by omega⟩, hvalid ⟨j, by omega⟩, rfl⟩
          · dsimp only
            rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ u (by omega)]
      have h0_reach : M.Reaches u (M.initCfg u)
          ⟨⟨0, by omega⟩, w.length + 1, frozenTape u w.length⟩ := by
        have hlast' : seq ⟨w.length, by omega⟩ = ⟨0, hn⟩ := hlast
        have hcfg_eq : (⟨⟨(seq ⟨w.length, by omega⟩).val, by omega⟩, w.length + 1,
            frozenTape u w.length⟩ : FConfig (Option α) (Fin (n + 1))) =
            ⟨⟨0, by omega⟩, w.length + 1, frozenTape u w.length⟩ :=
          FConfig.ext (Fin.ext (by dsimp only; exact congrArg Fin.val hlast')) rfl rfl
        rw [← hcfg_eq]; exact hreach_k w.length le_rfl
      have hstep_mark : M.Step u ⟨⟨0, by omega⟩, w.length + 1, frozenTape u w.length⟩
          ⟨⟨n, by omega⟩, w.length + 2, frozenTape u (w.length + 1)⟩ := by
        rw [ForgettingLA.step_iff]
        refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
        · dsimp only; rw [frozenTape_of_gt u (by omega) (by omega)]
          have hsym_end : u[w.length + 1 - 1]'(by omega) = none := by simpa using hu_get_end
          rw [hsym_end]; simp [M]
        · dsimp only
          rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ u (by omega)]
      have hstep_acc : M.Step u ⟨⟨n, by omega⟩, w.length + 2, frozenTape u (w.length + 1)⟩
          ⟨⟨n, by omega⟩, w.length + 3, frozenTape u (w.length + 1)⟩ := by
        rw [ForgettingLA.step_iff]
        refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩
        · dsimp only; rw [frozenTape_rend u (w.length + 1) (by omega)]; simp [M]
        · dsimp only
          rw [ite_eq_right (by omega : ¬ (1 ≤ w.length + 2 ∧ w.length + 2 ≤ u.length))]
      exact ⟨⟨⟨n, by omega⟩, w.length + 3, frozenTape u (w.length + 1)⟩,
        (h0_reach.tail hstep_mark).tail hstep_acc,
        ForgettingLA.isAccepting_iff.mpr ⟨by dsimp only; omega, rfl⟩⟩
  -- Main case: `0 < r`
  have hr_pos : 0 < r := by omega
  have hcard_tail : Fintype.card (SweepTailState ds) ≤ Fintype.card (Fin (n + 1)) := by
    rw [card_sweepTailState, Fintype.card_fin, hsum_eq]
    have : r % 2 ≤ 1 := by omega
    omega
  let encFun : SweepTailState ds ↪ Fin (n + 1) := embeddingOfCardLe hcard_tail
  let initRL : SweepTailState ds := .inl ⟨⟨0, hr_pos⟩, zeroFin ⟨0, hr_pos⟩⟩
  let targetRem (i : Fin r) : ℕ := if i.val = 0 then 0 else 1
  let tailDelta (z : SweepTailState ds) (sym : WorkSym (Option α)) :
      Set (SweepTailState ds × Dir) :=
    match z, sym with
    | .inl ⟨i, j⟩, .forgot =>
      if i.val % 2 = 0 then { (.inl ⟨i, nextMod i j⟩, .left) }
      else { (.inl ⟨i, nextMod i j⟩, .right) }
    | .inl ⟨i, j⟩, .lend =>
      if hcond : i.val % 2 = 0 ∧ j.val = targetRem i then
        if hnext : i.val + 1 < r then
          { (.inl ⟨⟨i.val + 1, hnext⟩, zeroFin ⟨i.val + 1, hnext⟩⟩, .right) }
        else
          { (.inr ⟨0, by have := i.isLt; have := hcond.1; omega⟩, .right) }
      else ∅
    | .inl ⟨i, j⟩, .rend =>
      if i.val % 2 = 1 ∧ j.val = targetRem i then
        if hnext : i.val + 1 < r then
          { (.inl ⟨⟨i.val + 1, hnext⟩, zeroFin ⟨i.val + 1, hnext⟩⟩, .left) }
        else
          { (.inl ⟨i, j⟩, .right) }
      else ∅
    | .inr k, .forgot => { (.inr k, .right) }
    | .inr k, .rend => { (.inr k, .right) }
    | _, _ => ∅
  let M : ForgettingLA (Option α) (Fin (n + 1)) :=
    { start := ⟨0, by omega⟩
      accept := { q | ∃ z, encFun z = q ∧
        match z with
        | .inl ⟨i, j⟩ => i.val + 1 = r ∧ i.val % 2 = 1 ∧ j.val = targetRem i
        | .inr _ => True }
      δ := fun q sym => match sym with
        | .input (some a) =>
          if hq : q.val < n then
            { p | ∃ q' ∈ A.step ⟨q.val, hq⟩ a, p = (⟨q'.val, by omega⟩, .right) }
          else ∅
        | .input none => if q.val = 0 then { (encFun initRL, .left) } else ∅
        | .forgot =>
          { p | ∃ z z' d, encFun z = q ∧ (z', d) ∈ tailDelta z .forgot ∧ p = (encFun z', d) }
        | .lend =>
          { p | ∃ z z' d, encFun z = q ∧ (z', d) ∈ tailDelta z .lend ∧ p = (encFun z', d) }
        | .rend =>
          { p | ∃ z z' d, encFun z = q ∧ (z', d) ∈ tailDelta z .rend ∧ p = (encFun z', d) } }
  have htailDelta_sub : ∀ z sym, (tailDelta z sym).Subsingleton := by
    intro z sym
    cases z with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      cases sym <;> dsimp only [tailDelta] <;> (try split_ifs) <;>
        first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | inr k =>
      cases sym <;> dsimp only [tailDelta] <;>
        first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
  have hdet_noninput : ∀ q sym, sym = .forgot ∨ sym = .lend ∨ sym = .rend →
      (M.δ q sym).Subsingleton := by
    intro q sym hsym
    rcases hsym with rfl | rfl | rfl
    · rintro p₁ ⟨z₁, z₁', d₁, hz1, ht1, rfl⟩ p₂ ⟨z₂, z₂', d₂, hz2, ht2, rfl⟩
      have hz : z₁ = z₂ := encFun.injective (hz1.trans hz2.symm)
      subst hz
      have h := htailDelta_sub z₁ .forgot ht1 ht2
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
    · rintro p₁ ⟨z₁, z₁', d₁, hz1, ht1, rfl⟩ p₂ ⟨z₂, z₂', d₂, hz2, ht2, rfl⟩
      have hz : z₁ = z₂ := encFun.injective (hz1.trans hz2.symm)
      subst hz
      have h := htailDelta_sub z₁ .lend ht1 ht2
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
    · rintro p₁ ⟨z₁, z₁', d₁, hz1, ht1, rfl⟩ p₂ ⟨z₂, z₂', d₂, hz2, ht2, rfl⟩
      have hz : z₁ = z₂ := encFun.injective (hz1.trans hz2.symm)
      subst hz
      have h := htailDelta_sub z₁ .rend ht1 ht2
      rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  have hdet_imp : (∀ q a, (A.step q a).Subsingleton) → M.IsDeterministic := by
    intro hAdet
    rw [ForgettingLA.isDeterministic_iff]
    intro q sym
    cases sym with
    | input o =>
      cases o with
      | none =>
        dsimp only [M]; split_ifs
        · exact Set.subsingleton_singleton
        · exact Set.subsingleton_empty
      | some a =>
        dsimp only [M]; split_ifs with hq
        · rintro p₁ ⟨q₁, h1, rfl⟩ p₂ ⟨q₂, h2, rfl⟩
          rw [hAdet ⟨q.val, hq⟩ a h1 h2]
        · exact Set.subsingleton_empty
    | forgot => exact hdet_noninput q .forgot (Or.inl rfl)
    | lend => exact hdet_noninput q .lend (Or.inr (Or.inl rfl))
    | rend => exact hdet_noninput q .rend (Or.inr (Or.inr rfl))
  have hstay_frozen : ∀ {u : List (Option α)} {c₁ c₂ : FConfig (Option α) (Fin (n + 1))},
      c₁.tape = frozenTape u u.length → M.Reaches u c₁ c₂ → c₂.tape = frozenTape u u.length := by
    intro u c₁ c₂ htp h12
    induction h12 with
    | refl => exact htp
    | @tail a b _ hst ih =>
      obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp hst
      rw [ForgettingLA.stepDir_iff] at hsd
      rw [hsd.2.2.2, ih]
      split_ifs with h1
      · exact frozenTape_update_of_le u h1.1 h1.2 h1.2
      · rfl
  have hdet_step_frozen : ∀ {u : List (Option α)} {c c₁ c₂ : FConfig (Option α) (Fin (n + 1))},
      c.tape = frozenTape u u.length → M.Step u c c₁ → M.Step u c c₂ → c₁ = c₂ := by
    intro u c c₁ c₂ htp h1 h2
    obtain ⟨d₁, hsd1⟩ := ForgettingLA.step_iff.mp h1
    obtain ⟨d₂, hsd2⟩ := ForgettingLA.step_iff.mp h2
    rw [ForgettingLA.stepDir_iff] at hsd1 hsd2
    obtain ⟨-, hδ₁, hmv₁, hupd₁⟩ := hsd1
    obtain ⟨-, hδ₂, hmv₂, hupd₂⟩ := hsd2
    have hsub : (M.δ c.state (c.tape c.pos)).Subsingleton := by
      rw [htp]
      by_cases h0 : c.pos = 0
      · rw [h0, frozenTape_zero_pos]; exact hdet_noninput _ _ (Or.inr (Or.inl rfl))
      · by_cases hle : c.pos ≤ u.length
        · rw [frozenTape_of_le u (by omega) hle hle]; exact hdet_noninput _ _ (Or.inl rfl)
        · rw [frozenTape_rend u u.length (by omega)]; exact hdet_noninput _ _ (Or.inr (Or.inr rfl))
    have heq := hsub hδ₁ hδ₂
    have hst := (Prod.mk.inj heq).1
    have hd := (Prod.mk.inj heq).2
    subst hd
    have hpos : c₁.pos = c₂.pos := by cases d₁ <;> dsimp only at hmv₁ hmv₂ <;> omega
    exact FConfig.ext hst hpos (hupd₁.trans hupd₂.symm)
  have hdet_reaches_accept_iff :
      ∀ {u : List (Option α)} {c₁ c₂ : FConfig (Option α) (Fin (n + 1))},
      c₁.tape = frozenTape u u.length → M.Reaches u c₁ c₂ → c₂.pos ≤ u.length + 1 →
      ((∃ c, M.Reaches u c₁ c ∧ M.IsAccepting u c) ↔
        (∃ c, M.Reaches u c₂ c ∧ M.IsAccepting u c)) := by
    intro u c₁ c₂ htp1 h12 hp2
    constructor
    · rintro ⟨c, h1c, hacc_c⟩
      have hacc_pos : c.pos = u.length + 2 := (ForgettingLA.isAccepting_iff.mp hacc_c).1
      suffices h : ∀ a b, M.Reaches u a b → a.tape = frozenTape u u.length →
          M.Reaches u a c → b.pos ≤ u.length + 1 → M.Reaches u b c from
        ⟨c, h c₁ c₂ h12 htp1 h1c hp2, hacc_c⟩
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ hac _; exact hac
      | @head a a' hstep hrest ih =>
        intro htpa hac hb_le
        rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨a_mid, hstep', hrest'⟩
        · obtain ⟨_, hsd⟩ := ForgettingLA.step_iff.mp hstep
          rw [ForgettingLA.stepDir_iff] at hsd; omega
        · have heq := hdet_step_frozen htpa hstep hstep'
          subst heq
          exact ih (hstay_frozen htpa (Relation.ReflTransGen.single hstep)) hrest' hb_le
    · rintro ⟨c, h2c, hacc_c⟩; exact ⟨c, h12.trans h2c, hacc_c⟩
  have hrl_sweep : ∀ (u : List (Option α)) (i : Fin r) (hev : i.val % 2 = 0)
      (m : ℕ) (hm : m ≤ u.length) (k : ℕ) (hk : k ≤ m),
      M.Reaches u ⟨encFun (.inl ⟨i, zeroFin i⟩), m, frozenTape u u.length⟩
        ⟨encFun (.inl ⟨i, ⟨k % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩⟩),
          m - k, frozenTape u u.length⟩ := by
    intro u i hev m hm k
    induction k with
    | zero => intro _; simpa [zeroFin] using Relation.ReflTransGen.refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (ForgettingLA.step_iff.mpr ⟨.left, ForgettingLA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩)
      · dsimp only; rw [frozenTape_of_le u (by omega) (by omega) (by omega)]
        refine ⟨_, _, .left, rfl, ?_, rfl⟩
        dsimp only [tailDelta]; rw [ite_eq_left hev, Set.mem_singleton_iff]
        refine Prod.ext (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_))) rfl
        apply Fin.ext; simp [nextMod, Nat.add_mod]
      · dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩,
          frozenTape_update_of_le u (by omega) (by omega) (by omega)]
  have hlr_sweep : ∀ (u : List (Option α)) (i : Fin r) (hodd : i.val % 2 = 1)
      (k : ℕ) (hk : k ≤ u.length),
      M.Reaches u ⟨encFun (.inl ⟨i, zeroFin i⟩), 1, frozenTape u u.length⟩
        ⟨encFun (.inl ⟨i, ⟨k % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩⟩),
          k + 1, frozenTape u u.length⟩ := by
    intro u i hodd k
    induction k with
    | zero => intro _; simpa [zeroFin] using Relation.ReflTransGen.refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (ForgettingLA.step_iff.mpr ⟨.right, ForgettingLA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
      · dsimp only; rw [frozenTape_of_le u (by omega) (by omega) (by omega)]
        refine ⟨_, _, .right, rfl, ?_, rfl⟩
        dsimp only [tailDelta]
        rw [ite_eq_right (by omega : ¬ i.val % 2 = 0), Set.mem_singleton_iff]
        refine Prod.ext (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_))) rfl
        apply Fin.ext; simp [nextMod, Nat.add_mod]
      · dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩,
          frozenTape_update_of_le u (by omega) (by omega) (by omega)]
  have hextra_sweep : ∀ (u : List (Option α)) (k : Fin (r % 2)) (m : ℕ) (hm : m ≤ u.length),
      M.Reaches u ⟨encFun (.inr k), 1, frozenTape u u.length⟩
        ⟨encFun (.inr k), m + 1, frozenTape u u.length⟩ := by
    intro u k m
    induction m with
    | zero => intro _; exact .refl
    | succ m ihm =>
      intro hm
      refine .tail (ihm (by omega)) (ForgettingLA.step_iff.mpr ⟨.right, ForgettingLA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
      · dsimp only; rw [frozenTape_of_le u (by omega) (by omega) (by omega)]
        exact ⟨.inr k, .inr k, .right, rfl, rfl, rfl⟩
      · dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩,
          frozenTape_update_of_le u (by omega) (by omega) (by omega)]
  have hcheck_dvd : ∀ (wlen : ℕ) (i : Fin r),
      (if i.val = 0 then wlen else wlen + 1) % ds[i.val] = targetRem i ↔ ds[i.val] ∣ wlen := by
    intro wlen i
    by_cases hi0 : i.val = 0
    · simp only [targetRem, hi0, ↓reduceIte]
      exact Nat.dvd_iff_mod_eq_zero.symm
    · simp only [targetRem, hi0, ↓reduceIte]
      exact mod_succ_eq_one_iff_dvd (hds_gt1 i)
  have htail_iff : ∀ (u : List (Option α)) (wlen : ℕ) (hlen : u.length = wlen + 1)
      (i : ℕ) (hi : i < r),
      (∃ c, M.Reaches u
        ⟨encFun (.inl ⟨⟨i, hi⟩, zeroFin ⟨i, hi⟩⟩),
          if i % 2 = 0 then (if i = 0 then wlen else u.length) else 1,
          frozenTape u u.length⟩ c ∧
        M.IsAccepting u c) ↔
      ∀ k : Fin r, i ≤ k.val → ds[k.val] ∣ wlen := by
    intro u wlen hlen i hi
    suffices hdesc : ∀ (d i : ℕ) (hi : i < r), r - 1 - i = d →
        ((∃ c, M.Reaches u
          ⟨encFun (.inl ⟨⟨i, hi⟩, zeroFin ⟨i, hi⟩⟩),
            if i % 2 = 0 then (if i = 0 then wlen else u.length) else 1,
            frozenTape u u.length⟩ c ∧
          M.IsAccepting u c) ↔
        ∀ k : Fin r, i ≤ k.val → ds[k.val] ∣ wlen) from
      hdesc (r - 1 - i) i hi rfl
    intro d
    induction d with
    | zero =>
      intro i hi hlast_i
      rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
      · rw [ite_eq_left hev]
        set m := if i = 0 then wlen else u.length
        have hm_le : m ≤ u.length := by dsimp only [m]; split_ifs <;> omega
        have hm_eq : m = if i = 0 then wlen else wlen + 1 := by
          dsimp only [m]; split_ifs <;> omega
        have hsw := hrl_sweep u ⟨i, hi⟩ hev m hm_le m le_rfl
        rw [Nat.sub_self] at hsw
        rw [hdet_reaches_accept_iff rfl hsw (Nat.zero_le _)]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, _⟩
          · have := (ForgettingLA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := ForgettingLA.step_iff.mp hstep
            rw [ForgettingLA.stepDir_iff] at hsd; dsimp only at hsd
            have hδ := hsd.2.1; rw [frozenTape_zero_pos] at hδ
            obtain ⟨z₀, z', d'', hz0, ht, -⟩ := hδ
            rw [encFun.injective hz0] at ht
            dsimp only [tailDelta] at ht
            split_ifs at ht with hcond hnext
            · omega
            · intro k hk
              have hkeq : k.val = i := by omega
              have hds_eq : ds[k.val] = ds[i] := by simp [hkeq]
              rw [hds_eq]
              exact (hcheck_dvd wlen ⟨i, hi⟩).mp (by simpa [hm_eq] using hcond.2)
            · exact ht.elim
        · intro hall
          have hmod_eq : m % ds[i] = targetRem ⟨i, hi⟩ := by
            rw [hm_eq]; exact (hcheck_dvd wlen ⟨i, hi⟩).mpr (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step u
              ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨m % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                0, frozenTape u u.length⟩
              ⟨encFun (.inr ⟨0, by omega⟩), 1, frozenTape u u.length⟩ := by
            rw [ForgettingLA.step_iff]
            refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl, ?_⟩⟩
            · dsimp only; rw [frozenTape_zero_pos]
              refine ⟨_, _, .right, rfl, ?_, rfl⟩
              dsimp only [tailDelta]
              have hcond : i % 2 = 0 ∧ m % ds[i] = targetRem ⟨i, hi⟩ := ⟨hev, hmod_eq⟩
              have hnot : ¬ i + 1 < r := by omega
              simp [hcond, hnot]
            · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ u.length))]
          have hsw2 := hextra_sweep u ⟨0, by omega⟩ u.length le_rfl
          have hstep2 : M.Step u ⟨encFun (.inr ⟨0, by omega⟩), u.length + 1, frozenTape u u.length⟩
              ⟨encFun (.inr ⟨0, by omega⟩), u.length + 2, frozenTape u u.length⟩ := by
            rw [ForgettingLA.step_iff]
            refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl, ?_⟩⟩
            · dsimp only; rw [frozenTape_rend u u.length (by omega)]
              exact ⟨_, _, .right, rfl, rfl, rfl⟩
            · dsimp only
              rw [ite_eq_right (by omega : ¬ (1 ≤ u.length + 1 ∧ u.length + 1 ≤ u.length))]
          exact ⟨_, (Relation.ReflTransGen.single hstep1).trans
            (hsw2.trans (Relation.ReflTransGen.single hstep2)),
            ForgettingLA.isAccepting_iff.mpr ⟨rfl, ⟨.inr ⟨0, by omega⟩, rfl, trivial⟩⟩⟩
      · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]
        have hi_ne0 : i ≠ 0 := by omega
        have hsw := hlr_sweep u ⟨i, hi⟩ hodd u.length le_rfl
        rw [hdet_reaches_accept_iff rfl hsw le_rfl]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, _⟩
          · have := (ForgettingLA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := ForgettingLA.step_iff.mp hstep
            rw [ForgettingLA.stepDir_iff] at hsd; dsimp only at hsd
            have hδ := hsd.2.1; rw [frozenTape_rend u u.length (by omega)] at hδ
            obtain ⟨z₀, z', d'', hz0, ht, -⟩ := hδ
            rw [encFun.injective hz0] at ht
            dsimp only [tailDelta] at ht
            split_ifs at ht with hcond hnext
            · omega
            · intro k hk
              have hkeq : k.val = i := by omega
              have hds_eq : ds[k.val] = ds[i] := by simp [hkeq]
              rw [hds_eq]
              exact (hcheck_dvd wlen ⟨i, hi⟩).mp (by simpa [hi_ne0, hlen] using hcond.2)
            · exact ht.elim
        · intro hall
          have hmod_eq : u.length % ds[i] = targetRem ⟨i, hi⟩ := by
            rw [hlen]; simpa [hi_ne0] using (hcheck_dvd wlen ⟨i, hi⟩).mpr (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step u
              ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨u.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                u.length + 1, frozenTape u u.length⟩
              ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨u.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                u.length + 2, frozenTape u u.length⟩ := by
            rw [ForgettingLA.step_iff]
            refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl, ?_⟩⟩
            · dsimp only; rw [frozenTape_rend u u.length (by omega)]
              refine ⟨_, _, .right, rfl, ?_, rfl⟩
              dsimp only [tailDelta]
              have hcond : i % 2 = 1 ∧ u.length % ds[i] = targetRem ⟨i, hi⟩ := ⟨hodd, hmod_eq⟩
              have hnot : ¬ i + 1 < r := by omega
              simp [hcond, hnot]
            · dsimp only
              rw [ite_eq_right (by omega : ¬ (1 ≤ u.length + 1 ∧ u.length + 1 ≤ u.length))]
          exact ⟨_, Relation.ReflTransGen.single hstep1,
            ForgettingLA.isAccepting_iff.mpr ⟨rfl, ⟨_, rfl, ⟨by dsimp only; omega, hodd, hmod_eq⟩⟩⟩⟩
    | succ d ih =>
      intro i hi hdist
      have hi_lt : i + 1 < r := by omega
      have hih := ih (i + 1) hi_lt (by omega)
      rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
      · rw [ite_eq_left hev]
        set m := if i = 0 then wlen else u.length
        have hm_le : m ≤ u.length := by dsimp only [m]; split_ifs <;> omega
        have hm_eq : m = if i = 0 then wlen else wlen + 1 := by
          dsimp only [m]; split_ifs <;> omega
        have hsw := hrl_sweep u ⟨i, hi⟩ hev m hm_le m le_rfl
        rw [Nat.sub_self] at hsw
        rw [hdet_reaches_accept_iff rfl hsw (Nat.zero_le _)]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
          · have := (ForgettingLA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := ForgettingLA.step_iff.mp hstep
            rw [ForgettingLA.stepDir_iff] at hsd; dsimp only at hsd
            obtain ⟨-, hδ, hmv, hupd⟩ := hsd
            rw [frozenTape_zero_pos] at hδ
            obtain ⟨z₀, z', d'', hz0, ht, hp⟩ := hδ
            rw [encFun.injective hz0] at ht
            dsimp only [tailDelta] at ht
            split_ifs at ht with hcond
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
              have hmid_s : c_mid.state =
                  encFun (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩) := by
                rw [(Prod.mk.inj hp).1, ht.1]
              have hd_r : d' = .right := by rw [(Prod.mk.inj hp).2, ht.2]
              subst hd_r
              have hmid_eq : c_mid =
                  ⟨encFun (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩),
                    1, frozenTape u u.length⟩ :=
                FConfig.ext hmid_s (by dsimp only at hmv; omega)
                  (by rw [hupd, ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ u.length))])
              rw [hmid_eq] at hrest
              have hrest_all := hih.mp (by
                rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)]
                exact ⟨c, hrest, hacc_c⟩)
              intro k hk
              by_cases hki : k.val = i
              · have hds_eq : ds[k.val] = ds[i] := by simp [hki]
                rw [hds_eq]
                exact (hcheck_dvd wlen ⟨i, hi⟩).mp (by simpa [hm_eq] using hcond.2)
              · exact hrest_all k (by omega)
            · exact ht.elim
        · intro hall
          have hmod_eq : m % ds[i] = targetRem ⟨i, hi⟩ := by
            rw [hm_eq]; exact (hcheck_dvd wlen ⟨i, hi⟩).mpr (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step u
              ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨m % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                0, frozenTape u u.length⟩
              ⟨encFun (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩),
                1, frozenTape u u.length⟩ := by
            rw [ForgettingLA.step_iff]
            refine ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl, ?_⟩⟩
            · dsimp only; rw [frozenTape_zero_pos]; refine ⟨_, _, .right, rfl, ?_, rfl⟩
              dsimp only [tailDelta]; simp [hev, hmod_eq, hi_lt]
            · dsimp only; rw [ite_eq_right (by omega : ¬ (1 ≤ 0 ∧ 0 ≤ u.length))]
          obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun k hk => hall k (by omega))
          rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)] at hrc
          exact ⟨c, (Relation.ReflTransGen.single hstep1).trans hrc, hacc_c⟩
      · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]
        have hi_ne0 : i ≠ 0 := by omega
        have hi1_ne0 : i + 1 ≠ 0 := by omega
        have hsw := hlr_sweep u ⟨i, hi⟩ hodd u.length le_rfl
        rw [hdet_reaches_accept_iff rfl hsw le_rfl]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
          · have := (ForgettingLA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · obtain ⟨d', hsd⟩ := ForgettingLA.step_iff.mp hstep
            rw [ForgettingLA.stepDir_iff] at hsd; dsimp only at hsd
            obtain ⟨-, hδ, hmv, hupd⟩ := hsd
            rw [frozenTape_rend u u.length (by omega)] at hδ
            obtain ⟨z₀, z', d'', hz0, ht, hp⟩ := hδ
            rw [encFun.injective hz0] at ht
            dsimp only [tailDelta] at ht
            split_ifs at ht with hcond
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at ht
              have hmid_s : c_mid.state =
                  encFun (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩) := by
                rw [(Prod.mk.inj hp).1, ht.1]
              have hd_l : d' = .left := by rw [(Prod.mk.inj hp).2, ht.2]
              subst hd_l
              have hmid_eq : c_mid =
                  ⟨encFun (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩),
                    u.length, frozenTape u u.length⟩ :=
                FConfig.ext hmid_s (by dsimp only at hmv; dsimp only; omega)
                  (by rw [hupd, ite_eq_right
                    (by omega : ¬ (1 ≤ u.length + 1 ∧ u.length + 1 ≤ u.length))])
              rw [hmid_eq] at hrest
              have hrest_all := hih.mp (by
                rw [ite_eq_left (by omega : (i + 1) % 2 = 0), ite_eq_right hi1_ne0]
                exact ⟨c, hrest, hacc_c⟩)
              intro k hk
              by_cases hki : k.val = i
              · have hds_eq : ds[k.val] = ds[i] := by simp [hki]
                rw [hds_eq]
                exact (hcheck_dvd wlen ⟨i, hi⟩).mp (by simpa [hi_ne0, hlen] using hcond.2)
              · exact hrest_all k (by omega)
            · exact ht.elim
        · intro hall
          have hmod_eq : u.length % ds[i] = targetRem ⟨i, hi⟩ := by
            rw [hlen]; simpa [hi_ne0] using (hcheck_dvd wlen ⟨i, hi⟩).mpr (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step u
              ⟨encFun (.inl ⟨⟨i, hi⟩, ⟨u.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                u.length + 1, frozenTape u u.length⟩
              ⟨encFun (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩),
                u.length, frozenTape u u.length⟩ := by
            rw [ForgettingLA.step_iff]
            refine ⟨.left, ForgettingLA.stepDir_iff.mpr
              ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩
            · dsimp only; rw [frozenTape_rend u u.length (by omega)]
              refine ⟨_, _, .left, rfl, ?_, rfl⟩
              dsimp only [tailDelta]; simp [hodd, hmod_eq, hi_lt]
            · dsimp only
              rw [ite_eq_right (by omega : ¬ (1 ≤ u.length + 1 ∧ u.length + 1 ≤ u.length))]
          obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun k hk => hall k (by omega))
          rw [ite_eq_left (by omega : (i + 1) % 2 = 0), ite_eq_right hi1_ne0] at hrc
          exact ⟨c, (Relation.ReflTransGen.single hstep1).trans hrc, hacc_c⟩
  refine ⟨M, hdet_imp, ?_⟩
  intro w
  set u : List (Option α) := w.map some ++ [none]
  have hu_len : u.length = w.length + 1 := by simp [u]
  have hu_get_lt : ∀ {j : ℕ} (hj : j < w.length),
      u[j]'(by omega) = some (w[j]'hj) := by
    intro j hj
    dsimp only [u]
    rw [List.getElem_append_left (by simp; omega), List.getElem_map]
  have hu_get_end : u[w.length]'(by omega) = none := by simp [u]
  have hfirst_inv : ∀ (T : ℕ) (run : M.Run u T),
      run.cfg 0 = M.initCfg u →
      (∀ s : Fin T, (run.cfg s.castSucc).pos ≤ w.length) →
      ∀ t (ht : t ≤ T), t ≤ w.length ∧
        ∃ q : Fin n,
          run.cfg ⟨t, Nat.lt_succ_of_le ht⟩ = ⟨⟨q.val, by omega⟩, t + 1, frozenTape u t⟩ ∧
          q ∈ A.eval (w.take t) := by
    intro T run h0 hstay t
    induction t with
    | zero =>
      intro _
      refine ⟨Nat.zero_le _, ⟨0, hn⟩, ?_, ?_⟩
      · rw [show run.cfg ⟨0, Nat.lt_succ_of_le (Nat.zero_le T)⟩ = M.initCfg u from h0]
        exact FConfig.ext (ForgettingLA.initCfg_state M u) (ForgettingLA.initCfg_pos M u)
          ((ForgettingLA.initCfg_tape M u).trans (initTape_eq_frozenTape_zero u))
      · simp [NFA.eval, hstart]
    | succ t iht =>
      intro ht
      obtain ⟨htw, q, hcfg_t, hq_eval⟩ := iht (by omega)
      have hpos_le : (run.cfg (⟨t, by omega⟩ : Fin T).castSucc).pos ≤ w.length :=
        hstay ⟨t, by omega⟩
      change (run.cfg ⟨t, by omega⟩).pos ≤ w.length at hpos_le
      rw [hcfg_t] at hpos_le; dsimp only at hpos_le
      obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp (run.step_valid ⟨t, by omega⟩)
      rw [ForgettingLA.stepDir_iff] at hsd
      obtain ⟨-, hδ, hmv, hupd⟩ := hsd
      have hcfg_cast : run.cfg (⟨t, by omega⟩ : Fin T).castSucc =
          ⟨⟨q.val, by omega⟩, t + 1, frozenTape u t⟩ := hcfg_t
      rw [hcfg_cast] at hδ hmv hupd; dsimp only at hδ hmv hupd
      rw [frozenTape_of_gt u (by omega) (by omega)] at hδ
      have hsym_eq : u[t + 1 - 1]'(by omega) = some (w[t]'(by omega)) := by
        simpa using hu_get_lt (by omega : t < w.length)
      rw [hsym_eq] at hδ
      dsimp only [M] at hδ; rw [dite_eq_left q.isLt] at hδ
      obtain ⟨q', hq'_step, heq⟩ := hδ
      have hst_eq : (run.cfg (⟨t, by omega⟩ : Fin T).succ).state = ⟨q'.val, by omega⟩ :=
        (Prod.mk.inj heq).1
      have hd_eq : d = .right := (Prod.mk.inj heq).2
      subst hd_eq; dsimp only at hmv
      rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ u (by omega)] at hupd
      refine ⟨hpos_le, q', FConfig.ext hst_eq hmv hupd, ?_⟩
      have htake : w.take (t + 1) = w.take t ++ [w[t]'(by omega)] :=
        List.take_succ_eq_append_getElem hpos_le
      have hstep_app : A.eval (w.take t ++ [w[t]'(by omega)]) =
          A.stepSet (A.eval (w.take t)) (w[t]'(by omega)) := by
        rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl
      rw [htake, hstep_app, NFA.mem_stepSet]
      exact ⟨q, hq_eval, hq'_step⟩
  rw [ForgettingLA.mem_accepts, NFA.mem_accepts, hacc, dvd_iff_forall_mem_primePowerList hℓ]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  have hmem_iff : (∀ d ∈ primePowerList ℓ, d ∣ w.length) ↔ ∀ k : Fin r, ds[k.val] ∣ w.length := by
    constructor
    · intro h k; exact h ds[k.val] (List.getElem_mem k.isLt)
    · intro h d hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
      exact h ⟨k, hk⟩
  rw [hmem_iff]
  constructor
  · rintro ⟨c, hreach, hacc_c⟩
    obtain ⟨T, run, hr0, hrlast⟩ := ForgettingLA.reaches_iff_exists_run.mp hreach
    have hacc_pos : c.pos = u.length + 2 := (ForgettingLA.isAccepting_iff.mp hacc_c).1
    have hstart_pos : (run.cfg 0).pos ≤ w.length + 1 := by
      rw [hr0, ForgettingLA.initCfg_pos]; omega
    have hend_pos : w.length + 1 ≤ (run.cfg (Fin.last T)).pos := by
      rw [hrlast, hacc_pos]; omega
    obtain ⟨t₀, ht₀_pos, ht₀_stay⟩ := run.exists_first_reach hstart_pos hend_pos
    let r_pref : M.Run u t₀.val :=
      ⟨fun i => run.cfg ⟨i.val, by omega⟩, fun s => run.step_valid ⟨s.val, by omega⟩⟩
    obtain ⟨_, q, hcfg0, hq_eval⟩ := hfirst_inv t₀.val r_pref hr0
      (fun s => ht₀_stay ⟨s.val, by omega⟩ s.isLt) t₀.val le_rfl
    have hcfg0' : run.cfg t₀ = ⟨⟨q.val, by omega⟩, t₀.val + 1, frozenTape u t₀.val⟩ := hcfg0
    have ht0_eq : t₀.val = w.length := by
      have := congrArg FConfig.pos hcfg0'; dsimp only at this; rw [ht₀_pos] at this; omega
    have hlt_T : t₀.val < T := by
      by_contra hge
      have hlast_eq : t₀ = Fin.last T := Fin.ext (by simp [Fin.last]; omega)
      rw [hlast_eq, hrlast, hacc_pos] at ht₀_pos; omega
    obtain ⟨d, hsd⟩ := ForgettingLA.step_iff.mp (run.step_valid ⟨t₀.val, hlt_T⟩)
    rw [ForgettingLA.stepDir_iff] at hsd
    obtain ⟨-, hδ, hmv, hupd⟩ := hsd
    have hcast : run.cfg (⟨t₀.val, hlt_T⟩ : Fin T).castSucc =
        ⟨⟨q.val, by omega⟩, w.length + 1, frozenTape u w.length⟩ := by
      change run.cfg t₀ = _; rw [hcfg0', ht0_eq]
    rw [hcast] at hδ hmv hupd; dsimp only at hδ hmv hupd
    rw [frozenTape_of_gt u (by omega) (by omega)] at hδ
    have hsym_end : u[w.length + 1 - 1]'(by omega) = none := by simpa using hu_get_end
    rw [hsym_end] at hδ
    dsimp only [M] at hδ; split_ifs at hδ with hq0
    · have hq_eq : q = ⟨0, hn⟩ := Fin.ext hq0
      rw [ht0_eq, List.take_length, hq_eq] at hq_eval
      refine ⟨hq_eval, ?_⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
      have hd_l : d = .left := hδ.2
      subst hd_l; dsimp only at hmv
      have hsucc_eq : run.cfg ⟨t₀.val + 1, by omega⟩ = run.cfg (⟨t₀.val, hlt_T⟩ : Fin T).succ := rfl
      have hupd' : (run.cfg ⟨t₀.val + 1, by omega⟩).tape = frozenTape u u.length := by
        rw [hsucc_eq, hupd, ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ u (by omega),
          hu_len]
      have hnext_cfg : run.cfg ⟨t₀.val + 1, by omega⟩ =
          ⟨encFun initRL, w.length, frozenTape u u.length⟩ :=
        FConfig.ext (by rw [hsucc_eq]; exact hδ.1) (by rw [hsucc_eq]; dsimp only; omega) hupd'
      let r_suf : M.Run u (T - (t₀.val + 1)) :=
        ⟨fun i => run.cfg ⟨t₀.val + 1 + i.val, by omega⟩,
          fun s => run.step_valid ⟨t₀.val + 1 + s.val, by omega⟩⟩
      have hreach_suf : M.Reaches u ⟨encFun initRL, w.length, frozenTape u u.length⟩ c :=
        ForgettingLA.reaches_iff_exists_run.mpr ⟨T - (t₀.val + 1), r_suf, hnext_cfg, by
          change run.cfg ⟨t₀.val + 1 + (T - (t₀.val + 1)), by omega⟩ = c
          have hidx : (⟨t₀.val + 1 + (T - (t₀.val + 1)), by omega⟩ : Fin (T + 1)) = Fin.last T :=
            Fin.ext (by simp [Fin.last]; omega)
          rw [hidx, hrlast]⟩
      have htail := (htail_iff u w.length hu_len 0 hr_pos).mp
        (by simpa [initRL] using ⟨c, hreach_suf, hacc_c⟩)
      exact fun k => htail k (Nat.zero_le _)
    · exact hδ.elim
  · rintro ⟨hA_mem, hall⟩
    have hA_eval : ⟨0, hn⟩ ∈ A.eval (w.take w.length) := by
      simpa [NFA.eval] using hA_mem
    obtain ⟨seq, h0, hlast, hvalid⟩ :=
      (nfa_eval_eq_of_singleton_start hn hstart w w.length le_rfl ⟨0, hn⟩).mp hA_eval
    have hreach_k : ∀ j (hj : j ≤ w.length),
        M.Reaches u (M.initCfg u)
          ⟨⟨(seq ⟨j, by omega⟩).val, by omega⟩, j + 1, frozenTape u j⟩ := by
      intro j
      induction j with
      | zero =>
        intro _
        have hinit_eq : (⟨⟨(seq ⟨0, by omega⟩).val, by omega⟩, 0 + 1, frozenTape u 0⟩ :
            FConfig (Option α) (Fin (n + 1))) = M.initCfg u :=
          FConfig.ext
            (by rw [ForgettingLA.initCfg_state]
                exact Fin.ext (by dsimp only; exact congrArg Fin.val h0))
            (ForgettingLA.initCfg_pos M u).symm
            ((initTape_eq_frozenTape_zero u).symm.trans (ForgettingLA.initCfg_tape M u).symm)
        rw [hinit_eq]
      | succ j ihj =>
        intro hj
        refine .tail (ihj (by omega)) (ForgettingLA.step_iff.mpr
          ⟨.right, ForgettingLA.stepDir_iff.mpr ⟨by dsimp only; omega, ?_, rfl, ?_⟩⟩)
        · dsimp only; rw [frozenTape_of_gt u (by omega) (by omega)]
          have hsym_eq : u[j + 1 - 1]'(by omega) = some (w[j]'(by omega)) := by
            simpa using hu_get_lt (by omega : j < w.length)
          rw [hsym_eq]; dsimp only [M]; rw [dite_eq_left (seq ⟨j, by omega⟩).isLt]
          exact ⟨seq ⟨j + 1, by omega⟩, hvalid ⟨j, by omega⟩, rfl⟩
        · dsimp only; rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ u (by omega)]
    have h0_reach : M.Reaches u (M.initCfg u)
        ⟨⟨0, by omega⟩, w.length + 1, frozenTape u w.length⟩ := by
      have hlast' : seq ⟨w.length, by omega⟩ = ⟨0, hn⟩ := hlast
      have hcfg_eq : (⟨⟨(seq ⟨w.length, by omega⟩).val, by omega⟩, w.length + 1,
          frozenTape u w.length⟩ : FConfig (Option α) (Fin (n + 1))) =
          ⟨⟨0, by omega⟩, w.length + 1, frozenTape u w.length⟩ :=
        FConfig.ext (Fin.ext (by dsimp only; exact congrArg Fin.val hlast')) rfl rfl
      rw [← hcfg_eq]; exact hreach_k w.length le_rfl
    have hstep0 : M.Step u ⟨⟨0, by omega⟩, w.length + 1, frozenTape u w.length⟩
        ⟨encFun initRL, w.length, frozenTape u u.length⟩ := by
      rw [ForgettingLA.step_iff]
      refine ⟨.left, ForgettingLA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩, ?_⟩⟩
      · dsimp only; rw [frozenTape_of_gt u (by omega) (by omega)]
        have hsym_end : u[w.length + 1 - 1]'(by omega) = none := by simpa using hu_get_end
        rw [hsym_end]; simp [M]
      · dsimp only
        rw [ite_eq_left ⟨by omega, by omega⟩, frozenTape_update_succ u (by omega), hu_len]
    obtain ⟨c, hrc, hacc_c⟩ := (htail_iff u w.length hu_len 0 hr_pos).mpr (fun k _ => hall k)
    simp only [Nat.zero_mod, ↓reduceIte] at hrc
    exact ⟨c, h0_reach.trans ((Relation.ReflTransGen.single hstep0).trans hrc), hacc_c⟩

/-- **1DFA lower-bound lifting across end-marking**: if `L' : Language (Option α)` agrees with
`L : Language α` on end-marked words `w.map some ++ [none]`, any pairwise-distinguishable prefix
family for `L` yields the same state lower bound on every `1DFA` accepting `L'`. -/
theorem marked_dfa_card_ge {ι Q : Type*} [Fintype ι] [Fintype Q]
    {L : Language α} {L' : Language (Option α)}
    (hagree : ∀ w : List α, (w.map some ++ [none]) ∈ L' ↔ w ∈ L)
    (D : DFA (Option α) Q) (hD : D.accepts = L')
    (f : ι → List α)
    (hdist : ∀ i j, i ≠ j → ∃ z : List α, (f i ++ z ∈ L) ↔ ¬ (f j ++ z ∈ L)) :
    Fintype.card ι ≤ Fintype.card Q := by
  refine dfa_card_ge_of_distinguishable D hD (fun i => (f i).map some) ?_
  intro i j hij
  obtain ⟨z, hz⟩ := hdist i j hij
  refine ⟨z.map some ++ [none], ?_⟩
  have h1 : (f i).map some ++ (z.map some ++ [none]) = (f i ++ z).map some ++ [none] := by
    simp [List.append_assoc]
  have h2 : (f j).map some ++ (z.map some ++ [none]) = (f j ++ z).map some ++ [none] := by
    simp [List.append_assoc]
  rw [h1, h2, hagree, hagree]
  tauto

/-- **1NFA lower-bound lifting across end-marking**: if `L' : Language (Option α)` agrees with
`L : Language α` on end-marked words `w.map some ++ [none]`, any extended fooling set for `L`
yields the same state lower bound on every `1NFA` accepting `L'`. -/
theorem marked_nfa_card_ge {ι Q : Type*} [Fintype ι] [Fintype Q]
    {L : Language α} {L' : Language (Option α)}
    (hagree : ∀ w : List α, (w.map some ++ [none]) ∈ L' ↔ w ∈ L)
    (N : NFA (Option α) Q) (hN : N.accepts = L')
    (x y : ι → List α)
    (hmem : ∀ i, x i ++ y i ∈ L)
    (hfool : ∀ i j, i ≠ j → x i ++ y j ∉ L ∨ x j ++ y i ∉ L) :
    Fintype.card ι ≤ Fintype.card Q := by
  refine nfa_card_ge_of_foolingSet N hN (fun i => (x i).map some)
    (fun i => (y i).map some ++ [none]) ?_ ?_
  · intro i
    have h1 : (x i).map some ++ ((y i).map some ++ [none]) = (x i ++ y i).map some ++ [none] := by
      simp [List.append_assoc]
    rw [h1, hagree]
    exact hmem i
  · intro i j hij
    have h1 : (x i).map some ++ ((y j).map some ++ [none]) = (x i ++ y j).map some ++ [none] := by
      simp [List.append_assoc]
    have h2 : (x j).map some ++ ((y i).map some ++ [none]) = (x j ++ y i).map some ++ [none] := by
      simp [List.append_assoc]
    rw [h1, h2, hagree, hagree]
    exact hfool i j hij

end Papers.arxiv_2307_16700
