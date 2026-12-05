module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.Collision
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 4.4: List Distinctness and `n`-Collision

This module completes Section 4.2 (`\label{sect:ed}`, `main.tex:418-436`) of Yu and Zhan
(`arXiv:2306.15817`) under standard Lean axioms:

## Main results

* `thm_ld` (Theorem 4.4, `main.tex:418-433`): sequentially chaining the
  output-sensitive `k`-ListCollision machines of `Collision.lean` across the canonical dyadic
  directed bipartite partition `dyadicBipBlocks` solves the relational `n`-Collision problem
  deterministically in space `Õ(1)` and time `Õ(n^(3 / 2))` from deterministic `ListDistinctness`,
  and in space `Õ(S)` and time `Õ(√(n³ / S))` (`1 ≤ S ≤ n`) from deterministic oblivious
  `ListDistinctness`.
* `thm_ed_ld_nonvacuity`: unconditional non-degenerate witness verifying both the `SetCollision`
  and `n`-Collision instances and compiled layered branching programs for every `n ≥ 4` and
  `1 ≤ S ≤ n`.
-/

public section

namespace Papers.arxiv_2306_15817

open PaperLib

/-- Lift a `k`-ListCollision machine on a disjoint bipartite block `blk : BipBlock` (`1 ≤ blk.sz`)
to an `AdaptiveQueryMachine` operating directly on `a : Fin n → D`, preserving state space `σ` and
step count (padding out-of-range indices via `PadDomain blk.sz D`). -/
private def liftBlockMachine {σ : Type*} {n : ℕ} {D : Type*} (hn : 1 ≤ n) (blk : BipBlock)
    (M : AdaptiveQueryMachine σ (Fin blk.sz ⊕ Fin blk.sz) (PadDomain blk.sz D)
      (Fin blk.sz × Fin blk.sz × PadDomain blk.sz D)) :
    AdaptiveQueryMachine σ (Fin n) D (Fin n × Fin n × D) where
  init := M.init
  halted := M.halted
  nextQuery s :=
    match M.nextQuery s with
    | Sum.inl i => if h : blk.leftStart + i.val < n then ⟨blk.leftStart + i.val, h⟩ else ⟨0, hn⟩
    | Sum.inr j => if h : blk.rightStart + j.val < n then ⟨blk.rightStart + j.val, h⟩ else ⟨0, hn⟩
  transition s d :=
    match M.nextQuery s with
    | Sum.inl i =>
      M.transition s (if blk.leftStart + i.val < n then Sum.inl d else Sum.inr (false, i))
    | Sum.inr j =>
      M.transition s (if blk.rightStart + j.val < n then Sum.inl d else Sum.inr (true, j))
  emitOn s d :=
    let raw :=
      match M.nextQuery s with
      | Sum.inl i =>
        M.emitOn s (if blk.leftStart + i.val < n then Sum.inl d else Sum.inr (false, i))
      | Sum.inr j =>
        M.emitOn s (if blk.rightStart + j.val < n then Sum.inl d else Sum.inr (true, j))
    raw.filterMap fun tr ↦
      if hi : blk.leftStart + tr.1.val < n then
        if hj : blk.rightStart + tr.2.1.val < n then
          match tr.2.2 with
          | Sum.inl val =>
            some (⟨blk.leftStart + tr.1.val, hi⟩, ⟨blk.rightStart + tr.2.1.val, hj⟩, val)
          | Sum.inr _ => none
        else none
      else none

private theorem liftBlockMachine_spec {σ : Type*} {n k : ℕ} {D : Type*} [DecidableEq D]
    (hn : 1 ≤ n) (blk : BipBlock)
    (hdisj : Disjoint (Finset.Ico blk.leftStart (blk.leftStart + blk.sz))
                      (Finset.Ico blk.rightStart (blk.rightStart + blk.sz)))
    (M : AdaptiveQueryMachine σ (Fin blk.sz ⊕ Fin blk.sz) (PadDomain blk.sz D)
      (Fin blk.sz × Fin blk.sz × PadDomain blk.sz D))
    (a : Fin n → D) :
    let Ab : Fin blk.sz → PadDomain blk.sz D := fun i ↦
      if h : blk.leftStart + i.val < n then Sum.inl (a ⟨blk.leftStart + i.val, h⟩)
      else Sum.inr (false, i)
    let Bb : Fin blk.sz → PadDomain blk.sz D := fun j ↦
      if h : blk.rightStart + j.val < n then Sum.inl (a ⟨blk.rightStart + j.val, h⟩)
      else Sum.inr (true, j)
    (setCollision Ab Bb).card = (blockSelfCollisions a blk).card ∧
    ∀ {t : ℕ} {sf : σ} {out : List (Fin blk.sz × Fin blk.sz × PadDomain blk.sz D)},
      M.runSteps (Sum.elim Ab Bb) t M.init = (sf, out) →
      M.halted sf = true →
      out.Nodup →
      out.length = min k (setCollision Ab Bb).card →
      out.toFinset ⊆ setCollision Ab Bb →
      ∃ out' : List (Fin n × Fin n × D),
        (liftBlockMachine hn blk M).runSteps a t M.init = (sf, out') ∧
        (liftBlockMachine hn blk M).halted sf = true ∧
        out'.Nodup ∧
        out'.length = min k (blockSelfCollisions a blk).card ∧
        out'.toFinset ⊆ blockSelfCollisions a blk := by
  intro Ab Bb
  let unp : Fin blk.sz × Fin blk.sz × PadDomain blk.sz D → Option (Fin n × Fin n × D) := fun tr ↦
    if hi : blk.leftStart + tr.1.val < n then
      if hj : blk.rightStart + tr.2.1.val < n then
        match tr.2.2 with
        | Sum.inl val =>
          some (⟨blk.leftStart + tr.1.val, hi⟩, ⟨blk.rightStart + tr.2.1.val, hj⟩, val)
        | Sum.inr _ => none
      else none
    else none
  have hunp_ok : ∀ tr ∈ setCollision Ab Bb,
      ∃ u ∈ blockSelfCollisions a blk, unp tr = some u := by
    rintro ⟨i, j, e⟩ htr
    rcases mem_setCollision_iff.mp htr with ⟨ha, hb⟩
    dsimp only [Ab, Bb] at ha hb
    have heq := ha.trans hb.symm
    by_cases hi : blk.leftStart + i.val < n
    · by_cases hj : blk.rightStart + j.val < n
      · rw [dite_eq_left hi] at ha; rw [dite_eq_left hj] at hb
        subst ha
        have haij : a ⟨blk.leftStart + i.val, hi⟩ = a ⟨blk.rightStart + j.val, hj⟩ :=
          (Sum.inl.inj hb).symm
        refine ⟨(⟨blk.leftStart + i.val, hi⟩, ⟨blk.rightStart + j.val, hj⟩,
            a ⟨blk.leftStart + i.val, hi⟩),
          mem_blockSelfCollisions_iff.mpr ⟨mem_allSelfCollisions_iff.mpr ⟨fun hfe ↦ ?_, rfl,
              haij.symm⟩,
            by dsimp; omega, by have := i.isLt; dsimp; omega,
            by dsimp; omega, by have := j.isLt; dsimp; omega⟩,
          by simp [unp, hi, hj]⟩
        change (⟨blk.leftStart + i.val, hi⟩ : Fin n) = ⟨blk.rightStart + j.val, hj⟩ at hfe
        have hv : blk.leftStart + i.val = blk.rightStart + j.val := Fin.mk.inj hfe
        have hm1 : blk.leftStart + i.val ∈ Finset.Ico blk.leftStart (blk.leftStart + blk.sz) :=
          Finset.mem_Ico.mpr ⟨by omega, by have := i.isLt; omega⟩
        have hm2 : blk.leftStart + i.val ∈ Finset.Ico blk.rightStart (blk.rightStart + blk.sz) := by
          rw [hv]; exact Finset.mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩
        exact Finset.disjoint_left.mp hdisj hm1 hm2
      · rw [dite_eq_left hi, dite_eq_right hj] at heq; cases heq
    · by_cases hj : blk.rightStart + j.val < n
      · rw [dite_eq_right hi, dite_eq_left hj] at heq; cases heq
      · rw [dite_eq_right hi, dite_eq_right hj] at heq; simp at heq
  have hunp_inj : ∀ {t₁ t₂ u}, unp t₁ = some u → unp t₂ = some u → t₁ = t₂ := by
    rintro ⟨i₁, j₁, d₁ | _⟩ ⟨i₂, j₂, d₂ | _⟩ u hu1 hu2
    · change (if hi : blk.leftStart + i₁.val < n then
          if hj : blk.rightStart + j₁.val < n then
            some (⟨blk.leftStart + i₁.val, hi⟩, ⟨blk.rightStart + j₁.val, hj⟩, d₁)
          else none else none) = some u at hu1
      change (if hi : blk.leftStart + i₂.val < n then
          if hj : blk.rightStart + j₂.val < n then
            some (⟨blk.leftStart + i₂.val, hi⟩, ⟨blk.rightStart + j₂.val, hj⟩, d₂)
          else none else none) = some u at hu2
      by_cases hi1 : blk.leftStart + i₁.val < n
      · by_cases hj1 : blk.rightStart + j₁.val < n
        · by_cases hi2 : blk.leftStart + i₂.val < n
          · by_cases hj2 : blk.rightStart + j₂.val < n
            · rw [dite_eq_left hi1, dite_eq_left hj1] at hu1
              rw [dite_eq_left hi2, dite_eq_left hj2] at hu2
              have e := (Option.some.inj hu1).trans (Option.some.inj hu2).symm
              simp only [Prod.mk.injEq, Fin.ext_iff] at e
              have hi_eq : i₁ = i₂ := Fin.ext (by omega)
              have hj_eq : j₁ = j₂ := Fin.ext (by omega)
              rw [hi_eq, hj_eq, e.2.2]
            · rw [dite_eq_left hi2, dite_eq_right hj2] at hu2; cases hu2
          · rw [dite_eq_right hi2] at hu2; cases hu2
        · rw [dite_eq_left hi1, dite_eq_right hj1] at hu1; cases hu1
      · rw [dite_eq_right hi1] at hu1; cases hu1
    · by_cases h1 : blk.leftStart + i₂.val < n <;>
        by_cases h2 : blk.rightStart + j₂.val < n <;> simp [unp, h1, h2] at hu2
    · by_cases h1 : blk.leftStart + i₁.val < n <;>
        by_cases h2 : blk.rightStart + j₁.val < n <;> simp [unp, h1, h2] at hu1
    · by_cases h1 : blk.leftStart + i₁.val < n <;>
        by_cases h2 : blk.rightStart + j₁.val < n <;> simp [unp, h1, h2] at hu1
  let dflt : Fin n × Fin n × D := (⟨0, hn⟩, ⟨0, hn⟩, a ⟨0, hn⟩)
  have hcard_eq : (setCollision Ab Bb).card = (blockSelfCollisions a blk).card := by
    refine Finset.card_bij (fun tr _ ↦ (unp tr).getD dflt)
      (fun tr htr ↦ by
        obtain ⟨u, hu, heq⟩ := hunp_ok tr htr
        rw [heq]; exact hu)
      (fun t₁ ht₁ t₂ ht₂ he ↦ by
        obtain ⟨u₁, _, e₁⟩ := hunp_ok t₁ ht₁
        obtain ⟨u₂, _, e₂⟩ := hunp_ok t₂ ht₂
        rw [e₁, e₂] at he
        dsimp only [Option.getD_some] at he
        subst he
        exact hunp_inj e₁ e₂)
      (fun u hu ↦ by
        rcases u with ⟨i, j, d⟩
        rcases mem_blockSelfCollisions_iff.mp hu with ⟨hself, h1, h2, h3, h4⟩
        rcases mem_allSelfCollisions_iff.mp hself with ⟨_, hai, haj⟩
        dsimp only at h1 h2 h3 h4 hai haj
        let i' : Fin blk.sz := ⟨i.val - blk.leftStart, by omega⟩
        let j' : Fin blk.sz := ⟨j.val - blk.rightStart, by omega⟩
        have hi_add : blk.leftStart + i'.val = i.val := by dsimp [i']; omega
        have hj_add : blk.rightStart + j'.val = j.val := by dsimp [j']; omega
        have hi_lt : blk.leftStart + i'.val < n := hi_add.symm ▸ i.isLt
        have hj_lt : blk.rightStart + j'.val < n := hj_add.symm ▸ j.isLt
        have hmem : (i', j', Sum.inl d) ∈ setCollision Ab Bb := by
          rw [mem_setCollision_iff]
          have hfi : (⟨blk.leftStart + i'.val, hi_lt⟩ : Fin n) = i := Fin.ext hi_add
          have hfj : (⟨blk.rightStart + j'.val, hj_lt⟩ : Fin n) = j := Fin.ext hj_add
          simp [Ab, Bb, hi_lt, hj_lt, hfi, hfj, hai, haj]
        refine ⟨(i', j', Sum.inl d), hmem, ?_⟩
        have hunp_val : unp (i', j', Sum.inl d) = some (i, j, d) := by
          dsimp only [unp]
          rw [dite_eq_left hi_lt, dite_eq_left hj_lt]
          exact congrArg some (Prod.ext (Fin.ext hi_add) (Prod.ext (Fin.ext hj_add) rfl))
        rw [hunp_val]; rfl)
  refine ⟨hcard_eq, fun {t sf out} hr hh hnd hlen hsub ↦ ?_⟩
  -- Step-for-step simulation of `liftBlockMachine`!
  have hsim : ∀ (T : ℕ) (s : σ),
      let r := M.runSteps (Sum.elim Ab Bb) T s
      (liftBlockMachine hn blk M).runSteps a T s = (r.1, r.2.filterMap unp) := by
    have hval : ∀ st : σ,
        (match M.nextQuery st with
         | Sum.inl i =>
           let d := a (if h : blk.leftStart + i.val < n then ⟨blk.leftStart + i.val, h⟩
             else ⟨0, hn⟩)
           if blk.leftStart + i.val < n then Sum.inl d else Sum.inr (false, i)
         | Sum.inr j =>
           let d := a (if h : blk.rightStart + j.val < n then ⟨blk.rightStart + j.val, h⟩
             else ⟨0, hn⟩)
           if blk.rightStart + j.val < n then Sum.inl d else Sum.inr (true, j)) =
        Sum.elim Ab Bb (M.nextQuery st) := fun st ↦ by
      cases M.nextQuery st with
      | inl i => by_cases h : blk.leftStart + i.val < n <;> simp [Ab, h]
      | inr j => by_cases h : blk.rightStart + j.val < n <;> simp [Bb, h]
    intro T
    induction T with
    | zero => intro s; simp
    | succ T ih =>
      intro s
      have hst : (liftBlockMachine hn blk M).stepState a s =
          M.stepState (Sum.elim Ab Bb) s := by
        let M' := liftBlockMachine hn blk M
        change (if M'.halted s then s else M'.transition s (a (M'.nextQuery s))) =
          if M.halted s then s else M.transition s (Sum.elim Ab Bb (M.nextQuery s))
        dsimp only [M', liftBlockMachine]
        by_cases h0 : M.halted s = true
        · simp only [h0, ↓reduceIte]
        · have h0f : M.halted s = false := Bool.eq_false_iff.mpr h0
          simp only [h0f, Bool.false_eq_true, ↓reduceIte]
          have hv := hval s
          cases hq : M.nextQuery s <;> (simp only [hq] at hv; exact congrArg (M.transition s) hv)
      have hem : (liftBlockMachine hn blk M).stepEmit a s =
          (M.stepEmit (Sum.elim Ab Bb) s).filterMap unp := by
        let M' := liftBlockMachine hn blk M
        change (if M'.halted s then [] else M'.emitOn s (a (M'.nextQuery s))) =
          (if M.halted s then [] else M.emitOn s (Sum.elim Ab Bb (M.nextQuery s))).filterMap unp
        dsimp only [M', liftBlockMachine]
        by_cases h0 : M.halted s = true
        · simp only [h0, ↓reduceIte]; rfl
        · have h0f : M.halted s = false := Bool.eq_false_iff.mpr h0
          simp only [h0f, Bool.false_eq_true, ↓reduceIte]
          have hv := hval s
          cases hq : M.nextQuery s <;>
            (simp only [hq] at hv; exact congrArg (fun z ↦ (M.emitOn s z).filterMap unp) hv)
      simp only [AdaptiveQueryMachine.runSteps_succ, hst, hem,
        ih (M.stepState (Sum.elim Ab Bb) s), List.filterMap_append]
  refine ⟨out.filterMap unp, ?_, hh, hnd.filterMap fun _ _ _ h1 h2 ↦ hunp_inj h1 h2, ?_, ?_⟩
  · have hs := hsim t M.init; dsimp only at hs; rwa [hr] at hs
  · have haux : ∀ l : List (Fin blk.sz × Fin blk.sz × PadDomain blk.sz D),
        (∀ tr ∈ l, ∃ u, unp tr = some u) → (l.filterMap unp).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons tr rest ih =>
        intro hl; obtain ⟨u, hu⟩ := hl tr List.mem_cons_self
        simp [hu, ih fun z hz ↦ hl z (List.mem_cons_of_mem tr hz)]
    rw [haux out fun tr htr ↦
      let ⟨u, _, hu⟩ := hunp_ok tr (hsub (List.mem_toFinset.mpr htr)); ⟨u, hu⟩, hlen, hcard_eq]
  · intro u hu
    rw [List.mem_toFinset, List.mem_filterMap] at hu
    rcases hu with ⟨tr, htr, htu⟩
    obtain ⟨u', hu', htu'⟩ := hunp_ok tr (hsub (List.mem_toFinset.mpr htr))
    cases htu.symm.trans htu'
    exact hu'

private def chainPostState {R n : ℕ} {ι D Out : Type*} (hR : 0 < R) (hn : 1 ≤ n)
    (σ : Fin R → Fin n → Type*)
    (M : (i : Fin R) → (rem : Fin n) → AdaptiveQueryMachine (σ i rem) ι D Out)
    (nextIdx cval : ℕ) :
    Bool × Fin (n + 1) × (Σ p : Fin R × Fin n, σ p.1 p.2) :=
  let rem0 : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let i0 : Fin R := ⟨0, hR⟩
  let s0 : Σ p : Fin R × Fin n, σ p.1 p.2 := ⟨(i0, rem0), (M i0 rem0).init⟩
  let c' : Fin (n + 1) := ⟨min n cval, Nat.lt_succ_of_le (min_le_left _ _)⟩
  if min n cval = n then
    (true, c', s0)
  else if hnext : nextIdx < R then
    let i' : Fin R := ⟨nextIdx, hnext⟩
    let rem' : Fin n :=
      ⟨n - 1 - min n cval, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn zero_lt_one)⟩
    (false, c', ⟨(i', rem'), (M i' rem').init⟩)
  else
    (true, c', s0)

/-- Sequentially compose an indexed family of quota-aware finite-state `AdaptiveQueryMachine`s
`M i rem : AdaptiveQueryMachine (σ i rem) ι D Out` (`i : Fin R`, remaining quota `1 ≤ rem ≤ n`)
with a global output counter `c : Fin (n + 1)`, halting immediately once `c = n` or all `R`
sub-machines have finished. -/
private def chainQuotaMachines {R n : ℕ} {ι D Out : Type*} (hR : 0 < R) (hn : 1 ≤ n)
    (defaultIdx : ι)
    (σ : Fin R → Fin n → Type*)
    (M : (i : Fin R) → (rem : Fin n) → AdaptiveQueryMachine (σ i rem) ι D Out) :
    AdaptiveQueryMachine
      (Bool × Fin (n + 1) × (Σ p : Fin R × Fin n, σ p.1 p.2)) ι D Out :=
  let rem0 : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let i0 : Fin R := ⟨0, hR⟩
  let s0 : Σ p : Fin R × Fin n, σ p.1 p.2 := ⟨(i0, rem0), (M i0 rem0).init⟩
  { init := (false, 0, s0)
    halted := fun st ↦ st.1
    nextQuery := fun ⟨_, _, ⟨⟨i, rem⟩, sub⟩⟩ ↦
      if (M i rem).halted sub then defaultIdx else (M i rem).nextQuery sub
    transition := fun ⟨_, c, ⟨⟨i, rem⟩, sub⟩⟩ d ↦
      let em := if (M i rem).halted sub then [] else (M i rem).emitOn sub d
      let sub' := if (M i rem).halted sub then sub else (M i rem).transition sub d
      if min n (c.val + em.length) = n ∨ (M i rem).halted sub' then
        chainPostState hR hn σ M (i.val + 1) (c.val + em.length)
      else
        (false, ⟨min n (c.val + em.length), Nat.lt_succ_of_le (min_le_left _ _)⟩, ⟨(i, rem), sub'⟩)
    emitOn := fun ⟨_, _, ⟨⟨i, rem⟩, sub⟩⟩ d ↦
      if (M i rem).halted sub then [] else (M i rem).emitOn sub d }

private theorem chainQuotaMachines_spec {R n : ℕ} {ι D Out : Type*} [DecidableEq Out]
    (hR : 0 < R) (hn : 1 ≤ n) (defaultIdx : ι)
    (σ : Fin R → Fin n → Type*)
    (M : (i : Fin R) → (rem : Fin n) → AdaptiveQueryMachine (σ i rem) ι D Out)
    (C : Fin R → Finset Out) (hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin R)) C)
    (x : ι → D) (timeBd : Fin R → ℕ → ℝ) (htime_nn : ∀ i m, 0 ≤ timeBd i m)
    (hspec : ∀ (i : Fin R) (rem : Fin n),
      let m := min (rem.val + 1) (C i).card
      ∃ (t : ℕ) (sf : σ i rem) (out : List Out),
        (M i rem).runSteps x t (M i rem).init = (sf, out) ∧
        (M i rem).halted sf = true ∧
        out.Nodup ∧ out.length = m ∧ out.toFinset ⊆ C i ∧
        (t : ℝ) ≤ timeBd i m) :
    let Mc := chainQuotaMachines hR hn defaultIdx σ M
    ∃ (T : ℕ) (sf : _) (out : List Out) (mv : Fin R → ℕ),
      Mc.runSteps x T Mc.init = (sf, out) ∧
      Mc.halted sf = true ∧
      out.toFinset ⊆ Finset.univ.biUnion C ∧
      out.toFinset.card = min n (Finset.univ.biUnion C).card ∧
      (∑ i : Fin R, mv i) ≤ n ∧
      (T : ℝ) ≤ (R : ℝ) + ∑ i : Fin R, timeBd i (mv i) := by
  intro Mc
  let rem0 : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let i0 : Fin R := ⟨0, hR⟩
  -- Single sub-machine simulation inside `Mc`!
  have hone : ∀ (i : Fin R) (c : Fin (n + 1)) (hc : c.val < n),
      let rem : Fin n := ⟨n - 1 - c.val, by omega⟩
      let m := min (n - c.val) (C i).card
      ∃ (t : ℕ) (out : List Out),
        Mc.runSteps x t (false, c, ⟨(i, rem), (M i rem).init⟩) =
          (chainPostState hR hn σ M (i.val + 1) (c.val + m), out) ∧
        out.Nodup ∧ out.length = m ∧ out.toFinset ⊆ C i ∧
        (t : ℝ) ≤ 1 + timeBd i m := by
    intro i c hc rem m
    have hrem1 : rem.val + 1 = n - c.val := by dsimp [rem]; omega
    obtain ⟨t, sf, out, hr, hhalt, hnd, hlen, hsub, ht⟩ := hspec i rem
    rw [hrem1] at hlen ht
    have hstep_sim : ∀ (τ : ℕ) (sub : σ i rem) (cv : Fin (n + 1)),
        cv.val + ((M i rem).runSteps x τ sub).2.length ≤ n →
        (M i rem).halted ((M i rem).runSteps x τ sub).1 = true →
        ∃ τ' ≤ τ + 1,
          Mc.runSteps x τ' (false, cv, ⟨(i, rem), sub⟩) =
            (chainPostState hR hn σ M (i.val + 1)
              (cv.val + ((M i rem).runSteps x τ sub).2.length),
             ((M i rem).runSteps x τ sub).2) := by
      intro τ
      induction τ with
      | zero =>
        intro sub cv hcv hhalt0
        simp only [AdaptiveQueryMachine.runSteps_zero, List.length_nil, add_zero] at hcv hhalt0 ⊢
        refine ⟨1, le_rfl, ?_⟩
        rw [AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_zero]
        dsimp only
        set st0 := (false, cv, (⟨(i, rem), sub⟩ : Σ p : Fin R × Fin n, σ p.1 p.2))
        change (Mc.transition st0 (x (Mc.nextQuery st0)),
          Mc.emitOn st0 (x (Mc.nextQuery st0)) ++ []) = _
        dsimp only [Mc, chainQuotaMachines, st0]
        simp [hhalt0]
      | succ τ ih =>
        intro sub cv hcv hhalt1
        by_cases hh0 : (M i rem).halted sub = true
        · have heq := (M i rem).runSteps_of_halted x hh0 (τ + 1)
          rw [heq] at hcv hhalt1 ⊢
          obtain ⟨τ', hτ', hr'⟩ :=
            ih sub cv (by simpa [(M i rem).runSteps_of_halted x hh0 τ] using hcv)
            (by simpa [(M i rem).runSteps_of_halted x hh0 τ] using hhalt1)
          rw [(M i rem).runSteps_of_halted x hh0 τ] at hr'
          exact ⟨τ', hτ'.trans (Nat.le_succ _), hr'⟩
        · have hhf : (M i rem).halted sub = false := Bool.eq_false_iff.mpr hh0
          rw [AdaptiveQueryMachine.runSteps_succ] at hcv hhalt1 ⊢
          set sub' := (M i rem).stepState x sub
          set em := (M i rem).stepEmit x sub
          have hsub'_eq : sub' = (M i rem).transition sub (x ((M i rem).nextQuery sub)) :=
            ite_eq_right hh0
          have hem_def : em = (M i rem).emitOn sub (x ((M i rem).nextQuery sub)) :=
            ite_eq_right hh0
          set st0 := (false, cv, (⟨(i, rem), sub⟩ : Σ p : Fin R × Fin n, σ p.1 p.2))
          set rest := (M i rem).runSteps x τ sub'
          dsimp only at hcv hhalt1 ⊢
          rw [List.length_append] at hcv ⊢
          by_cases hfull1 : cv.val + em.length = n
          · have hrest0 : rest.2 = [] := List.eq_nil_of_length_eq_zero (by omega)
            refine ⟨1, by omega, ?_⟩
            rw [AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_zero, hrest0]
            dsimp only
            simp only [List.append_nil, List.length_nil, add_zero]
            change (Mc.transition st0 (x (Mc.nextQuery st0)),
              Mc.emitOn st0 (x (Mc.nextQuery st0))) = _
            have hmin : min n (cv.val + em.length) = n := by omega
            dsimp only [Mc, chainQuotaMachines, st0]
            simp [hhf, ← hem_def, hmin]
          · by_cases hh' : (M i rem).halted sub' = true
            · have hrest_eq : rest = (sub', []) := (M i rem).runSteps_of_halted x hh' τ
              refine ⟨1, by omega, ?_⟩
              rw [hrest_eq, AdaptiveQueryMachine.runSteps_succ, AdaptiveQueryMachine.runSteps_zero]
              dsimp only
              simp only [List.append_nil, List.length_nil, add_zero]
              change (Mc.transition st0 (x (Mc.nextQuery st0)),
                Mc.emitOn st0 (x (Mc.nextQuery st0))) = _
              dsimp only [Mc, chainQuotaMachines, st0]
              simp [hhf, ← hem_def, ← hsub'_eq, hh']
            · have hhf' : (M i rem).halted sub' = false := Bool.eq_false_iff.mpr hh'
              have hmin : min n (cv.val + em.length) = cv.val + em.length :=
                min_eq_right (by omega)
              obtain ⟨τ', hτ', hr'⟩ :=
                ih sub' ⟨cv.val + em.length, by omega⟩
                  (by change (cv.val + em.length) + rest.2.length ≤ n; omega) hhalt1
              change Mc.runSteps x τ' (false, ⟨cv.val + em.length, _⟩, ⟨(i, rem), sub'⟩) =
                (chainPostState hR hn σ M (i.val + 1) ((cv.val + em.length) + rest.2.length),
                  rest.2) at hr'
              refine ⟨τ' + 1, Nat.succ_le_succ hτ', ?_⟩
              rw [AdaptiveQueryMachine.runSteps_succ]
              have hst_eq : Mc.stepState x st0 =
                  (false, ⟨cv.val + em.length, by omega⟩, ⟨(i, rem), sub'⟩) := by
                change Mc.transition st0 (x (Mc.nextQuery st0)) = _
                dsimp only [Mc, chainQuotaMachines, st0]
                simp [hhf, ← hem_def, ← hsub'_eq, hmin, hfull1, hhf']
              have hem_eq : Mc.stepEmit x st0 = em := by
                change Mc.emitOn st0 (x (Mc.nextQuery st0)) = em
                simp [Mc, chainQuotaMachines, st0, hhf, ← hem_def]
              rw [hst_eq, hem_eq, hr']
              dsimp only
              rw [add_assoc]
    obtain ⟨τ', hτ', hr'⟩ := hstep_sim t (M i rem).init c
      (by rw [hr]; dsimp only [m] at hlen ⊢; rw [hlen]; omega) (by rw [hr]; exact hhalt)
    rw [hr] at hr'
    dsimp only at hr'
    rw [hlen] at hr'
    refine ⟨τ', out, hr', hnd, hlen, hsub, ?_⟩
    have hc' : (τ' : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hτ'
    linarith
  -- Prefix induction across `u = 0, ..., R - 1`!
  have hpref : ∀ (u : ℕ) (hu : u < R),
      let Cu := (Finset.univ.filter fun i : Fin R ↦ i.val < u + 1).biUnion C
      let mu := min n Cu.card
      ∃ (Tu : ℕ) (outu : List Out) (mv : Fin R → ℕ),
        Mc.runSteps x Tu Mc.init = (chainPostState hR hn σ M (u + 1) mu, outu) ∧
        outu.Nodup ∧ outu.length = mu ∧ outu.toFinset ⊆ Cu ∧
        (∀ i : Fin R, u + 1 ≤ i.val → mv i = 0) ∧
        (∑ i : Fin R, mv i) = mu ∧
        (Tu : ℝ) ≤ ((u + 1 : ℕ) : ℝ) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin R ↦ i.val < u + 1), timeBd i (mv i) := by
    intro u
    induction u with
    | zero =>
      intro hu C0 m0
      have hf0 : (Finset.univ.filter fun i : Fin R ↦ i.val < 1) = {i0} := by
        ext i; simp [Fin.ext_iff, i0]
      have hC0 : C0 = C i0 := by dsimp only [C0]; rw [hf0, Finset.singleton_biUnion]
      obtain ⟨t, out, hr, hnd, hlen, hsub, ht⟩ := hone i0 0 hn
      change Mc.runSteps x t Mc.init =
        (chainPostState hR hn σ M (0 + 1) (0 + min (n - 0) (C i0).card), out) at hr
      simp only [zero_add, Nat.sub_zero, ← hC0] at hr hlen ht hsub
      let mv : Fin R → ℕ := fun i ↦ if i = i0 then m0 else 0
      refine ⟨t, out, mv, hr, hnd, hlen, hsub,
        fun i hi ↦ ite_eq_right (fun e ↦ by rw [e] at hi; dsimp [i0] at hi; omega),
        by simp [mv], ?_⟩
      rw [hf0, Finset.sum_singleton]
      simpa [mv] using ht
    | succ u ihu =>
      intro hu Cu1 mu1
      obtain ⟨Tu, outu, mvu, hru, hndu, hlenu, hsubu, hz_u, hsumu, htu⟩ :=
        ihu (Nat.lt_of_succ_lt hu)
      let iu : Fin R := ⟨u + 1, hu⟩
      let Cu := (Finset.univ.filter fun i : Fin R ↦ i.val < u + 1).biUnion C
      let mu := min n Cu.card
      have hf_ins : (Finset.univ.filter fun i : Fin R ↦ i.val < u + 1 + 1) =
          insert iu (Finset.univ.filter fun i : Fin R ↦ i.val < u + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, iu]; omega
      have hCu1 : Cu1 = Cu ∪ C iu := by
        dsimp only [Cu1, Cu]; rw [hf_ins, Finset.biUnion_insert, Finset.union_comm]
      have hd_u : Disjoint Cu (C iu) :=
        Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by
          rcases Finset.mem_biUnion.mp ha1 with ⟨i, hi, hai⟩
          exact Finset.disjoint_left.mp (hdisj trivial trivial fun e ↦ by
            have := (Finset.mem_filter.mp hi).2; rw [e] at this; exact Nat.lt_irrefl _ this)
            hai ha2
      have hcard1 : Cu1.card = Cu.card + (C iu).card := by
        rw [hCu1, Finset.card_union_of_disjoint hd_u]
      by_cases hfull : mu = n
      · have hmu1 : mu1 = n := by dsimp [mu1, mu] at hfull ⊢; rw [hcard1]; omega
        have hpost_full : chainPostState hR hn σ M (u + 1) mu =
            chainPostState hR hn σ M (u + 1 + 1) mu1 := by
          rw [hfull, hmu1]
          have hmn : min n n = n := min_self n
          dsimp only [chainPostState]
          rw [ite_eq_left hmn, ite_eq_left hmn]
        refine ⟨Tu, outu, mvu, by rwa [← hpost_full],
          hndu, hlenu.trans (hfull.trans hmu1.symm),
          hsubu.trans (by rw [hCu1]; exact Finset.subset_union_left),
          fun i hi ↦ hz_u i (by omega), hsumu.trans (hfull.trans hmu1.symm), ?_⟩
        rw [hf_ins, Finset.sum_insert (by simp [iu]), Nat.cast_add, Nat.cast_one]
        have := htime_nn iu (mvu iu)
        linarith
      · have hlt_n : mu < n := by dsimp [mu] at hfull ⊢; omega
        have hmu_eq : mu = Cu.card := by dsimp [mu] at hlt_n ⊢; omega
        have hpost_step : chainPostState hR hn σ M (u + 1) mu =
            (false, ⟨mu, Nat.lt_succ_of_le hlt_n.le⟩,
              ⟨(iu, ⟨n - 1 - mu, by omega⟩), (M iu ⟨n - 1 - mu, by omega⟩).init⟩) := by
          have hmin : min n mu = mu := min_eq_right hlt_n.le
          have hmn : min n mu ≠ n := hmin.symm ▸ hfull
          dsimp only [chainPostState]
          rw [ite_eq_right hmn, dite_eq_left hu]
          have hc_eq : (⟨min n mu, Nat.lt_succ_of_le (min_le_left n mu)⟩ : Fin (n + 1)) =
              ⟨mu, Nat.lt_succ_of_le hlt_n.le⟩ := Fin.ext hmin
          have hrem_eq :
              (⟨n - 1 - min n mu,
                  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn zero_lt_one)⟩ : Fin n) =
              ⟨n - 1 - mu, by omega⟩ := Fin.ext (by rw [hmin])
          rw [hc_eq, hrem_eq]
        obtain ⟨ti, outi, hri, hndi, hleni, hsubi, hti⟩ :=
          hone iu ⟨mu, Nat.lt_succ_of_le hlt_n.le⟩ hlt_n
        set mi := min (n - mu) (C iu).card
        have hm_add : mu + mi = mu1 := by dsimp [mu1, mi]; rw [hcard1, hmu_eq]; omega
        let mv' : Fin R → ℕ := Function.update mvu iu mi
        have hsum' : (∑ i : Fin R, mv' i) = mu1 := by
          rw [← Finset.add_sum_erase Finset.univ mv' (Finset.mem_univ iu)]
          dsimp only [mv']
          rw [Function.update_self]
          have hrest : (∑ i ∈ Finset.univ.erase iu, Function.update mvu iu mi i) =
              ∑ i : Fin R, mvu i := by
            rw [← Finset.add_sum_erase Finset.univ mvu (Finset.mem_univ iu),
              hz_u iu le_rfl, zero_add]
            exact Finset.sum_congr rfl fun i hi ↦
              Function.update_of_ne (Finset.ne_of_mem_erase hi) mi mvu
          rw [hrest, hsumu, add_comm, hm_add]
        refine ⟨Tu + ti, outu ++ outi, mv', ?_, ?_,
          by rw [List.length_append, hlenu, hleni, hm_add], ?_, ?_, hsum', ?_⟩
        · rw [AdaptiveQueryMachine.runSteps_add, hru]
          dsimp only
          rw [hpost_step, hri]
          dsimp only [iu]
          rw [hm_add]
        · refine List.nodup_append.mpr ⟨hndu, hndi, fun a hau b hbi hab ↦ ?_⟩
          subst hab
          exact Finset.disjoint_left.mp hd_u
            (hsubu (List.mem_toFinset.mpr hau)) (hsubi (List.mem_toFinset.mpr hbi))
        · rw [List.toFinset_append, hCu1]; exact Finset.union_subset_union hsubu hsubi
        · intro i hi
          have hne : i ≠ iu := fun e ↦ by rw [e] at hi; dsimp [iu] at hi; omega
          dsimp only [mv']
          rw [Function.update_of_ne hne]; exact hz_u i (by omega)
        · rw [hf_ins, Finset.sum_insert (by simp [iu])]
          dsimp only [mv']
          rw [Function.update_self]
          have hsame : (∑ i ∈ Finset.univ.filter (fun i : Fin R ↦ i.val < u + 1),
              timeBd i (Function.update mvu iu mi i)) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin R ↦ i.val < u + 1), timeBd i (mvu i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hne : i ≠ iu := fun e ↦ by
                have := (Finset.mem_filter.mp hi).2; rw [e] at this; dsimp [iu] at this; omega
              rw [Function.update_of_ne hne]
          rw [hsame, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith
  obtain ⟨T, out, mv, hr, hnd, hlen, hsub, _, hsum, ht⟩ := hpref (R - 1) (by omega)
  have hlast : R - 1 + 1 = R := by omega
  have hfilt : (Finset.univ.filter fun i : Fin R ↦ i.val < R) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ i.isLt
  rw [hlast, hfilt] at hr hlen hsub hsum ht
  have hhalt : Mc.halted (chainPostState hR hn σ M R (min n (Finset.univ.biUnion C).card)) =
      true := by
    dsimp only [Mc, chainQuotaMachines, chainPostState]
    simp
  exact ⟨T, _, out, mv, hr, hhalt, hsub, (List.toFinset_card_of_nodup hnd).trans hlen,
    hsum.trans_le (min_le_left _ _), ht⟩

private theorem dyadic_block_time_sum_le {n S K : ℕ} {fac : ℝ} {blks : List BipBlock}
    (hS : 1 ≤ S) (hSn : S ≤ n) (hN_le_2n : 2 ^ K ≤ 2 * n) (hfac : 0 ≤ fac)
    (hblk_props : ∀ b ∈ blks, 1 ≤ b.t ∧ b.t ≤ K ∧ b.sz = 2 ^ (K - b.t) ∧
      Disjoint (Finset.Ico b.leftStart (b.leftStart + b.sz))
               (Finset.Ico b.rightStart (b.rightStart + b.sz)))
    (hblks_per_t : ∀ t ∈ Finset.Icc 1 K, (blks.filter fun b ↦ b.t = t).length = 2 ^ t)
    (mv : Fin blks.length → ℕ) (hsum_mv : (∑ i : Fin blks.length, mv i) ≤ n) :
    (∑ i : Fin blks.length,
      fac * (max (mv i) blks[i.val].sz : ℝ) *
        Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ))) ≤
      fac * (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
  let R := blks.length
  let N := 2 ^ K
  have hratio_le : ∀ sz : ℕ, 1 ≤ sz → sz ≤ 2 * n →
      Real.sqrt ((sz : ℝ) / ((min S sz : ℕ) : ℝ)) ≤ 2 * Real.sqrt ((n : ℝ) / (S : ℝ)) := by
    intro sz hsz1 hsz2n
    by_cases hSsz : S ≤ sz
    · rw [min_eq_left hSsz]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hszr : (sz : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast (show sz ≤ 4 * n by omega)
      calc (sz : ℝ) / (S : ℝ) ≤ (4 * (n : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right hszr (by positivity)
        _ = 2 ^ 2 * ((n : ℝ) / (S : ℝ)) := by ring
    · rw [min_eq_right (le_of_not_ge hSsz), div_self (by positivity), Real.sqrt_one]
      have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (S : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((one_le_div (by positivity)).mpr (by exact_mod_cast hSn))
      linarith
  have hsz_sum : (∑ i : Fin R,
        (blks[i.val].sz : ℝ) *
          Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ))) ≤
      4 * (K : ℝ) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
    let fBlk : BipBlock → ℝ := fun b ↦
      (b.sz : ℝ) * Real.sqrt ((b.sz : ℝ) / ((min S b.sz : ℕ) : ℝ))
    have hpart_t : (∑ i : Fin R, fBlk blks[i.val]) =
        ∑ t ∈ Finset.Icc 1 K, ∑ i ∈ Finset.univ.filter (fun i : Fin R ↦ blks[i.val].t = t),
          fBlk blks[i.val] := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext i
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
          true_and, true_iff]
        obtain ⟨h1, h2, _, _⟩ := hblk_props blks[i.val] (List.getElem_mem i.isLt)
        exact ⟨_, ⟨h1, h2⟩, rfl⟩
      · intro t₁ _ t₂ _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hper_level : ∀ t ∈ Finset.Icc 1 K,
        (∑ i ∈ Finset.univ.filter (fun i : Fin R ↦ blks[i.val].t = t), fBlk blks[i.val]) ≤
          4 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
      intro t ht
      let sz := 2 ^ (K - t)
      have hsz_N : 2 ^ t * sz = N := by
        dsimp [sz, N]; rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp ht).2]
      have hsz1 : 1 ≤ sz := Nat.one_le_two_pow
      have hsz2n : sz ≤ 2 * n :=
        (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le K t)).trans hN_le_2n
      have hcard_t : (Finset.univ.filter fun i : Fin R ↦ blks[i.val].t = t).card = 2 ^ t := by
        rw [← hblks_per_t t ht]
        have haux : ∀ (l : List BipBlock),
            (Finset.univ.filter fun i : Fin l.length ↦ l[i.val].t = t).card =
              (l.filter fun b ↦ b.t = t).length := by
          intro l; induction l with
          | nil => simp
          | cons b rest ih =>
            have hcard_cons :
                (Finset.univ.filter fun i : Fin (b :: rest).length ↦ (b :: rest)[i.val].t =
                  t).card =
                  (Finset.univ.filter fun i : Fin (rest.length + 1) ↦
                    (b :: rest)[i.val].t = t).card := rfl
            have hsp := Fin.sum_univ_succ (n := rest.length)
              (fun i : Fin (rest.length + 1) ↦ if (b :: rest)[i.val].t = t then (1 : ℕ) else 0)
            rw [hcard_cons]
            simp only [Finset.card_filter] at hsp ih ⊢
            rw [hsp, List.filter_cons]
            by_cases hbt : b.t = t <;> simp [hbt, ih, add_comm]
        exact haux blks
      have hval_t : ∀ i ∈ Finset.univ.filter (fun i : Fin R ↦ blks[i.val].t = t),
          fBlk blks[i.val] =
            (sz : ℝ) * Real.sqrt ((sz : ℝ) / ((min S sz : ℕ) : ℝ)) := fun i hi ↦ by
        have he := (Finset.mem_filter.mp hi).2
        obtain ⟨_, _, hsze, _⟩ := hblk_props blks[i.val] (List.getElem_mem i.isLt)
        dsimp [fBlk, sz]; rw [hsze, he]
      rw [Finset.sum_congr rfl hval_t, Finset.sum_const, hcard_t, nsmul_eq_mul, ← mul_assoc]
      have hprod : ((2 ^ t : ℕ) : ℝ) * (sz : ℝ) = (N : ℝ) := by exact_mod_cast hsz_N
      rw [hprod]
      have hNr : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hN_le_2n
      have hn_sq : (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ)) =
          Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
        calc (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ))
            = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (S : ℝ)) := by
              rw [Real.sqrt_sq (Nat.cast_nonneg n)]
          _ = Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
              rw [← Real.sqrt_mul (sq_nonneg (n : ℝ))]; congr 1; ring
      calc (N : ℝ) * Real.sqrt ((sz : ℝ) / ((min S sz : ℕ) : ℝ))
          ≤ (2 * (n : ℝ)) * (2 * Real.sqrt ((n : ℝ) / (S : ℝ))) :=
            mul_le_mul hNr (hratio_le sz hsz1 hsz2n) (by positivity) (by positivity)
        _ = 4 * ((n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ))) := by ring
        _ = 4 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by rw [hn_sq]
    change (∑ i : Fin R, fBlk blks[i.val]) ≤ _
    rw [hpart_t]
    calc _ ≤ ∑ _t ∈ Finset.Icc 1 K, 4 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) :=
          Finset.sum_le_sum hper_level
      _ = ((Finset.Icc 1 K).card : ℝ) * (4 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ))) := by simp
      _ = 4 * (K : ℝ) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
          have hc : (Finset.Icc 1 K).card = K := by simp
          rw [hc]; ring
  have hmv_sum : (∑ i : Fin R,
        (mv i : ℝ) *
          Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ))) ≤
      2 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
    calc _ ≤ ∑ i : Fin R, (mv i : ℝ) * (2 * Real.sqrt ((n : ℝ) / (S : ℝ))) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          obtain ⟨_, _, hsze, _⟩ := hblk_props blks[i.val] (List.getElem_mem i.isLt)
          rw [hsze]
          exact hratio_le _ Nat.one_le_two_pow
            ((Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans hN_le_2n)
      _ = (∑ i : Fin R, (mv i : ℝ)) * (2 * Real.sqrt ((n : ℝ) / (S : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (n : ℝ) * (2 * Real.sqrt ((n : ℝ) / (S : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsum_mv) (by positivity)
      _ = 2 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
          have hsq : (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ)) =
              Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
            calc (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ))
                = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (S : ℝ)) := by
                  rw [Real.sqrt_sq (Nat.cast_nonneg n)]
              _ = Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
                  rw [← Real.sqrt_mul (sq_nonneg (n : ℝ))]; congr 1; ring
          rw [← mul_left_comm, hsq]
  have hle : ∀ i : Fin R,
      fac * (max (mv i) blks[i.val].sz : ℝ) *
          Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ)) ≤
        fac * ((mv i : ℝ) *
            Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ)) +
          (blks[i.val].sz : ℝ) *
            Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ))) := by
    intro i
    have hmax : (max (mv i) blks[i.val].sz : ℝ) ≤ (mv i : ℝ) + (blks[i.val].sz : ℝ) := by
      exact_mod_cast (show max (mv i) blks[i.val].sz ≤ mv i + blks[i.val].sz by
        rcases max_choice (mv i) blks[i.val].sz with h | h <;> omega)
    have hsq_nn : 0 ≤ Real.sqrt ((blks[i.val].sz : ℝ) /
        ((min S blks[i.val].sz : ℕ) : ℝ)) := Real.sqrt_nonneg _
    calc fac * (max (mv i) blks[i.val].sz : ℝ) * _
        ≤ fac * ((mv i : ℝ) + (blks[i.val].sz : ℝ)) * _ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax hfac) hsq_nn
      _ = _ := by ring
  calc (∑ i : Fin R, fac * (max (mv i) blks[i.val].sz : ℝ) *
          Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ)))
      ≤ fac * ((∑ i : Fin R, (mv i : ℝ) *
            Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ))) +
          (∑ i : Fin R, (blks[i.val].sz : ℝ) *
            Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ)))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hle i
    _ ≤ fac * (2 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) +
          4 * (K : ℝ) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hmv_sum hsz_sum) hfac
    _ ≤ fac * (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
        have hk4 : 2 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) +
            4 * (K : ℝ) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) ≤
            (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
          have hsq0 : 0 ≤ Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := Real.sqrt_nonneg _
          calc 2 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) +
                4 * (K : ℝ) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ))
              = (4 * (K : ℝ) + 2) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by ring
            _ ≤ (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) K]) hsq0
        exact (mul_le_mul_of_nonneg_left hk4 hfac).trans_eq (by ring)

private theorem exists_lifted_block_machine {obl : Bool} {C_S C_T : ℝ} {d_S d_T : ℕ}
    (hCS : 0 < C_S) (hCT : 0 < C_T)
    (hLD : ∀ (m : ℕ) (E : Type) [Fintype E] [DecidableEq E], 1 ≤ m →
      ∃ (S₀ T₀ : ℕ) (P : DecisionBranchingProgram (Fin m ⊕ Fin m) E),
        P.HasTimeSpace S₀ T₀ ∧
        (obl = true → P.IsOblivious) ∧
        P.Computes (listDistinctness (n := m) (D := E)) ∧
        (S₀ : ℝ) ≤ C_S * (Real.logb 2 ((m : ℝ) + (Fintype.card E : ℝ) + 2)) ^ d_S ∧
        (T₀ : ℝ) ≤ C_T * (m : ℝ) * (Real.logb 2 ((m : ℝ) + (Fintype.card E : ℝ) + 2)) ^ d_T)
    {n S K S₀ A_T : ℕ} (D : Type) [Fintype D] [DecidableEq D]
    (hn : 1 ≤ n) (hS : 1 ≤ S) (hK : Nat.log 2 n + 1 ≤ K) (hN_le_2n : 2 ^ K ≤ 2 * n)
    (hA_T : 1 ≤ A_T)
    (hS_if : obl = false → S = 1)
    (hS_ok0 : ∀ m, 1 ≤ m → m ≤ 4 * n →
      C_S * (Real.logb 2 ((m : ℝ) + ((Fintype.card D + 8 * n : ℕ) : ℝ) + 2)) ^ d_S ≤ (S₀ : ℝ))
    (hT_ok0 : ∀ h, 1 ≤ h → 2 ^ h ≤ 2 * n →
      C_T * ((2 * 2 ^ h : ℕ) : ℝ) *
        (Real.logb 2 (((2 * 2 ^ h : ℕ) : ℝ) + ((Fintype.card D + 8 * n : ℕ) : ℝ) + 2)) ^ d_T ≤
        ((A_T * 2 ^ h : ℕ) : ℝ))
    (blk : BipBlock)
    (hblk : 1 ≤ blk.t ∧ blk.t ≤ K ∧ blk.sz = 2 ^ (K - blk.t) ∧
      Disjoint (Finset.Ico blk.leftStart (blk.leftStart + blk.sz))
               (Finset.Ico blk.rightStart (blk.rightStart + blk.sz)))
    (rem : Fin n) :
    let Sblk_max := S * (S₀ + 16 * K * K) + 10 * K +
      Nat.log 2 (Fintype.card D + 8 * n + 1) + Nat.log 2 A_T + 16
    let fac : ℝ := 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ)
    let Sb := min S blk.sz
    ∃ (σi : Type) (hfi : Fintype σi)
      (Mi : AdaptiveQueryMachine σi (Fin n) D (Fin n × Fin n × D)),
      @Fintype.card σi hfi ≤ 2 ^ Sblk_max ∧
      ∀ a : Fin n → D,
        let m := min (rem.val + 1) (blockSelfCollisions a blk).card
        ∃ (t : ℕ) (sf : σi) (out : List (Fin n × Fin n × D)),
          Mi.runSteps a t Mi.init = (sf, out) ∧
          Mi.halted sf = true ∧
          out.Nodup ∧ out.length = m ∧ out.toFinset ⊆ blockSelfCollisions a blk ∧
          (t : ℝ) ≤ fac * (max m blk.sz : ℝ) * Real.sqrt ((blk.sz : ℝ) / (Sb : ℝ)) := by
  intro Sblk_max fac Sb
  rcases hblk with ⟨ht1, htK, hsz_eq, hdisj_b⟩
  have hsz1 : 1 ≤ blk.sz := hsz_eq ▸ Nat.one_le_two_pow
  have hsz_le_n : blk.sz ≤ n := by
    rw [hsz_eq]
    have : 2 * 2 ^ (K - blk.t) ≤ 2 ^ K := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  let Kb := Nat.log 2 blk.sz + 1
  have hKb_le : Kb ≤ K := (Nat.succ_le_succ (Nat.log_mono_right (b := 2) hsz_le_n)).trans hK
  let Nb := 2 ^ Kb
  have hNb_le : Nb ≤ 2 * blk.sz := by
    dsimp [Nb, Kb]; rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  let Db := PadDomain blk.sz D
  let Eb := PadDomain Nb Db
  have hcardEb : Fintype.card Eb ≤ Fintype.card D + 8 * n := by
    simp only [Eb, Db, card_padDomain]
    omega
  have hexP : ∀ h : ℕ, ∃ Ph : DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) Eb,
      1 ≤ h → h ≤ Kb →
        Ph.HasTimeSpace S₀ (A_T * 2 ^ h) ∧ (obl = true → Ph.IsOblivious) ∧
        Ph.Computes (listDistinctness (n := 2 ^ h) (D := Eb)) := by
    intro h
    by_cases hh : 1 ≤ h ∧ h ≤ Kb
    · rcases hh with ⟨h1, h2⟩
      have h2h : 2 ^ h ≤ 2 * n :=
        ((Nat.pow_le_pow_right (by norm_num) h2).trans hNb_le).trans (by omega)
      obtain ⟨Sh, Th, P0, hP0TS, hP0obl, hP0c, hSh, hTh⟩ :=
        hLD (2 ^ h) Eb (Nat.one_le_two_pow)
      have hlog_mono : Real.logb 2 (((2 ^ h : ℕ) : ℝ) + (Fintype.card Eb : ℝ) + 2) ≤
          Real.logb 2 (((2 * 2 ^ h : ℕ) : ℝ) + ((Fintype.card D + 8 * n : ℕ) : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by
          have hc : (Fintype.card Eb : ℝ) ≤ ((Fintype.card D + 8 * n : ℕ) : ℝ) := by
            exact_mod_cast hcardEb
          have hp : (0 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by positivity
          rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)
      have hnn : 0 ≤ Real.logb 2 (((2 ^ h : ℕ) : ℝ) + (Fintype.card Eb : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ h),
            Nat.cast_nonneg (α := ℝ) (Fintype.card Eb)])
      have h2h_pos : 1 ≤ 2 * 2 ^ h := by have := Nat.two_pow_pos h; omega
      have h2h_4n : 2 * 2 ^ h ≤ 4 * n := by omega
      have hSh_le : Sh ≤ S₀ := by
        refine Nat.cast_le (α := ℝ).mp (hSh.trans ?_)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hlog_mono d_S) hCS.le).trans
          (hS_ok0 (2 * 2 ^ h) h2h_pos h2h_4n)
      have hTh_le : Th ≤ A_T * 2 ^ h := by
        refine Nat.cast_le (α := ℝ).mp (hTh.trans ?_)
        calc C_T * ((2 ^ h : ℕ) : ℝ) *
              (Real.logb 2 (((2 ^ h : ℕ) : ℝ) + (Fintype.card Eb : ℝ) + 2)) ^ d_T
            ≤ C_T * ((2 * 2 ^ h : ℕ) : ℝ) *
                (Real.logb 2 (((2 * 2 ^ h : ℕ) : ℝ) +
                  ((Fintype.card D + 8 * n : ℕ) : ℝ) + 2)) ^ d_T := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hCT.le)
                (pow_le_pow_left₀ hnn hlog_mono d_T) (by positivity) (by positivity)
              exact_mod_cast (show 2 ^ h ≤ 2 * 2 ^ h by omega)
          _ ≤ ((A_T * 2 ^ h : ℕ) : ℝ) := hT_ok0 h h1 h2h
      exact ⟨P0, fun _ _ ↦ ⟨hP0TS.mono hSh_le hTh_le, hP0obl, hP0c⟩⟩
    · exact ⟨TerminalBranchingProgram.const false, fun h1 h2 ↦ (hh ⟨h1, h2⟩).elim⟩
  choose Pb hPb using hexP
  have hSb1 : 1 ≤ Sb := le_min hS hsz1
  have hSb_le : Sb ≤ blk.sz := min_le_right S blk.sz
  have hcardDb : Fintype.card Db + 2 * Nb + 1 ≤ Fintype.card D + 8 * n + 1 := by
    simp only [Db, card_padDomain]; omega
  cases obl with
  | false =>
    have hS1 : S = 1 := hS_if rfl
    have hSb_eq1 : Sb = 1 := le_antisymm ((min_le_left _ _).trans_eq hS1) hSb1
    obtain ⟨σi, hfi, Mraw, hσi, hruni⟩ :=
      exists_kListCollision_machine_adaptive (n := blk.sz) (k := rem.val + 1) (D := Db)
        hsz1 (Nat.succ_le_succ (Nat.zero_le _)) hA_T Pb
        (fun h h1 h2 ↦ (hPb h h1 h2).1)
    have hS_le : S₀ + 6 * Kb + Nat.log 2 (Fintype.card Db + 2 * Nb + 1) +
        Nat.log 2 A_T + 8 ≤ Sblk_max := by
      have hl : Nat.log 2 (Fintype.card Db + 2 * Nb + 1) ≤
          Nat.log 2 (Fintype.card D + 8 * n + 1) :=
        Nat.log_mono_right hcardDb
      have h1 : S₀ + 16 * K * K ≤ S * (S₀ + 16 * K * K) :=
        le_mul_of_one_le_left (Nat.zero_le _) hS
      dsimp [Sblk_max]; omega
    refine ⟨σi, hfi, liftBlockMachine hn blk Mraw,
      hσi.trans (Nat.pow_le_pow_right (by norm_num) hS_le), fun a ↦ ?_⟩
    obtain ⟨hceq, hlift⟩ := liftBlockMachine_spec (k := rem.val + 1) hn blk hdisj_b Mraw a
    obtain ⟨t, sf, out, hr, hh, hnd, hlen, hsp, ht⟩ := hruni _ _
      (fun h s s' hs hs' h1 h2 ↦ ((TerminalBranchingProgram.computes_iff _).mp
        (hPb h h1 h2).2.2) _)
    obtain ⟨out', hr', hh', hnd', hlen', hsub'⟩ := hlift hr hh hnd hlen hsp.1
    refine ⟨t, sf, out', hr', hh', hnd', hlen', hsub', ?_⟩
    rw [hceq] at ht
    rw [hSb_eq1, Nat.cast_one, div_one]
    refine ht.trans ?_
    have hfac : 32 * ((Kb : ℝ) + 1) * (A_T : ℝ) ≤ fac := by
      dsimp only [fac]
      have hKbr : (Kb : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hKb_le
      have hsq : (Kb : ℝ) + 1 ≤ ((K : ℝ) + 1) ^ 2 :=
        hKbr.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) K]) (by norm_num))
      calc 32 * ((Kb : ℝ) + 1) * (A_T : ℝ)
          ≤ 2048 * ((Kb : ℝ) + 1) * (A_T : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
              (Nat.cast_nonneg A_T)
        _ ≤ 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (by norm_num))
              (Nat.cast_nonneg A_T)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfac (by positivity)) (Real.sqrt_nonneg _)
  | true =>
    obtain ⟨σi, hfi, Mraw, hσi, hruni⟩ :=
      exists_kListCollision_machine_oblivious (n := blk.sz) (k := rem.val + 1) (S := Sb)
        (D := Db) hsz1 (Nat.succ_le_succ (Nat.zero_le _)) hSb1 hSb_le hA_T Pb
        (fun h h1 h2 ↦ (hPb h h1 h2).1) (fun h h1 h2 ↦ (hPb h h1 h2).2.1 rfl)
    have hS_le : Sb * (S₀ + 16 * Kb * Kb) + 10 * Kb +
        Nat.log 2 (Fintype.card Db + 2 * Nb + 1) + Nat.log 2 A_T + 16 ≤ Sblk_max := by
      have hl : Nat.log 2 (Fintype.card Db + 2 * Nb + 1) ≤
          Nat.log 2 (Fintype.card D + 8 * n + 1) :=
        Nat.log_mono_right hcardDb
      have h1 : Sb * (S₀ + 16 * Kb * Kb) ≤ S * (S₀ + 16 * K * K) :=
        Nat.mul_le_mul (min_le_left S blk.sz)
          (Nat.add_le_add_left
            (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hKb_le) hKb_le) S₀)
      dsimp [Sblk_max]; omega
    refine ⟨σi, hfi, liftBlockMachine hn blk Mraw,
      hσi.trans (Nat.pow_le_pow_right (by norm_num) hS_le), fun a ↦ ?_⟩
    obtain ⟨hceq, hlift⟩ := liftBlockMachine_spec (k := rem.val + 1) hn blk hdisj_b Mraw a
    obtain ⟨t, sf, out, hr, hh, hnd, hlen, hsp, ht⟩ := hruni _ _
      (fun h s s' hs hs' h1 h2 ↦ ((TerminalBranchingProgram.computes_iff _).mp
        (hPb h h1 h2).2.2) _)
    obtain ⟨out', hr', hh', hnd', hlen', hsub'⟩ := hlift hr hh hnd hlen hsp.1
    refine ⟨t, sf, out', hr', hh', hnd', hlen', hsub', ?_⟩
    rw [hceq] at ht
    refine ht.trans ?_
    have hKbr : (Kb : ℝ) + 1 ≤ (K : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hKb_le
    have hfac : 2048 * ((Kb : ℝ) + 1) ^ 2 * (A_T : ℝ) ≤ fac := by
      dsimp only [fac]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hKbr 2) (by norm_num))
        (Nat.cast_nonneg A_T)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hfac (by positivity)) (Real.sqrt_nonneg _)

/-- **Theorem 4.4 (`\label{thm:ld}`, `main.tex:418-433`).**
1. *(Adaptive `LD` → `n`-Collision)*: If `ListDistinctness` can be solved deterministically with
   space `Õ(1)` and time `Õ(n)`, then over any polynomial-size domain `|D| ≤ C_D · (n + 2)^d_D`,
   the relational `n`-Collision problem can be solved deterministically with space `Õ(1)` and
   time `Õ(n^(3 / 2))`.
2. *(Oblivious `LD` → `n`-Collision tradeoff)*: Furthermore, if the deterministic algorithm for
   `ListDistinctness` is oblivious, then for every `1 ≤ S ≤ n`, there is a deterministic
   (non-oblivious) algorithm solving `n`-Collision with space `Õ(S)` and time `Õ(√(n³ / S))`. -/
theorem thm_ld {C_D : ℝ} {d_D : ℕ} (hCD : 0 < C_D) :
    (HasPolylogDetLD false →
      ∃ (C_S' C_T' : ℝ) (d_S' d_T' : ℕ), 0 < C_S' ∧ 0 < C_T' ∧
        ∀ (n : ℕ) (D : Type) [Fintype D] [DecidableEq D],
          1 ≤ n → (Fintype.card D : ℝ) ≤ C_D * ((n : ℝ) + 2) ^ d_D →
          ∃ (S' T' : ℕ)
            (Q : LayeredBranchingProgram (Fin n) D (Fin n × Fin n × D)),
            Q.HasTimeSpace S' T' ∧
            SolvesNCollision Q ∧
            (S' : ℝ) ≤ C_S' * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' ∧
            (T' : ℝ) ≤ C_T' * (n : ℝ) ^ ((3 : ℝ) / 2) *
              (Real.logb 2 ((n : ℝ) + 2)) ^ d_T') ∧
    (HasPolylogDetLD true →
      ∃ (C_S' C_T' : ℝ) (d_S' d_T' : ℕ), 0 < C_S' ∧ 0 < C_T' ∧
        ∀ (n S : ℕ) (D : Type) [Fintype D] [DecidableEq D],
          1 ≤ n → 1 ≤ S → S ≤ n → (Fintype.card D : ℝ) ≤ C_D * ((n : ℝ) + 2) ^ d_D →
          ∃ (S' T' : ℕ)
            (Q : LayeredBranchingProgram (Fin n) D (Fin n × Fin n × D)),
            Q.HasTimeSpace S' T' ∧
            SolvesNCollision Q ∧
            (S' : ℝ) ≤ C_S' * (S : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' ∧
            (T' : ℝ) ≤ C_T' * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) *
              (Real.logb 2 ((n : ℝ) + 2)) ^ d_T') := by
  -- Unified construction parameterized by `(oblivious : Bool)`: at `oblivious = false` we take
  -- `S = 1` (`S' = Õ(1)`, `√(n³ / 1) = n^(3/2)`); at `oblivious = true` we take any `1 ≤ S ≤ n`!
  have hunified : ∀ (obl : Bool), HasPolylogDetLD obl →
      ∃ (C_S' C_T' : ℝ) (d_S' d_T' : ℕ), 0 < C_S' ∧ 0 < C_T' ∧
        ∀ (n S : ℕ) (D : Type) [Fintype D] [DecidableEq D],
          1 ≤ n → 1 ≤ S → S ≤ n → (obl = false → S = 1) →
          (Fintype.card D : ℝ) ≤ C_D * ((n : ℝ) + 2) ^ d_D →
          ∃ (S' T' : ℕ)
            (Q : LayeredBranchingProgram (Fin n) D (Fin n × Fin n × D)),
            Q.HasTimeSpace S' T' ∧
            SolvesNCollision Q ∧
            (S' : ℝ) ≤ C_S' * (S : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' ∧
            (T' : ℝ) ≤ C_T' * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) *
              (Real.logb 2 ((n : ℝ) + 2)) ^ d_T' := by
    rintro obl ⟨C_S, C_T, d_S, d_T, hCS, hCT, hLD⟩
    obtain ⟨C_L, hCL1, hlogD⟩ := logb_subinstance_le (d_D := d_D) hCD
    obtain ⟨B_S, B_T, e_S, e_T, _, hBT1, hbud⟩ :=
      uniform_level_budgets (d_S := d_S) (d_T := d_T) hCS hCT hCD
    let d_S' : ℕ := max 2 e_S
    let d_T' : ℕ := e_T + 3
    let C_S' : ℝ := 3 * B_T + C_L + 120
    let C_T' : ℝ := 2048 * 9 * 16 * B_T + 10
    refine ⟨C_S', C_T', d_S', d_T', by positivity, by positivity,
      fun n S D _ _ hn hS hSn hS_if hD ↦ ?_⟩
    let K : ℕ := Nat.log 2 n + 1
    let N : ℕ := 2 ^ K
    have hn_le_N : n ≤ N := (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
    have hN_le_2n : N ≤ 2 * n := by
      dsimp [N, K]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    let L : ℝ := Real.logb 2 ((n : ℝ) + 2)
    have hL1 : (1 : ℝ) ≤ L := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ L := Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hKL : (K : ℝ) ≤ 2 * L := by
      have := natLog_le_logb_add_two n; dsimp [K, L]; push_cast; linarith
    -- Uniform `(S₀, A_T)` covering every doubly-padded domain `|E| ≤ |D| + 8 * n`!
    set S₀ := ⌈C_S * (B_S * L) ^ d_S⌉₊
    set A_T := max 1 ⌈2 * C_T * (B_S * L) ^ d_T⌉₊
    have hbud0 := hbud n (Fintype.card D) (Fintype.card D + 8 * n) hn le_rfl hD
    rcases hbud0 with ⟨hS_ok0, hT_ok0, hS0_ub, hAT_ub, hlogA_ub⟩
    let blks := dyadicBipBlocks K
    obtain ⟨hblk_props, hblks_len, hblks_per_t, hblks_cov, hblks_pw⟩ :=
      dyadicBipBlocks_partition hn_le_N
    let R : ℕ := blks.length
    have hR_pos : 0 < R := by
      have h1 : 1 ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [K]; omega⟩
      have hlen1 : ((blks).filter fun b ↦ b.t = 1).length = 2 ^ 1 := hblks_per_t 1 h1
      have hle := List.length_filter_le (fun b ↦ b.t = 1) blks
      dsimp [R]; omega
    have hR_le : R ≤ 4 * n :=
      (hblks_len.trans (Nat.mul_le_mul_left 2 hN_le_2n)).trans_eq (by ring)
    let Sblk_max : ℕ := S * (S₀ + 16 * K * K) + 10 * K +
      Nat.log 2 (Fintype.card D + 8 * n + 1) + Nat.log 2 A_T + 16
    let fac : ℝ := 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ)
    have hex_blk : ∀ (i : Fin R) (rem : Fin n),
        let blk := blks[i.val]
        let Sb := min S blk.sz
        ∃ (σi : Type) (hfi : Fintype σi)
          (Mi : AdaptiveQueryMachine σi (Fin n) D (Fin n × Fin n × D)),
          @Fintype.card σi hfi ≤ 2 ^ Sblk_max ∧
          ∀ a : Fin n → D,
            let m := min (rem.val + 1) (blockSelfCollisions a blk).card
            ∃ (t : ℕ) (sf : σi) (out : List (Fin n × Fin n × D)),
              Mi.runSteps a t Mi.init = (sf, out) ∧
              Mi.halted sf = true ∧
              out.Nodup ∧ out.length = m ∧ out.toFinset ⊆ blockSelfCollisions a blk ∧
              (t : ℝ) ≤ fac * (max m blk.sz : ℝ) * Real.sqrt ((blk.sz : ℝ) / (Sb : ℝ)) :=
      fun i rem ↦ exists_lifted_block_machine hCS hCT hLD D hn hS le_rfl hN_le_2n
        (le_max_left 1 _) hS_if hS_ok0 hT_ok0 blks[i.val]
        (hblk_props blks[i.val] (List.getElem_mem i.isLt)) rem
    choose σi hfi Mi hσi hMi using hex_blk
    let instFinσi : ∀ p : Fin R × Fin n, Fintype (σi p.1 p.2) := fun p ↦ hfi p.1 p.2
    let Mc := chainQuotaMachines hR_pos hn ⟨0, hn⟩ σi Mi
    let S' : ℕ := Sblk_max + 4 * K + 4
    let T' : ℕ := ⌈(R : ℝ) + fac * (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ))⌉₊
    have hcard_chain : Fintype.card (Bool × Fin (n + 1) × (Σ p : Fin R × Fin n, σi p.1 p.2)) ≤
        2 ^ S' := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_sigma]
      have hsig : (∑ p : Fin R × Fin n, Fintype.card (σi p.1 p.2)) ≤ R * n * 2 ^ Sblk_max := by
        calc _ ≤ ∑ _p : Fin R × Fin n, 2 ^ Sblk_max := Finset.sum_le_sum fun p _ ↦ hσi p.1 p.2
          _ = R * n * 2 ^ Sblk_max := by simp
      have hn1 : n + 1 ≤ 2 ^ K := Nat.lt_pow_succ_log_self Nat.one_lt_two n
      have hR2 : R ≤ 2 ^ (K + 1) := by rw [pow_succ']; exact hblks_len
      calc 2 * ((n + 1) * ∑ p : Fin R × Fin n, Fintype.card (σi p.1 p.2))
          ≤ 2 ^ 1 * (2 ^ K * (2 ^ (K + 1) * 2 ^ K * 2 ^ Sblk_max)) :=
            Nat.mul_le_mul le_rfl (Nat.mul_le_mul hn1
              (hsig.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hR2 hn_le_N))))
        _ = 2 ^ (1 + (K + ((K + 1) + K + Sblk_max))) := by
            repeat rw [← pow_add]
        _ = 2 ^ (Sblk_max + 3 * K + 2) := by congr 1; ring
        _ ≤ 2 ^ S' := Nat.pow_le_pow_right (by norm_num) (by dsimp [S']; omega)
    let Q := Mc.toLayeredBP T' ⟨0, hn⟩
    refine ⟨S', T', Q, Mc.hasTimeSpace_toLayeredBP _ hcard_chain le_rfl, ?_, ?_, ?_⟩
    · -- Correctness + dynamic time bound `∑ max(m_i, sz_i) √(sz_i / min(S, sz_i)) ≤ Õ(√(n³/S))`.
      refine Q.computesSetRel_iff.mpr fun a ↦ ?_
      let C : Fin R → Finset (Fin n × Fin n × D) := fun i ↦ blockSelfCollisions a blks[i.val]
      have hC_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin R)) C := by
        intro i₁ _ i₂ _ hne
        refine Finset.disjoint_left.mpr fun tr h1 h2 ↦ hne ?_
        rcases (mem_blockSelfCollisions_iff.mp h1).2 with ⟨a1, a2, a3, a4⟩
        rcases (mem_blockSelfCollisions_iff.mp h2).2 with ⟨b1, b2, b3, b4⟩
        by_contra hne'
        have hval_ne : i₁.val ≠ i₂.val := fun e ↦ hne' (Fin.ext e)
        rcases lt_or_gt_of_ne hval_ne with hlt | hlt
        · exact (List.pairwise_iff_getElem.mp hblks_pw) i₁.val i₂.val i₁.isLt i₂.isLt hlt
            tr.1.val tr.2.1.val ⟨Finset.mem_Ico.mpr ⟨a1, a2⟩, Finset.mem_Ico.mpr ⟨a3, a4⟩,
              Finset.mem_Ico.mpr ⟨b1, b2⟩, Finset.mem_Ico.mpr ⟨b3, b4⟩⟩
        · exact (List.pairwise_iff_getElem.mp hblks_pw) i₂.val i₁.val i₂.isLt i₁.isLt hlt
            tr.1.val tr.2.1.val ⟨Finset.mem_Ico.mpr ⟨b1, b2⟩, Finset.mem_Ico.mpr ⟨b3, b4⟩,
              Finset.mem_Ico.mpr ⟨a1, a2⟩, Finset.mem_Ico.mpr ⟨a3, a4⟩⟩
      have hC_union : Finset.univ.biUnion C = allSelfCollisions a := by
        ext ⟨u, v, d⟩
        simp only [C, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_blockSelfCollisions_iff]
        constructor
        · rintro ⟨_, hm, _⟩; exact hm
        · intro hm
          have huv : u ≠ v := (mem_allSelfCollisions_iff.mp hm).1
          obtain ⟨blk, hbm, huI, hvI⟩ := hblks_cov u v huv
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hbm
          rcases Finset.mem_Ico.mp huI with ⟨h1, h2⟩
          rcases Finset.mem_Ico.mp hvI with ⟨h3, h4⟩
          exact ⟨⟨idx, hidx⟩, hm, h1, h2, h3, h4⟩
      let timeBd : Fin R → ℕ → ℝ := fun i m ↦
        fac * (max m blks[i.val].sz : ℝ) *
          Real.sqrt ((blks[i.val].sz : ℝ) / ((min S blks[i.val].sz : ℕ) : ℝ))
      obtain ⟨T_act, sf, out, mv, hr, hhalt, hsub, hcard_out, hsum_mv, hT_act⟩ :=
        chainQuotaMachines_spec hR_pos hn ⟨0, hn⟩ σi Mi C hC_disj a timeBd
          (fun i m ↦ by dsimp [timeBd, fac]; positivity) (fun i rem ↦ hMi i rem a)
      have htot_sum : (∑ i : Fin R, timeBd i (mv i)) ≤
          fac * (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) :=
        dyadic_block_time_sum_le hS hSn hN_le_2n (by dsimp [fac]; positivity)
          hblk_props hblks_per_t mv hsum_mv
      have hT_le : T_act ≤ T' :=
        Nat.cast_le (α := ℝ).mp ((hT_act.trans (add_le_add le_rfl htot_sum)).trans (Nat.le_ceil _))
      change (Mc.toLayeredBP T' ⟨0, hn⟩).pathOutputs a ⊆ allSelfCollisions a ∧
        ((Mc.toLayeredBP T' ⟨0, hn⟩).pathOutputs a).card = min n (allSelfCollisions a).card
      rw [Mc.pathOutputs_toLayeredBP,
        Mc.runSteps_eq_of_halted_le _ _ hT_le (by rw [hr]; exact hhalt), hr]
      dsimp only
      rw [hC_union] at hsub hcard_out
      exact ⟨hsub, hcard_out⟩
    · -- Space bound `S' ≤ C_S' * S * L ^ d_S'`.
      clear Q hcard_chain Mc instFinσi hMi hσi Mi hfi σi
      have hlogE : (Nat.log 2 (Fintype.card D + 8 * n + 1) : ℝ) ≤ C_L * L := by
        refine ((natLog_le_logb_add_two _).trans
          (Real.logb_le_logb_of_le (by norm_num) (by positivity)
            (show ((Fintype.card D + 8 * n + 1 : ℕ) : ℝ) + 2 ≤
              ((1 : ℕ) : ℝ) + ((Fintype.card D + 8 * n : ℕ) : ℝ) + 2 by push_cast; linarith))).trans
          (hlogD (m := 1) (cardD := Fintype.card D) (cardE := Fintype.card D + 8 * n)
            hn (by omega) le_rfl hD)
      have hSr : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      have hp2 : L ^ 2 ≤ L ^ d_S' := pow_le_pow_right₀ hL1 (le_max_left 2 e_S)
      have hp1 : L ≤ L ^ d_S' := (le_self_pow₀ hL1 (by norm_num)).trans hp2
      have hpe : L ^ e_S ≤ L ^ d_S' := pow_le_pow_right₀ hL1 (le_max_right 2 e_S)
      have hK2 : 16 * (K : ℝ) * (K : ℝ) ≤ 64 * L ^ d_S' := by
        have hkk : (K : ℝ) * (K : ℝ) ≤ 4 * L ^ 2 :=
          (mul_self_le_mul_self (Nat.cast_nonneg K) hKL).trans_eq (by ring)
        linarith
      have hS0' : (S₀ : ℝ) ≤ B_T * L ^ d_S' :=
        hS0_ub.trans (mul_le_mul_of_nonneg_left hpe (by positivity))
      have hhead : (S : ℝ) * ((S₀ : ℝ) + 16 * (K : ℝ) * (K : ℝ)) ≤
          (B_T + 64) * (S : ℝ) * L ^ d_S' :=
        (mul_le_mul_of_nonneg_left
          (show (S₀ : ℝ) + 16 * (K : ℝ) * (K : ℝ) ≤ (B_T + 64) * L ^ d_S' by linarith)
          (Nat.cast_nonneg S)).trans_eq (by ring)
      have htail : 14 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 8 * n + 1) : ℝ) +
          (Nat.log 2 A_T : ℝ) + 20 ≤ (C_L + 2 * B_T + 48) * (S : ℝ) * L ^ d_S' := by
        have h1 : 14 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 8 * n + 1) : ℝ) +
            (Nat.log 2 A_T : ℝ) + 20 ≤ (C_L + 2 * B_T + 48) * L ^ d_S' :=
          (by linarith : _ ≤ (C_L + 2 * B_T + 48) * L).trans
            (mul_le_mul_of_nonneg_left hp1 (by positivity))
        calc _ ≤ (C_L + 2 * B_T + 48) * 1 * L ^ d_S' := by linarith
          _ ≤ (C_L + 2 * B_T + 48) * (S : ℝ) * L ^ d_S' := by gcongr
      have hSc : (S' : ℝ) = (S : ℝ) * ((S₀ : ℝ) + 16 * (K : ℝ) * (K : ℝ)) +
          (14 * (K : ℝ) + (Nat.log 2 (Fintype.card D + 8 * n + 1) : ℝ) +
            (Nat.log 2 A_T : ℝ) + 20) := by dsimp [S', Sblk_max]; push_cast; ring
      calc (S' : ℝ)
          ≤ (B_T + 64) * (S : ℝ) * L ^ d_S' +
              (C_L + 2 * B_T + 48) * (S : ℝ) * L ^ d_S' := by
            rw [hSc]; exact add_le_add hhead htail
        _ = (3 * B_T + C_L + 112) * ((S : ℝ) * L ^ d_S') := by ring
        _ ≤ (3 * B_T + C_L + 120) * ((S : ℝ) * L ^ d_S') :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C_S' * (S : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ d_S' := by dsimp [C_S', L]; ring
    · -- Time bound `T' ≤ C_T' * √(n³ / S) * L ^ d_T'`.
      clear Q hcard_chain Mc instFinσi hMi hσi Mi hfi σi
      have hsq_ge_n : (n : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ (by positivity)]
        have hSnr : (S : ℝ) ≤ (n : ℝ) := by exact_mod_cast hSn
        have hn2 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
        calc (n : ℝ) ^ 2 * (S : ℝ) ≤ (n : ℝ) ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hSnr hn2
          _ = (n : ℝ) ^ 3 := by ring
      have hLd : (1 : ℝ) ≤ L ^ d_T' := one_le_pow₀ hL1
      have hR_ub : (R : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' := by
        have hRr : (R : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hR_le
        calc (R : ℝ) ≤ 4 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * 1 := by linarith
          _ ≤ 4 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' := by gcongr
      have hK1 : ((K : ℝ) + 1) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
      have hK4 : 4 * (K : ℝ) + 4 ≤ 16 * L := by linarith
      have hfac_ub : fac * (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) ≤
          2048 * 9 * 16 * B_T * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' := by
        dsimp only [fac]
        calc 2048 * ((K : ℝ) + 1) ^ 2 * (A_T : ℝ) * (4 * (K : ℝ) + 4) *
              Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ))
            ≤ 2048 * (9 * L ^ 2) * (B_T * L ^ e_T) * (16 * L) *
                Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) := by gcongr
          _ = 2048 * 9 * 16 * B_T * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' := by
              dsimp [d_T']; rw [show e_T + 3 = e_T + 2 + 1 by omega, pow_succ, pow_add]; ring
      have hceil : (T' : ℝ) ≤ (R : ℝ) +
          fac * (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) + 1 :=
        (Nat.ceil_lt_add_one (show 0 ≤ (R : ℝ) +
          fac * (4 * (K : ℝ) + 4) * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) by
            dsimp [fac]; positivity)).le
      have h1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' :=
        one_le_mul_of_one_le_of_one_le ((show (1 : ℝ) ≤ n by exact_mod_cast hn).trans hsq_ge_n) hLd
      calc (T' : ℝ)
          ≤ 4 * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' +
              2048 * 9 * 16 * B_T * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' +
              Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T' := by linarith
        _ = (2048 * 9 * 16 * B_T + 5) * (Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T') := by ring
        _ ≤ (2048 * 9 * 16 * B_T + 10) * (Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) * L ^ d_T') :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C_T' * Real.sqrt ((n : ℝ) ^ 3 / (S : ℝ)) *
              (Real.logb 2 ((n : ℝ) + 2)) ^ d_T' := by dsimp [C_T', L]; ring
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨CS, CT, dS, dT, hCS, hCT, hub⟩ := hunified false h0
    refine ⟨CS, CT, dS, dT, hCS, hCT, fun n D _ _ hn hD ↦ ?_⟩
    obtain ⟨S', T', Q, hQTS, hQc, hS', hT'⟩ := hub n 1 D hn le_rfl hn (fun _ ↦ rfl) hD
    have h32 : Real.sqrt ((n : ℝ) ^ 3 / (1 : ℝ)) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [div_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 3,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1; norm_num
    rw [Nat.cast_one] at hS' hT'
    rw [h32] at hT'
    exact ⟨S', T', Q, hQTS, hQc, by simpa using hS', hT'⟩
  · obtain ⟨CS, CT, dS, dT, hCS, hCT, hub⟩ := hunified true h1
    exact ⟨CS, CT, dS, dT, hCS, hCT, fun n S D _ _ hn hS hSn hD ↦
      hub n S D hn hS hSn (fun h ↦ by cases h) hD⟩

/-! ### Unconditional non-degenerate witnesses for Algorithms 2 & 3 (Theorems 4.3 & 4.4) -/

/-- Canonical `(2 * m)`-step deterministic oblivious decision branching program computing
`listDistinctness` on `Fin m ⊕ Fin m → E` by reading all `2 * m` entries. -/
private noncomputable def fullReadLDBP (m : ℕ) (E : Type*) [Fintype E] [DecidableEq E]
    (e₀ : E) : DecisionBranchingProgram (Fin m ⊕ Fin m) E :=
  let St := (Fin m → E) × (Fin m → E)
  let eq := Fintype.equivFin St
  { time := 2 * m
    width := fun _ ↦ Fintype.card St
    start := eq (fun _ ↦ e₀, fun _ ↦ e₀)
    query := fun t _ ↦
      if h : t.val < m then Sum.inl ⟨t.val, h⟩ else Sum.inr ⟨t.val - m, by omega⟩
    step := fun t v d ↦
      let s := eq.symm v
      eq (if h : t.val < m then (Function.update s.1 ⟨t.val, h⟩ d, s.2)
          else (s.1, Function.update s.2 ⟨t.val - m, by omega⟩ d))
    output := fun v ↦ listDistinctness (Sum.elim (eq.symm v).1 (eq.symm v).2) }

private noncomputable def decodeLDState {m : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {e₀ : E} {t : Fin ((fullReadLDBP m E e₀).time + 1)}
    (v : Fin ((fullReadLDBP m E e₀).width t)) : (Fin m → E) × (Fin m → E) :=
  (Fintype.equivFin ((Fin m → E) × (Fin m → E))).symm v

private theorem fullReadLDBP_spec (m : ℕ) (E : Type*) [Fintype E] [DecidableEq E] (e₀ : E) :
    let P := fullReadLDBP m E e₀
    P.IsOblivious ∧ P.Computes (listDistinctness (n := m) (D := E)) ∧
      P.HasTimeSpace (Nat.log 2 (Fintype.card ((Fin m → E) × (Fin m → E))) + 1) (2 * m) := by
  intro P
  refine ⟨(TerminalBranchingProgram.isOblivious_iff P).mpr fun _ _ _ ↦ rfl,
    (TerminalBranchingProgram.computes_iff P).mpr fun x ↦ ?_,
    (TerminalBranchingProgram.hasTimeSpace_iff P).mpr
      ⟨le_rfl, fun _ ↦ (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le⟩⟩
  have hPt : P.time = 2 * m := rfl
  have hstep : ∀ (t : Fin P.time),
      decodeLDState (P.stateAt x t.succ) =
      let s := decodeLDState (P.stateAt x t.castSucc)
      if h : t.val < m then (Function.update s.1 ⟨t.val, h⟩ (x (Sum.inl ⟨t.val, h⟩)), s.2)
      else
        let jr : Fin m := ⟨t.val - m, by have ht : t.val < 2 * m := t.isLt; omega⟩
        (s.1, Function.update s.2 jr (x (Sum.inr jr))) := by
    intro t
    rw [TerminalBranchingProgram.stateAt_succ]
    dsimp only [P, decodeLDState, fullReadLDBP]
    rw [Equiv.symm_apply_apply]
    by_cases h : t.val < m <;> simp [h]
  have htrack : ∀ (r : ℕ) (hr : r ≤ P.time),
      let s := decodeLDState (P.stateAt x ⟨r, Nat.lt_succ_of_le hr⟩)
      (∀ i : Fin m, i.val < r → s.1 i = x (Sum.inl i)) ∧
      (∀ j : Fin m, m + j.val < r → s.2 j = x (Sum.inr j)) := by
    intro r hr
    induction r with
    | zero =>
      dsimp only
      simp
    | succ r ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hr)
      let tr : Fin P.time := ⟨r, hr⟩
      have hst : decodeLDState (P.stateAt x ⟨r + 1, Nat.lt_succ_of_le hr⟩) =
          decodeLDState (P.stateAt x tr.succ) := rfl
      dsimp only
      rw [hst, hstep tr]
      have htr_val : tr.val = r := rfl
      by_cases hlt : r < m
      · have htr_lt : tr.val < m := hlt
        rw [dite_eq_left htr_lt]
        dsimp only
        refine ⟨fun i hi ↦ ?_, fun _ hj ↦ (by omega : False).elim⟩
        by_cases hir : i.val = r
        · have hie : i = ⟨tr.val, htr_lt⟩ := Fin.ext hir
          rw [hie, Function.update_self]
        · have hne : i ≠ ⟨tr.val, htr_lt⟩ := fun e ↦ hir (congrArg Fin.val e)
          rw [Function.update_of_ne hne]; exact ih1 i (by omega)
      · have htr_nlt : ¬(tr.val < m) := hlt
        rw [dite_eq_right htr_nlt]
        dsimp only
        let jr : Fin m := ⟨tr.val - m, by omega⟩
        refine ⟨fun i _ ↦ ih1 i (by have := i.isLt; omega), fun j hj ↦ ?_⟩
        by_cases hjr : j.val = r - m
        · have hje : j = jr := Fin.ext hjr
          rw [hje, Function.update_self]
        · have hne : j ≠ jr := fun e ↦ hjr (congrArg Fin.val e)
          rw [Function.update_of_ne hne]; exact ih2 j (by omega)
  obtain ⟨h1, h2⟩ := htrack P.time le_rfl
  change listDistinctness
    (Sum.elim
      (decodeLDState (P.stateAt x ⟨P.time, Nat.lt_succ_of_le le_rfl⟩)).1
      (decodeLDState (P.stateAt x ⟨P.time, Nat.lt_succ_of_le le_rfl⟩)).2) =
    listDistinctness x
  congr 1; funext z
  cases z with
  | inl i => exact h1 i (by have := i.isLt; omega)
  | inr j => exact h2 j (by have := j.isLt; omega)

/-- **Unconditional Non-Degenerate Witness for Algorithms 2 & 3 (`thm_ed`, `thm_ld`).**
For every `n ≥ 4` and space `1 ≤ S ≤ n`, instantiating `exists_kListCollision_machine_oblivious`
with `fullReadLDBP` yields a concrete deterministic layered branching program solving
`SetCollision` on duplicate-free lists over `Fin (2 * n)` (including non-trivial lists with `n / 2`
collisions), AND chaining it across `dyadicBipBlocks` solves relational `n`-Collision on all
inputs `a : Fin n → Fin n` (including inputs with `> n` self-collisions). -/
theorem thm_ed_ld_nonvacuity {n S : ℕ} (hn : 4 ≤ n) (hS : 1 ≤ S) (hSn : S ≤ n) :
    (∃ (A B : Fin n → Fin (2 * n))
        (Q : LayeredBranchingProgram (Fin n ⊕ Fin n) (Fin (2 * n))
          (Fin n × Fin n × Fin (2 * n))),
      Function.Injective A ∧ Function.Injective B ∧
      2 ≤ (setCollision A B).card ∧
      ComputesSetCollision Q ∧
      Q.pathOutputs (Sum.elim A B) = setCollision A B) ∧
    (∃ (a : Fin n → Fin n),
      n < (allSelfCollisions a).card ∧
      ∃ Y : Finset (Fin n × Fin n × Fin n), IsNCollisionOutput a Y ∧ Y.card = n) := by
  constructor
  · let K := Nat.log 2 n + 1
    let N := 2 ^ K
    let E := PadDomain N (Fin (2 * n))
    let e₀ : E := Sum.inl ⟨0, by omega⟩
    let Smax := Nat.log 2 (Fintype.card ((Fin N → E) × (Fin N → E))) + 1
    let P : (h : ℕ) → DecisionBranchingProgram (Fin (2 ^ h) ⊕ Fin (2 ^ h)) E :=
      fun h ↦ fullReadLDBP (2 ^ h) E e₀
    have hPTS : ∀ h, 1 ≤ h → h ≤ K → (P h).HasTimeSpace Smax (2 * 2 ^ h) := by
      intro h _ hhK
      have hcard_le : Fintype.card ((Fin (2 ^ h) → E) × (Fin (2 ^ h) → E)) ≤
          Fintype.card ((Fin N → E) × (Fin N → E)) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        have hp : 2 ^ h ≤ N := Nat.pow_le_pow_right (by norm_num) hhK
        have hE1 : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hE1 hp) (Nat.pow_le_pow_right hE1 hp)
      exact (fullReadLDBP_spec (2 ^ h) E e₀).2.2.mono
        (Nat.succ_le_succ (Nat.log_mono_right hcard_le)) le_rfl
    obtain ⟨σ, hfin, M, _, hrun⟩ :=
      exists_kListCollision_machine_oblivious (n := n) (k := n) (S := S) (A_T := 2)
        (D := Fin (2 * n)) (by omega) (by omega) hS hSn (by norm_num) P hPTS
        (fun h _ _ ↦ (fullReadLDBP_spec (2 ^ h) E e₀).1)
    let _ : Fintype σ := hfin
    let T' := ⌈2048 * ((K : ℝ) + 1) ^ 2 * ((2 : ℕ) : ℝ) * (n : ℝ) * Real.sqrt ((n : ℝ) / (S : ℝ))⌉₊
    let Q := M.toLayeredBP T' (Sum.inl ⟨0, by omega⟩)
    have hQc : ComputesSetCollision Q := by
      intro A B _ hB
      obtain ⟨t, sf, out, hr, hh, _, _, hsp, ht⟩ := hrun A B
        (fun h _ _ _ _ _ _ ↦ ((TerminalBranchingProgram.computes_iff _).mp
          (fullReadLDBP_spec (2 ^ h) E e₀).2.1) _)
      rw [max_eq_right (Nat.cast_le.mpr (min_le_left n _))] at ht
      have ht_le : t ≤ T' := Nat.cast_le (α := ℝ).mp (ht.trans (Nat.le_ceil _))
      rw [M.pathOutputs_toLayeredBP, M.runSteps_eq_of_halted_le _ _ ht_le (by rw [hr]; exact hh),
        hr]
      exact Finset.eq_of_subset_of_card_le hsp.1 (by rw [hsp.2,
        min_eq_right (card_setCollision_le hB)])
    let A : Fin n → Fin (2 * n) := fun i ↦ ⟨i.val, by omega⟩
    let B : Fin n → Fin (2 * n) := fun j ↦ ⟨j.val + 2, by omega⟩
    have hA : Function.Injective A := fun i₁ i₂ h ↦ Fin.ext (congrArg (Fin.val (n := 2 * n)) h)
    have hB : Function.Injective B := fun j₁ j₂ h ↦ by
      have hv := congrArg (Fin.val (n := 2 * n)) h; dsimp [B] at hv; exact Fin.ext (by omega)
    have hc2 : 2 ≤ (setCollision A B).card := by
      let t₁ : Fin n × Fin n × Fin (2 * n) := (⟨2, by omega⟩, ⟨0, by omega⟩, ⟨2, by omega⟩)
      let t₂ : Fin n × Fin n × Fin (2 * n) := (⟨3, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩)
      have hsub : ({t₁, t₂} : Finset _) ⊆ setCollision A B := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · simp [t₁, A, B]
        · rw [Finset.mem_singleton.mp ht]; simp [t₂, A, B]
      have hne : t₁ ≠ t₂ := fun h ↦ by
        have := congrArg (Fin.val ∘ Prod.fst) h; dsimp [t₁, t₂] at this; omega
      exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
    exact ⟨A, B, Q, hA, hB, hc2, hQc, hQc A B hA hB⟩
  · let a : Fin n → Fin n := fun _ ↦ ⟨0, by omega⟩
    have hcard : (allSelfCollisions a).card = n * (n - 1) := by
      have himg : allSelfCollisions a =
          (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬p.1 = p.2).image
            fun p ↦ (p.1, p.2, (⟨0, by omega⟩ : Fin n)) := by
        ext ⟨i, j, d⟩
        simp only [mem_allSelfCollisions_iff, ne_eq, a, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Prod.mk.injEq, Prod.exists]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨i, j, h1, rfl, rfl, h2⟩,
          fun ⟨i', j', h1, e1, e2, e3⟩ ↦ ⟨e1 ▸ e2 ▸ h1, e3, e3⟩⟩
      rw [himg, Finset.card_image_of_injOn (fun p₁ _ p₂ _ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)]
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p ↦ p.1 = p.2)
      have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
        have himg2 : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2) =
            Finset.univ.image fun i : Fin n ↦ (i, i) := by
          ext ⟨i, j⟩; simp [eq_comm]
        rw [himg2, Finset.card_image_of_injective _ fun i₁ i₂ h ↦ (Prod.mk.inj h).1,
          Finset.card_univ, Fintype.card_fin]
      rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hadd
      have hmul : n * (n - 1) + n = n * n := by
        cases n with | zero => omega | succ m => simp; ring
      omega
    have hgt : n < (allSelfCollisions a).card := by
      rw [hcard]
      calc n = n * 1 := (mul_one n).symm
        _ < n * (n - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    obtain ⟨Y, hYsub, hYcard⟩ := Finset.exists_subset_card_eq hgt.le
    exact ⟨a, hgt, Y, ⟨hYsub, by rw [hYcard, min_eq_left hgt.le]⟩, hYcard⟩

end Papers.arxiv_2306_15817
