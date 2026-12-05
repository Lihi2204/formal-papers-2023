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

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Factors
public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_2307_16700.Defs
public import Papers.arxiv_2307_16700.Landau

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Logic.Relation

/-!
# Prime-Power Divisibility and Sweeping `TwoWayFA` Construction

This module provides prime-power divisor utilities and the generic sweeping two-way automaton
construction shared across Sections 4 and 5 of `arXiv:2307.16700` (Theorems 3 and 9):

- `primePowerList ℓ`: sorted list of maximal prime-power divisors `p_1^{k_1}, ..., p_r^{k_r}` of
  `ℓ`, with exact length `r = ℓ.primeFactors.card`, sum `primePowSum ℓ`, and divisibility
  equivalence (`dvd_iff_forall_mem_primePowerList`).
- `SweepTailState`: disjoint state space for the `r` alternating divisibility sweeps plus the
  optional final left-to-right sweep (`r % 2`).
- `twoWay_nfa_inter_len`: intersects any single-start single-accept `n`-state `1NFA` `A` with
  `{ w | ℓ ∣ w.length }` using a sweeping `2NFA` (`NondetOnlyFirstSweep`, and deterministic if `A`
  is deterministic) of `n + primePowSum ℓ + r % 2` states.
-/

public section

namespace Papers.arxiv_2307_16700

variable {α : Type*}

/-! ### 1. Sorted prime-power list for `ℓ > 0` -/

/-- Sorted list of maximal prime-power divisors `p ^ (ℓ.factorization p)` of `ℓ`. -/
def primePowerList (ℓ : ℕ) : List ℕ :=
  (ℓ.primeFactors.sort (· ≤ ·)).map (fun p => p ^ ℓ.factorization p)

theorem primePowerList_length (ℓ : ℕ) : (primePowerList ℓ).length = ℓ.primeFactors.card := by
  simp [primePowerList]

theorem primePowerList_sum (ℓ : ℕ) : (primePowerList ℓ).sum = primePowSum ℓ := by
  unfold primePowerList
  rw [primePowSum_eq, Finset.sum_eq_multiset_sum, ← Finset.sort_eq ℓ.primeFactors (· ≤ ·)]
  rfl

theorem primePowerList_gt_one {ℓ d : ℕ} (hd : d ∈ primePowerList ℓ) : 1 < d := by
  simp only [primePowerList, List.mem_map, Finset.mem_sort] at hd
  obtain ⟨p, hp, rfl⟩ := hd
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hne : ℓ ≠ 0 := by intro h0; subst h0; simp at hp
  have hf : 1 ≤ ℓ.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hpr hne (Nat.dvd_of_mem_primeFactors hp)
  have h1 : p ≤ p ^ ℓ.factorization p := Nat.le_self_pow (by omega) p
  have h2 := hpr.two_le
  omega

private lemma coprime_finset_prod {ι : Type*} (s : Finset ι) (m : ℕ) (f : ι → ℕ)
    (h : ∀ b ∈ s, Nat.Coprime m (f b)) : Nat.Coprime m (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_right
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma finset_prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (m : ℕ) (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ m) : (∏ a ∈ s, f a) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : f a ∣ m := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ b ∈ s, f b) ∣ m :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y
            (Finset.mem_insert_of_mem hy) hxy)
        (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    have hca : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      coprime_finset_prod s (f a) f fun b hb =>
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun heq => ha (heq ▸ hb))
    exact hca.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

theorem dvd_iff_forall_mem_primePowerList {ℓ m : ℕ} (hℓ : 0 < ℓ) :
    ℓ ∣ m ↔ ∀ d ∈ primePowerList ℓ, d ∣ m := by
  simp only [primePowerList, List.mem_map, Finset.mem_sort, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h p hp
    exact dvd_trans (Nat.ordProj_dvd ℓ p) h
  · intro hall
    have hprod := Nat.prod_factorization_pow_eq_self hℓ.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
    rw [← hprod]
    apply finset_prod_dvd_of_pairwise_coprime ℓ.primeFactors (fun p => p ^ ℓ.factorization p) m
    · intro p hp q hq hne
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow _ _
    · exact hall

/-! ### 2. Frozen-sweep state space and helper embedding -/

/-- State space of the `r` alternating prime-power divisibility sweeps plus the optional final
left-to-right sweep (`r % 2`). -/
abbrev SweepTailState (ds : List ℕ) : Type :=
  (Σ i : Fin ds.length, Fin ds[i.val]) ⊕ Fin (ds.length % 2)

private lemma sum_fin_getElem (ds : List ℕ) : (∑ i : Fin ds.length, ds[i.val]) = ds.sum := by
  induction ds with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, Fin.sum_univ_succ]
    simp [ih]

theorem card_sweepTailState (ds : List ℕ) :
    Fintype.card (SweepTailState ds) = ds.sum + ds.length % 2 := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  congr 1
  simp only [Fintype.card_fin]
  exact sum_fin_getElem ds

/-- Helper: injective map from `ι₁` into `ι₂` when `Fintype.card ι₁ ≤ Fintype.card ι₂`. -/
noncomputable def embeddingOfCardLe {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (h : Fintype.card ι₁ ≤ Fintype.card ι₂) : ι₁ ↪ ι₂ :=
  ((Fintype.equivFin ι₁).toEmbedding.trans (Fin.castLEEmb h)).trans
    (Fintype.equivFin ι₂).symm.toEmbedding

/-! ### 3. Generic sweeping `TwoWayFA` for `A.accepts ∩ { w | ℓ ∣ |w| }` -/

/-- Evaluation equivalence for a single-start `1NFA` on `Fin n` in terms of explicit state
sequences. -/
theorem nfa_eval_eq_of_singleton_start {n : ℕ} (hn : 0 < n) {A : NFA α (Fin n)}
    (hstart : A.start = {⟨0, hn⟩}) (w : List α) :
    ∀ k, (hk : k ≤ w.length) → ∀ q : Fin n,
      q ∈ A.eval (w.take k) ↔
        ∃ seq : Fin (k + 1) → Fin n,
          seq 0 = ⟨0, hn⟩ ∧ seq (Fin.last k) = q ∧
          ∀ i : Fin k, seq i.succ ∈ A.step (seq i.castSucc) (w[i.val]'(by omega)) := by
  intro k
  induction k with
  | zero =>
    intro _ q
    simp only [List.take_zero, NFA.eval, NFA.evalFrom_nil, hstart, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      exact ⟨fun _ => ⟨0, hn⟩, rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨seq, h0, hlast, -⟩
      have : seq (Fin.last 0) = seq 0 := rfl
      rw [h0] at this
      exact (this.symm.trans hlast).symm
  | succ k ih =>
    intro hk q
    have htake : w.take (k + 1) = w.take k ++ [w[k]'(by omega)] :=
      List.take_succ_eq_append_getElem hk
    rw [htake]
    have hstep_app : A.eval (w.take k ++ [w[k]'(by omega)]) =
        A.stepSet (A.eval (w.take k)) (w[k]'(by omega)) := by
      rw [NFA.eval, NFA.evalFrom, List.foldl_append]; rfl
    rw [hstep_app, NFA.mem_stepSet]
    constructor
    · rintro ⟨p, hp, hstep⟩
      obtain ⟨seq, h0, hlast, hvalid⟩ := (ih (by omega) p).mp hp
      refine ⟨fun i => if hi : i.val < k + 1 then seq ⟨i.val, hi⟩ else q, ?_, ?_, ?_⟩
      · simp [h0]
      · simp [Fin.last]
      · intro i
        by_cases hlt : i.val < k
        · have h1 : i.castSucc.val < k + 1 := by simp; omega
          have h2 : i.succ.val < k + 1 := by simp; omega
          simp only [h1, h2, ↓reduceDIte]
          exact hvalid ⟨i.val, hlt⟩
        · have heq : i.val = k := by omega
          have h1 : i.castSucc.val < k + 1 := by simp; omega
          have h2 : ¬ i.succ.val < k + 1 := by simp; omega
          simp only [h1, h2, ↓reduceDIte]
          have hlast' : seq ⟨i.castSucc.val, h1⟩ = p := by
            rw [← hlast]; congr 1; exact Fin.ext (by simp [Fin.last, heq])
          rw [hlast']
          simpa [heq] using hstep
    · rintro ⟨seq, h0, hlast, hvalid⟩
      refine ⟨seq (Fin.last k).castSucc, (ih (by omega) _).mpr ?_, ?_⟩
      · refine ⟨fun i => seq i.castSucc, h0, rfl, fun i => hvalid i.castSucc⟩
      · have hv := hvalid (Fin.last k)
        have h1 : (Fin.last k : Fin (k + 1)).succ = Fin.last (k + 1) :=
          Fin.ext (by simp [Fin.last])
        rw [h1, hlast] at hv
        simpa [Fin.last] using hv

/-- **Sweeping `2NFA` / `2DFA` length-divisibility intersection**: given an `n`-state `1NFA` `A`
with start state `0` and unique accepting state `0`, and `ℓ > 0`, there is a sweeping `TwoWayFA`
with `n + primePowSum ℓ + ℓ.primeFactors.card % 2` states, `NondetOnlyFirstSweep` (and
`IsDeterministic` whenever `A` is deterministic), accepting
`{ w | w ∈ A.accepts ∧ ℓ ∣ w.length }`. -/
theorem twoWay_nfa_inter_len {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (A : NFA α (Fin n)) (hstart : A.start = {⟨0, hn⟩}) (hacc : A.accept = {⟨0, hn⟩}) :
    ∃ (Q' : Type) (_ : Fintype Q') (M : TwoWayFA α Q'),
      Fintype.card Q' = n + primePowSum ℓ + ℓ.primeFactors.card % 2 ∧
      M.IsSweeping ∧
      M.NondetOnlyFirstSweep ∧
      ((∀ q a, (A.step q a).Subsingleton) → M.IsDeterministic) ∧
      M.accepts = { w | w ∈ A.accepts ∧ ℓ ∣ w.length } := by
  let ds := primePowerList ℓ
  let r := ds.length
  have hds_pos : ∀ i : Fin r, 0 < ds[i.val] := fun i =>
    lt_trans Nat.zero_lt_one (primePowerList_gt_one (List.getElem_mem i.isLt))
  let Q' := Fin n ⊕ SweepTailState ds
  let nextMod (i : Fin r) (j : Fin ds[i.val]) : Fin ds[i.val] :=
    ⟨(j.val + 1) % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩
  let zeroFin (i : Fin r) : Fin ds[i.val] := ⟨0, hds_pos i⟩
  let M : TwoWayFA α Q' :=
    { start := .inl ⟨0, hn⟩
      accept := { s | match s with
        | .inl q => r = 0 ∧ q = ⟨0, hn⟩
        | .inr (.inl ⟨i, j⟩) => i.val + 1 = r ∧ i.val % 2 = 1 ∧ j.val = 0
        | .inr (.inr _) => True }
      δ := fun s sym => match s, sym with
        | .inl q, .input a => { p | ∃ q' ∈ A.step q a, p = (.inl q', .right) }
        | .inl q, .rend =>
          if q = ⟨0, hn⟩ then
            if h0 : 0 < r then { (.inr (.inl ⟨⟨0, h0⟩, zeroFin ⟨0, h0⟩⟩), .left) }
            else { (.inl ⟨0, hn⟩, .right) }
          else ∅
        | .inl _, .lend => ∅
        | .inr (.inl ⟨i, j⟩), .input _ =>
          if i.val % 2 = 0 then { (.inr (.inl ⟨i, nextMod i j⟩), .left) }
          else { (.inr (.inl ⟨i, nextMod i j⟩), .right) }
        | .inr (.inl ⟨i, j⟩), .lend =>
          if hcond : i.val % 2 = 0 ∧ j.val = 0 then
            if hnext : i.val + 1 < r then
              { (.inr (.inl ⟨⟨i.val + 1, hnext⟩, zeroFin ⟨i.val + 1, hnext⟩⟩), .right) }
            else
              { (.inr (.inr ⟨0, by have := i.isLt; omega⟩), .right) }
          else ∅
        | .inr (.inl ⟨i, j⟩), .rend =>
          if i.val % 2 = 1 ∧ j.val = 0 then
            if hnext : i.val + 1 < r then
              { (.inr (.inl ⟨⟨i.val + 1, hnext⟩, zeroFin ⟨i.val + 1, hnext⟩⟩), .left) }
            else
              { (.inr (.inl ⟨i, j⟩), .right) }
          else ∅
        | .inr (.inr k), .input _ => { (.inr (.inr k), .right) }
        | .inr (.inr k), .rend => { (.inr (.inr k), .right) }
        | .inr (.inr _), .lend => ∅ }
  have hcard : Fintype.card Q' = n + primePowSum ℓ + ℓ.primeFactors.card % 2 := by
    change Fintype.card (Fin n ⊕ SweepTailState ds) = _
    rw [Fintype.card_sum, Fintype.card_fin, card_sweepTailState, primePowerList_sum,
      primePowerList_length]
    omega
  have hdir_input : ∀ (s : Q') (a : α) (s' : Q') (d : Dir),
      (s', d) ∈ M.δ s (.input a) →
      (match s with
        | .inl _ => d = .right ∧ ∃ q', s' = .inl q'
        | .inr (.inl ⟨i, _⟩) =>
          (i.val % 2 = 0 → d = .left ∧ ∃ j', s' = .inr (.inl ⟨i, j'⟩)) ∧
          (i.val % 2 = 1 → d = .right ∧ ∃ j', s' = .inr (.inl ⟨i, j'⟩))
        | .inr (.inr k) => d = .right ∧ s' = .inr (.inr k)) := by
    intro s a s' d hmem
    cases s with
    | inl q =>
      obtain ⟨q', -, heq⟩ := hmem
      exact ⟨(Prod.mk.inj heq).2, q', (Prod.mk.inj heq).1⟩
    | inr t =>
      cases t with
      | inl ij =>
        rcases ij with ⟨i, j⟩
        change (s', d) ∈ (if i.val % 2 = 0 then _ else _) at hmem
        split_ifs at hmem with hev
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          exact ⟨fun _ => ⟨hmem.2, nextMod i j, hmem.1⟩, fun h1 => by omega⟩
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          exact ⟨fun h0 => (hev h0).elim, fun _ => ⟨hmem.2, nextMod i j, hmem.1⟩⟩
      | inr k =>
        simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact ⟨hmem.2, hmem.1⟩
  have hdet_tail : ∀ (s : SweepTailState ds) (sym : TwoWaySym α),
      (M.δ (.inr s) sym).Subsingleton := by
    intro s sym
    cases s with
    | inl ij =>
      rcases ij with ⟨i, j⟩
      cases sym <;> dsimp only [M] <;> split_ifs <;>
        first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | inr k =>
      cases sym <;> dsimp only [M]
      · exact Set.subsingleton_empty
      · exact Set.subsingleton_singleton
      · exact Set.subsingleton_singleton
  have hdet_rend : ∀ (s : Q'), (M.δ s .rend).Subsingleton := by
    intro s
    cases s with
    | inl q =>
      dsimp only [M]
      split_ifs <;> first | exact Set.subsingleton_singleton | exact Set.subsingleton_empty
    | inr t => exact hdet_tail t .rend
  have hsweep : M.IsSweeping := by
    rw [TwoWayFA.isSweeping_iff]
    intro w c₁ c₂ c₃ d₁ d₂ _ h12 h23 hpos1 hpos2
    rw [TwoWayFA.stepDir_iff] at h12 h23
    have hsym2 : twoWayTape w c₂.pos = .input (w[c₂.pos - 1]'(by omega)) :=
      twoWayTape_of_le w hpos1 hpos2
    rw [hsym2] at h23
    have hd2 := hdir_input c₂.state _ c₃.state d₂ h23.2.1
    by_cases h1_zero : c₁.pos = 0
    · have hd1 : d₁ = .right := by
        cases d₁
        · have := h12.2.2; dsimp only at this; omega
        · rfl
      subst hd1
      rw [h1_zero, twoWayTape_zero] at h12
      cases hc1 : c₁.state with
      | inl q => rw [hc1] at h12; exact h12.2.1.elim
      | inr t =>
        cases t with
        | inl ij =>
          rcases ij with ⟨i, j⟩
          rw [hc1] at h12
          have hmem := h12.2.1
          dsimp only [M] at hmem
          split_ifs at hmem with hcond hnext
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rw [hmem.1] at hd2
            exact (hd2.2 (by dsimp only; omega)).1.symm
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rw [hmem.1] at hd2
            exact hd2.1.symm
          · exact hmem.elim
        | inr k => rw [hc1] at h12; exact h12.2.1.elim
    · by_cases h1_rend : c₁.pos = w.length + 1
      · have hd1 : d₁ = .left := by
          cases d₁
          · rfl
          · have := h12.2.2; dsimp only at this; omega
        subst hd1
        rw [h1_rend, twoWayTape_rend w (by omega)] at h12
        cases hc1 : c₁.state with
        | inl q =>
          rw [hc1] at h12
          have hmem := h12.2.1
          dsimp only [M] at hmem
          split_ifs at hmem with hq0 h0r
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            rw [hmem.1] at hd2
            exact (hd2.1 (by simp)).1.symm
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
            cases hmem.2
          · exact hmem.elim
        | inr t =>
          cases t with
          | inl ij =>
            rcases ij with ⟨i, j⟩
            rw [hc1] at h12
            have hmem := h12.2.1
            dsimp only [M] at hmem
            split_ifs at hmem with hcond hnext
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              rw [hmem.1] at hd2
              exact (hd2.1 (by dsimp only; omega)).1.symm
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hmem
              cases hmem.2
            · exact hmem.elim
          | inr k =>
            rw [hc1] at h12
            simp only [M, Set.mem_singleton_iff, Prod.mk.injEq] at h12
            cases h12.2.1.2
      · have hsym1 : twoWayTape w c₁.pos = .input (w[c₁.pos - 1]'(by omega)) :=
          twoWayTape_of_le w (by omega) (by omega)
        rw [hsym1] at h12
        have hd1 := hdir_input c₁.state _ c₂.state d₁ h12.2.1
        cases hc1 : c₁.state with
        | inl q =>
          rw [hc1] at hd1
          obtain ⟨rfl, q', hq'⟩ := hd1
          rw [hq'] at hd2
          exact hd2.1.symm
        | inr t =>
          cases t with
          | inl ij =>
            rcases ij with ⟨i, j⟩
            rw [hc1] at hd1
            rcases Nat.mod_two_eq_zero_or_one i.val with hev | hodd
            · obtain ⟨rfl, j', hj'⟩ := hd1.1 hev
              rw [hj'] at hd2
              exact (hd2.1 hev).1.symm
            · obtain ⟨rfl, j', hj'⟩ := hd1.2 hodd
              rw [hj'] at hd2
              exact (hd2.2 hodd).1.symm
          | inr k =>
            rw [hc1] at hd1
            obtain ⟨rfl, hk⟩ := hd1
            rw [hk] at hd2
            exact hd2.1.symm
  have hstay_inr : ∀ {w : List α} {c₁ c₂ : TWConfig Q'},
      (∃ t, c₁.state = .inr t) → M.Reaches w c₁ c₂ → ∃ t', c₂.state = .inr t' := by
    intro w c₁ c₂ h1 hreach
    induction hreach with
    | refl => exact h1
    | tail _ hstep ih =>
      obtain ⟨t, ht⟩ := ih
      rw [TwoWayFA.step_iff] at hstep
      obtain ⟨d, hsd⟩ := hstep
      rw [TwoWayFA.stepDir_iff] at hsd
      have hδ := hsd.2.1
      rw [ht] at hδ
      cases t with
      | inl ij =>
        rcases ij with ⟨i, j⟩
        cases hsym : twoWayTape w _ <;> rw [hsym] at hδ <;> dsimp only [M] at hδ <;>
          split_ifs at hδ
        all_goals
          first
          | exact hδ.elim
          | (simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ; exact ⟨_, hδ.1⟩)
      | inr k =>
        cases hsym : twoWayTape w _ <;> rw [hsym] at hδ <;> dsimp only [M] at hδ
        · exact hδ.elim
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ; exact ⟨_, hδ.1⟩
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ; exact ⟨_, hδ.1⟩
  have hnondet : M.NondetOnlyFirstSweep := by
    rw [TwoWayFA.nondetOnlyFirstSweep_iff]
    intro w c₁ c₂ _ hc1_pos h12 hc2_le
    rcases Relation.ReflTransGen.cases_head h12 with rfl | ⟨c_mid, hstep, hrest⟩
    · rw [hc1_pos, twoWayTape_rend w (by omega)]
      exact hdet_rend _
    · rw [TwoWayFA.step_iff] at hstep
      obtain ⟨d, hsd⟩ := hstep
      rw [TwoWayFA.stepDir_iff] at hsd
      have hδ := hsd.2.1
      have hmv := hsd.2.2
      rw [hc1_pos, twoWayTape_rend w (by omega)] at hδ
      have hmid_or : c_mid.pos = w.length + 2 ∨ ∃ t, c_mid.state = .inr t := by
        cases d with
        | right => left; dsimp only at hmv; omega
        | left =>
          right
          cases hc1s : c₁.state with
          | inl q =>
            rw [hc1s] at hδ
            dsimp only [M] at hδ
            split_ifs at hδ
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
              exact ⟨_, hδ.1⟩
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
              cases hδ.2
            · exact hδ.elim
          | inr t =>
            have hst_single : M.Step w c₁ c_mid :=
              TwoWayFA.step_iff.mpr ⟨.left, TwoWayFA.stepDir_iff.mpr
                ⟨by omega, by rw [hc1_pos, twoWayTape_rend w (by omega)]; exact hδ, hmv⟩⟩
            exact hstay_inr ⟨t, hc1s⟩ (Relation.ReflTransGen.single hst_single)
      rcases hmid_or with hmid_pos | hmid_inr
      · rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨_, hst', _⟩
        · omega
        · rw [TwoWayFA.step_iff] at hst'
          obtain ⟨d', hsd'⟩ := hst'
          rw [TwoWayFA.stepDir_iff] at hsd'
          omega
      · obtain ⟨t', ht'⟩ := hstay_inr hmid_inr hrest
        rw [ht']
        exact hdet_tail t' _
  have hdet_imp : (∀ q a, (A.step q a).Subsingleton) → M.IsDeterministic := by
    intro hAdet
    rw [TwoWayFA.isDeterministic_iff]
    intro s sym
    cases s with
    | inl q =>
      cases sym with
      | lend => exact Set.subsingleton_empty
      | rend => exact hdet_rend (.inl q)
      | input a =>
        rintro ⟨s₁, d₁⟩ ⟨q₁, hq1, heq1⟩ ⟨s₂, d₂⟩ ⟨q₂, hq2, heq2⟩
        rw [heq1, heq2, hAdet q a hq1 hq2]
    | inr t => exact hdet_tail t sym
  have hphase0_reach : ∀ (w : List α) (k : ℕ) (hk : k ≤ w.length) (q : Fin n),
      M.Reaches w M.initCfg ⟨.inl q, k + 1⟩ ↔ q ∈ A.eval (w.take k) := by
    intro w k hk q
    rw [nfa_eval_eq_of_singleton_start hn hstart w k hk q]
    constructor
    · intro hreach
      suffices haux : ∀ c, M.Reaches w M.initCfg c →
          ∀ (q' : Fin n) (k' : ℕ), c = ⟨.inl q', k' + 1⟩ → (hk' : k' ≤ w.length) →
            ∃ seq : Fin (k' + 1) → Fin n,
              seq 0 = ⟨0, hn⟩ ∧ seq (Fin.last k') = q' ∧
              ∀ i : Fin k',
                seq i.succ ∈ A.step (seq i.castSucc) (w[i.val]'(by have := i.isLt; omega)) from
        haux _ hreach q k rfl hk
      intro c hreach
      induction hreach with
      | refl =>
        intro q' k' heq _
        have hq : q' = ⟨0, hn⟩ := by
          have := congrArg TWConfig.state heq
          rw [TwoWayFA.initCfg_state] at this
          exact (Sum.inl.inj this).symm
        have hk0 : k' = 0 := by
          have := congrArg TWConfig.pos heq
          rw [TwoWayFA.initCfg_pos] at this; dsimp only at this; omega
        subst hq; subst hk0
        exact ⟨fun _ => ⟨0, hn⟩, rfl, rfl, fun i => Fin.elim0 i⟩
      | @tail c₁ c₂ _ hstep ih =>
        intro q' k' hc2 hk'
        subst hc2
        rw [TwoWayFA.step_iff] at hstep
        obtain ⟨d, hsd⟩ := hstep
        rw [TwoWayFA.stepDir_iff] at hsd
        obtain ⟨hle1, hδ, hmv⟩ := hsd
        cases hc1 : c₁.state with
        | inr t =>
          have hst : M.Step w c₁ ⟨.inl q', k' + 1⟩ :=
            TwoWayFA.step_iff.mpr ⟨d, TwoWayFA.stepDir_iff.mpr ⟨hle1, hδ, hmv⟩⟩
          obtain ⟨t', ht'⟩ := hstay_inr ⟨t, hc1⟩ (Relation.ReflTransGen.single hst)
          cases ht'
        | inl q₁ =>
          rw [hc1] at hδ
          by_cases h1_zero : c₁.pos = 0
          · rw [h1_zero, twoWayTape_zero] at hδ; exact hδ.elim
          · by_cases h1_rend : c₁.pos = w.length + 1
            · rw [h1_rend, twoWayTape_rend w (by omega)] at hδ
              change (⟨.inl q', d⟩ : Q' × Dir) ∈ (if _ then _ else (∅ : Set (Q' × Dir))) at hδ
              split_ifs at hδ with hq0 h0r
              · simp at hδ
              · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
                rcases hδ with ⟨-, rfl⟩
                dsimp only at hmv; omega
              · exact hδ.elim
            · have hsym : twoWayTape w c₁.pos = .input (w[c₁.pos - 1]'(by omega)) :=
                twoWayTape_of_le w (by omega) (by omega)
              rw [hsym] at hδ
              obtain ⟨q'', hstepA, heq⟩ := hδ
              have hqeq : q' = q'' := Sum.inl.inj (Prod.mk.inj heq).1
              have hdeq : d = .right := (Prod.mk.inj heq).2
              subst hqeq; subst hdeq
              dsimp only at hmv
              have hc1_eq : c₁ = ⟨.inl q₁, (k' - 1) + 1⟩ :=
                TWConfig.ext hc1 (by dsimp only; omega)
              obtain ⟨seq, h0, hlast, hvalid⟩ := ih q₁ (k' - 1) hc1_eq (by omega)
              have hk'_pos : 0 < k' := by omega
              refine ⟨fun i => if hi : i.val < k' then seq ⟨i.val, by omega⟩ else q',
                by dsimp only; split_ifs with h <;> [exact h0; exact (h hk'_pos).elim],
                by simp [Fin.last], fun i => ?_⟩
              by_cases hilt : i.val + 1 < k'
              · have h1 : i.castSucc.val < k' := by dsimp only [Fin.val_castSucc]; omega
                simp only [h1, hilt, Fin.val_succ, ↓reduceDIte]
                exact hvalid ⟨i.val, by omega⟩
              · have hieq : i.val = k' - 1 := by omega
                have h1 : i.castSucc.val < k' := by dsimp only [Fin.val_castSucc]; omega
                have h2 : ¬ i.succ.val < k' := by dsimp only [Fin.val_succ]; omega
                simp only [h1, h2, ↓reduceDIte]
                have hlast' : seq ⟨i.castSucc.val, by omega⟩ = q₁ := by
                  rw [← hlast]; congr 1; exact Fin.ext (by simp [Fin.last, hieq])
                rw [hlast']
                have hidx : c₁.pos - 1 = i.val := by omega
                simpa [hidx] using hstepA
    · rintro ⟨seq, h0, hlast, hvalid⟩
      suffices haux : ∀ j (hj : j ≤ k), M.Reaches w M.initCfg ⟨.inl (seq ⟨j, by omega⟩), j + 1⟩ by
        have h := haux k le_rfl
        have hlast' : seq ⟨k, by omega⟩ = q := hlast
        rw [hlast'] at h
        exact h
      intro j
      induction j with
      | zero =>
        intro _
        have hinit_eq : (⟨.inl (seq ⟨0, by omega⟩), 0 + 1⟩ : TWConfig Q') = M.initCfg := by
          apply TWConfig.ext
          · rw [TwoWayFA.initCfg_state]
            exact congrArg Sum.inl h0
          · rw [TwoWayFA.initCfg_pos]
        rw [hinit_eq]
      | succ j ihj =>
        intro hj
        refine .tail (ihj (by omega)) (TwoWayFA.step_iff.mpr ⟨.right, TwoWayFA.stepDir_iff.mpr
          ⟨by dsimp only; omega, ?_, rfl⟩⟩)
        dsimp only
        rw [twoWayTape_of_le w (by omega) (by omega)]
        exact ⟨seq ⟨j + 1, by omega⟩, hvalid ⟨j, by omega⟩, rfl⟩
  have hrl_sweep : ∀ (w : List α) (i : Fin r) (hev : i.val % 2 = 0) (k : ℕ) (hk : k ≤ w.length),
      M.Reaches w ⟨.inr (.inl ⟨i, zeroFin i⟩), w.length⟩
        ⟨.inr (.inl ⟨i, ⟨k % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩⟩), w.length - k⟩ := by
    intro w i hev k
    induction k with
    | zero => intro _; simpa [zeroFin] using Relation.ReflTransGen.refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (TwoWayFA.step_iff.mpr ⟨.left, TwoWayFA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩)
      dsimp only
      rw [twoWayTape_of_le w (by omega) (by omega)]
      dsimp only [M]; rw [ite_eq_left hev, Set.mem_singleton_iff]
      refine Prod.ext (congrArg Sum.inr (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_)))) rfl
      apply Fin.ext; simp [nextMod, Nat.add_mod]
  have hlr_sweep : ∀ (w : List α) (i : Fin r) (hodd : i.val % 2 = 1) (k : ℕ) (hk : k ≤ w.length),
      M.Reaches w ⟨.inr (.inl ⟨i, zeroFin i⟩), 1⟩
        ⟨.inr (.inl ⟨i, ⟨k % ds[i.val], Nat.mod_lt _ (hds_pos i)⟩⟩), k + 1⟩ := by
    intro w i hodd k
    induction k with
    | zero => intro _; simpa [zeroFin] using Relation.ReflTransGen.refl
    | succ k ihk =>
      intro hk
      refine .tail (ihk (by omega)) (TwoWayFA.step_iff.mpr ⟨.right, TwoWayFA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, rfl⟩⟩)
      dsimp only
      rw [twoWayTape_of_le w (by omega) (by omega)]
      dsimp only [M]; rw [ite_eq_right (by omega : ¬ i.val % 2 = 0), Set.mem_singleton_iff]
      refine Prod.ext (congrArg Sum.inr (congrArg Sum.inl (Sigma.ext rfl (heq_of_eq ?_)))) rfl
      apply Fin.ext; simp [nextMod, Nat.add_mod]
  have hextra_sweep : ∀ (w : List α) (k : Fin (r % 2)) (m : ℕ) (hm : m ≤ w.length),
      M.Reaches w ⟨.inr (.inr k), 1⟩ ⟨.inr (.inr k), m + 1⟩ := by
    intro w k m
    induction m with
    | zero => intro _; exact .refl
    | succ m ihm =>
      intro hm
      refine .tail (ihm (by omega)) (TwoWayFA.step_iff.mpr ⟨.right, TwoWayFA.stepDir_iff.mpr
        ⟨by dsimp only; omega, ?_, rfl⟩⟩)
      dsimp only
      rw [twoWayTape_of_le w (by omega) (by omega)]; simp [M]
  have hdet_step_from_inr : ∀ {w : List α} {c c₁ c₂ : TWConfig Q'},
      (∃ t, c.state = .inr t) → M.Step w c c₁ → M.Step w c c₂ → c₁ = c₂ := by
    intro w c c₁ c₂ ⟨t, ht⟩ h1 h2
    rw [TwoWayFA.step_iff] at h1 h2
    obtain ⟨d₁, hsd1⟩ := h1; obtain ⟨d₂, hsd2⟩ := h2
    rw [TwoWayFA.stepDir_iff] at hsd1 hsd2
    have hδ₁ := hsd1.2.1; have hδ₂ := hsd2.2.1
    rw [ht] at hδ₁ hδ₂
    have heq := hdet_tail t (twoWayTape w c.pos) hδ₁ hδ₂
    have hst := (Prod.mk.inj heq).1
    have hd := (Prod.mk.inj heq).2
    subst hd
    have hpos : c₁.pos = c₂.pos := by cases d₁ <;> dsimp only at hsd1 hsd2 <;> omega
    exact TWConfig.ext hst hpos
  have hdet_reaches_accept_iff : ∀ {w : List α} {c₁ c₂ : TWConfig Q'},
      (∃ t, c₁.state = .inr t) → M.Reaches w c₁ c₂ → c₂.pos ≤ w.length + 1 →
      ((∃ c, M.Reaches w c₁ c ∧ M.IsAccepting w c) ↔
        (∃ c, M.Reaches w c₂ c ∧ M.IsAccepting w c)) := by
    intro w c₁ c₂ hinr h12 hp2
    constructor
    · rintro ⟨c, h1c, hacc_c⟩
      have hpos_acc : c.pos = w.length + 2 := (TwoWayFA.isAccepting_iff.mp hacc_c).1
      suffices h : ∀ a b, M.Reaches w a b → (∃ t, a.state = .inr t) →
          M.Reaches w a c → b.pos ≤ w.length + 1 → M.Reaches w b c from
        ⟨c, h c₁ c₂ h12 hinr h1c hp2, hacc_c⟩
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro _ hac _; exact hac
      | @head a a' hstep hrest ih =>
        intro hinr_a hac hb_le
        rcases Relation.ReflTransGen.cases_head hac with rfl | ⟨a_mid, hstep', hrest'⟩
        · rw [TwoWayFA.step_iff] at hstep; obtain ⟨_, hsd⟩ := hstep
          rw [TwoWayFA.stepDir_iff] at hsd; omega
        · have heq := hdet_step_from_inr hinr_a hstep hstep'
          subst heq
          exact ih (hstay_inr hinr_a (Relation.ReflTransGen.single hstep)) hrest' hb_le
    · rintro ⟨c, h2c, hacc_c⟩; exact ⟨c, h12.trans h2c, hacc_c⟩
  have htail_iff : ∀ (w : List α) (i : ℕ) (hi : i < r),
      (∃ c, M.Reaches w
        ⟨.inr (.inl ⟨⟨i, hi⟩, zeroFin ⟨i, hi⟩⟩), if i % 2 = 0 then w.length else 1⟩ c ∧
        M.IsAccepting w c) ↔
      ∀ k : Fin r, i ≤ k.val → ds[k.val] ∣ w.length := by
    intro w i hi
    suffices hdesc : ∀ (d i : ℕ) (hi : i < r), r - 1 - i = d →
        ((∃ c, M.Reaches w
          ⟨.inr (.inl ⟨⟨i, hi⟩, zeroFin ⟨i, hi⟩⟩), if i % 2 = 0 then w.length else 1⟩ c ∧
          M.IsAccepting w c) ↔
        ∀ k : Fin r, i ≤ k.val → ds[k.val] ∣ w.length) from
      hdesc (r - 1 - i) i hi rfl
    intro d
    induction d with
    | zero =>
      intro i hi hlast_i
      rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
      · rw [ite_eq_left hev]
        have hsw := hrl_sweep w ⟨i, hi⟩ hev w.length le_rfl
        rw [Nat.sub_self] at hsw
        rw [hdet_reaches_accept_iff ⟨_, rfl⟩ hsw (Nat.zero_le _)]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, _⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · rw [TwoWayFA.step_iff] at hstep; obtain ⟨d', hsd⟩ := hstep
            rw [TwoWayFA.stepDir_iff] at hsd; dsimp only at hsd
            rw [twoWayTape_zero] at hsd
            have hδ := hsd.2.1
            dsimp only [M] at hδ
            split_ifs at hδ with hcond hnext
            · omega
            · intro k hk
              have hkeq : k.val = i := by omega
              have hds_eq : ds[k.val] = ds[i] := by simp [hkeq]
              rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
            · exact hδ.elim
        · intro hall
          have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step w
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩), 0⟩
              ⟨.inr (.inr ⟨0, by omega⟩), 1⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_zero]; dsimp only [M]
            have hcond : i % 2 = 0 ∧ w.length % ds[i] = 0 := ⟨hev, hmod0⟩
            have hnot : ¬ i + 1 < r := by omega
            simp [hcond, hnot]
          have hsw2 := hextra_sweep w ⟨0, by omega⟩ w.length le_rfl
          have hstep2 : M.Step w ⟨.inr (.inr ⟨0, by omega⟩), w.length + 1⟩
              ⟨.inr (.inr ⟨0, by omega⟩), w.length + 2⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_rend w (by omega)]; simp [M]
          exact ⟨_, (Relation.ReflTransGen.single hstep1).trans
            (hsw2.trans (Relation.ReflTransGen.single hstep2)),
            TwoWayFA.isAccepting_iff.mpr ⟨rfl, trivial⟩⟩
      · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]
        have hsw := hlr_sweep w ⟨i, hi⟩ hodd w.length le_rfl
        rw [hdet_reaches_accept_iff ⟨_, rfl⟩ hsw le_rfl]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, _⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · rw [TwoWayFA.step_iff] at hstep; obtain ⟨d', hsd⟩ := hstep
            rw [TwoWayFA.stepDir_iff] at hsd
            dsimp only at hsd
            rw [twoWayTape_rend w (by omega)] at hsd
            have hδ := hsd.2.1
            dsimp only [M] at hδ
            split_ifs at hδ with hcond hnext
            · omega
            · intro k hk
              have hkeq : k.val = i := by omega
              have hds_eq : ds[k.val] = ds[i] := by simp [hkeq]
              rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
            · exact hδ.elim
        · intro hall
          have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step w
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                w.length + 1⟩
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                w.length + 2⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_rend w (by omega)]; dsimp only [M]
            have hcond : i % 2 = 1 ∧ w.length % ds[i] = 0 := ⟨hodd, hmod0⟩
            have hnot : ¬ i + 1 < r := by omega
            simp [hcond, hnot]
          exact ⟨_, Relation.ReflTransGen.single hstep1,
            TwoWayFA.isAccepting_iff.mpr ⟨rfl, ⟨by dsimp only; omega, hodd, hmod0⟩⟩⟩
    | succ d ih =>
      intro i hi hdist
      have hi_lt : i + 1 < r := by omega
      have hih := ih (i + 1) hi_lt (by omega)
      rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
      · rw [ite_eq_left hev]
        have hsw := hrl_sweep w ⟨i, hi⟩ hev w.length le_rfl
        rw [Nat.sub_self] at hsw
        rw [hdet_reaches_accept_iff ⟨_, rfl⟩ hsw (Nat.zero_le _)]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · rw [TwoWayFA.step_iff] at hstep; obtain ⟨d', hsd⟩ := hstep
            rw [TwoWayFA.stepDir_iff] at hsd
            dsimp only at hsd
            rw [twoWayTape_zero] at hsd
            have hδ := hsd.2.1; have hmv := hsd.2.2
            dsimp only [M] at hδ
            split_ifs at hδ with hcond
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
              rcases hδ with ⟨hmid_s, rfl⟩
              have hmid_eq : c_mid =
                  ⟨.inr (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩), 1⟩ :=
                TWConfig.ext hmid_s (by dsimp only at hmv; omega)
              rw [hmid_eq] at hrest
              have hrest_all := hih.mp (by
                rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)]
                exact ⟨c, hrest, hacc_c⟩)
              intro k hk
              by_cases hki : k.val = i
              · have hds_eq : ds[k.val] = ds[i] := by simp [hki]
                rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
              · exact hrest_all k (by omega)
            · exact hδ.elim
        · intro hall
          have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step w
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩), 0⟩
              ⟨.inr (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩), 1⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨Nat.zero_le _, ?_, rfl⟩⟩
            dsimp only; rw [twoWayTape_zero]; dsimp only [M]; simp [hev, hmod0, hi_lt]
          obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun k hk => hall k (by omega))
          rw [ite_eq_right (by omega : ¬ (i + 1) % 2 = 0)] at hrc
          exact ⟨c, (Relation.ReflTransGen.single hstep1).trans hrc, hacc_c⟩
      · rw [ite_eq_right (by omega : ¬ i % 2 = 0)]
        have hsw := hlr_sweep w ⟨i, hi⟩ hodd w.length le_rfl
        rw [hdet_reaches_accept_iff ⟨_, rfl⟩ hsw le_rfl]
        constructor
        · rintro ⟨c, hreach, hacc_c⟩
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨c_mid, hstep, hrest⟩
          · have := (TwoWayFA.isAccepting_iff.mp hacc_c).1; dsimp only at this; omega
          · rw [TwoWayFA.step_iff] at hstep; obtain ⟨d', hsd⟩ := hstep
            rw [TwoWayFA.stepDir_iff] at hsd
            dsimp only at hsd
            rw [twoWayTape_rend w (by omega)] at hsd
            have hδ := hsd.2.1; have hmv := hsd.2.2
            dsimp only [M] at hδ
            split_ifs at hδ with hcond
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hδ
              rcases hδ with ⟨hmid_s, rfl⟩
              have hmid_eq : c_mid =
                  ⟨.inr (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩), w.length⟩ :=
                TWConfig.ext hmid_s (by dsimp only at hmv; dsimp only; omega)
              rw [hmid_eq] at hrest
              have hrest_all := hih.mp (by
                rw [ite_eq_left (by omega : (i + 1) % 2 = 0)]
                exact ⟨c, hrest, hacc_c⟩)
              intro k hk
              by_cases hki : k.val = i
              · have hds_eq : ds[k.val] = ds[i] := by simp [hki]
                rw [hds_eq]; exact Nat.dvd_of_mod_eq_zero hcond.2
              · exact hrest_all k (by omega)
            · exact hδ.elim
        · intro hall
          have hmod0 : w.length % ds[i] = 0 := Nat.mod_eq_zero_of_dvd (hall ⟨i, hi⟩ le_rfl)
          have hstep1 : M.Step w
              ⟨.inr (.inl ⟨⟨i, hi⟩, ⟨w.length % ds[i], Nat.mod_lt _ (hds_pos ⟨i, hi⟩)⟩⟩),
                w.length + 1⟩
              ⟨.inr (.inl ⟨⟨i + 1, hi_lt⟩, zeroFin ⟨i + 1, hi_lt⟩⟩), w.length⟩ := by
            rw [TwoWayFA.step_iff]
            refine ⟨.left, TwoWayFA.stepDir_iff.mpr
              ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
            dsimp only; rw [twoWayTape_rend w (by omega)]; dsimp only [M]; simp [hodd, hmod0, hi_lt]
          obtain ⟨c, hrc, hacc_c⟩ := hih.mpr (fun k hk => hall k (by omega))
          rw [ite_eq_left (by omega : (i + 1) % 2 = 0)] at hrc
          exact ⟨c, (Relation.ReflTransGen.single hstep1).trans hrc, hacc_c⟩
  refine ⟨Q', inferInstance, M, hcard, hsweep, hnondet, hdet_imp, ?_⟩
  ext w
  rw [TwoWayFA.mem_accepts]
  change (∃ c, M.Reaches w M.initCfg c ∧ M.IsAccepting w c) ↔ w ∈ A.accepts ∧ ℓ ∣ w.length
  rw [NFA.mem_accepts, hacc, dvd_iff_forall_mem_primePowerList hℓ]
  simp only [Set.mem_singleton_iff, exists_eq_left]
  change _ ↔ ⟨0, hn⟩ ∈ A.eval w ∧ _
  have hmem_iff : (∀ d ∈ primePowerList ℓ, d ∣ w.length) ↔ ∀ k : Fin r, ds[k.val] ∣ w.length := by
    constructor
    · intro h k; exact h ds[k.val] (List.getElem_mem k.isLt)
    · intro h d hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
      exact h ⟨k, hk⟩
  rw [hmem_iff]
  constructor
  · rintro ⟨c, hreach, hacc_c⟩
    have hsplit : M.Reaches w M.initCfg ⟨.inl ⟨0, hn⟩, w.length + 1⟩ ∧
        ∃ c', M.Reaches w ⟨.inl ⟨0, hn⟩, w.length + 1⟩ c' ∧ M.IsAccepting w c' := by
      suffices haux : ∀ c₁, M.Reaches w M.initCfg c₁ →
          ∀ c₂, M.Reaches w c₁ c₂ → M.IsAccepting w c₂ →
            (∃ q, c₁.state = .inl q ∧ c₁.pos ≤ w.length + 1) →
            M.Reaches w M.initCfg ⟨.inl ⟨0, hn⟩, w.length + 1⟩ ∧
              ∃ c', M.Reaches w ⟨.inl ⟨0, hn⟩, w.length + 1⟩ c' ∧ M.IsAccepting w c' from
        haux M.initCfg .refl c hreach hacc_c
          ⟨⟨0, hn⟩, TwoWayFA.initCfg_state M, by rw [TwoWayFA.initCfg_pos]; omega⟩
      intro c₁ hinit c₂ h12
      induction h12 using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hacc2 ⟨_, _, hle⟩
        have := (TwoWayFA.isAccepting_iff.mp hacc2).1; omega
      | @head a b hstep hrest ih =>
        intro hacc2 ⟨q, hqs, hle⟩
        rw [TwoWayFA.step_iff] at hstep
        obtain ⟨d, hsd⟩ := hstep
        rw [TwoWayFA.stepDir_iff] at hsd
        obtain ⟨hle_a, hδ, hmv⟩ := hsd
        have hstep' : M.Step w a b :=
          TwoWayFA.step_iff.mpr ⟨d, TwoWayFA.stepDir_iff.mpr ⟨hle_a, hδ, hmv⟩⟩
        by_cases ha_rend : a.pos = w.length + 1
        · rw [hqs, ha_rend, twoWayTape_rend w (by omega)] at hδ
          change (b.state, d) ∈ (if q = ⟨0, hn⟩ then _ else (∅ : Set (Q' × Dir))) at hδ
          by_cases hq0 : q = ⟨0, hn⟩
          · subst hq0
            have ha_eq : a = ⟨.inl ⟨0, hn⟩, w.length + 1⟩ := TWConfig.ext hqs ha_rend
            rw [ha_eq] at hinit hstep'
            exact ⟨hinit, c₂, (Relation.ReflTransGen.single hstep').trans hrest, hacc2⟩
          · rw [ite_eq_right hq0] at hδ; exact hδ.elim
        · have ha_pos : 1 ≤ a.pos := by
            by_contra h0
            have ha0 : a.pos = 0 := by omega
            rw [hqs, ha0, twoWayTape_zero] at hδ; exact hδ.elim
          rw [hqs, twoWayTape_of_le w ha_pos (by omega)] at hδ
          obtain ⟨q', -, heq⟩ := hδ
          have hbs : b.state = .inl q' := (Prod.mk.inj heq).1
          have hbd : d = .right := (Prod.mk.inj heq).2
          subst hbd
          exact ih (hinit.tail hstep') hacc2 ⟨q', hbs, by dsimp only at hmv; omega⟩
    obtain ⟨h0_reach, c', hc'_reach, hc'_acc⟩ := hsplit
    have hA_mem : ⟨0, hn⟩ ∈ A.eval w := by
      have h := (hphase0_reach w w.length le_rfl ⟨0, hn⟩).mp h0_reach
      simpa using h
    refine ⟨hA_mem, ?_⟩
    by_cases hr0 : 0 < r
    · rcases Relation.ReflTransGen.cases_head hc'_reach with rfl | ⟨c_mid, hstep, hrest⟩
      · have := (TwoWayFA.isAccepting_iff.mp hc'_acc).1; dsimp only at this; omega
      · rw [TwoWayFA.step_iff] at hstep; obtain ⟨d, hsd⟩ := hstep
        rw [TwoWayFA.stepDir_iff] at hsd
        dsimp only at hsd
        rw [twoWayTape_rend w (by omega)] at hsd
        have hδ := hsd.2.1; have hmv := hsd.2.2
        dsimp only [M] at hδ
        simp only [ite_true, hr0, ↓reduceDIte, Set.mem_singleton_iff, Prod.mk.injEq] at hδ
        rcases hδ with ⟨hmid_s, rfl⟩
        have hmid_eq : c_mid = ⟨.inr (.inl ⟨⟨0, hr0⟩, zeroFin ⟨0, hr0⟩⟩), w.length⟩ :=
          TWConfig.ext hmid_s (by dsimp only at hmv; dsimp only; omega)
        rw [hmid_eq] at hrest
        have htail := (htail_iff w 0 hr0).mp (by simpa using ⟨c', hrest, hc'_acc⟩)
        exact fun k => htail k (Nat.zero_le _)
    · intro k; have := k.isLt; omega
  · rintro ⟨hA_mem, hall⟩
    have h0_reach : M.Reaches w M.initCfg ⟨.inl ⟨0, hn⟩, w.length + 1⟩ :=
      (hphase0_reach w w.length le_rfl ⟨0, hn⟩).mpr (by simpa using hA_mem)
    by_cases hr0 : 0 < r
    · have hstep0 : M.Step w ⟨.inl ⟨0, hn⟩, w.length + 1⟩
          ⟨.inr (.inl ⟨⟨0, hr0⟩, zeroFin ⟨0, hr0⟩⟩), w.length⟩ := by
        rw [TwoWayFA.step_iff]
        refine ⟨.left, TwoWayFA.stepDir_iff.mpr
          ⟨le_rfl, ?_, ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩
        dsimp only; rw [twoWayTape_rend w (by omega)]; dsimp only [M]; simp [hr0]
      obtain ⟨c, hrc, hacc_c⟩ := (htail_iff w 0 hr0).mpr (fun k _ => hall k)
      simp only [Nat.zero_mod, ↓reduceIte] at hrc
      exact ⟨c, h0_reach.trans ((Relation.ReflTransGen.single hstep0).trans hrc), hacc_c⟩
    · have hr_eq : r = 0 := by omega
      have hstep0 : M.Step w ⟨.inl ⟨0, hn⟩, w.length + 1⟩ ⟨.inl ⟨0, hn⟩, w.length + 2⟩ := by
        rw [TwoWayFA.step_iff]
        refine ⟨.right, TwoWayFA.stepDir_iff.mpr ⟨le_rfl, ?_, rfl⟩⟩
        dsimp only; rw [twoWayTape_rend w (by omega)]; dsimp only [M]; simp [hr0]
      exact ⟨_, h0_reach.tail hstep0, TwoWayFA.isAccepting_iff.mpr ⟨rfl, ⟨hr_eq, rfl⟩⟩⟩

end Papers.arxiv_2307_16700
