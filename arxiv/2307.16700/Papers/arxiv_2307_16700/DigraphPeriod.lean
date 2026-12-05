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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ultimate Periodicity of Finite Directed Graphs

This module proves the finite-digraph periodicity theorems underlying the unary two-way
automaton analysis of Mereghetti and Pighizzini (`[MP01, Section 3]`), used in
`th:upperBoundF-LA` (Theorem 1 of `arXiv:2307.16700`) and in the disproof of Corollary 1.

## Main definitions

- `RelPow E k u v`: existence of a directed walk of exact length `k` from `u` to `v` in `E`.
- `SameSCC E u v`: mutual reachability in `E`.
- `InNontrivialSCC E u`: existence of a nonempty closed walk at `u`.
- `sccPeriod E u`: greatest common divisor of all closed-walk lengths at `u`.
- `digraphPeriod E`: least common multiple of `sccPeriod E u` over all vertices in nontrivial SCCs.

## Main results

- `sccPeriod_le_card_scc`: the period of a nontrivial SCC is at most its cardinality.
- `scc_saturation`: in a strongly connected component of size `k` and period `d`, every
  congruence-compatible walk length `t ≥ k ^ 2` is realized.
- `brauer_frobenius`: any multiple `N ≥ n ^ 2` of `gcd(d₁, ..., dₛ)` (where `∑ dᵢ ≤ n`) is a
  nonnegative integer linear combination of `d₁, ..., dₛ`.
- `relPow_periodic`: for every finite digraph `E` on `n` vertices and every `t ≥ 4 * n ^ 2`,
  `RelPow E t u v ↔ RelPow E (t + digraphPeriod E) u v`.
- `relPow_pump_single_scc`: every walk of length `t ≥ 2 * n ^ 2` can be pumped by arbitrary
  multiples of `sccPeriod E w` for a single vertex `w` in a nontrivial SCC.
-/

public section

namespace Papers.arxiv_2307_16700

variable {Q : Type*}

/-- Existence of a directed walk of exact length `k` from `u` to `v` in relation `E`. -/
def RelPow (E : Q → Q → Prop) : ℕ → Q → Q → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w, E u w ∧ RelPow E k w v

@[simp]
theorem relPow_zero (E : Q → Q → Prop) (u v : Q) : RelPow E 0 u v ↔ u = v := by
  simp [RelPow]

theorem relPow_one (E : Q → Q → Prop) (u v : Q) : RelPow E 1 u v ↔ E u v := by
  simp [RelPow]

theorem relPow_succ (E : Q → Q → Prop) (k : ℕ) (u v : Q) :
    RelPow E (k + 1) u v ↔ ∃ w, E u w ∧ RelPow E k w v := by
  rw [RelPow]

theorem RelPow.trans {E : Q → Q → Prop} {a b : ℕ} {u v w : Q}
    (h1 : RelPow E a u v) (h2 : RelPow E b v w) : RelPow E (a + b) u w := by
  induction a generalizing u with
  | zero =>
    rw [relPow_zero] at h1
    subst h1
    simpa using h2
  | succ a ih =>
    obtain ⟨z, huz, hzv⟩ := h1
    rw [Nat.succ_add]
    exact ⟨z, huz, ih hzv⟩

theorem RelPow.split {E : Q → Q → Prop} {a b : ℕ} {u w : Q}
    (h : RelPow E (a + b) u w) : ∃ v, RelPow E a u v ∧ RelPow E b v w := by
  induction a generalizing u with
  | zero => exact ⟨u, (relPow_zero E u u).mpr rfl, by simpa using h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    obtain ⟨z, huz, hzw⟩ := h
    obtain ⟨v, hzv, hvw⟩ := ih hzw
    exact ⟨v, ⟨z, huz, hzv⟩, hvw⟩

theorem relPow_iff_exists_seq {E : Q → Q → Prop} {k : ℕ} {u v : Q} :
    RelPow E k u v ↔
      ∃ f : Fin (k + 1) → Q, f 0 = u ∧ f (Fin.last k) = v ∧
        ∀ i : Fin k, E (f i.castSucc) (f i.succ) := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro h
      rw [relPow_zero] at h
      subst h
      exact ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨f, h0, hlast, -⟩
      rw [relPow_zero]
      exact h0.symm.trans hlast
  | succ k ih =>
    constructor
    · rintro ⟨w, huw, hwv⟩
      obtain ⟨f, hf0, hflast, hfstep⟩ := ih.mp hwv
      refine ⟨Fin.cons u f, rfl, by simpa using hflast, ?_⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [hf0] using huw
      · intro j
        simpa using hfstep j
    · rintro ⟨f, h0, hlast, hstep⟩
      refine ⟨f 1, by simpa [h0] using hstep 0, ?_⟩
      rw [ih]
      refine ⟨fun j => f j.succ, rfl, by simpa using hlast, fun j => ?_⟩
      simpa using hstep j.succ

private lemma relPow_subwalk {E : Q → Q → Prop} {k : ℕ} {f : Fin (k + 1) → Q}
    (hfstep : ∀ i : Fin k, E (f i.castSucc) (f i.succ)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k) :
    RelPow E (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := by
  rw [relPow_iff_exists_seq]
  refine ⟨fun r => f ⟨a + r.val, by omega⟩,
    congrArg f (Fin.ext (by simp)),
    congrArg f (Fin.ext (by simp [Fin.last]; omega)), ?_⟩
  intro r
  have hstep := hfstep ⟨a + r.val, by omega⟩
  have h1 : (⟨a + r.val, by omega⟩ : Fin k).castSucc = ⟨a + r.castSucc.val, by omega⟩ :=
    Fin.ext rfl
  have h2 : (⟨a + r.val, by omega⟩ : Fin k).succ = ⟨a + r.succ.val, by omega⟩ :=
    Fin.ext (by simp; omega)
  rw [h1, h2] at hstep
  exact hstep

/-- Reachability in directed graph `E`. -/
def Reach (E : Q → Q → Prop) (u v : Q) : Prop :=
  ∃ k, RelPow E k u v

theorem Reach.refl (E : Q → Q → Prop) (u : Q) : Reach E u u :=
  ⟨0, (relPow_zero E u u).mpr rfl⟩

theorem Reach.trans {E : Q → Q → Prop} {u v w : Q}
    (h1 : Reach E u v) (h2 : Reach E v w) : Reach E u w := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, ha.trans hb⟩

/-- Strong connectivity equivalence relation on `Q`. -/
def SameSCC (E : Q → Q → Prop) (u v : Q) : Prop :=
  Reach E u v ∧ Reach E v u

theorem SameSCC.refl (E : Q → Q → Prop) (u : Q) : SameSCC E u u :=
  ⟨Reach.refl E u, Reach.refl E u⟩

theorem SameSCC.symm {E : Q → Q → Prop} {u v : Q} (h : SameSCC E u v) : SameSCC E v u :=
  ⟨h.2, h.1⟩

theorem SameSCC.trans {E : Q → Q → Prop} {u v w : Q}
    (h1 : SameSCC E u v) (h2 : SameSCC E v w) : SameSCC E u w :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- A vertex lies in a nontrivial strongly connected component iff it belongs to a positive-length
closed walk. -/
def InNontrivialSCC (E : Q → Q → Prop) (u : Q) : Prop :=
  ∃ k > 0, RelPow E k u u

theorem inNontrivialSCC_of_sameSCC {E : Q → Q → Prop} {u v : Q}
    (hs : SameSCC E u v) (hu : InNontrivialSCC E u) : InNontrivialSCC E v := by
  obtain ⟨k, hk, hku⟩ := hu
  obtain ⟨a, ha⟩ := hs.2
  obtain ⟨b, hb⟩ := hs.1
  exact ⟨a + k + b, by omega, (ha.trans hku).trans hb⟩

/-- Greatest common divisor of all closed-walk lengths at `u`. -/
noncomputable def sccPeriod (E : Q → Q → Prop) (u : Q) : ℕ :=
  sSup { d : ℕ | ∀ k, RelPow E k u u → d ∣ k }

private lemma sccPeriod_set_bddAbove {E : Q → Q → Prop} {u : Q} (hu : InNontrivialSCC E u) :
    BddAbove { d : ℕ | ∀ k, RelPow E k u u → d ∣ k } := by
  obtain ⟨k₀, hk₀, hwalk⟩ := hu
  exact ⟨k₀, fun d hd => Nat.le_of_dvd hk₀ (hd k₀ hwalk)⟩

theorem sccPeriod_pos {E : Q → Q → Prop} {u : Q} (hu : InNontrivialSCC E u) :
    0 < sccPeriod E u := by
  have h1 : 1 ∈ { d : ℕ | ∀ k, RelPow E k u u → d ∣ k } := fun _ _ => one_dvd _
  exact lt_of_lt_of_le Nat.zero_lt_one (le_csSup (sccPeriod_set_bddAbove hu) h1)

theorem sccPeriod_dvd {E : Q → Q → Prop} {u : Q} (hu : InNontrivialSCC E u) {k : ℕ}
    (hk : RelPow E k u u) : sccPeriod E u ∣ k := by
  have hmem : sccPeriod E u ∈ { d : ℕ | ∀ k, RelPow E k u u → d ∣ k } :=
    Nat.sSup_mem ⟨1, fun _ _ => one_dvd _⟩ (sccPeriod_set_bddAbove hu)
  exact hmem k hk

theorem dvd_sccPeriod {E : Q → Q → Prop} {u : Q} (hu : InNontrivialSCC E u) {d : ℕ}
    (hd : ∀ k, RelPow E k u u → d ∣ k) : d ∣ sccPeriod E u := by
  have hmem : sccPeriod E u ∈ { d : ℕ | ∀ k, RelPow E k u u → d ∣ k } :=
    Nat.sSup_mem ⟨1, fun _ _ => one_dvd _⟩ (sccPeriod_set_bddAbove hu)
  have hlcm_mem : Nat.lcm d (sccPeriod E u) ∈ { d : ℕ | ∀ k, RelPow E k u u → d ∣ k } :=
    fun k hk => Nat.lcm_dvd (hd k hk) (hmem k hk)
  have hle : Nat.lcm d (sccPeriod E u) ≤ sccPeriod E u :=
    le_csSup (sccPeriod_set_bddAbove hu) hlcm_mem
  have hge : sccPeriod E u ≤ Nat.lcm d (sccPeriod E u) := by
    by_cases hd0 : d = 0
    · obtain ⟨k₀, hk₀, hwalk⟩ := hu
      have := hd k₀ hwalk
      rw [hd0, zero_dvd_iff] at this
      omega
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0 (sccPeriod_pos hu).ne'))
        (Nat.dvd_lcm_right d _)
  have heq : Nat.lcm d (sccPeriod E u) = sccPeriod E u := le_antisymm hle hge
  rw [← heq]
  exact Nat.dvd_lcm_left d _

theorem sccPeriod_eq_of_sameSCC {E : Q → Q → Prop} {u v : Q}
    (hs : SameSCC E u v) (hu : InNontrivialSCC E u) : sccPeriod E u = sccPeriod E v := by
  have hv := inNontrivialSCC_of_sameSCC hs hu
  have hdiv : ∀ {x y : Q}, SameSCC E x y → InNontrivialSCC E x →
      sccPeriod E x ∣ sccPeriod E y := by
    intro x y hxy hx
    apply dvd_sccPeriod (inNontrivialSCC_of_sameSCC hxy hx)
    intro k hk
    obtain ⟨a, ha⟩ := hxy.1
    obtain ⟨b, hb⟩ := hxy.2
    have h1 : sccPeriod E x ∣ a + b := sccPeriod_dvd hx (ha.trans hb)
    have h2 : sccPeriod E x ∣ (a + k) + b := sccPeriod_dvd hx ((ha.trans hk).trans hb)
    have h3 : (a + k) + b = (a + b) + k := by omega
    rw [h3] at h2
    exact (Nat.dvd_add_right h1).mp h2
  exact Nat.dvd_antisymm (hdiv hs hu) (hdiv hs.symm hv)

/-- Cardinality of the strongly connected component of `u` in `E`. -/
noncomputable def sccCard [Fintype Q] (E : Q → Q → Prop) (u : Q) : ℕ := by
  classical
  exact (Finset.univ.filter (SameSCC E u)).card

theorem sccCard_le_card [Fintype Q] (E : Q → Q → Prop) (u : Q) :
    sccCard E u ≤ Fintype.card Q := by
  classical
  unfold sccCard
  exact Finset.card_le_univ _

theorem sccCard_le_of_subset [Fintype Q] {E : Q → Q → Prop} {u : Q} {S : Finset Q}
    (h : ∀ z, SameSCC E u z → z ∈ S) : sccCard E u ≤ S.card := by
  classical
  unfold sccCard
  exact Finset.card_le_card (fun z hz => h z (Finset.mem_filter.mp hz).2)

theorem sccCard_add_le_of_disjoint [Fintype Q] {E₁ E₂ : Q → Q → Prop} {u₁ u₂ : Q}
    (h : ∀ z, ¬ (SameSCC E₁ u₁ z ∧ SameSCC E₂ u₂ z)) :
    sccCard E₁ u₁ + sccCard E₂ u₂ ≤ Fintype.card Q := by
  classical
  unfold sccCard
  have hdisj : Disjoint (Finset.univ.filter (SameSCC E₁ u₁))
      (Finset.univ.filter (SameSCC E₂ u₂)) := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact h z ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

private lemma sccCard_eq_card_subtype [Fintype Q] {E : Q → Q → Prop} {u : Q}
    [DecidablePred (SameSCC E u)] :
    sccCard E u = Fintype.card { z : Q // SameSCC E u z } := by
  classical
  unfold sccCard
  rw [Fintype.card_subtype]
  congr 1
  ext z
  simp

/-- The period of any vertex in a nontrivial SCC is at most the cardinality of its SCC. -/
theorem sccPeriod_le_card_scc [Fintype Q] {E : Q → Q → Prop} {u : Q}
    (hu : InNontrivialSCC E u) :
    sccPeriod E u ≤ sccCard E u := by
  classical
  rw [sccCard_eq_card_subtype]
  have hex : ∃ k, 0 < k ∧ RelPow E k u u := hu
  let c := Nat.find hex
  obtain ⟨hc_pos, hc_walk⟩ := Nat.find_spec hex
  obtain ⟨f, hf0, hflast, hfstep⟩ := relPow_iff_exists_seq.mp hc_walk
  have hfn0 : f ⟨0, by omega⟩ = u := hf0
  have hfnc : f ⟨c, by omega⟩ = u := hflast
  have hin : ∀ r : Fin c, SameSCC E u (f r.castSucc) := by
    intro r
    have h1 : Reach E u (f r.castSucc) := by
      have hw := relPow_subwalk hfstep (a := 0) (b := r.val) (Nat.zero_le r.val) (by omega)
      rw [hfn0] at hw
      exact ⟨r.val, hw⟩
    have h2 : Reach E (f r.castSucc) u := by
      have hw := relPow_subwalk hfstep (a := r.val) (b := c) (by omega) le_rfl
      rw [hfnc] at hw
      exact ⟨c - r.val, hw⟩
    exact ⟨h1, h2⟩
  have hinj : Function.Injective (fun r : Fin c =>
      (⟨f r.castSucc, hin r⟩ : { z : Q // SameSCC E u z })) := by
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hfeq : f a.castSucc = f b.castSucc := congrArg Subtype.val hab
    have h1 : RelPow E a.val u (f a.castSucc) := by
      have hw := relPow_subwalk hfstep (a := 0) (b := a.val) (Nat.zero_le a.val) (by omega)
      rw [hfn0] at hw; exact hw
    have h2 : RelPow E (c - b.val) (f b.castSucc) u := by
      have hw := relPow_subwalk hfstep (a := b.val) (b := c) (by omega) le_rfl
      rw [hfnc] at hw; exact hw
    rw [← hfeq] at h2
    exact Nat.find_min hex (by omega : a.val + (c - b.val) < c) ⟨by omega, h1.trans h2⟩
  have hcle : c ≤ Fintype.card { z : Q // SameSCC E u z } := by
    simpa using Fintype.card_le_of_injective _ hinj
  exact le_trans (Nat.le_of_dvd hc_pos (sccPeriod_dvd hu hc_walk)) hcle

/-- Shortest walk length between two vertices in the same SCC is `< |SCC|`. -/
theorem exists_short_walk_in_scc [Fintype Q] {E : Q → Q → Prop} {u v : Q}
    (hreach : Reach E u v) (hscc : SameSCC E u v) :
    ∃ k < sccCard E u, RelPow E k u v := by
  classical
  rw [sccCard_eq_card_subtype]
  let k := Nat.find hreach
  have hk : RelPow E k u v := Nat.find_spec hreach
  have hmin : ∀ k' < k, ¬ RelPow E k' u v := fun k' hk' => Nat.find_min hreach hk'
  refine ⟨k, ?_, hk⟩
  obtain ⟨f, hf0, hflast, hfstep⟩ := relPow_iff_exists_seq.mp hk
  have hfn0 : f ⟨0, by omega⟩ = u := hf0
  have hfnk : f ⟨k, by omega⟩ = v := hflast
  have hin : ∀ i : Fin (k + 1), SameSCC E u (f i) := by
    intro i
    have h1 : Reach E u (f i) := by
      have hw := relPow_subwalk hfstep (a := 0) (b := i.val) (Nat.zero_le i.val) (by omega)
      rw [hfn0] at hw; exact ⟨i.val, hw⟩
    have h2 : Reach E (f i) v := by
      have hw := relPow_subwalk hfstep (a := i.val) (b := k) (by omega) le_rfl
      rw [hfnk] at hw; exact ⟨k - i.val, hw⟩
    exact ⟨h1, h2.trans hscc.2⟩
  have hinj : Function.Injective (fun i : Fin (k + 1) =>
      (⟨f i, hin i⟩ : { x : Q // SameSCC E u x })) := by
    intro i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hfeq : f i = f j := congrArg Subtype.val hij
    have h1 : RelPow E i.val u (f i) := by
      have hw := relPow_subwalk hfstep (a := 0) (b := i.val) (Nat.zero_le i.val) (by omega)
      rw [hfn0] at hw; exact hw
    have h2 : RelPow E (k - j.val) (f j) v := by
      have hw := relPow_subwalk hfstep (a := j.val) (b := k) (by omega) le_rfl
      rw [hfnk] at hw; exact hw
    rw [← hfeq] at h2
    exact hmin (i.val + (k - j.val)) (by omega) (h1.trans h2)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Shortest walk length in an arbitrary finite graph `Q` is `< Fintype.card Q`. -/
theorem exists_short_walk [Fintype Q] {E : Q → Q → Prop} {u v : Q} (hreach : Reach E u v) :
    ∃ k < Fintype.card Q, RelPow E k u v := by
  classical
  let k := Nat.find hreach
  have hk : RelPow E k u v := Nat.find_spec hreach
  have hmin : ∀ k' < k, ¬ RelPow E k' u v := fun k' hk' => Nat.find_min hreach hk'
  refine ⟨k, ?_, hk⟩
  obtain ⟨f, hf0, hflast, hfstep⟩ := relPow_iff_exists_seq.mp hk
  have hfn0 : f ⟨0, by omega⟩ = u := hf0
  have hfnk : f ⟨k, by omega⟩ = v := hflast
  have hinj : Function.Injective f := by
    intro i j hfeq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hfeq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have h1 : RelPow E i.val u (f i) := by
      have hw := relPow_subwalk hfstep (a := 0) (b := i.val) (Nat.zero_le i.val) (by omega)
      rw [hfn0] at hw; exact hw
    have h2 : RelPow E (k - j.val) (f j) v := by
      have hw := relPow_subwalk hfstep (a := j.val) (b := k) (by omega) le_rfl
      rw [hfnk] at hw; exact hw
    rw [← hfeq] at h2
    exact hmin (i.val + (k - j.val)) (by omega) (h1.trans h2)
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  omega

/-- Shortest positive closed walk in a strongly connected primitive finite graph has length
`≤ Fintype.card V - 1` when `Fintype.card V ≥ 2`. -/
private theorem exists_short_cycle_primitive {V : Type*} [Fintype V] [Nonempty V]
    {H : V → V → Prop}
    (hnontriv : ∀ x : V, InNontrivialSCC H x)
    (hprim : ∀ x : V, sccPeriod H x = 1) :
    ∃ (x₀ : V) (c : ℕ), 0 < c ∧
      (2 ≤ Fintype.card V → c ≤ Fintype.card V - 1) ∧
      RelPow H c x₀ x₀ := by
  classical
  have hex : ∃ c : ℕ, 0 < c ∧ ∃ x : V, RelPow H c x x := by
    obtain ⟨x⟩ := ‹Nonempty V›
    obtain ⟨c, hc, hwalk⟩ := hnontriv x
    exact ⟨c, hc, x, hwalk⟩
  let c := Nat.find hex
  obtain ⟨hc_pos, x₀, hx₀⟩ := Nat.find_spec hex
  have hc_min : ∀ c' < c, ¬ (0 < c' ∧ ∃ x : V, RelPow H c' x x) := fun c' hc' =>
    Nat.find_min hex hc'
  obtain ⟨f, _, _, hfstep⟩ := relPow_iff_exists_seq.mp hx₀
  have hinj : Function.Injective (fun i : Fin c => f i.castSucc) := by
    intro i j heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hcyc : RelPow H (j.val - i.val) (f i.castSucc) (f i.castSucc) := by
      have hw := relPow_subwalk hfstep (a := i.val) (b := j.val) (Nat.le_of_lt hlt) (by omega)
      have heq' : f ⟨j.val, by omega⟩ = f i.castSucc := heq.symm
      rw [heq'] at hw
      exact hw
    exact hc_min (j.val - i.val) (by omega) ⟨by omega, f i.castSucc, hcyc⟩
  have hcle : c ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective _ hinj
  refine ⟨x₀, c, hc_pos, ?_, hx₀⟩
  intro hge2
  by_contra hgt
  have hceq : c = Fintype.card V := by omega
  have hdvd_all : ∀ k : ℕ, ∀ x : V, RelPow H k x x → c ∣ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hwalk
      by_cases hk0 : k = 0
      · subst hk0; exact dvd_zero c
      · obtain ⟨g, hg0, hglast, hgstep⟩ := relPow_iff_exists_seq.mp hwalk
        have hgn0 : g ⟨0, by omega⟩ = x := hg0
        have hgnk : g ⟨k, by omega⟩ = x := hglast
        have hrep : ∃ j : ℕ, ∃ _ : j ≤ k, ∃ i : ℕ, ∃ _ : i < j,
            g ⟨i, by omega⟩ = g ⟨j, by omega⟩ :=
          ⟨k, le_rfl, 0, Nat.pos_of_ne_zero hk0, hgn0.trans hgnk.symm⟩
        let j := Nat.find hrep
        obtain ⟨hjk, i, hij, hgij⟩ := Nat.find_spec hrep
        have hj_inj : Function.Injective (fun r : Fin j => g ⟨r.val, by omega⟩) := by
          intro a b hab
          by_contra hne
          wlog hlt : a < b generalizing a b
          · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
          exact Nat.find_min hrep b.isLt ⟨by omega, a.val, hlt, hab⟩
        have hjle : j ≤ Fintype.card V := by
          simpa using Fintype.card_le_of_injective _ hj_inj
        have hcyc : RelPow H (j - i) (g ⟨i, by omega⟩) (g ⟨i, by omega⟩) := by
          have hw := relPow_subwalk hgstep (a := i) (b := j) (Nat.le_of_lt hij) hjk
          rw [← hgij] at hw
          exact hw
        have hle_ji : c ≤ j - i := by
          by_contra hlt_ji
          exact hc_min (j - i) (by omega) ⟨by omega, g ⟨i, by omega⟩, hcyc⟩
        have hi0 : i = 0 := by omega
        have hjc : j = c := by omega
        have hrem : RelPow H (k - c) x x := by
          have hsub := relPow_subwalk hgstep (a := c) (b := k) (by omega) le_rfl
          have hgc : g ⟨c, by omega⟩ = x := by
            have h1 : g ⟨c, by omega⟩ = g ⟨j, by omega⟩ := by
              congr 1; exact Fin.ext (by simp; omega)
            have h2 : g ⟨i, by omega⟩ = x := by
              have : (⟨i, by omega⟩ : Fin (k + 1)) = ⟨0, by omega⟩ := Fin.ext hi0
              rw [this]; exact hgn0
            exact h1.trans (hgij.symm.trans h2)
          rwa [hgc, hgnk] at hsub
        have hdvd_rem : c ∣ k - c := ih (k - c) (by omega) x hrem
        have hkeq : k = (k - c) + c := by omega
        rw [hkeq]
        exact dvd_add hdvd_rem dvd_rfl
  have hc_dvd_one : c ∣ 1 := by
    rw [← hprim x₀]
    exact dvd_sccPeriod (hnontriv x₀) (fun k hk => hdvd_all k x₀ hk)
  have hc1 : c = 1 := Nat.eq_one_of_dvd_one hc_dvd_one
  omega

/-- **Primitive Digraph Saturation**: in a strongly connected digraph `H` on `m` vertices with
period `1`, there exists `x₀` such that for every `t ≥ (m - 1) ^ 2` and every `y`,
`RelPow H t x₀ y` holds. -/
private theorem primitive_saturation {V : Type*} [Fintype V] [Nonempty V]
    {H : V → V → Prop}
    (hstrong : ∀ x y : V, Reach H x y)
    (hnontriv : ∀ x : V, InNontrivialSCC H x)
    (hprim : ∀ x : V, sccPeriod H x = 1) :
    ∃ x₀ : V, ∀ t ≥ (Fintype.card V - 1) ^ 2, ∀ y : V, RelPow H t x₀ y := by
  classical
  let m := Fintype.card V
  obtain ⟨x₀, c, hc_pos, hc_le, hx₀⟩ := exists_short_cycle_primitive hnontriv hprim
  refine ⟨x₀, ?_⟩
  let S : ℕ → Finset V := fun t => Finset.univ.filter (fun y => RelPow H t x₀ y)
  have hS_mem : ∀ t y, y ∈ S t ↔ RelPow H t x₀ y := fun t y => by simp [S]
  have hS_step : ∀ t u v, u ∈ S t → H u v → v ∈ S (t + 1) := by
    intro t u v hu huv
    rw [hS_mem] at hu ⊢
    exact hu.trans ((relPow_one H u v).mpr huv)
  have hS_mono_c : ∀ t, S t ⊆ S (t + c) := by
    intro t y hy
    rw [hS_mem] at hy ⊢
    rw [Nat.add_comm]
    exact hx₀.trans hy
  have hS_step_eq : ∀ t₁ t₂, S t₁ = S t₂ → S (t₁ + 1) = S (t₂ + 1) := by
    intro t₁ t₂ heq
    ext y
    simp only [hS_mem]
    constructor
    · intro h
      obtain ⟨z, hz, hzy⟩ := RelPow.split (a := t₁) (b := 1) h
      have hz2 : z ∈ S t₂ := heq ▸ (hS_mem t₁ z).mpr hz
      exact ((hS_mem t₂ z).mp hz2).trans hzy
    · intro h
      obtain ⟨z, hz, hzy⟩ := RelPow.split (a := t₂) (b := 1) h
      have hz1 : z ∈ S t₁ := heq.symm ▸ (hS_mem t₂ z).mpr hz
      exact ((hS_mem t₁ z).mp hz1).trans hzy
  have hstab : ∃ r ≤ m - 1, S (r * c) = S ((r + 1) * c) := by
    by_contra hno
    push Not at hno
    have hcard_ge : ∀ r ≤ m, r + 1 ≤ (S (r * c)).card := by
      intro r hr
      induction r with
      | zero =>
        have hx0_in : x₀ ∈ S (0 * c) := by
          simpa using (hS_mem 0 x₀).mpr ((relPow_zero H x₀ x₀).mpr rfl)
        exact Finset.one_le_card.mpr ⟨x₀, hx0_in⟩
      | succ r ih =>
        have hne : S (r * c) ≠ S ((r + 1) * c) := hno r (by omega)
        have hsub : S (r * c) ⊆ S ((r + 1) * c) := by
          simpa [Nat.succ_mul] using hS_mono_c (r * c)
        have hlt : (S (r * c)).card < (S ((r + 1) * c)).card :=
          Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        have := ih (by omega)
        omega
    have hbig := hcard_ge m le_rfl
    have hle := Finset.card_le_univ (S (m * c))
    omega
  obtain ⟨r₀, hr₀, hstab_eq⟩ := hstab
  have hper : ∀ t ≥ (m - 1) * c, S (t + c) = S t := by
    have hfrom : ∀ k, S (r₀ * c + k) = S ((r₀ + 1) * c + k) := by
      intro k
      induction k with
      | zero => simpa using hstab_eq
      | succ k ih => simpa [Nat.add_assoc] using hS_step_eq _ _ ih
    intro t ht
    have hge : r₀ * c ≤ t := le_trans (Nat.mul_le_mul_right c hr₀) ht
    have heq := hfrom (t - r₀ * c)
    have h1 : r₀ * c + (t - r₀ * c) = t := by omega
    have h2 : (r₀ + 1) * c + (t - r₀ * c) = t + c := by rw [Nat.succ_mul]; omega
    rw [h1, h2] at heq
    exact heq.symm
  have : NeZero c := ⟨hc_pos.ne'⟩
  let B : ZMod c → Finset V := fun i => S ((m - 1) * c + i.val)
  have hB_walk : ∀ L u v i, RelPow H L u v → u ∈ B i → v ∈ B (i + L) := by
    intro L
    induction L with
    | zero =>
      intro u v i huv hu
      rw [relPow_zero] at huv
      subst huv
      simpa using hu
    | succ L ih =>
      intro u v i huv hu
      obtain ⟨w, huw, hwv⟩ := huv
      have hw : w ∈ B (i + 1) := by
        have hstep1 : w ∈ S ((m - 1) * c + i.val + 1) := hS_step _ u w hu huw
        by_cases hlt : i.val + 1 < c
        · have hval : (i + 1).val = i.val + 1 := by
            have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod c) := by simp
            rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          simpa [B, hval, Nat.add_assoc] using hstep1
        · have heqc : i.val + 1 = c := by have := i.val_lt; omega
          have hval : (i + 1).val = 0 := by
            have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod c) := by simp
            rw [hcast, ZMod.val_natCast, heqc, Nat.mod_self]
          have h2 : (m - 1) * c + i.val + 1 = (m - 1) * c + c := by omega
          rw [h2, hper ((m - 1) * c) le_rfl] at hstep1
          simpa [B, hval] using hstep1
      have hres := ih w v (i + 1) hwv hw
      have hadd : i + 1 + (L : ZMod c) = i + ((L + 1 : ℕ) : ZMod c) := by push_cast; ring
      rwa [hadd] at hres
  have hx₀_B0 : x₀ ∈ B 0 := by
    have h0 : x₀ ∈ S 0 := (hS_mem 0 x₀).mpr ((relPow_zero H x₀ x₀).mpr rfl)
    have hsub : ∀ k, S 0 ⊆ S (k * c) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul]
        exact Finset.Subset.trans ih (hS_mono_c (k * c))
    simpa [B] using hsub (m - 1) h0
  let K : Set (ZMod c) := { j | ∀ i, B i ⊆ B (i + j) }
  have hK_mem_of_x0 : ∀ j, x₀ ∈ B j → j ∈ K := by
    intro j hj i y hy
    have hwalk : RelPow H ((m - 1) * c + i.val) x₀ y := (hS_mem _ y).mp hy
    have h1 := hB_walk ((m - 1) * c + i.val) x₀ y j hwalk hj
    have hcast : j + (((m - 1) * c + i.val : ℕ) : ZMod c) = i + j := by
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val, add_comm]
    rwa [hcast] at h1
  have hK_add : ∀ j₁ j₂, j₁ ∈ K → j₂ ∈ K → j₁ + j₂ ∈ K := by
    intro j₁ j₂ h1 h2 i y hy
    have := h2 (i + j₁) (h1 i hy)
    rwa [add_assoc] at this
  have hK_neg : ∀ j, j ∈ K → -j ∈ K := by
    intro j hj
    have hmul : ∀ r : ℕ, (r : ZMod c) * j ∈ K := by
      intro r
      induction r with
      | zero => intro i; simp
      | succ r ih =>
        have : ((r + 1 : ℕ) : ZMod c) * j = (r : ZMod c) * j + j := by push_cast; ring
        rw [this]
        exact hK_add _ _ ih hj
    have hneg : ((c - 1 : ℕ) : ZMod c) * j = -j := by
      have hc1' : (c - 1 : ℕ) + 1 = c := by omega
      have hzero : (((c - 1 : ℕ) : ZMod c) + 1) * j = 0 := by
        have h0 : ((c - 1 : ℕ) : ZMod c) + 1 = (c : ZMod c) := by
          rw [← Nat.cast_add_one, hc1']
        rw [h0, ZMod.natCast_self, zero_mul]
      linear_combination hzero
    rw [← hneg]
    exact hmul (c - 1)
  have hK_cycle : ∀ L, RelPow H L x₀ x₀ → (L : ZMod c) ∈ K := by
    intro L hL
    apply hK_mem_of_x0
    have := hB_walk L x₀ x₀ 0 hL hx₀_B0
    simpa using this
  have hg_ex : ∃ g : ℕ, 0 < g ∧ (g : ZMod c) ∈ K := ⟨c, hc_pos, by
    rw [ZMod.natCast_self]; intro i; simp⟩
  let g := Nat.find hg_ex
  obtain ⟨hg_pos, hg_K⟩ := Nat.find_spec hg_ex
  have hg_dvd : ∀ (L : ℕ), (L : ZMod c) ∈ K → g ∣ L := by
    intro L hL
    have hmod_K : ((L % g : ℕ) : ZMod c) ∈ K := by
      have hdiv : L = g * (L / g) + L % g := (Nat.div_add_mod L g).symm
      have hqg : ((g * (L / g) : ℕ) : ZMod c) ∈ K := by
        have hmul : ∀ r : ℕ, ((g * r : ℕ) : ZMod c) ∈ K := by
          intro r
          induction r with
          | zero => intro i; simp
          | succ r ih =>
            have : ((g * (r + 1) : ℕ) : ZMod c) = ((g * r : ℕ) : ZMod c) + (g : ZMod c) := by
              push_cast; ring
            rw [this]
            exact hK_add _ _ ih hg_K
        exact hmul (L / g)
      have hsub : ((L % g : ℕ) : ZMod c) = (L : ZMod c) + -((g * (L / g) : ℕ) : ZMod c) := by
        have hcast : (L : ZMod c) = ((g * (L / g) : ℕ) : ZMod c) + ((L % g : ℕ) : ZMod c) := by
          rw [← Nat.cast_add, ← hdiv]
        rw [hcast]
        ring
      rw [hsub]
      exact hK_add _ _ hL (hK_neg _ hqg)
    by_contra hndvd
    have hmod_pos : 0 < L % g := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    exact Nat.find_min hg_ex (Nat.mod_lt L hg_pos) ⟨hmod_pos, hmod_K⟩
  have hg1 : g = 1 := by
    have hd : g ∣ sccPeriod H x₀ :=
      dvd_sccPeriod (hnontriv x₀) (fun L hL => hg_dvd L (hK_cycle L hL))
    rw [hprim x₀] at hd
    exact Nat.eq_one_of_dvd_one hd
  have h1K : (1 : ZMod c) ∈ K := by
    have : (g : ZMod c) ∈ K := hg_K
    simpa [hg1] using this
  have hall_K : ∀ j : ZMod c, j ∈ K := by
    intro j
    rw [← ZMod.natCast_zmod_val j]
    induction j.val with
    | zero => intro i; simp
    | succ r ih =>
      rw [Nat.cast_succ]
      exact hK_add _ _ ih h1K
  have hB_eq_univ : ∀ i : ZMod c, B i = Finset.univ := by
    intro i
    ext y
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨L, hL⟩ := hstrong x₀ y
    have hx₀_in : x₀ ∈ B (i + -(L : ZMod c)) := by
      simpa using hall_K (i + -(L : ZMod c)) 0 hx₀_B0
    have hy := hB_walk L x₀ y (i + -(L : ZMod c)) hL hx₀_in
    simpa [add_assoc] using hy
  intro t ht y
  have hbase : (m - 1) * c ≤ t := by
    by_cases hm1 : m = 1
    · simp [hm1]
    · have hm2 : 2 ≤ m := by have := Fintype.card_pos (α := V); omega
      calc (m - 1) * c ≤ (m - 1) * (m - 1) := Nat.mul_le_mul_left _ (hc_le hm2)
        _ = (m - 1) ^ 2 := (sq (m - 1)).symm
        _ ≤ t := ht
  have hred : ∀ q r, S ((m - 1) * c + r + q * c) = S ((m - 1) * c + r) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : (m - 1) * c + r + (q + 1) * c = ((m - 1) * c + r + q * c) + c := by ring
      rw [heq, hper _ (by omega), ih]
  let d := t - (m - 1) * c
  have ht_eq : t = (m - 1) * c + (d % c) + (d / c) * c := by
    have := Nat.div_add_mod d c
    have : (d / c) * c + d % c = d := by rw [Nat.mul_comm]; exact this
    omega
  rw [← hS_mem, ht_eq, hred]
  have hmod_lt : d % c < c := Nat.mod_lt d hc_pos
  have hval : ((d % c : ℕ) : ZMod c).val = d % c := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod_lt]
  have hy_in : y ∈ B ((d % c : ℕ) : ZMod c) := by rw [hB_eq_univ]; exact Finset.mem_univ y
  simpa [B, hval] using hy_in

/-- **SCC Saturation Lemma**: in any nontrivial strongly connected component of `E` containing `u`
with size `k` and period `d = sccPeriod E u`, for any `x, y` in that SCC and any `t ≥ k ^ 2`,
if there exists a walk from `x` to `y` of length `s ≡ t [MOD d]`, then `RelPow E t x y`. -/
theorem scc_saturation [Fintype Q] {E : Q → Q → Prop} {u x y : Q}
    (hu : InNontrivialSCC E u) (hx : SameSCC E u x) (hy : SameSCC E u y)
    {s t : ℕ} (hs : RelPow E s x y) (hmod : s ≡ t [MOD sccPeriod E u])
    (ht : (sccCard E u) ^ 2 ≤ t) :
    RelPow E t x y := by
  classical
  rw [sccCard_eq_card_subtype] at ht
  let C := { z : Q // SameSCC E u z }
  let k := Fintype.card C
  change k ^ 2 ≤ t at ht
  let d := sccPeriod E u
  have hd_pos : 0 < d := sccPeriod_pos hu
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hwalk_from_u : ∀ z : C, ∃ a, RelPow E a u z.1 := fun z => z.2.1
  choose dist_u hdist_u using hwalk_from_u
  let phi : C → ZMod d := fun z => (dist_u z : ZMod d)
  have hphi_walk : ∀ {z₁ z₂ : C} {L : ℕ}, RelPow E L z₁.1 z₂.1 →
      (L : ZMod d) = phi z₂ - phi z₁ := by
    intro z₁ z₂ L hL
    obtain ⟨b, hb⟩ := z₂.2.2
    have h1 : d ∣ dist_u z₂ + b := sccPeriod_dvd hu ((hdist_u z₂).trans hb)
    have h2 : d ∣ dist_u z₁ + L + b := sccPeriod_dvd hu (((hdist_u z₁).trans hL).trans hb)
    have h1' : ((dist_u z₂ + b : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr h1
    have h2' : ((dist_u z₁ + L + b : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ d).mpr h2
    push_cast at h1' h2'
    simp only [phi]
    linear_combination h2' - h1'
  have hV_nonempty : ∀ j : ZMod d, ∃ z : C, phi z = j := by
    intro j
    have ⟨k₀, hk₀, hcyc⟩ := hu
    have hbig : RelPow E (d * k₀) u u := by
      have hpow : ∀ r, RelPow E (r * k₀) u u := by
        intro r
        induction r with
        | zero => simp
        | succ r ih => rw [Nat.succ_mul]; exact ih.trans hcyc
      exact hpow d
    have hjlt : j.val ≤ d * k₀ := by have := j.val_lt; nlinarith
    have hsplit : d * k₀ = j.val + (d * k₀ - j.val) := by omega
    rw [hsplit] at hbig
    obtain ⟨w, hw1, hw2⟩ := RelPow.split hbig
    have hw_scc : SameSCC E u w := ⟨⟨j.val, hw1⟩, ⟨d * k₀ - j.val, hw2⟩⟩
    refine ⟨⟨w, hw_scc⟩, ?_⟩
    have hphi_u : phi ⟨u, SameSCC.refl E u⟩ = 0 := by
      have h1 : d ∣ dist_u ⟨u, SameSCC.refl E u⟩ := sccPeriod_dvd hu (hdist_u ⟨u, SameSCC.refl E u⟩)
      simpa [phi] using (ZMod.natCast_eq_zero_iff _ d).mpr h1
    have hw_phi := hphi_walk (z₁ := ⟨u, SameSCC.refl E u⟩) (z₂ := ⟨w, hw_scc⟩) hw1
    rw [hphi_u, sub_zero, ZMod.natCast_zmod_val] at hw_phi
    exact hw_phi.symm
  have hmin_ex : ∃ j₀ : ZMod d, ∀ j : ZMod d,
      (Finset.univ.filter (fun z : C => phi z = j₀)).card ≤
      (Finset.univ.filter (fun z : C => phi z = j)).card := by
    have hne : (Finset.univ : Finset (ZMod d)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ
      (fun j : ZMod d => (Finset.univ.filter (fun z : C => phi z = j)).card) hne
    exact ⟨j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
  obtain ⟨j₀, hj₀_min⟩ := hmin_ex
  let V := { z : C // phi z = j₀ }
  let m := Fintype.card V
  have : Nonempty V := by obtain ⟨z, hz⟩ := hV_nonempty j₀; exact ⟨⟨z, hz⟩⟩
  have hdm_le : d * m ≤ k := by
    have hsum : ∑ j : ZMod d, (Finset.univ.filter (fun z : C => phi z = j)).card = k := by
      simpa [k] using (Finset.card_eq_sum_card_fiberwise (f := phi) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hV_card : m = (Finset.univ.filter (fun z : C => phi z = j₀)).card := by
      simp [m, V, Fintype.card_subtype]
    have hle : ∑ _j : ZMod d, m ≤
        ∑ j : ZMod d, (Finset.univ.filter (fun z : C => phi z = j)).card :=
      Finset.sum_le_sum (fun j _ => hV_card ▸ hj₀_min j)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, hsum] at hle
    exact hle
  let H : V → V → Prop := fun a b => RelPow E d a.1.1 b.1.1
  have hH_pow : ∀ r (a b : V), RelPow H r a b ↔ RelPow E (r * d) a.1.1 b.1.1 := by
    intro r
    induction r with
    | zero =>
      intro a b
      simp only [relPow_zero, zero_mul]
      exact ⟨fun h => by subst h; rfl, fun h => Subtype.ext (Subtype.ext h)⟩
    | succ r ih =>
      intro a b
      have hmul : (r + 1) * d = d + r * d := by ring
      rw [hmul]
      change (∃ w : V, H a w ∧ RelPow H r w b) ↔ RelPow E (d + r * d) a.1.1 b.1.1
      constructor
      · rintro ⟨w, haw, hwb⟩
        exact haw.trans ((ih w b).mp hwb)
      · intro h
        obtain ⟨w, haw, hwb⟩ := RelPow.split h
        have hw_scc : SameSCC E u w :=
          ⟨a.1.2.1.trans ⟨d, haw⟩, Reach.trans ⟨r * d, hwb⟩ b.1.2.2⟩
        have hw_phi : phi ⟨w, hw_scc⟩ = j₀ := by
          have := hphi_walk (z₁ := a.1) (z₂ := ⟨w, hw_scc⟩) haw
          rw [ZMod.natCast_self, a.2] at this
          linear_combination -this
        exact ⟨⟨⟨w, hw_scc⟩, hw_phi⟩, haw, (ih _ b).mpr hwb⟩
  have hH_strong : ∀ a b : V, Reach H a b := by
    intro a b
    obtain ⟨L, hL⟩ := a.1.2.2.trans b.1.2.1
    have hphiL := hphi_walk (z₁ := a.1) (z₂ := b.1) hL
    rw [a.2, b.2, sub_self] at hphiL
    obtain ⟨r, rfl⟩ := (ZMod.natCast_eq_zero_iff L d).mp hphiL
    exact ⟨r, (hH_pow r a b).mpr (by rwa [Nat.mul_comm])⟩
  have hH_nontriv : ∀ a : V, InNontrivialSCC H a := by
    intro a
    obtain ⟨L, hLpos, hL⟩ := inNontrivialSCC_of_sameSCC a.1.2 hu
    have hdL : d ∣ L := by
      change sccPeriod E u ∣ L
      rw [sccPeriod_eq_of_sameSCC a.1.2 hu]
      exact sccPeriod_dvd (inNontrivialSCC_of_sameSCC a.1.2 hu) hL
    obtain ⟨r, rfl⟩ := hdL
    have hr : 0 < r := by by_contra h0; simp [show r = 0 by omega] at hLpos
    exact ⟨r, hr, (hH_pow r a a).mpr (by rwa [Nat.mul_comm])⟩
  have hH_prim : ∀ a : V, sccPeriod H a = 1 := by
    intro a
    apply Nat.eq_one_of_dvd_one
    have hd_a : sccPeriod E a.1.1 = d := (sccPeriod_eq_of_sameSCC a.1.2 hu).symm
    have hmul_dvd : d * sccPeriod H a ∣ d := by
      rw [← hd_a]
      apply dvd_sccPeriod (inNontrivialSCC_of_sameSCC a.1.2 hu)
      intro L hL
      have hdL : d ∣ L := by
        change sccPeriod E u ∣ L
        rw [sccPeriod_eq_of_sameSCC a.1.2 hu]
        exact sccPeriod_dvd (inNontrivialSCC_of_sameSCC a.1.2 hu) hL
      obtain ⟨r, rfl⟩ := hdL
      have hr : RelPow H r a a := (hH_pow r a a).mpr (by rwa [Nat.mul_comm])
      rw [hd_a]
      exact Nat.mul_dvd_mul_left d (sccPeriod_dvd (hH_nontriv a) hr)
    have : d * sccPeriod H a ∣ d * 1 := by simpa using hmul_dvd
    exact (Nat.mul_dvd_mul_iff_left hd_pos).mp this
  obtain ⟨x₀, hx₀_sat⟩ := primitive_saturation hH_strong hH_nontriv hH_prim
  have hux₀ : SameSCC E u x₀.1.1 := x₀.1.2
  have hxx₀ : SameSCC E x x₀.1.1 := hx.symm.trans hux₀
  have hx₀y : SameSCC E x₀.1.1 y := hux₀.symm.trans hy
  obtain ⟨a, ha_lt, ha_walk⟩ := exists_short_walk_in_scc hxx₀.1 hxx₀
  obtain ⟨b, hb_lt, hb_walk⟩ := exists_short_walk_in_scc hx₀y.1 hx₀y
  rw [sccCard_eq_card_subtype] at ha_lt hb_lt
  have hcard_x : Fintype.card { z : Q // SameSCC E x z } = k :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun z =>
      ⟨fun hz => hx.trans hz, fun hz => hx.symm.trans hz⟩)
  have hcard_x₀ : Fintype.card { z : Q // SameSCC E x₀.1.1 z } = k :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun z =>
      ⟨fun hz => hux₀.trans hz, fun hz => hux₀.symm.trans hz⟩)
  rw [hcard_x] at ha_lt
  rw [hcard_x₀] at hb_lt
  have hbound : a + b + d * (m - 1) ^ 2 ≤ k ^ 2 := by
    have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨⟨u, SameSCC.refl E u⟩⟩
    have hm_pos : 1 ≤ m := Fintype.card_pos
    have hab : a + b ≤ 2 * (k - 1) := by omega
    have hkey : 2 * (k - 1) + d * (m - 1) ^ 2 ≤ k ^ 2 := by
      by_cases hm1 : m = 1
      · rw [hm1]
        have h2k : 2 * (k - 1) ≤ k ^ 2 := by
          have hk1 : k = (k - 1) + 1 := by omega
          have hsq' : ((k - 1) + 1) ^ 2 = (k - 1) ^ 2 + 2 * (k - 1) + 1 := by ring
          rw [hk1, hsq']
          omega
        simp only [Nat.sub_self, sq, mul_zero, add_zero]
        rw [← sq]
        exact h2k
      · by_cases hd1 : d = 1
        · rw [hd1, one_mul]
          have hmk : m ≤ k := by simpa [hd1] using hdm_le
          have hm1_le : (m - 1) ^ 2 ≤ (k - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have hsq : (k - 1) ^ 2 + 2 * (k - 1) + 1 = k ^ 2 := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hk1]
            ring
          omega
        · have hd2 : 2 ≤ d := by omega
          have h1 : d * (m - 1) ^ 2 ≤ k * (m - 1) := by
            calc d * (m - 1) ^ 2 = d * (m - 1) * (m - 1) := by ring
              _ ≤ (d * m) * (m - 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d (Nat.sub_le m 1))
              _ ≤ k * (m - 1) := Nat.mul_le_mul_right _ hdm_le
          have h2 : 2 * (k - 1) + k * (m - 1) ≤ k * (m + 1) := by
            have hkm : 2 * k + k * (m - 1) = k * (m + 1) := by
              have hm1' : (m - 1) + 2 = m + 1 := by omega
              calc 2 * k + k * (m - 1) = k * ((m - 1) + 2) := by ring
                _ = k * (m + 1) := by rw [hm1']
            omega
          have h3 : m + 1 ≤ k := by
            calc m + 1 ≤ 2 * m := by omega
              _ ≤ d * m := Nat.mul_le_mul_right m hd2
              _ ≤ k := hdm_le
          calc 2 * (k - 1) + d * (m - 1) ^ 2
              ≤ 2 * (k - 1) + k * (m - 1) := Nat.add_le_add_left h1 _
            _ ≤ k * (m + 1) := h2
            _ ≤ k * k := Nat.mul_le_mul_left k h3
            _ = k ^ 2 := (sq k).symm
    omega
  have hmod_ab : a + b ≡ t [MOD d] := by
    have h1 : (a : ZMod d) = phi x₀.1 - phi ⟨x, hx⟩ :=
      hphi_walk (z₁ := ⟨x, hx⟩) (z₂ := x₀.1) ha_walk
    have h2 : (b : ZMod d) = phi ⟨y, hy⟩ - phi x₀.1 :=
      hphi_walk (z₁ := x₀.1) (z₂ := ⟨y, hy⟩) hb_walk
    have h3 : (s : ZMod d) = phi ⟨y, hy⟩ - phi ⟨x, hx⟩ :=
      hphi_walk (z₁ := ⟨x, hx⟩) (z₂ := ⟨y, hy⟩) hs
    have hab_s : ((a + b : ℕ) : ZMod d) = (s : ZMod d) := by
      push_cast; linear_combination h1 + h2 - h3
    exact ((ZMod.natCast_eq_natCast_iff (a + b) s d).mp hab_s).trans hmod
  have hle_ab : a + b ≤ t := by omega
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle_ab).mp hmod_ab
  have hq_ge : (m - 1) ^ 2 ≤ q := by
    have hmul : d * (m - 1) ^ 2 ≤ d * q := by omega
    exact Nat.le_of_mul_le_mul_left hmul hd_pos
  have hloop : RelPow E (q * d) x₀.1.1 x₀.1.1 :=
    (hH_pow q x₀ x₀).mp (hx₀_sat q hq_ge x₀)
  have htot : a + q * d + b = t := by
    have : d * q = q * d := Nat.mul_comm d q
    omega
  rw [← htot]
  exact (ha_walk.trans hloop).trans hb_walk

/-- **Brauer's Frobenius Bound**: given a nonempty list `ds` of positive integers with
`g = gcd(ds)` and `ds.sum ≤ n`, every multiple `N` of `g` with `N ≥ n ^ 2` can be written as
a nonnegative integer linear combination of elements of `ds`. -/
theorem brauer_frobenius : ∀ (ds : List ℕ), ds ≠ [] → (∀ d ∈ ds, 0 < d) →
    ∀ (N : ℕ), ds.foldr Nat.gcd 0 ∣ N → (ds.sum) ^ 2 ≤ N →
      ∃ cs : List ℕ, cs.length = ds.length ∧ (List.zipWith (· * ·) cs ds).sum = N := by
  intro ds
  induction ds with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ hpos N hdvd hN
    by_cases hrest : rest = []
    · subst hrest
      simp only [List.foldr_cons, List.foldr_nil, Nat.gcd_zero_right] at hdvd
      obtain ⟨c, rfl⟩ := hdvd
      exact ⟨[c], rfl, by simp [Nat.mul_comm]⟩
    · have ha_pos : 0 < a := hpos a List.mem_cons_self
      have hrest_pos : ∀ d ∈ rest, 0 < d := fun d hd => hpos d (List.mem_cons_of_mem a hd)
      let g' := rest.foldr Nat.gcd 0
      have hg'_pos : 0 < g' := by
        cases rest with
        | nil => exact absurd rfl hrest
        | cons b bs =>
          simp only [g', List.foldr_cons]
          exact Nat.gcd_pos_of_pos_left _ (hrest_pos b List.mem_cons_self)
      have hg'_le_sum : g' ≤ rest.sum := by
        cases rest with
        | nil => exact absurd rfl hrest
        | cons b bs =>
          have hb_pos : 0 < b := hrest_pos b List.mem_cons_self
          exact le_trans (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_left b _)) (by simp)
      let g := Nat.gcd a g'
      have hg_eq : (a :: rest).foldr Nat.gcd 0 = g := rfl
      rw [hg_eq] at hdvd
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ha_pos
      have hcop : Nat.Coprime (a / g) (g' / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have : NeZero (g' / g) :=
        ⟨(Nat.div_pos (Nat.le_of_dvd hg'_pos (Nat.gcd_dvd_right a g')) hg_pos).ne'⟩
      have hinv : ∃ c < g' / g, c * (a / g) ≡ N / g [MOD g' / g] := by
        let invA : ZMod (g' / g) := ((a / g : ℕ) : ZMod (g' / g))⁻¹
        let cZ : ZMod (g' / g) := ((N / g : ℕ) : ZMod (g' / g)) * invA
        refine ⟨cZ.val, cZ.val_lt, ?_⟩
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rw [ZMod.natCast_zmod_val]
        have hunit : IsUnit ((a / g : ℕ) : ZMod (g' / g)) :=
          (ZMod.isUnit_iff_coprime (a / g) (g' / g)).mpr hcop
        have hmul : invA * ((a / g : ℕ) : ZMod (g' / g)) = 1 :=
          ZMod.inv_mul_of_unit _ hunit
        calc cZ * ((a / g : ℕ) : ZMod (g' / g))
            = ((N / g : ℕ) : ZMod (g' / g)) * (invA * ((a / g : ℕ) : ZMod (g' / g))) := by ring
          _ = ((N / g : ℕ) : ZMod (g' / g)) := by rw [hmul, mul_one]
      obtain ⟨c, hc_lt, hc_mod⟩ := hinv
      have hc_le : c ≤ rest.sum := le_trans (Nat.le_of_lt hc_lt)
        (le_trans (Nat.div_le_self g' g) hg'_le_sum)
      have hsum_eq : (a :: rest).sum = a + rest.sum := rfl
      rw [hsum_eq] at hN
      have hca : c * a ≤ rest.sum * a := Nat.mul_le_mul_right a hc_le
      have hsq_split : rest.sum ^ 2 + rest.sum * a ≤ (a + rest.sum) ^ 2 := by
        have : (a + rest.sum) ^ 2 = a ^ 2 + 2 * (rest.sum * a) + rest.sum ^ 2 := by ring
        omega
      have hca_le : c * a ≤ N := by omega
      have hrem_ge : rest.sum ^ 2 ≤ N - c * a := by omega
      have hdvd_diff : g' ∣ N - c * a := by
        have hgN : g * (N / g) = N := Nat.mul_div_cancel' hdvd
        have hga : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a g')
        have hgg' : g * (g' / g) = g' := Nat.mul_div_cancel' (Nat.gcd_dvd_right a g')
        have hle_div : c * (a / g) ≤ N / g := by
          have : g * (c * (a / g)) ≤ g * (N / g) := by
            calc g * (c * (a / g)) = c * (g * (a / g)) := by ring
              _ = c * a := by rw [hga]
              _ ≤ N := hca_le
              _ = g * (N / g) := hgN.symm
          exact Nat.le_of_mul_le_mul_left this hg_pos
        have hdiv_sub : (g' / g) ∣ (N / g - c * (a / g)) :=
          (Nat.modEq_iff_dvd' hle_div).mp hc_mod
        have heq_sub : N - c * a = g * (N / g - c * (a / g)) := by
          rw [Nat.mul_sub, hgN]
          congr 1
          calc c * a = c * (g * (a / g)) := by rw [hga]
            _ = g * (c * (a / g)) := by ring
        rw [heq_sub, ← hgg']
        exact Nat.mul_dvd_mul_left g hdiv_sub
      obtain ⟨cs, hcs_len, hcs_sum⟩ := ih hrest hrest_pos (N - c * a) hdvd_diff hrem_ge
      refine ⟨c :: cs, by simp [hcs_len], ?_⟩
      simp only [List.zipWith_cons_cons, List.sum_cons, hcs_sum]
      omega

/-- Decomposition of any walk into maximal subwalks within distinct SCCs. -/
private structure WalkDecomp (E : Q → Q → Prop) (u v : Q) (t : ℕ) where
  blocks : ℕ
  entry : Fin blocks → Q
  exit : Fin blocks → Q
  len : Fin blocks → ℕ
  same_scc : ∀ i, SameSCC E (entry i) (exit i)
  distinct_scc : ∀ i j, i ≠ j → ¬ SameSCC E (entry i) (entry j)
  walk_in : ∀ i, RelPow E (len i) (entry i) (exit i)
  edge_between : ∀ (i : ℕ) (h : i + 1 < blocks), E (exit ⟨i, by omega⟩) (entry ⟨i + 1, h⟩)
  blocks_pos : 0 < blocks
  start_eq : entry ⟨0, blocks_pos⟩ = u
  end_eq : exit ⟨blocks - 1, by omega⟩ = v
  total_len : (∑ i : Fin blocks, len i) + (blocks - 1) = t

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsq : (f a + ∑ i ∈ s, f i) ^ 2 =
        (f a) ^ 2 + 2 * (f a * ∑ i ∈ s, f i) + (∑ i ∈ s, f i) ^ 2 := by ring
    omega

private lemma WalkDecomp.sum_sccSize_le [Fintype Q] {E : Q → Q → Prop} {u v : Q} {t : ℕ}
    (D : WalkDecomp E u v t) :
    ∑ i : Fin D.blocks, sccCard E (D.entry i) ≤ Fintype.card Q := by
  classical
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin D.blocks))
      (fun i => Finset.univ.filter (fun z : Q => SameSCC E (D.entry i) z)) := by
    intro i _ j _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hzi hzj
    rw [Finset.mem_filter] at hzi hzj
    exact D.distinct_scc i j hne (hzi.2.trans hzj.2.symm)
  have hcard_bi : (Finset.univ.biUnion
      (fun i : Fin D.blocks => Finset.univ.filter (fun z : Q => SameSCC E (D.entry i) z))).card =
      ∑ i : Fin D.blocks, (Finset.univ.filter (fun z : Q => SameSCC E (D.entry i) z)).card :=
    Finset.card_biUnion (fun i _ j _ hne => hdisj (Set.mem_univ i) (Set.mem_univ j) hne)
  have hle_n : (Finset.univ.biUnion
      (fun i : Fin D.blocks => Finset.univ.filter (fun z : Q => SameSCC E (D.entry i) z))).card ≤
      Fintype.card Q := Finset.card_le_univ _
  have hconv : ∀ i : Fin D.blocks,
      (Finset.univ.filter (fun z : Q => SameSCC E (D.entry i) z)).card = sccCard E (D.entry i) := by
    intro i
    rw [sccCard_eq_card_subtype, Fintype.card_subtype]
  simp_rw [hconv] at hcard_bi
  omega

private lemma WalkDecomp.blocks_le [Fintype Q] {E : Q → Q → Prop} {u v : Q} {t : ℕ}
    (D : WalkDecomp E u v t) : D.blocks ≤ Fintype.card Q := by
  classical
  have h1 : ∀ i : Fin D.blocks, 1 ≤ sccCard E (D.entry i) := fun i => by
    rw [sccCard_eq_card_subtype]
    exact Fintype.card_pos_iff.mpr ⟨⟨D.entry i, SameSCC.refl E _⟩⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  exact le_trans hsum D.sum_sccSize_le

private lemma WalkDecomp.stitch {E : Q → Q → Prop} {u v : Q} {t : ℕ}
    (D : WalkDecomp E u v t) (L : Fin D.blocks → ℕ)
    (hL : ∀ i, RelPow E (L i) (D.entry i) (D.exit i)) :
    RelPow E ((∑ i : Fin D.blocks, L i) + (D.blocks - 1)) u v := by
  have hbpos := D.blocks_pos
  suffices ∀ m (hm : m < D.blocks),
      RelPow E ((∑ i : Fin (m + 1), L ⟨i.val, by omega⟩) + m)
        (D.entry ⟨0, hbpos⟩) (D.exit ⟨m, hm⟩) by
    have h1 := this (D.blocks - 1) (by omega)
    rw [D.start_eq, D.end_eq] at h1
    have hsum_eq : ∑ i : Fin (D.blocks - 1 + 1), L ⟨i.val, by omega⟩ = ∑ i : Fin D.blocks, L i := by
      refine Finset.sum_bij (fun i _ => (⟨i.val, by omega⟩ : Fin D.blocks))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rwa [hsum_eq] at h1
  intro m hm
  induction m with
  | zero => simpa using hL ⟨0, hbpos⟩
  | succ m ihm =>
    have hprev := ihm (by omega)
    have hedge : RelPow E 1 (D.exit ⟨m, by omega⟩) (D.entry ⟨m + 1, hm⟩) :=
      (relPow_one E _ _).mpr (D.edge_between m hm)
    have hcomb := (hprev.trans hedge).trans (hL ⟨m + 1, hm⟩)
    have hsplit : ∑ i : Fin (m + 1 + 1), L ⟨i.val, by omega⟩ =
        (∑ i : Fin (m + 1), L ⟨i.val, by omega⟩) + L ⟨m + 1, hm⟩ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
    have hlen_eq : (∑ i : Fin (m + 1), L ⟨i.val, by omega⟩) + m + 1 + L ⟨m + 1, hm⟩ =
        (∑ i : Fin (m + 1 + 1), L ⟨i.val, by omega⟩) + (m + 1) := by omega
    rwa [hlen_eq] at hcomb

/-- Every walk of length `t` from `u` to `v` admits a `WalkDecomp` into distinct SCCs. -/
private theorem exists_walkDecomp {E : Q → Q → Prop} {u v : Q} {t : ℕ}
    (h : RelPow E t u v) : Nonempty (WalkDecomp E u v t) := by
  classical
  induction t using Nat.strong_induction_on generalizing u with
  | ind t ih =>
    obtain ⟨f, hf0, hflast, hfstep⟩ := relPow_iff_exists_seq.mp h
    have hfn0 : f ⟨0, by omega⟩ = u := hf0
    have hfnt : f ⟨t, by omega⟩ = v := hflast
    have hex : ∃ r : ℕ, r ≤ t ∧ SameSCC E u (f ⟨t - r, by omega⟩) :=
      ⟨t, le_rfl, by
        have : (⟨t - t, by omega⟩ : Fin (t + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp)
        rw [this, hfn0]
        exact SameSCC.refl E u⟩
    let r := Nat.find hex
    obtain ⟨hrt, hsame_m⟩ := Nat.find_spec hex
    let m := t - r
    have hm_def : m = t - r := rfl
    have hwalk_m : RelPow E m u (f ⟨m, by omega⟩) := by
      have hw := relPow_subwalk hfstep (a := 0) (b := m) (Nat.zero_le m) (by omega)
      rw [hfn0] at hw
      exact hw
    by_cases hr0 : r = 0
    · have hfm : f ⟨m, by omega⟩ = v := by
        have : (⟨m, by omega⟩ : Fin (t + 1)) = ⟨t, by omega⟩ := Fin.ext (by simp; omega)
        rw [this]; exact hfnt
      refine ⟨⟨1, fun _ => u, fun _ => v, fun _ => t,
        fun _ => hfm ▸ hsame_m, fun i j hne => absurd (Subsingleton.elim i j) hne,
        fun _ => h, fun i hi => by omega, Nat.zero_lt_one, rfl, rfl, by simp⟩⟩
    · have hm_lt : m < t := by omega
      let w := f ⟨m + 1, by omega⟩
      have hedge : E (f ⟨m, by omega⟩) w := hfstep ⟨m, hm_lt⟩
      have hrem : RelPow E (t - (m + 1)) w v := by
        have hw := relPow_subwalk hfstep (a := m + 1) (b := t) (by omega) le_rfl
        rw [hfnt] at hw
        exact hw
      obtain ⟨D⟩ := ih (t - (m + 1)) (by omega) hrem
      have hnot_u : ∀ i : Fin D.blocks, ¬ SameSCC E u (D.entry i) := by
        intro i hsame_i
        have hw_to_entry : Reach E w (D.entry i) := by
          have aux : ∀ j (hj : j < D.blocks), Reach E w (D.entry ⟨j, hj⟩) := by
            intro j
            induction j with
            | zero =>
              intro hj
              rw [D.start_eq]
              exact Reach.refl E w
            | succ j ihj =>
              intro hj
              have hprev := ihj (by omega)
              have hin : Reach E (D.entry ⟨j, by omega⟩) (D.exit ⟨j, by omega⟩) :=
                ⟨D.len ⟨j, by omega⟩, D.walk_in ⟨j, by omega⟩⟩
              have hed : Reach E (D.exit ⟨j, by omega⟩) (D.entry ⟨j + 1, hj⟩) :=
                ⟨1, (relPow_one E _ _).mpr (D.edge_between j hj)⟩
              exact (hprev.trans hin).trans hed
          exact aux i.val i.isLt
        have hsame_w : SameSCC E u w :=
          ⟨⟨m + 1, hwalk_m.trans ((relPow_one E _ _).mpr hedge)⟩, hw_to_entry.trans hsame_i.2⟩
        have hr_prev : r - 1 < r := by omega
        have hidx_eq : t - (r - 1) = m + 1 := by omega
        exact Nat.find_min hex hr_prev ⟨by omega, by simpa [w, hidx_eq] using hsame_w⟩
      refine ⟨⟨D.blocks + 1,
        Fin.cons u D.entry,
        Fin.cons (f ⟨m, by omega⟩) D.exit,
        Fin.cons m D.len, ?_, ?_, ?_, ?_, Nat.succ_pos _, rfl, ?_, ?_⟩⟩
      · intro i
        refine Fin.cases hsame_m (fun j => D.same_scc j) i
      · intro i j hne
        revert hne
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => absurd rfl h) (fun j' _ => hnot_u j') j
        · refine Fin.cases (fun _ h => hnot_u i' h.symm)
            (fun j' h => D.distinct_scc i' j' (fun hij => h (congrArg Fin.succ hij))) j
      · intro i
        refine Fin.cases hwalk_m (fun j => D.walk_in j) i
      · intro i hi
        cases i with
        | zero =>
          have h1 : (⟨1, hi⟩ : Fin (D.blocks + 1)) = (⟨0, D.blocks_pos⟩ : Fin D.blocks).succ := rfl
          rw [h1, Fin.cons_succ, D.start_eq]
          exact hedge
        | succ i' => exact D.edge_between i' (by omega)
      · have hbpos := D.blocks_pos
        have hlast_eq : (⟨D.blocks + 1 - 1, by omega⟩ : Fin (D.blocks + 1)) =
            (⟨D.blocks - 1, by omega⟩ : Fin D.blocks).succ := by
          ext; simp; omega
        rw [hlast_eq, Fin.cons_succ]
        exact D.end_eq
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have := D.total_len
        have := D.blocks_pos
        omega

/-- Least common multiple of `sccPeriod E u` over all vertices `u` in nontrivial SCCs of `E`. -/
noncomputable def digraphPeriod [Fintype Q] (E : Q → Q → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (InNontrivialSCC E)).lcm (sccPeriod E)

theorem digraphPeriod_pos [Fintype Q] (E : Q → Q → Prop) : 0 < digraphPeriod E := by
  classical
  unfold digraphPeriod
  apply Nat.pos_of_ne_zero
  intro h0
  rw [Finset.lcm_eq_zero_iff] at h0
  obtain ⟨u, hu, hu0⟩ := h0
  rw [Finset.mem_filter] at hu
  exact (sccPeriod_pos hu.2).ne' hu0

theorem sccPeriod_dvd_digraphPeriod [Fintype Q] {E : Q → Q → Prop} {u : Q}
    (hu : InNontrivialSCC E u) : sccPeriod E u ∣ digraphPeriod E := by
  classical
  unfold digraphPeriod
  exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

theorem digraphPeriod_dvd [Fintype Q] {E : Q → Q → Prop} {k : ℕ}
    (h : ∀ u, InNontrivialSCC E u → sccPeriod E u ∣ k) : digraphPeriod E ∣ k := by
  classical
  unfold digraphPeriod
  exact Finset.lcm_dvd (fun u hu => h u (Finset.mem_filter.mp hu).2)

/-- **Single-SCC Pumping Lemma**: in any finite digraph `E` on `n` vertices, any walk of length
`t ≥ 2 * n ^ 2` visits a nontrivial SCC where it can be pumped by arbitrary multiples of that
SCC's period. -/
theorem relPow_pump_single_scc [Fintype Q] {E : Q → Q → Prop} {u v : Q} {t : ℕ}
    (h : RelPow E t u v) (ht : 2 * (Fintype.card Q) ^ 2 ≤ t) :
    ∃ w : Q, InNontrivialSCC E w ∧ ∀ k : ℕ, RelPow E (t + k * sccPeriod E w) u v := by
  classical
  let n := Fintype.card Q
  change 2 * n ^ 2 ≤ t at ht
  obtain ⟨D⟩ := exists_walkDecomp h
  let sccSize (i : Fin D.blocks) : ℕ := sccCard E (D.entry i)
  have hsum_sizes : ∑ i : Fin D.blocks, sccSize i ≤ n := D.sum_sccSize_le
  have hblocks_le : D.blocks ≤ n := D.blocks_le
  have hex_big : ∃ i₀ : Fin D.blocks, (sccSize i₀) ^ 2 ≤ D.len i₀ ∧ 0 < D.len i₀ := by
    by_contra hno
    push Not at hno
    have hle_sq : ∀ i : Fin D.blocks, D.len i ≤ (sccSize i) ^ 2 := by
      intro i
      have hpos_s : 1 ≤ sccSize i := by
        change 1 ≤ sccCard E (D.entry i)
        rw [sccCard_eq_card_subtype]
        exact Fintype.card_pos_iff.mpr ⟨⟨D.entry i, SameSCC.refl E _⟩⟩
      have hsq_pos : 1 ≤ (sccSize i) ^ 2 := by nlinarith
      by_contra hgt
      have hge : (sccSize i) ^ 2 ≤ D.len i := by omega
      have hzero := hno i hge
      omega
    have hsum_sq : ∑ i : Fin D.blocks, (sccSize i) ^ 2 ≤ n ^ 2 :=
      le_trans (sum_sq_le_sq_sum Finset.univ sccSize) (Nat.pow_le_pow_left hsum_sizes 2)
    have hsum_len : ∑ i : Fin D.blocks, D.len i ≤ n ^ 2 :=
      le_trans (Finset.sum_le_sum (fun i _ => hle_sq i)) hsum_sq
    have htot := D.total_len
    have hn_pos : 1 ≤ n := by have := D.blocks_pos; omega
    have hn_le_sq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    omega
  obtain ⟨i₀, hi₀_sq, hi₀_pos⟩ := hex_big
  have hnontriv : InNontrivialSCC E (D.entry i₀) := by
    obtain ⟨b, hb⟩ := (D.same_scc i₀).2
    exact ⟨D.len i₀ + b, by omega, (D.walk_in i₀).trans hb⟩
  refine ⟨D.entry i₀, hnontriv, fun k => ?_⟩
  have hnew_walk : RelPow E (D.len i₀ + k * sccPeriod E (D.entry i₀))
      (D.entry i₀) (D.exit i₀) := by
    apply scc_saturation hnontriv (SameSCC.refl E _) (D.same_scc i₀) (D.walk_in i₀)
    · rw [Nat.modEq_iff_dvd']
      · exact ⟨k, by rw [Nat.add_sub_cancel_left, Nat.mul_comm]⟩
      · omega
    · exact le_trans hi₀_sq (Nat.le_add_right _ _)
  let L' : Fin D.blocks → ℕ :=
    fun i => if i = i₀ then D.len i₀ + k * sccPeriod E (D.entry i₀) else D.len i
  have hL'_walk : ∀ i, RelPow E (L' i) (D.entry i) (D.exit i) := by
    intro i
    by_cases h : i = i₀
    · subst h; simpa [L'] using hnew_walk
    · simp [L', h, D.walk_in i]
  have hsum_L' : (∑ i : Fin D.blocks, L' i) + (D.blocks - 1) =
      t + k * sccPeriod E (D.entry i₀) := by
    have hsplit : ∑ i : Fin D.blocks, L' i =
        (∑ i : Fin D.blocks, D.len i) + k * sccPeriod E (D.entry i₀) := by
      rw [← Finset.add_sum_erase _ L' (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ D.len (Finset.mem_univ i₀)]
      have hrest : ∑ i ∈ Finset.univ.erase i₀, L' i = ∑ i ∈ Finset.univ.erase i₀, D.len i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [L', (Finset.mem_erase.mp hi).1]
      rw [hrest]
      simp only [L', ↓reduceIte]
      omega
    have htot := D.total_len
    omega
  rw [← hsum_L']
  exact D.stitch L' hL'_walk

/-- **Ultimate Periodicity of Finite Digraphs**: for any digraph `E` on `n` vertices and any
`t ≥ 4 * n ^ 2`, `RelPow E t u v ↔ RelPow E (t + digraphPeriod E) u v`. -/
theorem relPow_periodic [Fintype Q] {E : Q → Q → Prop} {u v : Q} {t : ℕ}
    (ht : 4 * (Fintype.card Q) ^ 2 ≤ t) :
    RelPow E t u v ↔ RelPow E (t + digraphPeriod E) u v := by
  classical
  let n := Fintype.card Q
  change 4 * n ^ 2 ≤ t at ht
  constructor
  · intro h
    have ht2 : 2 * (Fintype.card Q) ^ 2 ≤ t := by
      change 2 * n ^ 2 ≤ t
      omega
    obtain ⟨w, hw, hpump⟩ := relPow_pump_single_scc h ht2
    obtain ⟨q, hq⟩ := sccPeriod_dvd_digraphPeriod hw
    have := hpump q
    rwa [Nat.mul_comm, ← hq] at this
  · intro h
    obtain ⟨D⟩ := exists_walkDecomp h
    let sccSize (i : Fin D.blocks) : ℕ := sccCard E (D.entry i)
    have hsum_sizes : ∑ i : Fin D.blocks, sccSize i ≤ n := D.sum_sccSize_le
    have hblocks_le : D.blocks ≤ n := D.blocks_le
    have hn_pos : 1 ≤ n := by have := D.blocks_pos; omega
    let active : Finset (Fin D.blocks) :=
      Finset.univ.filter (fun i => InNontrivialSCC E (D.entry i))
    have htriv_zero : ∀ i : Fin D.blocks, i ∉ active → D.len i = 0 := by
      intro i hi
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hne
      obtain ⟨b, hb⟩ := (D.same_scc i).2
      exact hi ⟨D.len i + b, by omega, (D.walk_in i).trans hb⟩
    have hactive_ne : active.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsum0 : ∑ i : Fin D.blocks, D.len i = 0 :=
        Finset.sum_eq_zero (fun i _ => htriv_zero i (by simp [hempty]))
      have htot := D.total_len
      have hdp := digraphPeriod_pos E
      have hn_le_sq : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
      omega
    let d (i : Fin D.blocks) : ℕ := sccPeriod E (D.entry i)
    have hd_pos : ∀ i ∈ active, 0 < d i := fun i hi =>
      sccPeriod_pos (Finset.mem_filter.mp hi).2
    have hd_le_size : ∀ i ∈ active, d i ≤ sccSize i := fun i hi =>
      sccPeriod_le_card_scc (Finset.mem_filter.mp hi).2
    let r (i : Fin D.blocks) : ℕ :=
      if h : i ∈ active then
        (sccSize i) ^ 2 + ((D.len i + d i - (sccSize i) ^ 2 % d i) % d i)
      else 0
    have hr_ge : ∀ i ∈ active, (sccSize i) ^ 2 ≤ r i := by
      intro i hi; simp [r, hi]
    have hr_le : ∀ i ∈ active, r i ≤ (sccSize i) ^ 2 + d i := by
      intro i hi
      simp only [r, hi, ↓reduceDIte]
      have := Nat.mod_lt (D.len i + d i - (sccSize i) ^ 2 % d i) (hd_pos i hi)
      omega
    have hr_mod : ∀ i ∈ active, D.len i ≡ r i [MOD d i] := by
      intro i hi
      simp only [r, hi, ↓reduceDIte]
      have hdp := hd_pos i hi
      have hml : (sccSize i) ^ 2 % d i < d i := Nat.mod_lt _ hdp
      have h1 : (sccSize i) ^ 2 + (D.len i + d i - (sccSize i) ^ 2 % d i) =
          (sccSize i) ^ 2 / d i * d i + d i + D.len i := by
        have hdiv := Nat.div_add_mod ((sccSize i) ^ 2) (d i)
        rw [Nat.mul_comm] at hdiv
        omega
      rw [Nat.ModEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1]
      have h2 : (sccSize i) ^ 2 / d i * d i + d i + D.len i =
          D.len i + ((sccSize i) ^ 2 / d i + 1) * d i := by ring
      rw [h2, Nat.add_mul_mod_self_right]
    have hR_le : (∑ i : Fin D.blocks, r i) + (D.blocks - 1) ≤ n ^ 2 + 2 * n := by
      have hsum_sq : ∑ i : Fin D.blocks, (sccSize i) ^ 2 ≤ n ^ 2 :=
        le_trans (sum_sq_le_sq_sum Finset.univ sccSize) (Nat.pow_le_pow_left hsum_sizes 2)
      have hsum_r : ∑ i : Fin D.blocks, r i ≤
          ∑ i : Fin D.blocks, ((sccSize i) ^ 2 + sccSize i) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i ∈ active
        · exact le_trans (hr_le i hi) (Nat.add_le_add_left (hd_le_size i hi) _)
        · simp [r, hi]
      rw [Finset.sum_add_distrib] at hsum_r
      omega
    let activeList := active.toList
    let ds := activeList.map d
    have hds_ne : ds ≠ [] := by
      simp only [ds, activeList, ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil]
      exact hactive_ne.ne_empty
    have hds_pos : ∀ x ∈ ds, 0 < x := by
      intro x hx
      simp only [ds, activeList, List.mem_map, Finset.mem_toList] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact hd_pos i hi
    have hds_sum : ds.sum ≤ n := by
      have h1 : ds.sum = ∑ i ∈ active, d i := by simp [ds, activeList]
      rw [h1]
      calc ∑ i ∈ active, d i
          ≤ ∑ i ∈ active, sccSize i := Finset.sum_le_sum (fun i hi => hd_le_size i hi)
        _ ≤ ∑ i : Fin D.blocks, sccSize i :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ ≤ n := hsum_sizes
    let g := ds.foldr Nat.gcd 0
    have hg_dvd_each : ∀ i ∈ active, g ∣ d i := by
      intro i hi
      have hmem : d i ∈ ds := List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
      have aux : ∀ l : List ℕ, ∀ x ∈ l, l.foldr Nat.gcd 0 ∣ x := by
        intro l
        induction l with
        | nil => intro x hx; cases hx
        | cons a l' ihl =>
          intro x hx
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hx with rfl | hxl
          · exact Nat.gcd_dvd_left x _
          · exact dvd_trans (Nat.gcd_dvd_right a _) (ihl x hxl)
      exact aux ds (d i) hmem
    let R := (∑ i : Fin D.blocks, r i) + (D.blocks - 1)
    have hR_bound : R ≤ n ^ 2 + 2 * n := hR_le
    have h2n_le : 2 * n ≤ 2 * n ^ 2 := by nlinarith
    have hR_lt_t : R ≤ t := by omega
    have hg_dvd_rem : g ∣ t - R := by
      obtain ⟨i₁, hi₁⟩ := hactive_ne
      have hg_dvd_per : g ∣ digraphPeriod E :=
        dvd_trans (hg_dvd_each i₁ hi₁) (sccPeriod_dvd_digraphPeriod (Finset.mem_filter.mp hi₁).2)
      have hmod_sum : ∑ i : Fin D.blocks, D.len i ≡ ∑ i : Fin D.blocks, r i [MOD g] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ active
        · exact (ZMod.natCast_eq_natCast_iff _ _ g).mpr
            (Nat.ModEq.of_dvd (hg_dvd_each i hi) (hr_mod i hi))
        · simp [r, hi, htriv_zero i hi]
      have hmod_t : t + digraphPeriod E ≡ R [MOD g] := by
        rw [← D.total_len]
        exact hmod_sum.add_right (D.blocks - 1)
      have hmod_t' : t ≡ R [MOD g] := by
        have hper0 : digraphPeriod E ≡ 0 [MOD g] := Nat.modEq_zero_iff_dvd.mpr hg_dvd_per
        exact (hper0.add_left t).symm.trans hmod_t
      exact (Nat.modEq_iff_dvd' hR_lt_t).mp hmod_t'.symm
    have hrem_ge : ds.sum ^ 2 ≤ t - R := by
      have h1 : ds.sum ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hds_sum 2
      omega
    obtain ⟨cs, hcs_len, hcs_sum⟩ := brauer_frobenius ds hds_ne hds_pos (t - R) hg_dvd_rem hrem_ge
    have hlen_act : activeList.length = cs.length := by simpa [ds] using hcs_len.symm
    let coeff (i : Fin D.blocks) : ℕ :=
      if h : i ∈ active then
        cs[activeList.idxOf i]'(by
          rw [← hlen_act]
          exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr h))
      else 0
    have hcoeff_sum : ∑ i ∈ active, coeff i * d i = t - R := by
      have hnodup : activeList.Nodup := Finset.nodup_toList active
      have h1 : ∑ i ∈ active, coeff i * d i = (activeList.map (fun i => coeff i * d i)).sum := by
        simp [activeList]
      rw [h1, ← hcs_sum]
      congr 1
      apply List.ext_getElem
      · simp [ds, hcs_len]
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_zipWith, ds]
        have hmem : activeList[j]'(by simpa using hj1) ∈ active :=
          Finset.mem_toList.mp (List.getElem_mem _)
        have hidx : activeList.idxOf (activeList[j]'(by simpa using hj1)) = j :=
          List.Nodup.idxOf_getElem hnodup j (by simpa using hj1)
        simp only [coeff, hmem, ↓reduceDIte, hidx]
    let L' (i : Fin D.blocks) : ℕ := r i + coeff i * d i
    have hL'_walk : ∀ i : Fin D.blocks, RelPow E (L' i) (D.entry i) (D.exit i) := by
      intro i
      by_cases hi : i ∈ active
      · apply scc_saturation (Finset.mem_filter.mp hi).2 (SameSCC.refl E _) (D.same_scc i)
          (D.walk_in i)
        · exact (hr_mod i hi).trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])
        · exact le_trans (hr_ge i hi) (Nat.le_add_right _ _)
      · have h0 : L' i = 0 := by simp [L', r, coeff, hi]
        rw [h0, ← htriv_zero i hi]
        exact D.walk_in i
    have hL'_sum : (∑ i : Fin D.blocks, L' i) + (D.blocks - 1) = t := by
      have hsplit : ∑ i : Fin D.blocks, L' i =
          (∑ i : Fin D.blocks, r i) + ∑ i ∈ active, coeff i * d i := by
        simp only [L', Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ active)]
        intro i _ hi
        simp [coeff, hi]
      rw [hsplit, hcoeff_sum]
      omega
    rw [← hL'_sum]
    exact D.stitch L' hL'_walk

end Papers.arxiv_2307_16700
