module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.FinFr1TASS
import Mathlib.Computability.Primrec.Basic

/-!
# PCP Word Encoding, Validation Sweep, and Block-Equality Fr1TASS

This module provides the shared building blocks for the Section 5 reduction from Post's
Correspondence Problem (PCP) over `Bool` to freezing 1-tag systems with states
(`arXiv:2309.02753`, Section 5):

1. Input alphabet encoding `Fin (n + 3)` and candidate solution words
   `pcpWord n ks u v = # k₁ ⋯ k_ℓ # u # v` (`pcpWord_injective`).
2. Deterministic acceptance algebra (`ReachesAccept`, `reachesAccept_step`, `reachesAccept_skip`).
3. A shared 5-state format-validation sweep (`pcpValCell`, `HasPCPValidation`, `hasPCPVal_lang_iff`)
   that verifies `# k₁ ⋯ k_ℓ # u # v` with `ℓ ≥ 1` and marks the leading `#` to `0` so it uniquely
   delimits full sweeps.
4. `mEq n`: a 14-state primitive-recursive well-formed `FinFr1TASS` accepting `# k₁ ⋯ k_ℓ # u # v`
   (`ℓ ≥ 1`) if and only if `u = v` (`primrec_mEq`, `mEq_wf`, `mEq_lang`).

## Main definitions

* `Papers.arxiv_2309_02753.pcpHash`, `pcpBit`, `pcpIdx`, `pcpWord`: input word encoding.
* `Papers.arxiv_2309_02753.ReachesAccept`: reachability of an accepting state.
* `Papers.arxiv_2309_02753.HasPCPValidation`: shared 5-state validation-sweep interface.
* `Papers.arxiv_2309_02753.mEq`: 14-state freezing 1TASS checking `u = v`.

## Main results

* `Papers.arxiv_2309_02753.pcpWord_injective`: injectivity of `pcpWord`.
* `Papers.arxiv_2309_02753.hasPCPVal_lang_iff`: reduction from `w ∈ M.lang` to acceptance from
  state `5` on `pcpPostValTape n ks u v`.
* `Papers.arxiv_2309_02753.primrec_mEq`, `mEq_wf`, `mEq_lang`: primitive recursiveness,
  well-formedness, and exact language of `mEq`.
-/

public section

namespace Papers.arxiv_2309_02753

/-! ### Input and tape symbol encoding -/

/-- Separator symbol `#` in `Fin (n + 3)`. -/
@[expose] def pcpHash (n : ℕ) : Fin (n + 3) := ⟨0, by omega⟩

/-- Bit symbol (`false ↦ 1`, `true ↦ 2`) in `Fin (n + 3)`. -/
@[expose] def pcpBit (n : ℕ) (b : Bool) : Fin (n + 3) := ⟨if b then 2 else 1, by cases b <;> simp⟩

/-- Domino index symbol `k ↦ 3 + k` in `Fin (n + 3)`. -/
@[expose] def pcpIdx (n : ℕ) (k : Fin n) : Fin (n + 3) := ⟨3 + k.val, by omega⟩

/-- Candidate PCP solution word `# k₁ ⋯ k_ℓ # u # v` over `Fin (n + 3)`. -/
@[expose] def pcpWord (n : ℕ) (ks : List (Fin n)) (u v : List Bool) : List (Fin (n + 3)) :=
  [pcpHash n] ++ ks.map (pcpIdx n) ++ [pcpHash n] ++ u.map (pcpBit n) ++
    [pcpHash n] ++ v.map (pcpBit n)

private theorem pcpBit_injective (n : ℕ) : Function.Injective (pcpBit n) := by
  intro b₁ b₂ h
  have hv := congrArg Fin.val h
  cases b₁ <;> cases b₂ <;> simp [pcpBit] at hv ⊢

private theorem pcpIdx_injective (n : ℕ) : Function.Injective (pcpIdx n) := by
  intro k₁ k₂ h
  have hv := congrArg Fin.val h
  simp only [pcpIdx] at hv
  exact Fin.ext (by omega)

private theorem list_sep_inj {α : Type*} {a : α} {l₁ l₂ r₁ r₂ : List α}
    (h₁ : a ∉ l₁) (h₂ : a ∉ l₂) (heq : l₁ ++ a :: r₁ = l₂ ++ a :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.2⟩
    | cons b l₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1 ▸ List.mem_cons_self) h₂
  | cons x l₁' ih =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.1.symm ▸ List.mem_cons_self) h₁
    | cons y l₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have ⟨hl, hr⟩ := ih (fun hm => h₁ (List.mem_cons_of_mem _ hm))
        (fun hm => h₂ (List.mem_cons_of_mem _ hm)) heq.2
      exact ⟨by rw [heq.1, hl], hr⟩

private theorem pcpHash_not_mem_map_idx (n : ℕ) (ks : List (Fin n)) :
    pcpHash n ∉ ks.map (pcpIdx n) := by
  intro hm
  rcases List.mem_map.mp hm with ⟨k, _, hk⟩
  have hv := congrArg Fin.val hk
  simp [pcpIdx, pcpHash] at hv

private theorem pcpHash_not_mem_map_bit (n : ℕ) (u : List Bool) :
    pcpHash n ∉ u.map (pcpBit n) := by
  intro hm
  rcases List.mem_map.mp hm with ⟨b, _, hb⟩
  have hv := congrArg Fin.val hb
  cases b <;> simp [pcpBit, pcpHash] at hv

theorem pcpWord_injective {n : ℕ} {ks₁ ks₂ : List (Fin n)} {u₁ u₂ v₁ v₂ : List Bool}
    (h : pcpWord n ks₁ u₁ v₁ = pcpWord n ks₂ u₂ v₂) :
    ks₁ = ks₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  unfold pcpWord at h
  simp only [List.append_assoc, List.cons_append, List.cons.injEq, true_and] at h
  have ⟨hks_map, hrest₁⟩ :=
    list_sep_inj (pcpHash_not_mem_map_idx n ks₁) (pcpHash_not_mem_map_idx n ks₂) h
  have ⟨hu_map, hv_map⟩ :=
    list_sep_inj (pcpHash_not_mem_map_bit n u₁) (pcpHash_not_mem_map_bit n u₂) hrest₁
  exact ⟨List.map_injective_iff.mpr (pcpIdx_injective n) hks_map,
    List.map_injective_iff.mpr (pcpBit_injective n) hu_map,
    List.map_injective_iff.mpr (pcpBit_injective n) hv_map⟩

/-! ### Tape symbols and deterministic acceptance algebra -/

/-- Marked `#` symbol `0` on the PCP tape alphabet `Fin (2 * (n + 3))`. -/
@[expose] def mkHashFin (n : ℕ) : Fin (2 * (n + 3)) := ⟨0, by omega⟩

/-- Unmarked `#` symbol `n + 3` on the PCP tape alphabet `Fin (2 * (n + 3))`. -/
@[expose] def unmHashFin (n : ℕ) : Fin (2 * (n + 3)) := ⟨n + 3, by omega⟩

/-- Marked bit symbol (`false ↦ 1`, `true ↦ 2`) on `Fin (2 * (n + 3))`. -/
@[expose] def mkBitFin (n : ℕ) (b : Bool) : Fin (2 * (n + 3)) :=
  ⟨if b then 2 else 1, by cases b <;> simp <;> omega⟩

/-- Unmarked bit symbol (`false ↦ n + 4`, `true ↦ n + 5`) on `Fin (2 * (n + 3))`. -/
@[expose] def unmBitFin (n : ℕ) (b : Bool) : Fin (2 * (n + 3)) :=
  ⟨(n + 3) + if b then 2 else 1, by cases b <;> simp <;> omega⟩

/-- Marked domino index symbol `3 + k` on `Fin (2 * (n + 3))`. -/
@[expose] def mkIdxFin (n : ℕ) (k : Fin n) : Fin (2 * (n + 3)) := ⟨3 + k.val, by omega⟩

/-- Unmarked domino index symbol `(n + 3) + 3 + k` on `Fin (2 * (n + 3))`. -/
@[expose] def unmIdxFin (n : ℕ) (k : Fin n) : Fin (2 * (n + 3)) := ⟨(n + 3) + 3 + k.val, by omega⟩

/-- Canonical tape contents upon entering state `5` after the 5-state format-validation sweep. -/
@[expose] def pcpPostValTape (n : ℕ) (ks : List (Fin n)) (u v : List Bool) :
    List (Fin (2 * (n + 3))) :=
  ks.map (unmIdxFin n) ++ [unmHashFin n] ++ u.map (unmBitFin n) ++
    [unmHashFin n] ++ v.map (unmBitFin n) ++ [mkHashFin n]

theorem mkHashFin_val (n : ℕ) : (mkHashFin n).val = 0 := rfl

theorem unmHashFin_val (n : ℕ) : (unmHashFin n).val = n + 3 := rfl

theorem mkBitFin_val (n : ℕ) (b : Bool) : (mkBitFin n b).val = if b then 2 else 1 := rfl

theorem unmBitFin_val (n : ℕ) (b : Bool) :
    (unmBitFin n b).val = (n + 3) + if b then 2 else 1 := rfl

theorem mkIdxFin_val (n : ℕ) (k : Fin n) : (mkIdxFin n k).val = 3 + k.val := rfl

theorem unmIdxFin_val (n : ℕ) (k : Fin n) : (unmIdxFin n k).val = (n + 3) + 3 + k.val := rfl

theorem pcpPostValTape_eq (n : ℕ) (ks : List (Fin n)) (u v : List Bool) :
    pcpPostValTape n ks u v =
      ks.map (unmIdxFin n) ++ [unmHashFin n] ++ u.map (unmBitFin n) ++
        [unmHashFin n] ++ v.map (unmBitFin n) ++ [mkHashFin n] := rfl

/-- Reachability of an accepting state from configuration `c`. -/
def ReachesAccept {α Γ Q : Type*} (A : Fr1TASS α Γ Q) (c : Fr1TASS.Config Q Γ) : Prop :=
  ∃ c', A.Steps c c' ∧ c'.state ∈ A.accept

theorem reachesAccept_of_mem {α Γ Q : Type*} {A : Fr1TASS α Γ Q} {c : Fr1TASS.Config Q Γ}
    (hacc : c.state ∈ A.accept) : ReachesAccept A c :=
  ⟨c, .refl, hacc⟩

theorem reachesAccept_step {α Γ Q : Type*} {A : Fr1TASS α Γ Q} {c₁ c₂ : Fr1TASS.Config Q Γ}
    (hnot : c₁.state ∉ A.accept) (hstep : A.step? c₁ = some c₂) :
    ReachesAccept A c₁ ↔ ReachesAccept A c₂ := by
  constructor
  · rintro ⟨cf, hsteps, hacc⟩
    rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨c', hst, hrest⟩
    · exact absurd hacc hnot
    · change A.step? c₁ = some c' at hst
      rw [hstep, Option.some.injEq] at hst
      exact ⟨cf, hst ▸ hrest, hacc⟩
  · rintro ⟨cf, hsteps, hacc⟩
    exact ⟨cf, .head hstep hsteps, hacc⟩

theorem not_reachesAccept_stuck {α Γ Q : Type*} {A : Fr1TASS α Γ Q} {c : Fr1TASS.Config Q Γ}
    (hnot : c.state ∉ A.accept) (hnone : A.step? c = none) :
    ¬ ReachesAccept A c := by
  rintro ⟨cf, hsteps, hacc⟩
  rcases Relation.ReflTransGen.cases_head hsteps with rfl | ⟨_, hst, _⟩
  · exact absurd hacc hnot
  · change A.step? c = some _ at hst
    rw [hnone] at hst; cases hst

theorem reachesAccept_skip {α Γ Q : Type*} {A : Fr1TASS α Γ Q} {q : Q}
    (hnot : q ∉ A.accept) {xs rest : List Γ}
    (hloop : ∀ x ∈ xs, A.delta q x = some (q, some x)) :
    ReachesAccept A ⟨q, xs ++ rest⟩ ↔ ReachesAccept A ⟨q, rest ++ xs⟩ := by
  induction xs generalizing rest with
  | nil => simp
  | cons x xs ih =>
    have hst : A.step? ⟨q, x :: (xs ++ rest)⟩ = some ⟨q, xs ++ (rest ++ [x])⟩ := by
      rw [Fr1TASS.step?_cons_write (hloop x List.mem_cons_self), List.append_assoc]
    rw [List.cons_append, reachesAccept_step hnot hst,
      ih (fun y hy => hloop y (List.mem_cons_of_mem _ hy))]
    simp [List.append_assoc]

theorem step?_write_of_lookup {M : FinFr1TASS} (hM : M.WellFormed)
    {q : Fin M.numStates} {x : Fin M.numTape} {q' y : ℕ} {t : List (Fin M.numTape)}
    (hlk : M.lookup q.val x.val = some (q', some y))
    (hq' : q' < M.numStates) (hy : y < M.numTape) :
    (M.toFr1TASS hM).step? ⟨q, x :: t⟩ = some ⟨⟨q', hq'⟩, t ++ [⟨y, hy⟩]⟩ :=
  Fr1TASS.step?_cons_write (FinFr1TASS.toFr1TASS_delta_write hM hlk)

theorem step?_none_of_lookup {M : FinFr1TASS} (hM : M.WellFormed)
    {q : Fin M.numStates} {x : Fin M.numTape} {t : List (Fin M.numTape)}
    (hlk : M.lookup q.val x.val = none) :
    (M.toFr1TASS hM).step? ⟨q, x :: t⟩ = none :=
  Fr1TASS.step?_cons_none (FinFr1TASS.toFr1TASS_delta_none hM hlk)

/-! ### Shared 5-state format-validation sweep (`0..4 → 5`) -/

/-- Shared validation transitions on states `0..4` checking input format `# k₁ ⋯ k_ℓ # u # v`
with `ℓ ≥ 1`, marking the leading `#` to `0` (`mkHashFin`) so `0` uniquely marks the start of the
word during all subsequent sweeps. -/
@[expose] def pcpValCell (n q x : ℕ) : Option (ℕ × Option ℕ) :=
  let A := n + 3
  if q = 0 then
    if x = A then some (1, some 0) else none
  else if q = 1 then
    if A + 3 ≤ x ∧ x < 2 * A then some (2, some x) else none
  else if q = 2 then
    if A + 3 ≤ x ∧ x < 2 * A then some (2, some x)
    else if x = A then some (3, some x) else none
  else if q = 3 then
    if x = A + 1 ∨ x = A + 2 then some (3, some x)
    else if x = A then some (4, some x) else none
  else if q = 4 then
    if x = A + 1 ∨ x = A + 2 then some (4, some x)
    else if x = 0 then some (5, some 0) else none
  else none

theorem primrec_pcpValCell :
    Primrec (fun p : ℕ × ℕ × ℕ => pcpValCell p.1 p.2.1 p.2.2) := by
  have hn : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hq : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hA : Primrec (fun p : ℕ × ℕ × ℕ => p.1 + 3) :=
    Primrec.nat_add.comp hn (Primrec.const 3)
  have h2A : Primrec (fun p : ℕ × ℕ × ℕ => 2 * (p.1 + 3)) :=
    Primrec.nat_mul.comp (Primrec.const 2) hA
  have hA1 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 1) :=
    Primrec.nat_add.comp hA (Primrec.const 1)
  have hA2 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 2) :=
    Primrec.nat_add.comp hA (Primrec.const 2)
  have hA3 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 3) :=
    Primrec.nat_add.comp hA (Primrec.const 3)
  have hmk : ∀ c : ℕ, Primrec (fun p : ℕ × ℕ × ℕ => some (c, some p.2.2)) := fun c =>
    Primrec.option_some.comp (Primrec.pair (Primrec.const c) (Primrec.option_some.comp hx))
  have hidx : PrimrecPred (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 3 ≤ p.2.2 ∧ p.2.2 < 2 * (p.1 + 3)) :=
    (Primrec.nat_le.comp hA3 hx).and (Primrec.nat_lt.comp hx h2A)
  have hbit : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.2.2 = (p.1 + 3) + 1 ∨ p.2.2 = (p.1 + 3) + 2) :=
    (Primrec.eq.comp hx hA1).or (Primrec.eq.comp hx hA2)
  have hq0 : Primrec (fun p : ℕ × ℕ × ℕ => if p.2.2 = p.1 + 3 then some (1, some 0) else none) :=
    Primrec.ite (Primrec.eq.comp hx hA) (Primrec.const (some (1, some 0))) (Primrec.const none)
  have hq1 : Primrec (fun p : ℕ × ℕ × ℕ =>
      if (p.1 + 3) + 3 ≤ p.2.2 ∧ p.2.2 < 2 * (p.1 + 3) then some (2, some p.2.2) else none) :=
    Primrec.ite hidx (hmk 2) (Primrec.const none)
  have hq2 : Primrec (fun p : ℕ × ℕ × ℕ =>
      if (p.1 + 3) + 3 ≤ p.2.2 ∧ p.2.2 < 2 * (p.1 + 3) then some (2, some p.2.2)
      else if p.2.2 = p.1 + 3 then some (3, some p.2.2) else none) :=
    Primrec.ite hidx (hmk 2) (Primrec.ite (Primrec.eq.comp hx hA) (hmk 3) (Primrec.const none))
  have hq3 : Primrec (fun p : ℕ × ℕ × ℕ =>
      if p.2.2 = (p.1 + 3) + 1 ∨ p.2.2 = (p.1 + 3) + 2 then some (3, some p.2.2)
      else if p.2.2 = p.1 + 3 then some (4, some p.2.2) else none) :=
    Primrec.ite hbit (hmk 3) (Primrec.ite (Primrec.eq.comp hx hA) (hmk 4) (Primrec.const none))
  have hq4 : Primrec (fun p : ℕ × ℕ × ℕ =>
      if p.2.2 = (p.1 + 3) + 1 ∨ p.2.2 = (p.1 + 3) + 2 then some (4, some p.2.2)
      else if p.2.2 = 0 then some (5, some 0) else none) :=
    Primrec.ite hbit (hmk 4)
      (Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const (some (5, some 0)))
        (Primrec.const none))
  exact (Primrec.ite (Primrec.eq.comp hq (Primrec.const 0)) hq0
    (Primrec.ite (Primrec.eq.comp hq (Primrec.const 1)) hq1
      (Primrec.ite (Primrec.eq.comp hq (Primrec.const 2)) hq2
        (Primrec.ite (Primrec.eq.comp hq (Primrec.const 3)) hq3
          (Primrec.ite (Primrec.eq.comp hq (Primrec.const 4)) hq4 (Primrec.const none)))))).of_eq
    fun _ => rfl

theorem pcpValCell_valid {n q x q' : ℕ} {opt : Option ℕ}
    (h : pcpValCell n q x = some (q', opt)) :
    q' < 6 ∧ ∀ y, opt = some y → y ≤ x := by
  unfold pcpValCell at h
  dsimp only at h
  split_ifs at h
  all_goals
    cases h
    exact ⟨by omega, fun y hy => by cases hy; omega⟩

/-- Interface satisfied by `FinFr1TASS` machines whose states `0..4` perform the PCP format
validation sweep into state `5`. -/
structure HasPCPValidation (n : ℕ) (M : FinFr1TASS) : Prop where
  wf : M.WellFormed
  numAlpha_eq : M.numAlpha = n + 3
  numTape_eq : M.numTape = 2 * (n + 3)
  numStates_ge : 6 ≤ M.numStates
  start_eq : M.start = 0
  acceptEmpty_eq : M.acceptEmpty = false
  accept_ge : ∀ q ∈ M.accept, 5 ≤ q
  embed_eq : M.embed = (List.range (n + 3)).map (· + (n + 3))
  lookup_val : ∀ q < 5, ∀ x < 2 * (n + 3), M.lookup q x = pcpValCell n q x

private theorem hasPCPVal_toFr1TASS_embed {n : ℕ} {M : FinFr1TASS} (hV : HasPCPValidation n M)
    (a : Fin M.numAlpha) :
    ((M.toFr1TASS hV.wf).embed a).val = a.val + (n + 3) := by
  rw [FinFr1TASS.toFr1TASS_embed_val]
  simp [hV.embed_eq]

private theorem hasPCPVal_not_accept {n : ℕ} {M : FinFr1TASS} (hV : HasPCPValidation n M)
    {q : Fin M.numStates} (hq : q.val < 5) : q ∉ (M.toFr1TASS hV.wf).accept := by
  intro hm
  have hge := hV.accept_ge q.val ((FinFr1TASS.toFr1TASS_mem_accept hV.wf q).mp hm)
  omega

private theorem hasPCPVal_valStep {n : ℕ} {M : FinFr1TASS} (hV : HasPCPValidation n M)
    {q q' : Fin M.numStates} {a : Fin (n + 3)} {y : Fin M.numTape}
    (hq : q.val < 5) (hy : y.val = a.val + (n + 3))
    (hlk : M.lookup q.val (a.val + (n + 3)) = some (q'.val, some (a.val + (n + 3))))
    (w' : List (Fin (n + 3))) (suf : List (Fin M.numTape)) :
    ReachesAccept (M.toFr1TASS hV.wf)
      ⟨q, (a :: w').map (fun x => ⟨x.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
        ⟨0, by have := hV.numTape_eq; omega⟩ :: suf⟩ ↔
    ReachesAccept (M.toFr1TASS hV.wf)
      ⟨q', w'.map (fun x => ⟨x.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
        ⟨0, by have := hV.numTape_eq; omega⟩ :: (suf ++ [y])⟩ := by
  have hst := step?_write_of_lookup hV.wf
    (q := q) (x := ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩)
    (t := w'.map (fun x => ⟨x.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
      ⟨0, by have := hV.numTape_eq; omega⟩ :: suf)
    hlk q'.2 (by have := hV.numTape_eq; omega)
  rw [List.map_cons, List.cons_append, reachesAccept_step (hasPCPVal_not_accept hV hq) hst]
  have hsym : (⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩ : Fin M.numTape) = y :=
    Fin.ext hy.symm
  simp only [hsym, List.append_assoc, List.cons_append]

private theorem hasPCPVal_valStuck {n : ℕ} {M : FinFr1TASS} (hV : HasPCPValidation n M)
    {q : Fin M.numStates} {a : Fin (n + 3)} (hq : q.val < 5)
    (hlk : M.lookup q.val (a.val + (n + 3)) = none)
    (w' : List (Fin (n + 3))) (suf : List (Fin M.numTape)) :
    ¬ ReachesAccept (M.toFr1TASS hV.wf)
      ⟨q, (a :: w').map (fun x => ⟨x.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
        ⟨0, by have := hV.numTape_eq; omega⟩ :: suf⟩ := by
  have hst := step?_none_of_lookup hV.wf
    (q := q) (x := ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩)
    (t := w'.map (fun x => ⟨x.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
      ⟨0, by have := hV.numTape_eq; omega⟩ :: suf) hlk
  rw [List.map_cons, List.cons_append]
  exact not_reachesAccept_stuck (hasPCPVal_not_accept hV hq) hst

private theorem hasPCPVal_stage4 {n : ℕ} {M : FinFr1TASS} (hV : HasPCPValidation n M)
    (w : List (Fin (n + 3))) (suf : List (Fin M.numTape)) :
    ReachesAccept (M.toFr1TASS hV.wf)
      ⟨⟨4, by have := hV.numStates_ge; omega⟩,
        w.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
          ⟨0, by have := hV.numTape_eq; omega⟩ :: suf⟩ ↔
    ∃ v : List Bool, w = v.map (pcpBit n) ∧
      ReachesAccept (M.toFr1TASS hV.wf)
        ⟨⟨5, by have := hV.numStates_ge; omega⟩,
          suf ++ v.map (fun b => ⟨(n + 3) + if b then 2 else 1,
            by have := hV.numTape_eq; cases b <;> simp <;> omega⟩) ++
            [⟨0, by have := hV.numTape_eq; omega⟩]⟩ := by
  induction w generalizing suf with
  | nil =>
    have hnot : (⟨4, by have := hV.numStates_ge; omega⟩ : Fin M.numStates) ∉
        (M.toFr1TASS hV.wf).accept := hasPCPVal_not_accept hV (by simp)
    have hlk : M.lookup 4 0 = some (5, some 0) := by
      rw [hV.lookup_val 4 (by omega) 0 (by omega)]
      simp [pcpValCell]
    have hst := step?_write_of_lookup hV.wf
      (q := ⟨4, by have := hV.numStates_ge; omega⟩)
      (x := ⟨0, by have := hV.numTape_eq; omega⟩)
      (t := suf) hlk (by have := hV.numStates_ge; omega) (by have := hV.numTape_eq; omega)
    rw [List.map_nil, List.nil_append, reachesAccept_step hnot hst]
    constructor
    · intro h; exact ⟨[], rfl, by simpa using h⟩
    · rintro ⟨v, hv, h⟩
      cases v with
      | nil => simpa using h
      | cons _ _ => simp at hv
  | cons a w' ih =>
    by_cases hb : a.val = 1 ∨ a.val = 2
    · let b₀ : Bool := decide (a.val = 2)
      have hb_val : (if b₀ then 2 else 1) = a.val := by
        rcases hb with h1 | h2
        · simp [b₀, h1]
        · simp [b₀, h2]
      have ha : a = pcpBit n b₀ := Fin.ext hb_val.symm
      have hlk : M.lookup 4 (a.val + (n + 3)) = some (4, some (a.val + (n + 3))) := by
        rw [hV.lookup_val 4 (by omega) (a.val + (n + 3)) (by omega)]
        unfold pcpValCell; dsimp only
        have hc : a.val + (n + 3) = n + 3 + 1 ∨ a.val + (n + 3) = n + 3 + 2 := by omega
        simp [hc]
      rw [hasPCPVal_valStep hV (q := ⟨4, by have := hV.numStates_ge; omega⟩)
        (q' := ⟨4, by have := hV.numStates_ge; omega⟩)
        (y := ⟨(n + 3) + if b₀ then 2 else 1,
          by have := hV.numTape_eq; cases b₀ <;> simp <;> omega⟩)
        (by simp) (by dsimp only; omega) hlk w' suf, ih]
      constructor
      · rintro ⟨v', hw', hr⟩
        exact ⟨b₀ :: v', by rw [ha, hw', List.map_cons], by simpa [List.append_assoc] using hr⟩
      · rintro ⟨v, hv, hr⟩
        cases v with
        | nil => simp at hv
        | cons b v' =>
          simp only [List.map_cons, List.cons.injEq] at hv
          have hbeq : b = b₀ := pcpBit_injective n (hv.1.symm.trans ha)
          subst hbeq
          exact ⟨v', hv.2, by simpa [List.append_assoc] using hr⟩
    · have hlk : M.lookup 4 (a.val + (n + 3)) = none := by
        rw [hV.lookup_val 4 (by omega) (a.val + (n + 3)) (by omega)]
        unfold pcpValCell; dsimp only
        have hnc : ¬ (a.val + (n + 3) = n + 3 + 1 ∨ a.val + (n + 3) = n + 3 + 2) := by omega
        simp [hnc]
      constructor
      · intro h
        exact absurd h (hasPCPVal_valStuck hV (q := ⟨4, by have := hV.numStates_ge; omega⟩)
          (by simp) hlk w' suf)
      · rintro ⟨v, hv, _⟩
        cases v with
        | nil => simp at hv
        | cons b _ =>
          simp only [List.map_cons, List.cons.injEq] at hv
          have hv0 := congrArg Fin.val hv.1
          cases b <;> simp [pcpBit] at hv0 <;> omega

private theorem hasPCPVal_stage3 {n : ℕ} {M : FinFr1TASS} (hV : HasPCPValidation n M)
    (w : List (Fin (n + 3))) (suf : List (Fin M.numTape)) :
    ReachesAccept (M.toFr1TASS hV.wf)
      ⟨⟨3, by have := hV.numStates_ge; omega⟩,
        w.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
          ⟨0, by have := hV.numTape_eq; omega⟩ :: suf⟩ ↔
    ∃ u v : List Bool, w = u.map (pcpBit n) ++ [pcpHash n] ++ v.map (pcpBit n) ∧
      ReachesAccept (M.toFr1TASS hV.wf)
        ⟨⟨5, by have := hV.numStates_ge; omega⟩,
          suf ++ u.map (fun b => ⟨(n + 3) + if b then 2 else 1,
            by have := hV.numTape_eq; cases b <;> simp <;> omega⟩) ++
            [⟨n + 3, by have := hV.numTape_eq; omega⟩] ++
            v.map (fun b => ⟨(n + 3) + if b then 2 else 1,
              by have := hV.numTape_eq; cases b <;> simp <;> omega⟩) ++
            [⟨0, by have := hV.numTape_eq; omega⟩]⟩ := by
  induction w generalizing suf with
  | nil =>
    have hnot : (⟨3, by have := hV.numStates_ge; omega⟩ : Fin M.numStates) ∉
        (M.toFr1TASS hV.wf).accept := hasPCPVal_not_accept hV (by simp)
    have hlk : M.lookup 3 0 = none := by
      rw [hV.lookup_val 3 (by omega) 0 (by omega)]
      simp [pcpValCell]
    have hst := step?_none_of_lookup hV.wf
      (q := ⟨3, by have := hV.numStates_ge; omega⟩)
      (x := ⟨0, by have := hV.numTape_eq; omega⟩) (t := suf) hlk
    rw [List.map_nil, List.nil_append]
    constructor
    · intro h; exact absurd h (not_reachesAccept_stuck hnot hst)
    · rintro ⟨u, v, hv, _⟩
      have := congrArg List.length hv; simp at this
  | cons a w' ih =>
    have hnot : (⟨3, by have := hV.numStates_ge; omega⟩ : Fin M.numStates) ∉
        (M.toFr1TASS hV.wf).accept := hasPCPVal_not_accept hV (by simp)
    by_cases h0 : a.val = 0
    · have ha : a = pcpHash n := Fin.ext h0
      have hlk : M.lookup 3 (a.val + (n + 3)) = some (4, some (a.val + (n + 3))) := by
        rw [hV.lookup_val 3 (by omega) (a.val + (n + 3)) (by omega)]
        simp [pcpValCell, h0]
      have hst := step?_write_of_lookup hV.wf
        (q := ⟨3, by have := hV.numStates_ge; omega⟩)
        (x := ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩)
        (t := w'.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
          ⟨0, by have := hV.numTape_eq; omega⟩ :: suf)
        hlk (by have := hV.numStates_ge; omega) (by have := hV.numTape_eq; omega)
      rw [List.map_cons, List.cons_append, reachesAccept_step hnot hst]
      have hsym : (⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩ : Fin M.numTape) =
          ⟨n + 3, by have := hV.numTape_eq; omega⟩ := by apply Fin.ext; simp [h0]
      have hre : w'.map (fun a => (⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩ :
            Fin M.numTape)) ++ ⟨0, by have := hV.numTape_eq; omega⟩ :: suf ++
            [⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩] =
          w'.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
            ⟨0, by have := hV.numTape_eq; omega⟩ ::
              (suf ++ [⟨n + 3, by have := hV.numTape_eq; omega⟩]) := by
        simp [hsym, List.append_assoc]
      rw [hre]
      refine (hasPCPVal_stage4 hV w' (suf ++ [⟨n + 3, by have := hV.numTape_eq; omega⟩])).trans ?_
      constructor
      · rintro ⟨v, hw', hr⟩
        exact ⟨[], v, by simp [ha, hw'], by simpa [List.append_assoc] using hr⟩
      · rintro ⟨u, v, hv, hr⟩
        cases u with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at hv
          exact ⟨v, hv.2, by simpa [List.append_assoc] using hr⟩
        | cons b _ =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hv
          have hv0 := congrArg Fin.val hv.1
          cases b <;> simp [pcpBit, h0] at hv0
    · by_cases hb : a.val = 1 ∨ a.val = 2
      · let b₀ : Bool := decide (a.val = 2)
        have hb_val : (if b₀ then 2 else 1) = a.val := by
          rcases hb with h1 | h2
          · simp [b₀, h1]
          · simp [b₀, h2]
        have ha : a = pcpBit n b₀ := Fin.ext hb_val.symm
        have hlk : M.lookup 3 (a.val + (n + 3)) = some (3, some (a.val + (n + 3))) := by
          rw [hV.lookup_val 3 (by omega) (a.val + (n + 3)) (by omega)]
          unfold pcpValCell; dsimp only
          have hc : a.val + (n + 3) = n + 3 + 1 ∨ a.val + (n + 3) = n + 3 + 2 := by omega
          simp [hc]
        rw [hasPCPVal_valStep hV (q := ⟨3, by have := hV.numStates_ge; omega⟩)
          (q' := ⟨3, by have := hV.numStates_ge; omega⟩)
          (y := ⟨(n + 3) + if b₀ then 2 else 1,
            by have := hV.numTape_eq; cases b₀ <;> simp <;> omega⟩)
          (by simp) (by dsimp only; omega) hlk w' suf, ih]
        constructor
        · rintro ⟨u', v, hw', hr⟩
          exact ⟨b₀ :: u', v, by simp [ha, hw'], by simpa [List.append_assoc] using hr⟩
        · rintro ⟨u, v, hv, hr⟩
          cases u with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at hv
            have hv0 := congrArg Fin.val hv.1; dsimp only [pcpHash] at hv0; exact absurd hv0 h0
          | cons b u' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hv
            have hbeq : b = b₀ := pcpBit_injective n (hv.1.symm.trans ha)
            subst hbeq
            exact ⟨u', v, hv.2, by simpa [List.append_assoc] using hr⟩
      · have hlk : M.lookup 3 (a.val + (n + 3)) = none := by
          rw [hV.lookup_val 3 (by omega) (a.val + (n + 3)) (by omega)]
          unfold pcpValCell; dsimp only
          have hnc : ¬ (a.val + (n + 3) = n + 3 + 1 ∨ a.val + (n + 3) = n + 3 + 2) := by omega
          simp [hnc, show a ≠ 0 from fun h => h0 (congrArg Fin.val h)]
        constructor
        · intro h
          exact absurd h (hasPCPVal_valStuck hV (q := ⟨3, by have := hV.numStates_ge; omega⟩)
            (by simp) hlk w' suf)
        · rintro ⟨u, v, hv, _⟩
          cases u with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq] at hv
            have hv0 := congrArg Fin.val hv.1; dsimp only [pcpHash] at hv0; exact absurd hv0 h0
          | cons b _ =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hv
            have hv0 := congrArg Fin.val hv.1
            cases b <;> simp [pcpBit] at hv0 <;> omega

private theorem hasPCPVal_stage2 {n : ℕ} {M : FinFr1TASS} (hV : HasPCPValidation n M)
    (w : List (Fin (n + 3))) (suf : List (Fin M.numTape)) :
    ReachesAccept (M.toFr1TASS hV.wf)
      ⟨⟨2, by have := hV.numStates_ge; omega⟩,
        w.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
          ⟨0, by have := hV.numTape_eq; omega⟩ :: suf⟩ ↔
    ∃ (ks : List (Fin n)) (u v : List Bool),
      w = ks.map (pcpIdx n) ++ [pcpHash n] ++ u.map (pcpBit n) ++
        [pcpHash n] ++ v.map (pcpBit n) ∧
      ReachesAccept (M.toFr1TASS hV.wf)
        ⟨⟨5, by have := hV.numStates_ge; omega⟩,
          suf ++ ks.map (fun k => ⟨(n + 3) + 3 + k.val, by have := hV.numTape_eq; omega⟩) ++
            [⟨n + 3, by have := hV.numTape_eq; omega⟩] ++
            u.map (fun b => ⟨(n + 3) + if b then 2 else 1,
              by have := hV.numTape_eq; cases b <;> simp <;> omega⟩) ++
            [⟨n + 3, by have := hV.numTape_eq; omega⟩] ++
            v.map (fun b => ⟨(n + 3) + if b then 2 else 1,
              by have := hV.numTape_eq; cases b <;> simp <;> omega⟩) ++
            [⟨0, by have := hV.numTape_eq; omega⟩]⟩ := by
  induction w generalizing suf with
  | nil =>
    have hnot : (⟨2, by have := hV.numStates_ge; omega⟩ : Fin M.numStates) ∉
        (M.toFr1TASS hV.wf).accept := hasPCPVal_not_accept hV (by simp)
    have hlk : M.lookup 2 0 = none := by
      rw [hV.lookup_val 2 (by omega) 0 (by omega)]
      simp [pcpValCell]
    have hst := step?_none_of_lookup hV.wf
      (q := ⟨2, by have := hV.numStates_ge; omega⟩)
      (x := ⟨0, by have := hV.numTape_eq; omega⟩) (t := suf) hlk
    rw [List.map_nil, List.nil_append]
    constructor
    · intro h; exact absurd h (not_reachesAccept_stuck hnot hst)
    · rintro ⟨ks, u, v, hv, _⟩
      have := congrArg List.length hv; simp at this
  | cons a w' ih =>
    have hnot : (⟨2, by have := hV.numStates_ge; omega⟩ : Fin M.numStates) ∉
        (M.toFr1TASS hV.wf).accept := hasPCPVal_not_accept hV (by simp)
    by_cases h0 : a.val = 0
    · have ha : a = pcpHash n := Fin.ext h0
      have hlk : M.lookup 2 (a.val + (n + 3)) = some (3, some (a.val + (n + 3))) := by
        rw [hV.lookup_val 2 (by omega) (a.val + (n + 3)) (by omega)]
        unfold pcpValCell; dsimp only
        simp [h0]
      have hst := step?_write_of_lookup hV.wf
        (q := ⟨2, by have := hV.numStates_ge; omega⟩)
        (x := ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩)
        (t := w'.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
          ⟨0, by have := hV.numTape_eq; omega⟩ :: suf)
        hlk (by have := hV.numStates_ge; omega) (by have := hV.numTape_eq; omega)
      rw [List.map_cons, List.cons_append, reachesAccept_step hnot hst]
      have hsym : (⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩ : Fin M.numTape) =
          ⟨n + 3, by have := hV.numTape_eq; omega⟩ := by apply Fin.ext; simp [h0]
      have hre : w'.map (fun a => (⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩ :
            Fin M.numTape)) ++ ⟨0, by have := hV.numTape_eq; omega⟩ :: suf ++
            [⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩] =
          w'.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
            ⟨0, by have := hV.numTape_eq; omega⟩ ::
              (suf ++ [⟨n + 3, by have := hV.numTape_eq; omega⟩]) := by
        simp [hsym, List.append_assoc]
      rw [hre]
      refine (hasPCPVal_stage3 hV w' (suf ++ [⟨n + 3, by have := hV.numTape_eq; omega⟩])).trans ?_
      constructor
      · rintro ⟨u, v, hw', hr⟩
        exact ⟨[], u, v, by simp [ha, hw', List.append_assoc],
          by simpa [List.append_assoc] using hr⟩
      · rintro ⟨ks, u, v, hv, hr⟩
        cases ks with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.append_assoc,
            List.cons_append, List.cons.injEq] at hv
          exact ⟨u, v, by simpa [List.append_assoc] using hv.2,
            by simpa [List.append_assoc] using hr⟩
        | cons k _ =>
          simp only [List.map_cons, List.cons_append, List.cons.injEq] at hv
          have hv0 := congrArg Fin.val hv.1; simp [pcpIdx, h0] at hv0; omega
    · by_cases hge : 3 ≤ a.val
      · let k : Fin n := ⟨a.val - 3, by omega⟩
        have ha : a = pcpIdx n k := Fin.ext (by simp [pcpIdx, k]; omega)
        have hlk : M.lookup 2 (a.val + (n + 3)) = some (2, some (a.val + (n + 3))) := by
          rw [hV.lookup_val 2 (by omega) (a.val + (n + 3)) (by omega)]
          unfold pcpValCell; dsimp only
          have hidx : n + 3 + 3 ≤ a.val + (n + 3) ∧ a.val + (n + 3) < 2 * (n + 3) := by omega
          simp [hidx]
        rw [hasPCPVal_valStep hV (q := ⟨2, by have := hV.numStates_ge; omega⟩)
          (q' := ⟨2, by have := hV.numStates_ge; omega⟩)
          (y := ⟨(n + 3) + 3 + k.val, by have := hV.numTape_eq; omega⟩)
          (by simp) (by simp [k]; omega) hlk w' suf, ih]
        constructor
        · rintro ⟨ks', u, v, hw', hr⟩
          exact ⟨k :: ks', u, v, by simp [ha, hw', List.append_assoc],
            by simpa [List.append_assoc] using hr⟩
        · rintro ⟨ks, u, v, hv, hr⟩
          cases ks with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.append_assoc,
              List.cons_append, List.cons.injEq] at hv
            have hv0 := congrArg Fin.val hv.1; dsimp only [pcpHash] at hv0; exact absurd hv0 h0
          | cons k' ks' =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hv
            have hkeq : k' = k := pcpIdx_injective n (hv.1.symm.trans ha)
            subst hkeq
            exact ⟨ks', u, v, hv.2, by simpa [List.append_assoc] using hr⟩
      · have hlk : M.lookup 2 (a.val + (n + 3)) = none := by
          rw [hV.lookup_val 2 (by omega) (a.val + (n + 3)) (by omega)]
          unfold pcpValCell; dsimp only
          have hnotidx : ¬ (n + 3 + 3 ≤ a.val + (n + 3) ∧ a.val + (n + 3) < 2 * (n + 3)) := by omega
          simp [hnotidx, show a ≠ 0 from fun h => h0 (congrArg Fin.val h)]
        constructor
        · intro h
          exact absurd h (hasPCPVal_valStuck hV (q := ⟨2, by have := hV.numStates_ge; omega⟩)
            (by simp) hlk w' suf)
        · rintro ⟨ks, u, v, hv, _⟩
          cases ks with
          | nil =>
            simp only [List.map_nil, List.nil_append, List.append_assoc,
              List.cons_append, List.cons.injEq] at hv
            have hv0 := congrArg Fin.val hv.1; dsimp only [pcpHash] at hv0; exact absurd hv0 h0
          | cons k _ =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq] at hv
            have hv0 := congrArg Fin.val hv.1; simp [pcpIdx] at hv0; omega

/-- Format-validation theorem shared by `mMatch` and `mEq`: a word `w` is accepted iff it has the
form `pcpWord n ks u v` with `ks ≠ []` and the machine accepts from state `5` on the canonical
post-validation tape `pcpPostValTape n ks u v`. -/
theorem hasPCPVal_lang_iff {n : ℕ} {M : FinFr1TASS} (hV : HasPCPValidation n M)
    (w : List (Fin M.numAlpha)) :
    w ∈ M.lang ↔
      ∃ (ks : List (Fin n)) (u v : List Bool), ks ≠ [] ∧
        w.map (Fin.cast hV.numAlpha_eq) = pcpWord n ks u v ∧
        ReachesAccept (M.toFr1TASS hV.wf)
          ⟨⟨5, by have := hV.numStates_ge; omega⟩,
            (pcpPostValTape n ks u v).map (Fin.cast hV.numTape_eq.symm)⟩ := by
  rw [FinFr1TASS.lang_eq_of_wf hV.wf, Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff]
  have hemp : (M.toFr1TASS hV.wf).acceptEmpty = false := by
    rw [FinFr1TASS.toFr1TASS_acceptEmpty, hV.acceptEmpty_eq]
  simp only [hemp, Bool.false_eq_true, and_false, false_or]
  have hstart : (M.toFr1TASS hV.wf).start = ⟨0, by have := hV.numStates_ge; omega⟩ := by
    apply Fin.ext; rw [FinFr1TASS.toFr1TASS_start]; exact hV.start_eq
  let w' : List (Fin (n + 3)) := w.map (Fin.cast hV.numAlpha_eq)
  have hinit : ((M.toFr1TASS hV.wf).initial w) =
      ⟨⟨0, by have := hV.numStates_ge; omega⟩,
        w'.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩)⟩ := by
    rw [Fr1TASS.initial_eq, hstart]
    simp only [Fr1TASS.Config.mk.injEq, true_and, w', List.map_map]
    congr 1; funext a; apply Fin.ext
    simpa [Function.comp] using hasPCPVal_toFr1TASS_embed hV a
  have hreach : (∃ q ∈ (M.toFr1TASS hV.wf).accept, ∃ t,
      (M.toFr1TASS hV.wf).Steps ((M.toFr1TASS hV.wf).initial w) ⟨q, t⟩) ↔
      ReachesAccept (M.toFr1TASS hV.wf) ((M.toFr1TASS hV.wf).initial w) := by
    constructor
    · rintro ⟨q, hq, t, hs⟩; exact ⟨⟨q, t⟩, hs, hq⟩
    · rintro ⟨⟨q, t⟩, hs, hq⟩; exact ⟨q, hq, t, hs⟩
  rw [hreach, hinit]
  change ReachesAccept (M.toFr1TASS hV.wf)
      ⟨⟨0, by have := hV.numStates_ge; omega⟩,
        w'.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩)⟩ ↔
    ∃ (ks : List (Fin n)) (u v : List Bool), ks ≠ [] ∧ w' = pcpWord n ks u v ∧
      ReachesAccept (M.toFr1TASS hV.wf)
        ⟨⟨5, by have := hV.numStates_ge; omega⟩,
          (pcpPostValTape n ks u v).map (Fin.cast hV.numTape_eq.symm)⟩
  have hnot0 : (⟨0, by have := hV.numStates_ge; omega⟩ : Fin M.numStates) ∉
      (M.toFr1TASS hV.wf).accept := hasPCPVal_not_accept hV (by simp)
  have hnot1 : (⟨1, by have := hV.numStates_ge; omega⟩ : Fin M.numStates) ∉
      (M.toFr1TASS hV.wf).accept := hasPCPVal_not_accept hV (by simp)
  cases hw' : w' with
  | nil =>
    constructor
    · intro h; exact absurd h (not_reachesAccept_stuck hnot0 rfl)
    · rintro ⟨ks, u, v, _, heq, _⟩
      have := congrArg List.length heq; simp [pcpWord] at this
  | cons a₀ w₁ =>
    by_cases ha0 : a₀.val = 0
    · have ha0_eq : a₀ = pcpHash n := Fin.ext ha0
      have hlk0 : M.lookup 0 (a₀.val + (n + 3)) = some (1, some 0) := by
        rw [hV.lookup_val 0 (by omega) (a₀.val + (n + 3)) (by omega)]
        simp [pcpValCell, ha0]
      have hst0 := step?_write_of_lookup hV.wf
        (q := ⟨0, by have := hV.numStates_ge; omega⟩)
        (x := ⟨a₀.val + (n + 3), by have := hV.numTape_eq; omega⟩)
        (t := w₁.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩))
        hlk0 (by have := hV.numStates_ge; omega) (by have := hV.numTape_eq; omega)
      rw [List.map_cons, reachesAccept_step hnot0 hst0]
      cases hw₁ : w₁ with
      | nil =>
        have hlk1 : M.lookup 1 0 = none := by
          rw [hV.lookup_val 1 (by omega) 0 (by omega)]
          simp [pcpValCell]
        have hst1 := step?_none_of_lookup hV.wf
          (q := ⟨1, by have := hV.numStates_ge; omega⟩)
          (x := ⟨0, by have := hV.numTape_eq; omega⟩) (t := []) hlk1
        constructor
        · intro h; exact absurd h (not_reachesAccept_stuck hnot1 (by simpa using hst1))
        · rintro ⟨ks, u, v, _, heq, _⟩
          have := congrArg List.length heq; simp [pcpWord] at this
      | cons a₁ w₂ =>
        by_cases ha1 : 3 ≤ a₁.val
        · let k₀ : Fin n := ⟨a₁.val - 3, by omega⟩
          have ha1_eq : a₁ = pcpIdx n k₀ := Fin.ext (by simp [pcpIdx, k₀]; omega)
          have hlk1 : M.lookup 1 (a₁.val + (n + 3)) = some (2, some (a₁.val + (n + 3))) := by
            rw [hV.lookup_val 1 (by omega) (a₁.val + (n + 3)) (by omega)]
            unfold pcpValCell; dsimp only
            have hidx : n + 3 + 3 ≤ a₁.val + (n + 3) ∧ a₁.val + (n + 3) < 2 * (n + 3) := by omega
            simp [hidx]
          have hst1 := step?_write_of_lookup hV.wf
            (q := ⟨1, by have := hV.numStates_ge; omega⟩)
            (x := ⟨a₁.val + (n + 3), by have := hV.numTape_eq; omega⟩)
            (t := w₂.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
              [⟨0, by have := hV.numTape_eq; omega⟩])
            hlk1 (by have := hV.numStates_ge; omega) (by have := hV.numTape_eq; omega)
          rw [List.map_cons, List.cons_append, reachesAccept_step hnot1 hst1]
          have hsym1 : (⟨a₁.val + (n + 3), by have := hV.numTape_eq; omega⟩ : Fin M.numTape) =
              ⟨(n + 3) + 3 + k₀.val, by have := hV.numTape_eq; omega⟩ := by
            apply Fin.ext; simp [k₀]; omega
          have hre : w₂.map (fun a => (⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩ :
                Fin M.numTape)) ++ [⟨0, by have := hV.numTape_eq; omega⟩] ++
                [⟨a₁.val + (n + 3), by have := hV.numTape_eq; omega⟩] =
              w₂.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
                ⟨0, by have := hV.numTape_eq; omega⟩ ::
                  [⟨(n + 3) + 3 + k₀.val, by have := hV.numTape_eq; omega⟩] := by
            simp [hsym1, List.append_assoc]
          rw [hre, hasPCPVal_stage2 hV w₂
            [⟨(n + 3) + 3 + k₀.val, by have := hV.numTape_eq; omega⟩]]
          have htape_eq : ∀ (ks' : List (Fin n)) (u v : List Bool),
              ([⟨(n + 3) + 3 + k₀.val, by have := hV.numTape_eq; omega⟩] : List (Fin M.numTape)) ++
                ks'.map (fun k => ⟨(n + 3) + 3 + k.val, by have := hV.numTape_eq; omega⟩) ++
                [⟨n + 3, by have := hV.numTape_eq; omega⟩] ++
                u.map (fun b => ⟨(n + 3) + if b then 2 else 1,
                  by have := hV.numTape_eq; cases b <;> simp <;> omega⟩) ++
                [⟨n + 3, by have := hV.numTape_eq; omega⟩] ++
                v.map (fun b => ⟨(n + 3) + if b then 2 else 1,
                  by have := hV.numTape_eq; cases b <;> simp <;> omega⟩) ++
                [⟨0, by have := hV.numTape_eq; omega⟩] =
              (pcpPostValTape n (k₀ :: ks') u v).map (Fin.cast hV.numTape_eq.symm) := by
            intro ks' u v
            simp [pcpPostValTape, unmIdxFin, unmHashFin, unmBitFin, mkHashFin, List.map_map,
              Function.comp_def, List.append_assoc, Fin.ext_iff]
          constructor
          · rintro ⟨ks', u, v, hw₂, hr⟩
            refine ⟨k₀ :: ks', u, v, List.cons_ne_nil _ _, ?_, ?_⟩
            · simp [pcpWord, ha0_eq, ha1_eq, hw₂, List.append_assoc]
            · rwa [← htape_eq ks' u v]
          · rintro ⟨ks, u, v, hne, heq, hr⟩
            cases ks with
            | nil => exact absurd rfl hne
            | cons k' ks' =>
              simp only [pcpWord, List.map_cons, List.cons_append, List.nil_append,
                List.append_assoc, List.cons.injEq] at heq
              have hkeq : k' = k₀ := pcpIdx_injective n (heq.2.1.symm.trans ha1_eq)
              subst hkeq
              refine ⟨ks', u, v, by simpa [List.append_assoc] using heq.2.2, ?_⟩
              rwa [htape_eq ks' u v]
        · have hlk1 : M.lookup 1 (a₁.val + (n + 3)) = none := by
            rw [hV.lookup_val 1 (by omega) (a₁.val + (n + 3)) (by omega)]
            unfold pcpValCell; dsimp only
            have hnotidx : ¬ (n + 3 + 3 ≤ a₁.val + (n + 3) ∧ a₁.val + (n + 3) < 2 * (n + 3)) := by
              omega
            simp [hnotidx]
          have hst1 := step?_none_of_lookup hV.wf
            (q := ⟨1, by have := hV.numStates_ge; omega⟩)
            (x := ⟨a₁.val + (n + 3), by have := hV.numTape_eq; omega⟩)
            (t := w₂.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩) ++
              [⟨0, by have := hV.numTape_eq; omega⟩]) hlk1
          rw [List.map_cons, List.cons_append]
          constructor
          · intro h; exact absurd h (not_reachesAccept_stuck hnot1 hst1)
          · rintro ⟨ks, u, v, hne, heq, _⟩
            cases ks with
            | nil => exact absurd rfl hne
            | cons k _ =>
              simp only [pcpWord, List.map_cons, List.cons_append, List.nil_append,
                List.cons.injEq] at heq
              have hv1 := congrArg Fin.val heq.2.1; simp [pcpIdx] at hv1; omega
    · have hlk0 : M.lookup 0 (a₀.val + (n + 3)) = none := by
        rw [hV.lookup_val 0 (by omega) (a₀.val + (n + 3)) (by omega)]
        unfold pcpValCell; dsimp only
        simp [show a₀ ≠ 0 from fun h => ha0 (congrArg Fin.val h)]
      have hst0 := step?_none_of_lookup hV.wf
        (q := ⟨0, by have := hV.numStates_ge; omega⟩)
        (x := ⟨a₀.val + (n + 3), by have := hV.numTape_eq; omega⟩)
        (t := w₁.map (fun a => ⟨a.val + (n + 3), by have := hV.numTape_eq; omega⟩)) hlk0
      rw [List.map_cons]
      constructor
      · intro h; exact absurd h (not_reachesAccept_stuck hnot0 hst0)
      · rintro ⟨ks, u, v, _, heq, _⟩
        simp only [pcpWord, List.cons_append, List.nil_append, List.cons.injEq] at heq
        have hv0 := congrArg Fin.val heq.1; dsimp only [pcpHash] at hv0; exact absurd hv0 ha0

/-! ### `mEq`: 14-state machine checking equality of the two bit blocks `u = v` -/

private def eqCell (n q x : ℕ) : Option (ℕ × Option ℕ) :=
  let A := n + 3
  if q < 5 then pcpValCell n q x
  else if q = 5 then
    if A + 3 ≤ x ∧ x < 2 * A then some (5, some x)
    else if x = A then some (6, some x) else none
  else if q = 6 then
    if x = 1 ∨ x = 2 then some (6, some x)
    else if x = A + 1 then some (7, some 1)
    else if x = A + 2 then some (8, some 2)
    else if x = A then some (12, some x) else none
  else if q = 7 then
    if x = A + 1 ∨ x = A + 2 then some (7, some x)
    else if x = A then some (9, some x) else none
  else if q = 8 then
    if x = A + 1 ∨ x = A + 2 then some (8, some x)
    else if x = A then some (10, some x) else none
  else if q = 9 then
    if x = 1 ∨ x = 2 then some (9, some x)
    else if x = A + 1 then some (11, some 1) else none
  else if q = 10 then
    if x = 1 ∨ x = 2 then some (10, some x)
    else if x = A + 2 then some (11, some 2) else none
  else if q = 11 then
    if x = A + 1 ∨ x = A + 2 then some (11, some x)
    else if x = 0 then some (5, some 0) else none
  else if q = 12 then
    if x = 1 ∨ x = 2 then some (12, some x)
    else if x = 0 then some (13, some 0) else none
  else none

private theorem primrec_eqCell : Primrec (fun p : ℕ × ℕ × ℕ => eqCell p.1 p.2.1 p.2.2) := by
  have hn : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
  have hq : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hx : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hA : Primrec (fun p : ℕ × ℕ × ℕ => p.1 + 3) :=
    Primrec.nat_add.comp hn (Primrec.const 3)
  have h2A : Primrec (fun p : ℕ × ℕ × ℕ => 2 * (p.1 + 3)) :=
    Primrec.nat_mul.comp (Primrec.const 2) hA
  have hA1 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 1) :=
    Primrec.nat_add.comp hA (Primrec.const 1)
  have hA2 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 2) :=
    Primrec.nat_add.comp hA (Primrec.const 2)
  have hA3 : Primrec (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 3) :=
    Primrec.nat_add.comp hA (Primrec.const 3)
  have hmk : ∀ c : ℕ, Primrec (fun p : ℕ × ℕ × ℕ => some (c, some p.2.2)) := fun c =>
    Primrec.option_some.comp (Primrec.pair (Primrec.const c) (Primrec.option_some.comp hx))
  have hidx : PrimrecPred (fun p : ℕ × ℕ × ℕ => (p.1 + 3) + 3 ≤ p.2.2 ∧ p.2.2 < 2 * (p.1 + 3)) :=
    (Primrec.nat_le.comp hA3 hx).and (Primrec.nat_lt.comp hx h2A)
  have hmkB : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.2.2 = 1 ∨ p.2.2 = 2) :=
    (Primrec.eq.comp hx (Primrec.const 1)).or (Primrec.eq.comp hx (Primrec.const 2))
  have hunmB : PrimrecPred (fun p : ℕ × ℕ × ℕ => p.2.2 = (p.1 + 3) + 1 ∨ p.2.2 = (p.1 + 3) + 2) :=
    (Primrec.eq.comp hx hA1).or (Primrec.eq.comp hx hA2)
  have h5 := Primrec.ite hidx (hmk 5)
    (Primrec.ite (Primrec.eq.comp hx hA) (hmk 6) (Primrec.const none))
  have h6 := Primrec.ite hmkB (hmk 6)
    (Primrec.ite (Primrec.eq.comp hx hA1) (Primrec.const (some (7, some 1)))
      (Primrec.ite (Primrec.eq.comp hx hA2) (Primrec.const (some (8, some 2)))
        (Primrec.ite (Primrec.eq.comp hx hA) (hmk 12) (Primrec.const none))))
  have h7 := Primrec.ite hunmB (hmk 7)
    (Primrec.ite (Primrec.eq.comp hx hA) (hmk 9) (Primrec.const none))
  have h8 := Primrec.ite hunmB (hmk 8)
    (Primrec.ite (Primrec.eq.comp hx hA) (hmk 10) (Primrec.const none))
  have h9 := Primrec.ite hmkB (hmk 9)
    (Primrec.ite (Primrec.eq.comp hx hA1) (Primrec.const (some (11, some 1))) (Primrec.const none))
  have h10 := Primrec.ite hmkB (hmk 10)
    (Primrec.ite (Primrec.eq.comp hx hA2) (Primrec.const (some (11, some 2))) (Primrec.const none))
  have h11 := Primrec.ite hunmB (hmk 11)
    (Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const (some (5, some 0)))
      (Primrec.const none))
  have h12 := Primrec.ite hmkB (hmk 12)
    (Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const (some (13, some 0)))
      (Primrec.const none))
  exact (Primrec.ite (Primrec.nat_lt.comp hq (Primrec.const 5)) primrec_pcpValCell
    (Primrec.ite (Primrec.eq.comp hq (Primrec.const 5)) h5
      (Primrec.ite (Primrec.eq.comp hq (Primrec.const 6)) h6
        (Primrec.ite (Primrec.eq.comp hq (Primrec.const 7)) h7
          (Primrec.ite (Primrec.eq.comp hq (Primrec.const 8)) h8
            (Primrec.ite (Primrec.eq.comp hq (Primrec.const 9)) h9
              (Primrec.ite (Primrec.eq.comp hq (Primrec.const 10)) h10
                (Primrec.ite (Primrec.eq.comp hq (Primrec.const 11)) h11
                  (Primrec.ite (Primrec.eq.comp hq (Primrec.const 12)) h12
                    (Primrec.const none)))))))))).of_eq fun _ => rfl

/-- 14-state `FinFr1TASS` accepting `# k₁ ⋯ k_ℓ # u # v` (`ℓ ≥ 1`) iff `u = v`. -/
def mEq (n : ℕ) : FinFr1TASS where
  numAlpha := n + 3
  numTape := 2 * (n + 3)
  numStates := 14
  embed := (List.range (n + 3)).map (· + (n + 3))
  start := 0
  accept := [13]
  delta := mkTable 14 (2 * (n + 3)) (fun q x => eqCell n q x)
  acceptEmpty := false

theorem mEq_numAlpha (n : ℕ) : (mEq n).numAlpha = n + 3 := by rfl

theorem primrec_mEq : Primrec mEq := by
  have hA : Primrec (fun n : ℕ => n + 3) := Primrec.nat_add.comp Primrec.id (Primrec.const 3)
  have h2A : Primrec (fun n : ℕ => 2 * (n + 3)) := Primrec.nat_mul.comp (Primrec.const 2) hA
  have hemb : Primrec (fun n : ℕ => (List.range (n + 3)).map (· + (n + 3))) :=
    Primrec.list_map (Primrec.list_range.comp hA)
      (Primrec.nat_add.comp Primrec.snd (hA.comp Primrec.fst))
  have hdel : Primrec (fun n : ℕ => mkTable 14 (2 * (n + 3)) (fun q x => eqCell n q x)) :=
    primrec_mkTable (Primrec.const 14) h2A primrec_eqCell
  exact primrec_finFr1TASS_mk hA h2A (Primrec.const 14) hemb (Primrec.const 0)
    (Primrec.const [13]) hdel (Primrec.const false)

private theorem eqCell_valid {n q x q' : ℕ} {opt : Option ℕ}
    (h : eqCell n q x = some (q', opt)) :
    q' < 14 ∧ ∀ y, opt = some y → y ≤ x := by
  unfold eqCell at h
  dsimp only at h
  by_cases hlt : q < 5
  · simp only [hlt, ↓reduceIte] at h
    have hv := pcpValCell_valid h
    exact ⟨by omega, hv.2⟩
  · simp only [hlt, ↓reduceIte] at h
    by_cases h5 : q = 5
    · simp only [h5, ↓reduceIte] at h
      split_ifs at h <;> (cases h; exact ⟨by omega, fun y hy => by cases hy; omega⟩)
    · simp only [h5, ↓reduceIte] at h
      by_cases h6 : q = 6
      · simp only [h6, ↓reduceIte] at h
        split_ifs at h <;> (cases h; exact ⟨by omega, fun y hy => by cases hy; omega⟩)
      · simp only [h6, ↓reduceIte] at h
        by_cases h7 : q = 7
        · simp only [h7, ↓reduceIte] at h
          split_ifs at h <;> (cases h; exact ⟨by omega, fun y hy => by cases hy; omega⟩)
        · simp only [h7, ↓reduceIte] at h
          by_cases h8 : q = 8
          · simp only [h8, ↓reduceIte] at h
            split_ifs at h <;> (cases h; exact ⟨by omega, fun y hy => by cases hy; omega⟩)
          · simp only [h8, ↓reduceIte] at h
            by_cases h9 : q = 9
            · simp only [h9, ↓reduceIte] at h
              split_ifs at h <;> (cases h; exact ⟨by omega, fun y hy => by cases hy; omega⟩)
            · simp only [h9, ↓reduceIte] at h
              by_cases h10 : q = 10
              · simp only [h10, ↓reduceIte] at h
                split_ifs at h <;> (cases h; exact ⟨by omega, fun y hy => by cases hy; omega⟩)
              · simp only [h10, ↓reduceIte] at h
                by_cases h11 : q = 11
                · simp only [h11, ↓reduceIte] at h
                  split_ifs at h <;> (cases h; exact ⟨by omega, fun y hy => by cases hy; omega⟩)
                · simp only [h11, ↓reduceIte] at h
                  by_cases h12 : q = 12
                  · simp only [h12, ↓reduceIte] at h
                    split_ifs at h <;> (cases h; exact ⟨by omega, fun y hy => by cases hy; omega⟩)
                  · simp only [h12, ↓reduceIte] at h; cases h

private theorem mEq_numStates (n : ℕ) : (mEq n).numStates = 14 := rfl
private theorem mEq_numTape (n : ℕ) : (mEq n).numTape = 2 * (n + 3) := rfl

theorem mEq_wf (n : ℕ) : (mEq n).WellFormed where
  numStates_pos := by rw [mEq_numStates]; omega
  start_lt := by change 0 < 14; omega
  accept_lt q hq := by
    rw [mEq_numStates]
    simp only [mEq, List.mem_singleton] at hq; omega
  embed_len := by simp [mEq]
  embed_nodup := by
    simp only [mEq]
    exact List.Nodup.map (fun _ _ h => by omega) List.nodup_range
  embed_lt x hx := by
    rw [mEq_numTape]
    simp only [mEq, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨a, ha, rfl⟩; omega
  delta_len := mkTable_len _ _ _
  delta_row_len _ hrow := mkTable_row_len _ _ _ hrow
  delta_valid q hq x hx q' opt hlk := by
    rw [mEq_numStates] at hq ⊢
    rw [mEq_numTape] at hx
    rw [FinFr1TASS.lookup_mkTable (M := mEq n) rfl hq hx] at hlk
    exact eqCell_valid hlk

private theorem mEq_hasVal (n : ℕ) : HasPCPValidation n (mEq n) where
  wf := mEq_wf n
  numAlpha_eq := rfl
  numTape_eq := rfl
  numStates_ge := by rw [mEq_numStates]; omega
  start_eq := rfl
  acceptEmpty_eq := rfl
  accept_ge q hq := by simp only [mEq, List.mem_singleton] at hq; omega
  embed_eq := rfl
  lookup_val q hq x hx := by
    rw [FinFr1TASS.lookup_mkTable (M := mEq n) rfl (by omega) hx]
    simp [eqCell, hq]

private def mEqFr (n : ℕ) : Fr1TASS (Fin (n + 3)) (Fin (2 * (n + 3))) (Fin 14) :=
  (mEq n).toFr1TASS (mEq_wf n)

private theorem mEq_loop (n : ℕ) (ks : List (Fin n)) (p u' v' : List Bool) :
    ReachesAccept (mEqFr n)
      ⟨⟨5, by omega⟩,
        ks.map (unmIdxFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
          u'.map (unmBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
          v'.map (unmBitFin n) ++ [mkHashFin n]⟩ ↔ u' = v' := by
  have hnot : ∀ q : Fin 14, q.val < 13 → q ∉ (mEqFr n).accept := by
    intro q hlt hm
    have := (FinFr1TASS.toFr1TASS_mem_accept (mEq_wf n) q).mp hm
    simp only [mEq, List.mem_singleton] at this; omega
  have hlk_eq : ∀ q < 14, ∀ x < 2 * (n + 3), (mEq n).lookup q x = eqCell n q x := fun q hq x hx =>
    FinFr1TASS.lookup_mkTable (M := mEq n) rfl hq hx
  have hskip_idx : ∀ x ∈ ks.map (unmIdxFin n),
      (mEqFr n).delta ⟨5, by omega⟩ x = some (⟨5, by omega⟩, some x) := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨k, _, rfl⟩
    have hlk : (mEq n).lookup 5 (unmIdxFin n k).val = some (5, some (unmIdxFin n k).val) := by
      rw [hlk_eq 5 (by omega) _ (unmIdxFin n k).2]
      unfold eqCell; dsimp only [unmIdxFin]
      have hcond : n + 3 + 3 ≤ n + 3 + 3 + k.val ∧ n + 3 + 3 + k.val < 2 * (n + 3) := by omega
      simp [hcond]
    exact FinFr1TASS.toFr1TASS_delta_write (mEq_wf n) hlk
  have hskip_mk : ∀ (q : ℕ) (hq : q = 6 ∨ q = 9 ∨ q = 10 ∨ q = 12) (hqlt : q < 14)
      (xs : List Bool), ∀ x ∈ xs.map (mkBitFin n),
        (mEqFr n).delta ⟨q, hqlt⟩ x = some (⟨q, hqlt⟩, some x) := by
    intro q hq hqlt xs x hx
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    have hlk : (mEq n).lookup q (mkBitFin n b).val = some (q, some (mkBitFin n b).val) := by
      rw [hlk_eq q hqlt _ (mkBitFin n b).2]
      dsimp only [mkBitFin]
      rcases hq with rfl | rfl | rfl | rfl <;> cases b <;> simp [eqCell]
    exact FinFr1TASS.toFr1TASS_delta_write (mEq_wf n) hlk
  have hskip_unm : ∀ (q : ℕ) (hq : q = 7 ∨ q = 8 ∨ q = 11) (hqlt : q < 14) (xs : List Bool),
      ∀ x ∈ xs.map (unmBitFin n), (mEqFr n).delta ⟨q, hqlt⟩ x = some (⟨q, hqlt⟩, some x) := by
    intro q hq hqlt xs x hx
    rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
    have hlk : (mEq n).lookup q (unmBitFin n b).val = some (q, some (unmBitFin n b).val) := by
      rw [hlk_eq q hqlt _ (unmBitFin n b).2]
      dsimp only [unmBitFin]
      rcases hq with rfl | rfl | rfl <;> cases b <;> simp [eqCell]
    exact FinFr1TASS.toFr1TASS_delta_write (mEq_wf n) hlk
  have hstep_w : ∀ {q q' : Fin 14} {x y : Fin (2 * (n + 3))} {t : List (Fin (2 * (n + 3)))},
      (mEq n).lookup q.val x.val = some (q'.val, some y.val) →
      (mEqFr n).step? ⟨q, x :: t⟩ = some ⟨q', t ++ [y]⟩ := fun {q q' x y t} hlk =>
    step?_write_of_lookup (mEq_wf n) (q := q) (x := x) (t := t) hlk q'.2 y.2
  have hstep_n : ∀ {q : Fin 14} {x : Fin (2 * (n + 3))} {t : List (Fin (2 * (n + 3)))},
      (mEq n).lookup q.val x.val = none → (mEqFr n).step? ⟨q, x :: t⟩ = none :=
    fun hlk => step?_none_of_lookup (mEq_wf n) hlk
  induction u' generalizing p v' with
  | nil =>
    have h1 : ks.map (unmIdxFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
        ([] : List Bool).map (unmBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
        v'.map (unmBitFin n) ++ [mkHashFin n] =
        ks.map (unmIdxFin n) ++ ([unmHashFin n] ++ p.map (mkBitFin n) ++
          [unmHashFin n] ++ p.map (mkBitFin n) ++ v'.map (unmBitFin n) ++ [mkHashFin n]) := by
      simp [List.append_assoc]
    rw [h1, reachesAccept_skip (hnot ⟨5, by omega⟩ (by simp)) hskip_idx]
    have hlk5A : (mEq n).lookup 5 (unmHashFin n).val = some (6, some (unmHashFin n).val) := by
      rw [hlk_eq 5 (by omega) _ (unmHashFin n).2]
      unfold eqCell; dsimp only [unmHashFin]; simp
    have hst5 := hstep_w (q := ⟨5, by omega⟩) (q' := ⟨6, by omega⟩)
      (x := unmHashFin n) (y := unmHashFin n)
      (t := p.map (mkBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
        v'.map (unmBitFin n) ++ [mkHashFin n] ++ ks.map (unmIdxFin n)) hlk5A
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (hnot ⟨5, by omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst5)]
    rw [reachesAccept_skip (hnot ⟨6, by omega⟩ (by simp))
      (hskip_mk 6 (Or.inl rfl) (by omega) p)]
    have hlk6A : (mEq n).lookup 6 (unmHashFin n).val = some (12, some (unmHashFin n).val) := by
      rw [hlk_eq 6 (by omega) _ (unmHashFin n).2]
      unfold eqCell; dsimp only [unmHashFin]
      have hne : n + 3 ≠ 1 ∧ n + 3 ≠ 2 ∧ n + 3 ≠ n + 3 + 1 ∧ n + 3 ≠ n + 3 + 2 := by omega
      simp [hne]
    have hst6 := hstep_w (q := ⟨6, by omega⟩) (q' := ⟨12, by omega⟩)
      (x := unmHashFin n) (y := unmHashFin n)
      (t := p.map (mkBitFin n) ++ v'.map (unmBitFin n) ++ [mkHashFin n] ++
        ks.map (unmIdxFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n)) hlk6A
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (hnot ⟨6, by omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst6)]
    rw [reachesAccept_skip (hnot ⟨12, by omega⟩ (by simp))
      (hskip_mk 12 (Or.inr (Or.inr (Or.inr rfl))) (by omega) p)]
    cases v' with
    | nil =>
      have hlk12 : (mEq n).lookup 12 (mkHashFin n).val = some (13, some (mkHashFin n).val) := by
        rw [hlk_eq 12 (by omega) _ (mkHashFin n).2]
        dsimp only [mkHashFin]; simp [eqCell]
      have hst12 := hstep_w (q := ⟨12, by omega⟩) (q' := ⟨13, by omega⟩)
        (x := mkHashFin n) (y := mkHashFin n)
        (t := ks.map (unmIdxFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
          [unmHashFin n] ++ p.map (mkBitFin n)) hlk12
      simp only [List.map_nil, List.nil_append, List.append_assoc, List.cons_append]
      rw [reachesAccept_step (hnot ⟨12, by omega⟩ (by simp))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst12)]
      exact iff_of_true (reachesAccept_of_mem (by
        change (⟨13, by rw [mEq_numStates]; omega⟩ : Fin (mEq n).numStates) ∈
          ((mEq n).toFr1TASS (mEq_wf n)).accept
        rw [FinFr1TASS.toFr1TASS_mem_accept]; simp [mEq])) trivial
    | cons b v'' =>
      have hlk12 : (mEq n).lookup 12 (unmBitFin n b).val = none := by
        rw [hlk_eq 12 (by omega) _ (unmBitFin n b).2]
        unfold eqCell; dsimp only [unmBitFin]; cases b <;> simp
      have hst12 := hstep_n (q := ⟨12, by omega⟩) (x := unmBitFin n b)
        (t := v''.map (unmBitFin n) ++ [mkHashFin n] ++ ks.map (unmIdxFin n) ++
          [unmHashFin n] ++ p.map (mkBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n)) hlk12
      simp only [List.map_cons, List.cons_append, List.append_assoc, List.nil_append]
      exact iff_of_false (not_reachesAccept_stuck (hnot ⟨12, by omega⟩ (by simp))
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst12))
        (List.cons_ne_nil _ _).symm
  | cons b u'' ih =>
    have h1 : ks.map (unmIdxFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
        (b :: u'').map (unmBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
        v'.map (unmBitFin n) ++ [mkHashFin n] =
        ks.map (unmIdxFin n) ++ ([unmHashFin n] ++ p.map (mkBitFin n) ++
          unmBitFin n b :: (u''.map (unmBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
            v'.map (unmBitFin n) ++ [mkHashFin n])) := by
      simp [List.append_assoc]
    rw [h1, reachesAccept_skip (hnot ⟨5, by omega⟩ (by simp)) hskip_idx]
    have hlk5A : (mEq n).lookup 5 (unmHashFin n).val = some (6, some (unmHashFin n).val) := by
      rw [hlk_eq 5 (by omega) _ (unmHashFin n).2]
      unfold eqCell; dsimp only [unmHashFin]; simp
    have hst5 := hstep_w (q := ⟨5, by omega⟩) (q' := ⟨6, by omega⟩)
      (x := unmHashFin n) (y := unmHashFin n)
      (t := p.map (mkBitFin n) ++ unmBitFin n b :: (u''.map (unmBitFin n) ++ [unmHashFin n] ++
        p.map (mkBitFin n) ++ v'.map (unmBitFin n) ++ [mkHashFin n]) ++ ks.map (unmIdxFin n)) hlk5A
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (hnot ⟨5, by omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst5)]
    rw [reachesAccept_skip (hnot ⟨6, by omega⟩ (by simp)) (hskip_mk 6 (Or.inl rfl) (by omega) p)]
    let q78 : ℕ := if b then 8 else 7
    let q910 : ℕ := if b then 10 else 9
    have hq78_lt : q78 < 14 := by cases b <;> simp [q78]
    have hq910_lt : q910 < 14 := by cases b <;> simp [q910]
    have hlk6b : (mEq n).lookup 6 (unmBitFin n b).val = some (q78, some (mkBitFin n b).val) := by
      rw [hlk_eq 6 (by omega) _ (unmBitFin n b).2]
      unfold eqCell; dsimp only [unmBitFin, mkBitFin]
      cases b <;> simp [q78]
    have hst6 := hstep_w (q := ⟨6, by omega⟩) (q' := ⟨q78, hq78_lt⟩)
      (x := unmBitFin n b) (y := mkBitFin n b)
      (t := u''.map (unmBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++
        v'.map (unmBitFin n) ++ [mkHashFin n] ++ ks.map (unmIdxFin n) ++
        [unmHashFin n] ++ p.map (mkBitFin n)) hlk6b
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (hnot ⟨6, by omega⟩ (by simp))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst6)]
    rw [reachesAccept_skip (hnot ⟨q78, hq78_lt⟩ (by cases b <;> simp [q78]))
      (hskip_unm q78 (by cases b <;> simp [q78]) hq78_lt u'')]
    have hlk78A : (mEq n).lookup q78 (unmHashFin n).val = some (q910, some (unmHashFin n).val) := by
      rw [hlk_eq q78 hq78_lt _ (unmHashFin n).2]
      unfold eqCell; dsimp only [unmHashFin]; cases b <;> simp [q78, q910]
    have hst78 := hstep_w (q := ⟨q78, hq78_lt⟩) (q' := ⟨q910, hq910_lt⟩)
      (x := unmHashFin n) (y := unmHashFin n)
      (t := p.map (mkBitFin n) ++ v'.map (unmBitFin n) ++ [mkHashFin n] ++ ks.map (unmIdxFin n) ++
        [unmHashFin n] ++ p.map (mkBitFin n) ++ [mkBitFin n b] ++ u''.map (unmBitFin n)) hlk78A
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [reachesAccept_step (hnot ⟨q78, hq78_lt⟩ (by cases b <;> simp [q78]))
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst78)]
    rw [reachesAccept_skip (hnot ⟨q910, hq910_lt⟩ (by cases b <;> simp [q910]))
      (hskip_mk q910 (by cases b <;> simp [q910]) hq910_lt p)]
    cases v' with
    | nil =>
      have hlk910 : (mEq n).lookup q910 (mkHashFin n).val = none := by
        rw [hlk_eq q910 hq910_lt _ (mkHashFin n).2]
        unfold eqCell; dsimp only [mkHashFin]; cases b <;> simp [q910]
      have hst910 := hstep_n (q := ⟨q910, hq910_lt⟩) (x := mkHashFin n)
        (t := ks.map (unmIdxFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++ [mkBitFin n b] ++
          u''.map (unmBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n)) hlk910
      simp only [List.map_nil, List.nil_append, List.append_assoc, List.cons_append]
      exact iff_of_false
        (not_reachesAccept_stuck (hnot ⟨q910, hq910_lt⟩ (by cases b <;> simp [q910]))
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst910))
        (List.cons_ne_nil _ _)
    | cons b' v'' =>
      by_cases hbb : b' = b
      · subst hbb
        have hlk910 : (mEq n).lookup q910 (unmBitFin n b').val =
            some (11, some (mkBitFin n b').val) := by
          rw [hlk_eq q910 hq910_lt _ (unmBitFin n b').2]
          unfold eqCell; dsimp only [unmBitFin, mkBitFin]
          cases b' <;> simp [q910]
        have hst910 := hstep_w (q := ⟨q910, hq910_lt⟩) (q' := ⟨11, by omega⟩)
          (x := unmBitFin n b') (y := mkBitFin n b')
          (t := v''.map (unmBitFin n) ++ [mkHashFin n] ++ ks.map (unmIdxFin n) ++
            [unmHashFin n] ++ p.map (mkBitFin n) ++ [mkBitFin n b'] ++ u''.map (unmBitFin n) ++
            [unmHashFin n] ++ p.map (mkBitFin n)) hlk910
        simp only [List.map_cons, List.cons_append, List.append_assoc, List.nil_append]
        rw [reachesAccept_step (hnot ⟨q910, hq910_lt⟩ (by cases b' <;> simp [q910]))
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst910)]
        rw [reachesAccept_skip (hnot ⟨11, by omega⟩ (by simp))
          (hskip_unm 11 (Or.inr (Or.inr rfl)) (by omega) v'')]
        have hlk11 : (mEq n).lookup 11 (mkHashFin n).val = some (5, some (mkHashFin n).val) := by
          rw [hlk_eq 11 (by omega) _ (mkHashFin n).2]
          dsimp only [mkHashFin]; simp [eqCell]
        have hst11 := hstep_w (q := ⟨11, by omega⟩) (q' := ⟨5, by omega⟩)
          (x := mkHashFin n) (y := mkHashFin n)
          (t := ks.map (unmIdxFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++ [mkBitFin n b'] ++
            u''.map (unmBitFin n) ++ [unmHashFin n] ++ p.map (mkBitFin n) ++ [mkBitFin n b'] ++
            v''.map (unmBitFin n)) hlk11
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [reachesAccept_step (hnot ⟨11, by omega⟩ (by simp))
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst11)]
        have hnext := ih (p := p ++ [b']) (v' := v'')
        simp only [List.cons.injEq, true_and]
        have htape : ks.map (unmIdxFin n) ++ unmHashFin n :: (p.map (mkBitFin n) ++
            mkBitFin n b' :: (u''.map (unmBitFin n) ++ unmHashFin n :: (p.map (mkBitFin n) ++
              mkBitFin n b' :: (v''.map (unmBitFin n) ++ [mkHashFin n])))) =
            ks.map (unmIdxFin n) ++ [unmHashFin n] ++ (p ++ [b']).map (mkBitFin n) ++
              u''.map (unmBitFin n) ++ [unmHashFin n] ++ (p ++ [b']).map (mkBitFin n) ++
              v''.map (unmBitFin n) ++ [mkHashFin n] := by
          simp [List.append_assoc]
        simpa only [htape] using hnext
      · have hlk910 : (mEq n).lookup q910 (unmBitFin n b').val = none := by
          rw [hlk_eq q910 hq910_lt _ (unmBitFin n b').2]
          unfold eqCell; dsimp only [unmBitFin]
          cases b <;> cases b' <;> simp_all [q910]
        have hst910 := hstep_n (q := ⟨q910, hq910_lt⟩) (x := unmBitFin n b')
          (t := v''.map (unmBitFin n) ++ [mkHashFin n] ++ ks.map (unmIdxFin n) ++
            [unmHashFin n] ++ p.map (mkBitFin n) ++ [mkBitFin n b] ++ u''.map (unmBitFin n) ++
            [unmHashFin n] ++ p.map (mkBitFin n)) hlk910
        simp only [List.map_cons, List.cons_append, List.append_assoc, List.nil_append]
        exact iff_of_false
          (not_reachesAccept_stuck (hnot ⟨q910, hq910_lt⟩ (by cases b <;> simp [q910]))
            (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hst910))
          (fun heq => hbb (List.cons.inj heq).1.symm)

theorem mEq_lang (n : ℕ) (w : List (Fin (mEq n).numAlpha)) :
    w ∈ (mEq n).lang ↔
      ∃ (ks : List (Fin n)) (u : List Bool), ks ≠ [] ∧
        w.map (Fin.cast (mEq_numAlpha n)) = pcpWord n ks u u := by
  rw [hasPCPVal_lang_iff (mEq_hasVal n) w]
  constructor
  · rintro ⟨ks, u, v, hne, hw, hr⟩
    have hmap : (pcpPostValTape n ks u v).map (Fin.cast (mEq_hasVal n).numTape_eq.symm) =
        pcpPostValTape n ks u v := by
      change (pcpPostValTape n ks u v).map id = _; exact List.map_id _
    rw [hmap] at hr
    have hr' : ReachesAccept (mEqFr n)
        ⟨⟨5, by omega⟩, ks.map (unmIdxFin n) ++ [unmHashFin n] ++
          ([] : List Bool).map (mkBitFin n) ++ u.map (unmBitFin n) ++ [unmHashFin n] ++
          ([] : List Bool).map (mkBitFin n) ++ v.map (unmBitFin n) ++ [mkHashFin n]⟩ := by
      change ReachesAccept (mEqFr n) ⟨⟨5, by omega⟩, pcpPostValTape n ks u v⟩ at hr
      simpa only [pcpPostValTape, List.map_nil, List.append_nil] using hr
    have huv : u = v := (mEq_loop n ks [] u v).mp hr'
    subst huv
    exact ⟨ks, u, hne, hw⟩
  · rintro ⟨ks, u, hne, hw⟩
    refine ⟨ks, u, u, hne, hw, ?_⟩
    have hmap : (pcpPostValTape n ks u u).map (Fin.cast (mEq_hasVal n).numTape_eq.symm) =
        pcpPostValTape n ks u u := by
      change (pcpPostValTape n ks u u).map id = _; exact List.map_id _
    rw [hmap]
    have hok := (mEq_loop n ks [] u u).mpr rfl
    change ReachesAccept (mEqFr n) ⟨⟨5, by omega⟩, pcpPostValTape n ks u u⟩
    simpa only [pcpPostValTape, List.map_nil, List.append_nil] using hok

end Papers.arxiv_2309_02753
