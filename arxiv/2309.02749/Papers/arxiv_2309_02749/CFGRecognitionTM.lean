module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.CFGRecognitionEngine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearCodecPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 8b): Linear-Time Multi-Tape Turing Machine Complexity of Level Operations

Multi-tape Turing machine complexity bounds for the level-vector operations of
`CFGRecognitionEngine.lean`, built directly on `CslibFrontier`'s `Transducer`, `ZipTransducer`,
`ComputableInDegree`, `ComputableInO`, and `ComputableTidilyInTimeAndSpace.streamFold_sum` /
`streamFold_pair_sum`.

## Main definitions

* `Papers.arxiv_2309_02749.unframeReader`: two-state `InputReader` decoding one framed bitstring.

## Main results

* `paramBlockMap_computableInDegree`, `blockMap_computableInDegree`: linear-time block mapping
  via bit-duplication and a single finite-state transducer.
* `orBits_computableInDegree`: linear-time bitwise OR via a one-state `ZipTransducer`.
* `readLevels_computableInO`, `pushCloseLevels_computableInO`, `stepLevels_computableInO`:
  each level-table transition runs in `O(|encLevelTable p S|)` time and space.
* `initLevels_computableInO`: building the initial `(k + 2)`-level table from binary `k` runs in
  `O(p ^ k)` time and space.
* `acceptsLevelTable_computableInO`: reading out bit `0` of level `0` runs in linear time and zero
  space.
-/

public section

namespace Papers.arxiv_2309_02749

open Turing Turing.MultiTapeTM

/-! ### Section 1: Bit-duplication and fixed-width parameterized `blockMap` -/

section BlockMapTM

private def dupBit (l : List Bool) : List Bool :=
  l.flatMap fun b ↦ [b, b]

private def dupBitT : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), [b, b])
  final _ := []
  length_step_le _ _ := le_rfl
  length_final_le _ := Nat.zero_le _

private lemma run_dupBitT (l : List Bool) : dupBitT.run () l = dupBit l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [Transducer.run_cons]
    change [b, b] ++ dupBitT.run () l = [b, b] ++ dupBit l
    rw [ih]

private theorem dupBit_computableInDegree : ComputableInDegree dupBit encBits encBits 1 1 :=
  ComputableInDegree.of_transducer dupBitT fun l ↦ (run_dupBitT l).symm

private def dupPow (r : ℕ) (l : List Bool) : List Bool :=
  dupBit^[r] l

private lemma dupPow_eq_flatMap (r : ℕ) (l : List Bool) :
    dupPow r l = l.flatMap (List.replicate (2 ^ r)) := by
  induction r generalizing l with
  | zero =>
    rw [dupPow, Function.iterate_zero, id_eq, pow_zero]
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.flatMap_cons, List.replicate_one, List.singleton_append, ← ih]
  | succ r ih =>
    rw [dupPow, Function.iterate_succ_apply, ← dupPow, ih]
    induction l with
    | nil => rfl
    | cons b l ihl =>
      rw [show dupBit (b :: l) = [b, b] ++ dupBit l from rfl, List.flatMap_append, ihl,
        pow_succ, mul_two]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate_add]

private theorem dupPow_computableInDegree (r : ℕ) :
    ComputableInDegree (dupPow r) encBits encBits 1 1 := by
  induction r with
  | zero => exact ComputableInDegree.of_eq fun _ ↦ rfl
  | succ r ih =>
    have hcomp := (dupBit_computableInDegree.comp ih).mono (d' := 1) (e' := 1)
    exact hcomp.of_enc_eq fun l ↦ by simp [dupPow, Function.iterate_succ_apply']

private inductive ParamBlockState (P : Type) (b m r : ℕ) where
  | readMark (i : Fin b) (bits : Fin b → Bool)
  | readBit (i : Fin b) (bits : Fin b → Bool)
  | readEnd (bits : Fin b → Bool)
  | run (a? : Option P) (i : Fin m) (j : Fin (2 ^ r)) (buf : Fin m → Bool)

private def ParamBlockState.toSum {P : Type} {b m r : ℕ} :
    ParamBlockState P b m r →
      (Fin b × (Fin b → Bool)) ⊕ (Fin b × (Fin b → Bool)) ⊕
        (Fin b → Bool) ⊕ (Option P × Fin m × Fin (2 ^ r) × (Fin m → Bool))
  | .readMark i bits => .inl (i, bits)
  | .readBit i bits => .inr (.inl (i, bits))
  | .readEnd bits => .inr (.inr (.inl bits))
  | .run a? i j buf => .inr (.inr (.inr (a?, i, j, buf)))

private instance instFiniteParamBlockState {P : Type} [Finite P] {b m r : ℕ} :
    Finite (ParamBlockState P b m r) :=
  Finite.of_injective ParamBlockState.toSum fun s₁ s₂ h ↦ by
    cases s₁ <;> cases s₂ <;> simp_all [ParamBlockState.toSum]

private noncomputable def decodeParam {P : Type} (encP : P ↪ List Bool) {b : ℕ}
    (bits : Fin b → Bool) : Option P := by
  classical
  exact if h : ∃ a : P, encP a = List.ofFn bits then some h.choose else none

private lemma decodeParam_of_eq {P : Type} (encP : P ↪ List Bool) {b : ℕ} (a : P)
    (bits : Fin b → Bool) (h : encP a = List.ofFn bits) :
    decodeParam encP bits = some a := by
  classical
  have hex : ∃ x : P, encP x = List.ofFn bits := ⟨a, h⟩
  simp only [decodeParam, hex, ↓reduceDIte]
  congr 1
  exact encP.injective (hex.choose_spec.trans h.symm)

private noncomputable def paramBlockT {P : Type} (encP : P ↪ List Bool) (b m n : ℕ)
    (hm : 0 < m) (f : P → (Fin m → Bool) → (Fin n → Bool)) :
    Transducer Bool (ParamBlockState P b m n) where
  q₀ := if hb : 0 < b then .readMark ⟨0, hb⟩ (fun _ ↦ false) else .readEnd (fun _ ↦ false)
  step st bit :=
    match st with
    | .readMark i bits => (.readBit i bits, [])
    | .readBit i bits =>
      let bits' := Function.update bits i bit
      if hi : i.val + 1 < b then (.readMark ⟨i.val + 1, hi⟩ bits', [])
      else (.readEnd bits', [])
    | .readEnd bits =>
      (.run (decodeParam encP bits) ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false), [])
    | .run a? i j buf =>
      let buf' := if j.val = 0 then Function.update buf i bit else buf
      let out :=
        match a? with
        | some a =>
          if i.val + 1 = m then
            if hj : j.val < n then [f a buf' ⟨j.val, hj⟩] else []
          else []
        | none => []
      let nextSt :=
        if hj1 : j.val + 1 < 2 ^ n then .run a? i ⟨j.val + 1, hj1⟩ buf'
        else if hi1 : i.val + 1 < m then .run a? ⟨i.val + 1, hi1⟩ ⟨0, Nat.two_pow_pos n⟩ buf'
        else .run a? ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false)
      (nextSt, out)
  final _ := []
  length_step_le st bit := by
    cases st with
    | readMark _ _ => simp
    | readBit i _ => dsimp only; split_ifs <;> simp
    | readEnd _ => simp
    | run a? i j _ =>
      cases a? with
      | none => simp
      | some a => dsimp only; split_ifs <;> simp
  length_final_le _ := Nat.zero_le _

private lemma paramBlockT_run_phase1 {P : Type} (encP : P ↪ List Bool) (b m n : ℕ)
    (hm : 0 < m) (f : P → (Fin m → Bool) → (Fin n → Bool)) (a : P)
    (hb : (encP a).length = b) (rest : List Bool) :
    ∀ (k : ℕ), k ≤ b → ∀ (bits : Fin b → Bool),
      (∀ (idx : Fin b), idx.val < k → bits idx = (encP a)[idx.val]'(by omega)) →
      (paramBlockT encP b m n hm f).run
        (if hlt : k < b then .readMark ⟨k, hlt⟩ bits else .readEnd bits)
        (frame ((encP a).drop k) ++ rest) =
      (paramBlockT encP b m n hm f).run
        (.run (some a) ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false)) rest := by
  intro k hk bits hbits
  obtain ⟨d, hd⟩ : ∃ d, b - k = d := ⟨_, rfl⟩
  induction d generalizing k bits with
  | zero =>
    have hkb : k = b := by omega
    have hnotlt : ¬ k < b := by omega
    have hdrop : (encP a).drop k = [] := List.drop_eq_nil_of_le (by omega)
    have hof : encP a = List.ofFn bits := by
      apply List.ext_getElem
      · simp [hb]
      · intro i hi₁ hi₂
        rw [List.getElem_ofFn, hbits ⟨i, by omega⟩ (by omega)]
    simp only [hnotlt, ↓reduceDIte]
    rw [hdrop, frame_nil, List.singleton_append, Transducer.run_cons]
    change [] ++ (paramBlockT encP b m n hm f).run
      (.run (decodeParam encP bits) ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false)) rest = _
    rw [List.nil_append, decodeParam_of_eq encP a bits hof]
  | succ d ih =>
    have hlt : k < b := by omega
    have hdrop : (encP a).drop k = (encP a)[k]'(by omega) :: (encP a).drop (k + 1) :=
      List.drop_eq_getElem_cons (by omega)
    simp only [hlt, ↓reduceDIte]
    rw [hdrop, frame_cons, List.cons_append, List.cons_append,
      Transducer.run_cons, Transducer.run_cons]
    set bits' := Function.update bits ⟨k, hlt⟩ ((encP a)[k]'(by omega))
    have hstep2 : (paramBlockT encP b m n hm f).step (.readBit ⟨k, hlt⟩ bits)
        ((encP a)[k]'(by omega)) =
        (if hi : k + 1 < b then .readMark ⟨k + 1, hi⟩ bits' else .readEnd bits', []) := by
      by_cases hi : k + 1 < b <;> simp [paramBlockT, hi, bits']
    have hstep1 : (paramBlockT encP b m n hm f).step (.readMark ⟨k, hlt⟩ bits) true =
        (.readBit ⟨k, hlt⟩ bits, []) := rfl
    rw [hstep1, List.nil_append, hstep2, List.nil_append]
    have hbits' : ∀ (idx : Fin b), idx.val < k + 1 → bits' idx = (encP a)[idx.val]'(by omega) := by
      intro idx hidx
      by_cases heq : idx = ⟨k, hlt⟩
      · subst heq; simp [bits']
      · have hne : idx.val ≠ k := fun h ↦ heq (Fin.ext h)
        simp only [bits', Function.update_of_ne heq]
        exact hbits idx (by omega)
    exact ih (k + 1) (by omega) bits' hbits' (by omega)

private lemma paramBlockT_run_replicate {P : Type} (encP : P ↪ List Bool) (b m n : ℕ)
    (hm : 0 < m) (f : P → (Fin m → Bool) → (Fin n → Bool)) (a : P)
    (i : Fin m) (bit : Bool) (rest : List Bool) :
    ∀ (t : ℕ) (ht : t < 2 ^ n) (buf : Fin m → Bool),
      (0 < t → buf i = bit) →
      (paramBlockT encP b m n hm f).run
        (.run (some a) i ⟨t, ht⟩ buf) (List.replicate (2 ^ n - t) bit ++ rest) =
      (if i.val + 1 = m then (List.ofFn (f a (Function.update buf i bit))).drop t else []) ++
      (paramBlockT encP b m n hm f).run
        (if hi1 : i.val + 1 < m then
          .run (some a) ⟨i.val + 1, hi1⟩ ⟨0, Nat.two_pow_pos n⟩ (Function.update buf i bit)
         else .run (some a) ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false)) rest := by
  intro t ht buf hbuf
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ n - t = d := ⟨_, rfl⟩
  induction d generalizing t buf with
  | zero => omega
  | succ d ih =>
    have hbuf_eq : (if t = 0 then Function.update buf i bit else buf) =
        Function.update buf i bit := by
      by_cases ht0 : t = 0
      · simp [ht0]
      · simp only [ht0, ↓reduceIte]
        funext idx
        by_cases heq : idx = i
        · subst heq; simp [hbuf (by omega)]
        · simp [Function.update_of_ne heq]
    rw [hd, List.replicate_succ, List.cons_append, Transducer.run_cons]
    let out : List Bool :=
      if i.val + 1 = m then
        if hj : t < n then [f a (Function.update buf i bit) ⟨t, hj⟩] else []
      else []
    let nxt : ParamBlockState P b m n :=
      if hj1 : t + 1 < 2 ^ n then .run (some a) i ⟨t + 1, hj1⟩ (Function.update buf i bit)
      else if hi1 : i.val + 1 < m then
        .run (some a) ⟨i.val + 1, hi1⟩ ⟨0, Nat.two_pow_pos n⟩ (Function.update buf i bit)
      else .run (some a) ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false)
    have hstep : (paramBlockT encP b m n hm f).step (.run (some a) i ⟨t, ht⟩ buf) bit =
        (nxt, out) := by
      simp only [paramBlockT, hbuf_eq, nxt, out]
    rw [hstep]
    by_cases ht1 : t + 1 < 2 ^ n
    · have hnxt : nxt = .run (some a) i ⟨t + 1, ht1⟩ (Function.update buf i bit) := by
        simp only [nxt, ht1, ↓reduceDIte]
      rw [hnxt]
      have ih' := ih (t + 1) ht1 (Function.update buf i bit) (fun _ ↦ by simp) (by omega)
      rw [show 2 ^ n - (t + 1) = d by omega, Function.update_idem] at ih'
      rw [ih', ← List.append_assoc]
      congr 1
      dsimp only [out]
      by_cases him : i.val + 1 = m
      · simp only [him, ↓reduceIte]
        by_cases htn : t < n
        · simp only [htn, ↓reduceDIte]
          have hdrop := List.drop_eq_getElem_cons (l := List.ofFn (f a (Function.update buf i bit)))
            (i := t) (by simp [htn])
          rw [hdrop, List.getElem_ofFn, List.singleton_append]
        · simp only [htn, ↓reduceDIte, List.nil_append]
          rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
      · simp [him]
    · have hd0 : d = 0 := by omega
      subst hd0
      have htn_ge : ¬ t < n := by
        have hlt2 : n < 2 ^ n := Nat.lt_two_pow_self
        omega
      have hout : out = [] := by simp only [out, htn_ge, ↓reduceDIte, ite_self]
      have hnxt : nxt =
          if hi1 : i.val + 1 < m then
            .run (some a) ⟨i.val + 1, hi1⟩ ⟨0, Nat.two_pow_pos n⟩ (Function.update buf i bit)
          else .run (some a) ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false) := by
        simp only [nxt, ht1, ↓reduceDIte]
      rw [hout, hnxt, List.replicate_zero, List.nil_append, List.nil_append]
      by_cases him : i.val + 1 = m
      · have hdrop : (List.ofFn (f a (Function.update buf i bit))).drop t = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        simp only [him, ↓reduceIte, hdrop, List.nil_append]
      · simp only [him, ↓reduceIte, List.nil_append]

private lemma paramBlockT_run_chunk {P : Type} (encP : P ↪ List Bool) (b m n : ℕ)
    (hm : 0 < m) (f : P → (Fin m → Bool) → (Fin n → Bool)) (a : P)
    (u rest : List Bool) :
    ∀ (k : ℕ) (hklt : k < m) (hk : k + u.length ≤ m) (buf : Fin m → Bool),
      (paramBlockT encP b m n hm f).run
        (.run (some a) ⟨k, hklt⟩ ⟨0, Nat.two_pow_pos n⟩ buf)
        (u.flatMap (List.replicate (2 ^ n)) ++ rest) =
      if heq : k + u.length = m then
        let bufFinal : Fin m → Bool := fun j ↦
          if hjk : j.val < k then buf j else u[j.val - k]'(by omega)
        List.ofFn (f a bufFinal) ++
          (paramBlockT encP b m n hm f).run
            (.run (some a) ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false)) rest
      else
        (paramBlockT encP b m n hm f).run
          (.run (some a) ⟨k + u.length, by omega⟩ ⟨0, Nat.two_pow_pos n⟩
            (fun j ↦ if _hjk : j.val < k then buf j
              else if hju : j.val - k < u.length then u[j.val - k]'hju else buf j)) rest := by
  induction u with
  | nil =>
    intro k hklt hk buf
    simp only [List.flatMap_nil, List.nil_append, List.length_nil, add_zero]
    have hne : ¬ k = m := Nat.ne_of_lt hklt
    simp only [hne, ↓reduceDIte]
    congr 2
    funext j
    split_ifs <;> first | rfl | omega
  | cons bit u' ih =>
    intro k hklt hk buf
    simp only [List.flatMap_cons, List.append_assoc]
    have hrep := paramBlockT_run_replicate encP b m n hm f a ⟨k, hklt⟩ bit
      (u'.flatMap (List.replicate (2 ^ n)) ++ rest) 0 (Nat.two_pow_pos n) buf (by omega)
    simp only [Nat.sub_zero, List.drop_zero] at hrep
    rw [hrep]
    by_cases hkm : k + 1 = m
    · have hu'nil : u' = [] := by
        cases u' with
        | nil => rfl
        | cons _ _ => simp at hk; omega
      subst hu'nil
      have hnotlt : ¬ k + 1 < m := by omega
      simp only [hnotlt, ↓reduceDIte]
      simp only [hkm, ↓reduceIte, List.length_singleton, List.flatMap_nil, List.nil_append]
      apply congrArg (· ++ _)
      apply congrArg List.ofFn
      apply congrArg (f a)
      funext j
      by_cases hjk : j.val < k
      · have hjne : j ≠ ⟨k, hklt⟩ := fun h ↦ by simp [h] at hjk
        simp [hjk, Function.update_of_ne hjne]
      · have hjeq : j = ⟨k, hklt⟩ := Fin.ext (show j.val = k by have := j.isLt; omega)
        rw [hjeq]
        simp
    · have hklt1 : k + 1 < m := by omega
      simp only [hkm, ↓reduceIte, hklt1, ↓reduceDIte, List.nil_append]
      have ih' := ih (k + 1) hklt1 (by simp at hk; omega) (Function.update buf ⟨k, hklt⟩ bit)
      rw [ih']
      by_cases htot : k + (bit :: u').length = m
      · have htot' : k + 1 + u'.length = m := by simp at htot; omega
        simp only [htot, htot', ↓reduceDIte]
        apply congrArg (· ++ _)
        apply congrArg List.ofFn
        apply congrArg (f a)
        funext j
        by_cases hjk : j.val < k
        · have hj1 : j.val < k + 1 := by omega
          have hjne : j ≠ ⟨k, hklt⟩ := fun h ↦ by simp [h] at hjk
          simp [hjk, hj1, Function.update_of_ne hjne]
        · by_cases hjeq : j.val = k
          · rw [show j = ⟨k, hklt⟩ from Fin.ext hjeq]
            simp
          · have hj1 : ¬ j.val < k + 1 := by omega
            simp only [hjk, hj1, ↓reduceDIte]
            have hidx : j.val - k = (j.val - (k + 1)) + 1 := by omega
            simp [hidx]
      · have htot' : ¬ k + 1 + u'.length = m := by simp at htot; omega
        simp only [htot, htot', ↓reduceDIte]
        congr 2
        · exact Fin.ext (by simp; omega)
        · funext j
          by_cases hjk : j.val < k
          · have hj1 : j.val < k + 1 := by omega
            have hjne : j ≠ ⟨k, hklt⟩ := fun h ↦ by simp [h] at hjk
            simp [hjk, hj1, Function.update_of_ne hjne]
          · by_cases hjeq : j.val = k
            · rw [show j = ⟨k, hklt⟩ from Fin.ext hjeq]
              simp
            · have hj1 : ¬ j.val < k + 1 := by omega
              simp only [hjk, hj1, ↓reduceDIte]
              by_cases hju : j.val - (k + 1) < u'.length
              · have hju' : j.val - k < (bit :: u').length := by simp; omega
                simp only [hju, hju', ↓reduceDIte]
                have hidx : j.val - k = (j.val - (k + 1)) + 1 := by omega
                simp [hidx]
              · have hju' : ¬ j.val - k < (bit :: u').length := by simp; omega
                have hjne : j ≠ ⟨k, hklt⟩ := fun h ↦ hjeq (by simp [h])
                simp only [hju, hju', ↓reduceDIte, Function.update_of_ne hjne]

private lemma paramBlockT_run_phase2 {P : Type} (encP : P ↪ List Bool) (b m n : ℕ)
    (hm : 0 < m) (f : P → (Fin m → Bool) → (Fin n → Bool)) (a : P) (L : List Bool) :
    (paramBlockT encP b m n hm f).run
      (.run (some a) ⟨0, hm⟩ ⟨0, Nat.two_pow_pos n⟩ (fun _ ↦ false)) (dupPow n L) =
      blockMap m n (f a) L := by
  rw [dupPow_eq_flatMap]
  obtain ⟨N, hN⟩ : ∃ N, L.length = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing L with
  | _ N ih =>
    by_cases hlen : m ≤ L.length
    · have htake : (L.take m).length = m := by simp [hlen]
      have hsplit : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
      rw [hsplit, List.flatMap_append,
        paramBlockT_run_chunk encP b m n hm f a (L.take m)
          ((L.drop m).flatMap (List.replicate (2 ^ n))) 0 hm (by omega) (fun _ ↦ false)]
      simp only [zero_add, htake, ↓reduceDIte, Nat.not_lt_zero, Nat.sub_zero]
      rw [blockMap_append_eq hm (f a) _ _ htake]
      congr 1
      exact ih (L.drop m).length (by simp [List.length_drop]; omega) (L.drop m) rfl
    · have hlt : L.length < m := Nat.lt_of_not_ge hlen
      rw [blockMap_eq_nil_of_lt (f a) hlt]
      have hch := paramBlockT_run_chunk encP b m n hm f a L [] 0 hm (by omega) (fun _ ↦ false)
      simp only [List.append_nil, zero_add, Nat.ne_of_lt hlt, ↓reduceDIte] at hch
      rw [hch, Transducer.run_nil]
      rfl

/-- Parameterized `blockMap` is computable in degree `(1, 1)` (linear time and space) for any
finite parameter type `P` with fixed-width binary encoding `encP`. -/
theorem paramBlockMap_computableInDegree {P : Type} [Finite P] (encP : P ↪ List Bool) (b : ℕ)
    (hb : ∀ a, (encP a).length = b) (m n : ℕ) (hm : 0 < m)
    (f : P → (Fin m → Bool) → (Fin n → Bool)) :
    ComputableInDegree (fun q : P × List Bool ↦ blockMap m n (f q.1) q.2)
      (encPair encP encBits) encBits 1 1 := by
  have hpad : ComputableInDegree (fun q : P × List Bool ↦ (q.1, dupPow n q.2))
      (encPair encP encBits) (encPair encP encBits) 1 1 :=
    (ComputableInDegree.fst encP encBits).prod
      ((dupPow_computableInDegree n).comp (ComputableInDegree.snd encP encBits))
  have hrun : ComputableInDegree
      (fun q : P × List Bool ↦ (paramBlockT encP b m n hm f).run
        (paramBlockT encP b m n hm f).q₀ (encPair encP encBits q))
      (encPair encP encBits) encBits 1 1 :=
    ComputableInDegree.of_transducer (paramBlockT encP b m n hm f) fun _ ↦ rfl
  have hcomp := (hrun.comp hpad).mono (d' := 1) (e' := 1)
  refine hcomp.of_enc_eq fun q ↦ ?_
  simp only [Function.comp_apply, encBits_apply, encPair_apply]
  have hph1 := paramBlockT_run_phase1 encP b m n hm f q.1 (hb q.1) (dupPow n q.2) 0
    (Nat.zero_le b) (fun _ ↦ false) (by intro idx hidx; omega)
  rw [List.drop_zero] at hph1
  have hq0 : (paramBlockT encP b m n hm f).q₀ =
      if hlt : 0 < b then .readMark ⟨0, hlt⟩ (fun _ ↦ false) else .readEnd (fun _ ↦ false) := rfl
  rw [hq0, hph1, paramBlockT_run_phase2]

/-- Unparameterized `blockMap` is computable in degree `(1, 1)` (linear time and space). -/
theorem blockMap_computableInDegree (m n : ℕ) (hm : 0 < m)
    (f : (Fin m → Bool) → (Fin n → Bool)) :
    ComputableInDegree (blockMap m n f) encBits encBits 1 1 := by
  let encUnit : Unit ↪ List Bool := ⟨fun _ ↦ [], fun _ _ _ ↦ rfl⟩
  have hparam := paramBlockMap_computableInDegree encUnit 0 (fun _ ↦ rfl) m n hm (fun _ ↦ f)
  have hpair : ComputableInDegree (fun L : List Bool ↦ ((), L)) encBits
      (encPair encUnit encBits) 1 1 :=
    (ComputableInDegree.const ()).prod ComputableInDegree.id'
  exact (hparam.comp hpair).mono

end BlockMapTM

/-! ### Section 2: Linear-time `orBits` and `unframeReader` -/

section OrBitsAndReader

private def orZipT : ZipTransducer Unit where
  q₀ := ()
  step _ xy := ((), [xy.1.getD false || xy.2.getD false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

private lemma run_orZipT (u v : List Bool) : orZipT.run () u v = orBits u v := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => rw [ZipTransducer.run_nil_nil, orBits_nil_left]; rfl
    | cons b v ih =>
      rw [ZipTransducer.run_nil_cons, orBits_nil_left]
      change [false || b] ++ orZipT.run () [] v = b :: v
      rw [Bool.false_or, List.singleton_append, ih, orBits_nil_left]
  | cons a u ih =>
    cases v with
    | nil =>
      rw [ZipTransducer.run_cons_nil, orBits_nil_right]
      change [a || false] ++ orZipT.run () u [] = a :: u
      rw [Bool.or_false, List.singleton_append, ih [], orBits_nil_right]
    | cons b v =>
      rw [ZipTransducer.run_cons_cons, orBits_cons_cons]
      change [a || b] ++ orZipT.run () u v = (a || b) :: orBits u v
      rw [List.singleton_append, ih v]

/-- Bitwise OR on pairs of bitstrings is computable in degree `(1, 1)`. -/
theorem orBits_computableInDegree :
    ComputableInDegree (fun p : List Bool × List Bool ↦ orBits p.1 p.2)
      (encPair encBits encBits) encBits 1 1 :=
  orZipT.computableInDegree fun p ↦ (run_orZipT p.1 p.2).symm

/-- Two-state `InputReader` that reads one framed word `frame w` and outputs `w`. -/
def unframeReader : InputReader Bool Bool where
  q₀ := false
  step
    | false, true => (some true, none)
    | false, false => (none, none)
    | true, b => (some false, some b)

/-- `unframeReader` decodes `frame w` from `frame w ++ rest` in `(frame w).length` steps. -/
theorem read_unframeReader (w rest : List Bool) :
    unframeReader.read unframeReader.q₀ (frame w ++ rest) = (w, (frame w).length) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [frame_cons, List.cons_append, List.cons_append,
      unframeReader.read_cons_of_some (q' := true) _ rfl,
      unframeReader.read_cons_of_some (q' := false) _ rfl]
    change ([] ++ ([b] ++ (unframeReader.read unframeReader.q₀ (frame w ++ rest)).1),
      (unframeReader.read unframeReader.q₀ (frame w ++ rest)).2 + 1 + 1) = _
    rw [ih]
    simp [Nat.add_assoc]

end OrBitsAndReader

/-! ### Section 3: Linear-time `readLevels`, `pushCloseLevels`, `stepLevels`, and `initLevels` -/

section LevelComplexity

variable {T : Type} [DecidableEq T] (G : ContextFreeGrammar T)
  {p : ℕ} (eNT : G.NT ≃ Fin p) [DecidableEq G.NT]

private theorem levelNeutral_computableInDegree [Fintype T] (hp : 2 ≤ p) :
    ComputableInDegree (fun q : T × List Bool ↦ levelNeutral G eNT q.1 q.2)
      (encPair (fixedWordTok T) encBits) encBits 1 1 :=
  paramBlockMap_computableInDegree (fixedWordTok T) (fixedWordWidth T)
    (length_fixedWordTok T) p p (by omega) (neutralBlock G eNT)

private theorem levelPop_computableInDegree [Fintype T] (hp : 2 ≤ p) :
    ComputableInDegree (fun q : T × List Bool ↦ levelPop G eNT q.1 q.2)
      (encPair (fixedWordTok T) encBits) encBits 1 1 :=
  paramBlockMap_computableInDegree (fixedWordTok T) (fixedWordWidth T)
    (length_fixedWordTok T) p 1 (by omega) (popBlock G eNT)

private theorem levelPush_computableInDegree (hp : 2 ≤ p) :
    ComputableInDegree (levelPush G eNT hp) encBits encBits 1 1 :=
  blockMap_computableInDegree p (p * p) (by omega) (pushBlock G eNT (by omega))

private lemma streamEmit_readLevels (a : T) (prev : Option (List Bool)) (S : List (List Bool)) :
    let next : (T × Option (List Bool)) × List Bool → T × Option (List Bool) :=
      fun x ↦ (x.1.1, some (levelNeutral G eNT x.1.1 x.2))
    let emit : (T × Option (List Bool)) × List Bool → List Bool :=
      fun x ↦ if x.1.2.isNone then [] else frame (orBits (x.1.2.getD []) (levelPop G eNT x.1.1 x.2))
    let finish : T × Option (List Bool) → List Bool :=
      fun s ↦ if s.2.isNone then [] else frame (s.2.getD [])
    streamEmit next emit (a, prev) S ++
        finish (streamState (a, prev) next S S.length) =
      encList encBits (readLevelsAux G eNT a prev S) := by
  intro next emit finish
  induction S generalizing prev with
  | nil =>
    cases prev with
    | none => simp [streamEmit, streamState, finish]
    | some p0 => simp [streamEmit, streamState, finish]
  | cons L rest ih =>
    have hst : streamState (a, prev) next (L :: rest) (L :: rest).length =
        streamState (a, some (levelNeutral G eNT a L)) next rest rest.length := by
      simp [streamState, next]
    rw [hst, streamEmit, List.append_assoc, ih (some (levelNeutral G eNT a L))]
    cases prev with
    | none => simp [emit]
    | some p0 => simp [emit]

private lemma streamState_readLevels (a : T) (S : List (List Bool)) (j : ℕ) (hj : j ≤ S.length) :
    let next : (T × Option (List Bool)) × List Bool → T × Option (List Bool) :=
      fun x ↦ (x.1.1, some (levelNeutral G eNT x.1.1 x.2))
    streamState (a, (none : Option (List Bool))) next S j =
      if hj0 : j = 0 then (a, none)
      else (a, some (levelNeutral G eNT a (S[j - 1]'(by omega)))) := by
  intro next
  induction j with
  | zero => simp [streamState]
  | succ j ih =>
    rw [streamState_succ _ _ _ (by omega)]
    have h1 := ih (by omega)
    simp only [next, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    have hfst : (streamState (a, (none : Option (List Bool))) next S j).1 = a := by
      rw [h1]; split_ifs <;> rfl
    rw [hfst]

/-- Reading a terminal symbol `a` across a `LevelTable p` is computable in time and space
`O(|encLevelTable p S|)`. -/
theorem readLevels_computableInO [Fintype T] (hp : 2 ≤ p) :
    ComputableInO (fun q : LevelTable p × T ↦ readLevels G eNT hp q.2 q.1)
      (encPair (encLevelTable p) (fixedWordTok T)) (encLevelTable p)
      (fun q ↦ (encLevelTable p q.1).length) (fun q ↦ (encLevelTable p q.1).length) := by
  let encS : T × Option (List Bool) ↪ List Bool := encPair (fixedWordTok T) (encOption encBits)
  let next : (T × Option (List Bool)) × List Bool → T × Option (List Bool) :=
    fun x ↦ (x.1.1, some (levelNeutral G eNT x.1.1 x.2))
  let emit : (T × Option (List Bool)) × List Bool → List Bool :=
    fun x ↦ if x.1.2.isNone then [] else frame (orBits (x.1.2.getD []) (levelPop G eNT x.1.1 x.2))
  let finish : T × Option (List Bool) → List Bool :=
    fun s ↦ if s.2.isNone then [] else frame (s.2.getD [])
  have hfstS := ComputableInDegree.fst encS encBits
  have hsndS := ComputableInDegree.snd encS encBits
  have hchar : ComputableInDegree (fun x : (T × Option (List Bool)) × List Bool ↦ x.1.1)
      (encPair encS encBits) (fixedWordTok T) 1 1 :=
    ((ComputableInDegree.fst (fixedWordTok T) (encOption encBits)).comp hfstS).mono
  have hopt : ComputableInDegree
      (fun x : (T × Option (List Bool)) × List Bool ↦ x.1.2)
      (encPair encS encBits) (encOption encBits) 1 1 :=
    ((ComputableInDegree.snd (fixedWordTok T) (encOption encBits)).comp hfstS).mono
  have hnextDeg : ComputableInDegree next (encPair encS encBits) encS 1 1 := by
    have hneu := ((levelNeutral_computableInDegree G eNT hp).comp (hchar.prod hsndS)).mono
      (d' := 1) (e' := 1)
    have hsome :=
      ((OptionEncoding.some (enc₁ := encBits) (enc := encOption encBits)).comp hneu).mono
      (d' := 1) (e' := 1)
    exact hchar.prod hsome
  have hnextO := hnextDeg.inO_one
  have hisNoneOpt : ComputableInDegree (fun o : Option (List Bool) ↦ o.isNone)
      (encOption encBits) encBool 1 1 :=
    ComputableInDegree.of_isEmpty fun o ↦ by cases o <;> rfl
  have hgetDOpt : ComputableInDegree (fun o : Option (List Bool) ↦ o.getD [])
      (encOption encBits) encBits 1 1 :=
    OptionEncoding.getD []
  have hframeBits : ComputableInDegree frame encBits encBits 1 1 :=
    ComputableInDegree.of_frame fun _ ↦ rfl
  have hemitO : ComputableInO emit (encPair encS encBits) encBits
      (fun x ↦ (encPair encS encBits x).length) (fun x ↦ (encPair encS encBits x).length) := by
    have hcond := (hisNoneOpt.comp hopt).mono (d' := 1) (e' := 1) |>.inO_one
    have hpop := ((levelPop_computableInDegree G eNT hp).comp (hchar.prod hsndS)).mono
      (d' := 1) (e' := 1)
    have hprev := (hgetDOpt.comp hopt).mono (d' := 1) (e' := 1)
    have hor := (orBits_computableInDegree.comp (hprev.prod hpop)).mono (d' := 1) (e' := 1)
    have hfr := (hframeBits.comp hor).mono (d' := 1) (e' := 1) |>.inO_one
    have hnil : ComputableInO (fun _ : (T × Option (List Bool)) × List Bool ↦ ([] : List Bool))
        (encPair encS encBits) encBits
        (fun x ↦ (encPair encS encBits x).length) (fun x ↦ (encPair encS encBits x).length) :=
      ComputableInO.const []
    exact (hcond.ite hnil hfr).mono 2
      (fun x ↦ by split_ifs <;> omega) (fun x ↦ by split_ifs <;> omega)
  have hfinO : ComputableInO finish encS encBits
      (fun s ↦ (encS s).length) (fun s ↦ (encS s).length) := by
    have hopt' := ComputableInDegree.snd (fixedWordTok T) (encOption encBits)
    have hcond := (hisNoneOpt.comp hopt').mono (d' := 1) (e' := 1) |>.inO_one
    have hfr := (hframeBits.comp ((hgetDOpt.comp hopt').mono (d' := 1) (e' := 1))).mono
      (d' := 1) (e' := 1) |>.inO_one
    have hnil : ComputableInO (fun _ : T × Option (List Bool) ↦ ([] : List Bool)) encS encBits
        (fun s ↦ (encS s).length) (fun s ↦ (encS s).length) := ComputableInO.const []
    exact (hcond.ite hnil hfr).mono 2
      (fun s ↦ by dsimp only [encS]; split_ifs <;> omega)
      (fun s ↦ by dsimp only [encS]; split_ifs <;> omega)
  obtain ⟨cN, hN, -⟩ := Internal.NormalForm.inO hnextO
  obtain ⟨cE, hE, -⟩ := Internal.NormalForm.inO hemitO
  obtain ⟨cF, hF, -⟩ := Internal.NormalForm.inO hfinO
  let encPrep : T × LevelTable p ↪ List Bool :=
    ⟨fun q ↦ frame (encS (q.1, none)) ++ encLevelTable p q.2, fun q₁ q₂ h ↦ by
      have hinj := frame_append_inj h
      have h1 : (q₁.1, (none : Option (List Bool))) = (q₂.1, none) := encS.injective hinj.1
      have h2 := (encLevelTable p).injective hinj.2
      exact Prod.ext (Prod.mk.inj h1).1 h2⟩
  let b := fixedWordWidth T
  let D := (cN + cE + 20) * (4 * b + 16)
  have hst_len : ∀ (q : T × LevelTable p) (j : ℕ) (hj : j ≤ q.2.val.length),
      (encS (streamState (q.1, none) next q.2.val j)).length ≤
        2 * b + 2 + if hj0 : j = 0 then 0 else p ^ (j - 1) := by
    intro q j hj
    rw [streamState_readLevels G eNT q.1 q.2.val j hj]
    split_ifs with hj0
    · simp [encS, b]
    · simp only [encS, length_encPair, length_fixedWordTok, encOption_some, List.length_cons,
        encBits_apply, length_levelNeutral G eNT hp, q.2.property.2 (j - 1) (by omega), b]
      have hle : p ^ (j - 1) / p * p ≤ p ^ (j - 1) := Nat.div_mul_le_self _ _
      omega
  have hpow_le_len : ∀ (S : LevelTable p) (j : ℕ) (hj : j < S.val.length),
      p ^ j ≤ (encLevelTable p S).length := by
    intro S j hj
    have hsum := sum_pow_add_one_le_length_encLevelTable S
    have hsingle : p ^ j + 1 ≤ ∑ i ∈ Finset.range S.val.length, (p ^ i + 1) :=
      Finset.single_le_sum (f := fun i ↦ p ^ i + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hj)
    omega
  obtain ⟨K, hK⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun q : T × LevelTable p ↦ readLevels G eNT hp q.1 q.2)
    (encIn := encPrep) (encOut := encLevelTable p) (encS := encS) (encA := encBits)
    (encE := encBits) (encF := encBits)
    unframeReader frame (fun _ ↦ frame_ne_nil _) read_unframeReader
    (fun q ↦ (q.1, none)) (fun q ↦ q.2.val) (fun q ↦ rfl)
    hN hE hF
    (fun q ↦ by
      simp only [encLevelTable_apply, encBits_apply, readLevels_val]
      exact (streamEmit_readLevels G eNT q.1 none q.2.val).symm)
    (roundCost := fun _ j ↦ D * (p ^ j + 1))
    (sMax := fun q ↦ D * ((encLevelTable p q.2).length + 1))
    (lMax := fun q ↦ 2 * b + 2 + (encLevelTable p q.2).length)
    (fun q j hj ↦ by
      have h0 := hst_len q j hj.le
      have h1 := hst_len q (j + 1) hj
      have hprev_le : (if hj0 : j = 0 then 0 else p ^ (j - 1)) ≤ p ^ j := by
        split_ifs with hj0
        · exact Nat.zero_le _
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      have hcur_len : (encS (streamState (q.1, none) next q.2.val j)).length ≤
          2 * b + 2 + p ^ j := by omega
      have hnxt_len : (encS (streamState (q.1, none) next q.2.val (j + 1))).length ≤
          2 * b + 2 + p ^ j := by simpa using h1
      have hAj : q.2.val[j].length = p ^ j := q.2.property.2 j hj
      have hpair : (encPair encS encBits
          (streamState (q.1, none) next q.2.val j, q.2.val[j])).length
          ≤ 4 * b + 5 + 3 * p ^ j := by
        simp only [length_encPair, encBits_apply, hAj]; omega
      have hA : cN * ((encPair encS encBits
          (streamState (q.1, none) next q.2.val j, q.2.val[j])).length + 1) ≤
          cN * ((4 * b + 16) * (p ^ j + 1)) := by
        refine Nat.mul_le_mul_left cN ?_; nlinarith
      have hB : cE * ((encPair encS encBits
          (streamState (q.1, none) next q.2.val j, q.2.val[j])).length + 1) ≤
          cE * ((4 * b + 16) * (p ^ j + 1)) := by
        refine Nat.mul_le_mul_left cE ?_; nlinarith
      simp only [encBits_apply, hAj, D]
      nlinarith)
    (fun q j hj ↦ by
      have h0 := hst_len q j hj.le
      have hprev_le : (if hj0 : j = 0 then 0 else p ^ (j - 1)) ≤ (encLevelTable p q.2).length := by
        split_ifs with hj0
        · exact Nat.zero_le _
        · exact hpow_le_len q.2 (j - 1) (by omega)
      have hAj : q.2.val[j].length ≤ (encLevelTable p q.2).length := by
        rw [q.2.property.2 j hj]; exact hpow_le_len q.2 j hj
      have hpair : (encPair encS encBits
          (streamState (q.1, none) next q.2.val j, q.2.val[j])).length
          ≤ 4 * b + 5 + 3 * (encLevelTable p q.2).length := by
        simp only [length_encPair, encBits_apply]; omega
      have hA : cN * ((encPair encS encBits
          (streamState (q.1, none) next q.2.val j, q.2.val[j])).length + 1) ≤
          cN * ((4 * b + 16) * ((encLevelTable p q.2).length + 1)) := by
        refine Nat.mul_le_mul_left cN ?_; nlinarith
      have hB : cE * ((encPair encS encBits
          (streamState (q.1, none) next q.2.val j, q.2.val[j])).length + 1) ≤
          cE * ((4 * b + 16) * ((encLevelTable p q.2).length + 1)) := by
        refine Nat.mul_le_mul_left cE ?_; nlinarith
      dsimp only [D]
      nlinarith)
    (fun q j hj ↦ by
      have h0 := hst_len q j hj
      have hprev_le : (if hj0 : j = 0 then 0 else p ^ (j - 1)) ≤ (encLevelTable p q.2).length := by
        split_ifs with hj0
        · exact Nat.zero_le _
        · exact hpow_le_len q.2 (j - 1) (by omega)
      omega)
    (fun q j hj ↦ by
      simp only [encBits_apply, q.2.property.2 j hj]
      have := hpow_le_len q.2 j hj; omega)
  have hprep : ComputableInDegree (fun q : LevelTable p × T ↦ (q.2, q.1))
      (encPair (encLevelTable p) (fixedWordTok T)) encPrep 1 1 := by
    have h1 : ComputableInDegree
        (fun q : LevelTable p × T ↦ ((q.2, (none : Option (List Bool))), q.1))
        (encPair (encLevelTable p) (fixedWordTok T)) (encPair encS (encLevelTable p)) 1 1 :=
      ((ComputableInDegree.snd (encLevelTable p) (fixedWordTok T)).prod
        (ComputableInDegree.const (none : Option (List Bool)))).prod
        (ComputableInDegree.fst (encLevelTable p) (fixedWordTok T))
    exact h1.of_enc_eq fun _ ↦ rfl
  have hcoreO : ComputableInO (fun q : T × LevelTable p ↦ readLevels G eNT hp q.1 q.2)
      encPrep (encLevelTable p)
      (fun q ↦ (encLevelTable p q.2).length) (fun q ↦ (encLevelTable p q.2).length) := by
    let C := K * (cF * (2 * b + 4) + D + 6 * b + 20) + 1
    refine ComputableInO.of_bounds
      (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hK) C
      (fun q ↦ ?_) (fun q ↦ ?_) (fun q ↦ ?_)
    · have hsum := sum_pow_add_one_le_length_encLevelTable q.2
      rw [← Finset.mul_sum]
      have hfin_len := hst_len q q.2.val.length le_rfl
      have hprev_le : (if hj0 : q.2.val.length = 0 then 0 else p ^ (q.2.val.length - 1)) ≤
          (encLevelTable p q.2).length := by
        split_ifs with hj0
        · exact Nat.zero_le _
        · exact hpow_le_len q.2 (q.2.val.length - 1) (by omega)
      have hfin_bound :
          cF * ((encS (streamState (q.1, none) next q.2.val q.2.val.length)).length + 1) ≤
            cF * ((2 * b + 4) * ((encLevelTable p q.2).length + 1)) := by
        refine Nat.mul_le_mul_left cF ?_; nlinarith
      have hprep_len : (encPrep q).length = 4 * b + 3 + (encLevelTable p q.2).length := by
        simp [encPrep, encS, b]; ring
      have hmul := Nat.mul_le_mul_left D hsum
      rw [hprep_len]
      have hKbound :
          K * (cF * ((encS (streamState (q.1, none) next q.2.val q.2.val.length)).length + 1) +
            (4 * b + 3 + (encLevelTable p q.2).length) +
            D * ∑ j ∈ Finset.range q.2.val.length, (p ^ j + 1) +
            (2 * b + 2 + (encLevelTable p q.2).length) + 1) ≤
          K * ((cF * (2 * b + 4) + D + 6 * b + 20) * ((encLevelTable p q.2).length + 1)) := by
        refine Nat.mul_le_mul_left K ?_; nlinarith
      dsimp only [C]
      nlinarith
    · have hfin_len := hst_len q q.2.val.length le_rfl
      have hprev_le : (if hj0 : q.2.val.length = 0 then 0 else p ^ (q.2.val.length - 1)) ≤
          (encLevelTable p q.2).length := by
        split_ifs with hj0
        · exact Nat.zero_le _
        · exact hpow_le_len q.2 (q.2.val.length - 1) (by omega)
      have hfin_bound :
          cF * ((encS (streamState (q.1, none) next q.2.val q.2.val.length)).length + 1) ≤
            cF * ((2 * b + 4) * ((encLevelTable p q.2).length + 1)) := by
        refine Nat.mul_le_mul_left cF ?_; nlinarith
      have hKbound :
          K * (cF * ((encS (streamState (q.1, none) next q.2.val q.2.val.length)).length + 1) +
            D * ((encLevelTable p q.2).length + 1) +
            (2 * b + 2 + (encLevelTable p q.2).length) + 1) ≤
          K * ((cF * (2 * b + 4) + D + 6 * b + 20) * ((encLevelTable p q.2).length + 1)) := by
        refine Nat.mul_le_mul_left K ?_; nlinarith
      dsimp only [C]
      nlinarith
    · have heq : (encLevelTable p (readLevels G eNT hp q.1 q.2)).length =
          (encLevelTable p q.2).length := by
        simp only [encLevelTable_apply, length_encList_bits, length_readLevels]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j < q.2.val.length := Finset.mem_range.mp hj
        have hj'' : j < (readLevels G eNT hp q.1 q.2).val.length := by
          rw [length_readLevels]; exact hj'
        rw [List.getElem?_eq_getElem hj'', List.getElem?_eq_getElem hj', Option.getD_some,
          Option.getD_some, (readLevels G eNT hp q.1 q.2).property.2 j hj'', q.2.property.2 j hj']
      rw [heq]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by dsimp only [C]; omega))
  have hprepO : ComputableInO (fun q : LevelTable p × T ↦ (q.2, q.1))
      (encPair (encLevelTable p) (fixedWordTok T)) encPrep
      (fun q ↦ (encLevelTable p q.1).length) (fun q ↦ (encLevelTable p q.1).length) := by
    refine hprep.inO_one.mono (2 * b + 4) (fun q ↦ ?_) (fun q ↦ ?_)
    all_goals
      simp only [length_encPair, length_fixedWordTok, b]
      nlinarith
  exact (hcoreO.comp hprepO).mono 2 (fun q ↦ by dsimp only; omega) (fun q ↦ by dsimp only; omega)

private lemma streamEmit_pushCloseLevels (hp : 2 ≤ p) (prev : List Bool) (S : List (List Bool)) :
    let next : List Bool × List Bool → List Bool := fun x ↦ orBits x.2 (levelPush G eNT hp x.1)
    let emit : List Bool × List Bool → List Bool :=
      fun x ↦ frame (orBits x.2 (levelPush G eNT hp x.1))
    streamEmit next emit prev S = encList encBits (pushCloseLevelsAux G eNT hp prev S) := by
  intro next emit
  induction S generalizing prev with
  | nil => simp [streamEmit]
  | cons L rest ih =>
    simp only [streamEmit, next, emit, pushCloseLevelsAux_cons, encList_cons, encBits_apply]
    congr 1
    exact ih _

private lemma streamState_pushCloseLevels (hp : 2 ≤ p) (S : LevelTable p) (j : ℕ)
    (hj : j ≤ S.val.length) :
    let next : List Bool × List Bool → List Bool := fun x ↦ orBits x.2 (levelPush G eNT hp x.1)
    (streamState ([] : List Bool) next S.val j).length =
      if j = 0 then 0 else p ^ (j - 1) := by
  intro next
  induction j with
  | zero => simp [streamState]
  | succ j ih =>
    rw [streamState_succ _ _ _ (by omega)]
    simp only [next, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, length_orBits,
      length_levelPush, S.property.2 j (by omega), ih (by omega)]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      cases j with
      | zero => simp [Nat.div_eq_of_lt (by omega : 1 < p)]
      | succ j =>
        rw [pow_succ (a := p) (n := j), Nat.mul_div_cancel _ (by omega : 0 < p)]
        have : p ^ j * (p * p) = p ^ (j + 1 + 1) := by ring
        rw [this, max_self]

/-- Push-closing a `LevelTable p` is computable in time and space `O(|encLevelTable p S|)`. -/
theorem pushCloseLevels_computableInO (hp : 2 ≤ p) :
    ComputableInO (pushCloseLevels G eNT hp) (encLevelTable p) (encLevelTable p)
      (fun S ↦ (encLevelTable p S).length) (fun S ↦ (encLevelTable p S).length) := by
  let next : List Bool × List Bool → List Bool := fun x ↦ orBits x.2 (levelPush G eNT hp x.1)
  let emit : List Bool × List Bool → List Bool :=
    fun x ↦ frame (orBits x.2 (levelPush G eNT hp x.1))
  have hnextDeg : ComputableInDegree next (encPair encBits encBits) encBits 1 1 :=
    (orBits_computableInDegree.comp
      ((ComputableInDegree.snd encBits encBits).prod
        (((levelPush_computableInDegree G eNT hp).comp
          (ComputableInDegree.fst encBits encBits)).mono (d' := 1) (e' := 1)))).mono
  have hframeBits : ComputableInDegree frame encBits encBits 1 1 :=
    ComputableInDegree.of_frame fun _ ↦ rfl
  have hemitDeg : ComputableInDegree emit (encPair encBits encBits) encBits 1 1 :=
    (hframeBits.comp hnextDeg).mono
  obtain ⟨cN, hN, -⟩ := Internal.NormalForm.inO hnextDeg.inO_one
  obtain ⟨cE, hE, -⟩ := Internal.NormalForm.inO hemitDeg.inO_one
  obtain ⟨cI, hI⟩ := computableInTimeAndSpace_of_const
    (encIn := encLevelTable p) (encOut := encBits) ([] : List Bool)
  obtain ⟨cF, hF⟩ := computableInTimeAndSpace_of_const
    (encIn := encBits) (encOut := encBits) ([] : List Bool)
  have hpow_le_len : ∀ (S : LevelTable p) (j : ℕ) (hj : j < S.val.length),
      p ^ j ≤ (encLevelTable p S).length := by
    intro S j hj
    have hsum := sum_pow_add_one_le_length_encLevelTable S
    have hsingle : p ^ j + 1 ≤ ∑ i ∈ Finset.range S.val.length, (p ^ i + 1) :=
      Finset.single_le_sum (f := fun i ↦ p ^ i + 1) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hj)
    omega
  let D := 6 * (cN + cE + 10)
  obtain ⟨K, hK⟩ := ComputableTidilyInTimeAndSpace.streamFold_sum
    (g := pushCloseLevels G eNT hp)
    (encIn := encLevelTable p) (encOut := encLevelTable p)
    (encS := encBits) (encA := encBits) (encE := encBits) (encF := encBits)
    unframeReader frame (fun _ ↦ frame_ne_nil _) read_unframeReader
    (fun S ↦ S.val) (fun _ ↦ rfl)
    (init := fun _ ↦ ([] : List Bool)) (next := next) (emit := emit) (finish := fun _ ↦ [])
    hI.computableTidilyInTimeAndSpace hN hE hF.computableTidilyInTimeAndSpace
    (fun S ↦ by
      simp only [encLevelTable_apply, encBits_apply, pushCloseLevels_val, List.append_nil]
      exact (streamEmit_pushCloseLevels G eNT hp [] S.val).symm)
    (roundCost := fun _ j ↦ D * (p ^ j + 1))
    (sMax := fun S ↦ D * ((encLevelTable p S).length + 1))
    (lMax := fun S ↦ (encLevelTable p S).length)
    (fun S j hj ↦ by
      have h0 := streamState_pushCloseLevels G eNT hp S j hj.le
      have h1 := streamState_pushCloseLevels G eNT hp S (j + 1) hj
      have hprev : (streamState [] next S.val j).length ≤ p ^ j := by
        rw [h0]; split_ifs with hj0
        · exact Nat.zero_le _
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      have hnxt : (streamState [] next S.val (j + 1)).length = p ^ j := by simpa using h1
      have hAj : S.val[j].length = p ^ j := S.property.2 j hj
      have hpair : (encPair encBits encBits (streamState [] next S.val j, S.val[j])).length ≤
          3 * p ^ j + 1 := by
        simp only [length_encPair, encBits_apply, hAj]; omega
      have hA : cN * ((encPair encBits encBits (streamState [] next S.val j, S.val[j])).length + 1)
          ≤ cN * (4 * (p ^ j + 1)) := Nat.mul_le_mul_left cN (by omega)
      have hB : cE * ((encPair encBits encBits (streamState [] next S.val j, S.val[j])).length + 1)
          ≤ cE * (4 * (p ^ j + 1)) := Nat.mul_le_mul_left cE (by omega)
      simp only [encBits_apply, hAj, hnxt, D]
      nlinarith)
    (fun S j hj ↦ by
      have h0 := streamState_pushCloseLevels G eNT hp S j hj.le
      have hprev : (streamState [] next S.val j).length ≤ (encLevelTable p S).length := by
        rw [h0]; split_ifs with hj0
        · exact Nat.zero_le _
        · exact hpow_le_len S (j - 1) (by omega)
      have hAj : S.val[j].length ≤ (encLevelTable p S).length := by
        rw [S.property.2 j hj]; exact hpow_le_len S j hj
      have hpair : (encPair encBits encBits (streamState [] next S.val j, S.val[j])).length ≤
          3 * (encLevelTable p S).length + 1 := by
        simp only [length_encPair, encBits_apply]; omega
      have hA : cN * ((encPair encBits encBits (streamState [] next S.val j, S.val[j])).length + 1)
          ≤ cN * (4 * ((encLevelTable p S).length + 1)) := Nat.mul_le_mul_left cN (by omega)
      have hB : cE * ((encPair encBits encBits (streamState [] next S.val j, S.val[j])).length + 1)
          ≤ cE * (4 * ((encLevelTable p S).length + 1)) := Nat.mul_le_mul_left cE (by omega)
      dsimp only [D]
      nlinarith)
    (fun S j hj ↦ by
      simp only [encBits_apply]
      rw [streamState_pushCloseLevels G eNT hp S j hj]
      split_ifs with hj0
      · exact Nat.zero_le _
      · exact hpow_le_len S (j - 1) (by omega))
    (fun S j hj ↦ by
      simp only [encBits_apply, S.property.2 j hj]
      exact hpow_le_len S j hj)
  let C := K * (2 * cI + 2 * cF + D + 12) + 1
  refine ComputableInO.of_bounds
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hK) C
    (fun S ↦ ?_) (fun S ↦ ?_) (fun S ↦ ?_)
  · have hsum := sum_pow_add_one_le_length_encLevelTable S
    rw [← Finset.mul_sum]
    have hmul := Nat.mul_le_mul_left D hsum
    have hKbound : K * (2 * cI + 2 + (2 * cF + 2) + (encLevelTable p S).length +
        D * ∑ j ∈ Finset.range S.val.length, (p ^ j + 1) + (encLevelTable p S).length + 1) ≤
        K * ((2 * cI + 2 * cF + D + 12) * ((encLevelTable p S).length + 1)) := by
      refine Nat.mul_le_mul_left K ?_; nlinarith
    dsimp only [C]; nlinarith
  · have hKbound : K * (0 + 0 + D * ((encLevelTable p S).length + 1) +
        (encLevelTable p S).length + 1) ≤
        K * ((2 * cI + 2 * cF + D + 12) * ((encLevelTable p S).length + 1)) := by
      refine Nat.mul_le_mul_left K ?_; nlinarith
    dsimp only [C]; nlinarith
  · have heq : (encLevelTable p (pushCloseLevels G eNT hp S)).length =
        (encLevelTable p S).length := by
      simp only [encLevelTable_apply, length_encList_bits, length_pushCloseLevels]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < S.val.length := Finset.mem_range.mp hj
      have hj'' : j < (pushCloseLevels G eNT hp S).val.length := by
        rw [length_pushCloseLevels]; exact hj'
      rw [List.getElem?_eq_getElem hj'', List.getElem?_eq_getElem hj', Option.getD_some,
        Option.getD_some, (pushCloseLevels G eNT hp S).property.2 j hj'', S.property.2 j hj']
    rw [heq]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by dsimp only [C]; omega))

/-- One complete step `stepLevels G eNT hp S a` is computable in time and space
`O(|encLevelTable p S|)`. -/
theorem stepLevels_computableInO [Fintype T] (hp : 2 ≤ p) :
    ComputableInO (fun q : LevelTable p × T ↦ stepLevels G eNT hp q.1 q.2)
      (encPair (encLevelTable p) (fixedWordTok T)) (encLevelTable p)
      (fun q ↦ (encLevelTable p q.1).length) (fun q ↦ (encLevelTable p q.1).length) :=
  (pushCloseLevels_computableInO G eNT hp).comp_linear (readLevels_computableInO G eNT hp)

private lemma streamEmit_initLevels (hp : 2 ≤ p) (cur : List Bool) (k : ℕ) :
    let next : List Bool × Bool → List Bool := fun x ↦ levelPush G eNT hp x.1
    let emit : List Bool × Bool → List Bool := fun x ↦ frame x.1
    streamEmit next emit cur (List.replicate k true) ++
        frame (streamState cur next (List.replicate k true) k) =
      encList encBits ((List.range (k + 1)).map (fun j ↦ (levelPush G eNT hp)^[j] cur)) := by
  intro next emit
  induction k generalizing cur with
  | zero => simp [streamEmit, streamState]
  | succ k ih =>
    have hst : streamState cur next (true :: List.replicate k true) (k + 1) =
        streamState (levelPush G eNT hp cur) next (List.replicate k true) k := by
      simp [streamState, next]
    rw [List.replicate_succ, streamEmit, List.append_assoc, hst]
    dsimp only [next, emit]
    rw [ih (levelPush G eNT hp cur)]
    rw [show List.range (k + 1 + 1) = 0 :: (List.range (k + 1)).map Nat.succ from
      List.range_succ_eq_map]
    rw [List.map_cons, List.map_map, encList_cons]
    simp only [Function.iterate_zero, id_eq, encBits_apply]
    congr 2

private lemma streamState_initLevels (hp : 2 ≤ p) (k j : ℕ) (hj : j ≤ k) :
    let next : List Bool × Bool → List Bool := fun x ↦ levelPush G eNT hp x.1
    streamState (initLevel1 G eNT) next (List.replicate k true) j =
      (levelPush G eNT hp)^[j] (initLevel1 G eNT) := by
  intro next
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [streamState_succ _ _ _ (by simp; omega), ih (by omega), Function.iterate_succ_apply']

/-- Building `initLevels G eNT hp k` from unary `k` is computable in `O(p ^ k)` time and space. -/
theorem initLevels_unary_computableInO (hp : 2 ≤ p) :
    ComputableInO (initLevels G eNT hp) encUnary (encLevelTable p)
      (fun k ↦ p ^ k) (fun k ↦ p ^ k) := by
  let next : List Bool × Bool → List Bool := fun x ↦ levelPush G eNT hp x.1
  let emit : List Bool × Bool → List Bool := fun x ↦ frame x.1
  let reader : InputReader Bool Unit := ⟨(), fun _ b ↦ (none, some b)⟩
  have hnextDeg : ComputableInDegree next (encPair encBits encBool) encBits 1 1 :=
    ((levelPush_computableInDegree G eNT hp).comp (ComputableInDegree.fst encBits encBool)).mono
  have hframeBits : ComputableInDegree frame encBits encBits 1 1 :=
    ComputableInDegree.of_frame fun _ ↦ rfl
  have hemitDeg : ComputableInDegree emit (encPair encBits encBool) encBits 1 1 :=
    (hframeBits.comp (ComputableInDegree.fst encBits encBool)).mono
  obtain ⟨cN, hN, -⟩ := Internal.NormalForm.inO hnextDeg.inO_one
  obtain ⟨cE, hE, -⟩ := Internal.NormalForm.inO hemitDeg.inO_one
  obtain ⟨cF, hF, -⟩ := Internal.NormalForm.inO hframeBits.inO_one
  obtain ⟨cI, hI⟩ := computableInTimeAndSpace_of_const
    (encIn := encUnary) (encOut := encBits) (initLevel1 G eNT)
  let tailFn (k : ℕ) : List Bool :=
    encList encBits ((List.range (k + 1)).map (fun j ↦ (levelPush G eNT hp)^[j] (initLevel1 G eNT)))
  let D := (cN + cE + 10) * (p * p + 6)
  obtain ⟨K, hK⟩ := ComputableTidilyInTimeAndSpace.streamFold_sum
    (g := tailFn) (encIn := encUnary) (encOut := encBits)
    (encS := encBits) (encA := encBool) (encE := encBits) (encF := encBits)
    reader (fun b ↦ [b]) (fun _ ↦ List.cons_ne_nil _ _)
    (fun a rest ↦ by simp [reader, InputReader.read])
    (fun k ↦ List.replicate k true) (fun k ↦ by simp [encUnary_apply])
    (init := fun _ ↦ initLevel1 G eNT) (next := next) (emit := emit) (finish := frame)
    hI.computableTidilyInTimeAndSpace hN hE hF
    (fun k ↦ by
      simp only [encBits_apply, List.length_replicate, tailFn]
      exact (streamEmit_initLevels G eNT hp (initLevel1 G eNT) k).symm)
    (roundCost := fun _ j ↦ D * (p ^ j + 1))
    (sMax := fun k ↦ D * (p ^ k + 1))
    (lMax := fun k ↦ p ^ (k + 1) + 1)
    (fun k j hj ↦ by
      simp only [List.length_replicate] at hj
      have h0 : (streamState (initLevel1 G eNT) next (List.replicate k true) j).length =
          p ^ (j + 1) := by
        rw [streamState_initLevels G eNT hp k j hj.le]; exact length_iterate_levelPush G eNT hp j
      have h1 : (streamState (initLevel1 G eNT) next (List.replicate k true) (j + 1)).length =
          p ^ (j + 2) := by
        rw [streamState_initLevels G eNT hp k (j + 1) hj]
        exact length_iterate_levelPush G eNT hp (j + 1)
      have hpair : (encPair encBits encBool
          (streamState (initLevel1 G eNT) next (List.replicate k true) j,
            (List.replicate k true)[j])).length = 2 * p ^ (j + 1) + 2 := by
        simp [encBits_apply, h0]
      have hp1 : p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
      have hp2 : p ^ (j + 2) = p * p * p ^ j := by rw [pow_succ', pow_succ']; ring
      have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
      have hA : cN * (2 * p ^ (j + 1) + 2 + 1) ≤ cN * ((p * p + 6) * (p ^ j + 1)) := by
        refine Nat.mul_le_mul_left cN ?_; rw [hp1]; nlinarith
      have hB : cE * (2 * p ^ (j + 1) + 2 + 1) ≤ cE * ((p * p + 6) * (p ^ j + 1)) := by
        refine Nat.mul_le_mul_left cE ?_; rw [hp1]; nlinarith
      have hrest : p ^ (j + 1) + p ^ (j + 2) + 1 + 1 ≤ 10 * ((p * p + 6) * (p ^ j + 1)) := by
        rw [hp1, hp2]
        have hpp : p * p ^ j ≤ p * p * p ^ j := Nat.mul_le_mul_right (p ^ j) (by nlinarith)
        nlinarith
      have hD : D * (p ^ j + 1) =
          cN * ((p * p + 6) * (p ^ j + 1)) + cE * ((p * p + 6) * (p ^ j + 1)) +
            10 * ((p * p + 6) * (p ^ j + 1)) := by
        dsimp only [D]; ring
      simp only [hpair, encBits_apply, h0, h1, encBool_apply, List.length_singleton]
      rw [hD]
      omega)
    (fun k j hj ↦ by
      simp only [List.length_replicate] at hj
      have h0 : (streamState (initLevel1 G eNT) next (List.replicate k true) j).length =
          p ^ (j + 1) := by
        rw [streamState_initLevels G eNT hp k j hj.le]; exact length_iterate_levelPush G eNT hp j
      have hpair : (encPair encBits encBool
          (streamState (initLevel1 G eNT) next (List.replicate k true) j,
            (List.replicate k true)[j])).length = 2 * p ^ (j + 1) + 2 := by
        simp [encBits_apply, h0]
      have hle : p ^ j ≤ p ^ k := Nat.pow_le_pow_right (by omega) hj.le
      have hp1 : p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
      have h2p : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
      have hmul : 2 * p * p ^ j ≤ p * p * p ^ k := Nat.mul_le_mul h2p hle
      have hA : cN * (2 * p ^ (j + 1) + 2 + 1) ≤ cN * ((p * p + 6) * (p ^ k + 1)) := by
        refine Nat.mul_le_mul_left cN ?_; rw [hp1]; nlinarith
      have hB : cE * (2 * p ^ (j + 1) + 2 + 1) ≤ cE * ((p * p + 6) * (p ^ k + 1)) := by
        refine Nat.mul_le_mul_left cE ?_; rw [hp1]; nlinarith
      have hD : D * (p ^ k + 1) =
          cN * ((p * p + 6) * (p ^ k + 1)) + cE * ((p * p + 6) * (p ^ k + 1)) +
            10 * ((p * p + 6) * (p ^ k + 1)) := by
        dsimp only [D]; ring
      simp only [hpair]
      rw [hD]
      omega)
    (fun k j hj ↦ by
      simp only [List.length_replicate] at hj
      simp only [encBits_apply]
      rw [streamState_initLevels G eNT hp k j hj, length_iterate_levelPush]
      exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (Nat.le_succ _))
    (fun k j _ ↦ by
      simp only [encBool_apply, List.length_singleton]
      have : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      omega)
  have htailO : ComputableInO tailFn encUnary encBits (fun k ↦ p ^ k) (fun k ↦ p ^ k) := by
    let C := K * (2 * cI + cF * (p + 2) + 2 * D + p + 12) + 4 * p + 4
    refine ComputableInO.of_bounds
      (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hK) C
      (fun k ↦ ?_) (fun k ↦ ?_) (fun k ↦ ?_)
    · have hstK : (streamState (initLevel1 G eNT) next (List.replicate k true) k).length =
          p ^ (k + 1) := by
        rw [streamState_initLevels G eNT hp k k le_rfl]
        exact length_iterate_levelPush G eNT hp k
      have hgeom := sum_pow_le_pow hp k
      have hk_le : k ≤ p ^ k :=
        Nat.le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp k))
      have hsum : ∑ j ∈ Finset.range k, D * (p ^ j + 1) ≤ D * (2 * p ^ k) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul, mul_one]
        exact Nat.mul_le_mul_left D (by omega)
      have hp1 : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
      have hFbound : cF * (p ^ (k + 1) + 1) ≤ cF * ((p + 2) * (p ^ k + 1)) := by
        refine Nat.mul_le_mul_left cF ?_; rw [hp1]; nlinarith
      simp only [encBits_apply, encUnary_apply, List.length_replicate, hstK]
      have hKbound : K * (2 * cI + 2 + cF * (p ^ (k + 1) + 1) + k +
          ∑ j ∈ Finset.range k, D * (p ^ j + 1) + (p ^ (k + 1) + 1) + 1) ≤
          K * ((2 * cI + cF * (p + 2) + 2 * D + p + 12) * (p ^ k + 1)) := by
        refine Nat.mul_le_mul_left K ?_; rw [hp1] at hFbound ⊢; nlinarith
      dsimp only [C]; nlinarith
    · have hstK : (streamState (initLevel1 G eNT) next (List.replicate k true) k).length =
          p ^ (k + 1) := by
        rw [streamState_initLevels G eNT hp k k le_rfl]
        exact length_iterate_levelPush G eNT hp k
      have hp1 : p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
      have hFbound : cF * (p ^ (k + 1) + 1) ≤ cF * ((p + 2) * (p ^ k + 1)) := by
        refine Nat.mul_le_mul_left cF ?_; rw [hp1]; nlinarith
      simp only [encBits_apply, List.length_replicate, hstK]
      have hKbound : K * (0 + cF * (p ^ (k + 1) + 1) + D * (p ^ k + 1) +
          (p ^ (k + 1) + 1) + 1) ≤
          K * ((2 * cI + cF * (p + 2) + 2 * D + p + 12) * (p ^ k + 1)) := by
        refine Nat.mul_le_mul_left K ?_; rw [hp1] at hFbound ⊢; nlinarith
      dsimp only [C]; nlinarith
    · have hlen := length_encLevelTable_le hp (S := initLevels G eNT hp k) (k := k)
        (length_initLevels G eNT hp k)
      have htail_le : (tailFn k).length ≤ (encLevelTable p (initLevels G eNT hp k)).length := by
        simp only [encLevelTable_apply, initLevels_val, encList_cons, List.length_append, tailFn]
        omega
      simp only [encBits_apply]
      calc (tailFn k).length
          ≤ (encLevelTable p (initLevels G eNT hp k)).length := htail_le
        _ ≤ (4 * p + 4) * p ^ k := hlen
        _ ≤ C * (p ^ k + 1) := Nat.mul_le_mul (by dsimp only [C]; omega) (Nat.le_succ _)
  have hpre : ComputableInO (fun _ : ℕ ↦ frame [false]) encUnary encBits
      (fun k ↦ p ^ k) (fun k ↦ p ^ k) :=
    (ComputableInO.constZero (frame [false])).mono 1
      (fun k ↦ by
        simp only [encUnary_apply, List.length_replicate]
        have := Nat.le_of_lt ((Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hp k))
        omega)
      (fun _ ↦ Nat.zero_le _)
  have happ := hpre.append htailO (g := initLevels G eNT hp) (encOut := encLevelTable p)
    fun k ↦ by
      simp only [encLevelTable_apply, initLevels_val, encList_cons, encBits_apply, tailFn]
  exact happ.mono 2 (fun k ↦ by omega) (fun k ↦ by omega)

/-- Building `initLevels G eNT hp k` from binary `k` (`encNat`) is computable in `O(p ^ k)` time
and space. -/
theorem initLevels_computableInO (hp : 2 ≤ p) :
    ComputableInO (initLevels G eNT hp) encNat (encLevelTable p)
      (fun k ↦ p ^ k) (fun k ↦ p ^ k) := by
  have hcomp := (initLevels_unary_computableInO G eNT hp).comp ComputableInO.natToUnary
  refine hcomp.mono 2 (fun k ↦ ?_) (fun k ↦ ?_)
  all_goals
    have hk := Nat.le_of_lt ((Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hp k))
    omega

private def acceptsHeadT : Transducer Bool (Fin 3) where
  q₀ := 0
  step q b :=
    match q.val with
    | 0 => if b then (1, []) else (2, [false])
    | 1 => (2, [b])
    | _ => (2, [])
  final q :=
    match q.val with
    | 0 => [false]
    | 1 => [false]
    | _ => []
  length_step_le q b := by
    fin_cases q <;> cases b <;> simp
  length_final_le q := by
    fin_cases q <;> simp

private lemma run_acceptsHeadT_sink (l : List Bool) : acceptsHeadT.run 2 l = [] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [Transducer.run_cons]
    change [] ++ acceptsHeadT.run 2 l = []
    exact ih

/-- Reading the acceptance bit from a `LevelTable p` is computable in linear time and zero
workspace. -/
theorem acceptsLevelTable_computableInO :
    ComputableInO (acceptsLevelTable (p := p)) (encLevelTable p) encBool
      (fun S ↦ (encLevelTable p S).length) (fun S ↦ (encLevelTable p S).length) := by
  have hdeg : ComputableInDegree (acceptsLevelTable (p := p)) (encLevelTable p) encBool 1 1 := by
    refine ComputableInDegree.of_transducer acceptsHeadT fun S ↦ ?_
    simp only [encLevelTable_apply, encBool_apply, acceptsLevelTable_eq]
    cases hS : S.val with
    | nil =>
      have := S.property.1; rw [hS] at this; simp at this
    | cons L0 rest =>
      cases hL0 : L0 with
      | nil =>
        have h0 := S.property.2 0 (by rw [hS]; simp)
        simp [hS, hL0] at h0
      | cons b bs =>
        simp only [List.headD_cons, encList_cons, frame_cons, encBits_apply, List.cons_append]
        rw [Transducer.run_cons, Transducer.run_cons]
        change [b] = [] ++ ([b] ++ acceptsHeadT.run 2 (frame bs ++ encList encBits rest))
        rw [run_acceptsHeadT_sink]
        simp
  exact hdeg.inO_one

end LevelComplexity

end Papers.arxiv_2309_02749
