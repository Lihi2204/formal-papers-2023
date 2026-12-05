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

public import Papers.arxiv_2309_02753.SweepBounds
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Complexity Class Inclusions `Fr1TASS ⊆ DTIME(n²) ∩ DSPACE(n)`

This module formalizes the complexity-class upper bounds of Section 3 (`main.tex:399`):
for any finite alphabet `α` with any binary symbol encoding `encα : α ↪ List Bool`, every language
accepted by a finite freezing 1-tag system with states belongs simultaneously to
`Cslib.Complexity.DTIME (encList encα) (fun n => n ^ 2)` and
`Cslib.Complexity.DSPACE (encList encα) id`.

The simulation constructs finite-state transducers implementing each single left-to-right sweep of
`A.toTotalNonErasing.toStickyAccept` in `O(n)` time and `O(n)` space, and iterates the sweep
`O(n)` times using `ComputableInO.foldl` (`SweepBounds.lean`).

## Main results

* `theorem_fr1tass_subset_dtime_sq`: every `Fr1TASS` language lies in `DTIME(n²)`.
* `theorem_fr1tass_subset_dspace_linear`: every `Fr1TASS` language lies in `DSPACE(n)`.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

open Turing.MultiTapeTM Cslib.Complexity

/-! ### Finite-state transducer toolkit -/

private theorem computableInO_of_transducer {Q : Type} [Finite Q] (τ : Transducer Bool Q)
    {α β : Type*} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f : α → β} {S : α → ℕ}
    (hf : ∀ a, encOut (f a) = τ.run τ.q₀ (encIn a))
    (hS : ∀ a, (encOut (f a)).length ≤ S a) :
    ComputableInO f encIn encOut (fun a => (encIn a).length) S :=
  ComputableInO.of_bounds (τ.computableInTimeAndSpace hf) 8
    (fun a => by omega)
    (fun a => by omega)
    (fun a => by have := hS a; omega)

/-! #### Bit-padding expansion `dupIter` (each bit followed by `2^d - 1` `false` bits) -/

private def dupStep (l : List Bool) : List Bool :=
  l.flatMap (fun b => [b, false])

private def dupTransducer : Transducer Bool Unit where
  q₀ := ()
  step _ b := ((), [b, false])
  final _ := []
  length_step_le _ _ := le_rfl
  length_final_le _ := Nat.zero_le _

private theorem dupTransducer_run (l : List Bool) :
    dupTransducer.run dupTransducer.q₀ l = dupStep l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [Transducer.run_cons]
    change [b, false] ++ dupTransducer.run dupTransducer.q₀ l = [b, false] ++ dupStep l
    rw [ih]

private theorem dupStep_length (l : List Bool) : (dupStep l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [dupStep, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

private theorem dupStep_append (l₁ l₂ : List Bool) :
    dupStep (l₁ ++ l₂) = dupStep l₁ ++ dupStep l₂ := List.flatMap_append

private def dupIter (d : ℕ) (l : List Bool) : List Bool := dupStep^[d] l

private theorem dupIter_nil (d : ℕ) : dupIter d [] = [] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [dupIter, Function.iterate_succ_apply]
    change dupIter d [] = []
    exact ih

private theorem dupIter_append (d : ℕ) (l₁ l₂ : List Bool) :
    dupIter d (l₁ ++ l₂) = dupIter d l₁ ++ dupIter d l₂ := by
  induction d generalizing l₁ l₂ with
  | zero => rfl
  | succ d ih =>
    simp only [dupIter, Function.iterate_succ_apply]
    rw [dupStep_append]
    exact ih (dupStep l₁) (dupStep l₂)

private theorem dupIter_length (d : ℕ) (l : List Bool) :
    (dupIter d l).length = 2 ^ d * l.length := by
  induction d generalizing l with
  | zero => simp [dupIter]
  | succ d ih =>
    simp only [dupIter, Function.iterate_succ_apply]
    change (dupIter d (dupStep l)).length = 2 ^ (d + 1) * l.length
    rw [ih (dupStep l), dupStep_length, pow_succ]
    ring

private theorem dupIter_singleton (d : ℕ) (b : Bool) :
    dupIter d [b] = b :: List.replicate (2 ^ d - 1) false := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [dupIter, Function.iterate_succ_apply']
    rw [show dupStep^[d] [b] = dupIter d [b] from rfl, ih]
    simp only [dupStep, List.flatMap_cons, List.cons_append, List.nil_append]
    congr 1
    have hrep : ∀ k, (List.replicate k false).flatMap (fun x => [x, false]) =
        List.replicate (2 * k) false := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [List.replicate_succ, List.flatMap_cons, ihk,
          show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
        rfl
    rw [hrep, show false :: List.replicate (2 * (2 ^ d - 1)) false =
      List.replicate (2 * (2 ^ d - 1) + 1) false from rfl]
    congr 1
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ]; omega

private theorem computableInO_dupIter (d : ℕ) :
    ComputableInO (dupIter d) encBits encBits (fun l => l.length) (fun l => l.length) := by
  induction d with
  | zero =>
    exact ComputableInO.of_eq (f := id) (encIn := encBits) (encMid := encBits) fun _ => rfl
  | succ d ih =>
    have hstep : ComputableInO dupStep encBits encBits
        (fun l => l.length) (fun l => 2 * l.length) :=
      computableInO_of_transducer dupTransducer (fun a => (dupTransducer_run a).symm)
        (fun l => by simp [dupStep_length])
    have hstep' : ComputableInO dupStep encBits encBits (fun l => l.length) (fun l => l.length) :=
      hstep.mono 2 (fun l => by omega) (fun l => by omega)
    have hcomp := hstep'.comp ih
    have hcomp' : ComputableInO (dupStep ∘ dupIter d) encBits encBits
        (fun l => l.length) (fun l => l.length) :=
      hcomp.mono (2 ^ d + 1)
        (fun l => by
          rw [dupIter_length]
          calc l.length + 2 ^ d * l.length = (2 ^ d + 1) * l.length := by ring
            _ ≤ (2 ^ d + 1) * (l.length + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _))
        (fun l => by
          rw [dupIter_length]
          calc l.length + 2 ^ d * l.length = (2 ^ d + 1) * l.length := by ring
            _ ≤ (2 ^ d + 1) * (l.length + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _))
    exact hcomp'.of_enc_eq fun l => by
      simp [Function.comp_apply, dupIter, Function.iterate_succ_apply']

/-! #### Generic linear-time `flatMap` over framed lists of a finite alphabet -/

@[ext]
private structure FrameScanState (maxE C B : ℕ) where
  skip : Fin B
  inPayload : Bool
  buf : { l : List Bool // l.length ≤ maxE }
  out : { l : List Bool // l.length ≤ C }

private theorem finite_bounded_bool_list (K : ℕ) : Finite { l : List Bool // l.length ≤ K } := by
  induction K with
  | zero =>
    refine Finite.of_injective (fun _ => ()) (fun a b _ => Subtype.ext ?_)
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp a.2),
      List.eq_nil_of_length_eq_zero (Nat.le_zero.mp b.2)]
  | succ K ih =>
    let : Finite { l : List Bool // l.length ≤ K } := ih
    let f : { l : List Bool // l.length ≤ K + 1 } →
        Option (Bool × { l : List Bool // l.length ≤ K }) := fun ⟨l, hl⟩ =>
      match l with
      | [] => none
      | b :: t => some (b, ⟨t, by simp at hl; omega⟩)
    exact Finite.of_injective f fun ⟨l₁, h1⟩ ⟨l₂, h2⟩ h => by
      cases l₁ <;> cases l₂
      · rfl
      · simp [f] at h
      · simp [f] at h
      · simp only [f, Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl

private instance {maxE C B : ℕ} : Finite (FrameScanState maxE C B) := by
  let : Finite { l : List Bool // l.length ≤ maxE } := finite_bounded_bool_list maxE
  let : Finite { l : List Bool // l.length ≤ C } := finite_bounded_bool_list C
  let e : FrameScanState maxE C B →
      Fin B × Bool × { l : List Bool // l.length ≤ maxE } × { l : List Bool // l.length ≤ C } :=
    fun s => (s.skip, s.inPayload, s.buf, s.out)
  exact Finite.of_injective e fun s₁ s₂ h => by
    cases s₁; cases s₂; simp only [e, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem one_lt_two_pow {C : ℕ} (hC1 : 1 ≤ C) : 1 < 2 ^ C := by
  have : 2 ^ 1 ≤ 2 ^ C := Nat.pow_le_pow_right (by omega) hC1
  omega

private noncomputable def frameFlatMapTransducer {α : Type*} [Fintype α]
    (encα : α ↪ List Bool) (g : α → List Bool) (C : ℕ) (hC1 : 1 ≤ C)
    (hg : ∀ a, (g a).length ≤ C) :
    Transducer Bool
      (FrameScanState (Finset.univ.sup (fun a : α => (encα a).length)) C (2 ^ C)) where
  q₀ := ⟨⟨0, lt_trans Nat.zero_lt_one (one_lt_two_pow hC1)⟩, false,
    ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩
  step st b := by
    classical
    let maxE := Finset.univ.sup (fun a : α => (encα a).length)
    exact
      if st.skip.val = 0 then
        let nextSkip : Fin (2 ^ C) := ⟨1, one_lt_two_pow hC1⟩
        if st.inPayload then
          let newBuf : { l : List Bool // l.length ≤ maxE } :=
            if h : st.buf.1.length < maxE then
              ⟨b :: st.buf.1, by simp; omega⟩
            else st.buf
          (⟨nextSkip, false, newBuf, ⟨[], Nat.zero_le _⟩⟩, [])
        else if b then
          (⟨nextSkip, true, st.buf, ⟨[], Nat.zero_le _⟩⟩, [])
        else
          let wOut : { l : List Bool // l.length ≤ C } :=
            if h : ∃ a : α, encα a = st.buf.1.reverse then
              ⟨g (Classical.choose h), hg _⟩
            else ⟨[], Nat.zero_le _⟩
          match hw : wOut.1 with
          | [] => (⟨nextSkip, false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩, [])
          | bit :: rest =>
            (⟨nextSkip, false, ⟨[], Nat.zero_le _⟩,
              ⟨rest, by have := wOut.2; rw [hw] at this; simp at this; omega⟩⟩, [bit])
      else
        let nextSkip : Fin (2 ^ C) :=
          ⟨(st.skip.val + 1) % (2 ^ C),
            Nat.mod_lt _ (lt_trans Nat.zero_lt_one (one_lt_two_pow hC1))⟩
        match ho : st.out.1 with
        | [] => (⟨nextSkip, st.inPayload, st.buf, ⟨[], Nat.zero_le _⟩⟩, [])
        | bit :: rest =>
          (⟨nextSkip, st.inPayload, st.buf,
            ⟨rest, by have := st.out.2; rw [ho] at this; simp at this; omega⟩⟩, [bit])
  final _ := []
  length_step_le st b := by
    classical
    dsimp only
    by_cases h0 : st.skip.val = 0
    · simp only [h0, ↓reduceIte]
      cases st.inPayload
      · cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split <;> simp
        · simp
      · simp
    · simp only [h0, ↓reduceIte]
      split <;> simp
  length_final_le _ := Nat.zero_le _

private theorem frameFlatMapTransducer_drain {α : Type*} [Fintype α]
    (encα : α ↪ List Bool) (g : α → List Bool) (C : ℕ) (hC1 : 1 ≤ C)
    (hg : ∀ a, (g a).length ≤ C) :
    let maxE := Finset.univ.sup (fun a : α => (encα a).length)
    let τ := frameFlatMapTransducer encα g C hC1 hg
    ∀ (k : ℕ), k ≤ 2 ^ C - 1 →
      ∀ (inP : Bool) (buf : { l : List Bool // l.length ≤ maxE })
      (out : { l : List Bool // l.length ≤ C }), out.1.length ≤ k →
      ∀ (rest : List Bool),
      τ.run ⟨⟨(2 ^ C - k) % (2 ^ C),
          Nat.mod_lt _ (lt_trans Nat.zero_lt_one (one_lt_two_pow hC1))⟩,
          inP, buf, out⟩ (List.replicate k false ++ rest) =
        out.1 ++ τ.run ⟨⟨0, lt_trans Nat.zero_lt_one (one_lt_two_pow hC1)⟩, inP, buf,
          ⟨[], Nat.zero_le _⟩⟩ rest := by
  intro maxE τ k
  have h2C : 1 < 2 ^ C := one_lt_two_pow hC1
  induction k with
  | zero =>
    intro _ inP buf out hout rest
    have hnil : out.1 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hout)
    have hsub : out = ⟨[], Nat.zero_le _⟩ := Subtype.ext hnil
    subst hsub
    simp [Nat.mod_self]
  | succ k ih =>
    intro hk inP buf out hout rest
    have hlt1 : 2 ^ C - (k + 1) < 2 ^ C := by omega
    have hne0 : (2 ^ C - (k + 1)) % (2 ^ C) ≠ 0 := by
      rw [Nat.mod_eq_of_lt hlt1]
      omega
    have hnext : ((2 ^ C - (k + 1)) % (2 ^ C) + 1) % (2 ^ C) = (2 ^ C - k) % (2 ^ C) := by
      rw [Nat.mod_eq_of_lt hlt1]
      congr 1; omega
    rw [List.replicate_succ, List.cons_append, Transducer.run_cons]
    rcases out with ⟨ol, hol⟩
    cases ol with
    | nil =>
      have hstep : τ.step ⟨⟨(2 ^ C - (k + 1)) % (2 ^ C),
          Nat.mod_lt _ (lt_trans Nat.zero_lt_one h2C)⟩, inP, buf, ⟨[], hol⟩⟩ false =
          (⟨⟨(2 ^ C - k) % (2 ^ C), Nat.mod_lt _ (lt_trans Nat.zero_lt_one h2C)⟩,
            inP, buf, ⟨[], Nat.zero_le _⟩⟩, []) := by
        simp only [τ, frameFlatMapTransducer, hne0, ↓reduceIte]
        exact Prod.ext (FrameScanState.ext (Fin.ext hnext) rfl rfl rfl) rfl
      rw [hstep, List.nil_append]
      exact ih (by omega) inP buf ⟨[], Nat.zero_le _⟩ (Nat.zero_le _) rest
    | cons bit tail =>
      have htail_le : tail.length ≤ C := by simp at hol; omega
      have hstep : τ.step ⟨⟨(2 ^ C - (k + 1)) % (2 ^ C),
          Nat.mod_lt _ (lt_trans Nat.zero_lt_one h2C)⟩, inP, buf, ⟨bit :: tail, hol⟩⟩ false =
          (⟨⟨(2 ^ C - k) % (2 ^ C), Nat.mod_lt _ (lt_trans Nat.zero_lt_one h2C)⟩,
            inP, buf, ⟨tail, htail_le⟩⟩, [bit]) := by
        simp only [τ, frameFlatMapTransducer, hne0, ↓reduceIte]
        exact Prod.ext (FrameScanState.ext (Fin.ext hnext) rfl rfl rfl) rfl
      rw [hstep, List.singleton_append]
      have hih := ih (by omega) inP buf ⟨tail, htail_le⟩ (by simp at hout; omega) rest
      rw [hih, List.cons_append]

private theorem frameFlatMapTransducer_run_frame {α : Type*} [Fintype α]
    (encα : α ↪ List Bool) (g : α → List Bool) (C : ℕ) (hC1 : 1 ≤ C)
    (hg : ∀ a, (g a).length ≤ C) (a : α) (rest : List Bool) :
    let τ := frameFlatMapTransducer encα g C hC1 hg
    τ.run τ.q₀ (dupIter C (frame (encα a)) ++ rest) = g a ++ τ.run τ.q₀ rest := by
  intro τ
  let maxE := Finset.univ.sup (fun x : α => (encα x).length)
  have h2C : 1 < 2 ^ C := one_lt_two_pow hC1
  have hC_lt : C < 2 ^ C := Nat.lt_two_pow_self
  have h1_mod : (2 ^ C - (2 ^ C - 1)) % (2 ^ C) = 1 := by
    rw [show 2 ^ C - (2 ^ C - 1) = 1 by omega, Nat.mod_eq_of_lt h2C]
  have hprefix : ∀ (u : List Bool) (buf : { l : List Bool // l.length ≤ maxE })
      (hlen : buf.1.length + u.length ≤ maxE) (tail : List Bool),
      τ.run ⟨⟨0, lt_trans Nat.zero_lt_one h2C⟩, false, buf, ⟨[], Nat.zero_le _⟩⟩
        (dupIter C (u.flatMap (fun b => [true, b])) ++ tail) =
      τ.run ⟨⟨0, lt_trans Nat.zero_lt_one h2C⟩, false, ⟨u.reverse ++ buf.1, by simp; omega⟩,
        ⟨[], Nat.zero_le _⟩⟩ tail := by
    intro u
    induction u with
    | nil =>
      intro buf _ tail
      have hbuf : (⟨[].reverse ++ buf.1, by simpa using buf.2⟩ :
          { l : List Bool // l.length ≤ maxE }) = buf := Subtype.ext (by simp)
      simp only [List.flatMap_nil, dupIter_nil, List.nil_append, hbuf]
    | cons b u ih =>
      intro buf hlen tail
      have h1 : (b :: u).flatMap (fun x => [true, x]) =
          [true] ++ ([b] ++ u.flatMap (fun x => [true, x])) := rfl
      rw [h1, dupIter_append, dupIter_append, dupIter_singleton, dupIter_singleton,
        List.append_assoc, List.append_assoc, List.cons_append, Transducer.run_cons]
      have hst1 : τ.step ⟨⟨0, lt_trans Nat.zero_lt_one h2C⟩, false, buf,
          ⟨[], Nat.zero_le _⟩⟩ true =
          (⟨⟨(2 ^ C - (2 ^ C - 1)) % (2 ^ C), Nat.mod_lt _ (lt_trans Nat.zero_lt_one h2C)⟩,
            true, buf, ⟨[], Nat.zero_le _⟩⟩, []) := by
        simp only [τ, frameFlatMapTransducer, ↓reduceIte]
        exact Prod.ext (FrameScanState.ext (Fin.ext h1_mod.symm) rfl rfl rfl) rfl
      rw [hst1, List.nil_append]
      rw [frameFlatMapTransducer_drain encα g C hC1 hg (2 ^ C - 1) le_rfl true buf
        ⟨[], Nat.zero_le _⟩ (Nat.zero_le _), List.nil_append]
      rw [List.cons_append, Transducer.run_cons]
      have hblt : buf.1.length < maxE := by simp at hlen; omega
      have hblt_le : (b :: buf.1).length ≤ maxE := by simp; omega
      have hst2 : τ.step ⟨⟨0, lt_trans Nat.zero_lt_one h2C⟩, true, buf,
          ⟨[], Nat.zero_le _⟩⟩ b =
          (⟨⟨(2 ^ C - (2 ^ C - 1)) % (2 ^ C), Nat.mod_lt _ (lt_trans Nat.zero_lt_one h2C)⟩,
            false, ⟨b :: buf.1, hblt_le⟩, ⟨[], Nat.zero_le _⟩⟩, []) := by
        simp only [τ, frameFlatMapTransducer, maxE, ↓reduceIte, hblt, ↓reduceDIte]
        exact Prod.ext (FrameScanState.ext (Fin.ext h1_mod.symm) rfl rfl rfl) rfl
      rw [hst2, List.nil_append]
      rw [frameFlatMapTransducer_drain encα g C hC1 hg (2 ^ C - 1) le_rfl false
        ⟨b :: buf.1, hblt_le⟩ ⟨[], Nat.zero_le _⟩ (Nat.zero_le _), List.nil_append]
      rw [ih ⟨b :: buf.1, hblt_le⟩ (by simp at hlen ⊢; omega) tail]
      congr 2
      ext
      simp [List.reverse_cons, List.append_assoc]
  have hle_a : (encα a).length ≤ maxE :=
    Finset.le_sup (f := fun x : α => (encα x).length) (Finset.mem_univ a)
  rw [frame, dupIter_append, List.append_assoc]
  have hq0_eq : τ.q₀ = ⟨⟨0, lt_trans Nat.zero_lt_one h2C⟩, false,
      ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩ := rfl
  rw [hq0_eq, hprefix (encα a) ⟨[], Nat.zero_le _⟩ (by simpa using hle_a)]
  have hbuf_eq : (⟨(encα a).reverse ++ [], by simp; omega⟩ : { l : List Bool // l.length ≤ maxE }) =
      ⟨(encα a).reverse, by simpa using hle_a⟩ := Subtype.ext (List.append_nil _)
  rw [hbuf_eq, dupIter_singleton, List.cons_append, Transducer.run_cons]
  have hex : ∃ x : α, encα x = (encα a).reverse.reverse := ⟨a, by simp⟩
  have hchoose : Classical.choose hex = a :=
    encα.injective ((Classical.choose_spec hex).trans (List.reverse_reverse _))
  have hwOut : (if h : ∃ x : α, encα x = (encα a).reverse.reverse then
      (⟨g (Classical.choose h), hg _⟩ : { l : List Bool // l.length ≤ C })
      else ⟨[], Nat.zero_le _⟩) = ⟨g a, hg a⟩ := by
    simp only [hex, ↓reduceDIte]
    exact Subtype.ext (by rw [hchoose])
  have hstep_nil : ∀ (w : { l : List Bool // l.length ≤ C }), w.1 = [] →
      (match hw : w.1 with
        | [] => ((⟨⟨1, h2C⟩, false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩ :
            FrameScanState maxE C (2 ^ C)), ([] : List Bool))
        | bit :: rest =>
          ((⟨⟨1, h2C⟩, false, ⟨[], Nat.zero_le _⟩,
            ⟨rest, by have := w.2; rw [hw] at this; simp at this; omega⟩⟩ :
            FrameScanState maxE C (2 ^ C)), [bit])) =
      (⟨⟨1, h2C⟩, false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩, []) := by
    intro ⟨wl, hwl⟩ hw; cases hw; rfl
  have hstep_cons : ∀ (w : { l : List Bool // l.length ≤ C }) (bit : Bool) (tail : List Bool)
      (ht : tail.length ≤ C), w.1 = bit :: tail →
      (match hw : w.1 with
        | [] => ((⟨⟨1, h2C⟩, false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩ :
            FrameScanState maxE C (2 ^ C)), ([] : List Bool))
        | b' :: rest =>
          ((⟨⟨1, h2C⟩, false, ⟨[], Nat.zero_le _⟩,
            ⟨rest, by have := w.2; rw [hw] at this; simp at this; omega⟩⟩ :
            FrameScanState maxE C (2 ^ C)), [b'])) =
      (⟨⟨1, h2C⟩, false, ⟨[], Nat.zero_le _⟩, ⟨tail, ht⟩⟩, [bit]) := by
    intro ⟨wl, hwl⟩ bit tail ht hw; cases hw; rfl
  cases hga : g a with
  | nil =>
    have hst3 : τ.step ⟨⟨0, lt_trans Nat.zero_lt_one h2C⟩, false,
        ⟨(encα a).reverse, by simpa using hle_a⟩, ⟨[], Nat.zero_le _⟩⟩ false =
        (⟨⟨(2 ^ C - (2 ^ C - 1)) % (2 ^ C), Nat.mod_lt _ (lt_trans Nat.zero_lt_one h2C)⟩,
          false, ⟨[], Nat.zero_le _⟩, ⟨[], Nat.zero_le _⟩⟩, []) := by
      simp only [τ, frameFlatMapTransducer, Bool.false_eq_true, ↓reduceIte]
      rw [hstep_nil _ (by rw [hwOut]; exact hga)]
      exact Prod.ext (FrameScanState.ext (Fin.ext h1_mod.symm) rfl rfl rfl) rfl
    rw [hst3, List.nil_append, List.nil_append]
    simpa [hq0_eq] using frameFlatMapTransducer_drain encα g C hC1 hg (2 ^ C - 1) le_rfl false
      ⟨[], Nat.zero_le _⟩ ⟨[], Nat.zero_le _⟩ (Nat.zero_le _) rest
  | cons bit tail =>
    have htail_le : tail.length ≤ C := by have := hg a; rw [hga] at this; simp at this; omega
    have hst3 : τ.step ⟨⟨0, lt_trans Nat.zero_lt_one h2C⟩, false,
        ⟨(encα a).reverse, by simpa using hle_a⟩, ⟨[], Nat.zero_le _⟩⟩ false =
        (⟨⟨(2 ^ C - (2 ^ C - 1)) % (2 ^ C), Nat.mod_lt _ (lt_trans Nat.zero_lt_one h2C)⟩,
          false, ⟨[], Nat.zero_le _⟩, ⟨tail, htail_le⟩⟩, [bit]) := by
      simp only [τ, frameFlatMapTransducer, Bool.false_eq_true, ↓reduceIte]
      rw [hstep_cons _ bit tail htail_le (by rw [hwOut]; exact hga)]
      exact Prod.ext (FrameScanState.ext (Fin.ext h1_mod.symm) rfl rfl rfl) rfl
    rw [hst3, List.singleton_append]
    have htail_le2 : tail.length ≤ 2 ^ C - 1 := by
      have := hg a; rw [hga] at this; simp at this; omega
    have hdrain := frameFlatMapTransducer_drain encα g C hC1 hg (2 ^ C - 1) le_rfl false
      ⟨[], Nat.zero_le _⟩ ⟨tail, htail_le⟩ htail_le2 rest
    rw [hdrain]
    rfl

private theorem flatMap_frame_computableInO {α : Type} [Finite α]
    (encα : α ↪ List Bool) (g : α → List Bool) (C : ℕ) (hC1 : 1 ≤ C)
    (hg : ∀ a, (g a).length ≤ C) :
    ComputableInO (fun w : List α => w.flatMap g) (encList encα) encBits
      (fun w => (encList encα w).length) (fun w => (encList encα w).length) := by
  let : Fintype α := Fintype.ofFinite α
  let τ := frameFlatMapTransducer encα g C hC1 hg
  have hrun_all : ∀ w : List α, τ.run τ.q₀ (dupIter C (encList encα w)) = w.flatMap g := by
    intro w
    induction w with
    | nil =>
      simp only [encList_nil, dupIter_nil, Transducer.run_nil, List.flatMap_nil]
      rfl
    | cons a w ih =>
      rw [encList_cons, dupIter_append, frameFlatMapTransducer_run_frame, ih, List.flatMap_cons]
  have hpad : ComputableInO (fun w : List α => dupIter C (encList encα w)) (encList encα) encBits
      (fun w => (encList encα w).length) (fun w => (encList encα w).length) :=
    (computableInO_dupIter C).of_encIn_eq (encD := encList encα) (encList encα) (fun _ => rfl)
  have htr_tm := τ.computableInTimeAndSpace (f := fun l => τ.run τ.q₀ l)
    (encIn := encBits) (encOut := encBits) (fun _ => rfl)
  have hlen_run : ∀ q l, (τ.run q l).length ≤ 2 * l.length + 2 := by
    intro q l
    induction l generalizing q with
    | nil =>
      rw [Transducer.run_nil]
      have := τ.length_final_le q
      omega
    | cons b l ih =>
      rw [Transducer.run_cons, List.length_append, List.length_cons]
      have h1 := τ.length_step_le q b
      have h2 := ih (τ.step q b).1
      omega
  have htr : ComputableInO (fun l => τ.run τ.q₀ l) encBits encBits
      (fun l => l.length) (fun l => l.length) :=
    ComputableInO.of_bounds htr_tm 8 (fun l => by simp; omega) (fun l => by omega)
      (fun l => by have := hlen_run τ.q₀ l; simp; omega)
  have hcomp := htr.comp hpad
  have hcomp' : ComputableInO ((fun l => τ.run τ.q₀ l) ∘ (fun w => dupIter C (encList encα w)))
      (encList encα) encBits
      (fun w => (encList encα w).length) (fun w => (encList encα w).length) :=
    hcomp.mono (2 ^ C + 1)
      (fun w => by
        rw [dupIter_length]
        calc (encList encα w).length + 2 ^ C * (encList encα w).length
            = (2 ^ C + 1) * (encList encα w).length := by ring
          _ ≤ (2 ^ C + 1) * ((encList encα w).length + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _))
      (fun w => by
        rw [dupIter_length]
        calc (encList encα w).length + 2 ^ C * (encList encα w).length
            = (2 ^ C + 1) * (encList encα w).length := by ring
          _ ≤ (2 ^ C + 1) * ((encList encα w).length + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact hcomp'.of_enc_eq fun w => by simp [Function.comp_apply, hrun_all w]

/-! #### One-hot encodings for finite states and tape symbols -/

private def oneHot (K : ℕ) (i : Fin K) : List Bool :=
  List.replicate i.val false ++ [true] ++ List.replicate (K - 1 - i.val) false

private theorem oneHot_length {K : ℕ} (i : Fin K) : (oneHot K i).length = K := by
  simp only [oneHot, List.length_append, List.length_replicate, List.length_singleton]
  omega

private theorem oneHot_getElem {K : ℕ} (i : Fin K) (j : ℕ) (hj : j < K) :
    (oneHot K i)[j]'(by rw [oneHot_length]; exact hj) = decide (j = i.val) := by
  unfold oneHot
  by_cases h1 : j < i.val
  · have hlt : j < (List.replicate i.val false ++ [true]).length := by simp; omega
    rw [List.getElem_append_left hlt, List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
    simp [Nat.ne_of_lt h1]
  · by_cases h2 : j = i.val
    · have hlt : j < (List.replicate i.val false ++ [true]).length := by simp; omega
      have hge : (List.replicate i.val false).length ≤ j := by simp; omega
      rw [List.getElem_append_left hlt, List.getElem_append_right hge]
      simp [h2]
    · have hge : (List.replicate i.val false ++ [true]).length ≤ j := by simp; omega
      rw [List.getElem_append_right hge, List.getElem_replicate]
      simp [h2]

private theorem oneHot_injective {K : ℕ} : Function.Injective (oneHot K) := by
  intro i j h
  have hget := congrArg (·[i.val]?) h
  rw [List.getElem?_eq_getElem (by rw [oneHot_length]; exact i.2),
    List.getElem?_eq_getElem (by rw [oneHot_length]; exact i.2),
    oneHot_getElem i i.val i.2, oneHot_getElem j i.val i.2] at hget
  simp only [decide_true, Option.some.injEq] at hget
  exact Fin.ext (of_decide_eq_true hget.symm)

private noncomputable def encFinite {X : Type*} [Fintype X] : X ↪ List Bool where
  toFun x := oneHot (Fintype.card X) (Fintype.equivFin X x)
  inj' _ _ h := (Fintype.equivFin X).injective (oneHot_injective h)

private theorem encFinite_length {X : Type*} [Fintype X] (x : X) :
    (encFinite x).length = Fintype.card X :=
  oneHot_length _

private noncomputable def symCode {Γ' : Type*} [Fintype Γ'] (x : Γ') : List Bool :=
  encFinite x ++ List.replicate (2 * Fintype.card Γ') false

private theorem symCode_length {Γ' : Type*} [Fintype Γ'] (x : Γ') :
    (symCode x).length = 3 * Fintype.card Γ' := by
  simp only [symCode, List.length_append, encFinite_length, List.length_replicate]
  omega

private theorem symCode_injective {Γ' : Type*} [Fintype Γ'] :
    Function.Injective (symCode (Γ' := Γ')) := by
  intro x y h
  have htake := congrArg (List.take (Fintype.card Γ')) h
  simp only [symCode, List.take_left' (encFinite_length _)] at htake
  exact encFinite.injective htake

private noncomputable def encTape {Γ' : Type*} [Fintype Γ'] : List Γ' ↪ List Bool where
  toFun u := u.flatMap symCode
  inj' := by
    intro u v h
    induction u generalizing v with
    | nil =>
      cases v with
      | nil => rfl
      | cons y ys =>
        have hlen := congrArg List.length h
        simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append,
          symCode_length] at hlen
        have hpos : 0 < Fintype.card Γ' := Fintype.card_pos_iff.mpr ⟨y⟩
        omega
    | cons x xs ih =>
      cases v with
      | nil =>
        have hlen := congrArg List.length h
        simp only [List.flatMap_nil, List.length_nil, List.flatMap_cons, List.length_append,
          symCode_length] at hlen
        have hpos : 0 < Fintype.card Γ' := Fintype.card_pos_iff.mpr ⟨x⟩
        omega
      | cons y ys =>
        simp only [List.flatMap_cons] at h
        have hlen : (symCode x).length = (symCode y).length := by
          rw [symCode_length, symCode_length]
        obtain ⟨hxy, hxs⟩ := List.append_inj h hlen
        rw [symCode_injective hxy, ih hxs]

private theorem encTape_nil {Γ' : Type*} [Fintype Γ'] : encTape ([] : List Γ') = [] := rfl

private theorem encTape_cons {Γ' : Type*} [Fintype Γ'] (x : Γ') (xs : List Γ') :
    encTape (x :: xs) = symCode x ++ encTape xs := rfl

private theorem encTape_length {Γ' : Type*} [Fintype Γ'] (u : List Γ') :
    (encTape u).length = 3 * Fintype.card Γ' * u.length := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    rw [encTape_cons, List.length_append, symCode_length, ih, List.length_cons]
    ring

/-! #### Single-sweep transducers for `stepTape` and `stepState` -/

private inductive SweepTrState (M N : ℕ) (Q' : Type*) where
  | readQ (inPayload : Bool) (pos : Fin (M + 1)) (seen : Option (Fin M))
  | readSym (q : Q') (pos : Fin (3 * N)) (seen : Option (Fin N)) (yIdx : Fin N)

private instance {M N : ℕ} {Q' : Type*} [Finite Q'] : Finite (SweepTrState M N Q') := by
  let f : SweepTrState M N Q' →
      (Bool × Fin (M + 1) × Option (Fin M)) ⊕ (Q' × Fin (3 * N) × Option (Fin N) × Fin N) :=
    fun s => match s with
    | .readQ p i o => Sum.inl (p, i, o)
    | .readSym q p o y => Sum.inr (q, p, o, y)
  exact Finite.of_injective f fun s₁ s₂ h => by
    cases s₁ <;> cases s₂
    · simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Sum.inr.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private def totalStep {α Γ' Q' : Type*} (B : Fr1TASS α Γ' Q') (q : Q') (x : Γ') : Q' × Γ' :=
  match B.delta q x with
  | some (q', some y) => (q', y)
  | _ => (q, x)

private noncomputable def sweepTransducer {α Γ' Q' : Type*} [Fintype Γ'] [Fintype Q']
    [Nonempty Γ'] (B : Fr1TASS α Γ' Q') (emitTape : Bool)
    (finalBit : Option (Fin (Fintype.card Q'))) :
    Transducer Bool (SweepTrState (Fintype.card Q') (Fintype.card Γ') Q') where
  q₀ := .readQ false ⟨0, Nat.zero_lt_succ (Fintype.card Q')⟩ none
  step st b := match st with
    | .readQ false pos seen =>
      if b then (.readQ true pos seen, [])
      else
        let q := match seen with
          | some idx => (Fintype.equivFin Q').symm idx
          | none => B.start
        (.readSym q ⟨0, Nat.mul_pos (by omega) Fintype.card_pos⟩ none ⟨0, Fintype.card_pos⟩, [])
    | .readQ true pos seen =>
      let seen' := if h : pos.val < Fintype.card Q' then
          (if b then some ⟨pos.val, h⟩ else seen) else seen
      let pos' : Fin (Fintype.card Q' + 1) :=
        if h : pos.val < Fintype.card Q' then ⟨pos.val + 1, by omega⟩ else pos
      (.readQ false pos' seen', [])
    | .readSym q pos seen yIdx =>
      let N := Fintype.card Γ'
      if h1 : pos.val < N then
        let seen' := if b then some ⟨pos.val, h1⟩ else seen
        if hlast : pos.val + 1 = N then
          let x := match seen' with
            | some idx => (Fintype.equivFin Γ').symm idx
            | none => (Fintype.equivFin Γ').symm ⟨0, Fintype.card_pos⟩
          let res := totalStep B q x
          (.readSym res.1 ⟨N, by have := Fintype.card_pos (α := Γ'); omega⟩ none
            (Fintype.equivFin Γ' res.2), [])
        else
          (.readSym q ⟨pos.val + 1, by have := Fintype.card_pos (α := Γ'); omega⟩ seen' yIdx, [])
      else if h2 : pos.val < 2 * N then
        let out := if emitTape then [decide (pos.val - N = yIdx.val)] else []
        (.readSym q ⟨pos.val + 1, by omega⟩ none yIdx, out)
      else
        let out := if emitTape then [false, false] else []
        if h3 : pos.val + 1 < 3 * N then
          (.readSym q ⟨pos.val + 1, h3⟩ none yIdx, out)
        else
          (.readSym q ⟨0, Nat.mul_pos (by omega) Fintype.card_pos⟩ none ⟨0, Fintype.card_pos⟩, out)
  final st := match st, finalBit with
    | .readSym q _ _ _, some j => [(encFinite q)[j.val]'(by rw [encFinite_length]; exact j.2)]
    | _, _ => []
  length_step_le st b := by
    cases st with
    | readQ inP pos seen =>
      cases inP <;> dsimp only
      · split_ifs <;> simp
      · simp
    | readSym q pos seen yIdx =>
      dsimp only
      split_ifs <;> simp
  length_final_le st := by
    cases st <;> cases finalBit <;> simp

private theorem sweepTransducer_run_frameQ {α Γ' Q' : Type*} [Fintype Γ'] [Fintype Q']
    [Nonempty Γ'] (B : Fr1TASS α Γ' Q') (emitTape : Bool) (fb : Option (Fin (Fintype.card Q')))
    (q : Q') (rest : List Bool) :
    (sweepTransducer B emitTape fb).run (sweepTransducer B emitTape fb).q₀
      (frame (encFinite q) ++ rest) =
    (sweepTransducer B emitTape fb).run
      (.readSym q ⟨0, Nat.mul_pos (by omega) Fintype.card_pos⟩ none ⟨0, Fintype.card_pos⟩)
      rest := by
  let τ := sweepTransducer B emitTape fb
  let M := Fintype.card Q'
  let idx := Fintype.equivFin Q' q
  have hrec : ∀ d (hd : d ≤ M) (seen : Option (Fin M)) (tail : List Bool),
      τ.run (.readQ false ⟨M - d, by omega⟩ seen)
        (((encFinite q).drop (M - d)).flatMap (fun b => [true, b]) ++ tail) =
      τ.run (.readQ false ⟨M, Nat.lt_succ_self M⟩
        (if M - d ≤ idx.val then some idx else seen)) tail := by
    intro d
    induction d with
    | zero =>
      intro _ seen tail
      have hdrop : (encFinite q).drop M = [] := by
        rw [List.drop_eq_nil_iff, encFinite_length]
      have hnot : ¬ (M ≤ idx.val) := by omega
      simp [hdrop, hnot]
    | succ d ih =>
      intro hd seen tail
      have hklt : M - (d + 1) < M := by omega
      have hk1 : M - (d + 1) + 1 = M - d := by omega
      have hdrop : (encFinite q).drop (M - (d + 1)) =
          (encFinite q)[M - (d + 1)]'(by rw [encFinite_length]; exact hklt) ::
            (encFinite q).drop (M - d) := by
        simpa [hk1] using List.drop_eq_getElem_cons
          (l := encFinite q) (i := M - (d + 1)) (by rw [encFinite_length]; exact hklt)
      rw [hdrop, List.flatMap_cons, List.append_assoc, List.cons_append, List.cons_append,
        List.nil_append, Transducer.run_cons]
      have hst1 : τ.step (.readQ false ⟨M - (d + 1), by omega⟩ seen) true =
          (.readQ true ⟨M - (d + 1), by omega⟩ seen, []) := rfl
      rw [hst1, List.nil_append, Transducer.run_cons]
      have hbit : (encFinite q)[M - (d + 1)]'(by rw [encFinite_length]; exact hklt) =
          decide (M - (d + 1) = idx.val) := oneHot_getElem idx (M - (d + 1)) hklt
      have hst2 : τ.step (.readQ true ⟨M - (d + 1), by omega⟩ seen)
            ((encFinite q)[M - (d + 1)]'(by rw [encFinite_length]; exact hklt)) =
          (.readQ false ⟨M - d, by omega⟩
            (if decide (M - (d + 1) = idx.val) then some ⟨M - (d + 1), hklt⟩ else seen), []) := by
        simp only [τ, sweepTransducer, M, hklt, ↓reduceDIte, hbit]
        congr 2; exact Fin.ext hk1
      rw [hst2, List.nil_append, ih (by omega)]
      congr 2
      by_cases hkeq : M - (d + 1) = idx.val
      · have hlt_d : ¬ (M - d ≤ idx.val) := by omega
        simp [hkeq, hlt_d]
      · by_cases hle : M - d ≤ idx.val
        · have : M - (d + 1) ≤ idx.val := by omega
          simp [hle, this]
        · have : ¬ (M - (d + 1) ≤ idx.val) := by omega
          simp [hkeq, hle, this]
  change τ.run (.readQ false ⟨0, _⟩ none) (frame (encFinite q) ++ rest) = _
  rw [frame, List.append_assoc]
  have h0 := hrec M le_rfl none ([false] ++ rest)
  simp only [Nat.sub_self, List.drop_zero, Nat.zero_le, ↓reduceIte] at h0
  rw [h0, List.singleton_append, Transducer.run_cons]
  have hst3 : τ.step (.readQ false ⟨M, Nat.lt_succ_self M⟩ (some idx)) false =
      (.readSym q ⟨0, Nat.mul_pos (by omega) Fintype.card_pos⟩ none ⟨0, Fintype.card_pos⟩, []) := by
    simp [τ, sweepTransducer, idx]
  rw [hst3, List.nil_append]

private theorem sweepTransducer_run_symCode {α Γ' Q' : Type*} [Fintype Γ'] [Fintype Q']
    [Nonempty Γ'] (B : Fr1TASS α Γ' Q') (emitTape : Bool) (fb : Option (Fin (Fintype.card Q')))
    (q : Q') (x : Γ') (rest : List Bool) :
    (sweepTransducer B emitTape fb).run
      (.readSym q ⟨0, Nat.mul_pos (by omega) Fintype.card_pos⟩ none ⟨0, Fintype.card_pos⟩)
      (symCode x ++ rest) =
    (if emitTape then symCode (totalStep B q x).2 else []) ++
      (sweepTransducer B emitTape fb).run
        (.readSym (totalStep B q x).1 ⟨0, Nat.mul_pos (by omega) Fintype.card_pos⟩ none
          ⟨0, Fintype.card_pos⟩) rest := by
  let τ := sweepTransducer B emitTape fb
  let N := Fintype.card Γ'
  have hN : 0 < N := Fintype.card_pos
  let res := totalStep B q x
  let xIdx := Fintype.equivFin Γ' x
  let yIdx := Fintype.equivFin Γ' res.2
  have hphase1 : ∀ d (hd : 1 ≤ d) (hdN : d ≤ N) (seen : Option (Fin N)) (y0 : Fin N)
      (hseen : xIdx.val < N - d → seen = some xIdx) (tail : List Bool),
      τ.run (.readSym q ⟨N - d, by omega⟩ seen y0) ((encFinite x).drop (N - d) ++ tail) =
      τ.run (.readSym res.1 ⟨N, by omega⟩ none yIdx) tail := by
    intro d
    induction d with
    | zero => intro h; omega
    | succ d ih =>
      intro _ hdN seen y0 hseen tail
      have hklt : N - (d + 1) < N := by omega
      have hdrop : (encFinite x).drop (N - (d + 1)) =
          (encFinite x)[N - (d + 1)]'(by rw [encFinite_length]; exact hklt) ::
            (encFinite x).drop (N - (d + 1) + 1) :=
        List.drop_eq_getElem_cons (by rw [encFinite_length]; exact hklt)
      have hbit : (encFinite x)[N - (d + 1)]'(by rw [encFinite_length]; exact hklt) =
          decide (N - (d + 1) = xIdx.val) := oneHot_getElem xIdx (N - (d + 1)) hklt
      rw [hdrop, List.cons_append, Transducer.run_cons]
      have hseen' : xIdx.val < N - (d + 1) + 1 →
          (if decide (N - (d + 1) = xIdx.val) then some ⟨N - (d + 1), hklt⟩ else seen) =
            some xIdx := by
        intro hlt
        by_cases heq : N - (d + 1) = xIdx.val
        · simp [heq]
        · have : xIdx.val < N - (d + 1) := by omega
          simp [heq, hseen this]
      cases d with
      | zero =>
        have hk_last : N - 1 + 1 = N := by omega
        have hdrop_nil : (encFinite x).drop (N - 1 + 1) = [] := by
          rw [List.drop_eq_nil_iff, encFinite_length, hk_last]
        have hseen_final :
            (if decide (N - 1 = xIdx.val) then some ⟨N - 1, hklt⟩ else seen) = some xIdx :=
          hseen' (by omega)
        have hst : τ.step (.readSym q ⟨N - 1, by omega⟩ seen y0)
            ((encFinite x)[N - 1]'(by rw [encFinite_length]; exact hklt)) =
            (.readSym res.1 ⟨N, by omega⟩ none yIdx, []) := by
          have hbit' : (encFinite x)[N - 1]'(by rw [encFinite_length]; exact hklt) =
              decide (N - 1 = xIdx.val) := hbit
          simp only [τ, sweepTransducer, N, hklt, ↓reduceDIte, hbit', hk_last]
          rw [hseen_final]
          simp [xIdx, yIdx, res]
        simp only [Nat.zero_add] at hdrop ⊢
        rw [hst, List.nil_append, hdrop_nil, List.nil_append]
      | succ d' =>
        have hnotlast : N - (d' + 1 + 1) + 1 ≠ N := by omega
        have hk1 : N - (d' + 1 + 1) + 1 = N - (d' + 1) := by omega
        have hst : τ.step (.readSym q ⟨N - (d' + 1 + 1), by omega⟩ seen y0)
            ((encFinite x)[N - (d' + 1 + 1)]'(by rw [encFinite_length]; exact hklt)) =
            (.readSym q ⟨N - (d' + 1), by omega⟩
              (if decide (N - (d' + 1 + 1) = xIdx.val) then some ⟨N - (d' + 1 + 1), hklt⟩
                else seen) y0, []) := by
          simp only [τ, sweepTransducer, N, hklt, ↓reduceDIte, hbit, hnotlast]
          congr 2; exact Fin.ext hk1
        rw [hst, List.nil_append, hk1]
        exact ih (by omega) (by omega) _ y0 (by rw [← hk1]; exact hseen') tail
  have hphase2 : ∀ d (hd : d ≤ N) (tail : List Bool),
      τ.run (.readSym res.1 ⟨2 * N - d, by omega⟩ none yIdx) (List.replicate d false ++ tail) =
      (if emitTape then (oneHot N yIdx).drop (N - d) else []) ++
        τ.run (.readSym res.1 ⟨2 * N, by omega⟩ none yIdx) tail := by
    intro d
    induction d with
    | zero =>
      intro _ tail
      have hdrop : (oneHot N yIdx).drop N = [] := by
        rw [List.drop_eq_nil_iff, oneHot_length]
      simp [hdrop]
    | succ d ih =>
      intro hd tail
      have hk_ge : ¬ (2 * N - (d + 1) < N) := by omega
      have hk_lt : 2 * N - (d + 1) < 2 * N := by omega
      have hk1 : 2 * N - (d + 1) + 1 = 2 * N - d := by omega
      rw [List.replicate_succ, List.cons_append, Transducer.run_cons]
      have hst : τ.step (.readSym res.1 ⟨2 * N - (d + 1), by omega⟩ none yIdx) false =
          (.readSym res.1 ⟨2 * N - d, by omega⟩ none yIdx,
            if emitTape then [decide (2 * N - (d + 1) - N = yIdx.val)] else []) := by
        simp only [τ, sweepTransducer, N, hk_ge, ↓reduceDIte, hk_lt]
        congr 2; exact Fin.ext hk1
      rw [hst, ih (by omega)]
      cases emitTape with
      | false => simp
      | true =>
        have hidx_lt : N - (d + 1) < N := by omega
        have hdrop : (oneHot N yIdx).drop (N - (d + 1)) =
            (oneHot N yIdx)[N - (d + 1)]'(by rw [oneHot_length]; exact hidx_lt) ::
              (oneHot N yIdx).drop (N - d) := by
          have : N - (d + 1) + 1 = N - d := by omega
          simpa [this] using List.drop_eq_getElem_cons
            (l := oneHot N yIdx) (i := N - (d + 1)) (by rw [oneHot_length]; exact hidx_lt)
        have hsub_eq : 2 * N - (d + 1) - N = N - (d + 1) := by omega
        have hbit : (oneHot N yIdx)[N - (d + 1)]'(by rw [oneHot_length]; exact hidx_lt) =
            decide (2 * N - (d + 1) - N = yIdx.val) := by
          rw [oneHot_getElem yIdx (N - (d + 1)) hidx_lt, hsub_eq]
        simp [hdrop, hbit]
  have hphase3 : ∀ d (hd : 1 ≤ d) (hdN : d ≤ N) (tail : List Bool),
      τ.run (.readSym res.1 ⟨3 * N - d, by omega⟩ none yIdx) (List.replicate d false ++ tail) =
      (if emitTape then List.replicate (2 * d) false else []) ++
        τ.run (.readSym res.1 ⟨0, Nat.mul_pos (by omega) hN⟩ none ⟨0, hN⟩) tail := by
    intro d
    induction d with
    | zero => intro h; omega
    | succ d ih =>
      intro _ hdN tail
      have h1 : ¬ (3 * N - (d + 1) < N) := by omega
      have h2 : ¬ (3 * N - (d + 1) < 2 * N) := by omega
      rw [List.replicate_succ, List.cons_append, Transducer.run_cons]
      cases d with
      | zero =>
        have h3 : ¬ (3 * N - 1 + 1 < 3 * N) := by omega
        have hst : τ.step (.readSym res.1 ⟨3 * N - 1, by omega⟩ none yIdx) false =
            (.readSym res.1 ⟨0, Nat.mul_pos (by omega) hN⟩ none ⟨0, hN⟩,
              if emitTape then [false, false] else []) := by
          simp only [τ, sweepTransducer, N, h1, h2, h3, ↓reduceDIte]
        simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
        rw [hst]
        cases emitTape <;> simp
      | succ d' =>
        have h3 : 3 * N - (d' + 1 + 1) + 1 < 3 * N := by omega
        have hk1 : 3 * N - (d' + 1 + 1) + 1 = 3 * N - (d' + 1) := by omega
        have hst : τ.step (.readSym res.1 ⟨3 * N - (d' + 1 + 1), by omega⟩ none yIdx) false =
            (.readSym res.1 ⟨3 * N - (d' + 1), by omega⟩ none yIdx,
              if emitTape then [false, false] else []) := by
          simp only [τ, sweepTransducer, N, h1, h2, h3, ↓reduceDIte]
          congr 2; exact Fin.ext hk1
        rw [hst, ih (by omega) (by omega)]
        cases emitTape with
        | false => simp
        | true =>
          have hrep : List.replicate (2 * (d' + 1 + 1)) false =
              [false, false] ++ List.replicate (2 * (d' + 1)) false := by
            rw [show 2 * (d' + 1 + 1) = 2 * (d' + 1) + 1 + 1 by omega,
              List.replicate_succ, List.replicate_succ]
            rfl
          simp [hrep]
  have hsym_split : symCode x ++ rest =
      encFinite x ++ (List.replicate N false ++ (List.replicate N false ++ rest)) := by
    rw [symCode, show 2 * N = N + N by omega, List.replicate_add]
    simp only [List.append_assoc]
  change τ.run (.readSym q ⟨0, _⟩ none ⟨0, hN⟩) (symCode x ++ rest) = _
  rw [hsym_split]
  have hp1 := hphase1 N hN le_rfl none ⟨0, hN⟩ (by simp)
    (List.replicate N false ++ (List.replicate N false ++ rest))
  simp only [Nat.sub_self, List.drop_zero] at hp1
  rw [hp1]
  have hp2 := hphase2 N le_rfl (List.replicate N false ++ rest)
  simp only [show 2 * N - N = N by omega, Nat.sub_self, List.drop_zero] at hp2
  rw [hp2]
  have hp3 := hphase3 N hN le_rfl rest
  simp only [show 3 * N - N = 2 * N by omega] at hp3
  rw [hp3]
  cases emitTape with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rfl
  | true =>
    simp only [↓reduceIte, ← List.append_assoc]
    rfl

private theorem sweepTransducer_run_list {α Γ' Q' : Type*} [Fintype Γ'] [Fintype Q']
    [Nonempty Γ'] {B : Fr1TASS α Γ' Q'}
    (htot : ∀ q x, (B.delta q x).isSome) (hne : B.NonErasing)
    (emitTape : Bool) (fb : Option (Fin (Fintype.card Q'))) :
    ∀ (u : List Γ') (q : Q'),
      (sweepTransducer B emitTape fb).run
        (.readSym q ⟨0, Nat.mul_pos (by omega) Fintype.card_pos⟩ none ⟨0, Fintype.card_pos⟩)
        (encTape u) =
        (if emitTape then encTape (sweepStep B q u).2 else []) ++
          match fb with
          | none => []
          | some j =>
            [(encFinite (sweepStep B q u).1)[j.val]'(by rw [encFinite_length]; exact j.2)] := by
  intro u
  induction u with
  | nil =>
    intro q
    rw [encTape_nil, Transducer.run_nil]
    cases emitTape <;> cases fb <;> simp [sweepTransducer, sweepStep_nil, encTape_nil]
  | cons x xs ih =>
    intro q
    have hsome := htot q x
    cases hd : B.delta q x with
    | none => simp [hd] at hsome
    | some val =>
      rcases val with ⟨q', opt⟩
      cases opt with
      | none => exact absurd hd (Fr1TASS.nonErasing_iff.mp hne q x q')
      | some y =>
        have hts : totalStep B q x = (q', y) := by simp [totalStep, hd]
        have hstep := sweepTransducer_run_symCode B emitTape fb q x (encTape xs)
        rw [hts] at hstep
        rw [encTape_cons, hstep, ih q', sweepStep_cons_write hd]
        cases emitTape <;> simp [encTape_cons, List.append_assoc]

private theorem computableInO_sweepPair {α Γ' Q' : Type} [Fintype Γ'] [Fintype Q']
    [Nonempty Γ'] {B : Fr1TASS α Γ' Q'}
    (htot : ∀ q x, (B.delta q x).isSome) (hne : B.NonErasing) :
    ComputableInO (sweepPair B) (encPair encFinite encTape) (encPair encFinite encTape)
      (fun p => (encPair encFinite encTape p).length)
      (fun p => (encPair encFinite encTape p).length) := by
  let M := Fintype.card Q'
  have hstepTape : ComputableInO (fun p : Q' × List Γ' => (sweepPair B p).2)
      (encPair encFinite encTape) encTape
      (fun p => (encPair encFinite encTape p).length)
      (fun p => (encPair encFinite encTape p).length) := by
    refine computableInO_of_transducer (sweepTransducer B true none)
      (fun ⟨q, u⟩ => ?_) (fun ⟨q, u⟩ => ?_)
    · rw [encPair_apply, sweepTransducer_run_frameQ, sweepTransducer_run_list htot hne]
      simp [sweepPair_eq]
    · simp only [encTape_length, sweepPair_length, encPair_apply, List.length_append]
      omega
  have hstepState_take : ∀ k (hk : k ≤ M),
      ComputableInO (fun p : Q' × List Γ' => (encFinite (sweepPair B p).1).take k)
        (encPair encFinite encTape) encBits
        (fun p => (encPair encFinite encTape p).length)
        (fun p => (encPair encFinite encTape p).length) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (ComputableInO.const (encMid := encBits) ([] : List Bool)).of_enc_eq fun _ => by simp
    | succ k ih =>
      intro hk
      have hbit : ComputableInO
          (fun p : Q' × List Γ' => [(encFinite (sweepPair B p).1)[k]'(by
            rw [encFinite_length]; exact hk)])
          (encPair encFinite encTape) encBits
          (fun p => (encPair encFinite encTape p).length)
          (fun p => (encPair encFinite encTape p).length) := by
        refine computableInO_of_transducer (sweepTransducer B false (some ⟨k, hk⟩))
          (fun ⟨q, u⟩ => ?_) (fun ⟨q, u⟩ => ?_)
        · rw [encPair_apply, sweepTransducer_run_frameQ, sweepTransducer_run_list htot hne]
          simp [sweepPair_eq]
        · simp only [encBits_apply, List.length_singleton, encPair_apply, List.length_append,
            length_frame]
          omega
      have happ := (ih (by omega)).append hbit (encOut := encBits)
        (g := fun p => (encFinite (sweepPair B p).1).take (k + 1)) (fun p => by
          simp only [encBits_apply]
          exact List.take_succ_eq_append_getElem
            (by rw [encFinite_length (sweepPair B p).1]; exact hk))
      exact happ.mono 2 (fun p => by omega) (fun p => by omega)
  have hstepState : ComputableInO (fun p : Q' × List Γ' => (sweepPair B p).1)
      (encPair encFinite encTape) encFinite
      (fun p => (encPair encFinite encTape p).length)
      (fun p => (encPair encFinite encTape p).length) := by
    refine (hstepState_take M le_rfl).of_enc_eq fun p => ?_
    change encFinite (sweepPair B p).1 = (encFinite (sweepPair B p).1).take M
    exact (List.take_of_length_le (le_of_eq (encFinite_length _))).symm
  have hprod := hstepState.prod hstepTape
  exact hprod.mono 2 (fun p => by omega) (fun p => by omega)

/-! ### Main Complexity Theorems (`DTIME(n²)` and `DSPACE(n)`) -/

private theorem computableInO_fr1tass_decide {α Γ Q : Type} [Finite α] [Finite Γ] [Finite Q]
    (A : Fr1TASS α Γ Q) (encα : α ↪ List Bool) :
    ∃ f : List α → Bool,
      (∀ w, f w = true ↔ w ∈ A.langAS) ∧
      ComputableInO f (encList encα) encBool
        (fun w => (encList encα w).length ^ 2)
        (fun w => (encList encα w).length) := by
  classical
  have hfinWB : Finite (WithBot Γ) := Finite.of_equiv (Option Γ) (Equiv.refl _)
  let : Fintype α := Fintype.ofFinite α
  let : Fintype Γ := Fintype.ofFinite Γ
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype (WithBot Γ) := Fintype.ofFinite (WithBot Γ)
  let : Fintype (Option Q) := Fintype.ofFinite (Option Q)
  let B := A.toTotalNonErasing.toStickyAccept
  have hB_lang : B.langAS = A.langAS :=
    (A.toTotalNonErasing.toStickyAccept_langAS).trans A.toTotalNonErasing_langAS
  have htot : ∀ q x, (B.delta q x).isSome := fun q x => by
    by_cases hq : q ∈ A.toTotalNonErasing.accept
    · simp [B, Fr1TASS.toStickyAccept_delta_of_mem hq]
    · simp only [B]
      rw [Fr1TASS.toStickyAccept_delta_of_not_mem hq]
      obtain ⟨s', y, h⟩ := A.toTotalNonErasing_total q x
      simp [h]
  have hne : B.NonErasing :=
    A.toTotalNonErasing.toStickyAccept_nonErasing A.toTotalNonErasing_nonErasing
  have hsticky : ∀ q ∈ B.accept, ∀ x, B.delta q x = some (q, some x) := fun q hq x => by
    rw [Fr1TASS.toStickyAccept_accept] at hq
    exact Fr1TASS.toStickyAccept_delta_of_mem hq x
  let N := Fintype.card (WithBot Γ)
  let M := Fintype.card (Option Q)
  have hN_pos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨⊥⟩
  have hM_pos : 1 ≤ M := Fintype.card_pos_iff.mpr ⟨none⟩
  -- 1. `sweepList w := List.replicate ((w.length * N + 1) * (M + 1)) true` in linear time & space!
  let blockLen := N * (M + 1)
  have hblock_pos : 1 ≤ blockLen := Nat.mul_pos hN_pos (Nat.succ_pos M)
  have hflat_list := flatMap_frame_computableInO encα (fun _ : α => List.replicate blockLen true)
    blockLen hblock_pos (fun _ => by simp)
  have hflat_eq : ∀ w : List α,
      w.flatMap (fun _ => List.replicate blockLen true) =
        List.replicate (w.length * blockLen) true := by
    intro w
    induction w with
    | nil => simp
    | cons _ w ih =>
      rw [List.flatMap_cons, ih, List.length_cons, Nat.succ_mul, Nat.add_comm, List.replicate_add]
  let sweepList : List α → List Bool := fun w => List.replicate ((w.length * N + 1) * (M + 1)) true
  have hlist : ComputableInO sweepList (encList encα) encBits
      (fun w => (encList encα w).length) (fun w => (encList encα w).length) := by
    have hconst := ComputableInO.const (encIn := encList encα) (encMid := encBits)
      (List.replicate (M + 1) true)
    have happ := hflat_list.append hconst (encOut := encBits) (g := sweepList) (fun w => by
      simp only [encBits_apply, sweepList, hflat_eq, ← List.replicate_add]
      congr 1
      simp only [blockLen]
      ring)
    exact happ.mono 2 (fun w => by omega) (fun w => by omega)
  -- 2. `initPair w := (B.start, w.map B.embed)` in linear time & space!
  have hinitTape : ComputableInO (fun w : List α => w.map B.embed) (encList encα) encTape
      (fun w => (encList encα w).length) (fun w => (encList encα w).length) := by
    have hflat := flatMap_frame_computableInO encα (fun a => symCode (B.embed a)) (3 * N)
      (by omega) (fun a => le_of_eq (symCode_length _))
    exact hflat.of_enc_eq fun w => by
      change (w.map B.embed).flatMap symCode = w.flatMap (fun a => symCode (B.embed a))
      rw [List.flatMap_map]
  let initPair : List α → Option Q × List (WithBot Γ) := fun w => (B.start, w.map B.embed)
  have hinit : ComputableInO initPair (encList encα) (encPair encFinite encTape)
      (fun w => (encList encα w).length) (fun w => (encList encα w).length) := by
    have hc := ComputableInO.const (encIn := encList encα) (encMid := encFinite) B.start
    exact (hc.prod hinitTape).mono 2 (fun w => by omega) (fun w => by omega)
  -- 3. `step (p, _b) := sweepPair B p` in linear time & space!
  have hstep : ComputableInO (fun x : (Option Q × List (WithBot Γ)) × Bool => sweepPair B x.1)
      (encPair (encPair encFinite encTape) encBool) (encPair encFinite encTape)
      (fun x => (encPair (encPair encFinite encTape) encBool x).length)
      (fun x => (encPair (encPair encFinite encTape) encBool x).length) :=
    (computableInO_sweepPair htot hne).comp_linear
      (ComputableInO.fst (encPair encFinite encTape) encBool)
  -- 4. Fold `sweepPair B` over `sweepList w`!
  have hfold_iter : ∀ (l : List Bool) (p : Option Q × List (WithBot Γ)),
      l.foldl (fun acc _ => sweepPair B acc) p = (sweepPair B)^[l.length] p := by
    intro l
    induction l with
    | nil => intro p; rfl
    | cons _ l ih =>
      intro p
      rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]
  let encBound (w : List α) : ℕ := 2 * M + 1 + 3 * N * w.length
  let roundBound (w : List α) : ℕ := 2 * encBound w + 2
  have hfold := ComputableInO.foldl (encA := encBool) (encL := encBits)
    (encB := encPair encFinite encTape)
    hlist hinit (step := fun acc _ => sweepPair B acc) hstep
    (R := roundBound) (Q := roundBound) (B := encBound)
    (fun w i hi => by
      rw [hfold_iter]
      have hlen : (((sweepPair B)^[(List.take i (sweepList w)).length] (initPair w)).2).length =
          w.length := by
        rw [sweepPair_iterate_length]; simp [initPair]
      simp only [length_encPair, encFinite_length, encTape_length, hlen, encBool_apply,
        List.length_singleton, roundBound, encBound, N, M]
      omega)
    (fun w i hi => by
      rw [hfold_iter]
      have hlen : (((sweepPair B)^[(List.take i (sweepList w)).length] (initPair w)).2).length =
          w.length := by
        rw [sweepPair_iterate_length]; simp [initPair]
      simp only [length_encPair, encFinite_length, encTape_length, hlen, encBool_apply,
        List.length_singleton, roundBound, encBound, N, M]
      omega)
    (fun w i hi => by
      rw [hfold_iter]
      have hlen : (((sweepPair B)^[(List.take i (sweepList w)).length] (initPair w)).2).length =
          w.length := by
        rw [sweepPair_iterate_length]; simp [initPair]
      simp only [length_encPair, encFinite_length, encTape_length, hlen, encBound, N, M]
      omega)
  -- 5. Extract final state and check `∈ B.accept`!
  let checkAcc : Option Q → Bool := fun q => decide (q ∈ B.accept)
  have hcheck : ComputableInO checkAcc encFinite encBool
      (fun q => (encFinite q).length) (fun q => (encFinite q).length) :=
    ComputableInO.of_linear (ComputableInDegree.of_finite checkAcc)
  have hnonempty_dec := hcheck.comp_linear (ComputableInO.fst' hfold)
  let K_c := (N + 1) * (M + 1) + 4 * M + 6 * N + 6
  have hK_ge : 1 ≤ K_c := by dsimp only [K_c]; omega
  have hK_sl : ∀ w : List α, (sweepList w).length ≤ K_c * ((encList encα w).length + 1) := by
    intro w
    have hwle : w.length ≤ (encList encα w).length := length_le_length_encList encα w
    have h1 : w.length * N + 1 ≤ (N + 1) * ((encList encα w).length + 1) := by nlinarith
    have h2 : (w.length * N + 1) * (M + 1) ≤ (N + 1) * (M + 1) * ((encList encα w).length + 1) := by
      nlinarith
    have h3 : (N + 1) * (M + 1) ≤ K_c := by dsimp only [K_c]; omega
    have h4 := Nat.mul_le_mul_right ((encList encα w).length + 1) h3
    simp only [sweepList, List.length_replicate]
    exact le_trans h2 h4
  have hK_eb : ∀ w : List α, encBound w ≤ K_c * ((encList encα w).length + 1) := by
    intro w
    have hwle : w.length ≤ (encList encα w).length := length_le_length_encList encα w
    have h1 : 2 * M + 1 + 3 * N * w.length ≤
        (2 * M + 3 * N + 1) * ((encList encα w).length + 1) := by
      nlinarith
    have h2 : 2 * M + 3 * N + 1 ≤ K_c := by dsimp only [K_c]; omega
    exact le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hK_rb : ∀ w : List α, roundBound w ≤ K_c * ((encList encα w).length + 1) := by
    intro w
    have hwle : w.length ≤ (encList encα w).length := length_le_length_encList encα w
    have h1 : 2 * (2 * M + 1 + 3 * N * w.length) + 2 ≤
        (4 * M + 6 * N + 4) * ((encList encα w).length + 1) := by nlinarith
    have h2 : 4 * M + 6 * N + 4 ≤ K_c := by dsimp only [K_c]; omega
    exact le_trans h1 (Nat.mul_le_mul_right _ h2)
  have hnonempty_bounds :
      ComputableInO (fun w : List α =>
        checkAcc ((sweepList w).foldl (fun acc _ => sweepPair B acc) (initPair w)).1)
      (encList encα) encBool
      (fun w => (encList encα w).length ^ 2)
      (fun w => (encList encα w).length) := by
    refine hnonempty_dec.mono (12 * K_c * K_c + 10) (fun w => ?_) (fun w => ?_)
    · set L := (encList encα w).length
      have hL_sl := hK_sl w
      have hL_rb := hK_rb w
      have hL_eb := hK_eb w
      have h1 : (sweepList w).length + 1 ≤ 2 * K_c * (L + 1) := by nlinarith
      have h2 : roundBound w + encBound w + (encBits (sweepList w)).length ≤
          3 * K_c * (L + 1) := by
        simp only [encBits_apply]
        linarith
      have hprod_le : ((sweepList w).length + 1) *
          (roundBound w + encBound w + (encBits (sweepList w)).length) ≤
          (2 * K_c * (L + 1)) * (3 * K_c * (L + 1)) := Nat.mul_le_mul h1 h2
      have hsq : (L + 1) * (L + 1) ≤ 2 * (L ^ 2 + 1) := by
        have : (L + 1) * (L + 1) = L ^ 2 + 2 * L + 1 := by ring
        have : 2 * L ≤ L ^ 2 + 1 := by
          rcases L with _ | L'
          · simp
          · nlinarith
        nlinarith
      have hL_le : L ≤ L ^ 2 + 1 := by
        rcases L with _ | L'
        · simp
        · nlinarith
      have h6 : (2 * K_c * (L + 1)) * (3 * K_c * (L + 1)) =
          6 * (K_c * K_c) * ((L + 1) * (L + 1)) := by
        ring
      have hprod2 : ((sweepList w).length + 1) *
          (roundBound w + encBound w + (encBits (sweepList w)).length) ≤
          12 * (K_c * K_c) * (L ^ 2 + 1) := by
        calc _ ≤ 6 * (K_c * K_c) * ((L + 1) * (L + 1)) := h6 ▸ hprod_le
          _ ≤ 6 * (K_c * K_c) * (2 * (L ^ 2 + 1)) := Nat.mul_le_mul_left _ hsq
          _ = 12 * (K_c * K_c) * (L ^ 2 + 1) := by ring
      calc L + L + ((sweepList w).length + 1) *
            (roundBound w + encBound w + (encBits (sweepList w)).length)
          ≤ 2 * (L ^ 2 + 1) + 12 * (K_c * K_c) * (L ^ 2 + 1) := by omega
        _ ≤ (12 * K_c * K_c + 10) * (L ^ 2 + 1) := by
          have : 12 * (K_c * K_c) = 12 * K_c * K_c := (Nat.mul_assoc 12 K_c K_c).symm
          rw [this]
          nlinarith
    · set L := (encList encα w).length
      have hL_sl : (encBits (sweepList w)).length ≤ K_c * (L + 1) := hK_sl w
      have hL_rb := hK_rb w
      have hL_eb := hK_eb w
      have hsum : L + L + roundBound w + encBound w + (encBits (sweepList w)).length ≤
          (3 * K_c + 2) * (L + 1) := by nlinarith
      have hle_c : 3 * K_c + 2 ≤ 12 * K_c * K_c + 10 := by nlinarith
      exact le_trans hsum (Nat.mul_le_mul_right (L + 1) hle_c)
  -- 6. Handle `w = []` via `ComputableInO.ite`!
  have hisEmpty : ComputableInO (fun w : List α => w.isEmpty) (encList encα) encBool
      (fun w => (encList encα w).length) (fun w => (encList encα w).length) :=
    ComputableInO.of_linear (@ListEncoding.isEmpty _ encα (encList encα) _)
  let emptyVal : Bool := A.acceptEmpty || decide (A.start ∈ A.accept)
  have hconst_emp := ComputableInO.const (encIn := encList encα) (encMid := encBool) emptyVal
  let dec : List α → Bool := fun w =>
    if w.isEmpty then emptyVal
    else checkAcc ((sweepList w).foldl (fun acc _ => sweepPair B acc) (initPair w)).1
  have hdec_ite := hisEmpty.ite hconst_emp hnonempty_bounds
  have hdec : ComputableInO dec (encList encα) encBool
      (fun w => (encList encα w).length ^ 2) (fun w => (encList encα w).length) := by
    refine hdec_ite.mono 3 (fun w => ?_) (fun w => ?_)
    · set L := (encList encα w).length
      have hL_le : L ≤ L ^ 2 + 1 := by
        rcases L with _ | L'
        · simp
        · nlinarith
      split_ifs <;> omega
    · split_ifs <;> omega
  refine ⟨dec, fun w => ?_, hdec⟩
  cases w with
  | nil =>
    simp only [dec, List.isEmpty_nil, ↓reduceIte, emptyVal, Bool.or_eq_true, decide_eq_true_eq,
      Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff, true_and]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨A.start, h, [], .refl⟩
    · rintro (h | ⟨qf, hqf, v, hst⟩)
      · exact Or.inl h
      · right
        obtain ⟨n, hn⟩ := Fr1TASS.exists_run_of_steps hst
        cases n with
        | zero =>
          simp only [Fr1TASS.initial_eq, List.map_nil, Fr1TASS.run_zero, Option.some.injEq] at hn
          have hq : A.start = qf := congrArg Fr1TASS.Config.state hn
          exact hq ▸ hqf
        | succ n =>
          simp [Fr1TASS.initial_eq, Fr1TASS.run_succ, Fr1TASS.step?_nil] at hn
  | cons a rest =>
    have hw_ne : a :: rest ≠ [] := List.cons_ne_nil a rest
    have hmap_ne : (a :: rest).map B.embed ≠ [] := by simp
    simp only [dec, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hfold_iter,
      sweepList, List.length_replicate, checkAcc, decide_eq_true_eq]
    rw [← hB_lang, Fr1TASS.mem_langAS, Fr1TASS.acceptsAS_iff]
    simp only [hw_ne, false_and, false_or, Fr1TASS.initial_eq]
    have hsw := (fr1tass_sweep_bound htot hne hsticky B.start hmap_ne).symm
    simp only [List.length_map] at hsw
    rw [hsw]
    constructor
    · rintro ⟨t, c, hrun, hc⟩
      exact ⟨c.state, hc, c.tape, Fr1TASS.steps_of_run hrun⟩
    · rintro ⟨q, hq, u, hsteps⟩
      obtain ⟨t, hrun⟩ := Fr1TASS.exists_run_of_steps hsteps
      exact ⟨t, ⟨q, u⟩, hrun, hq⟩

/-- **Theorem (`main.tex:399`)**: Every language accepted by a finite freezing 1-tag system with
states over a finite alphabet `α` (with any binary symbol encoding `encα : α ↪ List Bool`) belongs
to deterministic quadratic time `DTIME(n²)`. -/
theorem theorem_fr1tass_subset_dtime_sq {α Γ Q : Type} [Finite α] [Finite Γ] [Finite Q]
    (A : Fr1TASS α Γ Q) (encα : α ↪ List Bool) :
    (A.langAS : Set (List α)) ∈ DTIME (encList encα) (fun n => n ^ 2) := by
  obtain ⟨f, hf, hcomp⟩ := computableInO_fr1tass_decide A encα
  change { w : List α | w ∈ A.langAS } ∈ DTIME (encList encα) (fun n => n ^ 2)
  have hset : { w : List α | w ∈ A.langAS } = { w | f w = true } := by
    ext w
    exact (hf w).symm
  rw [hset]
  exact setOf_mem_DTIME_of_computableInO hcomp (fun _ => le_rfl)

/-- **Theorem (`main.tex:399`)**: Every language accepted by a finite freezing 1-tag system with
states over a finite alphabet `α` (with any binary symbol encoding `encα : α ↪ List Bool`) belongs
to deterministic linear space `DSPACE(n)`. -/
theorem theorem_fr1tass_subset_dspace_linear {α Γ Q : Type} [Finite α] [Finite Γ] [Finite Q]
    (A : Fr1TASS α Γ Q) (encα : α ↪ List Bool) :
    (A.langAS : Set (List α)) ∈ DSPACE (encList encα) id := by
  obtain ⟨f, hf, c, hc, -⟩ := computableInO_fr1tass_decide A encα
  change { w : List α | w ∈ A.langAS } ∈ DSPACE (encList encα) id
  have hset : { w : List α | w ∈ A.langAS } = { w | f w = true } := by
    ext w
    exact (hf w).symm
  rw [hset, mem_DSPACE_iff]
  refine ⟨c, c, fun w => c * ((encList encα w).length ^ 2 + 1),
    decidableInTimeAndSpace_iff.mpr ⟨f, ?_, fun _ => Iff.rfl⟩⟩
  refine hc.mono (fun _ => le_rfl) (fun w => ?_)
  simp only [id_eq, Nat.mul_add, Nat.mul_one]
  exact le_rfl

end Papers.arxiv_2309_02753
