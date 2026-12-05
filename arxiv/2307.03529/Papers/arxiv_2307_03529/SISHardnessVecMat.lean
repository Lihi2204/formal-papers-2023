module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, David P. Woodruff, "Improved
   Algorithms for White-Box Adversarial Streams", arXiv:2307.03529,
   https://arxiv.org/abs/2307.03529. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.SIS.Ajtai
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Papers.arxiv_2307_03529.Defs
public import Papers.arxiv_2307_03529.SISHardness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.ValMinAbs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# SIS Collision-Avoidance Lemmas for Vectors and Matrices (Lemmas 2.4 and 2.5)

This module instantiates `sis_no_encoded_collision` from `Papers.arxiv_2307_03529.SISHardness`
with explicit polynomial-time bit-string decoders to prove:

* `lem_vec` (Lemma 2.4, `lem:vec`): no `k`-sparse vector collision for `k = o(n / log n)`.
* `exists_factor_mod_prime_of_matRank_le` and `lem_mat` (Lemma 2.5, `lem:mat`): no rank-`k`
  matrix collision for `k = o(n / (√m log n))`, using exact modular factorization modulo a
  Bertrand prime `p ∈ (2β, 4β + 2]`.
-/

public section

namespace Papers.arxiv_2307_03529

open Cslib Cslib.Crypto Cslib.Probability Filter Topology Turing Turing.MultiTapeTM
open scoped BigOperators Matrix NNReal

/-! ### Part 1: Fixed-Width Bit-Slice Toolkit and Prime Selection -/

section BitToolkit

/-- Extract `len` bits starting at offset `start`. -/
@[expose] def sliceBits (w : List Bool) (start len : ℕ) : List Bool :=
  (w.drop start).take len

/-- Most-significant-first binary value of `len` bits starting at offset `start`. -/
@[expose] def sliceVal (w : List Bool) (start len : ℕ) : ℕ :=
  Cslib.BitString.binaryValue (sliceBits w start len)

/-- Decode a `(1 + magBits)`-bit sign-magnitude integer starting at offset `start`. -/
def sliceSignedInt (w : List Bool) (start magBits : ℕ) : ℤ :=
  let neg := w.getD start false
  let mag := sliceVal w (start + 1) magBits
  if neg then -(mag : ℤ) else (mag : ℤ)

/-- Encode an integer as a sign bit followed by `magBits` magnitude bits. -/
def encodeSignedInt (magBits : ℕ) (z : ℤ) : List Bool :=
  decide (z < 0) :: Cslib.BitString.binaryWord magBits z.natAbs

theorem sliceBits_concat_block {B : ℕ} (blocks : List (List Bool))
    (hlen : ∀ b ∈ blocks, b.length = B) {idx : ℕ} (hidx : idx < blocks.length) :
    sliceBits blocks.flatten (idx * B) B = blocks[idx] := by
  induction blocks generalizing idx with
  | nil => simp at hidx
  | cons hd tl ih =>
    have hhd : hd.length = B := hlen hd (by simp)
    have htl : ∀ b ∈ tl, b.length = B := fun b hb ↦ hlen b (by simp [hb])
    rcases idx with _ | idx
    · simp [sliceBits, hhd]
    · have hdrop : (hd ++ tl.flatten).drop ((idx + 1) * B) = tl.flatten.drop (idx * B) := by
        rw [List.drop_append]
        have hle : hd.length ≤ (idx + 1) * B := by rw [hhd, Nat.succ_mul]; omega
        rw [List.drop_eq_nil_of_le hle, List.nil_append, hhd, Nat.succ_mul, Nat.add_sub_cancel]
      simp only [List.flatten_cons, sliceBits, hdrop, List.getElem_cons_succ]
      exact ih htl (by simpa using hidx)

theorem length_encodeSignedInt {magBits : ℕ} {z : ℤ} (hz : z.natAbs < 2 ^ magBits) :
    (encodeSignedInt magBits z).length = 1 + magBits := by
  simp only [encodeSignedInt, List.length_cons, Cslib.BitString.length_binaryWord hz]
  omega

theorem sliceSignedInt_encodeSignedInt {magBits : ℕ} {z : ℤ}
    (hz : z.natAbs < 2 ^ magBits) (pre suf : List Bool) :
    sliceSignedInt (pre ++ encodeSignedInt magBits z ++ suf) pre.length magBits = z := by
  unfold sliceSignedInt sliceVal sliceBits
  have hget : (pre ++ encodeSignedInt magBits z ++ suf).getD pre.length false = decide (z < 0) := by
    rw [List.append_assoc, List.getD_eq_getElem?_getD,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    simp [encodeSignedInt]
  have hslice : ((pre ++ encodeSignedInt magBits z ++ suf).drop (pre.length + 1)).take magBits =
      Cslib.BitString.binaryWord magBits z.natAbs := by
    rw [List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by omega : pre.length ≤ pre.length + 1), List.nil_append,
      show pre.length + 1 - pre.length = 1 by omega]
    simp only [encodeSignedInt, List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_append_of_le_length (by rw [Cslib.BitString.length_binaryWord hz]),
      List.take_of_length_le (by rw [Cslib.BitString.length_binaryWord hz])]
  rw [hget, hslice, Cslib.BitString.binaryValue_binaryWord]
  by_cases hneg : z < 0
  · simp only [decide_eq_true hneg, ↓reduceIte]
    omega
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
    omega

theorem computableInPolyTime_sliceVal {α : Type} {encIn : α ↪ List Bool}
    {w : α → List Bool} {start len : α → ℕ}
    (hw : ComputableInPolyTime w encIn encBits)
    (hs : ComputableInPolyTime start encIn encUnary)
    (hl : ComputableInPolyTime len encIn encUnary) :
    ComputableInPolyTime (fun a ↦ sliceVal (w a) (start a) (len a)) encIn encNat := by
  unfold sliceVal sliceBits
  exact ComputableInPolyTime.bitsBinaryValue.comp
    (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw hs) hl)

theorem computableInPolyTime_sliceSignedInt {α : Type} {encIn : α ↪ List Bool}
    {w : α → List Bool} {start magBits : α → ℕ}
    (hw : ComputableInPolyTime w encIn encBits)
    (hs : ComputableInPolyTime start encIn encUnary)
    (hm : ComputableInPolyTime magBits encIn encUnary) :
    ComputableInPolyTime (fun a ↦ sliceSignedInt (w a) (start a) (magBits a)) encIn encIntBin := by
  unfold sliceSignedInt
  have hneg : ComputableInPolyTime (fun a ↦ (w a).getD (start a) false) encIn encBool :=
    ComputableInPolyTime.bitsGetDWithInput hw hs false
  have hs1 : ComputableInPolyTime (fun a ↦ start a + 1) encIn encUnary :=
    ComputableInPolyTime.unary_add.comp (hs.prod (ComputableInPolyTime.const 1))
  have hmag : ComputableInPolyTime (fun a ↦ sliceVal (w a) (start a + 1) (magBits a))
      encIn encNat := computableInPolyTime_sliceVal hw hs1 hm
  have hpos : ComputableInPolyTime (fun a ↦ (sliceVal (w a) (start a + 1) (magBits a) : ℤ))
      encIn encIntBin := ComputableInPolyTime.intBin_natCast.comp hmag
  have hnegInt : ComputableInPolyTime (fun a ↦ -(sliceVal (w a) (start a + 1) (magBits a) : ℤ))
      encIn encIntBin := by
    have h0 := ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.const (0 : ℤ)) hpos
    exact h0.of_enc_eq fun a ↦ by simp
  exact hneg.ite hnegInt hpos

/-- Smallest prime strictly greater than `b`, computed by trial division up to `2 * b + 2`. -/
def nextPrimeAfter (b : ℕ) : ℕ :=
  match (List.range (2 * b + 3)).find? fun p ↦ decide (b < p) && decide p.Prime with
  | some p => p
  | none => 2

theorem nextPrimeAfter_spec (b : ℕ) :
    (nextPrimeAfter b).Prime ∧ b < nextPrimeAfter b ∧ nextPrimeAfter b ≤ 2 * b + 2 := by
  let pred : ℕ → Bool := fun p ↦ decide (b < p) && decide p.Prime
  have hex : ∃ p ∈ List.range (2 * b + 3), pred p = true := by
    by_cases hb : b = 0
    · subst hb
      refine ⟨2, by simp, by decide⟩
    · obtain ⟨p, hp, hbp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul b hb
      refine ⟨p, List.mem_range.mpr (by omega), ?_⟩
      simp [pred, hbp, hp]
  have hne : (List.range (2 * b + 3)).find? pred ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    push Not
    rcases hex with ⟨p, hp, htest⟩
    exact ⟨p, hp, by simp [htest]⟩
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne
  have hmem : p ∈ List.range (2 * b + 3) := List.mem_of_find?_eq_some hp
  have htest : pred p = true := List.find?_some hp
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at htest
  rw [List.mem_range] at hmem
  unfold nextPrimeAfter
  change (match (List.range (2 * b + 3)).find? pred with | some p => p | none => 2).Prime ∧ _
  rw [hp]
  dsimp only
  exact ⟨htest.2, htest.1, by omega⟩

theorem computableInPolyTime_nextPrimeAfter :
    ComputableInPolyTime nextPrimeAfter encUnary encUnary := by
  have hrange : ComputableInPolyTime (fun b : ℕ ↦ List.range (2 * b + 3))
      encUnary (encList encUnary) := by
    have h2b3 : ComputableInPolyTime (fun b : ℕ ↦ 2 * b + 3) encUnary encUnary := by fun_prop
    exact ComputableInPolyTime.range.comp h2b3
  have htest : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.1 < q.2) && decide q.2.Prime)
      (encPair encUnary encUnary) encBool := by
    have hlt : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.1 < q.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    have hpr : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide q.2.Prime)
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.unary_decide_prime.comp (ComputableInPolyTime.snd encUnary encUnary)
    have hand : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
        (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
    exact hand.comp (hlt.prod hpr)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun b p ↦ decide (b < p) && decide p.Prime) hrange htest
  have helim := ComputableInPolyTime.optionElimWithInput
    (body := fun (_ : ℕ) (p : ℕ) ↦ p) hfind (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.snd encUnary encUnary)
  refine helim.of_enc_eq fun b ↦ ?_
  unfold nextPrimeAfter
  cases (List.range (2 * b + 3)).find? fun p ↦ decide (b < p) && decide p.Prime <;> rfl

/-- Centered integer lift of a residue `r < p`: returns `r` if `2 * r ≤ p`, else `r - p`. -/
def centeredLift (p r : ℕ) : ℤ :=
  if 2 * r ≤ p then (r : ℤ) else (r : ℤ) - (p : ℤ)

theorem centeredLift_eq_valMinAbs {p : ℕ} [NeZero p] (x : ZMod p) :
    centeredLift p x.val = x.valMinAbs := by
  cases p with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    unfold centeredLift ZMod.valMinAbs
    by_cases h : x.val ≤ (m + 1) / 2
    · have h2 : 2 * x.val ≤ m + 1 := by omega
      simp [h, h2]
    · have h2 : ¬ 2 * x.val ≤ m + 1 := by omega
      simp [h, h2]

theorem computableInPolyTime_centeredLift :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ centeredLift p.1 p.2)
      (encPair encNat encNat) encIntBin := by
  unfold centeredLift
  have hp := ComputableInPolyTime.id' (encIn := encPair encNat encNat)
  have h2r : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 * p.2) (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hp.snd'
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (2 * p.2 ≤ p.1))
      (encPair encNat encNat) encBool :=
    ComputableInPolyTime.binary_le' h2r hp.fst'
  have hrZ := ComputableInPolyTime.intBin_natCast.comp hp.snd'
  have hpZ := ComputableInPolyTime.intBin_natCast.comp hp.fst'
  have hsub := ComputableInPolyTime.intBin_sub' hrZ hpZ
  exact hcond.ite_decide hrZ hsub

theorem clog_two_add_one_bound {a b : ℕ} (ha : a ≤ b) :
    a < 2 ^ Nat.clog 2 (b + 1) := by
  have h := Nat.le_pow_clog one_lt_two (b + 1)
  omega

theorem isLittleOOf_id_of_clog_poly {f g₁ g₂ : ℕ → ℕ} (K₁ K₂ : ℕ)
    (hf : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, (f n : ℝ) * Real.log n ≤ c * (n : ℝ))
    (hg₁ : PolynomiallyBounded g₁) (hg₂ : PolynomiallyBounded g₂) :
    IsLittleOOf (fun n ↦ f n * (K₁ * Nat.clog 2 (g₁ n + 1) + K₂ * Nat.clog 2 (g₂ n + 1) + 2))
      id := by
  have hg : PolynomiallyBounded (fun n ↦ g₁ n + g₂ n) := hg₁.add hg₂
  have hmain := isLittleOOf_id_of_mul_log 2 hf hg
  have hscaled := isLittleOOf_const_mul (K₁ + K₂ + 1) hmain
  refine isLittleOOf_mono (Eventually.of_forall fun n ↦ ?_) hscaled
  have h1 : Nat.clog 2 (g₁ n + 1) ≤ Nat.clog 2 (g₁ n + g₂ n + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have h2 : Nat.clog 2 (g₂ n + 1) ≤ Nat.clog 2 (g₁ n + g₂ n + 2) :=
    Nat.clog_mono_right 2 (by omega)
  have h3 : K₁ * Nat.clog 2 (g₁ n + 1) + K₂ * Nat.clog 2 (g₂ n + 1) + 2 ≤
      (K₁ + K₂ + 1) * (Nat.clog 2 (g₁ n + g₂ n + 2) + 2) := by nlinarith
  have h4 := Nat.mul_le_mul_left (f n) h3
  have h5 : f n * ((K₁ + K₂ + 1) * (Nat.clog 2 (g₁ n + g₂ n + 2) + 2)) =
      (K₁ + K₂ + 1) * (f n * (Nat.clog 2 (g₁ n + g₂ n + 2) + 2)) := by ring
  omega

theorem sum_sq_sub_le_of_entryBound {m β_in β : ℕ} {x y : Fin m → ℤ}
    (hx : InEntryBound β_in x) (hy : InEntryBound β_in y)
    (hβ : 4 * m * β_in ^ 2 ≤ β ^ 2) :
    ∑ j : Fin m, (x j - y j) ^ 2 ≤ (β : ℤ) ^ 2 := by
  have hterm : ∀ j : Fin m, (x j - y j) ^ 2 ≤ (2 * (β_in : ℤ)) ^ 2 := by
    intro j
    have h1 := hx j
    have h2 := hy j
    have habs : |x j - y j| ≤ 2 * (β_in : ℤ) := by
      calc |x j - y j| ≤ |x j| + |y j| := abs_sub _ _
        _ ≤ (β_in : ℤ) + (β_in : ℤ) := add_le_add h1 h2
        _ = 2 * (β_in : ℤ) := by ring
    nlinarith [sq_abs (x j - y j), abs_nonneg (x j - y j)]
  calc ∑ j : Fin m, (x j - y j) ^ 2
      ≤ ∑ _j : Fin m, (2 * (β_in : ℤ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (m : ℤ) * (4 * (β_in : ℤ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ = ((4 * m * β_in ^ 2 : ℕ) : ℤ) := by push_cast; ring
    _ ≤ ((β ^ 2 : ℕ) : ℤ) := by exact_mod_cast hβ
    _ = (β : ℤ) ^ 2 := by push_cast; rfl

end BitToolkit

/-! ### Part 2: Lemma 2.4 (`lem:vec`) — Sparse Vector Collision Avoidance -/

section LemmaVec

/-- Fixed-width slot decoder for `k`-sparse vectors of length `m`. -/
def decodeSparseVec (m k idxBits magBits : ℕ) (w : List Bool) : List ℤ :=
  let slotW := 1 + idxBits + 1 + magBits
  (List.range m).map fun j ↦
    match (List.range k).find? fun s ↦
      let off := s * slotW
      w.getD off false && decide (sliceVal w (off + 1) idxBits = j) with
    | some s => sliceSignedInt w (s * slotW + 1 + idxBits) magBits
    | none => 0

theorem computableInPolyTime_decodeSparseVec :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ × ℕ) × List Bool ↦
        decodeSparseVec p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encBits)
      (encList encIntBin) := by
  let encP := encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encBits
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hrange_m := ComputableInPolyTime.range.comp hp.fst'.fst'
  let coordFn : ((ℕ × ℕ × ℕ × ℕ) × List Bool) → ℕ → ℤ := fun p j ↦
    let slotW := 1 + p.1.2.2.1 + 1 + p.1.2.2.2
    match (List.range p.1.2.1).find? fun s ↦
      p.2.getD (s * slotW) false && decide (sliceVal p.2 (s * slotW + 1) p.1.2.2.1 = j) with
    | some s => sliceSignedInt p.2 (s * slotW + 1 + p.1.2.2.1) p.1.2.2.2
    | none => 0
  have hcoord : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ ↦ coordFn q.1 q.2)
      (encPair encP encUnary) encIntBin := by
    let encQ := encPair encP encUnary
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hrange_k := ComputableInPolyTime.range.comp hq.fst'.fst'.snd'.fst'
    let testFn : (((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ) → ℕ → Bool := fun q s ↦
      let slotW := 1 + q.1.1.2.2.1 + 1 + q.1.1.2.2.2
      q.1.2.getD (s * slotW) false && decide (sliceVal q.1.2 (s * slotW + 1) q.1.1.2.2.1 = q.2)
    have htest : ComputableInPolyTime
        (fun r : (((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦ testFn r.1 r.2)
        (encPair encQ encUnary) encBool := by
      let encR := encPair encQ encUnary
      have hr := ComputableInPolyTime.id' (encIn := encR)
      have hidxB := hr.fst'.fst'.fst'.snd'.snd'.fst'
      have hmagB := hr.fst'.fst'.fst'.snd'.snd'.snd'
      have hw := hr.fst'.fst'.snd'
      have hj := hr.fst'.snd'
      have hs := hr.snd'
      have hslotW : ComputableInPolyTime
          (fun r : (((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦
            1 + r.1.1.1.2.2.1 + 1 + r.1.1.1.2.2.2) encR encUnary := by fun_prop
      have hoff := ComputableInPolyTime.unary_mul.comp (hs.prod hslotW)
      have hact := ComputableInPolyTime.bitsGetDWithInput hw hoff false
      have hoff1 := ComputableInPolyTime.unary_add.comp (hoff.prod (ComputableInPolyTime.const 1))
      have hval := computableInPolyTime_sliceVal hw hoff1 hidxB
      have hjBin := ComputableInPolyTime.unary_to_binary.comp hj
      have heq := ComputableInPolyTime.decide_eq' hval hjBin
      have hand : ComputableInPolyTime (fun p : Bool × Bool ↦ p.1 && p.2)
          (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
      exact hand.comp (hact.prod heq)
    have hfind := ComputableInPolyTime.findWithInput (test := testFn) hrange_k htest
    let someBody : (((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ) → ℕ → ℤ := fun q s ↦
      sliceSignedInt q.1.2
        (s * (1 + q.1.1.2.2.1 + 1 + q.1.1.2.2.2) + 1 + q.1.1.2.2.1) q.1.1.2.2.2
    have hsome : ComputableInPolyTime
        (fun r : (((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦ someBody r.1 r.2)
        (encPair encQ encUnary) encIntBin := by
      let encR := encPair encQ encUnary
      have hr := ComputableInPolyTime.id' (encIn := encR)
      have hidxB := hr.fst'.fst'.fst'.snd'.snd'.fst'
      have hmagB := hr.fst'.fst'.fst'.snd'.snd'.snd'
      have hw := hr.fst'.fst'.snd'
      have hs := hr.snd'
      have hslotW : ComputableInPolyTime
          (fun r : (((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦
            1 + r.1.1.1.2.2.1 + 1 + r.1.1.1.2.2.2) encR encUnary := by fun_prop
      have hm1 := ComputableInPolyTime.unary_mul.comp (hs.prod hslotW)
      have ha1 := ComputableInPolyTime.unary_add.comp (hm1.prod (ComputableInPolyTime.const 1))
      have hstart := ComputableInPolyTime.unary_add.comp (ha1.prod hidxB)
      exact computableInPolyTime_sliceSignedInt hw hstart hmagB
    have helim := ComputableInPolyTime.optionElimWithInput (body := someBody)
      hfind (ComputableInPolyTime.const (0 : ℤ)) hsome
    refine helim.of_enc_eq fun q ↦ ?_
    dsimp only [Function.comp_def, coordFn, testFn, someBody]
    cases (List.range q.1.1.2.1).find? _ <;> rfl
  exact (ComputableInPolyTime.mapWithInput (f := coordFn) hrange_m hcoord).of_enc_eq fun _ ↦ rfl

theorem exists_encode_sparseVec {m k β : ℕ} (y : Fin m → ℤ)
    (hyb : InEntryBound β y) (hys : IsKSparse k y) :
    ∃ w : List Bool,
      w.length = k * (1 + Nat.clog 2 (m + 1) + 1 + Nat.clog 2 (β + 1)) ∧
      ∀ j : Fin m,
        (decodeSparseVec m k (Nat.clog 2 (m + 1)) (Nat.clog 2 (β + 1)) w).getD j.val 0 = y j := by
  let idxB := Nat.clog 2 (m + 1)
  let magB := Nat.clog 2 (β + 1)
  let slotW := 1 + idxB + 1 + magB
  let supp := (vecSupport y).toList
  have hsupp_len : supp.length ≤ k := by
    have : supp.length = (vecSupport y).card := Finset.length_toList _
    rw [this]
    exact hys
  have hsupp_nodup : supp.Nodup := Finset.nodup_toList (vecSupport y)
  let encodeSlot : Option (Fin m) → List Bool
    | some idx =>
      true :: Cslib.BitString.binaryWord idxB idx.val ++ encodeSignedInt magB (y idx)
    | none => List.replicate slotW false
  let slots : List (Option (Fin m)) :=
    supp.map some ++ List.replicate (k - supp.length) none
  have hslots_len : slots.length = k := by
    simp only [slots, List.length_append, List.length_map, List.length_replicate]
    omega
  have hslot_len : ∀ o ∈ slots, (encodeSlot o).length = slotW := by
    intro o ho
    cases o with
    | none => simp [encodeSlot]
    | some idx =>
      have hidx : idx.val < 2 ^ idxB := clog_two_add_one_bound (Nat.le_of_lt idx.isLt)
      have hmag : (y idx).natAbs < 2 ^ magB :=
        clog_two_add_one_bound (Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hyb idx))
      simp only [encodeSlot, List.length_append, List.length_cons,
        Cslib.BitString.length_binaryWord hidx, length_encodeSignedInt hmag]
      omega
  let blocks : List (List Bool) := slots.map encodeSlot
  let w : List Bool := blocks.flatten
  have hblocks_len : ∀ b ∈ blocks, b.length = slotW := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨o, ho, rfl⟩
    exact hslot_len o ho
  have hw_len : w.length = k * slotW := by
    have hsum : (blocks.map List.length).sum = blocks.length * slotW := by
      have : blocks.map List.length = List.replicate blocks.length slotW := by
        apply List.ext_getElem (by simp)
        intro i hi₁ _
        have hi : i < blocks.length := by simpa using hi₁
        simp only [List.getElem_map, List.getElem_replicate]
        exact hblocks_len blocks[i] (List.getElem_mem hi)
      rw [this, List.sum_replicate, smul_eq_mul]
    simp only [w, List.length_flatten, hsum, blocks, List.length_map, hslots_len]
  have hslot_prop : ∀ (s : ℕ) (hs : s < k),
      (slots[s]'(by omega) = none → w.getD (s * slotW) false = false) ∧
      (∀ idx : Fin m, slots[s]'(by omega) = some idx →
        w.getD (s * slotW) false = true ∧
        sliceVal w (s * slotW + 1) idxB = idx.val ∧
        sliceSignedInt w (s * slotW + 1 + idxB) magB = y idx) := by
    intro s hs
    have hs' : s < blocks.length := by simpa [blocks, hslots_len] using hs
    have hsplit : w = (blocks.take s).flatten ++ (blocks[s] ++ (blocks.drop (s + 1)).flatten) := by
      have hb : blocks = blocks.take s ++ (blocks[s] :: blocks.drop (s + 1)) := by
        simp
      conv_lhs => rw [show w = blocks.flatten from rfl, hb]
      rw [List.flatten_append, List.flatten_cons]
    have hpre_len : (blocks.take s).flatten.length = s * slotW := by
      have hlen_take : ∀ b ∈ blocks.take s, b.length = slotW :=
        fun b hb ↦ hblocks_len b (List.mem_of_mem_take hb)
      have : (blocks.take s).map List.length = List.replicate s slotW := by
        apply List.ext_getElem (by simp; omega)
        intro i hi₁ _
        have hi : i < (blocks.take s).length := by simpa using hi₁
        simp only [List.getElem_map, List.getElem_replicate]
        exact hlen_take _ (List.getElem_mem hi)
      rw [List.length_flatten, this, List.sum_replicate, smul_eq_mul]
    have hblk : blocks[s] = encodeSlot (slots[s]'(by omega)) := by simp [blocks]
    refine ⟨fun hso ↦ ?_, fun idx hso ↦ ?_⟩
    · rw [hso] at hblk
      rw [hsplit, hblk, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hpre_len, Nat.sub_self]
      have hslotW_pos : 0 < slotW := by omega
      cases hsw : slotW with
      | zero => omega
      | succ m' => simp [encodeSlot, hsw]
    · rw [hso] at hblk
      have hidx : idx.val < 2 ^ idxB := clog_two_add_one_bound (Nat.le_of_lt idx.isLt)
      have hmag : (y idx).natAbs < 2 ^ magB :=
        clog_two_add_one_bound (Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hyb idx))
      refine ⟨?_, ?_, ?_⟩
      · rw [hsplit, hblk, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hpre_len, Nat.sub_self]
        simp [encodeSlot]
      · unfold sliceVal sliceBits
        rw [hsplit, hblk, List.drop_append,
          List.drop_eq_nil_of_le (by omega : (blocks.take s).flatten.length ≤ s * slotW + 1),
          List.nil_append, hpre_len, show s * slotW + 1 - s * slotW = 1 by omega]
        simp only [encodeSlot, List.cons_append, List.drop_succ_cons, List.drop_zero,
          List.append_assoc,
          List.take_append_of_le_length (by rw [Cslib.BitString.length_binaryWord hidx]),
          List.take_of_length_le (by rw [Cslib.BitString.length_binaryWord hidx]),
          Cslib.BitString.binaryValue_binaryWord]
      · have hpre2 : w = ((blocks.take s).flatten ++
            (true :: Cslib.BitString.binaryWord idxB idx.val)) ++
            encodeSignedInt magB (y idx) ++ (blocks.drop (s + 1)).flatten := by
          rw [hsplit, hblk]
          simp [encodeSlot, List.append_assoc]
        have hlen2 : ((blocks.take s).flatten ++
            (true :: Cslib.BitString.binaryWord idxB idx.val)).length = s * slotW + 1 + idxB := by
          simp only [List.length_append, hpre_len, List.length_cons,
            Cslib.BitString.length_binaryWord hidx]
          omega
        rw [hpre2, ← hlen2]
        exact sliceSignedInt_encodeSignedInt hmag _ _
  refine ⟨w, hw_len, fun j ↦ ?_⟩
  rw [decodeSparseVec, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range j.isLt]
  simp only [Option.map_some, Option.getD_some]
  by_cases hj0 : y j = 0
  · have hnone : ((List.range k).find? fun s ↦
        w.getD (s * slotW) false && decide (sliceVal w (s * slotW + 1) idxB = j.val)) = none := by
      rw [List.find?_eq_none]
      intro s hs
      have hsk : s < k := List.mem_range.mp hs
      have hsp := hslot_prop s hsk
      cases hso : slots[s]'(by omega) with
      | none =>
        have hfalse := hsp.1 hso
        rw [hfalse]
        simp
      | some idx =>
        have hsome := hsp.2 idx hso
        have hidx_mem : idx ∈ supp := by
          have : some idx ∈ slots := hso ▸ List.getElem_mem _
          simp only [slots, List.mem_append, List.mem_map, List.mem_replicate] at this
          rcases this with ⟨idx', hidx', hEq⟩ | ⟨_, hEq⟩
          · exact Option.some.inj hEq ▸ hidx'
          · cases hEq
        have hidx_ne0 : y idx ≠ 0 := mem_vecSupport.mp (Finset.mem_toList.mp hidx_mem)
        have hne : idx.val ≠ j.val := fun hval ↦ hidx_ne0 (by
          have : idx = j := Fin.ext hval
          rw [this, hj0])
        rw [hsome.1, hsome.2.1]
        simp [hne]
    rw [hnone, hj0]
  · have hj_mem : j ∈ supp := Finset.mem_toList.mpr (mem_vecSupport.mpr hj0)
    obtain ⟨s, hs_lt, hs_eq⟩ := List.getElem_of_mem hj_mem
    have hsk : s < k := lt_of_lt_of_le hs_lt hsupp_len
    have hs_slot : slots[s]'(by omega) = some j := by
      have hlt_map : s < (supp.map some).length := by simpa using hs_lt
      have hlt_app : s < (supp.map some ++ List.replicate (k - supp.length) none).length := by
        simpa [slots] using show s < slots.length by omega
      change (supp.map some ++ List.replicate (k - supp.length) none)[s]'hlt_app = some j
      rw [List.getElem_append_left hlt_map, List.getElem_map, hs_eq]
    have hsp := (hslot_prop s hsk).2 j hs_slot
    have hfind : ((List.range k).find? fun t ↦
        w.getD (t * slotW) false && decide (sliceVal w (t * slotW + 1) idxB = j.val)) = some s := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by rw [hsp.1, hsp.2.1]; simp, s, by simp [hsk], by simp, fun t ht ↦ ?_⟩
      simp only [List.getElem_range]
      have htk : t < k := lt_trans ht hsk
      have htp := hslot_prop t htk
      cases hto : slots[t]'(by omega) with
      | none =>
        have hfalse := htp.1 hto
        rw [hfalse]
        simp
      | some idx =>
        have htsome := htp.2 idx hto
        have ht_supp : t < supp.length := by
          by_contra hge
          have hge' : (supp.map some).length ≤ t := by simp; omega
          have hlt_app : t < (supp.map some ++ List.replicate (k - supp.length) none).length := by
            simpa [slots] using show t < slots.length by omega
          have hnone_t : slots[t]'(by omega) = none := by
            change (supp.map some ++ List.replicate (k - supp.length) none)[t]'hlt_app = none
            rw [List.getElem_append_right hge']
            simp
          rw [hto] at hnone_t
          cases hnone_t
        have hidx_eq : supp[t]'ht_supp = idx := by
          have hlt_map : t < (supp.map some).length := by simpa using ht_supp
          have hlt_app : t < (supp.map some ++ List.replicate (k - supp.length) none).length := by
            simpa [slots] using show t < slots.length by omega
          have hslot_t : slots[t]'(by omega) = some (supp[t]'ht_supp) := by
            change (supp.map some ++ List.replicate (k - supp.length) none)[t]'hlt_app = _
            rw [List.getElem_append_left hlt_map, List.getElem_map]
          rw [hto] at hslot_t
          exact Option.some.inj hslot_t.symm
        have hne_idx : idx ≠ j := by
          intro heq
          have : supp[t]'ht_supp = supp[s]'hs_lt := by rw [hidx_eq, heq, hs_eq]
          have := (List.Nodup.getElem_inj_iff hsupp_nodup).mp this
          omega
        have hne_val : idx.val ≠ j.val := fun hv ↦ hne_idx (Fin.ext hv)
        rw [htsome.1, htsome.2.1]
        simp [hne_val]
    rw [hfind]
    exact hsp.2.2

/-- **Lemma 2.4 (`lem:vec`)**: Under Assumption 2.3 (`ExponentialSISHardness P`), for any
`o(2^n)`-time adversary generating `x ∈ [-β_in(n), β_in(n)]^{m(n)}` given a uniformly random
`A ∈ ℤ_q^{n × m}`, with probability at least `1 - negl(n)` there is no `k(n)`-sparse vector
`y ∈ [-β_in(n), β_in(n)]^{m(n)}` such that `x ≠ y (mod q)` and `Ax = Ay (mod q)`, provided
`k(n) ∈ o(n / log n)`. -/
theorem lem_vec
    (P : SISParams) (hP : IsPolySISParams P) (hSIS : ExponentialSISHardness P)
    (hm_comp : ComputableInPolyTime P.m encUnary encUnary)
    (hq_comp : ComputableInPolyTime P.q encUnary encNat)
    (hβ_comp : ComputableInPolyTime P.β encUnary encNat)
    {β_in k : ℕ → ℕ}
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encNat)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hk_o : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, (k n : ℝ) * Real.log n ≤ c * (n : ℝ))
    (hnorm_le : ∀ n, 4 * P.m n * (β_in n) ^ 2 ≤ (P.β n) ^ 2)
    (Gen : (n : ℕ) → Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)) →
      ProbComp (Fin (P.m n) → ℤ))
    (hGen_bound : ∀ n A x, x ∈ (ProbComp.eval (Gen n A)).support → InEntryBound (β_in n) x)
    {t_adv : ℕ → ℕ} (ht_adv : IsSubexpStep t_adv)
    (hGen_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_adv x.secParam)
      (fun x ↦ SIS.encodeVec <$> Gen x.secParam x.matrix)) :
    Negligible fun n ↦ Game.succProbability (ProbComp.eval do
      let A ← ProbComp.uniform (Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)))
      let x ← Gen n A
      return @decide (∃ y : Fin (P.m n) → ℤ,
        InEntryBound (β_in n) y ∧ IsKSparse (k n) y ∧
        (Int.cast ∘ x : Fin (P.m n) → ZMod (P.q n)) ≠ Int.cast ∘ y ∧
        ajtaiHash A x = ajtaiHash A y) (Classical.propDecidable _)) := by
  let idxB : ℕ → ℕ := fun n ↦ Nat.clog 2 (P.m n + 1)
  let magB : ℕ → ℕ := fun n ↦ Nat.clog 2 (β_in n + 1)
  let width : ℕ → ℕ := fun n ↦ k n * (1 + idxB n + 1 + magB n)
  let decode : P.Input × List Bool → List ℤ := fun p ↦
    decodeSparseVec (P.m p.1.secParam) (k p.1.secParam)
      (idxB p.1.secParam) (magB p.1.secParam) p.2
  have hidxB_comp : ComputableInPolyTime idxB encUnary encUnary := by
    have hm1 : ComputableInPolyTime (fun n ↦ P.m n + 1) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp (hm_comp.prod (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.binary_clog_two.comp hm1
  have hmagB_comp : ComputableInPolyTime magB encUnary encUnary := by
    have hb1 : ComputableInPolyTime (fun n ↦ β_in n + 1) encUnary encNat :=
      ComputableInPolyTime.binary_add' hβ_in_comp (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.binary_clog_two.comp hb1
  have hwidth_comp : ComputableInPolyTime width encUnary encUnary := by
    have hslot : ComputableInPolyTime (fun n ↦ 1 + idxB n + 1 + magB n) encUnary encUnary := by
      have ha1 := ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.const 1).prod hidxB_comp)
      have ha2 := ComputableInPolyTime.unary_add.comp (ha1.prod (ComputableInPolyTime.const 1))
      exact ComputableInPolyTime.unary_add.comp (ha2.prod hmagB_comp)
    exact ComputableInPolyTime.unary_mul.comp (hk_comp.prod hslot)
  have hwidth_o : IsLittleOOf width id := by
    have h := isLittleOOf_id_of_clog_poly 1 1 hk_o hP.m_poly hβ_in_poly
    refine isLittleOOf_mono (Eventually.of_forall fun n ↦ ?_) h
    dsimp only [width, idxB, magB]
    have : 1 + Nat.clog 2 (P.m n + 1) + 1 + Nat.clog 2 (β_in n + 1) =
        1 * Nat.clog 2 (P.m n + 1) + 1 * Nat.clog 2 (β_in n + 1) + 2 := by omega
    rw [this]
  have hdec_comp : ComputableInPolyTime decode (encPair P.encInput (encList encBool))
      (encList encIntBin) := by
    have hp := ComputableInPolyTime.id' (encIn := encPair P.encInput (encList encBool))
    have hsec := SISParams.computableInPolyTime_secParam.comp hp.fst'
    have hparams := (hm_comp.comp hsec).prod
      ((hk_comp.comp hsec).prod ((hidxB_comp.comp hsec).prod (hmagB_comp.comp hsec)))
    have hbits := ComputableInPolyTime.listToBits.comp hp.snd'
    exact computableInPolyTime_decodeSparseVec.comp (hparams.prod hbits)
  have hmain := sis_no_encoded_collision P hP hSIS hm_comp hq_comp hβ_comp hβ_in_poly
    Gen hGen_bound ht_adv hGen_time
    (Cand := fun n ↦ { y : Fin (P.m n) → ℤ | InEntryBound (β_in n) y ∧ IsKSparse (k n) y })
    width hwidth_comp hwidth_o decode hdec_comp
    (fun n _ y ⟨hyb, hys⟩ ↦ exists_encode_sparseVec y hyb hys)
    (fun n x y hxb ⟨hyb, _⟩ ↦ sum_sq_sub_le_of_entryBound hxb hyb (hnorm_le n))
  refine negligible_of_le hmain fun n ↦ ?_
  refine le_of_eq (congrArg (fun p ↦ Game.succProbability (ProbComp.eval p)) ?_)
  congr 1
  funext A
  congr 1
  funext x
  congr 1
  refine decide_eq_decide.mpr ?_
  simp only [Set.mem_ofPred_eq, and_assoc]

end LemmaVec

/-! ### Part 3: Lemma 2.5 (`lem:mat`) — Low-Rank Matrix Collision Avoidance -/

section LemmaMat

/-- Exact modular low-rank factorization: every `d × d` integer matrix `Y` with entries in
`[-β, β]` and real rank at most `k` factors modulo any prime `p > 2β` as `U * V` with
`U ∈ ℤ_p^{d × k}` and `V ∈ ℤ_p^{k × d}`, and centered lifting of `U * V` recovers `Y`
entrywise. -/
theorem exists_factor_mod_prime_of_matRank_le {d k β p : ℕ} (hp : p.Prime) (h2β : 2 * β < p)
    (Y : Matrix (Fin d) (Fin d) ℤ) (hYb : MatInEntryBound β Y) (hYr : matRank Y ≤ k) :
    ∃ (U : Matrix (Fin d) (Fin k) (ZMod p)) (V : Matrix (Fin k) (Fin d) (ZMod p)),
      ∀ i j, ((U * V) i j).valMinAbs = Y i j := by
  have : Fact p.Prime := ⟨hp⟩
  have hrank_mod : (Y.map (Int.cast : ℤ → ZMod p)).rank ≤ k := by
    rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro r c
    have hR : ((Y.map (Int.cast : ℤ → ℝ)).submatrix r c).det = 0 :=
      (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp hYr) r c
    have hZ : (Y.submatrix r c).det = 0 := by
      apply Int.cast_injective (α := ℝ)
      change (Int.castRingHom ℝ) (Y.submatrix r c).det = (Int.castRingHom ℝ) 0
      rw [map_zero, RingHom.map_det]
      simpa only [RingHom.mapMatrix_apply, Matrix.submatrix_map, Int.coe_castRingHom] using hR
    have hMod : ((Int.castRingHom (ZMod p)).mapMatrix (Y.submatrix r c)).det = 0 := by
      rw [← RingHom.map_det, hZ, map_zero]
    simpa only [RingHom.mapMatrix_apply, Matrix.submatrix_map, Int.coe_castRingHom] using hMod
  obtain ⟨U, V, hUV⟩ := Matrix.exists_eq_mul_of_rank_le _ hrank_mod
  refine ⟨U, V, fun i j ↦ ?_⟩
  have hij : (U * V) i j = (Y i j : ZMod p) := by
    have := congrFun (congrFun hUV.symm i) j
    simpa only [Matrix.map_apply] using this
  rw [hij]
  have hnat : 2 * (Y i j).natAbs < p := by
    have hle : (Y i j).natAbs ≤ β := Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hYb i j)
    omega
  exact TauCeti.ZMod.valMinAbs_intCast_of_two_mul_natAbs_lt hnat

/-- Fixed-width modular factor decoder for `d × d` rank-`k` matrices. -/
def decodeLowRankMat (d k p pBits : ℕ) (w : List Bool) : List ℤ :=
  (List.range (d * d)).map fun flat ↦
    let i := flat / d
    let j := flat % d
    let dot := ((List.range k).map fun t ↦
      (sliceVal w ((i * k + t) * pBits) pBits *
        sliceVal w ((d * k + t * d + j) * pBits) pBits) % p).sum % p
    centeredLift p dot

theorem computableInPolyTime_decodeLowRankMat :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ × ℕ) × List Bool ↦
        decodeLowRankMat q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encNat encUnary))) encBits)
      (encList encIntBin) := by
  let encP := encPair (encPair encUnary (encPair encUnary (encPair encNat encUnary))) encBits
  have hp := ComputableInPolyTime.id' (encIn := encP)
  have hd := hp.fst'.fst'
  have hdd := ComputableInPolyTime.unary_mul.comp (hd.prod hd)
  have hrange := ComputableInPolyTime.range.comp hdd
  let coordFn : ((ℕ × ℕ × ℕ × ℕ) × List Bool) → ℕ → ℤ := fun q flat ↦
    let d := q.1.1
    let k := q.1.2.1
    let p := q.1.2.2.1
    let pBits := q.1.2.2.2
    let dot := ((List.range k).map fun t ↦
      (sliceVal q.2 ((flat / d * k + t) * pBits) pBits *
        sliceVal q.2 ((d * k + t * d + flat % d) * pBits) pBits) % p).sum % p
    centeredLift p dot
  have hcoord : ComputableInPolyTime
      (fun r : ((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ ↦ coordFn r.1 r.2)
      (encPair encP encUnary) encIntBin := by
    let encR := encPair encP encUnary
    have hr := ComputableInPolyTime.id' (encIn := encR)
    have hrange_k := ComputableInPolyTime.range.comp hr.fst'.fst'.snd'.fst'
    let termFn : (((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ) → ℕ → ℕ := fun r t ↦
      let d := r.1.1.1
      let k := r.1.1.2.1
      let p := r.1.1.2.2.1
      let pBits := r.1.1.2.2.2
      (sliceVal r.1.2 ((r.2 / d * k + t) * pBits) pBits *
        sliceVal r.1.2 ((d * k + t * d + r.2 % d) * pBits) pBits) % p
    have hterm : ComputableInPolyTime
        (fun s : (((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ) × ℕ ↦ termFn s.1 s.2)
        (encPair encR encUnary) encNat := by
      let encS := encPair encR encUnary
      have hs := ComputableInPolyTime.id' (encIn := encS)
      have hdS := hs.fst'.fst'.fst'.fst'
      have hkS := hs.fst'.fst'.fst'.snd'.fst'
      have hpS := hs.fst'.fst'.fst'.snd'.snd'.fst'
      have hpBS := hs.fst'.fst'.fst'.snd'.snd'.snd'
      have hwS := hs.fst'.fst'.snd'
      have hflatS := hs.fst'.snd'
      have htS := hs.snd'
      have hiS := ComputableInPolyTime.unary_div.comp (hflatS.prod hdS)
      have hjS := ComputableInPolyTime.unary_mod.comp (hflatS.prod hdS)
      have huOff := ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp (hiS.prod hkS)).prod htS)).prod hpBS)
      have hdk := ComputableInPolyTime.unary_mul.comp (hdS.prod hkS)
      have htd := ComputableInPolyTime.unary_mul.comp (htS.prod hdS)
      have hvOff := ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_add.comp (hdk.prod htd)).prod hjS)).prod hpBS)
      have hu := computableInPolyTime_sliceVal hwS huOff hpBS
      have hv := computableInPolyTime_sliceVal hwS hvOff hpBS
      exact ComputableInPolyTime.binary_mod.comp
        ((ComputableInPolyTime.binary_mul' hu hv).prod hpS)
    have hterms := ComputableInPolyTime.mapWithInput (f := termFn) hrange_k hterm
    have htermsZ := (ComputableInPolyTime.map ComputableInPolyTime.intBin_natCast).comp hterms
    have hsumZ := ComputableInPolyTime.intBin_sum.comp htermsZ
    have hpR := hr.fst'.fst'.snd'.snd'.fst'
    have hdot := ComputableInPolyTime.intBin_emodNat' hsumZ hpR
    have hdot_eq : ComputableInPolyTime
        (fun r : ((ℕ × ℕ × ℕ × ℕ) × List Bool) × ℕ ↦
          ((List.range r.1.1.2.1).map (termFn r)).sum % r.1.1.2.2.1) encR encNat := by
      refine hdot.of_enc_eq fun r ↦ ?_
      congr 1
      have hsum_cast : ∀ (l : List ℕ) (p : ℕ),
          (((l.map fun x : ℕ ↦ (x : ℤ)).sum) % (p : ℤ)).toNat = l.sum % p := by
        intro l p
        have hs : (l.map fun x : ℕ ↦ (x : ℤ)).sum = (l.sum : ℤ) := by
          induction l with
          | nil => rfl
          | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.cast_add]
        rw [hs, ← Int.natCast_emod, Int.toNat_natCast]
      exact (hsum_cast _ _).symm
    exact (computableInPolyTime_centeredLift.comp (hpR.prod hdot_eq)).of_enc_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.mapWithInput (f := coordFn) hrange hcoord).of_enc_eq fun _ ↦ rfl

theorem exists_encode_lowRankMat {d k β : ℕ} (Y : Matrix (Fin d) (Fin d) ℤ)
    (hYb : MatInEntryBound β Y) (hYr : matRank Y ≤ k) :
    let p := nextPrimeAfter (2 * β)
    let pBits := Nat.clog 2 (p + 1)
    ∃ w : List Bool, w.length = 2 * d * k * pBits ∧
      ∀ idx : Fin (d * d),
        (decodeLowRankMat d k p pBits w).getD idx.val 0 = matToVec Y idx := by
  intro p pBits
  obtain ⟨hp_prime, h2β_lt, _⟩ := nextPrimeAfter_spec (2 * β)
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  obtain ⟨U, V, hUV⟩ := exists_factor_mod_prime_of_matRank_le hp_prime h2β_lt Y hYb hYr
  let uBlocks : List (List Bool) := (List.range (d * k)).map fun pos ↦
    if hi : pos / k < d then
      if ht : pos % k < k then Cslib.BitString.binaryWord pBits (U ⟨pos / k, hi⟩ ⟨pos % k, ht⟩).val
      else List.replicate pBits false
    else List.replicate pBits false
  let vBlocks : List (List Bool) := (List.range (k * d)).map fun pos ↦
    if ht : pos / d < k then
      if hj : pos % d < d then Cslib.BitString.binaryWord pBits (V ⟨pos / d, ht⟩ ⟨pos % d, hj⟩).val
      else List.replicate pBits false
    else List.replicate pBits false
  let blocks := uBlocks ++ vBlocks
  let w := blocks.flatten
  have hblocks_len : ∀ b ∈ blocks, b.length = pBits := by
    intro b hb
    simp only [blocks, List.mem_append] at hb
    rcases hb with hb | hb
    · rcases List.mem_map.mp hb with ⟨pos, _, rfl⟩
      split_ifs with hi ht
      · exact Cslib.BitString.length_binaryWord
          (clog_two_add_one_bound (Nat.le_of_lt (U _ _).val_lt))
      · simp
      · simp
    · rcases List.mem_map.mp hb with ⟨pos, _, rfl⟩
      split_ifs with ht hj
      · exact Cslib.BitString.length_binaryWord
          (clog_two_add_one_bound (Nat.le_of_lt (V _ _).val_lt))
      · simp
      · simp
  have hblocks_card : blocks.length = 2 * d * k := by
    simp only [blocks, uBlocks, vBlocks, List.length_append, List.length_map, List.length_range]
    ring
  have hw_len : w.length = 2 * d * k * pBits := by
    have : blocks.map List.length = List.replicate blocks.length pBits := by
      apply List.ext_getElem (by simp)
      intro idx hi₁ _
      have hi : idx < blocks.length := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_replicate]
      exact hblocks_len _ (List.getElem_mem hi)
    rw [show w = blocks.flatten from rfl, List.length_flatten, this, List.sum_replicate,
      smul_eq_mul, hblocks_card]
  refine ⟨w, hw_len, fun idx ↦ ?_⟩
  rw [decodeLowRankMat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range idx.isLt]
  simp only [Option.map_some, Option.getD_some]
  have hd_pos : 0 < d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this
    exact Nat.not_lt_zero _ idx.isLt
  let i : Fin d := ⟨idx.val / d, Nat.div_lt_of_lt_mul idx.isLt⟩
  let j : Fin d := ⟨idx.val % d, Nat.mod_lt _ hd_pos⟩
  have hij_pair : finProdFinEquiv.symm idx = (i, j) := by
    ext <;> rfl
  have hmat : matToVec Y idx = Y i j := by
    rw [matToVec_apply, hij_pair]
  have hdot : (((List.range k).map fun t ↦
      (sliceVal w ((idx.val / d * k + t) * pBits) pBits *
        sliceVal w ((d * k + t * d + idx.val % d) * pBits) pBits) % p).sum % p) =
      ((U * V) i j).val := by
    have hterm : ∀ t (htk : t < k),
        (sliceVal w ((idx.val / d * k + t) * pBits) pBits *
          sliceVal w ((d * k + t * d + idx.val % d) * pBits) pBits) % p =
        (U i ⟨t, htk⟩ * V ⟨t, htk⟩ j).val := by
      intro t htk
      have hi_lt : idx.val / d < d := i.isLt
      have hj_lt : idx.val % d < d := j.isLt
      have hu_lt : idx.val / d * k + t < d * k := by nlinarith
      have hv_lt : t * d + idx.val % d < k * d := by nlinarith
      have hu_slice : sliceBits w ((idx.val / d * k + t) * pBits) pBits =
          blocks[idx.val / d * k + t]'(by rw [hblocks_card]; nlinarith) :=
        sliceBits_concat_block blocks hblocks_len (by rw [hblocks_card]; nlinarith)
      have hv_slice : sliceBits w ((d * k + t * d + idx.val % d) * pBits) pBits =
          blocks[d * k + (t * d + idx.val % d)]'(by rw [hblocks_card]; nlinarith) := by
        rw [Nat.add_assoc]
        exact sliceBits_concat_block blocks hblocks_len (by rw [hblocks_card]; nlinarith)
      have hu_blk : blocks[idx.val / d * k + t]'(by rw [hblocks_card]; nlinarith) =
          Cslib.BitString.binaryWord pBits (U i ⟨t, htk⟩).val := by
        have hlt_u : idx.val / d * k + t < uBlocks.length := by simpa [uBlocks] using hu_lt
        have hlt_app : idx.val / d * k + t < (uBlocks ++ vBlocks).length := by
          simpa [blocks] using show idx.val / d * k + t < blocks.length by
            rw [hblocks_card]; nlinarith
        change (uBlocks ++ vBlocks)[idx.val / d * k + t]'hlt_app = _
        rw [List.getElem_append_left hlt_u]
        simp only [uBlocks, List.getElem_map, List.getElem_range]
        have hdiv : (idx.val / d * k + t) / k = idx.val / d := by
          rw [Nat.mul_comm (idx.val / d) k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt htk,
            Nat.add_zero]
        have hmod : (idx.val / d * k + t) % k = t := by
          rw [Nat.mul_comm (idx.val / d) k, Nat.mul_add_mod, Nat.mod_eq_of_lt htk]
        simp [hdiv, hmod, hi_lt, htk, i]
      have hv_blk : blocks[d * k + (t * d + idx.val % d)]'(by rw [hblocks_card]; nlinarith) =
          Cslib.BitString.binaryWord pBits (V ⟨t, htk⟩ j).val := by
        have hge_u : uBlocks.length ≤ d * k + (t * d + idx.val % d) := by simp [uBlocks]
        have hlt_app : d * k + (t * d + idx.val % d) < (uBlocks ++ vBlocks).length := by
          simpa [blocks] using show d * k + (t * d + idx.val % d) < blocks.length by
            rw [hblocks_card]; nlinarith
        change (uBlocks ++ vBlocks)[d * k + (t * d + idx.val % d)]'hlt_app = _
        rw [List.getElem_append_right hge_u]
        simp only [uBlocks, List.length_map, List.length_range, Nat.add_sub_cancel_left,
          vBlocks, List.getElem_map, List.getElem_range]
        have hdiv : (t * d + idx.val % d) / d = t := by
          rw [Nat.mul_comm t d, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hj_lt, Nat.add_zero]
        have hmod : (t * d + idx.val % d) % d = idx.val % d := by
          rw [Nat.mul_comm t d, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt]
        simp [hdiv, hmod, htk, hj_lt, j]
      simp only [sliceVal, hu_slice, hv_slice, hu_blk, hv_blk,
        Cslib.BitString.binaryValue_binaryWord, ZMod.val_mul]
      rfl
    have hmap : ((List.range k).map fun t ↦
        (sliceVal w ((idx.val / d * k + t) * pBits) pBits *
          sliceVal w ((d * k + t * d + idx.val % d) * pBits) pBits) % p) =
        List.ofFn fun t : Fin k ↦ (U i t * V t j).val := by
      apply List.ext_getElem (by simp)
      intro t _ ht₂
      have htk : t < k := by simpa using ht₂
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact hterm t htk
    have hsum_val : ∀ l : List (ZMod p), (l.map ZMod.val).sum % p = l.sum.val := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, ZMod.val_add]
        rw [Nat.add_mod, ih, Nat.mod_add_mod]
    rw [hmap, Matrix.mul_apply, ← List.sum_ofFn]
    have hofFn : (List.ofFn fun t : Fin k ↦ (U i t * V t j).val) =
        (List.ofFn fun t : Fin k ↦ U i t * V t j).map ZMod.val := by
      rw [List.map_ofFn]
      rfl
    rw [hofFn, hsum_val]
  rw [hdot, centeredLift_eq_valMinAbs, hUV i j, hmat]

/-- **Lemma 2.5 (`lem:mat`)**: Under Assumption 2.3 (`ExponentialSISHardness P`), for `m = d²`
and any `o(2^n)`-time adversary generating `X ∈ [-β_in(n), β_in(n)]^{d × d}` given a uniformly
random `A ∈ ℤ_q^{n × m}`, with probability at least `1 - negl(n)` there is no matrix
`Y ∈ [-β_in(n), β_in(n)]^{d × d}` with `rank(Y) ≤ k(n)` such that `X ≠ Y (mod q)` and
`A vec(X) = A vec(Y) (mod q)`, provided `k(n) · d(n) ∈ o(n / log n)`. -/
theorem lem_mat
    (P : SISParams) (hP : IsPolySISParams P) (hSIS : ExponentialSISHardness P)
    (hm_comp : ComputableInPolyTime P.m encUnary encUnary)
    (hq_comp : ComputableInPolyTime P.q encUnary encNat)
    (hβ_comp : ComputableInPolyTime P.β encUnary encNat)
    {d β_in k : ℕ → ℕ}
    (hm_eq : ∀ n, P.m n = d n * d n)
    (hd_comp : ComputableInPolyTime d encUnary encUnary)
    (hβ_in_poly : PolynomiallyBounded β_in)
    (hβ_in_comp : ComputableInPolyTime β_in encUnary encUnary)
    (hk_comp : ComputableInPolyTime k encUnary encUnary)
    (hkd_o : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ((k n * d n : ℕ) : ℝ) * Real.log n ≤ c * (n : ℝ))
    (hnorm_le : ∀ n, 4 * P.m n * (β_in n) ^ 2 ≤ (P.β n) ^ 2)
    (Gen : (n : ℕ) → Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)) →
      ProbComp (Matrix (Fin (d n)) (Fin (d n)) ℤ))
    (hGen_bound : ∀ n A X, X ∈ (ProbComp.eval (Gen n A)).support → MatInEntryBound (β_in n) X)
    {t_adv : ℕ → ℕ} (ht_adv : IsSubexpStep t_adv)
    (hGen_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_adv x.secParam)
      (fun x ↦ (fun X ↦ SIS.encodeVec (m := P.m x.secParam)
        (fun idx ↦ matToVec X (Fin.cast (hm_eq x.secParam) idx))) <$> Gen x.secParam x.matrix)) :
    Negligible fun n ↦ Game.succProbability (ProbComp.eval do
      let A ← ProbComp.uniform (Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)))
      let X ← Gen n A
      return @decide (∃ Y : Matrix (Fin (d n)) (Fin (d n)) ℤ,
        MatInEntryBound (β_in n) Y ∧ matRank Y ≤ k n ∧
        (Int.cast ∘ fun idx : Fin (P.m n) ↦ matToVec X (Fin.cast (hm_eq n) idx) :
          Fin (P.m n) → ZMod (P.q n)) ≠
          (Int.cast ∘ fun idx : Fin (P.m n) ↦ matToVec Y (Fin.cast (hm_eq n) idx)) ∧
        ajtaiHash A (fun idx ↦ matToVec X (Fin.cast (hm_eq n) idx)) =
          ajtaiHash A (fun idx ↦ matToVec Y (Fin.cast (hm_eq n) idx)))
        (Classical.propDecidable _)) := by
  let pFn : ℕ → ℕ := fun n ↦ nextPrimeAfter (2 * β_in n)
  let pBits : ℕ → ℕ := fun n ↦ Nat.clog 2 (pFn n + 1)
  let width : ℕ → ℕ := fun n ↦ 2 * d n * k n * pBits n
  let decode : P.Input × List Bool → List ℤ := fun q ↦
    decodeLowRankMat (d q.1.secParam) (k q.1.secParam) (pFn q.1.secParam) (pBits q.1.secParam) q.2
  have hpFn_compU : ComputableInPolyTime pFn encUnary encUnary :=
    computableInPolyTime_nextPrimeAfter.comp
      (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hβ_in_comp))
  have hpFn_compN : ComputableInPolyTime pFn encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp hpFn_compU
  have hpBits_comp : ComputableInPolyTime pBits encUnary encUnary :=
    ComputableInPolyTime.binary_clog_two.comp
      (ComputableInPolyTime.binary_add' hpFn_compN (ComputableInPolyTime.const 1))
  have hwidth_comp : ComputableInPolyTime width encUnary encUnary := by
    have h2d := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hd_comp)
    have h2dk := ComputableInPolyTime.unary_mul.comp (h2d.prod hk_comp)
    exact ComputableInPolyTime.unary_mul.comp (h2dk.prod hpBits_comp)
  have hpFn_poly : PolynomiallyBounded pFn := by
    have h4 : PolynomiallyBounded (fun n ↦ 4 * β_in n + 2) :=
      ((PolynomiallyBounded.const 4).mul hβ_in_poly).add (.const 2)
    rcases h4 with ⟨e, he⟩
    refine ⟨e, he.mono fun n hn ↦ ?_⟩
    have hspec := (nextPrimeAfter_spec (2 * β_in n)).2.2
    dsimp only [pFn] at hn ⊢
    omega
  have hwidth_o : IsLittleOOf width id := by
    have h := isLittleOOf_id_of_clog_poly 2 0 hkd_o hpFn_poly (.const 1)
    refine isLittleOOf_mono (Eventually.of_forall fun n ↦ ?_) h
    dsimp only [width, pBits]
    nlinarith
  have hdec_comp : ComputableInPolyTime decode (encPair P.encInput (encList encBool))
      (encList encIntBin) := by
    have hp := ComputableInPolyTime.id' (encIn := encPair P.encInput (encList encBool))
    have hsec := SISParams.computableInPolyTime_secParam.comp hp.fst'
    have hparams := (hd_comp.comp hsec).prod
      ((hk_comp.comp hsec).prod ((hpFn_compN.comp hsec).prod (hpBits_comp.comp hsec)))
    have hbits := ComputableInPolyTime.listToBits.comp hp.snd'
    exact (computableInPolyTime_decodeLowRankMat.comp (hparams.prod hbits)).of_enc_eq fun _ ↦ rfl
  let GenVec : (n : ℕ) → Matrix (Fin (P.n n)) (Fin (P.m n)) (ZMod (P.q n)) →
      ProbComp (Fin (P.m n) → ℤ) := fun n A ↦
    (fun X idx ↦ matToVec X (Fin.cast (hm_eq n) idx)) <$> Gen n A
  let Cand : (n : ℕ) → Set (Fin (P.m n) → ℤ) := fun n ↦
    { y | ∃ Y : Matrix (Fin (d n)) (Fin (d n)) ℤ,
      MatInEntryBound (β_in n) Y ∧ matRank Y ≤ k n ∧
      y = fun idx ↦ matToVec Y (Fin.cast (hm_eq n) idx) }
  have hGenVec_bound : ∀ n A x, x ∈ (ProbComp.eval (GenVec n A)).support →
      InEntryBound (β_in n) x := by
    intro n A x hx
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hx
    rcases hx with ⟨X, hX, rfl⟩
    intro idx
    exact (matInEntryBound_iff_matToVec.mp (hGen_bound n A X hX)) (Fin.cast (hm_eq n) idx)
  have hGenVec_time : ComputesInTimeOn P.encInput encBits (fun x ↦ t_adv x.secParam)
      (fun x ↦ SIS.encodeVec <$> GenVec x.secParam x.matrix) := by
    simpa only [GenVec, Functor.map_map] using hGen_time
  have hmain := sis_no_encoded_collision P hP hSIS hm_comp hq_comp hβ_comp hβ_in_poly
    GenVec hGenVec_bound ht_adv hGenVec_time Cand width hwidth_comp hwidth_o decode hdec_comp
    (fun n _ y ⟨Y, hYb, hYr, hy_eq⟩ ↦ by
      obtain ⟨w, hwlen, hwdec⟩ := exists_encode_lowRankMat Y hYb hYr
      refine ⟨w, hwlen, fun j ↦ ?_⟩
      rw [hy_eq]
      exact hwdec (Fin.cast (hm_eq n) j))
    (fun n x y hxb ⟨Y, hYb, _, hy_eq⟩ ↦ by
      have hyb : InEntryBound (β_in n) y := by
        rw [hy_eq]
        intro idx
        exact (matInEntryBound_iff_matToVec.mp hYb) (Fin.cast (hm_eq n) idx)
      exact sum_sq_sub_le_of_entryBound hxb hyb (hnorm_le n))
  refine negligible_of_le hmain fun n ↦ ?_
  refine le_of_eq (congrArg (fun p ↦ Game.succProbability (ProbComp.eval p)) ?_)
  simp only [GenVec, bind_map_left]
  congr 1
  funext A
  congr 1
  funext X
  congr 1
  refine decide_eq_decide.mpr ?_
  constructor
  · rintro ⟨Y, hYb, hYr, hne, hhash⟩
    exact ⟨fun idx ↦ matToVec Y (Fin.cast (hm_eq n) idx), ⟨Y, hYb, hYr, rfl⟩, hne, hhash⟩
  · rintro ⟨_, ⟨Y, hYb, hYr, rfl⟩, hne, hhash⟩
    exact ⟨Y, hYb, hYr, hne, hhash⟩

end LemmaMat

end Papers.arxiv_2307_03529
