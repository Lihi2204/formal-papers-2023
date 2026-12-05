module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Robert Ganian, Sebastian
   Röder, Florian Schager, "Fixed-Parameter Algorithms for Computing RAC Drawings of Graphs",
   arXiv:2308.10600, https://arxiv.org/abs/2308.10600. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Papers.arxiv_2308_10600.RealFeasibilityAlg

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Padding, Sparse-Polynomial Encodings, and PolyTime Matrix Primitives

Provides the universal exponential-padding combinator (`expPad_computableInO`,
`computableInO_of_polyTime_with_expPad`, `decidableInTimeO_of_polyTime_with_expPad`),
multi-tape TM encodings for sparse polynomials and integer matrices (`encSparseTerm`,
`encSparsePoly`, `encIntVec`, `encIntMat`, `RealZeroInput`, `encRealZeroInput`), and
compositional `ComputableInPolyTime` certificates for all primitive list/matrix/polynomial
operations used by `RealFeasibilityTime` and `ExplicitAlgorithm`.

## Main definitions

* `expPad`: `2 ^ k`-bit padding string constructed by `k` doublings of `[true]`.
* `encSparseTerm`, `encSparsePoly`, `encIntVec`, `encIntMat`, `RealZeroInput`,
  `encRealZeroInput`: multi-tape TM encodings for sparse polynomials and integer matrices.
* `validRealZeroInput`: upfront polynomial-time validity guard.
* `applyTerm3`, `applySparse3`, `dpStepCapped`, `evalTermMat4`, `buildDeformedMat4`:
  bounded-degree unrolled matrix/polynomial evaluators.

## Main results

* `expPad_computableInO`, `computableInO_of_polyTime_with_expPad`,
  `decidableInTimeO_of_polyTime_with_expPad`: exponential-padding resource lifting.
* Compositional `ComputableInPolyTime` certificates for all sparse-polynomial and matrix
  operations.
-/

public section

namespace Papers.arxiv_2308_10600

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Cslib.Complexity

/-! ### 1. Universal Exponential-Padding Combinator -/

/-- Builds a bit string of length `2 ^ k` by iterating string doubling `k` times from `[true]`. -/
@[expose] def expPad (k : ℕ) : List Bool :=
  (fun w : List Bool => w ++ w)^[k] [true]

/-- The length of `expPad k` is exactly `2 ^ k`. -/
theorem expPad_length (k : ℕ) : (expPad k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold expPad at ih ⊢
    rw [Function.iterate_succ_apply', List.length_append, ih, pow_succ, mul_two]

/-- Computing `expPad (k x)` takes `O(Tk x + |enc x| + (k x + 1) * 2 ^ (k x))` time and
`O(Sk x + |enc x| + 2 ^ (k x))` space. -/
theorem expPad_computableInO {α : Type} {encIn : α ↪ List Bool} {k : α → ℕ}
    {Tk Sk : α → ℕ} (hk : ComputableInO k encIn encNat Tk Sk) :
    ComputableInO (fun x => expPad (k x)) encIn encBits
      (fun x => Tk x + (encIn x).length + (k x + 1) * (2 ^ k x + ((encNat (k x)).length + 1) ^ 2))
      (fun x => Sk x + (encIn x).length + 2 ^ k x + (encNat (k x)).length) := by
  have hidBits : ComputableInO (fun w : List Bool => w) encBits encBits
      (fun w => w.length) (fun w => w.length) :=
    ComputableInO.of_eq fun _ => rfl
  have hstep : ComputableInO (fun w : List Bool => w ++ w) encBits encBits
      (fun w => w.length + w.length) (fun w => w.length + w.length) :=
    ComputableInO.append hidBits hidBits fun _ => rfl
  have hinit : ComputableInO (fun _ : α => ([true] : List Bool)) encIn encBits
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    ComputableInO.const [true]
  have hlen : ∀ (x : α) (j : ℕ), j ≤ k x →
      ((fun w : List Bool => w ++ w)^[j] [true]).length ≤ 2 ^ k x := fun x j hj => by
    change (expPad j).length ≤ 2 ^ k x
    rw [expPad_length]
    exact Nat.pow_le_pow_right (by decide) hj
  have hit := ComputableInO.iterate hk hinit hstep
    (R := fun x => 2 * 2 ^ k x) (Q := fun x => 2 * 2 ^ k x) (B := fun x => 2 ^ k x)
    (fun x j hj => by have := hlen x j hj; omega)
    (fun x j hj => by have := hlen x j hj; omega)
    (fun x j hj => by simpa only [encBits_apply] using hlen x j hj)
  refine hit.mono 4 (fun x => ?_) (fun x => ?_)
  · have h1 : 2 * 2 ^ k x + 2 ^ k x + ((encNat (k x)).length + 1) ^ 2 ≤
        3 * (2 ^ k x + ((encNat (k x)).length + 1) ^ 2) := by omega
    have h2 : (k x + 1) * (2 * 2 ^ k x + 2 ^ k x + ((encNat (k x)).length + 1) ^ 2) ≤
        3 * ((k x + 1) * (2 ^ k x + ((encNat (k x)).length + 1) ^ 2)) :=
      (Nat.mul_le_mul_left _ h1).trans_eq (by ring)
    omega
  · omega

/-- Composing a polytime padded function `f (x, pad)` with `pad = expPad (k x)` (where `k` is
polytime in binary) yields a `ComputableInO` function running in time
`O(2 ^ (C * k x) + (|enc x| + 1) ^ d)`. -/
theorem computableInO_of_polyTime_with_expPad {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α × List Bool → β} {k : α → ℕ}
    (hf : ComputableInPolyTime f (encPair encIn encBits) encOut)
    (hk : ComputableInPolyTime k encIn encNat) :
    ∃ C d : ℕ, 1 ≤ C ∧
      ComputableInO (fun x => f (x, expPad (k x))) encIn encOut
        (fun x => 2 ^ (C * k x) + ((encIn x).length + 1) ^ d)
        (fun x => 2 ^ (C * k x) + ((encIn x).length + 1) ^ d) := by
  obtain ⟨df, ef, hdf⟩ := hf.exists_degree
  obtain ⟨dk, ek, hdk⟩ := hk.exists_degree
  have hpad := expPad_computableInO hdk.inO
  have hidIn : ComputableInO (fun x : α => x) encIn encIn
      (fun x => (encIn x).length) (fun x => (encIn x).length) :=
    ComputableInO.of_eq fun _ => rfl
  have hpair := hidIn.prod hpad
  have hcomp := hdf.inO.comp hpair
  have hpow_add : ∀ a b d : ℕ, (a + b) ^ d ≤ 2 ^ d * (a ^ d + b ^ d) := fun a b d => by
    rcases le_total a b with h | h
    · calc (a + b) ^ d ≤ (2 * b) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ d * b ^ d := mul_pow 2 b d
        _ ≤ 2 ^ d * (a ^ d + b ^ d) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    · calc (a + b) ^ d ≤ (2 * a) ^ d := Nat.pow_le_pow_left (by omega) d
        _ = 2 ^ d * a ^ d := mul_pow 2 a d
        _ ≤ 2 ^ d * (a ^ d + b ^ d) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have hk_le_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ]; omega
  have henc_k : ∀ m : ℕ, (encNat m).length + 1 ≤ m + 1 := fun m => by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have : m.size ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  let d := max (max df dk) 1
  let C := max (df + 3) 4
  refine ⟨C, d, by omega, ?_⟩
  refine hcomp.mono (6 ^ df + 2 ^ df + 16) (fun x => ?_) (fun x => ?_)
  all_goals
    have hL1 : 1 ≤ ((encIn x).length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2pos : 1 ≤ 2 ^ k x := Nat.one_le_two_pow
    have hpair_len : (encPair encIn encBits (x, expPad (k x))).length + 1 ≤
        3 * ((encIn x).length + 1) + 2 ^ k x := by
      rw [length_encPair, encBits_apply]
      dsimp only
      rw [expPad_length]
      omega
    have hpow_pair : ((encPair encIn encBits (x, expPad (k x))).length + 1) ^ df ≤
        6 ^ df * ((encIn x).length + 1) ^ d + 2 ^ df * 2 ^ (C * k x) := by
      have h1 := (Nat.pow_le_pow_left hpair_len df).trans (hpow_add _ _ df)
      have h3pow : (3 * ((encIn x).length + 1)) ^ df ≤ 3 ^ df * ((encIn x).length + 1) ^ d := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      have h2df : (2 ^ k x) ^ df ≤ 2 ^ (C * k x) := by
        rw [← pow_mul, mul_comm]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
      have h6 : 2 ^ df * 3 ^ df = 6 ^ df := by rw [← mul_pow]; rfl
      calc ((encPair encIn encBits (x, expPad (k x))).length + 1) ^ df
          ≤ 2 ^ df * ((3 * ((encIn x).length + 1)) ^ df + (2 ^ k x) ^ df) := h1
        _ ≤ 2 ^ df * (3 ^ df * ((encIn x).length + 1) ^ d + 2 ^ (C * k x)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add h3pow h2df)
        _ = 6 ^ df * ((encIn x).length + 1) ^ d + 2 ^ df * 2 ^ (C * k x) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, h6]
    have hdk_le : ((encIn x).length + 1) ^ dk ≤ ((encIn x).length + 1) ^ d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hlin : (encIn x).length ≤ ((encIn x).length + 1) ^ d := by
      have : (encIn x).length + 1 ≤ ((encIn x).length + 1) ^ d :=
        Nat.le_self_pow (by omega) _
      omega
    have hpad_term : (k x + 1) * (2 ^ k x + ((encNat (k x)).length + 1) ^ 2) ≤
        2 * 2 ^ (C * k x) := by
      have h1 : k x + 1 ≤ 2 ^ k x := hk_le_pow (k x)
      have h2 : ((encNat (k x)).length + 1) ^ 2 ≤ (2 ^ k x) ^ 2 :=
        Nat.pow_le_pow_left ((henc_k (k x)).trans h1) 2
      have h3 : 2 ^ k x ≤ (2 ^ k x) ^ 2 := Nat.le_self_pow (by decide) _
      have h4 : 2 ^ k x * (2 * (2 ^ k x) ^ 2) = 2 * 2 ^ (3 * k x) := by
        rw [← pow_mul, show k x * 2 = 2 * k x by ring,
          show 2 ^ k x * (2 * 2 ^ (2 * k x)) = 2 * (2 ^ k x * 2 ^ (2 * k x)) by ring,
          ← pow_add, show k x + 2 * k x = 3 * k x by ring]
      calc (k x + 1) * (2 ^ k x + ((encNat (k x)).length + 1) ^ 2)
          ≤ 2 ^ k x * (2 * (2 ^ k x) ^ 2) := Nat.mul_le_mul h1 (by omega)
        _ = 2 * 2 ^ (3 * k x) := h4
        _ ≤ 2 * 2 ^ (C * k x) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide)
              (Nat.mul_le_mul_right _ (by omega)))
    have h2k_le : 2 ^ k x ≤ 2 ^ (C * k x) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by omega))
    have henc_k_le : (encNat (k x)).length ≤ 2 ^ (C * k x) := by
      have := henc_k (k x)
      have := hk_le_pow (k x)
      omega
    have hle : 6 ^ df * ((encIn x).length + 1) ^ d + 2 ^ df * 2 ^ (C * k x) +
        16 * 2 ^ (C * k x) + 16 * ((encIn x).length + 1) ^ d ≤
        (6 ^ df + 2 ^ df + 16) * (2 ^ (C * k x) + ((encIn x).length + 1) ^ d + 1) := by
      have hexp : (6 ^ df + 2 ^ df + 16) * (2 ^ (C * k x) + ((encIn x).length + 1) ^ d + 1) =
          6 ^ df * ((encIn x).length + 1) ^ d + 2 ^ df * 2 ^ (C * k x) +
            16 * 2 ^ (C * k x) + 16 * ((encIn x).length + 1) ^ d +
            (6 ^ df * 2 ^ (C * k x) + 2 ^ df * ((encIn x).length + 1) ^ d +
              6 ^ df + 2 ^ df + 16) := by ring
      rw [hexp]
      exact Nat.le_add_right _ _
    omega

/-- Lifts a polytime padded decider `f (x, pad)` and binary pad exponent `k` to a
`DecidableInTimeO` certificate with bound `2 ^ (C * k x) + (|enc x| + 1) ^ d`. -/
theorem decidableInTimeO_of_polyTime_with_expPad {α : Type} {encIn : α ↪ List Bool}
    {A : Set α} {f : α × List Bool → Bool} {k : α → ℕ}
    (hf : ComputableInPolyTime f (encPair encIn encBits) encBool)
    (hk : ComputableInPolyTime k encIn encNat)
    (hA : ∀ x, x ∈ A ↔ f (x, expPad (k x)) = true) :
    ∃ C d : ℕ, 1 ≤ C ∧
      DecidableInTimeO A encIn fun x => (2 : ℝ) ^ (C * k x) + ((encIn x).length + 1 : ℝ) ^ d := by
  obtain ⟨C, d, hC, hcomp⟩ := computableInO_of_polyTime_with_expPad hf hk
  refine ⟨C, d, hC, DecidableInTimeO.of_computableInO hcomp hA fun x => ?_⟩
  push_cast
  exact le_rfl

/-! ### 2. Encodings, Validity Guard, and Bounded-Degree Evaluators -/

/-- Encoding of a sparse monomial term `(c, vs)` with binary integer coefficient and unary
variable indices. -/
abbrev encSparseTerm : SparseTerm ↪ List Bool :=
  encPair encIntBin (encList encUnary)

/-- Encoding of a sparse polynomial as a framed list of sparse terms. -/
abbrev encSparsePoly : SparsePoly ↪ List Bool :=
  encList encSparseTerm

/-- Encoding of an integer vector as a framed list of binary integers. -/
abbrev encIntVec : List ℤ ↪ List Bool :=
  encList encIntBin

/-- Encoding of a column-major integer matrix as a framed list of integer vectors. -/
abbrev encIntMat : IntMat ↪ List Bool :=
  encList encIntVec

/-- Input type for the padded real-feasibility decider: `((n, b), (F, pad))`. -/
abbrev RealZeroInput : Type := (ℕ × ℕ) × (SparsePoly × List Bool)

/-- Encoding for `RealZeroInput`, with `n` and `b` in unary, `F` in `encSparsePoly`, and `pad`
in raw `encBits`. -/
abbrev encRealZeroInput : RealZeroInput ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encSparsePoly encBits)

/-- Upfront validity guard checked by `decideRealZeroPadded`:
`5 ^ n ≤ pad.length`, `∑ |c_t| ≤ 2 ^ b`, every term has degree `≤ 4` and variables `< n`. -/
@[expose] def validRealZeroInput (x : RealZeroInput) : Bool :=
  let n := x.1.1
  let b := x.1.2
  let F := x.2.1
  let pad := x.2.2
  decide (5 ^ n ≤ pad.length) &&
    decide ((F.map fun t => t.1.natAbs).sum ≤ 2 ^ b) &&
    F.all fun t => decide (t.2.length ≤ 4) && t.2.all fun v => decide (v < n)

/-- Unpacks the four mathematical guarantees implied by `validRealZeroInput x = true`. -/
theorem validRealZeroInput_spec {x : RealZeroInput} (h : validRealZeroInput x = true) :
    5 ^ x.1.1 ≤ x.2.2.length ∧
      (sparseToMvPoly x.1.1 x.2.1).coeffNorm1 ≤ 2 ^ x.1.2 ∧
      (∀ t ∈ x.2.1, t.2.length ≤ 4) ∧
      (∀ t ∈ x.2.1, ∀ v ∈ t.2, v < x.1.1) := by
  simp only [validRealZeroInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hpad, hsum⟩, hall⟩
  exact ⟨hpad, (coeffNorm1_sparseToMvPoly_le x.1.1 x.2.1).trans hsum,
    fun t ht => (hall t ht).1, fun t ht v hv => (hall t ht).2 v hv⟩

/-- Characterization of `validRealZeroInput x = true`. -/
theorem validRealZeroInput_eq_true_iff (x : RealZeroInput) :
    validRealZeroInput x = true ↔
      (5 ^ x.1.1 ≤ x.2.2.length ∧ (x.2.1.map fun t => t.1.natAbs).sum ≤ 2 ^ x.1.2) ∧
        ∀ t ∈ x.2.1, t.2.length ≤ 4 ∧ ∀ v ∈ t.2, v < x.1.1 := by
  simp only [validRealZeroInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

/-- Unrolled 3-step `applyTerm` (agrees with `applyTerm` whenever `t.2.length ≤ 3`). -/
@[expose] def applyTerm3 (D : ℕ) (mats : List IntMat) (t : SparseTerm) (v : List ℤ) : List ℤ :=
  let v1 := if 0 < t.2.length then matApply D (mats.getD (t.2.getD 0 0) []) v else v
  let v2 := if 1 < t.2.length then matApply D (mats.getD (t.2.getD 1 0) []) v1 else v1
  let v3 := if 2 < t.2.length then matApply D (mats.getD (t.2.getD 2 0) []) v2 else v2
  vecScale t.1 v3

/-- `applyTerm3` agrees with `applyTerm` whenever `t.2.length ≤ 3`. -/
theorem applyTerm3_eq_applyTerm {D : ℕ} {mats : List IntMat} {t : SparseTerm}
    {v : List ℤ} (ht : t.2.length ≤ 3) :
    applyTerm3 D mats t v = applyTerm D mats t v := by
  rcases t with ⟨c, vs⟩
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c', _ | _⟩⟩⟩
  · simp [applyTerm3, applyTerm_mk]
  · simp [applyTerm3, applyTerm_mk]
  · simp [applyTerm3, applyTerm_mk]
  · simp [applyTerm3, applyTerm_mk]
  · simp at ht; omega

/-- Unrolled `applySparse` using `applyTerm3`. -/
@[expose] def applySparse3 (D : ℕ) (mats : List IntMat) (P : SparsePoly) (v : List ℤ) : List ℤ :=
  (List.range D).map fun i => (P.map fun t => (applyTerm3 D mats t v).getD i 0).sum

/-- Capped-shift DP step agreeing with `dpStep` when `D = 5 ^ n` and all lower terms have
degree `≤ 3`. -/
@[expose] def dpStepCapped (n D : ℕ) (lowers : List SparsePoly) (mats : List IntMat) (d : ℕ) :
    List IntMat :=
  (List.range n).map fun k =>
    (List.range D).map fun j =>
      if base5Deg n j = d then
        if base5Digit j k < 4 then
          vecUnit D (j + min D (5 ^ k))
        else
          applySparse3 D mats (lowers.getD k []) (vecUnit D (j - 4 * min D (5 ^ k)))
      else
        (mats.getD k []).getD j (vecZero D)

/-- `dpStepCapped` agrees with `dpStep` when `D = 5 ^ n` and lower terms have degree `≤ 3`. -/
theorem dpStepCapped_eq_dpStep {n : ℕ} {lowers : List SparsePoly}
    (hlow : ∀ k < n, ∀ t ∈ lowers.getD k [], t.2.length ≤ 3) (mats : List IntMat) (d : ℕ) :
    dpStepCapped n (5 ^ n) lowers mats d = dpStep n (5 ^ n) lowers mats d := by
  unfold dpStepCapped
  rw [dpStep_eq_map_range]
  refine List.map_congr_left fun k hk => ?_
  have hkn : k < n := List.mem_range.mp hk
  have hpow : min (5 ^ n) (5 ^ k) = 5 ^ k :=
    Nat.min_eq_right (Nat.pow_le_pow_right (by decide) hkn.le)
  refine List.map_congr_left fun j _ => ?_
  rw [hpow]
  split_ifs
  · rfl
  · unfold applySparse3
    rw [applySparse_eq_map_range]
    refine List.map_congr_left fun i _ => ?_
    congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [applyTerm3_eq_applyTerm (hlow k hkn t ht)]
  · rfl

/-- Unrolled 4-step `evalTermMat` (agrees with `evalTermMat` whenever `t.2.length ≤ 4`). -/
@[expose] def evalTermMat4 (D : ℕ) (mats : List IntMat) (t : SparseTerm) : IntMat :=
  let m0 := matId D
  let m1 := if 0 < t.2.length then matMul D m0 (mats.getD (t.2.getD 0 0) []) else m0
  let m2 := if 1 < t.2.length then matMul D m1 (mats.getD (t.2.getD 1 0) []) else m1
  let m3 := if 2 < t.2.length then matMul D m2 (mats.getD (t.2.getD 2 0) []) else m2
  let m4 := if 3 < t.2.length then matMul D m3 (mats.getD (t.2.getD 3 0) []) else m3
  matScale t.1 m4

/-- `evalTermMat4` agrees with `evalTermMat` whenever `t.2.length ≤ 4`. -/
theorem evalTermMat4_eq_evalTermMat {D : ℕ} {mats : List IntMat} {t : SparseTerm}
    (ht : t.2.length ≤ 4) :
    evalTermMat4 D mats t = evalTermMat D mats t := by
  rcases t with ⟨c, vs⟩
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c', _ | ⟨d, _ | _⟩⟩⟩⟩
  · simp [evalTermMat4, evalTermMat_mk]
  · simp [evalTermMat4, evalTermMat_mk]
  · simp [evalTermMat4, evalTermMat_mk]
  · simp [evalTermMat4, evalTermMat_mk]
  · simp [evalTermMat4, evalTermMat_mk]
  · simp at ht; omega

/-- Unrolled deformed matrix builder agreeing with `buildDeformedMat` when `D = 5 ^ n` and
every term of `F` has length `≤ 4`. -/
@[expose] def buildDeformedMat4 (n D : ℕ) (F : SparsePoly) (u : ℤ) (mats : List IntMat) : IntMat :=
  let potTerms := (List.range n).map fun k =>
    let ak : ℤ := (20 : ℤ) ^ (k + 1)
    let Mk := mats.getD k []
    matAdd D (matAdd D (matPow6 D Mk) (matScale (-(6 * ak ^ 5)) Mk))
      (matScale (6 * ak ^ 6) (matId D))
  let fMat := matListSum D (F.map (evalTermMat4 D mats))
  matAdd D (matListSum D potTerms) (matScale (6 * u) fMat)

/-- `buildDeformedMat4` agrees with `buildDeformedMat` on degree-`≤ 4` sparse polynomials. -/
theorem buildDeformedMat4_eq_buildDeformedMat {n : ℕ} {F : SparsePoly} {u : ℤ}
    {mats : List IntMat} (hF : ∀ t ∈ F, t.2.length ≤ 4) :
    buildDeformedMat4 n (5 ^ n) F u mats = buildDeformedMat n F u mats := by
  have hf : F.map (evalTermMat4 (5 ^ n) mats) = F.map (evalTermMat (5 ^ n) mats) :=
    List.map_congr_left fun t ht => evalTermMat4_eq_evalTermMat (hF t ht)
  unfold buildDeformedMat4
  rw [buildDeformedMat_eq_add, hf]

/-! ### 3. Compositional `ComputableInPolyTime` Certificates for Matrix and Sparse Ops -/

/-- Summing a framed list of unary naturals is computable in polynomial time. -/
theorem unary_sum_polyTime :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hfold : ComputableInPolyTime (fun l : List ℕ => l.foldl (· + ·) 0)
      (encList encUnary) encUnary :=
    (foldl_spec (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
      (list := fun l : List ℕ => l) (init := fun _ => 0) (step := fun a b => a + b)
      id' (const 0) unary_add
      (invariant := fun _ consumed st => st = consumed.sum)
      (fun _ => rfl)
      (fun _ consumed st v _ hst => by simp [hst])
      (size := fun l => (encList encUnary l).length)
      DegreeBounded.self.polyBounded
      (fun l consumed st hpref hst => by
        subst hst
        obtain ⟨t, rfl⟩ := hpref
        have h1 : ∀ m : List ℕ, m.sum ≤ (encList encUnary m).length := by
          intro m
          induction m with
          | nil => simp
          | cons a m ihm =>
            have ha : (encUnary a).length = a := by rw [encUnary_apply, List.length_replicate]
            have hcons : (encList encUnary (a :: m)).length =
                2 * a + 1 + (encList encUnary m).length := by
              rw [encList_cons, List.length_append, length_frame, ha]
            simp only [List.sum_cons]; omega
        have h2 : consumed.sum ≤ (consumed ++ t).sum := by simp
        rw [encUnary_apply, List.length_replicate]
        exact h2.trans (h1 (consumed ++ t)))).1
  exact hfold.of_enc_eq fun l => by
    congr 1
    have h : ∀ (l : List ℕ) (a : ℕ), l.foldl (· + ·) a = a + l.sum := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons x l ih => intro a; simp only [List.foldl_cons, List.sum_cons, ih]; omega
    exact (show l.foldl (· + ·) 0 = l.sum by simpa using h l 0).symm

/-- Binary natural `≤` comparison is polynomial-time. -/
theorem binary_le_polyTime {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => decide (f a ≤ g a)) enc encBool := by
  have h := bool_not.comp (binary_lt' hg hf)
  exact h.of_enc_eq fun a => by
    congr 1
    by_cases hfg : f a ≤ g a
    · simp [hfg, show ¬ g a < f a by omega]
    · simp [hfg, show g a < f a by omega]

/-- Binary natural `max` is polynomial-time. -/
theorem binary_max_polyTime {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun a => max (f a) (g a)) enc encNat := by
  have h := ite (binary_le_polyTime hf hg) hg hf
  exact h.of_enc_eq fun a => by
    congr 1
    by_cases hfg : f a ≤ g a
    · simp [hfg]
    · simp [hfg, Nat.max_eq_left (Nat.le_of_not_ge hfg)]

/-- Compositional `getD` via `getElem?` with computed fallback is polynomial-time. -/
theorem listGetElem?_getD_comp {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ} {fallback : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary)
    (hfallback : ComputableInPolyTime fallback encIn encA) :
    ComputableInPolyTime (fun x => ((list x)[index x]?).getD (fallback x)) encIn encA :=
  (optionGetDWithInput (ComputableInPolyTime.getElem? hlist hindex) hfallback).of_enc_eq fun _ =>
    rfl

/-- Compositional `List.getD` with computed fallback is polynomial-time. -/
theorem listGetD_comp {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {index : γ → ℕ} {fallback : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hindex : ComputableInPolyTime index encIn encUnary)
    (hfallback : ComputableInPolyTime fallback encIn encA) :
    ComputableInPolyTime (fun x => (list x).getD (index x) (fallback x)) encIn encA :=
  (listGetElem?_getD_comp hlist hindex hfallback).of_enc_eq fun _ =>
    congrArg encA List.getD_eq_getElem?_getD.symm

section PolyTimePrimitives

attribute [local fun_prop] unary_sum_polyTime listGetElem?_getD_comp listGetD_comp

/-- `base5Digit` is computable in polynomial time in unary. -/
theorem base5Digit_polyTime {γ : Type} {enc : γ ↪ List Bool} {idx k : γ → ℕ}
    (hidx : ComputableInPolyTime idx enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => base5Digit (idx x) (k x)) enc encUnary := by
  have hbin : ComputableInPolyTime (fun x => (idx x / 5 ^ k x) % 5) enc encNat :=
    binary_mod' (binary_div' (unary_to_binary.comp hidx) (binary_pow' (const 5) hk)) (const 5)
  have hmin := binary_min_unary' (const 5) hbin
  exact hmin.of_enc_eq fun x => by
    congr 1
    exact (Nat.min_eq_right (Nat.mod_lt _ (by decide : 0 < 5)).le).symm

attribute [local fun_prop] base5Digit_polyTime

/-- `base5Deg` is computable in polynomial time in unary. -/
theorem base5Deg_polyTime {γ : Type} {enc : γ ↪ List Bool} {n idx : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun x => base5Deg (n x) (idx x)) enc encUnary := by
  polytime [base5Deg]

attribute [local fun_prop] base5Deg_polyTime

/-- `vecZero` is computable in polynomial time. -/
theorem vecZero_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ}
    (hD : ComputableInPolyTime D enc encUnary) :
    ComputableInPolyTime (fun x => vecZero (D x)) enc encIntVec := by
  polytime [vecZero]

attribute [local fun_prop] vecZero_polyTime

/-- `vecUnit` is computable in polynomial time. -/
theorem vecUnit_polyTime {γ : Type} {enc : γ ↪ List Bool} {D j : γ → ℕ}
    (hD : ComputableInPolyTime D enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => vecUnit (D x) (j x)) enc encIntVec := by
  polytime [vecUnit]

attribute [local fun_prop] vecUnit_polyTime

/-- `vecAdd` is computable in polynomial time. -/
theorem vecAdd_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {v w : γ → List ℤ}
    (hD : ComputableInPolyTime D enc encUnary)
    (hv : ComputableInPolyTime v enc encIntVec) (hw : ComputableInPolyTime w enc encIntVec) :
    ComputableInPolyTime (fun x => vecAdd (D x) (v x) (w x)) enc encIntVec := by
  polytime [vecAdd]

attribute [local fun_prop] vecAdd_polyTime

/-- `vecScale` is computable in polynomial time. -/
theorem vecScale_polyTime {γ : Type} {enc : γ ↪ List Bool} {c : γ → ℤ} {v : γ → List ℤ}
    (hc : ComputableInPolyTime c enc encIntBin) (hv : ComputableInPolyTime v enc encIntVec) :
    ComputableInPolyTime (fun x => vecScale (c x) (v x)) enc encIntVec := by
  polytime [vecScale]

attribute [local fun_prop] vecScale_polyTime

/-- `matApply` is computable in polynomial time. -/
theorem matApply_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {A : γ → IntMat}
    {v : γ → List ℤ} (hD : ComputableInPolyTime D enc encUnary)
    (hA : ComputableInPolyTime A enc encIntMat) (hv : ComputableInPolyTime v enc encIntVec) :
    ComputableInPolyTime (fun x => matApply (D x) (A x) (v x)) enc encIntVec := by
  polytime [matApply]

attribute [local fun_prop] matApply_polyTime

/-- `matZero` is computable in polynomial time. -/
theorem matZero_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ}
    (hD : ComputableInPolyTime D enc encUnary) :
    ComputableInPolyTime (fun x => matZero (D x)) enc encIntMat := by
  polytime [matZero]

attribute [local fun_prop] matZero_polyTime

/-- `matId` is computable in polynomial time. -/
theorem matId_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ}
    (hD : ComputableInPolyTime D enc encUnary) :
    ComputableInPolyTime (fun x => matId (D x)) enc encIntMat := by
  polytime [matId]

attribute [local fun_prop] matId_polyTime

/-- `matAdd` is computable in polynomial time. -/
theorem matAdd_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {A B : γ → IntMat}
    (hD : ComputableInPolyTime D enc encUnary)
    (hA : ComputableInPolyTime A enc encIntMat) (hB : ComputableInPolyTime B enc encIntMat) :
    ComputableInPolyTime (fun x => matAdd (D x) (A x) (B x)) enc encIntMat := by
  polytime [matAdd]

attribute [local fun_prop] matAdd_polyTime

/-- `matScale` is computable in polynomial time. -/
theorem matScale_polyTime {γ : Type} {enc : γ ↪ List Bool} {c : γ → ℤ} {A : γ → IntMat}
    (hc : ComputableInPolyTime c enc encIntBin) (hA : ComputableInPolyTime A enc encIntMat) :
    ComputableInPolyTime (fun x => matScale (c x) (A x)) enc encIntMat := by
  polytime [matScale]

attribute [local fun_prop] matScale_polyTime

/-- `matMul` is computable in polynomial time. -/
theorem matMul_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {A B : γ → IntMat}
    (hD : ComputableInPolyTime D enc encUnary)
    (hA : ComputableInPolyTime A enc encIntMat) (hB : ComputableInPolyTime B enc encIntMat) :
    ComputableInPolyTime (fun x => matMul (D x) (A x) (B x)) enc encIntMat := by
  polytime [matMul]

attribute [local fun_prop] matMul_polyTime

/-- `matPow6` is computable in polynomial time. -/
theorem matPow6_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {A : γ → IntMat}
    (hD : ComputableInPolyTime D enc encUnary) (hA : ComputableInPolyTime A enc encIntMat) :
    ComputableInPolyTime (fun x => matPow6 (D x) (A x)) enc encIntMat := by
  polytime [matPow6]

attribute [local fun_prop] matPow6_polyTime

/-- `matTrace` is computable in polynomial time. -/
theorem matTrace_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {A : γ → IntMat}
    (hD : ComputableInPolyTime D enc encUnary) (hA : ComputableInPolyTime A enc encIntMat) :
    ComputableInPolyTime (fun x => matTrace (D x) (A x)) enc encIntBin := by
  polytime [matTrace]

attribute [local fun_prop] matTrace_polyTime

/-- `matListSum` is computable in polynomial time. -/
theorem matListSum_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {ms : γ → List IntMat}
    (hD : ComputableInPolyTime D enc encUnary)
    (hms : ComputableInPolyTime ms enc (encList encIntMat)) :
    ComputableInPolyTime (fun x => matListSum (D x) (ms x)) enc encIntMat := by
  polytime [matListSum]

attribute [local fun_prop] matListSum_polyTime

/-- `sparsePDerivTerm` is computable in polynomial time. -/
theorem sparsePDerivTerm_polyTime {γ : Type} {enc : γ ↪ List Bool} {k : γ → ℕ}
    {t : γ → SparseTerm} (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime t enc encSparseTerm) :
    ComputableInPolyTime (fun x => sparsePDerivTerm (k x) (t x)) enc encSparsePoly := by
  polytime [sparsePDerivTerm]

attribute [local fun_prop] sparsePDerivTerm_polyTime

/-- `sparsePDeriv` is computable in polynomial time. -/
theorem sparsePDeriv_polyTime {γ : Type} {enc : γ ↪ List Bool} {k : γ → ℕ}
    {P : γ → SparsePoly} (hk : ComputableInPolyTime k enc encUnary)
    (hP : ComputableInPolyTime P enc encSparsePoly) :
    ComputableInPolyTime (fun x => sparsePDeriv (k x) (P x)) enc encSparsePoly := by
  polytime [sparsePDeriv]

attribute [local fun_prop] sparsePDeriv_polyTime

/-- `sparseCriticalLower` is computable in polynomial time. -/
theorem sparseCriticalLower_polyTime {γ : Type} {enc : γ ↪ List Bool} {F : γ → SparsePoly}
    {u : γ → ℤ} {k : γ → ℕ} (hF : ComputableInPolyTime F enc encSparsePoly)
    (hu : ComputableInPolyTime u enc encIntBin) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => sparseCriticalLower (F x) (u x) (k x)) enc encSparsePoly := by
  polytime [sparseCriticalLower]

attribute [local fun_prop] sparseCriticalLower_polyTime

/-- `applyTerm3` is computable in polynomial time. -/
theorem applyTerm3_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ} {mats : γ → List IntMat}
    {t : γ → SparseTerm} {v : γ → List ℤ} (hD : ComputableInPolyTime D enc encUnary)
    (hmats : ComputableInPolyTime mats enc (encList encIntMat))
    (ht : ComputableInPolyTime t enc encSparseTerm)
    (hv : ComputableInPolyTime v enc encIntVec) :
    ComputableInPolyTime (fun x => applyTerm3 (D x) (mats x) (t x) (v x)) enc encIntVec := by
  polytime [applyTerm3]

attribute [local fun_prop] applyTerm3_polyTime

/-- `applySparse3` is computable in polynomial time. -/
theorem applySparse3_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ}
    {mats : γ → List IntMat} {P : γ → SparsePoly} {v : γ → List ℤ}
    (hD : ComputableInPolyTime D enc encUnary)
    (hmats : ComputableInPolyTime mats enc (encList encIntMat))
    (hP : ComputableInPolyTime P enc encSparsePoly)
    (hv : ComputableInPolyTime v enc encIntVec) :
    ComputableInPolyTime (fun x => applySparse3 (D x) (mats x) (P x) (v x)) enc encIntVec := by
  polytime [applySparse3]

attribute [local fun_prop] applySparse3_polyTime

/-- `dpStepCapped` is computable in polynomial time. -/
theorem dpStepCapped_polyTime {γ : Type} {enc : γ ↪ List Bool} {n D : γ → ℕ}
    {lowers : γ → List SparsePoly} {mats : γ → List IntMat} {d : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hlow : ComputableInPolyTime lowers enc (encList encSparsePoly))
    (hmats : ComputableInPolyTime mats enc (encList encIntMat))
    (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => dpStepCapped (n x) (D x) (lowers x) (mats x) (d x)) enc
      (encList encIntMat) := by
  polytime [dpStepCapped]

/-- `evalTermMat4` is computable in polynomial time. -/
theorem evalTermMat4_polyTime {γ : Type} {enc : γ ↪ List Bool} {D : γ → ℕ}
    {mats : γ → List IntMat} {t : γ → SparseTerm}
    (hD : ComputableInPolyTime D enc encUnary)
    (hmats : ComputableInPolyTime mats enc (encList encIntMat))
    (ht : ComputableInPolyTime t enc encSparseTerm) :
    ComputableInPolyTime (fun x => evalTermMat4 (D x) (mats x) (t x)) enc encIntMat := by
  polytime [evalTermMat4]

attribute [local fun_prop] evalTermMat4_polyTime

/-- `buildDeformedMat4` is computable in polynomial time. -/
theorem buildDeformedMat4_polyTime {γ : Type} {enc : γ ↪ List Bool} {n D : γ → ℕ}
    {F : γ → SparsePoly} {u : γ → ℤ} {mats : γ → List IntMat}
    (hn : ComputableInPolyTime n enc encUnary) (hD : ComputableInPolyTime D enc encUnary)
    (hF : ComputableInPolyTime F enc encSparsePoly)
    (hu : ComputableInPolyTime u enc encIntBin)
    (hmats : ComputableInPolyTime mats enc (encList encIntMat)) :
    ComputableInPolyTime (fun x => buildDeformedMat4 (n x) (D x) (F x) (u x) (mats x)) enc
      encIntMat := by
  polytime [buildDeformedMat4]

/-- `intDivNat` is computable in polynomial time. -/
theorem intDivNat_polyTime {γ : Type} {enc : γ ↪ List Bool} {z : γ → ℤ} {d : γ → ℕ}
    (hz : ComputableInPolyTime z enc encIntBin) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun x => intDivNat (z x) (d x)) enc encIntBin := by
  have hneg := intBin_isNeg.comp hz
  have hmag := binary_div' (intBin_natAbs.comp hz) (unary_to_binary.comp hd)
  exact (intBin_signMagnitude' hneg hmag).of_enc_eq fun x => by
    congr 1; by_cases h : z x < 0
    · rw [intDivNat_of_neg h]; simp [h]
    · rw [intDivNat_of_nonneg h]; simp [h]

/-- `validRealZeroInput` is computable in polynomial time. -/
theorem validRealZeroInput_polyTime :
    ComputableInPolyTime validRealZeroInput encRealZeroInput encBool := by
  have hn : ComputableInPolyTime (fun x : RealZeroInput => x.1.1) encRealZeroInput encUnary := by
    fun_prop
  have hb : ComputableInPolyTime (fun x : RealZeroInput => x.1.2) encRealZeroInput encUnary := by
    fun_prop
  have hpadLen : ComputableInPolyTime (fun x : RealZeroInput => x.2.2.length)
      encRealZeroInput encUnary := by
    fun_prop
  have h1 := binary_le_polyTime (binary_pow' (const 5) hn) (unary_to_binary.comp hpadLen)
  have hsum : ComputableInPolyTime (fun x : RealZeroInput => (x.2.1.map fun t => t.1.natAbs).sum)
      encRealZeroInput encNat := by
    polytime
  have h2 := binary_le_polyTime hsum (binary_two_pow.comp hb)
  have h3 : ComputableInPolyTime
      (fun x : RealZeroInput =>
        x.2.1.all fun t => decide (t.2.length ≤ 4) && t.2.all fun v => decide (v < x.1.1))
      encRealZeroInput encBool := by
    polytime
  exact (bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).of_enc_eq fun _ => rfl

/-- `sparseMul` is computable in polynomial time (reused by `ExplicitAlgorithm`). -/
theorem sparseMul_polyTime {γ : Type} {enc : γ ↪ List Bool} {P Q : γ → SparsePoly}
    (hP : ComputableInPolyTime P enc encSparsePoly)
    (hQ : ComputableInPolyTime Q enc encSparsePoly) :
    ComputableInPolyTime (fun x => sparseMul (P x) (Q x)) enc encSparsePoly := by
  polytime [sparseMul]

attribute [local fun_prop] sparseMul_polyTime

/-- `sparseSumSquares` is computable in polynomial time (reused by `ExplicitAlgorithm`). -/
theorem sparseSumSquares_polyTime {γ : Type} {enc : γ ↪ List Bool} {eqs : γ → List SparsePoly}
    (heqs : ComputableInPolyTime eqs enc (encList encSparsePoly)) :
    ComputableInPolyTime (fun x => sparseSumSquares (eqs x)) enc encSparsePoly := by
  polytime [sparseSumSquares]

end PolyTimePrimitives

end Papers.arxiv_2308_10600
