module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
public import Papers.arxiv_2305_15917.Counterexamples
public import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Bit-Matrix Encodings, Local Consistency, and Lemma `lem:todotfpoly`

This module develops the polynomial-time bit-matrix representation of finite POT multi-relational
networks and proves:
- `matOfRaw` and `composePOMat` with exact agreement with `RawPotInstance.toMultiRelNet` and
  `composePO`.
- `threeConsStepMat` and `threeConsClosureMat` with exact agreement with `threeConsistentStep` and
  `threeConsistentClosure`.
- **Lemma `lem:todotfpoly` (`main.tex:556-584`)**: `pot_total_order_in_P` — deciding consistency of
  `T ∘ f` for a total order `T` is in `Cslib.Complexity.P`.
-/

public section

namespace Papers.arxiv_2305_15917

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Relation Indices (`0 = <`, `1 = >`, `2 = ∥`, `3 = =`) -/

/-- Map a `PotRel` to its index in `{0, 1, 2, 3}`. -/
@[expose]
public def PotRel.toIdx : PotRel → ℕ
  | .lt => 0
  | .gt => 1
  | .par => 2
  | .eq => 3

/-- Map an index in `ℕ` to `PotRel` (totalized with `3 ↦ .eq`). -/
@[expose]
public def PotRel.ofIdx : ℕ → PotRel
  | 0 => .lt
  | 1 => .gt
  | 2 => .par
  | _ => .eq

/-- Inverse relation index (`0 ↔ 1`, `2 ↦ 2`, `3 ↦ 3`). -/
@[expose]
public def PotRel.invIdx (r : ℕ) : ℕ :=
  if r == 0 then 1 else if r == 1 then 0 else r

/-- The canonical list of all 4 relation indices `[0, 1, 2, 3]`. -/
@[expose]
public def allRelIdxs : List ℕ := [0, 1, 2, 3]

@[simp]
public theorem PotRel.ofIdx_toIdx (r : PotRel) : PotRel.ofIdx r.toIdx = r := by
  cases r <;> rfl

public theorem PotRel.toIdx_lt_four (r : PotRel) : r.toIdx < 4 := by
  cases r <;> decide

public theorem PotRel.toIdx_ofIdx {r : ℕ} (hr : r < 4) : (PotRel.ofIdx r).toIdx = r := by
  interval_cases r <;> rfl

public theorem PotRel.invIdx_toIdx (r : PotRel) : PotRel.invIdx r.toIdx = r.inv.toIdx := by
  cases r <;> rfl

public theorem PotRel.ofIdx_invIdx {r : ℕ} (hr : r < 4) :
    PotRel.ofIdx (PotRel.invIdx r) = (PotRel.ofIdx r).inv := by
  interval_cases r <;> rfl

public theorem PotRel.toIdx_lt : PotRel.toIdx .lt = 0 := rfl

public theorem PotRel.toIdx_gt : PotRel.toIdx .gt = 1 := rfl

public theorem PotRel.toIdx_par : PotRel.toIdx .par = 2 := rfl

public theorem PotRel.toIdx_eq : PotRel.toIdx .eq = 3 := rfl

public theorem PotRel.toIdx_eq_three_iff (r : PotRel) : r.toIdx = 3 ↔ r = .eq := by
  cases r <;> decide

public theorem PotRel.ofIdx_three : PotRel.ofIdx 3 = .eq := rfl

public theorem PotRel.invIdx_lt_four {r : ℕ} (hr : r < 4) : PotRel.invIdx r < 4 := by
  unfold PotRel.invIdx; split_ifs <;> omega

/-- Polynomial-time computability of `PotRel.invIdx`. -/
public theorem computableInPolyTime_potRel_invIdx {α : Type} {encA : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f encA encUnary) :
    ComputableInPolyTime (fun p => PotRel.invIdx (f p)) encA encUnary := by
  unfold PotRel.invIdx
  exact (hf.beq (ComputableInPolyTime.const 0)).ite (ComputableInPolyTime.const 1)
    ((hf.beq (ComputableInPolyTime.const 1)).ite (ComputableInPolyTime.const 0) hf)

public theorem PotRel.mem_allRelIdxs_iff (r : ℕ) : r ∈ allRelIdxs ↔ r < 4 := by
  simp only [allRelIdxs, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-! ### Flat Bit-Matrix Representation of `MultiRelNet (Fin n)` -/

/-- Flat bit index `4 * (i * n + j) + r` of entry `(i, j, r)` in an `n × n × 4` bit matrix. -/
@[expose]
public def matIdx (n i j r : ℕ) : ℕ := 4 * (i * n + j) + r

/-- Read entry `(i, j, r)` from a bit-matrix `M : List Bool`. -/
@[expose]
public def matGet (n : ℕ) (M : List Bool) (i j r : ℕ) : Bool :=
  M.getD (matIdx n i j r) false

/-- Interpret a bit-matrix `M : List Bool` as a `MultiRelNet (Fin n)`. -/
public def matToMrn (n : ℕ) (M : List Bool) : MultiRelNet (Fin n) :=
  fun i j => Finset.univ.filter fun r => matGet n M i.val j.val r.toIdx = true

/-- Membership characterization of `matToMrn`. -/
public theorem mem_matToMrn_iff (n : ℕ) (M : List Bool) (i j : Fin n) (r : PotRel) :
    r ∈ matToMrn n M i j ↔ matGet n M i.val j.val r.toIdx = true := by
  simp [matToMrn]

/-- Build an `n × n × 4` flat bit matrix from a boolean predicate `f i j r`. -/
public def buildMat (n : ℕ) (f : ℕ → ℕ → ℕ → Bool) : List Bool :=
  (List.range n).flatMap fun i =>
    (List.range n).flatMap fun j =>
      allRelIdxs.map fun r => f i j r

private theorem length_flatMap_const {α β : Type*} (l : List α) (g : α → List β) (c : ℕ)
    (hc : ∀ a ∈ l, (g a).length = c) : (l.flatMap g).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hc a (by simp), ih (fun x hx => hc x (by simp [hx]))]
    ring

private theorem getD_flatMap_const {α β : Type*} (l : List α) (g : α → List β) (c : ℕ)
    (hc : ∀ a ∈ l, (g a).length = c) (d : β)
    (idx : ℕ) (hidx : idx < l.length) (off : ℕ) (hoff : off < c) :
    (l.flatMap g).getD (idx * c + off) d = (g (l[idx]'hidx)).getD off d := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rcases idx with _ | idx'
    · have hlen : (g a).length = c := hc a (by simp)
      have hlt : off < (g a).length := hlen ▸ hoff
      rw [zero_mul, zero_add, List.getD,
        List.getElem?_eq_getElem (by simp [List.length_append]; omega),
        List.getElem_append_left hlt]
      simp [List.getD, List.getElem?_eq_getElem hlt]
    · have hlen : (g a).length = c := hc a (by simp)
      have hrest_len : (rest.flatMap g).length = rest.length * c :=
        length_flatMap_const rest g c (fun x hx => hc x (by simp [hx]))
      have hidx' : idx' < rest.length := by simp at hidx; omega
      have htot : (idx' + 1) * c + off < (g a ++ rest.flatMap g).length := by
        rw [List.length_append, hlen, hrest_len]
        have hsucc : (idx' + 1) * c = idx' * c + c := Nat.succ_mul idx' c
        have h1 : idx' * c + c ≤ rest.length * c := by
          have := Nat.mul_le_mul_right c hidx'
          rwa [Nat.succ_mul] at this
        omega
      rw [List.getD, List.getElem?_eq_getElem htot,
        List.getElem_append_right (by rw [hlen]; nlinarith)]
      have hsub : (idx' + 1) * c + off - (g a).length = idx' * c + off := by
        rw [hlen, Nat.succ_mul]; omega
      simp only [hsub, List.getElem_cons_succ, Option.getD_some]
      rw [← ih (fun x hx => hc x (by simp [hx])) idx' hidx', List.getD,
        List.getElem?_eq_getElem (by rw [hrest_len]; nlinarith)]
      rfl

/-- Exact length of `buildMat n f`. -/
public theorem buildMat_length (n : ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    (buildMat n f).length = 4 * n * n := by
  unfold buildMat
  rw [length_flatMap_const _ _ (4 * n) (fun i _ => by
    rw [length_flatMap_const _ _ 4 (fun j _ => by simp [allRelIdxs]), List.length_range]; ring)]
  rw [List.length_range]; ring

/-- Exact read-back of `buildMat n f` at any in-bounds `(i, j, r)`. -/
public theorem matGet_buildMat (n : ℕ) (f : ℕ → ℕ → ℕ → Bool)
    {i j r : ℕ} (hi : i < n) (hj : j < n) (hr : r < 4) :
    matGet n (buildMat n f) i j r = f i j r := by
  unfold matGet matIdx buildMat
  have h1 : 4 * (i * n + j) + r = i * (4 * n) + (j * 4 + r) := by ring
  rw [h1]
  have houter := getD_flatMap_const (List.range n)
    (fun i' => (List.range n).flatMap fun j' => allRelIdxs.map fun r' => f i' j' r')
    (4 * n)
    (fun i' _ => by
      rw [length_flatMap_const _ _ 4 (fun j' _ => by simp [allRelIdxs]), List.length_range]; ring)
    false i (by simpa using hi) (j * 4 + r) (by nlinarith)
  rw [houter]
  simp only [List.getElem_range]
  have hinner := getD_flatMap_const (List.range n)
    (fun j' => allRelIdxs.map fun r' => f i j' r')
    4 (fun j' _ => by simp [allRelIdxs]) false j (by simpa using hj) r hr
  rw [hinner]
  simp only [List.getElem_range]
  interval_cases r <;> rfl

/-- Generic polynomial-time builder for `buildMat`. -/
public theorem computableInPolyTime_buildMat {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → ℕ → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime (fun q : ((γ × ℕ) × ℕ) × ℕ => f q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encIn encUnary) encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x => buildMat (n x) (f x)) encIn encBits := by
  have hlist : ComputableInPolyTime (fun x => buildMat (n x) (f x)) encIn (encList encBool) := by
    unfold buildMat
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range' (hn.comp (by fun_prop))) ?_
    exact ComputableInPolyTime.mapWith hf (by fun_prop)
      (ComputableInPolyTime.const allRelIdxs)
  exact (bits_encList_polyTime encBool).2.comp hlist

/-- Polynomial-time lookup `matGet`. -/
public theorem computableInPolyTime_matGet {γ : Type} {encIn : γ ↪ List Bool}
    {n i j r : γ → ℕ} {M : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hM : ComputableInPolyTime M encIn encBits)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary) :
    ComputableInPolyTime (fun x => matGet (n x) (M x) (i x) (j x) (r x)) encIn encBool := by
  unfold matGet matIdx
  have hidx : ComputableInPolyTime (fun x => 4 * (i x * n x + j x) + r x) encIn encUnary := by
    have hmul1 := ComputableInPolyTime.unary_mul' hi hn
    have hadd1 := ComputableInPolyTime.unary_add' hmul1 hj
    have hmul2 := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hadd1
    exact ComputableInPolyTime.unary_add' hmul2 hr
  exact ComputableInPolyTime.bitsGetDWithInput hM hidx false

/-! ### Concrete `matOfRaw` and `composePOMat` -/

/-- Read bit `r ∈ {0, 1, 2, 3}` of a `RawConstraint`. -/
@[expose]
public def rawBit (rc : RawConstraint) (r : ℕ) : Bool :=
  if r == 0 then rc.hasLt
  else if r == 1 then rc.hasGt
  else if r == 2 then rc.hasPar
  else rc.hasEq

private theorem rawBit_toIdx (rc : RawConstraint) (r : PotRel) :
    rawBit rc r.toIdx = true ↔ r ∈ rc.allowedSet := by
  cases r <;> simp [rawBit, PotRel.toIdx]

/-- Whether `rc` allows relation index `r` on ordered variable pair `(i, j)`. -/
@[expose]
public def rawConstraintAllows (rc : RawConstraint) (i j r : ℕ) : Bool :=
  let d := if rc.lhs == i && rc.rhs == j then rawBit rc r else true
  let inv := if rc.lhs == j && rc.rhs == i then rawBit rc (PotRel.invIdx r) else true
  d && inv

/-- Convert a `RawPotInstance` to its `4 * n * n` bit matrix. -/
public def matOfRaw (I : RawPotInstance) : List Bool :=
  buildMat I.numVars fun i j r => I.constraints.all fun rc => rawConstraintAllows rc i j r

/-- Exact agreement between `matOfRaw I` and `I.toMultiRelNet`. -/
public theorem matToMrn_matOfRaw (I : RawPotInstance) :
    matToMrn I.numVars (matOfRaw I) = I.toMultiRelNet := by
  funext i j; ext r
  rw [mem_matToMrn_iff, RawPotInstance.mem_toMultiRelNet_iff]
  unfold matOfRaw
  rw [matGet_buildMat _ _ i.isLt j.isLt r.toIdx_lt_four]
  simp only [List.all_eq_true, rawConstraintAllows, Bool.and_eq_true]
  constructor
  · intro h rc hrc
    have hrc' := h rc hrc
    constructor
    · rintro ⟨hl, hr'⟩
      have h1 := hrc'.1
      simp only [hl, hr', beq_self_eq_true] at h1
      exact (rawBit_toIdx rc r).mp h1
    · rintro ⟨hl, hr'⟩
      have h2 := hrc'.2
      simp only [hl, hr', beq_self_eq_true, PotRel.invIdx_toIdx] at h2
      exact (rawBit_toIdx rc r.inv).mp h2
  · intro h rc hrc
    obtain ⟨h1, h2⟩ := h rc hrc
    constructor
    · split_ifs with hc
      · simp only [beq_iff_eq] at hc
        exact (rawBit_toIdx rc r).mpr (h1 hc)
      · rfl
    · split_ifs with hc
      · simp only [beq_iff_eq] at hc
        rw [PotRel.invIdx_toIdx]
        exact (rawBit_toIdx rc r.inv).mpr (h2 hc)
      · rfl

/-- `matOfRaw` is computable in polynomial time. -/
public theorem computableInPolyTime_matOfRaw :
    ComputableInPolyTime matOfRaw encRawPotInstance encBits := by
  unfold matOfRaw
  have hnum : ComputableInPolyTime (fun I : RawPotInstance => I.numVars)
      encRawPotInstance encUnary :=
    (by fun_prop : ComputableInPolyTime Prod.fst
      (encPair encUnary (encList encRawConstraint)) encUnary).comp
      (ComputableInPolyTime.of_eq
        (f := fun I : RawPotInstance => (I.numVars, I.constraints)) fun _ => rfl)
  have hcs : ComputableInPolyTime (fun I : RawPotInstance => I.constraints)
      encRawPotInstance (encList encRawConstraint) :=
    (by fun_prop : ComputableInPolyTime Prod.snd
      (encPair encUnary (encList encRawConstraint)) (encList encRawConstraint)).comp
      (ComputableInPolyTime.of_eq
        (f := fun I : RawPotInstance => (I.numVars, I.constraints)) fun _ => rfl)
  refine computableInPolyTime_buildMat hnum ?_
  let encQ := encPair (encPair (encPair encRawPotInstance encUnary) encUnary) encUnary
  let encRC := encPair (encPair encNat encNat)
    (encPair (encPair encBool encBool) (encPair encBool encBool))
  have hlist : ComputableInPolyTime (fun q : ((RawPotInstance × ℕ) × ℕ) × ℕ => q.1.1.1.constraints)
      encQ (encList encRawConstraint) :=
    hcs.comp (by fun_prop)
  refine ComputableInPolyTime.allWithInput hlist ?_
  have hrc : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint =>
        ((p.2.lhs, p.2.rhs), ((p.2.hasLt, p.2.hasGt), (p.2.hasPar, p.2.hasEq))))
      (encPair encQ encRawConstraint) encRC :=
    (ComputableInPolyTime.of_eq
      (f := fun rc : RawConstraint => ((rc.lhs, rc.rhs), ((rc.hasLt, rc.hasGt),
        (rc.hasPar, rc.hasEq)))) fun _ => rfl).comp
      (by fun_prop : ComputableInPolyTime Prod.snd (encPair encQ encRawConstraint) encRawConstraint)
  have hlhs : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.2.lhs)
      (encPair encQ encRawConstraint) encNat :=
    (by fun_prop : ComputableInPolyTime (fun x : (ℕ × ℕ) × _ => x.1.1) encRC encNat).comp hrc
  have hrhs : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.2.rhs)
      (encPair encQ encRawConstraint) encNat :=
    (by fun_prop : ComputableInPolyTime (fun x : (ℕ × ℕ) × _ => x.1.2) encRC encNat).comp hrc
  have hlt : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.2.hasLt)
      (encPair encQ encRawConstraint) encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ((Bool × Bool) × (Bool × Bool)) => x.2.1.1) encRC encBool).comp hrc
  have hgt : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.2.hasGt)
      (encPair encQ encRawConstraint) encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ((Bool × Bool) × (Bool × Bool)) => x.2.1.2) encRC encBool).comp hrc
  have hpar : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.2.hasPar)
      (encPair encQ encRawConstraint) encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ((Bool × Bool) × (Bool × Bool)) => x.2.2.1) encRC encBool).comp hrc
  have heq : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.2.hasEq)
      (encPair encQ encRawConstraint) encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × ((Bool × Bool) × (Bool × Bool)) => x.2.2.2) encRC encBool).comp hrc
  have hi : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.1.1.1.2)
      (encPair encQ encRawConstraint) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hj : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.1.1.2)
      (encPair encQ encRawConstraint) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hr : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => p.1.2)
      (encPair encQ encRawConstraint) encUnary := by fun_prop
  have hrawBit : ∀ (idx : ((((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint) → ℕ),
      ComputableInPolyTime idx (encPair encQ encRawConstraint) encUnary →
      ComputableInPolyTime (fun p => rawBit p.2 (idx p)) (encPair encQ encRawConstraint) encBool :=
    fun idx hidx => by
      unfold rawBit
      have c0 := hidx.beq (ComputableInPolyTime.const 0)
      have c1 := hidx.beq (ComputableInPolyTime.const 1)
      have c2 := hidx.beq (ComputableInPolyTime.const 2)
      exact c0.ite hlt (c1.ite hgt (c2.ite hpar heq))
  have hinvIdx : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint => PotRel.invIdx p.1.2)
      (encPair encQ encRawConstraint) encUnary := by
    unfold PotRel.invIdx
    exact (hr.beq (ComputableInPolyTime.const 0)).ite (ComputableInPolyTime.const 1)
      ((hr.beq (ComputableInPolyTime.const 1)).ite (ComputableInPolyTime.const 0) hr)
  unfold rawConstraintAllows
  dsimp only
  have hd : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint =>
        if (p.2.lhs == p.1.1.1.2 && p.2.rhs == p.1.1.2) = true then rawBit p.2 p.1.2 else true)
      (encPair encQ encRawConstraint) encBool :=
    (ComputableInPolyTime.bool_and.comp ((hlhs.beq hi).prod (hrhs.beq hj))).ite
      (hrawBit _ hr) (ComputableInPolyTime.const true)
  have hinv : ComputableInPolyTime
      (fun p : (((RawPotInstance × ℕ) × ℕ) × ℕ) × RawConstraint =>
        if (p.2.lhs == p.1.1.2 && p.2.rhs == p.1.1.1.2) = true then
          rawBit p.2 (PotRel.invIdx p.1.2)
        else true)
      (encPair encQ encRawConstraint) encBool :=
    (ComputableInPolyTime.bool_and.comp ((hlhs.beq hj).prod (hrhs.beq hi))).ite
      (hrawBit _ hinvIdx) (ComputableInPolyTime.const true)
  exact ComputableInPolyTime.bool_and.comp (hd.prod hinv)

/-- Relation index induced by layer list `cls : List ℕ` on `(i, j)`. -/
@[expose]
public def clsRel (cls : List ℕ) (i j : ℕ) : ℕ :=
  if i == j then 3
  else if cls.getD i 0 < cls.getD j 0 then 0
  else if cls.getD j 0 < cls.getD i 0 then 1
  else 2

/-- Exact agreement between `clsRel cls` and `inducedRel (poOfLayer ...)`. -/
public theorem clsRel_eq_inducedRel {n : ℕ} (cls : List ℕ) (i j : Fin n) :
    PotRel.ofIdx (clsRel cls i.val j.val) =
      inducedRel (poOfLayer fun u : Fin n => cls.getD u.val 0) i j := by
  rw [inducedRel_poOfLayer]
  unfold clsRel
  by_cases h1 : i = j
  · subst h1; simp [PotRel.ofIdx]
  · have h1' : (i.val == j.val) = false := beq_false_of_ne (fun h => h1 (Fin.ext h))
    simp only [h1, h1', Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl

/-- Bit-matrix implementation of `composePO (poOfLayer cls) f`. -/
public def composePOMat (n : ℕ) (cls : List ℕ) (M : List Bool) : List Bool :=
  buildMat n fun i j r =>
    matGet n M i j r &&
      (let pr := clsRel cls i j
       if pr == 0 then r != 1
       else if pr == 1 then r != 0
       else if pr == 3 then r == 3
       else true)

/-- Exact agreement between `composePOMat` and `composePO`. -/
public theorem matToMrn_composePOMat (n : ℕ) (cls : List ℕ) (M : List Bool) :
    matToMrn n (composePOMat n cls M) =
      composePO (poOfLayer fun u : Fin n => cls.getD u.val 0) (matToMrn n M) := by
  funext i j; ext r
  rw [mem_composePO_iff, mem_matToMrn_iff, mem_matToMrn_iff]
  unfold composePOMat
  rw [matGet_buildMat _ _ i.isLt j.isLt r.toIdx_lt_four]
  rw [← clsRel_eq_inducedRel cls i j]
  simp only [Bool.and_eq_true]
  have hpr : clsRel cls i.val j.val < 4 := by unfold clsRel; split_ifs <;> decide
  set pr := clsRel cls i.val j.val
  interval_cases pr <;> cases r <;> simp [PotRel.ofIdx, PotRel.toIdx]

/-- `composePOMat` is computable in polynomial time. -/
public theorem computableInPolyTime_composePOMat :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool => composePOMat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encBits) encBits := by
  unfold composePOMat
  let encIn := encPair (encPair encUnary (encList encUnary)) encBits
  have hn : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool => p.1.1) encIn encUnary := by
    fun_prop
  refine computableInPolyTime_buildMat hn ?_
  let encQ := encPair (encPair (encPair encIn encUnary) encUnary) encUnary
  have hcls : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q.1.1.1.1.2)
      encQ (encList encUnary) := by fun_prop
  have hM : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q.1.1.1.2)
      encQ encBits := by fun_prop
  have hn' : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1)
      encQ encUnary := by fun_prop
  have hi : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q.1.1.2)
      encQ encUnary := by fun_prop
  have hj : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q.1.2)
      encQ encUnary := by fun_prop
  have hr : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q.2)
      encQ encUnary := by fun_prop
  have hget := computableInPolyTime_matGet hn' hM hi hj hr
  have hci := ComputableInPolyTime.listGetDWithInput hcls hi 0
  have hcj := ComputableInPolyTime.listGetDWithInput hcls hj 0
  have hpr : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => clsRel q.1.1.1.1.2 q.1.1.2 q.1.2)
      encQ encUnary := by
    unfold clsRel
    have hlt1 := ComputableInPolyTime.unary_lt' hci hcj
    have hlt2 := ComputableInPolyTime.unary_lt' hcj hci
    have hite : ComputableInPolyTime
        (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ =>
          if (q.1.1.2 == q.1.2) = true then 3
          else if decide (q.1.1.1.1.2.getD q.1.1.2 0 < q.1.1.1.1.2.getD q.1.2 0) = true then 0
          else if decide (q.1.1.1.1.2.getD q.1.2 0 < q.1.1.1.1.2.getD q.1.1.2 0) = true then 1
          else 2) encQ encUnary :=
      (hi.beq hj).ite (ComputableInPolyTime.const 3)
        (hlt1.ite (ComputableInPolyTime.const 0)
          (hlt2.ite (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)))
    refine hite.of_enc_eq fun q => ?_
    simp only [decide_eq_true_eq]
  have hfilt : ComputableInPolyTime
      (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ =>
        let pr := clsRel q.1.1.1.1.2 q.1.1.2 q.1.2
        if pr == 0 then q.2 != 1
        else if pr == 1 then q.2 != 0
        else if pr == 3 then q.2 == 3
        else true)
      encQ encBool := by
    dsimp only
    have hne1 : ComputableInPolyTime (fun q => q.2 != 1) encQ encBool :=
      ComputableInPolyTime.bool_not.comp (hr.beq (ComputableInPolyTime.const 1))
    have hne0 : ComputableInPolyTime (fun q => q.2 != 0) encQ encBool :=
      ComputableInPolyTime.bool_not.comp (hr.beq (ComputableInPolyTime.const 0))
    have heq3 : ComputableInPolyTime (fun q => q.2 == 3) encQ encBool :=
      hr.beq (ComputableInPolyTime.const 3)
    exact (hpr.beq (ComputableInPolyTime.const 0)).ite hne1
      ((hpr.beq (ComputableInPolyTime.const 1)).ite hne0
        ((hpr.beq (ComputableInPolyTime.const 3)).ite heq3 (ComputableInPolyTime.const true)))
  exact ComputableInPolyTime.bool_and.comp (hget.prod hfilt)

/-! ### 3-Consistency Closure in Bit-Matrix Form and Lemma `lem:todotfpoly` -/

/-- The `Fin 3` relational network determined by upper-triangle indices `(r01, r02, r12)`. -/
@[expose]
public def rel3 (r01 r02 r12 : PotRel) : RelNet (Fin 3) := fun a b =>
  if a = b then .eq
  else if a = 0 ∧ b = 1 then r01
  else if a = 0 ∧ b = 2 then r02
  else if a = 1 ∧ b = 2 then r12
  else if a = 1 ∧ b = 0 then r01.inv
  else if a = 2 ∧ b = 0 then r02.inv
  else r12.inv

/-- Diagonal entries of `rel3` are `.eq`. -/
public theorem rel3_diag (r01 r02 r12 : PotRel) (a : Fin 3) : rel3 r01 r02 r12 a a = .eq := by
  simp [rel3]

/-- Off-diagonal entry `(0, 1)` of `rel3`. -/
public theorem rel3_01 (r01 r02 r12 : PotRel) : rel3 r01 r02 r12 0 1 = r01 := rfl

/-- Off-diagonal entry `(0, 2)` of `rel3`. -/
public theorem rel3_02 (r01 r02 r12 : PotRel) : rel3 r01 r02 r12 0 2 = r02 := rfl

/-- Off-diagonal entry `(1, 2)` of `rel3`. -/
public theorem rel3_12 (r01 r02 r12 : PotRel) : rel3 r01 r02 r12 1 2 = r12 := rfl

/-- Off-diagonal entry `(1, 0)` of `rel3`. -/
public theorem rel3_10 (r01 r02 r12 : PotRel) : rel3 r01 r02 r12 1 0 = r01.inv := rfl

/-- Off-diagonal entry `(2, 0)` of `rel3`. -/
public theorem rel3_20 (r01 r02 r12 : PotRel) : rel3 r01 r02 r12 2 0 = r02.inv := rfl

/-- Off-diagonal entry `(2, 1)` of `rel3`. -/
public theorem rel3_21 (r01 r02 r12 : PotRel) : rel3 r01 r02 r12 2 1 = r12.inv := rfl

/-- Whether `(r01, r02, r12)` determines a consistent `RelNet (Fin 3)`. -/
@[expose]
public def triConsistent3 (r01 r02 r12 : ℕ) : Bool :=
  let g := rel3 (PotRel.ofIdx r01) (PotRel.ofIdx r02) (PotRel.ofIdx r12)
  decide (∀ x y z : Fin 3,
    (g x y = .lt ∨ g x y = .eq) → (g y z = .lt ∨ g y z = .eq) →
    (g x z = .lt ∨ g x z = .eq) ∧ ((g x y = .lt ∨ g y z = .lt) → g x z = .lt))

/-- Exact equivalence between `triConsistent3` and `IsConsistentRelNet (rel3 ...)`. -/
public theorem triConsistent3_iff (r01 r02 r12 : PotRel) :
    triConsistent3 r01.toIdx r02.toIdx r12.toIdx = true ↔
      IsConsistentRelNet (rel3 r01 r02 r12) := by
  rw [isConsistentRelNet_iff]
  unfold triConsistent3
  simp only [PotRel.ofIdx_toIdx, decide_eq_true_eq]
  have hrefl : ∀ x : Fin 3, rel3 r01 r02 r12 x x = .eq := fun x => by simp [rel3]
  have hsym : ∀ x y : Fin 3, rel3 r01 r02 r12 y x = (rel3 r01 r02 r12 x y).inv := by
    intro x y
    fin_cases x <;> fin_cases y <;> cases r01 <;> cases r02 <;> cases r12 <;> rfl
  exact ⟨fun h => ⟨hrefl, hsym, h⟩, fun h => h.2.2⟩

/-- Check whether `(i, j, r)` extends to a consistent `RelNet` on `{i, j, k}` inside `M`. -/
@[expose]
public def ext3At (n : ℕ) (M : List Bool) (i j k r : ℕ) : Bool :=
  allRelIdxs.any fun r1 =>
    allRelIdxs.any fun r2 =>
      (if i == j then r == 3 && r1 == r2 else true) &&
      (if i == k then r1 == 3 && r2 == PotRel.invIdx r else true) &&
      (if j == k then r2 == 3 && r1 == r else true) &&
      triConsistent3 r r1 r2 &&
      matGet n M i i 3 && matGet n M j j 3 && matGet n M k k 3 &&
      matGet n M i j r && matGet n M j i (PotRel.invIdx r) &&
      matGet n M i k r1 && matGet n M k i (PotRel.invIdx r1) &&
      matGet n M j k r2 && matGet n M k j (PotRel.invIdx r2)

/-- Exact equivalence between `ext3At` and local 3-consistency on `{i, j, k}`. -/
public theorem ext3At_iff (n : ℕ) (M : List Bool) (i j k : Fin n) (r : PotRel) :
    ext3At n M i.val j.val k.val r.toIdx = true ↔
      ∃ g : RelNet ({i, j, k} : Set (Fin n)), IsConsistentRelNet g ∧
        (∀ u v, g u v ∈ matToMrn n M u.1 v.1) ∧
        g ⟨i, by simp⟩ ⟨j, by simp⟩ = r := by
  unfold ext3At
  simp only [List.any_eq_true, PotRel.mem_allRelIdxs_iff, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨r1, hr1, r2, hr2, hcond⟩
    have ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hij_eq, hik_eq⟩, hjk_eq⟩, htri⟩, hmii⟩, hmjj⟩, hmkk⟩,
      hmij⟩, hmji⟩, hmik⟩, hmki⟩, hmjk⟩, hmkj⟩ := hcond
    let p1 := PotRel.ofIdx r1
    let p2 := PotRel.ofIdx r2
    have htri' : IsConsistentRelNet (rel3 r p1 p2) := by
      rw [← triConsistent3_iff]
      simpa [p1, p2, PotRel.toIdx_ofIdx hr1, PotRel.toIdx_ofIdx hr2] using htri
    rcases htri' with ⟨S, PS, φ, hφ⟩
    let idxOf : ({i, j, k} : Set (Fin n)) → Fin 3 := fun u =>
      if u.1 = i then 0 else if u.1 = j then 1 else 2
    let g : RelNet ({i, j, k} : Set (Fin n)) := fun u v => rel3 r p1 p2 (idxOf u) (idxOf v)
    refine ⟨g, ⟨S, PS, fun u => φ (idxOf u), fun u v => hφ (idxOf u) (idxOf v)⟩, ?_, ?_⟩
    · intro u v
      rw [mem_matToMrn_iff]
      have hidx_val : ∀ w : ({i, j, k} : Set (Fin n)),
          (idxOf w = 0 → w.1 = i) ∧ (idxOf w = 1 → w.1 = j) ∧ (idxOf w = 2 → w.1 = k) := by
        intro w
        have hw : w.1 = i ∨ w.1 = j ∨ w.1 = k := by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using w.2
        dsimp only [idxOf]
        split_ifs with h1 h2
        · exact ⟨fun _ => h1, fun h => (by cases h), fun h => (by cases h)⟩
        · exact ⟨fun h => (by cases h), fun _ => h2, fun h => (by cases h)⟩
        · exact ⟨fun h => (by cases h), fun h => (by cases h),
            fun _ => (hw.resolve_left h1).resolve_left h2⟩
      have hu := hidx_val u; have hv := hidx_val v
      have hgi : ∀ a b : Fin 3,
          (a = 0 → b = 0 → u.1 = i → v.1 = i → matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) ∧
          (a = 1 → b = 1 → u.1 = j → v.1 = j → matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) ∧
          (a = 2 → b = 2 → u.1 = k → v.1 = k → matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) ∧
          (a = 0 → b = 1 → u.1 = i → v.1 = j → matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) ∧
          (a = 1 → b = 0 → u.1 = j → v.1 = i → matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) ∧
          (a = 0 → b = 2 → u.1 = i → v.1 = k → matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) ∧
          (a = 2 → b = 0 → u.1 = k → v.1 = i → matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) ∧
          (a = 1 → b = 2 → u.1 = j → v.1 = k → matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) ∧
          (a = 2 → b = 1 → u.1 = k → v.1 = j →
            matGet n M u.1 v.1 (rel3 r p1 p2 a b).toIdx = true) := by
        intro a b
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl rfl h1 h2; rw [h1, h2]; simpa [rel3, PotRel.toIdx] using hmii
        · rintro rfl rfl h1 h2; rw [h1, h2]; simpa [rel3, PotRel.toIdx] using hmjj
        · rintro rfl rfl h1 h2; rw [h1, h2]; simpa [rel3, PotRel.toIdx] using hmkk
        · rintro rfl rfl h1 h2; rw [h1, h2]; simpa [rel3] using hmij
        · rintro rfl rfl h1 h2; rw [h1, h2]
          simpa [rel3, PotRel.invIdx_toIdx] using hmji
        · rintro rfl rfl h1 h2; rw [h1, h2]
          simpa [rel3, p1, PotRel.toIdx_ofIdx hr1] using hmik
        · rintro rfl rfl h1 h2; rw [h1, h2]
          simpa [rel3, p1, ← PotRel.ofIdx_invIdx hr1, PotRel.toIdx_ofIdx
            (show PotRel.invIdx r1 < 4 by unfold PotRel.invIdx; split_ifs <;> omega)] using hmki
        · rintro rfl rfl h1 h2; rw [h1, h2]
          simpa [rel3, p2, PotRel.toIdx_ofIdx hr2] using hmjk
        · rintro rfl rfl h1 h2; rw [h1, h2]
          simpa [rel3, p2, ← PotRel.ofIdx_invIdx hr2, PotRel.toIdx_ofIdx
            (show PotRel.invIdx r2 < 4 by unfold PotRel.invIdx; split_ifs <;> omega)] using hmkj
      dsimp only [g]
      have ha3 : idxOf u = 0 ∨ idxOf u = 1 ∨ idxOf u = 2 := by
        match idxOf u with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
      have hb3 : idxOf v = 0 ∨ idxOf v = 1 ∨ idxOf v = 2 := by
        match idxOf v with
        | ⟨0, _⟩ => exact Or.inl rfl
        | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
        | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)
      rcases ha3 with ha | ha | ha <;> rcases hb3 with hb | hb | hb
      · exact (hgi _ _).1 ha hb (hu.1 ha) (hv.1 hb)
      · exact (hgi _ _).2.2.2.1 ha hb (hu.1 ha) (hv.2.1 hb)
      · exact (hgi _ _).2.2.2.2.2.1 ha hb (hu.1 ha) (hv.2.2 hb)
      · exact (hgi _ _).2.2.2.2.1 ha hb (hu.2.1 ha) (hv.1 hb)
      · exact (hgi _ _).2.1 ha hb (hu.2.1 ha) (hv.2.1 hb)
      · exact (hgi _ _).2.2.2.2.2.2.2.1 ha hb (hu.2.1 ha) (hv.2.2 hb)
      · exact (hgi _ _).2.2.2.2.2.2.1 ha hb (hu.2.2 ha) (hv.1 hb)
      · exact (hgi _ _).2.2.2.2.2.2.2.2 ha hb (hu.2.2 ha) (hv.2.1 hb)
      · exact (hgi _ _).2.2.1 ha hb (hu.2.2 ha) (hv.2.2 hb)
    · dsimp only [g, idxOf]
      by_cases hij : j = i
      · subst hij
        simp only [↓reduceIte, rel3]
        simp only [↓reduceIte] at hij_eq
        have hr3 : r = .eq := by cases r <;> simp [PotRel.toIdx] at hij_eq ⊢
        exact hr3.symm
      · simp [hij, rel3]
  · rintro ⟨g, hg, hgm, hgr⟩
    have hgc := (isConsistentRelNet_iff g).mp hg
    let pi : ({i, j, k} : Set (Fin n)) := ⟨i, by simp⟩
    let pj : ({i, j, k} : Set (Fin n)) := ⟨j, by simp⟩
    let pk : ({i, j, k} : Set (Fin n)) := ⟨k, by simp⟩
    have hgr' : g pi pj = r := hgr
    let p1 := g pi pk
    let p2 := g pj pk
    refine ⟨p1.toIdx, p1.toIdx_lt_four, p2.toIdx, p2.toIdx_lt_four, ?_⟩
    have hm : ∀ u v : ({i, j, k} : Set (Fin n)), matGet n M u.1.val v.1.val (g u v).toIdx = true :=
      fun u v => (mem_matToMrn_iff n M u.1 v.1 (g u v)).mp (hgm u v)
    have htri : IsConsistentRelNet (rel3 r p1 p2) := by
      rcases hg with ⟨S, PS, φ, hφ⟩
      let elem : Fin 3 → ({i, j, k} : Set (Fin n)) := fun a =>
        if a = 0 then pi else if a = 1 then pj else pk
      refine ⟨S, PS, fun a => φ (elem a), fun a b => ?_⟩
      rw [hφ]
      fin_cases a <;> fin_cases b <;>
        dsimp only [elem, rel3, p1, p2]
      all_goals first
        | (simp [hgc.1, hgr']; done)
        | (simp only [Fin.reduceFinMk, Fin.mk_one, Fin.zero_eta, Fin.isValue, Fin.reduceEq,
            one_ne_zero, zero_ne_one, and_self, and_true, and_false, ↓reduceIte]
           first | (rw [hgc.2.1]; done) | rw [hgc.2.1, hgr'])
    have htr3 := (triConsistent3_iff r p1 p2).mpr htri
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, htr3⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · by_cases h : i.val = j.val
      · have hij : i = j := Fin.ext h
        have hpeq : pi = pj := Subtype.ext hij
        have hreq : r = .eq := by rw [← hgr', hpeq, hgc.1]
        simp [h, hreq, PotRel.toIdx, p1, p2, hpeq]
      · simp [h]
    · by_cases h : i.val = k.val
      · have hik : i = k := Fin.ext h
        have hpeq : pi = pk := Subtype.ext hik
        have hp1 : p1 = .eq := by dsimp only [p1]; rw [hpeq, hgc.1]
        have hp2 : p2 = r.inv := by dsimp only [p2]; rw [← hpeq, hgc.2.1 pi pj, hgr']
        have h1 : p1.toIdx = 3 := by rw [hp1]; rfl
        have h2 : p2.toIdx = PotRel.invIdx r.toIdx := by rw [hp2, PotRel.invIdx_toIdx]
        simp [h, h1, h2]
      · simp [h]
    · by_cases h : j.val = k.val
      · have hjk : j = k := Fin.ext h
        have hpeq : pj = pk := Subtype.ext hjk
        have hp2 : p2 = .eq := by dsimp only [p2]; rw [hpeq, hgc.1]
        have hp1 : p1 = r := by dsimp only [p1]; rw [← hpeq, hgr']
        simp [h, hp1, hp2, PotRel.toIdx]
      · simp [h]
    · simpa [PotRel.toIdx, hgc.1] using hm pi pi
    · simpa [PotRel.toIdx, hgc.1] using hm pj pj
    · simpa [PotRel.toIdx, hgc.1] using hm pk pk
    · simpa [pi, pj, hgr'] using hm pi pj
    · have hji := hm pj pi; rwa [hgc.2.1 pi pj, hgr', ← PotRel.invIdx_toIdx] at hji
    · exact hm pi pk
    · have hki := hm pk pi; rwa [hgc.2.1 pi pk, ← PotRel.invIdx_toIdx] at hki
    · exact hm pj pk
    · have hkj := hm pk pj; rwa [hgc.2.1 pj pk, ← PotRel.invIdx_toIdx] at hkj

/-- One sweep of 3-consistency filtering in bit-matrix form. -/
public def threeConsStepMat (n : ℕ) (M : List Bool) : List Bool :=
  buildMat n fun i j r =>
    matGet n M i j r &&
      (if i == j then
        r == 3 &&
          (List.range n).all fun b =>
            (List.range n).all fun c =>
              allRelIdxs.any fun rbc => ext3At n M b c i rbc
      else
        (List.range n).all fun k => ext3At n M i j k r)

/-- Exact agreement between `threeConsStepMat` and `threeConsistentStep`. -/
public theorem matToMrn_threeConsStepMat (n : ℕ) (M : List Bool) :
    matToMrn n (threeConsStepMat n M) = threeConsistentStep (matToMrn n M) := by
  funext i j; ext r
  rw [mem_matToMrn_iff, mem_threeConsistentStep_iff, mem_matToMrn_iff]
  unfold threeConsStepMat
  rw [matGet_buildMat _ _ i.isLt j.isLt r.toIdx_lt_four]
  simp only [Bool.and_eq_true]
  refine and_congr_right fun _ => ?_
  by_cases hij : i = j
  · subst hij
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range, List.any_eq_true, PotRel.mem_allRelIdxs_iff]
    constructor
    · rintro ⟨hr3, hall⟩ a b c hi_mem _
      have hr_eq : r = .eq := by cases r <;> simp [PotRel.toIdx] at hr3 ⊢
      subst hr_eq
      have hset : ∃ u v : Fin n, ({a, b, c} : Set (Fin n)) = {u, v, i} := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem
        rcases hi_mem with rfl | rfl | rfl
        · exact ⟨b, c, by ext w; simp [or_comm, or_left_comm]⟩
        · exact ⟨a, c, by ext w; simp [or_comm, or_left_comm]⟩
        · exact ⟨a, b, by ext w; simp⟩
      rcases hset with ⟨u, v, hset⟩
      obtain ⟨rbc, hrbc, hext⟩ := hall u.val u.isLt v.val v.isLt
      have hrbc' : (PotRel.ofIdx rbc).toIdx = rbc := PotRel.toIdx_ofIdx hrbc
      rw [← hrbc'] at hext
      obtain ⟨g, hg, hgm, _⟩ := (ext3At_iff n M u v i (PotRel.ofIdx rbc)).mp hext
      have hgc := (isConsistentRelNet_iff g).mp hg
      have hmem_map : ∀ x : ({a, b, c} : Set (Fin n)), x.1 ∈ ({u, v, i} : Set (Fin n)) :=
        fun x => hset ▸ x.2
      refine ⟨fun x y => g ⟨x.1, hmem_map x⟩ ⟨y.1, hmem_map y⟩, ?_,
        fun x y => hgm ⟨x.1, hmem_map x⟩ ⟨y.1, hmem_map y⟩, hgc.1 ⟨i, by simp⟩⟩
      rcases hg with ⟨S, PS, φ, hφ⟩
      exact ⟨S, PS, fun x => φ ⟨x.1, hmem_map x⟩, fun x y => hφ _ _⟩
    · intro hall
      refine ⟨?_, fun b hb c hc => ?_⟩
      · obtain ⟨g, hg, _, hgr⟩ := hall i i i (by simp) (by simp)
        rw [← hgr, ((isConsistentRelNet_iff g).mp hg).1]; rfl
      · let bf : Fin n := ⟨b, hb⟩; let cf : Fin n := ⟨c, hc⟩
        obtain ⟨g, hg, hgm, _⟩ := hall bf cf i (by simp) (by simp)
        refine ⟨(g ⟨bf, by simp⟩ ⟨cf, by simp⟩).toIdx, (g _ _).toIdx_lt_four, ?_⟩
        exact (ext3At_iff n M bf cf i _).mpr ⟨g, hg, hgm, rfl⟩
  · have hne : (i.val == j.val) = false := beq_false_of_ne (fun h => hij (Fin.ext h))
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range]
    constructor
    · intro hall a b c hi_mem hj_mem
      have hset : ∃ k : Fin n, ({a, b, c} : Set (Fin n)) = {i, j, k} := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem hj_mem
        rcases hi_mem with rfl | rfl | rfl <;> rcases hj_mem with rfl | rfl | rfl
        · exact absurd rfl hij
        · exact ⟨c, by ext w; simp⟩
        · exact ⟨b, by ext w; simp [or_comm]⟩
        · exact ⟨c, by ext w; simp [or_left_comm]⟩
        · exact absurd rfl hij
        · exact ⟨a, by ext w; simp [or_comm, or_left_comm]⟩
        · exact ⟨b, by ext w; simp [or_comm, or_left_comm]⟩
        · exact ⟨a, by ext w; simp [or_comm, or_left_comm]⟩
        · exact absurd rfl hij
      rcases hset with ⟨k, hset⟩
      obtain ⟨g, hg, hgm, hgr⟩ := (ext3At_iff n M i j k r).mp (hall k.val k.isLt)
      have hmem_map : ∀ x : ({a, b, c} : Set (Fin n)), x.1 ∈ ({i, j, k} : Set (Fin n)) :=
        fun x => hset ▸ x.2
      refine ⟨fun x y => g ⟨x.1, hmem_map x⟩ ⟨y.1, hmem_map y⟩, ?_,
        fun x y => hgm ⟨x.1, hmem_map x⟩ ⟨y.1, hmem_map y⟩, hgr⟩
      rcases hg with ⟨S, PS, φ, hφ⟩
      exact ⟨S, PS, fun x => φ ⟨x.1, hmem_map x⟩, fun x y => hφ _ _⟩
    · intro hall k hk
      let kf : Fin n := ⟨k, hk⟩
      exact (ext3At_iff n M i j kf r).mpr (hall i j kf (by simp) (by simp))

/-- Bit-matrix 3-consistency closure (`4 * n * n` sweeps). -/
public def threeConsClosureMat (n : ℕ) (M : List Bool) : List Bool :=
  (threeConsStepMat n)^[4 * n * n] M

/-- Exact iteration agreement between `threeConsClosureMat` and `threeConsistentStep`. -/
public theorem matToMrn_threeConsClosureMat (n : ℕ) (M : List Bool) :
    matToMrn n (threeConsClosureMat n M) = threeConsistentStep^[4 * n * n] (matToMrn n M) := by
  unfold threeConsClosureMat
  have hiter : ∀ k, matToMrn n ((threeConsStepMat n)^[k] M) =
      threeConsistentStep^[k] (matToMrn n M) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        matToMrn_threeConsStepMat, ih]
  exact hiter (4 * n * n)

private theorem threeConsClosureMat_le (n : ℕ) (M : List Bool) :
    leMrn (matToMrn n (threeConsClosureMat n M)) (matToMrn n M) := by
  rw [matToMrn_threeConsClosureMat]
  have h : ∀ k, leMrn (threeConsistentStep^[k] (matToMrn n M)) (matToMrn n M) := by
    intro k
    induction k with
    | zero => exact leMrn_refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact leMrn_trans (threeConsistentStep_le _) ih
  exact h _

private theorem threeConsClosureMat_isThreeConsistent (n : ℕ) (M : List Bool) :
    IsThreeConsistent (matToMrn n (threeConsClosureMat n M)) := by
  rw [matToMrn_threeConsClosureMat]
  have hcard_le : ∀ f : MultiRelNet (Fin n),
      (∑ x : Fin n, ∑ y : Fin n, (f x y).card) ≤ 4 * n * n := fun f => by
    calc (∑ x : Fin n, ∑ y : Fin n, (f x y).card)
        ≤ ∑ _x : Fin n, ∑ _y : Fin n, 4 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            by simpa using (Finset.card_le_univ (f x y))
      _ = 4 * n * n := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hlt : ∀ {f g : MultiRelNet (Fin n)}, leMrn f g → f ≠ g →
      (∑ x : Fin n, ∑ y : Fin n, (f x y).card) <
        (∑ x : Fin n, ∑ y : Fin n, (g x y).card) := fun {f g} hfg hne => by
    have hex : ∃ x y, f x y ≠ g x y := by
      by_contra hall; push Not at hall; exact hne (by funext x y; exact hall x y)
    rcases hex with ⟨x₀, y₀, hxy₀⟩
    have h1 : (f x₀ y₀).card < (g x₀ y₀).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hfg x₀ y₀, hxy₀⟩)
    have h2 : ∑ y : Fin n, (f x₀ y).card < ∑ y : Fin n, (g x₀ y).card :=
      Finset.sum_lt_sum (fun y _ => Finset.card_le_card (hfg x₀ y)) ⟨y₀, Finset.mem_univ y₀, h1⟩
    exact Finset.sum_lt_sum (fun x _ => Finset.sum_le_sum fun y _ => Finset.card_le_card (hfg x y))
      ⟨x₀, Finset.mem_univ x₀, h2⟩
  have hfix : ∀ m (f : MultiRelNet (Fin n)), (∑ x : Fin n, ∑ y : Fin n, (f x y).card) ≤ m →
      ∀ k, m ≤ k → threeConsistentStep (threeConsistentStep^[k] f) = threeConsistentStep^[k] f := by
    intro m; induction m with
    | zero =>
      intro f hc k _
      have hf : threeConsistentStep f = f := by
        by_contra hne; have := hlt (threeConsistentStep_le f) hne; omega
      rw [Function.iterate_fixed hf, hf]
    | succ m ih =>
      intro f hc k hk
      by_cases hf : threeConsistentStep f = f
      · rw [Function.iterate_fixed hf, hf]
      · have hlt' := hlt (threeConsistentStep_le f) hf
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega) k' (by omega)
  have hfp := hfix (4 * n * n) (matToMrn n M) (hcard_le _) (4 * n * n) le_rfl
  intro a b c x hx y hy r
  constructor
  · intro hr
    have hr' : r ∈ threeConsistentStep (threeConsistentStep^[4 * n * n] (matToMrn n M)) x y := by
      rwa [hfp]
    exact ((mem_threeConsistentStep_iff _ x y r).mp hr').2 a b c hx hy
  · rintro ⟨g, _, hgm, rfl⟩
    exact hgm ⟨x, hx⟩ ⟨y, hy⟩

/-- Exact consistency equivalence for total-order POT instances using `threeConsClosureMat`. -/
public theorem isConsistent_composePO_total_iff_threeConsClosureMat {n : ℕ}
    (T : LinearOrder (Fin n)) (M : List Bool)
    (hM : matToMrn n M = composePO T.toPartialOrder (matToMrn n M)) :
    IsConsistentMultiRelNet (matToMrn n M) ↔
      ∀ x y : Fin n, (matToMrn n (threeConsClosureMat n M) x y).Nonempty := by
  constructor
  · rintro ⟨g, hg, hgm⟩ x y
    rw [matToMrn_threeConsClosureMat]
    have hstep : ∀ h : MultiRelNet (Fin n), (∀ a b, g a b ∈ h a b) →
        ∀ a b, g a b ∈ threeConsistentStep h a b := fun h hh a b => by
      rw [mem_threeConsistentStep_iff]
      refine ⟨hh a b, fun u v w ha hb => ?_⟩
      rcases hg with ⟨S, PS, φ, hφ⟩
      exact ⟨fun p q => g p.1 q.1, ⟨S, PS, fun p => φ p.1, fun p q => hφ p.1 q.1⟩,
        fun p q => hh p.1 q.1, rfl⟩
    have hiter : ∀ k a b, g a b ∈ threeConsistentStep^[k] (matToMrn n M) a b := by
      intro k; induction k with
      | zero => exact hgm
      | succ k ih => intro a b; rw [Function.iterate_succ_apply']; exact hstep _ ih a b
    exact ⟨g x y, hiter (4 * n * n) x y⟩
  · intro hne
    have hTf : composePO T.toPartialOrder (matToMrn n (threeConsClosureMat n M)) =
        matToMrn n (threeConsClosureMat n M) :=
      composePO_eq_self_of_le (threeConsClosureMat_le n M) hM.symm
    have h3 := threeConsClosureMat_isThreeConsistent n M
    obtain ⟨hcons, hmem, _⟩ := greedyMaxPar_consistent T _ hTf h3 hne
    exact ⟨greedyMaxPar T _, hcons, fun x y => threeConsClosureMat_le n M x y (hmem x y)⟩

/-- `triConsistent3` is computable in polynomial time. -/
public theorem computableInPolyTime_triConsistent3 :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => triConsistent3 p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encBool := by
  have hfn : ∀ r01 r02 r12 : ℕ,
      triConsistent3 r01 r02 r12 =
        triConsistent3 (min r01 3) (min r02 3) (min r12 3) := by
    intro r01 r02 r12
    have hof : ∀ x, PotRel.ofIdx (min x 3) = PotRel.ofIdx x := fun x => by
      by_cases h : x < 4
      · interval_cases x <;> rfl
      · have h1 : min x 3 = 3 := Nat.min_eq_right (by omega)
        rw [h1]; rcases x with _ | _ | _ | _ | x <;> [omega; omega; omega; omega; rfl]
    simp only [triConsistent3, hof]
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ =>
        let a := min p.1.1 3; let b := min p.1.2 3; let c := min p.2 3
        allRelIdxs.any fun x =>
          allRelIdxs.any fun y =>
            allRelIdxs.any fun z =>
              (a == x) && (b == y) && (c == z) && triConsistent3 x y z)
      (encPair (encPair encUnary encUnary) encUnary) encBool := by
    let encP := encPair (encPair encUnary encUnary) encUnary
    have ha : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.1.1 3) encP encUnary :=
      ComputableInPolyTime.unary_min.comp
        ((by fun_prop : ComputableInPolyTime _ encP encUnary).prod (ComputableInPolyTime.const 3))
    have hb : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.1.2 3) encP encUnary :=
      ComputableInPolyTime.unary_min.comp
        ((by fun_prop : ComputableInPolyTime _ encP encUnary).prod (ComputableInPolyTime.const 3))
    have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => min p.2 3) encP encUnary :=
      ComputableInPolyTime.unary_min.comp
        ((by fun_prop : ComputableInPolyTime _ encP encUnary).prod (ComputableInPolyTime.const 3))
    refine ComputableInPolyTime.anyConst allRelIdxs fun x _ =>
      ComputableInPolyTime.anyConst allRelIdxs fun y _ =>
        ComputableInPolyTime.anyConst allRelIdxs fun z _ => ?_
    have h1 := ComputableInPolyTime.bool_and.comp
      ((ha.beq (ComputableInPolyTime.const x)).prod (hb.beq (ComputableInPolyTime.const y)))
    have h2 := ComputableInPolyTime.bool_and.comp
      (h1.prod (hc.beq (ComputableInPolyTime.const z)))
    exact ComputableInPolyTime.bool_and.comp
      (h2.prod (ComputableInPolyTime.const (triConsistent3 x y z)))
  refine hstep.of_enc_eq fun p => ?_
  dsimp only
  rw [hfn p.1.1 p.1.2 p.2]
  have hlt1 : min p.1.1 3 < 4 := by omega
  have hlt2 : min p.1.2 3 < 4 := by omega
  have hlt3 : min p.2 3 < 4 := by omega
  set a := min p.1.1 3; set b := min p.1.2 3; set c := min p.2 3
  apply congrArg encBool
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, PotRel.mem_allRelIdxs_iff]
  constructor
  · intro ht
    exact ⟨a, hlt1, b, hlt2, c, hlt3, by simp [ht]⟩
  · rintro ⟨x, _, y, _, z, _, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, ht⟩
    exact ht

/-- `ext3At` is computable in polynomial time. -/
public theorem computableInPolyTime_ext3At :
    ComputableInPolyTime
      (fun q : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ =>
        ext3At q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair (encPair (encPair encUnary encBits) encUnary) encUnary)
        encUnary) encUnary) encBool := by
  unfold ext3At
  let encBase := encPair (encPair (encPair (encPair (encPair encUnary encBits) encUnary) encUnary)
    encUnary) encUnary
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.const (encIn := encBase) (encOut := encList encUnary) allRelIdxs) ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.const (encIn := encPair encBase encUnary)
      (encOut := encList encUnary) allRelIdxs) ?_
  let encS := encPair (encPair encBase encUnary) encUnary
  have hidS : ComputableInPolyTime
      (fun p : ((((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => p) encS encS :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn := hidS.fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have hM := hidS.fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have hi := hidS.fst'.fst'.fst'.fst'.fst'.snd'
  have hj := hidS.fst'.fst'.fst'.fst'.snd'
  have hk := hidS.fst'.fst'.fst'.snd'
  have hr := hidS.fst'.fst'.snd'
  have hr1 := hidS.fst'.snd'
  have hr2 := hidS.snd'
  have hinv : ∀ {f : ((((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → ℕ},
      ComputableInPolyTime f encS encUnary →
      ComputableInPolyTime (fun p => PotRel.invIdx (f p)) encS encUnary := fun hf => by
    unfold PotRel.invIdx
    exact (hf.beq (ComputableInPolyTime.const 0)).ite (ComputableInPolyTime.const 1)
      ((hf.beq (ComputableInPolyTime.const 1)).ite (ComputableInPolyTime.const 0) hf)
  have hc1 := (hi.beq hj).ite
    (ComputableInPolyTime.bool_and.comp
      ((hr.beq (ComputableInPolyTime.const 3)).prod (hr1.beq hr2)))
    (ComputableInPolyTime.const true)
  have hc2 := (hi.beq hk).ite
    (ComputableInPolyTime.bool_and.comp
      ((hr1.beq (ComputableInPolyTime.const 3)).prod (hr2.beq (hinv hr))))
    (ComputableInPolyTime.const true)
  have hc3 := (hj.beq hk).ite
    (ComputableInPolyTime.bool_and.comp
      ((hr2.beq (ComputableInPolyTime.const 3)).prod (hr1.beq hr)))
    (ComputableInPolyTime.const true)
  have htri := computableInPolyTime_triConsistent3.comp ((hr.prod hr1).prod hr2)
  have hm1 := computableInPolyTime_matGet hn hM hi hi (ComputableInPolyTime.const 3)
  have hm2 := computableInPolyTime_matGet hn hM hj hj (ComputableInPolyTime.const 3)
  have hm3 := computableInPolyTime_matGet hn hM hk hk (ComputableInPolyTime.const 3)
  have hm4 := computableInPolyTime_matGet hn hM hi hj hr
  have hm5 := computableInPolyTime_matGet hn hM hj hi (hinv hr)
  have hm6 := computableInPolyTime_matGet hn hM hi hk hr1
  have hm7 := computableInPolyTime_matGet hn hM hk hi (hinv hr1)
  have hm8 := computableInPolyTime_matGet hn hM hj hk hr2
  have hm9 := computableInPolyTime_matGet hn hM hk hj (hinv hr2)
  have b_and := ComputableInPolyTime.bool_and
  exact (b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp
    ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp
      (hc1.prod hc2)).prod hc3)).prod htri)).prod hm1)).prod hm2)).prod hm3)).prod
      hm4)).prod hm5)).prod hm6)).prod hm7)).prod hm8)).prod hm9)).of_enc_eq fun _ => rfl

/-- `threeConsStepMat` is computable in polynomial time. -/
public theorem computableInPolyTime_threeConsStepMat :
    ComputableInPolyTime (fun p : ℕ × List Bool => threeConsStepMat p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold threeConsStepMat
  refine computableInPolyTime_buildMat (by fun_prop) ?_
  let encQ := encPair (encPair (encPair (encPair encUnary encBits) encUnary) encUnary) encUnary
  have hidQ : ComputableInPolyTime (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ => q) encQ encQ :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn := hidQ.fst'.fst'.fst'.fst'
  have hM := hidQ.fst'.fst'.fst'.snd'
  have hi := hidQ.fst'.fst'.snd'
  have hj := hidQ.fst'.snd'
  have hr := hidQ.snd'
  have hget := computableInPolyTime_matGet hn hM hi hj hr
  have hbranch_eq : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ =>
        q.2 == 3 && (List.range q.1.1.1.1).all fun b =>
          (List.range q.1.1.1.1).all fun c =>
            allRelIdxs.any fun rbc => ext3At q.1.1.1.1 q.1.1.1.2 b c q.1.1.2 rbc)
      encQ encBool := by
    have hall : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ =>
          (List.range q.1.1.1.1).all fun b =>
            (List.range q.1.1.1.1).all fun c =>
              allRelIdxs.any fun rbc => ext3At q.1.1.1.1 q.1.1.1.2 b c q.1.1.2 rbc)
        encQ encBool := by
      refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn) ?_
      have hid1 : ComputableInPolyTime (fun p : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => p)
          (encPair encQ encUnary) (encPair encQ encUnary) :=
        ComputableInPolyTime.of_eq fun _ => rfl
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.unary_range' (hn.comp hid1.fst')) ?_
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.const (encIn := encPair (encPair encQ encUnary) encUnary)
          (encOut := encList encUnary) allRelIdxs) ?_
      let encT := encPair (encPair (encPair encQ encUnary) encUnary) encUnary
      have hidT : ComputableInPolyTime
          (fun t : ((((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => t) encT encT :=
        ComputableInPolyTime.of_eq fun _ => rfl
      have ha := hidT.fst'.fst'.fst'.fst'.fst'.fst'.fst'
      have hb := hidT.fst'.fst'.fst'.fst'.fst'.fst'.snd'
      have hc := hidT.fst'.fst'.snd'
      have hd := hidT.fst'.snd'
      have he := hidT.fst'.fst'.fst'.fst'.fst'.snd'
      have hf := hidT.snd'
      exact (computableInPolyTime_ext3At.comp
        (((((ha.prod hb).prod hc).prod hd).prod he).prod hf)).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.bool_and.comp ((hr.beq (ComputableInPolyTime.const 3)).prod hall)
  have hbranch_ne : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.1.1).all fun k => ext3At q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 k q.2)
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn) ?_
    let encR := encPair encQ encUnary
    have hidR : ComputableInPolyTime (fun t : ((((ℕ × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => t)
        encR encR := ComputableInPolyTime.of_eq fun _ => rfl
    have ha := hidR.fst'.fst'.fst'.fst'.fst'
    have hb := hidR.fst'.fst'.fst'.fst'.snd'
    have hc := hidR.fst'.fst'.fst'.snd'
    have hd := hidR.fst'.fst'.snd'
    have he := hidR.snd'
    have hf := hidR.fst'.snd'
    exact (computableInPolyTime_ext3At.comp
      (((((ha.prod hb).prod hc).prod hd).prod he).prod hf)).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.bool_and.comp
    (hget.prod ((hi.beq hj).ite hbranch_eq hbranch_ne))).of_enc_eq fun _ => rfl

/-- `threeConsClosureMat` is computable in polynomial time. -/
public theorem computableInPolyTime_threeConsClosureMat :
    ComputableInPolyTime (fun p : ℕ × List Bool => threeConsClosureMat p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold threeConsClosureMat
  let encP := encPair encUnary encBits
  have hidP : ComputableInPolyTime (fun p : ℕ × List Bool => p) encP encP :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hcount : ComputableInPolyTime (fun p : ℕ × List Bool => 4 * p.1 * p.1) encP encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hidP.fst') hidP.fst'
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List Bool => threeConsStepMat q.1.1 q.2)
      (encPair encP encBits) encBits := by
    have hidQ : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q)
        (encPair encP encBits) (encPair encP encBits) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact (computableInPolyTime_threeConsStepMat.comp
      (hidQ.fst'.fst'.prod hidQ.snd')).of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.iterateWithInput_of_bounded_growth hcount hidP.snd' hstep
    (growth := fun p => 4 * p.1 * p.1) ⟨hcount.polyBounded, fun p _ => by
      simp only [encBits_apply, buildMat_length, threeConsStepMat]
      omega⟩).of_enc_eq fun _ => rfl

/-! ### Lemma `lem:todotfpoly` (`main.tex:556-584`) -/

/-- A concrete instance of the total-order POT consistency problem `(I, T)`. -/
@[ext]
public structure PotTotalOrderInstance where
  /-- Underlying POT instance. -/
  pot : RawPotInstance
  /-- Layer assignment `cls : List ℕ` (representing a total order when all entries are distinct). -/
  cls : List ℕ
  deriving DecidableEq, Repr

/-- Encoding of `PotTotalOrderInstance`. -/
@[expose]
public def encPotTotalOrderInstance : PotTotalOrderInstance ↪ List Bool :=
  ⟨fun inst => encPair encRawPotInstance (encList encUnary) (inst.pot, inst.cls),
    fun a b h => by
      have h' := (encPair encRawPotInstance (encList encUnary)).injective h
      cases a; cases b
      simp only [Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩
      rfl⟩

/-- The decision problem of Lemma `lem:todotfpoly`: given `(I, T)` where `T` is a total order on
`Fin I.numVars`, decide whether `T ∘ I.toMultiRelNet` is consistent. -/
@[expose]
public def PotTotalOrderLang : Set PotTotalOrderInstance :=
  { inst |
    let P : PartialOrder (Fin inst.pot.numVars) := poOfLayer fun i => inst.cls.getD i.val 0
    (∀ u v : Fin inst.pot.numVars, inducedRel P u v ≠ .par) ∧
    IsConsistentMultiRelNet (composePO P inst.pot.toMultiRelNet) }

/-- Polynomial-time decider for `PotTotalOrderLang`. -/
public def decideTotalOrder (inst : PotTotalOrderInstance) : Bool :=
  let n := inst.pot.numVars
  let htot := (List.range n).all fun i =>
    (List.range n).all fun j =>
      if i == j then true else inst.cls.getD i 0 != inst.cls.getD j 0
  let M := threeConsClosureMat n (composePOMat n inst.cls (matOfRaw inst.pot))
  let hne := (List.range n).all fun i =>
    (List.range n).all fun j =>
      allRelIdxs.any fun r => matGet n M i j r
  htot && hne

/-- Build a `LinearOrder (Fin n)` from a layer assignment with pairwise distinct layers. -/
@[instance_reducible]
private noncomputable def linearOrderOfDistinctCls {n : ℕ} (cls : List ℕ)
    (hdist : ∀ u v : Fin n, u ≠ v → cls.getD u.val 0 ≠ cls.getD v.val 0) :
    LinearOrder (Fin n) := by
  classical
  let P := poOfLayer (fun i : Fin n => cls.getD i.val 0)
  let _ : DecidableRel P.le := Classical.decRel P.le
  exact
    { P with
      le_total := fun u v => by
        by_cases h : u = v
        · exact Or.inl (Or.inl h)
        · rcases lt_or_gt_of_ne (hdist u v h) with hlt | hgt
          · exact Or.inl (Or.inr hlt)
          · exact Or.inr (Or.inr hgt)
      min := fun a b => if P.le a b then a else b
      max := fun a b => if P.le a b then b else a
      min_def := fun _ _ => rfl
      max_def := fun _ _ => rfl
      compare := fun a b => if P.le a b then (if P.le b a then .eq else .lt) else .gt
      compare_eq_compareOfLessAndEq := fun a b => by
        dsimp only [compareOfLessAndEq]
        by_cases hab : P.le a b <;> by_cases hba : P.le b a
        · have heq : a = b := P.le_antisymm a b hab hba
          subst heq; simp
        · have hlt : P.lt a b := (P.lt_iff_le_not_ge a b).mpr ⟨hab, hba⟩
          simp [hab, hba, hlt]
        · have hne : a ≠ b := fun h => hab (h ▸ P.le_refl a)
          have hnlt : ¬ P.lt a b := fun h => hab h.le
          simp [hab, hne, hnlt]
        · have htot : P.le a b ∨ P.le b a := by
            by_cases h : a = b
            · exact Or.inl (Or.inl h)
            · rcases lt_or_gt_of_ne (hdist a b h) with hlt | hgt
              · exact Or.inl (Or.inr hlt)
              · exact Or.inr (Or.inr hgt)
          exact absurd htot (by simp [hab, hba])
      toDecidableLE := inferInstance }

/-- **Lemma `lem:todotfpoly` (`main.tex:556-584`)**:
Consistency checking of `T ∘ f` for a total order `T` is in `Cslib.Complexity.P`. -/
public theorem pot_total_order_in_P :
    PotTotalOrderLang ∈ Cslib.Complexity.P encPotTotalOrderInstance := by
  have hdec : ComputableInPolyTime decideTotalOrder encPotTotalOrderInstance encBool := by
    unfold decideTotalOrder
    have hpot : ComputableInPolyTime (fun inst : PotTotalOrderInstance => inst.pot)
        encPotTotalOrderInstance encRawPotInstance :=
      (by fun_prop : ComputableInPolyTime Prod.fst
        (encPair encRawPotInstance (encList encUnary)) encRawPotInstance).comp
        (ComputableInPolyTime.of_eq (f := fun inst : PotTotalOrderInstance => (inst.pot, inst.cls))
          fun _ => rfl)
    have hcls : ComputableInPolyTime (fun inst : PotTotalOrderInstance => inst.cls)
        encPotTotalOrderInstance (encList encUnary) :=
      (by fun_prop : ComputableInPolyTime Prod.snd
        (encPair encRawPotInstance (encList encUnary)) (encList encUnary)).comp
        (ComputableInPolyTime.of_eq (f := fun inst : PotTotalOrderInstance => (inst.pot, inst.cls))
          fun _ => rfl)
    have hn : ComputableInPolyTime (fun inst : PotTotalOrderInstance => inst.pot.numVars)
        encPotTotalOrderInstance encUnary :=
      ((by fun_prop : ComputableInPolyTime Prod.fst
          (encPair encUnary (encList encRawConstraint)) encUnary).comp
        (ComputableInPolyTime.of_eq
          (f := fun inst : RawPotInstance => (inst.numVars, inst.constraints))
          fun _ => rfl)).comp hpot
    have htot : ComputableInPolyTime
        (fun inst : PotTotalOrderInstance =>
          (List.range inst.pot.numVars).all fun i =>
            (List.range inst.pot.numVars).all fun j =>
              if (i == j) = true then true else inst.cls.getD i 0 != inst.cls.getD j 0)
        encPotTotalOrderInstance encBool := by
      refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn) ?_
      have hid1 : ComputableInPolyTime (fun p : PotTotalOrderInstance × ℕ => p)
          (encPair encPotTotalOrderInstance encUnary) (encPair encPotTotalOrderInstance encUnary) :=
        ComputableInPolyTime.of_eq fun _ => rfl
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.unary_range' (hn.comp hid1.fst')) ?_
      let encQ2 := encPair (encPair encPotTotalOrderInstance encUnary) encUnary
      have hid2 : ComputableInPolyTime (fun q : (PotTotalOrderInstance × ℕ) × ℕ => q)
          encQ2 encQ2 := ComputableInPolyTime.of_eq fun _ => rfl
      have hcls' := hcls.comp hid2.fst'.fst'
      have hi := hid2.fst'.snd'
      have hj := hid2.snd'
      have hci := ComputableInPolyTime.listGetDWithInput hcls' hi 0
      have hcj := ComputableInPolyTime.listGetDWithInput hcls' hj 0
      exact ((hi.beq hj).ite (ComputableInPolyTime.const true)
        (ComputableInPolyTime.bool_not.comp (hci.beq hcj))).of_enc_eq fun _ => rfl
    have hM : ComputableInPolyTime
        (fun inst : PotTotalOrderInstance =>
          threeConsClosureMat inst.pot.numVars
            (composePOMat inst.pot.numVars inst.cls (matOfRaw inst.pot)))
        encPotTotalOrderInstance encBits :=
      (computableInPolyTime_threeConsClosureMat.comp
        (hn.prod (computableInPolyTime_composePOMat.comp
          ((hn.prod hcls).prod (computableInPolyTime_matOfRaw.comp hpot))))).of_enc_eq fun _ => rfl
    have hne : ComputableInPolyTime
        (fun inst : PotTotalOrderInstance =>
          let M := threeConsClosureMat inst.pot.numVars
            (composePOMat inst.pot.numVars inst.cls (matOfRaw inst.pot))
          (List.range inst.pot.numVars).all fun i =>
            (List.range inst.pot.numVars).all fun j =>
              allRelIdxs.any fun r => matGet inst.pot.numVars M i j r)
        encPotTotalOrderInstance encBool := by
      dsimp only
      refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hn) ?_
      have hid1 : ComputableInPolyTime (fun p : PotTotalOrderInstance × ℕ => p)
          (encPair encPotTotalOrderInstance encUnary) (encPair encPotTotalOrderInstance encUnary) :=
        ComputableInPolyTime.of_eq fun _ => rfl
      refine ComputableInPolyTime.allWithInput
        (ComputableInPolyTime.unary_range' (hn.comp hid1.fst')) ?_
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.const
          (encIn := encPair (encPair encPotTotalOrderInstance encUnary) encUnary)
          (encOut := encList encUnary) allRelIdxs) ?_
      let encT := encPair (encPair (encPair encPotTotalOrderInstance encUnary) encUnary) encUnary
      have hidT : ComputableInPolyTime (fun t : ((PotTotalOrderInstance × ℕ) × ℕ) × ℕ => t)
          encT encT := ComputableInPolyTime.of_eq fun _ => rfl
      have hn' := hn.comp hidT.fst'.fst'.fst'
      have hM' := hM.comp hidT.fst'.fst'.fst'
      have hi := hidT.fst'.fst'.snd'
      have hj := hidT.fst'.snd'
      have hr := hidT.snd'
      exact (computableInPolyTime_matGet hn' hM' hi hj hr).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.bool_and.comp (htot.prod hne)).of_enc_eq fun _ => rfl
  refine Cslib.Complexity.mem_P.mpr
    ⟨decideTotalOrder, hdec, fun inst => ?_⟩
  simp only [PotTotalOrderLang, Set.mem_ofPred_eq, decideTotalOrder, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, List.any_eq_true, PotRel.mem_allRelIdxs_iff]
  set n := inst.pot.numVars
  set P : PartialOrder (Fin n) := poOfLayer fun i => inst.cls.getD i.val 0
  have htot_iff : (∀ i < n, ∀ j < n,
      (if (i == j) = true then true else inst.cls.getD i 0 != inst.cls.getD j 0) = true) ↔
      (∀ u v : Fin n, inducedRel P u v ≠ .par) := by
    constructor
    · intro h u v hpar
      rw [inducedRel_poOfLayer] at hpar
      by_cases huv : u = v
      · simp [huv] at hpar
      · have hne_uv : (u.val == v.val) = false := beq_false_of_ne (fun h' => huv (Fin.ext h'))
        have h1 := h u.val u.isLt v.val v.isLt
        simp only [hne_uv, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at h1
        simp only [huv, ↓reduceIte] at hpar
        split_ifs at hpar with c1 c2
        omega
    · intro h i hi j hj
      by_cases hij : i = j
      · simp [hij]
      · have hne_ij : (i == j) = false := beq_false_of_ne hij
        simp only [hne_ij, Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
        intro heq
        apply h ⟨i, hi⟩ ⟨j, hj⟩
        rw [inducedRel_poOfLayer]
        have hne_fin : (⟨i, hi⟩ : Fin n) ≠ ⟨j, hj⟩ := fun h' => hij (congrArg Fin.val h')
        simp only [hne_fin, ↓reduceIte]
        change (if inst.cls.getD i 0 < inst.cls.getD j 0 then PotRel.lt
          else if inst.cls.getD j 0 < inst.cls.getD i 0 then PotRel.gt else PotRel.par) = PotRel.par
        rw [heq]; simp
  rw [htot_iff]
  refine and_congr_right fun htot => ?_
  have hdist : ∀ u v : Fin n, u ≠ v → inst.cls.getD u.val 0 ≠ inst.cls.getD v.val 0 := by
    intro u v huv heq
    apply htot u v
    rw [inducedRel_poOfLayer]
    simp only [huv, ↓reduceIte]
    rw [heq]; simp
  let T : LinearOrder (Fin n) := linearOrderOfDistinctCls inst.cls hdist
  have hT_eq : T.toPartialOrder = P := rfl
  have hmat_eq : matToMrn n (composePOMat n inst.cls (matOfRaw inst.pot)) =
      composePO P inst.pot.toMultiRelNet := by
    rw [matToMrn_composePOMat, matToMrn_matOfRaw]
  rw [← hmat_eq, isConsistent_composePO_total_iff_threeConsClosureMat T
    (composePOMat n inst.cls (matOfRaw inst.pot)) (by rw [hmat_eq, hT_eq, composePO_idem])]
  constructor
  · intro hne i hi j hj
    obtain ⟨r, hr⟩ := hne ⟨i, hi⟩ ⟨j, hj⟩
    rw [mem_matToMrn_iff] at hr
    exact ⟨r.toIdx, r.toIdx_lt_four, hr⟩
  · intro hall u v
    obtain ⟨r, hr, hget⟩ := hall u.val u.isLt v.val v.isLt
    refine ⟨PotRel.ofIdx r, ?_⟩
    rw [mem_matToMrn_iff, PotRel.toIdx_ofIdx hr]
    exact hget

end Papers.arxiv_2305_15917
