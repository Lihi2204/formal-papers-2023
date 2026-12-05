module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shang-Wei Lin, Si-Han Chen, Tzu-Fan Wang,
   Yean-Ru Chen, "A Quantum SMT Solver for Bit-Vector Theory", arXiv:2303.09353,
   https://arxiv.org/abs/2303.09353. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09353.BVBasic

/-!
# Bit-Vector Multiplication, Barrel Shifters, and Expression Compiler (Section 3.2)

This module builds on `BVBasic` to construct concrete self-inverse quantum circuits (using only
`X`, `CNOT`, and `CCNOT` gates) for shift-and-add modulo-multiplication (`bvMulCircuit`),
bidirectional barrel shifts (`bvShlCircuit`, `bvShrCircuit`), and the bottom-up quantum circuit
compiler `bvExprCircuit` for arbitrary `BVExpr w r` expressions (`fig:arithmetic-comparator` (a),
`main.tex:394`).

## Main definitions

* `Papers.arxiv_2303_09353.bvMulCircuit`: `w`-bit modulo-multiplication circuit (`*` mod `2^w`).
* `Papers.arxiv_2303_09353.bvShlCircuit`, `bvShrCircuit`: `w`-bit quantum barrel shifters.
* `Papers.arxiv_2303_09353.bvExprCircuit`: bottom-up quantum circuit for any `BVExpr w r`.

## Main results

* `Papers.arxiv_2303_09353.eval_bvMulCircuit_ket`: exactness of modulo-multiplication.
* `Papers.arxiv_2303_09353.eval_bvExprCircuit_ket`: exactness of arbitrary `BVExpr` compilation.
-/

public section

namespace Papers.arxiv_2303_09353

open Cslib.Quantum

/-! ### Shift-and-Add Modulo-Multiplication Circuit (`*` mod `2^w`) -/

/-- Masked shift circuit: sets `termReg := if b_k then aReg <<< k else 0#w` when `termReg = 0`. -/
private noncomputable def bvMaskedShiftCircuit {N w : ℕ}
    (aReg : Fin w ↪ Fin N) (bk : Fin N) (termReg : Fin w ↪ Fin N)
    (hab : ∀ i, aReg i ≠ bk) (hat : ∀ i j, aReg i ≠ termReg j)
    (hbt : ∀ j, bk ≠ termReg j) (k : ℕ) : Circuit N :=
  (List.finRange w).flatMap fun i =>
    if h : k ≤ i.val then
      [ccnotGate bk (aReg ⟨i.val - k, by omega⟩) (termReg i)
        (hab _).symm (hbt i) (hat _ i)]
    else []

private theorem isSelfInverse_bvMaskedShiftCircuit {N w : ℕ}
    (aReg : Fin w ↪ Fin N) (bk : Fin N) (termReg : Fin w ↪ Fin N)
    (hab : ∀ i, aReg i ≠ bk) (hat : ∀ i j, aReg i ≠ termReg j)
    (hbt : ∀ j, bk ≠ termReg j) (k : ℕ) :
    IsSelfInverse (bvMaskedShiftCircuit aReg bk termReg hab hat hbt k) := by
  refine isSelfInverse_flatMap fun i _ => ?_
  split_ifs
  · exact isSelfInverse_ccnotGate _ _ _ _ _ _
  · exact isSelfInverse_nil

private theorem eval_bvMaskedShiftCircuit_ket {N w : ℕ}
    (aReg : Fin w ↪ Fin N) (bk : Fin N) (termReg : Fin w ↪ Fin N)
    (hab : ∀ i, aReg i ≠ bk) (hat : ∀ i j, aReg i ≠ termReg j)
    (hbt : ∀ j, bk ≠ termReg j) (k : ℕ)
    (x : Fin N → Bool) (hterm : ∀ i : Fin w, x (termReg i) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvMaskedShiftCircuit aReg bk termReg hab hat hbt k) (ket x) = ket y ∧
      readBV y termReg = (if x bk then readBV x aReg <<< k else 0#w) ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ termReg i) → y u = x u) := by
  let f (i : Fin w) : Bool :=
    if h : k ≤ i.val then x bk && x (aReg ⟨i.val - k, by omega⟩) else false
  obtain ⟨y, hev, hy_out, hy_rest⟩ :=
    eval_finRange_write_ket
      (fun i => if h : k ≤ i.val then
          [ccnotGate bk (aReg ⟨i.val - k, by omega⟩) (termReg i)
            (hab _).symm (hbt i) (hat _ i)]
        else [])
      termReg f x fun idx z hz => by
        have hzi : z (termReg idx) = false := by
          rw [hz (termReg idx) (fun j hj h => by
            have := congrArg Fin.val (termReg.injective h); omega), hterm idx]
        by_cases hk : k ≤ idx.val
        · have hzb : z bk = x bk := hz bk (fun j _ => hbt j)
          have hza : z (aReg ⟨idx.val - k, by omega⟩) = x (aReg ⟨idx.val - k, by omega⟩) :=
            hz _ (fun j _ => hat _ j)
          simp [hk, f, eval_ccnotGate_ket, hzi, hzb, hza]
        · simp only [hk, ↓reduceDIte, f, Circuit.eval_nil]
          rw [← hzi, Function.update_eq_self]
  refine ⟨y, hev, ?_, hy_rest⟩
  rw [readBV_eq_iff]
  intro i
  rw [hy_out i]
  cases hbk : x bk
  · simp [f, hbk]
  · simp only [f, hbk, Bool.true_and, ↓reduceIte, BitVec.getElem_shiftLeft]
    by_cases hk : k ≤ i.val
    · have hnot : ¬(i.val < k) := by omega
      simp [hk, hnot, readBV_getElem]
    · have hlt : i.val < k := by omega
      simp [hk, hlt]

/-- Work-qubit count for `bvMulCircuit` on width `w`. -/
@[expose] def bvMulWorkCount (w : ℕ) : ℕ :=
  (w + 1) * w + (w * w + w * w)

/-- Shift-and-add modulo-multiplication circuit (`outReg := aReg * bReg` mod `2^w`). -/
noncomputable def bvMulCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (work : Fin (bvMulWorkCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j) : Circuit N :=
  let accAll : Fin ((w + 1) * w) ↪ Fin N := sliceLeft work
  let rest : Fin (w * w + w * w) ↪ Fin N := sliceRight work
  let termAll : Fin (w * w) ↪ Fin N := sliceLeft rest
  let carryAll : Fin (w * w) ↪ Fin N := sliceRight rest
  let steps : Circuit N := (List.finRange w).flatMap fun k =>
    let accK := sliceRow accAll k.castSucc
    let accNext := sliceRow accAll k.succ
    let termK := sliceRow termAll k
    let carryK := sliceRow carryAll k
    bvMaskedShiftCircuit aReg (bReg k) termK (fun i => hab i k)
      (fun i _ => haw i _) (fun _ => hbw k _) k.val ++
    bvAddCircuit accK termK accNext carryK
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      (fun i j => sliceRow_ne_sliceRow accAll (fin_castSucc_ne_succ k) i j)
      (fun _ _ => (sliceLeft_ne_sliceRight work _ _).symm)
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      (fun _ _ => sliceLeft_ne_sliceRight rest _ _)
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
  steps ++ bvCopyCircuit (sliceRow accAll (Fin.last w)) outReg (fun _ j => (how j _).symm)

/-- `bvMulCircuit` is self-inverse. -/
theorem isSelfInverse_bvMulCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (work : Fin (bvMulWorkCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j) :
    IsSelfInverse (bvMulCircuit aReg bReg outReg work hab haw hbw how) := by
  unfold bvMulCircuit
  refine isSelfInverse_append (isSelfInverse_flatMap fun k _ => ?_)
    (isSelfInverse_bvCopyCircuit _ _ _)
  exact isSelfInverse_append (isSelfInverse_bvMaskedShiftCircuit _ _ _ _ _ _ _)
    (isSelfInverse_bvAddCircuit _ _ _ _ _ _ _ _ _ _)

private theorem bitVec_mul_low_step {w : ℕ} (a b : BitVec w) (k : ℕ) :
    a * BitVec.ofNat w (b.toNat % 2 ^ (k + 1)) =
      a * BitVec.ofNat w (b.toNat % 2 ^ k) + (if b.getLsbD k then a <<< k else 0#w) := by
  apply BitVec.eq_of_toNat_eq
  rw [← lowBitsVal_eq_mod b (k + 1), lowBitsVal_succ, lowBitsVal_eq_mod]
  cases h : b.getLsbD k
  · simp
  · simp only [↓reduceIte, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_shiftLeft]
    rw [Nat.shiftLeft_eq]
    have h1 : (a.toNat * ((b.toNat % 2 ^ k + 2 ^ k) % 2 ^ w)) % 2 ^ w =
        (a.toNat * (b.toNat % 2 ^ k + 2 ^ k)) % 2 ^ w := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : ((a.toNat * (b.toNat % 2 ^ k % 2 ^ w)) % 2 ^ w +
        (a.toNat * 2 ^ k) % 2 ^ w) % 2 ^ w =
        (a.toNat * (b.toNat % 2 ^ k) + a.toNat * 2 ^ k) % 2 ^ w := by
      have h3 : (a.toNat * (b.toNat % 2 ^ k % 2 ^ w)) % 2 ^ w =
          (a.toNat * (b.toNat % 2 ^ k)) % 2 ^ w := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod, h3, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1, h2, Nat.mul_add]

/-- Exact action of `bvMulCircuit`: computes `readBV y outReg = readBV x aReg * readBV x bReg`
(modulo `2^w`), preserving `aReg`, `bReg`, and all wires outside `outReg` and `work`. -/
theorem eval_bvMulCircuit_ket {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N)
    (work : Fin (bvMulWorkCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j)
    (x : Fin N → Bool)
    (hout : ∀ i : Fin w, x (outReg i) = false)
    (hwork : ∀ j : Fin (bvMulWorkCount w), x (work j) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvMulCircuit aReg bReg outReg work hab haw hbw how) (ket x) = ket y ∧
      readBV y outReg = readBV x aReg * readBV x bReg ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) →
        (∀ j : Fin (bvMulWorkCount w), u ≠ work j) → y u = x u) := by
  let accAll : Fin ((w + 1) * w) ↪ Fin N := sliceLeft work
  let rest : Fin (w * w + w * w) ↪ Fin N := sliceRight work
  let termAll : Fin (w * w) ↪ Fin N := sliceLeft rest
  let carryAll : Fin (w * w) ↪ Fin N := sliceRight rest
  let stepFn : Fin w → Circuit N := fun k =>
    let accK := sliceRow accAll k.castSucc
    let accNext := sliceRow accAll k.succ
    let termK := sliceRow termAll k
    let carryK := sliceRow carryAll k
    bvMaskedShiftCircuit aReg (bReg k) termK (fun i => hab i k)
      (fun i _ => haw i _) (fun _ => hbw k _) k.val ++
    bvAddCircuit accK termK accNext carryK
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      (fun i j => sliceRow_ne_sliceRow accAll (fin_castSucc_ne_succ k) i j)
      (fun _ _ => (sliceLeft_ne_sliceRight work _ _).symm)
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      (fun _ _ => sliceLeft_ne_sliceRight rest _ _)
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
  have hsteps : ∀ (m : ℕ) (hm : m ≤ w),
      ∃ y : Fin N → Bool,
        Circuit.eval (((List.finRange w).take m).flatMap stepFn) (ket x) = ket y ∧
        readBV y (sliceRow accAll ⟨m, by omega⟩) =
          readBV x aReg * BitVec.ofNat w ((readBV x bReg).toNat % 2 ^ m) ∧
        (∀ k : Fin (w + 1), m < k.val → ∀ i : Fin w, y (sliceRow accAll k i) = false) ∧
        (∀ k : Fin w, m ≤ k.val → ∀ i : Fin w, y (sliceRow termAll k i) = false) ∧
        (∀ k : Fin w, m ≤ k.val → ∀ i : Fin w, y (sliceRow carryAll k i) = false) ∧
        (∀ u : Fin N, (∀ j : Fin (bvMulWorkCount w), u ≠ work j) → y u = x u) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨x, by simp, ?_, fun _ _ _ => hwork _, fun _ _ _ => hwork _,
        fun _ _ _ => hwork _, fun _ _ => rfl⟩
      rw [readBV_eq_iff]
      intro i
      simp only [Nat.pow_zero, Nat.mod_one, BitVec.mul_zero, BitVec.getElem_zero]
      exact hwork _
    | succ m ih =>
      obtain ⟨y, hy_eval, hy_acc, hy_accHi, hy_termHi, hy_carryHi, hy_out⟩ := ih (by omega)
      let idx : Fin w := ⟨m, hm⟩
      have hidx : idx.val = m := rfl
      have hcs : idx.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      have hsc : idx.succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
      obtain ⟨y₁, hy₁_eval, hy₁_term, hy₁_rest⟩ :=
        eval_bvMaskedShiftCircuit_ket aReg (bReg idx) (sliceRow termAll idx)
          (fun i => hab i idx) (fun i _ => haw i _) (fun _ => hbw idx _) m
          y (hy_termHi idx (by omega))
      have hy₁_acc : readBV y₁ (sliceRow accAll idx.castSucc) =
          readBV y (sliceRow accAll idx.castSucc) :=
        readBV_congr _ (fun i => hy₁_rest (sliceRow accAll idx.castSucc i)
          (fun _ => sliceLeft_ne_sliceRight work _ _))
      have hy₁_a : readBV y aReg = readBV x aReg :=
        readBV_congr _ (fun i => hy_out (aReg i) (fun j => haw i j))
      have hy₁_bk : y (bReg idx) = (readBV x bReg).getLsbD m := by
        rw [hy_out (bReg idx) (fun j => hbw idx j), BitVec.getLsbD_eq_getElem hm, readBV_getElem]
      have hy₁_accNext : ∀ i : Fin w, y₁ (sliceRow accAll idx.succ i) = false := fun i => by
        rw [hy₁_rest (sliceRow accAll idx.succ i) (fun _ => sliceLeft_ne_sliceRight work _ _)]
        exact hy_accHi idx.succ (by rw [hsc]; simp) i
      have hy₁_carry : ∀ i : Fin w, y₁ (sliceRow carryAll idx i) = false := fun i => by
        rw [hy₁_rest (sliceRow carryAll idx i) (fun _ => (sliceLeft_ne_sliceRight rest _ _).symm)]
        exact hy_carryHi idx (by omega) i
      obtain ⟨y₂, hy₂_eval, hy₂_add, hy₂_rest⟩ :=
        eval_bvAddCircuit_ket (sliceRow accAll idx.castSucc) (sliceRow termAll idx)
          (sliceRow accAll idx.succ) (sliceRow carryAll idx)
          (fun _ _ => sliceLeft_ne_sliceRight work _ _)
          (fun i j => sliceRow_ne_sliceRow accAll (fin_castSucc_ne_succ idx) i j)
          (fun _ _ => (sliceLeft_ne_sliceRight work _ _).symm)
          (fun _ _ => sliceLeft_ne_sliceRight work _ _)
          (fun _ _ => sliceLeft_ne_sliceRight rest _ _)
          (fun _ _ => sliceLeft_ne_sliceRight work _ _)
          y₁ hy₁_accNext hy₁_carry
      refine ⟨y₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [list_take_finRange_succ hm, List.flatMap_append, List.flatMap_singleton,
          Circuit.eval_append, hy_eval]
        change Circuit.eval (stepFn idx) (ket y) = ket y₂
        unfold stepFn
        rw [Circuit.eval_append, hy₁_eval]
        exact hy₂_eval
      · rw [← hsc, hy₂_add, hy₁_acc, hcs, hy_acc, hy₁_term, hy₁_a, hy₁_bk, ← bitVec_mul_low_step]
      · intro k hk i
        have hne : k ≠ idx.succ := fun h => by
          have hv := congrArg Fin.val h; rw [hsc] at hv; dsimp only at hv; omega
        rw [hy₂_rest (sliceRow accAll k i) (fun j => sliceRow_ne_sliceRow accAll hne i j)
            (fun _ => sliceLeft_ne_sliceRight work _ _),
          hy₁_rest (sliceRow accAll k i) (fun _ => sliceLeft_ne_sliceRight work _ _)]
        exact hy_accHi k (by omega) i
      · intro k hk i
        have hne : k ≠ idx := fun h => by
          have hv := congrArg Fin.val h; rw [hidx] at hv; omega
        rw [hy₂_rest (sliceRow termAll k i) (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
            (fun _ => sliceLeft_ne_sliceRight rest _ _),
          hy₁_rest (sliceRow termAll k i) (fun j => sliceRow_ne_sliceRow termAll hne i j)]
        exact hy_termHi k (by omega) i
      · intro k hk i
        have hne : k ≠ idx := fun h => by
          have hv := congrArg Fin.val h; rw [hidx] at hv; omega
        rw [hy₂_rest (sliceRow carryAll k i) (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
            (fun j => sliceRow_ne_sliceRow carryAll hne i j),
          hy₁_rest (sliceRow carryAll k i) (fun _ => (sliceLeft_ne_sliceRight rest _ _).symm)]
        exact hy_carryHi k (by omega) i
      · intro u hu
        rw [hy₂_rest u (fun _ => hu _) (fun _ => hu _), hy₁_rest u (fun _ => hu _), hy_out u hu]
  obtain ⟨y₁, hy₁_eval, hy₁_acc, _, _, _, hy₁_out⟩ := hsteps w le_rfl
  have htake : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
  rw [htake] at hy₁_eval
  have hy₁_hout : ∀ i : Fin w, y₁ (outReg i) = false := fun i => by
    rw [hy₁_out (outReg i) (fun j => how i j), hout i]
  obtain ⟨y₂, hy₂_eval, hy₂_copy, hy₂_rest⟩ :=
    eval_bvCopyCircuit_ket (sliceRow accAll (Fin.last w)) outReg (fun i j => (how j _).symm)
      y₁ hy₁_hout
  refine ⟨y₂, ?_, ?_, ?_⟩
  · unfold bvMulCircuit
    rw [Circuit.eval_append, hy₁_eval]
    exact hy₂_eval
  · rw [hy₂_copy]
    have hlast : (Fin.last w : Fin (w + 1)) = ⟨w, by omega⟩ := rfl
    rw [hlast, hy₁_acc, Nat.mod_eq_of_lt (readBV x bReg).isLt, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · intro u huo huw
    rw [hy₂_rest u huo, hy₁_out u huw]

/-! ### Quantum Barrel Shifter Circuits (`<<<` and `>>>`) -/

/-- Work-qubit count for `bvShlCircuit` / `bvShrCircuit`: `(w + 1) * w` stage registers. -/
@[expose] def bvShiftWorkCount (w : ℕ) : ℕ :=
  (w + 1) * w

/-- Single bit of a controlled shift stage: writes
`out := (if ctrl then srcShift else srcKeep)` into `out` (starting at `0`). -/
private noncomputable def shiftMuxBit {N : ℕ} (ctrl srcKeep out : Fin N)
    (srcShift? : Option { w : Fin N // ctrl ≠ w ∧ w ≠ out })
    (hck : ctrl ≠ srcKeep) (hco : ctrl ≠ out) (hko : srcKeep ≠ out) : Circuit N :=
  (match srcShift? with
   | some ⟨s, hcs, hso⟩ => [ccnotGate ctrl s out hcs hco hso]
   | none => []) ++
  [xGate ctrl, ccnotGate ctrl srcKeep out hck hco hko, xGate ctrl]

private theorem isSelfInverse_shiftMuxBit {N : ℕ} (ctrl srcKeep out : Fin N)
    (srcShift? : Option { w : Fin N // ctrl ≠ w ∧ w ≠ out })
    (hck : ctrl ≠ srcKeep) (hco : ctrl ≠ out) (hko : srcKeep ≠ out) :
    IsSelfInverse (shiftMuxBit ctrl srcKeep out srcShift? hck hco hko) := by
  unfold shiftMuxBit
  refine isSelfInverse_append ?_
    (isSelfInverse_cons (xGate_mul_self _)
      (isSelfInverse_cons (ccnotGate_mul_self _ _ _ _ _ _) (isSelfInverse_xGate _)))
  cases srcShift? with
  | none => exact isSelfInverse_nil
  | some s => exact isSelfInverse_ccnotGate _ _ _ _ _ _

private theorem eval_shiftMuxBit_ket {N : ℕ} (ctrl srcKeep out : Fin N)
    (srcShift? : Option { w : Fin N // ctrl ≠ w ∧ w ≠ out })
    (hck : ctrl ≠ srcKeep) (hco : ctrl ≠ out) (hko : srcKeep ≠ out)
    (z : Fin N → Bool) (ho : z out = false) :
    Circuit.eval (shiftMuxBit ctrl srcKeep out srcShift? hck hco hko) (ket z) =
      ket (Function.update z out
        (if z ctrl then (match srcShift? with | some s => z s.1 | none => false)
         else z srcKeep)) := by
  unfold shiftMuxBit
  cases srcShift? with
  | none =>
    simp only [List.nil_append, Circuit.eval_cons, Circuit.eval_nil, eval_xGate_ket,
      eval_ccnotGate_ket]
    congr 1
    funext u
    rcases eq_or_ne u ctrl with rfl | huc
    · simp [hco]
    · rcases eq_or_ne u out with rfl | huo
      · simp [hck.symm, hco, hco.symm, ho]
      · simp [huc, huo]
  | some s =>
    rcases s with ⟨s, hcs, hso⟩
    simp only [List.singleton_append, Circuit.eval_cons, Circuit.eval_nil, eval_xGate_ket,
      eval_ccnotGate_ket]
    congr 1
    funext u
    rcases eq_or_ne u ctrl with rfl | huc
    · simp [hco]
    · rcases eq_or_ne u out with rfl | huo
      · simp only [Function.update_of_ne hco.symm, Function.update_self,
          Function.update_of_ne hck.symm, Function.update_of_ne hko, Function.update_of_ne hco,
          ho, Bool.false_xor]
        cases z ctrl <;> simp
      · simp [huc, huo]

/-- Barrel-shifter stage `k`: shifts `inReg` left (`isLeft = true`) or right (`isLeft = false`)
by `2^k` bits conditioned on control bit `bk`, writing to `outReg`. -/
private noncomputable def bvShiftStage {N w : ℕ} (isLeft : Bool)
    (inReg outReg : Fin w ↪ Fin N) (bk : Fin N)
    (hio : ∀ i j, inReg i ≠ outReg j) (hib : ∀ i, inReg i ≠ bk)
    (hob : ∀ j, outReg j ≠ bk) (k : ℕ) : Circuit N :=
  (List.finRange w).flatMap fun i =>
    let shiftSrc? : Option { u : Fin N // bk ≠ u ∧ u ≠ outReg i } :=
      if isLeft then
        if 2 ^ k ≤ i.val then
          let src : Fin w := ⟨i.val - 2 ^ k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
          some ⟨inReg src, (hib src).symm, hio src i⟩
        else none
      else
        if h : i.val + 2 ^ k < w then
          let src : Fin w := ⟨i.val + 2 ^ k, h⟩
          some ⟨inReg src, (hib src).symm, hio src i⟩
        else none
    shiftMuxBit bk (inReg i) (outReg i) shiftSrc? (hib i).symm (hob i).symm (hio i i)

private theorem isSelfInverse_bvShiftStage {N w : ℕ} (isLeft : Bool)
    (inReg outReg : Fin w ↪ Fin N) (bk : Fin N)
    (hio : ∀ i j, inReg i ≠ outReg j) (hib : ∀ i, inReg i ≠ bk)
    (hob : ∀ j, outReg j ≠ bk) (k : ℕ) :
    IsSelfInverse (bvShiftStage isLeft inReg outReg bk hio hib hob k) :=
  isSelfInverse_flatMap fun _ _ => isSelfInverse_shiftMuxBit _ _ _ _ _ _ _

private theorem eval_bvShiftStage_ket {N w : ℕ} (isLeft : Bool)
    (inReg outReg : Fin w ↪ Fin N) (bk : Fin N)
    (hio : ∀ i j, inReg i ≠ outReg j) (hib : ∀ i, inReg i ≠ bk)
    (hob : ∀ j, outReg j ≠ bk) (k : ℕ)
    (x : Fin N → Bool) (hout : ∀ i : Fin w, x (outReg i) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvShiftStage isLeft inReg outReg bk hio hib hob k) (ket x) = ket y ∧
      readBV y outReg =
        (if isLeft then readBV x inReg <<< (if x bk then 2 ^ k else 0)
         else readBV x inReg >>> (if x bk then 2 ^ k else 0)) ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) → y u = x u) := by
  let bitVal (i : Fin w) : Bool :=
    if x bk then
      if isLeft then
        if h : 2 ^ k ≤ i.val then
          x (inReg ⟨i.val - 2 ^ k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
        else false
      else
        if h : i.val + 2 ^ k < w then x (inReg ⟨i.val + 2 ^ k, h⟩) else false
    else x (inReg i)
  obtain ⟨y, hev, hy_out, hy_rest⟩ :=
    eval_finRange_write_ket
      (fun i =>
        let shiftSrc? : Option { u : Fin N // bk ≠ u ∧ u ≠ outReg i } :=
          if isLeft then
            if h : 2 ^ k ≤ i.val then
              let src : Fin w := ⟨i.val - 2 ^ k, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
              some ⟨inReg src, (hib src).symm, hio src i⟩
            else none
          else
            if h : i.val + 2 ^ k < w then
              let src : Fin w := ⟨i.val + 2 ^ k, h⟩
              some ⟨inReg src, (hib src).symm, hio src i⟩
            else none
        shiftMuxBit bk (inReg i) (outReg i) shiftSrc? (hib i).symm (hob i).symm (hio i i))
      outReg bitVal x fun idx z hz => by
        have hzi : z (outReg idx) = false := by
          rw [hz (outReg idx) (fun j hj h => by
            have := congrArg Fin.val (outReg.injective h); omega), hout idx]
        have hzb : z bk = x bk := hz bk (fun j _ => (hob j).symm)
        have hzin (j : Fin w) : z (inReg j) = x (inReg j) := hz (inReg j) (fun _ _ => hio j _)
        rw [eval_shiftMuxBit_ket _ _ _ _ _ _ _ z hzi]
        congr 1
        rw [hzb, hzin idx]
        cases isLeft <;> cases hbk : x bk <;>
          simp only [bitVal, hbk, ↓reduceIte, Bool.false_eq_true]
        · split_ifs with h <;> simp [hzin]
        · split_ifs with h <;> simp [hzin]
  refine ⟨y, hev, ?_, hy_rest⟩
  rw [readBV_eq_iff]
  intro i
  rw [hy_out i]
  cases isLeft <;> cases hbk : x bk
  · simp [bitVal, hbk, readBV_getElem]
  · simp only [bitVal, hbk, ↓reduceIte, Bool.false_eq_true, BitVec.getElem_ushiftRight]
    by_cases h : i.val + 2 ^ k < w
    · have h' : 2 ^ k + i.val < w := by omega
      simp only [h, ↓reduceDIte]
      rw [BitVec.getLsbD_eq_getElem h', readBV_getElem]
      congr 2
      apply Fin.ext
      dsimp only
      omega
    · simp only [h, ↓reduceDIte]
      have hge : w ≤ 2 ^ k + i.val := by omega
      have hlt : (readBV x inReg).toNat < 2 ^ (2 ^ k + i.val) :=
        lt_of_lt_of_le (readBV x inReg).isLt (Nat.pow_le_pow_right (by omega) hge)
      exact (Nat.testBit_lt_two_pow hlt).symm
  · simp [bitVal, hbk, readBV_getElem]
  · simp only [bitVal, hbk, ↓reduceIte, BitVec.getElem_shiftLeft]
    by_cases h : 2 ^ k ≤ i.val
    · have hnot : ¬(i.val < 2 ^ k) := by omega
      simp [h, hnot, readBV_getElem]
    · have hlt : i.val < 2 ^ k := by omega
      simp [h, hlt]

/-- Quantum barrel shifter (`isLeft = true` for `<<<`, `isLeft = false` for `>>>`). -/
private noncomputable def bvBarrelShiftCircuit {N w : ℕ} (isLeft : Bool)
    (aReg bReg outReg : Fin w ↪ Fin N)
    (work : Fin (bvShiftWorkCount w) ↪ Fin N)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j) : Circuit N :=
  let stageAll : Fin ((w + 1) * w) ↪ Fin N := work
  bvCopyCircuit aReg (sliceRow stageAll ⟨0, by omega⟩) (fun i j => haw i _) ++
  ((List.finRange w).flatMap fun k =>
    bvShiftStage isLeft (sliceRow stageAll k.castSucc) (sliceRow stageAll k.succ) (bReg k)
      (fun i j => sliceRow_ne_sliceRow stageAll (fin_castSucc_ne_succ k) i j)
      (fun i => (hbw k _).symm) (fun j => (hbw k _).symm) k.val) ++
  bvCopyCircuit (sliceRow stageAll (Fin.last w)) outReg (fun i j => (how j _).symm)

private theorem isSelfInverse_bvBarrelShiftCircuit {N w : ℕ} (isLeft : Bool)
    (aReg bReg outReg : Fin w ↪ Fin N)
    (work : Fin (bvShiftWorkCount w) ↪ Fin N)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j) :
    IsSelfInverse (bvBarrelShiftCircuit isLeft aReg bReg outReg work haw hbw how) := by
  unfold bvBarrelShiftCircuit
  exact isSelfInverse_append
    (isSelfInverse_append (isSelfInverse_bvCopyCircuit _ _ _)
      (isSelfInverse_flatMap fun _ _ => isSelfInverse_bvShiftStage _ _ _ _ _ _ _ _))
    (isSelfInverse_bvCopyCircuit _ _ _)

private theorem bitVec_shiftLeft_compose {w : ℕ} (v : BitVec w) (m n : ℕ) :
    (v <<< m) <<< n = v <<< (m + n) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_shiftLeft]
  by_cases h1 : i < n
  · have h2 : i < m + n := by omega
    simp [h1, h2]
  · by_cases h2 : i - n < m
    · have h3 : i < m + n := by omega
      simp [h1, h2, h3]
    · have h3 : ¬(i < m + n) := by omega
      simp only [h1, h2, h3, decide_false, Bool.not_false, Bool.true_and]
      congr 1; omega

private theorem bitVec_ushiftRight_compose {w : ℕ} (v : BitVec w) (m n : ℕ) :
    (v >>> m) >>> n = v >>> (m + n) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_ushiftRight, BitVec.getLsbD_ushiftRight]
  congr 1; omega

private theorem eval_bvBarrelShiftCircuit_ket {N w : ℕ} (isLeft : Bool)
    (aReg bReg outReg : Fin w ↪ Fin N)
    (work : Fin (bvShiftWorkCount w) ↪ Fin N)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j)
    (x : Fin N → Bool)
    (hout : ∀ i : Fin w, x (outReg i) = false)
    (hwork : ∀ j : Fin (bvShiftWorkCount w), x (work j) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvBarrelShiftCircuit isLeft aReg bReg outReg work haw hbw how) (ket x) =
        ket y ∧
      readBV y outReg =
        (if isLeft then readBV x aReg <<< (readBV x bReg).toNat
         else readBV x aReg >>> (readBV x bReg).toNat) ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) →
        (∀ j : Fin (bvShiftWorkCount w), u ≠ work j) → y u = x u) := by
  let stageAll : Fin ((w + 1) * w) ↪ Fin N := work
  obtain ⟨y₀, hy₀_eval, hy₀_bv, hy₀_rest⟩ :=
    eval_bvCopyCircuit_ket aReg (sliceRow stageAll ⟨0, by omega⟩) (fun i j => haw i _)
      x (fun _ => hwork _)
  let stageFn : Fin w → Circuit N := fun k =>
    bvShiftStage isLeft (sliceRow stageAll k.castSucc) (sliceRow stageAll k.succ) (bReg k)
      (fun i j => sliceRow_ne_sliceRow stageAll (fin_castSucc_ne_succ k) i j)
      (fun i => (hbw k _).symm) (fun j => (hbw k _).symm) k.val
  have hstages : ∀ (m : ℕ) (hm : m ≤ w),
      ∃ y : Fin N → Bool,
        Circuit.eval (((List.finRange w).take m).flatMap stageFn) (ket y₀) = ket y ∧
        readBV y (sliceRow stageAll ⟨m, by omega⟩) =
          (if isLeft then readBV x aReg <<< ((readBV x bReg).toNat % 2 ^ m)
           else readBV x aReg >>> ((readBV x bReg).toNat % 2 ^ m)) ∧
        (∀ k : Fin (w + 1), m < k.val → ∀ i : Fin w, y (sliceRow stageAll k i) = false) ∧
        (∀ u : Fin N, (∀ j : Fin (bvShiftWorkCount w), u ≠ work j) → y u = x u) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨y₀, by simp, ?_, ?_, fun u hu => hy₀_rest u (fun j => hu _)⟩
      · cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, Nat.mod_one, BitVec.ushiftRight_zero]
          exact hy₀_bv
        · simp only [↓reduceIte, pow_zero, Nat.mod_one, BitVec.shiftLeft_zero]
          exact hy₀_bv
      · intro k hk i
        have hne : k ≠ ⟨0, by omega⟩ := fun h => by
          have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [hy₀_rest _ (fun j => sliceRow_ne_sliceRow stageAll hne i j)]
        exact hwork _
    | succ m ih =>
      obtain ⟨y, hy_eval, hy_bv, hy_hi, hy_out⟩ := ih (by omega)
      let idx : Fin w := ⟨m, hm⟩
      have hcs : idx.castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      have hsc : idx.succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
      obtain ⟨y', hy'_eval, hy'_bv, hy'_rest⟩ :=
        eval_bvShiftStage_ket isLeft (sliceRow stageAll idx.castSucc) (sliceRow stageAll idx.succ)
          (bReg idx) (fun i j => sliceRow_ne_sliceRow stageAll (fin_castSucc_ne_succ idx) i j)
          (fun i => (hbw idx _).symm) (fun j => (hbw idx _).symm) m
          y (hy_hi idx.succ (by rw [hsc]; simp))
      have hy_bk : y (bReg idx) = (readBV x bReg).getLsbD m := by
        rw [hy_out (bReg idx) (fun j => hbw idx j), BitVec.getLsbD_eq_getElem hm, readBV_getElem]
      refine ⟨y', ?_, ?_, ?_, ?_⟩
      · rw [list_take_finRange_succ hm, List.flatMap_append, List.flatMap_singleton,
          Circuit.eval_append, hy_eval]
        exact hy'_eval
      · rw [← hsc, hy'_bv, hy_bk, hcs]
        have hstep : (readBV x bReg).toNat % 2 ^ (m + 1) =
            (readBV x bReg).toNat % 2 ^ m +
              if (readBV x bReg).getLsbD m then 2 ^ m else 0 := by
          rw [← lowBitsVal_eq_mod, ← lowBitsVal_eq_mod, lowBitsVal_succ]
        rw [hstep]
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte] at hy_bv ⊢
          rw [hy_bv, bitVec_ushiftRight_compose]
        · simp only [↓reduceIte] at hy_bv ⊢
          rw [hy_bv, bitVec_shiftLeft_compose]
      · intro k hk i
        have hne : k ≠ idx.succ := fun h => by
          have hv := congrArg Fin.val h; rw [hsc] at hv; dsimp only at hv; omega
        rw [hy'_rest _ (fun j => sliceRow_ne_sliceRow stageAll hne i j)]
        exact hy_hi k (by omega) i
      · intro u hu
        rw [hy'_rest u (fun j => hu _), hy_out u hu]
  obtain ⟨y₁, hy₁_eval, hy₁_bv, _, hy₁_out⟩ := hstages w le_rfl
  have htake : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
  rw [htake] at hy₁_eval
  have hy₁_hout : ∀ i : Fin w, y₁ (outReg i) = false := fun i => by
    rw [hy₁_out (outReg i) (fun j => how i j), hout i]
  obtain ⟨y₂, hy₂_eval, hy₂_copy, hy₂_rest⟩ :=
    eval_bvCopyCircuit_ket (sliceRow stageAll (Fin.last w)) outReg (fun i j => (how j _).symm)
      y₁ hy₁_hout
  refine ⟨y₂, ?_, ?_, ?_⟩
  · unfold bvBarrelShiftCircuit
    rw [Circuit.eval_append, Circuit.eval_append, hy₀_eval, hy₁_eval]
    exact hy₂_eval
  · rw [hy₂_copy]
    have hlast : (Fin.last w : Fin (w + 1)) = ⟨w, by omega⟩ := rfl
    rw [hlast, hy₁_bv, Nat.mod_eq_of_lt (readBV x bReg).isLt]
  · intro u huo huw
    rw [hy₂_rest u huo, hy₁_out u huw]

/-- Left-shift quantum barrel shifter (`outReg := aReg <<< bReg.toNat`). -/
noncomputable def bvShlCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N) (work : Fin (bvShiftWorkCount w) ↪ Fin N)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j) : Circuit N :=
  bvBarrelShiftCircuit true aReg bReg outReg work haw hbw how

/-- Logical right-shift quantum barrel shifter (`outReg := aReg >>> bReg.toNat`). -/
noncomputable def bvShrCircuit {N w : ℕ}
    (aReg bReg outReg : Fin w ↪ Fin N) (work : Fin (bvShiftWorkCount w) ↪ Fin N)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j) : Circuit N :=
  bvBarrelShiftCircuit false aReg bReg outReg work haw hbw how

/-! ### Recursive Quantum Circuit for Arbitrary `BVExpr w r` -/

/-- Work-qubit count required by a single binary operator `op` on width `w`. -/
@[expose] def BVOp.workCount (w : ℕ) : BVOp → ℕ
  | .add => w
  | .mul => bvMulWorkCount w
  | .bitAnd => 0
  | .bitOr => 0
  | .bitXor => 0
  | .shl => bvShiftWorkCount w
  | .shr => bvShiftWorkCount w

/-- Work-qubit count required to evaluate a bit-vector expression `e : BVExpr w r`. -/
@[expose] def BVExpr.workCount {w r : ℕ} : BVExpr w r → ℕ
  | .var _ => 0
  | .const _ => 0
  | .binOp op e₁ e₂ => w + (w + (e₁.workCount + (e₂.workCount + op.workCount w)))

/-- Dispatched quantum circuit for a binary `BVOp`. -/
private noncomputable def bvOpCircuit {N w : ℕ} (op : BVOp)
    (aReg bReg outReg : Fin w ↪ Fin N) (work : Fin (op.workCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j) : Circuit N :=
  match op with
  | .add => bvAddCircuit aReg bReg outReg work hab hao hbo haw hbw how
  | .mul => bvMulCircuit aReg bReg outReg work hab haw hbw how
  | .bitAnd => bvAndCircuit aReg bReg outReg hab hao hbo
  | .bitOr => bvOrCircuit aReg bReg outReg hab hao hbo
  | .bitXor => bvXorCircuit aReg bReg outReg hao hbo
  | .shl => bvShlCircuit aReg bReg outReg work haw hbw how
  | .shr => bvShrCircuit aReg bReg outReg work haw hbw how

private theorem isSelfInverse_bvOpCircuit {N w : ℕ} (op : BVOp)
    (aReg bReg outReg : Fin w ↪ Fin N) (work : Fin (op.workCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j) :
    IsSelfInverse (bvOpCircuit op aReg bReg outReg work hab hao hbo haw hbw how) := by
  cases op with
  | add => exact isSelfInverse_bvAddCircuit aReg bReg outReg work hab hao hbo haw hbw how
  | mul => exact isSelfInverse_bvMulCircuit aReg bReg outReg work hab haw hbw how
  | bitAnd => exact isSelfInverse_bvAndCircuit aReg bReg outReg hab hao hbo
  | bitOr => exact isSelfInverse_bvOrCircuit aReg bReg outReg hab hao hbo
  | bitXor => exact isSelfInverse_bvXorCircuit aReg bReg outReg hao hbo
  | shl => exact isSelfInverse_bvBarrelShiftCircuit true aReg bReg outReg work haw hbw how
  | shr => exact isSelfInverse_bvBarrelShiftCircuit false aReg bReg outReg work haw hbw how

private theorem eval_bvOpCircuit_ket {N w : ℕ} (op : BVOp)
    (aReg bReg outReg : Fin w ↪ Fin N) (work : Fin (op.workCount w) ↪ Fin N)
    (hab : ∀ i j, aReg i ≠ bReg j)
    (hao : ∀ i j, aReg i ≠ outReg j) (hbo : ∀ i j, bReg i ≠ outReg j)
    (haw : ∀ i j, aReg i ≠ work j) (hbw : ∀ i j, bReg i ≠ work j)
    (how : ∀ i j, outReg i ≠ work j)
    (x : Fin N → Bool)
    (hout : ∀ i : Fin w, x (outReg i) = false)
    (hwork : ∀ j : Fin (op.workCount w), x (work j) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvOpCircuit op aReg bReg outReg work hab hao hbo haw hbw how) (ket x) = ket y ∧
      readBV y outReg = op.eval (readBV x aReg) (readBV x bReg) ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) →
        (∀ j : Fin (op.workCount w), u ≠ work j) → y u = x u) := by
  cases op with
  | add => exact eval_bvAddCircuit_ket aReg bReg outReg work hab hao hbo haw hbw how x hout hwork
  | mul => exact eval_bvMulCircuit_ket aReg bReg outReg work hab haw hbw how x hout hwork
  | bitAnd =>
    obtain ⟨y, hev, hbv, hrest⟩ := eval_bvAndCircuit_ket aReg bReg outReg hab hao hbo x hout
    exact ⟨y, hev, hbv, fun u huo _ => hrest u huo⟩
  | bitOr =>
    obtain ⟨y, hev, hbv, hrest⟩ := eval_bvOrCircuit_ket aReg bReg outReg hab hao hbo x hout
    exact ⟨y, hev, hbv, fun u huo _ => hrest u huo⟩
  | bitXor =>
    obtain ⟨y, hev, hbv, hrest⟩ := eval_bvXorCircuit_ket aReg bReg outReg hao hbo x hout
    exact ⟨y, hev, hbv, fun u huo _ => hrest u huo⟩
  | shl =>
    obtain ⟨y, hev, hbv, hrest⟩ :=
      eval_bvBarrelShiftCircuit_ket true aReg bReg outReg work haw hbw how x hout hwork
    exact ⟨y, hev, by simpa [BVOp.eval_shl] using hbv, hrest⟩
  | shr =>
    obtain ⟨y, hev, hbv, hrest⟩ :=
      eval_bvBarrelShiftCircuit_ket false aReg bReg outReg work haw hbw how x hout hwork
    exact ⟨y, hev, by simpa [BVOp.eval_shr] using hbv, hrest⟩

/-- Bottom-up quantum arithmetic circuit for an arbitrary `BVExpr w r` (Section 3.2,
`fig:arithmetic-comparator` (a), `main.tex:394`). -/
noncomputable def bvExprCircuit {N w r : ℕ} :
    (e : BVExpr w r) →
    (bvVarWire : Fin r × Fin w ↪ Fin N) →
    (outReg : Fin w ↪ Fin N) →
    (work : Fin e.workCount ↪ Fin N) →
    (∀ p k, bvVarWire p ≠ outReg k) →
    (∀ p j, bvVarWire p ≠ work j) →
    (∀ k j, outReg k ≠ work j) → Circuit N
  | .var i, bvVarWire, outReg, _, hvo, _, _ =>
    bvCopyCircuit (bvVarReg bvVarWire i) outReg (fun k j => hvo (i, k) j)
  | .const c, _, outReg, _, _, _, _ =>
    bvConstCircuit c outReg
  | .binOp op e₁ e₂, bvVarWire, outReg, work, _, hvw, how =>
    let out₁ : Fin w ↪ Fin N := sliceLeft work
    let r₁ := sliceRight work
    let out₂ : Fin w ↪ Fin N := sliceLeft r₁
    let r₂ := sliceRight r₁
    let work₁ : Fin e₁.workCount ↪ Fin N := sliceLeft r₂
    let r₃ := sliceRight r₂
    let work₂ : Fin e₂.workCount ↪ Fin N := sliceLeft r₃
    let workOp : Fin (op.workCount w) ↪ Fin N := sliceRight r₃
    let c₁ := bvExprCircuit e₁ bvVarWire out₁ work₁
      (fun p _ => hvw p _) (fun p _ => hvw p _)
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
    let c₂ := bvExprCircuit e₂ bvVarWire out₂ work₂
      (fun p _ => hvw p _) (fun p _ => hvw p _)
      (fun _ _ => sliceLeft_ne_sliceRight r₁ _ _)
    let cOp := bvOpCircuit op out₁ out₂ outReg workOp
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      (fun _ j => (how j _).symm)
      (fun _ j => (how j _).symm)
      (fun _ _ => sliceLeft_ne_sliceRight work _ _)
      (fun _ _ => sliceLeft_ne_sliceRight r₁ _ _)
      (fun i _ => how i _)
    c₁ ++ c₂ ++ cOp

/-- Every compiled `bvExprCircuit` is self-inverse (uses only `X`, `CNOT`, `CCNOT`). -/
theorem isSelfInverse_bvExprCircuit {N w r : ℕ} (e : BVExpr w r)
    (bvVarWire : Fin r × Fin w ↪ Fin N)
    (outReg : Fin w ↪ Fin N)
    (work : Fin e.workCount ↪ Fin N)
    (hvo : ∀ p k, bvVarWire p ≠ outReg k)
    (hvw : ∀ p j, bvVarWire p ≠ work j)
    (how : ∀ k j, outReg k ≠ work j) :
    IsSelfInverse (bvExprCircuit e bvVarWire outReg work hvo hvw how) := by
  induction e generalizing outReg with
  | var i =>
    unfold bvExprCircuit
    exact isSelfInverse_bvCopyCircuit _ _ _
  | const c =>
    unfold bvExprCircuit
    exact isSelfInverse_bvConstCircuit _ _
  | binOp op e₁ e₂ ih₁ ih₂ =>
    unfold bvExprCircuit
    exact isSelfInverse_append
      (isSelfInverse_append (ih₁ _ _ _ _ _) (ih₂ _ _ _ _ _))
      (isSelfInverse_bvOpCircuit _ _ _ _ _ _ _ _ _ _ _)

/-- **Correctness of `bvExprCircuit`**: on any computational basis state `|x⟩` with `outReg` and
`work` initialized to `0`, `bvExprCircuit e` computes `e.eval (fun i => readBV x (bvVarReg i))`
into `outReg` and leaves every wire outside `outReg` and `work` (including all input bit-vector
variables) unchanged. -/
theorem eval_bvExprCircuit_ket {N w r : ℕ} (e : BVExpr w r)
    (bvVarWire : Fin r × Fin w ↪ Fin N)
    (outReg : Fin w ↪ Fin N)
    (work : Fin e.workCount ↪ Fin N)
    (hvo : ∀ p k, bvVarWire p ≠ outReg k)
    (hvw : ∀ p j, bvVarWire p ≠ work j)
    (how : ∀ k j, outReg k ≠ work j)
    (x : Fin N → Bool)
    (hout : ∀ i : Fin w, x (outReg i) = false)
    (hwork : ∀ j : Fin e.workCount, x (work j) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (bvExprCircuit e bvVarWire outReg work hvo hvw how) (ket x) = ket y ∧
      readBV y outReg = e.eval (fun i => readBV x (bvVarReg bvVarWire i)) ∧
      (∀ u : Fin N, (∀ i : Fin w, u ≠ outReg i) →
        (∀ j : Fin e.workCount, u ≠ work j) → y u = x u) := by
  induction e generalizing outReg x with
  | var i =>
    unfold bvExprCircuit
    obtain ⟨y, hev, hbv, hrest⟩ :=
      eval_bvCopyCircuit_ket (bvVarReg bvVarWire i) outReg (fun k j => hvo (i, k) j) x hout
    exact ⟨y, hev, hbv, fun u huo _ => hrest u huo⟩
  | const c =>
    unfold bvExprCircuit
    obtain ⟨y, hev, hbv, hrest⟩ := eval_bvConstCircuit_ket c outReg x hout
    exact ⟨y, hev, hbv, fun u huo _ => hrest u huo⟩
  | binOp op e₁ e₂ ih₁ ih₂ =>
    let out₁ : Fin w ↪ Fin N := sliceLeft work
    let r₁ := sliceRight work
    let out₂ : Fin w ↪ Fin N := sliceLeft r₁
    let r₂ := sliceRight r₁
    let work₁ : Fin e₁.workCount ↪ Fin N := sliceLeft r₂
    let r₃ := sliceRight r₂
    let work₂ : Fin e₂.workCount ↪ Fin N := sliceLeft r₃
    let workOp : Fin (op.workCount w) ↪ Fin N := sliceRight r₃
    obtain ⟨y₁, hy₁_eval, hy₁_bv, hy₁_rest⟩ :=
      ih₁ out₁ work₁ (fun p _ => hvw p _) (fun p _ => hvw p _)
        (fun _ _ => sliceLeft_ne_sliceRight work _ _)
        x (fun _ => hwork _) (fun _ => hwork _)
    have hy₁_out₂ : ∀ i : Fin w, y₁ (out₂ i) = false := fun i => by
      rw [hy₁_rest (out₂ i) (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
        (fun _ => sliceLeft_ne_sliceRight r₁ _ _)]
      exact hwork _
    have hy₁_work₂ : ∀ j : Fin e₂.workCount, y₁ (work₂ j) = false := fun j => by
      rw [hy₁_rest (work₂ j) (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
        (fun _ => (sliceLeft_ne_sliceRight r₂ _ _).symm)]
      exact hwork _
    obtain ⟨y₂, hy₂_eval, hy₂_bv, hy₂_rest⟩ :=
      ih₂ out₂ work₂ (fun p _ => hvw p _) (fun p _ => hvw p _)
        (fun _ _ => sliceLeft_ne_sliceRight r₁ _ _)
        y₁ hy₁_out₂ hy₁_work₂
    have hy₁_env : (fun i => readBV y₁ (bvVarReg bvVarWire i)) =
        (fun i => readBV x (bvVarReg bvVarWire i)) :=
      funext fun i => readBV_congr _ fun k =>
        hy₁_rest (bvVarReg bvVarWire i k) (fun _ => hvw (i, k) _) (fun _ => hvw (i, k) _)
    have hy₂_out₁ : readBV y₂ out₁ = readBV y₁ out₁ :=
      readBV_congr _ fun k => hy₂_rest (out₁ k)
        (fun _ => sliceLeft_ne_sliceRight work _ _)
        (fun _ => sliceLeft_ne_sliceRight work _ _)
    have hy₂_hout : ∀ i : Fin w, y₂ (outReg i) = false := fun i => by
      rw [hy₂_rest (outReg i) (fun _ => how i _) (fun _ => how i _),
        hy₁_rest (outReg i) (fun _ => how i _) (fun _ => how i _), hout i]
    have hy₂_workOp : ∀ j : Fin (op.workCount w), y₂ (workOp j) = false := fun j => by
      rw [hy₂_rest (workOp j) (fun _ => (sliceLeft_ne_sliceRight r₁ _ _).symm)
          (fun _ => (sliceLeft_ne_sliceRight r₃ _ _).symm),
        hy₁_rest (workOp j) (fun _ => (sliceLeft_ne_sliceRight work _ _).symm)
          (fun _ => (sliceLeft_ne_sliceRight r₂ _ _).symm)]
      exact hwork _
    obtain ⟨y₃, hy₃_eval, hy₃_bv, hy₃_rest⟩ :=
      eval_bvOpCircuit_ket op out₁ out₂ outReg workOp
        (fun _ _ => sliceLeft_ne_sliceRight work _ _)
        (fun _ j => (how j _).symm)
        (fun _ j => (how j _).symm)
        (fun _ _ => sliceLeft_ne_sliceRight work _ _)
        (fun _ _ => sliceLeft_ne_sliceRight r₁ _ _)
        (fun i _ => how i _)
        y₂ hy₂_hout hy₂_workOp
    refine ⟨y₃, ?_, ?_, ?_⟩
    · unfold bvExprCircuit
      rw [Circuit.eval_append, Circuit.eval_append, hy₁_eval, hy₂_eval]
      exact hy₃_eval
    · rw [hy₃_bv, hy₂_out₁, hy₁_bv, hy₂_bv, hy₁_env]
      rfl
    · intro u huo huw
      rw [hy₃_rest u huo (fun _ => huw _),
        hy₂_rest u (fun _ => huw _) (fun _ => huw _),
        hy₁_rest u (fun _ => huw _) (fun _ => huw _)]

end Papers.arxiv_2303_09353
