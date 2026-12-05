module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Ruszil, "Asymmetric Cryptosystem
   Using Careful Synchronization", arXiv:2302.01225, https://arxiv.org/abs/2302.01225. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_01225/README.md.
-/

public import Papers.arxiv_2302_01225.BasicCrypto
public import CslibFrontier.Computability.WordRAM.ListArray
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Basic Decryption Algorithm in `O(|P| |w|)` Time and Space (`arXiv:2302.01225`, Lemma 2)

This module formalizes **Lemma 2 (`lemma:2`, `main.tex:192-198`)** of Jakub Ruszil,
*Asymmetric Cryptosystem Using Careful Synchronization* (`arXiv:2302.01225`), as an executable,
cost-verified structured Word-RAM program (`Cslib.WordRAM.Code .standard 16`).

Following the paper's proof verbatim, the algorithm allocates a `(|w| + 1) × |P|` table in memory,
fills row `0` with `0, 1, ..., |P| - 1`, and for `r = 0, ..., |w| - 1` computes row `r + 1` by
applying letter `w[r]` to each entry of row `r`. A final `O(|P|)` bucketization pass constructs
explicit linked-list buckets (stored in `head[0..|P|-1]` and `next[0..|P|-1]`) enumerating each
partition block `Q_i = {p ∈ P | p.w = q_l^i}` without duplicates.

## Main definitions

* `Papers.arxiv_2302_01225.BasicDecryptRAM.basicPartitionCode`: the executable Word-RAM program
  implementing the `(|w| + 1) × |P|` table fill and `O(|P|)` bucketization pass.
* `Papers.arxiv_2302_01225.BasicDecryptRAM.chaseBucket`: bucket-list readback from the `head` and
  `next` arrays produced by the algorithm.

## Main results

* `Papers.arxiv_2302_01225.BasicDecryptRAM.basicPartitionCode_exec`: proves exact `(|w|+1) × |P|`
  table semantics, exact materialized partition buckets, `11 * n * m + 21 * n + 10 * m + 14`
  Word-RAM instruction bound (`O(|P| · |w|)`), and exact `(m + 3) * n`-word write footprint
  (`Modifies`, `O(|P| · |w|)` space).
* `Papers.arxiv_2302_01225.lemma2_basic_partition_wordRAM`: Lemma 2 (`lemma:2`) — connects
  `basicPartitionCode` directly to `BasicCiphertext.sigmaDFA` and Lemma 1, proving `O(|P| · |w|)`
  time and `O(|P| · |w|)` space computation of the partition `Q_0, ..., Q_{|u|}`.

## References

* Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*, `arXiv:2302.01225`,
  Section 4, Lemma 2 (`main.tex:192-198`).
-/

public section

namespace Papers.arxiv_2302_01225

open Cslib Cslib.WordRAM

namespace BasicDecryptRAM

/-! ### Register Allocation (16 Registers, Standard Basis) -/

/-- Number of states `n = |P|`. -/
abbrev regN : Fin 16 := 0
/-- Length `m = |w|` of the private key word. -/
abbrev regM : Fin 16 := 1
/-- Alphabet size `k = |Σ|`. -/
abbrev regK : Fin 16 := 2
/-- Base address of the read-only transition table `trans[s * k + c] = δ(s, c)`. -/
abbrev regTrans : Fin 16 := 3
/-- Base address of the read-only private key word `word[0 .. m - 1]`. -/
abbrev regWord : Fin 16 := 4
/-- Base address of the `(|w| + 1) × |P|` DP table. -/
abbrev regTable : Fin 16 := 5
/-- Base address of bucket heads `head[0 .. n - 1]` (`tableBase + (m + 1) * n`). -/
abbrev regHead : Fin 16 := 6
/-- Base address of bucket next pointers `next[0 .. n - 1]` (`tableBase + (m + 2) * n`). -/
abbrev regNext : Fin 16 := 7
/-- Outer row index `r ∈ {0 .. m}`. -/
abbrev regR : Fin 16 := 8
/-- Inner state/column index `p ∈ {0 .. n}`. -/
abbrev regP : Fin 16 := 9
/-- Base address of row `r` (`tableBase + r * n`). -/
abbrev regPrev : Fin 16 := 10
/-- Base address of row `r + 1` (`tableBase + (r + 1) * n`). -/
abbrev regCurr : Fin 16 := 11
/-- Current symbol `word[r]` (or representative key during bucketization). -/
abbrev regSym : Fin 16 := 12
/-- Scratch value register. -/
abbrev regVal : Fin 16 := 13
/-- Scratch address register. -/
abbrev regAddr : Fin 16 := 14
/-- Constant `1`. -/
abbrev regOne : Fin 16 := 15

/-! ### Executable Word-RAM Program -/

/-- Row-0 initialization loop body: `table[0, p] := p`. -/
@[expose] def initRow0Body : Code .standard 16 := ram[
  regAddr ← regTable + regP; *regAddr ← regP; regP ← regP + regOne ]

/-- Phase 0: initialize `regOne := 1` and fill row `0` with `0, 1, ..., n - 1`. -/
@[expose] def initRow0Code : Code .standard 16 :=
  .seq (ram[ regOne ← #1; regP ← #0 ]) (.loop (.lt regP regN) initRow0Body)

/-- Inner transition-step body: `table[r + 1, p] := trans[table[r, p] * k + sym]`. -/
@[expose] def stepRowBody : Code .standard 16 :=
  .seq (ram[ regAddr ← regPrev + regP; regVal ← *regAddr ])
    (.seq (.op (.bin .mul regAddr regVal regK))
      (ram[ regAddr ← regAddr + regSym; regAddr ← regTrans + regAddr;
            regVal ← *regAddr;
            regAddr ← regCurr + regP; *regAddr ← regVal;
            regP ← regP + regOne ]))

/-- Fill row `r + 1` from row `r` under letter `regSym`. -/
@[expose] def stepRowCode : Code .standard 16 :=
  .seq (ram[ regP ← #0 ]) (.loop (.lt regP regN) stepRowBody)

/-- Outer loop body for row `r`: load `sym := word[r]`, advance row pointer, fill row `r + 1`. -/
@[expose] def outerBody : Code .standard 16 :=
  .seq (ram[ regAddr ← regWord + regR; regSym ← *regAddr; regCurr ← regPrev + regN ])
    (.seq stepRowCode (ram[ regPrev ← regCurr; regR ← regR + regOne ]))

/-- Phase 1: fill rows `1 .. m` of the `(|w| + 1) × |P|` table. -/
@[expose] def fillTableCode : Code .standard 16 :=
  .seq (ram[ regR ← #0; regPrev ← regTable ]) (.loop (.lt regR regM) outerBody)

/-- Bucket-head initialization body: `head[p] := n` (nil sentinel). -/
@[expose] def initHeadsBody : Code .standard 16 := ram[
  regAddr ← regHead + regP; *regAddr ← regN; regP ← regP + regOne ]

/-- Phase 2: initialize `head[0 .. n - 1] := n`. -/
@[expose] def initHeadsCode : Code .standard 16 :=
  .seq (ram[ regP ← #0 ]) (.loop (.lt regP regN) initHeadsBody)

/-- Bucket-insertion body: prepend `p` onto bucket `head[table[m, p]]`. -/
@[expose] def bucketizeBody : Code .standard 16 := ram[
  regAddr ← regPrev + regP; regSym ← *regAddr;
  regAddr ← regHead + regSym; regVal ← *regAddr;
  regAddr ← regNext + regP; *regAddr ← regVal;
  regAddr ← regHead + regSym; *regAddr ← regP;
  regP ← regP + regOne ]

/-- Phase 3: partition `0 .. n - 1` into explicit linked-list buckets indexed by row `m`. -/
@[expose] def bucketizeCode : Code .standard 16 :=
  .seq (ram[ regP ← #0 ]) (.loop (.lt regP regN) bucketizeBody)

/-- Complete Lemma 2 Word-RAM algorithm: `(|w| + 1) × |P|` table fill followed by `O(|P|)`
linked-list bucketization. -/
@[expose] def basicPartitionCode : Code .standard 16 :=
  .seq initRow0Code (.seq fillTableCode (.seq initHeadsCode bucketizeCode))

theorem basicPartitionCode_not_readsWidth : ¬ basicPartitionCode.ReadsWidth := by
  decide

theorem basicPartitionCode_isRandFree : basicPartitionCode.IsRandFree := by
  decide

/-! ### Semantic Evaluation and Linked-List Bucket Readback -/

/-- Pure evaluation of an encoded `n`-state, `k`-letter DFA transition table `trans` on word `ws`
starting from state `p`. -/
@[expose] def evalTable (trans : List ℕ) (k : ℕ) : ℕ → List ℕ → ℕ
  | p, [] => p
  | p, c :: cs => evalTable trans k (trans.getD (p * k + c) 0) cs

theorem evalTable_append (trans : List ℕ) (k p : ℕ) (ws₁ ws₂ : List ℕ) :
    evalTable trans k p (ws₁ ++ ws₂) = evalTable trans k (evalTable trans k p ws₁) ws₂ := by
  induction ws₁ generalizing p with
  | nil => rfl
  | cons c cs ih => exact ih _

theorem evalTable_take_succ (trans : List ℕ) (k p : ℕ) (ws : List ℕ) {r : ℕ}
    (hr : r < ws.length) :
    evalTable trans k p (ws.take (r + 1)) =
      trans.getD (evalTable trans k p (ws.take r) * k + ws[r]) 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, evalTable_append]
  rfl

theorem evalTable_lt {trans : List ℕ} {n k : ℕ}
    (htrans : ∀ s < n, ∀ c < k, trans.getD (s * k + c) 0 < n)
    {ws : List ℕ} (hws : ∀ c ∈ ws, c < k) {p : ℕ} (hp : p < n) :
    evalTable trans k p ws < n := by
  induction ws generalizing p with
  | nil => exact hp
  | cons c cs ih =>
    have hc : c < k := hws c List.mem_cons_self
    have hcs : ∀ x ∈ cs, x < k := fun x hx => hws x (List.mem_cons_of_mem c hx)
    exact ih hcs (htrans p hp c hc)

/-- Chase a linked-list bucket stored in `mem` at `nextBase .. nextBase + n - 1` starting from
head pointer `cur` (with sentinel `≥ n`) up to `fuel` steps. -/
@[expose] def chaseBucket (mem : ℕ → ℕ) (nextBase n : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, cur =>
    if cur < n then cur :: chaseBucket mem nextBase n fuel (mem (nextBase + cur)) else []

private theorem chaseBucket_congr_lt {mem₁ mem₂ : ℕ → ℕ} {nextBase n bound : ℕ}
    (heq : ∀ j < bound, mem₁ (nextBase + j) = mem₂ (nextBase + j))
    (hclosed : ∀ j < bound, mem₁ (nextBase + j) < bound ∨ n ≤ mem₁ (nextBase + j))
    {fuel cur : ℕ} (hcur : cur < bound ∨ n ≤ cur) :
    chaseBucket mem₁ nextBase n fuel cur = chaseBucket mem₂ nextBase n fuel cur := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ fuel ih =>
    unfold chaseBucket
    by_cases hlt : cur < n
    · have hcb : cur < bound := by omega
      simp only [hlt, ↓reduceIte]
      have hnext := hclosed cur hcb
      rw [heq cur hcb] at hnext ⊢
      exact congrArg (cur :: ·) (ih hnext)
    · simp only [hlt, ↓reduceIte]

private theorem chaseBucket_fuel_succ {mem : ℕ → ℕ} {nextBase n bound : ℕ}
    (hdec : ∀ j < bound, mem (nextBase + j) < j ∨ n ≤ mem (nextBase + j))
    {fuel cur : ℕ} (hcur : cur < fuel ∨ n ≤ cur) (hcurB : cur < bound ∨ n ≤ cur) :
    chaseBucket mem nextBase n (fuel + 1) cur = chaseBucket mem nextBase n fuel cur := by
  induction fuel generalizing cur with
  | zero =>
    have hge : n ≤ cur := by omega
    unfold chaseBucket
    simp only [show ¬ (cur < n) by omega, ↓reduceIte]
  | succ fuel ih =>
    unfold chaseBucket
    by_cases hlt : cur < n
    · have hcb : cur < bound := by omega
      have hcf : cur < fuel + 1 := by omega
      simp only [hlt, ↓reduceIte]
      rcases hdec cur hcb with hnext | hnext
      · exact congrArg (cur :: ·) (ih (Or.inl (by omega)) (Or.inl (by omega)))
      · exact congrArg (cur :: ·) (ih (Or.inr hnext) (Or.inr hnext))
    · simp only [hlt, ↓reduceIte]

private theorem chaseBucket_step {mem : ℕ → ℕ} {nextBase n p : ℕ}
    (hdec : ∀ j < p, mem (nextBase + j) < j ∨ n ≤ mem (nextBase + j))
    {cur : ℕ} (hcur : cur < p ∨ n ≤ cur) :
    chaseBucket mem nextBase n (p + 1) cur = chaseBucket mem nextBase n p cur :=
  chaseBucket_fuel_succ hdec hcur hcur

/-! ### Phase-by-Phase Execution & Correctness Proofs -/

private def BasicRegs (n m k transBase wordBase tableBase : ℕ) (y : Data 16) : Prop :=
  y.regs regN = n ∧ y.regs regM = m ∧ y.regs regK = k ∧
  y.regs regTrans = transBase ∧ y.regs regWord = wordBase ∧
  y.regs regTable = tableBase ∧
  y.regs regHead = tableBase + (m + 1) * n ∧
  y.regs regNext = tableBase + (m + 2) * n

private theorem initRow0Code_exec {w n m k transBase wordBase tableBase : ℕ}
    (x : Data 16)
    (hN : x.regs regN = n) (hM : x.regs regM = m) (hK : x.regs regK = k)
    (hTr : x.regs regTrans = transBase) (hW : x.regs regWord = wordBase)
    (hTab : x.regs regTable = tableBase)
    (hHead : x.regs regHead = tableBase + (m + 1) * n)
    (hNext : x.regs regNext = tableBase + (m + 2) * n)
    (hfitWork : Fits w (tableBase + (m + 3) * n)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w initRow0Code x y (5 * n + 4) ∧
      BasicRegs n m k transBase wordBase tableBase y ∧
      y.regs regOne = 1 ∧
      (∀ p < n, y.mem (tableBase + p) = p) ∧
      Modifies (Block.mk tableBase n).footprint x.mem y.mem := by
  let x₀ := (x.set regOne 1).set regP 0
  have hsetup : ExecWithin (B := .standard) w (ram[ regOne ← #1; regP ← #0 ]) x x₀ 2 := by
    have h0 : Fits w 0 := hfit1.of_le (by omega)
    wram_exec
  let P (i : ℕ) (y : Data 16) : Prop :=
    BasicRegs n m k transBase wordBase tableBase y ∧
    y.regs regOne = 1 ∧
    (∀ p < i, y.mem (tableBase + p) = p) ∧
    (∀ a, ¬(tableBase ≤ a ∧ a < tableBase + i) → y.mem a = x.mem a)
  have hbody (y : Data 16) (hy : P (y.regs regP) y) (hlt : y.regs regP < n) :
      ∃ z, ExecWithin w initRow0Body y z 3 ∧ P (y.regs regP + 1) z ∧
        z.regs regP = y.regs regP + 1 := by
    obtain ⟨⟨hyn, hym, hyk, hytr, hyw, hytab, hyh, hynxt⟩, hy1, hrow, hout⟩ := hy
    have hfitAddr : Fits w (tableBase + y.regs regP) :=
      hfitWork.of_le (by have : n ≤ (m + 3) * n := Nat.le_mul_of_pos_left n (by omega); omega)
    have hfitNextP : Fits w (y.regs regP + 1) :=
      hfitWork.of_le (by have : n ≤ (m + 3) * n := Nat.le_mul_of_pos_left n (by omega); omega)
    apply WP.exists_execWithin
    unfold initRow0Body
    wram_exec *
    dsimp only [P, BasicRegs]
    wram_simp *
    have hstep := prefix_write_step hrow hout rfl
    exact ⟨hstep.1, hstep.2⟩
  have hx₀ : P (x₀.regs regP) x₀ := by
    refine ⟨⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame⟩, by regs_frame,
      fun p hp => by simp +decide [x₀] at hp,
      fun a _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (index := regP) (limit := regN) P
    (fun y hy => hy.1.1) hbody (by simp +decide [x₀]) hx₀
  obtain ⟨hregs, hy1, hrow, hout⟩ := hy
  refine ⟨y, (hsetup.seq he).mono (by simp +decide [x₀]; omega), hregs, hy1, hrow, ?_⟩
  intro a ha
  exact hout a (by simpa only [Block.mem_footprint, Block.Owns] using ha)

private theorem stepRowCode_exec {w n m k transBase wordBase tableBase r sym : ℕ}
    {trans : List ℕ} (htransLen : trans.length = n * k)
    (hr : r < m) (hsym : sym < k)
    (prevRowVal : ℕ → ℕ) (hprevLt : ∀ p < n, prevRowVal p < n)
    (x : Data 16)
    (hN : x.regs regN = n) (hM : x.regs regM = m) (hK : x.regs regK = k)
    (hTr : x.regs regTrans = transBase) (hW : x.regs regWord = wordBase)
    (hTab : x.regs regTable = tableBase)
    (hHead : x.regs regHead = tableBase + (m + 1) * n)
    (hNext : x.regs regNext = tableBase + (m + 2) * n)
    (hR : x.regs regR = r) (hPrev : x.regs regPrev = tableBase + r * n)
    (hCurr : x.regs regCurr = tableBase + (r + 1) * n)
    (hSym : x.regs regSym = sym) (hOne : x.regs regOne = 1)
    (hmemTrans : Block.HoldsList transBase trans x.mem)
    (hmemPrev : ∀ p < n, x.mem (tableBase + r * n + p) = prevRowVal p)
    (hdisjTrans : ∀ a, transBase ≤ a → a < transBase + n * k →
      ¬(tableBase ≤ a ∧ a < tableBase + (m + 3) * n))
    (hfitWork : Fits w (tableBase + (m + 3) * n))
    (hfitTrans : Fits w (transBase + n * k)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w stepRowCode x y (11 * n + 3) ∧
      BasicRegs n m k transBase wordBase tableBase y ∧
      y.regs regR = r ∧ y.regs regPrev = tableBase + r * n ∧
      y.regs regCurr = tableBase + (r + 1) * n ∧
      y.regs regOne = 1 ∧
      (∀ p < n, y.mem (tableBase + (r + 1) * n + p) =
        trans.getD (prevRowVal p * k + sym) 0) ∧
      Modifies (Block.mk (tableBase + (r + 1) * n) n).footprint x.mem y.mem := by
  let x₀ := x.set regP 0
  have hsetup : ExecWithin (B := .standard) w (ram[ regP ← #0 ]) x x₀ 1 := by
    have h0 : Fits w 0 := hfit1.of_le (by omega)
    wram_exec
  let curBase := tableBase + (r + 1) * n
  let P (i : ℕ) (y : Data 16) : Prop :=
    BasicRegs n m k transBase wordBase tableBase y ∧
    y.regs regR = r ∧ y.regs regPrev = tableBase + r * n ∧
    y.regs regCurr = curBase ∧ y.regs regSym = sym ∧ y.regs regOne = 1 ∧
    (∀ p < i, y.mem (curBase + p) = trans.getD (prevRowVal p * k + sym) 0) ∧
    (∀ a, ¬(curBase ≤ a ∧ a < curBase + i) → y.mem a = x.mem a)
  have hbody (y : Data 16) (hy : P (y.regs regP) y) (hlt : y.regs regP < n) :
      ∃ z, ExecWithin w stepRowBody y z 9 ∧ P (y.regs regP + 1) z ∧
        z.regs regP = y.regs regP + 1 := by
    obtain ⟨⟨hyn, hym, hyk, hytr, hyw, hytab, hyh, hynxt⟩, hyr, hyprev, hycurr, hysym, hy1,
      hrow, hout⟩ := hy
    have hprevNotCur : ¬(curBase ≤ tableBase + r * n + y.regs regP ∧
        tableBase + r * n + y.regs regP < curBase + y.regs regP) := by
      have : (r + 1) * n = r * n + n := Nat.succ_mul r n
      omega
    have hreadPrev : y.mem (tableBase + r * n + y.regs regP) = prevRowVal (y.regs regP) := by
      rw [hout _ hprevNotCur, hmemPrev (y.regs regP) hlt]
    have hsLt : prevRowVal (y.regs regP) < n := hprevLt (y.regs regP) hlt
    have hskLt : prevRowVal (y.regs regP) * k + sym < n * k := by
      have h1 : (prevRowVal (y.regs regP) + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
      rw [Nat.succ_mul] at h1
      omega
    have htransNotCur : ¬(curBase ≤ transBase + (prevRowVal (y.regs regP) * k + sym) ∧
        transBase + (prevRowVal (y.regs regP) * k + sym) < curBase + y.regs regP) := by
      intro hmem
      have hrm : (r + 1) * n + n ≤ (m + 3) * n := by
        have h1 : (r + 2) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
        rw [show r + 2 = r + 1 + 1 by omega, Nat.succ_mul] at h1
        exact h1
      exact hdisjTrans (transBase + (prevRowVal (y.regs regP) * k + sym))
        (by omega) (by omega) ⟨by omega, by omega⟩
    have hreadTrans : y.mem (transBase + (prevRowVal (y.regs regP) * k + sym)) =
        trans.getD (prevRowVal (y.regs regP) * k + sym) 0 := by
      rw [hout _ htransNotCur, hmemTrans.get (prevRowVal (y.regs regP) * k + sym) (by omega)]
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : prevRowVal (y.regs regP) * k + sym < trans.length)]
    have hrm1 : (r + 1) * n + n ≤ (m + 3) * n := by
      have h1 : (r + 2) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
      rw [show r + 2 = r + 1 + 1 by omega, Nat.succ_mul] at h1
      exact h1
    have hfitPrevAddr : Fits w (tableBase + r * n + y.regs regP) := by
      have : r * n + n = (r + 1) * n := (Nat.succ_mul r n).symm
      exact hfitWork.of_le (by omega)
    have hfitMul : Fits w (prevRowVal (y.regs regP) * k) := hfitTrans.of_le (by omega)
    have hfitMulSym : Fits w (prevRowVal (y.regs regP) * k + sym) := hfitTrans.of_le (by omega)
    have hfitTransAddr : Fits w (transBase + (prevRowVal (y.regs regP) * k + sym)) :=
      hfitTrans.of_le (by omega)
    have hfitCurAddr : Fits w (curBase + y.regs regP) := hfitWork.of_le (by omega)
    have hfitNextP : Fits w (y.regs regP + 1) :=
      hfitWork.of_le (by have : n ≤ (m + 3) * n := Nat.le_mul_of_pos_left n (by omega); omega)
    apply WP.exists_execWithin
    unfold stepRowBody
    wram_exec * [hreadPrev, hreadTrans]
    dsimp only [P, BasicRegs]
    wram_simp *
    have hstep := prefix_write_step hrow hout rfl
    exact ⟨hstep.1, hstep.2⟩
  have hx₀ : P (x₀.regs regP) x₀ := by
    refine ⟨⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame⟩, by regs_frame, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame,
      fun p hp => by simp +decide [x₀] at hp,
      fun a _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (index := regP) (limit := regN) P
    (fun y hy => hy.1.1) hbody (by simp +decide [x₀]) hx₀
  obtain ⟨hregs, hyr, hyprev, hycurr, _, hy1, hrow, hout⟩ := hy
  refine ⟨y, (hsetup.seq he).mono (by simp +decide [x₀]; omega),
    hregs, hyr, hyprev, hycurr, hy1, hrow, ?_⟩
  intro a ha
  exact hout a (by simpa only [Block.mem_footprint, Block.Owns] using ha)

private theorem fillTableCode_exec {w n m k transBase wordBase tableBase : ℕ}
    {trans word : List ℕ} (htransLen : trans.length = n * k)
    (htransBounds : ∀ s < n, ∀ c < k, trans.getD (s * k + c) 0 < n)
    (hwordLen : word.length = m) (hwordBounds : ∀ c ∈ word, c < k)
    (x : Data 16)
    (hregsX : BasicRegs n m k transBase wordBase tableBase x)
    (hOne : x.regs regOne = 1)
    (hmemTrans : Block.HoldsList transBase trans x.mem)
    (hmemWord : Block.HoldsList wordBase word x.mem)
    (hrow0 : ∀ p < n, x.mem (tableBase + p) = p)
    (hdisjTrans : ∀ a, transBase ≤ a → a < transBase + n * k →
      ¬(tableBase ≤ a ∧ a < tableBase + (m + 3) * n))
    (hdisjWord : ∀ a, wordBase ≤ a → a < wordBase + m →
      ¬(tableBase ≤ a ∧ a < tableBase + (m + 3) * n))
    (hfitWork : Fits w (tableBase + (m + 3) * n))
    (hfitTrans : Fits w (transBase + n * k))
    (hfitWord : Fits w (wordBase + m)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w fillTableCode x y (11 * m * n + 10 * m + 4) ∧
      BasicRegs n m k transBase wordBase tableBase y ∧
      y.regs regPrev = tableBase + m * n ∧
      y.regs regOne = 1 ∧
      (∀ r ≤ m, ∀ p < n, y.mem (tableBase + r * n + p) = evalTable trans k p (word.take r)) ∧
      Modifies (Block.mk tableBase ((m + 1) * n)).footprint x.mem y.mem := by
  obtain ⟨hN, hM, hK, hTr, hW, hTab, hHead, hNext⟩ := hregsX
  let x₀ := (x.set regR 0).set regPrev tableBase
  have hsetup : ExecWithin (B := .standard) w (ram[ regR ← #0; regPrev ← regTable ]) x x₀ 2 := by
    have h0 : Fits w 0 := hfit1.of_le (by omega)
    wram_exec *
  let P (r : ℕ) (y : Data 16) : Prop :=
    BasicRegs n m k transBase wordBase tableBase y ∧
    y.regs regPrev = tableBase + r * n ∧ y.regs regOne = 1 ∧
    (∀ j ≤ r, ∀ p < n, y.mem (tableBase + j * n + p) = evalTable trans k p (word.take j)) ∧
    Modifies (Block.mk tableBase ((m + 1) * n)).footprint x.mem y.mem
  have hbody (y : Data 16) (hy : P (y.regs regR) y) (hlt : y.regs regR < m) :
      ∃ z, ExecWithin w outerBody y z (11 * n + 8) ∧ P (y.regs regR + 1) z ∧
        z.regs regR = y.regs regR + 1 := by
    obtain ⟨⟨hyn, hym, hyk, hytr, hyw, hytab, hyh, hynxt⟩, hyprev, hy1, hrows, hmod⟩ := hy
    have hsymLt : word[y.regs regR]'(by omega) < k := hwordBounds _ (List.getElem_mem (by omega))
    have hmemTransY : Block.HoldsList transBase trans y.mem := by
      refine hmemTrans.frame fun a hlo hhi => hmod a ?_
      simp only [Block.mem_footprint, Block.Owns]
      intro hmem
      have : (m + 1) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
      exact hdisjTrans a hlo (by omega) ⟨hmem.1, by omega⟩
    have hmemWordY : Block.HoldsList wordBase word y.mem := by
      refine hmemWord.frame fun a hlo hhi => hmod a ?_
      simp only [Block.mem_footprint, Block.Owns]
      intro hmem
      have : (m + 1) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
      exact hdisjWord a hlo (by omega) ⟨hmem.1, by omega⟩
    have hreadWord : y.mem (wordBase + y.regs regR) = word[y.regs regR]'(by omega) :=
      hmemWordY.get (y.regs regR) (by omega)
    have hfitWordAddr : Fits w (wordBase + y.regs regR) := hfitWord.of_le (by omega)
    have hfitCurr : Fits w (tableBase + y.regs regR * n + n) := by
      have h1 : (y.regs regR + 1) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h1
      exact hfitWork.of_le (by omega)
    have hfitNextR : Fits w (y.regs regR + 1) := hfitWord.of_le (by omega)
    let y₁ := (((y.set regAddr (wordBase + y.regs regR)).set regSym
      (word[y.regs regR]'(by omega))).set regCurr (tableBase + y.regs regR * n + n))
    have hpre : ExecWithin (B := .standard) w
        (ram[ regAddr ← regWord + regR; regSym ← *regAddr; regCurr ← regPrev + regN ]) y y₁ 3 := by
      wram_exec * [hreadWord]
    have hprevLt : ∀ p < n, evalTable trans k p (word.take (y.regs regR)) < n :=
      fun p hp => evalTable_lt htransBounds (fun c hc => hwordBounds c (List.mem_of_mem_take hc)) hp
    have hy₁Curr : y₁.regs regCurr = tableBase + (y.regs regR + 1) * n := by
      have : (y.regs regR + 1) * n = y.regs regR * n + n := Nat.succ_mul (y.regs regR) n
      simp +decide [y₁]; omega
    obtain ⟨y₂, hstep, ⟨h2n, h2m, h2k, h2tr, h2w, h2tab, h2h, h2nxt⟩, h2r, _, h2curr, h2one,
      hnewRow, hmodStep⟩ := stepRowCode_exec htransLen hlt hsymLt
      (fun p => evalTable trans k p (word.take (y.regs regR))) hprevLt y₁
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame)
      hy₁Curr (by regs_frame) (by regs_frame) hmemTransY (hrows (y.regs regR) le_rfl)
      hdisjTrans hfitWork hfitTrans hfit1
    let z := (y₂.set regPrev (tableBase + (y.regs regR + 1) * n)).set regR (y.regs regR + 1)
    have hpost : ExecWithin (B := .standard) w
        (ram[ regPrev ← regCurr; regR ← regR + regOne ]) y₂ z 2 := by
      wram_exec *
    have hmodZ : Modifies (Block.mk tableBase ((m + 1) * n)).footprint x.mem z.mem := by
      intro a ha
      have ha' : ¬(tableBase ≤ a ∧ a < tableBase + (m + 1) * n) := by
        simpa only [Block.mem_footprint, Block.Owns] using ha
      have hnotStep : a ∉ (Block.mk (tableBase + (y.regs regR + 1) * n) n).footprint := by
        simp only [Block.mem_footprint, Block.Owns]
        intro hmem
        have hle : (y.regs regR + 1) * n + n ≤ (m + 1) * n := by
          have h1 : (y.regs regR + 2) * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
          rw [show y.regs regR + 2 = y.regs regR + 1 + 1 by omega, Nat.succ_mul] at h1
          exact h1
        exact ha' ⟨by omega, by omega⟩
      exact (hmodStep a hnotStep).trans (hmod a ha)
    have hrowsZ : ∀ j ≤ y.regs regR + 1, ∀ p < n,
        z.mem (tableBase + j * n + p) = evalTable trans k p (word.take j) := by
      intro j hj p hp
      change y₂.mem (tableBase + j * n + p) = _
      by_cases hjeq : j = y.regs regR + 1
      · subst hjeq
        rw [hnewRow p hp, evalTable_take_succ trans k p word (by omega)]
      · have hjle : j ≤ y.regs regR := by omega
        have hnotStep : tableBase + j * n + p ∉
            (Block.mk (tableBase + (y.regs regR + 1) * n) n).footprint := by
          simp only [Block.mem_footprint, Block.Owns]
          have hle : j * n + n ≤ (y.regs regR + 1) * n := by
            have h1 : (j + 1) * n ≤ (y.regs regR + 1) * n := Nat.mul_le_mul_right n (by omega)
            rw [Nat.succ_mul] at h1
            exact h1
          omega
        rw [hmodStep _ hnotStep]
        exact hrows j hjle p hp
    refine ⟨z, (hpre.seq (hstep.seq hpost)).mono (by omega),
      ⟨⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
       by regs_frame, by regs_frame, by regs_frame⟩, by regs_frame, by regs_frame,
       hrowsZ, hmodZ⟩, by regs_frame⟩
  have hx₀ : P (x₀.regs regR) x₀ := by
    refine ⟨⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      by regs_frame, by regs_frame, by regs_frame⟩, by simp +decide [x₀], by regs_frame, ?_,
      Modifies.refl _ _⟩
    intro j hj p hp
    have hj0 : j = 0 := by simp +decide [x₀] at hj; omega
    subst hj0
    simpa [x₀, evalTable] using hrow0 p hp
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (index := regR) (limit := regM) P
    (fun y hy => hy.1.2.1) hbody (by simp +decide [x₀]) hx₀
  obtain ⟨hregs, hyprev, hy1, hrows, hmod⟩ := hy
  refine ⟨y, (hsetup.seq he).mono ?_, hregs, hyprev, hy1, hrows, hmod⟩
  simp only [x₀, Data.set_regs_self, Data.set_regs_of_ne (by decide : regR ≠ regPrev), Nat.sub_zero]
  have : m * (11 * n + 8 + 2) = 11 * m * n + 10 * m := by ring
  omega

private theorem initHeadsCode_exec {w n m headBase tableBase : ℕ}
    (x : Data 16)
    (hN : x.regs regN = n) (hHead : x.regs regHead = headBase)
    (hNext : x.regs regNext = headBase + n) (hPrev : x.regs regPrev = tableBase + m * n)
    (hOne : x.regs regOne = 1)
    (hHeadEq : headBase = tableBase + (m + 1) * n)
    (hfitWork : Fits w (tableBase + (m + 3) * n)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w initHeadsCode x y (5 * n + 3) ∧
      y.regs regN = n ∧ y.regs regHead = headBase ∧ y.regs regNext = headBase + n ∧
      y.regs regPrev = tableBase + m * n ∧ y.regs regOne = 1 ∧
      (∀ k < n, y.mem (headBase + k) = n) ∧
      Modifies (Block.mk headBase n).footprint x.mem y.mem := by
  let x₀ := x.set regP 0
  have hsetup : ExecWithin (B := .standard) w (ram[ regP ← #0 ]) x x₀ 1 := by
    have h0 : Fits w 0 := hfit1.of_le (by omega)
    wram_exec
  let P (i : ℕ) (y : Data 16) : Prop :=
    y.regs regN = n ∧ y.regs regHead = headBase ∧ y.regs regNext = headBase + n ∧
    y.regs regPrev = tableBase + m * n ∧ y.regs regOne = 1 ∧
    (∀ k < i, y.mem (headBase + k) = n) ∧
    (∀ a, ¬(headBase ≤ a ∧ a < headBase + i) → y.mem a = x.mem a)
  have hbody (y : Data 16) (hy : P (y.regs regP) y) (hlt : y.regs regP < n) :
      ∃ z, ExecWithin w initHeadsBody y z 3 ∧ P (y.regs regP + 1) z ∧
        z.regs regP = y.regs regP + 1 := by
    obtain ⟨hyn, hyh, hynxt, hyprev, hy1, hrow, hout⟩ := hy
    have hfitAddr : Fits w (headBase + y.regs regP) := by
      have : (m + 1) * n + n ≤ (m + 3) * n := by
        have h1 : (m + 2) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
        rw [show m + 2 = m + 1 + 1 by omega, Nat.succ_mul] at h1
        exact h1
      exact hfitWork.of_le (by omega)
    have hfitNextP : Fits w (y.regs regP + 1) :=
      hfitWork.of_le (by have : n ≤ (m + 3) * n := Nat.le_mul_of_pos_left n (by omega); omega)
    apply WP.exists_execWithin
    unfold initHeadsBody
    wram_exec *
    dsimp only [P]
    wram_simp *
    have hstep := prefix_write_step hrow hout rfl
    exact ⟨hstep.1, hstep.2⟩
  have hx₀ : P (x₀.regs regP) x₀ :=
    ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      fun k hk => by simp +decide [x₀] at hk, fun a _ => rfl⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (index := regP) (limit := regN) P
    (fun y hy => hy.1) hbody (by simp +decide [x₀]) hx₀
  obtain ⟨hyn, hyh, hynxt, hyprev, hy1, hrow, hout⟩ := hy
  refine ⟨y, (hsetup.seq he).mono (by simp +decide [x₀]; omega),
    hyn, hyh, hynxt, hyprev, hy1, hrow, ?_⟩
  intro a ha
  exact hout a (by simpa only [Block.mem_footprint, Block.Owns] using ha)

private theorem bucketizeCode_exec {w n m tableBase : ℕ}
    (repFn : ℕ → ℕ) (hrepLt : ∀ p < n, repFn p < n)
    (x : Data 16)
    (hN : x.regs regN = n)
    (hHead : x.regs regHead = tableBase + (m + 1) * n)
    (hNext : x.regs regNext = tableBase + (m + 2) * n)
    (hPrev : x.regs regPrev = tableBase + m * n)
    (hOne : x.regs regOne = 1)
    (hlastRow : ∀ p < n, x.mem (tableBase + m * n + p) = repFn p)
    (hheadsInit : ∀ k < n, x.mem (tableBase + (m + 1) * n + k) = n)
    (hfitWork : Fits w (tableBase + (m + 3) * n)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w bucketizeCode x y (11 * n + 3) ∧
      (∀ k < n,
        chaseBucket y.mem (tableBase + (m + 2) * n) n n (y.mem (tableBase + (m + 1) * n + k)) =
          ((List.range n).filter (fun p => decide (repFn p = k))).reverse) ∧
      Modifies (Block.mk (tableBase + (m + 1) * n) (2 * n)).footprint x.mem y.mem := by
  let headBase := tableBase + (m + 1) * n
  let nextBase := tableBase + (m + 2) * n
  have hnextEq : nextBase = headBase + n := by
    have : (m + 2) * n = (m + 1) * n + n := Nat.succ_mul (m + 1) n
    omega
  have hworkEq : headBase + 2 * n = tableBase + (m + 3) * n := by
    have : (m + 3) * n = (m + 1) * n + 2 * n := by ring
    omega
  let x₀ := x.set regP 0
  have hsetup : ExecWithin (B := .standard) w (ram[ regP ← #0 ]) x x₀ 1 := by
    have h0 : Fits w 0 := hfit1.of_le (by omega)
    wram_exec
  let P (i : ℕ) (y : Data 16) : Prop :=
    y.regs regN = n ∧ y.regs regHead = headBase ∧ y.regs regNext = nextBase ∧
    y.regs regPrev = tableBase + m * n ∧ y.regs regOne = 1 ∧
    (∀ k < n, y.mem (headBase + k) < i ∨ n ≤ y.mem (headBase + k)) ∧
    (∀ j < i, y.mem (nextBase + j) < j ∨ n ≤ y.mem (nextBase + j)) ∧
    (∀ k < n, chaseBucket y.mem nextBase n i (y.mem (headBase + k)) =
      ((List.range i).filter (fun p => decide (repFn p = k))).reverse) ∧
    Modifies (Block.mk headBase (2 * n)).footprint x.mem y.mem
  have hbody (y : Data 16) (hy : P (y.regs regP) y) (hlt : y.regs regP < n) :
      ∃ z, ExecWithin w bucketizeBody y z 9 ∧ P (y.regs regP + 1) z ∧
        z.regs regP = y.regs regP + 1 := by
    obtain ⟨hyn, hyh, hynxt, hyprev, hy1, hheadB, hnextDec, hchase, hmod⟩ := hy
    have hprevNotIn : tableBase + m * n + y.regs regP ∉ (Block.mk headBase (2 * n)).footprint := by
      simp only [Block.mem_footprint, Block.Owns]
      have : (m + 1) * n = m * n + n := Nat.succ_mul m n
      omega
    have hreadRep : y.mem (tableBase + m * n + y.regs regP) = repFn (y.regs regP) :=
      (hmod _ hprevNotIn).trans (hlastRow (y.regs regP) hlt)
    have hrkLt : repFn (y.regs regP) < n := hrepLt (y.regs regP) hlt
    have hfitPrevAddr : Fits w (tableBase + m * n + y.regs regP) := by
      have : m * n + n ≤ (m + 3) * n := by
        have h1 : (m + 1) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
        rw [Nat.succ_mul] at h1
        exact h1
      exact hfitWork.of_le (by omega)
    have hfitHeadAddr : Fits w (headBase + repFn (y.regs regP)) := hfitWork.of_le (by omega)
    have hfitNextAddr : Fits w (nextBase + y.regs regP) := hfitWork.of_le (by omega)
    have hfitNextP : Fits w (y.regs regP + 1) :=
      hfitWork.of_le (by have : n ≤ (m + 3) * n := Nat.le_mul_of_pos_left n (by omega); omega)
    apply WP.exists_execWithin
    unfold bucketizeBody
    wram_exec * [hreadRep]
    dsimp only [P]
    let p := y.regs regP
    let rk := repFn p
    have hlt' : p < n := hlt
    have hrkLt' : rk < n := hrkLt
    let m₁ := Function.update y.mem (nextBase + p) (y.mem (headBase + rk))
    let m₂ := Function.update m₁ (headBase + rk) p
    have hm₂next : ∀ j < p, m₂ (nextBase + j) = y.mem (nextBase + j) := by
      intro j hj
      dsimp only [m₂, m₁]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hm₂nextP : m₂ (nextBase + p) = y.mem (headBase + rk) := by
      dsimp only [m₂, m₁]
      rw [Function.update_of_ne (by omega), Function.update_self]
    have hheadB' : ∀ k < n, m₂ (headBase + k) < p + 1 ∨ n ≤ m₂ (headBase + k) := by
      intro k hk
      by_cases hkr : k = rk
      · subst hkr
        left
        dsimp only [m₂]
        rw [Function.update_self]
        omega
      · dsimp only [m₂, m₁]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        rcases hheadB k hk with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr h2
    have hnextDec' : ∀ j < p + 1, m₂ (nextBase + j) < j ∨ n ≤ m₂ (nextBase + j) := by
      intro j hj
      by_cases hjp : j = p
      · subst hjp
        rw [hm₂nextP]
        exact hheadB rk hrkLt'
      · rw [hm₂next j (by omega)]
        exact hnextDec j (by omega)
    have hchase' : ∀ k < n, chaseBucket m₂ nextBase n (p + 1) (m₂ (headBase + k)) =
        ((List.range (p + 1)).filter (fun q => decide (repFn q = k))).reverse := by
      intro k hk
      rw [List.range_succ, List.filter_append, List.reverse_append]
      by_cases hkr : k = rk
      · subst hkr
        have hm2h : m₂ (headBase + rk) = p := by dsimp only [m₂]; exact Function.update_self _ _ _
        rw [hm2h]
        unfold chaseBucket
        simp only [hlt', ↓reduceIte, hm₂nextP]
        have hcongr : chaseBucket m₂ nextBase n p (y.mem (headBase + rk)) =
            chaseBucket y.mem nextBase n p (y.mem (headBase + rk)) := by
          symm
          exact chaseBucket_congr_lt (fun j hj => (hm₂next j hj).symm)
            (fun j hj => (hnextDec j hj).imp (fun h => by omega) id)
            (hheadB rk hrkLt')
        rw [hcongr, hchase rk hrkLt']
        simp [rk, p]
      · have hm2h : m₂ (headBase + k) = y.mem (headBase + k) := by
          dsimp only [m₂, m₁]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        rw [hm2h]
        have hcongr : chaseBucket m₂ nextBase n (p + 1) (y.mem (headBase + k)) =
            chaseBucket y.mem nextBase n (p + 1) (y.mem (headBase + k)) := by
          symm
          exact chaseBucket_congr_lt (fun j hj => (hm₂next j hj).symm)
            (fun j hj => (hnextDec j hj).imp (fun h => by omega) id)
            (hheadB k hk)
        rw [hcongr, chaseBucket_step hnextDec (hheadB k hk), hchase k hk]
        have hne : rk ≠ k := fun h => hkr h.symm
        simp [rk, hne, p]
    have hmod' : Modifies (Block.mk headBase (2 * n)).footprint x.mem m₂ := by
      intro a ha
      have ha' : ¬(headBase ≤ a ∧ a < headBase + 2 * n) := by
        simpa only [Block.mem_footprint, Block.Owns] using ha
      dsimp only [m₂, m₁]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hmod a ha
    refine ⟨⟨by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *, by wram_simp *,
      hheadB', hnextDec', hchase', hmod'⟩, by wram_simp *⟩
  have hx₀ : P (x₀.regs regP) x₀ := by
    refine ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame, by regs_frame,
      fun k hk => Or.inr (by
        change n ≤ x.mem (tableBase + (m + 1) * n + k)
        rw [hheadsInit k hk]),
      fun j hj => by simp +decide [x₀] at hj,
      fun k hk => by simp +decide [x₀, chaseBucket],
      Modifies.refl _ _⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (index := regP) (limit := regN) P
    (fun y hy => hy.1) hbody (by simp +decide [x₀]) hx₀
  obtain ⟨_, _, _, _, _, _, _, hchase, hmod⟩ := hy
  exact ⟨y, (hsetup.seq he).mono (by simp +decide [x₀]; omega), hchase, hmod⟩

/-! ### Combined Word-RAM Theorem -/

/-- **Main Word-RAM Execution Theorem**: Executing `basicPartitionCode` on an encoded `n`-state,
`k`-letter DFA transition table `trans` and `m`-letter word `word`:
1. Halts within `11 * n * m + 21 * n + 10 * m + 14` instructions (`O(n · m)` for `n, m ≥ 1`);
2. Modifies *exclusively* the `(m + 3) * n`-word workspace block starting at `tableBase`
   (`O(n · m)` space for `m ≥ 1`), preserving both input arrays untouched;
3. Fills every cell `(r, p)` (`0 ≤ r ≤ m`, `0 ≤ p < n`) of the `(m + 1) × n` table with
   `evalTable trans k p (word.take r)`;
4. Materializes in `head[0 .. n - 1]` and `next[0 .. n - 1]` the exact linked-list partition
   buckets `{p < n | evalTable trans k p word = k}`. -/
theorem basicPartitionCode_exec {w n m k transBase wordBase tableBase : ℕ}
    {trans word : List ℕ} (htransLen : trans.length = n * k)
    (htransBounds : ∀ s < n, ∀ c < k, trans.getD (s * k + c) 0 < n)
    (hwordLen : word.length = m) (hwordBounds : ∀ c ∈ word, c < k)
    (x : Data 16)
    (hN : x.regs regN = n) (hM : x.regs regM = m) (hK : x.regs regK = k)
    (hTr : x.regs regTrans = transBase) (hW : x.regs regWord = wordBase)
    (hTab : x.regs regTable = tableBase)
    (hHead : x.regs regHead = tableBase + (m + 1) * n)
    (hNext : x.regs regNext = tableBase + (m + 2) * n)
    (hmemTrans : Block.HoldsList transBase trans x.mem)
    (hmemWord : Block.HoldsList wordBase word x.mem)
    (hdisjTrans : ∀ a, transBase ≤ a → a < transBase + n * k →
      ¬(tableBase ≤ a ∧ a < tableBase + (m + 3) * n))
    (hdisjWord : ∀ a, wordBase ≤ a → a < wordBase + m →
      ¬(tableBase ≤ a ∧ a < tableBase + (m + 3) * n))
    (hfitWork : Fits w (tableBase + (m + 3) * n))
    (hfitTrans : Fits w (transBase + n * k))
    (hfitWord : Fits w (wordBase + m)) (hfit1 : Fits w 1) :
    ∃ y, ExecWithin w basicPartitionCode x y (11 * n * m + 21 * n + 10 * m + 14) ∧
      Modifies (Block.mk tableBase ((m + 3) * n)).footprint x.mem y.mem ∧
      Block.HoldsList transBase trans y.mem ∧
      Block.HoldsList wordBase word y.mem ∧
      (∀ r ≤ m, ∀ p < n, y.mem (tableBase + r * n + p) = evalTable trans k p (word.take r)) ∧
      (∀ key < n,
        chaseBucket y.mem (tableBase + (m + 2) * n) n n
          (y.mem (tableBase + (m + 1) * n + key)) =
          ((List.range n).filter (fun p => decide (evalTable trans k p word = key))).reverse) := by
  obtain ⟨y₁, he₁, hregs₁, h1One, hrow0, hmod₁⟩ :=
    initRow0Code_exec x hN hM hK hTr hW hTab hHead hNext hfitWork hfit1
  have hmemTrans₁ : Block.HoldsList transBase trans y₁.mem := by
    refine hmemTrans.frame fun a hlo hhi => hmod₁ a ?_
    simp only [Block.mem_footprint, Block.Owns]
    intro hmem
    have : n ≤ (m + 3) * n := Nat.le_mul_of_pos_left n (by omega)
    exact hdisjTrans a hlo (by omega) ⟨hmem.1, by omega⟩
  have hmemWord₁ : Block.HoldsList wordBase word y₁.mem := by
    refine hmemWord.frame fun a hlo hhi => hmod₁ a ?_
    simp only [Block.mem_footprint, Block.Owns]
    intro hmem
    have : n ≤ (m + 3) * n := Nat.le_mul_of_pos_left n (by omega)
    exact hdisjWord a hlo (by omega) ⟨hmem.1, by omega⟩
  obtain ⟨y₂, he₂, ⟨h2N, _, _, _, _, _, h2Head, h2Next⟩, h2Prev, h2One, hrows₂, hmod₂⟩ :=
    fillTableCode_exec htransLen htransBounds hwordLen hwordBounds y₁
      hregs₁ h1One hmemTrans₁ hmemWord₁ hrow0
      hdisjTrans hdisjWord hfitWork hfitTrans hfitWord hfit1
  have h2NextEq : y₂.regs regNext = (tableBase + (m + 1) * n) + n := by
    rw [h2Next]
    have : (m + 2) * n = (m + 1) * n + n := Nat.succ_mul (m + 1) n
    omega
  obtain ⟨y₃, he₃, h3N, h3Head, h3Next, h3Prev, h3One, hheads₃, hmod₃⟩ :=
    initHeadsCode_exec y₂ h2N h2Head h2NextEq h2Prev h2One rfl hfitWork hfit1
  have hrows₃ : ∀ r ≤ m, ∀ p < n,
      y₃.mem (tableBase + r * n + p) = evalTable trans k p (word.take r) := by
    intro r hr p hp
    have hnot : tableBase + r * n + p ∉ (Block.mk (tableBase + (m + 1) * n) n).footprint := by
      simp only [Block.mem_footprint, Block.Owns]
      have h1 : (r + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h1
      omega
    exact (hmod₃ _ hnot).trans (hrows₂ r hr p hp)
  have h3Next' : y₃.regs regNext = tableBase + (m + 2) * n := by
    rw [h3Next]
    have : (m + 2) * n = (m + 1) * n + n := Nat.succ_mul (m + 1) n
    omega
  have hlast₃ : ∀ p < n, y₃.mem (tableBase + m * n + p) = evalTable trans k p word := by
    intro p hp
    simpa [← hwordLen] using hrows₃ m le_rfl p hp
  have hrepLt : ∀ p < n, evalTable trans k p word < n :=
    fun p hp => evalTable_lt htransBounds hwordBounds hp
  obtain ⟨y₄, he₄, hchase₄, hmod₄⟩ :=
    bucketizeCode_exec (fun p => evalTable trans k p word) hrepLt y₃
      h3N h3Head h3Next' h3Prev h3One hlast₃ hheads₃ hfitWork hfit1
  have hmodAll : Modifies (Block.mk tableBase ((m + 3) * n)).footprint x.mem y₄.mem := by
    intro a ha
    have ha' : ¬(tableBase ≤ a ∧ a < tableBase + (m + 3) * n) := by
      simpa only [Block.mem_footprint, Block.Owns] using ha
    have hn4 : a ∉ (Block.mk (tableBase + (m + 1) * n) (2 * n)).footprint := by
      simp only [Block.mem_footprint, Block.Owns]
      have : (m + 1) * n + 2 * n = (m + 3) * n := by ring
      omega
    have hn3 : a ∉ (Block.mk (tableBase + (m + 1) * n) n).footprint := by
      simp only [Block.mem_footprint, Block.Owns]
      have : (m + 1) * n + n ≤ (m + 3) * n := by
        have h1 : (m + 2) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
        rw [show m + 2 = m + 1 + 1 by omega, Nat.succ_mul] at h1
        exact h1
      omega
    have hn2 : a ∉ (Block.mk tableBase ((m + 1) * n)).footprint := by
      simp only [Block.mem_footprint, Block.Owns]
      have : (m + 1) * n ≤ (m + 3) * n := Nat.mul_le_mul_right n (by omega)
      omega
    have hn1 : a ∉ (Block.mk tableBase n).footprint := by
      simp only [Block.mem_footprint, Block.Owns]
      have : n ≤ (m + 3) * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    exact (hmod₄ a hn4).trans ((hmod₃ a hn3).trans ((hmod₂ a hn2).trans (hmod₁ a hn1)))
  have hrows₄ : ∀ r ≤ m, ∀ p < n,
      y₄.mem (tableBase + r * n + p) = evalTable trans k p (word.take r) := by
    intro r hr p hp
    have hn4 : tableBase + r * n + p ∉
        (Block.mk (tableBase + (m + 1) * n) (2 * n)).footprint := by
      simp only [Block.mem_footprint, Block.Owns]
      have h1 : (r + 1) * n ≤ (m + 1) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.succ_mul] at h1
      omega
    exact (hmod₄ _ hn4).trans (hrows₃ r hr p hp)
  have hmemTrans₄ : Block.HoldsList transBase trans y₄.mem :=
    hmemTrans.frame fun a hlo hhi => hmodAll a (by
      simp only [Block.mem_footprint, Block.Owns]
      exact hdisjTrans a hlo (by omega))
  have hmemWord₄ : Block.HoldsList wordBase word y₄.mem :=
    hmemWord.frame fun a hlo hhi => hmodAll a (by
      simp only [Block.mem_footprint, Block.Owns]
      exact hdisjWord a hlo (by omega))
  refine ⟨y₄, (he₁.seq (he₂.seq (he₃.seq he₄))).mono ?_,
    hmodAll, hmemTrans₄, hmemWord₄, hrows₄, hchase₄⟩
  have hcomm : 11 * m * n = 11 * n * m := by ring
  omega

end BasicDecryptRAM

/-! ### Lemma 2 (`lemma:2`, `main.tex:192-198`): Bridge to `BasicCiphertext` -/

/-- Row-major transition table encoding of a finite DFA `M : FLTS S α` with bijections
`eS : S ≃ Fin n` and `eA : α ≃ Fin k`. -/
@[expose]
def encodeDFATrans {S : Type*} {α : Type*} {n k : ℕ} (M : FLTS S α)
    (eS : S ≃ Fin n) (eA : α ≃ Fin k) : List ℕ :=
  (List.finRange n).flatMap fun s =>
    (List.finRange k).map fun c => (eS (M.tr (eS.symm s) (eA.symm c))).val

private theorem encodeDFATrans_length {S : Type*} {α : Type*} {n k : ℕ} (M : FLTS S α)
    (eS : S ≃ Fin n) (eA : α ≃ Fin k) :
    (encodeDFATrans M eS eA).length = n * k := by
  unfold encodeDFATrans
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun s =>
      ((List.finRange k).map fun c => (eS (M.tr (eS.symm s) (eA.symm c))).val).length) =
      List.replicate n k := by
    apply List.ext_getElem (by simp)
    intro i hi₁ hi₂
    simp
  rw [hmap, List.sum_replicate]
  simp

private theorem encodeDFATrans_getD {S : Type*} {α : Type*} {n k : ℕ} (M : FLTS S α)
    (eS : S ≃ Fin n) (eA : α ≃ Fin k) (s : Fin n) (c : Fin k) :
    (encodeDFATrans M eS eA).getD (s.val * k + c.val) 0 =
      (eS (M.tr (eS.symm s) (eA.symm c))).val := by
  have hlt : s.val * k + c.val < (encodeDFATrans M eS eA).length := by
    rw [encodeDFATrans_length]
    have h1 : (s.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k (by omega)
    rw [Nat.succ_mul] at h1
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  have hgen : ∀ (l : List (Fin n)) (idx : ℕ) (hidx : idx < l.length),
      (l.flatMap fun s' => (List.finRange k).map fun c' =>
          (eS (M.tr (eS.symm s') (eA.symm c'))).val)[idx * k + c.val]'(by
            rw [List.length_flatMap]
            have hsum : (l.map fun s' => ((List.finRange k).map fun c' =>
                (eS (M.tr (eS.symm s') (eA.symm c'))).val).length).sum = l.length * k := by
              have : (l.map fun s' => ((List.finRange k).map fun c' =>
                  (eS (M.tr (eS.symm s') (eA.symm c'))).val).length) =
                  List.replicate l.length k := by
                apply List.ext_getElem (by simp)
                intro i hi₁ hi₂; simp
              rw [this, List.sum_replicate]; simp
            rw [hsum]
            have h1 : (idx + 1) * k ≤ l.length * k := Nat.mul_le_mul_right k (by omega)
            rw [Nat.succ_mul] at h1; omega) =
        (eS (M.tr (eS.symm (l[idx])) (eA.symm c))).val := by
    intro l
    induction l with
    | nil => intro idx hidx; simp at hidx
    | cons x xs ih =>
      intro idx hidx
      cases idx with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp [c.isLt])]
        simp
      | succ idx =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by
          simp only [List.length_map, List.length_finRange]; rw [Nat.succ_mul]; omega)]
        have hsub : (idx + 1) * k + c.val - k = idx * k + c.val := by
          rw [Nat.succ_mul]; omega
        have hlen : ((List.finRange k).map fun c' =>
            (eS (M.tr (eS.symm x) (eA.symm c'))).val).length = k := by simp
        simp only [hlen, hsub]
        exact ih idx (by simp at hidx; omega)
  have hfin := hgen (List.finRange n) s.val (by simp)
  simpa [encodeDFATrans] using hfin

private theorem evalTable_encodeDFATrans {S : Type*} {α : Type*} {n k : ℕ} (M : FLTS S α)
    (eS : S ≃ Fin n) (eA : α ≃ Fin k) (p : S) (ws : List α) :
    BasicDecryptRAM.evalTable (encodeDFATrans M eS eA) k (eS p).val
        (ws.map fun a => (eA a).val) =
      (eS (M.mtr p ws)).val := by
  induction ws generalizing p with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.map_cons, BasicDecryptRAM.evalTable]
    have hstep := encodeDFATrans_getD M eS eA (eS p) (eA a)
    simp only [Equiv.symm_apply_apply] at hstep
    rw [hstep]
    exact ih (M.tr p a)

private theorem sigmaDFA_mtr_eq_evalFrom {Q : Type*} {α : Type*} {A : PFA Q α} {u : List Bool}
    (B : BasicCiphertext A u) (p : Fin (u.length + 1) × Q) (ws : List α) :
    B.sigmaRestriction.evalFrom p ws = some (B.sigmaDFA.mtr p ws) := by
  induction ws generalizing p with
  | nil => rfl
  | cons a ws ih =>
    rw [PFA.evalFrom_cons]
    have htr : B.sigmaRestriction.tr p a = some (B.sigmaDFA.tr p a) :=
      (Option.some_get (B.fact2_sigma_isTotal p a)).symm
    rw [htr, Option.bind_some]
    exact ih (B.sigmaDFA.tr p a)

/-- **Lemma 2 (`lemma:2`, `main.tex:192-198`)**: On the Word-RAM model (`Cslib.WordRAM`), the
executable program `BasicDecryptRAM.basicPartitionCode` computes the partition of `P` into the
copies `Q_0, ..., Q_{|u|}` of a `BasicCiphertext B` in `O(|P| · |w|)` time (`≤ 56 * |P| * |w|`
instructions whenever `|P|, |w| ≥ 1`, and `≤ 11 * |P| * |w| + 21 * |P| + 10 * |w| + 14` in general)
and `O(|P| · |w|)` space (`(|w| + 3) * |P|` memory words, `≤ 4 * |P| * |w|` for `|w| ≥ 1`):
- Row `r` of the `(|w| + 1) × |P|` table holds `p.(w.take r)` for all `0 ≤ r ≤ |w|`;
- The final row `|w|` maps `p` to `(i, qbar)` iff `p ∈ Q_i`;
- The materialized linked-list bucket at `head[eP (i, qbar)]` is duplicate-free and contains
  *precisely* the states of `Q_i`, while every non-synchronizing bucket is empty. -/
theorem lemma2_basic_partition_wordRAM {Q : Type*} {α : Type*} {n k wordWidth : ℕ}
    {A : PFA Q α} {u : List Bool} (B : BasicCiphertext A u)
    (eP : (Fin (u.length + 1) × Q) ≃ Fin n) (eA : α ≃ Fin k)
    {ws : List α} {qbar : Q} (hw : A.IsCarefullySyncWordTo ws qbar)
    {transBase wordBase tableBase : ℕ} (x : Data 16)
    (hN : x.regs BasicDecryptRAM.regN = n)
    (hM : x.regs BasicDecryptRAM.regM = ws.length)
    (hK : x.regs BasicDecryptRAM.regK = k)
    (hTr : x.regs BasicDecryptRAM.regTrans = transBase)
    (hW : x.regs BasicDecryptRAM.regWord = wordBase)
    (hTab : x.regs BasicDecryptRAM.regTable = tableBase)
    (hHead : x.regs BasicDecryptRAM.regHead = tableBase + (ws.length + 1) * n)
    (hNext : x.regs BasicDecryptRAM.regNext = tableBase + (ws.length + 2) * n)
    (hmemTrans : Block.HoldsList transBase (encodeDFATrans B.sigmaDFA eP eA) x.mem)
    (hmemWord : Block.HoldsList wordBase (ws.map fun a => (eA a).val) x.mem)
    (hdisjTrans : ∀ a, transBase ≤ a → a < transBase + n * k →
      ¬(tableBase ≤ a ∧ a < tableBase + (ws.length + 3) * n))
    (hdisjWord : ∀ a, wordBase ≤ a → a < wordBase + ws.length →
      ¬(tableBase ≤ a ∧ a < tableBase + (ws.length + 3) * n))
    (hfitWork : Fits wordWidth (tableBase + (ws.length + 3) * n))
    (hfitTrans : Fits wordWidth (transBase + n * k))
    (hfitWord : Fits wordWidth (wordBase + ws.length))
    (hfit1 : Fits wordWidth 1) :
    ∃ y,
      ExecWithin wordWidth BasicDecryptRAM.basicPartitionCode x y
        (11 * n * ws.length + 21 * n + 10 * ws.length + 14) ∧
      (1 ≤ n → 1 ≤ ws.length →
        ExecWithin wordWidth BasicDecryptRAM.basicPartitionCode x y (56 * n * ws.length)) ∧
      Modifies (Block.mk tableBase ((ws.length + 3) * n)).footprint x.mem y.mem ∧
      (Block.mk tableBase ((ws.length + 3) * n)).footprint.card = (ws.length + 3) * n ∧
      (∀ r ≤ ws.length, ∀ p : Fin n,
        y.mem (tableBase + r * n + p.val) = (eP (B.sigmaDFA.mtr (eP.symm p) (ws.take r))).val) ∧
      (∀ p : Fin n, ∀ i : Fin (u.length + 1),
        y.mem (tableBase + ws.length * n + p.val) = (eP (i, qbar)).val ↔ (eP.symm p).1 = i) ∧
      (∀ i : Fin (u.length + 1),
        let bucket := BasicDecryptRAM.chaseBucket y.mem (tableBase + (ws.length + 2) * n) n n
          (y.mem (tableBase + (ws.length + 1) * n + (eP (i, qbar)).val))
        bucket.Nodup ∧ (∀ p : Fin n, p.val ∈ bucket ↔ (eP.symm p).1 = i)) ∧
      (∀ key < n, (∀ i : Fin (u.length + 1), key ≠ (eP (i, qbar)).val) →
        BasicDecryptRAM.chaseBucket y.mem (tableBase + (ws.length + 2) * n) n n
          (y.mem (tableBase + (ws.length + 1) * n + key)) = []) := by
  let trans := encodeDFATrans B.sigmaDFA eP eA
  let word := ws.map fun a => (eA a).val
  have htransLen : trans.length = n * k := encodeDFATrans_length B.sigmaDFA eP eA
  have htransBounds : ∀ s < n, ∀ c < k, trans.getD (s * k + c) 0 < n := by
    intro s hs c hc
    have hget := encodeDFATrans_getD B.sigmaDFA eP eA ⟨s, hs⟩ ⟨c, hc⟩
    dsimp only at hget
    rw [hget]
    exact (eP _).isLt
  have hwordLen : word.length = ws.length := List.length_map _
  have hwordBounds : ∀ c ∈ word, c < k := by
    intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    exact (eA a).isLt
  obtain ⟨y, hexec, hmod, _, _, hrows, hchase⟩ :=
    BasicDecryptRAM.basicPartitionCode_exec htransLen htransBounds hwordLen hwordBounds x
      hN hM hK hTr hW hTab hHead hNext hmemTrans hmemWord hdisjTrans hdisjWord
      hfitWork hfitTrans hfitWord hfit1
  have hevalFin : ∀ (r : ℕ) (p : Fin n),
      BasicDecryptRAM.evalTable trans k p.val (word.take r) =
        (eP (B.sigmaDFA.mtr (eP.symm p) (ws.take r))).val := by
    intro r p
    have htake : word.take r = (ws.take r).map fun a => (eA a).val := List.map_take.symm
    rw [htake]
    have hp : (eP (eP.symm p)).val = p.val := congrArg Fin.val (eP.apply_symm_apply p)
    rw [← hp]
    exact evalTable_encodeDFATrans B.sigmaDFA eP eA (eP.symm p) (ws.take r)
  have hfullVal : ∀ p : Fin n,
      BasicDecryptRAM.evalTable trans k p.val word = (eP ((eP.symm p).1, qbar)).val := by
    intro p
    have h1 := hevalFin ws.length p
    rw [List.take_length, show word.take ws.length = word from by simp [word]] at h1
    rw [h1]
    have hm := sigmaDFA_mtr_eq_evalFrom B (eP.symm p) ws
    rw [B.lemma1_evalFrom hw (eP.symm p).1 (eP.symm p).2, Option.some.injEq] at hm
    rw [← hm]
  refine ⟨y, hexec, ?_, hmod, Block.card_footprint _, ?_, ?_, ?_, ?_⟩
  · intro hn hm
    refine hexec.mono ?_
    have h1 : n ≤ n * ws.length := Nat.le_mul_of_pos_right n hm
    have h2 : ws.length ≤ n * ws.length := Nat.le_mul_of_pos_left ws.length hn
    have h3 : 1 ≤ n * ws.length := Nat.mul_pos hn hm
    have h11 : 11 * n * ws.length = 11 * (n * ws.length) := by ring
    have h56 : 56 * n * ws.length = 56 * (n * ws.length) := by ring
    omega
  · intro r hr p
    rw [hrows r hr p.val p.isLt, hevalFin r p]
  · intro p i
    rw [hrows ws.length le_rfl p.val p.isLt,
      show word.take ws.length = word from by simp [word], hfullVal p]
    constructor
    · intro h
      have hfin : eP ((eP.symm p).1, qbar) = eP (i, qbar) := Fin.ext h
      exact congrArg Prod.fst (eP.injective hfin)
    · intro hi
      rw [hi]
  · intro i
    dsimp only
    rw [hchase (eP (i, qbar)).val (eP (i, qbar)).isLt]
    refine ⟨List.nodup_reverse.mpr (List.nodup_range.filter _), fun p => ?_⟩
    simp only [List.mem_reverse, List.mem_filter, List.mem_range, p.isLt, true_and,
      decide_eq_true_eq, hfullVal p]
    constructor
    · intro h
      exact congrArg Prod.fst (eP.injective (Fin.ext h))
    · intro hi
      rw [hi]
  · intro key hkey hne
    rw [hchase key hkey, List.reverse_eq_nil_iff, List.filter_eq_nil_iff]
    intro p hp
    simp only [List.mem_range] at hp
    simp only [decide_eq_true_eq]
    rw [hfullVal ⟨p, hp⟩]
    exact (hne _).symm

/-! ### Non-Vacuity Witness for Lemma 2 (`samplePublicKey`, `u = [true]`, `w = [a, b]`) -/

/-- Unconditional non-vacuity witness showing all Word-RAM layout, disjointness, word-size, and
correctness hypotheses of `lemma2_basic_partition_wordRAM` are jointly satisfiable on a
non-degenerate 6-state ciphertext built from `samplePublicKey` (`|Q| = 3`, `u = [true]`,
`w = [a, b]`), recovering exact non-empty disjoint buckets `Q_0` and `Q_1`. -/
theorem lemma2_nonvacuity_witness :
    let u : List Bool := [true]
    let B : BasicCiphertext samplePublicKey u :=
      { msgSrc := fun _ => 0, msgDst := fun _ => 1,
        fill := fun p _ => p, noise := fun _ _ _ => none, noise_disjoint := fun _ => rfl }
    let eP : (Fin 2 × Fin 3) ≃ Fin 6 := finProdFinEquiv
    let eA : Letter ≃ Fin 2 :=
      { toFun := fun | .a => 0 | .b => 1
        invFun := fun | ⟨0, _⟩ => .a | _ => .b
        left_inv := fun c => by cases c <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    ∃ (x y : Data 16),
      Block.HoldsList 0 (encodeDFATrans B.sigmaDFA eP eA) x.mem ∧
      Block.HoldsList 15 ([Letter.a, Letter.b].map fun c => (eA c).val) x.mem ∧
      ExecWithin 10 BasicDecryptRAM.basicPartitionCode x y (56 * 6 * 2) ∧
      Modifies (Block.mk 20 (5 * 6)).footprint x.mem y.mem ∧
      (∀ i : Fin 2,
        let bucket := BasicDecryptRAM.chaseBucket y.mem (20 + 4 * 6) 6 6
          (y.mem (20 + 3 * 6 + (eP (i, ⟨2, by decide⟩)).val))
        bucket.Nodup ∧ ∀ p : Fin 6, p.val ∈ bucket ↔ (eP.symm p).1 = i) := by
  intro u B eP eA
  let trans := encodeDFATrans B.sigmaDFA eP eA
  let word := ([Letter.a, Letter.b]).map fun c => (eA c).val
  let mem₀ : ℕ → ℕ := fun addr =>
    if addr < trans.length then trans.getD addr 0
    else if 15 ≤ addr ∧ addr < 15 + word.length then word.getD (addr - 15) 0
    else 0
  let regs₀ : Fin 16 → ℕ
    | ⟨0, _⟩ => 6
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 0
    | ⟨4, _⟩ => 15
    | ⟨5, _⟩ => 20
    | ⟨6, _⟩ => 20 + 3 * 6
    | ⟨7, _⟩ => 20 + 4 * 6
    | _ => 0
  let x : Data 16 := ⟨regs₀, mem₀⟩
  have htransLen : trans.length = 6 * 2 := encodeDFATrans_length B.sigmaDFA eP eA
  have hmemTrans : Block.HoldsList 0 trans x.mem := by
    intro i
    change mem₀ (0 + i.val) = trans[i.val]
    have hi : i.val < trans.length := i.isLt
    simp only [Nat.zero_add, mem₀, hi, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  have hmemWord : Block.HoldsList 15 word x.mem := by
    intro i
    change mem₀ (15 + i.val) = word[i.val]
    have hi : i.val < word.length := i.isLt
    have hnot : ¬ (15 + i.val < trans.length) := by omega
    simp only [mem₀, hnot, ↓reduceIte, show 15 ≤ 15 + i.val ∧ 15 + i.val < 15 + word.length by
      omega, and_self, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  obtain ⟨y, _, hexec56, hmod, _, _, _, hbuckets, _⟩ :=
    lemma2_basic_partition_wordRAM (wordWidth := 10) (transBase := 0) (wordBase := 15)
      (tableBase := 20) B eP eA samplePublicKey_sync x
      rfl rfl rfl rfl rfl rfl rfl rfl hmemTrans hmemWord
      (fun addr _ hhi => by dsimp only [List.length_cons, List.length_nil] at *; omega)
      (fun addr _ hhi => by dsimp only [List.length_cons, List.length_nil] at *; omega)
      (by decide) (by decide) (by decide) (by decide)
  exact ⟨x, y, hmemTrans, hmemWord, hexec56 (by decide) (by decide), hmod, hbuckets⟩

end Papers.arxiv_2302_01225
