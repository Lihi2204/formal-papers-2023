module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kouta Okabe, Takuya Mieno, Yuto Nakashima,
   Shunsuke Inenaga, Hideo Bannai, "Linear-time computation of generalized minimal absent words
   for multiple strings", arXiv:2307.01967, https://arxiv.org/abs/2307.01967. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01967.WordRAM.DC3Up

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Iterative Word-RAM DC3 Suffix Array Algorithm (`dc3Prog`)

Implements Kärkkäinen–Sanders (2003) DC3 as an iterative explicit-stack `Memory.Prog`
(`Realizes .exact`, zero unabsorbed local work) using contiguous `4 * n` arenas for recursive
strings `sArena` and suffix arrays `saArena` plus reused `O(n + K)` scratch buffers and an
explicit frame stack `stackBuf`.

## Main definitions

* `Papers.arxiv_2307_01967.DC3Args`, `DC3Layout`: arena layout (`18 * n + max n K + 5` words).
* `Papers.arxiv_2307_01967.dc3Prog`, `DC3Safe`: full iterative Word-RAM DC3 program.

## Main results

* `dc3Prog_realizes`: `Realizes .exact dc3Prog encDC3Args unitWords DC3Safe (fun _ _ => 0)`.
* `dc3Prog_spec`: computes `Block.HoldsList d.saArena (suffixArray R) s'.mem` unconditionally
  for every positive string `R` with entries in `[1, d.K]` within
  `372 * d.n + 12 * d.K + 4` memory operations.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

private theorem cons_lt_cons_iff {a b : ℕ} {u v : List ℕ} :
    (a :: u < b :: v) ↔ a < b ∨ (a = b ∧ u < v) := by
  constructor
  · intro h; cases h with
    | rel hlt => exact Or.inl hlt
    | cons htail => exact Or.inr ⟨rfl, htail⟩
  · rintro (hlt | ⟨rfl, htail⟩)
    · exact List.Lex.rel hlt
    · exact List.Lex.cons htail

public section

/-- Arguments for the iterative Word-RAM DC3 suffix array program `dc3Prog`. -/
structure DC3Args where
  /-- Contiguous arena of size `4 * n` holding input `R` at `[sArena, sArena + n)`. -/
  sArena : ℕ
  /-- Contiguous arena of size `4 * n` receiving `suffixArray R` at `[saArena, saArena + n)`. -/
  saArena : ℕ
  /-- Scratch position array `idxA[0..n)`. -/
  idxA : ℕ
  /-- Scratch position array `idxB[0..n)`. -/
  idxB : ℕ
  /-- Scratch key array `keyBuf[0..n)`. -/
  keyBuf : ℕ
  /-- Scratch histogram `cntBuf[0..max n K + 1)`. -/
  cntBuf : ℕ
  /-- Scratch inverse rank array `rkBuf[0..n)`. -/
  rkBuf : ℕ
  /-- Scratch `B₀` buffer `sa0Buf[0..n)`. -/
  sa0Buf : ℕ
  /-- Scratch `B₁₂` buffer `sa12PosBuf[0..n)`. -/
  sa12PosBuf : ℕ
  /-- Explicit recursion frame stack `stackBuf[0..4 * (n + 1))`. -/
  stackBuf : ℕ
  /-- Input string length `n`. -/
  n : ℕ
  /-- Alphabet upper bound `K` (`∀ x ∈ R, 1 ≤ x ∧ x ≤ K`). -/
  K : ℕ

/-- Word encoding for `DC3Args`. -/
word_enc_structure encDC3Args : DC3Args where
  sArena : wordWords, saArena : wordWords, idxA : wordWords, idxB : wordWords,
  keyBuf : wordWords, cntBuf : wordWords, rkBuf : wordWords, sa0Buf : wordWords,
  sa12PosBuf : wordWords, stackBuf : wordWords, n : wordWords, K : wordWords

instance : WordEncoding DC3Args := ⟨12, encDC3Args⟩

/-- Monotone non-overlapping buffer layout for `DC3Args`. -/
structure DC3Layout (d : DC3Args) : Prop where
  /-- `sArena[0..4n)` precedes `saArena`. -/
  h1 : d.sArena + 4 * d.n ≤ d.saArena
  /-- `saArena[0..4n)` precedes `idxA`. -/
  h2 : d.saArena + 4 * d.n ≤ d.idxA
  /-- `idxA[0..n)` precedes `idxB`. -/
  h3 : d.idxA + d.n ≤ d.idxB
  /-- `idxB[0..n)` precedes `keyBuf`. -/
  h4 : d.idxB + d.n ≤ d.keyBuf
  /-- `keyBuf[0..n)` precedes `cntBuf`. -/
  h5 : d.keyBuf + d.n ≤ d.cntBuf
  /-- `cntBuf[0..max n K + 1)` precedes `rkBuf`. -/
  h6 : d.cntBuf + (max d.n d.K + 1) ≤ d.rkBuf
  /-- `rkBuf[0..n)` precedes `sa0Buf`. -/
  h7 : d.rkBuf + d.n ≤ d.sa0Buf
  /-- `sa0Buf[0..n)` precedes `sa12PosBuf`. -/
  h8 : d.sa0Buf + d.n ≤ d.sa12PosBuf
  /-- `sa12PosBuf[0..n)` precedes `stackBuf`. -/
  h9 : d.sa12PosBuf + d.n ≤ d.stackBuf

end

private structure DC3DownState where
  sPtr : ℕ
  saPtr : ℕ
  nCur : ℕ
  KCur : ℕ
  depth : ℕ
  cont : ℕ

private word_enc_structure encDC3DownState : DC3DownState where
  sPtr : wordWords, saPtr : wordWords, nCur : wordWords,
  KCur : wordWords, depth : wordWords, cont : wordWords

private instance : WordEncoding DC3DownState := ⟨6, encDC3DownState⟩

private def dc3DownStep (x : DC3Args × DC3DownState) : Memory.Prog DC3DownState := do
  let d := x.1
  let st := x.2
  if st.nCur = 0 then
    let _ ← Memory.read d.sArena
    pure ⟨st.sPtr, st.saPtr, 0, st.KCur, st.depth, 0⟩
  else if st.nCur = 1 then
    Memory.write st.saPtr 0
    pure ⟨st.sPtr, st.saPtr, 1, st.KCur, st.depth, 0⟩
  else if st.nCur = 2 then
    let a ← Memory.read st.sPtr
    let b ← Memory.read (st.sPtr + 1)
    if a < b then
      Memory.write st.saPtr 0
      Memory.write (st.saPtr + 1) 1
      pure ⟨st.sPtr, st.saPtr, 2, st.KCur, st.depth, 0⟩
    else
      Memory.write st.saPtr 1
      Memory.write (st.saPtr + 1) 0
      pure ⟨st.sPtr, st.saPtr, 2, st.KCur, st.depth, 0⟩
  else
    let n12 := (st.nCur + 2) / 3 + st.nCur / 3
    let s12Ptr := st.sPtr + st.nCur
    let sa12Ptr := st.saPtr + st.nCur
    let _ ← dc3SortSampleProg ⟨st.sPtr, d.idxA, d.idxB, d.keyBuf, d.cntBuf, st.nCur, st.KCur⟩
    let numNames ← nameTriplesProg ⟨st.sPtr, d.idxA, s12Ptr, st.nCur⟩
    if numNames = n12 then
      let _ ← mapPosTo12Prog ⟨d.idxA, sa12Ptr, st.nCur⟩
      let _ ← dc3CombineLevelProg
        ⟨st.sPtr, sa12Ptr, st.saPtr, d.rkBuf, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf,
          d.sa12PosBuf, st.nCur, st.KCur⟩
      pure ⟨st.sPtr, st.saPtr, st.nCur, st.KCur, st.depth, 0⟩
    else
      let base := d.stackBuf + 4 * st.depth
      Memory.write base st.sPtr
      Memory.write (base + 1) st.saPtr
      Memory.write (base + 2) st.nCur
      Memory.write (base + 3) st.KCur
      pure ⟨s12Ptr, sa12Ptr, n12, numNames, st.depth + 1, 1⟩

private def DC3DownStepSafe (w : ℕ) (x : DC3Args × DC3DownState) (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  Fits w 4 ∧
    (st.nCur = 2 → Fits w (st.sPtr + 1) ∧ Fits w (st.saPtr + 1)) ∧
    (3 ≤ st.nCur →
      let n12 := (st.nCur + 2) / 3 + st.nCur / 3
      let s12Ptr := st.sPtr + st.nCur
      let sa12Ptr := st.saPtr + st.nCur
      let s₁ := (Memory.spec 0).clientState s
        (dc3SortSampleProg ⟨st.sPtr, d.idxA, d.idxB, d.keyBuf, d.cntBuf, st.nCur, st.KCur⟩)
      let numNames := (Memory.spec 0).clientResult s₁
        (nameTriplesProg ⟨st.sPtr, d.idxA, s12Ptr, st.nCur⟩)
      let s₂ := (Memory.spec 0).clientState s₁
        (nameTriplesProg ⟨st.sPtr, d.idxA, s12Ptr, st.nCur⟩)
      let s₃ := (Memory.spec 0).clientState s₂ (mapPosTo12Prog ⟨d.idxA, sa12Ptr, st.nCur⟩)
      Fits w (st.nCur + 2) ∧ Fits w n12 ∧ Fits w s12Ptr ∧ Fits w sa12Ptr ∧
        DC3SortSampleSafe w ⟨st.sPtr, d.idxA, d.idxB, d.keyBuf, d.cntBuf, st.nCur, st.KCur⟩ s ∧
        NameTriplesSafe w ⟨st.sPtr, d.idxA, s12Ptr, st.nCur⟩ s₁ ∧
        (numNames = n12 →
          MapPos12Safe w ⟨d.idxA, sa12Ptr, st.nCur⟩ s₂ ∧
          DC3CombineSafe w
            ⟨st.sPtr, sa12Ptr, st.saPtr, d.rkBuf, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf,
              d.sa12PosBuf, st.nCur, st.KCur⟩ s₃) ∧
        (numNames ≠ n12 →
          Fits w (d.stackBuf + 4 * st.depth + 3) ∧ Fits w (st.depth + 1)))

private theorem dc3DownStep_realizes :
    Realizes .exact dc3DownStep (appendWords encDC3Args encDC3DownState) encDC3DownState
      DC3DownStepSafe (fun _ _ => 0) := by
  unfold dc3DownStep
  realize [dc3SortSampleProg_realizes, nameTriplesProg_realizes, mapPosTo12Prog_realizes,
    dc3CombineLevelProg_realizes]
  all_goals
    rcases h with ⟨h4, h2, h3⟩
    first
    | decide
    | exact h4
    | exact h4.of_le (by omega)
    | exact (h2 (by omega)).1
    | exact (h2 (by omega)).2
    | exact (h3 (by omega)).1
    | exact (h3 (by omega)).2.1
    | exact (h3 (by omega)).2.2.1
    | exact (h3 (by omega)).2.2.2.1
    | exact (h3 (by omega)).2.2.2.2.1
    | exact (h3 (by omega)).2.2.2.2.2.1
    | exact ((h3 (by omega)).2.2.2.2.2.2.1 (by assumption)).1
    | exact ((h3 (by omega)).2.2.2.2.2.2.1 (by assumption)).2
    | exact ((h3 (by omega)).2.2.2.2.2.2.2 (by assumption)).1.of_le (by omega)

private theorem one_le_memoryCost_dc3DownStep (x : DC3Args × DC3DownState) (s : Memory.State) :
    1 ≤ memoryCost (dc3DownStep x) s := by
  unfold dc3DownStep; dsimp only
  split_ifs with h0 h1 h2
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_write]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind']
    have h' := one_le_memoryCost_dc3SortSampleProg
      ⟨x.2.sPtr, x.1.idxA, x.1.idxB, x.1.keyBuf, x.1.cntBuf, x.2.nCur, x.2.KCur⟩
      (by dsimp only; omega) s
    omega

private def dc3DownLoopProg (d : DC3Args) : Memory.Prog DC3DownState :=
  boundedWhile (fun _ (st : DC3DownState) => 0 < st.cont) dc3DownStep d (d.n + 1)
    ⟨d.sArena, d.saArena, d.n, d.K, 0, 1⟩

private def DC3DownLoopSafe (w : ℕ) (d : DC3Args) (s : Memory.State) : Prop :=
  Fits w (d.n + 1) ∧ Fits w 1 ∧
    ((Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dc3DownLoopProg d)) →
      whileSafe (fun _ (st : DC3DownState) => 0 < st.cont) dc3DownStep DC3DownStepSafe w d
        (d.n + 1) ⟨d.sArena, d.saArena, d.n, d.K, 0, 1⟩ s)

private theorem dc3DownLoopProg_realizes :
    Realizes .exact dc3DownLoopProg encDC3Args encDC3DownState DC3DownLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact dc3DownLoopProg encDC3Args encDC3DownState DC3DownLoopSafe
      (fun d s => whileWork (fun _ (st : DC3DownState) => 0 < st.cont) dc3DownStep
        (fun _ _ => 0) d (d.n + 1) ⟨d.sArena, d.saArena, d.n, d.K, 0, 1⟩ s) := by
    unfold dc3DownLoopProg
    realize [dc3DownStep_realizes]
    all_goals
      rcases h with ⟨_, h1, hws⟩
      first
      | exact h1
      | (intro hv
         refine whileSafe_imp (safe := DC3DownStepSafe) _ _
           (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ hs => ?_) (hws hv)
         exact hs)
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := whileWork_zero_le (fun _ (st : DC3DownState) => 0 < st.cont) dc3DownStep
    one_le_memoryCost_dc3DownStep d (d.n + 1) ⟨d.sArena, d.saArena, d.n, d.K, 0, 1⟩ s
  unfold dc3DownLoopProg
  omega

private def dc3UpStep (x : DC3Args × ℕ) : Memory.Prog ℕ := do
  let d := x.1
  let f := x.2 - 1
  let base := d.stackBuf + 4 * f
  let sPtr ← Memory.read base
  let saPtr ← Memory.read (base + 1)
  let nCur ← Memory.read (base + 2)
  let KCur ← Memory.read (base + 3)
  let _ ← dc3CombineLevelProg
    ⟨sPtr, saPtr + nCur, saPtr, d.rkBuf, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf,
      d.sa12PosBuf, nCur, KCur⟩
  pure f

private def DC3UpStepSafe (w : ℕ) (x : DC3Args × ℕ) (s : Memory.State) : Prop :=
  let d := x.1
  let f := x.2 - 1
  let base := d.stackBuf + 4 * f
  let sPtr := s.mem base
  let saPtr := s.mem (base + 1)
  let nCur := s.mem (base + 2)
  let KCur := s.mem (base + 3)
  1 ≤ x.2 ∧ Fits w 4 ∧ Fits w (base + 3) ∧ Fits w (saPtr + nCur) ∧
    DC3CombineSafe w
      ⟨sPtr, saPtr + nCur, saPtr, d.rkBuf, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf,
        d.sa12PosBuf, nCur, KCur⟩ s

private theorem dc3UpStep_realizes :
    Realizes .exact dc3UpStep (appendWords encDC3Args wordWords) wordWords
      DC3UpStepSafe (fun _ _ => 0) := by
  unfold dc3UpStep
  realize [dc3CombineLevelProg_realizes]
  all_goals
    rcases h with ⟨hge1, h4, hb3, hsan, hcomb⟩
    first
    | exact hge1
    | exact h4
    | exact hb3.of_le (by omega)
    | exact hsan
    | exact hcomb

private def dc3UpLoopProg (x : DC3Args × ℕ) : Memory.Prog ℕ :=
  iterate dc3UpStep x.1 x.2 x.2

private def DC3UpLoopSafe (w : ℕ) (x : DC3Args × ℕ) (s : Memory.State) : Prop :=
  iterationSafe dc3UpStep DC3UpStepSafe w x.1 x.2 x.2 s

private theorem iterationSafe_fst {w : ℕ} (x : DC3Args × ℕ) :
    ∀ n a s, iterationSafe dc3UpStep DC3UpStepSafe w x.1 n a s →
      iterationSafe (fun y : (DC3Args × ℕ) × ℕ => dc3UpStep (y.1.1, y.2))
        (fun w' y s' => DC3UpStepSafe w' (y.1.1, y.2) s') w x n a s
  | 0, _, _, _ => trivial
  | n + 1, _, _, ⟨h1, h2⟩ => ⟨h1, iterationSafe_fst x n _ _ h2⟩

private theorem dc3UpLoopProg_realizes :
    Realizes .exact dc3UpLoopProg (appendWords encDC3Args wordWords) wordWords
      DC3UpLoopSafe (fun _ _ => 0) := by
  unfold dc3UpLoopProg
  realize [dc3UpStep_realizes]
  exact iterationSafe_fst _ _ _ _ h

public section

/-- Iterative linear-time Word-RAM DC3 suffix array program. Given positive string `R` at
`d.sArena[0..d.n)` with entries in `[1, d.K]`, writes `suffixArray R` at `d.saArena[0..d.n)`. -/
def dc3Prog (d : DC3Args) : Memory.Prog Unit :=
  if d.n = 0 then pure ()
  else do
    let st ← dc3DownLoopProg d
    let _ ← dc3UpLoopProg (d, st.depth)
    pure ()

/-- Word-width safety predicate for `dc3Prog`. -/
def DC3Safe (w : ℕ) (d : DC3Args) (s₀ : Memory.State) : Prop :=
  d.n ≠ 0 →
    let st := (Memory.spec 0).clientResult s₀ (dc3DownLoopProg d)
    let s₁ := (Memory.spec 0).clientState s₀ (dc3DownLoopProg d)
    DC3DownLoopSafe w d s₀ ∧ DC3UpLoopSafe w (d, st.depth) s₁

/-- `realize` certificate for `dc3Prog`. -/
theorem dc3Prog_realizes :
    Realizes .exact dc3Prog encDC3Args unitWords DC3Safe (fun _ _ => 0) := by
  unfold dc3Prog
  realize [dc3DownLoopProg_realizes, dc3UpLoopProg_realizes]
  all_goals
    first
    | exact (h (by assumption)).1
    | exact (h (by assumption)).2

end

private theorem ofFn_mem_ext {base n : ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : ∀ i < n, m₁ (base + i) = m₂ (base + i)) :
    (List.ofFn fun i : Fin n => m₁ (base + i.val)) =
      List.ofFn fun i : Fin n => m₂ (base + i.val) :=
  List.ext_getElem (by simp) fun i hi _ => by
    rw [List.length_ofFn] at hi; rw [List.getElem_ofFn, List.getElem_ofFn]; exact h i hi

private structure DC3Frame where
  sPtr : ℕ
  saPtr : ℕ
  nCur : ℕ
  KCur : ℕ

private def FrameStackValid (d : DC3Args) (frames : List DC3Frame) (s : Memory.State) : Prop :=
  (∀ f ∈ frames, 3 ≤ f.nCur ∧ f.nCur ≤ d.n ∧ f.KCur ≤ max d.n d.K ∧
    d.sArena ≤ f.sPtr ∧ f.sPtr + f.nCur ≤ d.sArena + 4 * d.n ∧
    d.saArena ≤ f.saPtr ∧ f.saPtr + f.nCur + dc3N12 f.nCur ≤ d.saArena + 4 * d.n) ∧
  (∀ j (hj : j < frames.length),
    let f := frames[j]
    s.mem (d.stackBuf + 4 * j) = f.sPtr ∧
    s.mem (d.stackBuf + 4 * j + 1) = f.saPtr ∧
    s.mem (d.stackBuf + 4 * j + 2) = f.nCur ∧
    s.mem (d.stackBuf + 4 * j + 3) = f.KCur ∧
    (∀ i < f.nCur, 1 ≤ s.mem (f.sPtr + i) ∧ s.mem (f.sPtr + i) ≤ f.KCur)) ∧
  (∀ j (hj : j + 1 < frames.length),
    let f := frames[j]
    let g := frames[j + 1]
    g.sPtr = f.sPtr + f.nCur ∧
    g.saPtr = f.saPtr + f.nCur ∧
    g.nCur = dc3N12 f.nCur ∧
    g.KCur ≤ g.nCur ∧
    let S := List.ofFn fun i : Fin f.nCur => s.mem (f.sPtr + i.val)
    let S12 := List.ofFn fun i : Fin g.nCur => s.mem (g.sPtr + i.val)
    ∀ a b (ha : a < g.nCur) (hb : b < g.nCur),
      (S12[a]'(by simp [S12, ha]) < S12[b]'(by simp [S12, hb]) ↔
        tripleLt (dc3Triple S (dc3From12 f.nCur a)) (dc3Triple S (dc3From12 f.nCur b))) ∧
      (S12[a]'(by simp [S12, ha]) = S12[b]'(by simp [S12, hb]) ↔
        dc3Triple S (dc3From12 f.nCur a) = dc3Triple S (dc3From12 f.nCur b)))

private theorem FrameStackValid.preserve_mem {d : DC3Args} {frames : List DC3Frame}
    {s s' : Memory.State} (hv : FrameStackValid d frames s)
    (hs : ∀ f ∈ frames, ∀ i < f.nCur, s'.mem (f.sPtr + i) = s.mem (f.sPtr + i))
    (hstk : ∀ j < frames.length, ∀ k < 4,
      s'.mem (d.stackBuf + 4 * j + k) = s.mem (d.stackBuf + 4 * j + k)) :
    FrameStackValid d frames s' := by
  refine ⟨hv.1, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨h0, h1, h2, h3, hbd⟩ := hv.2.1 j hj
    have hstk0 := hstk j hj 0 (by omega)
    rw [Nat.add_zero] at hstk0
    refine ⟨hstk0.trans h0, (hstk j hj 1 (by omega)).trans h1,
      (hstk j hj 2 (by omega)).trans h2, (hstk j hj 3 (by omega)).trans h3,
      fun i hi => by rw [hs _ (List.getElem_mem hj) i hi]; exact hbd i hi⟩
  · obtain ⟨g1, g2, g3, g4, gord⟩ := hv.2.2 j hj
    have heq1 : (List.ofFn fun i : Fin frames[j].nCur => s'.mem (frames[j].sPtr + i.val)) =
        (List.ofFn fun i : Fin frames[j].nCur => s.mem (frames[j].sPtr + i.val)) :=
      ofFn_mem_ext fun i hi => hs _ (List.getElem_mem (by omega)) i hi
    have heq2 : (List.ofFn fun i : Fin frames[j + 1].nCur => s'.mem (frames[j + 1].sPtr + i.val)) =
        (List.ofFn fun i : Fin frames[j + 1].nCur => s.mem (frames[j + 1].sPtr + i.val)) :=
      ofFn_mem_ext fun i hi => hs _ (List.getElem_mem hj) i hi
    refine ⟨g1, g2, g3, g4, by simpa [heq1, heq2] using gord⟩

private def frameUpCost (frames : List DC3Frame) : ℕ :=
  frames.foldr (fun f acc => 27 * f.nCur + 3 * f.KCur + 8 + acc) 0

private theorem frameUpCost_append_singleton (frames : List DC3Frame) (f : DC3Frame) :
    frameUpCost (frames ++ [f]) = frameUpCost frames + (27 * f.nCur + 3 * f.KCur + 8) := by
  induction frames with
  | nil => simp [frameUpCost]
  | cons a rest ih => simp [frameUpCost] at ih ⊢; omega

private theorem dc3WorkSize_unfold_ge3 {n : ℕ} (h : 3 ≤ n) :
    dc3WorkSize n = n + dc3WorkSize (dc3N12 n) := by
  conv_lhs => rw [dc3WorkSize_eq]
  simp [show ¬ n ≤ 2 by omega]

private theorem n_le_dc3WorkSize (n : ℕ) : n ≤ dc3WorkSize n := by
  rw [dc3WorkSize_eq]; split_ifs <;> omega

private theorem dc3DisjPass_of_layout {d : DC3Args} (hl : DC3Layout d)
    {sPtr nCur KCur len off : ℕ} (hs_lo : d.sArena ≤ sPtr)
    (hs_hi : sPtr + nCur ≤ d.sArena + 4 * d.n) (hlen : len ≤ d.n) :
    DC3PassDisjoint ⟨sPtr, d.idxA, d.idxB, d.keyBuf, d.cntBuf, nCur, len, KCur, off⟩ := by
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, _, _, _⟩ := hl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> exact Or.inl (by omega)

private theorem dc3DisjComb_of_layout {d : DC3Args} (hl : DC3Layout d)
    {sPtr saPtr nCur KCur : ℕ} (hs_lo : d.sArena ≤ sPtr)
    (hs_hi : sPtr + nCur ≤ d.sArena + 4 * d.n) (hsa_lo : d.saArena ≤ saPtr)
    (hsa_hi : saPtr + nCur + dc3N12 nCur ≤ d.saArena + 4 * d.n)
    (hnd : nCur ≤ d.n) (hKd : KCur ≤ max d.n d.K) :
    DC3CombineDisjoint
      ⟨sPtr, saPtr + nCur, saPtr, d.rkBuf, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf,
        d.sa12PosBuf, nCur, KCur⟩ := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ := hl
  have hn0_le : dc3N0 nCur ≤ d.n := by rw [dc3N0_val]; omega
  have hn12_le : dc3N12 nCur ≤ d.n := by rw [dc3N12_val, dc3N0_val, dc3N2_val]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only <;> first | exact Or.inl (by omega) | exact Or.inr (by omega)

private theorem dc3Combine_of_layout {w : ℕ} {d : DC3Args} (hl : DC3Layout d)
    {sPtr saPtr nCur KCur : ℕ} {S : List ℕ} {s : Memory.State}
    (hs_lo : d.sArena ≤ sPtr) (hs_hi : sPtr + nCur ≤ d.sArena + 4 * d.n)
    (hsa_lo : d.saArena ≤ saPtr) (hsa_hi : saPtr + nCur + dc3N12 nCur ≤ d.saArena + 4 * d.n)
    (hnd : nCur ≤ d.n) (hKd : KCur ≤ max d.n d.K)
    (hS_len : S.length = nCur) (hS_pos : ∀ x ∈ S, 1 ≤ x) (hS_K : ∀ x ∈ S, x ≤ KCur)
    (hS_mem : Block.HoldsList sPtr S s.mem)
    (hsa12_perm : (List.ofFn fun r : Fin (dc3N12 nCur) => s.mem (saPtr + nCur + r.val)).Perm
      (List.range (dc3N12 nCur)))
    (hsa12_sort : (List.ofFn fun r : Fin (dc3N12 nCur) => s.mem (saPtr + nCur + r.val)).Pairwise
      (fun a b => S.drop (dc3From12 nCur a) < S.drop (dc3From12 nCur b)))
    (hfr : d.stackBuf + 4 * (d.n + 1) ≤ s.frontier)
    (hfit_end : Fits w (d.stackBuf + 4 * (d.n + 1))) (hfit_n : Fits w (3 * d.n + 4)) :
    let d_cb : DC3CombineArgs :=
      ⟨sPtr, saPtr + nCur, saPtr, d.rkBuf, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf,
        d.sa12PosBuf, nCur, KCur⟩
    let s' := (Memory.spec 0).clientState s (dc3CombineLevelProg d_cb)
    DC3CombineSafe w d_cb s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dc3CombineLevelProg d_cb)) ∧
      memoryCost (dc3CombineLevelProg d_cb) s ≤ 27 * nCur + 3 * KCur + 4 ∧
      s'.frontier = s.frontier ∧
      (∀ a, ¬(saPtr ≤ a ∧ a < saPtr + nCur) →
        ¬(d.rkBuf ≤ a ∧ a < d.rkBuf + dc3N12 nCur) →
        ¬(d.sa0Buf ≤ a ∧ a < d.sa0Buf + dc3N0 nCur) →
        ¬(d.idxB ≤ a ∧ a < d.idxB + dc3N0 nCur) →
        ¬(d.keyBuf ≤ a ∧ a < d.keyBuf + dc3N0 nCur) →
        ¬(d.cntBuf ≤ a ∧ a < d.cntBuf + (KCur + 1)) →
        ¬(d.sa12PosBuf ≤ a ∧ a < d.sa12PosBuf + (nCur - dc3N0 nCur)) → s'.mem a = s.mem a) ∧
      IsSuffixArray S (List.ofFn fun i : Fin nCur => s'.mem (saPtr + i.val)) := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ := hl
  have hn0_le : dc3N0 nCur ≤ d.n := by rw [dc3N0_val]; omega
  have hn12_le : dc3N12 nCur ≤ d.n := by rw [dc3N12_val, dc3N0_val, dc3N2_val]; omega
  have hfe : ∀ m ≤ d.stackBuf + 4 * (d.n + 1), Fits w m := fun _ h => hfit_end.of_le h
  exact dc3CombineLevelProg_spec (w := w)
    ⟨sPtr, saPtr + nCur, saPtr, d.rkBuf, d.sa0Buf, d.idxB, d.keyBuf, d.cntBuf,
      d.sa12PosBuf, nCur, KCur⟩
    (dc3DisjComb_of_layout hl hs_lo hs_hi hsa_lo hsa_hi hnd hKd)
    hS_len hS_pos hS_K hS_mem hsa12_perm hsa12_sort
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (hfit_n.of_le (by omega)) (hfit_n.of_le (by dsimp only; rw [dc3N0_val]; omega))
    (hfe _ (by dsimp only; omega)) (hfe _ (by dsimp only; omega)) (hfe _ (by dsimp only; omega))
    (hfe _ (by dsimp only; omega)) (hfe _ (by dsimp only; omega)) (hfe _ (by dsimp only; omega))
    (hfe _ (by dsimp only; omega)) (hfe _ (by dsimp only; omega)) (hfe _ (by dsimp only; omega))

private theorem dc3DownLoop_spec {w : ℕ} (d : DC3Args) {s₀ : Memory.State}
    (hl : DC3Layout d) (hfr : d.stackBuf + 4 * (d.n + 1) ≤ s₀.frontier)
    (hfit_end : Fits w (d.stackBuf + 4 * (d.n + 1))) (hfit_n : Fits w (3 * d.n + 4)) :
    ∀ (fuel : ℕ) (st : DC3DownState) (frames : List DC3Frame) (s : Memory.State),
        st.cont = 1 →
        1 ≤ st.nCur → st.nCur ≤ d.n → st.nCur < fuel →
        st.KCur ≤ max d.n d.K →
        st.depth = frames.length →
        st.depth + st.nCur ≤ d.n →
        d.sArena ≤ st.sPtr → st.sPtr + dc3WorkSize st.nCur ≤ d.sArena + 4 * d.n →
        d.saArena ≤ st.saPtr → st.saPtr + dc3WorkSize st.nCur ≤ d.saArena + 4 * d.n →
        (∀ f ∈ frames, f.sPtr + f.nCur ≤ st.sPtr ∧ f.saPtr + f.nCur ≤ st.saPtr) →
        (frames = [] → st.sPtr = d.sArena ∧ st.saPtr = d.saArena ∧ st.nCur = d.n ∧
          st.KCur = d.K) →
        (∀ f0, frames.head? = some f0 →
          f0.sPtr = d.sArena ∧ f0.saPtr = d.saArena ∧ f0.nCur = d.n) →
        (∀ f_last, frames.getLast? = some f_last →
          st.sPtr = f_last.sPtr + f_last.nCur ∧
          st.saPtr = f_last.saPtr + f_last.nCur ∧
          st.nCur = dc3N12 f_last.nCur ∧
          st.KCur ≤ st.nCur ∧
          let S := List.ofFn fun i : Fin f_last.nCur => s.mem (f_last.sPtr + i.val)
          let S12 := List.ofFn fun i : Fin st.nCur => s.mem (st.sPtr + i.val)
          ∀ a b (ha : a < st.nCur) (hb : b < st.nCur),
            (S12[a]'(by simp [S12, ha]) < S12[b]'(by simp [S12, hb]) ↔
              tripleLt (dc3Triple S (dc3From12 f_last.nCur a))
                (dc3Triple S (dc3From12 f_last.nCur b))) ∧
            (S12[a]'(by simp [S12, ha]) = S12[b]'(by simp [S12, hb]) ↔
              dc3Triple S (dc3From12 f_last.nCur a) = dc3Triple S (dc3From12 f_last.nCur b))) →
        (∀ i < st.nCur, 1 ≤ s.mem (st.sPtr + i) ∧ s.mem (st.sPtr + i) ≤ st.KCur) →
        FrameStackValid d frames s →
        s.frontier = s₀.frontier →
        (∀ a, ¬(d.sArena + d.n ≤ a ∧ a < d.stackBuf + 4 * (d.n + 1)) → s.mem a = s₀.mem a) →
        let bw := boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d fuel st
        let s_end := (Memory.spec 0).clientState s bw
        let st_end := (Memory.spec 0).clientResult s bw
        ∃ frames_end : List DC3Frame,
          whileSafe (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep DC3DownStepSafe w d
            fuel st s ∧
          (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s bw) ∧
          memoryCost bw s + frameUpCost frames_end ≤
            frameUpCost frames + 93 * dc3WorkSize st.nCur + 12 * st.KCur + 4 ∧
          s_end.frontier = s₀.frontier ∧
          (∀ a, ¬(d.sArena + d.n ≤ a ∧ a < d.stackBuf + 4 * (d.n + 1)) →
            s_end.mem a = s₀.mem a) ∧
          st_end.depth = frames_end.length ∧
          frames_end.length ≤ d.n ∧
          FrameStackValid d frames_end s_end ∧
          (frames_end = [] →
            st_end.sPtr = d.sArena ∧ st_end.saPtr = d.saArena ∧ st_end.nCur = d.n) ∧
          (∀ f0, frames_end.head? = some f0 →
            f0.sPtr = d.sArena ∧ f0.saPtr = d.saArena ∧ f0.nCur = d.n) ∧
          (∀ f_last, frames_end.getLast? = some f_last →
            st_end.sPtr = f_last.sPtr + f_last.nCur ∧
            st_end.saPtr = f_last.saPtr + f_last.nCur ∧
            st_end.nCur = dc3N12 f_last.nCur ∧
            let S := List.ofFn fun i : Fin f_last.nCur => s_end.mem (f_last.sPtr + i.val)
            let S12 := List.ofFn fun i : Fin st_end.nCur => s_end.mem (st_end.sPtr + i.val)
            ∀ a b (ha : a < st_end.nCur) (hb : b < st_end.nCur),
              (S12[a]'(by simp [S12, ha]) < S12[b]'(by simp [S12, hb]) ↔
                tripleLt (dc3Triple S (dc3From12 f_last.nCur a))
                  (dc3Triple S (dc3From12 f_last.nCur b))) ∧
              (S12[a]'(by simp [S12, ha]) = S12[b]'(by simp [S12, hb]) ↔
                dc3Triple S (dc3From12 f_last.nCur a) =
                  dc3Triple S (dc3From12 f_last.nCur b))) ∧
          IsSuffixArray (List.ofFn fun i : Fin st_end.nCur => s_end.mem (st_end.sPtr + i.val))
            (List.ofFn fun i : Fin st_end.nCur => s_end.mem (st_end.saPtr + i.val)) := by
  have hfit4 : Fits w 4 := hfit_n.of_le (by omega)
  have hfit3 : Fits w 3 := hfit_n.of_le (by omega)
  have hfit1 : Fits w 1 := hfit_n.of_le (by omega)
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ := hl
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro st frames s hcont hn1 hnd hlt hKd hdep hdep_n hs_lo hs_hi hsa_lo hsa_hi hprev_disj
      hhead hhead_cons hlast hS_bd hstack hsfr hframe
    have hws_stop : ∀ f st0 s0, st0.cont = 0 →
        whileSafe (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep DC3DownStepSafe w d f
          st0 s0 := fun f st0 s0 hc0 => by
      cases f <;> simp [whileSafe, hc0]
    have hbw_stop : ∀ f st0, st0.cont = 0 →
        boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d f st0 =
          pure st0 := fun f st0 hc0 => by
      cases f <;> simp [boundedWhile, hc0]
    have hpos_c : 0 < st.cont := by omega
    have hne0 : st.nCur ≠ 0 := by omega
    have hws_ge := n_le_dc3WorkSize st.nCur
    have hbw_eq : boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d
        (fuel + 1) st = dc3DownStep (d, st) >>= fun r =>
          boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d fuel r := by
      rw [boundedWhile, ite_eq_left hpos_c]
    by_cases h1 : st.nCur = 1
    · -- Base case nCur = 1
      have hw_eq : dc3WorkSize st.nCur = 1 := by rw [dc3WorkSize_eq]; simp [h1]
      have hst_s : (Memory.spec 0).clientState s (dc3DownStep (d, st)) =
          ⟨Function.update s.mem st.saPtr 0, s.frontier⟩ := by
        unfold dc3DownStep; dsimp only; rw [ite_eq_right hne0, ite_eq_left h1,
          clientState_bind_write, clientState_pure]
      have hres_s : (Memory.spec 0).clientResult s (dc3DownStep (d, st)) =
          ⟨st.sPtr, st.saPtr, 1, st.KCur, st.depth, 0⟩ := by
        unfold dc3DownStep; dsimp only; rw [ite_eq_right hne0, ite_eq_left h1,
          clientResult_bind_write, clientResult_pure]
      have hsf_s : DC3DownStepSafe w (d, st) s :=
        ⟨hfit4, fun h => by dsimp only at h; omega, fun h => by dsimp only at h; omega⟩
      have hv_s : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (dc3DownStep (d, st))) := by
        unfold dc3DownStep; dsimp only; rw [ite_eq_right hne0, ite_eq_left h1]
        exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _)
      have hmc_s : memoryCost (dc3DownStep (d, st)) s ≤ 1 := by
        unfold dc3DownStep; dsimp only; rw [ite_eq_right hne0, ite_eq_left h1]
        exact memoryCost_write_bind_le fun _ _ => le_rfl
      have hs_unch : ∀ a, a < d.saArena → Function.update s.mem st.saPtr 0 a = s.mem a :=
        fun a ha => Function.update_of_ne (by omega) _ _
      have hstk_unch : ∀ a, d.stackBuf ≤ a → Function.update s.mem st.saPtr 0 a = s.mem a :=
        fun a ha => Function.update_of_ne (by omega) _ _
      have hst_bw : (Memory.spec 0).clientState s
          (boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d (fuel + 1) st) =
          ⟨Function.update s.mem st.saPtr 0, s.frontier⟩ := by
        rw [hbw_eq, clientState_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientState_pure]
      have hres_bw : (Memory.spec 0).clientResult s
          (boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d (fuel + 1) st) =
          ⟨st.sPtr, st.saPtr, 1, st.KCur, st.depth, 0⟩ := by
        rw [hbw_eq, clientResult_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientResult_pure]
      refine ⟨frames,
        by rw [whileSafe, ite_eq_left hpos_c, hst_s, hres_s]; exact ⟨hsf_s, hws_stop fuel _ _ rfl⟩,
        by rw [hbw_eq]; refine validHistory_bind_step hv_s ?_
           rw [hst_s, hres_s, hbw_stop fuel _ rfl]; exact validHistory_pure w _ _,
        by rw [hbw_eq, memoryCost_bind', hst_s, hres_s, hbw_stop fuel _ rfl, memoryCost_pure,
             hw_eq]; omega,
        by rw [hst_bw]; exact hsfr,
        fun a ha => by
          rw [hst_bw]; dsimp only; rw [Function.update_of_ne (by omega)]; exact hframe a ha,
        by rw [hres_bw]; exact hdep, by omega,
        by rw [hst_bw]; exact hstack.preserve_mem
             (fun f hf i hi => hs_unch _ (by have := (hstack.1 f hf).2.2.2.2.1; omega))
             (fun j _ k _ => hstk_unch _ (by omega)),
        fun hnil => by
          rw [hres_bw]; dsimp only
          obtain ⟨hs0, hsa0, hn0', _⟩ := hhead hnil; exact ⟨hs0, hsa0, by omega⟩,
        hhead_cons,
        fun fl hfl => by
          rw [hres_bw, hst_bw]; dsimp only
          obtain ⟨g1, g2, g3, _, gord⟩ := hlast fl hfl
          have hfl_mem : fl ∈ frames := List.mem_of_getLast? hfl
          have heq1 : (List.ofFn fun i : Fin fl.nCur =>
                Function.update s.mem st.saPtr 0 (fl.sPtr + i.val)) =
              (List.ofFn fun i : Fin fl.nCur => s.mem (fl.sPtr + i.val)) :=
            ofFn_mem_ext fun i hi => hs_unch _ (by have := (hstack.1 fl hfl_mem).2.2.2.2.1; omega)
          have heq2 : (List.ofFn fun i : Fin 1 =>
                Function.update s.mem st.saPtr 0 (st.sPtr + i.val)) =
              (List.ofFn fun i : Fin st.nCur => s.mem (st.sPtr + i.val)) :=
            List.ext_getElem (by simp [h1]) fun i hi _ => by
              rw [List.length_ofFn] at hi; rw [List.getElem_ofFn, List.getElem_ofFn]
              exact hs_unch _ (by omega)
          refine ⟨g1, g2, by omega, fun a b ha hb => ?_⟩
          simpa only [heq1, heq2] using gord a b (by omega) (by omega),
        by rw [hres_bw, hst_bw]; dsimp only
           have hout : (List.ofFn fun i : Fin 1 =>
               Function.update s.mem st.saPtr 0 (st.saPtr + i.val)) = [0] := by
             refine List.ext_getElem (by simp) fun i hi _ => ?_
             have hi0 : i = 0 := by simp at hi; omega
             subst hi0; simp
           rw [hout]; exact ⟨by simp, by simp⟩⟩
    · by_cases h2 : st.nCur = 2
      · -- Base case nCur = 2
        have hw_eq : dc3WorkSize st.nCur = 2 := by rw [dc3WorkSize_eq]; simp [h2]
        set v0 := s.mem st.sPtr
        set v1 := s.mem (st.sPtr + 1)
        set m' := if v0 < v1 then
            Function.update (Function.update s.mem st.saPtr 0) (st.saPtr + 1) 1
          else
            Function.update (Function.update s.mem st.saPtr 1) (st.saPtr + 1) 0
        have hst_s : (Memory.spec 0).clientState s (dc3DownStep (d, st)) = ⟨m', s.frontier⟩ := by
          unfold dc3DownStep; dsimp only
          rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_left h2, clientState_bind_read,
            clientState_bind_read]
          by_cases hltv : v0 < v1
          · rw [ite_eq_left hltv, clientState_bind_write, clientState_bind_write,
              clientState_pure]; dsimp only [m']; rw [ite_eq_left hltv]
          · rw [ite_eq_right hltv, clientState_bind_write, clientState_bind_write,
              clientState_pure]; dsimp only [m']; rw [ite_eq_right hltv]
        have hres_s : (Memory.spec 0).clientResult s (dc3DownStep (d, st)) =
            ⟨st.sPtr, st.saPtr, 2, st.KCur, st.depth, 0⟩ := by
          unfold dc3DownStep; dsimp only
          rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_left h2, clientResult_bind_read,
            clientResult_bind_read]
          split_ifs <;> rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
        have hsf_s : DC3DownStepSafe w (d, st) s := by
          unfold DC3DownStepSafe; dsimp only
          exact ⟨hfit4, fun _ => ⟨hfit_end.of_le (by omega), hfit_end.of_le (by omega)⟩,
            fun h => by omega⟩
        have hv_s : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (dc3DownStep (d, st))) := by
          unfold dc3DownStep; dsimp only
          rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_left h2]
          refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
          exact validHistory_ite
            (fun _ => validHistory_write_bind (by omega) (fits_zero w)
              (validHistory_write_bind (by dsimp only; omega) hfit1 (validHistory_pure w _ _)))
            (fun _ => validHistory_write_bind (by omega) hfit1
              (validHistory_write_bind (by dsimp only; omega) (fits_zero w)
                (validHistory_pure w _ _)))
        have hmc_s : memoryCost (dc3DownStep (d, st)) s ≤ 4 := by
          unfold dc3DownStep; dsimp only
          rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_left h2]
          refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_ite_le
              (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl)
              (memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl)
        have hm'_unch : ∀ a, ¬(st.saPtr ≤ a ∧ a < st.saPtr + 2) → m' a = s.mem a :=
          fun a ha => by
          dsimp only [m']
          split_ifs <;> rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        have hst_bw : (Memory.spec 0).clientState s
            (boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d (fuel + 1) st) =
            ⟨m', s.frontier⟩ := by
          rw [hbw_eq, clientState_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientState_pure]
        have hres_bw : (Memory.spec 0).clientResult s
            (boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d (fuel + 1) st) =
            ⟨st.sPtr, st.saPtr, 2, st.KCur, st.depth, 0⟩ := by
          rw [hbw_eq, clientResult_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientResult_pure]
        refine ⟨frames,
          by rw [whileSafe, ite_eq_left hpos_c, hst_s, hres_s]
             exact ⟨hsf_s, hws_stop fuel _ _ rfl⟩,
          by rw [hbw_eq]; refine validHistory_bind_step hv_s ?_
             rw [hst_s, hres_s, hbw_stop fuel _ rfl]; exact validHistory_pure w _ _,
          by rw [hbw_eq, memoryCost_bind', hst_s, hres_s, hbw_stop fuel _ rfl, memoryCost_pure,
               hw_eq]; omega,
          by rw [hst_bw]; exact hsfr,
          fun a ha => by rw [hst_bw]; exact (hm'_unch a (by omega)).trans (hframe a ha),
          by rw [hres_bw]; exact hdep, by omega,
          by rw [hst_bw]; exact hstack.preserve_mem
               (fun f hf i hi => hm'_unch _ (by have := (hstack.1 f hf).2.2.2.2.1; omega))
               (fun j _ k _ => hm'_unch _ (by omega)),
          fun hnil => by
            rw [hres_bw]; dsimp only
            obtain ⟨hs0, hsa0, hn0', _⟩ := hhead hnil; exact ⟨hs0, hsa0, by omega⟩,
          hhead_cons,
          fun fl hfl => by
            rw [hres_bw, hst_bw]; dsimp only
            obtain ⟨g1, g2, g3, _, gord⟩ := hlast fl hfl
            have hfl_mem : fl ∈ frames := List.mem_of_getLast? hfl
            have heq1 : (List.ofFn fun i : Fin fl.nCur => m' (fl.sPtr + i.val)) =
                (List.ofFn fun i : Fin fl.nCur => s.mem (fl.sPtr + i.val)) :=
              ofFn_mem_ext fun i hi =>
                hm'_unch _ (by have := (hstack.1 fl hfl_mem).2.2.2.2.1; omega)
            have heq2 : (List.ofFn fun i : Fin 2 => m' (st.sPtr + i.val)) =
                (List.ofFn fun i : Fin st.nCur => s.mem (st.sPtr + i.val)) :=
              List.ext_getElem (by simp [h2]) fun i hi _ => by
                rw [List.length_ofFn] at hi; rw [List.getElem_ofFn, List.getElem_ofFn]
                exact hm'_unch _ (by omega)
            refine ⟨g1, g2, by omega, fun a b ha hb => ?_⟩
            simpa only [heq1, heq2] using gord a b (by omega) (by omega),
          by rw [hres_bw, hst_bw]; dsimp only
             have hS2 : (List.ofFn fun i : Fin 2 => m' (st.sPtr + i.val)) = [v0, v1] := by
               refine List.ext_getElem (by simp) fun i hi _ => ?_
               have hi2 : i < 2 := by simpa using hi
               have h0 : m' (st.sPtr + 0) = v0 := hm'_unch _ (by omega)
               have h1' : m' (st.sPtr + 1) = v1 := hm'_unch _ (by omega)
               match i with
               | 0 => simpa using h0
               | 1 => simpa using h1'
             rw [hS2]
             by_cases hltv : v0 < v1
             · have hout : (List.ofFn fun i : Fin 2 => m' (st.saPtr + i.val)) = [0, 1] := by
                 refine List.ext_getElem (by simp) fun i hi _ => ?_
                 have hi2 : i < 2 := by simpa using hi
                 dsimp only [m']; rw [ite_eq_left hltv]
                 match i with | 0 => simp [Function.update_of_ne] | 1 => simp
               rw [hout]; exact ⟨List.Perm.refl _, by simp [cons_lt_cons_iff, hltv]⟩
             · have hout : (List.ofFn fun i : Fin 2 => m' (st.saPtr + i.val)) = [1, 0] := by
                 refine List.ext_getElem (by simp) fun i hi _ => ?_
                 have hi2 : i < 2 := by simpa using hi
                 dsimp only [m']; rw [ite_eq_right hltv]
                 match i with | 0 => simp [Function.update_of_ne] | 1 => simp
               rw [hout]
               refine ⟨show [1, 0].Perm [0, 1] from List.Perm.swap 0 1 [], ?_⟩
               simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
                 and_true, List.drop_succ_cons, List.drop_zero]
               refine ⟨?_, by simp⟩
               rw [cons_lt_cons_iff]
               rcases lt_or_eq_of_le (not_lt.mp hltv) with hba | heq
               · exact Or.inl hba
               · rw [heq]; exact Or.inr ⟨rfl, List.Lex.nil⟩⟩
      · -- Recursive case: st.nCur ≥ 3
        have hge3 : 3 ≤ st.nCur := by omega
        let n12 := dc3N12 st.nCur
        have hn12_eq : (st.nCur + 2) / 3 + st.nCur / 3 = n12 := rfl
        have hn12_lt : n12 < st.nCur := dc3N12_lt hge3
        have hn12_pos : 1 ≤ n12 := by dsimp only [n12]; rw [dc3N12_val, dc3N0_val, dc3N2_val]; omega
        have hnc0 : dc3N0 st.nCur ≤ d.n := by rw [dc3N0_val]; omega
        have hw_unfold : dc3WorkSize st.nCur = st.nCur + dc3WorkSize n12 :=
          dc3WorkSize_unfold_ge3 hge3
        have hw12_ge : n12 ≤ dc3WorkSize n12 := n_le_dc3WorkSize n12
        let S : List ℕ := List.ofFn fun i : Fin st.nCur => s.mem (st.sPtr + i.val)
        have hS_len : S.length = st.nCur := List.length_ofFn
        have hS_mem : Block.HoldsList st.sPtr S s.mem := fun ⟨i, hi⟩ => by
          simp [Block.read, S]
        have hS_pos : ∀ x ∈ S, 1 ≤ x := fun x hx => by
          obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_ofFn.mp hx; exact (hS_bd i hi).1
        have hS_K : ∀ x ∈ S, x ≤ st.KCur := fun x hx => by
          obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_ofFn.mp hx; exact (hS_bd i hi).2
        -- Step A: dc3SortSampleProg
        have hfe : ∀ m ≤ d.stackBuf + 4 * (d.n + 1), Fits w m := fun _ h => hfit_end.of_le h
        have hn_w : st.nCur ≤ dc3WorkSize st.nCur := n_le_dc3WorkSize st.nCur
        let d_ss : DC3SortSampleArgs :=
          ⟨st.sPtr, d.idxA, d.idxB, d.keyBuf, d.cntBuf, st.nCur, st.KCur⟩
        obtain ⟨hsf_ss, hv_ss, hmc_ss, hfr_ss, hmod_ss, hperm_ss, hpw_ss⟩ :=
          dc3SortSampleProg_spec (w := w) d_ss
            (dc3DisjPass_of_layout hl hs_lo (by dsimp only [d_ss]; omega)
              (by dsimp only [d_ss, n12] at hn12_lt ⊢; omega))
            hS_len hS_mem hS_K (by dsimp only [d_ss]; omega) (by dsimp only [d_ss]; omega)
            (by dsimp only [d_ss]; omega) (by dsimp only [d_ss]; omega)
            (by dsimp only [d_ss]; omega) hfit3 (hfit_n.of_le (by dsimp only [d_ss]; omega))
            (hfe _ (by dsimp only [d_ss]; omega)) (hfe _ (by dsimp only [d_ss]; omega))
            (hfe _ (by dsimp only [d_ss]; omega)) (hfe _ (by dsimp only [d_ss]; omega))
            (hfe _ (by dsimp only [d_ss]; omega))
        dsimp only [d_ss] at hsf_ss hv_ss hmc_ss hfr_ss hmod_ss hperm_ss hpw_ss
        set s₁ := (Memory.spec 0).clientState s
          (dc3SortSampleProg ⟨st.sPtr, d.idxA, d.idxB, d.keyBuf, d.cntBuf, st.nCur, st.KCur⟩)
          with hs₁_def
        -- Step B: nameTriplesProg
        have hS_s1 : Block.HoldsList st.sPtr S s₁.mem :=
          hS_mem.frame fun a ha1 ha2 => hmod_ss a
            (by rw [hS_len] at ha2; omega) (by rw [hS_len] at ha2; omega)
            (by rw [hS_len] at ha2; omega) (by rw [hS_len] at ha2; omega)
        let d_nt : NameTriplesArgs := ⟨st.sPtr, d.idxA, st.sPtr + st.nCur, st.nCur⟩
        obtain ⟨hsf_nt, hv_nt, hmc_nt, hfr_nt, hmod_nt, hnum_le, hs12_bd, hs12_ord,
          hs12_full⟩ :=
          nameTriplesProg_spec (w := w) d_nt hS_len hS_s1 (Or.inl (by dsimp only [d_nt]; omega))
            (Or.inr (by dsimp only [d_nt]; omega)) (by dsimp only [d_nt]; omega)
            (by dsimp only [d_nt]; omega) (by dsimp only [d_nt]; omega) hfit3
            (hfit_n.of_le (by dsimp only [d_nt]; omega)) (hfe _ (by dsimp only [d_nt]; omega))
            (hfe _ (by dsimp only [d_nt]; omega)) (hfe _ (by dsimp only [d_nt]; omega))
            hperm_ss hpw_ss
        dsimp only [d_nt] at hsf_nt hv_nt hmc_nt hfr_nt hmod_nt hnum_le hs12_bd hs12_ord hs12_full
        set s₂ := (Memory.spec 0).clientState s₁
          (nameTriplesProg ⟨st.sPtr, d.idxA, st.sPtr + st.nCur, st.nCur⟩) with hs₂_def
        set numNames := (Memory.spec 0).clientResult s₁
          (nameTriplesProg ⟨st.sPtr, d.idxA, st.sPtr + st.nCur, st.nCur⟩) with hnum_def
        by_cases hfull : numNames = n12
        · -- All sample triples unique: direct mapPosTo12 + combineLevel, stop!
          have hidx_eq2 : ∀ t < n12, s₂.mem (d.idxA + t) = s₁.mem (d.idxA + t) :=
            fun t ht => hmod_nt _ (by omega)
          have hperm2 : (List.ofFn fun t : Fin n12 => s₂.mem (d.idxA + t.val)).Perm
              (dc3SamplePos st.nCur) := by
            rw [ofFn_mem_ext hidx_eq2]; exact hperm_ss
          let d_mp : MapPos12Args := ⟨d.idxA, st.saPtr + st.nCur, st.nCur⟩
          obtain ⟨hsf_mp, hv_mp, hmc_mp, hfr_mp, hmod_mp, hout_mp⟩ :=
            mapPosTo12Prog_spec (w := w) d_mp (Or.inr (by dsimp only [d_mp]; omega))
              (by dsimp only [d_mp]; omega) (by dsimp only [d_mp]; omega) hfit3
              (hfit_n.of_le (by dsimp only [d_mp]; omega)) (hfe _ (by dsimp only [d_mp]; omega))
              (hfe _ (by dsimp only [d_mp]; omega)) hperm2
          dsimp only [d_mp] at hsf_mp hv_mp hmc_mp hfr_mp hmod_mp hout_mp
          set s₃ := (Memory.spec 0).clientState s₂
            (mapPosTo12Prog ⟨d.idxA, st.saPtr + st.nCur, st.nCur⟩) with hs₃_def
          have hsa12_eq3 : (List.ofFn fun t : Fin n12 => s₃.mem (st.saPtr + st.nCur + t.val)) =
              (List.ofFn fun t : Fin n12 => dc3PosTo12 st.nCur (s₁.mem (d.idxA + t.val))) :=
            List.ext_getElem (by simp) fun t ht _ => by
              rw [List.length_ofFn] at ht
              simp [hout_mp t ht, hidx_eq2 t ht]
          have hsa12_perm3 : (List.ofFn fun t : Fin n12 => s₃.mem (st.saPtr + st.nCur +
            t.val)).Perm (List.range n12) := by
            rw [hsa12_eq3]
            have hmap : (List.ofFn fun t : Fin n12 => dc3PosTo12 st.nCur (s₁.mem (d.idxA +
              t.val))) = (List.ofFn fun t : Fin n12 => s₁.mem (d.idxA +
                t.val)).map (dc3PosTo12 st.nCur) :=
              List.ext_getElem (by simp) fun t ht _ => by rw [List.length_ofFn] at ht; simp
            rw [hmap, ← map_dc3PosTo12_samplePos st.nCur]
            exact hperm_ss.map _
          have hsa12_sort3 : (List.ofFn fun t : Fin n12 => s₃.mem (st.saPtr + st.nCur +
            t.val)).Pairwise
              (fun a b => S.drop (dc3From12 st.nCur a) < S.drop (dc3From12 st.nCur b)) := by
            rw [hsa12_eq3]
            exact (hs12_full hfull).imp fun h => tripleLt_imp_drop_lt hS_pos h
          have hS_s3 : Block.HoldsList st.sPtr S s₃.mem :=
            hS_s1.frame fun a ha1 ha2 =>
              (hmod_mp a (by rw [hS_len] at ha2; omega)).trans
                (hmod_nt a (by rw [hS_len] at ha2; omega))
          obtain ⟨hsf_cb, hv_cb, hmc_cb, hfr_cb, hmod_cb, hsa_cb⟩ :=
            dc3Combine_of_layout hl hs_lo (by omega) hsa_lo (by omega) hnd hKd
              hS_len hS_pos hS_K hS_s3 hsa12_perm3 hsa12_sort3 (by omega) hfit_end hfit_n
          set s₄ := (Memory.spec 0).clientState s₃
            (dc3CombineLevelProg ⟨st.sPtr, st.saPtr + st.nCur, st.saPtr, d.rkBuf, d.sa0Buf,
              d.idxB, d.keyBuf, d.cntBuf, d.sa12PosBuf, st.nCur, st.KCur⟩) with hs₄_def
          have hst_s : (Memory.spec 0).clientState s (dc3DownStep (d, st)) = s₄ := by
            unfold dc3DownStep; dsimp only
            rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2, clientState_bind,
              ← hs₁_def, clientState_bind, ← hs₂_def, ← hnum_def, hn12_eq, ite_eq_left hfull,
              clientState_bind, ← hs₃_def, clientState_bind, ← hs₄_def, clientState_pure]
          have hres_s : (Memory.spec 0).clientResult s (dc3DownStep (d, st)) =
              ⟨st.sPtr, st.saPtr, st.nCur, st.KCur, st.depth, 0⟩ := by
            unfold dc3DownStep; dsimp only
            rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2, clientResult_bind,
              ← hs₁_def, clientResult_bind, ← hs₂_def, ← hnum_def, hn12_eq, ite_eq_left hfull,
              clientResult_bind, ← hs₃_def, clientResult_bind, ← hs₄_def, clientResult_pure]
          have hsf_s : DC3DownStepSafe w (d, st) s := by
            unfold DC3DownStepSafe; dsimp only
            rw [← hs₁_def, ← hnum_def, ← hs₂_def, ← hs₃_def, hn12_eq]
            exact ⟨hfit4, fun h => by omega, fun _ =>
              ⟨hfit_n.of_le (by omega), hfit_n.of_le (by omega), hfit_end.of_le (by omega),
                hfit_end.of_le (by omega), hsf_ss, hsf_nt,
                fun _ => ⟨hsf_mp, hsf_cb⟩, fun hne => absurd hfull hne⟩⟩
          have hv_s : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s (dc3DownStep (d, st))) := by
            unfold dc3DownStep; dsimp only
            rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2]
            refine validHistory_bind_step hv_ss ?_
            rw [← hs₁_def]
            refine validHistory_bind_step hv_nt ?_
            rw [← hs₂_def, ← hnum_def, hn12_eq, ite_eq_left hfull]
            refine validHistory_bind_step hv_mp ?_
            rw [← hs₃_def]
            refine validHistory_bind_step hv_cb ?_
            rw [← hs₄_def]; exact validHistory_pure w _ _
          have hmc_s : memoryCost (dc3DownStep (d, st)) s ≤
            74 * st.nCur + 12 * st.KCur + 13 := by
            unfold dc3DownStep; dsimp only
            rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2, memoryCost_bind',
              ← hs₁_def, memoryCost_bind', ← hs₂_def, ← hnum_def, hn12_eq, ite_eq_left hfull,
              memoryCost_bind', ← hs₃_def, memoryCost_bind', ← hs₄_def, memoryCost_pure]
            omega
          have hs4_unch : ∀ a, a < st.sPtr + st.nCur ∨ d.stackBuf ≤ a → s₄.mem a = s.mem a :=
            fun a ha =>
            (hmod_cb a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega)).trans
              ((hmod_mp a (by omega)).trans
                ((hmod_nt a (by omega)).trans
                  (hmod_ss a (by omega) (by omega) (by omega) (by omega))))
          clear_value s₁ s₂ s₃ s₄
          have hst_bw : (Memory.spec 0).clientState s
              (boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d (fuel + 1) st) =
              s₄ := by
            rw [hbw_eq, clientState_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientState_pure]
          have hres_bw : (Memory.spec 0).clientResult s
              (boundedWhile (fun _ (r : DC3DownState) => 0 < r.cont) dc3DownStep d (fuel + 1) st) =
              ⟨st.sPtr, st.saPtr, st.nCur, st.KCur, st.depth, 0⟩ := by
            rw [hbw_eq, clientResult_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientResult_pure]
          refine ⟨frames,
            by rw [whileSafe, ite_eq_left hpos_c, hst_s, hres_s]
               exact ⟨hsf_s, hws_stop fuel _ _ rfl⟩,
            by rw [hbw_eq]; refine validHistory_bind_step hv_s ?_
               rw [hst_s, hres_s, hbw_stop fuel _ rfl]; exact validHistory_pure w _ _,
            by rw [hbw_eq, memoryCost_bind', hst_s, hres_s, hbw_stop fuel _ rfl,
                 memoryCost_pure]; omega,
            by rw [hst_bw, hfr_cb, hfr_mp, hfr_nt, hfr_ss, hsfr],
            fun a ha => by
              rw [hst_bw]
              have hch : s₄.mem a = s.mem a := hs4_unch a (by
                rcases lt_or_ge a (d.sArena + d.n) with hlt' | hge'
                · left; cases hfr_e : frames with
                  | nil => have := (hhead hfr_e).1; have := (hhead hfr_e).2.2.1; omega
                  | cons f0 rest =>
                    have := hhead_cons f0 (by simp [hfr_e])
                    have := hprev_disj f0 (by simp [hfr_e]); omega
                · right; omega)
              exact hch.trans (hframe a ha),
            by rw [hres_bw]; exact hdep, by omega,
            by rw [hst_bw]; exact hstack.preserve_mem
                 (fun f hf i hi => hs4_unch _ (Or.inl (by have := (hprev_disj f hf).1; omega)))
                 (fun j _ k _ => hs4_unch _ (Or.inr (by omega))),
            fun hnil => by
              rw [hres_bw]; obtain ⟨hs0, hsa0, hn0', _⟩ := hhead hnil; exact ⟨hs0, hsa0, hn0'⟩,
            hhead_cons,
            fun fl hfl => by
              rw [hres_bw, hst_bw]; dsimp only
              obtain ⟨g1, g2, g3, _, gord⟩ := hlast fl hfl
              have hfl_in : fl ∈ frames := List.mem_of_getLast? hfl
              have heq1 : (List.ofFn fun i : Fin fl.nCur => s₄.mem (fl.sPtr + i.val)) =
                  (List.ofFn fun i : Fin fl.nCur => s.mem (fl.sPtr + i.val)) :=
                ofFn_mem_ext fun i hi =>
                  hs4_unch _ (Or.inl (by have := (hprev_disj fl hfl_in).1; omega))
              have heq2 : (List.ofFn fun i : Fin st.nCur => s₄.mem (st.sPtr + i.val)) =
                  (List.ofFn fun i : Fin st.nCur => s.mem (st.sPtr + i.val)) :=
                ofFn_mem_ext fun i hi => hs4_unch _ (Or.inl (by omega))
              refine ⟨g1, g2, g3, fun a b ha hb => by simpa only [heq1, heq2] using gord a b ha hb⟩,
            by rw [hres_bw, hst_bw]; dsimp only
               have hSeq4 : (List.ofFn fun i : Fin st.nCur => s₄.mem (st.sPtr + i.val)) = S :=
                 ofFn_mem_ext fun i hi => hs4_unch _ (Or.inl (by omega))
               rw [hSeq4]; exact hsa_cb⟩
        · -- Duplicate triples exist: push frame to stackBuf and recurse!
          let base := d.stackBuf + 4 * st.depth
          have hfe_a : ∀ m ≤ d.stackBuf + 4 * (d.n + 1), Fits w m := hfe
          set m' := Function.update (Function.update (Function.update
            (Function.update s₂.mem base st.sPtr) (base + 1) st.saPtr)
            (base + 2) st.nCur) (base + 3) st.KCur
          have hst_s : (Memory.spec 0).clientState s (dc3DownStep (d, st)) = ⟨m', s₂.frontier⟩ := by
            unfold dc3DownStep; dsimp only
            rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2, clientState_bind,
              ← hs₁_def, clientState_bind, ← hs₂_def, ← hnum_def, hn12_eq, ite_eq_right hfull,
              clientState_bind_write, clientState_bind_write, clientState_bind_write,
              clientState_bind_write, clientState_pure]
          have hres_s : (Memory.spec 0).clientResult s (dc3DownStep (d, st)) =
              ⟨st.sPtr + st.nCur, st.saPtr + st.nCur, n12, numNames, st.depth + 1, 1⟩ := by
            unfold dc3DownStep; dsimp only
            rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2, clientResult_bind,
              ← hs₁_def, clientResult_bind, ← hs₂_def, ← hnum_def, hn12_eq, ite_eq_right hfull,
              clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
              clientResult_bind_write, clientResult_pure]
          have hsf_s : DC3DownStepSafe w (d, st) s := by
            unfold DC3DownStepSafe; dsimp only
            rw [← hs₁_def, ← hnum_def, ← hs₂_def, hn12_eq]
            exact ⟨hfit4, fun h => by omega, fun _ =>
              ⟨hfit_n.of_le (by omega), hfit_n.of_le (by omega), hfe_a _ (by omega),
                hfe_a _ (by omega), hsf_ss, hsf_nt, fun heq => absurd heq hfull,
                fun _ => ⟨hfe_a _ (by omega), hfit_n.of_le (by omega)⟩⟩⟩
          have hv_s : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s (dc3DownStep (d, st))) := by
            unfold dc3DownStep; dsimp only
            rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2]
            refine validHistory_bind_step hv_ss ?_; rw [← hs₁_def]
            refine validHistory_bind_step hv_nt ?_
            rw [← hs₂_def, ← hnum_def, hn12_eq, ite_eq_right hfull]
            exact validHistory_write_bind (by omega) (hfe _ (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hfe _ (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hfit_n.of_le (by omega))
                  (validHistory_write_bind (by dsimp only; omega) (hfe _ (by omega))
                    (validHistory_pure w _ _))))
          have hmc_s : memoryCost (dc3DownStep (d, st)) s ≤
            45 * st.nCur + 9 * st.KCur + 13 := by
            unfold dc3DownStep; dsimp only
            rw [ite_eq_right hne0, ite_eq_right h1, ite_eq_right h2, memoryCost_bind',
              ← hs₁_def, memoryCost_bind', ← hs₂_def, ← hnum_def, hn12_eq, ite_eq_right hfull,
              memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
              memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
              clientState_write, memoryCost_bind', memoryCost_write, clientState_write,
              memoryCost_pure]
            omega
          have hm'_not_base : ∀ a, ¬(base ≤ a ∧ a < base + 4) → m' a = s₂.mem a :=
            fun a ha => by
            dsimp only [m']
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hm'_lo : ∀ a, a < st.sPtr + st.nCur → m' a = s.mem a := fun a ha =>
            (hm'_not_base a (by omega)).trans
              ((hmod_nt a (by omega)).trans
                (hmod_ss a (by omega) (by omega) (by omega) (by omega)))
          have hm'_stk_prev : ∀ j < frames.length, ∀ k < 4,
              m' (d.stackBuf + 4 * j + k) = s.mem (d.stackBuf + 4 * j + k) := fun j hj k hk =>
            (hm'_not_base _ (by omega)).trans
              ((hmod_nt _ (by omega)).trans
                (hmod_ss _ (by omega) (by omega) (by omega) (by omega)))
          let f_new : DC3Frame := ⟨st.sPtr, st.saPtr, st.nCur, st.KCur⟩
          let frames' := frames ++ [f_new]
          have hstack' : FrameStackValid d frames' ⟨m', s₂.frontier⟩ := by
            have hbase_pres := hstack.preserve_mem (s' := ⟨m', s₂.frontier⟩)
              (fun f hf i hi => hm'_lo _ (by have := (hprev_disj f hf).1; omega))
              hm'_stk_prev
            refine ⟨fun f hf => ?_, fun j hj => ?_, fun j hj => ?_⟩
            · rcases List.mem_append.mp hf with hf1 | hf2
              · exact hbase_pres.1 f hf1
              · rw [List.mem_singleton.mp hf2]
                dsimp only [f_new]
                exact ⟨hge3, hnd, hKd, hs_lo, by omega, hsa_lo, by omega⟩
            · simp only [frames', List.length_append, List.length_singleton] at hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt_j | heq_j
              · have hget : frames'[j]'(by simp [frames']; omega) = frames[j]'hlt_j :=
                  List.getElem_append_left hlt_j
                dsimp only; rw [hget]; exact hbase_pres.2.1 j hlt_j
              · have hget : frames'[j]'(by simp [frames']; omega) = f_new := by
                  dsimp only [frames']; rw [List.getElem_append_right (by omega)]
                  simp [heq_j]
                dsimp only; rw [hget]
                have hbase_eq : d.stackBuf + 4 * j = base := by dsimp only [base]; omega
                refine ⟨by dsimp only [m']; rw [hbase_eq, Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                      Function.update_self],
                  by dsimp only [m']; rw [hbase_eq, Function.update_of_ne (by omega),
                      Function.update_of_ne (by omega), Function.update_self],
                  by dsimp only [m']; rw [hbase_eq, Function.update_of_ne (by omega),
                      Function.update_self],
                  by dsimp only [m']; rw [hbase_eq, Function.update_self],
                  fun i hi => by
                    dsimp only [f_new] at hi ⊢; rw [hm'_lo _ (by omega)]; exact hS_bd i hi⟩
            · simp only [frames', List.length_append, List.length_singleton] at hj
              by_cases hlt_j1 : j + 1 < frames.length
              · have hget1 : frames'[j]'(by simp [frames']; omega) = frames[j]'(by omega) :=
                  List.getElem_append_left (by omega)
                have hget2 : frames'[j + 1]'(by simp [frames']; omega) = frames[j + 1]'hlt_j1 :=
                  List.getElem_append_left hlt_j1
                dsimp only; simp only [hget1, hget2]; exact hbase_pres.2.2 j hlt_j1
              · have hjeq : j + 1 = frames.length := by omega
                have hget1 : frames'[j]'(by simp [frames']; omega) = frames[j]'(by omega) :=
                  List.getElem_append_left (by omega)
                have hget2 : frames'[j + 1]'(by simp [frames']; omega) = f_new := by
                  dsimp only [frames']; rw [List.getElem_append_right (by omega)]
                  simp [hjeq]
                dsimp only; simp only [hget1, hget2, Fin.val_cast]
                have hlast_eq : frames.getLast? = some (frames[j]'(by omega)) := by
                  rw [List.getLast?_eq_getElem?]
                  have : frames.length - 1 = j := by omega
                  rw [this, List.getElem?_eq_getElem (by omega)]
                obtain ⟨g1, g2, g3, g4, gord⟩ := hlast _ hlast_eq
                have hf_in : frames[j]'(by omega) ∈ frames := List.getElem_mem (by omega)
                have heq1 : (List.ofFn fun i : Fin frames[j].nCur =>
                      m' (frames[j].sPtr + i.val)) =
                    (List.ofFn fun i : Fin frames[j].nCur => s.mem (frames[j].sPtr + i.val)) :=
                  ofFn_mem_ext fun i hi => hm'_lo _ (by have := (hprev_disj _ hf_in).1; omega)
                have heq2 : (List.ofFn fun i : Fin f_new.nCur => m' (f_new.sPtr + i.val)) =
                    (List.ofFn fun i : Fin st.nCur => s.mem (st.sPtr + i.val)) :=
                  ofFn_mem_ext fun i hi => hm'_lo _ (by dsimp only [f_new] at hi ⊢; omega)
                refine ⟨g1, g2, g3, g4,
                  fun a b ha hb => by simpa only [heq1, heq2] using gord a b ha hb⟩
          have hih := ih ⟨st.sPtr + st.nCur, st.saPtr + st.nCur, n12, numNames, st.depth + 1, 1⟩
            frames' ⟨m', s₂.frontier⟩ rfl hn12_pos (by dsimp only; omega) (by dsimp only; omega)
            (by dsimp only; omega) (by simp [frames', hdep]) (by dsimp only; omega)
            (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
            (by dsimp only; omega)
            (fun f hf => by
              rcases List.mem_append.mp hf with hf1 | hf2
              · dsimp only; have := hprev_disj f hf1; omega
              · rw [List.mem_singleton.mp hf2]; exact ⟨le_rfl, le_rfl⟩)
            (fun h => by simp [frames'] at h)
            (fun f0 hf0 => by
              cases frames with
              | nil =>
                simp only [frames', List.nil_append, List.head?_cons, Option.some.injEq] at hf0
                subst hf0
                obtain ⟨hs0, hsa0, hn0', _⟩ := hhead rfl
                exact ⟨hs0, hsa0, hn0'⟩
              | cons a rest =>
                simp only [frames', List.cons_append, List.head?_cons] at hf0
                exact hhead_cons f0 (by simpa using hf0))
            (fun fl hfl => by
              have hlast_f : frames'.getLast? = some f_new := List.getLast?_concat
              rw [hlast_f, Option.some.injEq] at hfl
              subst hfl
              dsimp only [f_new]
              refine ⟨rfl, rfl, rfl, hnum_le, fun a b ha hb => ?_⟩
              have heqS : (List.ofFn fun i : Fin st.nCur => m' (st.sPtr + i.val)) = S :=
                ofFn_mem_ext fun i hi => hm'_lo _ (by omega)
              have hm'a : m' (st.sPtr + st.nCur + a) = s₂.mem (st.sPtr + st.nCur + a) :=
                hm'_not_base _ (by omega)
              have hm'b : m' (st.sPtr + st.nCur + b) = s₂.mem (st.sPtr + st.nCur + b) :=
                hm'_not_base _ (by omega)
              simp only [List.getElem_ofFn, heqS, hm'a, hm'b]
              exact hs12_ord a ha b hb)
            (fun i hi => by
              dsimp only at hi ⊢; rw [hm'_not_base _ (by omega)]; exact hs12_bd i hi)
            hstack' (hfr_nt.trans (hfr_ss.trans hsfr))
            (fun a ha => by
              have hch : m' a = s.mem a := by
                rcases lt_or_ge a (d.sArena + d.n) with hlt' | hge'
                · exact hm'_lo a (by
                    cases hfr_e : frames with
                    | nil => have := (hhead hfr_e).1; have := (hhead hfr_e).2.2.1; omega
                    | cons f0 rest =>
                      have := hhead_cons f0 (by simp [hfr_e])
                      have := hprev_disj f0 (by simp [hfr_e]); omega)
                · exact (hm'_not_base a (by omega)).trans
                    ((hmod_nt a (by omega)).trans
                      (hmod_ss a (by omega) (by omega) (by omega) (by omega)))
              exact hch.trans (hframe a ha))
          clear_value s₁ s₂ m'
          obtain ⟨frames_end, hws_ih, hv_ih, hmc_ih, hfr_ih, hframe_ih, hdep_ih, hlen_ih,
            hstack_ih, hnil_ih, hhead_ih, hlast_ih, hsa_ih⟩ := hih
          refine ⟨frames_end,
            by rw [whileSafe, ite_eq_left hpos_c, hst_s, hres_s]; exact ⟨hsf_s, hws_ih⟩,
            by rw [hbw_eq]; refine validHistory_bind_step hv_s ?_; rw [hst_s, hres_s]; exact hv_ih,
            by rw [hbw_eq, memoryCost_bind', hst_s, hres_s]
               rw [frameUpCost_append_singleton] at hmc_ih
               dsimp only [f_new] at hmc_ih; rw [hw_unfold]; omega,
            by rw [hbw_eq, clientState_bind, hst_s, hres_s]; exact hfr_ih,
            fun a ha => by rw [hbw_eq, clientState_bind, hst_s, hres_s]; exact hframe_ih a ha,
            by rw [hbw_eq, clientResult_bind, hst_s, hres_s]; exact hdep_ih,
            hlen_ih,
            by rw [hbw_eq, clientState_bind, hst_s, hres_s]; exact hstack_ih,
            fun hnil => by rw [hbw_eq, clientResult_bind, hst_s, hres_s]; exact hnil_ih hnil,
            hhead_ih,
            fun fl hfl => by
              rw [hbw_eq, clientResult_bind, hst_s, hres_s, clientState_bind, hst_s, hres_s]
              exact hlast_ih fl hfl,
            by rw [hbw_eq, clientResult_bind, hst_s, hres_s, clientState_bind, hst_s, hres_s]
               exact hsa_ih⟩

private theorem dc3UpLoop_spec {w : ℕ} (d : DC3Args) {s₀ : Memory.State}
    (hl : DC3Layout d) (hfr : d.stackBuf + 4 * (d.n + 1) ≤ s₀.frontier)
    (hfit_end : Fits w (d.stackBuf + 4 * (d.n + 1))) (hfit_n : Fits w (3 * d.n + 4)) :
    ∀ (fs : List DC3Frame) (cur_sPtr cur_saPtr cur_n : ℕ) (s : Memory.State),
      fs.length ≤ d.n →
      FrameStackValid d fs s →
      (fs = [] → cur_sPtr = d.sArena ∧ cur_saPtr = d.saArena ∧ cur_n = d.n) →
      (∀ f0, fs.head? = some f0 → f0.sPtr = d.sArena ∧ f0.saPtr = d.saArena ∧ f0.nCur = d.n) →
      (∀ fl, fs.getLast? = some fl →
        cur_sPtr = fl.sPtr + fl.nCur ∧
        cur_saPtr = fl.saPtr + fl.nCur ∧
        cur_n = dc3N12 fl.nCur ∧
        let S := List.ofFn fun i : Fin fl.nCur => s.mem (fl.sPtr + i.val)
        let S12 := List.ofFn fun i : Fin cur_n => s.mem (cur_sPtr + i.val)
        ∀ a b (ha : a < cur_n) (hb : b < cur_n),
          (S12[a]'(by simp [S12, ha]) < S12[b]'(by simp [S12, hb]) ↔
            tripleLt (dc3Triple S (dc3From12 fl.nCur a))
              (dc3Triple S (dc3From12 fl.nCur b))) ∧
          (S12[a]'(by simp [S12, ha]) = S12[b]'(by simp [S12, hb]) ↔
            dc3Triple S (dc3From12 fl.nCur a) = dc3Triple S (dc3From12 fl.nCur b))) →
      IsSuffixArray (List.ofFn fun i : Fin cur_n => s.mem (cur_sPtr + i.val))
        (List.ofFn fun i : Fin cur_n => s.mem (cur_saPtr + i.val)) →
      s.frontier = s₀.frontier →
      (∀ a, ¬(d.sArena + d.n ≤ a ∧ a < d.stackBuf + 4 * (d.n + 1)) → s.mem a = s₀.mem a) →
      let prog := iterate dc3UpStep d fs.length fs.length
      let s_end := (Memory.spec 0).clientState s prog
      iterationSafe dc3UpStep DC3UpStepSafe w d fs.length fs.length s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
        memoryCost prog s ≤ frameUpCost fs ∧
        s_end.frontier = s₀.frontier ∧
        (∀ a, ¬(d.sArena + d.n ≤ a ∧ a < d.stackBuf + 4 * (d.n + 1)) →
          s_end.mem a = s₀.mem a) ∧
        IsSuffixArray (List.ofFn fun i : Fin d.n => s_end.mem (d.sArena + i.val))
          (List.ofFn fun i : Fin d.n => s_end.mem (d.saArena + i.val)) := by
  have hfit4 : Fits w 4 := hfit_n.of_le (by omega)
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ := hl
  intro fs
  induction fs using List.reverseRecOn with
  | nil =>
    intro cur_sPtr cur_saPtr cur_n s _ _ hnil _ _ hsa hsfr hframe
    obtain ⟨rfl, rfl, rfl⟩ := hnil rfl
    exact ⟨trivial, validHistory_pure w _ _, by simp [iterate, memoryCost_pure], hsfr,
      hframe, hsa⟩
  | append_singleton fs' fl ih =>
    intro cur_sPtr cur_saPtr cur_n s hlen hstack _ hhead_c hlast_c hsa hsfr hframe
    have hlen_eq : (fs' ++ [fl]).length = fs'.length + 1 := by simp
    have hfl_idx : fs'.length < (fs' ++ [fl]).length := by omega
    have hfl_get : (fs' ++ [fl])[fs'.length]'hfl_idx = fl := by simp
    obtain ⟨hs_m, hsa_m, hn_m, hK_m, hS_bd⟩ := hstack.2.1 fs'.length hfl_idx
    rw [hfl_get] at hs_m hsa_m hn_m hK_m hS_bd
    obtain ⟨hfl_ge3, hfl_nd, hfl_Kd, hfl_slo, hfl_shi, hfl_salo, hfl_sahi⟩ :=
      hstack.1 fl (by simp)
    have hnc0 : dc3N0 fl.nCur ≤ d.n := by rw [dc3N0_val]; omega
    have hnc12 : dc3N12 fl.nCur ≤ d.n := by rw [dc3N12_val, dc3N0_val, dc3N2_val]; omega
    obtain ⟨hcur_s, hcur_sa, hcur_n, hord_cur⟩ := hlast_c fl (by simp)
    let S : List ℕ := List.ofFn fun i : Fin fl.nCur => s.mem (fl.sPtr + i.val)
    let S12 : List ℕ := List.ofFn fun i : Fin cur_n => s.mem (cur_sPtr + i.val)
    have hS_len : S.length = fl.nCur := List.length_ofFn
    have hS_pos : ∀ x ∈ S, 1 ≤ x := fun x hx => by
      obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_ofFn.mp hx; exact (hS_bd i hi).1
    have hS_K : ∀ x ∈ S, x ≤ fl.KCur := fun x hx => by
      obtain ⟨⟨i, hi⟩, rfl⟩ := List.mem_ofFn.mp hx; exact (hS_bd i hi).2
    have hS_mem : Block.HoldsList fl.sPtr S s.mem := fun ⟨i, hi⟩ => by
      simp [Block.read, S]
    have hsa12_perm : (List.ofFn fun r : Fin (dc3N12 fl.nCur) =>
        s.mem (fl.saPtr + fl.nCur + r.val)).Perm (List.range (dc3N12 fl.nCur)) := by
      have h1 := hsa.perm
      rw [List.length_ofFn] at h1
      simpa [hcur_sa, hcur_n] using h1
    have hsa12_sort : (List.ofFn fun r : Fin (dc3N12 fl.nCur) =>
        s.mem (fl.saPtr + fl.nCur + r.val)).Pairwise
        (fun a b => S.drop (dc3From12 fl.nCur a) < S.drop (dc3From12 fl.nCur b)) := by
      have hpw := hsa.sorted
      rw [List.pairwise_iff_getElem] at hpw ⊢
      intro p q hp hq hpq
      rw [List.length_ofFn] at hp hq
      have hp' : p < (List.ofFn fun i : Fin cur_n => s.mem (cur_saPtr + i.val)).length := by
        rw [List.length_ofFn, hcur_n]; exact hp
      have hq' : q < (List.ofFn fun i : Fin cur_n => s.mem (cur_saPtr + i.val)).length := by
        rw [List.length_ofFn, hcur_n]; exact hq
      have hlt_s12 := hpw p q hp' hq' hpq
      simp only [List.getElem_ofFn] at hlt_s12 ⊢
      have hpa : s.mem (fl.saPtr + fl.nCur + p) < dc3N12 fl.nCur :=
        List.mem_range.mp (hsa12_perm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨p, hp⟩, rfl⟩))
      have hqb : s.mem (fl.saPtr + fl.nCur + q) < dc3N12 fl.nCur :=
        List.mem_range.mp (hsa12_perm.mem_iff.mp (List.mem_ofFn.mpr ⟨⟨q, hq⟩, rfl⟩))
      rw [← hcur_sa] at hpa hqb ⊢
      have hred := dc3_reduced_drop_lt_iff (s := S) (s12 := S12) hS_pos
        (by rw [List.length_ofFn, hS_len, hcur_n])
        (fun a b ha hb => by
          have ha' : a < cur_n := by rw [hcur_n, ← hS_len]; exact ha
          have hb' : b < cur_n := by rw [hcur_n, ← hS_len]; exact hb
          have h := hord_cur a b ha' hb'
          simp only [hS_len]; exact h)
        (hS_len.symm ▸ hpa) (hS_len.symm ▸ hqb)
      rw [hS_len] at hred
      exact hred.mp hlt_s12
    obtain ⟨hsf_cb, hv_cb, hmc_cb, hfr_cb, hmod_cb, hsa_cb⟩ :=
      dc3Combine_of_layout hl hfl_slo hfl_shi hfl_salo hfl_sahi hfl_nd hfl_Kd
        hS_len hS_pos hS_K hS_mem hsa12_perm hsa12_sort (by omega) hfit_end hfit_n
    set s_next := (Memory.spec 0).clientState s
      (dc3CombineLevelProg ⟨fl.sPtr, fl.saPtr + fl.nCur, fl.saPtr, d.rkBuf, d.sa0Buf,
        d.idxB, d.keyBuf, d.cntBuf, d.sa12PosBuf, fl.nCur, fl.KCur⟩) with hsn_def
    have hst_u : (Memory.spec 0).clientState s (dc3UpStep (d, fs'.length + 1)) = s_next := by
      unfold dc3UpStep; dsimp only; rw [Nat.add_sub_cancel]
      rw [clientState_bind_read, hs_m, clientState_bind_read, hsa_m,
        clientState_bind_read, hn_m, clientState_bind_read, hK_m,
        clientState_bind, ← hsn_def, clientState_pure]
    have hres_u : (Memory.spec 0).clientResult s (dc3UpStep (d, fs'.length + 1)) =
        fs'.length := by
      unfold dc3UpStep; dsimp only; rw [Nat.add_sub_cancel]
      rw [clientResult_bind_read, hs_m, clientResult_bind_read, hsa_m,
        clientResult_bind_read, hn_m, clientResult_bind_read, hK_m,
        clientResult_bind, ← hsn_def, clientResult_pure]
    have hsf_u : DC3UpStepSafe w (d, fs'.length + 1) s := by
      unfold DC3UpStepSafe; dsimp only; rw [Nat.add_sub_cancel, hs_m, hsa_m, hn_m, hK_m]
      exact ⟨by omega, hfit4, hfit_end.of_le (by omega), hfit_end.of_le (by omega), hsf_cb⟩
    have hv_u : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (dc3UpStep (d, fs'.length + 1))) := by
      unfold dc3UpStep; dsimp only; rw [Nat.add_sub_cancel]
      refine validHistory_read_bind (by omega) ?_; rw [hs_m]
      refine validHistory_read_bind (by omega) ?_; rw [hsa_m]
      refine validHistory_read_bind (by omega) ?_; rw [hn_m]
      refine validHistory_read_bind (by omega) ?_; rw [hK_m]
      refine validHistory_bind_step hv_cb ?_; rw [← hsn_def]; exact validHistory_pure w _ _
    have hmc_u : memoryCost (dc3UpStep (d, fs'.length + 1)) s ≤
        27 * fl.nCur + 3 * fl.KCur + 8 := by
      unfold dc3UpStep; dsimp only; rw [Nat.add_sub_cancel]
      rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hs_m,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hsa_m,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hn_m,
        memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hK_m,
        memoryCost_bind', ← hsn_def, memoryCost_pure]
      omega
    have hsn_unch_s : ∀ a, a < d.saArena → s_next.mem a = s.mem a := fun a ha =>
      hmod_cb a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hsn_unch_stk : ∀ a, d.stackBuf ≤ a → s_next.mem a = s.mem a := fun a ha =>
      hmod_cb a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hstack_pre : FrameStackValid d fs' s_next := by
      have hsub : FrameStackValid d fs' s := by
        refine ⟨fun f hf => hstack.1 f (List.mem_append_left _ hf),
          fun j hj => by
            have hj' : j < (fs' ++ [fl]).length := by omega
            have hg : (fs' ++ [fl])[j]'hj' = fs'[j]'hj := List.getElem_append_left hj
            have := hstack.2.1 j hj'; rwa [hg] at this,
          fun j hj => by
            have hj' : j + 1 < (fs' ++ [fl]).length := by omega
            have hg1 : (fs' ++ [fl])[j]'(by omega) = fs'[j]'(by omega) :=
              List.getElem_append_left (by omega)
            have hg2 : (fs' ++ [fl])[j + 1]'hj' = fs'[j + 1]'hj :=
              List.getElem_append_left hj
            simpa only [hg1, hg2, Fin.val_cast] using hstack.2.2 j hj'⟩
      exact hsub.preserve_mem
        (fun f hf i hi => hsn_unch_s _ (by have := (hsub.1 f hf).2.2.2.2.1; omega))
        (fun j _ k _ => hsn_unch_stk _ (by omega))
    have hSeq_next : (List.ofFn fun i : Fin fl.nCur => s_next.mem (fl.sPtr + i.val)) = S :=
      ofFn_mem_ext fun i hi => hsn_unch_s _ (by omega)
    clear_value s_next
    obtain ⟨hsf_ih, hv_ih, hmc_ih, hfr_ih, hframe_ih, hsa_ih⟩ :=
      ih fl.sPtr fl.saPtr fl.nCur s_next (by omega) hstack_pre
        (fun hnil => by subst hnil; exact hhead_c fl (by simp))
        (fun f0 hf0 => by
          cases fs' with
          | nil => simp at hf0
          | cons a rest => exact hhead_c f0 (by simpa using hf0))
        (fun f_prev hf_prev => by
          have hne : fs' ≠ [] := fun h => by simp [h] at hf_prev
          have hpos_len : 0 < fs'.length := List.length_pos_of_ne_nil hne
          have hj_eq : fs'[fs'.length - 1]'(by omega) = f_prev := by
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hf_prev
            exact Option.some.inj hf_prev
          have hstep := hstack.2.2 (fs'.length - 1) (by omega)
          have hg1 : (fs' ++ [fl])[fs'.length - 1]'(by omega) = f_prev := by
            rw [List.getElem_append_left (by omega), hj_eq]
          have hg2 : (fs' ++ [fl])[fs'.length - 1 + 1]'(by omega) = fl := by
            have : fs'.length - 1 + 1 = fs'.length := by omega
            simp [this]
          dsimp only at hstep; simp only [hg1, hg2, Fin.val_cast] at hstep
          obtain ⟨g1, g2, g3, _, gord⟩ := hstep
          have hf_in : f_prev ∈ fs' ++ [fl] :=
            List.mem_append_left _ (List.mem_of_getLast? hf_prev)
          have heq1 : (List.ofFn fun i : Fin f_prev.nCur => s_next.mem (f_prev.sPtr + i.val)) =
              (List.ofFn fun i : Fin f_prev.nCur => s.mem (f_prev.sPtr + i.val)) :=
            ofFn_mem_ext fun i hi =>
              hsn_unch_s _ (by have := (hstack.1 f_prev hf_in).2.2.2.2.1; omega)
          have heq2 : (List.ofFn fun i : Fin fl.nCur => s_next.mem (fl.sPtr + i.val)) =
              (List.ofFn fun i : Fin fl.nCur => s.mem (fl.sPtr + i.val)) :=
            ofFn_mem_ext fun i hi => hsn_unch_s _ (by omega)
          refine ⟨g1, g2, g3, fun a b ha hb => by simpa only [heq1, heq2] using gord a b ha hb⟩)
        (hSeq_next.symm ▸ hsa_cb)
        (hfr_cb.trans hsfr)
        (fun a ha => by
          have hch : s_next.mem a = s.mem a := by
            rcases lt_or_ge a (d.sArena + d.n) with hlt' | hge'
            · exact hsn_unch_s a (by omega)
            · exact hsn_unch_stk a (by omega)
          exact hch.trans (hframe a ha))
    dsimp only
    rw [hlen_eq, iterate, iterationSafe]
    refine ⟨⟨hsf_u, by rw [hst_u, hres_u]; exact hsf_ih⟩,
      by refine validHistory_bind_step hv_u ?_; rw [hst_u, hres_u]; exact hv_ih,
      by rw [memoryCost_bind', hst_u, hres_u, frameUpCost_append_singleton]; omega,
      by rw [clientState_bind, hst_u, hres_u]; exact hfr_ih,
      fun a ha => by rw [clientState_bind, hst_u, hres_u]; exact hframe_ih a ha,
      by rw [clientState_bind, hst_u, hres_u]; exact hsa_ih⟩

public section

/-- **Complete Linear-Time Specification of Word-RAM DC3 (`dc3Prog`)**:
Given any positive string `R` of length `d.n` stored at `d.sArena[0..d.n)` with entries in
`[1, d.K]` and a monotone non-overlapping `DC3Layout d`, `dc3Prog d` computes `suffixArray R`
into `d.saArena[0..d.n)` in at most `372 * d.n + 12 * d.K + 4` memory operations, preserving
`s₀.frontier` and all memory outside `[d.sArena + d.n, d.stackBuf + 4 * (d.n + 1))`. -/
theorem dc3Prog_spec {w : ℕ} (d : DC3Args) {R : List ℕ} {s₀ : Memory.State}
    (hl : DC3Layout d)
    (hR_len : R.length = d.n) (hR_pos : ∀ x ∈ R, 1 ≤ x) (hR_K : ∀ x ∈ R, x ≤ d.K)
    (hR_mem : Block.HoldsList d.sArena R s₀.mem)
    (hfr : d.stackBuf + 4 * (d.n + 1) ≤ s₀.frontier)
    (hfit_end : Fits w (d.stackBuf + 4 * (d.n + 1)))
    (hfit_n : Fits w (3 * d.n + 4)) :
    let s' := (Memory.spec 0).clientState s₀ (dc3Prog d)
    DC3Safe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (dc3Prog d)) ∧
      memoryCost (dc3Prog d) s₀ ≤ 372 * d.n + 12 * d.K + 4 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.sArena + d.n ≤ a ∧ a < d.stackBuf + 4 * (d.n + 1)) → s'.mem a = s₀.mem a) ∧
      Block.HoldsList d.saArena (suffixArray R) s'.mem := by
  by_cases hn0 : d.n = 0
  · have hR_nil : R = [] := List.eq_nil_of_length_eq_zero (hR_len.trans hn0)
    subst hR_nil
    unfold dc3Prog DC3Safe
    rw [ite_eq_left hn0]
    refine ⟨fun h => absurd hn0 h, validHistory_pure w _ _, by simp [memoryCost_pure],
      rfl, fun _ _ => rfl, ?_⟩
    intro ⟨i, hi⟩
    have : (suffixArray ([] : List ℕ)).length = 0 := (isSuffixArray_suffixArray []).length_eq
    dsimp only at hi; omega
  · have hn_pos : 0 < d.n := Nat.pos_of_ne_zero hn0
    have hfit1 : Fits w 1 := hfit_n.of_le (by omega)
    have hfit_n1 : Fits w (d.n + 1) := hfit_n.of_le (by omega)
    have hwork_le : dc3WorkSize d.n ≤ 4 * d.n := dc3WorkSize_le d.n
    obtain ⟨frames, hws_d, hv_d, hmc_d, hfr_d, hframe_d, hdep_d, hlen_d, hstack_d, hnil_d,
      hhead_d, hlast_d, hsa_d⟩ :=
      dc3DownLoop_spec d hl hfr hfit_end hfit_n (d.n + 1)
        ⟨d.sArena, d.saArena, d.n, d.K, 0, 1⟩ [] s₀ rfl hn_pos le_rfl
        (Nat.lt_succ_self _) (le_max_right _ _) rfl (by dsimp only; omega) le_rfl
        (by dsimp only; omega) le_rfl (by dsimp only; omega)
        (fun _ h => nomatch h) (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (fun _ h => by simp at h)
        (fun _ h => by simp at h)
        (fun i hi => by
          dsimp only at hi ⊢
          have := hR_mem.get i (by omega)
          rw [this]
          exact ⟨hR_pos _ (List.getElem_mem (by omega)), hR_K _ (List.getElem_mem (by omega))⟩)
        ⟨(fun _ h => by cases h), (fun _ h => absurd h (Nat.not_lt_zero _)),
          (fun _ h => absurd h (Nat.not_lt_zero _))⟩
        rfl (fun _ _ => rfl)
    set s₁ := (Memory.spec 0).clientState s₀ (dc3DownLoopProg d) with hs₁_def
    set st₁ := (Memory.spec 0).clientResult s₀ (dc3DownLoopProg d) with hst₁_def
    change st₁.depth = frames.length at hdep_d
    obtain ⟨hsf_u, hv_u, hmc_u, hfr_u, hframe_u, hsa_final⟩ :=
      dc3UpLoop_spec d hl hfr hfit_end hfit_n frames st₁.sPtr st₁.saPtr st₁.nCur s₁
        hlen_d hstack_d hnil_d hhead_d hlast_d hsa_d hfr_d hframe_d
    set s₂ := (Memory.spec 0).clientState s₁ (dc3UpLoopProg (d, st₁.depth)) with hs₂_def
    have hst_all : (Memory.spec 0).clientState s₀ (dc3Prog d) = s₂ := by
      unfold dc3Prog; rw [ite_eq_right hn0, clientState_bind, ← hs₁_def, ← hst₁_def,
        clientState_bind, ← hs₂_def, clientState_pure]
    have hsf_all : DC3Safe w d s₀ := fun _ => by
      dsimp only; rw [← hs₁_def, ← hst₁_def]
      exact ⟨⟨hfit_n1, hfit1, fun _ => hws_d⟩, by unfold DC3UpLoopSafe; dsimp only; rwa [hdep_d]⟩
    have hv_all : (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (dc3Prog d)) := by
      unfold dc3Prog; rw [ite_eq_right hn0]
      refine validHistory_bind_step hv_d ?_
      rw [← hs₁_def, ← hst₁_def]
      refine validHistory_bind_step (by unfold dc3UpLoopProg; dsimp only; rwa [hdep_d]) ?_
      rw [← hs₂_def]; exact validHistory_pure w _ _
    have hmc_all : memoryCost (dc3Prog d) s₀ ≤ 372 * d.n + 12 * d.K + 4 := by
      unfold dc3Prog; rw [ite_eq_right hn0, memoryCost_bind', ← hs₁_def, ← hst₁_def,
        memoryCost_bind', ← hs₂_def, memoryCost_pure]
      have hup_m : memoryCost (dc3UpLoopProg (d, st₁.depth)) s₁ ≤ frameUpCost frames := by
        unfold dc3UpLoopProg; dsimp only; rwa [hdep_d]
      have hdn_m : memoryCost (dc3DownLoopProg d) s₀ + frameUpCost frames ≤
          93 * dc3WorkSize d.n + 12 * d.K + 4 := by simpa [frameUpCost, dc3DownLoopProg] using hmc_d
      omega
    have hR_end : (List.ofFn fun i : Fin d.n => s₂.mem (d.sArena + i.val)) = R := by
      refine List.ext_getElem (by rw [List.length_ofFn, hR_len]) fun i hi _ => ?_
      rw [List.length_ofFn] at hi; simp only [List.getElem_ofFn]
      have hs2_eq : s₂.mem (d.sArena + i) = s₀.mem (d.sArena + i) := by
        rw [hs₂_def]; unfold dc3UpLoopProg; dsimp only; rw [hdep_d]; exact hframe_u _ (by omega)
      rw [hs2_eq]; exact hR_mem.get i (by omega)
    have hsa_eq_final : (List.ofFn fun i : Fin d.n => s₂.mem (d.saArena + i.val)) =
        suffixArray R := by
      have hsa_s2 : IsSuffixArray R (List.ofFn fun i : Fin d.n => s₂.mem (d.saArena + i.val)) := by
        rw [← hR_end, hs₂_def]; unfold dc3UpLoopProg; dsimp only; rwa [hdep_d]
      exact hsa_s2.unique (isSuffixArray_suffixArray R)
    clear_value s₁ s₂
    refine ⟨hsf_all, hv_all, hmc_all,
      by rw [hst_all, hs₂_def]; unfold dc3UpLoopProg; dsimp only; rwa [hdep_d],
      fun a ha => by
        rw [hst_all, hs₂_def]; unfold dc3UpLoopProg; dsimp only; rw [hdep_d]; exact hframe_u a ha,
      fun ⟨i, hi⟩ => by
        rw [hst_all]
        have hi_n : i < d.n := by
          dsimp only at hi; rw [(isSuffixArray_suffixArray R).length_eq, hR_len] at hi; exact hi
        have hget := congrArg (fun l => l[i]?) hsa_eq_final
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi_n),
          List.getElem?_eq_getElem (by dsimp only at hi; exact hi), List.getElem_ofFn] at hget
        exact Option.some.inj hget⟩

end

end Papers.arxiv_2307_01967
