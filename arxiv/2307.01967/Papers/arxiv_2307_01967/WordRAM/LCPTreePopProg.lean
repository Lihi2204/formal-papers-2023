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

public import Papers.arxiv_2307_01967.LCPTree
public import Papers.arxiv_2307_01967.WordRAM.Primitives
public import CslibFrontier.Computability.WordRAM.Realization.While
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# LCP-Interval Tree Pop and Internal-Node Kernels (`lcpPopLoopProg`, `lcpInternalProg`)

Certified Word-RAM kernels (`Realizes .exact`, zero local work) for the inner monotone-stack pop
loop `lcpTreePop` and optional internal-node split `lcpTreePopAndInternal` used by `lcpTreeProg`.

## Main definitions

* `Papers.arxiv_2307_01967.LCPTreeArgs`, `Papers.arxiv_2307_01967.LCPTreeLayout`:
  descriptor and monotone non-overlapping buffer layout for `buildLCPTree`.
* `Papers.arxiv_2307_01967.lcpPopLoopProg`, `Papers.arxiv_2307_01967.lcpInternalProg`:
  `Memory.Prog` kernels for monotone-stack popping and internal-node creation.
* `Papers.arxiv_2307_01967.LCPStateMatches`: memory-state invariant linking `LCPTreeState`
  arrays and stack to the Word-RAM arena.

## Main results

* `Papers.arxiv_2307_01967.lcpPopLoopProg_realizes`,
  `Papers.arxiv_2307_01967.lcpInternalProg_realizes`: `Realizes .exact` with zero local work.
* `Papers.arxiv_2307_01967.lcpPopLoop_spec`, `Papers.arxiv_2307_01967.lcpInternal_spec`:
  exact 1-to-1 correctness and amortized memory-cost certificates.
* `Papers.arxiv_2307_01967.list_reverse_getD_tail`: reversed-stack prefix lookup helper
  shared with `LCPTreeProg`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-- Lookup after `Array.push` via `Array.getD`. -/
theorem array_getD_push {α : Type*} (a : Array α) (x d : α) (u : ℕ) :
    (a.push x).getD u d = if u = a.size then x else a.getD u d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  by_cases hlt : u < a.size
  · have hne : u ≠ a.size := Nat.ne_of_lt hlt
    simp [hlt, hne]
  · by_cases heq : u = a.size
    · subst heq; simp
    · simp [hlt, heq]

/-- Lookup after in-bounds `Array.setIfInBounds` via `Array.getD`. -/
theorem array_getD_setIfInBounds {α : Type*} (a : Array α) (i u : ℕ) (x d : α)
    (hi : i < a.size) :
    (a.setIfInBounds i x).getD u d = if u = i then x else a.getD u d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases heq : u = i
  · subst heq; simp [hi]
  · have hne : i ≠ u := Ne.symm heq
    simp [heq, hne]

/-- Last element of a reversed nonempty list equals its `headD`. -/
theorem list_reverse_getD_last {l : List ℕ} (hne : l ≠ []) :
    l.reverse.getD (l.length - 1) 0 = l.headD 0 := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp [List.getD_eq_getElem?_getD, List.reverse_cons]

/-- Lookup into `(a :: rest).reverse` via `List.getD`. -/
theorem list_reverse_getD_cons {a : ℕ} {rest : List ℕ} {j : ℕ}
    (hj : j < rest.length + 1) :
    (a :: rest).reverse.getD j 0 = if j = rest.length then a else rest.reverse.getD j 0 := by
  rw [List.reverse_cons]
  by_cases hje : j = rest.length
  · subst hje
    simp [List.getD_eq_getElem?_getD]
  · have hlt : j < rest.reverse.length := by rw [List.length_reverse]; omega
    simp only [hje, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

/-- Prefix lookup into `(a :: rest).reverse` for `j < rest.length`. -/
theorem list_reverse_getD_tail {a : ℕ} {rest : List ℕ} {j : ℕ} (hj : j < rest.length) :
    (a :: rest).reverse.getD j 0 = rest.reverse.getD j 0 := by
  rw [list_reverse_getD_cons (by omega), ite_eq_right (by omega)]

/-- Ten-word descriptor for linear-time monotone-stack LCP-interval tree construction. -/
structure LCPTreeArgs where
  /-- Suffix array `sa[0..n)` base address. -/
  saBase : ℕ
  /-- LCP array `lcp[0..n)` base address. -/
  lcpBase : ℕ
  /-- Output `depth[0..2n)` base address. -/
  depthBase : ℕ
  /-- Output `parent[0..2n)` base address. -/
  parentBase : ℕ
  /-- Output `lb[0..2n)` base address. -/
  lbBase : ℕ
  /-- Output `rb[0..2n)` base address. -/
  rbBase : ℕ
  /-- Output `rep[0..2n)` base address. -/
  repBase : ℕ
  /-- Output `leafOfRank[0..n)` base address. -/
  leafBase : ℕ
  /-- Scratch monotone stack `stack[0..2n)` base address. -/
  stackBase : ℕ
  /-- Input string length `n`. -/
  n : ℕ

/-- Faithful ten-word encoding of `LCPTreeArgs`. -/
word_enc_structure encLCPTreeArgs : LCPTreeArgs where
  saBase : wordWords, lcpBase : wordWords, depthBase : wordWords, parentBase : wordWords,
  lbBase : wordWords, rbBase : wordWords, repBase : wordWords, leafBase : wordWords,
  stackBase : wordWords, n : wordWords

/-- Registered `WordEncoding` for `LCPTreeArgs`. -/
instance : WordEncoding LCPTreeArgs := ⟨10, encLCPTreeArgs⟩

/-- Monotone non-overlapping buffer layout for `lcpTreeProg`. -/
structure LCPTreeLayout (d : LCPTreeArgs) : Prop where
  /-- `sa` precedes `lcp`. -/
  h1 : d.saBase + d.n ≤ d.lcpBase
  /-- `lcp` precedes `depth`. -/
  h2 : d.lcpBase + d.n ≤ d.depthBase
  /-- `depth` (size `2n`) precedes `parent`. -/
  h3 : d.depthBase + 2 * d.n ≤ d.parentBase
  /-- `parent` (size `2n`) precedes `lb`. -/
  h4 : d.parentBase + 2 * d.n ≤ d.lbBase
  /-- `lb` (size `2n`) precedes `rb`. -/
  h5 : d.lbBase + 2 * d.n ≤ d.rbBase
  /-- `rb` (size `2n`) precedes `rep`. -/
  h6 : d.rbBase + 2 * d.n ≤ d.repBase
  /-- `rep` (size `2n`) precedes `leafOfRank`. -/
  h7 : d.repBase + 2 * d.n ≤ d.leafBase
  /-- `leafOfRank` (size `n`) precedes `stack`. -/
  h8 : d.leafBase + d.n ≤ d.stackBase

/-- Five-word descriptor for the monotone-stack pop loop. -/
structure LCPPopArgs where
  /-- `depth[0..2n)` base address. -/
  depthBase : ℕ
  /-- `rb[0..2n)` base address. -/
  rbBase : ℕ
  /-- `stack[0..2n)` base address. -/
  stackBase : ℕ
  /-- Current suffix rank `r`. -/
  r : ℕ
  /-- Current LCP threshold `h = lcp[r]`. -/
  h : ℕ

/-- Faithful five-word encoding of `LCPPopArgs`. -/
word_enc_structure encLCPPopArgs : LCPPopArgs where
  depthBase : wordWords, rbBase : wordWords, stackBase : wordWords, r : wordWords, h : wordWords

/-- Registered `WordEncoding` for `LCPPopArgs`. -/
instance : WordEncoding LCPPopArgs := ⟨5, encLCPPopArgs⟩

/-- Three-word mutable state of the monotone-stack pop loop. -/
structure LCPPopState where
  /-- Current stack height. -/
  sp : ℕ
  /-- Most recently popped node index. -/
  lastPop : ℕ
  /-- Continuation flag (`1` while popping, `0` when stopped). -/
  cont : ℕ

/-- Faithful three-word encoding of `LCPPopState`. -/
word_enc_structure encLCPPopState : LCPPopState where
  sp : wordWords, lastPop : wordWords, cont : wordWords

/-- Registered `WordEncoding` for `LCPPopState`. -/
instance : WordEncoding LCPPopState := ⟨3, encLCPPopState⟩

/-- Single step of the monotone-stack pop loop. -/
def lcpPopStep (x : LCPPopArgs × LCPPopState) : Memory.Prog LCPPopState := do
  let d := x.1
  let st := x.2
  if st.sp = 0 then
    let _ ← Memory.read d.depthBase
    pure ⟨0, st.lastPop, 0⟩
  else
    let u ← Memory.read (d.stackBase + (st.sp - 1))
    let du ← Memory.read (d.depthBase + u)
    if d.h < du then
      Memory.write (d.rbBase + u) (d.r - 1)
      pure ⟨st.sp - 1, u, 1⟩
    else
      pure ⟨st.sp, st.lastPop, 0⟩

/-- Safety precondition for `lcpPopStep`. -/
abbrev LCPPopStepSafe (w : ℕ) (x : LCPPopArgs × LCPPopState) (s : Memory.State) : Prop :=
  let d := x.1
  let st := x.2
  let u := s.mem (d.stackBase + (st.sp - 1))
  let du := s.mem (d.depthBase + u)
  Fits w 1 ∧
    (st.sp = 0 → Fits w d.depthBase) ∧
    (st.sp ≠ 0 →
      Fits w (d.stackBase + (st.sp - 1)) ∧ Fits w (d.depthBase + u) ∧
        (d.h < du → 1 ≤ d.r ∧ Fits w (d.rbBase + u)))

/-- Measure-bounded pop loop `boundedWhile` realizing `lcpTreePop`. -/
def lcpPopLoopProg (x : LCPPopArgs × ℕ) : Memory.Prog LCPPopState :=
  boundedWhile (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep x.1 (x.2 + 1) ⟨x.2, 0, 1⟩

/-- Safety precondition for `lcpPopLoopProg`. -/
def LCPPopLoopSafe (w : ℕ) (x : LCPPopArgs × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ Fits w (x.2 + 1) ∧
    ((Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lcpPopLoopProg x)) →
      whileSafe (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep LCPPopStepSafe w
        x.1 (x.2 + 1) ⟨x.2, 0, 1⟩ s)

end

private theorem lcpPopStep_realizes :
    Realizes .exact lcpPopStep (appendWords encLCPPopArgs encLCPPopState) encLCPPopState
      LCPPopStepSafe (fun _ _ => 0) := by
  unfold lcpPopStep
  realize
  all_goals
    rcases h with ⟨h1, h0, hne⟩
    first
    | exact h1
    | exact (hne (by assumption)).1
    | exact (hne (by assumption)).2.1
    | exact ((hne (by assumption)).2.2 (by assumption)).1
    | exact ((hne (by assumption)).2.2 (by assumption)).2
    | omega

private theorem one_le_memoryCost_lcpPopStep (x : LCPPopArgs × LCPPopState) (s : Memory.State) :
    1 ≤ memoryCost (lcpPopStep x) s := by
  unfold lcpPopStep; dsimp only
  split_ifs
  · rw [memoryCost_bind', memoryCost_read]; omega
  · rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `realize` certificate for `lcpPopLoopProg` (`Realizes .exact`, zero local work). -/
theorem lcpPopLoopProg_realizes :
    Realizes .exact lcpPopLoopProg (appendWords encLCPPopArgs wordWords) encLCPPopState
      LCPPopLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact lcpPopLoopProg (appendWords encLCPPopArgs wordWords) encLCPPopState
      LCPPopLoopSafe
      (fun x s => whileWork (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep
        (fun _ _ => 0) x.1 (x.2 + 1) ⟨x.2, 0, 1⟩ s) := by
    unfold lcpPopLoopProg
    realize [lcpPopStep_realizes]
    all_goals
      rcases h with ⟨h1, _, hws⟩
      first
      | exact h1
      | intro hv
        refine whileSafe_imp (safe := LCPPopStepSafe) _ _ (fun _ => Iff.rfl) (fun _ => rfl)
          (fun _ _ _ hs => ?_) (hws hv)
        exact hs
  refine hraw.mono_mul 1 fun x s => ?_
  have hw := whileWork_zero_le (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep
    one_le_memoryCost_lcpPopStep x.1 (x.2 + 1) ⟨x.2, 0, 1⟩ s
  unfold lcpPopLoopProg
  omega

/-- Four-word output handed from `lcpPopLoopProg` into `lcpInternalProg`. -/
structure LCPPopOut where
  /-- Current node count `v`. -/
  v : ℕ
  /-- Current LCP value `h`. -/
  h : ℕ
  /-- Stack height after popping. -/
  sp1 : ℕ
  /-- Last popped node index. -/
  lastPop : ℕ

/-- Faithful four-word encoding of `LCPPopOut`. -/
word_enc_structure encLCPPopOut : LCPPopOut where
  v : wordWords, h : wordWords, sp1 : wordWords, lastPop : wordWords

/-- Registered `WordEncoding` for `LCPPopOut`. -/
instance : WordEncoding LCPPopOut := ⟨4, encLCPPopOut⟩

/-- Three-word state `(v, sp, top)` returned by `lcpInternalProg`. -/
structure LCPMidState where
  /-- Updated node count. -/
  v : ℕ
  /-- Updated stack height. -/
  sp : ℕ
  /-- Current top-of-stack node index. -/
  top : ℕ

/-- Faithful three-word encoding of `LCPMidState`. -/
word_enc_structure encLCPMidState : LCPMidState where
  v : wordWords, sp : wordWords, top : wordWords

/-- Registered `WordEncoding` for `LCPMidState`. -/
instance : WordEncoding LCPMidState := ⟨3, encLCPMidState⟩

/-- Optional internal-node split matching the second half of `lcpTreePopAndInternal`. -/
def lcpInternalProg (x : LCPTreeArgs × LCPPopOut) : Memory.Prog LCPMidState := do
  let d := x.1
  let o := x.2
  let top1 ← Memory.read (d.stackBase + (o.sp1 - 1))
  let dTop1 ← Memory.read (d.depthBase + top1)
  if dTop1 < o.h then
    let lbLast ← Memory.read (d.lbBase + o.lastPop)
    let repLast ← Memory.read (d.repBase + o.lastPop)
    Memory.write (d.depthBase + o.v) o.h
    Memory.write (d.parentBase + o.v) top1
    Memory.write (d.parentBase + o.lastPop) o.v
    Memory.write (d.lbBase + o.v) lbLast
    Memory.write (d.rbBase + o.v) 0
    Memory.write (d.repBase + o.v) repLast
    Memory.write (d.stackBase + o.sp1) o.v
    pure ⟨o.v + 1, o.sp1 + 1, o.v⟩
  else
    pure ⟨o.v, o.sp1, top1⟩

/-- Safety precondition for `lcpInternalProg`. -/
abbrev LCPInternalSafe (w : ℕ) (x : LCPTreeArgs × LCPPopOut) (s : Memory.State) : Prop :=
  let d := x.1
  let o := x.2
  let top1 := s.mem (d.stackBase + (o.sp1 - 1))
  let dTop1 := s.mem (d.depthBase + top1)
  1 ≤ o.sp1 ∧ Fits w 1 ∧ Fits w (d.stackBase + (o.sp1 - 1)) ∧ Fits w (d.depthBase + top1) ∧
    (dTop1 < o.h →
      Fits w (d.lbBase + o.lastPop) ∧ Fits w (d.repBase + o.lastPop) ∧
      Fits w (d.depthBase + o.v) ∧ Fits w (d.parentBase + o.v) ∧
      Fits w (d.parentBase + o.lastPop) ∧ Fits w (d.lbBase + o.v) ∧
      Fits w (d.rbBase + o.v) ∧ Fits w (d.repBase + o.v) ∧
      Fits w (d.stackBase + o.sp1) ∧ Fits w (o.v + 1) ∧ Fits w (o.sp1 + 1))

/-- `realize` certificate for `lcpInternalProg` (`Realizes .exact`, zero local work). -/
theorem lcpInternalProg_realizes :
    Realizes .exact lcpInternalProg (appendWords encLCPTreeArgs encLCPPopOut) encLCPMidState
      LCPInternalSafe (fun _ _ => 0) := by
  unfold lcpInternalProg
  realize
  all_goals
    rcases h with ⟨hsp, _, h2, h3, hlt⟩
    first
    | exact hsp
    | exact h2
    | exact h3
    | exact (hlt (by assumption)).1
    | exact (hlt (by assumption)).2.1
    | exact (hlt (by assumption)).2.2.1
    | exact (hlt (by assumption)).2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.2.2.2.2.1
    | exact (hlt (by assumption)).2.2.2.2.2.2.2.2.2.2

/-- Memory-state invariant matching `LCPTreeState` fields and stack to the Word-RAM buffers. -/
@[expose] def LCPStateMatches (d : LCPTreeArgs) (st : LCPTreeState) (r v sp : ℕ)
    (s : Memory.State) : Prop :=
  st.depth.size = v ∧ st.parent.size = v ∧ st.lb.size = v ∧ st.rb.size = v ∧ st.rep.size = v ∧
  st.leafOfRank.size = d.n ∧ st.stack.length = sp ∧
  1 ≤ v ∧ 1 ≤ sp ∧ sp ≤ v ∧
  st.depth.getD 0 0 = 0 ∧ st.stack.getLast? = some 0 ∧
  (∀ u ∈ st.stack, u < v) ∧
  (∀ u < v, st.lb.getD u 0 ≤ d.n ∧ st.rep.getD u 0 ≤ d.n) ∧
  (∀ u < v, s.mem (d.depthBase + u) = st.depth.getD u 0) ∧
  (∀ u < v, s.mem (d.parentBase + u) = st.parent.getD u 0) ∧
  (∀ u < v, s.mem (d.lbBase + u) = st.lb.getD u 0) ∧
  (∀ u < v, s.mem (d.rbBase + u) = st.rb.getD u 0) ∧
  (∀ u < v, s.mem (d.repBase + u) = st.rep.getD u 0) ∧
  (∀ j < r, s.mem (d.leafBase + j) = st.leafOfRank.getD j 0) ∧
  (∀ j < sp, s.mem (d.stackBase + j) = st.stack.reverse.getD j 0)

/-- Componentwise characterization of `LCPStateMatches`. -/
theorem LCPStateMatches_iff (d : LCPTreeArgs) (st : LCPTreeState) (r v sp : ℕ)
    (s : Memory.State) :
    LCPStateMatches d st r v sp s ↔
      st.depth.size = v ∧ st.parent.size = v ∧ st.lb.size = v ∧ st.rb.size = v ∧
      st.rep.size = v ∧ st.leafOfRank.size = d.n ∧ st.stack.length = sp ∧
      1 ≤ v ∧ 1 ≤ sp ∧ sp ≤ v ∧
      st.depth.getD 0 0 = 0 ∧ st.stack.getLast? = some 0 ∧
      (∀ u ∈ st.stack, u < v) ∧
      (∀ u < v, st.lb.getD u 0 ≤ d.n ∧ st.rep.getD u 0 ≤ d.n) ∧
      (∀ u < v, s.mem (d.depthBase + u) = st.depth.getD u 0) ∧
      (∀ u < v, s.mem (d.parentBase + u) = st.parent.getD u 0) ∧
      (∀ u < v, s.mem (d.lbBase + u) = st.lb.getD u 0) ∧
      (∀ u < v, s.mem (d.rbBase + u) = st.rb.getD u 0) ∧
      (∀ u < v, s.mem (d.repBase + u) = st.rep.getD u 0) ∧
      (∀ j < r, s.mem (d.leafBase + j) = st.leafOfRank.getD j 0) ∧
      (∀ j < sp, s.mem (d.stackBase + j) = st.stack.reverse.getD j 0) := Iff.rfl

/-- Correctness and amortized cost specification for the inner pop loop `lcpPopLoopProg`. -/
theorem lcpPopLoop_spec {w s₀_fr : ℕ} (d : LCPTreeArgs) (hl : LCPTreeLayout d)
    {r h v : ℕ} (hr : r < d.n) (hv : v ≤ 2 * d.n)
    (hfr : d.stackBase + 2 * d.n ≤ s₀_fr)
    (hfit_end : Fits w (d.stackBase + 2 * d.n)) (hfit1 : Fits w 1) :
    ∀ (fuel sp lastPop : ℕ) (stP : LCPTreeState) (s : Memory.State),
      stP.stack.length = sp → sp < fuel → 1 ≤ sp → sp ≤ v → lastPop < v →
      (∀ u ∈ stP.stack, h < stP.depth.getD u 0 → 1 ≤ r) →
      stP.depth.size = v → stP.parent.size = v → stP.lb.size = v → stP.rb.size = v →
      stP.rep.size = v → stP.leafOfRank.size = d.n →
      stP.depth.getD 0 0 = 0 → stP.stack.getLast? = some 0 → (∀ u ∈ stP.stack, u < v) →
      (∀ u < v, s.mem (d.depthBase + u) = stP.depth.getD u 0) →
      (∀ u < v, s.mem (d.rbBase + u) = stP.rb.getD u 0) →
      (∀ j < sp, s.mem (d.stackBase + j) = stP.stack.reverse.getD j 0) →
      s.frontier = s₀_fr →
      let pArgs : LCPPopArgs := ⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩
      let bw := boundedWhile (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep pArgs
        fuel ⟨sp, lastPop, 1⟩
      let s' := (Memory.spec 0).clientState s bw
      let res := (Memory.spec 0).clientResult s bw
      let (stOut, lpOut) := lcpTreePop r h lastPop stP
      whileSafe (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep LCPPopStepSafe w pArgs
        fuel ⟨sp, lastPop, 1⟩ s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s bw) ∧
      memoryCost bw s + 3 * res.sp ≤ 3 * sp + 2 ∧
      s'.frontier = s₀_fr ∧
      (∀ a, ¬(d.rbBase ≤ a ∧ a < d.rbBase + 2 * d.n) → s'.mem a = s.mem a) ∧
      res.sp = stOut.stack.length ∧ res.lastPop = lpOut ∧
      1 ≤ res.sp ∧ res.sp ≤ sp ∧ lpOut < v ∧
      stOut.depth = stP.depth ∧ stOut.parent = stP.parent ∧ stOut.lb = stP.lb ∧
      stOut.rep = stP.rep ∧ stOut.leafOfRank = stP.leafOfRank ∧ stOut.rb.size = v ∧
      stOut.stack.getLast? = some 0 ∧ (∀ u ∈ stOut.stack, u < v) ∧
      (∀ u < v, s'.mem (d.rbBase + u) = stOut.rb.getD u 0) ∧
      (∀ j < res.sp, s'.mem (d.stackBase + j) = stOut.stack.reverse.getD j 0) := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hl
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro sp lastPop stP s hsp hlt hsp1 hspv hlpv hr_pos hsd hsp_s hslb hsrb hsrep hsleaf hd0
      hlast hmem hm_d hm_rb hm_stk hsfr
    have hws_stop : ∀ f st0 s0, st0.cont = 0 →
        whileSafe (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep LCPPopStepSafe w
          ⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩ f st0 s0 := fun f st0 s0 hc0 => by
      cases f <;> simp [whileSafe, hc0]
    have hbw_stop : ∀ f st0, st0.cont = 0 →
        boundedWhile (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep
          ⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩ f st0 = pure st0 := fun f st0 hc0 => by
      cases f <;> simp [boundedWhile, hc0]
    cases hstk : stP.stack with
    | nil => simp [hstk] at hsp; omega
    | cons u rest =>
      have hu_lt : u < v := hmem u (by simp [hstk])
      have hsp_eq : sp = rest.length + 1 := by rw [← hsp, hstk, List.length_cons]
      have hsp_ne : sp ≠ 0 := by omega
      have htop_mem : s.mem (d.stackBase + (sp - 1)) = u := by
        rw [hm_stk (sp - 1) (by omega), hstk]
        have : sp - 1 = rest.length := by omega
        rw [this, list_reverse_getD_cons (by omega)]; simp
      have hdu_mem : s.mem (d.depthBase + u) = stP.depth.getD u 0 := hm_d u hu_lt
      have hbw_eq : boundedWhile (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep
          ⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩ (fuel + 1) ⟨sp, lastPop, 1⟩ =
          lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩) >>= fun st' =>
            boundedWhile (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep
              ⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩ fuel st' := by
        rw [boundedWhile, ite_eq_left Nat.zero_lt_one]
      have hsf_step : LCPPopStepSafe w
          (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩) s := by
        refine ⟨hfit1, fun h0 => absurd h0 hsp_ne, fun _ => ?_⟩
        dsimp only; rw [htop_mem, hdu_mem]
        exact ⟨hfit_end.of_le (by omega), hfit_end.of_le (by omega),
          fun hgt' => ⟨hr_pos u (by rw [hstk]; exact List.mem_cons_self) hgt',
            hfit_end.of_le (by omega)⟩⟩
      by_cases hgt : h < stP.depth.getD u 0
      · have hu_ne0 : u ≠ 0 := fun h0 => by subst h0; omega
        have hrest_last : rest.getLast? = some 0 := by
          cases rest with
          | nil =>
            rw [hstk, List.getLast?_singleton, Option.some.injEq] at hlast
            exact absurd hlast hu_ne0
          | cons b bs =>
            rw [hstk, List.getLast?_cons_cons] at hlast
            exact hlast
        have hrest_ne : rest ≠ [] := fun hnil => by simp [hnil] at hrest_last
        have hrest_pos : 1 ≤ rest.length := List.length_pos_of_ne_nil hrest_ne
        let st1 : LCPTreeState := { stP with rb := stP.rb.setIfInBounds u (r - 1), stack := rest }
        let s1 : Memory.State := ⟨Function.update s.mem (d.rbBase + u) (r - 1), s.frontier⟩
        have hst_step : (Memory.spec 0).clientState s
            (lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩)) = s1 := by
          unfold lcpPopStep; dsimp only
          rw [ite_eq_right hsp_ne, clientState_bind_read, htop_mem, clientState_bind_read,
            hdu_mem, ite_eq_left hgt, clientState_bind_write, clientState_pure]
        have hres_step : (Memory.spec 0).clientResult s
            (lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩)) =
            ⟨sp - 1, u, 1⟩ := by
          unfold lcpPopStep; dsimp only
          rw [ite_eq_right hsp_ne, clientResult_bind_read, htop_mem, clientResult_bind_read,
            hdu_mem, ite_eq_left hgt, clientResult_bind_write, clientResult_pure]
        have hv_step : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩))) := by
          unfold lcpPopStep; dsimp only; rw [ite_eq_right hsp_ne]
          refine validHistory_read_bind (by omega) ?_; rw [htop_mem]
          refine validHistory_read_bind (by omega) ?_; rw [hdu_mem, ite_eq_left hgt]
          exact validHistory_write_bind (by omega) (hfit_end.of_le (by omega))
            (validHistory_pure w _ _)
        have hmc_step : memoryCost
            (lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩)) s ≤ 3 := by
          unfold lcpPopStep; dsimp only; rw [ite_eq_right hsp_ne]
          refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
            memoryCost_ite_le (memoryCost_write_bind_le fun _ _ => le_rfl)
              (by simp [memoryCost_pure])
        have hih := ih (sp - 1) u st1 s1 (by dsimp only [st1]; omega) (by omega) (by omega)
          (by omega) hu_lt
          (fun w hw => hr_pos w (by rw [hstk]; exact List.mem_cons_of_mem _ hw))
          hsd hsp_s hslb (by simp [st1, hsrb]) hsrep hsleaf hd0 hrest_last
          (fun w hw => hmem w (by rw [hstk]; exact List.mem_cons_of_mem _ hw))
          (fun w hw => by
            dsimp only [s1, st1]; rw [Function.update_of_ne (by omega)]; exact hm_d w hw)
          (fun w hw => by
            dsimp only [s1, st1]
            rw [array_getD_setIfInBounds _ _ _ _ _ (by omega)]
            by_cases hwu : w = u
            · subst hwu; simp
            · rw [Function.update_of_ne (by omega), ite_eq_right hwu]; exact hm_rb w hw)
          (fun j hj => by
            dsimp only [s1, st1]
            rw [Function.update_of_ne (by omega), hm_stk j (by omega), hstk]
            exact list_reverse_getD_tail (by omega))
          hsfr
        have hpop_eq : lcpTreePop r h lastPop stP = lcpTreePop r h u st1 := by
          rw [lcpTreePop_of_cons hstk]; simp only [hgt, ↓reduceIte, st1]
        rw [hpop_eq]
        obtain ⟨hws1, hv1, hmc1, hfr1, hmod1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          h13, h14, h15⟩ := hih
        refine ⟨by rw [whileSafe, ite_eq_left Nat.zero_lt_one, hst_step, hres_step]
                   exact ⟨hsf_step, hws1⟩,
          by rw [hbw_eq]; refine validHistory_bind_step hv_step ?_
             rw [hst_step, hres_step]; exact hv1,
          by rw [hbw_eq, memoryCost_bind', clientResult_bind, hst_step, hres_step]; omega,
          by rw [hbw_eq, clientState_bind, hst_step, hres_step]; exact hfr1,
          fun a ha => by
            rw [hbw_eq, clientState_bind, hst_step, hres_step]
            exact (hmod1 a ha).trans (Function.update_of_ne (by omega) _ _),
          by rw [hbw_eq, clientResult_bind, hst_step, hres_step]; exact h1,
          by rw [hbw_eq, clientResult_bind, hst_step, hres_step]; exact h2,
          by rw [hbw_eq, clientResult_bind, hst_step, hres_step]; exact h3,
          by rw [hbw_eq, clientResult_bind, hst_step, hres_step]; omega,
          h5, h6, h7, h8, h9, h10, h11, h12, h13,
          fun w hw => by rw [hbw_eq, clientState_bind, hst_step, hres_step]; exact h14 w hw,
          fun j hj => by
            rw [hbw_eq, clientResult_bind, hst_step, hres_step] at hj
            rw [hbw_eq, clientState_bind, hst_step, hres_step]
            exact h15 j hj⟩
      · have hst_step : (Memory.spec 0).clientState s
            (lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩)) = s := by
          unfold lcpPopStep; dsimp only
          rw [ite_eq_right hsp_ne, clientState_bind_read, htop_mem, clientState_bind_read,
            hdu_mem, ite_eq_right hgt, clientState_pure]
        have hres_step : (Memory.spec 0).clientResult s
            (lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩)) =
            ⟨sp, lastPop, 0⟩ := by
          unfold lcpPopStep; dsimp only
          rw [ite_eq_right hsp_ne, clientResult_bind_read, htop_mem, clientResult_bind_read,
            hdu_mem, ite_eq_right hgt, clientResult_pure]
        have hv_step : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩))) := by
          unfold lcpPopStep; dsimp only; rw [ite_eq_right hsp_ne]
          refine validHistory_read_bind (by omega) ?_; rw [htop_mem]
          refine validHistory_read_bind (by omega) ?_; rw [hdu_mem, ite_eq_right hgt]
          exact validHistory_pure w _ _
        have hmc_step : memoryCost
            (lcpPopStep (⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩, ⟨sp, lastPop, 1⟩)) s ≤ 2 := by
          unfold lcpPopStep; dsimp only; rw [ite_eq_right hsp_ne]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, htop_mem,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdu_mem,
            ite_eq_right hgt, memoryCost_pure]
        have hpop_eq : lcpTreePop r h lastPop stP = (stP, lastPop) := by
          rw [lcpTreePop_of_cons hstk]; simp only [hgt, ↓reduceIte]
        rw [hpop_eq]
        have hst_bw : (Memory.spec 0).clientState s
            (boundedWhile (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep
              ⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩ (fuel + 1) ⟨sp, lastPop, 1⟩) = s := by
          rw [hbw_eq, clientState_bind, hst_step, hres_step, hbw_stop fuel _ rfl, clientState_pure]
        have hres_bw : (Memory.spec 0).clientResult s
            (boundedWhile (fun _ (st : LCPPopState) => 0 < st.cont) lcpPopStep
              ⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩ (fuel + 1) ⟨sp, lastPop, 1⟩) =
            ⟨sp, lastPop, 0⟩ := by
          rw [hbw_eq, clientResult_bind, hst_step, hres_step, hbw_stop fuel _ rfl,
            clientResult_pure]
        refine ⟨by rw [whileSafe, ite_eq_left Nat.zero_lt_one, hst_step, hres_step]
                   exact ⟨hsf_step, hws_stop fuel _ _ rfl⟩,
          by rw [hbw_eq]; refine validHistory_bind_step hv_step ?_
             rw [hst_step, hres_step, hbw_stop fuel _ rfl]; exact validHistory_pure w _ _,
          by rw [hres_bw, hbw_eq, memoryCost_bind', hst_step, hres_step, hbw_stop fuel _ rfl,
               memoryCost_pure]; dsimp only; omega,
          by rw [hst_bw]; exact hsfr,
          fun _ _ => by rw [hst_bw],
          by rw [hres_bw]; exact hsp.symm, by rw [hres_bw],
          by rw [hres_bw]; exact hsp1, by rw [hres_bw], hlpv,
          rfl, rfl, rfl, rfl, rfl, hsrb, hlast, hmem,
          fun w hw => by rw [hst_bw]; exact hm_rb w hw,
          fun j hj => by rw [hres_bw] at hj; rw [hst_bw]; exact hm_stk j hj⟩

/-- Specialized `lcpPopLoopProg` specification returning `LCPPopLoopSafe` and `lcpPopLoopProg`
directly (with fuel `sp + 1` and initial `lastPop = 0`). -/
theorem lcpPopLoopProg_spec {w s₀_fr : ℕ} (d : LCPTreeArgs) (hl : LCPTreeLayout d)
    {r h v sp : ℕ} {stP : LCPTreeState} {s : Memory.State}
    (hr : r < d.n) (hv : v ≤ 2 * d.n)
    (hfr : d.stackBase + 2 * d.n ≤ s₀_fr)
    (hfit_end : Fits w (d.stackBase + 2 * d.n)) (hfit1 : Fits w 1) (hfit_sp1 : Fits w (sp + 1))
    (hsp : stP.stack.length = sp) (hsp1 : 1 ≤ sp) (hspv : sp ≤ v) (hv_pos : 0 < v)
    (hr_pop : ∀ u ∈ stP.stack, h < stP.depth.getD u 0 → 1 ≤ r)
    (hsd : stP.depth.size = v) (hsp_s : stP.parent.size = v) (hslb : stP.lb.size = v)
    (hsrb : stP.rb.size = v) (hsrep : stP.rep.size = v) (hsleaf : stP.leafOfRank.size = d.n)
    (hd0 : stP.depth.getD 0 0 = 0) (hlast : stP.stack.getLast? = some 0)
    (hmem : ∀ u ∈ stP.stack, u < v)
    (hm_d : ∀ u < v, s.mem (d.depthBase + u) = stP.depth.getD u 0)
    (hm_rb : ∀ u < v, s.mem (d.rbBase + u) = stP.rb.getD u 0)
    (hm_stk : ∀ j < sp, s.mem (d.stackBase + j) = stP.stack.reverse.getD j 0)
    (hsfr : s.frontier = s₀_fr) :
    let pArgs : LCPPopArgs := ⟨d.depthBase, d.rbBase, d.stackBase, r, h⟩
    let prog := lcpPopLoopProg (pArgs, sp)
    let s' := (Memory.spec 0).clientState s prog
    let res := (Memory.spec 0).clientResult s prog
    let stOut := (lcpTreePop r h 0 stP).1
    let lpOut := (lcpTreePop r h 0 stP).2
    LCPPopLoopSafe w (pArgs, sp) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s + 3 * res.sp ≤ 3 * sp + 2 ∧
      s'.frontier = s₀_fr ∧
      (∀ a, ¬(d.rbBase ≤ a ∧ a < d.rbBase + 2 * d.n) → s'.mem a = s.mem a) ∧
      res.sp = stOut.stack.length ∧ res.lastPop = lpOut ∧
      1 ≤ res.sp ∧ res.sp ≤ sp ∧ lpOut < v ∧
      stOut.depth = stP.depth ∧ stOut.parent = stP.parent ∧ stOut.lb = stP.lb ∧
      stOut.rep = stP.rep ∧ stOut.leafOfRank = stP.leafOfRank ∧ stOut.rb.size = v ∧
      stOut.stack.getLast? = some 0 ∧ (∀ u ∈ stOut.stack, u < v) ∧
      (∀ u < v, s'.mem (d.rbBase + u) = stOut.rb.getD u 0) ∧
      (∀ j < res.sp, s'.mem (d.stackBase + j) = stOut.stack.reverse.getD j 0) := by
  have h := lcpPopLoop_spec d hl hr hv hfr hfit_end hfit1 (sp + 1) sp 0 stP s
    hsp (Nat.lt_succ_self _) hsp1 hspv hv_pos hr_pop hsd hsp_s hslb hsrb hsrep hsleaf
    hd0 hlast hmem hm_d hm_rb hm_stk hsfr
  exact ⟨⟨hfit1, hfit_sp1, fun _ => h.1⟩, h.2⟩

end

private theorem lcpInternal_safe_valid_cost {w s₀_fr : ℕ} (d : LCPTreeArgs) (hl : LCPTreeLayout d)
    {r v h sp1 lp : ℕ} {st1 : LCPTreeState} {s₁ : Memory.State}
    (hr_lt : r < d.n) (hh_le : h ≤ d.n) (hv_le2n : v ≤ 2 * d.n) (hlp_lt : lp < v)
    (hfr : d.stackBase + 2 * d.n ≤ s₀_fr) (hs₁_fr : s₁.frontier = s₀_fr)
    (hfit_end : Fits w (d.stackBase + 2 * d.n)) (hfit_n : Fits w (2 * d.n + 1))
    (hmat1 : LCPStateMatches d st1 r v sp1 s₁)
    (hv_step_bound : (if st1.depth.getD (st1.stack.headD 0) 0 < h then v + 1 else v) + 1 ≤
      2 * (r + 1)) :
    let iArgs : LCPTreeArgs × LCPPopOut := (d, ⟨v, h, sp1, lp⟩)
    LCPInternalSafe w iArgs s₁ ∧
      (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (lcpInternalProg iArgs)) ∧
      memoryCost (lcpInternalProg iArgs) s₁ ≤ 11 := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hl
  have hfit1 : Fits w 1 := hfit_n.of_le (by omega)
  have hfe : ∀ m ≤ d.stackBase + 2 * d.n, Fits w m := fun _ hm => hfit_end.of_le hm
  have hfn : ∀ m ≤ 2 * d.n + 1, Fits w m := fun _ hm => hfit_n.of_le hm
  obtain ⟨_, _, _, _, _, _, hsp_len, _, hsp1_ge, hspv, _, hlast, hmem, hbd,
    hm_d, _, hm_lb, _, hm_rep, _, hm_stk⟩ := hmat1
  have hst1_ne : st1.stack ≠ [] := fun hnil => by simp [hnil] at hlast
  set top1 := st1.stack.headD 0
  have htop1_eq : s₁.mem (d.stackBase + (sp1 - 1)) = top1 := by
    rw [hm_stk (sp1 - 1) (by omega), ← hsp_len]
    exact list_reverse_getD_last hst1_ne
  have htop1_mem : top1 ∈ st1.stack := by
    cases hsq : st1.stack with
    | nil => exact absurd hsq hst1_ne
    | cons a rest => simp [top1, hsq]
  have htop1_lt : top1 < v := hmem top1 htop1_mem
  have hdTop1_eq : s₁.mem (d.depthBase + top1) = st1.depth.getD top1 0 := hm_d top1 htop1_lt
  let iArgs : LCPTreeArgs × LCPPopOut := (d, ⟨v, h, sp1, lp⟩)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [LCPInternalSafe, iArgs]
    rw [htop1_eq, hdTop1_eq]
    refine ⟨hsp1_ge, hfit1, hfe _ (by omega), hfe _ (by omega), fun hlt => ?_⟩
    have hv_lt2n : v < 2 * d.n := by
      have := hv_step_bound; simp only [hlt, ↓reduceIte] at this; omega
    exact ⟨hfe _ (by omega), hfe _ (by omega), hfe _ (by omega), hfe _ (by omega),
      hfe _ (by omega), hfe _ (by omega), hfe _ (by omega), hfe _ (by omega),
      hfe _ (by omega), hfn _ (by omega), hfn _ (by omega)⟩
  · unfold lcpInternalProg; dsimp only [iArgs]
    refine validHistory_read_bind (by omega) ?_; rw [htop1_eq]
    refine validHistory_read_bind (by omega) ?_; rw [hdTop1_eq]
    refine validHistory_ite (fun hlt => ?_) (fun _ => validHistory_pure w _ _)
    have hv_lt2n : v < 2 * d.n := by
      have := hv_step_bound; simp only [hlt, ↓reduceIte] at this; omega
    have ⟨hlb_lp, hrep_lp⟩ := hbd lp hlp_lt
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_read_bind (by omega) ?_
    rw [hm_lb lp hlp_lt, hm_rep lp hlp_lt]
    refine validHistory_write_bind (by omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfn _ (by omega)) ?_
    exact validHistory_pure w _ _
  · unfold lcpInternalProg; dsimp only [iArgs]
    refine memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
      memoryCost_ite_le
        (memoryCost_read_bind_le fun _ _ => memoryCost_read_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
          memoryCost_write_bind_le fun _ _ => le_rfl)
        (by simp [memoryCost_pure])

private theorem lcpInternal_upd7_props (d : LCPTreeArgs) (hl : LCPTreeLayout d)
    {v sp1 lp h top1 lbVal repVal : ℕ} (hv_lt2n : v < 2 * d.n) (hlp_lt : lp < v) (hspv : sp1 ≤ v)
    (mem : ℕ → ℕ) :
    let m2 : ℕ → ℕ :=
      Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update mem (d.depthBase + v) h)
          (d.parentBase + v) top1) (d.parentBase + lp) v)
          (d.lbBase + v) lbVal) (d.rbBase + v) 0)
          (d.repBase + v) repVal) (d.stackBase + sp1) v
    (∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → m2 a = mem a) ∧
    (∀ u < v + 1, m2 (d.depthBase + u) = if u = v then h else mem (d.depthBase + u)) ∧
    (∀ u < v + 1, m2 (d.parentBase + u) =
      if u = lp then v else if u = v then top1 else mem (d.parentBase + u)) ∧
    (∀ u < v + 1, m2 (d.lbBase + u) = if u = v then lbVal else mem (d.lbBase + u)) ∧
    (∀ u < v + 1, m2 (d.rbBase + u) = if u = v then 0 else mem (d.rbBase + u)) ∧
    (∀ u < v + 1, m2 (d.repBase + u) = if u = v then repVal else mem (d.repBase + u)) ∧
    (∀ j < d.n, m2 (d.leafBase + j) = mem (d.leafBase + j)) ∧
    (∀ j < sp1 + 1, m2 (d.stackBase + j) = if j = sp1 then v else mem (d.stackBase + j)) := by
  have ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hl
  intro m2
  have hne : ∀ a, a ≠ d.depthBase + v → a ≠ d.parentBase + v → a ≠ d.parentBase + lp →
      a ≠ d.lbBase + v → a ≠ d.rbBase + v → a ≠ d.repBase + v → a ≠ d.stackBase + sp1 →
      m2 a = mem a := fun a h1 h2 h3 h4 h5 h6 h7 => by
    dsimp only [m2]
    rw [Function.update_of_ne h7, Function.update_of_ne h6, Function.update_of_ne h5,
      Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1]
  refine ⟨fun a ha =>
      hne a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m2]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases hulp : u = lp
      · subst hulp; simp only [↓reduceIte, m2]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right hulp]
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte, m2]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_self]
        · simp only [ite_eq_right huv]
          exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m2]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m2]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun u hu => by
      by_cases huv : u = v
      · subst huv; simp only [↓reduceIte, m2]
        rw [Function.update_of_ne (by omega), Function.update_self]
      · simp only [ite_eq_right huv]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun j hj =>
      hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    fun j hj => by
      by_cases hjs : j = sp1
      · subst hjs; simp only [↓reduceIte, m2]; exact Function.update_self _ _ _
      · simp only [ite_eq_right hjs]
        exact hne _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩

public section

/-- Standalone correctness and `≤ 11` memory-cost specification for `lcpInternalProg`. -/
theorem lcpInternal_spec {w s₀_fr : ℕ} (d : LCPTreeArgs) (hl : LCPTreeLayout d)
    {r v h sp1 lp : ℕ} {st1 st2 : LCPTreeState} {s₁ : Memory.State}
    (hr_lt : r < d.n) (hh_le : h ≤ d.n) (hv_le2n : v ≤ 2 * d.n) (hlp_lt : lp < v)
    (hfr : d.stackBase + 2 * d.n ≤ s₀_fr) (hs₁_fr : s₁.frontier = s₀_fr)
    (hfit_end : Fits w (d.stackBase + 2 * d.n)) (hfit_n : Fits w (2 * d.n + 1))
    (hmat1 : LCPStateMatches d st1 r v sp1 s₁)
    (hv_step_bound : (if st1.depth.getD (st1.stack.headD 0) 0 < h then v + 1 else v) + 1 ≤
      2 * (r + 1))
    (hst2_eq : st2 =
      if st1.depth.getD (st1.stack.headD 0) 0 < h then
        { depth := st1.depth.push h
          parent := (st1.parent.push (st1.stack.headD 0)).setIfInBounds lp v
          lb := st1.lb.push (st1.lb.getD lp 0)
          rb := st1.rb.push 0
          rep := st1.rep.push (st1.rep.getD lp 0)
          leafOfRank := st1.leafOfRank
          stack := v :: st1.stack }
      else st1) :
    let iArgs : LCPTreeArgs × LCPPopOut := (d, ⟨v, h, sp1, lp⟩)
    let s₂ := (Memory.spec 0).clientState s₁ (lcpInternalProg iArgs)
    let mid := (Memory.spec 0).clientResult s₁ (lcpInternalProg iArgs)
    LCPInternalSafe w iArgs s₁ ∧
      (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (lcpInternalProg iArgs)) ∧
      memoryCost (lcpInternalProg iArgs) s₁ ≤ 11 ∧
      s₂.frontier = s₀_fr ∧
      (∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → s₂.mem a = s₁.mem a) ∧
      mid.v + 1 ≤ 2 * (r + 1) ∧ mid.sp ≤ mid.v ∧ mid.sp ≤ sp1 + 1 ∧
      mid.top = st2.stack.headD 0 ∧ mid.top < mid.v ∧
      LCPStateMatches d st2 r mid.v mid.sp s₂ := by
  obtain ⟨hsf_int, hv_int, hmc_int⟩ :=
    lcpInternal_safe_valid_cost d hl hr_lt hh_le hv_le2n hlp_lt hfr hs₁_fr hfit_end hfit_n hmat1
      hv_step_bound
  refine ⟨hsf_int, hv_int, hmc_int, ?_⟩
  clear hsf_int hv_int hmc_int hfr hfit_end hfit_n hh_le
  obtain ⟨hsd, hsp_s, hslb, hsrb, hsrep, hsleaf, hsp_len, hv1, hsp1_ge, hspv, hd0, hlast, hmem, hbd,
    hm_d, hm_p, hm_lb, hm_rb, hm_rep, hm_leaf, hm_stk⟩ := hmat1
  have hst1_ne : st1.stack ≠ [] := fun hnil => by simp [hnil] at hlast
  set top1 := st1.stack.headD 0
  have htop1_eq : s₁.mem (d.stackBase + (sp1 - 1)) = top1 := by
    rw [hm_stk (sp1 - 1) (by omega), ← hsp_len]
    exact list_reverse_getD_last hst1_ne
  have htop1_mem : top1 ∈ st1.stack := by
    cases hsq : st1.stack with
    | nil => exact absurd hsq hst1_ne
    | cons a rest => simp [top1, hsq]
  have htop1_lt : top1 < v := hmem top1 htop1_mem
  have hdTop1_eq : s₁.mem (d.depthBase + top1) = st1.depth.getD top1 0 := hm_d top1 htop1_lt
  let iArgs : LCPTreeArgs × LCPPopOut := (d, ⟨v, h, sp1, lp⟩)
  by_cases hlt : st1.depth.getD top1 0 < h
  · have hv_lt2n : v < 2 * d.n := by
      have := hv_step_bound; simp only [hlt, ↓reduceIte] at this; omega
    let m2 : ℕ → ℕ :=
      Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update s₁.mem (d.depthBase + v) h)
          (d.parentBase + v) top1) (d.parentBase + lp) v)
          (d.lbBase + v) (st1.lb.getD lp 0)) (d.rbBase + v) 0)
          (d.repBase + v) (st1.rep.getD lp 0)) (d.stackBase + sp1) v
    have hst2_s : (Memory.spec 0).clientState s₁ (lcpInternalProg iArgs) = ⟨m2, s₁.frontier⟩ := by
      unfold lcpInternalProg; dsimp only [iArgs]
      rw [clientState_bind_read, htop1_eq, clientState_bind_read, hdTop1_eq, ite_eq_left hlt,
        clientState_bind_read, hm_lb lp hlp_lt, clientState_bind_read, hm_rep lp hlp_lt,
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_bind_write, clientState_pure]
    have hmid_eq : (Memory.spec 0).clientResult s₁ (lcpInternalProg iArgs) =
        ⟨v + 1, sp1 + 1, v⟩ := by
      unfold lcpInternalProg; dsimp only [iArgs]
      rw [clientResult_bind_read, htop1_eq, clientResult_bind_read, hdTop1_eq, ite_eq_left hlt,
        clientResult_bind_read, hm_lb lp hlp_lt, clientResult_bind_read, hm_rep lp hlp_lt,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_bind_write, clientResult_pure]
    obtain ⟨hm2_out, hm2_d, hm2_p, hm2_lb, hm2_rb, hm2_rep, hm2_lf, hm2_stk⟩ :=
      lcpInternal_upd7_props d hl hv_lt2n hlp_lt hspv s₁.mem
        (h := h) (top1 := top1) (lbVal := st1.lb.getD lp 0) (repVal := st1.rep.getD lp 0)
    change ∀ a, ¬(d.depthBase ≤ a ∧ a < d.stackBase + 2 * d.n) → m2 a = s₁.mem a at hm2_out
    change ∀ u < v + 1, m2 (d.depthBase + u) = if u = v then h else s₁.mem (d.depthBase + u)
      at hm2_d
    change ∀ u < v + 1, m2 (d.parentBase + u) =
      if u = lp then v else if u = v then top1 else s₁.mem (d.parentBase + u) at hm2_p
    change ∀ u < v + 1, m2 (d.lbBase + u) =
      if u = v then st1.lb.getD lp 0 else s₁.mem (d.lbBase + u) at hm2_lb
    change ∀ u < v + 1, m2 (d.rbBase + u) = if u = v then 0 else s₁.mem (d.rbBase + u) at hm2_rb
    change ∀ u < v + 1, m2 (d.repBase + u) =
      if u = v then st1.rep.getD lp 0 else s₁.mem (d.repBase + u) at hm2_rep
    change ∀ j < d.n, m2 (d.leafBase + j) = s₁.mem (d.leafBase + j) at hm2_lf
    change ∀ j < sp1 + 1, m2 (d.stackBase + j) =
      if j = sp1 then v else s₁.mem (d.stackBase + j) at hm2_stk
    clear_value m2
    rw [hst2_s, hmid_eq, hst2_eq, ite_eq_left hlt]; dsimp only [LCPStateMatches]
    clear hst2_s hmid_eq hst2_eq iArgs hl hv_lt2n
    refine ⟨hs₁_fr, hm2_out,
      by have := hv_step_bound; simp only [hlt, ↓reduceIte] at this; exact this,
      Nat.add_le_add_right hspv 1, le_rfl, rfl, Nat.lt_succ_self _,
      by simp [hsd], by simp [hsp_s], by simp [hslb], by simp [hsrb], by simp [hsrep], hsleaf,
      by rw [List.length_cons, hsp_len], Nat.le_succ_of_le hv1, Nat.le_succ_of_le hsp1_ge,
      Nat.add_le_add_right hspv 1,
      by rw [array_getD_push, ite_eq_right (by omega), hd0],
      by rw [List.getLast?_cons, hlast]; rfl,
      fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hmem1
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (hmem u hmem1),
      fun u hu => by
        rw [array_getD_push, hslb, array_getD_push, hsrep]
        by_cases huv : u = v
        · subst huv; simp only [↓reduceIte]; exact hbd lp hlp_lt
        · simp only [ite_eq_right huv]; exact hbd u (by omega),
      fun u hu => by
        rw [hm2_d u hu, array_getD_push, hsd]
        by_cases huv : u = v
        · simp [huv]
        · simp only [ite_eq_right huv]; exact hm_d u (by omega),
      fun u hu => by
        rw [hm2_p u hu, array_getD_setIfInBounds _ _ _ _ _ (by simp [hsp_s]; omega),
          array_getD_push, hsp_s]
        by_cases hulp : u = lp
        · simp [hulp]
        · simp only [ite_eq_right hulp]
          by_cases huv : u = v
          · simp [huv]
          · simp only [ite_eq_right huv]; exact hm_p u (by omega),
      fun u hu => by
        rw [hm2_lb u hu, array_getD_push, hslb]
        by_cases huv : u = v
        · simp [huv]
        · simp only [ite_eq_right huv]; exact hm_lb u (by omega),
      fun u hu => by
        rw [hm2_rb u hu, array_getD_push, hsrb]
        by_cases huv : u = v
        · simp [huv]
        · simp only [ite_eq_right huv]; exact hm_rb u (by omega),
      fun u hu => by
        rw [hm2_rep u hu, array_getD_push, hsrep]
        by_cases huv : u = v
        · simp [huv]
        · simp only [ite_eq_right huv]; exact hm_rep u (by omega),
      fun j hj => (hm2_lf j (by omega)).trans (hm_leaf j hj),
      fun j hj => by
        rw [hm2_stk j hj, list_reverse_getD_cons (by rw [hsp_len]; exact hj), hsp_len]
        by_cases hj' : j = sp1
        · simp [hj']
        · simp only [ite_eq_right hj']; exact hm_stk j (by omega)⟩
  · have hst2_s : (Memory.spec 0).clientState s₁ (lcpInternalProg iArgs) = s₁ := by
      unfold lcpInternalProg; dsimp only [iArgs]
      rw [clientState_bind_read, htop1_eq, clientState_bind_read, hdTop1_eq, ite_eq_right hlt,
        clientState_pure]
    have hmid_eq : (Memory.spec 0).clientResult s₁ (lcpInternalProg iArgs) = ⟨v, sp1, top1⟩ := by
      unfold lcpInternalProg; dsimp only [iArgs]
      rw [clientResult_bind_read, htop1_eq, clientResult_bind_read, hdTop1_eq, ite_eq_right hlt,
        clientResult_pure]
    rw [hst2_s, hmid_eq, hst2_eq, ite_eq_right hlt]
    exact ⟨hs₁_fr, fun _ _ => rfl,
      by have := hv_step_bound; simp only [hlt, ↓reduceIte] at this; exact this,
      hspv, Nat.le_succ _, rfl, htop1_lt,
      hsd, hsp_s, hslb, hsrb, hsrep, hsleaf, hsp_len, hv1, hsp1_ge, hspv, hd0, hlast, hmem, hbd,
      hm_d, hm_p, hm_lb, hm_rb, hm_rep, hm_leaf, hm_stk⟩

end

end Papers.arxiv_2307_01967
