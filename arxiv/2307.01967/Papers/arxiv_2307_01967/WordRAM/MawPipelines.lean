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

public import Papers.arxiv_2307_01967.WordRAM.TwoStringFilterProg
public import Papers.arxiv_2307_01967.WordRAM.TwoStringEmitProg
public import Papers.arxiv_2307_01967.WordRAM.MawDecodeBridge
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# Shared Word-RAM Reachability Masking and `B = 1^k` (`allOnes`) MAW Pipeline

Provides the reusable Word-RAM building blocks shared between the two-string algorithms
(Lemmas 1–2, Theorem 2, Corollary 1) and the valid general-`k` Theorem 3 algorithms:
1. `maskByReachProg`: `O(V)` pass zeroing `cls[v]` for all unreachable vertices `v`.
2. `MawScratchArgs`, `MawScratchDisjoint`, and `MawDawgState`: shared scratch layout and read-only
   DAWG-in-memory invariant preserved across repeated pipeline invocations.
3. `runB11Pipeline`: `O(V + E + |MAW|)` pipeline (2 `filterEdgesProg` passes + `gapEmitProg` +
   `emitDiffLoopProg`) emitting the exact duplicate-free set
   `{w ∈ mawFamily S (fun _ => true) | ∀ c ∈ w, c < σ}`.

## Main definitions

* `Papers.arxiv_2307_01967.MaskByReachArgs`, `Papers.arxiv_2307_01967.maskByReachProg`.
* `Papers.arxiv_2307_01967.MawScratchArgs`, `Papers.arxiv_2307_01967.mawScratchSize`,
  `Papers.arxiv_2307_01967.MawScratchDisjoint`, `Papers.arxiv_2307_01967.MawDawgState`.
* `Papers.arxiv_2307_01967.runB11Pipeline`.

## Main results

* `maskByReachProg_realizes`, `maskByReachProg_spec`.
* `runB11Pipeline_realizes`, `runB11Pipeline_spec`.
* `not_mem_interval_of_disj`, `add_lt_of_add_le`: interval-disjointness helpers shared with
  `MawPipelineB10` and `GeneralKMaskProg`.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Part 1: Reachability masking (`maskByReachProg`) -/

public section

/-- Three-word descriptor for `maskByReachProg`: zeroes `clsBase[v]` wherever `reachBase[v] = 0`. -/
structure MaskByReachArgs where
  /-- Base address of reachability flags `reach[0..V)`. -/
  reachBase : ℕ
  /-- Base address of 2-bit node class array `cls[0..V)`. -/
  clsBase : ℕ
  /-- Number of DAWG vertices `V`. -/
  V : ℕ

/-- Faithful three-word encoding of `MaskByReachArgs`. -/
word_enc_structure encMaskByReachArgs : MaskByReachArgs where
  reachBase : wordWords, clsBase : wordWords, V : wordWords

/-- Registered `WordEncoding` for `MaskByReachArgs`. -/
instance : WordEncoding MaskByReachArgs := ⟨3, encMaskByReachArgs⟩

end

private def maskByReachStep (x : MaskByReachArgs × ℕ) : Memory.Prog ℕ := do
  let d := x.1
  let v := x.2
  let r ← Memory.read (d.reachBase + v)
  if r = 0 then
    Memory.write (d.clsBase + v) 0
    pure (v + 1)
  else
    pure (v + 1)

private abbrev MaskByReachStepSafe (w : ℕ) (x : MaskByReachArgs × ℕ) (_ : Memory.State) : Prop :=
  Fits w (x.1.reachBase + x.2) ∧ Fits w (x.1.clsBase + x.2) ∧ Fits w (x.2 + 1)

private theorem maskByReachStep_realizes :
    Realizes .exact maskByReachStep (appendWords encMaskByReachArgs wordWords) wordWords
      MaskByReachStepSafe (fun _ _ => 0) := by
  unfold maskByReachStep
  realize
  all_goals
    rcases h with ⟨h1, h2, h3⟩
    first | exact h1 | exact h2 | exact h3

private theorem one_le_memoryCost_maskByReachStep (x : MaskByReachArgs × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (maskByReachStep x) s := by
  unfold maskByReachStep; rw [memoryCost_bind', memoryCost_read]; omega

public section

/-- `O(V)` in-place pass zeroing `clsBase[v]` whenever `reachBase[v] = 0`. -/
def maskByReachProg (d : MaskByReachArgs) : Memory.Prog ℕ :=
  iterate maskByReachStep d d.V 0

/-- Safety precondition for `maskByReachProg`. -/
def MaskByReachSafe (w : ℕ) (d : MaskByReachArgs) (s : Memory.State) : Prop :=
  iterationSafe maskByReachStep MaskByReachStepSafe w d d.V 0 s

/-- `realize` certificate for `maskByReachProg` (`Realizes .exact`, zero local work). -/
theorem maskByReachProg_realizes :
    Realizes .exact maskByReachProg encMaskByReachArgs wordWords MaskByReachSafe
      (fun _ _ => 0) := by
  have hraw : Realizes .exact maskByReachProg encMaskByReachArgs wordWords MaskByReachSafe
      (fun d s => iterationWork maskByReachStep (fun _ _ => 0) d d.V 0 s) := by
    unfold maskByReachProg
    realize [maskByReachStep_realizes]
    exact h
  refine hraw.mono_mul 1 fun d s => ?_
  have hw := iterationWork_zero_le maskByReachStep one_le_memoryCost_maskByReachStep d d.V 0 s
  unfold maskByReachProg; omega

/-- Complete specification of `maskByReachProg`: runs in `≤ 2 * V` ops, preserves `frontier` and
every address outside `[clsBase, clsBase + V)`, zeroes `clsBase[v]` when `reachBase[v] = 0`, and
preserves `clsBase[v]` when `reachBase[v] ≠ 0`. -/
theorem maskByReachProg_spec {w : ℕ} (d : MaskByReachArgs) {s₀ : Memory.State}
    (hdisj : d.reachBase + d.V ≤ d.clsBase ∨ d.clsBase + d.V ≤ d.reachBase)
    (hfr_r : d.reachBase + d.V ≤ s₀.frontier) (hfr_c : d.clsBase + d.V ≤ s₀.frontier)
    (hfit_r : Fits w (d.reachBase + d.V)) (hfit_c : Fits w (d.clsBase + d.V)) :
    let s' := (Memory.spec 0).clientState s₀ (maskByReachProg d)
    MaskByReachSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (maskByReachProg d)) ∧
      memoryCost (maskByReachProg d) s₀ ≤ 2 * d.V ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(d.clsBase ≤ a ∧ a < d.clsBase + d.V) → s'.mem a = s₀.mem a) ∧
      (∀ v < d.V, s'.mem (d.clsBase + v) =
        if s₀.mem (d.reachBase + v) = 0 then 0 else s₀.mem (d.clsBase + v)) := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun k idx s =>
    k = idx ∧ s.frontier = s₀.frontier ∧
    (∀ a, ¬(d.clsBase ≤ a ∧ a < d.clsBase + k) → s.mem a = s₀.mem a) ∧
    (∀ v < k, s.mem (d.clsBase + v) =
      if s₀.mem (d.reachBase + v) = 0 then 0 else s₀.mem (d.clsBase + v))
  have hstep : ∀ k < d.V, ∀ idx s, Inv k idx s →
      MaskByReachStepSafe w (d, idx) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (maskByReachStep (d, idx))) ∧
      memoryCost (maskByReachStep (d, idx)) s ≤ 2 ∧
      Inv (k + 1) ((Memory.spec 0).clientResult s (maskByReachStep (d, idx)))
        ((Memory.spec 0).clientState s (maskByReachStep (d, idx))) := by
    intro k hk idx s ⟨rfl, hsfr, hframe, hdone⟩
    have hr_m : s.mem (d.reachBase + k) = s₀.mem (d.reachBase + k) := hframe _ (by omega)
    have hsafe : MaskByReachStepSafe w (d, k) s := by
      dsimp only [MaskByReachStepSafe]
      exact ⟨hfit_r.of_le (by omega), hfit_c.of_le (by omega), hfit_c.of_le (by omega)⟩
    by_cases hr0 : s₀.mem (d.reachBase + k) = 0
    · have hst : (Memory.spec 0).clientState s (maskByReachStep (d, k)) =
          ⟨Function.update s.mem (d.clsBase + k) 0, s.frontier⟩ := by
        unfold maskByReachStep; dsimp only
        rw [clientState_bind_read, hr_m, ite_eq_left hr0, clientState_bind_write, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (maskByReachStep (d, k)) = k + 1 := by
        unfold maskByReachStep; dsimp only
        rw [clientResult_bind_read, hr_m, ite_eq_left hr0, clientResult_bind_write,
          clientResult_pure]
      refine ⟨hsafe,
        by unfold maskByReachStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hr_m, ite_eq_left hr0]
           exact validHistory_write_bind (by omega) (fits_zero w) (validHistory_pure w _ _),
        by unfold maskByReachStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_m,
             ite_eq_left hr0, memoryCost_bind', memoryCost_write, memoryCost_pure],
        by rw [hst, hres]; dsimp only [Inv]
           refine ⟨rfl, hsfr, fun a ha => ?_, fun v hv => ?_⟩
           · rw [Function.update_of_ne (by omega)]; exact hframe a (by omega)
           · rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
             · rw [Function.update_of_ne (by omega)]; exact hdone v hlt
             · rw [Function.update_self, ite_eq_left hr0]⟩
    · have hst : (Memory.spec 0).clientState s (maskByReachStep (d, k)) = s := by
        unfold maskByReachStep; dsimp only
        rw [clientState_bind_read, hr_m, ite_eq_right hr0, clientState_pure]
      have hres : (Memory.spec 0).clientResult s (maskByReachStep (d, k)) = k + 1 := by
        unfold maskByReachStep; dsimp only
        rw [clientResult_bind_read, hr_m, ite_eq_right hr0, clientResult_pure]
      refine ⟨hsafe,
        by unfold maskByReachStep; dsimp only
           refine validHistory_read_bind (by omega) ?_; rw [hr_m, ite_eq_right hr0]
           exact validHistory_pure w _ _,
        by unfold maskByReachStep; dsimp only
           rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hr_m,
             ite_eq_right hr0, memoryCost_pure]; omega,
        by rw [hst, hres]; dsimp only [Inv]
           refine ⟨rfl, hsfr, fun a ha => hframe a (by omega), fun v hv => ?_⟩
           rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
           · exact hdone v hlt
           · rw [ite_eq_right hr0]; exact hframe _ (by omega)⟩
  have hloop : ∀ m k, k + m ≤ d.V → ∀ idx s, Inv k idx s →
      iterationSafe maskByReachStep MaskByReachStepSafe w d m idx s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate maskByReachStep d m idx)) ∧
      memoryCost (iterate maskByReachStep d m idx) s ≤ 2 * m ∧
      Inv (k + m) ((Memory.spec 0).clientResult s (iterate maskByReachStep d m idx))
        ((Memory.spec 0).clientState s (iterate maskByReachStep d m idx)) := by
    intro m; induction m with
    | zero =>
      intro k _ idx s hi
      exact ⟨trivial, validHistory_pure w _ _, by dsimp only [iterate]; rw [memoryCost_pure],
        by dsimp only [iterate]; rw [clientResult_pure, clientState_pure, Nat.add_zero]; exact hi⟩
    | succ m ih =>
      intro k hkm idx s hi
      obtain ⟨hs1, hv1, hc1, hi1⟩ := hstep k (by omega) idx s hi
      obtain ⟨hs2, hv2, hc2, hi2⟩ := ih (k + 1) (by omega) _ _ hi1
      refine ⟨⟨hs1, hs2⟩, by dsimp only [iterate]; exact validHistory_bind_step hv1 hv2,
        by dsimp only [iterate]; rw [memoryCost_bind']; omega,
        by dsimp only [iterate]; rw [clientResult_bind, clientState_bind,
             show k + (m + 1) = k + 1 + m by omega]; exact hi2⟩
  obtain ⟨hsf, hv, hmc, _, hfr', hframe', hdone'⟩ :=
    hloop d.V 0 (by omega) 0 s₀
      ⟨rfl, rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  rw [Nat.zero_add] at hframe' hdone'
  exact ⟨hsf, hv, hmc, hfr', hframe', hdone'⟩

/-! ### Part 2: Scratch arena descriptor and shared DAWG-in-memory invariant -/

/-- Total word count of the reusable 4-way filtered CSR scratch block: `4 * (V + 1) + 4 * E`. -/
abbrev mawScratchSize (V E : ℕ) : ℕ := 4 * (V + 1) + 4 * E

/-- Closed-form value of `mawScratchSize`. -/
theorem mawScratchSize_val (V E : ℕ) : mawScratchSize V E = 4 * (V + 1) + 4 * E := rfl

/-- Two-word scratch descriptor for `runB10Pipeline` and `runB11Pipeline`:
edge count `E = adjHead[V]` and contiguous scratch base `scBase` of size `mawScratchSize V E`. -/
structure MawScratchArgs where
  /-- Number of pruned DAWG edges `E = adjHead[V]`. -/
  E : ℕ
  /-- Contiguous scratch arena base of size `mawScratchSize V E = 4 * (V + 1) + 4 * E`. -/
  scBase : ℕ

/-- Faithful two-word encoding of `MawScratchArgs`. -/
word_enc_structure encMawScratchArgs : MawScratchArgs where
  E : wordWords, scBase : wordWords

/-- Registered `WordEncoding` for `MawScratchArgs`. -/
instance : WordEncoding MawScratchArgs := ⟨2, encMawScratchArgs⟩

/-- Disjointness of all 9 read-only DAWG arrays in `d` from `[sc.scBase, sc.scBase + size)`. -/
structure MawScratchDisjoint (d : Case1EmitArgs) (sc : MawScratchArgs) : Prop where
  /-- `sepFlag` disjoint from scratch. -/
  sf : d.sepFlag + d.V ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.sepFlag
  /-- `parent` disjoint from scratch. -/
  par : d.parent + d.V ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.parent
  /-- `depth` disjoint from scratch. -/
  dep : d.depth + d.V ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.depth
  /-- `rep` disjoint from scratch. -/
  rep : d.rep + d.V ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.rep
  /-- `origPos` disjoint from scratch. -/
  op : d.origPos + d.Tlen ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.origPos
  /-- `adjHead` disjoint from scratch. -/
  ah : d.adjHead + (d.V + 1) ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.adjHead
  /-- `adjChar` disjoint from scratch. -/
  ac : d.adjChar + sc.E ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.adjChar
  /-- `adjDst` disjoint from scratch. -/
  ad : d.adjDst + sc.E ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.adjDst
  /-- `cls` disjoint from scratch. -/
  cls : d.cls + d.V ≤ sc.scBase ∨ sc.scBase + mawScratchSize d.V sc.E ≤ d.cls

/-- Pointwise non-membership from interval disjointness. -/
theorem not_mem_interval_of_disj {b n sb sz i : ℕ}
    (h : b + n ≤ sb ∨ sb + sz ≤ b) (hi : i < n) : ¬(sb ≤ b + i ∧ b + i < sb + sz) := by
  omega

/-- Pointwise `< fr` bound from array-end bound `b + n ≤ fr`. -/
theorem add_lt_of_add_le {b n fr i : ℕ} (h : b + n ≤ fr) (hi : i < n) : b + i < fr := by
  omega

/-- Shared read-only memory invariant for a built `DAWG(appendSeps S seps)` + `origPos` array. -/
structure MawDawgState {k : ℕ} (S : Fin k → List ℕ) (seps : Fin k → ℕ)
    (d : Case1EmitArgs) (E : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- `d.Tlen` matches `(concatStrings (appendSeps S seps)).length`. -/
  hTlen : d.Tlen = (concatStrings (appendSeps S seps)).length
  /-- `d.V` matches `tTree.numNodes`. -/
  hV : d.V = (buildLCPTree (concatStrings (appendSeps S seps)).length
    (suffixArray (concatStrings (appendSeps S seps)).reverse)
    (lcpArray (concatStrings (appendSeps S seps)).reverse
      (suffixArray (concatStrings (appendSeps S seps)).reverse))).numNodes
  /-- `sepFlag[v]` encodes `isSepNodeBool ... v`. -/
  hsep : ∀ v < d.V, mem (d.sepFlag + v) =
    if isSepNodeBool (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps v then 1 else 0
  /-- `parent[v] = tTree.parent.getD v 0`. -/
  hpar : ∀ v < d.V, mem (d.parent + v) =
    (buildLCPTree (concatStrings (appendSeps S seps)).length
      (suffixArray (concatStrings (appendSeps S seps)).reverse)
      (lcpArray (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse))).parent.getD v 0
  /-- `depth[v] = tTree.depth.getD v 0`. -/
  hdep : ∀ v < d.V, mem (d.depth + v) =
    (buildLCPTree (concatStrings (appendSeps S seps)).length
      (suffixArray (concatStrings (appendSeps S seps)).reverse)
      (lcpArray (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse))).depth.getD v 0
  /-- `rep[v] = tTree.rep.getD v 0`. -/
  hrep : ∀ v < d.V, mem (d.rep + v) =
    (buildLCPTree (concatStrings (appendSeps S seps)).length
      (suffixArray (concatStrings (appendSeps S seps)).reverse)
      (lcpArray (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse))).rep.getD v 0
  /-- `origPos` maps non-separator positions of `T'` back to `concatStrings S`. -/
  horig : ∀ i : Fin k, ∀ r < (S i).length,
    mem (d.origPos + (stringOffset (appendSeps S seps) i + r)) = stringOffset S i + r
  /-- `adjHead[0] = 0`. -/
  hah0 : mem (d.adjHead + 0) = 0
  /-- `adjHead` is nondecreasing. -/
  hah_mono : ∀ v < d.V, mem (d.adjHead + v) ≤ mem (d.adjHead + (v + 1))
  /-- `adjHead[V] = E`. -/
  hah_end : mem (d.adjHead + d.V) = E
  /-- Forward CSR adjacency correspondence with `prunedDawgEdges`. -/
  hadj_fwd : ∀ u < d.V, ∀ p, mem (d.adjHead + u) ≤ p → p < mem (d.adjHead + (u + 1)) →
    (u, mem (d.adjChar + p), mem (d.adjDst + p)) ∈
      prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
        (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse)))) ∧
    mem (d.adjDst + p) < d.V
  /-- Backward CSR adjacency correspondence with `prunedDawgEdges`. -/
  hadj_bwd : ∀ u < d.V, ∀ c y,
    (u, c, y) ∈ prunedDawgEdges (concatStrings (appendSeps S seps)).reverse
      (buildLCPTree (concatStrings (appendSeps S seps)).length
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (lcpArray (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
      (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
        (suffixArray (concatStrings (appendSeps S seps)).reverse)
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse)))) →
    ∃ p, mem (d.adjHead + u) ≤ p ∧ p < mem (d.adjHead + (u + 1)) ∧
      mem (d.adjChar + p) = c ∧ mem (d.adjDst + p) = y
  /-- Strict character ordering within each CSR adjacency slice. -/
  hadj_sort : ∀ u < d.V, ∀ p₁ p₂, mem (d.adjHead + u) ≤ p₁ → p₁ < p₂ →
    p₂ < mem (d.adjHead + (u + 1)) → mem (d.adjChar + p₁) < mem (d.adjChar + p₂)

/-- Monotonicity helper for CSR head arrays. -/
theorem head_mono_le {V : ℕ} {head : ℕ → ℕ}
    (hmono : ∀ u < V, head u ≤ head (u + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ V) :
    head a ≤ head b := by
  have aux : ∀ r, a + r ≤ V → head a ≤ head (a + r) := by
    intro r; induction r with
    | zero => intro _; exact le_rfl
    | succ r ih => intro hr; exact le_trans (ih (by omega)) (hmono _ (by omega))
  simpa [Nat.add_sub_of_le hab] using aux (b - a) (by omega)

/-- Locate the unique vertex `u < V` whose CSR slice `[head u, head (u + 1))` contains `p < E`. -/
theorem csr_locate {V E : ℕ} {head : ℕ → ℕ}
    (h0 : head 0 = 0) (hend : head V = E) {p : ℕ} (hp : p < E) :
    ∃ u < V, head u ≤ p ∧ p < head (u + 1) := by
  have aux : ∀ m ≤ V, p < head m → ∃ u < m, head u ≤ p ∧ p < head (u + 1) := by
    intro m; induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm hp_lt
      by_cases hlt : p < head m
      · obtain ⟨u, hu, h1, h2⟩ := ih (by omega) hlt; exact ⟨u, by omega, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self _, by omega, hp_lt⟩
  exact aux V le_rfl (hend.symm ▸ hp)

/-- Transport `MawDawgState` across any memory update preserving all 8 read-only DAWG arrays. -/
theorem MawDawgState.frame {k : ℕ} {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    {d : Case1EmitArgs} {E : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hD : MawDawgState S seps d E m₁)
    (hsf : ∀ v < d.V, m₂ (d.sepFlag + v) = m₁ (d.sepFlag + v))
    (hpar : ∀ v < d.V, m₂ (d.parent + v) = m₁ (d.parent + v))
    (hdep : ∀ v < d.V, m₂ (d.depth + v) = m₁ (d.depth + v))
    (hrep : ∀ v < d.V, m₂ (d.rep + v) = m₁ (d.rep + v))
    (hop : ∀ p < d.Tlen, m₂ (d.origPos + p) = m₁ (d.origPos + p))
    (hah : ∀ v ≤ d.V, m₂ (d.adjHead + v) = m₁ (d.adjHead + v))
    (hac : ∀ p < E, m₂ (d.adjChar + p) = m₁ (d.adjChar + p))
    (had : ∀ p < E, m₂ (d.adjDst + p) = m₁ (d.adjDst + p)) :
    MawDawgState S seps d E m₂ := by
  have hah_le : ∀ v ≤ d.V, m₁ (d.adjHead + v) ≤ E := fun v hv =>
    le_trans (head_mono_le hD.hah_mono hv le_rfl) (le_of_eq hD.hah_end)
  exact
    { hTlen := hD.hTlen
      hV := hD.hV
      hsep := fun v hv => (hsf v hv).trans (hD.hsep v hv)
      hpar := fun v hv => (hpar v hv).trans (hD.hpar v hv)
      hdep := fun v hv => (hdep v hv).trans (hD.hdep v hv)
      hrep := fun v hv => (hrep v hv).trans (hD.hrep v hv)
      horig := fun i r hr => by
        have hlt : stringOffset (appendSeps S seps) i + r < d.Tlen := by
          rw [hD.hTlen]; have := stringOffset_add_length_le (appendSeps S seps) i
          have hlen : (appendSeps S seps i).length = (S i).length + 1 := by simp [appendSeps_apply]
          omega
        exact (hop _ hlt).trans (hD.horig i r hr)
      hah0 := (hah 0 (Nat.zero_le _)).trans hD.hah0
      hah_mono := fun v hv => by
        rw [hah v (by omega), hah (v + 1) (by omega)]; exact hD.hah_mono v hv
      hah_end := (hah d.V le_rfl).trans hD.hah_end
      hadj_fwd := fun u hu p h1 h2 => by
        rw [hah u (by omega)] at h1; rw [hah (u + 1) (by omega)] at h2
        have hpE : p < E := lt_of_lt_of_le h2 (hah_le (u + 1) (by omega))
        rw [hac p hpE, had p hpE]; exact hD.hadj_fwd u hu p h1 h2
      hadj_bwd := fun u hu c y hcy => by
        obtain ⟨p, h1, h2, h3, h4⟩ := hD.hadj_bwd u hu c y hcy
        have hpE : p < E := lt_of_lt_of_le h2 (hah_le (u + 1) (by omega))
        exact ⟨p, (hah u (by omega)).symm ▸ h1, (hah (u + 1) (by omega)).symm ▸ h2,
          (hac p hpE).trans h3, (had p hpE).trans h4⟩
      hadj_sort := fun u hu p₁ p₂ h1 h12 h2 => by
        rw [hah u (by omega)] at h1; rw [hah (u + 1) (by omega)] at h2
        have h2E : p₂ < E := lt_of_lt_of_le h2 (hah_le (u + 1) (by omega))
        rw [hac p₁ (by omega), hac p₂ h2E]; exact hD.hadj_sort u hu p₁ p₂ h1 h12 h2 }

/-- Basic structural bounds derived from `MawDawgState`: `1 ≤ V`, `parent[v] < V`,
`adjDst[p] < V`, and `rep[v] + (depth[parent[v]] + 1) ≤ Tlen` for every `1 ≤ v < V`. -/
theorem dawgState_basic_bounds {k : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ} {d : Case1EmitArgs} {E : ℕ} {mem : ℕ → ℕ}
    (hD : MawDawgState S seps d E mem) :
    1 ≤ d.V ∧
    (∀ v < d.V, mem (d.parent + v) < d.V) ∧
    (∀ p < E, mem (d.adjDst + p) < d.V) ∧
    (∀ v, 1 ≤ v → v < d.V →
      mem (d.rep + v) + (mem (d.depth + mem (d.parent + v)) + 1) ≤ d.Tlen) := by
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set t := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  have hT_pos : 0 < T'.length := by
    obtain ⟨i₀⟩ := ‹Nonempty (Fin k)›
    have h1 : 0 < (S' i₀).length := by simp [S', appendSeps_apply]
    have h2 := stringOffset_add_length_le S' i₀
    change stringOffset S' i₀ + (S' i₀).length ≤ T'.length at h2; omega
  have hspec := buildLCPTree_spec (isSuffixArray_suffixArray T'.reverse)
    (by rw [List.length_reverse]; exact hT_pos)
  dsimp only at hspec; rw [List.length_reverse, ← ht_def] at hspec
  have hV_eq : d.V = t.numNodes := hD.hV
  have hV1 : 1 ≤ d.V := hV_eq ▸ hspec.1
  have hpar0 : t.parent.getD 0 0 = 0 := hspec.2.2.2.2.2.2.2.2.2.1
  have hpar_lt : ∀ v < d.V, mem (d.parent + v) < d.V := fun v hv => by
    rw [hD.hpar v hv, ← ht_def, hV_eq]
    by_cases hv0 : v = 0
    · subst hv0; rw [hpar0]; exact hspec.1
    · exact (hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v (by omega) (hV_eq ▸ hv)).2.1
  refine ⟨hV1, hpar_lt, fun p hp => ?_, fun v hv1 hv => ?_⟩
  · obtain ⟨u, hu, hp1, hp2⟩ := csr_locate (head := fun i => mem (d.adjHead + i))
      hD.hah0 hD.hah_end hp
    exact (hD.hadj_fwd u hu p hp1 hp2).2
  · have hv_lt : v < t.numNodes := hV_eq ▸ hv
    have hp_lt : mem (d.parent + v) < d.V := hpar_lt v hv
    rw [hD.hrep v hv, hD.hdep _ hp_lt, hD.hpar v hv, ← ht_def, hD.hTlen]
    have hnd := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv1 hv_lt
    have h1 : t.depth.getD (t.parent.getD v 0) 0 < t.depth.getD v 0 := hnd.2.2.1
    have h2 : t.depth.getD v 0 ≤ T'.length - t.rep.getD v 0 := hnd.2.2.2.2.2.2.1
    have h3 : t.rep.getD v 0 < T'.length := by
      have := hnd.1; omega
    have hTl : (concatStrings (appendSeps S seps)).length = T'.length := rfl
    omega

/-! ### Part 3: Shared `B = 1^k` (`allOnes`) pipeline (`runB11Pipeline`) -/

/-- Shared `O(V + E + |MAW|)` Word-RAM pipeline for `B = 1^k` (`B = 11` and general-`k` `allOnes`).
Reuses `[sc.scBase, sc.scBase + mawScratchSize d.V sc.E)` and appends `3 * cnt` triple words
starting at `s₀.frontier`. -/
def runB11Pipeline (x : (Case1EmitArgs × MawScratchArgs) × ℕ) : Memory.Prog ℕ := do
  let d := x.1.1
  let sc := x.1.2
  let sigma := x.2
  let V1 := d.V + 1
  let uH := sc.scBase
  let uC := uH + V1
  let l3H := uC + sc.E
  let l3C := l3H + V1
  let _ ← filterEdgesProg ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
  let _ ← filterEdgesProg ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l3H, l3C, 3, d.V, sc.E⟩
  let uRootHi ← Memory.read (uH + 1)
  let c0 ← gapEmitProg ⟨uC, 0, uRootHi, sigma⟩
  let c1 ← emitDiffLoopProg ⟨d.V, d.Tlen, 3, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l3H, l3C⟩
  pure (c0 + c1)

/-- Safety precondition for `runB11Pipeline`. -/
def B11PipelineSafe (w : ℕ) (x : (Case1EmitArgs × MawScratchArgs) × ℕ) (s₀ : Memory.State) :
    Prop :=
  let d := x.1.1
  let sc := x.1.2
  let sigma := x.2
  let V1 := d.V + 1
  let uH := sc.scBase
  let uC := uH + V1
  let l3H := uC + sc.E
  let l3C := l3H + V1
  let fd0 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
  let s₁ := (Memory.spec 0).clientState s₀ (filterEdgesProg fd0)
  let fd1 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l3H, l3C, 3, d.V, sc.E⟩
  let s₂ := (Memory.spec 0).clientState s₁ (filterEdgesProg fd1)
  let uRootHi := s₂.mem (uH + 1)
  let q0 := gapEmitProg ⟨uC, 0, uRootHi, sigma⟩
  let s₃ := (Memory.spec 0).clientState s₂ q0
  let c0 := (Memory.spec 0).clientResult s₂ q0
  let dd1 : DiffLoopArgs := ⟨d.V, d.Tlen, 3, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l3H, l3C⟩
  let c1 := (Memory.spec 0).clientResult s₃ (emitDiffLoopProg dd1)
  Fits w 5 ∧ Fits w (sc.scBase + mawScratchSize d.V sc.E) ∧ Fits w (c0 + c1) ∧
    FilterEdgesSafe w fd0 s₀ ∧ FilterEdgesSafe w fd1 s₁ ∧
    GapEmitSafe w ⟨uC, 0, uRootHi, sigma⟩ s₂ ∧ DiffLoopSafe w dd1 s₃

/-- `realize` certificate for `runB11Pipeline` (`Realizes .exact`, zero local work). -/
theorem runB11Pipeline_realizes :
    Realizes .exact runB11Pipeline
      (appendWords (appendWords encCase1EmitArgs encMawScratchArgs) wordWords) wordWords
      B11PipelineSafe (fun _ _ => 0) := by
  unfold runB11Pipeline
  realize [filterEdgesProg_realizes, gapEmitProg_realizes, emitDiffLoopProg_realizes]
  all_goals
    rcases h with ⟨h5, hsc, hcnt, hf0, hf1, hq0, hq1⟩
    dsimp only [mawScratchSize] at hsc
    first
      | exact hf0 | exact hf1 | exact hq0 | exact hq1
      | exact h5.of_le (by omega)
      | exact hsc.of_le (by omega)
      | exact hcnt.of_le (by omega)

/-- First phase of `runB11Pipeline`: runs the two `filterEdgesProg` passes (`mode = 0` and
`mode = 3`) into `[sc.scBase, sc.scBase + mawScratchSize d.V sc.E)`. -/
private theorem runB11Pipeline_filters {w σ : ℕ}
    (d : Case1EmitArgs) (sc : MawScratchArgs) {s₀ : Memory.State}
    (hV1 : 1 ≤ d.V) (hah0 : s₀.mem (d.adjHead + 0) = 0)
    (hah_mono : ∀ u < d.V, s₀.mem (d.adjHead + u) ≤ s₀.mem (d.adjHead + (u + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) = sc.E)
    (hadj_lt : ∀ p < sc.E, s₀.mem (d.adjDst + p) < d.V)
    (hadj_sort : ∀ u < d.V, ∀ p₁ p₂, s₀.mem (d.adjHead + u) ≤ p₁ → p₁ < p₂ →
      p₂ < s₀.mem (d.adjHead + (u + 1)) → s₀.mem (d.adjChar + p₁) < s₀.mem (d.adjChar + p₂))
    (hroot_lt_sig : ∀ p, s₀.mem (d.adjHead + 0) ≤ p → p < s₀.mem (d.adjHead + 1) →
      s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 → s₀.mem (d.adjChar + p) < σ)
    (hdisj : MawScratchDisjoint d sc)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier) (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ac : d.adjChar + sc.E ≤ s₀.frontier) (hfr_ad : d.adjDst + sc.E ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hfr_sc : sc.scBase + mawScratchSize d.V sc.E ≤ s₀.frontier)
    (hfit_vals : ∀ p < sc.E, Fits w (s₀.mem (d.adjChar + p)))
    (hfit_fr : Fits w s₀.frontier) (hfit5 : Fits w 5) :
    let uH := sc.scBase
    let uC := uH + (d.V + 1)
    let l3H := uC + sc.E
    let l3C := l3H + (d.V + 1)
    let fd0 : FilterEdgesArgs :=
      ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
    let s₁ := (Memory.spec 0).clientState s₀ (filterEdgesProg fd0)
    let fd1 : FilterEdgesArgs :=
      ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l3H, l3C, 3, d.V, sc.E⟩
    let s₂ := (Memory.spec 0).clientState s₁ (filterEdgesProg fd1)
    FilterEdgesSafe w fd0 s₀ ∧ FilterEdgesSafe w fd1 s₁ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (filterEdgesProg fd0)) ∧
      (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ (filterEdgesProg fd1)) ∧
      memoryCost (filterEdgesProg fd0) s₀ ≤ 3 * d.V + 5 * sc.E + 1 ∧
      memoryCost (filterEdgesProg fd1) s₁ ≤ 3 * d.V + 5 * sc.E + 1 ∧
      s₂.frontier = s₀.frontier ∧
      (∀ a, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
        s₂.mem a = s₀.mem a) ∧
      s₂.mem (uH + 0) = 0 ∧
      (∀ u < d.V, s₂.mem (uH + u) ≤ s₂.mem (uH + (u + 1))) ∧
      s₂.mem (uH + d.V) ≤ sc.E ∧
      (∀ u < d.V, ∀ q, s₂.mem (uH + u) ≤ q → q < s₂.mem (uH + (u + 1)) →
        ∃ p, s₀.mem (d.adjHead + u) ≤ p ∧ p < s₀.mem (d.adjHead + (u + 1)) ∧
          s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 ∧
          s₂.mem (uC + q) = s₀.mem (d.adjChar + p)) ∧
      (∀ u < d.V, ∀ p, s₀.mem (d.adjHead + u) ≤ p → p < s₀.mem (d.adjHead + (u + 1)) →
        s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 →
        ∃ q, s₂.mem (uH + u) ≤ q ∧ q < s₂.mem (uH + (u + 1)) ∧
          s₂.mem (uC + q) = s₀.mem (d.adjChar + p)) ∧
      (∀ u < d.V, ∀ q₁ q₂, s₂.mem (uH + u) ≤ q₁ → q₁ < q₂ → q₂ < s₂.mem (uH + (u + 1)) →
        s₂.mem (uC + q₁) < s₂.mem (uC + q₂)) ∧
      s₂.mem (l3H + 0) = 0 ∧
      (∀ u < d.V, s₂.mem (l3H + u) ≤ s₂.mem (l3H + (u + 1))) ∧
      s₂.mem (l3H + d.V) ≤ sc.E ∧
      (∀ u < d.V, ∀ q, s₂.mem (l3H + u) ≤ q → q < s₂.mem (l3H + (u + 1)) →
        ∃ p, s₀.mem (d.adjHead + u) ≤ p ∧ p < s₀.mem (d.adjHead + (u + 1)) ∧
          s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 ∧
          s₀.mem (d.cls + s₀.mem (d.adjDst + p)) = 3 ∧
          s₂.mem (l3C + q) = s₀.mem (d.adjChar + p)) ∧
      (∀ u < d.V, ∀ p, s₀.mem (d.adjHead + u) ≤ p → p < s₀.mem (d.adjHead + (u + 1)) →
        s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 →
        s₀.mem (d.cls + s₀.mem (d.adjDst + p)) = 3 →
        ∃ q, s₂.mem (l3H + u) ≤ q ∧ q < s₂.mem (l3H + (u + 1)) ∧
          s₂.mem (l3C + q) = s₀.mem (d.adjChar + p)) ∧
      (∀ u < d.V, ∀ q₁ q₂, s₂.mem (l3H + u) ≤ q₁ → q₁ < q₂ → q₂ < s₂.mem (l3H + (u + 1)) →
        s₂.mem (l3C + q₁) < s₂.mem (l3C + q₂)) ∧
      (∀ j < s₂.mem (uH + 1), s₂.mem (uC + j) < σ) ∧
      (∀ i < s₂.mem (l3H + d.V), Fits w (s₂.mem (l3C + i))) := by
  dsimp only
  set uH := sc.scBase
  set uC := uH + (d.V + 1)
  set l3H := uC + sc.E
  set l3C := l3H + (d.V + 1)
  set fd0 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
  set fd1 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l3H, l3C, 3, d.V, sc.E⟩
  obtain ⟨s₁, hs₁_def⟩ :
      ∃ s₁, (Memory.spec 0).clientState s₀ (filterEdgesProg fd0) = s₁ := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂_def⟩ :
      ∃ s₂, (Memory.spec 0).clientState s₁ (filterEdgesProg fd1) = s₂ := ⟨_, rfl⟩
  have ⟨hd_sf, _, _, _, _, hd_ah, hd_ac, hd_ad, hd_cls⟩ := hdisj
  dsimp only [mawScratchSize] at hd_sf hd_ah hd_ac hd_ad hd_cls hfr_sc
  have hah_le : ∀ m ≤ d.V, s₀.mem (d.adjHead + m) ≤ sc.E := fun m hm =>
    le_trans (head_mono_le hah_mono hm le_rfl) (le_of_eq hah_end)
  obtain ⟨hsf0, hv0, hmc0, hfr0, hu_tot_eq, hu_tot_le, hmod0, huH0, huH_mono, hu_fwd, hu_bwd,
    hu_sort⟩ :=
    filterEdgesProg_spec (w := w) fd0 (s₀ := s₀)
      ⟨by dsimp only [fd0, uH]; omega, by dsimp only [fd0, uH, uC]; omega,
       by dsimp only [fd0, uH]; omega, by dsimp only [fd0, uH, uC]; omega,
       by dsimp only [fd0, uH]; omega, by dsimp only [fd0, uH, uC]; omega,
       by dsimp only [fd0, uH]; omega, by dsimp only [fd0, uH, uC]; omega,
       by dsimp only [fd0, uH]; omega, by dsimp only [fd0, uH, uC]; omega,
       by dsimp only [fd0, uH, uC]; omega⟩
      hah0 hah_mono (le_of_eq hah_end) hadj_lt hfit_vals hadj_sort
      hfr_ah hfr_ac hfr_ad hfr_sf hfr_cls (by dsimp only [fd0, uH]; omega)
      (by dsimp only [fd0, uH, uC]; omega)
      (hfit_fr.of_le (by dsimp only [fd0]; omega)) (hfit_fr.of_le (by dsimp only [fd0]; omega))
      (hfit_fr.of_le (by dsimp only [fd0]; omega)) (hfit_fr.of_le (by dsimp only [fd0]; omega))
      (hfit_fr.of_le (by dsimp only [fd0]; omega))
      (hfit_fr.of_le (by dsimp only [fd0, uH]; omega))
      (hfit_fr.of_le (by dsimp only [fd0, uH, uC]; omega)) hfit5
  dsimp only [fd0] at hmc0 hfr0 hu_tot_eq hu_tot_le hmod0 huH0 huH_mono hu_fwd hu_bwd hu_sort
  rw [hs₁_def] at hfr0 hu_tot_eq hmod0 huH0 huH_mono hu_fwd hu_bwd hu_sort
  have hu_end_le : s₁.mem (uH + d.V) ≤ sc.E := by rw [← hu_tot_eq]; exact hu_tot_le
  have hs1_out : ∀ a, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₁.mem a = s₀.mem a := fun a ha => by
    dsimp only [mawScratchSize] at ha; exact hmod0 a (by omega) (by omega)
  have hs1_ah : ∀ i ≤ d.V, s₁.mem (d.adjHead + i) = s₀.mem (d.adjHead + i) := fun i hi =>
    hs1_out _ (by dsimp only [mawScratchSize]; omega)
  have hs1_ac : ∀ p < sc.E, s₁.mem (d.adjChar + p) = s₀.mem (d.adjChar + p) := fun p hp =>
    hs1_out _ (by dsimp only [mawScratchSize]; omega)
  have hs1_ad : ∀ p < sc.E, s₁.mem (d.adjDst + p) = s₀.mem (d.adjDst + p) := fun p hp =>
    hs1_out _ (by dsimp only [mawScratchSize]; omega)
  obtain ⟨hsf1, hv1, hmc1, hfr1, hl3_tot_eq, hl3_tot_le, hmod1, hl3H0, hl3H_mono, hl3_fwd, hl3_bwd,
    hl3_sort⟩ :=
    filterEdgesProg_spec (w := w) fd1 (s₀ := s₁)
      ⟨by dsimp only [fd1, l3H, uC, uH]; omega, by dsimp only [fd1, l3C, l3H, uC, uH]; omega,
       by dsimp only [fd1, l3H, uC, uH]; omega, by dsimp only [fd1, l3C, l3H, uC, uH]; omega,
       by dsimp only [fd1, l3H, uC, uH]; omega, by dsimp only [fd1, l3C, l3H, uC, uH]; omega,
       by dsimp only [fd1, l3H, uC, uH]; omega, by dsimp only [fd1, l3C, l3H, uC, uH]; omega,
       by dsimp only [fd1, l3H, uC, uH]; omega, by dsimp only [fd1, l3C, l3H, uC, uH]; omega,
       by dsimp only [fd1, l3H, l3C, uC, uH]; omega⟩
      (by dsimp only [fd1]; rw [hs1_ah 0 (Nat.zero_le _)]; exact hah0)
      (fun u hu => by
        dsimp only [fd1] at hu ⊢
        rw [hs1_ah u (by omega), hs1_ah (u + 1) (by omega)]; exact hah_mono u hu)
      (by dsimp only [fd1]; rw [hs1_ah d.V le_rfl]; exact le_of_eq hah_end)
      (fun p hp => by dsimp only [fd1] at hp ⊢; rw [hs1_ad p hp]; exact hadj_lt p hp)
      (fun p hp => by dsimp only [fd1] at hp ⊢; rw [hs1_ac p hp]; exact hfit_vals p hp)
      (fun u hu p₁ p₂ h1 h12 h2 => by
        dsimp only [fd1] at hu h1 h2 ⊢
        rw [hs1_ah u (by omega)] at h1; rw [hs1_ah (u + 1) (by omega)] at h2
        have h2E : p₂ < sc.E := lt_of_lt_of_le h2 (hah_le (u + 1) (by omega))
        rw [hs1_ac p₁ (by omega), hs1_ac p₂ h2E]; exact hadj_sort u hu p₁ p₂ h1 h12 h2)
      (by rw [hfr0]; exact hfr_ah) (by rw [hfr0]; exact hfr_ac) (by rw [hfr0]; exact hfr_ad)
      (by rw [hfr0]; exact hfr_sf) (by rw [hfr0]; exact hfr_cls)
      (by dsimp only [fd1, l3H, uC, uH]; rw [hfr0]; omega)
      (by dsimp only [fd1, l3C, l3H, uC, uH]; rw [hfr0]; omega)
      (hfit_fr.of_le (by dsimp only [fd1]; omega)) (hfit_fr.of_le (by dsimp only [fd1]; omega))
      (hfit_fr.of_le (by dsimp only [fd1]; omega)) (hfit_fr.of_le (by dsimp only [fd1]; omega))
      (hfit_fr.of_le (by dsimp only [fd1]; omega))
      (hfit_fr.of_le (by dsimp only [fd1, l3H, uC, uH]; omega))
      (hfit_fr.of_le (by dsimp only [fd1, l3C, l3H, uC, uH]; omega)) hfit5
  dsimp only [fd1] at hmc1 hfr1 hl3_tot_eq hl3_tot_le hmod1 hl3H0 hl3H_mono hl3_fwd hl3_bwd hl3_sort
  rw [hs₂_def] at hfr1 hl3_tot_eq hmod1 hl3H0 hl3H_mono hl3_fwd hl3_bwd hl3_sort
  have hl3_end_le : s₂.mem (l3H + d.V) ≤ sc.E := by rw [← hl3_tot_eq]; exact hl3_tot_le
  have hs2_uH : ∀ i ≤ d.V, s₂.mem (uH + i) = s₁.mem (uH + i) := fun i hi =>
    hmod1 _ (by omega) (by omega)
  have hs2_uC : ∀ p < sc.E, s₂.mem (uC + p) = s₁.mem (uC + p) := fun p hp =>
    hmod1 _ (by omega) (by omega)
  have hu_le : ∀ m ≤ d.V, s₁.mem (uH + m) ≤ sc.E := fun m hm =>
    le_trans (head_mono_le huH_mono hm le_rfl) hu_end_le
  rw [hs₁_def, hs₂_def]
  refine ⟨hsf0, hsf1, hv0, hv1, hmc0, hmc1, hfr1.trans hfr0,
    fun a ha => by
      dsimp only [mawScratchSize] at ha
      exact (hmod1 a (by omega) (by omega)).trans
        (hs1_out a (by dsimp only [mawScratchSize]; exact ha)),
    by rw [hs2_uH 0 (Nat.zero_le _)]; exact huH0,
    fun u hu => by rw [hs2_uH u (by omega), hs2_uH (u + 1) (by omega)]; exact huH_mono u hu,
    by rw [hs2_uH d.V le_rfl]; exact hu_end_le,
    fun u hu q hq1 hq2 => by
      rw [hs2_uH u (by omega)] at hq1; rw [hs2_uH (u + 1) (by omega)] at hq2
      have hqE : q < sc.E := lt_of_lt_of_le hq2 (hu_le (u + 1) (by omega))
      obtain ⟨p, hp1, hp2, hsf, _, hpc⟩ := hu_fwd u hu q hq1 hq2
      exact ⟨p, hp1, hp2, hsf, by rw [hs2_uC q hqE]; exact hpc⟩,
    fun u hu p hp1 hp2 hsf => by
      obtain ⟨q, hq1, hq2, hqc⟩ := hu_bwd u hu p hp1 hp2 hsf (by simp [maskMatchesMode_val])
      have hqE : q < sc.E := lt_of_lt_of_le hq2 (hu_le (u + 1) (by omega))
      exact ⟨q, by rw [hs2_uH u (by omega)]; exact hq1,
        by rw [hs2_uH (u + 1) (by omega)]; exact hq2,
        by rw [hs2_uC q hqE]; exact hqc⟩,
    fun u hu q₁ q₂ h1 h12 h2 => by
      rw [hs2_uH u (by omega)] at h1; rw [hs2_uH (u + 1) (by omega)] at h2
      have h2E : q₂ < sc.E := lt_of_lt_of_le h2 (hu_le (u + 1) (by omega))
      rw [hs2_uC q₁ (by omega), hs2_uC q₂ h2E]; exact hu_sort u hu q₁ q₂ h1 h12 h2,
    hl3H0, hl3H_mono, hl3_end_le,
    fun u hu q hq1 hq2 => by
      obtain ⟨p, hp1, hp2, hsf, hmk, hpc⟩ := hl3_fwd u hu q hq1 hq2
      rw [hs1_ah u (by omega)] at hp1; rw [hs1_ah (u + 1) (by omega)] at hp2
      have hpE : p < sc.E := lt_of_lt_of_le hp2 (hah_le (u + 1) (by omega))
      rw [hs1_ad p hpE] at hsf hmk; rw [hs1_ac p hpE] at hpc
      have hz_lt := hadj_lt p hpE
      have hm : s₁.mem (d.cls + s₀.mem (d.adjDst + p)) = 3 := by
        simpa [maskMatchesMode_val] using hmk
      exact ⟨p, hp1, hp2, by rw [← hs1_out _ (not_mem_interval_of_disj hdisj.sf hz_lt)]; exact hsf,
        by rw [← hs1_out _ (not_mem_interval_of_disj hdisj.cls hz_lt)]; exact hm, hpc⟩,
    fun u hu p hp1 hp2 hsf hcl => by
      have hpE : p < sc.E := lt_of_lt_of_le hp2 (hah_le (u + 1) (by omega))
      have hz_lt := hadj_lt p hpE
      have hsf1' : s₁.mem (d.sepFlag + s₁.mem (d.adjDst + p)) = 0 := by
        rw [hs1_ad p hpE, hs1_out _ (not_mem_interval_of_disj hdisj.sf hz_lt)]; exact hsf
      have hmk1' : maskMatchesMode 3 (s₁.mem (d.cls + s₁.mem (d.adjDst + p))) = true := by
        rw [hs1_ad p hpE, hs1_out _ (not_mem_interval_of_disj hdisj.cls hz_lt), hcl]
        simp [maskMatchesMode_val]
      obtain ⟨q, hq1, hq2, hqc⟩ := hl3_bwd u hu p (by rw [hs1_ah u (by omega)]; exact hp1)
        (by rw [hs1_ah (u + 1) (by omega)]; exact hp2) hsf1' hmk1'
      exact ⟨q, hq1, hq2, by rw [hqc, hs1_ac p hpE]⟩,
    hl3_sort,
    fun j hj => by
      rw [hs2_uH 1 hV1] at hj
      have hjE : j < sc.E := lt_of_lt_of_le hj (hu_le 1 hV1)
      rw [hs2_uC j hjE]
      obtain ⟨p, hp1, hp2, hsf, _, hpc⟩ := hu_fwd 0 hV1 j (by rw [huH0]; omega) hj
      rw [hpc]; exact hroot_lt_sig p hp1 hp2 hsf,
    fun i hi => by
      obtain ⟨u, hu, h1, h2⟩ := csr_locate (head := fun j => s₂.mem (l3H + j)) hl3H0 rfl hi
      obtain ⟨p, _, hp2, _, _, hpe⟩ := hl3_fwd u hu i h1 h2
      rw [hs1_ah (u + 1) (by omega)] at hp2
      have hpE : p < sc.E := lt_of_lt_of_le hp2 (hah_le (u + 1) (by omega))
      rw [hpe, hs1_ac p hpE]; exact hfit_vals p hpE⟩

/-- Pure Word-RAM execution helper for `runB11Pipeline`: proves safety, valid history, cost,
framing, and direct `s₀.mem`-level characterizations of both emitted segments (`c0` single-char
gaps and `c1` multi-char diff pairs). -/
private theorem runB11Pipeline_run {w σ : ℕ}
    (d : Case1EmitArgs) (sc : MawScratchArgs) {s₀ : Memory.State}
    (hV1 : 1 ≤ d.V) (hah0 : s₀.mem (d.adjHead + 0) = 0)
    (hah_mono : ∀ u < d.V, s₀.mem (d.adjHead + u) ≤ s₀.mem (d.adjHead + (u + 1)))
    (hah_end : s₀.mem (d.adjHead + d.V) = sc.E)
    (hpar_lt : ∀ v < d.V, s₀.mem (d.parent + v) < d.V)
    (hadj_lt : ∀ p < sc.E, s₀.mem (d.adjDst + p) < d.V)
    (hadj_sort : ∀ u < d.V, ∀ p₁ p₂, s₀.mem (d.adjHead + u) ≤ p₁ → p₁ < p₂ →
      p₂ < s₀.mem (d.adjHead + (u + 1)) → s₀.mem (d.adjChar + p₁) < s₀.mem (d.adjChar + p₂))
    (hpref_bd : ∀ v, 1 ≤ v → v < d.V →
      s₀.mem (d.rep + v) + (s₀.mem (d.depth + s₀.mem (d.parent + v)) + 1) ≤ d.Tlen)
    (hroot_lt_sig : ∀ p, s₀.mem (d.adjHead + 0) ≤ p → p < s₀.mem (d.adjHead + 1) →
      s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 → s₀.mem (d.adjChar + p) < σ)
    (hdisj : MawScratchDisjoint d sc)
    (hfr_pos : 1 ≤ s₀.frontier)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier) (hfr_par : d.parent + d.V ≤ s₀.frontier)
    (hfr_dep : d.depth + d.V ≤ s₀.frontier) (hfr_rep : d.rep + d.V ≤ s₀.frontier)
    (hfr_op : d.origPos + d.Tlen ≤ s₀.frontier) (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ac : d.adjChar + sc.E ≤ s₀.frontier) (hfr_ad : d.adjDst + sc.E ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hfr_sc : sc.scBase + mawScratchSize d.V sc.E ≤ s₀.frontier)
    (hfit_vals : ∀ p < sc.E, Fits w (s₀.mem (d.adjChar + p)))
    (hfit_opv : ∀ p < d.Tlen, Fits w (s₀.mem (d.origPos + p)))
    (hfit_T : Fits w d.Tlen)
    (hfit_out : Fits w (s₀.frontier +
      3 * (Memory.spec 0).clientResult s₀ (runB11Pipeline ((d, sc), σ)) + 3 * sc.E + 3))
    (hfit5 : Fits w 5) :
    let s' := (Memory.spec 0).clientState s₀ (runB11Pipeline ((d, sc), σ))
    let cnt := (Memory.spec 0).clientResult s₀ (runB11Pipeline ((d, sc), σ))
    B11PipelineSafe w ((d, sc), σ) s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (runB11Pipeline ((d, sc), σ))) ∧
      memoryCost (runB11Pipeline ((d, sc), σ)) s₀ ≤ 16 * d.V + 27 * sc.E + 3 + 6 * cnt ∧
      s'.frontier = s₀.frontier + 3 * cnt ∧
      (∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
        s'.mem a = s₀.mem a) ∧
      ∃ c0 c1, cnt = c0 + c1 ∧
        (∀ t < c0,
          s'.mem (s₀.frontier + 3 * t) = 0 ∧
          s'.mem (s₀.frontier + 3 * t + 1) = 0 ∧
          s'.mem (s₀.frontier + 3 * t + 2) < σ ∧
          (∀ p, s₀.mem (d.adjHead + 0) ≤ p → p < s₀.mem (d.adjHead + 1) →
            s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 →
            s₀.mem (d.adjChar + p) ≠ s'.mem (s₀.frontier + 3 * t + 2))) ∧
        (∀ t₁ t₂, t₁ < t₂ → t₂ < c0 →
          s'.mem (s₀.frontier + 3 * t₁ + 2) < s'.mem (s₀.frontier + 3 * t₂ + 2)) ∧
        (∀ c < σ,
          (∀ p, s₀.mem (d.adjHead + 0) ≤ p → p < s₀.mem (d.adjHead + 1) →
            s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 → s₀.mem (d.adjChar + p) ≠ c) →
          ∃ t < c0, s'.mem (s₀.frontier + 3 * t + 2) = c) ∧
        ∃ pair1 : ℕ → ℕ × ℕ,
          (∀ t < c1,
            let v := (pair1 t).1
            let b := (pair1 t).2
            let p := s₀.mem (d.parent + v)
            let prefLen := s₀.mem (d.depth + p) + 1
            1 ≤ v ∧ v < d.V ∧ s₀.mem (d.sepFlag + v) = 0 ∧ s₀.mem (d.cls + v) = 3 ∧
            (∃ q, s₀.mem (d.adjHead + p) ≤ q ∧ q < s₀.mem (d.adjHead + (p + 1)) ∧
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 ∧
              s₀.mem (d.cls + s₀.mem (d.adjDst + q)) = 3 ∧
              s₀.mem (d.adjChar + q) = b) ∧
            (∀ q, s₀.mem (d.adjHead + v) ≤ q → q < s₀.mem (d.adjHead + (v + 1)) →
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b) ∧
            s'.mem (s₀.frontier + 3 * (c0 + t)) =
              s₀.mem (d.origPos + (d.Tlen - s₀.mem (d.rep + v) - prefLen)) ∧
            s'.mem (s₀.frontier + 3 * (c0 + t) + 1) = prefLen ∧
            s'.mem (s₀.frontier + 3 * (c0 + t) + 2) = b) ∧
          (∀ t₁ t₂, t₁ < t₂ → t₂ < c1 →
            (pair1 t₁).1 < (pair1 t₂).1 ∨
            ((pair1 t₁).1 = (pair1 t₂).1 ∧ (pair1 t₁).2 < (pair1 t₂).2)) ∧
          (∀ v b, 1 ≤ v → v < d.V → s₀.mem (d.sepFlag + v) = 0 → s₀.mem (d.cls + v) = 3 →
            (∃ q, s₀.mem (d.adjHead + s₀.mem (d.parent + v)) ≤ q ∧
              q < s₀.mem (d.adjHead + (s₀.mem (d.parent + v) + 1)) ∧
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 ∧
              s₀.mem (d.cls + s₀.mem (d.adjDst + q)) = 3 ∧
              s₀.mem (d.adjChar + q) = b) →
            (∀ q, s₀.mem (d.adjHead + v) ≤ q → q < s₀.mem (d.adjHead + (v + 1)) →
              s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b) →
            ∃ t < c1, pair1 t = (v, b)) := by
  dsimp only
  set uH := sc.scBase
  set uC := uH + (d.V + 1)
  set l3H := uC + sc.E
  set l3C := l3H + (d.V + 1)
  set fd0 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, uH, uC, 0, d.V, sc.E⟩
  set fd1 : FilterEdgesArgs :=
    ⟨d.adjHead, d.adjChar, d.adjDst, d.sepFlag, d.cls, l3H, l3C, 3, d.V, sc.E⟩
  obtain ⟨s₁, hs₁_def⟩ :
      ∃ s₁, (Memory.spec 0).clientState s₀ (filterEdgesProg fd0) = s₁ := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂_def⟩ :
      ∃ s₂, (Memory.spec 0).clientState s₁ (filterEdgesProg fd1) = s₂ := ⟨_, rfl⟩
  set uRootHi := s₂.mem (uH + 1)
  set gd0 : GapEmitArgs := ⟨uC, 0, uRootHi, σ⟩
  obtain ⟨s₃, hs₃_def⟩ :
      ∃ s₃, (Memory.spec 0).clientState s₂ (gapEmitProg gd0) = s₃ := ⟨_, rfl⟩
  obtain ⟨c0, hc0_def⟩ :
      ∃ c0, (Memory.spec 0).clientResult s₂ (gapEmitProg gd0) = c0 := ⟨_, rfl⟩
  set dd1 : DiffLoopArgs := ⟨d.V, d.Tlen, 3, d.sepFlag, d.parent, d.depth, d.rep, d.origPos, d.cls,
    uH, uC, l3H, l3C⟩
  obtain ⟨s₄, hs₄_def⟩ :
      ∃ s₄, (Memory.spec 0).clientState s₃ (emitDiffLoopProg dd1) = s₄ := ⟨_, rfl⟩
  obtain ⟨c1, hc1_def⟩ :
      ∃ c1, (Memory.spec 0).clientResult s₃ (emitDiffLoopProg dd1) = c1 := ⟨_, rfl⟩
  have hst_all : (Memory.spec 0).clientState s₀ (runB11Pipeline ((d, sc), σ)) = s₄ := by
    unfold runB11Pipeline; dsimp only
    rw [clientState_bind, hs₁_def, clientState_bind, hs₂_def, clientState_bind_read,
      clientState_bind, hs₃_def, clientState_bind, hs₄_def, clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (runB11Pipeline ((d, sc), σ)) = c0 + c1 := by
    unfold runB11Pipeline; dsimp only
    rw [clientResult_bind, hs₁_def, clientResult_bind, hs₂_def, clientResult_bind_read,
      clientResult_bind, hs₃_def, hc0_def, clientResult_bind, hs₄_def, hc1_def,
      clientResult_pure]
  have hfit_fr : ∀ m ≤ s₀.frontier + 3 * (c0 + c1) + 3 * sc.E + 3, Fits w m :=
    fun _ hm => (hres_all ▸ hfit_out).of_le hm
  obtain ⟨hsf0, hsf1, hv0, hv1, hmc0, hmc1, hs2_fr, hs2_out, huH0, huH_mono, hu_end_le,
    hu_fwd, hu_bwd, hu_sort, hl3H0, hl3H_mono, hl3_end_le, hl3_fwd, hl3_bwd, hl3_sort,
    huRoot_lt_sig, hl3_fit⟩ :=
    runB11Pipeline_filters d sc hV1 hah0 hah_mono hah_end hadj_lt hadj_sort hroot_lt_sig hdisj
      hfr_sf hfr_ah hfr_ac hfr_ad hfr_cls hfr_sc hfit_vals (hfit_fr _ (by omega)) hfit5
  rw [hs₁_def] at hsf1 hv1 hmc1 hs2_fr hs2_out huH0 huH_mono hu_end_le hu_fwd hu_bwd hu_sort
  rw [hs₁_def] at hl3H0 hl3H_mono hl3_end_le hl3_fwd hl3_bwd hl3_sort huRoot_lt_sig hl3_fit
  rw [hs₂_def] at hs2_fr hs2_out huH0 huH_mono hu_end_le hu_fwd hu_bwd hu_sort
  rw [hs₂_def] at hl3H0 hl3H_mono hl3_end_le hl3_fwd hl3_bwd hl3_sort huRoot_lt_sig hl3_fit
  have ⟨hd_sf, hd_par, hd_dep, hd_rep, hd_op, hd_ah, hd_ac, hd_ad, hd_cls⟩ := hdisj
  dsimp only [mawScratchSize] at hd_sf hd_par hd_dep hd_rep hd_op hd_ah hd_ac hd_ad hd_cls hfr_sc
  have huRoot_le : uRootHi ≤ sc.E :=
    le_trans (head_mono_le huH_mono hV1 le_rfl) hu_end_le
  have huRoot_sort : ∀ j₁ j₂, 0 ≤ j₁ → j₁ < j₂ → j₂ < uRootHi →
      s₂.mem (uC + j₁) < s₂.mem (uC + j₂) := fun j₁ j₂ _ h12 h2 =>
    hu_sort 0 hV1 j₁ j₂ (by rw [huH0]; omega) h12 h2
  have hsig_eq : σ = uRootHi + c0 := by
    set w0 := max w (s₀.frontier + 3 * σ + 3 + uC + sc.E + 4)
    have hfw0 : ∀ m ≤ s₀.frontier + 3 * σ + 3 + uC + sc.E + 4, Fits w0 m := fun m hm =>
      lt_of_le_of_lt hm (lt_of_le_of_lt (le_max_right _ _) Nat.lt_two_pow_self)
    have hg0 := gapEmitProg_spec (w := w0) gd0 (s₀ := s₂) (Nat.zero_le _)
      (by dsimp only [gd0]; rw [hs2_fr]; omega) (fun j _ hj => huRoot_lt_sig j hj)
      huRoot_sort (hfw0 _ (by dsimp only [gd0]; omega)) (hfw0 _ (by dsimp only [gd0]; omega))
      (hfw0 _ (by dsimp only [gd0]; rw [hs2_fr]; omega)) (hfw0 _ (by omega))
    have h := hg0.2.2.2.1; dsimp only [gd0] at h; rw [Nat.sub_zero, hc0_def] at h; exact h
  -- Step 3: `gapEmitProg`
  obtain ⟨hsf_g, hv_g, hmc_g, _, _, hfr_g, hframe_g, hg_fwd, hg_bwd, hg_sort⟩ :=
    gapEmitProg_spec (w := w) gd0 (s₀ := s₂) (Nat.zero_le _)
      (by dsimp only [gd0]; rw [hs2_fr]; omega) (fun j _ hj => huRoot_lt_sig j hj)
      huRoot_sort (hfit_fr _ (by dsimp only [gd0]; omega))
      (hfit_fr _ (by dsimp only [gd0]; omega))
      (hfit_fr _ (by dsimp only [gd0]; rw [hs2_fr]; omega))
      (hfit5.of_le (by omega))
  rw [hc0_def] at hmc_g
  rw [hs₃_def] at hframe_g
  rw [hs₃_def, hc0_def] at hfr_g hg_fwd hg_bwd hg_sort
  dsimp only [gd0] at hmc_g hfr_g hframe_g hg_fwd hg_bwd hg_sort
  have hs3_fr : s₃.frontier = s₀.frontier + 3 * c0 := by rw [hfr_g, hs2_fr]
  have hs3_s2 : ∀ a < s₀.frontier, s₃.mem a = s₂.mem a := fun a ha =>
    hframe_g a (by rw [hs2_fr]; exact ha)
  have hs3_out : ∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₃.mem a = s₀.mem a := fun a ha hns => (hs3_s2 a ha).trans (hs2_out a hns)
  -- Step 4: `emitDiffLoopProg` (`l3 \ u`, `targetCls = 3`)
  obtain ⟨hsf_d, hv_d, hmc_d, hfr_d, hframe_d, pair1, h1_fwd_e, h1_sort_e, h1_bwd_e⟩ :=
    emitDiffLoopProg_spec (w := w) (E := sc.E) dd1 (s₀ := s₃) hV1 (by rw [hs3_fr]; omega)
      (by dsimp only [dd1]; rw [hs3_fr]; omega) (by dsimp only [dd1]; rw [hs3_fr]; omega)
      (by dsimp only [dd1]; rw [hs3_fr]; omega) (by dsimp only [dd1]; rw [hs3_fr]; omega)
      (by dsimp only [dd1]; rw [hs3_fr]; omega) (by dsimp only [dd1]; rw [hs3_fr]; omega)
      (by dsimp only [dd1]; rw [hs3_fr]; omega) (by dsimp only [dd1]; rw [hs3_fr]; omega)
      (by dsimp only [dd1]; rw [hs3_fr]; omega) (by dsimp only [dd1]; rw [hs3_fr]; omega)
      (fun v hv => by
        dsimp only [dd1] at hv ⊢
        rw [hs3_out _ (add_lt_of_add_le hfr_par hv) (not_mem_interval_of_disj hdisj.par hv)]
        exact hpar_lt v hv)
      (fun v hv => by
        dsimp only [dd1] at hv ⊢
        rw [hs3_s2 (uH + v) (by omega), hs3_s2 (uH + (v + 1)) (by omega)]; exact huH_mono v hv)
      (by dsimp only [dd1]; rw [hs3_s2 (uH + d.V) (by omega)]; exact hu_end_le)
      (fun v hv => by
        dsimp only [dd1] at hv ⊢
        rw [hs3_s2 (l3H + v) (by omega), hs3_s2 (l3H + (v + 1)) (by omega)]; exact hl3H_mono v hv)
      (by dsimp only [dd1]; rw [hs3_s2 (l3H + d.V) (by omega)]; exact hl3_end_le)
      (fun v hv j₁ j₂ h1 h12 h2 => by
        dsimp only [dd1] at hv h1 h2 ⊢
        rw [hs3_s2 (uH + v) (by omega)] at h1; rw [hs3_s2 (uH + (v + 1)) (by omega)] at h2
        have hj2E : j₂ < sc.E := lt_of_lt_of_le h2
          (le_trans (head_mono_le huH_mono (show v + 1 ≤ d.V by omega) le_rfl) hu_end_le)
        rw [hs3_s2 (uC + j₁) (by omega), hs3_s2 (uC + j₂) (by omega)]
        exact hu_sort v hv j₁ j₂ h1 h12 h2)
      (fun v hv i₁ i₂ h1 h12 h2 => by
        dsimp only [dd1] at hv h1 h2 ⊢
        rw [hs3_s2 (l3H + v) (by omega)] at h1; rw [hs3_s2 (l3H + (v + 1)) (by omega)] at h2
        have hi2E : i₂ < sc.E := lt_of_lt_of_le h2
          (le_trans (head_mono_le hl3H_mono (show v + 1 ≤ d.V by omega) le_rfl) hl3_end_le)
        rw [hs3_s2 (l3C + i₁) (by omega), hs3_s2 (l3C + i₂) (by omega)]
        exact hl3_sort v hv i₁ i₂ h1 h12 h2)
      (fun v hv1 hv _ => by
        dsimp only [dd1] at hv ⊢
        have hp_lt := hpar_lt v hv
        rw [hs3_out _ (add_lt_of_add_le hfr_rep hv) (not_mem_interval_of_disj hdisj.rep hv),
          hs3_out _ (add_lt_of_add_le hfr_par hv) (not_mem_interval_of_disj hdisj.par hv),
          hs3_out _ (add_lt_of_add_le hfr_dep hp_lt) (not_mem_interval_of_disj hdisj.dep hp_lt)]
        exact hpref_bd v hv1 hv)
      (hfit_fr _ (by dsimp only [dd1]; omega)) (hfit_fr _ (by dsimp only [dd1]; omega))
      (hfit_fr _ (by dsimp only [dd1]; omega)) (hfit_fr _ (by dsimp only [dd1]; omega))
      (hfit_fr _ (by dsimp only [dd1]; omega)) (hfit_fr _ (by dsimp only [dd1]; omega))
      (hfit_fr _ (by dsimp only [dd1]; omega)) (hfit_fr _ (by dsimp only [dd1]; omega))
      (hfit_fr _ (by dsimp only [dd1]; omega)) (hfit_fr _ (by dsimp only [dd1]; omega))
      (fun i hi => by
        dsimp only [dd1] at hi ⊢
        rw [hs3_s2 (l3H + d.V) (by omega)] at hi
        have hiE : i < sc.E := lt_of_lt_of_le hi hl3_end_le
        rw [hs3_s2 (l3C + i) (by omega)]; exact hl3_fit i hi)
      (fun p hp => by
        dsimp only [dd1] at hp ⊢
        rw [hs3_out _ (add_lt_of_add_le hfr_op hp) (not_mem_interval_of_disj hdisj.op hp)]
        exact hfit_opv p hp)
      hfit_T (hfit_fr _ (by omega))
      (hfit_fr _ (by rw [hs3_fr, hc1_def]; omega)) (hfit5.of_le (by omega))
  rw [hc1_def] at hmc_d h1_sort_e h1_bwd_e
  rw [hs₄_def] at hframe_d
  rw [hs₄_def, hc1_def] at hfr_d h1_fwd_e
  have hs4_fr : s₄.frontier = s₀.frontier + 3 * (c0 + c1) := by rw [hfr_d, hs3_fr]; omega
  have hs4_seg0 : ∀ a, s₀.frontier ≤ a → a < s₀.frontier + 3 * c0 → s₄.mem a = s₃.mem a :=
    fun a _ ha => hframe_d a (by rw [hs3_fr]; omega)
  have hs4_out : ∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
      s₄.mem a = s₀.mem a := fun a ha hns =>
    (hframe_d a (by rw [hs3_fr]; omega)).trans (hs3_out a ha hns)
  refine ⟨by
      unfold B11PipelineSafe; dsimp only
      rw [hs₁_def, hs₂_def, hs₃_def, hc0_def, hc1_def]
      exact ⟨hfit5, hfit_fr _ (by dsimp only [mawScratchSize]; omega), hfit_fr _ (by omega),
        hsf0, hsf1, hsf_g, hsf_d⟩,
    by unfold runB11Pipeline; dsimp only
       refine validHistory_bind_step hv0 ?_; rw [hs₁_def]
       refine validHistory_bind_step hv1 ?_; rw [hs₂_def]
       refine validHistory_read_bind (by rw [hs2_fr]; omega) ?_
       refine validHistory_bind_step hv_g ?_; rw [hs₃_def]
       exact validHistory_bind_step hv_d (validHistory_pure w _ _),
    by rw [hres_all]; unfold runB11Pipeline; dsimp only
       rw [memoryCost_bind', hs₁_def, memoryCost_bind', hs₂_def, memoryCost_bind',
         memoryCost_read, clientResult_read, clientState_read, memoryCost_bind', hs₃_def,
         memoryCost_bind', memoryCost_pure]
       change memoryCost (filterEdgesProg fd0) s₀ + (memoryCost (filterEdgesProg fd1) s₁ +
         (1 + (memoryCost (gapEmitProg gd0) s₂ + (memoryCost (emitDiffLoopProg dd1) s₃ + 0)))) ≤ _
       dsimp only [fd0, fd1, gd0, dd1, uH, uC, l3H, l3C] at hmc0 hmc1 hmc_g hmc_d ⊢
       rw [Nat.sub_zero] at hmc_g; omega,
    by rw [hst_all, hres_all]; exact hs4_fr,
    fun a ha hns => by rw [hst_all]; exact hs4_out a ha hns,
    c0, c1, hres_all,
    fun t ht => by
      rw [hst_all]
      obtain ⟨h0, h1, hlt, hne⟩ := hg_fwd t ht
      rw [hs2_fr] at h0 h1 hlt hne
      rw [hs4_seg0 _ (by omega) (by omega), hs4_seg0 _ (by omega) (by omega),
        hs4_seg0 _ (by omega) (by omega)]
      refine ⟨h0, h1, hlt, fun p hp1 hp2 hsf => ?_⟩
      obtain ⟨q, hq1, hq2, hqc⟩ := hu_bwd 0 hV1 p hp1 hp2 hsf
      rw [huH0] at hq1
      have h := hne q hq1 hq2
      rw [hqc] at h; exact h,
    fun t₁ t₂ h12 h2 => by
      rw [hst_all, hs4_seg0 _ (by omega) (by omega), hs4_seg0 _ (by omega) (by omega)]
      have h := hg_sort t₁ t₂ h12 h2; rw [hs2_fr] at h; exact h,
    fun c hc hno => by
      rw [hst_all]
      obtain ⟨t, ht, hteq⟩ := hg_bwd c hc fun j hj1 hj2 heq => by
        obtain ⟨p, hp1, hp2, hsf, hpc⟩ := hu_fwd 0 hV1 j (by rw [huH0]; exact hj1) hj2
        exact hno p hp1 hp2 hsf (hpc.symm.trans heq)
      rw [hs2_fr] at hteq
      exact ⟨t, ht, by rw [hs4_seg0 _ (by omega) (by omega)]; exact hteq⟩,
    pair1,
    fun t ht => by
      rw [hst_all]
      obtain ⟨hdp, hm0, hm1, hm2⟩ := h1_fwd_e t ht
      dsimp only [dd1] at hdp hm0 hm1 hm2
      obtain ⟨hv1, hv_lt, hsfv, hclv, ⟨i, hi1, hi2, hbi⟩, hne_j⟩ := hdp
      dsimp only at hv_lt hsfv hclv hi1 hi2 hbi hne_j
      set v := (pair1 t).1; set b := (pair1 t).2
      rw [hs3_out _ (add_lt_of_add_le hfr_sf hv_lt)
        (not_mem_interval_of_disj hdisj.sf hv_lt)] at hsfv
      rw [hs3_out _ (add_lt_of_add_le hfr_cls hv_lt)
        (not_mem_interval_of_disj hdisj.cls hv_lt)] at hclv
      have hp_lt := hpar_lt v hv_lt
      set p := s₀.mem (d.parent + v)
      have hp_eq : s₃.mem (d.parent + v) = p :=
        hs3_out _ (add_lt_of_add_le hfr_par hv_lt) (not_mem_interval_of_disj hdisj.par hv_lt)
      rw [hp_eq, hs3_s2 (l3H + p) (by omega)] at hi1
      rw [hp_eq, hs3_s2 (l3H + (p + 1)) (by omega)] at hi2
      have hiE : i < sc.E := lt_of_lt_of_le hi2
        (le_trans (head_mono_le hl3H_mono (show p + 1 ≤ d.V by omega) le_rfl) hl3_end_le)
      rw [hs3_s2 (l3C + i) (by omega)] at hbi
      obtain ⟨q, hq1, hq2, hsfz, hclz, hqe⟩ := hl3_fwd p hp_lt i hi1 hi2
      have hpref_eq : s₃.mem (d.depth + s₃.mem (d.parent + v)) + 1 = s₀.mem (d.depth + p) + 1 := by
        rw [hp_eq, hs3_out _ (add_lt_of_add_le hfr_dep hp_lt)
          (not_mem_interval_of_disj hdisj.dep hp_lt)]
      have hrep_eq : s₃.mem (d.rep + v) = s₀.mem (d.rep + v) :=
        hs3_out _ (add_lt_of_add_le hfr_rep hv_lt) (not_mem_interval_of_disj hdisj.rep hv_lt)
      have hpref_le := hpref_bd v hv1 hv_lt
      have hpos_lt : d.Tlen - s₀.mem (d.rep + v) - (s₀.mem (d.depth + p) + 1) < d.Tlen := by omega
      have hidx0 : s₀.frontier + 3 * (c0 + t) = s₃.frontier + 3 * t := by rw [hs3_fr]; omega
      have hidx1 : s₀.frontier + 3 * (c0 + t) + 1 = s₃.frontier + 3 * t + 1 := by rw [hs3_fr]; omega
      have hidx2 : s₀.frontier + 3 * (c0 + t) + 2 = s₃.frontier + 3 * t + 2 := by rw [hs3_fr]; omega
      refine ⟨hv1, hv_lt, hsfv, hclv, ⟨q, hq1, hq2, hsfz, hclz, hqe.symm.trans hbi⟩,
        fun q' hq1' hq2' hsf' => by
          obtain ⟨j, hj1, hj2, hjc⟩ := hu_bwd v hv_lt q' hq1' hq2' hsf'
          have hjE : j < sc.E := lt_of_lt_of_le hj2
            (le_trans (head_mono_le huH_mono (show v + 1 ≤ d.V by omega) le_rfl) hu_end_le)
          have h := hne_j j (by rw [hs3_s2 (uH + v) (by omega)]; exact hj1)
            (by rw [hs3_s2 (uH + (v + 1)) (by omega)]; exact hj2)
          rw [hs3_s2 (uC + j) (by omega), hjc] at h; exact h,
        by rw [hidx0, hm0, hpref_eq, hrep_eq,
             hs3_out _ (add_lt_of_add_le hfr_op hpos_lt)
               (not_mem_interval_of_disj hdisj.op hpos_lt)],
        by rw [hidx1, hm1, hpref_eq],
        by rw [hidx2, hm2]⟩,
    h1_sort_e,
    fun v b hv1 hv_lt hsfv hclv ⟨q, hq1, hq2, hsfz, hclz, hqc⟩ hno => by
      have hp_lt := hpar_lt v hv_lt
      set p := s₀.mem (d.parent + v)
      obtain ⟨i, hi1, hi2, hic⟩ := hl3_bwd p hp_lt q hq1 hq2 hsfz hclz
      have hiE : i < sc.E := lt_of_lt_of_le hi2
        (le_trans (head_mono_le hl3H_mono (show p + 1 ≤ d.V by omega) le_rfl) hl3_end_le)
      have hdp : isDiffLoopPair dd1 s₃.mem v b := by
        dsimp only [isDiffLoopPair_iff, dd1]
        refine ⟨hv1, hv_lt,
          by rw [hs3_out _ (add_lt_of_add_le hfr_sf hv_lt)
               (not_mem_interval_of_disj hdisj.sf hv_lt)]; exact hsfv,
          by rw [hs3_out _ (add_lt_of_add_le hfr_cls hv_lt)
               (not_mem_interval_of_disj hdisj.cls hv_lt)]; exact hclv,
          ⟨i, by rw [hs3_out _ (add_lt_of_add_le hfr_par hv_lt)
                   (not_mem_interval_of_disj hdisj.par hv_lt),
                   hs3_s2 (l3H + p) (by omega)]; exact hi1,
            by rw [hs3_out _ (add_lt_of_add_le hfr_par hv_lt)
                 (not_mem_interval_of_disj hdisj.par hv_lt),
                 hs3_s2 (l3H + (p + 1)) (by omega)]; exact hi2,
            by rw [hs3_s2 (l3C + i) (by omega), hic, hqc]⟩,
          fun j hj1 hj2 heq => by
            rw [hs3_s2 (uH + v) (by omega)] at hj1; rw [hs3_s2 (uH + (v + 1)) (by omega)] at hj2
            have hjE : j < sc.E := lt_of_lt_of_le hj2
              (le_trans (head_mono_le huH_mono (show v + 1 ≤ d.V by omega) le_rfl) hu_end_le)
            rw [hs3_s2 (uC + j) (by omega)] at heq
            obtain ⟨q', hq1', hq2', hsf', hpc'⟩ := hu_fwd v hv_lt j hj1 hj2
            exact hno q' hq1' hq2' hsf' (hpc'.symm.trans heq)⟩
      exact h1_bwd_e v b hdp⟩

/-- **Complete Output-Sensitive Specification of `runB11Pipeline`**:
Runs in `≤ 16 * V + 27 * E + 3 + 6 * cnt` memory operations with zero extra working space beyond
`s₀.frontier` (even for polynomial alphabets `σ`, since `σ = uRootHi + c0 ≤ E + cnt`), preserves
every address below `s₀.frontier` outside `[sc.scBase, sc.scBase + size)`, and appends `3 * cnt`
triple words starting at `s₀.frontier` whose `decodeMawTriples` image is duplicate-free and equals
`{w ∈ mawFamily S (fun _ => true) | ∀ c ∈ w, c < σ}`. -/
theorem runB11Pipeline_spec {w k σ : ℕ} [Nonempty (Fin k)]
    {S : Fin k → List ℕ} {seps : Fin k → ℕ}
    (d : Case1EmitArgs) (sc : MawScratchArgs) {s₀ : Memory.State}
    (hchar : ∀ i, ∀ c ∈ S i, c < σ) (hsep_ge : ∀ i, σ ≤ seps i)
    (hsep : HasUniqueEndMarkers (appendSeps S seps) seps)
    (hD : MawDawgState S seps d sc.E s₀.mem)
    (hdisj : MawScratchDisjoint d sc)
    (hcls_three : ∀ v < d.V, s₀.mem (d.cls + v) = 3 ↔
      dawgReachable (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) seps
        (rawDawgEdges (concatStrings (appendSeps S seps)).reverse
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (buildLCPTree (concatStrings (appendSeps S seps)).length
            (suffixArray (concatStrings (appendSeps S seps)).reverse)
            (lcpArray (concatStrings (appendSeps S seps)).reverse
              (suffixArray (concatStrings (appendSeps S seps)).reverse)))) v ∧
      ∀ i, shortestNodeStr (concatStrings (appendSeps S seps)).reverse
        (buildLCPTree (concatStrings (appendSeps S seps)).length
          (suffixArray (concatStrings (appendSeps S seps)).reverse)
          (lcpArray (concatStrings (appendSeps S seps)).reverse
            (suffixArray (concatStrings (appendSeps S seps)).reverse))) v <:+: S i)
    (hfr_pos : 1 ≤ s₀.frontier)
    (hfr_sf : d.sepFlag + d.V ≤ s₀.frontier) (hfr_par : d.parent + d.V ≤ s₀.frontier)
    (hfr_dep : d.depth + d.V ≤ s₀.frontier) (hfr_rep : d.rep + d.V ≤ s₀.frontier)
    (hfr_op : d.origPos + d.Tlen ≤ s₀.frontier) (hfr_ah : d.adjHead + (d.V + 1) ≤ s₀.frontier)
    (hfr_ac : d.adjChar + sc.E ≤ s₀.frontier) (hfr_ad : d.adjDst + sc.E ≤ s₀.frontier)
    (hfr_cls : d.cls + d.V ≤ s₀.frontier)
    (hfr_sc : sc.scBase + mawScratchSize d.V sc.E ≤ s₀.frontier)
    (hfit_vals : ∀ p < sc.E, Fits w (s₀.mem (d.adjChar + p)))
    (hfit_opv : ∀ p < d.Tlen, Fits w (s₀.mem (d.origPos + p)))
    (hfit_T : Fits w d.Tlen)
    (hfit_out : Fits w (s₀.frontier +
      3 * (Memory.spec 0).clientResult s₀ (runB11Pipeline ((d, sc), σ)) + 3 * sc.E + 3))
    (hfit5 : Fits w 5) :
    let s' := (Memory.spec 0).clientState s₀ (runB11Pipeline ((d, sc), σ))
    let cnt := (Memory.spec 0).clientResult s₀ (runB11Pipeline ((d, sc), σ))
    let out := decodeMawTriples (concatStrings S) (readMemSlice s'.mem s₀.frontier (3 * cnt))
    B11PipelineSafe w ((d, sc), σ) s₀ ∧
      (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (runB11Pipeline ((d, sc), σ))) ∧
      memoryCost (runB11Pipeline ((d, sc), σ)) s₀ ≤ 16 * d.V + 27 * sc.E + 3 + 6 * cnt ∧
      s'.frontier = s₀.frontier + 3 * cnt ∧
      (∀ a < s₀.frontier, ¬(sc.scBase ≤ a ∧ a < sc.scBase + mawScratchSize d.V sc.E) →
        s'.mem a = s₀.mem a) ∧
      out.Nodup ∧
      (∀ w, w ∈ out ↔ w ∈ mawFamily S (fun _ => true) ∧ ∀ c ∈ w, c < σ) := by
  dsimp only
  set S' := appendSeps S seps
  set T' := concatStrings S'
  set sa := suffixArray T'.reverse
  set tTree := buildLCPTree T'.length sa (lcpArray T'.reverse sa) with ht_def
  set raw := rawDawgEdges T'.reverse sa tTree
  set pruned := prunedDawgEdges T'.reverse tTree seps raw
  obtain ⟨hV1, hpar_lt, hadj_lt, hpref_bd⟩ := dawgState_basic_bounds hD
  have hiso := spine_pruning_isomorphism hsep (isSuffixArray_suffixArray T'.reverse)
  dsimp only at hiso; rw [← ht_def] at hiso
  have hroot_reach : dawgReachable T'.reverse tTree seps raw 0 := ⟨[], .nil 0⟩
  have hsep0_iff : ∀ v < d.V, s₀.mem (d.sepFlag + v) = 0 ↔
      isSepNodeBool T'.reverse tTree seps v = false := fun v hv => by
    rw [hD.hsep v hv]; cases isSepNodeBool T'.reverse tTree seps v <;> simp
  have hroot_lt_sig : ∀ p, s₀.mem (d.adjHead + 0) ≤ p → p < s₀.mem (d.adjHead + 1) →
      s₀.mem (d.sepFlag + s₀.mem (d.adjDst + p)) = 0 → s₀.mem (d.adjChar + p) < σ :=
    fun p hp1 hp2 hsf => by
      obtain ⟨hpr, hz_lt⟩ := hD.hadj_fwd 0 hV1 p hp1 hp2
      exact edge_char_lt_of_nonsep_dst hchar hsep hroot_reach hpr ((hsep0_iff _ hz_lt).mp hsf)
  obtain ⟨hsafe, hval, hmc, hfr, hframe, c0, c1, hcnt, hs0_fwd, hs0_sort, hs0_bwd,
    pair1, hs1_fwd, hs1_sort, hs1_bwd⟩ :=
    runB11Pipeline_run d sc hV1 hD.hah0 hD.hah_mono hD.hah_end hpar_lt hadj_lt hD.hadj_sort
      hpref_bd hroot_lt_sig hdisj hfr_pos hfr_sf hfr_par hfr_dep hfr_rep hfr_op hfr_ah hfr_ac
      hfr_ad hfr_cls hfr_sc hfit_vals hfit_opv hfit_T hfit_out hfit5
  have hno_pruned : ∀ u < d.V, ∀ b,
      (∀ q, s₀.mem (d.adjHead + u) ≤ q → q < s₀.mem (d.adjHead + (u + 1)) →
        s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b) →
      ∀ z, (u, b, z) ∈ pruned → isSepNodeBool T'.reverse tTree seps z = true :=
    fun u hu b hno z hpr => by
      by_contra hfl
      have hnsz : isSepNodeBool T'.reverse tTree seps z = false := by
        cases hb' : isSepNodeBool T'.reverse tTree seps z
        · rfl
        · exact absurd hb' hfl
      obtain ⟨p, hp1, hp2, hpc, hpd⟩ := hD.hadj_bwd u hu b z hpr
      have hz_lt : z < d.V := hpd ▸ (hD.hadj_fwd u hu p hp1 hp2).2
      exact hno p hp1 hp2 (by rw [hpd, hsep0_iff z hz_lt]; exact hnsz) hpc
  have hno_mem : ∀ u < d.V, ∀ b,
      (∀ z, (u, b, z) ∈ pruned → isSepNodeBool T'.reverse tTree seps z = true) →
      ∀ q, s₀.mem (d.adjHead + u) ≤ q → q < s₀.mem (d.adjHead + (u + 1)) →
        s₀.mem (d.sepFlag + s₀.mem (d.adjDst + q)) = 0 → s₀.mem (d.adjChar + q) ≠ b :=
    fun u hu b hall q hq1 hq2 hsf heq => by
      obtain ⟨hpr, hz_lt⟩ := hD.hadj_fwd u hu q hq1 hq2
      rw [heq] at hpr
      have htr := hall _ hpr
      rw [(hsep0_iff _ hz_lt).mp hsf] at htr; cases htr
  have hdec := b11_stream_decode_exact (S := S) (seps := seps)
    (origPos := fun p => s₀.mem (d.origPos + p))
    (mem := ((Memory.spec 0).clientState s₀ (runB11Pipeline ((d, sc), σ))).mem)
    (outBase := s₀.frontier) (c0 := c0) (c1 := c1) hchar hsep_ge hsep hD.horig
    (fun t ht => by
      obtain ⟨h0, h1, hlt, hno⟩ := hs0_fwd t ht
      exact ⟨h0, h1, hlt, hno_pruned 0 hV1 _ hno⟩)
    hs0_sort
    (fun c hc hno => hs0_bwd c hc (hno_mem 0 hV1 c hno))
    ⟨pair1,
      fun t ht => by
        obtain ⟨hv1, hv_lt, hsfv, hclv, ⟨q, hq1, hq2, hsfz, hclz, hqc⟩, hno, hm0, hm1, hm2⟩ :=
          hs1_fwd t ht
        obtain ⟨hrv, hall_v⟩ := (hcls_three _ hv_lt).mp hclv
        have hp_lt := hpar_lt _ hv_lt
        obtain ⟨hpr, hz_lt⟩ := hD.hadj_fwd _ hp_lt q hq1 hq2
        obtain ⟨_, hall_z⟩ := (hcls_three _ hz_lt).mp hclz
        refine ⟨hv1, hrv, (hsep0_iff _ hv_lt).mp hsfv, hall_v,
          ⟨_, by rw [← hD.hpar _ hv_lt, ← hqc]; exact hpr, (hsep0_iff _ hz_lt).mp hsfz, hall_z⟩,
          hno_pruned _ hv_lt _ hno,
          by rw [hm0, hD.hTlen, hD.hrep _ hv_lt, hD.hdep _ hp_lt, hD.hpar _ hv_lt],
          by rw [hm1, hD.hdep _ hp_lt, hD.hpar _ hv_lt], hm2⟩,
      hs1_sort,
      fun v b z hv0 hrv hnsv hall_v hpr hnsz hall_z hno => by
        have hv_lt : v < d.V := hD.hV.symm ▸ (hiso.2.1 v hrv).1
        have hp_lt := hpar_lt v hv_lt
        have hpr' : (s₀.mem (d.parent + v), b, z) ∈ pruned := by rw [hD.hpar v hv_lt]; exact hpr
        obtain ⟨q, hq1, hq2, hqc, hqd⟩ := hD.hadj_bwd _ hp_lt b z hpr'
        have hz_lt : z < d.V := hqd ▸ (hD.hadj_fwd _ hp_lt q hq1 hq2).2
        have hrp : dawgReachable T'.reverse tTree seps raw (s₀.mem (d.parent + v)) := by
          obtain ⟨a, u, hsh⟩ : ∃ a u, shortestNodeStr T'.reverse tTree v = a :: u := by
            cases h : shortestNodeStr T'.reverse tTree v with
            | nil =>
              exfalso; have := hiso.2.2.1 v 0 hrv hroot_reach (by
                rw [familyNodeClass_eq_endPosClass, familyNodeClass_eq_endPosClass, h,
                  shortestNodeStr_zero]); omega
            | cons a u => exact ⟨a, u, rfl⟩
          have hpt := shortestNodeStr_tail_mem_parent hsep hv0 hrv hsh
          dsimp only at hpt; rw [← ht_def, ← hD.hpar v hv_lt] at hpt; exact hpt.1
        have hrz := (hiso.2.2.2.2.1 _ b z hrp).mp hpr' |>.1
        exact hs1_bwd v b hv0 hv_lt ((hsep0_iff v hv_lt).mpr hnsv)
          ((hcls_three v hv_lt).mpr ⟨hrv, hall_v⟩)
          ⟨q, hq1, hq2, by rw [hqd, hsep0_iff z hz_lt]; exact hnsz,
            by rw [hqd]; exact (hcls_three z hz_lt).mpr ⟨hrz, hall_z⟩, hqc⟩
          (hno_mem v hv_lt b hno)⟩
  exact ⟨hsafe, hval, hmc, hfr, hframe, by rw [hcnt]; exact hdec.1,
    fun w => by rw [hcnt]; exact hdec.2 w⟩

end

end Papers.arxiv_2307_01967
