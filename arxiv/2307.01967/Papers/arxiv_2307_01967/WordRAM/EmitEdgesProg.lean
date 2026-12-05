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

public import Papers.arxiv_2307_01967.SuffixTreeDAWG
public import Papers.arxiv_2307_01967.WordRAM.Primitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM DAWG Edge Emission (`emitEdgesProg`)

Certified `Memory.Prog` implementation (`Realizes .exact`, zero local work) of `rawDawgEdges`,
walking suffix-link chains from `primaryParentOf t (invSA sa) y` for each non-root node `y` of
the LCP-interval tree and emitting `(src, char, dst)` triples into parallel output arrays in at
most `6 * V + 5 * |E|` (`≤ 27 * n`) memory operations.

## Main definitions

* `Papers.arxiv_2307_01967.EmitEdgesArgs`, `Papers.arxiv_2307_01967.EmitEdgesDisjoint`:
  descriptor and buffer-disjointness predicate for `emitEdgesProg`.
* `Papers.arxiv_2307_01967.emitEdgesProg`, `Papers.arxiv_2307_01967.EmitEdgesSafe`:
  `Memory.Prog` returning the edge count `|E|` and storing `rawDawgEdges R sa t` into
  `(eSrcBase, eCharBase, eDstBase)`.

## Main results

* `Papers.arxiv_2307_01967.emitEdgesProg_realizes`: `Realizes .exact` with zero local work.
* `Papers.arxiv_2307_01967.emitEdgesProg_spec`: exact 1-to-1 agreement with
  `rawDawgEdges R sa t` in at most `6 * d.V + 5 * (rawDawgEdges R sa t).length` memory ops.
-/

namespace Papers.arxiv_2307_01967

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

public section

/-- Ten-word descriptor for linear-time DAWG edge emission into `(eSrcBase, eCharBase,
eDstBase)`. -/
structure EmitEdgesArgs where
  /-- Reversed string `R[0..n)` base address. -/
  rBase : ℕ
  /-- LCP-tree `depth[0..V)` base address. -/
  depthBase : ℕ
  /-- LCP-tree `parent[0..V)` base address. -/
  parentBase : ℕ
  /-- LCP-tree `rep[0..V)` base address. -/
  repBase : ℕ
  /-- Primary-parent `prim[0..V)` base address. -/
  primBase : ℕ
  /-- Output edge source array `eSrc[0..maxE)` base address. -/
  eSrcBase : ℕ
  /-- Output edge label array `eChar[0..maxE)` base address. -/
  eCharBase : ℕ
  /-- Output edge target array `eDst[0..maxE)` base address. -/
  eDstBase : ℕ
  /-- Number of LCP-tree nodes `V = t.numNodes`. -/
  V : ℕ
  /-- String length `n = R.length`. -/
  n : ℕ

/-- Faithful ten-word encoding of `EmitEdgesArgs`. -/
word_enc_structure encEmitEdgesArgs : EmitEdgesArgs where
  rBase : wordWords, depthBase : wordWords, parentBase : wordWords, repBase : wordWords,
  primBase : wordWords, eSrcBase : wordWords, eCharBase : wordWords, eDstBase : wordWords,
  V : wordWords, n : wordWords

/-- Registered `WordEncoding` for `EmitEdgesArgs`. -/
instance : WordEncoding EmitEdgesArgs := ⟨10, encEmitEdgesArgs⟩

/-- Disjointness of output edge buffers `(eSrc, eChar, eDst)` of capacity `maxE` from all
read-only input buffers and from one another. -/
structure EmitEdgesDisjoint (d : EmitEdgesArgs) (maxE : ℕ) : Prop where
  /-- `rBase` disjoint from `eSrc`, `eChar`, `eDst`. -/
  r_src : d.rBase + d.n ≤ d.eSrcBase ∨ d.eSrcBase + maxE ≤ d.rBase
  /-- `rBase` disjoint from `eChar`. -/
  r_chr : d.rBase + d.n ≤ d.eCharBase ∨ d.eCharBase + maxE ≤ d.rBase
  /-- `rBase` disjoint from `eDst`. -/
  r_dst : d.rBase + d.n ≤ d.eDstBase ∨ d.eDstBase + maxE ≤ d.rBase
  /-- `depth` disjoint from `eSrc`. -/
  d_src : d.depthBase + d.V ≤ d.eSrcBase ∨ d.eSrcBase + maxE ≤ d.depthBase
  /-- `depth` disjoint from `eChar`. -/
  d_chr : d.depthBase + d.V ≤ d.eCharBase ∨ d.eCharBase + maxE ≤ d.depthBase
  /-- `depth` disjoint from `eDst`. -/
  d_dst : d.depthBase + d.V ≤ d.eDstBase ∨ d.eDstBase + maxE ≤ d.depthBase
  /-- `parent` disjoint from `eSrc`. -/
  p_src : d.parentBase + d.V ≤ d.eSrcBase ∨ d.eSrcBase + maxE ≤ d.parentBase
  /-- `parent` disjoint from `eChar`. -/
  p_chr : d.parentBase + d.V ≤ d.eCharBase ∨ d.eCharBase + maxE ≤ d.parentBase
  /-- `parent` disjoint from `eDst`. -/
  p_dst : d.parentBase + d.V ≤ d.eDstBase ∨ d.eDstBase + maxE ≤ d.parentBase
  /-- `rep` disjoint from `eSrc`. -/
  rep_src : d.repBase + d.V ≤ d.eSrcBase ∨ d.eSrcBase + maxE ≤ d.repBase
  /-- `rep` disjoint from `eChar`. -/
  rep_chr : d.repBase + d.V ≤ d.eCharBase ∨ d.eCharBase + maxE ≤ d.repBase
  /-- `rep` disjoint from `eDst`. -/
  rep_dst : d.repBase + d.V ≤ d.eDstBase ∨ d.eDstBase + maxE ≤ d.repBase
  /-- `prim` disjoint from `eSrc`. -/
  pr_src : d.primBase + d.V ≤ d.eSrcBase ∨ d.eSrcBase + maxE ≤ d.primBase
  /-- `prim` disjoint from `eChar`. -/
  pr_chr : d.primBase + d.V ≤ d.eCharBase ∨ d.eCharBase + maxE ≤ d.primBase
  /-- `prim` disjoint from `eDst`. -/
  pr_dst : d.primBase + d.V ≤ d.eDstBase ∨ d.eDstBase + maxE ≤ d.primBase
  /-- `eSrc` disjoint from `eChar`. -/
  src_chr : d.eSrcBase + maxE ≤ d.eCharBase ∨ d.eCharBase + maxE ≤ d.eSrcBase
  /-- `eSrc` disjoint from `eDst`. -/
  src_dst : d.eSrcBase + maxE ≤ d.eDstBase ∨ d.eDstBase + maxE ≤ d.eSrcBase
  /-- `eChar` disjoint from `eDst`. -/
  chr_dst : d.eCharBase + maxE ≤ d.eDstBase ∨ d.eDstBase + maxE ≤ d.eCharBase

end

/-! ### Stage 1: Inner suffix-link walk `boundedWhile` (`emitNodeLoopProg`) -/

private structure EmitNodeArgs where
  depthBase : ℕ
  parentBase : ℕ
  eSrcBase : ℕ
  eCharBase : ℕ
  eDstBase : ℕ
  b : ℕ
  pDepth : ℕ
  y : ℕ

private word_enc_structure encEmitNodeArgs : EmitNodeArgs where
  depthBase : wordWords, parentBase : wordWords, eSrcBase : wordWords, eCharBase : wordWords,
  eDstBase : wordWords, b : wordWords, pDepth : wordWords, y : wordWords

private instance : WordEncoding EmitNodeArgs := ⟨8, encEmitNodeArgs⟩

private structure EmitNodeState where
  x : ℕ
  eCnt : ℕ
  cont : ℕ

private word_enc_structure encEmitNodeState : EmitNodeState where
  x : wordWords, eCnt : wordWords, cont : wordWords

private instance : WordEncoding EmitNodeState := ⟨3, encEmitNodeState⟩

private def emitNodeStep (p : EmitNodeArgs × EmitNodeState) : Memory.Prog EmitNodeState := do
  let d := p.1
  let st := p.2
  let dx ← Memory.read (d.depthBase + st.x)
  if d.pDepth ≤ dx then
    Memory.write (d.eSrcBase + st.eCnt) st.x
    Memory.write (d.eCharBase + st.eCnt) d.b
    Memory.write (d.eDstBase + st.eCnt) d.y
    if st.x = 0 then
      pure ⟨0, st.eCnt + 1, 0⟩
    else
      let px ← Memory.read (d.parentBase + st.x)
      pure ⟨px, st.eCnt + 1, 1⟩
  else
    pure ⟨st.x, st.eCnt, 0⟩

private abbrev EmitNodeStepSafe (w : ℕ) (p : EmitNodeArgs × EmitNodeState)
    (s : Memory.State) : Prop :=
  let d := p.1
  let st := p.2
  let dx := s.mem (d.depthBase + st.x)
  Fits w (d.depthBase + st.x) ∧
    (d.pDepth ≤ dx →
      Fits w (d.eSrcBase + st.eCnt) ∧ Fits w (d.eCharBase + st.eCnt) ∧
      Fits w (d.eDstBase + st.eCnt) ∧ Fits w (st.eCnt + 1) ∧
      (st.x ≠ 0 → Fits w (d.parentBase + st.x) ∧ Fits w 1))

private theorem emitNodeStep_realizes :
    Realizes .exact emitNodeStep (appendWords encEmitNodeArgs encEmitNodeState) encEmitNodeState
      EmitNodeStepSafe (fun _ _ => 0) := by
  unfold emitNodeStep
  realize
  all_goals
    rcases h with ⟨hdx, hge⟩
    first
    | exact hdx
    | (obtain ⟨h1, h2, h3, h4, hne⟩ := hge (by omega)
       first
       | exact h1
       | exact h2
       | exact h3
       | exact h4
       | exact (hne (by assumption)).1
       | exact (hne (by assumption)).2)

private theorem one_le_memoryCost_emitNodeStep (p : EmitNodeArgs × EmitNodeState)
    (s : Memory.State) : 1 ≤ memoryCost (emitNodeStep p) s := by
  unfold emitNodeStep; dsimp only
  rw [memoryCost_bind', memoryCost_read]; omega

private structure EmitNodeInit where
  fuel : ℕ
  x0 : ℕ
  eCnt : ℕ

private word_enc_structure encEmitNodeInit : EmitNodeInit where
  fuel : wordWords, x0 : wordWords, eCnt : wordWords

private instance : WordEncoding EmitNodeInit := ⟨3, encEmitNodeInit⟩

private def emitNodeLoopProg (p : EmitNodeArgs × EmitNodeInit) : Memory.Prog EmitNodeState :=
  boundedWhile (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep p.1 p.2.fuel
    ⟨p.2.x0, p.2.eCnt, 1⟩

private def EmitNodeLoopSafe (w : ℕ) (p : EmitNodeArgs × EmitNodeInit) (s : Memory.State) : Prop :=
  Fits w 1 ∧
    ((Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (emitNodeLoopProg p)) →
      whileSafe (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep EmitNodeStepSafe w
        p.1 p.2.fuel ⟨p.2.x0, p.2.eCnt, 1⟩ s)

private theorem emitNodeLoopProg_realizes :
    Realizes .exact emitNodeLoopProg (appendWords encEmitNodeArgs encEmitNodeInit) encEmitNodeState
      EmitNodeLoopSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact emitNodeLoopProg (appendWords encEmitNodeArgs encEmitNodeInit)
      encEmitNodeState EmitNodeLoopSafe
      (fun p s => whileWork (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep
        (fun _ _ => 0) p.1 p.2.fuel ⟨p.2.x0, p.2.eCnt, 1⟩ s) := by
    unfold emitNodeLoopProg
    realize [emitNodeStep_realizes]
    all_goals
      rcases h with ⟨h1, hws⟩
      first
      | exact h1
      | intro hv
        refine whileSafe_imp (safe := EmitNodeStepSafe) _ _ (fun _ => Iff.rfl) (fun _ => rfl)
          (fun _ _ _ hs => ?_) (hws hv)
        exact hs
  refine hraw.mono_mul 1 fun p s => ?_
  have hw := whileWork_zero_le (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep
    one_le_memoryCost_emitNodeStep p.1 p.2.fuel ⟨p.2.x0, p.2.eCnt, 1⟩ s
  unfold emitNodeLoopProg
  omega

/-! ### Stage 2: Outer loop over `y = 1, ..., V - 1` (`emitEdgesProg`) -/

private structure EmitOuterState where
  i : ℕ
  eCnt : ℕ

private word_enc_structure encEmitOuterState : EmitOuterState where
  i : wordWords, eCnt : wordWords

private instance : WordEncoding EmitOuterState := ⟨2, encEmitOuterState⟩

private def emitOuterStep (p : EmitEdgesArgs × EmitOuterState) : Memory.Prog EmitOuterState := do
  let d := p.1
  let st := p.2
  let y := st.i + 1
  let ry ← Memory.read (d.repBase + y)
  let b ← Memory.read (d.rBase + ry)
  let py ← Memory.read (d.parentBase + y)
  let pDepth ← Memory.read (d.depthBase + py)
  let x0 ← Memory.read (d.primBase + y)
  let res ← emitNodeLoopProg
    (⟨d.depthBase, d.parentBase, d.eSrcBase, d.eCharBase, d.eDstBase, b, pDepth, y⟩,
      ⟨d.V + 1, x0, st.eCnt⟩)
  pure ⟨y, res.eCnt⟩

private abbrev EmitOuterStepSafe (w : ℕ) (p : EmitEdgesArgs × EmitOuterState)
    (s : Memory.State) : Prop :=
  let d := p.1
  let st := p.2
  let y := st.i + 1
  let ry := s.mem (d.repBase + y)
  let b := s.mem (d.rBase + ry)
  let py := s.mem (d.parentBase + y)
  let pDepth := s.mem (d.depthBase + py)
  let x0 := s.mem (d.primBase + y)
  Fits w y ∧ Fits w (d.repBase + y) ∧ Fits w (d.rBase + ry) ∧ Fits w (d.parentBase + y) ∧
    Fits w (d.depthBase + py) ∧ Fits w (d.primBase + y) ∧ Fits w (d.V + 1) ∧
    EmitNodeLoopSafe w
      (⟨d.depthBase, d.parentBase, d.eSrcBase, d.eCharBase, d.eDstBase, b, pDepth, y⟩,
        ⟨d.V + 1, x0, st.eCnt⟩) s

private theorem emitOuterStep_realizes :
    Realizes .exact emitOuterStep (appendWords encEmitEdgesArgs encEmitOuterState)
      encEmitOuterState EmitOuterStepSafe (fun _ _ => 0) := by
  unfold emitOuterStep
  realize [emitNodeLoopProg_realizes]
  all_goals
    rcases h with ⟨_, _, _, _, _, _, _, _⟩
    assumption

private def emitEdgesLoopProg (d : EmitEdgesArgs) : Memory.Prog EmitOuterState :=
  iterate emitOuterStep d (d.V - 1) ⟨0, 0⟩

private def EmitEdgesLoopSafe (w : ℕ) (d : EmitEdgesArgs) (s : Memory.State) : Prop :=
  1 ≤ d.V ∧ Fits w 1 ∧ iterationSafe emitOuterStep EmitOuterStepSafe w d (d.V - 1) ⟨0, 0⟩ s

private theorem emitEdgesLoopProg_realizes :
    Realizes .exact emitEdgesLoopProg encEmitEdgesArgs encEmitOuterState
      EmitEdgesLoopSafe (fun _ _ => 0) := by
  unfold emitEdgesLoopProg
  realize [emitOuterStep_realizes]
  all_goals
    rcases h with ⟨_, _, _⟩
    assumption

public section

/-- Linear-time `Memory.Prog` realizing `rawDawgEdges`, returning the number of emitted edges
and storing `(src, char, dst)` in `(d.eSrcBase, d.eCharBase, d.eDstBase)`. -/
def emitEdgesProg (d : EmitEdgesArgs) : Memory.Prog ℕ := do
  if d.V ≤ 1 then
    pure 0
  else
    let res ← emitEdgesLoopProg d
    pure res.eCnt

/-- Safety precondition for `emitEdgesProg`. -/
def EmitEdgesSafe (w : ℕ) (d : EmitEdgesArgs) (s : Memory.State) : Prop :=
  Fits w 1 ∧ (¬ d.V ≤ 1 → EmitEdgesLoopSafe w d s)

/-- `realize` certificate for `emitEdgesProg` (`Realizes .exact`, zero local work). -/
theorem emitEdgesProg_realizes :
    Realizes .exact emitEdgesProg encEmitEdgesArgs wordWords EmitEdgesSafe (fun _ _ => 0) := by
  unfold emitEdgesProg
  realize [emitEdgesLoopProg_realizes]
  all_goals
    rcases h with ⟨h1, hgt⟩
    first | exact h1 | exact hgt (by omega)

end

/-! ### Correctness and linear memory-cost specification -/

private theorem emitEdgesGo_length_le {t : LCPTree} {V b pDepth y : ℕ}
    (hpar_lt : ∀ u, 0 < u → u < V → t.parent.getD u 0 < V)
    (hpar_dlt : ∀ u, 0 < u → u < V →
      t.depth.getD (t.parent.getD u 0) 0 < t.depth.getD u 0) :
    ∀ fuel x, x < V → (emitEdgesGo t b pDepth y fuel x).length ≤ V := by
  have haux : ∀ fuel x, x < V →
      (∀ e ∈ emitEdgesGo t b pDepth y fuel x, e.1 < V ∧ t.depth.getD e.1 0 ≤ t.depth.getD x 0) ∧
      ((emitEdgesGo t b pDepth y fuel x).map Prod.fst).Nodup := by
    intro fuel
    induction fuel with
    | zero => intro x _; simp [emitEdgesGo_zero]
    | succ fuel ih =>
      intro x hx
      rw [emitEdgesGo_succ]
      split_ifs with hge hx0
      · subst hx0; simp [hx]
      · have hpx_lt : t.parent.getD x 0 < V := hpar_lt x (by omega) hx
        have hpx_dlt : t.depth.getD (t.parent.getD x 0) 0 < t.depth.getD x 0 :=
          hpar_dlt x (by omega) hx
        obtain ⟨hmem, hnd⟩ := ih (t.parent.getD x 0) hpx_lt
        refine ⟨fun e he => ?_, ?_⟩
        · rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨hx, le_rfl⟩
          · obtain ⟨h1, h2⟩ := hmem e he'
            exact ⟨h1, by omega⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hxin => ?_, hnd⟩
          obtain ⟨e, he, hfst⟩ := List.mem_map.mp hxin
          have hde := (hmem e he).2
          rw [hfst] at hde; dsimp only at hde; omega
      · simp
  intro fuel x hx
  obtain ⟨hmem, hnd⟩ := haux fuel x hx
  have hsub : ((emitEdgesGo t b pDepth y fuel x).map Prod.fst).toFinset ⊆ Finset.range V := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    exact Finset.mem_range.mpr (hmem e he).1
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at hc
  exact hc

private theorem emitNodeLoop_spec {w s₀_fr maxE : ℕ} (d : EmitEdgesArgs) (t : LCPTree)
    (hd : EmitEdgesDisjoint d maxE)
    (hpar_lt : ∀ u, 0 < u → u < d.V → t.parent.getD u 0 < d.V)
    (hfr_d : d.depthBase + d.V ≤ s₀_fr) (hfr_p : d.parentBase + d.V ≤ s₀_fr)
    (hfr_src : d.eSrcBase + maxE ≤ s₀_fr) (hfr_chr : d.eCharBase + maxE ≤ s₀_fr)
    (hfr_dst : d.eDstBase + maxE ≤ s₀_fr)
    (hfit_d : Fits w (d.depthBase + d.V)) (hfit_p : Fits w (d.parentBase + d.V))
    (hfit_src : Fits w (d.eSrcBase + maxE)) (hfit_chr : Fits w (d.eCharBase + maxE))
    (hfit_dst : Fits w (d.eDstBase + maxE)) (hfit1 : Fits w 1)
    {b pDepth y : ℕ} (hy : y < d.V) (hb_fit : Fits w b) :
    ∀ (fuel x eCnt : ℕ) (s : Memory.State),
      x < d.V →
      (emitEdgesGo t b pDepth y fuel x).length < fuel →
      eCnt + (emitEdgesGo t b pDepth y fuel x).length ≤ maxE →
      s.frontier = s₀_fr →
      (∀ u < d.V, s.mem (d.depthBase + u) = t.depth.getD u 0) →
      (∀ u < d.V, s.mem (d.parentBase + u) = t.parent.getD u 0) →
      let args : EmitNodeArgs :=
        ⟨d.depthBase, d.parentBase, d.eSrcBase, d.eCharBase, d.eDstBase, b, pDepth, y⟩
      let bw := boundedWhile (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep args
        fuel ⟨x, eCnt, 1⟩
      let es := emitEdgesGo t b pDepth y fuel x
      let s' := (Memory.spec 0).clientState s bw
      let res := (Memory.spec 0).clientResult s bw
      whileSafe (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep EmitNodeStepSafe w
        args fuel ⟨x, eCnt, 1⟩ s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s bw) ∧
      memoryCost bw s ≤ 5 * es.length + 1 ∧
      s'.frontier = s₀_fr ∧
      res.eCnt = eCnt + es.length ∧
      (∀ a, ¬(d.eSrcBase + eCnt ≤ a ∧ a < d.eSrcBase + (eCnt + es.length)) →
        ¬(d.eCharBase + eCnt ≤ a ∧ a < d.eCharBase + (eCnt + es.length)) →
        ¬(d.eDstBase + eCnt ≤ a ∧ a < d.eDstBase + (eCnt + es.length)) →
        s'.mem a = s.mem a) ∧
      (∀ k (hk : k < es.length),
        (s'.mem (d.eSrcBase + (eCnt + k)), s'.mem (d.eCharBase + (eCnt + k)),
          s'.mem (d.eDstBase + (eCnt + k))) = es[k]) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x eCnt s _ hfuel _ _ _ _
    omega
  | succ fuel ih =>
    intro x eCnt s hx hfuel hcap hsfr hm_d hm_p
    let args : EmitNodeArgs :=
      ⟨d.depthBase, d.parentBase, d.eSrcBase, d.eCharBase, d.eDstBase, b, pDepth, y⟩
    have hws_stop : ∀ f st0 s0, st0.cont = 0 →
        whileSafe (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep EmitNodeStepSafe w
          args f st0 s0 := fun f st0 s0 hc0 => by
      cases f <;> simp [whileSafe, hc0]
    have hbw_stop : ∀ f st0, st0.cont = 0 →
        boundedWhile (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep args f st0 =
          pure st0 := fun f st0 hc0 => by
      cases f <;> simp [boundedWhile, hc0]
    have hbw_eq : boundedWhile (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep args
        (fuel + 1) ⟨x, eCnt, 1⟩ = emitNodeStep (args, ⟨x, eCnt, 1⟩) >>= fun st' =>
          boundedWhile (fun _ (st : EmitNodeState) => 0 < st.cont) emitNodeStep args fuel st' := by
      rw [boundedWhile, ite_eq_left Nat.zero_lt_one]
    have hdx_m : s.mem (d.depthBase + x) = t.depth.getD x 0 := hm_d x hx
    by_cases hge : pDepth ≤ t.depth.getD x 0
    · have hes_pos : 1 ≤ (emitEdgesGo t b pDepth y (fuel + 1) x).length := by
        rw [emitEdgesGo_succ]; simp only [hge, ↓reduceIte]; split_ifs <;> simp
      have heCnt_lt : eCnt < maxE := by omega
      have hsf_s : EmitNodeStepSafe w (args, ⟨x, eCnt, 1⟩) s := by
        unfold EmitNodeStepSafe; dsimp only [args]; rw [hdx_m]
        exact ⟨hfit_d.of_le (by omega), fun _ =>
          ⟨hfit_src.of_le (by omega), hfit_chr.of_le (by omega), hfit_dst.of_le (by omega),
            hfit_src.of_le (by omega), fun _ => ⟨hfit_p.of_le (by omega), hfit1⟩⟩⟩
      let m1 : ℕ → ℕ :=
        Function.update (Function.update (Function.update s.mem (d.eSrcBase + eCnt) x)
          (d.eCharBase + eCnt) b) (d.eDstBase + eCnt) y
      have hm1_out : ∀ a, a ≠ d.eSrcBase + eCnt → a ≠ d.eCharBase + eCnt →
          a ≠ d.eDstBase + eCnt → m1 a = s.mem a := fun a h1 h2 h3 => by
        dsimp only [m1]
        rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
      have hm1_get : m1 (d.eSrcBase + eCnt) = x ∧ m1 (d.eCharBase + eCnt) = b ∧
          m1 (d.eDstBase + eCnt) = y := by
        dsimp only [m1]
        refine ⟨?_, ?_, Function.update_self _ _ _⟩
        · have := hd.src_dst; have := hd.src_chr
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]
        · have := hd.chr_dst
          rw [Function.update_of_ne (by omega), Function.update_self]
      by_cases hx0 : x = 0
      · have hes_eq : emitEdgesGo t b pDepth y (fuel + 1) x = [(0, b, y)] := by
          rw [emitEdgesGo_succ, ite_eq_left hge, ite_eq_left hx0]
        have hst_s : (Memory.spec 0).clientState s (emitNodeStep (args, ⟨x, eCnt, 1⟩)) =
            ⟨m1, s.frontier⟩ := by
          unfold emitNodeStep; dsimp only [args]
          rw [clientState_bind_read, hdx_m, ite_eq_left hge, clientState_bind_write,
            clientState_bind_write, clientState_bind_write, ite_eq_left hx0, clientState_pure]
        have hres_s : (Memory.spec 0).clientResult s (emitNodeStep (args, ⟨x, eCnt, 1⟩)) =
            ⟨0, eCnt + 1, 0⟩ := by
          unfold emitNodeStep; dsimp only [args]
          rw [clientResult_bind_read, hdx_m, ite_eq_left hge, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind_write, ite_eq_left hx0, clientResult_pure]
        have hv_s : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (emitNodeStep (args, ⟨x, eCnt, 1⟩))) := by
          unfold emitNodeStep; dsimp only [args]
          refine validHistory_read_bind (by omega) ?_; rw [hdx_m, ite_eq_left hge]
          refine validHistory_write_bind (by omega) (hfit_d.of_le (by omega)) ?_
          refine validHistory_write_bind (by dsimp only; omega) hb_fit ?_
          refine validHistory_write_bind (by dsimp only; omega) (hfit_d.of_le (by omega)) ?_
          rw [ite_eq_left hx0]; exact validHistory_pure w _ _
        have hmc_s : memoryCost (emitNodeStep (args, ⟨x, eCnt, 1⟩)) s ≤ 4 := by
          unfold emitNodeStep; dsimp only [args]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdx_m,
            ite_eq_left hge, memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write, ite_eq_left hx0,
            memoryCost_pure]
        dsimp only; rw [hes_eq]
        refine ⟨by rw [whileSafe, ite_eq_left Nat.zero_lt_one, hst_s, hres_s]
                   exact ⟨hsf_s, hws_stop fuel _ _ rfl⟩,
          by rw [hbw_eq]; refine validHistory_bind_step hv_s ?_
             rw [hst_s, hres_s, hbw_stop fuel _ rfl]; exact validHistory_pure w _ _,
          by rw [hbw_eq, memoryCost_bind', hst_s, hres_s, hbw_stop fuel _ rfl, memoryCost_pure]
             simp; omega,
          by rw [hbw_eq, clientState_bind, hst_s, hres_s, hbw_stop fuel _ rfl,
               clientState_pure]; exact hsfr,
          by rw [hbw_eq, clientResult_bind, hst_s, hres_s, hbw_stop fuel _ rfl,
               clientResult_pure]; simp,
          fun a h1 h2 h3 => by
            rw [hbw_eq, clientState_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientState_pure]
            simp only [List.length_singleton] at h1 h2 h3
            exact hm1_out a (by omega) (by omega) (by omega),
          fun k hk => by
            have hk0 : k = 0 := by simp at hk; omega
            subst hk0; subst hx0
            rw [hbw_eq, clientState_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientState_pure]
            simp only [Nat.add_zero, List.getElem_cons_zero, Prod.mk.injEq]
            exact ⟨hm1_get.1, hm1_get.2.1, hm1_get.2.2⟩⟩
      · set px := t.parent.getD x 0
        have hpx_lt : px < d.V := hpar_lt x (by omega) hx
        have hpx_m : m1 (d.parentBase + x) = px := by
          rw [hm1_out _ (by have := hd.p_src; omega) (by have := hd.p_chr; omega)
            (by have := hd.p_dst; omega)]; exact hm_p x hx
        have hpx_m' : Function.update (Function.update (Function.update s.mem (d.eSrcBase + eCnt) x)
            (d.eCharBase + eCnt) b) (d.eDstBase + eCnt) y (d.parentBase + x) = px := hpx_m
        have hes_eq : emitEdgesGo t b pDepth y (fuel + 1) x =
            (x, b, y) :: emitEdgesGo t b pDepth y fuel px := by
          rw [emitEdgesGo_succ, ite_eq_left hge, ite_eq_right hx0]
        have hfuel1 : (emitEdgesGo t b pDepth y fuel px).length < fuel := by
          rw [hes_eq, List.length_cons] at hfuel; omega
        have hcap1 : (eCnt + 1) + (emitEdgesGo t b pDepth y fuel px).length ≤ maxE := by
          rw [hes_eq, List.length_cons] at hcap; omega
        have hst_s : (Memory.spec 0).clientState s (emitNodeStep (args, ⟨x, eCnt, 1⟩)) =
            ⟨m1, s.frontier⟩ := by
          unfold emitNodeStep; dsimp only [args]
          rw [clientState_bind_read, hdx_m, ite_eq_left hge, clientState_bind_write,
            clientState_bind_write, clientState_bind_write, ite_eq_right hx0,
            clientState_bind_read]; dsimp only; rw [hpx_m', clientState_pure]
        have hres_s : (Memory.spec 0).clientResult s (emitNodeStep (args, ⟨x, eCnt, 1⟩)) =
            ⟨px, eCnt + 1, 1⟩ := by
          unfold emitNodeStep; dsimp only [args]
          rw [clientResult_bind_read, hdx_m, ite_eq_left hge, clientResult_bind_write,
            clientResult_bind_write, clientResult_bind_write, ite_eq_right hx0,
            clientResult_bind_read]; dsimp only; rw [hpx_m', clientResult_pure]
        have hv_s : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s (emitNodeStep (args, ⟨x, eCnt, 1⟩))) := by
          unfold emitNodeStep; dsimp only [args]
          refine validHistory_read_bind (by omega) ?_; rw [hdx_m, ite_eq_left hge]
          refine validHistory_write_bind (by omega) (hfit_d.of_le (by omega)) ?_
          refine validHistory_write_bind (by dsimp only; omega) hb_fit ?_
          refine validHistory_write_bind (by dsimp only; omega) (hfit_d.of_le (by omega)) ?_
          rw [ite_eq_right hx0]
          refine validHistory_read_bind (by dsimp only; omega) ?_; dsimp only; rw [hpx_m']
          exact validHistory_pure w _ _
        have hmc_s : memoryCost (emitNodeStep (args, ⟨x, eCnt, 1⟩)) s ≤ 5 := by
          unfold emitNodeStep; dsimp only [args]
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdx_m,
            ite_eq_left hge, memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write,
            memoryCost_bind', memoryCost_write, clientState_write, ite_eq_right hx0,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
          dsimp only; rw [hpx_m', memoryCost_pure]
        obtain ⟨hws1, hv1, hmc1, hfr1, hcnt1, hmod1, hget1⟩ :=
          ih px (eCnt + 1) ⟨m1, s.frontier⟩ hpx_lt hfuel1 hcap1 hsfr
            (fun u hu => by
              dsimp only
              rw [hm1_out _ (by have := hd.d_src; omega) (by have := hd.d_chr; omega)
                (by have := hd.d_dst; omega)]; exact hm_d u hu)
            (fun u hu => by
              dsimp only
              rw [hm1_out _ (by have := hd.p_src; omega) (by have := hd.p_chr; omega)
                (by have := hd.p_dst; omega)]; exact hm_p u hu)
        change memoryCost (boundedWhile _ emitNodeStep args fuel ⟨px, eCnt + 1, 1⟩)
          ⟨m1, s.frontier⟩ ≤ 5 * (emitEdgesGo t b pDepth y fuel px).length + 1 at hmc1
        change ((Memory.spec 0).clientResult ⟨m1, s.frontier⟩
          (boundedWhile _ emitNodeStep args fuel ⟨px, eCnt + 1, 1⟩)).eCnt =
          eCnt + 1 + (emitEdgesGo t b pDepth y fuel px).length at hcnt1
        dsimp only; rw [hes_eq]
        refine ⟨by rw [whileSafe, ite_eq_left Nat.zero_lt_one, hst_s, hres_s]
                   exact ⟨hsf_s, hws1⟩,
          by rw [hbw_eq]; refine validHistory_bind_step hv_s ?_
             rw [hst_s, hres_s]; exact hv1,
          by rw [hbw_eq, memoryCost_bind', hst_s, hres_s, List.length_cons]; omega,
          by rw [hbw_eq, clientState_bind, hst_s, hres_s]; exact hfr1,
          by rw [hbw_eq, clientResult_bind, hst_s, hres_s, List.length_cons]; omega,
          fun a h1 h2 h3 => by
            rw [hbw_eq, clientState_bind, hst_s, hres_s]
            rw [List.length_cons] at h1 h2 h3
            exact (hmod1 a (by omega) (by omega) (by omega)).trans
              (hm1_out a (by omega) (by omega) (by omega)),
          fun k hk => by
            rw [hbw_eq, clientState_bind, hst_s, hres_s]
            cases k with
            | zero =>
              rw [Nat.add_zero,
                hmod1 _ (by omega) (by have := hd.src_chr; omega) (by have := hd.src_dst; omega),
                hmod1 _ (by have := hd.src_chr; omega) (by omega) (by have := hd.chr_dst; omega),
                hmod1 _ (by have := hd.src_dst; omega) (by have := hd.chr_dst; omega) (by omega)]
              simp only [List.getElem_cons_zero, Prod.mk.injEq]
              exact ⟨hm1_get.1, hm1_get.2.1, hm1_get.2.2⟩
            | succ k' =>
              have hk' : k' < (emitEdgesGo t b pDepth y fuel px).length := by
                simp only [List.length_cons] at hk; omega
              have hadd : eCnt + (k' + 1) = (eCnt + 1) + k' := by omega
              rw [hadd, List.getElem_cons_succ]
              exact hget1 k' hk'⟩
    · -- Stop immediately (`pDepth > dx`)
      have hes_eq : emitEdgesGo t b pDepth y (fuel + 1) x = [] := by
        rw [emitEdgesGo_succ, ite_eq_right hge]
      have hsf_s : EmitNodeStepSafe w (args, ⟨x, eCnt, 1⟩) s := by
        unfold EmitNodeStepSafe; dsimp only [args]; rw [hdx_m]
        exact ⟨hfit_d.of_le (by omega), fun h => absurd h hge⟩
      have hst_s : (Memory.spec 0).clientState s (emitNodeStep (args, ⟨x, eCnt, 1⟩)) = s := by
        unfold emitNodeStep; dsimp only [args]
        rw [clientState_bind_read, hdx_m, ite_eq_right hge, clientState_pure]
      have hres_s : (Memory.spec 0).clientResult s (emitNodeStep (args, ⟨x, eCnt, 1⟩)) =
          ⟨x, eCnt, 0⟩ := by
        unfold emitNodeStep; dsimp only [args]
        rw [clientResult_bind_read, hdx_m, ite_eq_right hge, clientResult_pure]
      have hv_s : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (emitNodeStep (args, ⟨x, eCnt, 1⟩))) := by
        unfold emitNodeStep; dsimp only [args]
        refine validHistory_read_bind (by omega) ?_; rw [hdx_m, ite_eq_right hge]
        exact validHistory_pure w _ _
      have hmc_s : memoryCost (emitNodeStep (args, ⟨x, eCnt, 1⟩)) s ≤ 1 := by
        unfold emitNodeStep; dsimp only [args]
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hdx_m,
          ite_eq_right hge, memoryCost_pure]
      dsimp only; rw [hes_eq]
      refine ⟨by rw [whileSafe, ite_eq_left Nat.zero_lt_one, hst_s, hres_s]
                 exact ⟨hsf_s, hws_stop fuel _ _ rfl⟩,
        by rw [hbw_eq]; refine validHistory_bind_step hv_s ?_
           rw [hst_s, hres_s, hbw_stop fuel _ rfl]; exact validHistory_pure w _ _,
        by rw [hbw_eq, memoryCost_bind', hst_s, hres_s, hbw_stop fuel _ rfl, memoryCost_pure]
           simp; omega,
        by rw [hbw_eq, clientState_bind, hst_s, hres_s, hbw_stop fuel _ rfl,
             clientState_pure]; exact hsfr,
        by rw [hbw_eq, clientResult_bind, hst_s, hres_s, hbw_stop fuel _ rfl,
             clientResult_pure]; simp,
        fun _ _ _ _ => by
          rw [hbw_eq, clientState_bind, hst_s, hres_s, hbw_stop fuel _ rfl, clientState_pure],
        fun _ hk => by simp at hk⟩

public section

/-- **Complete Linear-Time Specification of `emitEdgesProg`**:
Given `R`, `t` (`t.numNodes = d.V ≥ 1`), and `primBase[0..V)` matching
`primaryParentOf t (invSA sa)` on all `0 < y < V`, `emitEdgesProg d` emits `rawDawgEdges R sa t`
into `(eSrcBase, eCharBase, eDstBase)` in at most `6 * d.V + 5 * (rawDawgEdges R sa t).length`
memory operations, returning `(rawDawgEdges R sa t).length`, preserving `s₀.frontier` and all
memory outside the three edge buffers. -/
theorem emitEdgesProg_spec {w maxE : ℕ} (d : EmitEdgesArgs) {R sa : List ℕ} {t : LCPTree}
    {s₀ : Memory.State}
    (hd : EmitEdgesDisjoint d maxE)
    (hV_eq : t.numNodes = d.V) (hV_pos : 1 ≤ d.V) (hR_len : R.length = d.n)
    (hcap : (rawDawgEdges R sa t).length ≤ maxE)
    (hrep_lt : ∀ y, 0 < y → y < d.V → t.rep.getD y 0 < d.n)
    (hpar_lt : ∀ y, 0 < y → y < d.V → t.parent.getD y 0 < d.V)
    (hpar_dlt : ∀ y, 0 < y → y < d.V →
      t.depth.getD (t.parent.getD y 0) 0 < t.depth.getD y 0)
    (hprim_lt : ∀ y, 0 < y → y < d.V → primaryParentOf t (invSA sa) y < d.V)
    (hR_mem : Block.HoldsList d.rBase R s₀.mem)
    (hR_fit : ∀ c ∈ R, Fits w c)
    (hd_mem : ∀ u < d.V, s₀.mem (d.depthBase + u) = t.depth.getD u 0)
    (hp_mem : ∀ u < d.V, s₀.mem (d.parentBase + u) = t.parent.getD u 0)
    (hrep_mem : ∀ u < d.V, s₀.mem (d.repBase + u) = t.rep.getD u 0)
    (hprim_mem : ∀ y, 0 < y → y < d.V → s₀.mem (d.primBase + y) = primaryParentOf t (invSA sa) y)
    (hfr_r : d.rBase + d.n ≤ s₀.frontier)
    (hfr_d : d.depthBase + d.V ≤ s₀.frontier) (hfr_p : d.parentBase + d.V ≤ s₀.frontier)
    (hfr_rep : d.repBase + d.V ≤ s₀.frontier) (hfr_pr : d.primBase + d.V ≤ s₀.frontier)
    (hfr_src : d.eSrcBase + maxE ≤ s₀.frontier) (hfr_chr : d.eCharBase + maxE ≤ s₀.frontier)
    (hfr_dst : d.eDstBase + maxE ≤ s₀.frontier)
    (hfit_r : Fits w (d.rBase + d.n))
    (hfit_d : Fits w (d.depthBase + d.V)) (hfit_p : Fits w (d.parentBase + d.V))
    (hfit_rep : Fits w (d.repBase + d.V)) (hfit_pr : Fits w (d.primBase + d.V))
    (hfit_src : Fits w (d.eSrcBase + maxE)) (hfit_chr : Fits w (d.eCharBase + maxE))
    (hfit_dst : Fits w (d.eDstBase + maxE))
    (hfit_V1 : Fits w (d.V + 1)) :
    let raw := rawDawgEdges R sa t
    let s' := (Memory.spec 0).clientState s₀ (emitEdgesProg d)
    let res := (Memory.spec 0).clientResult s₀ (emitEdgesProg d)
    EmitEdgesSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (emitEdgesProg d)) ∧
      memoryCost (emitEdgesProg d) s₀ ≤ 6 * d.V + 5 * raw.length ∧
      s'.frontier = s₀.frontier ∧
      res = raw.length ∧
      (∀ a, ¬(d.eSrcBase ≤ a ∧ a < d.eSrcBase + maxE) →
        ¬(d.eCharBase ≤ a ∧ a < d.eCharBase + maxE) →
        ¬(d.eDstBase ≤ a ∧ a < d.eDstBase + maxE) → s'.mem a = s₀.mem a) ∧
      (∀ k (hk : k < raw.length),
        (s'.mem (d.eSrcBase + k), s'.mem (d.eCharBase + k), s'.mem (d.eDstBase + k)) = raw[k]) := by
  have hfit1 : Fits w 1 := hfit_V1.of_le (by omega)
  by_cases hV1 : d.V ≤ 1
  · have hraw_nil : rawDawgEdges R sa t = [] := by
      rw [rawDawgEdges_val]
      have : t.numNodes - 1 = 0 := by omega
      simp [this]
    unfold emitEdgesProg EmitEdgesSafe
    rw [ite_eq_left hV1, hraw_nil]
    exact ⟨⟨hfit1, fun h => absurd hV1 h⟩, validHistory_pure w _ _,
      by simp [memoryCost_pure], rfl, by simp [clientResult_pure],
      fun _ _ _ _ => by rw [clientState_pure], fun _ hk => by simp at hk⟩
  · let pref : ℕ → List (ℕ × ℕ × ℕ) := fun m =>
      ((List.range m).map (fun i => i + 1)).flatMap fun y =>
        emitEdgesForNode R t (primaryParentOf t (invSA sa) y) y
    have hpref_full : pref (d.V - 1) = rawDawgEdges R sa t := by
      rw [rawDawgEdges_val, hV_eq]
    have hpref_succ : ∀ m, pref (m + 1) =
        pref m ++ emitEdgesForNode R t (primaryParentOf t (invSA sa) (m + 1)) (m + 1) := by
      intro m; simp [pref, List.range_succ, List.flatMap_append]
    have hpref_mono : ∀ a b, a ≤ b → (pref a).length ≤ (pref b).length := by
      intro a b hab
      have haux : ∀ k, (pref a).length ≤ (pref (a + k)).length := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [← Nat.add_assoc, hpref_succ, List.length_append]; omega
      have := haux (b - a)
      rwa [Nat.add_sub_of_le hab] at this
    have hpref_le : ∀ m ≤ d.V - 1, (pref m).length ≤ (rawDawgEdges R sa t).length := by
      intro m hm; rw [← hpref_full]; exact hpref_mono m (d.V - 1) hm
    have hloop : ∀ rem i₀ (sm : Memory.State), i₀ + rem ≤ d.V - 1 →
        sm.frontier = s₀.frontier →
        (∀ a, ¬(d.eSrcBase ≤ a ∧ a < d.eSrcBase + maxE) →
          ¬(d.eCharBase ≤ a ∧ a < d.eCharBase + maxE) →
          ¬(d.eDstBase ≤ a ∧ a < d.eDstBase + maxE) → sm.mem a = s₀.mem a) →
        (∀ k (hk : k < (pref i₀).length),
          (sm.mem (d.eSrcBase + k), sm.mem (d.eCharBase + k), sm.mem (d.eDstBase + k)) =
            (pref i₀)[k]) →
        let prog := iterate emitOuterStep d rem ⟨i₀, (pref i₀).length⟩
        let s' := (Memory.spec 0).clientState sm prog
        let res := (Memory.spec 0).clientResult sm prog
        iterationSafe emitOuterStep EmitOuterStepSafe w d rem ⟨i₀, (pref i₀).length⟩ sm ∧
        (Memory.spec w).ValidHistory sm ((Memory.spec w).clientHistory sm prog) ∧
        memoryCost prog sm + 5 * (pref i₀).length ≤ 6 * rem + 5 * (pref (i₀ + rem)).length ∧
        s'.frontier = s₀.frontier ∧
        res = ⟨i₀ + rem, (pref (i₀ + rem)).length⟩ ∧
        (∀ a, ¬(d.eSrcBase ≤ a ∧ a < d.eSrcBase + maxE) →
          ¬(d.eCharBase ≤ a ∧ a < d.eCharBase + maxE) →
          ¬(d.eDstBase ≤ a ∧ a < d.eDstBase + maxE) → s'.mem a = s₀.mem a) ∧
        (∀ k (hk : k < (pref (i₀ + rem)).length),
          (s'.mem (d.eSrcBase + k), s'.mem (d.eCharBase + k), s'.mem (d.eDstBase + k)) =
            (pref (i₀ + rem))[k]) := by
      intro rem
      induction rem with
      | zero =>
        intro i₀ sm _ hfr_m hmod_m hget_m
        refine ⟨trivial, validHistory_pure w _ _,
          by rw [iterate, memoryCost_pure, Nat.add_zero],
          by rw [iterate, clientState_pure]; exact hfr_m,
          by rw [iterate, clientResult_pure]; simp,
          fun a h1 h2 h3 => by rw [iterate, clientState_pure]; exact hmod_m a h1 h2 h3,
          fun k hk => by rw [iterate, clientState_pure]; simpa using hget_m k (by simpa using hk)⟩
      | succ rem ih =>
        intro i₀ sm hm hfr_m hmod_m hget_m
        set y := i₀ + 1
        have hy_lt : y < d.V := by omega
        have hy_pos : 0 < y := Nat.succ_pos i₀
        have hry_lt : t.rep.getD y 0 < d.n := hrep_lt y hy_pos hy_lt
        have hpy_lt : t.parent.getD y 0 < d.V := hpar_lt y hy_pos hy_lt
        have hx0_lt : primaryParentOf t (invSA sa) y < d.V := hprim_lt y hy_pos hy_lt
        have hry_m : sm.mem (d.repBase + y) = t.rep.getD y 0 := by
          rw [hmod_m _ (by have := hd.rep_src; omega) (by have := hd.rep_chr; omega)
            (by have := hd.rep_dst; omega)]
          exact hrep_mem y hy_lt
        have hb_m : sm.mem (d.rBase + t.rep.getD y 0) = R.getD (t.rep.getD y 0) 0 := by
          rw [hmod_m _ (by have := hd.r_src; omega) (by have := hd.r_chr; omega)
            (by have := hd.r_dst; omega), hR_mem.get _ (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hb_fit : Fits w (R.getD (t.rep.getD y 0) 0) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hR_fit _ (List.getElem_mem (by omega))
        have hpy_m : sm.mem (d.parentBase + y) = t.parent.getD y 0 := by
          rw [hmod_m _ (by have := hd.p_src; omega) (by have := hd.p_chr; omega)
            (by have := hd.p_dst; omega)]
          exact hp_mem y hy_lt
        have hpD_m : sm.mem (d.depthBase + t.parent.getD y 0) =
            t.depth.getD (t.parent.getD y 0) 0 := by
          rw [hmod_m _ (by have := hd.d_src; omega) (by have := hd.d_chr; omega)
            (by have := hd.d_dst; omega)]
          exact hd_mem _ hpy_lt
        have hx0_m : sm.mem (d.primBase + y) = primaryParentOf t (invSA sa) y := by
          rw [hmod_m _ (by have := hd.pr_src; omega) (by have := hd.pr_chr; omega)
            (by have := hd.pr_dst; omega)]
          exact hprim_mem y hy_pos hy_lt
        set es := emitEdgesForNode R t (primaryParentOf t (invSA sa) y) y with hes_def
        have hes_unfold : es = emitEdgesGo t (R.getD (t.rep.getD y 0) 0)
            (t.depth.getD (t.parent.getD y 0) 0) y (d.V + 1)
            (primaryParentOf t (invSA sa) y) := by
          rw [hes_def, emitEdgesForNode_val, hV_eq]
        have hcap_y : (pref i₀).length + es.length ≤ maxE := by
          have h1 := hpref_le (i₀ + 1) (by omega)
          rw [hpref_succ, List.length_append] at h1
          have h2 : es = emitEdgesForNode R t (primaryParentOf t (invSA sa) (i₀ + 1)) (i₀ + 1) :=
            rfl
          rw [← h2] at h1; omega
        have hfuel_y : (emitEdgesGo t (R.getD (t.rep.getD y 0) 0)
            (t.depth.getD (t.parent.getD y 0) 0) y (d.V + 1)
            (primaryParentOf t (invSA sa) y)).length < d.V + 1 :=
          Nat.lt_succ_of_le (emitEdgesGo_length_le hpar_lt hpar_dlt (d.V + 1) _ hx0_lt)
        obtain ⟨hws_n, hv_n, hmc_n, hfr_n, hcnt_n, hmod_n, hget_n⟩ :=
          emitNodeLoop_spec d t hd hpar_lt hfr_d hfr_p hfr_src hfr_chr hfr_dst
            hfit_d hfit_p hfit_src hfit_chr hfit_dst hfit1 hy_lt hb_fit
            (d.V + 1) (primaryParentOf t (invSA sa) y) (pref i₀).length sm hx0_lt
            hfuel_y (hes_unfold ▸ hcap_y) hfr_m
            (fun u hu => by
              rw [hmod_m _ (by have := hd.d_src; omega) (by have := hd.d_chr; omega)
                (by have := hd.d_dst; omega)]
              exact hd_mem u hu)
            (fun u hu => by
              rw [hmod_m _ (by have := hd.p_src; omega) (by have := hd.p_chr; omega)
                (by have := hd.p_dst; omega)]
              exact hp_mem u hu)
        let nArgs : EmitNodeArgs :=
          ⟨d.depthBase, d.parentBase, d.eSrcBase, d.eCharBase, d.eDstBase,
            R.getD (t.rep.getD y 0) 0, t.depth.getD (t.parent.getD y 0) 0, y⟩
        let nInit : EmitNodeInit := ⟨d.V + 1, primaryParentOf t (invSA sa) y, (pref i₀).length⟩
        set sm1 := (Memory.spec 0).clientState sm (emitNodeLoopProg (nArgs, nInit)) with hsm1_def
        set nRes := (Memory.spec 0).clientResult sm (emitNodeLoopProg (nArgs, nInit)) with hnRes_def
        rw [← hes_unfold] at hmc_n hcnt_n hmod_n hget_n
        change memoryCost (emitNodeLoopProg (nArgs, nInit)) sm ≤ 5 * es.length + 1 at hmc_n
        change sm1.frontier = s₀.frontier at hfr_n
        change nRes.eCnt = (pref i₀).length + es.length at hcnt_n
        change ∀ a, ¬(d.eSrcBase + (pref i₀).length ≤ a ∧
            a < d.eSrcBase + ((pref i₀).length + es.length)) →
          ¬(d.eCharBase + (pref i₀).length ≤ a ∧
            a < d.eCharBase + ((pref i₀).length + es.length)) →
          ¬(d.eDstBase + (pref i₀).length ≤ a ∧
            a < d.eDstBase + ((pref i₀).length + es.length)) → sm1.mem a = sm.mem a at hmod_n
        change ∀ k (hk : k < es.length),
          (sm1.mem (d.eSrcBase + ((pref i₀).length + k)),
            sm1.mem (d.eCharBase + ((pref i₀).length + k)),
            sm1.mem (d.eDstBase + ((pref i₀).length + k))) = es[k] at hget_n
        have hst_step : (Memory.spec 0).clientState sm (emitOuterStep (d, ⟨i₀, (pref i₀).length⟩)) =
            sm1 := by
          unfold emitOuterStep; dsimp only
          rw [clientState_bind_read, hry_m, clientState_bind_read, hb_m,
            clientState_bind_read, hpy_m, clientState_bind_read, hpD_m,
            clientState_bind_read, hx0_m, clientState_bind, ← hsm1_def, clientState_pure]
        have hres_step : (Memory.spec 0).clientResult sm
            (emitOuterStep (d, ⟨i₀, (pref i₀).length⟩)) = ⟨i₀ + 1, (pref (i₀ + 1)).length⟩ := by
          unfold emitOuterStep; dsimp only
          rw [clientResult_bind_read, hry_m, clientResult_bind_read, hb_m,
            clientResult_bind_read, hpy_m, clientResult_bind_read, hpD_m,
            clientResult_bind_read, hx0_m, clientResult_bind, ← hnRes_def, clientResult_pure,
            hcnt_n, hpref_succ, List.length_append]
        have hsf_step : EmitOuterStepSafe w (d, ⟨i₀, (pref i₀).length⟩) sm := by
          unfold EmitOuterStepSafe; dsimp only
          rw [hry_m, hb_m, hpy_m, hpD_m, hx0_m]
          exact ⟨hfit_V1.of_le (by omega), hfit_rep.of_le (by omega), hfit_r.of_le (by omega),
            hfit_p.of_le (by omega), hfit_d.of_le (by omega), hfit_pr.of_le (by omega),
            hfit_V1, ⟨hfit1, fun _ => hws_n⟩⟩
        have hv_step : (Memory.spec w).ValidHistory sm
            ((Memory.spec w).clientHistory sm (emitOuterStep (d, ⟨i₀, (pref i₀).length⟩))) := by
          unfold emitOuterStep; dsimp only
          refine validHistory_read_bind (by omega) ?_; rw [hry_m]
          refine validHistory_read_bind (by omega) ?_; rw [hb_m]
          refine validHistory_read_bind (by omega) ?_; rw [hpy_m]
          refine validHistory_read_bind (by omega) ?_; rw [hpD_m]
          refine validHistory_read_bind (by omega) ?_; rw [hx0_m]
          refine validHistory_bind_step hv_n ?_; rw [← hsm1_def]; exact validHistory_pure w _ _
        have hmc_step : memoryCost (emitOuterStep (d, ⟨i₀, (pref i₀).length⟩)) sm ≤
            6 + 5 * es.length := by
          unfold emitOuterStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hry_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hb_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpy_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hpD_m,
            memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hx0_m,
            memoryCost_bind', ← hsm1_def, memoryCost_pure]
          change 1 + (1 + (1 + (1 + (1 + (memoryCost (emitNodeLoopProg (nArgs, nInit)) sm + 0))))) ≤
            6 + 5 * es.length
          omega
        have hmod_1 : ∀ a, ¬(d.eSrcBase ≤ a ∧ a < d.eSrcBase + maxE) →
            ¬(d.eCharBase ≤ a ∧ a < d.eCharBase + maxE) →
            ¬(d.eDstBase ≤ a ∧ a < d.eDstBase + maxE) → sm1.mem a = s₀.mem a := by
          intro a h1 h2 h3
          exact (hmod_n a (by omega) (by omega) (by omega)).trans (hmod_m a h1 h2 h3)
        have hget_1 : ∀ k (hk : k < (pref (i₀ + 1)).length),
            (sm1.mem (d.eSrcBase + k), sm1.mem (d.eCharBase + k), sm1.mem (d.eDstBase + k)) =
              (pref (i₀ + 1))[k] := by
          intro k hk
          have hps : pref (i₀ + 1) = pref i₀ ++ es := hpref_succ i₀
          have hk_app : k < (pref i₀ ++ es).length := hps ▸ hk
          have helem : (pref (i₀ + 1))[k] = (pref i₀ ++ es)[k]'hk_app := by
            simp only [hps]
          rw [helem]
          by_cases hkm : k < (pref i₀).length
          · rw [List.getElem_append_left hkm]
            rw [hmod_n _ (by omega) (by have := hd.src_chr; omega) (by have := hd.src_dst; omega),
              hmod_n _ (by have := hd.src_chr; omega) (by omega) (by have := hd.chr_dst; omega),
              hmod_n _ (by have := hd.src_dst; omega) (by have := hd.chr_dst; omega) (by omega)]
            exact hget_m k hkm
          · rw [List.getElem_append_right (by omega)]
            have hk' : k - (pref i₀).length < es.length := by
              rw [List.length_append] at hk_app; omega
            have hadd : (pref i₀).length + (k - (pref i₀).length) = k := by omega
            have hgn := hget_n (k - (pref i₀).length) hk'
            rwa [hadd] at hgn
        obtain ⟨hsf_r, hv_r, hmc_r, hfr_r, hres_r, hmod_r, hget_r⟩ :=
          ih (i₀ + 1) sm1 (by omega) hfr_n hmod_1 hget_1
        have hidx : i₀ + 1 + rem = i₀ + (rem + 1) := by omega
        have hit_unfold : iterate emitOuterStep d (rem + 1) ⟨i₀, (pref i₀).length⟩ =
            emitOuterStep (d, ⟨i₀, (pref i₀).length⟩) >>= iterate emitOuterStep d rem := rfl
        have hpref_len1 : (pref (i₀ + 1)).length = (pref i₀).length + es.length := by
          rw [hpref_succ, List.length_append]
        refine ⟨⟨hsf_step, by rw [hst_step, hres_step]; exact hsf_r⟩,
          by rw [hit_unfold]; exact validHistory_bind_step hv_step
               (by rw [hst_step, hres_step]; exact hv_r),
          by rw [hit_unfold, memoryCost_bind', hst_step, hres_step, ← hidx]; omega,
          by rw [hit_unfold, clientState_bind, hst_step, hres_step]; exact hfr_r,
          by rw [hit_unfold, clientResult_bind, hst_step, hres_step, hres_r, hidx],
          fun a h1 h2 h3 => by
            rw [hit_unfold, clientState_bind, hst_step, hres_step]; exact hmod_r a h1 h2 h3,
          fun k hk => by
            rw [hit_unfold, clientState_bind, hst_step, hres_step]
            have := hget_r k (hidx.symm ▸ hk)
            simpa only [hidx] using this⟩
    obtain ⟨hsf_l, hv_l, hmc_l, hfr_l, hres_l, hmod_l, hget_l⟩ :=
      hloop (d.V - 1) 0 s₀ (by omega) rfl (fun _ _ _ _ => rfl) (fun _ hk => by simp [pref] at hk)
    have hpref0 : (pref 0).length = 0 := by simp [pref]
    rw [hpref0] at hsf_l hv_l hmc_l hfr_l hres_l hmod_l hget_l
    rw [Nat.zero_add, hpref_full] at hmc_l hres_l hget_l
    unfold emitEdgesProg EmitEdgesSafe
    rw [ite_eq_right hV1]
    refine ⟨⟨hfit1, fun _ => ⟨hV_pos, hfit1, hsf_l⟩⟩,
      validHistory_bind_step hv_l (validHistory_pure w _ _),
      by rw [memoryCost_bind', memoryCost_pure]; change memoryCost (iterate _ _ _ _) _ + 0 ≤ _
         omega,
      by rw [clientState_bind, clientState_pure]; exact hfr_l,
      by rw [clientResult_bind, clientResult_pure]; unfold emitEdgesLoopProg; rw [hres_l],
      fun a h1 h2 h3 => by rw [clientState_bind, clientState_pure]; exact hmod_l a h1 h2 h3,
      fun k hk => by rw [clientState_bind, clientState_pure]; exact hget_l k hk⟩

end

end Papers.arxiv_2307_01967
