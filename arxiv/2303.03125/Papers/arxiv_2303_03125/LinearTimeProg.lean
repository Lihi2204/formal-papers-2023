module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I-Cheng Liao, Hsueh-I Lu, "A Simple
   2-Approximation for Maximum-Leaf Spanning Tree", arXiv:2303.03125,
   https://arxiv.org/abs/2303.03125, DOI: https://doi.org/10.1142/S0129054123420029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03125.LinearTimeOps
import CslibFrontier.Tactic.Realize

/-!
# Section 4 Word RAM Expansion, Main Loop, and Top-Level Program

This module builds the expansion loop (`expandStep`, `expandLoop`, `expandProg`), Section 4
Cases 1–3 main loop (`mainStepProg`, `mainLoop`), and top-level Word RAM program (`mlstProg`) on
top of `LinearTimeOps.lean`, and compiles `mlstProg` to an exact-basis Word RAM realization
(`mlstProg_realizes`) with zero residual local work.

## Main definitions

* `Papers.arxiv_2303_03125.expandStep`, `expandLoop`, `expandProg`: expands `T` at a vertex `u`
  by adding all unspanned neighbors in `U_u`.
* `Papers.arxiv_2303_03125.mainStepProg`, `mainLoop`: Section 4 Cases 1–3 (`main.tex:588-600`).
* `Papers.arxiv_2303_03125.mlstProg`: top-level Section 4 Word RAM program returning `parentBase`.
* `Papers.arxiv_2303_03125.ExpandTerminates`, `MainStepExpandSafe`, `MainLoopSafe`, `MlstSafe`:
  clean loop-termination domain predicates.

## Main results

* `Papers.arxiv_2303_03125.mlstProg_realizes`: exact-basis Word RAM realization of `mlstProg`
  with zero local work.
* `Papers.arxiv_2303_03125.validHistory_mlstProg`: memory-admissibility proof for `mlstProg`.
-/

public section

namespace Papers.arxiv_2303_03125

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### 1. Vertex Expansion (`expandStep`, `expandLoop`, `expandProg`) -/

/-- One step of `expandProg`: add the target of head half-edge `h` of `U_u` to `T` and re-read
`uHead[u]`. -/
@[expose] def expandStep (d : (WramCtx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, u), h) := d
  let nil := 2 * c.m
  if u < c.n ∧ h < nil then
    let v ← Memory.read (heTargetAddr c h)
    addVertexProg (c, ((v, u), 1))
    Memory.read (uHeadAddr c u)
  else
    let _ ← Memory.read 0
    pure nil

theorem one_le_memoryCost_expandStep (d : (WramCtx × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (expandStep d) s := by
  rcases d with ⟨⟨c, u⟩, h⟩
  unfold expandStep
  dsimp only
  rw [memoryCost_ite]
  split_ifs
  · rw [memoryCost_bind']; simp
  · rw [memoryCost_bind']; simp

theorem expandStep_realizes :
    Realizes .exact expandStep (WordEncoding.encode (α := (WramCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => WramCtxFits w d.1.1 ∧ AllAdjTerminate d.1.1 s) (fun _ _ => 0) := by
  unfold expandStep
  realize [addVertexProg_realizes]
  all_goals
    rcases d with ⟨⟨c, u⟩, hcur⟩
    simp only [wramCtxFits_iff] at *
    first | exact h.1 | exact h.2 | exact h.1.2.of_le (by omega)

theorem validHistory_expandStep {w : ℕ} {d : (WramCtx × ℕ) × ℕ} {s : Memory.State}
    (hr : WramCtxReady w d.1.1 s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (expandStep d)) := by
  rcases d with ⟨⟨c, u⟩, h⟩
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  have hinv0 : Memory.WellFormed w s ∧ c.sb + scratchSize c.n c.m ≤ s.frontier := ⟨hwf, hfr⟩
  unfold expandStep
  dsimp only
  refine validHistory_ite (fun ⟨hu, hh⟩ => ?_)
    (fun _ => validHistory_read_bind
      (by have := hinv0.2; rw [scratchSize_eq_add] at this; omega) (validHistory_pure _ _ _))
  refine validHistory_read_bind
    (by have := hinv0.2; simp only [scratchSize_eq_add, halfEdgeAddr_offsets] at this ⊢; omega) ?_
  have ha := validHistory_addVertexProg (d := (c, ((s.mem (heTargetAddr c h), u), 1)))
    ⟨hinv0.1, hinv0.2, hsb, hfit⟩
  refine validHistory_bind_step ha ?_
  have hinv1 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv0 ha
  exact validHistory_read
    (by have := hinv1.2; simp only [scratchSize_eq_add, vertexAddr_offsets] at this ⊢; omega)

theorem preservesAt_expandStep {a : ℕ} {d : (WramCtx × ℕ) × ℕ} (ha : ImmutableAddr d.1.1 a) :
    PreservesAt a (expandStep d) := fun s => by
  rcases d with ⟨⟨c, u⟩, h⟩
  unfold expandStep
  dsimp only
  rw [prog_clientState_ite]
  split_ifs
  · rw [clientState_bind_read, clientState_bind, clientState_read]
    exact preservesAt_addVertexProg ha s
  · rw [clientState_bind_read, clientState_pure]

theorem allAdjTerminate_expandStep {d : (WramCtx × ℕ) × ℕ} {s : Memory.State}
    (hall : AllAdjTerminate d.1.1 s) :
    AllAdjTerminate d.1.1 ((Memory.spec 0).clientState s (expandStep d)) :=
  allAdjTerminate_congr
    (fun v hv => preservesAt_expandStep
      (Or.inr (Or.inl ⟨by simp only [vertexAddr_offsets]; omega,
        by simp only [vertexAddr_offsets]; omega⟩)) s)
    (fun h hh => preservesAt_expandStep
      (Or.inr (Or.inr (Or.inl ⟨by simp only [halfEdgeAddr_offsets]; omega,
        by simp only [halfEdgeAddr_offsets]; omega⟩))) s) hall

/-- Standalone expansion `boundedWhile` loop starting at head half-edge `h0`. -/
@[expose] def expandLoop (d : (WramCtx × ℕ) × ℕ) : Memory.Prog Unit := do
  let ((c, u), h0) := d
  let _ ← boundedWhile (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m)
    expandStep (c, u) c.n h0
  pure ()

private theorem whileSafe_expand_of_terminates {w : ℕ} {c : WramCtx} {u : ℕ}
    (hfit : WramCtxFits w c) :
    ∀ k h s, AllAdjTerminate c s →
      whileSafe (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m) expandStep
        (fun _ _ _ => True) 0 (c, u) k h s →
      whileSafe (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m) expandStep
        (fun w _ s => WramCtxFits w c ∧ AllAdjTerminate c s) w (c, u) k h s
  | 0, _, _, _, ht => ht
  | k + 1, h, s, hall, ht => by
    by_cases hh : h < 2 * c.m
    · simp only [whileSafe, hh, ↓reduceIte] at ht ⊢
      exact ⟨⟨hfit, hall⟩, whileSafe_expand_of_terminates hfit k _ _
        (allAdjTerminate_expandStep (d := ((c, u), h)) hall) ht.2⟩
    · simp only [whileSafe, hh, ↓reduceIte]

theorem expandLoop_realizes :
    Realizes .exact expandLoop (WordEncoding.encode (α := (WramCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s => WramCtxFits w d.1.1 ∧ AllAdjTerminate d.1.1 s ∧
        whileSafe (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m) expandStep
          (fun _ _ _ => True) 0 d.1 d.1.1.n d.2 s)
      (fun _ _ => 0) := by
  have hraw : Realizes .exact expandLoop (WordEncoding.encode (α := (WramCtx × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s => WramCtxFits w d.1.1 ∧ AllAdjTerminate d.1.1 s ∧
        whileSafe (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m) expandStep
          (fun _ _ _ => True) 0 d.1 d.1.1.n d.2 s)
      (fun d s => whileWork (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m)
        expandStep (fun _ _ => 0) d.1 d.1.1.n d.2 s) := by
    unfold expandLoop
    realize [expandStep_realizes]
    · rcases d with ⟨⟨c, u⟩, h0⟩
      simp only [wramCtxFits_iff] at *
      exact h.1.2.of_le (by omega)
    · rcases d with ⟨⟨c, u⟩, h0⟩
      simp only [wramCtxFits_iff] at *
      exact h.1.2.of_le (by omega)
    · intro _; exact whileSafe_expand_of_terminates h.1 d.1.1.n d.2 s h.2.1 h.2.2
  exact hraw.mono_mul 1 fun d s => by
    rcases d with ⟨⟨c, u⟩, h0⟩
    have hw := whileWork_zero_le (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m) expandStep
      one_le_memoryCost_expandStep (c, u) c.n h0 s
    have hmc : memoryCost (expandLoop ((c, u), h0)) s =
        memoryCost (boundedWhile (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m)
          expandStep (c, u) c.n h0) s := by
      unfold expandLoop; rw [memoryCost_bind', memoryCost_pure]; omega
    dsimp only
    rw [hmc]; omega

/-- Expand `T` at vertex `u` by adding every vertex in `U_u` (`V_T(u)`). -/
@[expose] def expandProg (d : WramCtx × ℕ) : Memory.Prog Unit := do
  let (c, u) := d
  if u < c.n then
    let h0 ← Memory.read (uHeadAddr c u)
    expandLoop ((c, u), h0)
  else
    pure ()

/-- Termination predicate for `expandProg (c, u)`: the inner `U_u` loop stops within `c.n` steps. -/
abbrev ExpandTerminates (c : WramCtx) (u : ℕ) (s : Memory.State) : Prop :=
  u < c.n →
    whileSafe (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m) expandStep
      (fun _ _ _ => True) 0 (c, u) c.n (s.mem (uHeadAddr c u)) s

theorem expandProg_realizes :
    Realizes .exact expandProg (WordEncoding.encode (α := WramCtx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d s => WramCtxFits w d.1 ∧ AllAdjTerminate d.1 s ∧ ExpandTerminates d.1 d.2 s)
      (fun _ _ => 0) := by
  unfold expandProg
  realize [expandLoop_realizes]
  all_goals
    rcases d with ⟨c, u⟩
    simp only [wramCtxFits_iff] at *
    first | exact h.1 | exact h.2.1 | exact h.2.2 ‹_› | exact h.1.2.of_le (by omega)

theorem validHistory_expandProg {w : ℕ} {d : WramCtx × ℕ} {s : Memory.State}
    (hr : WramCtxReady w d.1 s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (expandProg d)) := by
  rcases d with ⟨c, u⟩
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  have hfr' : c.sb + (16 + 8 * c.n + 14 * c.m) ≤ s.frontier := by
    rw [← scratchSize_eq_add]; exact hfr
  unfold expandProg expandLoop
  dsimp only
  refine validHistory_ite
    (fun hu => validHistory_read_bind (by simp only [vertexAddr_offsets]; omega) <|
      validHistory_bind_step
        (validHistory_boundedWhile_inv
          (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier)
          (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m) expandStep (c, u)
          (fun h t ht _ => validHistory_expandStep ⟨ht.1, ht.2, hsb, hfit⟩)
          c.n _ ⟨hwf, hfr⟩)
        (validHistory_pure _ _ _)) (fun _ => validHistory_pure _ _ _)

theorem preservesAt_expandProg {a : ℕ} {d : WramCtx × ℕ} (ha : ImmutableAddr d.1 a) :
    PreservesAt a (expandProg d) := fun s => by
  rcases d with ⟨c, u⟩
  unfold expandProg expandLoop
  dsimp only
  rw [prog_clientState_ite]
  split_ifs
  · rw [clientState_bind_read, clientState_bind, clientState_pure]
    exact boundedWhile_invariant_of (fun (cu : WramCtx × ℕ) h => h < 2 * cu.1.m) expandStep
      (c, u) (fun _ t => t.mem a = s.mem a)
      (fun h t ht _ => (preservesAt_expandStep ha t).trans ht) c.n _ s rfl
  · rfl

theorem allAdjTerminate_expandProg {d : WramCtx × ℕ} {s : Memory.State}
    (hall : AllAdjTerminate d.1 s) :
    AllAdjTerminate d.1 ((Memory.spec 0).clientState s (expandProg d)) :=
  allAdjTerminate_congr
    (fun v hv => preservesAt_expandProg
      (Or.inr (Or.inl ⟨by simp only [vertexAddr_offsets]; omega,
        by simp only [vertexAddr_offsets]; omega⟩)) s)
    (fun h hh => preservesAt_expandProg
      (Or.inr (Or.inr (Or.inl ⟨by simp only [halfEdgeAddr_offsets]; omega,
        by simp only [halfEdgeAddr_offsets]; omega⟩))) s) hall

/-! ### 2. Section 4 Main Loop (`mainStepProg`, `mainLoop`) -/

/-- One iteration of the Section 4 main loop implementing Cases 1, 2, and 3 (`main.tex:588-600`,
with the boundary guards for Case 2 `uDeg[v] ≤ 1` and Case 3 popping from `W0`). Returns `1` while
active and `0` when all three waiting lists are empty. -/
@[expose] def mainStepProg (d : WramCtx × ℕ) : Memory.Prog ℕ := do
  let (c, _active) := d
  let w2h ← Memory.read (w2HeadAddr c)
  let w2t ← Memory.read (w2TailAddr c)
  if w2h < w2t ∧ w2h < c.n then
    let u ← Memory.read (w2ArrAddr c w2h)
    Memory.write (w2HeadAddr c) (w2h + 1)
    if u < c.n then
      let deg ← Memory.read (uDegAddr c u)
      if deg = 1 then
        let w1t ← Memory.read (w1TailAddr c)
        if w1t < c.n then
          Memory.write (w1ArrAddr c w1t) u
          Memory.write (w1TailAddr c) (w1t + 1)
          pure 1
        else pure 1
      else if 2 ≤ deg then
        expandProg (c, u)
        pure 1
      else pure 1
    else pure 1
  else
    let w1h ← Memory.read (w1HeadAddr c)
    let w1t ← Memory.read (w1TailAddr c)
    if w1h < w1t ∧ w1h < c.n then
      let u ← Memory.read (w1ArrAddr c w1h)
      Memory.write (w1HeadAddr c) (w1h + 1)
      if u < c.n then
        let deg ← Memory.read (uDegAddr c u)
        if deg = 1 then
          let h ← Memory.read (uHeadAddr c u)
          if h < 2 * c.m then
            let v ← Memory.read (heTargetAddr c h)
            if v < c.n then
              let dv ← Memory.read (uDegAddr c v)
              if dv ≤ 1 then
                let w0t ← Memory.read (w0TopAddr c)
                if w0t < c.n then
                  Memory.write (w0ArrAddr c w0t) u
                  Memory.write (w0TopAddr c) (w0t + 1)
                  pure 1
                else pure 1
              else
                expandProg (c, u)
                pure 1
            else pure 1
          else pure 1
        else pure 1
      else pure 1
    else
      let w0t ← Memory.read (w0TopAddr c)
      if 0 < w0t ∧ w0t ≤ c.n then
        let w0t' := w0t - 1
        Memory.write (w0TopAddr c) w0t'
        let u ← Memory.read (w0ArrAddr c w0t')
        if u < c.n then
          expandProg (c, u)
          pure 1
        else pure 1
      else
        pure 0

theorem one_le_memoryCost_mainStepProg (d : WramCtx × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (mainStepProg d) s := by
  rcases d with ⟨c, active⟩
  unfold mainStepProg
  dsimp only
  rw [memoryCost_bind']; simp

/-- Safe-step predicate for `mainStepProg`: every `expandProg (c, u)` invoked in Cases 1–3
satisfies `ExpandTerminates`. -/
@[expose] def MainStepExpandSafe (c : WramCtx) (s : Memory.State) : Prop :=
  let w2h := s.mem (w2HeadAddr c)
  let w2t := s.mem (w2TailAddr c)
  if w2h < w2t ∧ w2h < c.n then
    let u := s.mem (w2ArrAddr c w2h)
    let s1 : Memory.State := ⟨Function.update s.mem (w2HeadAddr c) (w2h + 1), s.frontier⟩
    u < c.n → 2 ≤ s1.mem (uDegAddr c u) → ExpandTerminates c u s1
  else
    let w1h := s.mem (w1HeadAddr c)
    let w1t := s.mem (w1TailAddr c)
    if w1h < w1t ∧ w1h < c.n then
      let u := s.mem (w1ArrAddr c w1h)
      let s1 : Memory.State := ⟨Function.update s.mem (w1HeadAddr c) (w1h + 1), s.frontier⟩
      u < c.n → s1.mem (uDegAddr c u) = 1 →
        let h := s1.mem (uHeadAddr c u)
        h < 2 * c.m →
          let v := s1.mem (heTargetAddr c h)
          v < c.n → ¬(s1.mem (uDegAddr c v) ≤ 1) → ExpandTerminates c u s1
    else
      let w0t := s.mem (w0TopAddr c)
      0 < w0t ∧ w0t ≤ c.n →
        let s1 : Memory.State := ⟨Function.update s.mem (w0TopAddr c) (w0t - 1), s.frontier⟩
        let u := s1.mem (w0ArrAddr c (w0t - 1))
        u < c.n → ExpandTerminates c u s1

theorem mainStepProg_realizes :
    Realizes .exact mainStepProg (WordEncoding.encode (α := WramCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => WramCtxFits w d.1 ∧ AllAdjTerminate d.1 s ∧ MainStepExpandSafe d.1 s)
      (fun _ _ => 0) := by
  unfold mainStepProg
  realize [expandProg_realizes]
  all_goals
    rcases d with ⟨c, active⟩
    simp only [wramCtxFits_iff] at *
    first
    | exact h.1
    | exact h.1.2.of_le (by omega)
    | omega
    | exact allAdjTerminate_congr
        (fun v hv => Function.update_of_ne
          (by simp only [headerAddr_offsets, vertexAddr_offsets]; omega) _ _)
        (fun k hk => Function.update_of_ne
          (by simp only [headerAddr_offsets, halfEdgeAddr_offsets]; omega) _ _) h.2.1
    | (have hm := h.2.2
       unfold MainStepExpandSafe at hm
       dsimp only at hm
       first
       | (rw [ite_eq_left (by omega)] at hm; exact hm (by omega) (by omega))
       | (rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hm
          exact hm (by omega) (by omega) (by omega) (by omega) (by omega))
       | (rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hm
          exact hm (by omega) (by omega)))

theorem validHistory_mainStepProg {w : ℕ} {d : WramCtx × ℕ} {s : Memory.State}
    (hr : WramCtxReady w d.1 s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mainStepProg d)) := by
  rcases d with ⟨c, active⟩
  obtain ⟨hwf, hfr, hsb, hfit⟩ := hr
  have hfr' : c.sb + (16 + 8 * c.n + 14 * c.m) ≤ s.frontier := by
    rw [← scratchSize_eq_add]; exact hfr
  have hfit' : Fits w (c.sb + (16 + 8 * c.n + 14 * c.m)) := by
    rw [← scratchSize_eq_add]; exact hfit
  unfold mainStepProg
  dsimp only
  refine validHistory_read_bind (by simp only [headerAddr_offsets]; omega) <|
    validHistory_read_bind (by simp only [headerAddr_offsets]; omega) <|
    validHistory_ite (fun ⟨hw2lt, hw2n⟩ => ?_) (fun _ => ?_)
  · refine validHistory_read_bind (by simp only [vertexAddr_offsets]; omega) <|
      validHistory_write_bind (by simp only [headerAddr_offsets]; omega)
        (hfit'.of_le (by omega)) <|
      validHistory_ite (fun hu =>
        validHistory_read_bind (by simp only [vertexAddr_offsets] at hu ⊢; omega) <|
        validHistory_ite (fun _ =>
          validHistory_read_bind (by simp only [headerAddr_offsets]; omega) <|
          validHistory_ite (fun hw1 =>
            validHistory_write_bind (by simp only [vertexAddr_offsets] at hw1 ⊢; omega)
              (hfit'.of_le (by omega)) <|
            validHistory_write_bind (by simp only [headerAddr_offsets]; omega)
              (hfit'.of_le (by dsimp only at hw1 ⊢; omega))
              (validHistory_pure _ _ _))
            (fun _ => validHistory_pure _ _ _))
        (fun _ => validHistory_ite (fun _ => validHistory_bind_step
          (validHistory_expandProg ⟨hwf.step (o := .write _ _)
            ⟨by simp only [headerAddr_offsets]; omega, hfit'.of_le (by omega)⟩, hfr, hsb, hfit⟩)
          (validHistory_pure _ _ _)) (fun _ => validHistory_pure _ _ _)))
        (fun _ => validHistory_pure _ _ _)
  · refine validHistory_read_bind (by simp only [headerAddr_offsets]; omega) <|
      validHistory_read_bind (by simp only [headerAddr_offsets]; omega) <|
      validHistory_ite (fun ⟨hw1lt, hw1n⟩ => ?_) (fun _ => ?_)
    · refine validHistory_read_bind (by simp only [vertexAddr_offsets]; omega) <|
        validHistory_write_bind (by simp only [headerAddr_offsets]; omega)
          (hfit'.of_le (by omega)) <|
        validHistory_ite (fun hu =>
          validHistory_read_bind (by simp only [vertexAddr_offsets] at hu ⊢; omega) <|
          validHistory_ite (fun _ =>
            validHistory_read_bind (by simp only [vertexAddr_offsets] at hu ⊢; omega) <|
            validHistory_ite (fun hh =>
              validHistory_read_bind (by simp only [halfEdgeAddr_offsets] at hh ⊢; omega) <|
              validHistory_ite (fun hv =>
                validHistory_read_bind (by simp only [vertexAddr_offsets] at hv ⊢; omega) <|
                validHistory_ite (fun _ =>
                  validHistory_read_bind (by simp only [headerAddr_offsets]; omega) <|
                  validHistory_ite (fun hw0 =>
                    validHistory_write_bind (by simp only [vertexAddr_offsets] at hw0 ⊢; omega)
                      (hfit'.of_le (by omega)) <|
                    validHistory_write_bind (by simp only [headerAddr_offsets]; omega)
                      (hfit'.of_le (by dsimp only at hw0 ⊢; omega)) (validHistory_pure _ _ _))
                    (fun _ => validHistory_pure _ _ _))
                (fun _ => validHistory_bind_step
                  (validHistory_expandProg ⟨hwf.step (o := .write _ _)
                    ⟨by simp only [headerAddr_offsets]; omega, hfit'.of_le (by omega)⟩,
                    hfr, hsb, hfit⟩)
                  (validHistory_pure _ _ _)))
              (fun _ => validHistory_pure _ _ _))
            (fun _ => validHistory_pure _ _ _))
          (fun _ => validHistory_pure _ _ _))
        (fun _ => validHistory_pure _ _ _)
    · refine validHistory_read_bind (by simp only [headerAddr_offsets]; omega) <|
        validHistory_ite (fun ⟨hw0pos, hw0n⟩ => ?_) (fun _ => validHistory_pure _ _ _)
      refine validHistory_write_bind (by simp only [headerAddr_offsets]; omega)
          (hfit'.of_le (by omega)) <|
        validHistory_read_bind (by simp only [vertexAddr_offsets]; omega) <|
        validHistory_ite (fun hu => validHistory_bind_step
          (validHistory_expandProg ⟨hwf.step (o := .write _ _)
            ⟨by simp only [headerAddr_offsets]; omega, hfit'.of_le (by omega)⟩, hfr, hsb, hfit⟩)
          (validHistory_pure _ _ _)) (fun _ => validHistory_pure _ _ _)

theorem preservesAt_mainStepProg {a : ℕ} {d : WramCtx × ℕ} (ha : ImmutableAddr d.1 a) :
    PreservesAt a (mainStepProg d) := fun s => by
  rcases d with ⟨c, active⟩
  unfold mainStepProg
  dsimp only
  have hac : ImmutableAddr c a := ha
  have ha' := (immutableAddr_iff c a).mp ha
  have hne_w2h : a ≠ w2HeadAddr c := by
    simp only [headerAddr_offsets]; rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  have hne_w1h : a ≠ w1HeadAddr c := by
    simp only [headerAddr_offsets]; rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  have hne_w1t : a ≠ w1TailAddr c := by
    simp only [headerAddr_offsets]; rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  have hne_w0t : a ≠ w0TopAddr c := by
    simp only [headerAddr_offsets]; rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  have hne_w1a : ∀ i < c.n, a ≠ w1ArrAddr c i := fun i hi => by
    simp only [vertexAddr_offsets]; rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  have hne_w0a : ∀ i < c.n, a ≠ w0ArrAddr c i := fun i hi => by
    simp only [vertexAddr_offsets]; rcases ha' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  rw [clientState_bind_read, clientState_bind_read, prog_clientState_ite]
  by_cases h1 : s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n
  · rw [ite_eq_left h1, clientState_bind_read, clientState_bind_write, prog_clientState_ite]
    split_ifs
    · rw [clientState_bind_read, prog_clientState_ite]
      split_ifs
      · rw [clientState_bind_read, prog_clientState_ite]
        split_ifs with hw1
        · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
          dsimp only at hw1 ⊢
          rw [Function.update_of_ne hne_w1t, Function.update_of_ne (hne_w1a _ hw1),
            Function.update_of_ne hne_w2h]
        · rw [clientState_pure]; exact Function.update_of_ne hne_w2h _ _
      · rw [clientState_bind, clientState_pure, preservesAt_expandProg (d := (c, _)) hac]
        exact Function.update_of_ne hne_w2h _ _
      · rw [clientState_pure]; exact Function.update_of_ne hne_w2h _ _
    · rw [clientState_pure]; exact Function.update_of_ne hne_w2h _ _
  · rw [ite_eq_right h1, clientState_bind_read, clientState_bind_read, prog_clientState_ite]
    by_cases h2 : s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n
    · rw [ite_eq_left h2, clientState_bind_read, clientState_bind_write, prog_clientState_ite]
      split_ifs
      · rw [clientState_bind_read, prog_clientState_ite]
        split_ifs
        · rw [clientState_bind_read, prog_clientState_ite]
          split_ifs
          · rw [clientState_bind_read, prog_clientState_ite]
            split_ifs
            · rw [clientState_bind_read, prog_clientState_ite]
              split_ifs
              · rw [clientState_bind_read, prog_clientState_ite]
                split_ifs with hw0
                · rw [clientState_bind_write, clientState_bind_write, clientState_pure]
                  dsimp only at hw0 ⊢
                  rw [Function.update_of_ne hne_w0t, Function.update_of_ne (hne_w0a _ hw0),
                    Function.update_of_ne hne_w1h]
                · rw [clientState_pure]; exact Function.update_of_ne hne_w1h _ _
              · rw [clientState_bind, clientState_pure, preservesAt_expandProg (d := (c, _)) hac]
                exact Function.update_of_ne hne_w1h _ _
            · rw [clientState_pure]; exact Function.update_of_ne hne_w1h _ _
          · rw [clientState_pure]; exact Function.update_of_ne hne_w1h _ _
        · rw [clientState_pure]; exact Function.update_of_ne hne_w1h _ _
      · rw [clientState_pure]; exact Function.update_of_ne hne_w1h _ _
    · rw [ite_eq_right h2, clientState_bind_read, prog_clientState_ite]
      split_ifs
      · rw [clientState_bind_write, clientState_bind_read, prog_clientState_ite]
        split_ifs
        · rw [clientState_bind, clientState_pure, preservesAt_expandProg (d := (c, _)) hac]
          exact Function.update_of_ne hne_w0t _ _
        · rw [clientState_pure]; exact Function.update_of_ne hne_w0t _ _
      · rw [clientState_pure]

theorem allAdjTerminate_mainStepProg {d : WramCtx × ℕ} {s : Memory.State}
    (hall : AllAdjTerminate d.1 s) :
    AllAdjTerminate d.1 ((Memory.spec 0).clientState s (mainStepProg d)) :=
  allAdjTerminate_congr
    (fun v hv => preservesAt_mainStepProg
      (Or.inr (Or.inl ⟨by simp only [vertexAddr_offsets]; omega,
        by simp only [vertexAddr_offsets]; omega⟩)) s)
    (fun h hh => preservesAt_mainStepProg
      (Or.inr (Or.inr (Or.inl ⟨by simp only [halfEdgeAddr_offsets]; omega,
        by simp only [halfEdgeAddr_offsets]; omega⟩))) s) hall

/-! ### 3. Top-Level Program `mlstProg` and Exact-Basis Realization -/

/-- Termination and inner-expansion safety predicate for the Section 4 outer loop. -/
abbrev MainLoopSafe (c : WramCtx) (s : Memory.State) : Prop :=
  whileSafe (fun (_ : WramCtx) (active : ℕ) => active ≠ 0) mainStepProg
    (fun _ d t => MainStepExpandSafe d.1 t) 0 c (4 * c.n + 1) 1 s

private theorem whileSafe_main_of_safe {w : ℕ} {c : WramCtx} (hfit : WramCtxFits w c) :
    ∀ k active s, AllAdjTerminate c s →
      whileSafe (fun (_ : WramCtx) (active : ℕ) => active ≠ 0) mainStepProg
        (fun _ d t => MainStepExpandSafe d.1 t) 0 c k active s →
      whileSafe (fun (_ : WramCtx) (active : ℕ) => active ≠ 0) mainStepProg
        (fun w _ t => WramCtxFits w c ∧ AllAdjTerminate c t ∧ MainStepExpandSafe c t)
        w c k active s
  | 0, _, _, _, hs => hs
  | k + 1, active, s, hall, hs => by
    by_cases ha : active ≠ 0
    · unfold whileSafe at hs ⊢
      rw [ite_eq_left ha] at hs ⊢
      exact ⟨⟨hfit, hall, hs.1⟩, whileSafe_main_of_safe hfit k _ _
        (allAdjTerminate_mainStepProg (d := (c, active)) hall) hs.2⟩
    · unfold whileSafe
      rw [ite_eq_right ha]
      trivial

/-- Standalone Section 4 main `boundedWhile` loop. -/
@[expose] def mainLoop (c : WramCtx) : Memory.Prog Unit := do
  let _ ← boundedWhile (fun (_ : WramCtx) (active : ℕ) => active ≠ 0)
    mainStepProg c (4 * c.n + 1) 1
  pure ()

theorem mainLoop_realizes :
    Realizes .exact mainLoop (WordEncoding.encode (α := WramCtx))
      (WordEncoding.encode (α := Unit))
      (fun w c s => WramCtxFits w c ∧ AllAdjTerminate c s ∧ MainLoopSafe c s)
      (fun _ _ => 0) := by
  have hraw : Realizes .exact mainLoop (WordEncoding.encode (α := WramCtx))
      (WordEncoding.encode (α := Unit))
      (fun w c s => WramCtxFits w c ∧ AllAdjTerminate c s ∧ MainLoopSafe c s)
      (fun c s => whileWork (fun (_ : WramCtx) (active : ℕ) => active ≠ 0)
        mainStepProg (fun _ _ => 0) c (4 * c.n + 1) 1 s) := by
    unfold mainLoop
    realize [mainStepProg_realizes]
    · simp only [wramCtxFits_iff] at *; exact h.1.2.of_le (by omega)
    · intro _; exact whileSafe_main_of_safe h.1 (4 * d.n + 1) 1 s h.2.1 h.2.2
  exact hraw.mono_mul 1 fun c s => by
    have hw := whileWork_zero_le (fun (_ : WramCtx) (active : ℕ) => active ≠ 0) mainStepProg
      one_le_memoryCost_mainStepProg c (4 * c.n + 1) 1 s
    have hmc : memoryCost (mainLoop c) s =
        memoryCost (boundedWhile (fun (_ : WramCtx) (active : ℕ) => active ≠ 0)
          mainStepProg c (4 * c.n + 1) 1) s := by
      unfold mainLoop; rw [memoryCost_bind', memoryCost_pure]; omega
    rw [hmc]; omega

/-- Complete Section 4 linear-time Word RAM program taking `(n, m)` (with edge list at memory
addresses `3 .. 2 + 2 * m` in `State.init` convention) and returning `parentBase`, the base address
of the output spanning tree's parent array `parent[0 .. n - 1]`. -/
@[expose] def mlstProg (nm : ℕ × ℕ) : Memory.Prog ℕ := do
  let (n, m) := nm
  let sb ← Memory.allocDirty (scratchSize n m)
  let c : WramCtx := ⟨n, m, sb⟩
  initGraphProg c
  let root ← findRootProg c
  if root < n then
    addVertexProg (c, ((root, root), 0))
    expandProg (c, root)
    mainLoop c
    pure (parentAddr c 0)
  else
    fillRange ((parentAddr c 0, 0), n)
    pure (parentAddr c 0)

/-- Entry-state safety precondition for `mlstProg`: word-width fit of allocated memory plus
termination of the adjacency, expansion, and main loops on the initialized state. -/
@[expose] def MlstSafe (w : ℕ) (nm : ℕ × ℕ) (s : Memory.State) : Prop :=
  let n := nm.1
  let m := nm.2
  let c : WramCtx := ⟨n, m, s.frontier⟩
  3 + 2 * m ≤ s.frontier ∧ Fits w (s.frontier + scratchSize n m) ∧
    let s1 := (Memory.spec 0).clientState ⟨s.mem, s.frontier + scratchSize n m⟩ (initGraphProg c)
    let root := (Memory.spec 0).clientResult s1 (findRootProg c)
    root < n →
      AllAdjTerminate c s1 ∧
        let s2 := (Memory.spec 0).clientState s1 (addVertexProg (c, ((root, root), 0)))
        ExpandTerminates c root s2 ∧
          let s3 := (Memory.spec 0).clientState s2 (expandProg (c, root))
          MainLoopSafe c s3

theorem mlstProg_realizes :
    Realizes .exact mlstProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ)) MlstSafe (fun _ _ => 0) := by
  unfold mlstProg
  realize [initGraphProg_realizes, findRootProg_realizes, addVertexProg_realizes,
    expandProg_realizes, mainLoop_realizes, fillRange_realizes]
  all_goals
    simp only [MlstSafe, wramCtxFits_iff, scratchSize_eq_add] at *
    try exact ⟨h.1, h.2.1⟩
    try exact h.2.1.of_le (by omega)
  · rw [clientState_findRootProg]; exact (h.2.2 ‹_›).1
  · rw [clientState_findRootProg]
    exact allAdjTerminate_addVertexProg
      (d := (⟨d.1, d.2, s.frontier⟩, ((_, _), 0))) (h.2.2 ‹_›).1
  · rw [clientState_findRootProg]; exact (h.2.2 ‹_›).2.1
  · rw [clientState_findRootProg]
    exact allAdjTerminate_expandProg (d := (⟨d.1, d.2, s.frontier⟩, _))
      (allAdjTerminate_addVertexProg (d := (⟨d.1, d.2, s.frontier⟩, ((_, _), 0))) (h.2.2 ‹_›).1)
  · rw [clientState_findRootProg]; exact (h.2.2 ‹_›).2.2

theorem validHistory_mlstProg {w : ℕ} {nm : ℕ × ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hsb : 3 + 2 * nm.2 ≤ s.frontier)
    (hfit : Fits w (s.frontier + scratchSize nm.1 nm.2)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mlstProg nm)) := by
  rcases nm with ⟨n, m⟩
  dsimp only at hsb hfit
  unfold mlstProg mainLoop
  dsimp only
  refine validHistory_allocDirty_bind hfit ?_
  let c : WramCtx := ⟨n, m, s.frontier⟩
  have hwf0 : Memory.WellFormed w ⟨s.mem, s.frontier + scratchSize n m⟩ :=
    hwf.step (o := .allocDirty (scratchSize n m)) hfit
  have hinv0 : Memory.WellFormed w ⟨s.mem, s.frontier + scratchSize n m⟩ ∧
      c.sb + scratchSize c.n c.m ≤
        (⟨s.mem, s.frontier + scratchSize n m⟩ : Memory.State).frontier :=
    ⟨hwf0, le_rfl⟩
  have hi := validHistory_initGraphProg ⟨hinv0.1, hinv0.2, hsb, hfit⟩
  refine validHistory_bind_step hi ?_
  have hinv1 := MonotoneMemInv.pres
    (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv0 hi
  have hf := validHistory_findRootProg ⟨hinv1.1, hinv1.2, hsb, hfit⟩
  refine validHistory_bind_step hf ?_
  rw [clientState_findRootProg]
  let s1 := (Memory.spec 0).clientState ⟨s.mem, s.frontier + scratchSize n m⟩ (initGraphProg c)
  let root := (Memory.spec 0).clientResult s1 (findRootProg c)
  refine validHistory_ite (fun hroot => ?_) (fun _ => ?_)
  · have ha := validHistory_addVertexProg (d := (c, ((root, root), 0))) (s := s1)
      ⟨hinv1.1, hinv1.2, hsb, hfit⟩
    refine validHistory_bind_step ha ?_
    have hinv2 := MonotoneMemInv.pres
      (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv1 ha
    have he := validHistory_expandProg (d := (c, root)) ⟨hinv2.1, hinv2.2, hsb, hfit⟩
    refine validHistory_bind_step he ?_
    have hinv3 := MonotoneMemInv.pres
      (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier) hinv2 he
    refine validHistory_bind_step (validHistory_bind_step
      (validHistory_boundedWhile_inv
        (Inv := fun t => Memory.WellFormed w t ∧ c.sb + scratchSize c.n c.m ≤ t.frontier)
        (fun (_ : WramCtx) (active : ℕ) => active ≠ 0) mainStepProg c
        (fun active t ht _ => validHistory_mainStepProg ⟨ht.1, ht.2, hsb, hfit⟩)
        (4 * n + 1) 1 hinv3)
      (validHistory_pure _ _ _)) (validHistory_pure _ _ _)
  · exact validHistory_bind_step (validHistory_fillRange (parentAddr c 0) 0 n hinv1.1
      (by
        have hfr1 := hinv1.2
        simp only [c, scratchSize_eq_add, vertexAddr_offsets] at hfr1 ⊢
        omega)
      (fits_zero w)) (validHistory_pure _ _ _)

/-! ### 4. Semantic Branch Evaluation Lemmas for `expandProg`, `mainStepProg`, and `mlstProg` -/

/-- State, result, and cost evaluation of `expandStep ((c, u), h)` when `u < c.n` and
`h < 2 * c.m`. -/
theorem expandStep_eval_of_lt {c : WramCtx} {u h v : ℕ} {s : Memory.State}
    (hu : u < c.n) (hh : h < 2 * c.m) (hv : s.mem (heTargetAddr c h) = v) :
    (Memory.spec 0).clientState s (expandStep ((c, u), h)) =
      (Memory.spec 0).clientState s (addVertexProg (c, ((v, u), 1))) ∧
    (Memory.spec 0).clientResult s (expandStep ((c, u), h)) =
      ((Memory.spec 0).clientState s (addVertexProg (c, ((v, u), 1)))).mem (uHeadAddr c u) ∧
    memoryCost (expandStep ((c, u), h)) s =
      2 + memoryCost (addVertexProg (c, ((v, u), 1))) s := by
  refine ⟨?_, ?_, ?_⟩
  · unfold expandStep; dsimp only
    rw [prog_clientState_ite, ite_eq_left ⟨hu, hh⟩, clientState_bind_read, hv, clientState_bind,
      clientState_read]
  · unfold expandStep; dsimp only
    rw [prog_clientResult_ite, ite_eq_left ⟨hu, hh⟩, clientResult_bind_read, hv, clientResult_bind,
      clientResult_read]
  · unfold expandStep; dsimp only
    rw [memoryCost_ite, ite_eq_left ⟨hu, hh⟩, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, hv, memoryCost_bind', memoryCost_read]
    omega

/-- State and cost decomposition of `expandProg (c, u)` into its `boundedWhile` loop when
`u < c.n`. -/
theorem expandProg_eval_of_lt {c : WramCtx} {u : ℕ} {s : Memory.State} (hu : u < c.n) :
    (Memory.spec 0).clientState s (expandProg (c, u)) =
      (Memory.spec 0).clientState s
        (boundedWhile (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m)
          expandStep (c, u) c.n (s.mem (uHeadAddr c u))) ∧
    memoryCost (expandProg (c, u)) s =
      1 + memoryCost
        (boundedWhile (fun (cu : WramCtx × ℕ) (h : ℕ) => h < 2 * cu.1.m)
          expandStep (c, u) c.n (s.mem (uHeadAddr c u))) s := by
  refine ⟨?_, ?_⟩
  · unfold expandProg expandLoop; dsimp only
    rw [prog_clientState_ite, ite_eq_left hu, clientState_bind_read, clientState_bind,
      clientState_pure]
  · unfold expandProg expandLoop; dsimp only
    rw [memoryCost_ite, ite_eq_left hu, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_bind', memoryCost_pure]
    omega

/-- Helper factoring the common `W2`-nonempty `memoryCost` prefix of `mainStepProg`. -/
private theorem memoryCost_mainStepProg_w2_prefix {c : WramCtx} {active u : ℕ} {s : Memory.State}
    (hcond1 : s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n)
    (hu_read : s.mem (w2ArrAddr c (s.mem (w2HeadAddr c))) = u) (hu_lt : u < c.n) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1), s.frontier⟩
    memoryCost (mainStepProg (c, active)) s =
      5 + memoryCost (if s1.mem (uDegAddr c u) = 1 then do
          let w1t ← Memory.read (w1TailAddr c)
          if w1t < c.n then do
            Memory.write (w1ArrAddr c w1t) u
            Memory.write (w1TailAddr c) (w1t + 1)
            pure 1
          else pure 1
        else if 2 ≤ s1.mem (uDegAddr c u) then do
          expandProg (c, u)
          pure 1
        else pure 1) s1 := by
  intro s1
  unfold mainStepProg; dsimp only
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_ite, ite_eq_left hcond1, memoryCost_bind', memoryCost_read,
    clientResult_read, clientState_read, hu_read, memoryCost_bind', memoryCost_write,
    clientState_write, memoryCost_ite, ite_eq_left hu_lt, memoryCost_bind',
    memoryCost_read, clientResult_read, clientState_read]
  dsimp only [s1]
  omega

/-- Evaluation of `mainStepProg` in Case 1a (`W2` nonempty, `uDeg[u] = 1`, defer to `W1`). -/
theorem mainStepProg_eval_w2_deg1 {c : WramCtx} {active u : ℕ} {s : Memory.State}
    (hcond1 : s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n)
    (hu_read : s.mem (w2ArrAddr c (s.mem (w2HeadAddr c))) = u) (hu_lt : u < c.n)
    (hdeg1 : (⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c u) = 1)
    (hw1t_lt : s.mem (w1TailAddr c) < c.n) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1), s.frontier⟩
    MainStepExpandSafe c s ∧
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) = 1 ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) =
      ⟨Function.update (Function.update s1.mem (w1ArrAddr c (s.mem (w1TailAddr c))) u)
        (w1TailAddr c) (s.mem (w1TailAddr c) + 1), s.frontier⟩ ∧
    memoryCost (mainStepProg (c, active)) s ≤ 8 := by
  intro s1
  have hw1t_s1 : s1.mem (w1TailAddr c) = s.mem (w1TailAddr c) :=
    Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
  have hw1t_lt' : s1.mem (w1TailAddr c) < c.n := by rw [hw1t_s1]; exact hw1t_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MainStepExpandSafe; dsimp only; rw [ite_eq_left hcond1, hu_read]
    intro _ hge2
    change s1.mem (uDegAddr c u) = 1 at hdeg1
    change 2 ≤ s1.mem (uDegAddr c u) at hge2
    omega
  · unfold mainStepProg; dsimp only
    rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite,
      ite_eq_left hcond1, clientResult_bind_read, hu_read, clientResult_bind_write,
      prog_clientResult_ite, ite_eq_left hu_lt, clientResult_bind_read]
    change (Memory.spec 0).clientResult s1 (if s1.mem (uDegAddr c u) = 1 then _ else _) = 1
    rw [prog_clientResult_ite, ite_eq_left hdeg1, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_left hw1t_lt', clientResult_bind_write,
      clientResult_bind_write, clientResult_pure]
  · unfold mainStepProg; dsimp only
    rw [clientState_bind_read, clientState_bind_read, prog_clientState_ite,
      ite_eq_left hcond1, clientState_bind_read, hu_read, clientState_bind_write,
      prog_clientState_ite, ite_eq_left hu_lt, clientState_bind_read]
    change (Memory.spec 0).clientState s1 (if s1.mem (uDegAddr c u) = 1 then _ else _) = _
    rw [prog_clientState_ite, ite_eq_left hdeg1, clientState_bind_read,
      prog_clientState_ite, ite_eq_left hw1t_lt', hw1t_s1, clientState_bind_write,
      clientState_bind_write, clientState_pure]
  · rw [memoryCost_mainStepProg_w2_prefix hcond1 hu_read hu_lt]
    dsimp only
    rw [memoryCost_ite, ite_eq_left hdeg1, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_ite, ite_eq_left hw1t_lt',
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
      memoryCost_write, memoryCost_pure]

/-- Evaluation of `mainStepProg` in Case 1b (`W2` nonempty, `uDeg[u] ≥ 2`, expand `u`). -/
theorem mainStepProg_eval_w2_deg2 {c : WramCtx} {active u : ℕ} {s : Memory.State}
    (hcond1 : s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n)
    (hu_read : s.mem (w2ArrAddr c (s.mem (w2HeadAddr c))) = u) (hu_lt : u < c.n)
    (hdeg1 : (⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c u) ≠ 1)
    (hdeg2 : 2 ≤ (⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c u))
    (hexp : ExpandTerminates c u
      ⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1), s.frontier⟩) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1), s.frontier⟩
    MainStepExpandSafe c s ∧
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) = 1 ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) =
      (Memory.spec 0).clientState s1 (expandProg (c, u)) ∧
    memoryCost (mainStepProg (c, active)) s = 5 + memoryCost (expandProg (c, u)) s1 := by
  intro s1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MainStepExpandSafe; dsimp only; rw [ite_eq_left hcond1, hu_read]
    intro _ _; exact hexp
  · unfold mainStepProg; dsimp only
    rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite,
      ite_eq_left hcond1, clientResult_bind_read, hu_read, clientResult_bind_write,
      prog_clientResult_ite, ite_eq_left hu_lt, clientResult_bind_read]
    change (Memory.spec 0).clientResult s1 (if s1.mem (uDegAddr c u) = 1 then _ else _) = 1
    rw [prog_clientResult_ite, ite_eq_right hdeg1, prog_clientResult_ite, ite_eq_left hdeg2,
      clientResult_bind, clientResult_pure]
  · unfold mainStepProg; dsimp only
    rw [clientState_bind_read, clientState_bind_read, prog_clientState_ite,
      ite_eq_left hcond1, clientState_bind_read, hu_read, clientState_bind_write,
      prog_clientState_ite, ite_eq_left hu_lt, clientState_bind_read]
    change (Memory.spec 0).clientState s1 (if s1.mem (uDegAddr c u) = 1 then _ else _) = _
    rw [prog_clientState_ite, ite_eq_right hdeg1, prog_clientState_ite, ite_eq_left hdeg2,
      clientState_bind, clientState_pure]
  · rw [memoryCost_mainStepProg_w2_prefix hcond1 hu_read hu_lt]
    dsimp only
    rw [memoryCost_ite, ite_eq_right hdeg1, memoryCost_ite, ite_eq_left hdeg2,
      memoryCost_bind', memoryCost_pure]
    dsimp only [s1]
    omega

/-- Evaluation of `mainStepProg` in Case 1c (`W2` nonempty, `uDeg[u] = 0`, skip `u`). -/
theorem mainStepProg_eval_w2_deg0 {c : WramCtx} {active u : ℕ} {s : Memory.State}
    (hcond1 : s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n)
    (hu_read : s.mem (w2ArrAddr c (s.mem (w2HeadAddr c))) = u) (hu_lt : u < c.n)
    (hdeg1 : (⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c u) ≠ 1)
    (hdeg2 : ¬2 ≤ (⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c u)) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w2HeadAddr c) (s.mem (w2HeadAddr c) + 1), s.frontier⟩
    MainStepExpandSafe c s ∧
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) = 1 ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) = s1 ∧
    memoryCost (mainStepProg (c, active)) s ≤ 5 := by
  intro s1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MainStepExpandSafe; dsimp only; rw [ite_eq_left hcond1, hu_read]
    intro _ hge2
    change ¬2 ≤ s1.mem (uDegAddr c u) at hdeg2
    change 2 ≤ s1.mem (uDegAddr c u) at hge2
    omega
  · unfold mainStepProg; dsimp only
    rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite,
      ite_eq_left hcond1, clientResult_bind_read, hu_read, clientResult_bind_write,
      prog_clientResult_ite, ite_eq_left hu_lt, clientResult_bind_read]
    change (Memory.spec 0).clientResult s1 (if s1.mem (uDegAddr c u) = 1 then _ else _) = 1
    rw [prog_clientResult_ite, ite_eq_right hdeg1, prog_clientResult_ite, ite_eq_right hdeg2,
      clientResult_pure]
  · unfold mainStepProg; dsimp only
    rw [clientState_bind_read, clientState_bind_read, prog_clientState_ite,
      ite_eq_left hcond1, clientState_bind_read, hu_read, clientState_bind_write,
      prog_clientState_ite, ite_eq_left hu_lt, clientState_bind_read]
    change (Memory.spec 0).clientState s1 (if s1.mem (uDegAddr c u) = 1 then _ else _) = _
    rw [prog_clientState_ite, ite_eq_right hdeg1, prog_clientState_ite, ite_eq_right hdeg2,
      clientState_pure]
  · rw [memoryCost_mainStepProg_w2_prefix hcond1 hu_read hu_lt]
    dsimp only
    rw [memoryCost_ite, ite_eq_right hdeg1, memoryCost_ite, ite_eq_right hdeg2, memoryCost_pure]

/-- Helper factoring the common `W1`-nonempty result/state/cost prefix of `mainStepProg`. -/
private theorem mainStepProg_w1_prefix {c : WramCtx} {active u : ℕ} {s : Memory.State}
    (hcond1_neg : ¬(s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n))
    (hcond2 : s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n)
    (hu_read : s.mem (w1ArrAddr c (s.mem (w1HeadAddr c))) = u) (hu_lt : u < c.n) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1), s.frontier⟩
    let cont : Memory.Prog ℕ :=
      if s1.mem (uDegAddr c u) = 1 then do
        let h ← Memory.read (uHeadAddr c u)
        if h < 2 * c.m then do
          let v ← Memory.read (heTargetAddr c h)
          if v < c.n then do
            let dv ← Memory.read (uDegAddr c v)
            if dv ≤ 1 then do
              let w0t ← Memory.read (w0TopAddr c)
              if w0t < c.n then do
                Memory.write (w0ArrAddr c w0t) u
                Memory.write (w0TopAddr c) (w0t + 1)
                pure 1
              else pure 1
            else do
              expandProg (c, u)
              pure 1
          else pure 1
        else pure 1
      else pure 1
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) =
      (Memory.spec 0).clientResult s1 cont ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) =
      (Memory.spec 0).clientState s1 cont ∧
    memoryCost (mainStepProg (c, active)) s = 7 + memoryCost cont s1 := by
  intro s1 cont
  refine ⟨?_, ?_, ?_⟩
  · unfold mainStepProg; dsimp only
    rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite,
      ite_eq_right hcond1_neg, clientResult_bind_read, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_left hcond2, clientResult_bind_read, hu_read,
      clientResult_bind_write, prog_clientResult_ite, ite_eq_left hu_lt,
      clientResult_bind_read]
  · unfold mainStepProg; dsimp only
    rw [clientState_bind_read, clientState_bind_read, prog_clientState_ite,
      ite_eq_right hcond1_neg, clientState_bind_read, clientState_bind_read,
      prog_clientState_ite, ite_eq_left hcond2, clientState_bind_read, hu_read,
      clientState_bind_write, prog_clientState_ite, ite_eq_left hu_lt,
      clientState_bind_read]
  · unfold mainStepProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_ite, ite_eq_right hcond1_neg, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_ite, ite_eq_left hcond2,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_read,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_ite,
      ite_eq_left hu_lt, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    dsimp only [s1, cont]
    omega

/-- Evaluation of `mainStepProg` in Case 2a (`W2` empty, `W1` nonempty, defer `u` to `W0`). -/
theorem mainStepProg_eval_w1_defer {c : WramCtx} {active u v : ℕ} {s : Memory.State}
    (hcond1_neg : ¬(s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n))
    (hcond2 : s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n)
    (hu_read : s.mem (w1ArrAddr c (s.mem (w1HeadAddr c))) = u) (hu_lt : u < c.n)
    (hdeg1 : (⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c u) = 1)
    (hh_lt : (⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uHeadAddr c u) < 2 * c.m)
    (hv_read : (⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem
        (heTargetAddr c ((⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
          s.frontier⟩ : Memory.State).mem (uHeadAddr c u))) = v)
    (hv_lt : v < c.n)
    (hdv : (⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c v) ≤ 1)
    (hw0t_lt : s.mem (w0TopAddr c) < c.n) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1), s.frontier⟩
    MainStepExpandSafe c s ∧
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) = 1 ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) =
      ⟨Function.update (Function.update s1.mem (w0ArrAddr c (s.mem (w0TopAddr c))) u)
        (w0TopAddr c) (s.mem (w0TopAddr c) + 1), s.frontier⟩ ∧
    memoryCost (mainStepProg (c, active)) s ≤ 13 := by
  intro s1
  have hw0t_s1 : s1.mem (w0TopAddr c) = s.mem (w0TopAddr c) :=
    Function.update_of_ne (by simp only [headerAddr_offsets]; omega) _ _
  have hw0t_lt' : s1.mem (w0TopAddr c) < c.n := by rw [hw0t_s1]; exact hw0t_lt
  obtain ⟨hpr_res, hpr_st, hpr_cost⟩ :=
    mainStepProg_w1_prefix (active := active) hcond1_neg hcond2 hu_read hu_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MainStepExpandSafe; dsimp only
    rw [ite_eq_right hcond1_neg, ite_eq_left hcond2, hu_read]
    intro _ _ _ _ hnot
    change ¬s1.mem (uDegAddr c (s1.mem (heTargetAddr c (s1.mem (uHeadAddr c u))))) ≤ 1 at hnot
    rw [hv_read] at hnot
    exact (hnot hdv).elim
  · rw [hpr_res]; dsimp only
    rw [prog_clientResult_ite, ite_eq_left hdeg1, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_left hh_lt, clientResult_bind_read, hv_read,
      prog_clientResult_ite, ite_eq_left hv_lt, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_left hdv, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_left hw0t_lt',
      clientResult_bind_write, clientResult_bind_write, clientResult_pure]
  · rw [hpr_st]; dsimp only
    rw [prog_clientState_ite, ite_eq_left hdeg1, clientState_bind_read,
      prog_clientState_ite, ite_eq_left hh_lt, clientState_bind_read, hv_read,
      prog_clientState_ite, ite_eq_left hv_lt, clientState_bind_read,
      prog_clientState_ite, ite_eq_left hdv, clientState_bind_read,
      prog_clientState_ite, ite_eq_left hw0t_lt', hw0t_s1,
      clientState_bind_write, clientState_bind_write, clientState_pure]
  · rw [hpr_cost]; dsimp only
    rw [memoryCost_ite, ite_eq_left hdeg1, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_ite, ite_eq_left hh_lt,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_read,
      memoryCost_ite, ite_eq_left hv_lt, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_ite, ite_eq_left hdv,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_ite, ite_eq_left hw0t_lt', memoryCost_bind',
      memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write, memoryCost_pure]

/-- Evaluation of `mainStepProg` in Case 2b (`W2` empty, `W1` nonempty, expand `u`). -/
theorem mainStepProg_eval_w1_expand {c : WramCtx} {active u v : ℕ} {s : Memory.State}
    (hcond1_neg : ¬(s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n))
    (hcond2 : s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n)
    (hu_read : s.mem (w1ArrAddr c (s.mem (w1HeadAddr c))) = u) (hu_lt : u < c.n)
    (hdeg1 : (⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c u) = 1)
    (hh_lt : (⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uHeadAddr c u) < 2 * c.m)
    (hv_read : (⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem
        (heTargetAddr c ((⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
          s.frontier⟩ : Memory.State).mem (uHeadAddr c u))) = v)
    (hv_lt : v < c.n)
    (hdv : ¬(⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c v) ≤ 1)
    (hexp : ExpandTerminates c u
      ⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1), s.frontier⟩) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1), s.frontier⟩
    MainStepExpandSafe c s ∧
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) = 1 ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) =
      (Memory.spec 0).clientState s1 (expandProg (c, u)) ∧
    memoryCost (mainStepProg (c, active)) s = 10 + memoryCost (expandProg (c, u)) s1 := by
  intro s1
  obtain ⟨hpr_res, hpr_st, hpr_cost⟩ :=
    mainStepProg_w1_prefix (active := active) hcond1_neg hcond2 hu_read hu_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MainStepExpandSafe; dsimp only
    rw [ite_eq_right hcond1_neg, ite_eq_left hcond2, hu_read]
    intro _ _ _ _ _; exact hexp
  · rw [hpr_res]; dsimp only
    rw [prog_clientResult_ite, ite_eq_left hdeg1, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_left hh_lt, clientResult_bind_read, hv_read,
      prog_clientResult_ite, ite_eq_left hv_lt, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_right hdv, clientResult_bind, clientResult_pure]
  · rw [hpr_st]; dsimp only
    rw [prog_clientState_ite, ite_eq_left hdeg1, clientState_bind_read,
      prog_clientState_ite, ite_eq_left hh_lt, clientState_bind_read, hv_read,
      prog_clientState_ite, ite_eq_left hv_lt, clientState_bind_read,
      prog_clientState_ite, ite_eq_right hdv, clientState_bind, clientState_pure]
  · rw [hpr_cost]; dsimp only
    rw [memoryCost_ite, ite_eq_left hdeg1, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_ite, ite_eq_left hh_lt,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hv_read,
      memoryCost_ite, ite_eq_left hv_lt, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_ite, ite_eq_right hdv,
      memoryCost_bind', memoryCost_pure]
    dsimp only [s1]
    omega

/-- Evaluation of `mainStepProg` in Case 2c (`W2` empty, `W1` nonempty, `uDeg[u] ≠ 1`, skip `u`). -/
theorem mainStepProg_eval_w1_skip {c : WramCtx} {active u : ℕ} {s : Memory.State}
    (hcond1_neg : ¬(s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n))
    (hcond2 : s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n)
    (hu_read : s.mem (w1ArrAddr c (s.mem (w1HeadAddr c))) = u) (hu_lt : u < c.n)
    (hdeg1 : (⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1),
      s.frontier⟩ : Memory.State).mem (uDegAddr c u) ≠ 1) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w1HeadAddr c) (s.mem (w1HeadAddr c) + 1), s.frontier⟩
    MainStepExpandSafe c s ∧
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) = 1 ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) = s1 ∧
    memoryCost (mainStepProg (c, active)) s ≤ 7 := by
  intro s1
  obtain ⟨hpr_res, hpr_st, hpr_cost⟩ :=
    mainStepProg_w1_prefix (active := active) hcond1_neg hcond2 hu_read hu_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MainStepExpandSafe; dsimp only
    rw [ite_eq_right hcond1_neg, ite_eq_left hcond2, hu_read]
    intro _ heq; exact (hdeg1 heq).elim
  · rw [hpr_res]; dsimp only
    rw [prog_clientResult_ite, ite_eq_right hdeg1, clientResult_pure]
  · rw [hpr_st]; dsimp only
    rw [prog_clientState_ite, ite_eq_right hdeg1, clientState_pure]
  · rw [hpr_cost]; dsimp only
    rw [memoryCost_ite, ite_eq_right hdeg1, memoryCost_pure]

/-- Evaluation of `mainStepProg` in Case 3 (`W2`, `W1` empty, `W0` nonempty, pop and expand `u`). -/
theorem mainStepProg_eval_w0 {c : WramCtx} {active u : ℕ} {s : Memory.State}
    (hcond1_neg : ¬(s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n))
    (hcond2_neg : ¬(s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n))
    (hcond3 : 0 < s.mem (w0TopAddr c) ∧ s.mem (w0TopAddr c) ≤ c.n)
    (hu_read : (⟨Function.update s.mem (w0TopAddr c) (s.mem (w0TopAddr c) - 1),
      s.frontier⟩ : Memory.State).mem (w0ArrAddr c (s.mem (w0TopAddr c) - 1)) = u)
    (hu_lt : u < c.n)
    (hexp : ExpandTerminates c u
      ⟨Function.update s.mem (w0TopAddr c) (s.mem (w0TopAddr c) - 1), s.frontier⟩) :
    let s1 : Memory.State :=
      ⟨Function.update s.mem (w0TopAddr c) (s.mem (w0TopAddr c) - 1), s.frontier⟩
    MainStepExpandSafe c s ∧
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) = 1 ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) =
      (Memory.spec 0).clientState s1 (expandProg (c, u)) ∧
    memoryCost (mainStepProg (c, active)) s = 7 + memoryCost (expandProg (c, u)) s1 := by
  intro s1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MainStepExpandSafe; dsimp only
    rw [ite_eq_right hcond1_neg, ite_eq_right hcond2_neg]
    intro _ _
    change ExpandTerminates c (s1.mem (w0ArrAddr c (s.mem (w0TopAddr c) - 1))) s1
    rw [hu_read]
    exact hexp
  · unfold mainStepProg; dsimp only
    rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite,
      ite_eq_right hcond1_neg, clientResult_bind_read, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_right hcond2_neg, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_left hcond3, clientResult_bind_write,
      clientResult_bind_read]
    change (Memory.spec 0).clientResult s1
      (if s1.mem (w0ArrAddr c (s.mem (w0TopAddr c) - 1)) < c.n then _ else _) = 1
    rw [hu_read, prog_clientResult_ite, ite_eq_left hu_lt, clientResult_bind, clientResult_pure]
  · unfold mainStepProg; dsimp only
    rw [clientState_bind_read, clientState_bind_read, prog_clientState_ite,
      ite_eq_right hcond1_neg, clientState_bind_read, clientState_bind_read,
      prog_clientState_ite, ite_eq_right hcond2_neg, clientState_bind_read,
      prog_clientState_ite, ite_eq_left hcond3, clientState_bind_write,
      clientState_bind_read]
    change (Memory.spec 0).clientState s1
      (if s1.mem (w0ArrAddr c (s.mem (w0TopAddr c) - 1)) < c.n then _ else _) = _
    rw [hu_read, prog_clientState_ite, ite_eq_left hu_lt, clientState_bind, clientState_pure]
  · unfold mainStepProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_ite, ite_eq_right hcond1_neg, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_ite, ite_eq_right hcond2_neg,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_ite, ite_eq_left hcond3, memoryCost_bind', memoryCost_write,
      clientState_write, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
    change 1 + (1 + (1 + (1 + (1 + (1 + (1 + memoryCost
      (if s1.mem (w0ArrAddr c (s.mem (w0TopAddr c) - 1)) < c.n then _ else _) s1)))))) = _
    rw [hu_read, memoryCost_ite, ite_eq_left hu_lt, memoryCost_bind', memoryCost_pure]
    omega

/-- Evaluation of `mainStepProg` in Case 4 (`W2`, `W1`, `W0` all empty → terminate). -/
theorem mainStepProg_eval_done {c : WramCtx} {active : ℕ} {s : Memory.State}
    (hcond1_neg : ¬(s.mem (w2HeadAddr c) < s.mem (w2TailAddr c) ∧ s.mem (w2HeadAddr c) < c.n))
    (hcond2_neg : ¬(s.mem (w1HeadAddr c) < s.mem (w1TailAddr c) ∧ s.mem (w1HeadAddr c) < c.n))
    (hcond3_neg : ¬(0 < s.mem (w0TopAddr c) ∧ s.mem (w0TopAddr c) ≤ c.n)) :
    MainStepExpandSafe c s ∧
    (Memory.spec 0).clientResult s (mainStepProg (c, active)) = 0 ∧
    (Memory.spec 0).clientState s (mainStepProg (c, active)) = s ∧
    memoryCost (mainStepProg (c, active)) s ≤ 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MainStepExpandSafe; dsimp only
    rw [ite_eq_right hcond1_neg, ite_eq_right hcond2_neg]
    intro h3; exact (hcond3_neg h3).elim
  · unfold mainStepProg; dsimp only
    rw [clientResult_bind_read, clientResult_bind_read, prog_clientResult_ite,
      ite_eq_right hcond1_neg, clientResult_bind_read, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_right hcond2_neg, clientResult_bind_read,
      prog_clientResult_ite, ite_eq_right hcond3_neg, clientResult_pure]
  · unfold mainStepProg; dsimp only
    rw [clientState_bind_read, clientState_bind_read, prog_clientState_ite,
      ite_eq_right hcond1_neg, clientState_bind_read, clientState_bind_read,
      prog_clientState_ite, ite_eq_right hcond2_neg, clientState_bind_read,
      prog_clientState_ite, ite_eq_right hcond3_neg, clientState_pure]
  · unfold mainStepProg; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_ite, ite_eq_right hcond1_neg, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_bind', memoryCost_read,
      clientResult_read, clientState_read, memoryCost_ite, ite_eq_right hcond2_neg,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
      memoryCost_ite, ite_eq_right hcond3_neg, memoryCost_pure]

/-- Evaluation of `mlstProg (n, m)` when `findRootProg` finds a vertex `root < n`. -/
theorem mlstProg_eval_of_lt {n m : ℕ} {s0 : Memory.State}
    (hroot : (Memory.spec 0).clientResult
      ((Memory.spec 0).clientState ⟨s0.mem, s0.frontier + scratchSize n m⟩
        (initGraphProg ⟨n, m, s0.frontier⟩))
      (findRootProg ⟨n, m, s0.frontier⟩) < n) :
    let c : WramCtx := ⟨n, m, s0.frontier⟩
    let sInit : Memory.State := ⟨s0.mem, s0.frontier + scratchSize n m⟩
    let s1 := (Memory.spec 0).clientState sInit (initGraphProg c)
    let root := (Memory.spec 0).clientResult s1 (findRootProg c)
    let s2 := (Memory.spec 0).clientState s1 (addVertexProg (c, ((root, root), 0)))
    let s3 := (Memory.spec 0).clientState s2 (expandProg (c, root))
    (Memory.spec 0).clientState s0 (mlstProg (n, m)) =
      (Memory.spec 0).clientState s3
        (boundedWhile (fun (_ : WramCtx) (act : ℕ) => act ≠ 0) mainStepProg c (4 * c.n + 1) 1) ∧
    (Memory.spec 0).clientResult s0 (mlstProg (n, m)) = parentAddr c 0 ∧
    memoryCost (mlstProg (n, m)) s0 =
      1 + (memoryCost (initGraphProg c) sInit +
        (memoryCost (findRootProg c) s1 +
          (memoryCost (addVertexProg (c, ((root, root), 0))) s1 +
            (memoryCost (expandProg (c, root)) s2 +
              memoryCost (boundedWhile (fun (_ : WramCtx) (act : ℕ) => act ≠ 0)
                mainStepProg c (4 * c.n + 1) 1) s3)))) := by
  intro c sInit s1 root s2 s3
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mlstProg, mainLoop]
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty, clientState_bind,
      clientState_bind, clientState_findRootProg, prog_clientState_ite, ite_eq_left hroot,
      clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_pure, clientState_pure]
  · dsimp only [mlstProg, mainLoop]
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty, clientResult_bind,
      clientResult_bind, clientState_findRootProg, prog_clientResult_ite, ite_eq_left hroot,
      clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]
  · dsimp only [mlstProg, mainLoop]
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
      clientState_allocDirty, memoryCost_bind', memoryCost_bind', clientState_findRootProg,
      memoryCost_ite, ite_eq_left hroot, memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_pure, memoryCost_pure]
    dsimp only [c, sInit, s1, s2, s3, root]
    omega

/-- Evaluation of `mlstProg (n, m)` when `findRootProg` finds no degree-`≥ 2` vertex
(`¬root < n`). -/
theorem mlstProg_eval_of_not_lt {n m : ℕ} {s0 : Memory.State}
    (hroot : ¬(Memory.spec 0).clientResult
      ((Memory.spec 0).clientState ⟨s0.mem, s0.frontier + scratchSize n m⟩
        (initGraphProg ⟨n, m, s0.frontier⟩))
      (findRootProg ⟨n, m, s0.frontier⟩) < n) :
    let c : WramCtx := ⟨n, m, s0.frontier⟩
    let sInit : Memory.State := ⟨s0.mem, s0.frontier + scratchSize n m⟩
    let s1 := (Memory.spec 0).clientState sInit (initGraphProg c)
    (Memory.spec 0).clientState s0 (mlstProg (n, m)) =
      (Memory.spec 0).clientState s1 (fillRange ((parentAddr c 0, 0), n)) ∧
    (Memory.spec 0).clientResult s0 (mlstProg (n, m)) = parentAddr c 0 ∧
    memoryCost (mlstProg (n, m)) s0 =
      1 + (memoryCost (initGraphProg c) sInit +
        (memoryCost (findRootProg c) s1 +
          memoryCost (fillRange ((parentAddr c 0, 0), n)) s1)) := by
  intro c sInit s1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [mlstProg]
    rw [clientState_bind, clientResult_allocDirty, clientState_allocDirty, clientState_bind,
      clientState_bind, clientState_findRootProg, prog_clientState_ite, ite_eq_right hroot,
      clientState_bind, clientState_pure]
  · dsimp only [mlstProg]
    rw [clientResult_bind, clientResult_allocDirty, clientState_allocDirty, clientResult_bind,
      clientResult_bind, clientState_findRootProg, prog_clientResult_ite, ite_eq_right hroot,
      clientResult_bind, clientResult_pure]
  · dsimp only [mlstProg]
    rw [memoryCost_bind', memoryCost_allocDirty, clientResult_allocDirty,
      clientState_allocDirty, memoryCost_bind', memoryCost_bind', clientState_findRootProg,
      memoryCost_ite, ite_eq_right hroot, memoryCost_bind', memoryCost_pure]
    dsimp only [c, sInit, s1]
    omega

end Papers.arxiv_2303_03125
